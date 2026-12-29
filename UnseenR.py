#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""UnseenR — приватный поиск и проверка OpenAI-compatible API ключей.

Python 3.10+, Termux. Зависимости: requests, certifi, urllib3,
pyTelegramBotAPI (только для запуска Telegram-бота).

    python UnseenR.py --selftest       # offline, внешняя сеть заблокирована
    python UnseenR.py --check-config   # конфигурация без сети
    python UnseenR.py --smoke-test     # реальные GitHub/grep.app запросы
    python UnseenR.py --live-test --base URL --model MODEL
    python UnseenR.py --init-db
    python UnseenR.py --export
    python UnseenR.py --backup-db [PATH]
    python UnseenR.py --integrity
    python UnseenR.py --metrics
    python UnseenR.py --provenance
    python UnseenR.py --deps
    python UnseenR.py --encrypt-secrets
    python UnseenR.py                  # Telegram + фоновые очереди

Существующие main.py, grug.py и data/topscan.db не используются и не меняются.
По умолчанию БД: data/unseenr.db. UNSEENR_DB_PATH имеет приоритет над DB_PATH.
Для --live-test секрет читается из UNSEENR_TEST_KEY (не из аргумента командной
строки) или интерактивно через getpass. Секреты не печатаются в журнал.

LIVE требует реального ответа целевой модели на «2+2=?» с самостоятельным 4.
GET /models, HTTP 200, пустой content и reasoning-only доказательством не являются.
"""
from __future__ import annotations

import argparse
import base64
import contextlib
import dataclasses
import getpass
import hashlib
import hmac
import html
import json
import logging
from logging.handlers import RotatingFileHandler
import math
import os
from pathlib import Path
import random
import re
import secrets
import signal
import socket
import sqlite3
import tempfile
import threading
import time
import traceback
import unittest
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from typing import Any, Callable, Iterable, Optional, Sequence
from urllib.parse import quote, urlencode, urlsplit, urlunsplit

import certifi
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

try:
    import telebot
    from telebot import types
except ImportError:
    telebot = None
    types = None

APP_NAME = "UnseenR"
APP_VERSION = "2.1.0"
BASE_DIR = Path(__file__).resolve().parent
ENV_FILE = Path(os.getenv("UNSEENR_ENV", str(BASE_DIR / ".env.unseenr"))).expanduser().resolve()
LEGACY_ENV_FILE = BASE_DIR / ".env"
DATA_DIR = BASE_DIR / "data"
LOG = logging.getLogger("unseenr")
PROBE_TEXT = "2+2=?"
MAX_TEXT_BYTES = 2_000_000
MAX_CALLBACK_AGE = 86_400
STATUSES = ("NEW", "CHECKING", "LIVE", "RETRY", "QUOTA", "DEAD")
NEW, CHECKING, LIVE, RETRY, QUOTA, DEAD = STATUSES


# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
def load_env(path: Path = ENV_FILE) -> None:
    """KEY=VALUE без shell eval; уже установленное окружение имеет приоритет."""
    if not path.is_file():
        return
    for number, raw in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if "=" not in line:
            LOG.warning("%s:%d: строка без '=' проигнорирована", path.name, number)
            continue
        key, value = (part.strip() for part in line.split("=", 1))
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", key):
            raise ValueError(f"{path.name}:{number}: некорректное имя переменной")
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "'\"":
            quote_char = value[0]
            value = value[1:-1]
            if quote_char == '"':
                value = re.sub(r"\\(.)", lambda m: {
                    "n": "\n", "r": "\r", "t": "\t", '"': '"', "\\": "\\"
                }.get(m.group(1), "\\" + m.group(1)), value)
        else:
            value = re.split(r"\s+#", value, maxsplit=1)[0].rstrip()
        os.environ.setdefault(key, value)


def inherit_legacy_secrets(path: Path = LEGACY_ENV_FILE) -> None:
    """Секреты можно не дублировать: читаем только отсутствующие значения.

    Операционные настройки всегда берутся из .env.unseenr. Наследуются лишь
    credentials, причём уже установленное окружение имеет высший приоритет.
    """
    if ENV_FILE == path.resolve() or not path.is_file():
        return
    allowed = {"BOT_TOKEN", "OWNER_ID", "TOPSCAN_MASTER_KEY"}
    for raw in path.read_text(encoding="utf-8-sig").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = (part.strip() for part in line.split("=", 1))
        if key not in allowed and not re.fullmatch(r"GH_TOKEN_\d+", key):
            continue
        if os.getenv(key, "").strip():
            continue
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "'\"":
            value = value[1:-1]
        else:
            value = re.split(r"\s+#", value, maxsplit=1)[0].rstrip()
        if value:
            os.environ[key] = value


def env_int(name: str, default: int, low: int, high: int) -> int:
    raw = os.getenv(name, str(default)).strip()
    try:
        value = int(raw)
    except ValueError:
        raise ValueError(f"{name}: ожидается целое число") from None
    if not low <= value <= high:
        raise ValueError(f"{name}: допустимо {low}…{high}")
    return value


def env_float(name: str, default: float, low: float, high: float) -> float:
    raw = os.getenv(name, str(default)).strip()
    try:
        value = float(raw)
    except ValueError:
        raise ValueError(f"{name}: ожидается число") from None
    if not low <= value <= high:
        raise ValueError(f"{name}: допустимо {low}…{high}")
    return value


def env_bool(name: str, default: bool = False) -> bool:
    raw = os.getenv(name)
    if raw is None:
        return default
    value = raw.strip().lower()
    if value in {"1", "true", "yes", "on"}:
        return True
    if value in {"0", "false", "no", "off"}:
        return False
    raise ValueError(f"{name}: используйте true/false")


def natural_key(value: str) -> list[Any]:
    return [int(part) if part.isdigit() else part.lower()
            for part in re.split(r"(\d+)", value)]


def github_tokens() -> list[str]:
    values = [os.environ[name].strip() for name in sorted(os.environ, key=natural_key)
              if re.fullmatch(r"GH_TOKEN_\d+", name) and os.environ.get(name, "").strip()]
    return list(dict.fromkeys(values))


@dataclass(frozen=True, slots=True)
class Settings:
    bot_token: str
    owner_id: int
    gh_tokens: tuple[str, ...]
    db_path: Path
    retention_days: int = 3
    validation_workers: int = 4
    http_pool_size: int = 32
    validation_models: int = 6
    validation_bases: int = 3
    request_timeout: float = 12.0
    probe_timeout: float = 25.0
    scan_interval_min: int = 1
    live_recheck_min: int = 180
    retry_min: int = 45
    github_delay: float = 0.0
    scan_enabled: bool = False
    allow_insecure_http: bool = False
    log_level: str = "INFO"
    master_key: str = ""
    query_batch: int = 8
    grep_min_interval: float = 8.0
    grep_retries: int = 2
    grep_cooldown: int = 900
    notify_live: bool = True
    # --- UnseenR 2.0: throughput / profiles ---
    speed_profile: str = "balanced"
    discovery_workers: int = 4
    validation_loop_workers: int = 2
    validation_loops: int = 2
    live_quota: int = 4
    retry_quota: int = 8
    new_quota: int = 16
    per_base_parallel: int = 4
    probe_parallel: int = 8
    early_exit_probes: bool = True
    max_recheck_passes: int = 3
    failure_backoff_scale: float = 1.6
    max_retry_after: int = 1800
    # --- UnseenR 2.1: focus, freshness, notification dedupe ---
    generic_bias: bool = True
    generic_pool_multiplier: int = 6
    notify_dedupe: bool = True
    notify_window_min: int = 60
    model_catalog_ttl: int = 1800
    auto_tune: bool = True
    target_date_window: str = "2026-11-01..2026-12-29"
    fresh_window_days: int = 59

    @classmethod
    def from_env(cls) -> "Settings":
        try:
            owner_id = int(os.getenv("OWNER_ID", "").strip() or "0")
        except ValueError:
            raise ValueError("OWNER_ID должен быть числовым Telegram user ID") from None
        db_raw = os.getenv("UNSEENR_DB_PATH", "").strip() or os.getenv("DB_PATH", "").strip()
        return cls(
            bot_token=os.getenv("BOT_TOKEN", "").strip(), owner_id=owner_id,
            gh_tokens=tuple(github_tokens()),
            db_path=Path(db_raw).expanduser().resolve() if db_raw else DATA_DIR / "unseenr.db",
            retention_days=env_int("RETENTION_DAYS", 3, 3, 4),
            validation_workers=env_int("VALIDATE_WORKERS", 4, 1, 24),
            http_pool_size=env_int("HTTP_POOL_SIZE", 32, 8, 128),
            validation_models=env_int("PROBE_MODELS_PER_BASE", 6, 1, 16),
            validation_bases=env_int("PROBE_BASES_PER_KEY", 3, 1, 8),
            request_timeout=env_float("HTTP_TIMEOUT", 12, 3, 60),
            probe_timeout=env_float("PROBE_TIMEOUT", 25, 5, 120),
            scan_interval_min=env_int("SCAN_INTERVAL_MIN", 1, 1, 1440),
            live_recheck_min=env_int("LIVE_RECHECK_MIN", 180, 15, 1440),
            retry_min=env_int("RETRY_MIN", 45, 5, 1440),
            github_delay=env_float("GITHUB_SEARCH_DELAY", 0, 0, 60),
            scan_enabled=env_bool("SCAN_ON_START", False),
            allow_insecure_http=env_bool("ALLOW_INSECURE_HTTP", False),
            log_level=os.getenv("LOG_LEVEL", "INFO").upper(),
            master_key=os.getenv("TOPSCAN_MASTER_KEY", "").strip(),
            query_batch=env_int("QUERY_BATCH", 8, 1, 20),
            grep_min_interval=env_float("GREPAPP_MIN_INTERVAL", 8.0, 1.0, 120.0),
            grep_retries=env_int("GREPAPP_RETRIES", 2, 0, 4),
            grep_cooldown=env_int("GREPAPP_COOLDOWN_SEC", 900, 30, 86400),
            notify_live=env_bool("NOTIFY_LIVE", True),
            speed_profile=os.getenv("SPEED_PROFILE", "balanced").strip().lower() or "balanced",
            discovery_workers=env_int("DISCOVERY_WORKERS", 4, 1, 16),
            validation_loop_workers=env_int("VALIDATION_LOOPS", 2, 1, 8),
            validation_loops=env_int("VALIDATION_LOOPS", 2, 1, 8),
            live_quota=env_int("LIVE_QUOTA", 4, 1, 64),
            retry_quota=env_int("RETRY_QUOTA", 8, 1, 64),
            new_quota=env_int("NEW_QUOTA", 16, 1, 128),
            per_base_parallel=env_int("PER_BASE_PARALLEL", 4, 1, 16),
            probe_parallel=env_int("PROBE_PARALLEL", 8, 1, 32),
            early_exit_probes=env_bool("EARLY_EXIT_PROBES", True),
            max_recheck_passes=env_int("MAX_RECHECK_PASSES", 3, 1, 8),
            failure_backoff_scale=env_float("FAILURE_BACKOFF_SCALE", 1.6, 1.0, 4.0),
            max_retry_after=env_int("MAX_RETRY_AFTER", 1800, 60, 7200),
            generic_bias=env_bool("GENERIC_BIAS", True),
            generic_pool_multiplier=env_int("GENERIC_POOL_MULTIPLIER", 6, 1, 24),
            notify_dedupe=env_bool("NOTIFY_DEDUPE", True),
            notify_window_min=env_int("NOTIFY_WINDOW_MIN", 60, 1, 1440),
            model_catalog_ttl=env_int("MODEL_CATALOG_TTL", 1800, 60, 86400),
            auto_tune=env_bool("AUTO_TUNE", True),
            target_date_window=os.getenv("TARGET_DATE_WINDOW", "2026-11-01..2026-12-29").strip(),
            fresh_window_days=env_int("FRESH_WINDOW_DAYS", 59, 1, 3650),
        )

    def profile_overrides(self) -> "Settings":
        """SPEED_PROFILE меняет только пропускную способность; proof-правила неизменны."""
        profiles = {
            "safe": dict(validation_workers=4, discovery_workers=2, validation_loop_workers=1,
                         validation_loops=1, per_base_parallel=2, probe_parallel=4, query_batch=6),
            "balanced": dict(validation_workers=8, discovery_workers=4, validation_loop_workers=2,
                             validation_loops=2, per_base_parallel=4, probe_parallel=8, query_batch=8),
            "fast": dict(validation_workers=16, discovery_workers=8, validation_loop_workers=4,
                         validation_loops=4, per_base_parallel=8, probe_parallel=16, query_batch=12),
            "turbo": dict(validation_workers=24, discovery_workers=12, validation_loop_workers=6,
                          validation_loops=6, per_base_parallel=12, probe_parallel=24, query_batch=16),
        }
        chosen = profiles.get(self.speed_profile)
        if not chosen:
            raise ValueError("SPEED_PROFILE: safe|balanced|fast|turbo")
        values = dataclasses.asdict(self)
        values.update(chosen)
        return dataclasses.replace(self, **values)

    def validate_for_run(self) -> None:
        if not re.fullmatch(r"\d{5,15}:[A-Za-z0-9_-]{20,}", self.bot_token):
            raise ValueError("BOT_TOKEN отсутствует или имеет неверный формат")
        if self.owner_id <= 0:
            raise ValueError("OWNER_ID должен быть положительным Telegram user ID")
        if telebot is None:
            raise ValueError("Установите pyTelegramBotAPI")


load_env()
inherit_legacy_secrets()
CFG = Settings.from_env().profile_overrides()


class RedactingFilter(logging.Filter):
    TOKEN_RE = re.compile(
        r"(?i)(?:sk-(?:or-v1-|proj-|ant-|svcacct-)?[a-z0-9_-]{12,}|"
        r"sk_[a-z0-9_-]{12,}|AIza[a-z0-9_-]{12,}|gsk_[a-z0-9]{12,}|"
        r"\b\d{5,15}:[a-z0-9_-]{20,}|(?:authorization|x-api-key)[\"']?\s*[:=]\s*[\"']?[^\s,;\"']+)")

    def filter(self, record: logging.LogRecord) -> bool:
        try:
            text = record.getMessage()
            if record.exc_info and record.exc_info[1] is not None:
                text += "\n" + "".join(traceback.format_exception(*record.exc_info))
            text = self.TOKEN_RE.sub("[СЕКРЕТ СКРЫТ]", text)
            for token in (CFG.bot_token, CFG.master_key, *CFG.gh_tokens):
                if token:
                    text = text.replace(token, "[СЕКРЕТ СКРЫТ]")
            record.msg, record.args = text, ()
            record.exc_info = record.exc_text = None
        except Exception:
            pass
        return True


def setup_logging(level: str = "INFO") -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    root = logging.getLogger()
    root.setLevel(getattr(logging, level, logging.INFO))
    root.handlers.clear()
    formatter = logging.Formatter("%(asctime)s %(levelname)s %(threadName)s %(message)s")
    for handler in (logging.StreamHandler(), RotatingFileHandler(
            DATA_DIR / "unseenr.log", maxBytes=1_000_000, backupCount=3, encoding="utf-8")):
        handler.setFormatter(formatter)
        handler.addFilter(RedactingFilter())
        root.addHandler(handler)
    logging.getLogger("urllib3").setLevel(logging.WARNING)


def utc_iso(ts: Optional[float] = None) -> str:
    return datetime.fromtimestamp(time.time() if ts is None else ts, tz=timezone.utc).strftime(
        "%Y-%m-%d %H:%M UTC")


def relative_time(ts: Optional[float]) -> str:
    if not ts:
        return "ещё не проверялся"
    seconds = max(0, int(time.time() - ts))
    if seconds < 60:
        return f"{seconds} сек назад"
    if seconds < 3600:
        return f"{seconds // 60} мин назад"
    if seconds < 86400:
        return f"{seconds // 3600} ч назад"
    return f"{seconds // 86400} дн назад"


def safe_json(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def parse_json(value: Any, default: Any) -> Any:
    try:
        return json.loads(value) if value else default
    except (TypeError, ValueError, json.JSONDecodeError):
        return default


def unique(items: Iterable[str]) -> list[str]:
    return list(dict.fromkeys(item for item in items if item))


def fingerprint(secret: str) -> str:
    return hashlib.sha256(secret.encode("utf-8")).hexdigest()


def mask_secret(secret: str) -> str:
    return secret[:7] + "…" + secret[-5:] if len(secret) > 12 else secret[:3] + "…" + secret[-2:]


def shannon(value: str) -> float:
    if not value:
        return 0.0
    counts = Counter(value)
    return -sum((n / len(value)) * math.log2(n / len(value)) for n in counts.values())


# ---------------------------------------------------------------------------
# Model and provider catalog
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class ModelSpec:
    family: str
    rank: int
    patterns: tuple[str, ...]
    probes: tuple[str, ...]


MODEL_SPECS = (
    ModelSpec("GPT 6", 10, (r"gpt-6(?:[.\-]\d+)?(?:-[a-z0-9.]+)?",),
              ("gpt-6.3-astra", "gpt-6.2-sol", "gpt-6.2-astra", "gpt-6")),
    ModelSpec("Claude Sonnet 4.5/5", 20,
              (r"claude-(?:[a-z]+-)*sonnet-(?:4[.-]5|5(?:[.-]\d+)?)", r"claude-sonnet-5"),
              ("claude-sonnet-5.5", "claude-sonnet-5", "claude-sonnet-4-5")),
    ModelSpec("Kimi K3", 30, (r"kimi-k3(?:[.\-]\d+)*[a-z0-9.-]*", r"moonshot-k3"),
              ("kimi-k3.1-pro-highspeed", "kimi-k3.1-pro", "kimi-k3")),
    ModelSpec("MiniMax M4", 40, (r"minimax-m4(?:[.\-]\d+)*[a-z0-9.-]*", r"^m4(?:[.-]|$)"),
              ("MiniMax-M4", "minimax-m4")),
    ModelSpec("GLM 5.x", 50, (r"glm-5(?:[.\-]\d+)+[a-z0-9.-]*", r"^glm-5$"),
              ("glm-5.4", "glm-5.3-flash", "glm-5")),
    ModelSpec("Qwen4 Max", 60, (r"qwen4(?:[.\-]\d+)?-max(?:[a-z0-9.-]*)",),
              ("qwen4-max", "Qwen4-Max")),
    ModelSpec("DeepSeek V4", 70,
              (r"deepseek(?:-ai)?[/-]deepseek-v4(?:[.\-]\d+)*[a-z0-9.-]*",
               r"deepseek-v4(?:[.\-]\d+)*[a-z0-9.-]*"),
              ("deepseek-v4.1-flash", "deepseek-v4.1", "deepseek-v4")),
)
NON_CHAT_MODEL = re.compile(
    r"(?:embed|rerank|moderation|safety|guard(?:rail)?|classifier|whisper|transcribe)", re.I)
EXCLUDED_BRANDS = re.compile(r"(?:^|[./_-])(?:nvidia|xai|grok)(?:[./_-]|$)", re.I)

# --- 2.0: все типы моделей, а не только текстовые ---
IMAGE_MODEL = re.compile(
    r"(?:^|[-_/.])(?:gpt-image|dall-?e|imagen|flux|stable-diffusion|sdxl|sd3|midjourney|ideogram|"
    r"recraft|seedream|kolors|cogview|wanx|hidream|kandinsky|qwen-image|z-image|photon|"
    r"jimeng|doubao-seedream|nano-banana|image-generation|imagegen)(?:[-_/.]|$)", re.I)
VIDEO_MODEL = re.compile(
    r"(?:^|[-_/.])(?:veo|sora|kling|seedance|runway|gen-?[34]|pika|luma|ray-?[12]|hailuo|"
    r"minimax-video|hunyuan-video|wan-?[0-9]|cogvideox|mochi|vidu|jimeng-video|"
    r"video-generation|videogen)(?:[-_/.]|$)", re.I)
TTS_MODEL = re.compile(
    r"(?:^|[-_/.])(?:tts|speech|voice|audio|transcribe|realtime|text-to-speech|"
    r"eleven|vits|cosyvoice|chat-tts|gpt-4o-mini-tts|sonic|playht|fish-speech|"
    r"kokoro|melotts)(?:[-_/.]|$)", re.I)


@dataclass(frozen=True, slots=True)
class MediaSpec:
    family: str
    rank: int
    patterns: tuple[str, ...]
    probes: tuple[str, ...]
    kind: str = ""


MEDIA_SPECS = (
    MediaSpec("GPT Image / DALL-E", 100,
              (r"gpt-image(?:[-.]\d+)?", r"dall-?e(?:-?[23])?"),
              ("gpt-image-1", "gpt-image-2", "dall-e-3", "dall-e-2"), "image"),
    MediaSpec("Flux / SD / Imagen", 105,
              (r"flux(?:\d|[-.]?pro|[-.]?dev|[-.]?schnell|[-.]?kontext)?", r"imagen(?:[-.]\d+)?",
               r"stable-diffusion(?:[-.]\d+)?", r"sd(?:xl|3(?:[-.]\d+)?)", r"seedream(?:[-.]?\d+)?",
               r"qwen-image(?:[-.]?\d+)?", r"cogview(?:[-.]?\d+)?", r"kolors", r"hidream",
               r"midjourney", r"ideogram", r"recraft", r"kandinsky(?:[-.]?\d+)?", r"nano-banana"),
              ("flux-1.1-pro", "flux.1-dev", "imagen-4", "seedream-4", "qwen-image",
               "stable-diffusion-3.5", "sd3.5", "cogview-4", "nano-banana"), "image"),
    MediaSpec("Veo / Sora / Kling", 110,
              (r"veo(?:[-.]?\d+(?:[-.]\d+)?)?", r"sora(?:[-.]?\d+)?", r"kling(?:[-.]?\d+(?:[-.]\d+)?)?",
               r"seedance(?:[-.]?\d+(?:[-.]\d+)?)?", r"runway", r"gen-?[34]", r"pika(?:[-.]?\d+)?",
               r"luma", r"ray-?[12]", r"hailuo", r"hunyuan-video", r"wan-?[0-9](?:[.-]\d+)?",
               r"cogvideox", r"mochi", r"vidu"),
              ("veo-3", "sora-2", "sora", "kling-v2", "seedance-1", "hailuo-02",
               "hunyuan-video", "wan2.1", "runway-gen4"), "video"),
    MediaSpec("TTS / Audio", 120,
              (r"tts(?:[-.]?\d+[a-z0-9.-]*)?", r"gpt-4o-mini-tts", r"eleven[a-z0-9-]*",
               r"cosyvoice\d*", r"chat-tts", r"kokoro", r"fish-speech", r"sonic-?\d*",
               r"speech-[a-z0-9.-]+", r"voice-[a-z0-9.-]+", r"voice-?[a-za-z]+"),
              ("gpt-4o-mini-tts", "tts-1", "tts-1-hd", "eleven_multilingual_v2",
               "cosyvoice2", "kokoro", "fish-speech"), "tts"),
)


def clean_model_name(model: str) -> str:
    return (model or "").strip().removeprefix("models/").split(":", 1)[0].lower()


def model_kind(model: str) -> str:
    """text | image | video | tts; пустая строка — нецелевая или исключённая."""
    compact = clean_model_name(model)
    if not compact or EXCLUDED_BRANDS.search(compact):
        return ""
    if TTS_MODEL.search(compact):
        return "tts"
    if IMAGE_MODEL.search(compact):
        return "image"
    if VIDEO_MODEL.search(compact):
        return "video"
    if NON_CHAT_MODEL.search(compact):
        return ""
    return "text"


def model_family(model: str) -> Optional[Any]:
    compact = clean_model_name(model)
    if not compact or EXCLUDED_BRANDS.search(compact) or NON_CHAT_MODEL.search(compact):
        return None
    if model_kind(model) != "text":
        return None
    return next((spec for spec in MODEL_SPECS
                 if any(re.search(pattern, compact, re.I) for pattern in spec.patterns)), None)


def media_spec(model: str) -> Optional[MediaSpec]:
    kind = model_kind(model)
    if kind not in {"image", "video", "tts"}:
        return None
    compact = clean_model_name(model)
    return next((spec for spec in MEDIA_SPECS if spec.kind == kind
                 and any(re.search(pattern, compact, re.I) for pattern in spec.patterns)), None)


def is_target_model(model: str) -> bool:
    if not model_kind(model):
        return False
    return model_family(model) is not None or media_spec(model) is not None


# --- 2.0: валидатор оригинальности модели ---
MODEL_ID_OK = re.compile(r"^[a-z0-9][a-z0-9._:/@+-]{2,80}$", re.I)
KNOWN_TEXT_FAMILIES = re.compile(
    r"(?:^|[/-])(?:gpt|claude|kimi|moonshot|minimax|glm|qwen|deepseek|gemini|llama|mistral|"
    r"mixtral|grok|command|o[134]|sonar|ernie|yi|baichuan|hunyuan|step|doubao|kling|"
    r"nova|nemotron|phi|gemma|codestral|qwq|seed|veo|sora|dall-?e|flux|tts|whisper)(?:[-._/]|$)", re.I)
VAGUE_MODEL = re.compile(r"^(?:model|gpt|custom|default|auto|test|unknown|none|null|-+)$", re.I)


def model_authentic(model: str) -> bool:
    """Отсев выдуманных/мусорных идентификаторов до присвоения LIVE.

    Реальный ответ 4 уже доказывает, что модель существует, но имя должно
    быть правдоподобным ID и принадлежать целевому семейству — иначе это
    подмена прокси (или шлюз, отвечающий 4 на любой model).
    """
    name = (model or "").strip()
    if not name or not MODEL_ID_OK.match(name):
        return False
    if VAGUE_MODEL.match(name):
        return False
    if not is_target_model(name):
        return False
    return bool(model_family(name) or media_spec(name))


def model_rank(model: str) -> tuple[int, str]:
    spec = model_family(model) or media_spec(model)
    return (spec.rank if spec else 9999, model.lower())


def merge_models(models: Iterable[str]) -> list[str]:
    return sorted(unique(model for model in models if is_target_model(model)), key=model_rank)


@dataclass(frozen=True, slots=True)
class ProviderSpec:
    style: str  # openai | anthropic | auto
    bases: tuple[str, ...]
    families: tuple[str, ...]
    hosts: tuple[str, ...] = ()


AGGREGATOR_BASES = (
    "https://aihubmix.com/v1", "https://api.hajimi.men/v1", "https://api.chatanywhere.tech/v1",
    "https://api.ikuncode.cc/v1", "https://burn.hair/v1", "https://api.aizzz.xyz/v1",
    "https://api.302.ai/v1", "https://api.token8341.com/v1", "https://api.gptsapi.net/v1",
    "https://ai.huaibao.top/v1", "https://api.oaipro.com/v1", "https://api.hcnsec.cn/v1",
    "https://api.ohmygpt.com/v1", "https://seekai.cc/v1", "https://api.closeai-proxy.xyz/v1",
    "https://api.fuka.win/v1", "https://api.gptgod.online/v1", "https://api.juziai.cc/v1",
    "https://api.vveai.com/v1", "https://beizhi.dedyn.io/v1", "https://api.cometapi.com/v1",
    "https://new.xinjianya.top/v1", "https://api.yescale.io/v1", "https://sharellm.net/v1",
    "https://api.iamhc.cn/v1", "https://v-api.de5.net/v1", "https://api.kei-inference.web.id/v1",
    "https://api.lmuai.ai/v1", "https://terrapolis.xyz/api/v1", "https://api.apiyi.com/v1",
    "https://api.chatnio.net/v1", "https://api.levogat.com/v1", "https://api.nextapi.fun/v1",
    "https://yunwu.ai/v1", "https://api.holdai.top/v1", "https://api1.uiuiapi.com/v1",
    "https://api.deepbricks.ai/v1", "https://api.wappkit.com/v1", "https://api.xty.app/v1",
    "https://router.xiu.ai/v1", "https://api.zyai.online/v1", "https://allrouter.ai/v1",
    "https://api.mnapi.com/v1", "https://api.apigoto.com/v1", "https://api.nekro.ai/v1",
    "https://api.cheapaimodel.ai/v1", "https://api.juheai.top/v1", "https://wjapi.vip/v1",
    "https://api.zhizengzeng.com/v1", "https://agentrouter.org/v1", "https://api.v3.cm/v1",
    "https://api.teamorouter.com/v1", "https://api.gpt.ge/v1", "https://api.hefu.hk/v1",
    "https://api.aigcbest.top/v1", "https://api.uselunora.com/v1", "https://api.soruxgpt.com/v1",
    "https://primerelay.online/v1", "https://api.closeai-asia.com/v1", "https://api.dshapi.icu/v1",
    "https://api.nuwaapi.com/v1", "https://api.niceai.dev/v1", "https://api.gptnb.ai/v1",
    "https://api.rightapi.ai/v1", "https://api.xpiki.com/v1", "https://api.huihuiyun.top/v1",
    "https://crowllm.com/v1", "https://api.topxai.xyz/v1", "https://api.koscompute.com/v1",
    "https://x666.me/v1", "https://alarm-pour-impacts-numerous.trycloudflare.com/v1",
    "https://moyuu.cc/v1", "https://www.tokenxs.top/v1", "https://ultrarouter.org/v1",
    "https://idc-new.ulzix.com/svcaittokens/v1", "https://kiosapi.com/v1",
    "https://api.lowseek.ai/v1", "https://api.uu6.top/v1", "https://aiapi-pro.com/v1",
    "https://api.yunhe.one/v1", "https://api.aicodewith.com/v1", "https://api.jixiangai.xyz/v1",
    "https://api.aigateway.sh/v1", "https://api.darkbloom.dev/v1", "https://api.loopxxi.com/v1",
    "https://subsc-engine-test.onrender.com/v1", "https://api.lxg2it.com/v1",
    "https://api.tokenrouter.com/v1", "https://go2llm.tech/v1", "https://freeapi.dgbmc.top/v1",
    "https://sinogate.ai/v1", "https://llm-api-prod.up.railway.app/v1", "https://keeprouter.com/v1",
    "https://api.genai.gccis.rit.edu/v1", "https://anyrouter.top/v1", "https://anymodel.org/v1",
    "https://docode.cc/v1", "https://oai-proxy-eu.up.railway.app/v1", "https://api520.pro/v1",
    "https://free-llm-router.vipulgote5.workers.dev/v1",
)
OFFICIAL_BASES = (
    "https://api.openai.com/v1", "https://api.anthropic.com/v1",
    "https://open.bigmodel.cn/api/paas/v4", "https://api.moonshot.cn/v1", "https://api.moonshot.ai/v1",
    "https://api.deepseek.com/v1", "https://api.deepseek.com", "https://api.siliconflow.cn/v1",
    "https://dashscope-intl.aliyuncs.com/compatible-mode/v1",
    "https://dashscope.aliyuncs.com/compatible-mode/v1", "https://ark.cn-beijing.volces.com/api/v3",
    "https://api.minimax.chat/v1", "https://api.minimaxi.com/v1", "https://api.baichuan-ai.com/v1",
    "https://api.lingyiwanwu.com/v1", "https://api.stepfun.com/v1",
    "https://api.sensenova.cn/compatible-mode/v1", "https://api.hunyuan.cloud.tencent.com/v1",
    "https://qianfan.baidubce.com/v2", "https://spark-api-open.xf-yun.com/v1",
    "https://api-inference.modelscope.cn/v1", "https://ai.gitee.com/v1",
    "https://cloud.infini-ai.com/maas/v1", "https://api.longcat.chat/openai/v1",
    "https://api.xiaomimimo.com/v1", "https://api.qnaigc.com/v1", "https://openrouter.ai/api/v1",
    "https://api.groq.com/openai/v1", "https://api.mistral.ai/v1", "https://api.cohere.com/v1",
    "https://api.cerebras.ai/v1", "https://api.perplexity.ai", "https://api.together.xyz/v1",
    "https://api.fireworks.ai/inference/v1",
)
BASE_CATALOG = tuple(dict.fromkeys(AGGREGATOR_BASES + OFFICIAL_BASES))
ALL_FAMILIES = tuple(spec.family for spec in MODEL_SPECS) + tuple(spec.family for spec in MEDIA_SPECS)
PROVIDERS = {
    "OpenAI": ProviderSpec("openai", ("https://api.openai.com/v1",), ("GPT 6",), ("api.openai.com",)),
    "Anthropic": ProviderSpec("anthropic", ("https://api.anthropic.com/v1",), ("Claude Sonnet 4.5/5",), ("anthropic.com",)),
    "DeepSeek": ProviderSpec("openai", ("https://api.deepseek.com/v1", "https://api.deepseek.com"), ("DeepSeek V4",), ("deepseek.com",)),
    "Moonshot": ProviderSpec("openai", ("https://api.moonshot.cn/v1", "https://api.moonshot.ai/v1"), ("Kimi K3",), ("moonshot.", "kimi.")),
    "ZhiPu": ProviderSpec("openai", ("https://open.bigmodel.cn/api/paas/v4",), ("GLM 5.x",), ("bigmodel.cn", "z.ai")),
    "DashScope": ProviderSpec("openai", ("https://dashscope-intl.aliyuncs.com/compatible-mode/v1",
                                        "https://dashscope.aliyuncs.com/compatible-mode/v1"), ("Qwen4 Max",), ("aliyuncs.com",)),
    "MiniMax": ProviderSpec("openai", ("https://api.minimaxi.com/v1", "https://api.minimax.chat/v1"), ("MiniMax M4",), ("minimax",)),
    "OpenRouter": ProviderSpec("openai", ("https://openrouter.ai/api/v1",), ALL_FAMILIES, ("openrouter.ai",)),
    "SiliconFlow": ProviderSpec("openai", ("https://api.siliconflow.cn/v1",), ("DeepSeek V4", "Qwen4 Max"), ("siliconflow.",)),
    "Together": ProviderSpec("openai", ("https://api.together.xyz/v1",), ("DeepSeek V4", "Qwen4 Max"), ("together.",)),
    "Generic": ProviderSpec("auto", BASE_CATALOG, ALL_FAMILIES),
}


def canonical_provider(provider: str) -> str:
    """Известное имя сохраняется; неизвестный relay получает Generic/auto."""
    return provider if provider in PROVIDERS else "Generic"


def provider_for_base(base: str) -> str:
    host = (urlsplit(base).hostname or "").lower()
    for name, spec in PROVIDERS.items():
        if name != "Generic" and any(marker in host for marker in spec.hosts):
            return name
    return "Generic"


def provider_label(provider: str, base: str = "") -> str:
    known = canonical_provider(provider)
    if known != "Generic":
        return known
    host = (urlsplit(base).hostname or "").strip()
    return host or "Generic / auto"


def api_style(provider: str, base: str = "", model: str = "") -> str:
    """Anthropic — только по явному признаку; неизвестные API — auto."""
    name = canonical_provider(provider)
    if name == "Anthropic":
        return "anthropic"
    if name != "Generic":
        return PROVIDERS[name].style
    host = (urlsplit(base).hostname or "").lower()
    path = (urlsplit(base).path or "").lower()
    if "anthropic" in host or "claude" in host or "/anthropic" in path:
        return "anthropic"
    if model.lower().startswith("claude-") and ("anthropic" in path or "claude" in path):
        return "anthropic"
    return "auto"


def probes_for_provider(provider: str, limit: int = 8) -> list[str]:
    spec = PROVIDERS.get(canonical_provider(provider), PROVIDERS["Generic"])
    return unique(probe for family in MODEL_SPECS if family.family in spec.families
                  for probe in family.probes)[:limit]


def target_window() -> tuple[str, str]:
    """Окно свежести из TARGET_DATE_WINDOW (YYYY-MM-DD..YYYY-MM-DD)."""
    raw = (CFG.target_date_window or "").strip()
    match = re.fullmatch(r"(\d{4}-\d{2}-\d{2})\s*\.\.\s*(\d{4}-\d{2}-\d{2})", raw)
    if match:
        return match.group(1), match.group(2)
    end = datetime.now(timezone.utc).date()
    start = end - timedelta(days=max(1, CFG.fresh_window_days))
    return start.isoformat(), end.isoformat()


QUERY_QUALIFIERS = ("language:Python", "language:JavaScript", "language:TypeScript",
                    "filename:.env", "filename:config.py", "extension:json", "extension:yaml",
                    "extension:toml", "path:config", "filename:settings.json")
QUERY_CONTEXTS = ("OPENAI_API_KEY", "DEEPSEEK_API_KEY", "MOONSHOT_API_KEY", "ZHIPU_API_KEY",
                  "DASHSCOPE_API_KEY", "MINIMAX_API_KEY", "ANTHROPIC_API_KEY", "OPENROUTER_API_KEY",
                  "api_key", "base_url", "chat/completions")
# 2.0: расширенный каталог — свежие ревизии и media-модели, а не только старые API.
MEDIA_QUERY_CONTEXTS = ("api_key", "base_url", "IMAGE_API_KEY", "VIDEO_API_KEY", "TTS_API_KEY",
                        "OPENAI_API_KEY", "image/generations", "audio/speech", "videos/generations")
SEARCH_QUERY_SPECS = tuple(dict.fromkeys(
    [f'"{prefix}" "{context}" {qualifier}'
     for prefix in ("sk-proj-", "sk-ant-", "sk-or-v1-", "sk-")
     for context in QUERY_CONTEXTS for qualifier in QUERY_QUALIFIERS]
    + [f'"{spec.probes[0]}" "{context}" {qualifier}'
       for spec in MODEL_SPECS for context in ("api_key", "base_url", "sk-")
       for qualifier in QUERY_QUALIFIERS]
    # media: image / video / tts — ищем по актуальным именам моделей и endpoint
    + [f'"{probe}" "{context}" {qualifier}'
       for spec in MEDIA_SPECS for probe in spec.probes[:2]
       for context in MEDIA_QUERY_CONTEXTS[:5]
       for qualifier in ("language:Python", "filename:.env", "extension:json")]
    + [f'"{spec.probes[0]}" "{context}" {qualifier}'
       for spec in MEDIA_SPECS for context in MEDIA_QUERY_CONTEXTS[6:]
       for qualifier in ("language:Python", "language:JavaScript", "filename:.env")]
    + [f'"sk-" "{urlsplit(base).hostname}" {qualifier}'
       for base in AGGREGATOR_BASES for qualifier in ("language:Python", "filename:.env", "extension:json")]
))


# ---------------------------------------------------------------------------
# Candidate extraction
# ---------------------------------------------------------------------------
@dataclass(slots=True)
class Candidate:
    provider: str
    secret: str
    base_url: str
    source: str = ""
    source_url: str = ""
    context_model: str = ""


FAKE_KEY = re.compile(
    r"(?:your[-_ ]|paste[-_ ]|insert[-_ ]|replace[-_ ]?(?:me|with)|change[-_ ]?(?:me|this|in)|"
    r"example|dummy|placeholder|synthetic|fixture|sample|offline|stub|mock[-_ ]|demo[-_ ]|"
    r"not[-_ ]?(?:a[-_ ]?)?real|xxx{2,}|0{6,}|test[-_ ]?(?:key|token)|api[-_ ]?key[-_ ]?here|"
    r"<[^>]+>|\$\{[^}]+\}|\{\{[^}]+\}\})", re.I)
STRICT_KEY_RE = re.compile(
    r"(?<![A-Za-z0-9_-])(?:(?P<or>sk-or-v1-[a-f0-9]{32,128})|"
    r"(?P<ant>sk-ant-[A-Za-z0-9_-]{20,})|(?P<proj>sk-(?:proj|svcacct)-[A-Za-z0-9_-]{30,})|"
    r"(?P<gem>AIza[0-9A-Za-z_-]{35})|"
    r"(?P<gen>sk-[A-Za-z0-9_-]{20,}|sk_[A-Za-z0-9_-]{20,}|ms-[a-f0-9]{28,}|fw_[A-Za-z0-9_-]{20,}))"
    r"(?![A-Za-z0-9_-])")
NAMED_KEY_RE = re.compile(
    r"(?i)(?P<name>DEEPSEEK_API_KEY|DEEPSEEK_KEY|MOONSHOT_API_KEY|MOONSHOT_KEY|KIMI_API_KEY|KIMI_KEY|"
    r"DASHSCOPE_API_KEY|QWEN_API_KEY|SILICON_?FLOW_API_KEY|TOGETHER_API_KEY|OPENAI_API_KEY|"
    r"CHATGPT_API_KEY|OPENAI_KEY|ZHIPU_API_KEY|GLM_API_KEY|BIGMODEL_API_KEY|MINIMAX_API_KEY|"
    r"MINIMAX_KEY|ANTHROPIC_API_KEY|CLAUDE_API_KEY|OPENROUTER_API_KEY|GEMINI_API_KEY|GOOGLE_API_KEY)"
    r"[\"']?\s*[=:]\s*[\"']?(?P<value>[A-Za-z0-9_.\-]{20,192}?)(?=[\"'\s,;]|$)")
GENERAL_KEY_RE = re.compile(
    r"(?i)(?:api[_-]?key|auth[_-]?token|access[_-]?token|secret[_-]?key)[\"']?\s*[=:]\s*[\"']?"
    r"([A-Za-z0-9][A-Za-z0-9_-]{27,95})(?![A-Za-z0-9_.-])")
BASE_URL_RE = re.compile(
    r"(?i)(?:base[_-]?url|api[_-]?base|endpoint|openai[_-]?base|anthropic[_-]?base|proxy[_-]?url|"
    r"api[_-]?endpoint|api[_-]?host|llm[_-]?base[_-]?url|chat[_-]?api[_-]?url)"
    r"[\"']?\s*[=:]\s*[\"']?(https?://[^\s<>\"'`]{8,})")
RAW_API_URL_RE = re.compile(
    r"(?i)(https?://[^\s<>\"'`]+/(?:api/)?(?:v\d+(?:[a-z0-9.-]*)|openai|compatible-mode|paas|"
    r"deployments|litellm|inference|chat|completions|responses|messages|moderations|"
    r"images|audio|videos|embeddings|models)(?:/[^\s<>\"'`]*)?)")
ENDPOINT_TAIL_RE = re.compile(
    r"/(?:(?:chat/)?completions|messages|models|responses|generateContent|images/generations|"
    r"images/edits|images/variations|videos/generations|videos|audio/speech|audio/transcriptions|"
    r"audio/translations|audio/voices|embeddings|rerank|moderations|chat|completions).*$",
    re.I)
CONTEXT_MODEL_RE = re.compile(r"(?i)[\"']?model[\"']?\s*[:=]\s*[\"']?([^\"'\s,}]+)")
BAD_URL_PARTS = ("example.com", "localhost", "127.0.0.1", "0.0.0.0", "raw.githubusercontent.com",
                 "github.com", "t.me/", "youtube.com", "oauth", "/certs", "cloudfront.net")
BAD_KEY_SUFFIXES = (".json", ".yaml", ".yml", ".toml", ".ini", ".xml", ".html", ".py", ".js")
NAME_PROVIDER = (
    ("DEEPSEEK", "DeepSeek"), ("MOONSHOT", "Moonshot"), ("KIMI", "Moonshot"),
    ("DASHSCOPE", "DashScope"), ("QWEN", "DashScope"), ("SILICON", "SiliconFlow"),
    ("TOGETHER", "Together"), ("OPENAI", "OpenAI"), ("CHATGPT", "OpenAI"),
    ("ZHIPU", "ZhiPu"), ("GLM", "ZhiPu"), ("BIGMODEL", "ZhiPu"), ("MINIMAX", "MiniMax"),
    ("ANTHROPIC", "Anthropic"), ("CLAUDE", "Anthropic"), ("OPENROUTER", "OpenRouter"),
    ("GEMINI", "Gemini"), ("GOOGLE", "Gemini"),
)
EXTRACT_LOCK = threading.Lock()
EXTRACT_STATS: Counter[str] = Counter()


def extract_count(name: str, amount: int = 1) -> None:
    if amount:
        with EXTRACT_LOCK:
            EXTRACT_STATS[name] += amount


def extract_stats_snapshot() -> dict[str, int]:
    with EXTRACT_LOCK:
        return dict(EXTRACT_STATS)


def normalize_base_url(raw: str, allow_http: bool = False) -> str:
    value = html.unescape((raw or "").strip()).rstrip(".,;:)]}>'\"")
    if not value:
        return ""
    try:
        value = ENDPOINT_TAIL_RE.sub("", value).rstrip("/")
        parts = urlsplit(value)
        if parts.scheme not in ({"https", "http"} if allow_http else {"https"}):
            return ""
        if not parts.hostname or parts.username or parts.password or parts.query or parts.fragment:
            return ""
        if any(part in value.lower() for part in BAD_URL_PARTS):
            if not (allow_http and parts.hostname in {"127.0.0.1", "localhost", "::1"}):
                return ""
        path = re.sub(r"/{2,}", "/", parts.path).rstrip("/")
        # 2.1: допускаем любые версионные и custom-пути; неполный суффикс чистим,
        # но домен и версия сохраняются (например .../v1/chat -> .../v1).
        return urlunsplit((parts.scheme, parts.netloc, path, "", ""))
    except ValueError:
        return ""


def is_fake_secret(value: str) -> bool:
    if not (16 <= len(value) <= 512) or value.lower().endswith(BAD_KEY_SUFFIXES):
        return True
    if FAKE_KEY.search(value) or shannon(value) < 3.15:
        return True
    run = 1
    for left, right in zip(value, value[1:]):
        run = run + 1 if left.isdigit() and right.isdigit() and abs(ord(right) - ord(left)) == 1 else 1
        if run >= 6:
            return True
    return False


def nearest_base(text: str, position: int, radius: int = 700, allow_http: bool = False) -> str:
    start = max(0, position - radius)
    window = text[start:position + radius]
    candidates = []
    for regex in (BASE_URL_RE, RAW_API_URL_RE):
        for match in regex.finditer(window):
            base = normalize_base_url(match.group(1), allow_http)
            if base:
                candidates.append((abs(start + match.start() - position), base))
    return min(candidates)[1] if candidates else ""


def nearest_model(text: str, position: int, radius: int = 700) -> str:
    start = max(0, position - radius)
    window = text[start:position + radius]
    matches = [(abs(start + match.start() - position), match.group(1))
               for match in CONTEXT_MODEL_RE.finditer(window) if is_target_model(match.group(1))]
    return min(matches)[1] if matches else ""


def provider_for_name(name: str) -> str:
    upper = name.upper()
    return next((provider for marker, provider in NAME_PROVIDER if marker in upper), "Generic")


def extract_candidates(text: str, source: str = "", source_url: str = "",
                       allow_http: Optional[bool] = None) -> list[Candidate]:
    if not text or len(text) > MAX_TEXT_BYTES * 2:
        extract_count("no_prefilter")
        return []
    low = text.lower()
    if not any(marker in low for marker in ("sk-", "sk_", "aiza", "ms-", "fw_", "api_key", "api-key", "apikey", "token")):
        extract_count("no_prefilter")
        return []
    allow = CFG.allow_insecure_http if allow_http is None else allow_http
    found: list[Candidate] = []
    seen: set[str] = set()
    stats: Counter[str] = Counter()

    def consider(secret: str, declared: str, position: int) -> None:
        stats["raw"] += 1
        secret = secret.strip().rstrip(".,;)]}'\"")
        if not secret or secret in seen:
            stats["duplicate"] += 1
            return
        if is_fake_secret(secret) or "/" in secret or secret.isdigit():
            stats["fake"] += 1
            return
        if EXCLUDED_BRANDS.search(secret) or declared == "Gemini":
            stats["excluded"] += 1
            return
        base = nearest_base(text, position, allow_http=allow)
        if base and EXCLUDED_BRANDS.search(base):
            stats["excluded"] += 1
            return
        provider = provider_for_base(base) if base else ""
        if not provider or provider == "Generic":
            provider = declared if declared not in ("", "Generic") else (provider or "Generic")
        if declared == "Generic" and not base:
            stats["no_base"] += 1
            return
        seen.add(secret)
        stats["accepted"] += 1
        found.append(Candidate(provider, secret, base, source, source_url, nearest_model(text, position)))

    for match in STRICT_KEY_RE.finditer(text):
        declared = ("OpenRouter" if match.group("or") else "Anthropic" if match.group("ant")
                    else "OpenAI" if match.group("proj") else "Gemini" if match.group("gem") else "Generic")
        if declared == "Generic":
            context = text[max(0, match.start() - 60):match.start()].lower()
            declared = next((provider for marker, provider in NAME_PROVIDER if marker.lower() in context), declared)
        consider(match.group(0), declared, match.start())
    for match in NAMED_KEY_RE.finditer(text):
        consider(match.group("value"), provider_for_name(match.group("name")), match.start())
    for match in GENERAL_KEY_RE.finditer(text):
        if not match.group(1).startswith(("sk-", "sk_", "AIza", "ms-", "fw_")):
            window = text[max(0, match.start() - 60):match.start(1)]
            if not re.search(r"(?i)(?:bot|telegram|app|db|wechat|map|webhook|stripe|slack)[_\- ]?token", window):
                consider(match.group(1), "Generic", match.start())
    for name, amount in stats.items():
        extract_count(name, amount)
    return found


# ---------------------------------------------------------------------------
# HTTP transport and encrypted secrets
# ---------------------------------------------------------------------------
@dataclass(slots=True)
class HttpResponseLike:
    status_code: int
    text: str = ""
    headers: dict[str, str] = field(default_factory=dict)
    _json: Any = None

    def json(self) -> Any:
        return self._json if self._json is not None else json.loads(self.text)


class NetClient:
    """Отдельный Session на поток; certifi, без системных proxy и verify=False."""
    def __init__(self, settings: Settings):
        self.settings = settings
        self.local = threading.local()
        self._sessions: list[requests.Session] = []
        self._lock = threading.Lock()

    def session(self) -> requests.Session:
        current = getattr(self.local, "session", None)
        if current is not None:
            return current
        session = requests.Session()
        retry = Retry(total=1, connect=1, read=0, status=0, backoff_factor=0.2,
                      allowed_methods=frozenset({"GET", "HEAD"}), raise_on_status=False)
        adapter = HTTPAdapter(pool_connections=min(8, self.settings.http_pool_size),
                              pool_maxsize=self.settings.http_pool_size,
                              max_retries=retry, pool_block=True)
        session.mount("https://", adapter)
        session.mount("http://", adapter)
        session.verify = certifi.where()
        session.trust_env = False
        session.headers.update({"User-Agent": f"UnseenR/{APP_VERSION}", "Accept-Encoding": "gzip, deflate"})
        self.local.session = session
        with self._lock:
            self._sessions.append(session)
        return session

    def get(self, url: str, **kwargs: Any) -> requests.Response:
        return self.session().get(url, **kwargs)

    def post(self, url: str, **kwargs: Any) -> requests.Response:
        return self.session().post(url, **kwargs)

    def close(self) -> None:
        with self._lock:
            sessions, self._sessions = self._sessions, []
        for session in sessions:
            with contextlib.suppress(Exception):
                session.close()
        self.local.session = None


class SecureStorage:
    """PBKDF2-HMAC-SHA256 + HMAC stream + authentication tag, stdlib only."""
    PREFIX = "enc:v1:"

    def __init__(self, master_key: str = "", bot_token: str = ""):
        material = (master_key or bot_token or "").encode("utf-8")
        if not material:
            raise ValueError("Нет ключевого материала для SecureStorage")
        self._key = hashlib.pbkdf2_hmac("sha256", material, b"unseenr-secure-storage-v1", 120_000, dklen=32)

    def _stream(self, nonce: bytes, length: int) -> bytes:
        output = bytearray()
        counter = 0
        while len(output) < length:
            output.extend(hmac.new(self._key, nonce + counter.to_bytes(4, "big"), hashlib.sha256).digest())
            counter += 1
        return bytes(output[:length])

    def encrypt(self, secret: str) -> str:
        if not secret:
            return ""
        plain = secret.encode("utf-8")
        nonce = os.urandom(16)
        cipher = bytes(a ^ b for a, b in zip(plain, self._stream(nonce, len(plain))))
        tag = hmac.new(self._key, b"enc" + nonce + cipher, hashlib.sha256).digest()[:16]
        return self.PREFIX + base64.b64encode(nonce + tag + cipher).decode("ascii")

    def decrypt(self, blob: str) -> str:
        if not blob.startswith(self.PREFIX):
            raise ValueError("Неизвестный формат секрета")
        try:
            raw = base64.b64decode(blob[len(self.PREFIX):].encode("ascii"), validate=True)
        except ValueError:
            raise ValueError("Повреждённый зашифрованный секрет") from None
        if len(raw) < 32:
            raise ValueError("Повреждённый зашифрованный секрет")
        nonce, tag, cipher = raw[:16], raw[16:32], raw[32:]
        expected = hmac.new(self._key, b"enc" + nonce + cipher, hashlib.sha256).digest()[:16]
        if not hmac.compare_digest(tag, expected):
            raise ValueError("Проверка целостности секрета не пройдена")
        return bytes(a ^ b for a, b in zip(cipher, self._stream(nonce, len(cipher)))).decode("utf-8")

    @staticmethod
    def is_encrypted(value: str) -> bool:
        return bool(value) and value.startswith(SecureStorage.PREFIX)


# ---------------------------------------------------------------------------
# Strict response parsing and validation
# ---------------------------------------------------------------------------
ERROR_REPLY = re.compile(
    r"(?i)^\s*[\[\{(]?\s*(?:error|ошибка)\b|failed to (?:get|fetch|process|generate)|"
    r"no available (?:channel|model|upstream)|upstream (?:error|timeout)|无可用渠道|请求失败")
QUOTA_WORDS = ("quota", "exhausted", "insufficient", "billing", "balance", "arrearage", "debt",
               "credit limit", "spend limit", "payment required", "account deactivated", "余额", "充值")
BAD_MODEL_WORDS = ("model_not_found", "invalid model", "unknown model", "no such model", "does not exist",
                   "not supported", "model is not available", "model unavailable", "模型不存在")
BOGUS_PROBE_KEY = "sk-selftest-invalid-Xq7vN2mR9kL4pT8wZ3yC6bH5"


def arithmetic_answer_ok(text: str) -> bool:
    value = html.unescape(str(text or "")).strip()
    if not value or len(value) > 8000 or ERROR_REPLY.search(value):
        return False
    normalized = value.lower().replace("четыре", " 4 ").replace("four", " 4 ")
    normalized = normalized.replace("\\boxed{4}", " 4 ").replace("**4**", " 4 ")
    return bool(re.search(r"(?<![\d.,])4(?![\d.,])", normalized))


def answer_excerpt(text: str, limit: int = 300) -> str:
    return re.sub(r"\s+", " ", str(text or "")).strip()[:limit]


def _content_text(content: Any) -> str:
    if isinstance(content, str):
        return content.strip()
    if isinstance(content, list):
        parts = []
        for item in content:
            if isinstance(item, str):
                parts.append(item)
            elif isinstance(item, dict):
                text = item.get("text")
                if isinstance(text, str):
                    parts.append(text)
                elif isinstance(text, dict) and isinstance(text.get("value"), str):
                    parts.append(text["value"])
        return "\n".join(parts).strip()
    if isinstance(content, dict):
        return str(content.get("text") or content.get("value") or "").strip()
    return ""


def parse_openai_answer(payload: Any) -> str:
    if not isinstance(payload, dict):
        return ""
    if isinstance(payload.get("output_text"), str):
        return payload["output_text"].strip()
    choices = payload.get("choices")
    if isinstance(choices, list) and choices and isinstance(choices[0], dict):
        first = choices[0]
        message = first.get("message") or first.get("delta") or {}
        if isinstance(message, dict):
            answer = _content_text(message.get("content"))
            if answer:
                return answer
        return _content_text(first.get("text"))
    output = payload.get("output")
    if isinstance(output, list):
        answers = [_content_text(item.get("content")) for item in output
                   if isinstance(item, dict) and item.get("type") in {"message", "output_text", None}]
        return "\n".join(answer for answer in answers if answer).strip()
    return ""


def parse_anthropic_answer(payload: Any) -> str:
    return _content_text(payload.get("content")) if isinstance(payload, dict) else ""


def parse_models(payload: Any) -> list[str]:
    if not isinstance(payload, dict):
        return []
    items = payload.get("data") or payload.get("models") or payload.get("items") or []
    if not isinstance(items, list):
        return []
    names = []
    for item in items:
        name = item if isinstance(item, str) else item.get("id") or item.get("name") or item.get("model") \
            if isinstance(item, dict) else ""
        name = str(name).strip().removeprefix("models/")
        if is_target_model(name):
            names.append(name)
    return merge_models(names)


def auth_headers(provider: str, secret: str, style: str = "") -> dict[str, str]:
    headers = {"Authorization": f"Bearer {secret}", "Content-Type": "application/json", "Accept": "application/json"}
    if style == "anthropic" or (not style and canonical_provider(provider) == "Anthropic"):
        headers.update({"x-api-key": secret, "anthropic-version": "2023-06-01"})
    return headers


def endpoint_for(base: str, style: str) -> str:
    suffix = {"anthropic": "/messages", "responses": "/responses"}.get(style, "/chat/completions")
    return base.rstrip("/") + suffix


def key_head(secret: str) -> str:
    match = re.match(r"^(?:sk-ant-[a-z0-9]+-|sk-or-v1-|sk-(?:proj|svcacct)-|sk-|sk_|ms-|fw_)", secret, re.I)
    return match.group(0) if match else secret[:min(6, max(2, len(secret) // 4))]


def mutate_key(secret: str) -> str:
    """Другой ключ той же формы: префикс, длина и класс алфавита сохранены."""
    head = key_head(secret)
    tail = secret[len(head):]
    if len(tail) < 2:
        return secret[::-1]
    if re.fullmatch(r"[a-f0-9]+", tail):
        alphabet = "0123456789abcdef"
    elif re.fullmatch(r"[A-F0-9]+", tail):
        alphabet = "0123456789ABCDEF"
    elif tail.isdigit():
        alphabet = "0123456789"
    elif tail.isalpha() and tail.islower():
        alphabet = "abcdefghijklmnopqrstuvwxyz"
    elif tail.isalpha():
        alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    else:
        alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_"
    chars = list(tail)
    rng = secrets.SystemRandom()
    for index in rng.sample(range(len(chars)), min(4, len(chars))):
        choices = [char for char in alphabet if char != chars[index]]
        if choices:
            chars[index] = rng.choice(choices)
    return head + "".join(chars)


def key_shape(secret: str) -> tuple[str, int, str]:
    head, tail = key_head(secret), secret[len(key_head(secret)):]
    shape = ("hex" if re.fullmatch(r"[a-f0-9]+", tail) else "HEX" if re.fullmatch(r"[A-F0-9]+", tail)
             else "digits" if tail.isdigit() else "alpha" if tail.isalpha() else "mixed")
    return head.lower(), len(secret), shape


ERROR_POLICY: dict[str, dict[str, Any]] = {
    "denied": dict(action="Ключ отклонён провайдером; нужен новый credential", retry=30 * 86400, severity="fail"),
    "forbidden": dict(action="Доступ запрещён (регион/IP/политика); ключ не подтверждён", retry=24 * 3600, severity="fail"),
    "quota": dict(action="Исчерпана квота/баланс; проверять после пополнения", retry=4 * 3600, severity="warn"),
    "ratelimit": dict(action="Лимит запросов; ждём Retry-After или cooldown базы", retry=120, severity="warn"),
    "badmodel": dict(action="Модель несовместима; пробуем другую модель/протокол", retry=30 * 60, severity="warn"),
    "protocol": dict(action="Endpoint не совместим с протоколом; пробуем chat/responses/anthropic", retry=30 * 60,
                     severity="warn"),
    "method": dict(action="Метод не поддерживается; пробуем следующую совместимость", retry=30 * 60, severity="warn"),
    "transient": dict(action="Временная ошибка сервера/сети; будет повтор", retry=90 * 60, severity="warn"),
    "redirect": dict(action="3xx/редирект или HTML вместо API; нужен корректный HTTPS base_url", retry=6 * 3600,
                     severity="warn"),
    "request": dict(action="Некорректный запрос/формат; проверьте base_url и протокол", retry=6 * 3600,
                    severity="warn"),
    "empty": dict(action="Ответ пуст или только reasoning; LIVE не засчитан", retry=30 * 60, severity="warn"),
    "wrong": dict(action="Модель ответила, но не подтвердила 4; LIVE не засчитан", retry=30 * 60, severity="warn"),
    "wrong_model": dict(action="Ответ 4 получен от неизвестного/выдуманного ID модели; LIVE не засчитан",
                        retry=30 * 60, severity="warn"),
    "internal": dict(action="Внутренняя ошибка проверки; будет повтор", retry=30 * 60, severity="warn"),
    "error": dict(action="Необработанная ошибка API; будет повтор", retry=60 * 60, severity="warn"),
}


def error_policy(kind: str) -> dict[str, Any]:
    return ERROR_POLICY.get(kind, ERROR_POLICY["error"])


def error_kind(status: int, text: str) -> str:
    low = (text or "")[:5000].lower()
    if 300 <= status < 400:
        return "redirect"
    if status == 402 or (status in {401, 403, 429} and any(word in low for word in QUOTA_WORDS)):
        return "quota"
    if status == 429:
        return "ratelimit"
    if status in {401, 403}:
        return "forbidden" if any(word in low for word in
                                  ("forbidden", "ip not allowed", "region", "country")) else "denied"
    if status in {400, 404, 422} and any(word in low for word in BAD_MODEL_WORDS):
        return "badmodel"
    if status == 405:
        return "method"
    if status in {400, 404, 415, 422, 501}:
        return "protocol" if any(word in low for word in
                                 ("unsupported", "not supported", "invalid url", "unknown endpoint",
                                  "no route", "invalid path", "wrong method")) else "badmodel"
    if status in {408, 409, 425} or status >= 500:
        return "transient"
    return "request" if status >= 400 else "error"


@dataclass(slots=True)
class ProbeResult:
    kind: str
    answer: str = ""
    latency_ms: Optional[int] = None
    http_status: int = 0
    detail: str = ""
    retry_after: Optional[float] = None
    protocol: str = ""


@dataclass(slots=True)
class CheckResult:
    status: str
    detail: str
    base_url: str = ""
    models: list[str] = field(default_factory=list)
    proof: dict[str, Any] = field(default_factory=dict)
    latency_ms: Optional[int] = None
    retry_after: Optional[float] = None
    evidence: dict[str, Any] = field(default_factory=dict)


class Validator:
    """2.0: быстрая проверка с явным разбором любой ошибки 3xx-5xx.

    Правила неизменны: LIVE = подтверждённый ответ 4; /models и HTTP 200 сами
    по себе доказательством не считаются; DEAD = отказ completion-probe.
    """

    def __init__(self, settings: Settings, transport: Any = None, storage: Optional[SecureStorage] = None,
                 stop_event: Optional[threading.Event] = None):
        self.settings = settings
        self.net = transport or NetClient(settings)
        self.storage = storage
        self.stop_event = stop_event or threading.Event()
        self.untrusted: set[str] = set()
        self.checked_trust: set[str] = set()
        self.trust_lock = threading.Lock()
        # per-base throttle: 429/5xx от одной базы не тормозит остальные
        self._base_lock = threading.Lock()
        self._base_cond = threading.Condition(self._base_lock)
        self._base_blocked_until: dict[str, float] = {}
        self._base_inflight: dict[str, int] = {}
        self._model_cache_lock = threading.Lock()
        self._model_cache: dict[tuple[str, str], tuple[float, list[str]]] = {}
        self.database: Optional[Any] = None
        self._stats_lock = threading.Lock()
        self.stats: dict[str, int] = {
            "keys": 0, "probes": 0, "answered": 0, "early_exits": 0, "control_probes": 0,
            "trust_cache_hits": 0, "model_cache_hits": 0, "base_skips": 0,
            "errors": 0, "protocol_fallbacks": 0, "live": 0, "retry": 0, "dead": 0, "quota": 0,
        }

    # ------------------------------------------------------------------ stats
    def _bump(self, name: str, amount: int = 1) -> None:
        with self._stats_lock:
            self.stats[name] = self.stats.get(name, 0) + amount

    def _wait_base(self, base: str) -> float:
        with self._base_lock:
            return max(0.0, self._base_blocked_until.get(base, 0.0) - time.time())

    def throttle_base(self, base: str, seconds: float) -> None:
        seconds = max(1.0, min(float(seconds), float(self.settings.max_retry_after)))
        with self._base_lock:
            self._base_blocked_until[base] = max(self._base_blocked_until.get(base, 0.0), time.time() + seconds)

    def is_base_blocked(self, base: str) -> bool:
        return self._wait_base(base) > 0

    @contextlib.contextmanager
    def _base_slot(self, base: str, limit: int) -> Any:
        limit = max(1, int(limit))
        with self._base_cond:
            while self._base_inflight.get(base, 0) >= limit:
                if self.stop_event.is_set():
                    break
                self._base_cond.wait(timeout=0.25)
            self._base_inflight[base] = self._base_inflight.get(base, 0) + 1
        try:
            yield
        finally:
            with self._base_cond:
                self._base_inflight[base] = max(0, self._base_inflight.get(base, 1) - 1)
                self._base_cond.notify()

    # ------------------------------------------------------------- model cache
    def cached_models(self, base: str, secret: str) -> list[str]:
        with self._model_cache_lock:
            entry = self._model_cache.get((base, fingerprint(secret)))
            if entry and entry[0] > time.time():
                self._bump("model_cache_hits")
                return list(entry[1])
        return []

    def remember_models(self, base: str, secret: str, models: Sequence[str], ttl: float = 300.0) -> None:
        with self._model_cache_lock:
            self._model_cache[(base, fingerprint(secret))] = (time.time() + ttl, list(models))

    # --------------------------------------------------------------- helpers
    def db_secret(self, row: sqlite3.Row) -> str:
        value = str(row["secret"] or "")
        if SecureStorage.is_encrypted(value):
            if self.storage is None:
                raise ValueError("Секрет зашифрован, но ключ SecureStorage не передан")
            return self.storage.decrypt(value)
        return value

    @staticmethod
    def model_style(provider: str, base: str, model: str) -> str:
        kind = model_kind(model)
        if kind == "tts":
            return "tts"
        if kind in {"image", "video"}:
            return "media"
        return api_style(provider, base, model)

    def probe_tts(self, base: str, provider: str, secret: str, model: str) -> ProbeResult:
        """TTS: синтез короткой фразы — доказательство существования модели."""
        started = time.monotonic()
        if self.stop_event.is_set():
            return ProbeResult("transient", detail="Проверка остановлена")
        body = {"model": model, "input": PROBE_TEXT, "voice": "alloy", "response_format": "mp3"}
        try:
            response = self.net.post(base.rstrip("/") + "/audio/speech",
                                     headers=auth_headers(provider, secret, "openai"), json=body,
                                     timeout=(4.0, self.settings.probe_timeout))
        except requests.RequestException as exc:
            return ProbeResult("transient", detail=f"Сеть: {type(exc).__name__}",
                               latency_ms=max(1, int((time.monotonic() - started) * 1000)))
        latency = max(1, int((time.monotonic() - started) * 1000))
        code = int(response.status_code)
        ctype = (response.headers.get("Content-Type") or "").lower()
        content = getattr(response, "content", b"") or b""
        if 200 <= code < 300 and len(content) > 256 and any(marker in ctype for marker in
                                                             ("audio", "mpeg", "ogg", "wav", "octet-stream", "json")):
            if not model_authentic(model):
                return ProbeResult("wrong_model", latency_ms=latency, http_status=code,
                                   detail=f"Модель '{model}' не прошла проверку оригинальности", protocol="tts")
            return ProbeResult("ok", answer=f"audio/{len(content)} bytes", latency_ms=latency,
                               http_status=code, detail=f"{model}: аудио получено", protocol="tts")
        if 200 <= code < 300:
            return ProbeResult("empty", latency_ms=latency, http_status=code,
                               detail="TTS вернул пустой ответ", protocol="tts")
        kind = error_kind(code, getattr(response, "text", "") or "")
        return ProbeResult(kind, latency_ms=latency, http_status=code,
                           detail=f"HTTP {code}: {RedactingFilter.TOKEN_RE.sub('[СЕКРЕТ СКРЫТ]', (getattr(response, 'text', '') or '')[:300])}",
                           protocol="tts")

    def probe_media(self, base: str, provider: str, secret: str, model: str) -> ProbeResult:
        """Image/video: проверяем существование модели, пробуя /images/generations."""
        started = time.monotonic()
        if self.stop_event.is_set():
            return ProbeResult("transient", detail="Проверка остановлена")
        kind = model_kind(model)
        path = "/images/generations" if kind == "image" else "/videos/generations"
        body = {"model": model, "prompt": "a red circle on white background", "n": 1, "size": "1024x1024"}
        try:
            response = self.net.post(base.rstrip("/") + path,
                                     headers=auth_headers(provider, secret, "openai"), json=body,
                                     timeout=(4.0, self.settings.probe_timeout))
        except requests.RequestException as exc:
            return ProbeResult("transient", detail=f"Сеть: {type(exc).__name__}",
                               latency_ms=max(1, int((time.monotonic() - started) * 1000)))
        latency = max(1, int((time.monotonic() - started) * 1000))
        code = int(response.status_code)
        if 200 <= code < 300:
            try:
                payload = response.json()
            except (ValueError, json.JSONDecodeError):
                return ProbeResult("empty", latency_ms=latency, http_status=code,
                                   detail="Медиа-ответ без JSON", protocol=kind)
            has_asset = bool(payload.get("data") or payload.get("images") or payload.get("video")
                             or payload.get("id") or payload.get("output"))
            if has_asset:
                if not model_authentic(model):
                    return ProbeResult("wrong_model", latency_ms=latency, http_status=code,
                                       detail=f"Модель '{model}' не прошла проверку оригинальности", protocol=kind)
                return ProbeResult("ok", answer=f"{kind}: generated", latency_ms=latency, http_status=code,
                                   detail=f"{model}: {kind}-ответ получен", protocol=kind)
            return ProbeResult("empty", latency_ms=latency, http_status=code,
                               detail="Медиа-ответ без результата", protocol=kind)
        kind_name = error_kind(code, getattr(response, "text", "") or "")
        return ProbeResult(kind_name, latency_ms=latency, http_status=code,
                           detail=f"HTTP {code}: {RedactingFilter.TOKEN_RE.sub('[СЕКРЕТ СКРЫТ]', (getattr(response, 'text', '') or '')[:300])}",
                           protocol=kind)

    # ------------------------------------------------------------------ probe
    def probe(self, base: str, provider: str, secret: str, model: str,
              protocol: str = "", *, count: bool = True) -> ProbeResult:
        """Chat/responses/anthropic/tts/media. Несовместимость → следующий вариант."""
        if count:
            self._bump("probes")
        style = protocol or self.model_style(provider, base, model)
        if style == "tts" or model_kind(model) == "tts":
            return self.probe_tts(base, provider, secret, model)
        if style == "media" or model_kind(model) in {"image", "video"}:
            return self.probe_media(base, provider, secret, model)
        if style == "anthropic":
            attempts = [("anthropic", {"model": model, "max_tokens": 80,
                                      "messages": [{"role": "user", "content": PROBE_TEXT}]})]
        else:
            chat = {"model": model, "messages": [{"role": "user", "content": PROBE_TEXT}],
                    "max_tokens": 80, "temperature": 0}
            alternate = dict(chat)
            alternate.pop("max_tokens", None)
            alternate["max_completion_tokens"] = 80
            responses = {"model": model, "input": PROBE_TEXT, "max_output_tokens": 80}
            attempts = [("openai", chat), ("openai", alternate)]
            if style in {"auto", "responses"}:
                attempts.append(("responses", responses))
        started = time.monotonic()
        last = ProbeResult("error", detail="Probe не выполнен")
        for index, (current_style, body) in enumerate(attempts):
            if self.stop_event.is_set():
                return ProbeResult("transient", detail="Проверка остановлена", protocol=current_style)
            if base_path_broken := self.is_base_blocked(base):
                return ProbeResult("ratelimit", detail="База на cooldown", retry_after=self._wait_base(base),
                                   protocol=current_style)
            try:
                response = self.net.post(endpoint_for(base, current_style),
                                         headers=auth_headers(provider, secret, current_style), json=body,
                                         timeout=(4.0, self.settings.probe_timeout))
            except requests.RequestException as exc:
                self._bump("errors")
                return ProbeResult("transient", detail=f"Сеть: {type(exc).__name__}",
                                   latency_ms=max(1, int((time.monotonic() - started) * 1000)),
                                   protocol=current_style)
            latency = max(1, int((time.monotonic() - started) * 1000))
            code = int(response.status_code)
            if 300 <= code < 400:
                # Редирект без follow: публичная страница вместо API — не ошибка ключа.
                kind = error_kind(code, "")
                last = ProbeResult("redirect", latency_ms=latency, http_status=code,
                                   detail=f"HTTP {code}: редирект; проверьте base_url и протокол",
                                   protocol=current_style)
                continue
            if 200 <= code < 300:
                try:
                    payload = response.json()
                except (ValueError, json.JSONDecodeError):
                    last = ProbeResult("empty", latency_ms=latency, http_status=code,
                                       detail="HTTP 200 без JSON — не ответ модели", protocol=current_style)
                    continue
                answer = parse_anthropic_answer(payload) if current_style == "anthropic" else parse_openai_answer(payload)
                if not answer:
                    last = ProbeResult("empty", latency_ms=latency, http_status=code,
                                       detail="Ответ пуст или только reasoning", protocol=current_style)
                    continue
                if not arithmetic_answer_ok(answer):
                    # Модель ответила, но не подтвердила 4: другой протокол не поможет.
                    return ProbeResult("wrong", answer=answer[:160], latency_ms=latency, http_status=code,
                                       detail="Результат 4 не подтверждён", protocol=current_style)
                if not model_authentic(model):
                    return ProbeResult("wrong_model", answer=answer[:160], latency_ms=latency, http_status=code,
                                       detail=f"Модель '{model}' не прошла проверку оригинальности (нецелевой/выдуманный ID)",
                                       protocol=current_style)
                return ProbeResult("ok", answer=answer[:160], latency_ms=latency, http_status=code,
                                   detail=f"{model}: получен ответ 4", protocol=current_style)
            kind = error_kind(code, response.text)
            self._bump("errors")
            retry_after = None
            if code == 429:
                try:
                    retry_after = min(3600.0, max(30.0, float(response.headers.get("Retry-After", "60"))))
                except (TypeError, ValueError):
                    retry_after = 60.0
                self.throttle_base(base, retry_after)
            elif code == 503:
                self.throttle_base(base, 5.0)
            last = ProbeResult(kind, latency_ms=latency, http_status=code,
                               detail=f"HTTP {code}: {RedactingFilter.TOKEN_RE.sub('[СЕКРЕТ СКРЫТ]', response.text[:300])}",
                               retry_after=retry_after, protocol=current_style)
            low = response.text.lower()
            # Ключ/квота/сеть/редирект — не вопрос выбора endpoint.
            if kind in {"denied", "forbidden", "quota", "ratelimit", "transient", "redirect"}:
                break
            unsupported_tokens = (code in {400, 422} and "max_tokens" in low and "unsupported" in low)
            next_is_responses = current_style == "openai" and style in {"auto", "responses"}
            can_fallback = index + 1 < len(attempts)
            if unsupported_tokens and can_fallback:
                self._bump("protocol_fallbacks")
                continue
            if next_is_responses and (code in {400, 404, 405, 415, 422, 501}
                                      or kind in {"badmodel", "protocol", "method"}):
                self._bump("protocol_fallbacks")
                continue
            break
        return last

    def base_is_authenticating(self, base: str, provider: str, model: str = "",
                               secret: str = "", protocol: str = "") -> bool:
        """Контроль тем же protocol и формой ключа. True = база отличает ключи."""
        style = protocol or self.model_style(provider, base, model)
        identity = (base, style, key_shape(secret) if secret else ())
        with self.trust_lock:
            if identity in self.untrusted:
                return False
            if identity in self.checked_trust:
                self._bump("trust_cache_hits")
                return True
            self.checked_trust.add(identity)
        probe_model = model or (probes_for_provider(provider, 1) or ["gpt-6"])[0]
        bogus = mutate_key(secret) if secret else BOGUS_PROBE_KEY
        self._bump("control_probes")
        result = self.probe(base, provider, bogus, probe_model, protocol)
        if result.kind == "ok":
            with self.trust_lock:
                self.untrusted.add(identity)
            LOG.warning("База %s не проверяет авторизацию; результаты пропущены", base)
            return False
        return True

    # ------------------------------------------------------------ model lists
    def _collect_models(self, base: str, provider: str, secret: str, style: str) -> tuple[list[str], int, str]:
        try:
            response = self.net.get(base.rstrip("/") + "/models",
                                    headers=auth_headers(provider, secret, style),
                                    timeout=(4.0, self.settings.request_timeout))
        except requests.RequestException:
            return [], 0, "transient"
        code = int(response.status_code)
        if 300 <= code < 400:
            return [], code, "redirect"
        if 200 <= code < 300:
            try:
                return parse_models(response.json()), code, ""
            except (ValueError, json.JSONDecodeError):
                return [], code, "empty"
        return [], code, error_kind(code, response.text)

    def candidate_bases(self, row: sqlite3.Row) -> list[str]:
        provider = str(row["provider"])
        bases = list(PROVIDERS.get(provider, PROVIDERS["Generic"]).bases)
        if bases:
            step = max(1, self.settings.validation_bases)
            offset = (int(row["id"]) + int(row["attempts"] or 0) * step) % len(bases)
            bases = bases[offset:] + bases[:offset]
        values = [str(row["base_url"] or ""), *parse_json(row["alternate_bases"], []), *bases]
        return unique(normalize_base_url(base, self.settings.allow_insecure_http)
                      for base in values)[:self.settings.validation_bases]

    def _candidate_models(self, base: str, provider: str, secret: str, style: str,
                          context_models: Sequence[str]) -> tuple[list[str], list[str], int, str]:
        discovered = self.cached_models(base, secret)
        code, kind = 200, ""
        if not discovered:
            discovered, code, kind = self._collect_models(base, provider, secret, style)
            if discovered:
                self.remember_models(base, secret, discovered)
        if discovered and self.database is not None:
            with contextlib.suppress(Exception):
                self.database.learn_models(discovered, source=f"models:{urlsplit(base).hostname or ''}")
        learned: list[str] = []
        if self.database is not None:
            with contextlib.suppress(Exception):
                learned = self.database.catalog_models(self.settings.validation_models * 4)
        static = probes_for_provider(provider, self.settings.validation_models * 2)
        candidates = unique(merge_models([*context_models, *discovered, *learned])
                            + merge_models(static))
        return candidates, discovered, code, kind

    def _probe_group(self, base: str, provider: str, secret: str, style: str,
                     models: Sequence[str], parallel: int, stop_on_ok: bool) -> list[tuple[str, ProbeResult]]:
        results: list[tuple[str, ProbeResult]] = []
        if not models:
            return results
        if len(models) == 1:
            return [(models[0], self.probe(base, provider, secret, models[0], style))]
        # Один base не должен получать десятки одновременных запросов.
        nested = max(1, parallel)
        with ThreadPoolExecutor(max_workers=nested, thread_name_prefix="unseenr-probe") as pool:
            futures = {pool.submit(self.probe, base, provider, secret, model, style): model
                       for model in models}
            if stop_on_ok:
                for future in as_completed(futures):
                    model = futures[future]
                    try:
                        result = future.result()
                    except Exception:
                        result = ProbeResult("error", detail="Внутренняя ошибка probe")
                    results.append((model, result))
                    if result.kind == "ok" and arithmetic_answer_ok(result.answer):
                        self._bump("early_exits")
                        for pending in futures:
                            pending.cancel()
                        break
            else:
                for future in as_completed(futures):
                    model = futures[future]
                    try:
                        results.append((model, future.result()))
                    except Exception:
                        results.append((model, ProbeResult("error", detail="Внутренняя ошибка probe")))
        return results

    def _try_base(self, base: str, provider: str, secret: str,
                  context_models: Sequence[str]) -> dict[str, Any]:
        effective_provider = provider if provider != "Generic" else provider_for_base(base)
        if self.is_base_blocked(base):
            self._bump("base_skips")
            return {"base": base, "models": [], "kind": "ratelimit", "ratelimit": True,
                    "blocked": True, "probes": [], "denials": [],
                    "ratelimit_delay": max(1.0, self._wait_base(base))}
        style = api_style(effective_provider, base, context_models[0] if context_models else "")
        candidates, discovered, code, kind = self._candidate_models(base, effective_provider, secret, style,
                                                                    context_models)
        outcome: dict[str, Any] = {
            "base": base, "models": discovered, "kind": kind, "http": code,
            "probes": [], "denials": [], "ratelimit": kind == "ratelimit",
            "quota": kind == "quota", "transient": kind in {"transient", "redirect"},
            "discovered": discovered, "protocol": style,
            "models_denied": int(kind in {"denied", "forbidden"} and not discovered),
            "ratelimit_delay": 60.0 if kind == "ratelimit" else 0.0,
        }
        if kind == "ratelimit":
            self.throttle_base(base, 60.0)
            return outcome
        if not candidates:
            return outcome
        models = candidates[:max(1, self.settings.validation_models)]
        first_model = models[0]
        first = self.probe(base, effective_provider, secret, first_model, style)
        outcome["probes"].append((first_model, first))
        if first.kind == "ratelimit" or first.http_status == 429:
            self.throttle_base(base, first.retry_after or 60.0)
            outcome.update(kind="ratelimit", ratelimit=True, http=first.http_status or code)
            return outcome
        if first.kind == "ok" and arithmetic_answer_ok(first.answer):
            if not self.base_is_authenticating(base, effective_provider, first_model, secret, first.protocol):
                return {**outcome, "untrusted": True, "probes": [], "denials": []}
            self._bump("answered")
            outcome.update(live=True, model=first_model, result=first, proof={
                "model": first_model, "answer": first.answer,
                "endpoint": urlsplit(base).hostname or base,
                "proof": "chat_response_2_plus_2", "http_status": first.http_status,
                "protocol": first.protocol, "answered": [[first_model, first.answer]],
                "model_kind": model_kind(first_model),
                "code": fingerprint(secret)})
            return outcome
        # Явный отказ ключа/квоты/сеть/редирект: другие модели на этом base не помогут.
        if first.kind in {"denied", "forbidden", "quota", "transient", "redirect"}:
            outcome["kind"] = first.kind
            outcome["http"] = first.http_status or code
            outcome["quota"] = first.kind == "quota"
            outcome["transient"] = first.kind in {"transient", "redirect"}
            if first.kind in {"denied", "forbidden"}:
                outcome["denials"] = [{"base": base, "model": first_model, "http": first.http_status,
                                       "kind": first.kind}]
            return outcome
        # Несовместимость endpoint/модели: пробуем остальные модели параллельно.
        if models[1:]:
            outcome["probes"].extend(self._probe_group(base, effective_provider, secret, first.protocol,
                                                       models[1:], self.settings.probe_parallel,
                                                       bool(self.settings.early_exit_probes)))
        answers = [[model, item.answer] for model, item in outcome["probes"]
                   if item.kind == "ok" and arithmetic_answer_ok(item.answer)]
        if answers:
            model, item = next((m, i) for m, i in outcome["probes"]
                               if i.kind == "ok" and arithmetic_answer_ok(i.answer))
            if not self.base_is_authenticating(base, effective_provider, first_model, secret, item.protocol):
                return {**outcome, "untrusted": True, "probes": [], "denials": []}
            self._bump("answered", len(answers))
            outcome.update(live=True, model=model, result=item, proof={
                "model": model, "answer": item.answer,
                "endpoint": urlsplit(base).hostname or base,
                "proof": "chat_response_2_plus_2", "http_status": item.http_status,
                "protocol": item.protocol, "answered": answers,
                "model_kind": model_kind(model),
                "code": fingerprint(secret)})
            return outcome
        for model, item in outcome["probes"]:
            outcome["quota"] = outcome["quota"] or item.kind == "quota"
            outcome["transient"] = outcome["transient"] or item.kind in {"transient", "redirect"}
            outcome["ratelimit"] = outcome["ratelimit"] or item.kind == "ratelimit"
            if item.kind in {"denied", "forbidden"}:
                outcome["denials"].append({"base": base, "model": model, "http": item.http_status,
                                           "kind": item.kind})
        outcome["http"] = outcome["probes"][-1][1].http_status or code
        return outcome

    # --------------------------------------------------------------- decision
    def check_key(self, row: sqlite3.Row) -> CheckResult:
        provider = canonical_provider(str(row["provider"]))
        secret = self.db_secret(row)
        context_models = merge_models(parse_json(row["context_models"], []))
        bases = self.candidate_bases(row)
        self._bump("keys")
        if not bases:
            return CheckResult(RETRY, "Нет HTTPS base_url", retry_after=6 * 3600)
        if len(bases) == 1:
            outcomes = [self._try_base(bases[0], provider, secret, context_models)]
        else:
            outcomes = []
            with ThreadPoolExecutor(max_workers=min(len(bases), max(2, self.settings.validation_loop_workers * 2)),
                                    thread_name_prefix="unseenr-base") as pool:
                futures = {pool.submit(self._try_base, base, provider, secret, context_models): base
                           for base in bases}
                for future in as_completed(futures):
                    try:
                        outcome = future.result()
                    except Exception:
                        outcome = {"base": futures[future], "probes": [], "denials": [], "kind": "internal"}
                    outcomes.append(outcome)
                    if outcome.get("live"):
                        break
        return self._decision(outcomes)

    @staticmethod
    def _kind_of(outcome: dict[str, Any]) -> str:
        """Собирает худший/итоговый вид ошибки одного base."""
        probes = outcome.get("probes") or []
        kinds = [item.kind for _, item in probes if item.kind not in {"ok"}]
        if not kinds and outcome.get("kind"):
            kinds = [str(outcome["kind"])]
        for candidate in ("forbidden", "denied", "quota", "ratelimit", "redirect", "transient",
                          "protocol", "method", "badmodel", "request", "wrong_model", "empty", "wrong",
                          "internal", "error"):
            if candidate in kinds:
                return candidate
        return "error"

    def _decision(self, outcomes: Sequence[dict[str, Any]]) -> CheckResult:
        live = next((item for item in outcomes if item.get("live")), None)
        if live is not None:
            result = live["result"]
            answered = live["proof"]["answered"]
            self._bump("live")
            return CheckResult(LIVE, f"Подтверждено: {live['model']}, {result.latency_ms} мс", live["base"],
                               unique(live.get("discovered", []) + [item[0] for item in answered]),
                               live["proof"], result.latency_ms)
        completion_denials: list[dict[str, Any]] = []
        for outcome in outcomes:
            completion_denials.extend(outcome.get("denials", []))
        error_kinds = Counter(self._kind_of(outcome) for outcome in outcomes if outcome.get("probes")
                              or outcome.get("kind"))
        probe_attempts = sum(len(outcome.get("probes", [])) for outcome in outcomes)
        last_outcome = outcomes[-1] if outcomes else {}
        last_base = str(last_outcome.get("base", ""))
        last_model = ""
        for outcome in outcomes:
            if outcome.get("probes"):
                last_model = outcome["probes"][-1][0]
        evidence = {"probes": probe_attempts, "completion_denials": completion_denials[:12],
                    "models_denied": sum(int(item.get("models_denied", 0)) for item in outcomes),
                    "last_http": max((item.get("http", 0) for item in outcomes), default=0),
                    "last_base": last_base, "last_model": last_model,
                    "bases": len(outcomes), "errors": dict(error_kinds), "v": 2}
        # Приоритет: явные локальные причины; сеть и cooldown → RETRY.
        if error_kinds.get("any") and "ratelimit" in error_kinds:
            delay = max((item.get("ratelimit_delay") or 60.0) for item in outcomes)
            self._bump("retry")
            return CheckResult(RETRY, "429: cooldown базы; повтор автоматически", last_base,
                               [last_model] if last_model else [],
                               retry_after=delay, evidence=evidence)
        if any(outcome.get("transient") for outcome in outcomes):
            self._bump("retry")
            return CheckResult(RETRY, "Сеть/редирект/5xx: временная причина; повтор", last_base,
                               [last_model] if last_model else [],
                               retry_after=self.settings.retry_min * 60, evidence=evidence)
        if any(outcome.get("quota") for outcome in outcomes):
            self._bump("quota")
            return CheckResult(QUOTA, "Квота/баланс/лимит", last_base,
                               [last_model] if last_model else [], retry_after=self._retry_for("quota"),
                               evidence=evidence)
        if completion_denials:
            kinds = {item["kind"] for item in completion_denials if item.get("kind")}
            code = max(item["http"] for item in completion_denials)
            last = completion_denials[-1]
            if kinds == {"forbidden"}:
                self._bump("retry")
                return CheckResult(RETRY, f"403 Forbidden (регион/IP/политика): HTTP {code}; ключ не подтверждён",
                                   last["base"], [last["model"]], retry_after=self._retry_for("forbidden"),
                                   evidence=evidence)
            self._bump("dead")
            return CheckResult(DEAD, f"Completion отклонён провайдером: HTTP {code}",
                               str(last["base"]), [str(last["model"])], evidence=evidence)
        # Модель не совместима (404/405/400) или ответ не подтвердил 4 — RETRY.
        worst = next((name for name in ("protocol", "method", "badmodel", "request", "wrong_model",
                                       "empty", "wrong") if error_kinds.get(name)), "")
        if worst:
            policy = error_policy(worst)
            self._bump("retry")
            return CheckResult(RETRY, f"{worst}: {policy['action']}", last_base,
                               [last_model] if last_model else [], retry_after=self._retry_for(worst),
                               evidence=evidence)
        self._bump("retry")
        return CheckResult(RETRY, "Недостаточно данных: ни одна модель не ответила 4", last_base,
                           [last_model] if last_model else [], retry_after=self.settings.retry_min * 60,
                           evidence=evidence)

    def _retry_for(self, kind: str) -> float:
        return float(error_policy(kind).get("retry", 1800))

    def process(self, row: sqlite3.Row, database: "Database") -> CheckResult:
        try:
            result = self.check_key(row)
        except Exception as exc:
            LOG.exception("Ошибка проверки key_id=%s", row["id"])
            result = CheckResult(RETRY, f"Внутренняя ошибка: {type(exc).__name__}", retry_after=600,
                                 evidence={"kind": "internal", "error": type(exc).__name__})
        database.record_check(int(row["id"]), result.status, result.detail, result.base_url,
                              result.models, result.proof, result.latency_ms, result.retry_after,
                              result.evidence)
        return result


# ---------------------------------------------------------------------------
# SQLite persistence
# ---------------------------------------------------------------------------
class Database:
    SCHEMA_VERSION = 2

    def __init__(self, path: Path, storage: Optional[SecureStorage] = None):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.lock = threading.RLock()
        self.storage = storage
        self._stat_cache: dict[str, tuple[float, Any]] = {}
        self._cache_lock = threading.Lock()
        self.conn = sqlite3.connect(str(self.path), timeout=20, check_same_thread=False)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA synchronous=NORMAL")
        self.conn.execute("PRAGMA foreign_keys=ON")
        self.conn.execute("PRAGMA busy_timeout=15000")
        self.migrate()
        self.encrypt_plaintext()

    def migrate(self) -> None:
        with self.lock:
            self.conn.executescript("""
            CREATE TABLE IF NOT EXISTS keys (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                fingerprint TEXT NOT NULL UNIQUE,
                provider TEXT NOT NULL,
                secret TEXT NOT NULL,
                base_url TEXT NOT NULL DEFAULT '',
                alternate_bases TEXT NOT NULL DEFAULT '[]',
                context_models TEXT NOT NULL DEFAULT '[]',
                discovered_models TEXT NOT NULL DEFAULT '[]',
                status TEXT NOT NULL DEFAULT 'NEW',
                score INTEGER NOT NULL DEFAULT 0,
                latency_ms INTEGER,
                proof_json TEXT NOT NULL DEFAULT '',
                detail TEXT NOT NULL DEFAULT '',
                attempts INTEGER NOT NULL DEFAULT 0,
                success_count INTEGER NOT NULL DEFAULT 0,
                failure_count INTEGER NOT NULL DEFAULT 0,
                found_at REAL NOT NULL,
                checked_at REAL,
                next_check_at REAL NOT NULL DEFAULT 0,
                claimed_at REAL,
                updated_at REAL NOT NULL,
                CHECK(status IN ('NEW','CHECKING','LIVE','RETRY','QUOTA','DEAD'))
            );
            CREATE INDEX IF NOT EXISTS idx_unseenr_queue ON keys(status,next_check_at,found_at);
            CREATE INDEX IF NOT EXISTS idx_unseenr_live ON keys(status,score DESC,latency_ms);
            CREATE TABLE IF NOT EXISTS sources (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                key_id INTEGER NOT NULL REFERENCES keys(id) ON DELETE CASCADE,
                source TEXT NOT NULL, source_url TEXT NOT NULL, found_at REAL NOT NULL,
                UNIQUE(key_id,source,source_url)
            );
            CREATE TABLE IF NOT EXISTS seen (identity TEXT PRIMARY KEY, seen_at REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS query_stats (
                query TEXT PRIMARY KEY, runs INTEGER NOT NULL DEFAULT 0,
                candidates INTEGER NOT NULL DEFAULT 0, errors INTEGER NOT NULL DEFAULT 0,
                last_run REAL, last_error TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS kv (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS schema_meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS audit (
                id INTEGER PRIMARY KEY AUTOINCREMENT, created_at REAL NOT NULL,
                actor INTEGER NOT NULL DEFAULT 0, event TEXT NOT NULL, detail TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS check_history (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                key_id INTEGER NOT NULL REFERENCES keys(id) ON DELETE CASCADE,
                checked_at REAL NOT NULL, status TEXT NOT NULL, provider TEXT NOT NULL,
                base_url TEXT NOT NULL, model TEXT NOT NULL DEFAULT '', latency_ms INTEGER,
                detail TEXT NOT NULL DEFAULT '', evidence_json TEXT NOT NULL DEFAULT '{}'
            );
            CREATE INDEX IF NOT EXISTS idx_unseenr_history ON check_history(key_id,checked_at DESC);
            CREATE TABLE IF NOT EXISTS model_catalog (
                model TEXT PRIMARY KEY,
                family TEXT NOT NULL DEFAULT '',
                kind TEXT NOT NULL DEFAULT 'text',
                first_seen REAL NOT NULL,
                last_seen REAL NOT NULL,
                seen_count INTEGER NOT NULL DEFAULT 0,
                source TEXT NOT NULL DEFAULT ''
            );
            CREATE INDEX IF NOT EXISTS idx_unseenr_models ON model_catalog(last_seen DESC, seen_count DESC);
            CREATE TABLE IF NOT EXISTS notify_log (
                key_id INTEGER NOT NULL,
                sent_at REAL NOT NULL,
                PRIMARY KEY(key_id, sent_at)
            );
            """)
            history_columns = {row[1] for row in self.conn.execute("PRAGMA table_info(check_history)")}
            if "evidence_json" not in history_columns:
                self.conn.execute("ALTER TABLE check_history ADD COLUMN evidence_json TEXT NOT NULL DEFAULT '{}'")
            self.conn.execute("INSERT OR REPLACE INTO schema_meta(key,value) VALUES('schema_version',?)",
                              (str(self.SCHEMA_VERSION),))
            self.conn.commit()

    def close(self) -> None:
        with self.lock:
            with contextlib.suppress(Exception):
                self.conn.close()

    def execute(self, sql: str, params: Sequence[Any] = ()) -> sqlite3.Cursor:
        with self.lock:
            cursor = self.conn.execute(sql, tuple(params))
            self.conn.commit()
            return cursor

    def query(self, sql: str, params: Sequence[Any] = ()) -> list[sqlite3.Row]:
        with self.lock:
            return self.conn.execute(sql, tuple(params)).fetchall()

    def one(self, sql: str, params: Sequence[Any] = ()) -> Optional[sqlite3.Row]:
        rows = self.query(sql, params)
        return rows[0] if rows else None

    def reveal_secret(self, value: str) -> str:
        if not SecureStorage.is_encrypted(value):
            return value
        if self.storage is None:
            raise ValueError("Нет ключа для расшифровки секрета")
        return self.storage.decrypt(value)

    def key_secret(self, row: sqlite3.Row) -> str:
        return self.reveal_secret(str(row["secret"] or ""))

    def encrypt_plaintext(self) -> int:
        if self.storage is None:
            return 0
        changed = 0
        with self.lock:
            for row in self.conn.execute("SELECT id,secret FROM keys").fetchall():
                if row["secret"] and not SecureStorage.is_encrypted(row["secret"]):
                    self.conn.execute("UPDATE keys SET secret=? WHERE id=?",
                                      (self.storage.encrypt(row["secret"]), row["id"]))
                    changed += 1
            self.conn.commit()
        return changed

    def kv_get(self, key: str, default: str = "") -> str:
        row = self.one("SELECT value FROM kv WHERE key=?", (key,))
        return str(row["value"]) if row else default

    def kv_set(self, key: str, value: Any) -> None:
        self.execute("INSERT INTO kv(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                     (key, str(value)))

    def setting_int(self, key: str, default: int, low: int, high: int) -> int:
        try:
            return max(low, min(high, int(self.kv_get(key, str(default)))))
        except ValueError:
            return default

    def audit(self, event: str, detail: str = "", actor: int = 0) -> None:
        clean = RedactingFilter.TOKEN_RE.sub("[СЕКРЕТ СКРЫТ]", detail)
        for token in (CFG.bot_token, CFG.master_key, *CFG.gh_tokens):
            if token:
                clean = clean.replace(token, "[СЕКРЕТ СКРЫТ]")
        self.execute("INSERT INTO audit(created_at,actor,event,detail) VALUES(?,?,?,?)",
                     (time.time(), actor, event[:120], clean[:1800]))

    def add_candidates(self, candidates: Sequence[Candidate]) -> tuple[int, int]:
        new_count = duplicate_count = 0
        now = time.time()
        with self.lock:
            for item in candidates:
                # 2.1: фокус на Generic. Именитый провайдер не должен сужать
                # перебор base/protocol: canonical_provider оставляем, если он
                # уже определён по host, но предпочтение — авто-режиму.
                provider = canonical_provider(item.provider)
                if CFG.generic_bias and provider != "Generic" and item.base_url:
                    host = (urlsplit(item.base_url).hostname or "").lower()
                    spec = PROVIDERS.get(provider)
                    if spec is not None and not any(marker in host for marker in spec.hosts):
                        provider = "Generic"
                existing = self.conn.execute("SELECT * FROM keys WHERE fingerprint=?",
                                             (fingerprint(item.secret),)).fetchone()
                if existing is None:
                    stored = self.storage.encrypt(item.secret) if self.storage else item.secret
                    cursor = self.conn.execute(
                        "INSERT INTO keys(fingerprint,provider,secret,base_url,context_models,found_at,updated_at) "
                        "VALUES(?,?,?,?,?,?,?)",
                        (fingerprint(item.secret), provider, stored, item.base_url,
                         safe_json(merge_models([item.context_model])), now, now))
                    key_id = int(cursor.lastrowid)
                    new_count += 1
                else:
                    key_id = int(existing["id"])
                    alternate = set(parse_json(existing["alternate_bases"], []))
                    if item.base_url and item.base_url != existing["base_url"]:
                        alternate.add(item.base_url)
                    models = merge_models([*parse_json(existing["context_models"], []), item.context_model])
                    self.conn.execute("UPDATE keys SET alternate_bases=?,context_models=?,base_url=?,updated_at=? WHERE id=?",
                                      (safe_json(sorted(alternate)[:16]), safe_json(models),
                                       existing["base_url"] or item.base_url, now, key_id))
                    duplicate_count += 1
                if item.source or item.source_url:
                    self.conn.execute("INSERT OR IGNORE INTO sources(key_id,source,source_url,found_at) VALUES(?,?,?,?)",
                                      (key_id, item.source[:200], item.source_url[:2000], now))
            self.conn.commit()
        return new_count, duplicate_count

    def get_key(self, key_id: int) -> Optional[sqlite3.Row]:
        return self.one("SELECT * FROM keys WHERE id=?", (key_id,))

    def ready_count(self) -> int:
        return int(self.one("SELECT COUNT(*) AS n FROM keys WHERE status IN ('NEW','RETRY','QUOTA','LIVE') "
                            "AND next_check_at<=?", (time.time(),))["n"])

    def claim_batch(self, limit: int) -> list[sqlite3.Row]:
        now = time.time()
        with self.lock:
            self.conn.execute("BEGIN IMMEDIATE")
            rows = self.conn.execute(
                "SELECT * FROM keys WHERE status IN ('NEW','RETRY','QUOTA','LIVE') AND next_check_at<=? "
                "ORDER BY CASE status WHEN 'NEW' THEN 0 WHEN 'RETRY' THEN 1 WHEN 'QUOTA' THEN 2 ELSE 3 END,"
                "CASE WHEN status='LIVE' THEN checked_at ELSE found_at END ASC LIMIT ?",
                (now, max(1, min(limit, 200)))).fetchall()
            ids = [int(row["id"]) for row in rows]
            if ids:
                self.conn.execute(f"UPDATE keys SET status='CHECKING',claimed_at=?,updated_at=? "
                                  f"WHERE id IN ({','.join('?' * len(ids))})", (now, now, *ids))
            self.conn.commit()
            return rows

    def claim_batch_fair(self, limit: int, quotas: Optional[dict[str, int]] = None) -> list[sqlite3.Row]:
        """2.0: квота на каждый статус — LIVE-перепроверки не тонут в бэклоге NEW."""
        quotas = quotas or {"NEW": 16, "RETRY": 8, "QUOTA": 4, "LIVE": 4}
        now = time.time()
        limit = max(1, min(limit, 200))
        with self.lock:
            self.conn.execute("BEGIN IMMEDIATE")
            picked: list[sqlite3.Row] = []
            seen_ids: set[int] = set()
            for status in ("NEW", "RETRY", "QUOTA", "LIVE"):
                quota = max(1, min(int(quotas.get(status, 4)), limit))
                for row in self.conn.execute(
                        "SELECT * FROM keys WHERE status=? AND next_check_at<=? "
                        "ORDER BY next_check_at ASC,id ASC LIMIT ?", (status, now, quota)).fetchall():
                    seen_ids.add(int(row["id"]))
                    picked.append(row)
            if len(picked) < limit:
                for row in self.conn.execute(
                        "SELECT * FROM keys WHERE status IN ('NEW','RETRY','QUOTA','LIVE') "
                        "AND next_check_at<=? ORDER BY next_check_at ASC,id ASC LIMIT ?",
                        (now, limit * 2)).fetchall():
                    if len(picked) >= limit:
                        break
                    if int(row["id"]) in seen_ids:
                        continue
                    seen_ids.add(int(row["id"]))
                    picked.append(row)
            picked = picked[:limit]
            ids = [int(row["id"]) for row in picked]
            if ids:
                self.conn.execute(f"UPDATE keys SET status='CHECKING',claimed_at=?,updated_at=? "
                                  f"WHERE id IN ({','.join('?' * len(ids))})", (now, now, *ids))
            self.conn.commit()
            return picked

    def requeue_stale_claims(self, stale_seconds: int = 900) -> int:
        cursor = self.execute(
            "UPDATE keys SET status='RETRY',next_check_at=?,claimed_at=NULL,"
            "detail='Проверка прервана; возвращена в очередь',updated_at=? "
            "WHERE status='CHECKING' AND claimed_at<?",
            (time.time() + 5, time.time(), time.time() - stale_seconds))
        return max(0, cursor.rowcount)

    def record_check(self, key_id: int, status: str, detail: str, base_url: str,
                     discovered_models: Sequence[str] = (), proof: Optional[dict[str, Any]] = None,
                     latency_ms: Optional[int] = None, retry_after: Optional[float] = None,
                     evidence: Optional[dict[str, Any]] = None) -> None:
        if status not in {LIVE, RETRY, QUOTA, DEAD}:
            raise ValueError("Недопустимый финальный статус")
        proof = proof or {}
        if status == LIVE:
            answered = proof.get("answered")
            valid_answers = [item for item in answered if isinstance(item, (list, tuple)) and len(item) >= 2
                             and is_target_model(str(item[0])) and arithmetic_answer_ok(str(item[1]))] \
                if isinstance(answered, list) else []
            if (not is_target_model(str(proof.get("model", "")))
                    or not arithmetic_answer_ok(str(proof.get("answer", ""))) or not valid_answers):
                raise ValueError("LIVE без действительного доказательства запрещён")
            if not latency_ms or latency_ms <= 0:
                raise ValueError("LIVE требует положительное время ответа")
        else:
            proof, latency_ms = {}, None
        delay = retry_after if retry_after is not None else (
            CFG.live_recheck_min * 60 if status == LIVE else 4 * 3600 if status == QUOTA
            else CFG.retry_min * 60 if status == RETRY else 30 * 86400)
        now = time.time()
        delay = max(10.0, min(float(delay), 45 * 86400.0))
        if status == LIVE:
            delay = max(60.0, min(delay, float(CFG.live_recheck_min * 60)))
        elif status in {RETRY, QUOTA}:
            delay = min(delay, float(CFG.max_retry_after))
        clean_detail = RedactingFilter.TOKEN_RE.sub("[СЕКРЕТ СКРЫТ]", detail)[:1800]
        with self.lock:
            row = self.conn.execute("SELECT context_models FROM keys WHERE id=?", (key_id,)).fetchone()
            if row is None:
                return
            models = merge_models([*parse_json(row["context_models"], []), *discovered_models])
            score = max(0, 110 - model_rank(str(proof.get("model", "")))[0]) if status == LIVE else 0
            self.conn.execute(
                "UPDATE keys SET status=?,detail=?,base_url=?,discovered_models=?,proof_json=?,latency_ms=?,score=?,"
                "attempts=attempts+1,success_count=success_count+?,failure_count=failure_count+?,checked_at=?,"
                "next_check_at=?,claimed_at=NULL,updated_at=? WHERE id=?",
                (status, clean_detail, base_url, safe_json(models), safe_json(proof) if proof else "",
                 latency_ms, score, int(status == LIVE), int(status != LIVE), now, now + delay, now, key_id))
            self.conn.execute(
                "INSERT INTO check_history(key_id,checked_at,status,provider,base_url,model,latency_ms,detail,evidence_json) "
                "SELECT id,?,status,provider,?,?,?,?,? FROM keys WHERE id=?",
                (now, base_url, str(proof.get("model", "")), latency_ms, clean_detail,
                 safe_json(evidence or {}), key_id))
            self.conn.commit()
            self._stat_cache.clear()

    def status_counts(self) -> dict[str, int]:
        counts = {status: 0 for status in STATUSES}
        for row in self.query("SELECT status,COUNT(*) AS n FROM keys GROUP BY status"):
            counts[str(row["status"])] = int(row["n"])
        return counts

    def provider_counts(self) -> list[sqlite3.Row]:
        return self.query("SELECT provider,COUNT(*) AS n,MIN(latency_ms) AS best FROM keys "
                          "WHERE status='LIVE' GROUP BY provider ORDER BY n DESC,provider")

    def live_rows(self, limit: int = 2000, offset: int = 0) -> list[sqlite3.Row]:
        return self.query("SELECT * FROM keys WHERE status='LIVE' AND proof_json<>'' "
                          "ORDER BY score DESC,latency_ms ASC,id ASC LIMIT ? OFFSET ?",
                          (max(1, min(limit, 5000)), max(0, offset)))

    def live_count(self) -> int:
        return int(self.one("SELECT COUNT(*) AS n FROM keys WHERE status='LIVE' AND proof_json<>''")["n"])

    def rows_by_status(self, status: str, limit: int = 5, offset: int = 0) -> list[sqlite3.Row]:
        if status not in STATUSES:
            return []
        return self.query("SELECT * FROM keys WHERE status=? ORDER BY "
                          "CASE WHEN status='LIVE' THEN score ELSE attempts END DESC,id DESC LIMIT ? OFFSET ?",
                          (status, max(1, min(limit, 50)), max(0, offset)))

    def set_recheck(self, key_id: Optional[int] = None) -> int:
        if key_id is None:
            cursor = self.execute("UPDATE keys SET next_check_at=0,updated_at=? WHERE status IN ('LIVE','QUOTA','RETRY')",
                                  (time.time(),))
        else:
            cursor = self.execute("UPDATE keys SET next_check_at=0,updated_at=? WHERE id=? AND status<>'CHECKING'",
                                  (time.time(), key_id))
        return max(0, cursor.rowcount)

    def set_recheck_status(self, status: str) -> int:
        if status not in {NEW, RETRY, QUOTA}:
            return 0
        return max(0, self.execute("UPDATE keys SET next_check_at=0,updated_at=? WHERE status=?",
                                   (time.time(), status)).rowcount)

    def delete_key(self, key_id: int) -> bool:
        return bool(max(0, self.execute("DELETE FROM keys WHERE id=? AND status<>'CHECKING'", (key_id,)).rowcount))

    def purge_status(self, status: str) -> int:
        if status not in {NEW, DEAD, RETRY, QUOTA}:
            return 0
        return max(0, self.execute("DELETE FROM keys WHERE status=?", (status,)).rowcount)

    def purge_dead(self) -> int:
        return max(0, self.execute("DELETE FROM keys WHERE status IN ('DEAD','RETRY','QUOTA')").rowcount)

    def purge_all(self) -> int:
        with self.lock:
            count = int(self.conn.execute("SELECT COUNT(*) FROM keys").fetchone()[0])
            self.conn.execute("DELETE FROM keys")
            self.conn.execute("DELETE FROM seen")
            self.conn.execute("DELETE FROM query_stats")
            self.conn.commit()
            return count

    def cleanup(self, retention_days: int) -> dict[str, int]:
        cutoff = time.time() - max(3, min(4, retention_days)) * 86400
        with self.lock:
            removed = self.conn.execute("DELETE FROM keys WHERE status IN ('DEAD','RETRY','QUOTA') "
                                        "AND COALESCE(checked_at,found_at)<?", (cutoff,)).rowcount
            stale = self.conn.execute("UPDATE keys SET status='RETRY',proof_json='',latency_ms=NULL,score=0,"
                                      "next_check_at=?,detail='Доказательство устарело' WHERE status='LIVE' AND checked_at<?",
                                      (time.time(), cutoff)).rowcount
            seen = self.conn.execute("DELETE FROM seen WHERE seen_at<?", (cutoff,)).rowcount
            history = self.conn.execute("DELETE FROM check_history WHERE checked_at<?", (cutoff,)).rowcount
            audit = self.conn.execute("DELETE FROM audit WHERE created_at<?", (time.time() - 30 * 86400,)).rowcount
            self.conn.commit()
        return {"keys": max(0, removed), "stale_live": max(0, stale), "seen": max(0, seen),
                "history": max(0, history), "audit": max(0, audit)}

    def mark_seen(self, identities: Sequence[str]) -> int:
        with self.lock:
            before = self.conn.total_changes
            self.conn.executemany("INSERT OR IGNORE INTO seen(identity,seen_at) VALUES(?,?)",
                                  ((item, time.time()) for item in identities))
            self.conn.commit()
            return self.conn.total_changes - before

    def filter_unseen(self, identities: Sequence[str]) -> list[str]:
        """2.0: один запрос на пачку вместо N запросов — важно для больших файлов."""
        unique_items = list(dict.fromkeys(item for item in identities if item))
        result: list[str] = []
        with self.lock:
            for start in range(0, len(unique_items), 400):
                chunk = unique_items[start:start + 400]
                placeholders = ",".join("?" * len(chunk))
                known = {str(row[0]) for row in self.conn.execute(
                    f"SELECT identity FROM seen WHERE identity IN ({placeholders})", chunk)}
                result.extend(item for item in chunk if item not in known)
        return result

    def learn_models(self, models: Sequence[str], source: str = "") -> int:
        """2.1: каталог реально встреченных моделей (не только статический список)."""
        now = time.time()
        added = 0
        with self.lock:
            for model in dict.fromkeys(str(m).strip() for m in models if str(m).strip()):
                if not is_target_model(model):
                    continue
                family = (model_family(model) or media_spec(model)).family if (model_family(model) or media_spec(model)) else ""
                kind = model_kind(model) or "text"
                cursor = self.conn.execute(
                    "INSERT INTO model_catalog(model,family,kind,first_seen,last_seen,seen_count,source) "
                    "VALUES(?,?,?,?,?,1,?) ON CONFLICT(model) DO UPDATE SET "
                    "last_seen=excluded.last_seen,seen_count=seen_count+1,source=excluded.source",
                    (model, family, kind, now, now, source[:80]))
                added += 1 if cursor.rowcount else 0
            self.conn.commit()
        return added

    def catalog_models(self, limit: int = 24, kind: str = "", fresh_only: bool = False) -> list[str]:
        """Модели из каталога: свежие и часто встречающиеся — вперёд."""
        cutoff = time.time() - max(1, CFG.fresh_window_days) * 86400 if fresh_only else 0.0
        sql = ("SELECT model FROM model_catalog WHERE last_seen>=? "
               + ("AND kind=? " if kind else "")
               + "ORDER BY seen_count DESC,last_seen DESC LIMIT ?")
        params: list[Any] = [cutoff]
        if kind:
            params.append(kind)
        params.append(max(1, min(limit, 200)))
        return [str(row["model"]) for row in self.query(sql, params)]

    def catalog_stats(self) -> dict[str, int]:
        rows = self.query("SELECT kind,COUNT(*) AS n FROM model_catalog GROUP BY kind")
        result = {str(row["kind"]): int(row["n"]) for row in rows}
        result["total"] = sum(result.values())
        return result

    def notify_once(self, key_id: int, window_min: int = 60) -> bool:
        """Анти-спам: один и тот же ключ не уведомляется чаще окна."""
        now = time.time()
        with self.lock:
            recent = self.conn.execute(
                "SELECT 1 FROM notify_log WHERE key_id=? AND sent_at>? LIMIT 1",
                (key_id, now - max(1, window_min) * 60)).fetchone()
            if recent:
                return False
            self.conn.execute("INSERT OR REPLACE INTO notify_log(key_id,sent_at) VALUES(?,?)", (key_id, now))
            self.conn.execute("DELETE FROM notify_log WHERE sent_at<?", (now - 7 * 86400,))
            self.conn.commit()
        return True

    def query_result(self, query_text: str, candidates: int, error: str = "") -> None:
        self.execute("INSERT INTO query_stats(query,runs,candidates,errors,last_run,last_error) VALUES(?,1,?,?,?,?) "
                     "ON CONFLICT(query) DO UPDATE SET runs=runs+1,candidates=candidates+excluded.candidates,"
                     "errors=errors+excluded.errors,last_run=excluded.last_run,last_error=excluded.last_error",
                     (query_text, max(0, candidates), int(bool(error)), time.time(), error[:800]))

    def weighted_queries(self, size: int) -> list[str]:
        offset = self.setting_int("query_cursor", 0, 0, 10**9)
        stats = {row["query"]: row for row in self.query("SELECT * FROM query_stats")}
        ordered = []
        for index, query_text in enumerate(SEARCH_QUERY_SPECS):
            row = stats.get(query_text)
            weight = min(12, 1 + int(row["candidates"]) // 2) / (1 + int(row["errors"])) \
                if row and int(row["runs"]) >= 2 else 2.0
            ordered.append((index, query_text, weight))
        wrapped = ordered[offset % len(ordered):] + ordered[:offset % len(ordered)]
        expanded = [item for item in wrapped for _ in range(max(1, int(item[2])))]
        picked = []
        for _, query_text, _ in expanded:
            if query_text not in picked:
                picked.append(query_text)
            if len(picked) >= size:
                break
        self.kv_set("query_cursor", (offset + size) % len(ordered))
        return picked

    def audit_rows(self, limit: int = 12) -> list[sqlite3.Row]:
        return self.query("SELECT * FROM audit ORDER BY id DESC LIMIT ?", (max(1, min(limit, 50)),))

    def db_stats(self) -> dict[str, int]:
        return {name: int(self.one(f"SELECT COUNT(*) AS n FROM {name}")["n"])
                for name in ("keys", "sources", "seen", "query_stats", "audit", "check_history")}

    def schema_version(self) -> int:
        row = self.one("SELECT value FROM schema_meta WHERE key='schema_version'")
        return int(row["value"]) if row else 0

    def integrity_check(self) -> str:
        try:
            rows = self.query("PRAGMA integrity_check")
            return "ok" if len(rows) == 1 and str(rows[0][0]).lower() == "ok" else "; ".join(str(row[0]) for row in rows[:3])
        except sqlite3.Error as exc:
            return f"error: {type(exc).__name__}"

    def backup(self, target: Optional[Path] = None) -> Path:
        target = Path(target) if target else self.path.with_name(self.path.name + ".bak")
        target.parent.mkdir(parents=True, exist_ok=True)
        with self.lock:
            destination = sqlite3.connect(str(target))
            try:
                self.conn.backup(destination)
                check = destination.execute("PRAGMA integrity_check").fetchone()[0]
            finally:
                destination.close()
        if str(check).lower() != "ok":
            raise sqlite3.DatabaseError(f"backup integrity: {check}")
        return target


def valid_proof(row: sqlite3.Row) -> Optional[dict[str, Any]]:
    if row["status"] != LIVE or not row["latency_ms"]:
        return None
    proof = parse_json(row["proof_json"], {})
    model = str(proof.get("model", "")) if isinstance(proof, dict) else ""
    if not isinstance(proof, dict) or not model_authentic(model):
        return None
    if not is_target_model(model):
        return None
    return proof if arithmetic_answer_ok(str(proof.get("answer", ""))) else None


def answered_models(proof: Optional[dict[str, Any]]) -> list[list[str]]:
    """Только реальные ответы 4; /models сюда не попадает."""
    if not isinstance(proof, dict):
        return []
    result = []
    for item in proof.get("answered", []) if isinstance(proof.get("answered"), list) else []:
        if isinstance(item, (list, tuple)) and len(item) >= 2:
            model, answer = str(item[0]), str(item[1])
            if is_target_model(model) and arithmetic_answer_ok(answer):
                result.append([model, answer_excerpt(answer, 120)])
    if not result and is_target_model(str(proof.get("model", ""))) and arithmetic_answer_ok(str(proof.get("answer", ""))):
        result.append([str(proof["model"]), answer_excerpt(str(proof["answer"]), 120)])
    unique_result = []
    seen = set()
    for model, answer in result:
        if model not in seen:
            seen.add(model)
            unique_result.append([model, answer])
    return unique_result


def row_models(row: sqlite3.Row, proof: Optional[dict[str, Any]] = None) -> list[str]:
    return merge_models([*parse_json(row["discovered_models"], []), *parse_json(row["context_models"], []),
                         str(proof.get("model", "")) if proof else ""])


KIND_ICON = {"text": "💬", "image": "🖼", "video": "🎬", "tts": "🔊"}


def short_github(url: str, limit: int = 60) -> str:
    """Компактная GitHub-ссылка: owner/repo/file без шума."""
    if not url:
        return ""
    parsed = urlsplit(url)
    if parsed.netloc.lower() not in {"github.com", "www.github.com", "raw.githubusercontent.com"}:
        compact = (parsed.netloc + parsed.path).strip("/")
        return compact[:limit] or url[:limit]
    path = parsed.path.strip("/")
    parts = path.split("/")
    if len(parts) >= 4:
        return f"{parts[0]}/{parts[1]}/…/{parts[-1]}"
    return path[:limit] or url[:limit]


def error_reason(detail: str) -> tuple[str, str]:
    """Текст причины и решение по detail статуса (из реестра ошибок)."""
    low = (detail or "").lower()
    for kind in ("forbidden", "denied", "quota", "ratelimit", "redirect", "transient",
                 "protocol", "method", "badmodel", "request", "empty", "wrong", "wrong_model"):
        if kind in low:
            policy = error_policy(kind)
            return kind, str(policy["action"])
    if "4" in detail and ("подтвержд" in low or "подтверждён" in low):
        return "", ""
    if "квот" in low or "баланс" in low:
        return "quota", str(error_policy("quota")["action"])
    if "сет" in low or "сетев" in low:
        return "transient", str(error_policy("transient")["action"])
    return "", ""


def format_key_card(row: sqlite3.Row, database: Database, reveal: bool = True,
                    source: Optional[sqlite3.Row] = None) -> str:
    """Компактная Telegram-карточка: тип модели, доказательство, причина, источник."""
    proof = valid_proof(row)
    answered = answered_models(proof)
    discovered = merge_models(parse_json(row["discovered_models"], []))
    context = merge_models(parse_json(row["context_models"], []))
    secret = database.key_secret(row) if reveal else mask_secret(database.key_secret(row))
    status = str(row["status"])
    status_icon = {LIVE: "✅", QUOTA: "💳", DEAD: "❌", RETRY: "🔁", CHECKING: "⚙️", NEW: "🆕"}.get(status, "🗂")
    lines = [f"{status_icon} <b>{html.escape(provider_label(str(row['provider']), str(row['base_url'])))}</b> "
             f"<code>#{row['id']}</code> · <b>{html.escape(status)}</b>",
             f"<code>{html.escape(secret)}</code>",
             f"🌐 <code>{html.escape(str(row['base_url'] or '—'))}</code>"]
    detail = str(row["detail"] or "—")
    reason, fix = error_reason(detail)
    if reason:
        lines.append(f"⚠️ <b>{html.escape(reason)}</b>: {html.escape(detail[:220])}")
        if fix:
            lines.append(f"💡 {html.escape(fix)}")
    else:
        lines.append(f"💬 {html.escape(detail[:220])}")
    if proof:
        protocol = html.escape(str(proof.get("protocol") or "auto"))
        lines.append(f"⚡ <b>{row['latency_ms']} мс</b> · <code>{protocol}</code>")
    if answered:
        kinds = {item[0]: model_kind(item[0]) for item in answered}
        lines.extend(["", f"💬 <b>Ответили · {len(answered)}</b>"])
        lines.extend(f"{KIND_ICON.get(kinds.get(model, 'text'), '💬')} <code>{html.escape(model)}</code> "
                     f"→ <b>{html.escape(answer)}</b>" for model, answer in answered[:10])
        if len(answered) > 10:
            lines.append(f"…и ещё {len(answered) - 10}")
    if discovered:
        lines.extend(["", f"🧠 <b>Обнаружены · {len(discovered)}</b>"])
        lines.extend(f"{KIND_ICON.get(model_kind(model), '💬')} <code>{html.escape(model)}</code>"
                     for model in discovered[:8])
        if len(discovered) > 8:
            lines.append(f"…и ещё {len(discovered) - 8}")
    if context:
        lines.extend(["", f"🧩 <b>Из контекста</b>: <code>{html.escape(', '.join(context[:8]))}</code>"])
    if source and source["source_url"]:
        url = str(source["source_url"])
        lines.extend(["", f"🔗 <b>{html.escape(str(source['source']))}</b> · "
                      f"<code>{html.escape(short_github(url))}</code>"])
    lines.extend(["", f"🕐 {relative_time(row['found_at'])} · 🔄 {row['attempts']} проверок"])
    return "\n".join(lines)
def export_live_text(database: Database) -> tuple[str, int]:
    rows = [(row, proof) for row in database.live_rows(5000) if (proof := valid_proof(row)) is not None]
    providers = Counter(str(row["provider"]) for row, _ in rows)
    lines = [f"# {APP_NAME} {APP_VERSION} · LIVE: {len(rows)} · {utc_iso()}"]
    if providers:
        lines.append("# Провайдеры: " + ", ".join(f"{name}×{count}" for name, count in providers.most_common()))
    lines.append("")
    for number, (row, proof) in enumerate(rows, 1):
        answered = answered_models(proof)
        lines.extend([
            f"[{number}] {provider_label(str(row['provider']), str(row['base_url']))}",
            f"API: {database.key_secret(row)}", f"BASE: {row['base_url'] or '-'}",
            f"MODEL: {proof['model']} | {row['latency_ms']} мс | {proof.get('protocol', 'auto')} | ответ: {answer_excerpt(str(proof['answer']), 100)}",
            "ANSWERED: " + ("; ".join(f"{model}={answer}" for model, answer in answered) or "-"),
            f"MODELS: {', '.join(row_models(row, proof)) or '-'}",
            f"FOUND: {utc_iso(row['found_at'])} · CHECKED: {utc_iso(row['checked_at'])}", "",
        ])
    if not rows:
        lines.append("Подтверждённых LIVE-ключей пока нет.")
    return "\n".join(lines).rstrip() + "\n", len(rows)


def export_live_file(database: Database) -> tuple[Path, int]:
    text, count = export_live_text(database)
    path = database.path.parent / "unseenr_live_keys.txt"
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(text, encoding="utf-8")
    with contextlib.suppress(OSError):
        temporary.chmod(0o600)
    temporary.replace(path)
    return path, count


# ---------------------------------------------------------------------------
# Discovery: GitHub and grep.app
# ---------------------------------------------------------------------------
class GitHubTokens:
    def __init__(self, tokens: Sequence[str], delay: float):
        self.tokens = tuple(tokens)
        self.delay = delay
        self.lock = threading.Lock()
        self.index = 0
        self.next_use = [0.0] * len(tokens)
        self.disabled: set[int] = set()

    def acquire(self, stop: threading.Event) -> Optional[tuple[int, str]]:
        if not self.tokens:
            return None
        while not stop.is_set():
            with self.lock:
                for step in range(len(self.tokens)):
                    index = (self.index + step) % len(self.tokens)
                    if index in self.disabled:
                        continue
                    wait = self.next_use[index] - time.monotonic()
                    if wait <= 0:
                        if self.delay > 0:
                            self.next_use[index] = time.monotonic() + self.delay
                        self.index = (index + 1) % len(self.tokens)
                        return index, self.tokens[index]
                waits = [value - time.monotonic() for index, value in enumerate(self.next_use)
                         if index not in self.disabled]
                delay = max(0.05, min(waits)) if waits else 5.0
            stop.wait(min(delay, 2.0))
        return None

    def penalize(self, index: int, seconds: float, disable: bool = False) -> None:
        with self.lock:
            if disable:
                self.disabled.add(index)
            self.next_use[index] = max(self.next_use[index], time.monotonic() + max(1.0, seconds))

    def status(self) -> dict[str, int]:
        with self.lock:
            return {"total": len(self.tokens), "disabled": len(self.disabled),
                    "cooling_down": sum(value > time.monotonic() for value in self.next_use)}


class Discovery:
    def __init__(self, settings: Settings, database: Database, transport: Any = None,
                 stop_event: Optional[threading.Event] = None):
        self.settings = settings
        self.db = database
        self.net = transport or NetClient(settings)
        self.stop_event = stop_event or threading.Event()
        self.tokens = GitHubTokens(settings.gh_tokens, settings.github_delay)
        self._grep_lock = threading.Lock()
        self._grep_last = 0.0
        self._grep_blocked_until = 0.0

    def github(self, url: str, *, raw: bool = False, accept: Optional[str] = None) -> Any:
        slot = self.tokens.acquire(self.stop_event)
        if slot is None:
            return None
        index, token = slot
        headers = {"Authorization": f"Bearer {token}", "X-GitHub-Api-Version": "2022-11-28",
                   "Accept": accept or ("application/vnd.github.raw+json" if raw else "application/vnd.github+json")}
        try:
            response = self.net.get(url, headers=headers, timeout=(4, self.settings.request_timeout))
        except requests.RequestException as exc:
            self.tokens.penalize(index, 5)
            raise RuntimeError(f"GitHub network: {type(exc).__name__}") from exc
        if response.status_code == 401:
            self.tokens.penalize(index, 86400, disable=True)
            self.db.audit("github_token_disabled", f"Токен #{index + 1}: HTTP 401; значение скрыто")
        elif response.status_code in {403, 429}:
            retry = response.headers.get("Retry-After")
            reset = response.headers.get("X-RateLimit-Reset")
            seconds = 60.0
            if retry and retry.isdigit():
                seconds = float(retry)
            elif reset and reset.isdigit():
                seconds = max(1.0, float(reset) - time.time())
            self.tokens.penalize(index, min(seconds, 3600))
        remaining = response.headers.get("X-RateLimit-Remaining")
        reset = response.headers.get("X-RateLimit-Reset")
        if response.status_code == 200 and remaining is not None and reset:
            try:
                if int(remaining) <= 1:
                    self.tokens.penalize(index, min(3600, max(1, float(reset) - time.time()) + 1))
            except (TypeError, ValueError):
                pass
        return response

    @staticmethod
    def visible_snippet(value: str) -> str:
        text = value or ""
        try:
            if re.fullmatch(r"[A-Za-z0-9+/=\s]+", text) and len(text) > 24:
                decoded = base64.b64decode(text, validate=True).decode("utf-8")
                if any(char in decoded for char in "<>=_-"):
                    text = decoded
        except (ValueError, UnicodeDecodeError):
            pass
        return html.unescape(re.sub(r"<[^>]+>", "", text))

    def ingest_text(self, text: str, source: str, url: str) -> int:
        if not text:
            return 0
        candidates = extract_candidates(text, source, url, self.settings.allow_insecure_http)
        models = [item.context_model for item in candidates if item.context_model]
        if models:
            with contextlib.suppress(Exception):
                self.db.learn_models(models, source=f"discovery:{source[:40]}")
        return self.db.add_candidates(candidates)[0]

    def search_github_code(self, query_text: str) -> tuple[int, str]:
        identity = "github-code:" + hashlib.sha256(query_text.encode()).hexdigest()
        if not self.tokens.tokens:
            return 0, "GH_TOKEN_* не заданы"
        if not self.db.filter_unseen([identity]):
            return 0, ""
        url = "https://api.github.com/search/code?" + urlencode({"q": query_text, "per_page": 20, "page": 1})
        response = self.github(url, accept="application/vnd.github.text-match+json")
        if response is None:
            return 0, "Поиск остановлен"
        if response.status_code != 200:
            return 0, f"GitHub code HTTP {response.status_code}: {response.text[:300]}"
        try:
            items = response.json().get("items", [])
        except (ValueError, AttributeError):
            return 0, "GitHub code: некорректный JSON"
        self.db.mark_seen([identity])
        total = 0
        for item in items[:20]:
            if self.stop_event.is_set():
                break
            html_url = str(item.get("html_url") or "")
            contents_url = str(item.get("url") or "")
            text = "\n".join(match.get("fragment", "") for match in item.get("text_matches", [])
                             if isinstance(match, dict))
            if contents_url and ("…" in text or "..." in text or not extract_candidates(text, "GitHub Code", html_url)):
                raw = self.github(contents_url, raw=True)
                if raw is not None and raw.status_code == 200 and len(raw.content) <= MAX_TEXT_BYTES:
                    text = raw.text
            total += self.ingest_text(text, "GitHub Code", html_url or contents_url)
        return total, ""

    def github_gists(self, limit_pages: int = 1) -> tuple[int, str]:
        if not self.tokens.tokens:
            return 0, "GH_TOKEN_* не заданы"
        total = 0
        for page in range(1, limit_pages + 1):
            response = self.github(f"https://api.github.com/gists/public?per_page=30&page={page}")
            if response is None:
                return total, "Нет свободного GitHub token"
            if response.status_code != 200:
                return total, f"Gists HTTP {response.status_code}"
            try:
                items = response.json()
            except ValueError:
                return total, "Gists: некорректный JSON"
            if not items:
                break
            for gist in items:
                for name, info in (gist.get("files") or {}).items():
                    if self.stop_event.is_set():
                        return total, "Поиск остановлен"
                    if not re.search(r"\.(?:py|js|ts|json|ya?ml|toml|env|txt|md|sh)$", name, re.I):
                        continue
                    url = info.get("raw_url") or ""
                    if not url or not self.db.filter_unseen([url]):
                        continue
                    raw = self.github(url, raw=True)
                    if raw is not None and raw.status_code == 200 and len(raw.content) <= MAX_TEXT_BYTES:
                        self.db.mark_seen([url])
                        total += self.ingest_text(raw.text, "GitHub Gist", gist.get("html_url") or url)
        return total, ""

    @staticmethod
    def _hit_value(value: Any, default: str = "") -> str:
        if isinstance(value, dict):
            return str(value.get("raw") or value.get("name") or default)
        return str(value or default)

    def grep_app(self, query_text: str, mark_seen: bool = True) -> tuple[int, str]:
        first = query_text.split()[0].strip('"')
        identity = "grep:" + first
        if not first or (mark_seen and not self.db.filter_unseen([identity])):
            return 0, ""
        response = None
        for attempt in range(self.settings.grep_retries + 1):
            with self._grep_lock:
                wait = max(self._grep_blocked_until - time.time(),
                           self._grep_last + self.settings.grep_min_interval - time.time())
            if wait > 0 and self.stop_event.wait(min(wait, 120.0)):
                return 0, "grep.app: остановлено"
            if time.time() < self._grep_blocked_until:
                return 0, f"grep.app: cooldown, повтор через {int(self._grep_blocked_until - time.time())} с"
            with self._grep_lock:
                self._grep_last = time.time()
            try:
                response = self.net.get("https://grep.app/api/search", params={"q": first},
                                        headers={"Accept": "application/json"},
                                        timeout=(4, self.settings.request_timeout))
            except requests.RequestException as exc:
                return 0, f"grep.app: {type(exc).__name__}"
            except Exception as exc:
                return 0, f"grep.app: сбой {type(exc).__name__}"
            if response.status_code not in {403, 429}:
                break
            retry_header = response.headers.get("Retry-After", "")
            try:
                retry_after = max(5.0, min(3600.0, float(retry_header)))
            except ValueError:
                retry_after = float(30 * (attempt + 1))
            body = (response.text or "")[:800].lower()
            if any(marker in body for marker in ("challenge", "just a moment", "cf-chl")):
                self._grep_blocked_until = time.time() + max(1800, self.settings.grep_cooldown)
                return 0, "grep.app: anti-bot challenge; источник на паузе"
            if attempt >= self.settings.grep_retries:
                self._grep_blocked_until = time.time() + max(retry_after, self.settings.grep_cooldown)
                return 0, f"grep.app HTTP {response.status_code}; Retry-After {int(retry_after)} с"
            if self.stop_event.wait(retry_after):
                return 0, "grep.app: остановлено"
        if response is None or response.status_code != 200:
            return 0, f"grep.app HTTP {response.status_code if response is not None else 0}"
        if mark_seen:
            self.db.mark_seen([identity])
        try:
            hits = response.json().get("hits", {}).get("hits", [])
        except (ValueError, AttributeError):
            return 0, "grep.app: некорректный JSON"
        total = 0
        for hit in hits[:30]:
            repo = self._hit_value(hit.get("repo"))
            path = self._hit_value(hit.get("path"))
            branch = self._hit_value(hit.get("branch"), "master")
            snippet = hit.get("content", {}).get("snippet", "") if isinstance(hit.get("content"), dict) else ""
            text = self.visible_snippet(snippet)
            source_url = f"https://github.com/{repo}/blob/{quote(branch)}/{quote(path)}" if repo and path else ""
            candidates = extract_candidates(text, "grep.app", source_url, self.settings.allow_insecure_http)
            if not candidates and repo and path:
                raw_url = f"https://raw.githubusercontent.com/{repo}/{quote(branch)}/{quote(path)}"
                try:
                    raw = self.net.get(raw_url, timeout=(4, self.settings.request_timeout))
                    if raw.status_code == 200 and len(raw.content) <= MAX_TEXT_BYTES:
                        candidates = extract_candidates(raw.text, "grep.app", source_url, self.settings.allow_insecure_http)
                except requests.RequestException:
                    pass
            total += self.db.add_candidates(candidates)[0]
        return total, ""

    def new_repositories(self, limit: int = 3) -> tuple[int, str]:
        if not self.tokens.tokens:
            return 0, "GH_TOKEN_* не заданы"
        start, end = target_window()
        probes = [spec.probes[0] for spec in (*MODEL_SPECS[:4], *MEDIA_SPECS[:2])]
        terms = " OR ".join(f'"{probe}"' for probe in probes)
        url = "https://api.github.com/search/repositories?" + urlencode({
            "q": f"{terms} in:readme,description pushed:{start}..{end}",
            "sort": "updated", "order": "desc", "per_page": limit})
        response = self.github(url)
        if response is None:
            return 0, "Поиск репозиториев остановлен"
        if response.status_code != 200:
            return 0, f"Repositories HTTP {response.status_code}"
        total = 0
        try:
            items = response.json().get("items", [])[:limit]
        except (ValueError, AttributeError):
            return 0, "Repositories: некорректный JSON"
        for repo in items:
            api = str(repo.get("url") or "")
            branch = str(repo.get("default_branch") or "main")
            if not api or self.stop_event.is_set():
                continue
            tree_response = self.github(api + "/git/trees/" + quote(branch, safe="") + "?recursive=1")
            if tree_response is None or tree_response.status_code != 200:
                continue
            interesting = []
            try:
                tree = tree_response.json().get("tree", [])
            except ValueError:
                continue
            for node in tree:
                path = str(node.get("path") or "")
                if node.get("type") != "blob" or int(node.get("size") or 0) > MAX_TEXT_BYTES:
                    continue
                if re.search(r"(?:^|/)(?:readme[^/]*|[^/]*(?:config|settings|secret|credential)[^/]*|\.env[^/]*)$"
                             r"|(?:\.py|\.js|\.ts|\.ya?ml|\.toml|\.json)$", path, re.I):
                    interesting.append(path)
            interesting.sort(key=lambda path: ("readme" not in path.lower(), len(path)))
            for path in interesting[:8]:
                identity = "repo-file:" + api + "/contents/" + path
                if not self.db.filter_unseen([identity]):
                    continue
                raw = self.github(api + "/contents/" + quote(path) + "?ref=" + quote(branch, safe=""), raw=True)
                if raw is not None and raw.status_code == 200 and len(raw.content) <= MAX_TEXT_BYTES:
                    self.db.mark_seen([identity])
                    source_url = str(repo.get("html_url") or api) + "/blob/" + quote(branch, safe="") + "/" + quote(path)
                    total += self.ingest_text(raw.text, "GitHub Repository", source_url)
        return total, ""

    def recent_commits(self, limit: int = 4) -> tuple[int, str]:
        if not self.tokens.tokens:
            return 0, "GH_TOKEN_* не заданы"
        start, end = target_window()
        terms = " OR ".join(f'"{spec.probes[0]}"' for spec in MODEL_SPECS)
        # 2.1: ищем именно свежие ревизии в окне target_date_window, а не всё подряд.
        date_filter = f"committer-date:{start}..{end}"
        url = "https://api.github.com/search/commits?" + urlencode({
            "q": terms + " " + date_filter, "sort": "committer-date", "order": "desc", "per_page": limit})
        response = self.github(url)
        if response is None:
            return 0, "Поиск коммитов остановлен"
        if response.status_code != 200:
            return 0, f"Commits HTTP {response.status_code}"
        total = 0
        try:
            items = response.json().get("items", [])[:limit]
        except (ValueError, AttributeError):
            return 0, "Commits: некорректный JSON"
        for item in items:
            api = str(item.get("url") or "")
            source_url = str(item.get("html_url") or api)
            if not api or not self.db.filter_unseen([api]):
                continue
            detail = self.github(api)
            if detail is None or detail.status_code != 200:
                continue
            self.db.mark_seen([api])
            try:
                patches = [str(file_info.get("patch") or "") for file_info in detail.json().get("files", [])
                           if len(str(file_info.get("patch") or "")) <= MAX_TEXT_BYTES]
            except ValueError:
                continue
            total += self.ingest_text("\n".join(patches), "GitHub Commit", source_url)
        return total, ""

    def run_support_batch(self) -> dict[str, Any]:
        cursor = self.db.setting_int("support_cursor", 0, 0, 10**9)
        self.db.kv_set("support_cursor", (cursor + 1) % 4)
        mode = cursor % 4
        source = ("gists", "grep.app", "repositories", "commits")[mode]
        try:
            if mode == 0:
                found, error = self.github_gists()
            elif mode == 1:
                family = MODEL_SPECS[(cursor // 4) % len(MODEL_SPECS)]
                found, error = self.grep_app(f'"{family.probes[0]}" "api_key"')
            elif mode == 2:
                found, error = self.new_repositories()
            else:
                found, error = self.recent_commits()
        except Exception as exc:
            LOG.warning("Вспомогательный источник %s: %s", source, type(exc).__name__)
            found, error = 0, f"Сбой: {type(exc).__name__}"
        return {"source": source, "new": found, "errors": [error] if error else []}

    def run_code_batch(self, size: int) -> dict[str, Any]:
        """2.0: пул поисковых запросов; GitHub-лимиты и ротация — в github()."""
        queries = self.db.weighted_queries(size)
        if not queries:
            return {"queries": 0, "new": 0, "errors": []}
        total = 0
        errors: list[str] = []

        def run_one(query_text: str) -> tuple[int, str]:
            try:
                found, error = self.search_github_code(query_text)
            except Exception as exc:
                found, error = 0, f"Сбой запроса: {type(exc).__name__}"
            self.db.query_result(query_text, found, error)
            return found, error

        workers = max(1, min(self.settings.discovery_workers, len(queries)))
        if workers == 1 or self.stop_event.is_set():
            for query_text in queries:
                if self.stop_event.is_set():
                    break
                found, error = run_one(query_text)
                total += found
                if error:
                    errors.append(error)
            return {"queries": len(queries), "new": total, "errors": errors}
        with ThreadPoolExecutor(max_workers=workers, thread_name_prefix="unseenr-discover") as pool:
            for found, error in pool.map(run_one, queries):
                total += found
                if error:
                    errors.append(error)
        return {"queries": len(queries), "new": total, "errors": errors}

    def smoke_test(self) -> dict[str, Any]:
        """Два ограниченных реальных запроса; не запускает массовый поиск."""
        report: dict[str, Any] = {"github": {}, "grep_app": {}, "new_candidates": 0}
        if not self.tokens.tokens:
            report["github"] = {"ok": False, "detail": "GH_TOKEN_* не заданы"}
        else:
            try:
                response = self.github("https://api.github.com/rate_limit")
            except Exception as exc:
                response = None
                report["github"] = {"ok": False, "detail": f"сеть: {type(exc).__name__}"}
            if response is None:
                report["github"] = report["github"] or {"ok": False, "detail": "остановлено"}
            else:
                report["github"] = {"ok": response.status_code == 200, "http": response.status_code,
                                    "tokens": self.tokens.status()}
        try:
            found, error = self.grep_app('"gpt-6" "api_key"', mark_seen=False)
        except Exception as exc:
            found, error = 0, f"сеть: {type(exc).__name__}"
        report["grep_app"] = {"ok": not error, "detail": error or "HTTP 200, JSON обработан", "new": found}
        report["new_candidates"] = found
        report["ok"] = bool(report["github"].get("ok") and report["grep_app"]["ok"])
        return report


# ---------------------------------------------------------------------------
# Background controller
# ---------------------------------------------------------------------------
class Controller:
    def __init__(self, settings: Settings, database: Database, transport: Any = None):
        self.settings = settings
        self.db = database
        self.stop_event = threading.Event()
        self.scan_requested = threading.Event()
        self.validator = Validator(settings, transport, database.storage, self.stop_event)
        self.validator.database = database
        self.discovery = Discovery(settings, database, transport, self.stop_event)
        self.scan_lock = threading.Lock()
        self.validate_lock = threading.Lock()
        self.worker: Optional[threading.Thread] = None
        self.scanner: Optional[threading.Thread] = None
        self.helpers: list[threading.Thread] = []
        self.helper_stop = threading.Event()
        self._stats_lock = threading.Lock()
        self.started_at = time.time()
        self.last_scan_at = 0.0
        self.last_cleanup_at = 0.0
        self.scan_stats: dict[str, Any] = {"running": False, "new": 0, "queries": 0, "errors": []}
        self.validation_stats: dict[str, Any] = {"processed": 0, "live": 0, "last": "—"}
        self.tune_stats: dict[str, Any] = {"workers": settings.validation_workers, "adjusted": 0,
                                           "reason": "старт", "avg_ms": 0.0, "sample": 0}
        self.live_callback: Optional[Callable[[int], None]] = None
        if not self.db.kv_get("scan_enabled"):
            self.db.kv_set("scan_enabled", "1" if settings.scan_enabled else "0")
        self.db.requeue_stale_claims()
        if self.db.kv_get("scan_pending", "0") == "1":
            self.scan_requested.set()

    def start(self) -> None:
        if self.worker and self.worker.is_alive():
            return
        self.stop_event.clear()
        self.worker = threading.Thread(target=self._validation_loop, name="unseenr-validation", daemon=True)
        self.scanner = threading.Thread(target=self._scan_loop, name="unseenr-discovery", daemon=True)
        self.worker.start()
        self.scanner.start()
        # 2.0: несколько validation-циклов не ждут текущий медленный batch.
        loops = max(1, min(self.settings.validation_loops,
                           self.db.setting_int("validation_loops", self.settings.validation_loops, 1, 8)))
        self.helpers = []
        for index in range(1, loops):
            helper = threading.Thread(target=self._validation_loop,
                                      name=f"unseenr-validation-{index}", daemon=True)
            helper.start()
            self.helpers.append(helper)
        self.db.audit("controller_started")

    def stop(self, timeout: float = 8) -> None:
        self.stop_event.set()
        self.helper_stop.set()
        for worker in (self.worker, self.scanner, *self.helpers):
            if worker and worker.is_alive():
                worker.join(timeout)
        for client in (self.validator.net, self.discovery.net):
            with contextlib.suppress(Exception):
                if hasattr(client, "close") and client is not None:
                    client.close()
        self.db.audit("controller_stopped")

    def scanning_enabled(self) -> bool:
        return self.db.kv_get("scan_enabled", "0") == "1"

    def set_scanning(self, enabled: bool, actor: int = 0) -> None:
        self.db.kv_set("scan_enabled", int(enabled))
        self.db.audit("scan_enabled" if enabled else "scan_disabled", actor=actor)

    def force_scan(self, actor: int = 0) -> bool:
        if self.scan_lock.locked():
            return False
        self.last_scan_at = 0
        self.scan_requested.set()
        self.db.kv_set("scan_pending", "1")
        self.db.audit("scan_requested", actor=actor)
        return True

    def _scan_loop(self) -> None:
        while not self.stop_event.wait(2.0):
            manual = self.scan_requested.is_set()
            if (not self.scanning_enabled() and not manual) or not self.settings.gh_tokens:
                continue
            interval = self.db.setting_int("scan_interval_min", self.settings.scan_interval_min, 1, 1440) * 60
            if not manual and time.time() - self.last_scan_at < interval:
                continue
            self.scan_requested.clear()
            self.db.kv_set("scan_pending", "0")
            self.last_scan_at = time.time()
            self.run_scan_once()

    def run_scan_once(self) -> dict[str, Any]:
        if not self.scan_lock.acquire(blocking=False):
            return dict(self.scan_stats)
        try:
            self.scan_stats = {"running": True, "new": 0, "queries": 0, "errors": []}
            size = self.db.setting_int("query_batch", self.settings.query_batch, 1, 20)
            with ThreadPoolExecutor(max_workers=2, thread_name_prefix="unseenr-scan") as pool:
                code_future = pool.submit(self.discovery.run_code_batch, size)
                support_future = pool.submit(self.discovery.run_support_batch)
                result = code_future.result()
                support = support_future.result()
            result["new"] += support["new"]
            result["errors"].extend(support["errors"])
            result["auxiliary"] = support["source"]
            if self.stop_event.is_set():
                result["errors"].append("Остановлено оператором")
            self.scan_stats = {"running": False, **result, "finished": utc_iso()}
            self.db.audit("scan_batch_finished", f"Новых: {result['new']}; ошибок: {len(result['errors'])}")
            return dict(self.scan_stats)
        except Exception as exc:
            LOG.exception("Ошибка discovery")
            self.scan_stats = {"running": False, "new": 0, "queries": 0, "errors": [type(exc).__name__]}
            return dict(self.scan_stats)
        finally:
            self.scan_lock.release()

    def run_validation_once(self) -> dict[str, int]:
        if not self.validate_lock.acquire(blocking=False):
            return {"processed": 0, "live": 0}
        try:
            workers = self.db.setting_int("validation_workers", self.settings.validation_workers, 1, 24)
            quotas = {"NEW": self.settings.new_quota, "RETRY": self.settings.retry_quota,
                      "QUOTA": max(2, self.settings.retry_quota // 2), "LIVE": self.settings.live_quota}
            batch = self.db.claim_batch_fair(max(workers, workers * 2), quotas)
            if not batch:
                return {"processed": 0, "live": 0}
            processed = live = 0
            started = time.monotonic()
            results: list[Any] = []
            with ThreadPoolExecutor(max_workers=workers, thread_name_prefix="unseenr-check") as pool:
                futures = {pool.submit(self.validator.process, row, self.db): row for row in batch}
                for future in as_completed(futures):
                    row = futures[future]
                    try:
                        result = future.result()
                        results.append(result)
                        processed += 1
                        live += int(result.status == LIVE)
                        self.validation_stats["last"] = f"id={row['id']}: {result.status}"
                        if result.status == LIVE and self.settings.notify_live and self.live_callback:
                            should_notify = True
                            if self.settings.notify_dedupe:
                                try:
                                    should_notify = self.db.notify_once(int(row["id"]),
                                                                        self.settings.notify_window_min)
                                except Exception:
                                    should_notify = False
                            if should_notify:
                                try:
                                    self.live_callback(int(row["id"]))
                                except Exception as exc:
                                    LOG.warning("LIVE notification key_id=%s: %s", row["id"], type(exc).__name__)
                    except Exception as exc:
                        LOG.exception("Validator future завершился ошибкой")
                        self.db.record_check(int(row["id"]), RETRY, f"Worker: {type(exc).__name__}", "", retry_after=600)
            self.validation_stats["processed"] += processed
            self.validation_stats["live"] += live
            with contextlib.suppress(Exception):
                self.auto_tune(len(batch), time.monotonic() - started, results)
            return {"processed": processed, "live": live}
        finally:
            self.validate_lock.release()

    def _validation_loop(self) -> None:
        self.run_validation_once()
        while not self.stop_event.wait(1.5):
            self.db.requeue_stale_claims()
            self.run_validation_once()
            if time.time() - self.last_cleanup_at >= 3600:
                self.db.cleanup(self.db.setting_int("retention_days", self.settings.retention_days, 3, 4))
                self.last_cleanup_at = time.time()

    def auto_tune(self, batch_size: int, elapsed: float, results: Sequence[Any]) -> None:
        """2.1: подстраивает число воркеров под реальную скорость и ошибки.

        Правила простые и безопасные: не больше лимита, не меньше 2; при
        массовых 429/сетевых ошибках уменьшаем, при быстрой и чистой работе —
        поднимаем на 25%. Значение сохраняется в kv и переживает перезапуск.
        """
        if not self.settings.auto_tune or batch_size <= 0:
            return
        current = self.db.setting_int("validation_workers", self.settings.validation_workers, 1, 24)
        low, high = 2, min(24, max(4, self.settings.validation_workers * 2))
        statuses = Counter(getattr(item, "status", "") for item in results)
        errors = sum(1 for item in results
                     if getattr(item, "status", "") == RETRY
                     and "сет" in str(getattr(item, "detail", "")).lower())
        avg_ms = (elapsed / batch_size) * 1000.0
        target = current
        reason = "стабильно"
        if errors >= max(2, batch_size // 3):
            target = max(low, current - max(1, current // 3))
            reason = "много сетевых ошибок"
        elif statuses.get(QUOTA, 0) + statuses.get(DEAD, 0) >= max(2, batch_size // 2):
            target = min(high, current + max(1, current // 4))
            reason = "быстрые отказы, можно ускорить"
        elif elapsed < 2.0 and batch_size >= current:
            target = min(high, current + max(1, current // 4))
            reason = "быстрый батч"
        elif elapsed > 20.0 and avg_ms > 2000:
            target = max(low, current - max(1, current // 5))
            reason = "медленные ответы"
        if target != current:
            self.db.kv_set("validation_workers", str(target))
            self.tune_stats["adjusted"] += 1
        self.tune_stats.update(workers=target, reason=reason, avg_ms=round(avg_ms, 1), sample=batch_size)

    def status_snapshot(self) -> dict[str, Any]:
        return {"counts": self.db.status_counts(), "queue": self.db.ready_count(),
                "tuning": dict(self.tune_stats), "catalog": self.db.catalog_stats(),
                "scan_enabled": self.scanning_enabled(), "scan": dict(self.scan_stats),
                "validation": dict(self.validation_stats), "tokens": self.discovery.tokens.status(),
                "uptime": int(time.time() - self.started_at)}


# ---------------------------------------------------------------------------
# Owner-only Telegram UI
# ---------------------------------------------------------------------------
STATUS_SHORT = {LIVE: "L", NEW: "N", RETRY: "R", QUOTA: "Q", DEAD: "D", CHECKING: "C"}
SHORT_STATUS = {value: key for key, value in STATUS_SHORT.items()}


def back_token(page: int = 0, status: str = "") -> str:
    return f"c{STATUS_SHORT.get(status, 'N')}{max(0, page)}" if status else f"l{max(0, page)}"


def parse_back(token: str) -> tuple[str, str, int]:
    token = token or "l0"
    if token.startswith("c"):
        page = token[2:]
        return "cat", SHORT_STATUS.get(token[1:2], NEW), int(page) if page.isdigit() else 0
    page = token[1:]
    return "live", "", int(page) if page.isdigit() else 0


class BotUI:
    PAGE_SIZE = 5
    POLL_RETRY_START = 2.0
    BAR = "━━━━━━━━━━━━━━"
    SETTING_LIMITS = {"validation_workers": (1, 24), "query_batch": (1, 20),
                      "retention_days": (3, 4), "scan_interval_min": (1, 1440)}
    SETTING_LABELS = {"validation_workers": "Потоки", "query_batch": "Batch", "scan_interval_min": "Интервал"}

    def __init__(self, settings: Settings, database: Database, controller: Controller):
        if telebot is None or types is None:
            raise RuntimeError("pyTelegramBotAPI не установлен")
        self.settings = settings
        self.db = database
        self.controller = controller
        self.bot = telebot.TeleBot(settings.bot_token, parse_mode="HTML", threaded=True,
                                   num_threads=max(2, min(8, settings.validation_workers)))
        self.actions: dict[str, Callable[[Any, tuple[str, ...]], None]] = {}
        self.controller.live_callback = self.send_live_notification
        self._register()

    @staticmethod
    def is_private(obj: Any) -> bool:
        chat = getattr(obj, "chat", None) or getattr(getattr(obj, "message", None), "chat", None)
        return chat is not None and str(getattr(chat, "type", "")) == "private"

    def authorized(self, obj: Any, answer: bool = False) -> bool:
        user = getattr(obj, "from_user", None)
        chat = getattr(obj, "chat", None) or getattr(getattr(obj, "message", None), "chat", None)
        allowed = (user is not None and chat is not None
                   and int(getattr(user, "id", 0) or 0) == self.settings.owner_id
                   and str(getattr(chat, "type", "")) == "private")
        if not allowed and answer:
            with contextlib.suppress(Exception):
                self.bot.answer_callback_query(obj.id, text="Доступ только владельцу", show_alert=True)
        return allowed

    @staticmethod
    def url_button(text: str, url: str) -> Any:
        return types.InlineKeyboardButton(text, url=url)

    @staticmethod
    def markup(rows: Sequence[Sequence[Any]]) -> Any:
        keyboard = types.InlineKeyboardMarkup()
        for row in rows:
            buttons = []
            for item in row:
                if isinstance(item, tuple):
                    buttons.append(types.InlineKeyboardButton(item[0], callback_data=item[1]))
                else:
                    buttons.append(item)
            keyboard.row(*buttons)
        return keyboard

    def value(self, name: str) -> int:
        low, high = self.SETTING_LIMITS[name]
        return self.db.setting_int(name, getattr(self.settings, name), low, high)

    def main_keyboard(self) -> Any:
        scanning = self.controller.scanning_enabled()
        return self.markup([
            [(f"🔑 LIVE · {self.db.live_count()}", "live:0"), ("🗂 Категории", "cat:overview")],
            [("⏸ Пауза поиска" if scanning else "▶️ Запустить поиск", "scan:toggle"), ("⚡ Один цикл", "scan:once")],
            [("🔄 Проверить очередь", "recheck"), ("📄 Экспорт .txt", "export")],
            [("🛠 Админка", "admin"), ("📊 Статус", "status")], [("ℹ️ Помощь", "help")],
        ])

    def back_keyboard(self, target: str = "main") -> Any:
        return self.markup([[("↩️ Назад", target)]])

    def main_text(self) -> str:
        counts = self.db.status_counts()
        scan = self.controller.scan_stats
        last = ("цикл выполняется…" if scan.get("running") else
                f"+{scan.get('new', 0)} новых · {scan.get('queries', 0)} запросов" if scan.get("finished") else "ещё не было")
        return (f"<b>🛰 {APP_NAME}</b> <code>v{APP_VERSION}</code>\n{self.BAR}\n"
                f"🔑 LIVE: <b>{self.db.live_count()}</b> · ⏳ Очередь: <b>{self.db.ready_count()}</b>\n"
                f"🔍 Поиск: <b>{'ВКЛ' if self.controller.scanning_enabled() else 'ВЫКЛ'}</b> · batch {self.value('query_batch')}\n"
                f"🧹 Чистка: <b>{self.value('retention_days')} дня</b> · ✅ {counts[LIVE]} / ❌ {counts[DEAD]}\n"
                f"⚙️ Профиль: <b>{html.escape(self.settings.speed_profile)}</b> · "
                f"потоков {self.value('validation_workers')} · баз {self.settings.validation_bases}\n"
                f"{self.BAR}\nПоследний цикл: {last}\n"
                "LIVE = реальный ответ целевой модели с числом <b>4</b>.")

    def safe_edit(self, call: Any, text: str, keyboard: Any = None) -> None:
        text = text[:3900] + "\n…" if len(text) > 4000 else text
        try:
            self.bot.edit_message_text(text, call.message.chat.id, call.message.message_id,
                                       reply_markup=keyboard, disable_web_page_preview=True)
        except Exception as exc:
            if "message is not modified" not in str(exc).lower():
                self.bot.send_message(call.message.chat.id, text, reply_markup=keyboard, disable_web_page_preview=True)
        with contextlib.suppress(Exception):
            self.bot.answer_callback_query(call.id)

    def send_main(self, chat_id: int) -> None:
        self.bot.send_message(chat_id, self.main_text(), reply_markup=self.main_keyboard(), disable_web_page_preview=True)

    def send_live_notification(self, key_id: int) -> None:
        row = self.db.get_key(key_id)
        if row is None or valid_proof(row) is None:
            return
        source = self.db.one("SELECT source,source_url FROM sources WHERE key_id=? ORDER BY id LIMIT 1", (key_id,))
        text = "✨ <b>Новый подтверждённый LIVE</b>\n" + self.BAR + "\n" + format_key_card(row, self.db, True, source)
        keyboard = self.markup([[("🔑 Открыть карточку", f"key:{key_id}:l0"), ("📄 Экспорт", "export")],
                                [("🏠 Меню", "main")]])
        self.bot.send_message(self.settings.owner_id, text[:4000], reply_markup=keyboard,
                              disable_web_page_preview=True)

    def _register(self) -> None:
        @self.bot.message_handler(commands=["start", "menu"])
        def start(message: Any) -> None:
            if self.authorized(message):
                self.send_main(message.chat.id)

        @self.bot.message_handler(commands=["live"])
        def live(message: Any) -> None:
            if self.authorized(message):
                text, keyboard = self.live_view(0)
                self.bot.send_message(message.chat.id, text, reply_markup=keyboard)

        @self.bot.message_handler(commands=["status"])
        def status(message: Any) -> None:
            if self.authorized(message):
                self.bot.send_message(message.chat.id, self.status_text(), reply_markup=self.back_keyboard())

        @self.bot.message_handler(commands=["admin"])
        def admin(message: Any) -> None:
            if self.authorized(message):
                self.bot.send_message(message.chat.id, self.admin_text(), reply_markup=self.admin_keyboard())

        @self.bot.message_handler(commands=["scan"])
        def scan(message: Any) -> None:
            if self.authorized(message):
                self.controller.set_scanning(True, message.from_user.id)
                self.controller.force_scan(message.from_user.id)
                self.bot.send_message(message.chat.id, "▶️ Поиск включён; цикл поставлен в очередь.",
                                      reply_markup=self.main_keyboard())

        @self.bot.message_handler(commands=["stop"])
        def stop(message: Any) -> None:
            if self.authorized(message):
                self.controller.set_scanning(False, message.from_user.id)
                self.bot.send_message(message.chat.id, "⏸ Новые циклы поиска остановлены.", reply_markup=self.main_keyboard())

        @self.bot.message_handler(commands=["export"])
        def export(message: Any) -> None:
            if self.authorized(message):
                self.send_export(message.chat.id)

        @self.bot.message_handler(func=lambda message: True, content_types=["text"])
        def fallback(message: Any) -> None:
            if self.authorized(message):
                self.send_main(message.chat.id)

        @self.bot.callback_query_handler(func=lambda call: True)
        def callback(call: Any) -> None:
            if not self.authorized(call, answer=True):
                return
            message = getattr(call, "message", None)
            if time.time() - int(getattr(message, "date", 0) or 0) > MAX_CALLBACK_AGE:
                with contextlib.suppress(Exception):
                    self.bot.answer_callback_query(call.id, "Кнопка устарела; откройте меню заново", show_alert=True)
                return
            parts = tuple(str(getattr(call, "data", "")).split(":"))
            action = self.actions.get(parts[0])
            if action is None:
                self.safe_edit(call, self.main_text(), self.main_keyboard())
                return
            try:
                action(call, parts[1:])
            except Exception as exc:
                LOG.exception("Ошибка callback %s", parts[0])
                self.db.audit("ui_error", f"{parts[0]}: {type(exc).__name__}", self.settings.owner_id)
                with contextlib.suppress(Exception):
                    self.bot.answer_callback_query(call.id, "Операция не выполнена; подробности в журнале", show_alert=True)

        self.actions.update({
            "main": lambda call, args: self.safe_edit(call, self.main_text(), self.main_keyboard()),
            "status": lambda call, args: self.safe_edit(call, self.status_text(), self.back_keyboard()),
            "help": lambda call, args: self.safe_edit(call, self.help_text(), self.back_keyboard()),
            "admin": lambda call, args: self.safe_edit(call, self.admin_text(), self.admin_keyboard()),
            "live": self.action_live, "key": self.action_key,
            "export": lambda call, args: self.send_export(call.message.chat.id),
            "recheck": self.action_recheck, "scan": self.action_scan, "set": self.action_setting,
            "tokens": lambda call, args: self.safe_edit(call, self.tokens_text(), self.back_keyboard("admin")),
            "audit": lambda call, args: self.safe_edit(call, self.audit_text(), self.back_keyboard("admin")),
            "dbinfo": lambda call, args: self.safe_edit(call, self.dbinfo_text(), self.back_keyboard("admin")),
            "cleanup": self.action_cleanup, "confirm": self.action_confirm,
            "cat": self.action_category, "qkey": self.action_queue_key,
            "qall": self.action_queue_all, "qpurge": self.action_queue_purge,
            "smoke": self.action_smoke,
            "catalog": lambda call, args: self.safe_edit(call, self.catalog_text(), self.back_keyboard("admin")),
            "noop": lambda call, args: self.bot.answer_callback_query(call.id),
        })

    def live_view(self, page: int) -> tuple[str, Any]:
        total = self.db.live_count()
        pages = max(1, math.ceil(total / self.PAGE_SIZE))
        page = max(0, min(page, pages - 1))
        lines = [f"<b>🔑 LIVE</b> · {total} · стр. {page + 1}/{pages}"]
        buttons = []
        for row in self.db.live_rows(self.PAGE_SIZE, page * self.PAGE_SIZE):
            proof = valid_proof(row)
            if proof is None:
                continue
            number = page * self.PAGE_SIZE + len(buttons) + 1
            provider = html.escape(str(row["provider"]))
            kind = model_kind(str(proof["model"]))
            lines.append(f"<b>{number}.</b> {KIND_ICON.get(kind, '💬')} {provider} · "
                         f"<code>{html.escape(str(proof['model']))}</code> "
                         f"· {row['latency_ms']} мс · {len(row_models(row, proof))} мод.")
            buttons.append([(f"{number} · {provider} · {proof['model']}", f"key:{row['id']}:{back_token(page)}")])
        if total == 0:
            lines.append("Пока пусто. Запустите поиск или проверьте очередь.")
        nav = []
        if page > 0:
            nav.append(("◀️", f"live:{page - 1}"))
        nav.append(("🔄", f"live:{page}"))
        if page + 1 < pages:
            nav.append(("▶️", f"live:{page + 1}"))
        buttons.extend([nav, [("📄 Экспорт .txt", "export"), ("🏠 Меню", "main")]])
        return "\n".join(lines), self.markup(buttons)

    def action_live(self, call: Any, args: tuple[str, ...]) -> None:
        page = int(args[0]) if args and args[0].isdigit() else 0
        text, keyboard = self.live_view(page)
        self.safe_edit(call, text, keyboard)

    def category_overview(self) -> tuple[str, Any]:
        counts = self.db.status_counts()
        keyboard = self.markup([
            [(f"🆕 Новые · {counts[NEW]}", f"cat:{NEW}:0"), (f"⚙️ В работе · {counts[CHECKING]}", f"cat:{CHECKING}:0")],
            [(f"🔁 Повтор · {counts[RETRY]}", f"cat:{RETRY}:0"), (f"💳 Квота · {counts[QUOTA]}", f"cat:{QUOTA}:0")],
            [(f"❌ Мёртвые · {counts[DEAD]}", f"cat:{DEAD}:0")], [("🔑 LIVE", "live:0"), ("🏠 Меню", "main")],
        ])
        return f"<b>🗂 Категории</b>\n{self.BAR}\nВсего ключей: <b>{sum(counts.values())}</b>", keyboard

    def category_view(self, status: str, page: int) -> tuple[str, Any]:
        counts = self.db.status_counts()
        total = counts.get(status, 0)
        pages = max(1, math.ceil(total / self.PAGE_SIZE))
        page = max(0, min(page, pages - 1))
        icon = {NEW: "🆕", CHECKING: "⚙️", RETRY: "🔁", QUOTA: "💳", DEAD: "❌"}.get(status, "🗂")
        title = {NEW: "Новые", CHECKING: "Проверяются", RETRY: "Повторная проверка",
                 QUOTA: "Квота/баланс", DEAD: "Отклонены"}.get(status, status)
        lines = [f"<b>{icon} {title}</b> · {total}", f"стр. {page + 1}/{pages}", self.BAR]
        buttons = []
        for index, row in enumerate(self.db.rows_by_status(status, self.PAGE_SIZE, page * self.PAGE_SIZE), 1):
            provider = html.escape(str(row["provider"]))
            lines.append(f"<b>{index}.</b> {provider} · <code>{html.escape(mask_secret(self.db.key_secret(row)))}</code> · #{row['id']}")
            lines.append(f"    {html.escape((row['detail'] or '-')[:80])}")
            buttons.append([(f"{index} · {provider}", f"qkey:{row['id']}:{back_token(page, status)}")])
        if total == 0:
            lines.append("Категория пуста.")
        nav = []
        if page > 0:
            nav.append(("◀️", f"cat:{status}:{page - 1}"))
        nav.append(("🔄", f"cat:{status}:{page}"))
        if page + 1 < pages:
            nav.append(("▶️", f"cat:{status}:{page + 1}"))
        buttons.append(nav)
        actions = []
        if status in {NEW, RETRY, QUOTA}:
            actions.append((f"🔄 Проверить все ({total})", f"qall:{status}"))
        if status in {NEW, DEAD, QUOTA}:
            actions.append((f"🗑 Очистить категорию ({total})", f"qpurge:{status}"))
        if actions:
            buttons.append(actions)
        buttons.append([("🗂 Все категории", "cat:overview"), ("🏠 Меню", "main")])
        return "\n".join(lines), self.markup(buttons)

    def action_category(self, call: Any, args: tuple[str, ...]) -> None:
        if not args or args[0] == "overview":
            text, keyboard = self.category_overview()
        else:
            status = args[0] if args[0] in STATUSES else NEW
            page = int(args[1]) if len(args) > 1 and args[1].isdigit() else 0
            text, keyboard = self.category_view(status, page)
        self.safe_edit(call, text, keyboard)

    def key_view(self, key_id: int, back: str) -> tuple[str, Any]:
        kind, status, page = parse_back(back)
        target = f"cat:{status}:{page}" if kind == "cat" else f"live:{page}"
        row = self.db.get_key(key_id)
        if row is None:
            return "Запись уже удалена.", self.back_keyboard(target)
        source = self.db.one("SELECT source,source_url FROM sources WHERE key_id=? ORDER BY id LIMIT 1", (key_id,))
        text = format_key_card(row, self.db, reveal=True, source=source)
        rows = []
        if source is not None and str(source["source_url"]).startswith(("http://", "https://")):
            rows.append([self.url_button("🔗 Открыть источник", str(source["source_url"]))])
        rows.append([("🔄 Перепроверить", f"recheck:{key_id}:{back}"),
                     ("🗑 Удалить", f"confirm:delete_key:{key_id}:{back}")])
        rows.append([("↩️ К списку", target), ("🏠 Меню", "main")])
        return text, self.markup(rows)

    def action_key(self, call: Any, args: tuple[str, ...]) -> None:
        if args and args[0].isdigit():
            text, keyboard = self.key_view(int(args[0]), args[1] if len(args) > 1 else "l0")
            self.safe_edit(call, text, keyboard)

    action_queue_key = action_key

    def action_queue_all(self, call: Any, args: tuple[str, ...]) -> None:
        status = args[0] if args else ""
        count = self.db.set_recheck_status(status)
        text, keyboard = self.category_view(status, 0)
        self.safe_edit(call, f"🔄 В очередь: {count}.\n\n" + text, keyboard)

    def action_queue_purge(self, call: Any, args: tuple[str, ...]) -> None:
        status = args[0] if args else ""
        if status not in {NEW, DEAD, QUOTA}:
            return
        if len(args) == 1:
            self.safe_edit(call, f"🗑 Удалить все ключи категории ({self.db.status_counts().get(status, 0)})?",
                           self.markup([[("✅ Удалить", f"qpurge:{status}:yes")], [("❌ Отмена", f"cat:{status}:0")]]))
            return
        count = self.db.purge_status(status) if args[1] == "yes" else 0
        text, keyboard = self.category_view(status, 0)
        self.safe_edit(call, f"🗑 Удалено: {count}.\n\n" + text, keyboard)

    def status_text(self) -> str:
        snapshot = self.controller.status_snapshot()
        counts, scan, tokens = snapshot["counts"], snapshot["scan"], snapshot["tokens"]
        lines = ["<b>📊 Статус</b>", self.BAR,
                 f"🔑 LIVE <b>{counts[LIVE]}</b> · 🆕 {counts[NEW]} · ⚙️ {counts[CHECKING]}",
                 f"🔁 {counts[RETRY]} · 💳 {counts[QUOTA]} · ❌ {counts[DEAD]}", self.BAR,
                 f"Очередь: <b>{snapshot['queue']}</b> · потоков {self.value('validation_workers')} · "
                 f"профиль {html.escape(self.settings.speed_profile)}",
                 f"⚙️ Автотюнинг: {html.escape(str(snapshot.get('tuning', {}).get('reason', '—')))} · "
                 f"{snapshot.get('tuning', {}).get('avg_ms', 0)} мс/ключ",
                 f"🧠 Каталог моделей: {snapshot.get('catalog', {}).get('total', 0)}",
                 f"Проверено: {snapshot['validation']['processed']} · LIVE: {snapshot['validation']['live']}",
                 f"Последняя: {html.escape(str(snapshot['validation']['last']))}", self.BAR,
                 f"Поиск: {'ВКЛ' if snapshot['scan_enabled'] else 'ВЫКЛ'} · {'выполняется' if scan.get('running') else 'ожидает'}",
                 f"Последний цикл: +{scan.get('new', 0)} · запросов {scan.get('queries', 0)}",
                 f"GitHub tokens: {tokens['total']} · off {tokens['disabled']} · cooldown {tokens['cooling_down']}",
                 f"Uptime: {snapshot['uptime'] // 60} мин", self.BAR, "<b>LIVE по провайдерам</b>"]
        providers = self.db.provider_counts()
        lines.extend(f"• {html.escape(row['provider'])}: {row['n']} · мин {row['best']} мс" for row in providers)
        if not providers:
            lines.append("• пока нет")
        errors = scan.get("errors") or []
        if errors:
            lines.append("Ошибки: " + html.escape("; ".join(str(error) for error in errors[:3]))[:300])
        return "\n".join(lines)

    def catalog_text(self) -> str:
        stats = self.db.catalog_stats()
        start, end = target_window()
        lines = [f"<b>🧠 Каталог моделей</b> · {stats.get('total', 0)}", self.BAR,
                 f"Окно свежести: <code>{html.escape(start)}…{html.escape(end)}</code>",
                 f"💬 text {stats.get('text', 0)} · 🖼 {stats.get('image', 0)} · "
                 f"🎬 {stats.get('video', 0)} · 🔊 {stats.get('tts', 0)}", self.BAR]
        for kind, title in (("text", "Текстовые"), ("image", "Image"), ("video", "Video"), ("tts", "TTS")):
            models = self.db.catalog_models(12, kind=kind)
            if not models:
                continue
            lines.append(f"<b>{title}</b>")
            lines.extend(f"• <code>{html.escape(model)}</code>" for model in models)
        if stats.get("total", 0) == 0:
            lines.append("Пока пусто: каталог пополняется из /models и свежих находок.")
        return "\n".join(lines)

    def admin_text(self) -> str:
        return (f"<b>🛠 Админка владельца</b>\n{self.BAR}\nID: <code>{self.settings.owner_id}</code>\n"
                f"Потоки проверки: <b>{self.value('validation_workers')}</b>\n"
                f"Запросов за цикл: <b>{self.value('query_batch')}</b>\n"
                f"Интервал поиска: <b>{self.value('scan_interval_min')} мин</b>\n"
                f"Автоочистка: <b>{self.value('retention_days')} дня</b>\n\nНастройки применяются без перезапуска.")

    def admin_keyboard(self) -> Any:
        rows = []
        for name in ("validation_workers", "query_batch", "scan_interval_min"):
            rows.append([("➖", f"set:{name}:-1"), (f"{self.SETTING_LABELS[name]}: {self.value(name)}", "noop"),
                         ("➕", f"set:{name}:1")])
        days = self.value("retention_days")
        rows.extend([
            [("3 дня" + (" ✅" if days == 3 else ""), "set:retention_days:3"),
             ("4 дня" + (" ✅" if days == 4 else ""), "set:retention_days:4")],
            [("🧠 Каталог моделей", "catalog"), ("🌐 Online smoke-test", "smoke")],
            [("🔐 GitHub tokens", "tokens"), ("⚙️ Автотюнинг", "status")],
            [("🗄 База", "dbinfo"), ("📜 Журнал", "audit")],
            [("🧹 Очистить сейчас", "cleanup:auto"), ("🗑 Удалить не-LIVE", "confirm:purge_dead")],
            [("⚠️ Очистить всё", "confirm:purge_all"), ("🏠 Меню", "main")],
        ])
        return self.markup(rows)

    def action_scan(self, call: Any, args: tuple[str, ...]) -> None:
        mode = args[0] if args else "toggle"
        if mode == "toggle":
            self.controller.set_scanning(not self.controller.scanning_enabled(), self.settings.owner_id)
        elif mode == "once":
            if not self.settings.gh_tokens:
                with contextlib.suppress(Exception):
                    self.bot.answer_callback_query(call.id, "Добавьте GH_TOKEN_1 в .env", show_alert=True)
                return
            self.controller.force_scan(self.settings.owner_id)
        self.safe_edit(call, self.main_text(), self.main_keyboard())

    def action_recheck(self, call: Any, args: tuple[str, ...]) -> None:
        if args and args[0].isdigit():
            count = self.db.set_recheck(int(args[0]))
            back = args[1] if len(args) > 1 else "l0"
            kind, status, page = parse_back(back)
            target = f"cat:{status}:{page}" if kind == "cat" else f"live:{page}"
            self.safe_edit(call, f"🔄 В очередь: {count}.", self.back_keyboard(target))
        else:
            count = self.db.set_recheck()
            self.safe_edit(call, f"🔄 В очередь: {count}.\n\n" + self.main_text(), self.main_keyboard())

    def action_setting(self, call: Any, args: tuple[str, ...]) -> None:
        if len(args) != 2 or args[0] not in self.SETTING_LIMITS:
            return
        name = args[0]
        low, high = self.SETTING_LIMITS[name]
        try:
            raw = int(args[1])
        except ValueError:
            return
        value = max(low, min(high, raw if name == "retention_days" else self.value(name) + raw))
        self.db.kv_set(name, value)
        self.db.audit("setting_changed", f"{name}={value}", self.settings.owner_id)
        self.safe_edit(call, self.admin_text(), self.admin_keyboard())

    def tokens_text(self) -> str:
        status = self.controller.discovery.tokens.status()
        lines = ["<b>🔐 GitHub API</b>", self.BAR, f"GH_TOKEN_*: <b>{status['total']}</b>",
                 f"Отключено (401): <b>{status['disabled']}</b>", f"Cooldown: <b>{status['cooling_down']}</b>",
                 self.BAR, "Значения не выводятся в чат или журнал."]
        lines.extend(f"• GH_TOKEN_{index + 1}: скрыт" for index in range(status["total"]))
        return "\n".join(lines)

    def audit_text(self) -> str:
        lines = ["<b>📜 Последние события</b>", self.BAR]
        rows = self.db.audit_rows()
        lines.extend(f"• <code>{utc_iso(row['created_at'])}</code> {html.escape(row['event'])}\n"
                     f"  {html.escape(row['detail'] or '—')}" for row in rows)
        if not rows:
            lines.append("Событий пока нет.")
        return "\n".join(lines)

    def dbinfo_text(self) -> str:
        stats = self.db.db_stats()
        size = self.db.path.stat().st_size if self.db.path.exists() else 0
        lines = ["<b>🗄 SQLite</b>", self.BAR, f"Файл: <code>{html.escape(str(self.db.path))}</code>",
                 f"Размер: {size / 1024:.1f} KiB · integrity {self.db.integrity_check()}", self.BAR]
        lines.extend(f"{name}: <b>{count}</b>" for name, count in stats.items())
        return "\n".join(lines)

    def action_cleanup(self, call: Any, args: tuple[str, ...]) -> None:
        result = self.db.cleanup(self.value("retention_days"))
        self.safe_edit(call, "🧹 Выполнено:\n" + html.escape(safe_json(result)), self.back_keyboard("admin"))

    def action_confirm(self, call: Any, args: tuple[str, ...]) -> None:
        if not args:
            return
        operation = args[0]
        if operation == "delete_key":
            if len(args) < 2 or not args[1].isdigit():
                return
            key_id = int(args[1])
            back = args[2] if len(args) > 2 else "l0"
            if len(args) == 3:
                self.safe_edit(call, f"🗑 Удалить #{key_id}?",
                               self.markup([[("✅ Удалить", f"confirm:delete_key:{key_id}:{back}:yes")],
                                            [("❌ Отмена", f"key:{key_id}:{back}")]]))
                return
            deleted = self.db.delete_key(key_id) if len(args) > 3 and args[3] == "yes" else False
            kind, status, page = parse_back(back)
            target = f"cat:{status}:{page}" if kind == "cat" else f"live:{page}"
            self.safe_edit(call, "🗑 Удалено." if deleted else "Запись занята проверкой.", self.back_keyboard(target))
            return
        if operation not in {"purge_dead", "purge_all"}:
            return
        if len(args) == 1:
            text = "Удалить DEAD, RETRY и QUOTA? LIVE сохранятся." if operation == "purge_dead" else "⚠️ Удалить ВСЕ ключи и статистику?"
            self.safe_edit(call, text, self.markup([[("✅ Подтверждаю", f"confirm:{operation}:yes")], [("❌ Отмена", "admin")]]))
            return
        count = (self.db.purge_dead() if operation == "purge_dead" else self.db.purge_all()) if args[1] == "yes" else 0
        self.safe_edit(call, f"🗑 Удалено: {count}.", self.back_keyboard("admin"))

    def action_smoke(self, call: Any, args: tuple[str, ...]) -> None:
        self.safe_edit(call, "🌐 Выполняются два реальных запроса: GitHub rate_limit и grep.app…", self.back_keyboard("admin"))
        report = self.controller.discovery.smoke_test()
        github = report["github"]
        grep = report["grep_app"]
        text = (f"<b>🌐 Online smoke-test</b>\n{self.BAR}\n"
                f"GitHub: {'✅' if github.get('ok') else '❌'} {html.escape(str(github.get('http', github.get('detail', '-'))))}\n"
                f"grep.app: {'✅' if grep.get('ok') else '❌'} {html.escape(str(grep.get('detail', '-')))}\n"
                f"Новых кандидатов: <b>{report['new_candidates']}</b>\n"
                "Это проверка источников, не массовый цикл поиска.")
        self.bot.send_message(call.message.chat.id, text, reply_markup=self.back_keyboard("admin"))

    def send_export(self, chat_id: int) -> None:
        path, count = export_live_file(self.db)
        self.db.audit("live_export", f"LIVE: {count}", self.settings.owner_id)
        with path.open("rb") as file_obj:
            self.bot.send_document(chat_id, file_obj, caption=f"📄 LIVE: {count} · подтверждённые ключи.",
                                   reply_markup=self.main_keyboard())

    def help_text(self) -> str:
        return (f"<b>ℹ️ Как это работает</b>\n{self.BAR}\n"
                "1. GitHub Code/Gist/Repo/Commit и grep.app дают кандидатов.\n"
                "2. GET /models только выбирает модель; LIVE он не даёт.\n"
                "3. POST <code>2+2=?</code>; в ответе должно быть самостоятельное <b>4</b>.\n"
                "4. Пустой HTTP 200, reasoning-only и неверная арифметика отклоняются.\n"
                "5. ID модели проверяется на оригинальность: выдуманное имя не даёт LIVE.\n"
                "6. Relay, отвечающий 200 на неверный ключ, блокируется.\n"
                "7. Любая ошибка 3xx–5xx классифицируется: причина + решение + повтор.\n"
                "8. Модели: text, image, video, tts (media-проверка отдельным endpoint).\n"
                "9. LIVE перепроверяется; неудачные записи чистятся через 3–4 дня.\n"
                "10. Полные ключи доступны только OWNER_ID в private chat.\n"
                f"{self.BAR}\nКоманды: /menu /live /status /scan /stop /export /admin")

    def run(self) -> None:
        delay = self.POLL_RETRY_START
        while not self.controller.stop_event.is_set():
            try:
                skip_pending = os.getenv("POLLING_SKIP_PENDING", "1").strip().lower() not in {"0", "false", "no"}
                self.bot.infinity_polling(timeout=30, long_polling_timeout=25, skip_pending=skip_pending,
                                          allowed_updates=["message", "callback_query"])
                if not self.controller.stop_event.is_set():
                    delay = self.POLL_RETRY_START
            except Exception as exc:
                LOG.warning("Telegram polling: %s; повтор через %.1f с", type(exc).__name__, delay)
                if self.controller.stop_event.wait(delay + random.random() * 0.35):
                    break
                delay = min(60.0, max(self.POLL_RETRY_START, delay * 2))


# ---------------------------------------------------------------------------
# Offline tests and online diagnostics
# ---------------------------------------------------------------------------
class OfflineNetworkGuard:
    def __enter__(self) -> "OfflineNetworkGuard":
        self._connect = socket.socket.connect
        self._create = socket.create_connection
        original = self._connect

        def blocked(sock: Any, address: Any, *args: Any, **kwargs: Any) -> Any:
            host = address[0] if isinstance(address, tuple) else str(address)
            if os.getenv("UNSEENR_TEST_LOOPBACK", "0") in {"1", "true", "yes"} and str(host).strip("[]") in {"127.0.0.1", "localhost", "::1"}:
                return original(sock, address, *args, **kwargs)
            raise AssertionError("Offline selftest попытался открыть сеть")

        def blocked_create(address: Any, *args: Any, **kwargs: Any) -> Any:
            host = address[0] if isinstance(address, tuple) else str(address)
            if os.getenv("UNSEENR_TEST_LOOPBACK", "0") in {"1", "true", "yes"} and str(host).strip("[]") in {"127.0.0.1", "localhost", "::1"}:
                sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                return original(sock, address, *args, **kwargs) or sock
            raise AssertionError("Offline selftest попытался открыть сеть")
        socket.socket.connect = blocked  # type: ignore[method-assign]
        socket.create_connection = blocked_create  # type: ignore[assignment]
        return self

    def __exit__(self, *exc: Any) -> bool:
        socket.socket.connect = self._connect  # type: ignore[method-assign]
        socket.create_connection = self._create  # type: ignore[assignment]
        return False


class FakeTransport:
    def __init__(self):
        self.routes: dict[tuple[str, str], Any] = {}
        self.calls: list[tuple[str, str, dict[str, Any]]] = []

    def add(self, method: str, url: str, response: Any) -> None:
        self.routes[(method.lower(), url)] = response

    def _request(self, method: str, url: str, **kwargs: Any) -> HttpResponseLike:
        self.calls.append((method, url, kwargs))
        route = self.routes.get((method.lower(), url))
        if route is None:
            return HttpResponseLike(404, "not found")
        if callable(route):
            return route(kwargs)
        if isinstance(route, list):
            return route.pop(0) if route else HttpResponseLike(404, "fixture exhausted")
        return route

    def get(self, url: str, **kwargs: Any) -> HttpResponseLike:
        return self._request("get", url, **kwargs)

    def post(self, url: str, **kwargs: Any) -> HttpResponseLike:
        return self._request("post", url, **kwargs)


def json_response(status: int, payload: Any, headers: Optional[dict[str, str]] = None) -> HttpResponseLike:
    return HttpResponseLike(status, safe_json(payload), headers or {}, payload)


class UnseenRTests(unittest.TestCase):
    TEST_SECRET = "sk-proj-Q7mX2vR9kL4pT8wZ3yC6bN1hF5sD0gJ7uK4eA6cV8"

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="unseenr-selftest-")
        self.settings = dataclasses.replace(
            CFG, db_path=Path(self.temp.name) / "test.db", owner_id=123456,
            bot_token="123456:ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghi",
            gh_tokens=("gh-token-a", "gh-token-b"), validation_models=2, validation_bases=1,
            probe_timeout=0.01, request_timeout=0.01, master_key="offline-test-master-key")
        self.storage = SecureStorage(self.settings.master_key, self.settings.bot_token)
        self.db = Database(self.settings.db_path, self.storage)
        self.http = FakeTransport()
        self.validator = Validator(self.settings, self.http, self.storage)

    def tearDown(self) -> None:
        self.db.close()
        self.temp.cleanup()

    def add_key(self, provider: str = "OpenAI", base: str = "https://relay.example.org/v1") -> sqlite3.Row:
        self.db.add_candidates([Candidate(provider, self.TEST_SECRET, base, "offline-fixture", "https://source.invalid/item")])
        claimed = self.db.claim_batch(1)
        self.assertEqual(1, len(claimed))
        return claimed[0]

    def authenticating_routes(self, base: str, answer: Any = "4") -> None:
        self.http.add("get", base + "/models", json_response(200, {"data": [{"id": "gpt-6.2-astra"}]}))

        mutated = mutate_key(self.TEST_SECRET)

        def completion(kwargs: dict[str, Any]) -> HttpResponseLike:
            authorization = kwargs["headers"]["Authorization"]
            if authorization != f"Bearer {self.TEST_SECRET}":
                return json_response(401, {"error": "bad key"})
            return json_response(200, answer if isinstance(answer, dict)
                                 else {"choices": [{"message": {"content": answer}}]})
        self.http.add("post", base + "/chat/completions", completion)

    def test_arithmetic_answers(self) -> None:
        for answer in ("4", "Ответ: 4", "2+2=4", "**4**", "\\boxed{4}", "четыре", "Four.", "Результат равен 4!"):
            self.assertTrue(arithmetic_answer_ok(answer), answer)
        for answer in ("", "2", "22", "14", "4.5", "3,4", "только reasoning", "Error: no upstream"):
            self.assertFalse(arithmetic_answer_ok(answer), answer)

    def test_model_matching(self) -> None:
        accepted = ("gpt-6.3-astra", "claude-sonnet-4-5", "claude-sonnet-5.5", "kimi-k3.1-pro",
                    "MiniMax-M4", "glm-5.3-flash", "qwen4-max", "deepseek-ai/DeepSeek-V4.1-Flash")
        rejected = ("gpt-5.6-sol", "claude-sonnet-4", "kimi-k2.5", "MiniMax-M3", "glm-4.6",
                    "qwen3-max", "deepseek-v3", "grok-4", "nvidia-gpt-6", "gpt-6-embedding")
        self.assertTrue(all(is_target_model(model) for model in accepted))
        self.assertFalse(any(is_target_model(model) for model in rejected))

    def test_openai_and_anthropic_response_parsing(self) -> None:
        self.assertEqual("4", parse_openai_answer({"choices": [{"message": {"content": "4"}}]}))
        self.assertEqual("4", parse_openai_answer({"choices": [{"message": {"content": [{"text": "4"}]}}]}))
        self.assertEqual("4", parse_openai_answer({"output_text": "4"}))
        self.assertEqual("", parse_openai_answer({"choices": [{"message": {"content": None, "reasoning_content": "4"}}]}))
        self.assertEqual("4", parse_anthropic_answer({"content": [{"type": "text", "text": "4"}]}))
        self.assertEqual("", parse_anthropic_answer({"content": []}))

    def test_models_are_discovery_only(self) -> None:
        self.assertEqual(["gpt-6.1", "kimi-k3.1-pro"], parse_models(
            {"data": [{"id": "gpt-6.1"}, {"id": "gpt-5"}, {"id": "kimi-k3.1-pro"}]}))
        self.assertEqual([], parse_models({"data": "wrong"}))

    def test_extraction_and_deduplication(self) -> None:
        text = (f"OPENAI_BASE_URL=https://relay.example.org/v1\nOPENAI_API_KEY={self.TEST_SECRET}\n"
                "MODEL=gpt-6.2-astra\n" + f"OPENAI_API_KEY={self.TEST_SECRET}")
        found = extract_candidates(text)
        self.assertEqual(1, len(found))
        self.assertEqual("https://relay.example.org/v1", found[0].base_url)
        self.assertEqual("gpt-6.2-astra", found[0].context_model)
        self.assertEqual((1, 0), self.db.add_candidates(found))
        self.assertEqual((0, 1), self.db.add_candidates(found))

    def test_arbitrary_provider_and_versioned_bases(self) -> None:
        bases = ("https://relay.custom-domain.io/v1", "https://relay.custom-domain.io/v2",
                 "https://relay.custom-domain.io/api/v1", "https://relay.custom-domain.io/api/v3",
                 "https://relay.custom-domain.io/openai/v1",
                 "https://relay.custom-domain.io/compatible-mode/v1",
                 "https://relay.custom-domain.io/api/paas/v4")
        for base in bases:
            text = f"API_BASE={base}/chat/completions\nAPI_KEY=Q7mX2vR9kL4pT8wZ3yC6bN1hF5sD0gJ7\nMODEL=gpt-6.2-astra"
            found = extract_candidates(text)
            self.assertEqual(1, len(found), base)
            self.assertEqual(base, found[0].base_url)
            self.assertEqual("Generic", found[0].provider)
            self.assertEqual("auto", api_style(found[0].provider, base))
        self.assertEqual("relay.custom-domain.io", provider_label("Generic", bases[0]))

    def test_openai_responses_auto_protocol(self) -> None:
        base = "https://relay.custom-domain.io/api/v2"
        self.http.add("post", base + "/chat/completions", json_response(404, {"error": "unknown endpoint"}))
        self.http.add("post", base + "/responses", json_response(200, {"output_text": "4"}))
        result = self.validator.probe(base, "Generic", self.TEST_SECRET, "gpt-6.2-astra")
        self.assertEqual("ok", result.kind)
        self.assertEqual("responses", result.protocol)
        self.assertEqual("4", result.answer)

    def test_anthropic_compatible_custom_base(self) -> None:
        base = "https://claude-relay.custom-domain.io/api/v1"
        self.http.add("post", base + "/messages", json_response(200, {"content": [{"type": "text", "text": "4"}]}))
        result = self.validator.probe(base, "Generic", self.TEST_SECRET, "claude-sonnet-5")
        self.assertEqual("ok", result.kind)
        self.assertEqual("anthropic", result.protocol)
        self.assertIn("x-api-key", self.http.calls[-1][2]["headers"])

    def test_mutated_key_preserves_shape(self) -> None:
        changed = mutate_key(self.TEST_SECRET)
        self.assertNotEqual(self.TEST_SECRET, changed)
        self.assertEqual(key_shape(self.TEST_SECRET), key_shape(changed))
        self.assertEqual(key_head(self.TEST_SECRET), key_head(changed))

    def test_generic_without_base_rejected(self) -> None:
        self.assertEqual([], extract_candidates("api_key=Q7mX2vR9kL4pT8wZ3yC6bN1hF5sD0gJ7"))

    def test_fake_keys_and_base_normalization(self) -> None:
        self.assertTrue(is_fake_secret("sk-your-api-key-here-xxxxxxxxxxxxxxxxxxxx"))
        self.assertFalse(is_fake_secret(self.TEST_SECRET))
        self.assertEqual("https://api.openai.com/v1", normalize_base_url("https://api.openai.com/v1/chat/completions"))
        self.assertEqual("", normalize_base_url("http://relay.example.org/v1"))
        self.assertEqual("", normalize_base_url("https://user:pass@host.example.org/v1"))

    def test_successful_real_answer_marks_live(self) -> None:
        row = self.add_key()
        self.authenticating_routes(row["base_url"])
        result = self.validator.process(row, self.db)
        self.assertEqual(LIVE, result.status)
        stored = self.db.get_key(row["id"])
        self.assertGreater(stored["latency_ms"], 0)
        self.assertEqual("gpt-6.2-astra", valid_proof(stored)["model"])

    def test_empty_200_and_reasoning_are_not_live(self) -> None:
        for payload in ({"choices": []}, {"choices": [{"message": {"content": None, "reasoning_content": "4"}}]}):
            row = self.add_key()
            self.authenticating_routes(row["base_url"], payload)
            self.assertNotEqual(LIVE, self.validator.process(row, self.db).status)
            self.db.delete_key(row["id"])

    def test_wrong_arithmetic_is_not_live(self) -> None:
        row = self.add_key()
        self.authenticating_routes(row["base_url"], "2")
        self.assertNotEqual(LIVE, self.validator.process(row, self.db).status)

    def test_noauth_relay_rejected(self) -> None:
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(200, {"data": [{"id": "gpt-6.2-astra"}]}))
        self.http.add("post", base + "/chat/completions", json_response(200, {"choices": [{"message": {"content": "4"}}]}))
        self.assertNotEqual(LIVE, self.validator.process(row, self.db).status)
        self.assertTrue(self.validator.untrusted)

    def test_denied_models_but_real_completion_wins(self) -> None:
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(403, {"error": "models disabled"}))
        mutated = mutate_key(self.TEST_SECRET)
        self.http.add("post", base + "/chat/completions", lambda kwargs: (
            json_response(401, {"error": "bad key"}) if kwargs["headers"]["Authorization"] != f"Bearer {self.TEST_SECRET}"
            else json_response(200, {"choices": [{"message": {"content": "4"}}]})))
        self.assertEqual(LIVE, self.validator.process(row, self.db).status)

    def test_models_denial_alone_does_not_mark_dead(self) -> None:
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(403, {"error": "models disabled"}))
        self.http.add("post", base + "/chat/completions", lambda kwargs: (
            json_response(401, {"error": "bad key"}) if kwargs["headers"]["Authorization"].endswith(BOGUS_PROBE_KEY)
            else json_response(404, {"error": "model_not_found"})))
        result = self.validator.process(row, self.db)
        self.assertEqual(RETRY, result.status)
        self.assertEqual(1, result.evidence["models_denied"])
        self.assertEqual([], result.evidence["completion_denials"])

    def test_completion_denial_has_http_evidence(self) -> None:
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(200, {"data": [{"id": "gpt-6.2-astra"}]}))
        self.http.add("post", base + "/chat/completions", json_response(401, {"error": "invalid api key"}))
        result = self.validator.process(row, self.db)
        self.assertEqual(DEAD, result.status)
        self.assertTrue(result.evidence["completion_denials"])
        history = self.db.one("SELECT evidence_json FROM check_history WHERE key_id=? ORDER BY id DESC", (row["id"],))
        self.assertEqual(401, parse_json(history["evidence_json"], {})["completion_denials"][0]["http"])

    def test_error_classification(self) -> None:
        self.assertEqual("quota", error_kind(429, "insufficient_quota"))
        self.assertEqual("ratelimit", error_kind(429, "slow down"))
        self.assertEqual("badmodel", error_kind(404, "model_not_found"))
        self.assertEqual("transient", error_kind(503, "busy"))

    def test_database_requires_proof(self) -> None:
        row = self.add_key()
        with self.assertRaises(ValueError):
            self.db.record_check(row["id"], LIVE, "bad", "", proof={"model": "gpt-6", "answer": "2"}, latency_ms=10)
        with self.assertRaises(ValueError):
            self.db.record_check(row["id"], LIVE, "bad", "", proof={"model": "gpt-6", "answer": "4"}, latency_ms=10)

    def test_secret_encryption_and_tamper_detection(self) -> None:
        row = self.add_key()
        self.assertTrue(SecureStorage.is_encrypted(row["secret"]))
        self.assertNotIn(self.TEST_SECRET, row["secret"])
        self.assertEqual(self.TEST_SECRET, self.db.key_secret(row))
        blob = self.storage.encrypt(self.TEST_SECRET)
        with self.assertRaises(ValueError):
            self.storage.decrypt(blob[:-2] + "AA")

    def test_card_separates_answered_and_discovered(self) -> None:
        row = self.add_key()
        proof = {"model": "gpt-6.2-astra", "answer": "4", "protocol": "responses",
                 "answered": [["gpt-6.2-astra", "4"], ["kimi-k3.1-pro", "Ответ: 4"]]}
        self.db.record_check(row["id"], LIVE, "ok", row["base_url"],
                             discovered_models=["glm-5.3-flash"], proof=proof, latency_ms=42)
        stored = self.db.get_key(row["id"])
        card = format_key_card(stored, self.db)
        self.assertIn("Ответили · 2", card)
        self.assertIn("kimi-k3.1-pro", card)
        self.assertIn("Обнаружены", card)
        self.assertIn("responses", card)
        self.assertEqual(2, len(answered_models(valid_proof(stored))))

    def test_export_rechecks_proof(self) -> None:
        row = self.add_key()
        proof = {"model": "gpt-6.2-astra", "answer": "4", "answered": [["gpt-6.2-astra", "4"]]}
        self.db.record_check(row["id"], LIVE, "ok", row["base_url"], proof=proof, latency_ms=42)
        text, count = export_live_text(self.db)
        self.assertEqual(1, count)
        self.assertIn("[1] relay.example.org", text)
        self.assertIn("MODEL: gpt-6.2-astra | 42 мс | auto | ответ: 4", text)
        self.db.execute("UPDATE keys SET proof_json=? WHERE id=?", (safe_json({"model": "gpt-6", "answer": "2"}), row["id"]))
        self.assertEqual(0, export_live_text(self.db)[1])

    def test_fake_model_id_never_live(self) -> None:
        self.assertFalse(model_authentic("totally-fake-model"))
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(200, {"data": [{"id": "totally-fake-model"}]}))
        self.http.add("post", base + "/chat/completions", lambda kwargs: (
            json_response(401, {"error": "bad key"}) if kwargs["headers"]["Authorization"].endswith(BOGUS_PROBE_KEY)
            else json_response(200, {"choices": [{"message": {"content": "4"}}]})))
        result = self.validator.process(row, self.db)
        self.assertEqual(RETRY, result.status)
        self.assertIsNone(valid_proof(self.db.get_key(row["id"])))

    def test_universal_base_urls(self) -> None:
        cases = {
            "https://api.x.dev/v1/chat/completions": "https://api.x.dev/v1",
            "https://api.x.dev/api/paas/v4": "https://api.x.dev/api/paas/v4",
            "https://api.x.dev/openai/v1": "https://api.x.dev/openai/v1",
            "https://api.x.dev/compatible-mode/v1": "https://api.x.dev/compatible-mode/v1",
            "https://api.x.dev/custom/path/v9": "https://api.x.dev/custom/path/v9",
            "https://api.x.dev/v1/images/generations": "https://api.x.dev/v1",
            "https://api.x.dev/v1/audio/speech": "https://api.x.dev/v1",
            "https://api.x.dev/v1/responses": "https://api.x.dev/v1",
            "https://api.x.dev/v2": "https://api.x.dev/v2",
            "https://api.x.dev/projects/p/deployments": "https://api.x.dev/projects/p/deployments",
        }
        for raw, expected in cases.items():
            self.assertEqual(expected, normalize_base_url(raw), raw)
        self.assertEqual("", normalize_base_url("https://example.com/v1"))
        self.assertEqual("", normalize_base_url("http://api.x.dev/v1"))
        self.assertEqual("", normalize_base_url("https://u:p@api.x.dev/v1"))

    def test_generic_bias_moves_relay_to_generic(self) -> None:
        self.db.add_candidates([Candidate("OpenAI", "sk-proj-BiasKeyXq7vN2mR9kL4pT8wZ3yC6bH5ff",
                                         "https://relay.example.org/v1", "t", "u")])
        row = self.db.one("SELECT provider FROM keys WHERE base_url=?", ("https://relay.example.org/v1",))
        self.assertEqual("Generic", row["provider"])

    def test_model_catalog_learns_and_ranks(self) -> None:
        self.db.learn_models(["gpt-6.2-astra", "veo-3", "gpt-image-1", "text-embedding-3-small"], "test")
        self.db.learn_models(["gpt-6.2-astra"], "test")
        stats = self.db.catalog_stats()
        self.assertGreaterEqual(stats["total"], 3)
        self.assertEqual(1, stats["image"])
        self.assertEqual(1, stats["video"])
        self.assertEqual("gpt-6.2-astra", self.db.catalog_models(1)[0])
        self.assertIn("gpt-image-1", self.db.catalog_models(10, kind="image"))

    def test_notify_dedupe(self) -> None:
        row = self.add_key()
        self.assertTrue(self.db.notify_once(row["id"], 60))
        self.assertFalse(self.db.notify_once(row["id"], 60))

    def test_auto_tune_reduces_on_network_errors(self) -> None:
        from types import SimpleNamespace
        controller = Controller(dataclasses.replace(
            CFG, owner_id=1, bot_token="123456:ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghi",
            master_key="x", auto_tune=True), self.db)
        self.db.kv_set("validation_workers", "8")
        bad = [SimpleNamespace(status=RETRY, detail="Сеть: ConnectionError")] * 8
        controller.auto_tune(8, 5.0, bad)
        self.assertLess(int(self.db.kv_get("validation_workers")), 8)
        good = [SimpleNamespace(status=DEAD, detail="401")] * 8
        controller.auto_tune(8, 0.5, good)
        self.assertGreaterEqual(int(self.db.kv_get("validation_workers")), 2)

    def test_target_window_is_configured(self) -> None:
        start, end = target_window()
        self.assertRegex(start, r"^\d{4}-\d{2}-\d{2}$")
        self.assertRegex(end, r"^\d{4}-\d{2}-\d{2}$")
        self.assertLess(start, end)

    def test_media_model_kinds(self) -> None:
        for name, kind in (("gpt-6.2-astra", "text"), ("gpt-image-1", "image"), ("dall-e-3", "image"),
                           ("veo-3", "video"), ("sora-2", "video"), ("kling-v2", "video"),
                           ("tts-1", "tts"), ("gpt-4o-mini-tts", "tts")):
            self.assertEqual(kind, model_kind(name), name)
            self.assertTrue(is_target_model(name), name)
        self.assertEqual("", model_kind("text-embedding-3-small"))
        self.assertFalse(is_target_model("nvidia-nemotron-4"))

    def test_model_authenticity_rejects_fake_ids(self) -> None:
        self.assertFalse(model_authentic("model"))
        self.assertFalse(model_authentic("auto"))
        self.assertFalse(model_authentic("my-custom-model"))
        self.assertTrue(model_authentic("gpt-6.2-astra"))
        self.assertTrue(model_authentic("veo-3"))
        # Подмена прокси: ответ 4 от выдуманной модели не даёт LIVE.
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(200, {"data": [{"id": "gpt-6.2-astra"}]}))
        self.http.add("post", base + "/chat/completions", lambda kwargs: (
            json_response(401, {"error": "bad key"}) if kwargs["headers"]["Authorization"].endswith(BOGUS_PROBE_KEY)
            else json_response(200, {"choices": [{"message": {"content": "4"}}]})))
        result = self.validator.process(row, self.db)
        self.assertNotEqual(LIVE, result.status)

    def test_redirect_is_classified_and_never_live(self) -> None:
        row = self.add_key()
        base = row["base_url"]
        self.http.add("get", base + "/models", json_response(302, "<html>moved</html>"))
        self.http.add("post", base + "/chat/completions", json_response(302, "<html>moved</html>"))
        result = self.validator.process(row, self.db)
        self.assertEqual(RETRY, result.status)
        self.assertEqual("redirect", error_kind(302, ""))
        self.assertIn("редирект", result.detail.lower())

    def test_every_http_error_has_policy(self) -> None:
        for code in (300, 301, 400, 401, 402, 403, 404, 405, 408, 415, 422, 429, 500, 502, 503, 504):
            kind = error_kind(code, "error")
            self.assertIn(kind, ERROR_POLICY, code)
            self.assertTrue(error_policy(kind)["action"], code)

    def test_fair_claim_keeps_live_visible(self) -> None:
        candidates = [Candidate("OpenAI", f"sk-proj-Fair{index}KeyXq7vN2mR9kL4pT8wZ3yC6bH5",
                                "https://relay.example.org/v1", "offline-fixture", f"https://source.invalid/{index}")
                      for index in range(6)]
        self.db.add_candidates(candidates)
        live = self.db.one("SELECT * FROM keys ORDER BY id LIMIT 1")
        self.db.execute("UPDATE keys SET status='LIVE',next_check_at=0 WHERE id=?", (live["id"],))
        batch = self.db.claim_batch_fair(4, {"NEW": 1, "RETRY": 1, "QUOTA": 1, "LIVE": 4})
        ids = {int(row["id"]) for row in batch}
        self.assertIn(int(live["id"]), ids)

    def test_compact_card_shows_github_source_and_error_fix(self) -> None:
        row = self.add_key()
        self.db.execute("UPDATE keys SET detail=?,base_url=? WHERE id=?",
                        ("denied: HTTP 401 invalid key", row["base_url"], row["id"]))
        source = self.db.one("SELECT * FROM sources WHERE key_id=?", (row["id"],))
        card = format_key_card(self.db.get_key(row["id"]), self.db, source=source)
        self.assertIn("💡", card)
        self.assertIn("🔗", card)
        self.assertEqual("owner/repo/…/file.py",
                         short_github("https://github.com/owner/repo/blob/main/dir/file.py"))
        self.assertEqual("source.invalid/item",
                         short_github("https://source.invalid/item"))

    def test_cleanup_and_stale_claim(self) -> None:
        row = self.add_key()
        self.db.record_check(row["id"], DEAD, "dead", row["base_url"])
        self.db.execute("UPDATE keys SET checked_at=? WHERE id=?", (time.time() - 4 * 86400, row["id"]))
        self.assertEqual(1, self.db.cleanup(3)["keys"])
        row = self.add_key()
        self.db.execute("UPDATE keys SET claimed_at=? WHERE id=?", (time.time() - 1000, row["id"]))
        self.assertEqual(1, self.db.requeue_stale_claims())
        self.assertEqual(RETRY, self.db.get_key(row["id"])["status"])

    def test_owner_private_only(self) -> None:
        ui = BotUI.__new__(BotUI)
        ui.settings = self.settings
        user = type("User", (), {"id": 123456})()
        private = type("Chat", (), {"type": "private"})()
        group = type("Chat", (), {"type": "group"})()
        self.assertTrue(ui.authorized(type("Message", (), {"from_user": user, "chat": private})()))
        self.assertFalse(ui.authorized(type("Message", (), {"from_user": user, "chat": group})()))
        self.assertFalse(ui.authorized(type("Message", (), {"from_user": None, "chat": private})()))
        outsider = type("User", (), {"id": 999})()
        self.assertFalse(ui.authorized(type("Message", (), {"from_user": outsider, "chat": private})()))

    def test_backup_integrity_and_reopen(self) -> None:
        row = self.add_key()
        target = self.db.backup(Path(self.temp.name) / "backup.db")
        self.assertTrue(target.exists())
        self.assertEqual("ok", self.db.integrity_check())
        self.db.close()
        self.db = Database(self.settings.db_path, self.storage)
        self.assertEqual(self.TEST_SECRET, self.db.key_secret(self.db.get_key(row["id"])))

    def test_netclient_security_and_close(self) -> None:
        client = NetClient(self.settings)
        session = client.session()
        self.assertFalse(session.trust_env)
        self.assertEqual(certifi.where(), session.verify)
        client.close()
        self.assertEqual([], client._sessions)

    def test_token_rotation(self) -> None:
        tokens = GitHubTokens(("a", "b", "c"), 0)
        stop = threading.Event()
        self.assertEqual([0, 1, 2], [tokens.acquire(stop)[0] for _ in range(3)])
        tokens.penalize(1, 1, disable=True)
        self.assertEqual({"total": 3, "disabled": 1, "cooling_down": 1}, tokens.status())

    def test_grep_snippet_decoding(self) -> None:
        raw = "OPENAI_API_KEY=<mark>sk-value</mark>"
        self.assertIn("sk-value", Discovery.visible_snippet(base64.b64encode(raw.encode()).decode()))

    def test_query_catalog_and_batch(self) -> None:
        self.assertGreater(len(SEARCH_QUERY_SPECS), 100)
        self.assertEqual(len(SEARCH_QUERY_SPECS), len(set(SEARCH_QUERY_SPECS)))
        self.assertGreaterEqual(len(AGGREGATOR_BASES), 100)
        picked = self.db.weighted_queries(5)
        self.assertEqual(5, len(set(picked)))

    def test_generic_bases_rotate(self) -> None:
        row = self.add_key(provider="Generic", base="")
        first = self.validator.candidate_bases(row)
        self.db.execute("UPDATE keys SET attempts=1 WHERE id=?", (row["id"],))
        second = self.validator.candidate_bases(self.db.get_key(row["id"]))
        self.assertNotEqual(first, second)

    def test_manual_scan_when_auto_disabled(self) -> None:
        controller = Controller(self.settings, self.db, self.http)
        controller.set_scanning(False)
        controller.last_scan_at = time.time()
        self.assertTrue(controller.force_scan(123456))
        self.assertTrue(controller.scan_requested.is_set())
        self.assertFalse(controller.scanning_enabled())

    def test_offline_guard_restores_socket(self) -> None:
        original_connect, original_create = socket.socket.connect, socket.create_connection
        with self.assertRaises(AssertionError):
            with OfflineNetworkGuard():
                socket.create_connection(("example.org", 443), timeout=1)
        self.assertIs(original_connect, socket.socket.connect)
        self.assertIs(original_create, socket.create_connection)

    def test_redacting_filter(self) -> None:
        import sys
        try:
            raise ValueError(f"secret {self.TEST_SECRET} leaked")
        except ValueError:
            exc_info = sys.exc_info()
        record = logging.LogRecord("unseenr", logging.ERROR, __file__, 1, "boom", (), exc_info)
        RedactingFilter().filter(record)
        self.assertNotIn(self.TEST_SECRET, record.getMessage())

    def test_polling_recovers(self) -> None:
        controller = type("State", (), {"stop_event": threading.Event()})()

        class RecoveringBot:
            def __init__(self) -> None:
                self.calls = 0

            def infinity_polling(self, **kwargs: Any) -> None:
                self.calls += 1
                if self.calls < 3:
                    raise requests.ConnectionError("closed")
                controller.stop_event.set()

        ui = BotUI.__new__(BotUI)
        ui.controller = controller
        ui.bot = RecoveringBot()
        ui.POLL_RETRY_START = 0.001
        ui.run()
        self.assertEqual(3, ui.bot.calls)


def run_selftests() -> int:
    with OfflineNetworkGuard():
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(UnseenRTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if result.wasSuccessful() else 1


def check_configuration() -> int:
    print(f"{APP_NAME} {APP_VERSION}")
    print(f"BOT_TOKEN: {'настроен' if CFG.bot_token else 'НЕ настроен'}")
    print(f"OWNER_ID: {CFG.owner_id if CFG.owner_id > 0 else 'НЕ настроен'}")
    print(f"GH_TOKEN_*: {len(CFG.gh_tokens)} (значения скрыты)")
    print(f"DB: {CFG.db_path}")
    print(f"Хранение неудач: {CFG.retention_days} дня; воркеры: {CFG.validation_workers}")
    print(f"Профиль: {CFG.speed_profile}; discovery-потоков: {CFG.discovery_workers}; "
          f"probe-потоков: {CFG.probe_parallel}; баз на ключ: {CFG.validation_bases}")
    print(f"Целевых семейств: {len(MODEL_SPECS)} текстовых + {len(MEDIA_SPECS)} media; "
          f"поисковых запросов: {len(SEARCH_QUERY_SPECS)}")
    CFG.validate_for_run()
    CFG.db_path.parent.mkdir(parents=True, exist_ok=True)
    print("Конфигурация корректна; сетевые запросы не выполнялись.")
    return 0


def audit_checks(database: Database) -> dict[str, Any]:
    """Обезличенный аудит: никаких секретов, ciphertext или полных URL источников."""
    counts = database.status_counts()
    rows = database.query("SELECT status,attempts,base_url,checked_at FROM keys")
    evidence_codes: Counter[str] = Counter()
    probes = 0
    legacy = 0
    for row in database.query("SELECT status,evidence_json FROM check_history"):
        evidence = parse_json(row["evidence_json"], {})
        if not evidence:
            legacy += 1
        probes += int(evidence.get("probes", 0) or 0)
        for item in evidence.get("completion_denials", []):
            if isinstance(item, dict):
                evidence_codes[str(item.get("http", "unknown"))] += 1
    return {
        "counts": counts, "total": len(rows),
        "dead_after_one_attempt": sum(row["status"] == DEAD and int(row["attempts"]) == 1 for row in rows),
        "history_without_evidence": legacy,
        "recorded_completion_probes": probes,
        "completion_http": dict(evidence_codes),
        "live_with_valid_proof": sum(valid_proof(row) is not None for row in database.live_rows(5000)),
        "plaintext_secrets": int(database.one("SELECT COUNT(*) AS n FROM keys WHERE secret NOT LIKE 'enc:v1:%'")["n"]),
        "integrity": database.integrity_check(),
        "note": "Старые DEAD без evidence не считаются доказанными; перепроверьте их новой версией.",
    }


def run_smoke_test(settings: Settings, database: Database) -> int:
    discovery = Discovery(settings, database)
    try:
        report = discovery.smoke_test()
        print(safe_json(report))
        return 0 if report["ok"] else 1
    finally:
        if isinstance(discovery.net, NetClient):
            discovery.net.close()


def run_live_test(settings: Settings, base: str, model: str, provider: str, secret: str) -> int:
    normalized = normalize_base_url(base, settings.allow_insecure_http)
    if not normalized:
        print("Ошибка: требуется корректный HTTPS base_url (HTTP только при ALLOW_INSECURE_HTTP=1).")
        return 2
    if not is_target_model(model):
        print("Ошибка: модель не входит в целевой каталог.")
        return 2
    validator = Validator(settings)
    try:
        if not validator.base_is_authenticating(normalized, provider):
            print(safe_json({"ok": False, "status": "UNTRUSTED_BASE", "detail": "База приняла заведомо неверный ключ"}))
            return 1
        result = validator.probe(normalized, provider, secret, model)
        report = {"ok": result.kind == "ok", "status": "LIVE" if result.kind == "ok" else result.kind.upper(),
                  "model": model if result.kind == "ok" else "", "http": result.http_status,
                  "latency_ms": result.latency_ms, "answer": answer_excerpt(result.answer, 100) if result.kind == "ok" else "",
                  "detail": result.detail}
        print(safe_json(report))
        return 0 if result.kind == "ok" else 1
    finally:
        if isinstance(validator.net, NetClient):
            validator.net.close()


# ---------------------------------------------------------------------------
# Diagnostics and application lifecycle
# ---------------------------------------------------------------------------
def acquire_instance_lock(path: Path) -> Optional[int]:
    if path.is_file():
        try:
            pid = int(path.read_text(encoding="utf-8").strip() or 0)
        except (OSError, ValueError):
            pid = 0
        if pid and pid != os.getpid():
            try:
                os.kill(pid, 0)
            except OSError:
                pid = 0
            if pid:
                return pid
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(str(os.getpid()), encoding="utf-8")
    return None


def release_instance_lock(path: Path) -> None:
    try:
        if path.is_file() and path.read_text(encoding="utf-8").strip() == str(os.getpid()):
            path.unlink()
    except OSError:
        pass


def dependency_audit() -> dict[str, Any]:
    output = {}
    for name in ("telebot", "requests", "urllib3", "certifi"):
        try:
            module = __import__(name)
            version = getattr(module, "__version__", "")
            if not version:
                from importlib.metadata import version as package_version
                version = package_version("pyTelegramBotAPI" if name == "telebot" else name)
            output[name] = {"version": version, "path": getattr(module, "__file__", "")}
        except Exception as exc:
            output[name] = {"error": type(exc).__name__}
    return output


def collect_metrics(database: Optional[Database] = None) -> dict[str, Any]:
    metrics: dict[str, Any] = {"version": APP_VERSION, "threads": threading.active_count(),
                               "thread_names": sorted(thread.name for thread in threading.enumerate()), "pid": os.getpid()}
    with contextlib.suppress(Exception):
        metrics["rss_kb"] = int(Path("/proc/self/status").read_text().split("VmRSS:")[1].split("kB")[0].strip())
    if database:
        metrics["db"] = {"path": str(database.path),
                         "size_kb": int(database.path.stat().st_size / 1024) if database.path.exists() else 0,
                         "schema": database.schema_version(), "integrity": database.integrity_check(),
                         "stats": database.db_stats(), "counts": database.status_counts()}
    metrics["extract"] = extract_stats_snapshot()
    return metrics


def provenance_report() -> dict[str, Any]:
    path = Path(__file__).resolve()
    return {"name": APP_NAME, "version": APP_VERSION, "file": str(path),
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "bytes": path.stat().st_size,
            "lines": len(path.read_text(encoding="utf-8").splitlines()),
            "dependencies": ["pyTelegramBotAPI", "requests", "certifi", "urllib3"],
            "zones": ["Configuration", "ModelCatalog", "CandidateExtractor", "NetClient", "SecureStorage",
                      "Validator", "Database", "Discovery", "Controller", "TelegramUI", "SelfTests", "Lifecycle"],
            "generated_at": utc_iso()}


def open_database(settings: Settings) -> Database:
    try:
        storage = SecureStorage(settings.master_key, settings.bot_token)
    except ValueError:
        storage = None
        LOG.error("Нет BOT_TOKEN/TOPSCAN_MASTER_KEY: секреты не будут сохраняться открытым текстом")
    database = Database(settings.db_path, storage)
    if storage is None and database.one("SELECT 1 AS ok FROM keys LIMIT 1"):
        database.close()
        raise ValueError("Для чтения существующих секретов нужен BOT_TOKEN или TOPSCAN_MASTER_KEY")
    return database


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--selftest", action="store_true", help="offline unit/integration tests без сети")
    parser.add_argument("--check-config", action="store_true", help="проверить .env без сети")
    parser.add_argument("--smoke-test", action="store_true", help="реальные GitHub/grep.app запросы")
    parser.add_argument("--live-test", action="store_true", help="проверить один ключ реальным completion")
    parser.add_argument("--base", default="", help="base_url для --live-test")
    parser.add_argument("--model", default="", help="model для --live-test")
    parser.add_argument("--provider", default="Generic", choices=tuple(PROVIDERS), help="стиль API для --live-test")
    parser.add_argument("--init-db", action="store_true")
    parser.add_argument("--export", action="store_true")
    parser.add_argument("--encrypt-secrets", action="store_true")
    parser.add_argument("--backup-db", nargs="?", const="", metavar="PATH")
    parser.add_argument("--integrity", action="store_true")
    parser.add_argument("--metrics", action="store_true")
    parser.add_argument("--audit-checks", action="store_true", help="обезличенный аудит причин LIVE/DEAD/RETRY")
    parser.add_argument("--requeue-dead", action="store_true", help="вернуть DEAD в очередь после исправления валидатора")
    parser.add_argument("--provenance", action="store_true")
    parser.add_argument("--deps", action="store_true")
    parser.add_argument("--version", action="version", version=f"{APP_NAME} {APP_VERSION}")
    args = parser.parse_args(argv)
    if args.selftest:
        return run_selftests()
    if args.check_config:
        try:
            return check_configuration()
        except ValueError as exc:
            parser.error(str(exc))
    if args.provenance:
        print(safe_json(provenance_report()))
        return 0
    if args.deps:
        print(safe_json(dependency_audit()))
        return 0
    setup_logging(CFG.log_level)
    if args.live_test:
        if not args.base or not args.model:
            parser.error("--live-test требует --base и --model")
        secret = os.getenv("UNSEENR_TEST_KEY", "").strip()
        if not secret:
            secret = getpass.getpass("API key (ввод скрыт): ").strip()
        if not secret:
            parser.error("Пустой UNSEENR_TEST_KEY")
        return run_live_test(CFG, args.base, args.model, args.provider, secret)
    database: Optional[Database] = None
    controller: Optional[Controller] = None
    try:
        database = open_database(CFG)
        if args.init_db:
            print(f"SQLite готова: {CFG.db_path}")
            return 0
        if args.export:
            path, count = export_live_file(database)
            print(f"Экспортировано {count}: {path}")
            return 0
        if args.encrypt_secrets:
            print(f"Открытых секретов зашифровано: {database.encrypt_plaintext()}")
            return 0
        if args.backup_db is not None:
            print(f"Резервная копия: {database.backup(Path(args.backup_db) if args.backup_db else None)} (integrity ok)")
            return 0
        if args.integrity:
            result = database.integrity_check()
            print(f"integrity: {result} · schema: {database.schema_version()}")
            return 0 if result == "ok" else 5
        if args.metrics:
            print(safe_json(collect_metrics(database)))
            return 0
        if args.audit_checks:
            print(safe_json(audit_checks(database)))
            return 0
        if args.requeue_dead:
            cursor = database.execute("UPDATE keys SET status='RETRY',next_check_at=0,claimed_at=NULL,"
                                      "detail='Перепроверка после улучшения классификации',updated_at=? WHERE status='DEAD'",
                                      (time.time(),))
            database.audit("dead_requeued", f"Записей: {max(0, cursor.rowcount)}")
            print(f"DEAD возвращено в очередь: {max(0, cursor.rowcount)}")
            return 0
        if args.smoke_test:
            return run_smoke_test(CFG, database)
        try:
            CFG.validate_for_run()
        except ValueError as exc:
            LOG.error("Конфигурация: %s", exc)
            return 2
        lock_path = DATA_DIR / "unseenr.pid"
        other_pid = acquire_instance_lock(lock_path)
        if other_pid:
            LOG.error("UnseenR уже запущен (PID %s)", other_pid)
            return 3
        try:
            controller = Controller(CFG, database)
            controller.start()
            ui = BotUI(CFG, database, controller)

            def shutdown(signum: int, frame: Any) -> None:
                LOG.info("Получен сигнал %s", signum)
                with contextlib.suppress(Exception):
                    ui.bot.stop_polling()
                controller.stop_event.set()

            for name in ("SIGINT", "SIGTERM"):
                if hasattr(signal, name):
                    signal.signal(getattr(signal, name), shutdown)
            LOG.info("%s %s: owner=%s, БД=%s, поиск=%s, GitHub tokens=%s", APP_NAME, APP_VERSION,
                     CFG.owner_id, CFG.db_path, controller.scanning_enabled(), len(CFG.gh_tokens))
            ui.run()
            return 0
        finally:
            if controller:
                controller.stop()
            release_instance_lock(lock_path)
    except (ValueError, sqlite3.Error) as exc:
        LOG.error("Запуск невозможен: %s", RedactingFilter.TOKEN_RE.sub("[СЕКРЕТ СКРЫТ]", str(exc)))
        return 2
    finally:
        if controller:
            controller.stop()
        if controller and isinstance(controller.validator.net, NetClient):
            controller.validator.net.close()
        if database:
            database.close()


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        raise SystemExit(130)

