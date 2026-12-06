"""
TeleRelay — Single-File Telegram Channel Inspector, Auto-Sync File Forwarder & Bot Host
=============================================================================================
Run locally or on any VPS / Railway / Render / Fly.io host:
  pip install telethon fastapi uvicorn
  python one.py

Optional environment variables (never hardcode secrets in source):
  PORT=8000
  TELEGRAM_API_ID=
  TELEGRAM_API_HASH=
  MAIN_BOT_TOKEN=            # Your main BotFather token
  TARGET_USERNAME=           # Optional: default @username to send saved messages & files to
  OWNER_ID=                  # Your numeric Telegram user ID (e.g. 1000000000)
"""

import asyncio
import base64
import html as _html
import io
import json
import math
import os
import re
import secrets
import sqlite3
import struct
import time
import zlib
from contextlib import asynccontextmanager
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

from fastapi import Depends, FastAPI, Header, HTTPException
from fastapi.responses import HTMLResponse
from pydantic import BaseModel, Field
from telethon import Button, TelegramClient, events, functions
from telethon.errors import (
    ChannelPrivateError,
    ChatForwardsRestrictedError,
    FloodWaitError,
    PasswordHashInvalidError,
    PhoneCodeExpiredError,
    PhoneCodeInvalidError,
    SessionPasswordNeededError,
)
from telethon.sessions import StringSession
from telethon.tl.types import Channel, Chat, DocumentAttributeFilename, PeerChannel, PeerChat, PeerUser, User
import uvicorn

try:
    import qrcode as _qrcode  # optional: enables PNG QR code rendering if installed
except ImportError:
    _qrcode = None


def _load_dotenv() -> None:
    """Zero-dependency .env loader (reads .env next to one.py or in CWD)."""
    candidates = [
        os.path.join(os.path.dirname(os.path.abspath(__file__)), ".env"),
        os.path.join(os.getcwd(), ".env"),
    ]
    seen = set()
    for env_path in candidates:
        real = os.path.abspath(env_path)
        if real in seen or not os.path.isfile(real):
            continue
        seen.add(real)
        try:
            with open(real, "r", encoding="utf-8") as f:
                for raw_line in f:
                    line = raw_line.strip()
                    if not line or line.startswith("#"):
                        continue
                    if line.startswith("export "):
                        line = line[7:].strip()
                    if "=" not in line:
                        continue
                    k, v = line.split("=", 1)
                    key = k.strip()
                    val = v.strip()
                    if len(val) >= 2 and ((val[0] == val[-1] == '"') or (val[0] == val[-1] == "'")):
                        val = val[1:-1]
                    if key:
                        os.environ.setdefault(key, val)
        except OSError:
            pass


_load_dotenv()

# ---------------------------------------------------------------------------
# SQLite Archive Store
# ---------------------------------------------------------------------------
DB_PATH = os.environ.get("ARCHIVE_DB_PATH", "telerelay_archive.db")
BOT_TOKEN_RE = re.compile(r"^\d{5,16}:[A-Za-z0-9_-]{20,}$")


def init_db() -> None:
    with sqlite3.connect(DB_PATH) as conn:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS archived_messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_username TEXT NOT NULL,
                forwarded_to_bot TEXT,
                chat_id INTEGER NOT NULL,
                message_id INTEGER NOT NULL,
                forward_from_title TEXT,
                forward_from_id INTEGER,
                sender_id INTEGER,
                text_content TEXT,
                media_type TEXT,
                file_name TEXT,
                created_at INTEGER NOT NULL
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS bot_settings (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS auto_sync_rules (
                rule_id TEXT PRIMARY KEY,
                source_id INTEGER NOT NULL,
                source_title TEXT NOT NULL,
                target_bot TEXT NOT NULL,
                target_bots_json TEXT NOT NULL,
                mirror_bot TEXT,
                active INTEGER NOT NULL,
                history_status TEXT NOT NULL,
                history_forwarded_count INTEGER NOT NULL,
                total_estimated INTEGER NOT NULL,
                live_forwarded_count INTEGER NOT NULL,
                last_message_id INTEGER NOT NULL DEFAULT 0,
                error_message TEXT,
                created_at REAL NOT NULL
            )
            """
        )
        conn.commit()


def db_get_setting(key: str, default: Optional[str] = None) -> Optional[str]:
    try:
        with sqlite3.connect(DB_PATH) as conn:
            row = conn.execute("SELECT value FROM bot_settings WHERE key = ?", (key,)).fetchone()
            return row[0] if row else default
    except Exception:
        return default


def db_set_setting(key: str, value: Optional[str]) -> None:
    try:
        with sqlite3.connect(DB_PATH) as conn:
            if value is None:
                conn.execute("DELETE FROM bot_settings WHERE key = ?", (key,))
            else:
                conn.execute(
                    "INSERT INTO bot_settings (key, value) VALUES (?, ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                    (key, value),
                )
            conn.commit()
    except Exception:
        pass


def save_archived_message(
    bot_username: str,
    forwarded_to_bot: Optional[str],
    chat_id: int,
    message_id: int,
    forward_from_title: str,
    forward_from_id: Optional[int],
    sender_id: Optional[int],
    text_content: str,
    media_type: str,
    file_name: Optional[str] = None,
) -> None:
    with sqlite3.connect(DB_PATH) as conn:
        conn.execute(
            """
            INSERT INTO archived_messages (
                bot_username, forwarded_to_bot, chat_id, message_id, forward_from_title,
                forward_from_id, sender_id, text_content, media_type, file_name, created_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                bot_username,
                forwarded_to_bot,
                chat_id,
                message_id,
                forward_from_title,
                forward_from_id,
                sender_id,
                text_content,
                media_type,
                file_name,
                int(time.time()),
            ),
        )
        conn.commit()


def get_archive_stats() -> Dict[str, Any]:
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        total = conn.execute("SELECT COUNT(*) AS c FROM archived_messages").fetchone()["c"]
        rows = conn.execute(
            """
            SELECT id, bot_username, forwarded_to_bot, forward_from_title,
                   text_content, media_type, file_name, created_at
            FROM archived_messages
            ORDER BY id DESC
            LIMIT 60
            """
        ).fetchall()
        return {"total": total, "recent": [dict(r) for r in rows]}


# ---------------------------------------------------------------------------
# Helpers & Session State
# ---------------------------------------------------------------------------
def normalize_bot(raw: Optional[str]) -> Optional[str]:
    if not raw:
        return None
    val = re.sub(r"^(?:https?://)?t\.me/", "", raw.strip(), flags=re.IGNORECASE)
    if not val or not re.match(r"^@?[A-Za-z0-9_]{3,64}$", val):
        return None
    return val if val.startswith("@") else f"@{val}"


def parse_target_usernames(raw: Any) -> Tuple[List[str], List[str]]:
    if raw is None:
        return [], []
    tokens = (
        [str(x).strip() for item in raw for x in re.split(r"[\s,;|\n]+", str(item or ""))]
        if isinstance(raw, list)
        else [x.strip() for x in re.split(r"[\s,;|\n]+", str(raw or ""))]
    )
    targets: List[str] = []
    invalid: List[str] = []
    seen = set()
    for tok in tokens:
        if not tok:
            continue
        norm = normalize_bot(tok)
        if not norm:
            invalid.append(tok)
            continue
        low = norm.lower()
        if low not in seen:
            seen.add(low)
            targets.append(norm)
    return targets, invalid


def format_progress_bar(done: int, total: int) -> str:
    if total <= 0:
        return "[▰▰▰▰▰▱▱▱▱▱] syncing" if done > 0 else "[▱▱▱▱▱▱▱▱▱▱] 0%"
    ratio = max(0.0, min(1.0, done / float(total)))
    pct = round(ratio * 100)
    filled = round(ratio * 10)
    return f"[{'▰' * filled}{'▱' * (10 - filled)}] {pct}%"


def escape_html(value: Any) -> str:
    return _html.escape(str(value or ""), quote=False)


def pad_cell(text: str, width: int) -> str:
    clean = " ".join(str(text or "").split())
    if len(clean) >= width:
        return f"{clean[: max(1, width - 1)]}…" if width > 1 else clean[:width]
    return clean.ljust(width, " ")


def format_info_table(rows: List[Tuple[str, str]], col1: int = 11, col2: int = 19) -> str:
    top = f"┌{'─' * (col1 + 2)}┬{'─' * (col2 + 2)}┐"
    mid = f"├{'─' * (col1 + 2)}┼{'─' * (col2 + 2)}┤"
    bot = f"└{'─' * (col1 + 2)}┴{'─' * (col2 + 2)}┘"
    lines = [top]
    for idx, (k, v) in enumerate(rows):
        lines.append(f"│ {pad_cell(k, col1)} │ {pad_cell(v, col2)} │")
        if idx == 0:
            lines.append(mid)
    lines.append(bot)
    return "\n".join(lines)


_BANNER_FONT_5X7: Dict[str, List[str]] = {
    "A": ["01110", "10001", "10001", "11111", "10001", "10001", "10001"],
    "B": ["11110", "10001", "10001", "11110", "10001", "10001", "11110"],
    "C": ["01111", "10000", "10000", "10000", "10000", "10000", "01111"],
    "D": ["11110", "10001", "10001", "10001", "10001", "10001", "11110"],
    "E": ["11111", "10000", "10000", "11110", "10000", "10000", "11111"],
    "F": ["11111", "10000", "10000", "11110", "10000", "10000", "10000"],
    "G": ["01111", "10000", "10000", "10111", "10001", "10001", "01111"],
    "H": ["10001", "10001", "10001", "11111", "10001", "10001", "10001"],
    "I": ["11111", "00100", "00100", "00100", "00100", "00100", "11111"],
    "L": ["10000", "10000", "10000", "10000", "10000", "10000", "11111"],
    "M": ["10001", "11011", "10101", "10101", "10001", "10001", "10001"],
    "N": ["10001", "11001", "10101", "10011", "10001", "10001", "10001"],
    "O": ["01110", "10001", "10001", "10001", "10001", "10001", "01110"],
    "P": ["11110", "10001", "10001", "11110", "10000", "10000", "10000"],
    "R": ["11110", "10001", "10001", "11110", "10100", "10010", "10001"],
    "S": ["01111", "10000", "10000", "01110", "00001", "00001", "11110"],
    "T": ["11111", "00100", "00100", "00100", "00100", "00100", "00100"],
    "U": ["10001", "10001", "10001", "10001", "10001", "10001", "01110"],
    "V": ["10001", "10001", "10001", "10001", "01010", "01010", "00100"],
    "W": ["10001", "10001", "10001", "10101", "10101", "11011", "10001"],
    "X": ["10001", "10001", "01010", "00100", "01010", "10001", "10001"],
    "Y": ["10001", "10001", "01010", "00100", "00100", "00100", "00100"],
    "0": ["01110", "10011", "10101", "10101", "11001", "10001", "01110"],
    "1": ["00100", "01100", "00100", "00100", "00100", "00100", "01110"],
    "2": ["01110", "10001", "00001", "00110", "01000", "10000", "11111"],
    "4": ["00010", "00110", "01010", "10010", "11111", "00010", "00010"],
    "7": ["11111", "00001", "00010", "00100", "01000", "01000", "01000"],
    ".": ["00000", "00000", "00000", "00000", "00000", "00110", "00110"],
    "/": ["00001", "00010", "00010", "00100", "01000", "01000", "10000"],
    "-": ["00000", "00000", "00000", "11111", "00000", "00000", "00000"],
    " ": ["00000", "00000", "00000", "00000", "00000", "00000", "00000"],
}

_BOT_BANNER_BYTES: Optional[bytes] = None


def _png_chunk(kind: bytes, payload: bytes) -> bytes:
    return (
        struct.pack(">I", len(payload))
        + kind
        + payload
        + struct.pack(">I", zlib.crc32(kind + payload) & 0xFFFFFFFF)
    )


def get_bot_banner_png() -> bytes:
    global _BOT_BANNER_BYTES
    if _BOT_BANNER_BYTES is not None:
        return _BOT_BANNER_BYTES

    W, H = 960, 400
    buf = bytearray(W * H * 4)

    def blend(x: int, y: int, r: int, g: int, b: int, a: float) -> None:
        if x < 0 or x >= W or y < 0 or y >= H or a <= 0.0:
            return
        alpha = min(1.0, max(0.0, a))
        inv = 1.0 - alpha
        idx = (y * W + x) * 4
        buf[idx] = int(buf[idx] * inv + r * alpha)
        buf[idx + 1] = int(buf[idx + 1] * inv + g * alpha)
        buf[idx + 2] = int(buf[idx + 2] * inv + b * alpha)
        buf[idx + 3] = 255

    def circle(cx: float, cy: float, radius: float, r: int, g: int, b: int, alpha: float) -> None:
        for py in range(max(0, int(cy - radius - 1)), min(H, int(cy + radius + 2))):
            for px in range(max(0, int(cx - radius - 1)), min(W, int(cx + radius + 2))):
                d = math.hypot(px - cx, py - cy)
                if d <= radius + 0.7:
                    edge = 1.0 if d <= radius - 0.5 else max(0.0, 1.0 - (d - (radius - 0.5)) / 1.2)
                    blend(px, py, r, g, b, alpha * edge)

    def rect(rx: int, ry: int, rw: int, rh: int, r: int, g: int, b: int, alpha: float) -> None:
        for py in range(max(0, ry), min(H, ry + rh)):
            for px in range(max(0, rx), min(W, rx + rw)):
                blend(px, py, r, g, b, alpha)

    def sparkle(cx: int, cy: int, size: int, r: int, g: int, b: int) -> None:
        for dy in range(-size, size + 1):
            for dx in range(-size, size + 1):
                star = (abs(dx) / size) ** 0.45 + (abs(dy) / size) ** 0.45
                if star < 0.72:
                    blend(cx + dx, cy + dy, r, g, b, min(1.0, (0.72 - star) * 2.2))

    def draw_text(txt: str, sx: int, sy: int, scale: int, skew: float, r: int, g: int, b: int, alpha: float = 1.0, shadow: bool = True) -> None:
        adv = round(scale * 6.2)
        cx = sx
        sh_off = max(2, round(scale * 0.45))
        for ch in txt.upper():
            glyph = _BANNER_FONT_5X7.get(ch, _BANNER_FONT_5X7[" "])
            for row_i, row_str in enumerate(glyph):
                for col_i, bit in enumerate(row_str):
                    if bit != "1":
                        continue
                    gx = cx + col_i * scale + round((7 - row_i) * scale * skew)
                    gy = sy + row_i * scale
                    if shadow:
                        rect(gx + sh_off, gy + sh_off, scale, scale, 0, 0, 0, 0.55 * alpha)
                    rect(gx, gy, scale, scale, r, g, b, alpha)
            cx += adv

    for y in range(H):
        scan = 0.88 if (y % 4 == 0) else 1.0
        row_off = y * W * 4
        dy1 = (y - H * 0.45) / H
        dy2 = (y - H * 0.35) / H
        for x in range(W):
            g1 = max(0.0, 1.0 - math.hypot((x - W * 0.25) / W, dy1) * 1.9)
            g2 = max(0.0, 1.0 - math.hypot((x - W * 0.82) / W, dy2) * 1.65)
            idx = row_off + x * 4
            buf[idx] = min(255, int((8 + g1 * 18 + g2 * 42) * scan))
            buf[idx + 1] = min(255, int((10 + g1 * 20 + g2 * 12) * scan))
            buf[idx + 2] = min(255, int((15 + g1 * 28 + g2 * 28) * scan))
            buf[idx + 3] = 255

    for gy in range(10, H - 10, 14):
        for gx in range(10, W - 10, 14):
            dr = math.hypot((gx - W * 0.82) / 300.0, (gy - H * 0.48) / 220.0)
            dl = math.hypot((gx - W * 0.12) / 260.0, (gy - H * 0.85) / 200.0)
            if dr < 1.35:
                rad = max(0.8, (1.35 - dr) * 3.8)
                rose = dr < 0.7
                circle(gx, gy, rad, 244 if rose else 185, 114 if rose else 196, 182 if rose else 212, 0.24)
            elif dl < 1.15:
                circle(gx, gy, max(0.7, (1.15 - dl) * 3.1), 148, 163, 184, 0.16)

    circle(768, 198, 128, 226, 232, 240, 0.08)
    circle(768, 198, 124, 15, 19, 28, 0.85)
    circle(768, 198, 86, 244, 114, 182, 0.14)
    circle(768, 198, 52, 56, 189, 248, 0.16)
    rect(24, 22, W - 48, 2, 148, 163, 184, 0.28)
    rect(24, H - 24, W - 48, 2, 148, 163, 184, 0.28)
    rect(24, 22, 2, H - 46, 148, 163, 184, 0.22)
    rect(W - 26, 22, 2, H - 46, 148, 163, 184, 0.22)
    rect(24, 22, 46, 4, 244, 114, 182, 0.9)
    rect(24, 22, 4, 36, 244, 114, 182, 0.9)
    rect(W - 70, H - 26, 46, 4, 56, 189, 248, 0.9)
    rect(W - 28, H - 58, 4, 36, 56, 189, 248, 0.9)
    sparkle(645, 92, 28, 255, 255, 255)
    sparkle(875, 280, 22, 244, 114, 182)
    sparkle(540, 315, 16, 186, 230, 253)
    draw_text("TELE", 68, 72, 12, 0.25, 248, 250, 252, 0.98, True)
    draw_text("RELAY BOT", 68, 174, 11, 0.25, 248, 250, 252, 0.96, True)
    rect(68, 266, 240, 4, 244, 114, 182, 0.95)
    draw_text("VERSION 2.0", 68, 286, 4, 0.15, 241, 245, 249, 0.92, True)
    draw_text("24/7 AUTO-SYNC", 68, 336, 3, 0.0, 148, 163, 184, 0.85, False)

    stride = W * 4
    raw = bytearray((stride + 1) * H)
    for y in range(H):
        dst = y * (stride + 1)
        raw[dst] = 0
        raw[dst + 1 : dst + 1 + stride] = buf[y * stride : (y + 1) * stride]

    ihdr = struct.pack(">IIBBBBB", W, H, 8, 6, 0, 0, 0)
    idat = zlib.compress(bytes(raw), 6)
    _BOT_BANNER_BYTES = (
        b"\x89PNG\r\n\x1a\n"
        + _png_chunk(b"IHDR", ihdr)
        + _png_chunk(b"IDAT", idat)
        + _png_chunk(b"IEND", b"")
    )
    return _BOT_BANNER_BYTES


def normalize_numeric_id(raw_id: Any) -> str:
    s = str(raw_id or "").strip()
    if s.startswith("-100"):
        return s[4:]
    return s.lstrip("-")


def extract_peer_numeric_id(msg: Any) -> Optional[str]:
    peer = getattr(msg, "peer_id", None)
    if isinstance(peer, PeerChannel):
        return str(peer.channel_id)
    if isinstance(peer, PeerChat):
        return str(peer.chat_id)
    if isinstance(peer, PeerUser):
        return str(peer.user_id)
    chat_id = getattr(msg, "chat_id", None)
    return normalize_numeric_id(chat_id) if chat_id is not None else None


def extract_filename(msg: Any) -> str:
    if getattr(msg, "photo", None):
        return f"photo_{msg.id}.jpg"
    doc = getattr(msg, "document", None)
    if doc:
        for attr in getattr(doc, "attributes", []) or []:
            if isinstance(attr, DocumentAttributeFilename) and attr.file_name:
                return attr.file_name
        mime = getattr(doc, "mime_type", "") or ""
        ext = mime.split("/")[-1] if "/" in mime else "bin"
        return f"file_{msg.id}.{ext}"
    return f"media_{msg.id}.bin"


def normalize_phone_number(raw: Optional[str]) -> Tuple[bool, str]:
    cleaned = re.sub(r"[\s\-().]", "", str(raw or "").strip())
    if cleaned.startswith("00"):
        cleaned = f"+{cleaned[2:]}"
    if not cleaned.startswith("+"):
        return (
            False,
            "Include '+' and your country code (example: +919876543210 for India, +14155551234 for US). Numbers without '+' fail delivery.",
        )
    if not re.match(r"^\+[1-9]\d{6,14}$", cleaned):
        return (
            False,
            "Invalid phone number format. Use +<country_code><number> (e.g. +919876543210).",
        )
    return True, cleaned


def create_user_client(api_id: int, api_hash: str, session_str: str = "") -> TelegramClient:
    return TelegramClient(
        StringSession(session_str),
        api_id,
        api_hash,
        connection_retries=12,
        retry_delay=2,
        auto_reconnect=True,
        device_model="Desktop",
        system_version="Windows 11",
        app_version="5.10.3 x64",
        lang_code="en",
        system_lang_code="en",
    )


def describe_sent_code(sent: Any) -> Dict[str, Any]:
    type_name = type(getattr(sent, "type", None)).__name__
    next_type = getattr(sent, "next_type", None)
    next_name = type(next_type).__name__ if next_type else ""
    can_resend = bool(next_name) or type_name == "SentCodeTypeApp"

    if type_name == "SentCodeTypeApp":
        return {
            "is_code_via_app": True,
            "delivery_type": "app",
            "delivery_hint": (
                "OTP sent inside your Telegram app (check the official chat from 'Telegram'). "
                "It does NOT come by SMS first—if you don't see it, click Resend via SMS or use QR Login."
            ),
            "can_resend": can_resend,
        }
    if type_name == "SentCodeTypeSms":
        return {
            "is_code_via_app": False,
            "delivery_type": "sms",
            "delivery_hint": "OTP sent via SMS to your phone number.",
            "can_resend": bool(next_name),
        }
    if type_name in ("SentCodeTypeCall", "SentCodeTypeMissedCall"):
        return {
            "is_code_via_app": False,
            "delivery_type": "call",
            "delivery_hint": "Telegram is placing an automated phone call with your verification digits.",
            "can_resend": bool(next_name),
        }
    if type_name == "SentCodeTypeFragmentSms":
        return {
            "is_code_via_app": False,
            "delivery_type": "fragment",
            "delivery_hint": (
                "Telegram routed this number through Fragment/app verification. "
                "Use QR Code Login (No OTP Needed) to sign in immediately."
            ),
            "can_resend": bool(next_name),
        }
    if type_name == "SentCodeTypeFirebaseSms":
        return {
            "is_code_via_app": False,
            "delivery_type": "firebase",
            "delivery_hint": (
                "Telegram requested mobile push verification. Tap Resend via SMS/Call "
                "or switch to QR Code Login (No OTP Needed) for instant sign-in."
            ),
            "can_resend": True,
        }
    if type_name in ("SentCodeTypeEmailCode", "SentCodeTypeSetUpEmailRequired"):
        return {
            "is_code_via_app": False,
            "delivery_type": "email",
            "delivery_hint": (
                "Telegram requested login email verification instead of SMS. "
                "Use QR Code Login (No OTP Needed) to sign in immediately."
            ),
            "can_resend": bool(next_name),
        }
    return {
        "is_code_via_app": False,
        "delivery_type": type_name,
        "delivery_hint": "Verification requested. Check Telegram app messages or SMS, or use QR Code Login.",
        "can_resend": can_resend,
    }


async def send_or_resend_code(
    client: TelegramClient,
    phone: str,
    previous_hash: Optional[str] = None,
) -> Dict[str, Any]:
    for attempt in range(2):
        try:
            if previous_hash:
                sent = await client(functions.auth.ResendCodeRequest(phone_number=phone, phone_code_hash=previous_hash))
            else:
                sent = await client.send_code_request(phone)
            if type(sent).__name__ == "SentCodeSuccess":
                raise RuntimeError("Account already authorized; please retry.")
            info = describe_sent_code(sent)
            return {"phone_code_hash": sent.phone_code_hash, **info}
        except Exception as exc:
            msg = str(exc)
            if "AUTH_RESTART" in msg and attempt == 0:
                previous_hash = None
                continue
            if "PHONE_NUMBER_INVALID" in msg:
                raise RuntimeError("PHONE_NUMBER_INVALID — check '+' and country code (e.g. +919876543210).")
            if "PHONE_NUMBER_BANNED" in msg:
                raise RuntimeError("Telegram reported this phone number is banned.")
            if "PHONE_NUMBER_FLOOD" in msg or "FLOOD_WAIT" in msg:
                raise RuntimeError("Telegram temporarily rate-limited OTP requests for this number. Use QR Code or StringSession instead!")
            if "SEND_CODE_UNAVAILABLE" in msg:
                raise RuntimeError("Telegram blocked SMS/OTP delivery for this number/datacenter. Use QR Code or Paste StringSession!")
            raise
    raise RuntimeError("Could not request login code after retry.")


def render_qr_png_bytes(url: str) -> Optional[bytes]:
    if _qrcode is None:
        return None
    try:
        img = _qrcode.make(url)
        buf = io.BytesIO()
        img.save(buf, format="PNG")
        return buf.getvalue()
    except Exception:
        return None


@dataclass
class PendingLogin:
    client: TelegramClient
    api_id: int
    api_hash: str
    phone: str
    phone_code_hash: str
    is_code_via_app: bool = False
    delivery_type: str = "app"
    delivery_hint: str = ""
    can_resend: bool = True
    created_at: float = field(default_factory=time.time)


@dataclass
class PendingQrLogin:
    qr_id: str
    client: TelegramClient
    api_id: int
    api_hash: str
    qr_obj: Any
    login_url: str
    qr_data_url: Optional[str]
    expires: int
    status: str = "waiting"  # waiting | needs_password | authenticated | expired | error | cancelled
    session_token: Optional[str] = None
    user_info: Optional[Dict[str, Any]] = None
    error: Optional[str] = None
    cancelled: bool = False
    created_at: float = field(default_factory=time.time)


@dataclass
class AutoSyncRule:
    rule_id: str
    owner_token: str
    source_id: int
    source_title: str
    target_bot: str
    target_bots: List[str] = field(default_factory=list)
    mirror_bot: Optional[str] = None
    active: bool = True
    history_status: str = "running"
    history_forwarded_count: int = 0
    total_estimated: int = 0
    live_forwarded_count: int = 0
    last_message_id: int = 0
    wait_seconds: int = 0
    error_message: Optional[str] = None
    cancel_history: bool = False
    is_history_worker_running: bool = False
    created_at: float = field(default_factory=time.time)


def get_rule_targets(rule: AutoSyncRule) -> List[str]:
    raw_list = list(rule.target_bots or [rule.target_bot])
    if rule.mirror_bot:
        raw_list.extend(re.split(r"[\s,;|\n]+", rule.mirror_bot))
    targets, _ = parse_target_usernames(raw_list)
    return targets


@dataclass
class UserSession:
    token: str
    session_type: str  # user | bot
    client: Optional[TelegramClient]
    api_id: int
    api_hash: str
    user_id: int
    username: Optional[str]
    display_name: str
    phone: Optional[str]
    auto_rules: Dict[str, AutoSyncRule] = field(default_factory=dict)
    watcher_attached: bool = False
    created_at: float = field(default_factory=time.time)


@dataclass
class ForwardJob:
    job_id: str
    owner_token: str
    source_id: int
    source_title: str
    target_bot: str
    target_bots: List[str] = field(default_factory=list)
    mirror_bot: Optional[str] = None
    status: str = "running"
    forwarded_count: int = 0
    total_estimated: int = 0
    last_message_id: int = 0
    batch_count: int = 0
    wait_seconds: int = 0
    error_message: Optional[str] = None
    cancel_requested: bool = False
    started_at: float = field(default_factory=time.time)
    finished_at: Optional[float] = None


def get_env_creds() -> Dict[str, Any]:
    raw_api_id = os.environ.get("TELEGRAM_API_ID", "35711642").strip()
    api_hash = os.environ.get("TELEGRAM_API_HASH", "5a8ea193e7ee430f967ee26d71d05f79").strip()
    main_bot_token = (
        os.environ.get("MAIN_BOT_TOKEN", "9269240471:AAF6mDBIN8BjoBtUq3zxeTE4XFui17FDHVw").strip()
        or os.environ.get("ARCHIVE_BOT_TOKEN", "").strip()
    )
    raw_target = (
        os.environ.get("TARGET_USERNAME", "").strip()
        or os.environ.get("FORWARD_TO_BOT_USERNAME", "").strip()
    )
    parsed_targets, _ = parse_target_usernames(raw_target)
    target_username = parsed_targets[0] if parsed_targets else ""
    owner_id = os.environ.get("OWNER_ID", "5028735711").strip()

    api_id = int(raw_api_id) if raw_api_id.isdigit() and int(raw_api_id) > 0 else 0
    has_env_creds = api_id > 0 and len(api_hash) >= 8
    has_env_bots = bool(BOT_TOKEN_RE.match(main_bot_token))
    has_env_owner = bool(re.match(r"^\d{4,20}$", owner_id))

    return {
        "api_id": api_id,
        "api_hash": api_hash,
        "main_bot_token": main_bot_token,
        "target_username": target_username,
        "target_usernames": parsed_targets,
        "owner_id": owner_id,
        "has_env_creds": has_env_creds,
        "has_env_bots": has_env_bots,
        "has_env_owner": has_env_owner,
    }


PENDING_LOGINS: Dict[str, PendingLogin] = {}
PENDING_QRS: Dict[str, PendingQrLogin] = {}
SESSIONS: Dict[str, UserSession] = {}
JOBS: Dict[str, ForwardJob] = {}
ACTIVE_BOT_BY_TOKEN: Dict[str, TelegramClient] = {}
_ENV_INIT_TARGETS, _ = parse_target_usernames(
    os.environ.get("TARGET_USERNAME", "") or os.environ.get("FORWARD_TO_BOT_USERNAME", "")
)
RECEIVER_BOT_STATE: Dict[str, Any] = {
    "running": False,
    "username": None,
    "bot_token": "",
    "forward_to_bot": _ENV_INIT_TARGETS[0] if _ENV_INIT_TARGETS else None,
    "forward_to_bots": _ENV_INIT_TARGETS,
    "owner_id": os.environ.get("OWNER_ID", "").strip() or None,
    "client": None,
    "owner_session": None,
    "api_id": 0,
    "api_hash": "",
    "bot_step": "idle",
    "pending_login_id": None,
    "pending_qr_id": None,
    "channel_list": [],
    "selected_channel_ids": set(),
    "channel_page": 0,
    "last_bot_chat_id": None,
    "owner_display_name": "Owner",
    "otp_buffer": "",
    "pending_phone_candidate": None,
    "history_queue_running": False,
    "live_progress_msg_id": None,
    "progress_updater_active": False,
    "processed_msg_keys": set(),
    "processed_cb_ids": set(),
    "auth_lock": asyncio.Lock(),
    "error": None,
}


def cleanup_bot_pending_auth() -> None:
    RECEIVER_BOT_STATE["otp_buffer"] = ""
    RECEIVER_BOT_STATE["pending_phone_candidate"] = None
    pid = RECEIVER_BOT_STATE.get("pending_login_id")
    if pid and pid in PENDING_LOGINS:
        old = PENDING_LOGINS.pop(pid, None)
        if old:
            asyncio.create_task(old.client.disconnect())
    RECEIVER_BOT_STATE["pending_login_id"] = None

    qid = RECEIVER_BOT_STATE.get("pending_qr_id")
    if qid and qid in PENDING_QRS:
        old_qr = PENDING_QRS.pop(qid, None)
        if old_qr:
            old_qr.cancelled = True
            old_qr.status = "cancelled"
            asyncio.create_task(old_qr.client.disconnect())
    RECEIVER_BOT_STATE["pending_qr_id"] = None


def persist_state_to_db() -> None:
    owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
    if owner_sess and owner_sess.client:
        try:
            sess_str = owner_sess.client.session.save()
            if sess_str and len(sess_str) > 10:
                db_set_setting("user_string_session", sess_str)
        except Exception:
            pass
    else:
        db_set_setting("user_string_session", None)

    db_set_setting("forward_to_bots", json.dumps(RECEIVER_BOT_STATE.get("forward_to_bots") or []))
    chat_id = RECEIVER_BOT_STATE.get("last_bot_chat_id")
    if chat_id is not None:
        db_set_setting("last_bot_chat_id", str(chat_id))

    try:
        with sqlite3.connect(DB_PATH) as conn:
            conn.execute("DELETE FROM auto_sync_rules")
            if owner_sess:
                for r in owner_sess.auto_rules.values():
                    targets = get_rule_targets(r)
                    conn.execute(
                        """
                        INSERT INTO auto_sync_rules (
                            rule_id, source_id, source_title, target_bot, target_bots_json,
                            mirror_bot, active, history_status, history_forwarded_count,
                            total_estimated, live_forwarded_count, last_message_id, error_message, created_at
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            r.rule_id,
                            r.source_id,
                            r.source_title,
                            targets[0] if targets else r.target_bot,
                            json.dumps(targets),
                            ", ".join(targets[1:]) if len(targets) > 1 else r.mirror_bot,
                            1 if r.active else 0,
                            r.history_status,
                            r.history_forwarded_count,
                            r.total_estimated,
                            r.live_forwarded_count,
                            r.last_message_id,
                            r.error_message,
                            r.created_at,
                        ),
                    )
            conn.commit()
    except Exception:
        pass


def require_session(authorization: Optional[str] = Header(default=None)) -> UserSession:
    if not authorization or not authorization.startswith("Bearer "):
        raise HTTPException(status_code=401, detail="Authentication required")
    token = authorization[7:].strip()
    session = SESSIONS.get(token)
    if not session:
        raise HTTPException(status_code=401, detail="Session expired or invalid")
    return session


async def send_copy_with_media(
    sender_client: TelegramClient,
    downloader_client: TelegramClient,
    target_peer: Any,
    msg: Any,
    prefix: Optional[str] = None,
) -> None:
    raw_text = (getattr(msg, "message", "") or "").strip()
    full_text = f"{prefix}\n{raw_text}".strip() if prefix else raw_text

    if getattr(msg, "media", None) and type(msg.media).__name__ != "MessageMediaWebPage":
        raw_bytes = await downloader_client.download_media(msg, file=bytes)
        if raw_bytes:
            bio = io.BytesIO(raw_bytes)
            bio.name = extract_filename(msg)
            await sender_client.send_file(target_peer, bio, caption=full_text[:1024])
            return

    if full_text:
        await sender_client.send_message(target_peer, full_text[:4096])


async def _forward_batch_with_fallback(
    session: UserSession,
    targets: List[Any],
    source_entity: Any,
    msgs: List[Any],
    on_wait: Any,
    is_cancelled: Any,
) -> int:
    if not session.client:
        raise RuntimeError("Phone login required for channel forwarding")
    msg_ids = [m.id for m in msgs]

    while not is_cancelled():
        try:
            for t in targets:
                await session.client.forward_messages(t, msg_ids, from_peer=source_entity)
            return len(msg_ids)
        except FloodWaitError as fw:
            wait_sec = int(fw.seconds) + 1
            for rem in range(wait_sec, 0, -1):
                if is_cancelled():
                    return 0
                on_wait(rem)
                await asyncio.sleep(1)
            on_wait(0)
        except (ChatForwardsRestrictedError, Exception):
            sent = 0
            for single in msgs:
                if is_cancelled():
                    break
                try:
                    for t in targets:
                        try:
                            await session.client.forward_messages(t, [single.id], from_peer=source_entity)
                        except ChatForwardsRestrictedError:
                            await send_copy_with_media(session.client, session.client, t, single)
                    sent += 1
                except FloodWaitError as fw:
                    wait_sec = int(fw.seconds) + 1
                    for rem in range(wait_sec, 0, -1):
                        if is_cancelled():
                            break
                        on_wait(rem)
                        await asyncio.sleep(1)
                    on_wait(0)
                except Exception:
                    pass
                await asyncio.sleep(0.18)
            return sent
    return 0


def ensure_live_watcher(session: UserSession) -> None:
    if session.watcher_attached or not session.client:
        return
    session.watcher_attached = True

    @session.client.on(events.NewMessage())
    async def on_channel_new_message(event: events.NewMessage.Event) -> None:
        msg = event.message
        if not msg or (not getattr(msg, "message", None) and not getattr(msg, "media", None)):
            return
        incoming_num = extract_peer_numeric_id(msg)
        if not incoming_num:
            return

        for rule in list(session.auto_rules.values()):
            if not rule.active:
                continue
            if normalize_numeric_id(rule.source_id) != incoming_num:
                continue
            try:
                source_ent = await session.client.get_entity(rule.source_id)
                target_names = get_rule_targets(rule)
                if not target_names:
                    continue
                targets = [await session.client.get_entity(t_name) for t_name in target_names]

                await _forward_batch_with_fallback(
                    session, targets, source_ent, [msg], lambda _s: None, lambda: False
                )
                rule.live_forwarded_count += 1
                if msg.id > rule.last_message_id:
                    rule.last_message_id = msg.id
                rule.error_message = None
                persist_state_to_db()
                save_archived_message(
                    bot_username=", ".join(target_names),
                    forwarded_to_bot=", ".join(target_names[1:]) if len(target_names) > 1 else None,
                    chat_id=rule.source_id,
                    message_id=msg.id,
                    forward_from_title=rule.source_title,
                    forward_from_id=rule.source_id,
                    sender_id=msg.sender_id,
                    text_content=(msg.message or "[Media]")[:4000],
                    media_type="media" if msg.media else "text",
                    file_name=extract_filename(msg) if msg.media else None,
                )
            except Exception as exc:
                rule.error_message = f"Live forward warning: {exc}"


def _is_authorized_owner(sender_id: Any) -> bool:
    cfg_owner = str(RECEIVER_BOT_STATE.get("owner_id") or "").strip()
    if not cfg_owner or not cfg_owner.isdigit():
        return True
    return str(sender_id or "").strip() == cfg_owner


def _truncate_label(text: str, max_len: int) -> str:
    clean = " ".join((text or "").split())
    return clean if len(clean) <= max_len else f"{clean[:max_len - 1]}…"


async def _load_bot_channel_list(owner_sess: UserSession) -> List[Dict[str, Any]]:
    if not owner_sess.client:
        return []
    dialogs = await owner_sess.client.get_dialogs(limit=500)
    items: List[Dict[str, Any]] = []
    for d in dialogs:
        ent = d.entity
        if isinstance(ent, Channel):
            kind = "channel" if getattr(ent, "broadcast", False) else "supergroup"
        elif isinstance(ent, Chat):
            kind = "group"
        else:
            continue
        items.append(
            {
                "id": int(d.id),
                "title": d.name or "Untitled",
                "username": getattr(ent, "username", None),
                "kind": kind,
            }
        )
    return items


def _build_bot_home_view(reveal_stage: int = 3):
    owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
    has_acc = bool(owner_sess and owner_sess.client)
    all_rules = list(owner_sess.auto_rules.values()) if owner_sess else []
    rules_count = sum(1 for r in all_rules if r.active)
    resumable_count = sum(1 for r in all_rules if (not r.active) or r.history_status in ("paused", "error"))
    bot_uname = RECEIVER_BOT_STATE.get("username") or "@TeleRelay"
    target_list = RECEIVER_BOT_STATE.get("forward_to_bots") or []
    target_label = ", ".join(target_list) if target_list else (RECEIVER_BOT_STATE.get("forward_to_bot") or "Set after picking")
    who = escape_html(RECEIVER_BOT_STATE.get("owner_display_name") or (owner_sess.display_name if owner_sess else "Owner"))
    acc_text = f"✅ {owner_sess.display_name}" if has_acc and owner_sess else "⚠️ Not connected"
    sync_text = f"{rules_count} ON · {resumable_count} Paused"
    status_text = "🟢 Online" if has_acc else "🟠 Needs Login"

    if reveal_stage == 1:
        rows = [
            ("Information", "Details"),
            ("Bot", bot_uname),
            ("Version", ""),
            ("Type", ""),
            ("Mode Bot", ""),
            ("Account", ""),
            ("Status", ""),
        ]
    elif reveal_stage == 2:
        rows = [
            ("Information", "Details"),
            ("Bot", bot_uname),
            ("Version", "2.0"),
            ("Type", "Main Bot"),
            ("Mode Bot", "Owner Lock"),
            ("Account", "Loading..."),
            ("Status", "⏳ Booting"),
        ]
    else:
        rows = [
            ("Information", "Details"),
            ("Bot", bot_uname),
            ("Version", "2.0"),
            ("Type", "Main Bot"),
            ("Mode Bot", "Owner Lock"),
            ("Account", acc_text),
            ("Targets", target_label),
            ("Auto-Sync", sync_text),
            ("Status", status_text),
        ]

    table_str = escape_html(format_info_table(rows, 10, 20))
    text = (
        f"Hello — <b>{who}</b> ✦\n\n"
        f"<blockquote>This bot is a multi-session Telegram channel relay that forwards all files &amp; live posts to multiple @usernames automatically 24/7.</blockquote>\n\n"
        f"<pre>{table_str}</pre>"
        + ("\n<code>- while (true) { TELE RELAY }</code>" if reveal_stage == 3 else "")
    )
    if reveal_stage < 3:
        return text, None

    if has_acc:
        buttons = [
            [Button.inline("💡 all - channels", b"menu:ch")],
            [
                Button.inline(f"📄 live - status ({rules_count})", b"menu:st"),
                Button.inline("⚡ action - menu", b"menu:actions"),
            ],
        ]
        if resumable_count > 0:
            buttons.append([Button.inline(f"▶️ resume - stopped ({resumable_count})", b"res_all")])
        buttons.append(
            [
                Button.inline("🔄 switch - account", b"menu:login"),
                Button.inline("🚪 logout - acc", b"menu:logout"),
            ]
        )
    else:
        buttons = [
            [Button.inline("💡 connect - telegram (OTP / QR)", b"menu:login")],
            [
                Button.inline("📱 phone + otp", b"login:phone"),
                Button.inline("📷 qr - login", b"login:qr"),
            ],
            [Button.inline("🔑 paste - session", b"login:session")],
            [Button.inline(f"📊 live - status ({rules_count})", b"menu:st")],
        ]
    return text, buttons


def _build_bot_actions_view():
    owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
    rules = list(owner_sess.auto_rules.values()) if owner_sess else []
    active_count = sum(1 for r in rules if r.active)
    paused_count = sum(1 for r in rules if (not r.active) or r.history_status in ("paused", "error"))
    target_list = RECEIVER_BOT_STATE.get("forward_to_bots") or []
    target_label = ", ".join(target_list) if target_list else "None set yet"
    table_str = escape_html(
        format_info_table(
            [
                ("Action", "Current State"),
                ("Active Rules", f"{active_count} running"),
                ("Paused/Err", f"{paused_count} resumable"),
                ("Targets", target_label),
                ("Channels", f"{len(RECEIVER_BOT_STATE.get('channel_list') or [])} cached"),
            ],
            11,
            19,
        )
    )
    text = (
        "⚡ <b>Action Control Menu</b>\n\n"
        "<blockquote>Manage all running channel relays, checkpoints, and target @usernames from one panel.</blockquote>\n\n"
        f"<pre>{table_str}</pre>\n"
        "<code>- send @user1 @user2 anytime to set default targets</code>"
    )
    buttons = [
        [Button.inline("▶️ resume - all", b"res_all"), Button.inline("⏸️ pause - all", b"pau_all")],
        [Button.inline("🔄 refresh - channels", b"ref"), Button.inline("📊 live - progress", b"menu:st")],
        [Button.inline("🏠 main - menu", b"menu:home")],
    ]
    return text, buttons


def _build_bot_otp_view(pending: PendingLogin):
    buf = str(RECEIVER_BOT_STATE.get("otp_buffer") or "")
    masked = " ".join(list(buf)) + (" •" * max(0, 5 - len(buf))) if buf else "• • • • •"
    if pending.delivery_type == "app":
        where_banner = (
            "📲 <b>CHECK YOUR OFFICIAL 'TELEGRAM' CHAT (NOT SMS!)</b>\n"
            "Open your main Telegram chats → tap <b>Telegram</b> (verified badge) → read the 5-digit Login Code."
        )
    elif pending.delivery_type == "sms":
        where_banner = (
            f"📩 <b>OTP SENT VIA SMS TO {escape_html(pending.phone)}</b>\n"
            "Check your phone SMS messages inbox for the 5-digit code."
        )
    elif pending.delivery_type == "call":
        where_banner = (
            f"📞 <b>AUTOMATED CALL TO {escape_html(pending.phone)}</b>\n"
            "Answer the call for your verification digits."
        )
    else:
        where_banner = (
            f"⚠️ <b>TELEGRAM BLOCKED SERVER SMS ({escape_html(pending.delivery_type.upper())})</b>\n"
            f"{escape_html(pending.delivery_hint)}"
        )

    table_str = escape_html(
        format_info_table(
            [
                ("OTP Field", "Value"),
                ("Phone", pending.phone),
                ("Delivery", pending.delivery_type.upper()),
                ("Entered", f"[ {masked.strip()} ]"),
            ],
            9,
            20,
        )
    )
    text = (
        "🔐 <b>Verification Code</b>\n\n"
        f"<blockquote>{where_banner}</blockquote>\n\n"
        f"<pre>{table_str}</pre>\n"
        "<i>Tap the keypad below (recommended so Telegram never cancels your code), or type with spaces like</i> <code>1 2 3 4 5</code>."
    )
    buttons = [
        [Button.inline("1", b"otp:1"), Button.inline("2", b"otp:2"), Button.inline("3", b"otp:3")],
        [Button.inline("4", b"otp:4"), Button.inline("5", b"otp:5"), Button.inline("6", b"otp:6")],
        [Button.inline("7", b"otp:7"), Button.inline("8", b"otp:8"), Button.inline("9", b"otp:9")],
        [Button.inline("⌫ Del", b"otp:del"), Button.inline("0", b"otp:0"), Button.inline("✅ Verify", b"otp:go")],
    ]
    if pending.can_resend:
        buttons.append([Button.inline("🔁 Resend OTP via SMS / Call", b"auth:resend")])
    buttons.append([Button.inline("📷 QR Login", b"login:qr"), Button.inline("🔑 Session", b"login:session")])
    buttons.append([Button.inline("❌ Cancel", b"menu:cancel")])
    return text, buttons


async def safe_edit_or_send_html(bot_cli: TelegramClient, chat_id: Any, msg_id: int, text: str, buttons: Any) -> Optional[int]:
    plain_len = len(re.sub(r"<[^>]+>", "", text))
    if plain_len <= 940:
        try:
            await bot_cli.edit_message(chat_id, msg_id, text, parse_mode="html", buttons=buttons)
            return msg_id
        except Exception as exc:
            if "MESSAGE_NOT_MODIFIED" in str(exc):
                return msg_id
    sent = await bot_cli.send_message(chat_id, text, parse_mode="html", buttons=buttons)
    return getattr(sent, "id", None)


async def send_animated_home_banner(bot_cli: TelegramClient, chat_id: Any, viewer_name: Optional[str] = None) -> None:
    if viewer_name:
        RECEIVER_BOT_STATE["owner_display_name"] = viewer_name
    banner = get_bot_banner_png()
    bio = io.BytesIO(banner)
    bio.name = "telerelay_banner.png"
    txt1, _ = _build_bot_home_view(1)
    sent = await bot_cli.send_file(chat_id, bio, caption=txt1, parse_mode="html")
    msg_id = getattr(sent, "id", None)
    if not msg_id:
        return

    await asyncio.sleep(0.36)
    if RECEIVER_BOT_STATE.get("bot_step") != "idle":
        return
    txt2, _ = _build_bot_home_view(2)
    try:
        await bot_cli.edit_message(chat_id, msg_id, txt2, parse_mode="html")
    except Exception:
        pass

    await asyncio.sleep(0.36)
    if RECEIVER_BOT_STATE.get("bot_step") != "idle":
        return
    txt3, btns3 = _build_bot_home_view(3)
    try:
        await bot_cli.edit_message(chat_id, msg_id, txt3, parse_mode="html", buttons=btns3)
    except Exception:
        pass


def _build_bot_channels_view():
    page_size = 8
    ch_list: List[Dict[str, Any]] = RECEIVER_BOT_STATE.get("channel_list") or []
    sel_ids: set = RECEIVER_BOT_STATE.get("selected_channel_ids") or set()
    total = len(ch_list)

    if total == 0:
        return (
            "📂 No joined channels or groups were found on this account.",
            [
                [Button.inline("🔄 Refresh Channels", b"ref")],
                [Button.inline("🏠 Main Menu", b"menu:home")],
            ],
        )

    total_pages = max(1, (total + page_size - 1) // page_size)
    page = min(max(0, int(RECEIVER_BOT_STATE.get("channel_page", 0))), total_pages - 1)
    RECEIVER_BOT_STATE["channel_page"] = page

    ch_count = sum(1 for c in ch_list if c["kind"] == "channel")
    grp_count = total - ch_count
    sel_count = len(sel_ids)

    start = page * page_size
    buttons = []
    for offset, item in enumerate(ch_list[start : start + page_size]):
        idx = start + offset
        checked = item["id"] in sel_ids
        icon = "📢" if item["kind"] == "channel" else "👥"
        label = f"{'☑️' if checked else '⬜'} {icon} {_truncate_label(item['title'], 30)}"
        buttons.append([Button.inline(label, f"tgl:{idx}".encode("utf-8"))])

    if total_pages > 1:
        nav = []
        if page > 0:
            nav.append(Button.inline("⬅️ Prev", f"pg:{page - 1}".encode("utf-8")))
        nav.append(Button.inline(f"{page + 1} / {total_pages}", b"noop"))
        if page + 1 < total_pages:
            nav.append(Button.inline("Next ➡️", f"pg:{page + 1}".encode("utf-8")))
        buttons.append(nav)

    buttons.append(
        [
            Button.inline("☑️ Select Page", f"all:{page}".encode("utf-8")),
            Button.inline(f"🧹 Clear ({sel_count})", b"clr"),
            Button.inline("🔄 Refresh", b"ref"),
        ]
    )
    if sel_count > 0:
        buttons.append([Button.inline(f"🚀 Forward ({sel_count}) & Auto-Sync ➡️", b"go")])
    buttons.append([Button.inline("🏠 Main Menu", b"menu:home")])

    text = (
        f"📂 Joined Channels & Groups ({total})\n"
        f"📢 Channels: {ch_count} · 👥 Groups/Supergroups: {grp_count}\n"
        f"Selected: {sel_count} channel(s)\n\n"
        "Tap channels below to select one or more, then tap Forward & Auto-Sync:"
    )
    return text, buttons


def _build_bot_ask_target_view():
    ch_list: List[Dict[str, Any]] = RECEIVER_BOT_STATE.get("channel_list") or []
    sel_ids: set = RECEIVER_BOT_STATE.get("selected_channel_ids") or set()
    chosen = [c for c in ch_list if c["id"] in sel_ids]
    preview = "\n".join(f"• {_truncate_label(c['title'], 40)}" for c in chosen[:8])
    extra = f"\n• ...and {len(chosen) - 8} more" if len(chosen) > 8 else ""
    text = (
        f"📤 Ready to forward {len(chosen)} channel(s):\n"
        f"{preview}{extra}\n\n"
        "Now send 1 or MULTIPLE target @usernames (separated by spaces, commas, or new lines):\n"
        "Example: @first_bot @second_user @backup_bot\n\n"
        "All files & messages will be sent to every target, and Live Auto-Sync turns ON automatically (runs 24/7 even with data off)."
    )
    buttons = []
    prev_list = RECEIVER_BOT_STATE.get("forward_to_bots") or []
    if prev_list:
        buttons.append([Button.inline(f"⚡ Use {_truncate_label(', '.join(prev_list), 34)}", b"use_prev")])
    elif RECEIVER_BOT_STATE.get("forward_to_bot"):
        buttons.append([Button.inline(f"⚡ Use {RECEIVER_BOT_STATE['forward_to_bot']}", b"use_prev")])
    buttons.append(
        [
            Button.inline("⬅️ Back to Channels", b"menu:ch"),
            Button.inline("❌ Cancel", b"menu:cancel"),
        ]
    )
    return text, buttons


def _build_bot_status_view():
    owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
    rules = (
        sorted(owner_sess.auto_rules.values(), key=lambda r: r.created_at, reverse=True)
        if owner_sess
        else []
    )
    if not rules:
        return (
            "📊 No active Auto-Sync rules yet.\n\nSelect channels first and enter 1 or more target @usernames to forward all files & enable Auto-Sync.",
            [
                [Button.inline("📂 View Channels", b"menu:ch")],
                [Button.inline("🏠 Main Menu", b"menu:home")],
            ],
        )

    shown = rules[:8]
    lines = []
    buttons = []
    for idx, r in enumerate(shown):
        targets_label = ", ".join(get_rule_targets(r))
        bar = format_progress_bar(r.history_forwarded_count, r.total_estimated)
        if r.history_status == "flood_wait":
            status_icon = f"⏳ FloodWait ({r.wait_seconds}s)"
        elif (not r.active) or r.history_status == "paused":
            status_icon = "⏸️ Stopped"
        elif r.history_status == "error":
            status_icon = "⚠️ Error"
        elif r.history_status == "completed":
            status_icon = "🟢 Live Auto-Sync ON"
        else:
            status_icon = "🚀 Sending History"
        ckpt = f" · Checkpoint #{r.last_message_id}" if r.last_message_id > 0 else ""
        lines.append(
            f"{idx + 1}. {_truncate_label(r.source_title, 26)} → {_truncate_label(targets_label, 32)}\n"
            f"   {status_icon}\n"
            f"   {bar} ({r.history_forwarded_count}/{r.total_estimated or '?'}) · Live +{r.live_forwarded_count}{ckpt}"
            + (f"\n   ⚠️ {_truncate_label(r.error_message, 60)}" if r.error_message else "")
        )
        if idx < 6:
            short = _truncate_label(r.source_title, 14)
            needs_resume = (not r.active) or r.history_status in ("paused", "error")
            lbl = (
                f"▶️ Resume {short}" + (f" #{r.last_message_id}" if r.last_message_id > 0 else "")
                if needs_resume
                else f"⏸️ Pause {short}"
            )
            buttons.append(
                [
                    Button.inline(_truncate_label(lbl, 30), f"pau:{idx}".encode("utf-8")),
                    Button.inline("🗑", f"del:{idx}".encode("utf-8")),
                ]
            )

    has_stopped = any((not r.active) or r.history_status in ("paused", "error") for r in rules)
    has_running = any(r.active for r in rules)
    bulk = []
    if has_stopped:
        bulk.append(Button.inline("▶️ Resume All", b"res_all"))
    if has_running:
        bulk.append(Button.inline("⏸️ Pause All", b"pau_all"))
    if bulk:
        buttons.append(bulk)

    buttons.append(
        [
            Button.inline("🔄 Live Refresh", b"menu:st"),
            Button.inline("📂 Channels", b"menu:ch"),
            Button.inline("🏠 Menu", b"menu:home"),
        ]
    )
    active_workers = sum(1 for r in rules if r.active and r.history_status in ("running", "flood_wait"))
    hdr = "📊 Live Progress Monitor (Auto-Updating)" if active_workers > 0 else "📊 Auto-Sync & Resume Status"
    return f"{hdr} · {len(rules)} rule(s)\n\n" + "\n\n".join(lines), buttons


async def _live_progress_updater(owner_sess: UserSession) -> None:
    if RECEIVER_BOT_STATE.get("progress_updater_active"):
        return
    RECEIVER_BOT_STATE["progress_updater_active"] = True
    try:
        while True:
            await asyncio.sleep(4)
            bot_cli = RECEIVER_BOT_STATE.get("client")
            chat_id = RECEIVER_BOT_STATE.get("last_bot_chat_id")
            msg_id = RECEIVER_BOT_STATE.get("live_progress_msg_id")
            if not bot_cli or chat_id is None or not msg_id:
                break
            has_active = any(
                r.active and r.history_status in ("running", "flood_wait")
                for r in owner_sess.auto_rules.values()
            )
            txt, btns = _build_bot_status_view()
            try:
                await bot_cli.edit_message(chat_id, msg_id, txt, buttons=btns)
            except Exception as exc:
                if "MESSAGE_ID_INVALID" in str(exc):
                    RECEIVER_BOT_STATE["live_progress_msg_id"] = None
                    break
            if not has_active:
                break
    finally:
        RECEIVER_BOT_STATE["progress_updater_active"] = False


async def _process_bot_history_queue(owner_sess: UserSession) -> None:
    if RECEIVER_BOT_STATE.get("history_queue_running"):
        return
    RECEIVER_BOT_STATE["history_queue_running"] = True
    asyncio.create_task(_live_progress_updater(owner_sess))
    try:
        while True:
            nxt = next(
                (
                    r
                    for r in owner_sess.auto_rules.values()
                    if r.active
                    and r.history_status in ("running", "flood_wait")
                    and not r.cancel_history
                    and not r.is_history_worker_running
                ),
                None,
            )
            if not nxt:
                break
            await _run_auto_sync_history(nxt, owner_sess, 550)
            bot_cli = RECEIVER_BOT_STATE.get("client")
            chat_id = RECEIVER_BOT_STATE.get("last_bot_chat_id")
            targets_label = ", ".join(get_rule_targets(nxt))
            if bot_cli and chat_id is not None:
                try:
                    if nxt.history_status == "completed":
                        await bot_cli.send_message(
                            chat_id,
                            f"✅ Finished sending ALL files & messages for \"{nxt.source_title}\" ({nxt.history_forwarded_count} items → {targets_label}).\n"
                            "🟢 Live Auto-Sync stays ON automatically 24/7.",
                        )
                    elif nxt.history_status == "error":
                        await bot_cli.send_message(
                            chat_id,
                            f"⚠️ Sync stopped for \"{nxt.source_title}\" at #{nxt.last_message_id}: {nxt.error_message or 'Unknown error'}\n"
                            "Tap Resume in /status to restart right from where it stopped!",
                            buttons=[[Button.inline("📊 Open /status to Resume", b"menu:st")]],
                        )
                except Exception:
                    pass
    finally:
        RECEIVER_BOT_STATE["history_queue_running"] = False


async def _activate_selected_to_target(target_raw: str, chat_id: Any) -> Dict[str, Any]:
    owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
    if not owner_sess or not owner_sess.client:
        return {"ok": False, "error": "Connect your Telegram account first (/login)."}

    targets, invalid = parse_target_usernames(target_raw)
    if invalid:
        return {"ok": False, "error": f"Invalid username(s): {', '.join(invalid)}."}
    if not targets:
        return {"ok": False, "error": "Send 1 or more valid @usernames (e.g. @bot1 @bot2)."}

    for t in targets:
        try:
            await owner_sess.client.get_entity(t)
        except Exception as exc:
            return {"ok": False, "error": f"Could not find {t} on Telegram: {exc}"}

    ch_list: List[Dict[str, Any]] = RECEIVER_BOT_STATE.get("channel_list") or []
    sel_ids: set = RECEIVER_BOT_STATE.get("selected_channel_ids") or set()
    chosen = [c for c in ch_list if c["id"] in sel_ids]
    if not chosen:
        return {"ok": False, "error": "No channels selected. Pick channels first."}

    RECEIVER_BOT_STATE["forward_to_bots"] = targets
    RECEIVER_BOT_STATE["forward_to_bot"] = targets[0]
    RECEIVER_BOT_STATE["last_bot_chat_id"] = chat_id
    RECEIVER_BOT_STATE["bot_step"] = "idle"
    ensure_live_watcher(owner_sess)

    sig = ",".join(sorted(t.lower() for t in targets))
    for item in chosen:
        for rid, existing in list(owner_sess.auto_rules.items()):
            existing_sig = ",".join(sorted(t.lower() for t in get_rule_targets(existing)))
            if existing.source_id == item["id"] and existing_sig == sig:
                existing.active = False
                existing.cancel_history = True
                owner_sess.auto_rules.pop(rid, None)

        rule_id = secrets.token_urlsafe(10)
        owner_sess.auto_rules[rule_id] = AutoSyncRule(
            rule_id=rule_id,
            owner_token=owner_sess.token,
            source_id=item["id"],
            source_title=item["title"],
            target_bot=targets[0],
            target_bots=list(targets),
            mirror_bot=", ".join(targets[1:]) if len(targets) > 1 else None,
        )

    RECEIVER_BOT_STATE["selected_channel_ids"] = set()
    persist_state_to_db()
    asyncio.create_task(_process_bot_history_queue(owner_sess))
    return {"ok": True, "count": len(chosen), "target_usernames": targets}


def _create_user_session_from_client(
    client: TelegramClient,
    api_id: int,
    api_hash: str,
    me: Any,
) -> UserSession:
    old_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
    if old_sess:
        for r in old_sess.auto_rules.values():
            r.active = False
            r.cancel_history = True
        if old_sess.client and old_sess.client is not client:
            asyncio.create_task(old_sess.client.disconnect())
        SESSIONS.pop(old_sess.token, None)

    token = secrets.token_urlsafe(32)
    display_name = (
        " ".join(filter(None, [getattr(me, "first_name", ""), getattr(me, "last_name", "")])).strip()
        or "Telegram User"
    )
    sess = UserSession(
        token=token,
        session_type="user",
        client=client,
        api_id=api_id,
        api_hash=api_hash,
        user_id=me.id,
        username=getattr(me, "username", None),
        display_name=display_name,
        phone=getattr(me, "phone", None),
    )
    SESSIONS[token] = sess
    if RECEIVER_BOT_STATE["running"]:
        RECEIVER_BOT_STATE["owner_session"] = sess
    persist_state_to_db()
    return sess


def _create_user_session_from_pending(pending: PendingLogin, me: Any) -> UserSession:
    return _create_user_session_from_client(pending.client, pending.api_id, pending.api_hash, me)


async def start_qr_login_session(
    api_id: int,
    api_hash: str,
    bot_chat_id: Any = None,
) -> PendingQrLogin:
    client = create_user_client(api_id, api_hash, "")
    await client.connect()
    qr_obj = await client.qr_login()
    qr_id = secrets.token_urlsafe(18)
    png_bytes = render_qr_png_bytes(qr_obj.url)
    qr_data_url = (
        f"data:image/png;base64,{base64.b64encode(png_bytes).decode('ascii')}"
        if png_bytes
        else None
    )
    expires_ts = int(qr_obj.expires.timestamp()) if getattr(qr_obj, "expires", None) else int(time.time()) + 30
    entry = PendingQrLogin(
        qr_id=qr_id,
        client=client,
        api_id=api_id,
        api_hash=api_hash,
        qr_obj=qr_obj,
        login_url=qr_obj.url,
        qr_data_url=qr_data_url,
        expires=expires_ts,
    )
    PENDING_QRS[qr_id] = entry

    async def _watch_qr() -> None:
        try:
            me = await qr_obj.wait(timeout=180)
            if entry.cancelled:
                await client.disconnect()
                return
            sess = _create_user_session_from_client(client, api_id, api_hash, me)
            entry.session_token = sess.token
            entry.user_info = {
                "id": me.id,
                "username": getattr(me, "username", None),
                "display_name": sess.display_name,
            }
            entry.status = "authenticated"
            if bot_chat_id is not None and RECEIVER_BOT_STATE.get("client"):
                RECEIVER_BOT_STATE["pending_qr_id"] = None
                RECEIVER_BOT_STATE["bot_step"] = "idle"
                RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(sess)
                RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                RECEIVER_BOT_STATE["channel_page"] = 0
                txt, btns = _build_bot_channels_view()
                await RECEIVER_BOT_STATE["client"].send_message(
                    bot_chat_id,
                    f"✅ Connected Telegram account via QR: {sess.display_name}\n\n{txt}",
                    buttons=btns,
                )
        except SessionPasswordNeededError:
            entry.status = "needs_password"
            if bot_chat_id is not None and RECEIVER_BOT_STATE.get("client"):
                RECEIVER_BOT_STATE["bot_step"] = "awaiting_qr_password"
                await RECEIVER_BOT_STATE["client"].send_message(
                    bot_chat_id,
                    "🔑 QR Scan verified! Two-Step Verification (2FA) is enabled.\n\nSend your 2FA Cloud Password now:",
                    buttons=[[Button.inline("❌ Cancel", b"menu:cancel")]],
                )
        except asyncio.TimeoutError:
            if not entry.cancelled:
                entry.status = "expired"
                entry.error = "QR code expired before it was scanned. Generate a new QR code."
            await client.disconnect()
        except Exception as exc:
            if not entry.cancelled:
                entry.status = "error"
                entry.error = str(exc)
            await client.disconnect()

    asyncio.create_task(_watch_qr())
    return entry


async def start_receiver_bot(
    bot_token: str,
    api_id: int,
    api_hash: str,
    target_username: Optional[str] = None,
    owner_id: Optional[str] = None,
    owner_session: Optional[UserSession] = None,
) -> str:
    token_key = bot_token.strip()
    prev_tok_cli = ACTIVE_BOT_BY_TOKEN.get(token_key)
    if prev_tok_cli is not None and prev_tok_cli is not RECEIVER_BOT_STATE.get("client"):
        try:
            await prev_tok_cli.disconnect()
        except Exception:
            pass

    if RECEIVER_BOT_STATE["client"] is not None:
        try:
            await RECEIVER_BOT_STATE["client"].disconnect()
        except Exception:
            pass
        RECEIVER_BOT_STATE["client"] = None
    RECEIVER_BOT_STATE["running"] = False

    parsed_targets, _ = parse_target_usernames(target_username)
    bot_client = TelegramClient(
        StringSession(),
        api_id,
        api_hash,
        connection_retries=12,
        retry_delay=2,
        auto_reconnect=True,
    )
    await bot_client.start(bot_token=token_key)
    me = await bot_client.get_me()
    bot_user_id = me.id
    bot_username = f"@{me.username}" if getattr(me, "username", None) else str(me.id)

    ACTIVE_BOT_BY_TOKEN[token_key] = bot_client
    RECEIVER_BOT_STATE["client"] = bot_client
    RECEIVER_BOT_STATE["bot_token"] = token_key
    RECEIVER_BOT_STATE["username"] = bot_username
    RECEIVER_BOT_STATE["api_id"] = api_id
    RECEIVER_BOT_STATE["api_hash"] = api_hash
    if parsed_targets:
        RECEIVER_BOT_STATE["forward_to_bots"] = parsed_targets
        RECEIVER_BOT_STATE["forward_to_bot"] = parsed_targets[0]
    RECEIVER_BOT_STATE["owner_id"] = owner_id.strip() if owner_id else RECEIVER_BOT_STATE["owner_id"]
    if owner_session and owner_session.client:
        RECEIVER_BOT_STATE["owner_session"] = owner_session
    RECEIVER_BOT_STATE["running"] = True
    RECEIVER_BOT_STATE["processed_msg_keys"] = set()
    RECEIVER_BOT_STATE["processed_cb_ids"] = set()
    RECEIVER_BOT_STATE["error"] = None

    @bot_client.on(events.CallbackQuery())
    async def on_callback(event: events.CallbackQuery.Event) -> None:
        cb_id = str(getattr(event, "id", "") or f"{event.sender_id}:{event.message_id}:{event.data}")
        cb_cache: set = RECEIVER_BOT_STATE["processed_cb_ids"]
        if cb_id in cb_cache:
            return
        cb_cache.add(cb_id)
        if len(cb_cache) > 1500:
            cb_cache.clear()

        if not _is_authorized_owner(event.sender_id):
            await event.answer("Owner only: unauthorized user.", alert=True)
            return

        data = event.data.decode("utf-8", errors="ignore") if event.data else ""
        if event.chat_id is not None:
            RECEIVER_BOT_STATE["last_bot_chat_id"] = event.chat_id

        try:
            if data == "noop":
                await event.answer()
                return

            if data in ("menu:home", "menu:cancel"):
                RECEIVER_BOT_STATE["bot_step"] = "idle"
                cleanup_bot_pending_auth()
                txt, btns = _build_bot_home_view(3)
                await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                return

            if data == "menu:actions":
                txt, btns = _build_bot_actions_view()
                await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                return

            if data in ("menu:login", "login:phone"):
                cleanup_bot_pending_auth()
                RECEIVER_BOT_STATE["bot_step"] = "awaiting_phone"
                await safe_edit_or_send_html(
                    bot_client,
                    event.chat_id,
                    event.message_id,
                    "📱 <b>Add Telegram Account (Phone + OTP)</b>\n\n"
                    "<blockquote>Send your phone number WITH <b>+</b> and country code right now:\n"
                    "• India: <code>+919876543210</code>\n"
                    "• Indonesia: <code>+6281234567890</code>\n"
                    "• US / Canada: <code>+14155551234</code></blockquote>\n\n"
                    "<i>Or choose QR Code / StringSession below (no OTP needed).</i>",
                    [
                        [
                            Button.inline("📷 QR Code (No OTP)", b"login:qr"),
                            Button.inline("🔑 Paste Session", b"login:session"),
                        ],
                        [Button.inline("❌ Cancel", b"menu:cancel")],
                    ],
                )
                return

            if data == "login:session":
                cleanup_bot_pending_auth()
                RECEIVER_BOT_STATE["bot_step"] = "awaiting_session_string"
                await safe_edit_or_send_html(
                    bot_client,
                    event.chat_id,
                    event.message_id,
                    "🔑 <b>Login via StringSession (Zero OTP)</b>\n\n"
                    "<blockquote>Paste your Telethon StringSession string now. Your message is deleted immediately after unlocking.</blockquote>",
                    [
                        [
                            Button.inline("📱 Phone + OTP", b"login:phone"),
                            Button.inline("📷 QR Code", b"login:qr"),
                        ],
                        [Button.inline("❌ Cancel", b"menu:cancel")],
                    ],
                )
                return

            if data == "login:qr":
                cleanup_bot_pending_auth()
                RECEIVER_BOT_STATE["bot_step"] = "idle"
                await event.answer("Generating Telegram QR login...")
                try:
                    qr_entry = await start_qr_login_session(
                        RECEIVER_BOT_STATE["api_id"],
                        RECEIVER_BOT_STATE["api_hash"],
                        event.chat_id,
                    )
                    RECEIVER_BOT_STATE["pending_qr_id"] = qr_entry.qr_id
                    png_bytes = render_qr_png_bytes(qr_entry.login_url)
                    msg_txt = (
                        "📷 <b>QR Code Login (Zero OTP Needed)</b>\n\n"
                        "<blockquote>Open Telegram → Settings → Devices → Link Desktop Device and scan this QR code (expires in 3 minutes).</blockquote>"
                    )
                    if png_bytes:
                        bio = io.BytesIO(png_bytes)
                        bio.name = "telegram_qr_login.png"
                        await bot_client.send_file(
                            event.chat_id,
                            bio,
                            caption=msg_txt,
                            parse_mode="html",
                            buttons=[
                                [Button.inline("🔄 New QR Code", b"login:qr"), Button.inline("🔑 StringSession", b"login:session")],
                                [Button.inline("❌ Cancel QR Login", b"menu:cancel")],
                            ],
                        )
                    else:
                        await bot_client.send_message(
                            event.chat_id,
                            f"{msg_txt}\n\n<code>{escape_html(qr_entry.login_url)}</code>",
                            parse_mode="html",
                            buttons=[
                                [Button.inline("🔄 New QR Code", b"login:qr"), Button.inline("🔑 StringSession", b"login:session")],
                                [Button.inline("📱 Phone + OTP", b"login:phone"), Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                except Exception as exc:
                    await event.reply(
                        f"❌ Could not start QR login: {exc}",
                        buttons=[
                            [Button.inline("📱 Try Phone + OTP", b"login:phone"), Button.inline("🔑 Session", b"login:session")],
                            [Button.inline("❌ Cancel", b"menu:cancel")],
                        ],
                    )
                return

            if data.startswith("pfx:"):
                prefix = data[4:]
                raw_digits = str(RECEIVER_BOT_STATE.get("pending_phone_candidate") or "")
                if not raw_digits:
                    await event.answer("Send your phone number first.", alert=True)
                    return
                full_phone = f"+{prefix}{raw_digits.lstrip('0')}"
                RECEIVER_BOT_STATE["pending_phone_candidate"] = None
                await event.answer(f"Sending OTP to {full_phone}...")
                async with RECEIVER_BOT_STATE["auth_lock"]:
                    try:
                        cleanup_bot_pending_auth()
                        user_client = create_user_client(RECEIVER_BOT_STATE["api_id"], RECEIVER_BOT_STATE["api_hash"], "")
                        await user_client.connect()
                        sent_info = await send_or_resend_code(user_client, full_phone)
                        login_id = secrets.token_urlsafe(24)
                        pending_entry = PendingLogin(
                            client=user_client,
                            api_id=RECEIVER_BOT_STATE["api_id"],
                            api_hash=RECEIVER_BOT_STATE["api_hash"],
                            phone=full_phone,
                            phone_code_hash=sent_info["phone_code_hash"],
                            is_code_via_app=sent_info["is_code_via_app"],
                            delivery_type=sent_info["delivery_type"],
                            delivery_hint=sent_info["delivery_hint"],
                            can_resend=sent_info["can_resend"],
                        )
                        PENDING_LOGINS[login_id] = pending_entry
                        RECEIVER_BOT_STATE["pending_login_id"] = login_id
                        RECEIVER_BOT_STATE["otp_buffer"] = ""
                        RECEIVER_BOT_STATE["bot_step"] = "awaiting_otp"
                        txt, btns = _build_bot_otp_view(pending_entry)
                        await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                    except Exception as exc:
                        await safe_edit_or_send_html(
                            bot_client,
                            event.chat_id,
                            event.message_id,
                            f"❌ <b>OTP Request Failed ({escape_html(full_phone)})</b>\n\n<blockquote>{escape_html(exc)}</blockquote>",
                            [
                                [Button.inline("📷 QR Code (No OTP)", b"login:qr"), Button.inline("🔑 Paste Session", b"login:session")],
                                [Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                return

            if data.startswith("otp:"):
                pid = RECEIVER_BOT_STATE.get("pending_login_id")
                pending = PENDING_LOGINS.get(pid) if pid else None
                if not pending:
                    await event.answer("Login session expired — start again.", alert=True)
                    return
                action = data[4:]
                cur_buf = str(RECEIVER_BOT_STATE.get("otp_buffer") or "")
                if action == "del":
                    RECEIVER_BOT_STATE["otp_buffer"] = cur_buf[:-1]
                    txt, btns = _build_bot_otp_view(pending)
                    await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                    return
                if len(action) == 1 and action.isdigit():
                    if len(cur_buf) < 6:
                        cur_buf += action
                        RECEIVER_BOT_STATE["otp_buffer"] = cur_buf
                    if len(cur_buf) < 5:
                        txt, btns = _build_bot_otp_view(pending)
                        await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                        return
                elif action != "go":
                    return

                code = re.sub(r"\D+", "", str(RECEIVER_BOT_STATE.get("otp_buffer") or ""))
                if len(code) < 4:
                    await event.answer("Enter all 5 OTP digits first!", alert=True)
                    return
                async with RECEIVER_BOT_STATE["auth_lock"]:
                    await event.answer("Verifying OTP...")
                    try:
                        await pending.client.sign_in(
                            phone=pending.phone,
                            code=code,
                            phone_code_hash=pending.phone_code_hash,
                        )
                        me_user = await pending.client.get_me()
                        PENDING_LOGINS.pop(pid, None)
                        RECEIVER_BOT_STATE["pending_login_id"] = None
                        RECEIVER_BOT_STATE["otp_buffer"] = ""
                        RECEIVER_BOT_STATE["bot_step"] = "idle"
                        sess = _create_user_session_from_pending(pending, me_user)
                        RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(sess)
                        RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                        RECEIVER_BOT_STATE["channel_page"] = 0
                        txt, btns = _build_bot_channels_view()
                        await safe_edit_or_send_html(
                            bot_client,
                            event.chat_id,
                            event.message_id,
                            f"✅ Connected: {escape_html(sess.display_name)}\n\n{escape_html(txt)}",
                            btns,
                        )
                    except SessionPasswordNeededError:
                        RECEIVER_BOT_STATE["otp_buffer"] = ""
                        RECEIVER_BOT_STATE["bot_step"] = "awaiting_password"
                        await safe_edit_or_send_html(
                            bot_client,
                            event.chat_id,
                            event.message_id,
                            "🔑 <b>Two-Step Verification (2FA)</b>\n\n<blockquote>OTP verified! Send your 2FA Cloud Password now.</blockquote>",
                            [[Button.inline("❌ Cancel", b"menu:cancel")]],
                        )
                    except Exception as exc:
                        RECEIVER_BOT_STATE["otp_buffer"] = ""
                        txt, btns = _build_bot_otp_view(pending)
                        await safe_edit_or_send_html(
                            bot_client,
                            event.chat_id,
                            event.message_id,
                            f"❌ <b>Verification Failed:</b> <code>{escape_html(exc)}</code>\n\n{txt}",
                            btns,
                        )
                return

            if data == "auth:resend":
                pid = RECEIVER_BOT_STATE.get("pending_login_id")
                pending = PENDING_LOGINS.get(pid) if pid else None
                if not pending:
                    await event.answer("Login session expired — tap Add Telegram Account.", alert=True)
                    return
                try:
                    res = await send_or_resend_code(pending.client, pending.phone, pending.phone_code_hash)
                    pending.phone_code_hash = res["phone_code_hash"]
                    pending.is_code_via_app = res["is_code_via_app"]
                    pending.delivery_type = res["delivery_type"]
                    pending.delivery_hint = res["delivery_hint"]
                    pending.can_resend = res["can_resend"]
                    RECEIVER_BOT_STATE["otp_buffer"] = ""
                    await event.answer("OTP re-sent!")
                    txt, btns = _build_bot_otp_view(pending)
                    await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                except Exception as exc:
                    await event.answer(f"Resend failed: {str(exc)[:140]}", alert=True)
                return

            if data == "menu:logout":
                old_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
                if old_sess:
                    for r in old_sess.auto_rules.values():
                        r.active = False
                        r.cancel_history = True
                    if old_sess.client:
                        try:
                            await old_sess.client.disconnect()
                        except Exception:
                            pass
                    SESSIONS.pop(old_sess.token, None)
                RECEIVER_BOT_STATE["owner_session"] = None
                RECEIVER_BOT_STATE["channel_list"] = []
                RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                RECEIVER_BOT_STATE["bot_step"] = "idle"
                persist_state_to_db()
                txt, btns = _build_bot_home_view(3)
                await safe_edit_or_send_html(bot_client, event.chat_id, event.message_id, txt, btns)
                return

            if data in ("menu:ch", "ref"):
                owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
                if not owner_sess or not owner_sess.client:
                    await event.answer("Add your Telegram account first!", alert=True)
                    txt, btns = _build_bot_home_view()
                    await event.edit(txt, buttons=btns)
                    return
                RECEIVER_BOT_STATE["bot_step"] = "idle"
                if data == "ref" or not RECEIVER_BOT_STATE.get("channel_list"):
                    await event.answer("Loading your channels...")
                    RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(owner_sess)
                    RECEIVER_BOT_STATE["channel_page"] = 0
                txt, btns = _build_bot_channels_view()
                await event.edit(txt, buttons=btns)
                return

            if data.startswith("pg:"):
                RECEIVER_BOT_STATE["channel_page"] = int(data[3:] or 0)
                txt, btns = _build_bot_channels_view()
                await event.edit(txt, buttons=btns)
                return

            if data.startswith("tgl:"):
                idx = int(data[4:])
                ch_list = RECEIVER_BOT_STATE.get("channel_list") or []
                if idx < 0 or idx >= len(ch_list):
                    await event.answer("Channel list changed — tap Refresh.", alert=True)
                    return
                cid = ch_list[idx]["id"]
                sel_ids: set = RECEIVER_BOT_STATE.setdefault("selected_channel_ids", set())
                if cid in sel_ids:
                    sel_ids.remove(cid)
                else:
                    sel_ids.add(cid)
                txt, btns = _build_bot_channels_view()
                await event.edit(txt, buttons=btns)
                return

            if data.startswith("all:"):
                pg = int(data[4:] or 0)
                ch_list = RECEIVER_BOT_STATE.get("channel_list") or []
                sel_ids: set = RECEIVER_BOT_STATE.setdefault("selected_channel_ids", set())
                for item in ch_list[pg * 8 : pg * 8 + 8]:
                    sel_ids.add(item["id"])
                txt, btns = _build_bot_channels_view()
                await event.edit(txt, buttons=btns)
                return

            if data == "clr":
                RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                txt, btns = _build_bot_channels_view()
                await event.edit(txt, buttons=btns)
                return

            if data == "go":
                if not RECEIVER_BOT_STATE.get("selected_channel_ids"):
                    await event.answer("Select at least 1 channel first!", alert=True)
                    return
                RECEIVER_BOT_STATE["bot_step"] = "awaiting_target_username"
                txt, btns = _build_bot_ask_target_view()
                await event.edit(txt, buttons=btns)
                return

            if data == "use_prev":
                prev_targets = RECEIVER_BOT_STATE.get("forward_to_bots") or []
                raw_prev = " ".join(prev_targets) if prev_targets else RECEIVER_BOT_STATE.get("forward_to_bot")
                if not raw_prev:
                    await event.answer("Send @username(s) in chat.", alert=True)
                    return
                res = await _activate_selected_to_target(raw_prev, event.chat_id)
                if not res["ok"]:
                    await event.answer(res["error"], alert=True)
                    return
                RECEIVER_BOT_STATE["live_progress_msg_id"] = event.message_id
                txt, btns = _build_bot_status_view()
                await event.edit(
                    f"🚀 Started forwarding {res['count']} channel(s) → {', '.join(res['target_usernames'])}\n"
                    f"🟢 Live Auto-Sync ON (works 24/7 even with data off).\n\n{txt}",
                    buttons=btns,
                )
                return

            if data == "menu:st":
                RECEIVER_BOT_STATE["live_progress_msg_id"] = event.message_id
                txt, btns = _build_bot_status_view()
                await event.edit(txt, buttons=btns)
                return

            if data in ("res_all", "pau_all"):
                owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
                if owner_sess:
                    is_resume = data == "res_all"
                    for rule in owner_sess.auto_rules.values():
                        if is_resume:
                            if (not rule.active) or rule.history_status in ("paused", "error"):
                                rule.active = True
                                rule.cancel_history = False
                                rule.error_message = None
                                if rule.history_status in ("paused", "error"):
                                    rule.history_status = "running"
                        else:
                            rule.active = False
                            if rule.history_status in ("running", "flood_wait"):
                                rule.cancel_history = True
                                rule.history_status = "paused"
                    persist_state_to_db()
                    if is_resume:
                        asyncio.create_task(_process_bot_history_queue(owner_sess))
                RECEIVER_BOT_STATE["live_progress_msg_id"] = event.message_id
                txt, btns = _build_bot_status_view()
                await event.edit(txt, buttons=btns)
                return

            if data.startswith("pau:") or data.startswith("del:"):
                is_del = data.startswith("del:")
                idx = int(data[4:])
                owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
                if owner_sess:
                    rules = sorted(owner_sess.auto_rules.values(), key=lambda r: r.created_at, reverse=True)
                    if 0 <= idx < len(rules):
                        rule = rules[idx]
                        if is_del:
                            rule.active = False
                            rule.cancel_history = True
                            owner_sess.auto_rules.pop(rule.rule_id, None)
                        else:
                            was_stopped = (not rule.active) or rule.history_status in ("paused", "error")
                            if was_stopped:
                                rule.active = True
                                rule.cancel_history = False
                                rule.error_message = None
                                if rule.history_status in ("paused", "error"):
                                    rule.history_status = "running"
                                asyncio.create_task(_process_bot_history_queue(owner_sess))
                            else:
                                rule.active = False
                                if rule.history_status in ("running", "flood_wait"):
                                    rule.cancel_history = True
                                    rule.history_status = "paused"
                        persist_state_to_db()
                RECEIVER_BOT_STATE["live_progress_msg_id"] = event.message_id
                txt, btns = _build_bot_status_view()
                await event.edit(txt, buttons=btns)
                return

            await event.answer()
        except Exception as exc:
            await event.answer(str(exc)[:180], alert=True)

    @bot_client.on(events.NewMessage(incoming=True))
    async def on_new_message(event: events.NewMessage.Event) -> None:
        if event.out or event.sender_id == bot_user_id:
            return
        msg = event.message
        dedup_key = f"{event.chat_id}:{msg.id}"
        msg_cache: set = RECEIVER_BOT_STATE["processed_msg_keys"]
        if dedup_key in msg_cache:
            return
        msg_cache.add(dedup_key)
        if len(msg_cache) > 1500:
            msg_cache.clear()

        text = (msg.message or "").strip()

        if not _is_authorized_owner(event.sender_id):
            await event.reply("⛔ Access denied. Only the configured Owner ID can use this bot.")
            return

        if event.chat_id is not None:
            RECEIVER_BOT_STATE["last_bot_chat_id"] = event.chat_id

        sender_name = str(RECEIVER_BOT_STATE.get("owner_display_name") or "Owner")
        try:
            sender_ent = await event.get_sender()
            if sender_ent:
                full = " ".join(filter(None, [getattr(sender_ent, "first_name", ""), getattr(sender_ent, "last_name", "")])).strip()
                if full:
                    sender_name = full
                    RECEIVER_BOT_STATE["owner_display_name"] = sender_name
        except Exception:
            pass

        if text == "/cancel":
            RECEIVER_BOT_STATE["bot_step"] = "idle"
            cleanup_bot_pending_auth()
            txt, btns = _build_bot_home_view(3)
            await event.reply(f"<i>Cancelled current step.</i>\n\n{txt}", parse_mode="html", buttons=btns)
            return

        if text in ("/start", "/menu"):
            RECEIVER_BOT_STATE["bot_step"] = "idle"
            await send_animated_home_banner(bot_client, event.chat_id, sender_name)
            return

        if text == "/login":
            cleanup_bot_pending_auth()
            RECEIVER_BOT_STATE["bot_step"] = "awaiting_phone"
            await event.reply(
                "📱 <b>Add Telegram Account (Phone + OTP)</b>\n\n"
                "<blockquote>Send your phone number WITH <b>+</b> and country code (e.g. <code>+919876543210</code> or <code>+6281234567890</code>).</blockquote>\n\n"
                "<i>Or choose QR Code / StringSession below (no OTP needed).</i>",
                parse_mode="html",
                buttons=[
                    [Button.inline("📷 QR Code (No OTP)", b"login:qr"), Button.inline("🔑 Paste Session", b"login:session")],
                    [Button.inline("❌ Cancel", b"menu:cancel")],
                ],
            )
            return

        if text == "/channels":
            RECEIVER_BOT_STATE["bot_step"] = "idle"
            owner_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")
            if not owner_sess or not owner_sess.client:
                await event.reply(
                    "⚠️ No Telegram account connected yet. Tap below to add your account first.",
                    buttons=[[Button.inline("➕ Add Telegram Account", b"menu:login")]],
                )
                return
            RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(owner_sess)
            RECEIVER_BOT_STATE["channel_page"] = 0
            txt, btns = _build_bot_channels_view()
            await event.reply(txt, buttons=btns)
            return

        if text in ("/status", "/stats"):
            txt, btns = _build_bot_status_view()
            sent_msg = await event.reply(txt, buttons=btns)
            if sent_msg:
                RECEIVER_BOT_STATE["live_progress_msg_id"] = sent_msg.id
            return

        step = RECEIVER_BOT_STATE.get("bot_step", "idle")
        if step in ("awaiting_phone", "awaiting_otp", "awaiting_password", "awaiting_qr_password", "awaiting_session_string", "awaiting_target_username") and not getattr(msg, "media", None) and text:
            async with RECEIVER_BOT_STATE["auth_lock"]:
                looks_like_new_phone = step == "awaiting_otp" and (
                    text.strip().startswith("+")
                    or bool(re.match(r"^00\d{7,15}$", re.sub(r"[\s\-().]", "", text)))
                )
                if step == "awaiting_phone" or looks_like_new_phone:
                    digits_only = re.sub(r"[\s\-().]", "", text)
                    if not digits_only.startswith("+") and not digits_only.startswith("00") and re.match(r"^\d{8,13}$", digits_only):
                        RECEIVER_BOT_STATE["pending_phone_candidate"] = digits_only
                        short_d = digits_only.lstrip("0")
                        await event.reply(
                            f"🌍 <b>Country Code Needed for OTP Delivery</b>\n\n"
                            f"<blockquote>You sent <code>{escape_html(digits_only)}</code> without a <b>+</b> country code. Telegram cannot route OTP without the country prefix.</blockquote>\n\n"
                            "Tap your country below to send OTP immediately, or reply with <code>+countrycode...</code>:",
                            parse_mode="html",
                            buttons=[
                                [Button.inline(f"🇮🇳 +91 {short_d}", b"pfx:91"), Button.inline(f"🇮🇩 +62 {short_d}", b"pfx:62")],
                                [Button.inline(f"🇺🇸 +1 {short_d}", b"pfx:1"), Button.inline(f"🇬🇧 +44 {short_d}", b"pfx:44")],
                                [Button.inline("📷 QR Code (No OTP)", b"login:qr"), Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                        return

                    ok_phone, phone_or_err = normalize_phone_number(text)
                    if not ok_phone:
                        await event.reply(
                            f"❌ {escape_html(phone_or_err)}",
                            parse_mode="html",
                            buttons=[
                                [Button.inline("📷 QR Login (No OTP)", b"login:qr"), Button.inline("🔑 Paste Session", b"login:session")],
                                [Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                        return
                    cleanup_bot_pending_auth()
                    try:
                        user_client = create_user_client(
                            RECEIVER_BOT_STATE["api_id"],
                            RECEIVER_BOT_STATE["api_hash"],
                            "",
                        )
                        await user_client.connect()
                        sent_info = await send_or_resend_code(user_client, phone_or_err)
                        login_id = secrets.token_urlsafe(24)
                        pending_entry = PendingLogin(
                            client=user_client,
                            api_id=RECEIVER_BOT_STATE["api_id"],
                            api_hash=RECEIVER_BOT_STATE["api_hash"],
                            phone=phone_or_err,
                            phone_code_hash=sent_info["phone_code_hash"],
                            is_code_via_app=sent_info["is_code_via_app"],
                            delivery_type=sent_info["delivery_type"],
                            delivery_hint=sent_info["delivery_hint"],
                            can_resend=sent_info["can_resend"],
                        )
                        PENDING_LOGINS[login_id] = pending_entry
                        RECEIVER_BOT_STATE["pending_login_id"] = login_id
                        RECEIVER_BOT_STATE["otp_buffer"] = ""
                        RECEIVER_BOT_STATE["bot_step"] = "awaiting_otp"
                        txt, btns = _build_bot_otp_view(pending_entry)
                        await event.reply(txt, parse_mode="html", buttons=btns)
                    except Exception as exc:
                        await event.reply(
                            f"❌ <b>Could Not Send OTP</b>\n\n"
                            f"<blockquote>{escape_html(exc)}</blockquote>\n\n"
                            "<i>If Telegram blocked OTP delivery on this server, tap QR Code Login or Paste StringSession below!</i>",
                            parse_mode="html",
                            buttons=[
                                [Button.inline("📷 QR Login (No OTP)", b"login:qr"), Button.inline("🔑 Paste Session", b"login:session")],
                                [Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                    return

                if step == "awaiting_session_string":
                    try:
                        await event.delete()
                    except Exception:
                        pass
                    sess_raw = text.strip()
                    if len(sess_raw) < 20:
                        await event.reply(
                            "❌ Invalid StringSession. Paste the full session string or tap Cancel.",
                            buttons=[[Button.inline("❌ Cancel", b"menu:cancel")]],
                        )
                        return
                    try:
                        user_client = create_user_client(RECEIVER_BOT_STATE["api_id"], RECEIVER_BOT_STATE["api_hash"], sess_raw)
                        await user_client.connect()
                        if not await user_client.is_user_authorized():
                            await user_client.disconnect()
                            await event.reply(
                                "❌ That StringSession is expired or invalid. Generate a fresh one or use QR / OTP.",
                                buttons=[
                                    [Button.inline("📱 Phone + OTP", b"login:phone"), Button.inline("📷 QR Code", b"login:qr")],
                                    [Button.inline("❌ Cancel", b"menu:cancel")],
                                ],
                            )
                            return
                        me_user = await user_client.get_me()
                        RECEIVER_BOT_STATE["bot_step"] = "idle"
                        sess = _create_user_session_from_client(user_client, RECEIVER_BOT_STATE["api_id"], RECEIVER_BOT_STATE["api_hash"], me_user)
                        RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(sess)
                        RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                        RECEIVER_BOT_STATE["channel_page"] = 0
                        txt, btns = _build_bot_channels_view()
                        await event.reply(f"✅ Connected Telegram account via Session: {sess.display_name}\n\n{txt}", buttons=btns)
                    except Exception as exc:
                        await event.reply(
                            f"❌ Session login failed: {exc}",
                            buttons=[[Button.inline("❌ Cancel", b"menu:cancel")]],
                        )
                    return

                if step == "awaiting_otp":
                    code = re.sub(r"\D+", "", text)
                    if len(code) < 4 or len(code) > 8:
                        await event.reply(
                            "Tap the <b>Inline OTP Keypad</b> digits above, or send digits with spaces (e.g. <code>1 2 3 4 5</code>).",
                            parse_mode="html",
                            buttons=[
                                [Button.inline("🔁 Resend OTP via SMS/Call", b"auth:resend")],
                                [Button.inline("📷 QR Code (No OTP)", b"login:qr"), Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                        return
                    pid = RECEIVER_BOT_STATE.get("pending_login_id")
                    pending = PENDING_LOGINS.get(pid) if pid else None
                    if not pending:
                        RECEIVER_BOT_STATE["bot_step"] = "idle"
                        await event.reply(
                            "Login session expired. Tap Add Telegram Account to start again.",
                            buttons=[[Button.inline("➕ Add Telegram Account", b"menu:login")]],
                        )
                        return
                    try:
                        await pending.client.sign_in(
                            phone=pending.phone,
                            code=code,
                            phone_code_hash=pending.phone_code_hash,
                        )
                        me_user = await pending.client.get_me()
                        PENDING_LOGINS.pop(pid, None)
                        RECEIVER_BOT_STATE["pending_login_id"] = None
                        RECEIVER_BOT_STATE["bot_step"] = "idle"

                        sess = _create_user_session_from_pending(pending, me_user)
                        RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(sess)
                        RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                        RECEIVER_BOT_STATE["channel_page"] = 0
                        txt, btns = _build_bot_channels_view()
                        await event.reply(f"✅ Connected Telegram account: {sess.display_name}\n\n{txt}", buttons=btns)
                    except SessionPasswordNeededError:
                        RECEIVER_BOT_STATE["bot_step"] = "awaiting_password"
                        await event.reply(
                            "🔑 Two-Step Verification (2FA) is enabled.\n\nSend your 2FA Cloud Password now:",
                            buttons=[[Button.inline("❌ Cancel", b"menu:cancel")]],
                        )
                    except Exception as exc:
                        await event.reply(
                            f"❌ Verification failed: {exc}\n\nSend the code again with spaces (e.g. 1 2 3 4 5) or tap Resend OTP / QR Code.",
                            buttons=[
                                [Button.inline("🔁 Resend OTP via SMS/Call", b"auth:resend")],
                                [Button.inline("📷 Use QR Code (No OTP)", b"login:qr")],
                                [Button.inline("❌ Cancel", b"menu:cancel")],
                            ],
                        )
                    return

                if step == "awaiting_password":
                    try:
                        await event.delete()
                    except Exception:
                        pass
                    pid = RECEIVER_BOT_STATE.get("pending_login_id")
                    pending = PENDING_LOGINS.get(pid) if pid else None
                    if not pending:
                        RECEIVER_BOT_STATE["bot_step"] = "idle"
                        await event.reply(
                            "Login session expired. Tap Add Telegram Account to start again.",
                            buttons=[[Button.inline("➕ Add Telegram Account", b"menu:login")]],
                        )
                        return
                    try:
                        await pending.client.sign_in(password=text)
                        me_user = await pending.client.get_me()
                        PENDING_LOGINS.pop(pid, None)
                        RECEIVER_BOT_STATE["pending_login_id"] = None
                        RECEIVER_BOT_STATE["bot_step"] = "idle"

                        sess = _create_user_session_from_pending(pending, me_user)
                        RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(sess)
                        RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                        RECEIVER_BOT_STATE["channel_page"] = 0
                        txt, btns = _build_bot_channels_view()
                        await event.reply(f"✅ Connected Telegram account: {sess.display_name}\n\n{txt}", buttons=btns)
                    except Exception as exc:
                        await event.reply(
                            f"❌ 2FA password incorrect ({exc}). Try sending your password again or tap Cancel.",
                            buttons=[[Button.inline("❌ Cancel", b"menu:cancel")]],
                        )
                    return

                if step == "awaiting_qr_password":
                    try:
                        await event.delete()
                    except Exception:
                        pass
                    qid = RECEIVER_BOT_STATE.get("pending_qr_id")
                    qr_entry = PENDING_QRS.get(qid) if qid else None
                    if not qr_entry:
                        RECEIVER_BOT_STATE["bot_step"] = "idle"
                        await event.reply(
                            "QR login session expired. Tap Add Telegram Account to start again.",
                            buttons=[[Button.inline("➕ Add Telegram Account", b"menu:login")]],
                        )
                        return
                    try:
                        await qr_entry.client.sign_in(password=text)
                        me_user = await qr_entry.client.get_me()
                        PENDING_QRS.pop(qid, None)
                        RECEIVER_BOT_STATE["pending_qr_id"] = None
                        RECEIVER_BOT_STATE["bot_step"] = "idle"

                        sess = _create_user_session_from_client(
                            qr_entry.client, qr_entry.api_id, qr_entry.api_hash, me_user
                        )
                        RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(sess)
                        RECEIVER_BOT_STATE["selected_channel_ids"] = set()
                        RECEIVER_BOT_STATE["channel_page"] = 0
                        txt, btns = _build_bot_channels_view()
                        await event.reply(f"✅ Connected Telegram account via QR: {sess.display_name}\n\n{txt}", buttons=btns)
                    except Exception as exc:
                        await event.reply(
                            f"❌ 2FA password incorrect ({exc}). Try sending your password again or tap Cancel.",
                            buttons=[[Button.inline("❌ Cancel", b"menu:cancel")]],
                        )
                    return

                if step == "awaiting_target_username":
                    res = await _activate_selected_to_target(text, event.chat_id)
                    if not res["ok"]:
                        await event.reply(
                            f"❌ {res['error']}\n\nSend valid @username(s) (e.g. @bot1 @bot2) or tap Back.",
                            buttons=[
                                [
                                    Button.inline("⬅️ Back to Channels", b"menu:ch"),
                                    Button.inline("❌ Cancel", b"menu:cancel"),
                                ]
                            ],
                        )
                        return
                    txt, btns = _build_bot_status_view()
                    sent_card = await event.reply(
                        f"🚀 Started forwarding {res['count']} channel(s) → {', '.join(res['target_usernames'])}\n"
                        f"🟢 Live Auto-Sync ON (works 24/7 even with data off).\n\n{txt}",
                        buttons=btns,
                    )
                    if sent_card:
                        RECEIVER_BOT_STATE["live_progress_msg_id"] = sent_card.id
                    return

        if text == "/cleartarget":
            RECEIVER_BOT_STATE["forward_to_bot"] = None
            RECEIVER_BOT_STATE["forward_to_bots"] = []
            persist_state_to_db()
            await event.reply("Default target usernames cleared. Existing Auto-Sync channel rules stay active until removed in /status.")
            return

        is_multi_plain = (not getattr(msg, "media", None)) and bool(
            re.match(r"^@[A-Za-z0-9_]{3,64}(?:[\s,;]+@[A-Za-z0-9_]{3,64})*$", text)
        )
        is_settarget = text.startswith("/settarget ")
        if is_multi_plain or is_settarget:
            raw_next = text.replace("/settarget ", "", 1) if is_settarget else text
            targets, invalid = parse_target_usernames(raw_next)
            if not targets or invalid:
                await event.reply("Send 1 or more valid @usernames (example: @bot1 @bot2).")
                return
            RECEIVER_BOT_STATE["forward_to_bots"] = targets
            RECEIVER_BOT_STATE["forward_to_bot"] = targets[0]
            RECEIVER_BOT_STATE["error"] = None
            persist_state_to_db()
            await event.reply(
                f"🎯 Default targets set to: {', '.join(targets)}\n\nTap View All Channels to select channels to forward & auto-sync.",
                buttons=[[Button.inline("📂 View All Channels", b"menu:ch")]],
            )
            return

        forward_title = "Direct / Forwarded"
        forward_id = None
        if msg.fwd_from:
            if getattr(msg.fwd_from, "from_name", None):
                forward_title = msg.fwd_from.from_name
            elif getattr(msg.fwd_from, "from_id", None):
                forward_id = getattr(msg.fwd_from.from_id, "channel_id", None) or getattr(
                    msg.fwd_from.from_id, "user_id", None
                )
                try:
                    fwd_entity = await bot_client.get_entity(msg.fwd_from.from_id)
                    forward_title = getattr(fwd_entity, "title", None) or getattr(
                        fwd_entity, "first_name", "Forwarded"
                    )
                except Exception:
                    forward_title = f"Peer {forward_id}"

        media_type = "text"
        if msg.photo:
            media_type = "photo"
        elif msg.video:
            media_type = "video"
        elif msg.document:
            media_type = "document"
        elif msg.audio or msg.voice:
            media_type = "audio"

        file_name = extract_filename(msg) if msg.media else None
        prefix = f"[Saved via {bot_username} · {forward_title}]"
        delivered_list: List[str] = []
        target_names = RECEIVER_BOT_STATE.get("forward_to_bots") or (
            [RECEIVER_BOT_STATE["forward_to_bot"]] if RECEIVER_BOT_STATE.get("forward_to_bot") else []
        )
        active_user_sess: Optional[UserSession] = RECEIVER_BOT_STATE.get("owner_session")

        for next_target in target_names:
            if active_user_sess and active_user_sess.client:
                try:
                    target_ent = await active_user_sess.client.get_entity(next_target)
                    await send_copy_with_media(active_user_sess.client, bot_client, target_ent, msg, prefix)
                    delivered_list.append(next_target)
                    RECEIVER_BOT_STATE["error"] = None
                except Exception as exc:
                    RECEIVER_BOT_STATE["error"] = f"Auto-send to {next_target} failed: {exc}"
            else:
                try:
                    target_ent = await bot_client.get_entity(next_target)
                    await send_copy_with_media(bot_client, bot_client, target_ent, msg, prefix)
                    delivered_list.append(next_target)
                    RECEIVER_BOT_STATE["error"] = None
                except Exception as exc:
                    RECEIVER_BOT_STATE["error"] = f"Could not send to {next_target}: {exc}"

        save_archived_message(
            bot_username=bot_username,
            forwarded_to_bot=", ".join(delivered_list) if delivered_list else None,
            chat_id=event.chat_id or 0,
            message_id=msg.id,
            forward_from_title=forward_title,
            forward_from_id=forward_id,
            sender_id=msg.sender_id,
            text_content=(text or "[Media]")[:4000],
            media_type=media_type,
            file_name=file_name,
        )

    return bot_username


async def _restore_persistent_state(env: Dict[str, Any]) -> None:
    saved_targets_raw = db_get_setting("forward_to_bots")
    if saved_targets_raw:
        try:
            loaded_targets = json.loads(saved_targets_raw)
            parsed, _ = parse_target_usernames(loaded_targets)
            if parsed and not RECEIVER_BOT_STATE.get("forward_to_bots"):
                RECEIVER_BOT_STATE["forward_to_bots"] = parsed
                RECEIVER_BOT_STATE["forward_to_bot"] = parsed[0]
        except Exception:
            pass
    saved_chat_id = db_get_setting("last_bot_chat_id")
    if saved_chat_id and RECEIVER_BOT_STATE.get("last_bot_chat_id") is None:
        try:
            RECEIVER_BOT_STATE["last_bot_chat_id"] = int(saved_chat_id)
        except Exception:
            pass

    sess_str = db_get_setting("user_string_session")
    if not sess_str or not env["has_env_creds"]:
        return

    try:
        client = create_user_client(env["api_id"], env["api_hash"], sess_str)
        await client.connect()
        if not await client.is_user_authorized():
            db_set_setting("user_string_session", None)
            await client.disconnect()
            return
        me = await client.get_me()
        token = secrets.token_urlsafe(32)
        display_name = " ".join(filter(None, [getattr(me, "first_name", ""), getattr(me, "last_name", "")])).strip() or "Telegram User"
        restored = UserSession(
            token=token,
            session_type="user",
            client=client,
            api_id=env["api_id"],
            api_hash=env["api_hash"],
            user_id=me.id,
            username=getattr(me, "username", None),
            display_name=display_name,
            phone=getattr(me, "phone", None),
        )
        SESSIONS[token] = restored
        RECEIVER_BOT_STATE["owner_session"] = restored
        RECEIVER_BOT_STATE["channel_list"] = await _load_bot_channel_list(restored)

        with sqlite3.connect(DB_PATH) as conn:
            conn.row_factory = sqlite3.Row
            rows = conn.execute("SELECT * FROM auto_sync_rules").fetchall()
            for r in rows:
                t_bots = json.loads(r["target_bots_json"]) if r["target_bots_json"] else [r["target_bot"]]
                restored.auto_rules[r["rule_id"]] = AutoSyncRule(
                    rule_id=r["rule_id"],
                    owner_token=token,
                    source_id=int(r["source_id"]),
                    source_title=r["source_title"],
                    target_bot=r["target_bot"],
                    target_bots=t_bots,
                    mirror_bot=r["mirror_bot"],
                    active=bool(r["active"]),
                    history_status=r["history_status"],
                    history_forwarded_count=int(r["history_forwarded_count"]),
                    total_estimated=int(r["total_estimated"]),
                    live_forwarded_count=int(r["live_forwarded_count"]),
                    last_message_id=int(r["last_message_id"] or 0),
                    error_message=r["error_message"],
                    cancel_history=not bool(r["active"]),
                    created_at=float(r["created_at"]),
                )

        ensure_live_watcher(restored)
        if any(r.active and r.history_status in ("running", "flood_wait") for r in restored.auto_rules.values()):
            asyncio.create_task(_process_bot_history_queue(restored))
    except Exception:
        pass


@asynccontextmanager
async def lifespan(_app: FastAPI):
    init_db()
    env = get_env_creds()
    if env["has_env_bots"] and env["has_env_creds"]:
        try:
            await start_receiver_bot(
                env["main_bot_token"],
                env["api_id"],
                env["api_hash"],
                env["target_username"] or None,
                env["owner_id"] or None,
            )
            await _restore_persistent_state(env)
        except Exception as exc:
            RECEIVER_BOT_STATE["error"] = str(exc)
    yield
    for sess in list(SESSIONS.values()):
        if sess.client:
            try:
                await sess.client.disconnect()
            except Exception:
                pass
    if RECEIVER_BOT_STATE["client"] is not None:
        try:
            await RECEIVER_BOT_STATE["client"].disconnect()
        except Exception:
            pass


app = FastAPI(title="TeleRelay Single-File Host", lifespan=lifespan)


# ---------------------------------------------------------------------------
# Request Schemas
# ---------------------------------------------------------------------------
class BotLoginRequest(BaseModel):
    api_id: Optional[int] = None
    api_hash: Optional[str] = None
    main_bot_token: Optional[str] = None
    forward_target: Optional[str] = None
    owner_id: Optional[str] = None


class SendCodeRequest(BaseModel):
    api_id: Optional[int] = None
    api_hash: Optional[str] = None
    phone: str = Field(min_length=5, max_length=32)


class ResendCodeRequest(BaseModel):
    login_id: str = Field(min_length=8)


class QrStartRequest(BaseModel):
    api_id: Optional[int] = None
    api_hash: Optional[str] = None


class QrPasswordRequest(BaseModel):
    qr_id: str = Field(min_length=8)
    password: str = Field(min_length=1, max_length=256)


class SessionLoginRequest(BaseModel):
    api_id: Optional[int] = None
    api_hash: Optional[str] = None
    session_string: str = Field(min_length=16, max_length=4096)


class VerifyCodeRequest(BaseModel):
    login_id: str = Field(min_length=8)
    code: str = Field(min_length=3, max_length=32)


class VerifyPasswordRequest(BaseModel):
    login_id: str = Field(min_length=8)
    password: str = Field(min_length=1, max_length=256)


class ForwardAllRequest(BaseModel):
    source_id: int
    target_bot: str = Field(min_length=2, max_length=100)
    mirror_bot: Optional[str] = None
    delay_ms: int = Field(default=550, ge=150, le=5000)


class ReceiverBotRequest(BaseModel):
    bot_token: Optional[str] = None
    forward_to_bot: Optional[str] = None
    owner_id: Optional[str] = None
    api_id: Optional[int] = None
    api_hash: Optional[str] = None


# ---------------------------------------------------------------------------
# API Routes
# ---------------------------------------------------------------------------
@app.get("/api/config/defaults")
async def api_config_defaults():
    env = get_env_creds()
    owner_masked = (
        f"{env['owner_id'][:3]}***{env['owner_id'][-3:]}"
        if env["has_env_owner"]
        else None
    )
    return {
        "has_env_creds": env["has_env_creds"],
        "has_env_bots": env["has_env_bots"],
        "has_env_owner": env["has_env_owner"],
        "owner_id_masked": owner_masked,
        "boot_bot_running": RECEIVER_BOT_STATE["running"],
        "main_bot_username": RECEIVER_BOT_STATE["username"],
        "target_username": RECEIVER_BOT_STATE["forward_to_bot"],
        "boot_bot_error": RECEIVER_BOT_STATE["error"],
    }


@app.post("/api/auth/saved-secrets")
async def api_auth_saved_secrets():
    env = get_env_creds()
    if not env["has_env_creds"] or not env["has_env_bots"]:
        raise HTTPException(
            status_code=400,
            detail="Set TELEGRAM_API_ID, TELEGRAM_API_HASH, and MAIN_BOT_TOKEN in .env or environment variables.",
        )
    owner_str = env["owner_id"] if env["has_env_owner"] else "0"
    owner_id_int = int(owner_str) if owner_str.isdigit() else 0
    token = secrets.token_urlsafe(32)
    sess = UserSession(
        token=token,
        session_type="bot",
        client=None,
        api_id=env["api_id"],
        api_hash=env["api_hash"],
        user_id=owner_id_int,
        username=(RECEIVER_BOT_STATE["username"] or "").lstrip("@") or None,
        display_name=f"Saved Secrets ({RECEIVER_BOT_STATE['username'] or 'Bot Active'})",
        phone=None,
    )
    if not RECEIVER_BOT_STATE["running"]:
        bot_username = await start_receiver_bot(
            env["main_bot_token"],
            env["api_id"],
            env["api_hash"],
            env["target_username"] or None,
            env["owner_id"] or None,
            sess,
        )
        sess.username = bot_username.lstrip("@")
        sess.display_name = f"Saved Secrets ({bot_username})"
    else:
        if not (RECEIVER_BOT_STATE.get("owner_session") and RECEIVER_BOT_STATE["owner_session"].client):
            RECEIVER_BOT_STATE["owner_session"] = sess
        bot_username = RECEIVER_BOT_STATE["username"]
    SESSIONS[token] = sess
    return {
        "token": token,
        "session_type": "bot",
        "bot_username": bot_username,
        "forward_to_bot": RECEIVER_BOT_STATE["forward_to_bot"],
        "user": {"id": owner_id_int, "username": sess.username, "display_name": sess.display_name},
    }


@app.post("/api/auth/bot-login")
async def api_bot_login(payload: BotLoginRequest):
    env = get_env_creds()
    api_id = payload.api_id or env["api_id"]
    api_hash = (payload.api_hash or "").strip() or env["api_hash"]
    main_bot_token = (payload.main_bot_token or "").strip() or env["main_bot_token"]
    target_username = (payload.forward_target or "").strip() or env["target_username"]
    owner_id = (payload.owner_id or "").strip() or env["owner_id"]

    if api_id <= 0 or len(api_hash) < 8:
        raise HTTPException(status_code=400, detail="Valid API ID and API Hash are required.")
    if not BOT_TOKEN_RE.match(main_bot_token):
        raise HTTPException(status_code=400, detail="Valid Main Bot Token is required.")
    if not re.match(r"^\d{4,20}$", owner_id):
        raise HTTPException(status_code=400, detail="Valid numeric Owner ID is required.")

    token = secrets.token_urlsafe(32)
    owner_id_int = int(owner_id)
    matches_boot = (
        env["has_env_bots"]
        and main_bot_token == env["main_bot_token"]
        and RECEIVER_BOT_STATE["running"]
    )
    sess = UserSession(
        token=token,
        session_type="bot",
        client=None,
        api_id=api_id,
        api_hash=api_hash,
        user_id=owner_id_int,
        username=None,
        display_name=f"Owner {owner_id_int}",
        phone=None,
    )
    if matches_boot:
        RECEIVER_BOT_STATE["owner_id"] = owner_id
        if target_username:
            parsed, _ = parse_target_usernames(target_username)
            if parsed:
                RECEIVER_BOT_STATE["forward_to_bots"] = parsed
                RECEIVER_BOT_STATE["forward_to_bot"] = parsed[0]
        bot_username = RECEIVER_BOT_STATE["username"] or "@bot"
    else:
        bot_username = await start_receiver_bot(
            main_bot_token,
            api_id,
            api_hash,
            target_username or None,
            owner_id,
            sess,
        )
    sess.username = bot_username.lstrip("@")
    SESSIONS[token] = sess
    return {
        "token": token,
        "session_type": "bot",
        "bot_username": bot_username,
        "forward_to_bot": RECEIVER_BOT_STATE["forward_to_bot"],
        "forward_to_bots": RECEIVER_BOT_STATE["forward_to_bots"],
        "user": {"id": owner_id_int, "username": sess.username, "display_name": f"Bot Mode ({bot_username})"},
    }


@app.post("/api/auth/send-code")
async def api_send_code(payload: SendCodeRequest):
    env = get_env_creds()
    api_id = payload.api_id or env["api_id"]
    api_hash = (payload.api_hash or "").strip() or env["api_hash"]
    if api_id <= 0 or len(api_hash) < 8:
        raise HTTPException(status_code=400, detail="Valid Telegram API ID and API Hash are required.")

    ok_phone, phone_or_err = normalize_phone_number(payload.phone)
    if not ok_phone:
        raise HTTPException(status_code=400, detail=phone_or_err)

    client = create_user_client(api_id, api_hash, "")
    await client.connect()
    try:
        sent_info = await send_or_resend_code(client, phone_or_err)
    except Exception as exc:
        await client.disconnect()
        raise HTTPException(status_code=400, detail=str(exc))

    login_id = secrets.token_urlsafe(24)
    PENDING_LOGINS[login_id] = PendingLogin(
        client=client,
        api_id=api_id,
        api_hash=api_hash,
        phone=phone_or_err,
        phone_code_hash=sent_info["phone_code_hash"],
        is_code_via_app=sent_info["is_code_via_app"],
        delivery_type=sent_info["delivery_type"],
        delivery_hint=sent_info["delivery_hint"],
        can_resend=sent_info["can_resend"],
    )
    return {
        "login_id": login_id,
        "step": "otp",
        "is_code_via_app": sent_info["is_code_via_app"],
        "delivery_type": sent_info["delivery_type"],
        "delivery_hint": sent_info["delivery_hint"],
        "can_resend": sent_info["can_resend"],
    }


@app.post("/api/auth/resend-code")
async def api_resend_code(payload: ResendCodeRequest):
    pending = PENDING_LOGINS.get(payload.login_id)
    if not pending:
        raise HTTPException(status_code=400, detail="Login session expired. Start again.")
    try:
        sent_info = await send_or_resend_code(pending.client, pending.phone, pending.phone_code_hash)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))

    pending.phone_code_hash = sent_info["phone_code_hash"]
    pending.is_code_via_app = sent_info["is_code_via_app"]
    pending.delivery_type = sent_info["delivery_type"]
    pending.delivery_hint = sent_info["delivery_hint"]
    pending.can_resend = sent_info["can_resend"]
    return {
        "login_id": payload.login_id,
        "step": "otp",
        "is_code_via_app": sent_info["is_code_via_app"],
        "delivery_type": sent_info["delivery_type"],
        "delivery_hint": sent_info["delivery_hint"],
        "can_resend": sent_info["can_resend"],
    }


@app.post("/api/auth/verify-code")
async def api_verify_code(payload: VerifyCodeRequest):
    pending = PENDING_LOGINS.get(payload.login_id)
    if not pending:
        raise HTTPException(status_code=400, detail="Login session expired. Start again.")
    clean_code = re.sub(r"\D+", "", payload.code)
    if len(clean_code) < 4 or len(clean_code) > 8:
        raise HTTPException(status_code=400, detail="Enter the numeric verification code received from Telegram.")

    try:
        await pending.client.sign_in(
            phone=pending.phone,
            code=clean_code,
            phone_code_hash=pending.phone_code_hash,
        )
    except SessionPasswordNeededError:
        return {"step": "password", "login_id": payload.login_id}
    except (PhoneCodeInvalidError, PhoneCodeExpiredError) as exc:
        raise HTTPException(status_code=400, detail=f"Invalid or expired OTP code: {exc}")
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Verification failed: {exc}")

    me = await pending.client.get_me()
    PENDING_LOGINS.pop(payload.login_id, None)
    sess = _create_user_session_from_pending(pending, me)
    return {
        "step": "authenticated",
        "session_type": "user",
        "token": sess.token,
        "user": {"id": me.id, "username": getattr(me, "username", None), "display_name": sess.display_name},
    }


@app.post("/api/auth/verify-password")
async def api_verify_password(payload: VerifyPasswordRequest):
    pending = PENDING_LOGINS.get(payload.login_id)
    if not pending:
        raise HTTPException(status_code=400, detail="Login session expired. Start again.")

    try:
        await pending.client.sign_in(password=payload.password)
    except PasswordHashInvalidError:
        raise HTTPException(status_code=400, detail="Incorrect 2FA cloud password.")
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"2FA sign-in failed: {exc}")

    me = await pending.client.get_me()
    PENDING_LOGINS.pop(payload.login_id, None)
    sess = _create_user_session_from_pending(pending, me)
    return {
        "step": "authenticated",
        "session_type": "user",
        "token": sess.token,
        "user": {"id": me.id, "username": getattr(me, "username", None), "display_name": sess.display_name},
    }


@app.post("/api/auth/qr/start")
async def api_qr_start(payload: Optional[QrStartRequest] = None):
    env = get_env_creds()
    api_id = (payload.api_id if payload else None) or env["api_id"]
    api_hash = ((payload.api_hash if payload else None) or "").strip() or env["api_hash"]
    if api_id <= 0 or len(api_hash) < 8:
        raise HTTPException(status_code=400, detail="Valid Telegram API ID and API Hash are required.")
    try:
        entry = await start_qr_login_session(api_id, api_hash)
        return {
            "qr_id": entry.qr_id,
            "login_url": entry.login_url,
            "qr_data_url": entry.qr_data_url,
            "expires": entry.expires,
            "status": entry.status,
        }
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Could not start QR login: {exc}")


@app.get("/api/auth/qr/status/{qr_id}")
async def api_qr_status(qr_id: str):
    entry = PENDING_QRS.get(qr_id)
    if not entry:
        raise HTTPException(status_code=404, detail="QR login session not found or expired.")
    if entry.status == "authenticated" and entry.session_token:
        PENDING_QRS.pop(qr_id, None)
        return {
            "status": "authenticated",
            "session_type": "user",
            "token": entry.session_token,
            "user": entry.user_info,
        }
    return {
        "status": entry.status,
        "error": entry.error,
        "expires": entry.expires,
        "login_url": entry.login_url,
    }


@app.post("/api/auth/qr/password")
async def api_qr_password(payload: QrPasswordRequest):
    entry = PENDING_QRS.get(payload.qr_id)
    if not entry:
        raise HTTPException(status_code=400, detail="QR login session expired. Generate a new QR code.")
    try:
        await entry.client.sign_in(password=payload.password)
    except PasswordHashInvalidError:
        raise HTTPException(status_code=400, detail="Incorrect 2FA cloud password.")
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"2FA sign-in failed: {exc}")

    me = await entry.client.get_me()
    PENDING_QRS.pop(payload.qr_id, None)
    sess = _create_user_session_from_client(entry.client, entry.api_id, entry.api_hash, me)
    return {
        "step": "authenticated",
        "session_type": "user",
        "token": sess.token,
        "user": {"id": me.id, "username": getattr(me, "username", None), "display_name": sess.display_name},
    }


@app.post("/api/auth/session-login")
async def api_session_login(payload: SessionLoginRequest):
    env = get_env_creds()
    api_id = payload.api_id or env["api_id"]
    api_hash = (payload.api_hash or "").strip() or env["api_hash"]
    if api_id <= 0 or len(api_hash) < 8:
        raise HTTPException(status_code=400, detail="Valid Telegram API ID and API Hash are required.")

    client = create_user_client(api_id, api_hash, payload.session_string.strip())
    await client.connect()
    try:
        if not await client.is_user_authorized():
            await client.disconnect()
            raise HTTPException(status_code=400, detail="Session string is invalid or expired.")
        me = await client.get_me()
    except HTTPException:
        raise
    except Exception as exc:
        await client.disconnect()
        raise HTTPException(status_code=400, detail=f"Session login failed: {exc}")

    sess = _create_user_session_from_client(client, api_id, api_hash, me)
    return {
        "step": "authenticated",
        "session_type": "user",
        "token": sess.token,
        "user": {"id": me.id, "username": getattr(me, "username", None), "display_name": sess.display_name},
    }


@app.post("/api/auth/logout")
async def api_logout(session: UserSession = Depends(require_session)):
    SESSIONS.pop(session.token, None)
    for rule in session.auto_rules.values():
        rule.active = False
        rule.cancel_history = True
    if session.client:
        if RECEIVER_BOT_STATE.get("owner_session") is session:
            RECEIVER_BOT_STATE["owner_session"] = None
            persist_state_to_db()
        try:
            await session.client.disconnect()
        except Exception:
            pass
    return {"ok": True}


@app.get("/api/dialogs")
async def api_dialogs(session: UserSession = Depends(require_session)):
    if not session.client:
        return {"requires_user_login": True, "counts": {"total": 0, "channels": 0, "supergroups": 0, "groups": 0, "bots": 0}, "dialogs": []}
    dialogs = await session.client.get_dialogs()
    items: List[Dict[str, Any]] = []
    counts = {"total": 0, "channels": 0, "supergroups": 0, "groups": 0, "bots": 0}

    for d in dialogs:
        ent = d.entity
        kind = None
        if isinstance(ent, Channel):
            if getattr(ent, "broadcast", False):
                kind = "channel"
                counts["channels"] += 1
            else:
                kind = "supergroup"
                counts["supergroups"] += 1
        elif isinstance(ent, Chat):
            kind = "group"
            counts["groups"] += 1
        elif isinstance(ent, User) and getattr(ent, "bot", False):
            kind = "bot"
            counts["bots"] += 1
        else:
            continue

        counts["total"] += 1
        items.append(
            {
                "id": d.id,
                "raw_id": getattr(ent, "id", d.id),
                "title": d.name or "Untitled",
                "username": getattr(ent, "username", None),
                "kind": kind,
                "participants_count": getattr(ent, "participants_count", None),
                "unread_count": d.unread_count or 0,
                "last_message_id": getattr(d.message, "id", 0) if d.message else 0,
            }
        )

    return {"requires_user_login": False, "counts": counts, "dialogs": items}


@app.get("/api/dialogs/{dialog_id}/preview")
async def api_dialog_preview(dialog_id: int, session: UserSession = Depends(require_session)):
    if not session.client:
        raise HTTPException(status_code=400, detail="Phone login required")
    try:
        entity = await session.client.get_entity(dialog_id)
        msgs = await session.client.get_messages(entity, limit=8)
        total = getattr(msgs, "total", len(msgs))
        preview = [
            {
                "id": m.id,
                "date": m.date.isoformat() if m.date else None,
                "text": (m.message or "")[:240],
                "has_media": bool(m.media),
            }
            for m in msgs
        ]
        return {"total_messages": total, "messages": preview}
    except ChannelPrivateError:
        raise HTTPException(status_code=403, detail="This channel is private or inaccessible.")
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Could not inspect channel: {exc}")


async def _run_forward_job(job: ForwardJob, session: UserSession, delay_ms: int) -> None:
    try:
        source_entity = await session.client.get_entity(job.source_id)
        raw_targets = list(job.target_bots or [job.target_bot])
        if job.mirror_bot:
            raw_targets.extend(re.split(r"[\s,;|\n]+", job.mirror_bot))
        target_names, _ = parse_target_usernames(raw_targets)
        targets = [await session.client.get_entity(t_name) for t_name in target_names]

        probe = await session.client.get_messages(source_entity, limit=1)
        job.total_estimated = getattr(probe, "total", 0) or 0

        batch: List[Any] = []
        iter_kw: Dict[str, Any] = {"reverse": True}
        if job.last_message_id > 0:
            iter_kw["min_id"] = job.last_message_id
        async for msg in session.client.iter_messages(source_entity, **iter_kw):
            if job.cancel_requested:
                job.status = "cancelled"
                job.finished_at = time.time()
                return
            if not getattr(msg, "message", None) and not getattr(msg, "media", None):
                continue
            batch.append(msg)
            if len(batch) >= 25:
                chunk = batch.copy()
                batch.clear()
                sent = await _forward_batch_with_fallback(
                    session,
                    targets,
                    source_entity,
                    chunk,
                    lambda s: setattr(job, "wait_seconds", s) or setattr(job, "status", "flood_wait" if s > 0 else "running"),
                    lambda: job.cancel_requested,
                )
                job.forwarded_count += sent
                job.batch_count += 1
                if sent > 0 and chunk:
                    job.last_message_id = max(job.last_message_id, chunk[-1].id)
                await asyncio.sleep(delay_ms / 1000.0)

        if batch and not job.cancel_requested:
            sent = await _forward_batch_with_fallback(
                session,
                targets,
                source_entity,
                batch,
                lambda s: setattr(job, "wait_seconds", s) or setattr(job, "status", "flood_wait" if s > 0 else "running"),
                lambda: job.cancel_requested,
            )
            job.forwarded_count += sent
            job.batch_count += 1
            if sent > 0 and batch:
                job.last_message_id = max(job.last_message_id, batch[-1].id)

        job.status = "cancelled" if job.cancel_requested else "completed"
        job.finished_at = time.time()
    except Exception as exc:
        job.status = "error"
        job.error_message = str(exc)
        job.finished_at = time.time()


async def _run_auto_sync_history(rule: AutoSyncRule, session: UserSession, delay_ms: int) -> None:
    if rule.is_history_worker_running:
        return
    rule.is_history_worker_running = True
    rule.error_message = None
    try:
        source_entity = await session.client.get_entity(rule.source_id)
        target_names = get_rule_targets(rule)
        if not target_names:
            raise RuntimeError("No target @username configured")
        targets = [await session.client.get_entity(t_name) for t_name in target_names]

        probe = await session.client.get_messages(source_entity, limit=1)
        rule.total_estimated = getattr(probe, "total", 0) or 0

        batch: List[Any] = []
        iter_kw: Dict[str, Any] = {"reverse": True}
        if rule.last_message_id > 0:
            iter_kw["min_id"] = rule.last_message_id

        async for msg in session.client.iter_messages(source_entity, **iter_kw):
            if rule.cancel_history or not rule.active:
                rule.history_status = "paused"
                persist_state_to_db()
                return
            if not getattr(msg, "message", None) and not getattr(msg, "media", None):
                continue
            batch.append(msg)
            if len(batch) >= 25:
                chunk = batch.copy()
                batch.clear()
                sent = await _forward_batch_with_fallback(
                    session,
                    targets,
                    source_entity,
                    chunk,
                    lambda s: setattr(rule, "wait_seconds", s) or setattr(rule, "history_status", "flood_wait" if s > 0 else "running"),
                    lambda: rule.cancel_history or not rule.active,
                )
                rule.history_forwarded_count += sent
                if sent > 0 and chunk:
                    rule.last_message_id = max(rule.last_message_id, chunk[-1].id)
                persist_state_to_db()
                await asyncio.sleep(delay_ms / 1000.0)

        if batch and not rule.cancel_history and rule.active:
            sent = await _forward_batch_with_fallback(
                session,
                targets,
                source_entity,
                batch,
                lambda s: setattr(rule, "wait_seconds", s) or setattr(rule, "history_status", "flood_wait" if s > 0 else "running"),
                lambda: rule.cancel_history or not rule.active,
            )
            rule.history_forwarded_count += sent
            if sent > 0 and batch:
                rule.last_message_id = max(rule.last_message_id, batch[-1].id)
            persist_state_to_db()

        if rule.cancel_history or not rule.active:
            rule.history_status = "paused"
            persist_state_to_db()
            return

        rule.history_status = "completed"
        rule.wait_seconds = 0
        persist_state_to_db()
    except Exception as exc:
        rule.history_status = "error"
        rule.error_message = str(exc)
        persist_state_to_db()
    finally:
        rule.is_history_worker_running = False


@app.post("/api/forward/start")
async def api_forward_start(payload: ForwardAllRequest, session: UserSession = Depends(require_session)):
    if not session.client:
        raise HTTPException(status_code=400, detail="Sign in with phone account to forward channels")
    try:
        source_entity = await session.client.get_entity(payload.source_id)
        source_title = getattr(source_entity, "title", None) or getattr(source_entity, "first_name", str(payload.source_id))
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Invalid source channel: {exc}")

    t_list, inv_t = parse_target_usernames([payload.target_bot, payload.mirror_bot])
    if inv_t or not t_list:
        raise HTTPException(status_code=400, detail="Enter 1 or more valid target @usernames")

    job_id = secrets.token_urlsafe(12)
    job = ForwardJob(
        job_id=job_id,
        owner_token=session.token,
        source_id=payload.source_id,
        source_title=source_title,
        target_bot=t_list[0],
        target_bots=t_list,
        mirror_bot=", ".join(t_list[1:]) if len(t_list) > 1 else None,
    )
    JOBS[job_id] = job
    asyncio.create_task(_run_forward_job(job, session, payload.delay_ms))
    return {"job_id": job_id, "source_title": source_title, "target_bot": t_list[0], "target_bots": t_list}


@app.get("/api/forward/status/{job_id}")
async def api_forward_status(job_id: str, session: UserSession = Depends(require_session)):
    job = JOBS.get(job_id)
    if not job or job.owner_token != session.token:
        raise HTTPException(status_code=404, detail="Job not found")
    return {
        "job_id": job.job_id,
        "source_title": job.source_title,
        "target_bot": job.target_bot,
        "target_bots": job.target_bots,
        "status": job.status,
        "forwarded_count": job.forwarded_count,
        "total_estimated": job.total_estimated,
        "last_message_id": job.last_message_id,
        "wait_seconds": job.wait_seconds,
        "error_message": job.error_message,
    }


@app.post("/api/forward/cancel/{job_id}")
async def api_forward_cancel(job_id: str, session: UserSession = Depends(require_session)):
    job = JOBS.get(job_id)
    if not job or job.owner_token != session.token:
        raise HTTPException(status_code=404, detail="Job not found")
    job.cancel_requested = True
    return {"ok": True}


@app.post("/api/auto-sync/start")
async def api_auto_sync_start(payload: ForwardAllRequest, session: UserSession = Depends(require_session)):
    if not session.client:
        raise HTTPException(status_code=400, detail="Sign in with phone account to auto-sync channels")
    try:
        source_entity = await session.client.get_entity(payload.source_id)
        source_title = getattr(source_entity, "title", None) or getattr(source_entity, "first_name", str(payload.source_id))
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Invalid source channel: {exc}")

    t_list, inv_t = parse_target_usernames([payload.target_bot, payload.mirror_bot])
    if inv_t or not t_list:
        raise HTTPException(status_code=400, detail="Enter 1 or more valid target @usernames")

    ensure_live_watcher(session)
    rule_id = secrets.token_urlsafe(10)
    rule = AutoSyncRule(
        rule_id=rule_id,
        owner_token=session.token,
        source_id=payload.source_id,
        source_title=source_title,
        target_bot=t_list[0],
        target_bots=t_list,
        mirror_bot=", ".join(t_list[1:]) if len(t_list) > 1 else None,
    )
    session.auto_rules[rule_id] = rule
    persist_state_to_db()
    asyncio.create_task(_run_auto_sync_history(rule, session, payload.delay_ms))
    return {"rule_id": rule_id}


@app.get("/api/auto-sync/rules")
async def api_auto_sync_rules(session: UserSession = Depends(require_session)):
    return {
        "rules": [
            {
                "rule_id": r.rule_id,
                "source_id": r.source_id,
                "source_title": r.source_title,
                "target_bot": r.target_bot,
                "target_bots": get_rule_targets(r),
                "mirror_bot": r.mirror_bot,
                "active": r.active,
                "history_status": r.history_status,
                "history_forwarded_count": r.history_forwarded_count,
                "total_estimated": r.total_estimated,
                "live_forwarded_count": r.live_forwarded_count,
                "last_message_id": r.last_message_id,
                "error_message": r.error_message,
            }
            for r in session.auto_rules.values()
        ]
    }


@app.post("/api/auto-sync/toggle/{rule_id}")
async def api_auto_sync_toggle(rule_id: str, session: UserSession = Depends(require_session)):
    rule = session.auto_rules.get(rule_id)
    if not rule:
        raise HTTPException(status_code=404, detail="Rule not found")
    was_stopped = (not rule.active) or rule.history_status in ("paused", "error")
    if was_stopped:
        rule.active = True
        rule.cancel_history = False
        rule.error_message = None
        if rule.history_status in ("paused", "error"):
            rule.history_status = "running"
            asyncio.create_task(_run_auto_sync_history(rule, session, 550))
    else:
        rule.active = False
        if rule.history_status in ("running", "flood_wait"):
            rule.cancel_history = True
            rule.history_status = "paused"
    persist_state_to_db()
    return {"active": rule.active, "history_status": rule.history_status, "last_message_id": rule.last_message_id}


@app.post("/api/auto-sync/resume/{rule_id}")
async def api_auto_sync_resume(rule_id: str, session: UserSession = Depends(require_session)):
    rule = session.auto_rules.get(rule_id)
    if not rule:
        raise HTTPException(status_code=404, detail="Rule not found")
    if not session.client:
        raise HTTPException(status_code=400, detail="Telegram account client not connected")
    ensure_live_watcher(session)
    rule.active = True
    rule.cancel_history = False
    rule.error_message = None
    if rule.history_status != "completed":
        rule.history_status = "running"
        asyncio.create_task(_run_auto_sync_history(rule, session, 550))
    persist_state_to_db()
    return {"active": rule.active, "history_status": rule.history_status, "last_message_id": rule.last_message_id}


@app.post("/api/receiver-bot/start")
async def api_receiver_bot_start(payload: ReceiverBotRequest, session: UserSession = Depends(require_session)):
    env = get_env_creds()
    api_id = payload.api_id or session.api_id or env["api_id"]
    api_hash = payload.api_hash or session.api_hash or env["api_hash"]
    bot_token = (payload.bot_token or "").strip() or env["main_bot_token"]
    target_username = (payload.forward_to_bot or "").strip() or env["target_username"]
    owner_id = (payload.owner_id or "").strip() or env["owner_id"] or str(session.user_id)
    if not BOT_TOKEN_RE.match(bot_token):
        raise HTTPException(status_code=400, detail="Valid Main Bot Token is required.")
    try:
        if (
            RECEIVER_BOT_STATE["running"]
            and RECEIVER_BOT_STATE.get("bot_token") == bot_token
        ):
            if session.client:
                RECEIVER_BOT_STATE["owner_session"] = session
            RECEIVER_BOT_STATE["owner_id"] = owner_id
            if target_username:
                parsed, _ = parse_target_usernames(target_username)
                if parsed:
                    RECEIVER_BOT_STATE["forward_to_bots"] = parsed
                    RECEIVER_BOT_STATE["forward_to_bot"] = parsed[0]
            persist_state_to_db()
            return {
                "running": True,
                "username": RECEIVER_BOT_STATE["username"],
                "forward_to_bot": RECEIVER_BOT_STATE["forward_to_bot"],
                "forward_to_bots": RECEIVER_BOT_STATE["forward_to_bots"],
                "owner_id": RECEIVER_BOT_STATE["owner_id"],
            }

        username = await start_receiver_bot(
            bot_token,
            api_id,
            api_hash,
            target_username or None,
            owner_id,
            session,
        )
        return {
            "running": True,
            "username": username,
            "forward_to_bot": RECEIVER_BOT_STATE["forward_to_bot"],
            "forward_to_bots": RECEIVER_BOT_STATE["forward_to_bots"],
            "owner_id": RECEIVER_BOT_STATE["owner_id"],
        }
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Could not start saved bot: {exc}")


@app.get("/api/receiver-bot/archive")
async def api_receiver_archive():
    stats = get_archive_stats()
    return {
        "bot_running": RECEIVER_BOT_STATE["running"],
        "bot_username": RECEIVER_BOT_STATE["username"],
        "forward_to_bot": RECEIVER_BOT_STATE["forward_to_bot"],
        "forward_to_bots": RECEIVER_BOT_STATE["forward_to_bots"],
        "owner_id": RECEIVER_BOT_STATE["owner_id"],
        "error": RECEIVER_BOT_STATE["error"],
        "total": stats["total"],
        "recent": stats["recent"],
    }


EMBEDDED_HTML = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width,initial-scale=1" />
<title>TeleRelay — Python Single-File Telegram Host</title>
<link href="https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@400;500;600&family=Outfit:wght@500;600;700&family=Plus+Jakarta+Sans:wght@400;500;600;700&display=swap" rel="stylesheet" />
<style>
  :root { --bg:#06090F; --surface:#0C111B; --elev:#121927; --border:rgba(148,163,184,0.14); --text:#F1F5F9; --muted:#8B9AB2; --accent:#38BDF8; --ok:#10B981; }
  * { box-sizing:border-box; }
  body { margin:0; background:radial-gradient(circle at 18% 0%, rgba(56,189,248,0.08), transparent 45%), var(--bg); color:var(--text); font-family:'Plus Jakarta Sans',sans-serif; min-height:100vh; }
  h1,h2,h3,.display { font-family:'Outfit',sans-serif; }
  .mono { font-family:'JetBrains Mono',monospace; font-variant-numeric:tabular-nums; }
  .shell { max-width:1280px; margin:0 auto; padding:24px; }
  header { display:flex; align-items:center; justify-content:space-between; gap:24px; padding-bottom:20px; border-bottom:1px solid var(--border); }
  .wordmark { font-size:20px; font-weight:700; letter-spacing:-0.02em; }
  .btn { display:inline-flex; align-items:center; justify-content:center; gap:8px; padding:10px 18px; border-radius:10px; font-weight:600; font-size:14px; border:1px solid transparent; cursor:pointer; transition:transform .16s, background .18s; white-space:nowrap; }
  .btn:active { transform:scale(0.97); }
  .btn-primary { background:linear-gradient(180deg, #38BDF8, #0284C7); color:#04111D; }
  .btn-auto { background:linear-gradient(180deg, #34D399, #059669); color:#031B12; }
  .btn-ghost { background:var(--surface); color:var(--text); border-color:var(--border); }
  .grid-auth { display:grid; grid-template-columns:1.05fr 0.95fr; gap:36px; margin-top:38px; align-items:start; }
  .grid-app { display:grid; grid-template-columns:1.1fr 0.9fr; gap:24px; margin-top:24px; }
  .panel { background:var(--surface); border:1px solid var(--border); border-radius:16px; padding:24px; box-shadow:inset 0 1px 0 rgba(255,255,255,0.04); }
  .field { width:100%; background:#06090F; border:1px solid var(--border); color:var(--text); border-radius:10px; padding:11px 14px; font-size:14px; outline:none; }
  .field:focus { border-color:var(--accent); }
  label { display:block; font-size:12px; color:var(--muted); margin-bottom:6px; font-weight:500; }
  .stack { display:flex; flex-direction:column; gap:14px; }
  .stats { display:grid; grid-template-columns:repeat(4,1fr); gap:12px; margin-top:24px; }
  .stat { background:var(--surface); border:1px solid var(--border); border-radius:14px; padding:16px; }
  .stat-val { font-size:28px; font-weight:700; margin-top:6px; }
  .tabs { display:inline-flex; gap:4px; padding:4px; background:#06090F; border:1px solid var(--border); border-radius:10px; }
  .tab { background:transparent; color:var(--muted); border:0; padding:7px 14px; border-radius:7px; font-size:13px; font-weight:600; cursor:pointer; }
  .tab.active { background:var(--elev); color:var(--text); }
  .list { display:flex; flex-direction:column; gap:6px; max-height:540px; overflow:auto; margin-top:14px; }
  .row { width:100%; text-align:left; background:transparent; border:1px solid transparent; border-radius:12px; padding:12px 14px; color:var(--text); cursor:pointer; display:flex; justify-content:space-between; align-items:center; gap:12px; }
  .row:hover { background:var(--elev); }
  .row.selected { background:rgba(56,189,248,0.1); border-color:rgba(56,189,248,0.45); }
  .meta { font-size:12px; color:var(--muted); margin-top:3px; }
  .beam { height:5px; border-radius:4px; background:rgba(148,163,184,0.14); overflow:hidden; margin:12px 0; }
  .beam-fill { height:100%; background:linear-gradient(90deg, #0EA5E9, #38BDF8, #10B981); width:0%; transition:width .3s ease; }
  .toast { font-size:13px; padding:10px 14px; border-radius:10px; background:rgba(239,68,68,0.12); border:1px solid rgba(239,68,68,0.35); color:#FCA5A5; }
  .hidden { display:none !important; }
  @media (max-width: 900px) { .grid-auth,.grid-app,.stats { grid-template-columns:1fr; } }
</style>
</head>
<body>
<div class="shell">
  <header>
    <div class="wordmark display">TeleRelay</div>
    <div style="display:flex;gap:12px;align-items:center;">
      <span id="userLabel" class="meta"></span>
      <button id="logoutBtn" class="btn btn-ghost hidden" onclick="logout()">Sign Out</button>
    </div>
  </header>

  <section id="authView" class="grid-auth">
    <div>
      <h1 class="display" style="font-size:38px;line-height:1.12;margin:0 0 14px;">Forward all past messages &amp; files to multiple targets, then auto-sync 24/7.</h1>
      <p style="color:var(--muted);line-height:1.65;">Runs continuously on this host even when your mobile data is off or Telegram is closed. Track live progress and resume stopped forwards from their exact checkpoint ID.</p>
    </div>
    <div class="panel">
      <div class="tabs" style="margin-bottom:16px;flex-wrap:wrap;">
        <button id="modeUserBtn" class="tab active" onclick="switchAuthMode('user')">Phone + OTP</button>
        <button id="modeQrBtn" class="tab" onclick="switchAuthMode('qr')">QR / Session (No OTP)</button>
        <button id="modeBotBtn" class="tab" onclick="switchAuthMode('bot')">Bot Mode</button>
      </div>
      <div id="authErr" class="toast hidden" style="margin-bottom:14px;"></div>

      <div id="savedSecretsBox" class="hidden" style="margin-bottom:16px;padding:14px;border-radius:12px;background:#06090F;border:1px solid rgba(16,185,129,0.35);">
        <div style="font-size:13px;font-weight:600;color:#34D399;">Saved Secrets / .env Ready</div>
        <div id="savedSecretsMeta" class="meta" style="margin:6px 0 12px;"></div>
        <button class="btn btn-auto" style="width:100%;" onclick="savedSecretsLogin()">Connect with Saved Secrets</button>
      </div>

      <div id="userAuthBox">
        <div id="stepPhone" class="stack">
          <div id="userCredsFields" class="stack">
            <div><label>API ID</label><input id="apiId" class="field mono" placeholder="e.g. 12345678" /></div>
            <div><label>API Hash</label><input id="apiHash" class="field mono" placeholder="32-char hash" /></div>
          </div>
          <div id="userCredsReadyNote" class="meta hidden" style="padding:10px 12px;border-radius:10px;background:#06090F;border:1px solid var(--border);">API ID &amp; API Hash loaded automatically from server Secrets / .env</div>
          <div>
            <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;gap:8px;flex-wrap:wrap;">
              <label style="margin:0;">Phone Number (must start with + &amp; country code)</label>
              <div style="display:flex;gap:6px;">
                <button type="button" class="tab" style="padding:3px 8px;border:1px solid var(--border);background:#06090F;" onclick="setPrefix('+91')">+91</button>
                <button type="button" class="tab" style="padding:3px 8px;border:1px solid var(--border);background:#06090F;" onclick="setPrefix('+62')">+62</button>
                <button type="button" class="tab" style="padding:3px 8px;border:1px solid var(--border);background:#06090F;" onclick="setPrefix('+1')">+1</button>
                <button type="button" class="tab" style="padding:3px 8px;border:1px solid var(--border);background:#06090F;" onclick="setPrefix('+44')">+44</button>
              </div>
            </div>
            <input id="phone" class="field mono" placeholder="+919876543210" />
            <div class="meta">Always include <span class="mono">+</span> and country code (e.g. <span class="mono">+91...</span> or <span class="mono">+1...</span>).</div>
          </div>
          <button class="btn btn-primary" onclick="sendCode()">Send Verification Code</button>
        </div>
        <div id="stepOtp" class="stack hidden">
          <div id="otpHintBox" style="padding:11px 13px;border-radius:10px;background:rgba(56,189,248,0.08);border:1px solid rgba(56,189,248,0.3);font-size:12px;color:#BAE6FD;line-height:1.5;"></div>
          <div><label>Telegram OTP Code</label><input id="otpCode" class="field mono" placeholder="12345" /></div>
          <button class="btn btn-primary" onclick="verifyCode()">Verify Code</button>
          <div style="display:grid;grid-template-columns:1fr 1fr;gap:10px;">
            <button id="resendBtn" class="btn btn-ghost" onclick="resendCode()">Resend SMS</button>
            <button class="btn btn-ghost" onclick="resetAuth()">Back</button>
          </div>
          <button class="btn btn-auto" onclick="switchAuthMode('qr'); startQr();">OTP Not Arriving? Use QR Code</button>
        </div>
        <div id="stepPwd" class="stack hidden">
          <div><label>2FA Cloud Password</label><input id="twoFaPwd" type="password" class="field" placeholder="Enter 2FA password" /></div>
          <button class="btn btn-primary" onclick="verifyPassword()">Unlock Account</button>
        </div>
      </div>

      <div id="qrAuthBox" class="stack hidden">
        <div id="qrStepStart" class="stack">
          <div style="padding:12px;border-radius:10px;background:rgba(16,185,129,0.08);border:1px solid rgba(16,185,129,0.3);font-size:12px;color:#A7F3D0;line-height:1.55;">
            Instant zero-OTP login: scan the QR code or open the login link in Telegram → Settings → Devices → Link Desktop Device, or paste a Telethon StringSession below.
          </div>
          <button class="btn btn-auto" onclick="startQr()">Generate QR Login Code</button>
          <div id="qrPreviewWrap" class="hidden" style="text-align:center;padding:14px;border-radius:12px;background:#06090F;border:1px solid var(--border);">
            <img id="qrImg" class="hidden" style="width:210px;height:210px;border-radius:10px;background:#fff;padding:8px;" alt="Telegram QR Login" />
            <div style="margin-top:10px;word-break:break-all;">
              <a id="qrLink" href="#" class="mono" style="color:var(--accent);font-size:12px;"></a>
            </div>
            <div id="qrStatusText" class="meta" style="margin-top:8px;">Waiting for confirmation...</div>
            <button class="btn btn-ghost" style="margin-top:10px;width:100%;" onclick="startQr()">Refresh QR Code</button>
          </div>
          <div style="border-top:1px solid var(--border);padding-top:14px;margin-top:4px;" class="stack">
            <div><label>Or Paste Existing Telethon StringSession</label><input id="sessionStrInput" type="password" class="field mono" placeholder="1BVtsOH..." /></div>
            <button class="btn btn-ghost" onclick="sessionLogin()">Connect with StringSession</button>
          </div>
        </div>
        <div id="qrStepPwd" class="stack hidden">
          <div><label>2FA Cloud Password (QR Verified)</label><input id="qrTwoFaPwd" type="password" class="field" placeholder="Enter 2FA password" /></div>
          <button class="btn btn-auto" onclick="verifyQrPassword()">Unlock Account</button>
          <button class="btn btn-ghost" onclick="resetQr()">Cancel</button>
        </div>
      </div>

      <div id="botAuthBox" class="stack hidden">
        <div><label>API ID <span id="bApiHint"></span></label><input id="bApiId" class="field mono" placeholder="Numeric API ID" /></div>
        <div><label>API Hash <span id="bHashHint"></span></label><input id="bApiHash" class="field mono" placeholder="API Hash" /></div>
        <div><label>Main Bot Token <span id="bMainHint"></span></label><input id="bMainToken" type="password" class="field mono" placeholder="123456:AAH..." /></div>
        <div><label>Target @username(s) (comma/space separated)</label><input id="bFwdTarget" class="field mono" placeholder="@bot1, @bot2" /></div>
        <div><label>Owner ID</label><input id="bOwnerId" class="field mono" placeholder="e.g. 1000000000" /></div>
        <button class="btn btn-auto" onclick="botLogin()">Connect Main Bot</button>
      </div>
    </div>
  </section>

  <section id="appView" class="hidden">
    <div id="userControls">
      <div class="stats">
        <div class="stat"><div class="meta">Total Joined</div><div id="cntTotal" class="stat-val mono">0</div></div>
        <div class="stat"><div class="meta">Channels</div><div id="cntChannels" class="stat-val mono">0</div></div>
        <div class="stat"><div class="meta">Supergroups</div><div id="cntSupergroups" class="stat-val mono">0</div></div>
        <div class="stat"><div class="meta">Basic Groups</div><div id="cntGroups" class="stat-val mono">0</div></div>
      </div>
    </div>

    <div class="grid-app">
      <div id="channelsCol" class="panel">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;">
          <div class="tabs">
            <button class="tab active" onclick="setFilter('all', this)">All</button>
            <button class="tab" onclick="setFilter('channel', this)">Channels</button>
            <button class="tab" onclick="setFilter('supergroup', this)">Supergroups</button>
            <button class="tab" onclick="setFilter('group', this)">Groups</button>
          </div>
          <button class="btn btn-ghost" style="padding:7px 12px;font-size:12px;" onclick="loadDialogs()">Refresh</button>
        </div>
        <input id="searchInput" class="field" style="margin-top:12px;" placeholder="Search joined channels and groups..." oninput="renderList()" />
        <div id="dialogList" class="list"></div>
      </div>

      <div class="stack">
        <div id="inspectorCol" class="panel">
          <div id="noSelect" style="padding:36px 16px;text-align:center;color:var(--muted);">Click any channel or group on the left to forward all messages &amp; files to multiple targets and arm 24/7 Auto-Sync.</div>
          <div id="inspector" class="hidden">
            <h2 id="selTitle" style="margin:0;"></h2>
            <div id="selMeta" class="meta" style="margin-bottom:16px;"></div>
            <div class="stack">
              <div><label>Target @username(s) — Separate Multiple by Space or Comma</label><input id="targetBot" class="field mono" placeholder="@first_bot, @second_user" /></div>
              <div><label>Additional Target @username(s) (Optional)</label><input id="mirrorBot" class="field mono" placeholder="@backup_bot" /></div>
              <div style="display:grid;grid-template-columns:1fr 1fr;gap:10px;">
                <button class="btn btn-auto" onclick="startAutoSync()">Auto-Sync: All + Live New</button>
                <button class="btn btn-primary" onclick="startForward()">Forward All Once</button>
              </div>
            </div>
            <div id="jobBox" class="hidden" style="margin-top:18px;padding-top:16px;border-top:1px solid var(--border);">
              <div style="display:flex;justify-content:space-between;font-size:13px;"><span id="jobStatus">Running</span><span id="jobCount" class="mono">0 / 0</span></div>
              <div class="beam"><div id="jobBar" class="beam-fill"></div></div>
              <button class="btn btn-ghost" style="width:100%;" onclick="cancelJob()">Stop Forwarding</button>
            </div>
            <div style="margin-top:18px;padding-top:16px;border-top:1px solid var(--border);">
              <div class="meta" style="margin-bottom:8px;">Live Progress &amp; Resume Checkpoints</div>
              <div id="rulesList" class="stack"></div>
            </div>
          </div>
        </div>

        <div class="panel">
          <h3 style="margin:0 0 8px;">Saved Bot Auto-Save &amp; Forward</h3>
          <p class="meta" style="margin:0 0 12px;">Send 1 or MULTIPLE <span class="mono">@username</span>s inside your Main Bot chat (or set them below). Keeps running 24/7 even when data is off.</p>
          <div class="stack">
            <div><label>Main Bot Token</label><input id="botToken" type="password" class="field mono" placeholder="123456:AAH..." /></div>
            <div><label>Target @username(s) (Optional)</label><input id="forwardToBot" class="field mono" placeholder="@bot1, @bot2" /></div>
            <div><label>Owner ID</label><input id="ownerIdInput" class="field mono" placeholder="e.g. 1000000000" /></div>
            <button class="btn btn-ghost" onclick="startReceiverBot()">Start / Update Main Bot</button>
            <div id="botStatus" class="meta"></div>
          </div>
        </div>
      </div>
    </div>
  </section>
</div>

<script>
let authToken = null, loginId = null, qrId = null, qrPollTimer = null, allDialogs = [], currentFilter = 'all', selectedDialog = null, activeJobId = null, pollTimer = null, rulesTimer = null, envDefaults = null;
function esc(s){return String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));}
function showErr(m){const el=document.getElementById('authErr');if(!m){el.classList.add('hidden');return;}el.textContent=m;el.classList.remove('hidden');}
function switchAuthMode(m){modeUserBtn.classList.toggle('active',m==='user');modeQrBtn.classList.toggle('active',m==='qr');modeBotBtn.classList.toggle('active',m==='bot');userAuthBox.classList.toggle('hidden',m!=='user');qrAuthBox.classList.toggle('hidden',m!=='qr');botAuthBox.classList.toggle('hidden',m!=='bot');if(m!=='qr'&&qrPollTimer){clearInterval(qrPollTimer);qrPollTimer=null;}showErr('');}
async function api(p,o={}){const h={'Content-Type':'application/json',...(o.headers||{})};if(authToken)h['Authorization']='Bearer '+authToken;const r=await fetch(p,{...o,headers:h});const d=await r.json().catch(()=>({}));if(!r.ok)throw new Error(d.detail||'Request failed');return d;}
async function loadDefaults(){try{const d=await fetch('/api/config/defaults').then(r=>r.json());envDefaults=d;if(d.has_env_creds){userCredsFields.classList.add('hidden');userCredsReadyNote.classList.remove('hidden');bApiHint.textContent='(Saved)';bHashHint.textContent='(Saved)';}if(d.has_env_bots){bMainHint.textContent='(Saved)';}if(d.has_env_creds&&d.has_env_bots){savedSecretsBox.classList.remove('hidden');const parts=[];if(d.main_bot_username)parts.push('Main: '+d.main_bot_username);if(d.target_username)parts.push('Target: '+d.target_username);if(d.owner_id_masked)parts.push('Owner: '+d.owner_id_masked);savedSecretsMeta.textContent=parts.join(' · ')||'Configured in server environment';}if(d.target_username&&!targetBot.value)targetBot.value=d.target_username;}catch(_){}}
loadDefaults();
async function savedSecretsLogin(){showErr('');try{const r=await api('/api/auth/saved-secrets',{method:'POST'});completeLogin(r);}catch(e){showErr(e.message);}}
async function botLogin(){showErr('');try{const rawApi=bApiId.value.trim();const r=await api('/api/auth/bot-login',{method:'POST',body:JSON.stringify({api_id:rawApi?Number(rawApi):null,api_hash:bApiHash.value.trim()||null,main_bot_token:bMainToken.value.trim()||null,forward_target:bFwdTarget.value.trim()||null,owner_id:bOwnerId.value.trim()||null})});completeLogin(r);}catch(e){showErr(e.message);}}
async function sendCode(){showErr('');try{const rawApi=apiId.value.trim();const r=await api('/api/auth/send-code',{method:'POST',body:JSON.stringify({api_id:rawApi?Number(rawApi):null,api_hash:apiHash.value.trim()||null,phone:phone.value.trim()})});loginId=r.login_id;otpHintBox.textContent=r.delivery_hint||'Verification code requested.';resendBtn.classList.toggle('hidden',!r.can_resend);stepPhone.classList.add('hidden');stepOtp.classList.remove('hidden');}catch(e){showErr(e.message);}}
async function resendCode(){showErr('');if(!loginId)return;try{const r=await api('/api/auth/resend-code',{method:'POST',body:JSON.stringify({login_id:loginId})});otpHintBox.textContent=r.delivery_hint||'Verification code re-sent.';resendBtn.classList.toggle('hidden',!r.can_resend);}catch(e){showErr(e.message);}}
async function verifyCode(){showErr('');try{const r=await api('/api/auth/verify-code',{method:'POST',body:JSON.stringify({login_id:loginId,code:otpCode.value.trim()})});if(r.step==='password'){stepOtp.classList.add('hidden');stepPwd.classList.remove('hidden');}else completeLogin(r);}catch(e){showErr(e.message);}}
async function verifyPassword(){showErr('');try{const r=await api('/api/auth/verify-password',{method:'POST',body:JSON.stringify({login_id:loginId,password:twoFaPwd.value})});completeLogin(r);}catch(e){showErr(e.message);}}
function resetAuth(){stepOtp.classList.add('hidden');stepPwd.classList.add('hidden');stepPhone.classList.remove('hidden');}
function setPrefix(p){const s=phone.value.trim().replace(/^\+\d{1,3}/,'').replace(/^0+/,'');phone.value=p+s;phone.focus();}
async function startQr(){showErr('');if(qrPollTimer){clearInterval(qrPollTimer);qrPollTimer=null;}try{const rawApi=apiId.value.trim();const r=await api('/api/auth/qr/start',{method:'POST',body:JSON.stringify({api_id:rawApi?Number(rawApi):null,api_hash:apiHash.value.trim()||null})});qrId=r.qr_id;qrStepPwd.classList.add('hidden');qrStepStart.classList.remove('hidden');qrPreviewWrap.classList.remove('hidden');if(r.qr_data_url){qrImg.src=r.qr_data_url;qrImg.classList.remove('hidden');}else{qrImg.classList.add('hidden');}qrLink.href=r.login_url;qrLink.textContent=r.login_url;qrStatusText.textContent='Waiting for confirmation in Telegram...';qrPollTimer=setInterval(pollQr,1500);}catch(e){showErr(e.message);}}
async function pollQr(){if(!qrId)return;try{const s=await api('/api/auth/qr/status/'+qrId);if(s.status==='authenticated'){clearInterval(qrPollTimer);qrPollTimer=null;completeLogin(s);}else if(s.status==='needs_password'){clearInterval(qrPollTimer);qrPollTimer=null;qrStepStart.classList.add('hidden');qrStepPwd.classList.remove('hidden');}else if(s.status==='expired'||s.status==='error'){clearInterval(qrPollTimer);qrPollTimer=null;qrStatusText.textContent=s.error||'QR code expired. Click Refresh QR Code.';showErr(s.error||'QR code expired');}}catch(e){clearInterval(qrPollTimer);qrPollTimer=null;}}
async function verifyQrPassword(){showErr('');try{const r=await api('/api/auth/qr/password',{method:'POST',body:JSON.stringify({qr_id:qrId,password:qrTwoFaPwd.value})});completeLogin(r);}catch(e){showErr(e.message);}}
function resetQr(){if(qrPollTimer){clearInterval(qrPollTimer);qrPollTimer=null;}qrStepPwd.classList.add('hidden');qrStepStart.classList.remove('hidden');qrPreviewWrap.classList.add('hidden');}
async function sessionLogin(){showErr('');try{const rawApi=apiId.value.trim();const r=await api('/api/auth/session-login',{method:'POST',body:JSON.stringify({api_id:rawApi?Number(rawApi):null,api_hash:apiHash.value.trim()||null,session_string:sessionStrInput.value.trim()})});completeLogin(r);}catch(e){showErr(e.message);}}
function completeLogin(r){if(qrPollTimer){clearInterval(qrPollTimer);qrPollTimer=null;}authToken=r.token;authView.classList.add('hidden');appView.classList.remove('hidden');logoutBtn.classList.remove('hidden');userLabel.textContent=r.user.display_name+(r.user.username?' (@'+r.user.username+')':'');const isBot=r.session_type==='bot';userControls.classList.toggle('hidden',isBot);channelsCol.classList.toggle('hidden',isBot);inspectorCol.classList.toggle('hidden',isBot);if(!isBot){loadDialogs();loadRules();if(rulesTimer)clearInterval(rulesTimer);rulesTimer=setInterval(loadRules,2500);}else{botStatus.textContent='Main Bot active as '+r.bot_username+(r.forward_to_bot?' → forwarding to '+r.forward_to_bot:'');}}
async function logout(){await api('/api/auth/logout',{method:'POST'}).catch(()=>{});authToken=null;allDialogs=[];selectedDialog=null;appView.classList.add('hidden');logoutBtn.classList.add('hidden');authView.classList.remove('hidden');resetAuth();resetQr();if(rulesTimer)clearInterval(rulesTimer);}
async function loadDialogs(){const r=await api('/api/dialogs');allDialogs=r.dialogs;cntTotal.textContent=r.counts.total;cntChannels.textContent=r.counts.channels;cntSupergroups.textContent=r.counts.supergroups;cntGroups.textContent=r.counts.groups;renderList();}
function setFilter(f,b){currentFilter=f;document.querySelectorAll('.tab').forEach(x=>x.classList.remove('active'));b.classList.add('active');renderList();}
function renderList(){const q=searchInput.value.trim().toLowerCase();const f=allDialogs.filter(d=>(currentFilter==='all'||d.kind===currentFilter)&&(!q||d.title.toLowerCase().includes(q)||(d.username||'').toLowerCase().includes(q)));dialogList.innerHTML=f.map(d=>`<button class="row ${selectedDialog&&selectedDialog.id===d.id?'selected':''}" onclick="selectDialog(${d.id})"><div><div style="font-weight:600;">${esc(d.title)}</div><div class="meta">${esc([d.kind,d.username?'@'+d.username:'Private'].join(' · '))}</div></div><span class="mono meta">#${esc(d.last_message_id)}</span></button>`).join('');}
async function selectDialog(id){selectedDialog=allDialogs.find(d=>d.id===id);renderList();noSelect.classList.add('hidden');inspector.classList.remove('hidden');selTitle.textContent=selectedDialog.title;selMeta.textContent='Loading...';try{const r=await api('/api/dialogs/'+id+'/preview');selMeta.textContent=`${selectedDialog.kind} · ${r.total_messages} total messages`;}catch(e){selMeta.textContent=e.message;}}
async function startForward(){if(!selectedDialog)return;const tb=targetBot.value.trim();if(!tb){selMeta.textContent='Enter destination @username(s) first.';return;}const r=await api('/api/forward/start',{method:'POST',body:JSON.stringify({source_id:selectedDialog.id,target_bot:tb,mirror_bot:mirrorBot.value.trim()||null})});activeJobId=r.job_id;jobBox.classList.remove('hidden');if(pollTimer)clearInterval(pollTimer);pollTimer=setInterval(pollJob,1000);}
async function startAutoSync(){if(!selectedDialog)return;const tb=targetBot.value.trim();if(!tb){selMeta.textContent='Enter destination @username(s) first.';return;}await api('/api/auto-sync/start',{method:'POST',body:JSON.stringify({source_id:selectedDialog.id,target_bot:tb,mirror_bot:mirrorBot.value.trim()||null})});loadRules();}
async function loadRules(){if(!authToken)return;const r=await api('/api/auto-sync/rules');rulesList.innerHTML=r.rules.length?r.rules.map(x=>{const targets=(x.target_bots&&x.target_bots.length?x.target_bots:[x.target_bot]).join(', ');const pct=x.total_estimated?Math.min(100,Math.round((x.history_forwarded_count/x.total_estimated)*100)):(x.history_status==='completed'?100:15);const stopped=(!x.active)||x.history_status==='paused'||x.history_status==='error';return `<div style="padding:12px;border-radius:10px;background:#06090F;border:1px solid var(--border);"><div style="display:flex;justify-content:space-between;gap:8px;align-items:center;"><div><div style="font-size:13px;font-weight:600;">${esc(x.source_title)} → ${esc(targets)}</div><div class="meta mono">History: ${x.history_forwarded_count}/${x.total_estimated||'?'} (${x.history_status}) · Live +${x.live_forwarded_count}${x.last_message_id?' · Checkpoint #'+x.last_message_id:''}</div></div><button class="btn btn-ghost" style="padding:6px 10px;font-size:12px;" onclick="toggleRule('${x.rule_id}',${stopped})">${stopped?(x.last_message_id?'Resume #'+x.last_message_id:'Resume'):'Pause'}</button></div><div class="beam" style="margin:8px 0 0;"><div class="beam-fill" style="width:${pct}%"></div></div></div>`;}).join(''):'<div class="meta">No active auto-sync channels yet.</div>';}
async function toggleRule(id,isStopped){await api((isStopped?'/api/auto-sync/resume/':'/api/auto-sync/toggle/')+id,{method:'POST'});loadRules();}
async function pollJob(){if(!activeJobId)return;const j=await api('/api/forward/status/'+activeJobId);jobStatus.textContent=j.status==='flood_wait'?`Rate pause (${j.wait_seconds}s)`:j.status;jobCount.textContent=`${j.forwarded_count} / ${j.total_estimated||'?'}`;jobBar.style.width=(j.total_estimated?Math.min(100,Math.round((j.forwarded_count/j.total_estimated)*100)):20)+'%';if(['completed','cancelled','error'].includes(j.status))clearInterval(pollTimer);}
async function cancelJob(){if(activeJobId)await api('/api/forward/cancel/'+activeJobId,{method:'POST'});}
async function startReceiverBot(){botStatus.textContent='Starting saved bot...';try{const r=await api('/api/receiver-bot/start',{method:'POST',body:JSON.stringify({bot_token:botToken.value.trim()||null,forward_to_bot:forwardToBot.value.trim()||null,owner_id:ownerIdInput.value.trim()||null})});botStatus.textContent='Saved bot active as '+r.username+(r.forward_to_bots&&r.forward_to_bots.length?' → forwarding to '+r.forward_to_bots.join(', '):'');}catch(e){botStatus.textContent=e.message;}}
</script>
</body>
</html>
"""


@app.get("/", response_class=HTMLResponse)
async def index():
    return HTMLResponse(content=EMBEDDED_HTML)


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8000"))
    uvicorn.run(app, host="0.0.0.0", port=port)
