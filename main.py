"""
Telegram number / OTP bot (SMS provider public API) + web admin panel.

Flow:
  /start -> channel join gate -> "I've Joined - Verify" -> bottom menu opens
  Get Number -> service -> country -> 3 numbers (tap to copy) -> OTP arrives in the user's inbox
  Every OTP is also posted to the OTP channel (number partly hidden).
  Users earn per OTP and can withdraw (BSC (BEP20)); the admin pays from the web panel.
  Data is stored in Firebase Realtime Database.

Setup:
    pip install -r requirements.txt
    Set the variables (see CONFIG below) as environment variables on Render
    (or edit the defaults in the code). Run: python main.py
"""
import asyncio
import base64
import hashlib
import hmac
import html
import json
import os
import random
import re
import string
import time

import httpx
from aiohttp import web
from telegram import (CopyTextButton, InlineKeyboardButton as Btn, InlineKeyboardMarkup as Markup,
                      KeyboardButton as KBtn, ReplyKeyboardMarkup, Update)
from telegram.error import BadRequest, RetryAfter
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler, ContextTypes,
                          MessageHandler, filters)

# --- Google service account for Firebase auth ---
from google.oauth2 import service_account
from google.auth.transport.requests import Request as GoogleRequest

# ======================================================================
# CONFIG: set these as environment variables on Render (defaults = placeholders)
# ======================================================================
def _env(name: str, default: str = "") -> str:
    return os.environ.get(name, default)


# --- required ---
BOT_TOKEN = _env("BOT_TOKEN", "PASTE_NEW_TOKEN_HERE")
BASE_URL = _env("API_BASE_URL", "https://api.2o09.cloud/XXXX/tnevs/@public/api")  # no trailing slash
API_KEY = _env("API_KEY", "PASTE_API_KEY_HERE")

# --- Firebase Realtime Database (empty URL = memory only, nothing saved) ---
FIREBASE_DB_URL = _env("FIREBASE_DB_URL", "")   # https://your-project-default-rtdb.firebaseio.com
# FIREBASE_SECRET: Service Account JSON string (or a file path).
# Paste the whole JSON from Firebase Console -> Project settings -> Service accounts
# -> Generate new private key, as a single env variable value.
FIREBASE_SECRET = _env("FIREBASE_SECRET", "")
FIREBASE_PATH = _env("FIREBASE_PATH", "botdata")

# --- admin panel (web) ---
ADMIN_USER = _env("ADMIN_USER", "admin")
ADMIN_PASS = _env("ADMIN_PASS", "")             # empty = admin panel disabled
PORT = int(_env("PORT", "10000"))               # Render sets PORT automatically
ADMIN_USERNAME = _env("ADMIN_USERNAME", "")     # shown in Help, e.g. @yourname
ADMIN_CHAT_ID = int(_env("ADMIN_CHAT_ID", "0") or 0)  # gets withdraw notifications

# --- bot settings ---
BOT_NAME = _env("BOT_NAME", "My Number Bot")
OTP_RATE = float(_env("OTP_RATE", "0.01"))             # earning per OTP in USD
MIN_WITHDRAW = float(_env("MIN_WITHDRAW", "0.5"))      # minimum withdraw in USD
NUMBERS_PER_TAP = int(_env("NUMBERS_PER_TAP", "3"))    # numbers allocated each time

CHANNEL_ID = _env("CHANNEL_ID", "")        # OTP channel id (-100...) or @name; "" disables posts
CHANNEL_URL = _env("CHANNEL_URL", "")      # "Channel" button under channel posts
BOT_URL = _env("BOT_URL", "")              # "Bot Link" button under channel posts
OTP_GROUP_URL = _env("OTP_GROUP_URL", "")  # "OTP Group" button on the number screen

# Join gate: any number of channels. The bot must be an admin of each channel.
# JOIN_CHANNELS env takes JSON, e.g.
#   [{"name":"Channel 1","url":"https://t.me/ch1","chat_id":"@ch1"}]
# Empty ([]) disables the gate.
JOIN_CHANNELS = json.loads(_env("JOIN_CHANNELS", "") or "[]")

# Services shown after "Get Number" (name must match the provider's service name).
# all_countries=True -> every country; False -> only the top OTHER_COUNTRIES countries.
# Optional "emoji_id": a custom emoji id to show as the button icon.
SERVICES = {
    "whatsapp":  {"name": "WhatsApp",  "icon": "💬", "style": "primary", "emoji_id": "", "all_countries": True},
    "facebook":  {"name": "Facebook",  "icon": "📘", "style": "danger",  "emoji_id": "", "all_countries": False},
    "telegram":  {"name": "Telegram",  "icon": "✈️", "style": "danger",  "emoji_id": "", "all_countries": False},
    "instagram": {"name": "Instagram", "icon": "📸", "style": "primary", "emoji_id": "", "all_countries": False},
    "imo":       {"name": "Imo",       "icon": "💙", "style": "primary", "emoji_id": "", "all_countries": False},
}
MAX_RANGES = 3        # ranges (prefixes) kept per country, best first
OTHER_COUNTRIES = 6   # countries shown for services other than WhatsApp

# Channel number masking: 4 digits + 3 random letters + last 3 digits (e.g. +2519CDY862)
SHOW_HEAD = 4
MASK_LEN = 3
SHOW_TAIL = 3
# ======================================================================

BASE_URL = BASE_URL.rstrip("/")
HEADERS = {"mauthapi": API_KEY}

FEED_EVERY = 5        # seconds between OTP checks
CHANNEL_GAP = 3       # seconds between channel posts (Telegram rate limit)
VERIFY_TTL = 600      # seconds a verified user is trusted before re-checking
OWNER_TTL = 3 * 3600  # how long a number stays linked to its user
SAVE_EVERY = 30       # seconds between Firebase saves (only when something changed)
CONSOLE_ROWS = 10
CONSOLE_BUTTONS = 6
MAX_COUNTRIES = 60

# ----- state -----
VERIFIED: dict[int, float] = {}
OWNERS: dict[str, dict] = {}        # number -> {chat_id, svc, range, ts}   (saved)
HISTORY: dict[int, list] = {}       # chat_id -> recent OTPs                (now saved)
CHANNEL_Q: asyncio.Queue = asyncio.Queue(maxsize=300)

START_TIME = time.time()
DATA: dict = {"users": {}, "totals": {"otps": 0, "earned": 0.0}, "days": {}, "services": {},
              "countries": {}, "recent": [], "owners": OWNERS, "last_time": 0,
              "withdrawals": {}, "wd_seq": 0, "history": {}}
DIRTY = False

# ----------------------------------------------------------------------
# Countries (dial code -> ISO, name)
# ----------------------------------------------------------------------
_COUNTRY_DATA = """
1 US USA|7 RU Russia|76 KZ Kazakhstan|77 KZ Kazakhstan|20 EG Egypt|27 ZA South Africa|30 GR Greece
31 NL Netherlands|32 BE Belgium|33 FR France|34 ES Spain|36 HU Hungary|39 IT Italy|40 RO Romania
41 CH Switzerland|43 AT Austria|44 GB UK|45 DK Denmark|46 SE Sweden|47 NO Norway|48 PL Poland
49 DE Germany|51 PE Peru|52 MX Mexico|53 CU Cuba|54 AR Argentina|55 BR Brazil|56 CL Chile
57 CO Colombia|58 VE Venezuela|60 MY Malaysia|61 AU Australia|62 ID Indonesia|63 PH Philippines
64 NZ New Zealand|65 SG Singapore|66 TH Thailand|81 JP Japan|82 KR South Korea|84 VN Vietnam
86 CN China|90 TR Turkey|91 IN India|92 PK Pakistan|93 AF Afghanistan|94 LK Sri Lanka
95 MM Myanmar|98 IR Iran|211 SS South Sudan|212 MA Morocco|213 DZ Algeria|216 TN Tunisia
218 LY Libya|220 GM Gambia|221 SN Senegal|222 MR Mauritania|223 ML Mali|224 GN Guinea
225 CI Ivory Coast|226 BF Burkina Faso|227 NE Niger|228 TG Togo|229 BJ Benin|230 MU Mauritius
231 LR Liberia|232 SL Sierra Leone|233 GH Ghana|234 NG Nigeria|235 TD Chad
236 CF Central African Republic|237 CM Cameroon|238 CV Cape Verde|239 ST Sao Tome
240 GQ Equatorial Guinea|241 GA Gabon|242 CG Congo|243 CD DR Congo|244 AO Angola
245 GW Guinea Bissau|248 SC Seychelles|249 SD Sudan|250 RW Rwanda|251 ET Ethiopia|252 SO Somalia
253 DJ Djibouti|254 KE Kenya|255 TZ Tanzania|256 UG Uganda|257 BI Burundi|258 MZ Mozambique
260 ZM Zambia|261 MG Madagascar|262 RE Reunion|263 ZW Zimbabwe|264 NA Namibia|265 MW Malawi
266 LS Lesotho|267 BW Botswana|268 SZ Eswatini|269 KM Comoros|351 PT Portugal|352 LU Luxembourg
353 IE Ireland|354 IS Iceland|355 AL Albania|356 MT Malta|357 CY Cyprus|358 FI Finland
359 BG Bulgaria|370 LT Lithuania|371 LV Latvia|372 EE Estonia|373 MD Moldova|374 AM Armenia
375 BY Belarus|376 AD Andorra|380 UA Ukraine|381 RS Serbia|382 ME Montenegro|383 XK Kosovo
385 HR Croatia|386 SI Slovenia|387 BA Bosnia|389 MK North Macedonia|420 CZ Czechia
421 SK Slovakia|501 BZ Belize|502 GT Guatemala|503 SV El Salvador|504 HN Honduras
505 NI Nicaragua|506 CR Costa Rica|507 PA Panama|509 HT Haiti|591 BO Bolivia|592 GY Guyana
593 EC Ecuador|595 PY Paraguay|597 SR Suriname|598 UY Uruguay|670 TL Timor-Leste|673 BN Brunei
675 PG Papua New Guinea|676 TO Tonga|679 FJ Fiji|852 HK Hong Kong|853 MO Macau|855 KH Cambodia
856 LA Laos|880 BD Bangladesh|886 TW Taiwan|960 MV Maldives|961 LB Lebanon|962 JO Jordan
963 SY Syria|964 IQ Iraq|965 KW Kuwait|966 SA Saudi Arabia|967 YE Yemen|968 OM Oman
970 PS Palestine|971 AE UAE|972 IL Israel|973 BH Bahrain|974 QA Qatar|975 BT Bhutan
976 MN Mongolia|977 NP Nepal|992 TJ Tajikistan|993 TM Turkmenistan|994 AZ Azerbaijan
995 GE Georgia|996 KG Kyrgyzstan|998 UZ Uzbekistan
"""

DIAL: dict[str, tuple[str, str]] = {}
for _chunk in _COUNTRY_DATA.replace("\n", "|").split("|"):
    _chunk = _chunk.strip()
    if _chunk:
        _dial, _iso, _name = _chunk.split(" ", 2)
        DIAL[_dial] = (_iso, _name)


def lookup_country(digits: str):
    """Longest dial-code match. Returns (iso, name, dial) or None."""
    digits = re.sub(r"\D", "", str(digits))
    for n in (4, 3, 2, 1):
        hit = DIAL.get(digits[:n])
        if hit:
            return hit[0], hit[1], digits[:n]
    return None


def flag_of(iso: str) -> str:
    if len(iso) != 2 or not iso.isalpha():
        return "🌐"
    return "".join(chr(0x1F1E6 + ord(c) - 65) for c in iso.upper())


# ----------------------------------------------------------------------
# Small helpers
# ----------------------------------------------------------------------
def ibtn(text, cb=None, url=None, copy=None, style=None, icon_id=None):
    """Inline button with optional color style (primary / success / danger)."""
    api = {}
    if style:
        api["style"] = style
    if icon_id:
        api["icon_custom_emoji_id"] = icon_id
    return Btn(text, url=url, callback_data=cb,
               copy_text=CopyTextButton(copy) if copy else None,
               api_kwargs=api or None)


def kbtn(text, style=None):
    return KBtn(text, api_kwargs={"style": style} if style else None)


async def call(method: str, path: str, json: dict | None = None) -> dict:
    try:
        async with httpx.AsyncClient(timeout=20) as client:
            r = await client.request(method, f"{BASE_URL}/{path}", headers=HEADERS, json=json)
            return r.json()
    except Exception as e:  # network error or non-JSON reply
        return {"meta": {"code": 0, "status": "error"}, "data": None,
                "message": type(e).__name__}


def code_of(res: dict) -> int:
    return (res.get("meta") or {}).get("code", 0)


async def fetch_otps():
    """Your account's recent successful OTPs, or None if the request failed."""
    res = await call("GET", "success-otp")
    if code_of(res) != 200:
        return None
    return (res.get("data") or {}).get("otps", [])


def hide_numbers(text: str) -> str:
    return re.sub(r"\+?\d{9,}", "[hidden]", text)


def mask_number(number: str) -> str:
    """447404333228 -> 4474ABC228 (head digits + random letters + tail digits)."""
    n = re.sub(r"\D", "", str(number))
    head, tail = SHOW_HEAD, SHOW_TAIL
    if len(n) < head + tail + 2:
        head = tail = max(1, len(n) // 4)
    letters = "".join(random.choices(string.ascii_uppercase, k=MASK_LEN))
    return n[:head] + letters + n[len(n) - tail:]


def extract_code(message: str):
    m = re.search(r"\b\d{3}[-\s]\d{3}\b|\b\d{4,8}\b", message)
    return m.group(0) if m else None


def detect_lang(text: str) -> str:
    for ch in text:
        o = ord(ch)
        if 0x0600 <= o <= 0x06FF:
            return "Arabic"
        if 0x0400 <= o <= 0x04FF:
            return "Russian"
        if 0x0900 <= o <= 0x097F:
            return "Hindi"
        if 0x0980 <= o <= 0x09FF:
            return "Bangla"
        if 0x0E00 <= o <= 0x0E7F:
            return "Thai"
        if 0x3040 <= o <= 0x30FF:
            return "Japanese"
        if 0x4E00 <= o <= 0x9FFF:
            return "Chinese"
        if 0xAC00 <= o <= 0xD7AF:
            return "Korean"
        if 0x0590 <= o <= 0x05FF:
            return "Hebrew"
    return "English"


def detect_service(sid=None, message: str = ""):
    """Return a SERVICES key from a provider sid or from the SMS text, else None."""
    for key, s in SERVICES.items():
        if sid and str(sid).lower() == s["name"].lower():
            return key
    low = message.lower()
    for key, s in SERVICES.items():
        if s["name"].lower() in low:
            return key
    return None


def ago(ms: int) -> str:
    s = max(0, int(time.time() - ms / 1000))
    if s < 60:
        return f"{s}s ago"
    if s < 3600:
        return f"{s // 60}m ago"
    return f"{s // 3600}h ago"


class MsgQ:
    """Lets the inline screens run from a bottom-menu message (sends a new message)."""

    def __init__(self, message):
        self.message = message
        self.from_user = message.from_user

    async def edit_message_text(self, text, reply_markup=None, parse_mode=None):
        await self.message.reply_text(text, reply_markup=reply_markup, parse_mode=parse_mode)

    async def answer(self, *args, **kwargs):
        pass


async def safe_edit(q, text, markup=None, parse_mode=None):
    try:
        await q.edit_message_text(text, reply_markup=markup, parse_mode=parse_mode)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


def money(x) -> str:
    return f"${float(x):,.2f}"


# ----------------------------------------------------------------------
# Languages (English / Bangla)
# ----------------------------------------------------------------------
STR = {
    "en": {
        "btn_number": "⚡ Get Number", "btn_withdraw": "💳 Withdraw", "btn_history": "👤 My History",
        "btn_lang": "🌐 Language", "btn_help": "🆘 Help",
        "welcome": "Welcome to {bot}! Use the menu below.",
        "verified": "✅ Verified! Welcome to {bot}.\nUse the menu below.",
        "join_alert": "Please join all channels first ({j}/{t}).",
        "gate": ("💀 Welcome to {bot}!\n━━━━━━━━━━━━━━━━━━━━\n\n"
                 "🔔 One Step Required!\nPlease join our channel\nto unlock full access!\n\n"
                 "What to do:\n📢 Tap Join Channel below\n✅ Join the channels shown\n"
                 "🔓 Come back & tap I've Joined\n\n📊 Progress: {j}/{t} joined\n\n"
                 "━━━━━━━━━━━━━━━━━━━━\n💀 Unlock access in seconds!"),
        "btn_verify": "✅ I've Joined — Verify",
        "select_service": "⚡ Select Service:", "btn_console": "📡 Live Console",
        "btn_refresh": "🔄 Refresh", "btn_back": "❌ Back", "btn_back2": "⬅️ Back",
        "no_numbers": "{icon} {name} — no numbers available right now.",
        "select_country": "{icon} {name} — Select Country:",
        "num_screen": ("{flag}{iso} {icon} {name}\n💰 OTP RATE : ${rate}\n"
                       "⏳ WAITING OTP......\n🔖 PREFIX : {prefix}"),
        "btn_country": "🌍 Country", "btn_change": "🔁 Change", "btn_plus": "➕ Plus",
        "btn_prefix": "🔖 Prefix", "btn_group": "👁 OTP Group",
        "out_of_stock": "Out of stock for this prefix.",
        "one_prefix": "Only one prefix available for this country.",
        "console_title": "📡 Live console (last 15 min)",
        "console_empty": "Console is empty (no hits in the last 15 minutes).",
        "unsupported": "This service/range is not supported here.",
        "history_head": ("👤 My History\n━━━━━━━━━━━━━━━━━━━━\n🆔 User ID: {id}\n👤 Name: {name}\n"
                     "📨 OTPs received: {n}\n💰 Balance: ${bal}\n👛 Wallet: {wallet}\n"
                     "━━━━━━━━━━━━━━━━━━━━\n\n"),
        "history_none": "No recent OTPs.",
        "lang_title": "🌐 Select your language / ভাষা বাছুন:",
        "lang_set": "✅ Language set to English.",
        "wd_head": ("💳 Withdraw\n\n💰 Balance: ${bal}\n🏦 Network: BSC (BEP20)\n"
                    "📉 Minimum: ${min}"),
        "wd_low": "\n\n❌ You need at least ${min} to withdraw.",
        "wd_btn_start": "💳 Withdraw Now",
        "wd_ask": "👛 Send your BSC (BEP20) wallet address (starts with 0x):",
        "wd_bad": "❌ Invalid address. It must start with 0x and be 42 characters long. Send it again:",
        "wd_confirm": ("Please confirm your withdrawal:\n\n💵 Amount: ${amt}\n"
                       "🏦 Network: BEP20\n👛 Wallet: {addr}"),
        "wd_btn_confirm": "✅ Confirm", "wd_btn_cancel": "✖ Cancel",
        "wd_done": "✅ Request #{no} submitted!\n💵 Amount: ${amt}\n⏳ Status: Pending. We will pay you soon.",
        "wd_cancelled": "Cancelled.",
        "wd_low_now": "❌ Your balance is below the minimum (${min}).",
        "wd_paid": "✅ Withdrawal #{no} paid!\n💵 ${amt} was sent to your wallet.",
        "wd_rejected": "❌ Withdrawal #{no} was rejected.\n💰 ${amt} was returned to your balance.",
        "help": ("🆘 Help & Support\n━━━━━━━━━━━━━━━━━━━━\n\n"
                 "Facing any problem? Our admin is ready to help you.\n\n"
                 "👤 Admin: {admin}\n\n"
                 "💳 Add your wallet: /addwallet\n\n"
                 "📩 Tap the button below and send your message.\n"
                 "⏱ We reply as soon as possible.\n\n━━━━━━━━━━━━━━━━━━━━"),
        "help_none": "🆘 Help\n\nAdmin contact is not set yet.",
        "btn_contact": "💬 Contact Admin", "error": "Error: {msg}",
        "wallet_none": "Not added",
        "wallet_ask": "👛 Send your BSC (BEP20) wallet address (starts with 0x):",
        "wallet_bad": "❌ Invalid address. It must start with 0x and be 42 characters long. Send it again:",
        "wallet_confirm": ("Please check your wallet address:\\n\\n👛 {addr}\\n"
                           "🏦 Network: BSC (BEP20)\\n\\nIs it correct?"),
        "wallet_added": "✅ Wallet added!\\n👛 {addr}",
        "wallet_cancelled": "Cancelled. Type /addwallet to add a wallet.",
        "wd_wallet_line": "\\n👛 Wallet: {addr}",
        "wd_no_wallet": "\\n👛 Wallet: not added\\n\\n❌ Add your BSC (BEP20) wallet first: /addwallet",
    },
    "bn": {
        "btn_number": "⚡ নম্বর নিন", "btn_withdraw": "💳 উইথড্র", "btn_history": "👤 আমার হিস্ট্রি",
        "btn_lang": "🌐 ভাষা", "btn_help": "🆘 সাহায্য",
        "welcome": "{bot}-এ স্বাগতম! নিচের মেনু ব্যবহার করুন।",
        "verified": "✅ ভেরিফাই সম্পন্ন! {bot}-এ স্বাগতম।\nনিচের মেনু ব্যবহার করুন।",
        "join_alert": "আগে সব চ্যানেলে জয়েন করুন ({j}/{t})।",
        "gate": ("💀 {bot}-এ স্বাগতম!\n━━━━━━━━━━━━━━━━━━━━\n\n"
                 "🔔 একটি ধাপ বাকি!\nপূর্ণ ব্যবহারের জন্য আমাদের\nচ্যানেলে জয়েন করুন!\n\n"
                 "কী করবেন:\n📢 নিচের চ্যানেল বাটনে ট্যাপ করুন\n✅ দেখানো সব চ্যানেলে জয়েন করুন\n"
                 "🔓 ফিরে এসে \"জয়েন করেছি\" চাপুন\n\n📊 অগ্রগতি: {j}/{t} জয়েন\n\n"
                 "━━━━━━━━━━━━━━━━━━━━\n💀 কয়েক সেকেন্ডেই আনলক করুন!"),
        "btn_verify": "✅ জয়েন করেছি — যাচাই করুন",
        "select_service": "⚡ সার্ভিস বাছুন:", "btn_console": "📡 লাইভ কনসোল",
        "btn_refresh": "🔄 রিফ্রেশ", "btn_back": "❌ ফিরে যান", "btn_back2": "⬅️ ফিরে যান",
        "no_numbers": "{icon} {name} — এখন কোনো নম্বর পাওয়া যাচ্ছে না।",
        "select_country": "{icon} {name} — দেশ বাছুন:",
        "num_screen": ("{flag}{iso} {icon} {name}\n💰 OTP রেট : ${rate}\n"
                       "⏳ OTP-র অপেক্ষায়......\n🔖 প্রিফিক্স : {prefix}"),
        "btn_country": "🌍 দেশ", "btn_change": "🔁 বদলান", "btn_plus": "➕ প্লাস",
        "btn_prefix": "🔖 প্রিফিক্স", "btn_group": "👁 OTP গ্রুপ",
        "out_of_stock": "এই প্রিফিক্সে নম্বর শেষ।",
        "one_prefix": "এই দেশে মাত্র একটা প্রিফিক্স আছে।",
        "console_title": "📡 লাইভ কনসোল (শেষ ১৫ মিনিট)",
        "console_empty": "কনসোল খালি (গত ১৫ মিনিটে কোনো হিট নেই)।",
        "unsupported": "এই সার্ভিস বা রেঞ্জ এখানে সাপোর্ট করে না।",
        "history_head": ("👤 আমার হিস্ট্রি\n━━━━━━━━━━━━━━━━━━━━\n🆔 ইউজার আইডি: {id}\n👤 নাম: {name}\n"
                     "📨 পাওয়া OTP: {n}\n💰 ব্যালেন্স: ${bal}\n👛 ওয়ালেট: {wallet}\n"
                     "━━━━━━━━━━━━━━━━━━━━\n\n"),
        "history_none": "সাম্প্রতিক কোনো OTP নেই।",
        "lang_title": "🌐 আপনার ভাষা বাছুন / Select your language:",
        "lang_set": "✅ ভাষা বাংলা করা হয়েছে।",
        "wd_head": ("💳 উইথড্র\n\n💰 ব্যালেন্স: ${bal}\n🏦 নেটওয়ার্ক: BSC (BEP20)\n"
                    "📉 সর্বনিম্ন: ${min}"),
        "wd_low": "\n\n❌ উইথড্র করতে অন্তত ${min} লাগবে।",
        "wd_btn_start": "💳 এখনই উইথড্র করুন",
        "wd_ask": "👛 আপনার BSC (BEP20) ওয়ালেট অ্যাড্রেস পাঠান (0x দিয়ে শুরু):",
        "wd_bad": "❌ অ্যাড্রেস ঠিক নয়। এটা 0x দিয়ে শুরু আর ৪২ অক্ষরের হতে হবে। আবার পাঠান:",
        "wd_confirm": ("উইথড্র কনফার্ম করুন:\n\n💵 পরিমাণ: ${amt}\n"
                       "🏦 নেটওয়ার্ক: BEP20\n👛 ওয়ালেট: {addr}"),
        "wd_btn_confirm": "✅ কনফার্ম", "wd_btn_cancel": "✖ বাতিল",
        "wd_done": "✅ রিকুয়েস্ট #{no} জমা হয়েছে!\n💵 পরিমাণ: ${amt}\n⏳ অবস্থা: পেন্ডিং। শীঘ্রই পেমেন্ট করা হবে।",
        "wd_cancelled": "বাতিল করা হয়েছে।",
        "wd_low_now": "❌ আপনার ব্যালেন্স সর্বনিম্ন (${min}) এর কম।",
        "wd_paid": "✅ উইথড্র #{no} পেমেন্ট হয়েছে!\n💵 ${amt} আপনার ওয়ালেটে পাঠানো হয়েছে।",
        "wd_rejected": "❌ উইথড্র #{no} বাতিল হয়েছে।\n💰 ${amt} আপনার ব্যালেন্সে ফেরত গেছে।",
        "help": ("🆘 সাহায্য ও সাপোর্ট\n━━━━━━━━━━━━━━━━━━━━\n\n"
                 "কোনো সমস্যায় পড়েছেন? আমাদের অ্যাডমিন আপনাকে সাহায্য করতে প্রস্তুত।\n\n"
                 "👤 অ্যাডমিন: {admin}\n\n"
                 "💳 ওয়ালেট যোগ করুন: /addwallet\n\n"
                 "📩 নিচের বাটনে চেপে আপনার মেসেজ পাঠান।\n"
                 "⏱ আমরা যত দ্রুত সম্ভব উত্তর দেব।\n\n━━━━━━━━━━━━━━━━━━━━"),
        "help_none": "🆘 সাহায্য\n\nঅ্যাডমিনের যোগাযোগ এখনো সেট করা হয়নি।",
        "btn_contact": "💬 অ্যাডমিনকে মেসেজ করুন", "error": "ত্রুটি: {msg}",
        "wallet_none": "যোগ করা হয়নি",
        "wallet_ask": "👛 আপনার BSC (BEP20) ওয়ালেট অ্যাড্রেস পাঠান (0x দিয়ে শুরু):",
        "wallet_bad": "❌ অ্যাড্রেস ঠিক নয়। এটা 0x দিয়ে শুরু আর ৪২ অক্ষরের হতে হবে। আবার পাঠান:",
        "wallet_confirm": ("আপনার ওয়ালেট অ্যাড্রেসটা দেখে নিন:\\n\\n👛 {addr}\\n"
                           "🏦 নেটওয়ার্ক: BSC (BEP20)\\n\\nঠিক আছে?"),
        "wallet_added": "✅ ওয়ালেট যোগ হয়েছে!\\n👛 {addr}",
        "wallet_cancelled": "বাতিল করা হয়েছে। ওয়ালেট যোগ করতে /addwallet লিখুন।",
        "wd_wallet_line": "\\n👛 ওয়ালেট: {addr}",
        "wd_no_wallet": "\\n👛 ওয়ালেট: যোগ করা হয়নি\\n\\n❌ আগে আপনার BSC (BEP20) ওয়ালেট যোগ করুন: /addwallet",
    },
}


def lang_of(uid) -> str:
    return (DATA["users"].get(str(uid)) or {}).get("lang", "en")


def T(uid, key: str, **kw) -> str:
    table = STR.get(lang_of(uid), STR["en"])
    s = table.get(key) or STR["en"][key]
    return s.format(**kw) if kw else s


MENU_KEYS = ["btn_number", "btn_withdraw", "btn_history", "btn_lang", "btn_help"]
MENU_TEXTS = [STR[lg][k] for lg in STR for k in MENU_KEYS]


def menu_key_of(text: str):
    for lg in STR:
        for k in MENU_KEYS:
            if STR[lg][k] == text:
                return k
    return None


def menu_markup(uid) -> ReplyKeyboardMarkup:
    return ReplyKeyboardMarkup(
        [
            [kbtn(T(uid, "btn_number"), "danger")],
            [kbtn(T(uid, "btn_withdraw"), "primary"), kbtn(T(uid, "btn_history"), "primary")],
            [kbtn(T(uid, "btn_lang"), "success"), kbtn(T(uid, "btn_help"), "success")],
        ],
        resize_keyboard=True,
        is_persistent=True,
    )


# ----------------------------------------------------------------------
# Channel join gate
# ----------------------------------------------------------------------
def gate_markup(uid) -> Markup:
    rows = [[ibtn(f"📢 {c['name']}", url=c["url"], style="primary")] for c in JOIN_CHANNELS]
    rows.append([ibtn(T(uid, "btn_verify"), cb="verify", style="primary")])
    return Markup(rows)


async def _is_member(bot, chat_id, uid) -> bool:
    try:
        m = await bot.get_chat_member(chat_id, uid)
    except Exception as e:  # bot not admin / wrong chat id
        print(f"membership check failed for {chat_id}: {type(e).__name__}")
        return False
    return m.status in ("member", "administrator", "creator") or (
        m.status == "restricted" and getattr(m, "is_member", False))


async def count_joined(bot, uid: int) -> int:
    results = await asyncio.gather(*[_is_member(bot, c["chat_id"], uid) for c in JOIN_CHANNELS])
    return sum(results)


async def ensure_access(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> bool:
    """True if the user passed the join gate; otherwise shows the gate and returns False."""
    user = update.effective_user
    touch_user(user)
    if not JOIN_CHANNELS:
        mark_verified(user)
        return True
    uid = user.id
    ts = VERIFIED.get(uid)
    if ts and time.time() - ts < VERIFY_TTL:
        return True
    joined = await count_joined(ctx.bot, uid)
    if joined == len(JOIN_CHANNELS):
        VERIFIED[uid] = time.time()
        mark_verified(user)
        return True
    VERIFIED.pop(uid, None)
    await ctx.bot.send_message(update.effective_chat.id,
                               T(uid, "gate", bot=BOT_NAME, j=joined, t=len(JOIN_CHANNELS)),
                               reply_markup=gate_markup(uid))
    return False


async def on_verify(q, ctx):
    uid = q.from_user.id
    total = len(JOIN_CHANNELS)
    joined = await count_joined(ctx.bot, uid)
    if joined == total:
        VERIFIED[uid] = time.time()
        touch_user(q.from_user)
        mark_verified(q.from_user)
        await q.answer("✅")
        try:
            await q.message.delete()
        except Exception:
            pass
        await ctx.bot.send_message(q.message.chat_id, T(uid, "verified", bot=BOT_NAME),
                                   reply_markup=menu_markup(uid))
    else:
        await q.answer(T(uid, "join_alert", j=joined, t=total), show_alert=True)
        await safe_edit(q, T(uid, "gate", bot=BOT_NAME, j=joined, t=total), gate_markup(uid))


async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx):
        return
    uid = update.effective_user.id
    await update.message.reply_text(T(uid, "welcome", bot=BOT_NAME), reply_markup=menu_markup(uid))


# ----------------------------------------------------------------------
# Language / Help / Withdraw
# ----------------------------------------------------------------------
async def show_language(q, ctx):
    uid = q.from_user.id
    await q.edit_message_text(T(uid, "lang_title"), reply_markup=Markup([[
        ibtn("🇧🇩 বাংলা", cb="lang:bn", style="success"),
        ibtn("🇬🇧 English", cb="lang:en", style="primary")]]))


async def set_language(q, ctx, lang: str):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid))
    if u is not None and lang in STR:
        u["lang"] = lang
        mark_dirty()
    try:
        await q.message.delete()
    except Exception:
        pass
    await ctx.bot.send_message(q.message.chat_id, T(uid, "lang_set"), reply_markup=menu_markup(uid))


async def show_help(q, ctx):
    uid = q.from_user.id
    if not ADMIN_USERNAME:
        await q.edit_message_text(T(uid, "help_none"))
        return
    admin = "@" + ADMIN_USERNAME.lstrip("@")
    await q.edit_message_text(
        T(uid, "help", admin=admin),
        reply_markup=Markup([[ibtn(T(uid, "btn_contact"),
                                   url=f"https://t.me/{admin[1:]}", style="success")]]))


def balance_of(u: dict) -> float:
    return float(u.get("balance", u.get("earned", 0.0)))


async def show_withdraw(q, ctx):
    uid = q.from_user.id
    ctx.user_data.pop("await", None)
    u = DATA["users"].get(str(uid), {})
    bal = balance_of(u)
    wallet = u.get("wallet", "")
    text = T(uid, "wd_head", bal=f"{bal:.2f}", min=f"{MIN_WITHDRAW:g}")
    if not wallet:
        await q.edit_message_text(text + T(uid, "wd_no_wallet"))
        return
    text += T(uid, "wd_wallet_line", addr=wallet)
    if bal + 1e-9 < MIN_WITHDRAW:
        await q.edit_message_text(text + T(uid, "wd_low", min=f"{MIN_WITHDRAW:g}"))
        return
    await q.edit_message_text(text, reply_markup=Markup([[
        ibtn(T(uid, "wd_btn_confirm"), cb="wd_ok", style="success"),
        ibtn(T(uid, "wd_btn_cancel"), cb="wd_no", style="danger")]]))


async def addwallet_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addwallet: ask for a BSC (BEP20) address."""
    if not await ensure_access(update, ctx):
        return
    ctx.user_data["await"] = "wallet"
    await update.message.reply_text(T(update.effective_user.id, "wallet_ask"))


async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Plain text: only used to receive the wallet address after /addwallet."""
    if not await ensure_access(update, ctx):
        return
    if ctx.user_data.get("await") != "wallet":
        return
    uid = update.effective_user.id
    addr = (update.message.text or "").strip()
    if not re.fullmatch(r"0x[a-fA-F0-9]{40}", addr):
        await update.message.reply_text(T(uid, "wallet_bad"))
        return
    ctx.user_data.pop("await", None)
    ctx.user_data["wallet_new"] = addr
    await update.message.reply_text(
        T(uid, "wallet_confirm", addr=addr),
        reply_markup=Markup([[ibtn(T(uid, "wd_btn_confirm"), cb="wal_ok", style="success"),
                              ibtn(T(uid, "wd_btn_cancel"), cb="wal_no", style="danger")]]))


async def wallet_confirm(q, ctx):
    uid = q.from_user.id
    addr = ctx.user_data.pop("wallet_new", None)
    u = DATA["users"].get(str(uid))
    if not addr or u is None:
        await q.edit_message_text(T(uid, "wallet_cancelled"))
        return
    u["wallet"] = addr
    mark_dirty()
    await save_data()  # wallet is money-related: save right away
    await q.edit_message_text(T(uid, "wallet_added", addr=addr))


async def wallet_cancel(q, ctx):
    ctx.user_data.pop("wallet_new", None)
    ctx.user_data.pop("await", None)
    await q.edit_message_text(T(q.from_user.id, "wallet_cancelled"))


async def wd_confirm(q, ctx):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid))
    addr = (u or {}).get("wallet", "")
    if not addr:
        await q.edit_message_text(T(uid, "wd_no_wallet").strip())
        return
    bal = balance_of(u)
    if bal + 1e-9 < MIN_WITHDRAW:
        await q.edit_message_text(T(uid, "wd_low_now", min=f"{MIN_WITHDRAW:g}"))
        return
    amt = round(bal, 4)
    DATA["wd_seq"] = DATA.get("wd_seq", 0) + 1
    no = DATA["wd_seq"]
    u["balance"] = round(bal - amt, 4)
    DATA["withdrawals"][f"w{no}"] = {
        "no": no, "uid": uid, "name": u.get("name", ""), "username": u.get("username", ""),
        "amount": amt, "address": addr, "network": "BEP20", "status": "pending",
        "created": time.time()}
    mark_dirty()
    await save_data()  # money state: save right away
    await q.edit_message_text(T(uid, "wd_done", no=no, amt=f"{amt:.2f}"))
    if ADMIN_CHAT_ID:
        try:
            who = u.get("name", "") + (f" (@{u['username']})" if u.get("username") else "")
            await ctx.bot.send_message(
                ADMIN_CHAT_ID,
                f"💳 New withdrawal #{no}\n👤 {who} · id {uid}\n💵 ${amt:.2f}\n"
                f"🏦 BSC (BEP20)\n👛 {addr}\n\nOpen the admin panel to mark it Paid or Reject.")
        except Exception as e:
            print("admin notify failed:", type(e).__name__)


async def wd_cancel(q, ctx):
    await q.edit_message_text(T(q.from_user.id, "wd_cancelled"))


# ----------------------------------------------------------------------
# Get Number: service -> country -> numbers
# ----------------------------------------------------------------------
async def show_services(q, ctx):
    uid = q.from_user.id
    keys = list(SERVICES)
    rows = []
    for i in range(0, len(keys), 2):
        rows.append([ibtn(f"{SERVICES[k]['icon']} {SERVICES[k]['name']}", cb=f"svc:{k}",
                          style=SERVICES[k]["style"], icon_id=SERVICES[k]["emoji_id"] or None)
                     for k in keys[i:i + 2]])
    rows.append([ibtn(T(uid, "btn_console"), cb="console", style="success")])
    await q.edit_message_text(T(uid, "select_service"), reply_markup=Markup(rows))


async def service_activity(service_name: str):
    """Live console hits for one service: (hits per range, hits per country)."""
    range_hits: dict[str, int] = {}
    country_hits: dict[str, int] = {}
    res = await call("GET", "console")
    if code_of(res) == 200:
        for h in (res.get("data") or {}).get("hits", []):
            if str(h.get("sid", "")).lower() != service_name.lower():
                continue
            d = re.sub(r"\D", "", str(h.get("range", "")))
            range_hits[d] = range_hits.get(d, 0) + 1
            c = lookup_country(d)
            if c:
                country_hits[c[0]] = country_hits.get(c[0], 0) + 1
    return range_hits, country_hits


def group_countries(ranges: list, range_hits: dict | None = None) -> dict:
    """Group ranges by country; keep the best MAX_RANGES ranges per country."""
    range_hits = range_hits or {}
    countries: dict[str, dict] = {}
    for r in ranges:
        digits = re.sub(r"\D", "", str(r))
        c = lookup_country(digits)
        if not c:
            continue
        iso, name, dial = c
        entry = countries.setdefault(iso, {"name": name, "dial": dial, "ranges": []})
        if str(r).upper() not in entry["ranges"]:
            entry["ranges"].append(str(r).upper())
    for entry in countries.values():
        entry["total_ranges"] = len(entry["ranges"])
        entry["ranges"].sort(key=lambda r: -range_hits.get(re.sub(r"\D", "", r), 0))
        del entry["ranges"][MAX_RANGES:]
    return countries


async def show_countries(q, ctx, svc_key: str):
    uid = q.from_user.id
    svc = SERVICES.get(svc_key)
    if not svc:
        await show_services(q, ctx)
        return
    nav = [ibtn(T(uid, "btn_refresh"), cb=f"svc:{svc_key}", style="primary"),
           ibtn(T(uid, "btn_back"), cb="back_svc", style="primary")]
    res = await call("GET", "liveaccess")
    if code_of(res) != 200:
        await safe_edit(q, T(uid, "error", msg=res.get("message")), Markup([nav]))
        return
    services = (res.get("data") or {}).get("services", [])
    entry = next((s for s in services if str(s.get("sid", "")).lower() == svc["name"].lower()), None)

    range_hits, country_hits = await service_activity(svc["name"])
    countries = group_countries(entry.get("ranges", []) if entry else [], range_hits)
    if not countries:
        ctx.user_data["svc_key"] = svc_key
        ctx.user_data["countries"] = {}
        await safe_edit(q, T(uid, "no_numbers", icon=svc["icon"], name=svc["name"]), Markup([nav]))
        return

    # best country first: most live hits, then most ranges
    ranked = sorted(countries, key=lambda k: (country_hits.get(k, 0), countries[k]["total_ranges"]),
                    reverse=True)
    if not svc.get("all_countries"):
        ranked = ranked[:OTHER_COUNTRIES]
    countries = {k: countries[k] for k in ranked}
    ctx.user_data["svc_key"] = svc_key
    ctx.user_data["countries"] = countries

    hot = ranked[0]
    rest = sorted((k for k in ranked if k != hot), key=lambda k: countries[k]["name"])[:MAX_COUNTRIES]
    buttons = [ibtn(f"{flag_of(i)} {countries[i]['name']} ({i})", cb=f"cty:{i}", style="success")
               for i in rest]
    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]
    # the highest-range country goes below the list with the ⚡ icon
    rows.append([ibtn(f"{flag_of(hot)} {countries[hot]['name']} ({hot}) ⚡", cb=f"cty:{hot}",
                      style="success")])
    rows.append(nav)
    await safe_edit(q, T(uid, "select_country", icon=svc["icon"], name=svc["name"]), Markup(rows))


def render_numbers(ctx, uid):
    st = ctx.user_data["num"]
    svc = SERVICES.get(st["svc"]) or {"name": st["svc"], "icon": "📩"}
    country = ctx.user_data["countries"][st["iso"]]
    text = T(uid, "num_screen", flag=flag_of(st["iso"]), iso=st["iso"], icon=svc["icon"],
             name=svc["name"], rate=f"{OTP_RATE:.2f}", prefix=st["range"])
    rows = []
    for n in st["numbers"]:
        label = f"+{n}" if st["plus"] else n[len(country["dial"]):]
        rows.append([ibtn(label, copy=label, style="success")])
    rows.append([ibtn(T(uid, "btn_country"), cb="back_cty", style="primary"),
                 ibtn(T(uid, "btn_change"), cb="chg", style="primary")])
    rows.append([ibtn(T(uid, "btn_plus"), cb="plus", style="primary"),
                 ibtn(T(uid, "btn_prefix"), cb="pfx", style="primary")])
    if OTP_GROUP_URL:
        rows.append([ibtn(T(uid, "btn_group"), url=OTP_GROUP_URL, style="success")])
    return text, Markup(rows)


async def show_numbers(q, ctx, iso: str, ri: int | None = None):
    uid = q.from_user.id
    countries = ctx.user_data.get("countries") or {}
    svc_key = ctx.user_data.get("svc_key")
    country = countries.get(iso)
    if not country or not svc_key:
        await show_services(q, ctx)
        return
    ranges = country["ranges"]
    ri = random.randrange(len(ranges)) if ri is None else ri % len(ranges)
    rng = ranges[ri]
    rid = re.sub(r"[^0-9]", "", rng)  # range digits without XXX

    results = await asyncio.gather(*[call("POST", "getnum", {"rid": rid})
                                     for _ in range(NUMBERS_PER_TAP)])
    numbers, out_of_stock, err = [], False, None
    for r in results:
        if code_of(r) == 200 and r.get("data"):
            numbers.append(r["data"]["no_plus_number"])
        elif code_of(r) == 2946:
            out_of_stock = True
        else:
            err = r.get("message")
    if not numbers:
        msg = T(uid, "out_of_stock") if out_of_stock else T(uid, "error", msg=err)
        await safe_edit(q, msg, Markup([[ibtn(T(uid, "btn_change"), cb="chg", style="primary"),
                                         ibtn(T(uid, "btn_country"), cb="back_cty", style="primary")]]))
        ctx.user_data["num"] = {"svc": svc_key, "iso": iso, "ri": ri, "range": rid,
                                "numbers": [], "plus": True}
        return

    chat_id = q.message.chat_id
    now = time.time()
    for n in numbers:
        OWNERS[n] = {"chat_id": chat_id, "svc": svc_key, "range": rid, "ts": now}
    mark_dirty()
    plus = (ctx.user_data.get("num") or {}).get("plus", True)
    ctx.user_data["num"] = {"svc": svc_key, "iso": iso, "ri": ri, "range": rid,
                            "numbers": numbers, "plus": plus}
    text, markup = render_numbers(ctx, uid)
    await safe_edit(q, text, markup)


# ----------------------------------------------------------------------
# Live console + history
# ----------------------------------------------------------------------
async def show_console(q, ctx):
    uid = q.from_user.id
    res = await call("GET", "console")
    back = [ibtn(T(uid, "btn_refresh"), cb="console", style="primary"),
            ibtn(T(uid, "btn_back2"), cb="back_svc", style="primary")]
    if code_of(res) != 200:
        await safe_edit(q, T(uid, "error", msg=res.get("message")), Markup([back]))
        return
    hits = (res.get("data") or {}).get("hits", [])[:CONSOLE_ROWS]
    ctx.user_data["console"] = hits
    if not hits:
        text = T(uid, "console_empty")
    else:
        lines = [f"{h.get('sid', '?')} · {h.get('range', '?')} · {ago(h.get('time', 0))}\n"
                 f"   {hide_numbers(str(h.get('message', '')))[:120]}" for h in hits]
        text = T(uid, "console_title") + "\n\n" + "\n\n".join(lines)
    rows, seen = [], set()
    for i, h in enumerate(hits):
        key = (h.get("sid"), h.get("range"))
        if key in seen or len(rows) >= CONSOLE_BUTTONS:
            continue
        seen.add(key)
        rows.append([ibtn(f"⚡ {h.get('sid', '?')} {h.get('range', '?')}", cb=f"go:{i}",
                          style="success")])
    rows.append(back)
    await safe_edit(q, text, Markup(rows))


async def go_from_console(q, ctx, idx: int):
    hits = ctx.user_data.get("console") or []
    if idx >= len(hits):
        await show_console(q, ctx)
        return
    h = hits[idx]
    svc_key = detect_service(h.get("sid"))
    c = lookup_country(re.sub(r"\D", "", str(h.get("range", ""))))
    if not svc_key or not c:
        await q.answer(T(q.from_user.id, "unsupported"), show_alert=True)
        return
    iso, name, dial = c
    ctx.user_data["svc_key"] = svc_key
    ctx.user_data["countries"] = {iso: {"name": name, "dial": dial,
                                        "ranges": [str(h.get("range", "")).upper()],
                                        "total_ranges": 1}}
    await show_numbers(q, ctx, iso, 0)


async def show_history(q, ctx):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid), {})
    head = T(uid, "history_head", id=uid, name=u.get("name") or q.from_user.full_name,
             n=u.get("otps", 0), bal=f"{balance_of(u):.2f}",
             wallet=u.get("wallet") or T(uid, "wallet_none"))
    rows = HISTORY.get(q.message.chat_id, [])[-10:][::-1]
    if not rows:
        await q.edit_message_text(head + T(uid, "history_none"))
        return
    lines = [f"{r['flag']} {r['svc']} {r['number']}\n   🔑 {r['code']} · {ago(int(r['time'] * 1000))}"
             for r in rows]
    await q.edit_message_text(head + "\n\n".join(lines))


# ----------------------------------------------------------------------
# OTP delivery: user inbox + OTP channel
# ----------------------------------------------------------------------
async def collect_feed():
    """Returns (items, own_ok, console_ok)."""
    items, keys = [], set()

    own = await fetch_otps()
    own_ok = own is not None
    for o in own or []:
        key = f"{o.get('time')}|{o.get('message')}"
        if key in keys:
            continue
        keys.add(key)
        items.append({"key": key, "time": o.get("time", 0), "number": str(o.get("number", "")),
                      "message": str(o.get("message", "")), "range": None, "sid": None})

    console_ok = False
    if CHANNEL_ID:
        res = await call("GET", "console")
        console_ok = code_of(res) == 200
        if console_ok:
            for h in (res.get("data") or {}).get("hits", []):
                key = f"{h.get('time')}|{h.get('message')}"
                if key in keys:
                    continue
                keys.add(key)
                items.append({"key": key, "time": h.get("time", 0), "number": None,
                              "message": str(h.get("message", "")),
                              "range": h.get("range"), "sid": h.get("sid")})

    items.sort(key=lambda i: i["time"])
    return items, own_ok, console_ok


def describe(it: dict, owner):
    """Country / service info for one OTP item."""
    number = it.get("number")
    raw_range = str(it.get("range") or "")
    digits = number or re.sub(r"\D", "", raw_range)
    country = lookup_country(digits)
    iso = country[0] if country else "??"
    key = (owner or {}).get("svc") or detect_service(it.get("sid"), it["message"])
    if key in SERVICES:
        icon, name = SERVICES[key]["icon"], SERVICES[key]["name"]
    else:
        icon, name = "📩", str(it.get("sid") or "SMS")
    return {"number": number, "raw_range": raw_range, "digits": digits, "iso": iso,
            "flag": flag_of(iso) if country else "🌐", "icon": icon, "name": name}


def build_channel_post(it: dict, owner):
    d = describe(it, owner)
    number = d["number"]
    shown = f"+{mask_number(number)}" if number else d["raw_range"].upper()
    prefix = (owner or {}).get("range") or re.sub(r"\D", "", d["raw_range"]) or d["digits"][:6]
    msg = it["message"]

    text = (f"{d['flag']} #{d['iso']} {d['icon']} {html.escape(d['name'])} {html.escape(shown)}"
            f" | {detect_lang(msg)}\n"
            f"<blockquote>{html.escape(hide_numbers(msg))}</blockquote>\n"
            f"<blockquote># Prefix: {html.escape(prefix)}</blockquote>")

    rows = []
    code = extract_code(msg)
    if code:
        rows.append([ibtn(f"{d['icon']} {code}", copy=code, style="success")])
    links = []
    if CHANNEL_URL:
        links.append(ibtn("📢 Channel", url=CHANNEL_URL, style="primary"))
    if BOT_URL:
        links.append(ibtn("🤖 Bot Link", url=BOT_URL, style="success"))
    if links:
        rows.append(links)
    return text, Markup(rows) if rows else None


def enqueue_channel(post):
    if CHANNEL_Q.full():
        try:
            CHANNEL_Q.get_nowait()  # drop the oldest
        except asyncio.QueueEmpty:
            pass
    CHANNEL_Q.put_nowait(post)


async def deliver_to_owner(bot, owner: dict, it: dict):
    number, msg = it["number"], it["message"]
    c = lookup_country(number)
    flag = flag_of(c[0]) if c else "🌐"
    svc = SERVICES.get(owner["svc"]) or {"name": owner["svc"], "icon": "📩"}
    code = extract_code(msg)
    head = f"{flag} {svc['name']} {number}"
    if code:
        text, markup = head, Markup([[ibtn(f"{svc['icon']} {code}", copy=code, style="success")]])
    else:
        text, markup = f"{head}\n{msg}", None
    await bot.send_message(owner["chat_id"], text, reply_markup=markup)
    # store history in DATA so it survives a restart
    chat_id = owner["chat_id"]
    rows = HISTORY.setdefault(chat_id, [])
    rows.append({"time": time.time(), "flag": flag, "svc": svc["name"], "number": number,
                 "code": code or msg[:30]})
    del rows[:-30]  # keep only the latest 30 per user
    DATA["history"][str(chat_id)] = rows
    mark_dirty()


async def handle_new_otp(bot, it: dict):
    owner = OWNERS.get(it["number"]) if it.get("number") else None
    if it.get("number"):
        record_otp(it, owner)  # counts OTPs received through your own API
    if owner:
        try:
            await deliver_to_owner(bot, owner, it)
        except Exception as e:  # user blocked the bot, etc.
            print("inbox delivery failed:", type(e).__name__)
    if CHANNEL_ID:
        enqueue_channel(build_channel_post(it, owner))


async def feed_loop(bot):
    seen: set[str] = set()
    first = True  # first full pass records what already exists (no flood)
    while True:
        try:
            items, own_ok, console_ok = await collect_feed()
            if first:
                if own_ok and (console_ok or not CHANNEL_ID):
                    last = DATA.get("last_time", 0)
                    # own OTPs that arrived while the bot was down are handled now
                    catch_up = [i for i in items if i["number"] and last and i["time"] > last]
                    seen.update(i["key"] for i in items)
                    first = False
                    for it in catch_up:
                        await handle_new_otp(bot, it)
            else:
                fresh = [i for i in items if i["key"] not in seen]
                seen.update(i["key"] for i in items)
                if len(seen) > 3000:
                    seen = {i["key"] for i in items}
                for it in fresh:
                    await handle_new_otp(bot, it)
            cutoff = time.time() - OWNER_TTL
            stale = [n for n, o in OWNERS.items() if o["ts"] < cutoff]
            for n in stale:
                OWNERS.pop(n, None)
            if stale:
                mark_dirty()
        except Exception as e:  # keep the loop alive
            print("feed loop error:", type(e).__name__, e)
        await asyncio.sleep(FEED_EVERY)


async def channel_sender(bot):
    while True:
        text, markup = await CHANNEL_Q.get()
        for attempt in range(2):
            try:
                await bot.send_message(CHANNEL_ID, text, reply_markup=markup, parse_mode="HTML")
                break
            except RetryAfter as e:
                await asyncio.sleep(e.retry_after + 1)
            except Exception as e:
                print("channel post failed:", type(e).__name__)
                break
        await asyncio.sleep(CHANNEL_GAP)


# ----------------------------------------------------------------------
# Data (Firebase Realtime Database) + statistics
# ----------------------------------------------------------------------
def mark_dirty():
    global DIRTY
    DIRTY = True


def _fb_url() -> str:
    return f"{FIREBASE_DB_URL.rstrip('/')}/{FIREBASE_PATH}.json"


# --- Firebase auth via Service Account (OAuth2 access token) ---
_fb_token_cache = {"token": None, "expiry": 0.0}


def _fb_token_blocking() -> str | None:
    """Refresh an OAuth2 access token from the Service Account (blocking)."""
    if not FIREBASE_SECRET:
        return None
    now = time.time()
    if _fb_token_cache["token"] and _fb_token_cache["expiry"] > now + 60:
        return _fb_token_cache["token"]
    scopes = [
        "https://www.googleapis.com/auth/firebase.database",
        "https://www.googleapis.com/auth/userinfo.email",
    ]
    if FIREBASE_SECRET.strip().startswith("{"):
        info = json.loads(FIREBASE_SECRET)
        creds = service_account.Credentials.from_service_account_info(info, scopes=scopes)
    else:
        creds = service_account.Credentials.from_service_account_file(FIREBASE_SECRET, scopes=scopes)
    creds.refresh(GoogleRequest())
    _fb_token_cache["token"] = creds.token
    _fb_token_cache["expiry"] = now + 3500  # tokens last ~1 hour
    return creds.token


async def _fb_params():
    """Return ?access_token=... for Firebase RTDB (or None if Firebase is not configured)."""
    if not FIREBASE_SECRET:
        return None
    try:
        tok = await asyncio.to_thread(_fb_token_blocking)
    except Exception as e:
        print("Firebase token error:", type(e).__name__)
        return None
    return {"access_token": tok} if tok else None


def _normalize():
    """Firebase drops empty dicts/lists and may turn lists into dicts: restore the shapes."""
    for k in ("users", "days", "services", "countries", "withdrawals", "history"):
        if not isinstance(DATA.get(k), dict):
            DATA[k] = {}
    if not isinstance(DATA.get("totals"), dict):
        DATA["totals"] = {}
    DATA["totals"].setdefault("otps", 0)
    DATA["totals"].setdefault("earned", 0.0)
    rec = DATA.get("recent")
    if isinstance(rec, dict):
        rec = [rec[k] for k in sorted(rec, key=lambda x: int(x) if str(x).isdigit() else 0)]
    DATA["recent"] = [r for r in (rec or []) if isinstance(r, dict)]
    DATA.setdefault("last_time", 0)
    DATA.setdefault("wd_seq", 0)
    DATA["owners"] = OWNERS
    # restore HISTORY from DATA["history"]
    HISTORY.clear()
    for uid, rows in DATA["history"].items():
        if isinstance(rows, dict):
            rows = [rows[k] for k in sorted(rows, key=lambda x: int(x) if str(x).isdigit() else 0)]
        if isinstance(rows, list):
            try:
                HISTORY[int(uid)] = [r for r in rows if isinstance(r, dict)]
            except (ValueError, TypeError):
                continue


async def load_data():
    """Load everything from Firebase. Refuses to start if it cannot, so data is never overwritten."""
    if not FIREBASE_DB_URL:
        print("WARNING: FIREBASE_DB_URL is not set. Data is kept in memory only and is lost on restart.")
        return
    last_err = ""
    for attempt in range(3):
        try:
            async with httpx.AsyncClient(timeout=20) as c:
                r = await c.get(_fb_url(), params=await _fb_params())
                r.raise_for_status()
                loaded = r.json()
            if isinstance(loaded, dict):
                owners = loaded.pop("owners", None) or {}
                DATA.update(loaded)
                if isinstance(owners, dict):
                    OWNERS.update(owners)
            _normalize()
            print("Firebase data loaded.")
            return
        except Exception as e:  # never print the URL: it can contain the secret
            last_err = f"{type(e).__name__} {getattr(getattr(e, 'response', None), 'status_code', '')}"
            await asyncio.sleep(3)
    raise RuntimeError(f"Could not load data from Firebase ({last_err}). Check FIREBASE_DB_URL / FIREBASE_SECRET.")


async def save_data():
    global DIRTY
    if not FIREBASE_DB_URL:
        DIRTY = False
        return
    # make sure the latest history is included
    DATA["history"] = {str(k): v for k, v in HISTORY.items()}
    body = json.dumps(DATA)
    DIRTY = False
    try:
        async with httpx.AsyncClient(timeout=20) as c:
            r = await c.put(_fb_url(), params=await _fb_params(), content=body,
                            headers={"Content-Type": "application/json"})
            r.raise_for_status()
    except Exception as e:
        DIRTY = True  # try again next round
        print("Firebase save failed:", type(e).__name__,
              getattr(getattr(e, "response", None), "status_code", ""))


async def saver():
    while True:
        await asyncio.sleep(SAVE_EVERY)
        if DIRTY:
            await save_data()


def touch_user(user):
    uid = str(user.id)
    name = user.full_name or ""
    uname = user.username or ""
    u = DATA["users"].get(uid)
    if u is None:
        DATA["users"][uid] = {"name": name, "username": uname, "joined": time.time(),
                              "verified": False, "otps": 0, "earned": 0.0, "balance": 0.0,
                              "lang": "en", "wallet": ""}
        mark_dirty()
    elif u.get("name") != name or u.get("username", "") != uname:
        u["name"], u["username"] = name, uname
        mark_dirty()


def mark_verified(user):
    u = DATA["users"].get(str(user.id))
    if u is not None and not u.get("verified"):
        u["verified"] = True
        mark_dirty()


def record_otp(it: dict, owner):
    """Count one OTP received through your own API and credit the owner."""
    d = describe(it, owner)
    now = time.time()
    day = time.strftime("%Y-%m-%d", time.gmtime(now))
    T_ = DATA["totals"]
    T_["otps"] += 1
    T_["earned"] = round(T_["earned"] + OTP_RATE, 4)
    row = DATA["days"].setdefault(day, {"otps": 0, "earned": 0.0})
    row["otps"] += 1
    row["earned"] = round(row["earned"] + OTP_RATE, 4)
    for k in sorted(DATA["days"])[:-60]:
        del DATA["days"][k]
    DATA["services"][d["name"]] = DATA["services"].get(d["name"], 0) + 1
    DATA["countries"][d["iso"]] = DATA["countries"].get(d["iso"], 0) + 1
    u = DATA["users"].get(str(owner["chat_id"])) if owner else None
    if u is not None:
        u["otps"] = u.get("otps", 0) + 1
        u["earned"] = round(u.get("earned", 0) + OTP_RATE, 4)
        u["balance"] = round(balance_of(u) + OTP_RATE, 4)
    DATA["recent"].append({"t": now, "svc": d["name"], "iso": d["iso"],
                           "number": mask_number(d["number"]),
                           "user": (u or {}).get("name", "-")})
    del DATA["recent"][:-100]
    DATA["last_time"] = max(DATA.get("last_time", 0), it.get("time", 0) or 0)
    mark_dirty()


# ----------------------------------------------------------------------
# Admin panel (web)
# ----------------------------------------------------------------------
esc = html.escape


def _table(headers, rows) -> str:
    if not rows:
        return "<p class='muted'>No data yet.</p>"
    th = "".join(f"<th>{esc(h)}</th>" for h in headers)
    body = "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
    return f"<div class='scroll'><table><tr>{th}</tr>{body}</table></div>"


def _uptime() -> str:
    s = int(time.time() - START_TIME)
    return f"{s // 86400}d {s % 86400 // 3600}h {s % 3600 // 60}m"


def csrf_token() -> str:
    return hmac.new(ADMIN_PASS.encode(), b"wd-csrf", hashlib.sha256).hexdigest()[:32]


def stats_snapshot() -> dict:
    T_ = DATA["totals"]
    today = time.strftime("%Y-%m-%d", time.gmtime())
    td = DATA["days"].get(today, {"otps": 0, "earned": 0.0})
    users = DATA["users"]
    wds = list(DATA["withdrawals"].values())
    return {
        "total_otps": T_["otps"], "total_earned": T_["earned"],
        "today_otps": td["otps"], "today_earned": td["earned"],
        "users": len(users), "verified": sum(1 for u in users.values() if u.get("verified")),
        "active_numbers": len(OWNERS), "otp_rate": OTP_RATE,
        "pending_withdrawals": sum(1 for w in wds if w["status"] == "pending"),
        "pending_amount": round(sum(w["amount"] for w in wds if w["status"] == "pending"), 4),
        "paid_amount": round(sum(w["amount"] for w in wds if w["status"] == "paid"), 4),
        "queue": CHANNEL_Q.qsize(), "uptime": _uptime(),
        "services": DATA["services"], "countries": DATA["countries"], "days": DATA["days"],
    }


def _wd_table() -> str:
    items = sorted(DATA["withdrawals"].items(),
                   key=lambda kv: (kv[1]["status"] != "pending", -kv[1].get("created", 0)))[:50]
    tok = csrf_token()
    rows = []
    for key, w in items:
        who = esc(w.get("name", "-")) + (f" (@{esc(w['username'])})" if w.get("username") else "")
        if w["status"] == "pending":
            act = (f"<form method='post' action='/wd/{esc(key)}/paid' style='display:inline'>"
                   f"<input type='hidden' name='t' value='{tok}'><button class='ok'>Paid</button></form> "
                   f"<form method='post' action='/wd/{esc(key)}/reject' style='display:inline' "
                   f"onsubmit=\"return confirm('Reject and refund the balance?')\">"
                   f"<input type='hidden' name='t' value='{tok}'><button class='no'>Reject</button></form>")
        else:
            act = "—"
        badge = {"pending": "⏳ pending", "paid": "✅ paid", "rejected": "❌ rejected"}.get(w["status"], w["status"])
        rows.append([f"#{w['no']}", who, money(w["amount"]),
                     f"<span class='mono'>{esc(w['address'])}</span>", badge,
                     time.strftime("%m-%d %H:%M", time.gmtime(w.get("created", 0))), act])
    return _table(["No", "User", "Amount", "BEP20 wallet", "Status", "Time (UTC)", "Action"], rows)


def render_dashboard() -> str:
    S = stats_snapshot()
    cards = [("Total OTPs", S["total_otps"]), ("Total earning", money(S["total_earned"])),
             ("Today OTPs", S["today_otps"]), ("Today earning", money(S["today_earned"])),
             ("Users", S["users"]), ("Verified users", S["verified"]),
             ("Active numbers", S["active_numbers"]), ("Rate per OTP", money(S["otp_rate"])),
             ("Pending withdrawals", f"{S['pending_withdrawals']} ({money(S['pending_amount'])})"),
             ("Paid out", money(S["paid_amount"])),
             ("Channel queue", S["queue"]), ("Uptime", S["uptime"])]
    cards_html = "".join(f"<div class='card'><div class='k'>{esc(k)}</div>"
                         f"<div class='v'>{esc(str(v))}</div></div>" for k, v in cards)

    days = sorted(DATA["days"].items(), reverse=True)[:7]
    days_t = _table(["Date (UTC)", "OTPs", "Earning"],
                    [[esc(d), r["otps"], money(r["earned"])] for d, r in days])

    svcs = sorted(DATA["services"].items(), key=lambda kv: -kv[1])
    svc_t = _table(["Service", "OTPs", "Earning"],
                   [[esc(n), c, money(c * OTP_RATE)] for n, c in svcs])

    ctry = sorted(DATA["countries"].items(), key=lambda kv: -kv[1])[:10]
    ctry_t = _table(["Country", "OTPs"], [[f"{flag_of(i)} {esc(i)}", c] for i, c in ctry])

    recent = DATA["recent"][-30:][::-1]
    rec_t = _table(["Time (UTC)", "Service", "Country", "Number", "User"],
                   [[time.strftime("%m-%d %H:%M:%S", time.gmtime(r["t"])), esc(r["svc"]),
                     f"{flag_of(r['iso'])} {esc(r['iso'])}", esc("+" + r["number"]),
                     esc(r["user"])] for r in recent])

    top = sorted(DATA["users"].items(), key=lambda kv: -kv[1].get("earned", 0))[:20]
    top_t = _table(["User", "Username", "OTPs", "Total earned", "Balance", "Verified"],
                   [[esc(u.get("name", "-")), esc("@" + u["username"]) if u.get("username") else "-",
                     u.get("otps", 0), money(u.get("earned", 0)), money(balance_of(u)),
                     "✅" if u.get("verified") else "—"] for _, u in top])

    return f"""<!doctype html><html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="refresh" content="20"><title>{esc(BOT_NAME)} — Admin</title>
<style>
:root{{color-scheme:dark}}
body{{margin:0;background:#0f1419;color:#e6edf3;font:14px/1.5 system-ui,sans-serif;padding:16px}}
h1{{font-size:20px;margin:0 0 4px}} h2{{font-size:15px;margin:22px 0 8px;color:#9fb3c8}}
.muted{{color:#7d8b99}} .grid{{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px;margin-top:12px}}
.card{{background:#18202a;border:1px solid #243140;border-radius:10px;padding:12px}}
.k{{color:#8fa3b8;font-size:12px}} .v{{font-size:20px;font-weight:600;margin-top:2px}}
.scroll{{overflow-x:auto}} table{{border-collapse:collapse;width:100%;background:#18202a;border-radius:10px}}
th,td{{text-align:left;padding:7px 10px;border-bottom:1px solid #243140;white-space:nowrap}}
th{{color:#8fa3b8;font-weight:500}} .mono{{font-family:monospace;font-size:12px}}
button{{border:0;border-radius:6px;padding:5px 10px;color:#fff;font-weight:600;cursor:pointer}}
button.ok{{background:#2e9e4f}} button.no{{background:#c9473d}}
</style></head><body>
<h1>📊 {esc(BOT_NAME)} — Admin Panel</h1>
<div class="muted">Auto-refreshes every 20s · times in UTC · earning = OTPs × {money(OTP_RATE)}</div>
<div class="grid">{cards_html}</div>
<h2>Withdrawals (BSC (BEP20))</h2>{_wd_table()}
<h2>Last 7 days</h2>{days_t}
<h2>By service</h2>{svc_t}
<h2>Top countries</h2>{ctry_t}
<h2>Recent OTPs (numbers masked)</h2>{rec_t}
<h2>Top users by earning</h2>{top_t}
</body></html>"""


@web.middleware
async def auth_mw(request, handler):
    if request.path == "/health":
        return await handler(request)
    if not ADMIN_PASS:
        return web.Response(status=503, text="Admin panel disabled: set the ADMIN_PASS variable.")
    user = pw = ""
    hdr = request.headers.get("Authorization", "")
    if hdr.startswith("Basic "):
        try:
            user, _, pw = base64.b64decode(hdr[6:]).decode("utf-8").partition(":")
        except Exception:
            pass
    ok = (hmac.compare_digest(user.encode(), ADMIN_USER.encode())
          and hmac.compare_digest(pw.encode(), ADMIN_PASS.encode()))
    if not ok:
        return web.Response(status=401, text="Unauthorized",
                            headers={"WWW-Authenticate": 'Basic realm="Admin"'})
    return await handler(request)


async def web_dashboard(request):
    return web.Response(text=render_dashboard(), content_type="text/html")


async def web_api_stats(request):
    return web.json_response(stats_snapshot())


async def web_health(request):
    return web.Response(text="ok")


async def web_wd_action(request):
    key, action = request.match_info["key"], request.match_info["action"]
    form = await request.post()
    if not hmac.compare_digest(str(form.get("t", "")), csrf_token()):
        return web.Response(status=403, text="Bad token")
    w = DATA["withdrawals"].get(key)
    if w and w["status"] == "pending" and action in ("paid", "reject"):
        uid = w["uid"]
        if action == "paid":
            w["status"] = "paid"
            msg = T(uid, "wd_paid", no=w["no"], amt=f"{w['amount']:.2f}")
        else:
            w["status"] = "rejected"
            u = DATA["users"].get(str(uid))
            if u is not None:
                u["balance"] = round(balance_of(u) + w["amount"], 4)  # refund
            msg = T(uid, "wd_rejected", no=w["no"], amt=f"{w['amount']:.2f}")
        w["done_at"] = time.time()
        mark_dirty()
        await save_data()  # money state: save right away
        try:
            await request.app["bot"].send_message(uid, msg)
        except Exception as e:
            print("withdraw notify failed:", type(e).__name__)
    raise web.HTTPSeeOther("/")


def make_web_app(bot=None) -> web.Application:
    app = web.Application(middlewares=[auth_mw])
    app["bot"] = bot
    app.router.add_get("/", web_dashboard)
    app.router.add_get("/api/stats", web_api_stats)
    app.router.add_get("/health", web_health)
    app.router.add_post("/wd/{key}/{action}", web_wd_action)
    return app


# ----------------------------------------------------------------------
# Routers
# ----------------------------------------------------------------------
async def on_menu_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx):
        return
    ctx.user_data.pop("await", None)
    q = MsgQ(update.message)
    key = menu_key_of(update.message.text)
    if key == "btn_number":
        await show_services(q, ctx)
    elif key == "btn_withdraw":
        await show_withdraw(q, ctx)
    elif key == "btn_history":
        await show_history(q, ctx)
    elif key == "btn_lang":
        await show_language(q, ctx)
    elif key == "btn_help":
        await show_help(q, ctx)


async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    data = q.data
    if data == "verify":
        await on_verify(q, ctx)
        return
    await q.answer()
    if not await ensure_access(update, ctx):
        return

    if data == "back_svc":
        await show_services(q, ctx)
    elif data.startswith("svc:"):
        await show_countries(q, ctx, data.split(":", 1)[1])
    elif data.startswith("cty:"):
        await show_numbers(q, ctx, data.split(":", 1)[1])
    elif data == "back_cty":
        await show_countries(q, ctx, ctx.user_data.get("svc_key", ""))
    elif data in ("chg", "pfx"):
        st = ctx.user_data.get("num")
        if not st:
            await show_services(q, ctx)
            return
        if data == "pfx":
            n_ranges = len(ctx.user_data["countries"][st["iso"]]["ranges"])
            if n_ranges < 2:
                await q.answer(T(q.from_user.id, "one_prefix"), show_alert=True)
                return
            await show_numbers(q, ctx, st["iso"], st["ri"] + 1)
        else:
            await show_numbers(q, ctx, st["iso"], st["ri"])
    elif data == "plus":
        st = ctx.user_data.get("num")
        if not st or not st["numbers"]:
            return
        st["plus"] = not st["plus"]
        text, markup = render_numbers(ctx, q.from_user.id)
        await safe_edit(q, text, markup)
    elif data == "console":
        await show_console(q, ctx)
    elif data.startswith("go:"):
        await go_from_console(q, ctx, int(data.split(":")[1]))
    elif data.startswith("lang:"):
        await set_language(q, ctx, data.split(":", 1)[1])
    elif data == "wal_ok":
        await wallet_confirm(q, ctx)
    elif data == "wal_no":
        await wallet_cancel(q, ctx)
    elif data == "wd_ok":
        await wd_confirm(q, ctx)
    elif data == "wd_no":
        await wd_cancel(q, ctx)


async def post_init(app):
    await load_data()  # raises if Firebase is configured but unreachable
    await app.bot.set_my_commands([])  # no slash-command list, menu buttons only
    tasks = [asyncio.create_task(feed_loop(app.bot)), asyncio.create_task(saver())]
    if CHANNEL_ID:
        tasks.append(asyncio.create_task(channel_sender(app.bot)))
    app.bot_data["tasks"] = tasks

    runner = web.AppRunner(make_web_app(app.bot))
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    app.bot_data["runner"] = runner
    if not ADMIN_PASS:
        print("WARNING: ADMIN_PASS is not set, the admin panel is disabled (/health still works).")


async def post_shutdown(app):
    for t in app.bot_data.get("tasks", []):
        t.cancel()
    runner = app.bot_data.get("runner")
    if runner:
        await runner.cleanup()
    # make sure history is included in the final save
    DATA["history"] = {str(k): v for k, v in HISTORY.items()}
    await save_data()


def main():
    app = (Application.builder().token(BOT_TOKEN)
           .post_init(post_init).post_shutdown(post_shutdown).build())
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("addwallet", addwallet_cmd))
    app.add_handler(MessageHandler(filters.Text(MENU_TEXTS), on_menu_text))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.add_handler(CallbackQueryHandler(on_button))
    app.run_polling()


if __name__ == "__main__":
    main()
