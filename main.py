"""
NORD SMS - Telegram number / OTP bot + modern web admin panel.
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
from datetime import datetime

import httpx
from aiohttp import web
from telegram import (CopyTextButton, InlineKeyboardButton as Btn, InlineKeyboardMarkup as Markup,
                      KeyboardButton as KBtn, ReplyKeyboardMarkup, ReplyKeyboardRemove, Update)
from telegram.error import BadRequest, RetryAfter
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler, ContextTypes,
                          MessageHandler, filters)

# --- Google service account for Firebase auth ---
from google.oauth2 import service_account
from google.auth.transport.requests import Request as GoogleRequest

# ======================================================================
# CONFIG
# ======================================================================
def _env(name: str, default: str = "") -> str:
    return os.environ.get(name, default)

BOT_TOKEN = _env("BOT_TOKEN", "")
BASE_URL = _env("API_BASE_URL", "")
API_KEY = _env("API_KEY", "")

FIREBASE_DB_URL = _env("FIREBASE_DB_URL", "")
FIREBASE_SECRET = _env("FIREBASE_SECRET", "")
FIREBASE_PATH = _env("FIREBASE_PATH", "botdata")

ADMIN_USER = _env("ADMIN_USER", "admin")
ADMIN_PASS = _env("ADMIN_PASS", "")
PORT = int(_env("PORT", "10000"))
ADMIN_USERNAME = _env("ADMIN_USERNAME", "")
ADMIN_CHAT_ID = int(_env("ADMIN_CHAT_ID", "0") or 0)

BOT_NAME = _env("BOT_NAME", "NORD SMS")
OTP_RATE = float(_env("OTP_RATE", "0.005"))
MIN_WITHDRAW = float(_env("MIN_WITHDRAW", "0.5"))
NUMBERS_PER_TAP = int(_env("NUMBERS_PER_TAP", "3"))

# Hours added to UTC for times shown in the admin panel (6 = Bangladesh)
TZ_OFFSET = float(_env("TZ_OFFSET", "6"))

CHANNEL_ID = _env("CHANNEL_ID", "")
CHANNEL_URL = _env("CHANNEL_URL", "")
BOT_URL = _env("BOT_URL", "")
OTP_GROUP_URL = _env("OTP_GROUP_URL", "")

JOIN_CHANNELS = json.loads(_env("JOIN_CHANNELS", "") or "[]")

DEFAULT_SERVICES = {
    "whatsapp":  {"name": "WhatsApp",  "icon": "💬", "style": "primary", "emoji_id": "", "all_countries": True, "ranges": []},
    "facebook":  {"name": "Facebook",  "icon": "📘", "style": "danger",  "emoji_id": "", "all_countries": False, "ranges": []},
    "telegram":  {"name": "Telegram",  "icon": "✈️", "style": "danger",  "emoji_id": "", "all_countries": False, "ranges": []},
    "instagram": {"name": "Instagram", "icon": "📸", "style": "primary", "emoji_id": "", "all_countries": False, "ranges": []},
    "imo":       {"name": "Imo",       "icon": "💙", "style": "primary", "emoji_id": "", "all_countries": False, "ranges": []},
    "tiktok":    {"name": "TikTok",    "icon": "🎵", "style": "danger",  "emoji_id": "", "all_countries": False, "ranges": []},
}
# Services added in newer versions: added once to an existing database (never re-added if you delete them)
SEED_NEW = ["tiktok"]
MAX_RANGES = 3
OTHER_COUNTRIES = 6
SHOW_HEAD = 4
MASK_LEN = 3
SHOW_TAIL = 3
# ======================================================================

BASE_URL = BASE_URL.rstrip("/")
HEADERS = {"mauthapi": API_KEY}

# iVAS SMS (ivasms.com) mode is switched on automatically when API_BASE_URL points to ivasms.com
# (or set PROVIDER=ivas). Anything else uses the old provider API.
IVAS = "ivasms.com" in BASE_URL.lower() or _env("PROVIDER", "").lower() == "ivas"
IVAS_MAX_PER_MIN = 9          # provider allows 10 requests/min per account; stay below it
IVAS_POOL_TTL = 300           # seconds the numbers list is cached

FEED_EVERY = float(_env("FEED_EVERY", "10" if IVAS else "1"))   # seconds between provider checks (lower = faster inbox OTP)
CHANNEL_GAP = float(_env("CHANNEL_GAP", "0.1"))   # seconds between channel posts
VERIFY_TTL = 600
OWNER_TTL = 3 * 3600
SAVE_EVERY = 30
CONSOLE_ROWS = 10
CONSOLE_BUTTONS = 6
MAX_COUNTRIES = 60
SESSION_TTL = 7 * 86400
PANEL_LOG_MAX = 50

VERIFIED: dict[int, float] = {}
OWNERS: dict[str, dict] = {}
HISTORY: dict[int, list] = {}
CHANNEL_Q: asyncio.Queue = asyncio.Queue(maxsize=300)

START_TIME = time.time()
DATA: dict = {"users": {}, "totals": {"otps": 0, "earned": 0.0}, "days": {}, "services": {},
              "countries": {}, "recent": [], "owners": OWNERS, "last_time": 0,
              "withdrawals": {}, "wd_seq": 0, "history": {}, "manual_services": DEFAULT_SERVICES,
              "rewards": {}, "rw_seq": 0, "claims": []}
DIRTY = False

# ----------------------------------------------------------------------
# Countries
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

def iso_by_name(name: str) -> str:
    low = (name or "").strip().lower()
    for iso, nm in DIAL.values():
        if nm.lower() == low or iso.lower() == low:
            return iso
    return ""

# ----------------------------------------------------------------------
# Helpers
# ----------------------------------------------------------------------
def ibtn(text, cb=None, url=None, copy=None, style=None, icon_id=None):
    api = {}
    if style: api["style"] = style
    if icon_id: api["icon_custom_emoji_id"] = icon_id
    return Btn(text, url=url, callback_data=cb, copy_text=CopyTextButton(copy) if copy else None, api_kwargs=api or None)

def kbtn(text, style=None):
    return KBtn(text, api_kwargs={"style": style} if style else None)

_HTTP: httpx.AsyncClient | None = None

def http_client() -> httpx.AsyncClient:
    """One shared client with kept-alive connections (no new TLS handshake for every request)."""
    global _HTTP
    if _HTTP is None or _HTTP.is_closed:
        _HTTP = httpx.AsyncClient(timeout=20, limits=httpx.Limits(max_keepalive_connections=10, keepalive_expiry=60))
    return _HTTP

async def call(method: str, path: str, json: dict | None = None) -> dict:
    try:
        r = await http_client().request(method, f"{BASE_URL}/{path}", headers=HEADERS, json=json)
        return r.json()
    except Exception as e:
        return {"meta": {"code": 0, "status": "error"}, "data": None, "message": type(e).__name__}

def code_of(res: dict) -> int:
    return (res.get("meta") or {}).get("code", 0)

async def fetch_otps():
    res = await call("GET", "success-otp")
    if code_of(res) != 200:
        return None
    return (res.get("data") or {}).get("otps", [])

def hide_numbers(text: str) -> str:
    return re.sub(r"\+?\d{9,}", "[hidden]", text)

def mask_number(number: str) -> str:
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
        if 0x0600 <= o <= 0x06FF: return "Arabic"
        if 0x0400 <= o <= 0x04FF: return "Russian"
        if 0x0900 <= o <= 0x097F: return "Hindi"
        if 0x0980 <= o <= 0x09FF: return "Bangla"
        if 0x0E00 <= o <= 0x0E7F: return "Thai"
        if 0x3040 <= o <= 0x30FF: return "Japanese"
        if 0x4E00 <= o <= 0x9FFF: return "Chinese"
        if 0xAC00 <= o <= 0xD7AF: return "Korean"
        if 0x0590 <= o <= 0x05FF: return "Hebrew"
    return "English"

def detect_service(sid=None, message: str = ""):
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    for key, s in services.items():
        if sid and str(sid).lower() == s["name"].lower():
            return key
    low = message.lower()
    for key, s in services.items():
        if re.search(r"\b" + re.escape(s["name"].lower()) + r"\b", low):
            return key
    return None

def ago(ms: int) -> str:
    s = max(0, int(time.time() - ms / 1000))
    if s < 60: return f"{s}s ago"
    if s < 3600: return f"{s // 60}m ago"
    return f"{s // 3600}h ago"

class MsgQ:
    def __init__(self, message):
        self.message = message
        self.from_user = message.from_user
    async def edit_message_text(self, text, reply_markup=None, parse_mode=None):
        await self.message.reply_text(text, reply_markup=reply_markup, parse_mode=parse_mode)
    async def answer(self, *args, **kwargs): pass

async def safe_edit(q, text, markup=None, parse_mode=None):
    try:
        await q.edit_message_text(text, reply_markup=markup, parse_mode=parse_mode)
    except BadRequest as e:
        if "not modified" not in str(e).lower(): raise

def money(x) -> str:
    return f"${float(x):,.4f}"

def fb_key(s) -> str:
    """Firebase keys cannot contain . $ # [ ] /"""
    return re.sub(r"[.$#\[\]/]", "_", str(s)) or "_"

def day_str(ts: float) -> str:
    """Calendar day in the admin's timezone (TZ_OFFSET)."""
    return time.strftime("%Y-%m-%d", time.gmtime(ts + TZ_OFFSET * 3600))

def money4(x) -> str:
    return f"${float(x):.4f}"

# ----------------------------------------------------------------------
# Languages
# ----------------------------------------------------------------------
STR = {
    "en": {
        "btn_number": "⚡ Get Number", "btn_withdraw": "💳 Withdraw", "btn_history": "👤 My History",
        "btn_lang": "🌐 Language", "btn_help": "🆘 Help",
        "btn_refer": "👥 Refer", "btn_traffic": "📊 Traffic",
        "refer_head": "👥 Refer & Earn\n━━━━━━━━━━━━━━━━━━━━\n🔗 Your referral link:\n{link}\n\n👥 Total referrals: {n}\n✅ Available for rewards: {avail}\n━━━━━━━━━━━━━━━━━━━━\nA referral counts after your friend starts the bot and completes verification.",
        "refer_next": "\n\n⏳ Task {task}: {have}/{need} referrals completed.",
        "refer_empty": "\n\n🎁 No rewards available right now.",
        "btn_copy_link": "📋 Copy Link", "btn_claim": "🎁 Claim Reward",
        "claim_none": "❌ No reward available to claim right now.",
        "btn_claim_menu": "🎁 Claim",
        "banned": "🚫 You have been banned from using this bot.",
        "unbanned": "✅ You have been unbanned. Send /start to continue.",
        "maint_default": "🛠 The bot is under maintenance. Please try again later.",
        "task_done_msg": "🎉 Task complete! Tap 🎁 Claim in the menu to get your reward.",
        "claim_balance": "🎁 Reward claimed!\n💵 ${amt} was added to your balance.\n💰 Balance: ${bal}",
        "claim_text": "🎁 Reward claimed!\n🏷 {title}\n\n{value}",
        "ref_new": "🎉 New referral! {name} joined using your link.\n👥 Total referrals: {n}",
        "traffic_title": "📊 Live Traffic (last {m} min)",
        "traffic_empty": "No traffic data yet. Please check again in a moment.",
        "traffic_ctry": "🌍 Top Countries", "traffic_svc": "📱 Top Services", "traffic_rng": "🔥 Top Ranges (highest OTP)",
        "traffic_foot": "🕒 Updated: {time} · auto-updates every 5 min",
        "btn_traffic_ref": "🔄 Refresh",
        "welcome": "Welcome to {bot}! Use the menu below.",
        "verified": "✅ Verified! Welcome to {bot}.\nUse the menu below.",
        "join_alert": "Please join all channels first ({j}/{t}).",
        "gate": ("💀 Welcome to {bot}!\n━━━━━━━━━━━━━━━━━━━━\n\n🔔 One Step Required!\nPlease join our channel\nto unlock full access!\n\nWhat to do:\n📢 Tap Join Channel below\n✅ Join the channels shown\n🔓 Come back & tap I've Joined\n\n📊 Progress: {j}/{t} joined\n\n━━━━━━━━━━━━━━━━━━━━\n💀 Unlock access in seconds!"),
        "btn_verify": "✅ I've Joined — Verify",
        "select_service": "⚡ Select Service:", "btn_console": "📡 Live Console",
        "btn_refresh": "🔄 Refresh", "btn_back": "❌ Back", "btn_back2": "⬅️ Back",
        "no_numbers": "{icon} {name} — no numbers available right now.",
        "select_country": "{icon} {name} — Select Country:",
        "num_screen": ("{flag}{iso} {icon} {name}\n💰 OTP RATE : ${rate}\n⏳ WAITING OTP......\n🔖 PREFIX : {prefix}"),
        "btn_country": "🌍 Country", "btn_change": "🔁 Change", "btn_plus": "➕ Plus",
        "btn_prefix": "🔖 Prefix", "btn_group": "👁 OTP Group",
        "out_of_stock": "Out of stock for this prefix.",
        "one_prefix": "Only one prefix available for this country.",
        "console_title": "📡 Live console (last 15 min)",
        "console_empty": "Console is empty (no hits in the last 15 minutes).",
        "unsupported": "This service/range is not supported here.",
        "history_head": ("👤 My History\n━━━━━━━━━━━━━━━━━━━━\n🆔 User ID: {id}\n👤 Name: {name}\n📨 OTPs received: {n}\n👥 Referrals: {refs}\n💰 Balance: ${bal}\n🆔 Binance UID: {wallet}\n━━━━━━━━━━━━━━━━━━━━\n\n"),
        "history_none": "No recent OTPs.",
        "lang_title": "🌐 Select your language / ভাষা বাছুন:",
        "lang_set": "✅ Language set to English.",
        "wd_head": ("💳 Withdraw\n\n💰 Balance: ${bal}\n🏦 Method: Binance Pay (UID)\n📉 Minimum: ${min}"),
        "wd_low": "\n\n❌ You need at least ${min} to withdraw.",
        "wd_btn_start": "💳 Withdraw Now",
        "wd_ask": "🆔 Send your Binance UID (numbers only). You can find it in your Binance profile:",
        "wd_bad": "❌ Invalid Binance UID. Send numbers only (6 to 12 digits). Try again:",
        "wd_confirm": ("Please confirm your withdrawal:\n\n💵 Amount: ${amt}\n🏦 Method: Binance Pay (UID)\n🆔 Binance UID: {addr}"),
        "wd_btn_confirm": "✅ Confirm", "wd_btn_cancel": "✖ Cancel",
        "wd_done": "✅ Request #{no} submitted!\n💵 Amount: ${amt}\n⏳ Status: Pending. We will pay you soon.",
        "wd_cancelled": "Cancelled.",
        "wd_low_now": "❌ Your balance is below the minimum (${min}).",
        "wd_paid": "✅ Withdrawal #{no} paid!\n💵 ${amt} was sent to your Binance account.",
        "wd_rejected": "❌ Withdrawal #{no} was rejected.\n💰 ${amt} was returned to your balance.",
        "help": ("🆘 Help & Support\n━━━━━━━━━━━━━━━━━━━━\n\nFacing any problem? Our admin is ready to help you.\n\n👤 Admin: {admin}\n\n💳 Add your Binance UID: /addwallet\n\n📩 Tap the button below and send your message.\n⏱ We reply as soon as possible.\n\n━━━━━━━━━━━━━━━━━━━━"),
        "help_none": "🆘 Help\n\nAdmin contact is not set yet.",
        "btn_contact": "💬 Contact Admin", "error": "Error: {msg}",
        "wallet_none": "Not added",
        "wallet_ask": "🆔 Send your Binance UID (numbers only). You can find it in your Binance profile:",
        "wallet_bad": "❌ Invalid Binance UID. Send numbers only (6 to 12 digits). Try again:",
        "wallet_confirm": ("Please check your Binance UID:\n\n🆔 {addr}\n🏦 Method: Binance Pay (UID)\n\nIs it correct?"),
        "wallet_added": "✅ Binance UID added!\n🆔 {addr}",
        "wallet_cancelled": "Cancelled. Type /addwallet to add your Binance UID.",
        "wd_wallet_line": "\n🆔 Binance UID: {addr}",
        "wd_no_wallet": "\n🆔 Binance UID: not added\n\n❌ Add your Binance UID first: /addwallet",
        "wd_limits": "\n📈 Max per withdrawal: ${max}\n📅 Daily limit: ${daily} (left today: ${left})",
        "wd_daily_full": "❌ You reached today's withdraw limit (${daily}). Try again tomorrow.",
        "wd_done_auto": "✅ Request #{no} submitted!\n💵 Amount: ${amt}\n⚡ Status: sending automatically. The TX link will come here.",
        "wd_processing": "⚠️ Your withdrawal is taking a little longer than usual to process.",
        "wd_wait_admin": "✅ Your request #{no} has been received and placed in the review queue.\nPlease Wait 3–4 hours for approval and processing. Thank you for your patience.",
        "wd_paid_tx": "✅ Withdrawal #{no} paid!\n💵 ${amt} was sent to your Binance account.\n🔗 {link}",
        "wd_failed": "❌ Withdrawal #{no} failed.\n💰 ${amt} was returned to your balance.",
    },
    "bn": {
        "btn_number": "⚡ নম্বর নিন", "btn_withdraw": "💳 উইথড্র", "btn_history": "👤 আমার হিস্ট্রি",
        "btn_lang": "🌐 ভাষা", "btn_help": "🆘 সাহায্য",
        "btn_refer": "👥 রেফার", "btn_traffic": "📊 ট্রাফিক",
        "refer_head": "👥 রেফার করুন ও আয় করুন\n━━━━━━━━━━━━━━━━━━━━\n🔗 আপনার রেফার লিংক:\n{link}\n\n👥 মোট রেফার: {n}\n✅ রিওয়ার্ডের জন্য ব্যবহারযোগ্য: {avail}\n━━━━━━━━━━━━━━━━━━━━\nবন্ধু বট চালু করে ভেরিফাই সম্পন্ন করলে তবেই রেফার গণনা হবে।",
        "refer_next": "\n\n⏳ টাস্ক {task}: {have}/{need} রেফার সম্পন্ন।",
        "refer_empty": "\n\n🎁 এখন কোনো রিওয়ার্ড নেই।",
        "btn_copy_link": "📋 লিংক কপি", "btn_claim": "🎁 রিওয়ার্ড নিন",
        "claim_none": "❌ এখন নেওয়ার মতো কোনো রিওয়ার্ড নেই।",
        "btn_claim_menu": "🎁 ক্লেম",
        "banned": "🚫 আপনাকে এই বট ব্যবহার থেকে ব্যান করা হয়েছে।",
        "unbanned": "✅ আপনার ব্যান তুলে নেওয়া হয়েছে। চালিয়ে যেতে /start দিন।",
        "maint_default": "🛠 বট এখন মেইনটেন্যান্সে আছে। একটু পরে আবার চেষ্টা করুন।",
        "task_done_msg": "🎉 টাস্ক সম্পন্ন! রিওয়ার্ড নিতে মেনুতে 🎁 ক্লেম চাপুন।",
        "claim_balance": "🎁 রিওয়ার্ড পেয়েছেন!\n💵 ${amt} আপনার ব্যালেন্সে যোগ হয়েছে।\n💰 ব্যালেন্স: ${bal}",
        "claim_text": "🎁 রিওয়ার্ড পেয়েছেন!\n🏷 {title}\n\n{value}",
        "ref_new": "🎉 নতুন রেফার! {name} আপনার লিংক দিয়ে জয়েন করেছে।\n👥 মোট রেফার: {n}",
        "traffic_title": "📊 লাইভ ট্রাফিক (শেষ {m} মিনিট)",
        "traffic_empty": "এখনো ট্রাফিক ডাটা নেই। একটু পরে আবার দেখুন।",
        "traffic_ctry": "🌍 শীর্ষ দেশ", "traffic_svc": "📱 শীর্ষ সার্ভিস", "traffic_rng": "🔥 শীর্ষ রেঞ্জ (সবচেয়ে বেশি OTP)",
        "traffic_foot": "🕒 আপডেট: {time} · প্রতি ৫ মিনিটে অটো আপডেট",
        "btn_traffic_ref": "🔄 রিফ্রেশ",
        "welcome": "{bot}-এ স্বাগতম! নিচের মেনু ব্যবহার করুন।",
        "verified": "✅ ভেরিফাই সম্পন্ন! {bot}-এ স্বাগতম।\nনিচের মেনু ব্যবহার করুন।",
        "join_alert": "আগে সব চ্যানেলে জয়েন করুন ({j}/{t})।",
        "gate": ("💀 {bot}-এ স্বাগতম!\n━━━━━━━━━━━━━━━━━━━━\n\n🔔 একটি ধাপ বাকি!\nপূর্ণ ব্যবহারের জন্য আমাদের\nচ্যানেলে জয়েন করুন!\n\nকী করবেন:\n📢 নিচের চ্যানেল বাটনে ট্যাপ করুন\n✅ দেখানো সব চ্যানেলে জয়েন করুন\n🔓 ফিরে এসে \"জয়েন করেছি\" চাপুন\n\n📊 অগ্রগতি: {j}/{t} জয়েন\n\n━━━━━━━━━━━━━━━━━━━━\n💀 কয়েক সেকেন্ডেই আনলক করুন!"),
        "btn_verify": "✅ জয়েন করেছি — যাচাই করুন",
        "select_service": "⚡ সার্ভিস বাছুন:", "btn_console": "📡 লাইভ কনসোল",
        "btn_refresh": "🔄 রিফ্রেশ", "btn_back": "❌ ফিরে যান", "btn_back2": "⬅️ ফিরে যান",
        "no_numbers": "{icon} {name} — এখন কোনো নম্বর পাওয়া যাচ্ছে না।",
        "select_country": "{icon} {name} — দেশ বাছুন:",
        "num_screen": ("{flag}{iso} {icon} {name}\n💰 OTP রেট : ${rate}\n⏳ OTP-র অপেক্ষায়......\n🔖 প্রিফিক্স : {prefix}"),
        "btn_country": "🌍 দেশ", "btn_change": "🔁 বদলান", "btn_plus": "➕ প্লাস",
        "btn_prefix": "🔖 প্রিফিক্স", "btn_group": "👁 OTP গ্রুপ",
        "out_of_stock": "এই প্রিফিক্সে নম্বর শেষ।",
        "one_prefix": "এই দেশে মাত্র একটা প্রিফিক্স আছে।",
        "console_title": "📡 লাইভ কনসোল (শেষ ১৫ মিনিট)",
        "console_empty": "কনসোল খালি (গত ১৫ মিনিটে কোনো হিট নেই)।",
        "unsupported": "এই সার্ভিস বা রেঞ্জ এখানে সাপোর্ট করে না।",
        "history_head": ("👤 আমার হিস্ট্রি\n━━━━━━━━━━━━━━━━━━━━\n🆔 ইউজার আইডি: {id}\n👤 নাম: {name}\n📨 পাওয়া OTP: {n}\n👥 রেফার: {refs}\n💰 ব্যালেন্স: ${bal}\n🆔 Binance UID: {wallet}\n━━━━━━━━━━━━━━━━━━━━\n\n"),
        "history_none": "সাম্প্রতিক কোনো OTP নেই।",
        "lang_title": "🌐 আপনার ভাষা বাছুন / Select your language:",
        "lang_set": "✅ ভাষা বাংলা করা হয়েছে।",
        "wd_head": ("💳 উইথড্র\n\n💰 ব্যালেন্স: ${bal}\n🏦 মাধ্যম: Binance Pay (UID)\n📉 সর্বনিম্ন: ${min}"),
        "wd_low": "\n\n❌ উইথড্র করতে অন্তত ${min} লাগবে।",
        "wd_btn_start": "💳 এখনই উইথড্র করুন",
        "wd_ask": "🆔 আপনার Binance UID পাঠান (শুধু সংখ্যা)। Binance অ্যাপের প্রোফাইলে পাবেন:",
        "wd_bad": "❌ Binance UID ঠিক নয়। শুধু সংখ্যা (৬ থেকে ১২ ডিজিট) পাঠান। আবার চেষ্টা করুন:",
        "wd_confirm": ("উইথড্র কনফার্ম করুন:\n\n💵 পরিমাণ: ${amt}\n🏦 মাধ্যম: Binance Pay (UID)\n🆔 Binance UID: {addr}"),
        "wd_btn_confirm": "✅ কনফার্ম", "wd_btn_cancel": "✖ বাতিল",
        "wd_done": "✅ রিকুয়েস্ট #{no} জমা হয়েছে!\n💵 পরিমাণ: ${amt}\n⏳ অবস্থা: পেন্ডিং। শীঘ্রই পেমেন্ট করা হবে।",
        "wd_cancelled": "বাতিল করা হয়েছে।",
        "wd_low_now": "❌ আপনার ব্যালেন্স সর্বনিম্ন (${min}) এর কম।",
        "wd_paid": "✅ উইথড্র #{no} পেমেন্ট হয়েছে!\n💵 ${amt} আপনার Binance অ্যাকাউন্টে পাঠানো হয়েছে।",
        "wd_rejected": "❌ উইথড্র #{no} বাতিল হয়েছে।\n💰 ${amt} আপনার ব্যালেন্সে ফেরত গেছে।",
        "help": ("🆘 সাহায্য ও সাপোর্ট\n━━━━━━━━━━━━━━━━━━━━\n\nকোনো সমস্যায় পড়েছেন? আমাদের অ্যাডমিন আপনাকে সাহায্য করতে প্রস্তুত।\n\n👤 অ্যাডমিন: {admin}\n\n💳 Binance UID যোগ করুন: /addwallet\n\n📩 নিচের বাটনে চেপে আপনার মেসেজ পাঠান।\n⏱ আমরা যত দ্রুত সম্ভব উত্তর দেব।\n\n━━━━━━━━━━━━━━━━━━━━"),
        "help_none": "🆘 সাহায্য\n\nঅ্যাডমিনের যোগাযোগ এখনো সেট করা হয়নি।",
        "btn_contact": "💬 অ্যাডমিনকে মেসেজ করুন", "error": "ত্রুটি: {msg}",
        "wallet_none": "যোগ করা হয়নি",
        "wallet_ask": "🆔 আপনার Binance UID পাঠান (শুধু সংখ্যা)। Binance অ্যাপের প্রোফাইলে পাবেন:",
        "wallet_bad": "❌ Binance UID ঠিক নয়। শুধু সংখ্যা (৬ থেকে ১২ ডিজিট) পাঠান। আবার চেষ্টা করুন:",
        "wallet_confirm": ("আপনার Binance UID দেখে নিন:\n\n🆔 {addr}\n🏦 মাধ্যম: Binance Pay (UID)\n\nঠিক আছে?"),
        "wallet_added": "✅ Binance UID যোগ হয়েছে!\n🆔 {addr}",
        "wallet_cancelled": "বাতিল করা হয়েছে। Binance UID যোগ করতে /addwallet লিখুন।",
        "wd_wallet_line": "\n🆔 Binance UID: {addr}",
        "wd_no_wallet": "\n🆔 Binance UID: যোগ করা হয়নি\n\n❌ আগে আপনার Binance UID যোগ করুন: /addwallet",
        "wd_limits": "\n📈 প্রতি উইথড্রে সর্বোচ্চ: ${max}\n📅 দৈনিক সীমা: ${daily} (আজ বাকি: ${left})",
        "wd_daily_full": "❌ আজকের উইথড্র সীমা (${daily}) শেষ। আগামীকাল আবার চেষ্টা করুন।",
        "wd_done_auto": "✅ রিকুয়েস্ট #{no} জমা হয়েছে!\n💵 পরিমাণ: ${amt}\n⚡ অবস্থা: অটো পাঠানো হচ্ছে। TX লিংক এখানেই আসবে।",
        "wd_processing": "⚠️ আপনার উইথড্র প্রসেস হতে স্বাভাবিকের চেয়ে একটু বেশি সময় লাগছে।",
        "wd_wait_admin": "✅ আপনার রিকুয়েস্ট #{no} গ্রহণ করা হয়েছে এবং রিভিউ কিউতে পাঠানো হয়েছে।\nঅনুমোদন ও পেমেন্টের জন্য অনুগ্রহ করে ৩–৪ ঘণ্টা অপেক্ষা করুন। ধৈর্য ধরার জন্য ধন্যবাদ।",
        "wd_paid_tx": "✅ উইথড্র #{no} পেমেন্ট হয়েছে!\n💵 ${amt} আপনার Binance অ্যাকাউন্টে পাঠানো হয়েছে।\n🔗 {link}",
        "wd_failed": "❌ উইথড্র #{no} ব্যর্থ হয়েছে।\n💰 ${amt} আপনার ব্যালেন্সে ফেরত গেছে।",
    },
}

def lang_of(uid) -> str:
    return (DATA["users"].get(str(uid)) or {}).get("lang", "en")

def T(uid, key: str, **kw) -> str:
    table = STR.get(lang_of(uid), STR["en"])
    s = table.get(key) or STR["en"][key]
    return s.format(**kw) if kw else s

MENU_KEYS = ["btn_number", "btn_withdraw", "btn_history", "btn_lang", "btn_help", "btn_refer", "btn_traffic", "btn_claim_menu"]
MENU_TEXTS = [STR[lg][k] for lg in STR for k in MENU_KEYS]

def menu_key_of(text: str):
    for lg in STR:
        for k in MENU_KEYS:
            if STR[lg][k] == text:
                return k
    return None

def menu_markup(uid) -> ReplyKeyboardMarkup:
    claim_row = [[kbtn(T(uid, "btn_claim_menu"), "success")]] if can_claim(uid) else []
    return ReplyKeyboardMarkup(
        [
            [kbtn(T(uid, "btn_number"), "danger")],
            *claim_row,
            [kbtn(T(uid, "btn_traffic"), "success"), kbtn(T(uid, "btn_refer"), "success")],
            [kbtn(T(uid, "btn_withdraw"), "primary"), kbtn(T(uid, "btn_history"), "primary")],
            [kbtn(T(uid, "btn_lang"), "success"), kbtn(T(uid, "btn_help"), "success")],
        ],
        resize_keyboard=True, is_persistent=True,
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
    except Exception: return False
    return m.status in ("member", "administrator", "creator") or (m.status == "restricted" and getattr(m, "is_member", False))

async def count_joined(bot, uid: int) -> int:
    results = await asyncio.gather(*[_is_member(bot, c["chat_id"], uid) for c in JOIN_CHANNELS])
    return sum(results)

async def ensure_access(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> bool:
    user = update.effective_user
    if is_banned(user.id):
        await notify_banned(ctx.bot, update.effective_chat.id)
        return False
    if maint()["on"] and not is_admin(user.id):
        await notify_maint(ctx.bot, update.effective_chat.id)
        return False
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
    await ctx.bot.send_message(update.effective_chat.id, T(uid, "gate", bot=BOT_NAME, j=joined, t=len(JOIN_CHANNELS)), reply_markup=gate_markup(uid))
    return False

async def on_verify(q, ctx):
    uid = q.from_user.id
    if is_banned(uid):
        await q.answer(T(uid, "banned"), show_alert=True)
        return
    if maint()["on"] and not is_admin(uid):
        await q.answer(maint_text(uid), show_alert=True)
        return
    total = len(JOIN_CHANNELS)
    joined = await count_joined(ctx.bot, uid)
    if joined == total:
        VERIFIED[uid] = time.time()
        touch_user(q.from_user)
        mark_verified(q.from_user)
        await q.answer("✅")
        try: await q.message.delete()
        except Exception: pass
        await ctx.bot.send_message(q.message.chat_id, T(uid, "verified", bot=BOT_NAME), reply_markup=menu_markup(uid))
    else:
        await q.answer(T(uid, "join_alert", j=joined, t=total), show_alert=True)
        await safe_edit(q, T(uid, "gate", bot=BOT_NAME, j=joined, t=total), gate_markup(uid))

async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    _u = update.effective_user
    if str(_u.id) not in DATA["users"]:
        arg = ctx.args[0] if ctx.args else ""
        ref = arg[4:] if arg.startswith("ref_") else ""
        if ref.isdigit() and ref != str(_u.id) and ref in DATA["users"]:
            PENDING_REF[_u.id] = ref
    if not await ensure_access(update, ctx): return
    uid = update.effective_user.id
    await update.message.reply_text(T(uid, "welcome", bot=BOT_NAME), reply_markup=menu_markup(uid))

# ----------------------------------------------------------------------
# Language / Help / Withdraw
# ----------------------------------------------------------------------
async def show_language(q, ctx):
    uid = q.from_user.id
    await q.edit_message_text(T(uid, "lang_title"), reply_markup=Markup([[ibtn("🇧🇩 বাংলা", cb="lang:bn", style="success"), ibtn("🇬🇧 English", cb="lang:en", style="primary")]]))

async def set_language(q, ctx, lang: str):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid))
    if u is not None and lang in STR:
        u["lang"] = lang
        mark_dirty()
    try: await q.message.delete()
    except Exception: pass
    await ctx.bot.send_message(q.message.chat_id, T(uid, "lang_set"), reply_markup=menu_markup(uid))

async def show_help(q, ctx):
    uid = q.from_user.id
    if not ADMIN_USERNAME:
        await q.edit_message_text(T(uid, "help_none"))
        return
    admin = "@" + ADMIN_USERNAME.lstrip("@")
    await q.edit_message_text(T(uid, "help", admin=admin), reply_markup=Markup([[ibtn(T(uid, "btn_contact"), url=f"https://t.me/{admin[1:]}", style="success")]]))

def balance_of(u: dict) -> float:
    return float(u.get("balance", u.get("earned", 0.0)))

UID_RE = re.compile(r"\d{6,12}")

def user_uid(u) -> str:
    """The user's saved Binance UID, or empty if none / an old 0x wallet."""
    w = str((u or {}).get("wallet", "") or "").strip()
    return w if UID_RE.fullmatch(w) else ""

async def show_withdraw(q, ctx):
    uid = q.from_user.id
    ctx.user_data.pop("await", None)
    ctx.user_data.pop("withdraw_amount", None)
    u = DATA["users"].get(str(uid), {})
    bal = balance_of(u)
    wallet = user_uid(u)
    text = T(uid, "wd_head", bal=f"{bal:.4f}", min=f"{MIN_WITHDRAW:g}")
    if not wallet:
        await q.edit_message_text(text + T(uid, "wd_no_wallet"))
        return
    text += T(uid, "wd_wallet_line", addr=wallet)
    st = wd_settings()
    left = max(0.0, round(st["daily"] - user_wd_today(uid), 4))
    available = round(min(bal, st["max"], left), 4)
    text += T(uid, "wd_limits", max=f"{st['max']:g}", daily=f"{st['daily']:g}", left=f"{left:.2f}")
    text += f"\n\n💵 Available to withdraw: ${available:.4f}"
    if available + 1e-9 < MIN_WITHDRAW:
        await q.edit_message_text(text + T(uid, "wd_low", min=f"{MIN_WITHDRAW:g}"))
        return
    await q.edit_message_text(
        text,
        reply_markup=Markup([[
            ibtn(T(uid, "wd_btn_start"), cb="wd_ok", style="success"),
            ibtn(T(uid, "wd_btn_cancel"), cb="wd_no", style="danger")
        ]])
    )

async def addwallet_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx): return
    ctx.user_data["await"] = "wallet"
    await update.message.reply_text(T(update.effective_user.id, "wallet_ask"))

async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx): return
    uid = update.effective_user.id
    awaiting = ctx.user_data.get("await")

    if awaiting == "withdraw_amount":
        raw = (update.message.text or "").strip().replace(",", "")
        if not re.fullmatch(r"(?:\d+(?:\.\d{1,4})?|\.\d{1,4})", raw):
            await update.message.reply_text(
                "❌ Please enter a valid amount (up to 4 decimal places)." if lang_of(uid) == "en"
                else "❌ সঠিক পরিমাণ লিখুন (সর্বোচ্চ ৪ দশমিক ঘর)।"
            )
            return
        amount = round(float(raw), 4)
        u = DATA["users"].get(str(uid))
        if not u:
            ctx.user_data.pop("await", None)
            await update.message.reply_text("❌ User account not found.")
            return
        st = wd_settings()
        bal = balance_of(u)
        left = max(0.0, round(st["daily"] - user_wd_today(uid), 4))
        maximum = round(min(bal, st["max"], left), 4)
        if amount + 1e-9 < MIN_WITHDRAW:
            await update.message.reply_text(
                f"❌ Minimum withdrawal is ${MIN_WITHDRAW:g}." if lang_of(uid) == "en"
                else f"❌ সর্বনিম্ন উইথড্র ${MIN_WITHDRAW:g}।"
            )
            return
        if amount > maximum + 1e-9:
            await update.message.reply_text(
                f"❌ Amount exceeds your available limit (${maximum:.4f}). Enter a lower amount."
                if lang_of(uid) == "en" else
                f"❌ আপনার সর্বোচ্চ উইথড্র সীমা ${maximum:.4f}। এর চেয়ে কম পরিমাণ লিখুন।"
            )
            return
        ctx.user_data.pop("await", None)
        ctx.user_data["withdraw_amount"] = amount
        addr = user_uid(u)
        if not addr:
            ctx.user_data.pop("withdraw_amount", None)
            await update.message.reply_text(T(uid, "wd_no_wallet").strip())
            return
        await update.message.reply_text(
            T(uid, "wd_confirm", amt=f"{amount:.4f}", addr=addr),
            reply_markup=Markup([[
                ibtn(T(uid, "wd_btn_confirm"), cb="wd_submit", style="success"),
                ibtn(T(uid, "wd_btn_cancel"), cb="wd_no", style="danger")
            ]])
        )
        return

    if awaiting != "wallet": return
    addr = (update.message.text or "").strip()
    if not UID_RE.fullmatch(addr):
        await update.message.reply_text(T(uid, "wallet_bad"))
        return
    ctx.user_data.pop("await", None)
    ctx.user_data["wallet_new"] = addr
    await update.message.reply_text(T(uid, "wallet_confirm", addr=addr), reply_markup=Markup([[ibtn(T(uid, "wd_btn_confirm"), cb="wal_ok", style="success"), ibtn(T(uid, "wd_btn_cancel"), cb="wal_no", style="danger")]]))

async def wallet_confirm(q, ctx):
    uid = q.from_user.id
    addr = ctx.user_data.pop("wallet_new", None)
    u = DATA["users"].get(str(uid))
    if not addr or u is None:
        await q.edit_message_text(T(uid, "wallet_cancelled"))
        return
    u["wallet"] = addr
    mark_dirty()
    await save_data()
    await q.edit_message_text(T(uid, "wallet_added", addr=addr))

async def wallet_cancel(q, ctx):
    ctx.user_data.pop("wallet_new", None)
    ctx.user_data.pop("await", None)
    await q.edit_message_text(T(q.from_user.id, "wallet_cancelled"))

async def wd_confirm(q, ctx):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid))
    addr = user_uid(u)
    if not addr:
        await q.edit_message_text(T(uid, "wd_no_wallet").strip())
        return
    st = wd_settings()
    bal = balance_of(u)
    left = max(0.0, round(st["daily"] - user_wd_today(uid), 4))
    maximum = round(min(bal, st["max"], left), 4)
    if maximum + 1e-9 < MIN_WITHDRAW:
        if bal + 1e-9 >= MIN_WITHDRAW and left + 1e-9 < MIN_WITHDRAW:
            await q.edit_message_text(T(uid, "wd_daily_full", daily=f"{st['daily']:g}"))
        else:
            await q.edit_message_text(T(uid, "wd_low_now", min=f"{MIN_WITHDRAW:g}"))
        return

    ctx.user_data["await"] = "withdraw_amount"
    ctx.user_data.pop("withdraw_amount", None)
    prompt = (
        f"💳 Enter the amount you want to withdraw.\n💰 Available: ${maximum:.4f}\n"
        f"📉 Minimum: ${MIN_WITHDRAW:g}\n\nSend only the amount (example: 2.50)."
        if lang_of(uid) == "en" else
        f"💳 কত টাকা উইথড্র করতে চান লিখুন?\n💰 সর্বোচ্চ: ${maximum:.4f}\n"
        f"📉 সর্বনিম্ন: ${MIN_WITHDRAW:g}\n\nশুধু পরিমাণ লিখুন (যেমন: 2.50)।"
    )
    await q.edit_message_text(prompt)


async def wd_submit(q, ctx):
    uid = q.from_user.id
    amount = ctx.user_data.pop("withdraw_amount", None)
    u = DATA["users"].get(str(uid))
    if amount is None or not u:
        await q.edit_message_text("❌ Withdrawal session expired. Please start again.")
        return
    addr = user_uid(u)
    if not addr:
        await q.edit_message_text(T(uid, "wd_no_wallet").strip())
        return

    # Recheck limits at confirmation time.
    st = wd_settings()
    bal = balance_of(u)
    left = max(0.0, round(st["daily"] - user_wd_today(uid), 4))
    maximum = round(min(bal, st["max"], left), 4)
    if amount + 1e-9 < MIN_WITHDRAW or amount > maximum + 1e-9:
        await q.edit_message_text(
            f"❌ Your available limit changed. Current maximum: ${maximum:.4f}. Please start again."
            if lang_of(uid) == "en" else
            f"❌ আপনার উইথড্র সীমা পরিবর্তিত হয়েছে। এখন সর্বোচ্চ ${maximum:.4f}। আবার শুরু করুন।"
        )
        return

    DATA["wd_seq"] = DATA.get("wd_seq", 0) + 1
    no = DATA["wd_seq"]
    u["balance"] = round(bal - amount, 4)
    key = f"w{no}"
    DATA["withdrawals"][key] = {
        "no": no, "uid": uid, "name": u.get("name", ""), "username": u.get("username", ""),
        "amount": amount, "address": addr, "network": "Binance Pay (UID)", "status": "pending", "created": time.time()}
    auto = auto_ready(uid, u)
    payout_issue = ""
    # Check the actual bot-wallet USDT/BNB balance before promising automatic payout.
    # If it cannot pay now, keep this request pending for manual admin approval.
    if auto:
        try:
            payout_issue = await asyncio.wait_for(asyncio.to_thread(_pay_precheck, amount), 60) or ""
        except Exception as e:
            payout_issue = f"Payout wallet check failed ({type(e).__name__})"
        if payout_issue:
            auto = False
            DATA["withdrawals"][key]["note"] = payout_issue

    mark_dirty()
    await save_data()
    if payout_issue:
        # Show a short processing update first, then send the review-queue confirmation
        # as a separate message so the user sees the two-step status clearly.
        await q.edit_message_text(T(uid, "wd_processing"))
        await asyncio.sleep(1.2)
        try:
            await ctx.bot.send_message(uid, T(uid, "wd_wait_admin", no=no))
        except Exception:
            pass
    else:
        await q.edit_message_text(T(uid, "wd_done_auto" if auto else "wd_done", no=no, amt=f"{amount:.4f}"))
    if ADMIN_CHAT_ID:
        try:
            who = u.get("name", "") + (f" (@{u['username']})" if u.get("username") else "")
            if payout_issue:
                tail = f"⚠️ Automatic payout unavailable; manual admin approval required.\nReason: {payout_issue}"
            else:
                tail = "Send it in Binance: Pay → Send → Binance ID, then press Paid in the admin panel (or Reject)."
            await ctx.bot.send_message(ADMIN_CHAT_ID, f"💳 New withdrawal #{no}\n👤 {esc(who)} · id {uid}\n💵 ${amount:.4f}\n🏦 Binance Pay (UID)\n🆔 UID: <code>{addr}</code>\n\n{esc(tail)}", parse_mode="HTML")
        except Exception: pass
    if auto:
        asyncio.create_task(auto_pay(ctx.bot, key))

async def wd_cancel(q, ctx):
    ctx.user_data.pop("await", None)
    ctx.user_data.pop("withdraw_amount", None)
    await q.edit_message_text(T(q.from_user.id, "wd_cancelled"))

# ----------------------------------------------------------------------
# Get Number
# ----------------------------------------------------------------------
async def show_services(q, ctx):
    uid = q.from_user.id
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    keys = list(services)
    rows = []
    for i in range(0, len(keys), 2):
        rows.append([ibtn(f"{services[k].get('icon', '📩')} {services[k]['name']}", cb=f"svc:{k}", style=services[k].get("style", "primary"), icon_id=services[k].get("emoji_id") or None) for k in keys[i:i + 2]])
    rows.append([ibtn(T(uid, "btn_console"), cb="console", style="success")])
    await q.edit_message_text(T(uid, "select_service"), reply_markup=Markup(rows))

async def service_activity(service_name: str):
    range_hits = {}
    country_hits = {}
    res = await call("GET", "console")
    if code_of(res) == 200:
        for h in (res.get("data") or {}).get("hits", []):
            if str(h.get("sid", "")).lower() != service_name.lower(): continue
            d = re.sub(r"\D", "", str(h.get("range", "")))
            range_hits[d] = range_hits.get(d, 0) + 1
            c = lookup_country(d)
            if c: country_hits[c[0]] = country_hits.get(c[0], 0) + 1
    return range_hits, country_hits

def group_countries(ranges: list, range_hits: dict | None = None) -> dict:
    range_hits = range_hits or {}
    countries = {}
    for r in ranges:
        digits = re.sub(r"\D", "", str(r))
        c = lookup_country(digits)
        if not c: continue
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
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    svc = services.get(svc_key)
    if not svc:
        await show_services(q, ctx)
        return
    nav = [ibtn(T(uid, "btn_refresh"), cb=f"svc:{svc_key}", style="primary"), ibtn(T(uid, "btn_back"), cb="back_svc", style="primary")]
    if IVAS:
        countries, country_hits = ivas_group(await ivas_numbers(), svc["name"])
    else:
        res = await call("GET", "liveaccess")

        services_api = (res.get("data") or {}).get("services", []) if code_of(res) == 200 else []
        entry = next((s for s in services_api if str(s.get("sid", "")).lower() == svc["name"].lower()), None)

        range_hits, country_hits = await service_activity(svc["name"])

        # Merge manual ranges with the provider's ranges
        provider_ranges = entry.get("ranges", []) if entry else []
        manual_ranges = svc.get("ranges", [])
        all_ranges = list(set(provider_ranges + manual_ranges))

        countries = group_countries(all_ranges, range_hits)
    if not countries:
        ctx.user_data["svc_key"] = svc_key
        ctx.user_data["countries"] = {}
        await safe_edit(q, T(uid, "no_numbers", icon=svc.get("icon", "📩"), name=svc["name"]), Markup([nav]))
        return

    ranked = sorted(countries, key=lambda k: (country_hits.get(k, 0), countries[k]["total_ranges"]), reverse=True)
    if not svc.get("all_countries"):
        ranked = ranked[:OTHER_COUNTRIES]
    countries = {k: countries[k] for k in ranked}
    ctx.user_data["svc_key"] = svc_key
    ctx.user_data["countries"] = countries

    hot = ranked[0]
    rest = sorted((k for k in ranked if k != hot), key=lambda k: countries[k]["name"])[:MAX_COUNTRIES]
    buttons = [ibtn(f"{flag_of(i)} {countries[i]['name']} ({i})", cb=f"cty:{i}", style="success") for i in rest]
    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]
    rows.append([ibtn(f"{flag_of(hot)} {countries[hot]['name']} ({hot}) ⚡", cb=f"cty:{hot}", style="success")])
    rows.append(nav)
    await safe_edit(q, T(uid, "select_country", icon=svc.get("icon", "📩"), name=svc["name"]), Markup(rows))

def render_numbers(ctx, uid):
    st = ctx.user_data["num"]
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    svc = services.get(st["svc"]) or {"name": st["svc"], "icon": "📩"}
    country = ctx.user_data["countries"][st["iso"]]
    text = T(uid, "num_screen", flag=flag_of(st["iso"]), iso=st["iso"], icon=svc.get("icon", "📩"), name=svc["name"], rate=f"{OTP_RATE:.3f}", prefix=st["range"])
    rows = []
    for n in st["numbers"]:
        label = f"+{n}" if st["plus"] else n[len(country["dial"]):]
        rows.append([ibtn(label, copy=label, style="success")])
    rows.append([ibtn(T(uid, "btn_country"), cb="back_cty", style="primary"), ibtn(T(uid, "btn_change"), cb="chg", style="primary")])
    rows.append([ibtn(T(uid, "btn_plus"), cb="plus", style="primary"), ibtn(T(uid, "btn_prefix"), cb="pfx", style="primary")])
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
    numbers, out_of_stock, err = [], False, None
    if IVAS:
        rid = rng
        numbers = await ivas_pick(rng)
        out_of_stock = not numbers
    else:
        rid = re.sub(r"[^0-9]", "", rng)
        results = await asyncio.gather(*[call("POST", "getnum", {"rid": rid}) for _ in range(NUMBERS_PER_TAP)])
        for r in results:
            if code_of(r) == 200 and r.get("data"):
                numbers.append(r["data"]["no_plus_number"])
            elif code_of(r) == 2946:
                out_of_stock = True
            else:
                err = r.get("message")
    if not numbers:
        msg = T(uid, "out_of_stock") if out_of_stock else T(uid, "error", msg=err)
        await safe_edit(q, msg, Markup([[ibtn(T(uid, "btn_change"), cb="chg", style="primary"), ibtn(T(uid, "btn_country"), cb="back_cty", style="primary")]]))
        ctx.user_data["num"] = {"svc": svc_key, "iso": iso, "ri": ri, "range": rid, "numbers": [], "plus": True}
        return

    chat_id = q.message.chat_id
    now = time.time()
    for n in numbers:
        OWNERS[n] = {"chat_id": chat_id, "svc": svc_key, "range": rid, "ts": now}
    mark_dirty()
    plus = (ctx.user_data.get("num") or {}).get("plus", True)
    ctx.user_data["num"] = {"svc": svc_key, "iso": iso, "ri": ri, "range": rid, "numbers": numbers, "plus": plus}
    text, markup = render_numbers(ctx, uid)
    await safe_edit(q, text, markup)

# ----------------------------------------------------------------------
# Live console + history
# ----------------------------------------------------------------------
async def show_console(q, ctx):
    uid = q.from_user.id
    back = [ibtn(T(uid, "btn_refresh"), cb="console", style="primary"), ibtn(T(uid, "btn_back2"), cb="back_svc", style="primary")]
    if IVAS:
        hits = [{"sid": it.get("sid") or "SMS", "range": it.get("range_name") or "", "time": it["time"], "message": it["message"]}
                for it in reversed(IVAS_MSGS["rows"])][:CONSOLE_ROWS]
    else:
        res = await call("GET", "console")
        if code_of(res) != 200:
            await safe_edit(q, T(uid, "error", msg=res.get("message")), Markup([back]))
            return
        hits = (res.get("data") or {}).get("hits", [])[:CONSOLE_ROWS]
    ctx.user_data["console"] = hits
    if not hits:
        text = T(uid, "console_empty")
    else:
        lines = [f"{h.get('sid', '?')} · {h.get('range', '?')} · {ago(h.get('time', 0))}\n   {hide_numbers(str(h.get('message', '')))[:120]}" for h in hits]
        text = T(uid, "console_title") + "\n\n" + "\n\n".join(lines)
    rows, seen = [], set()
    for i, h in enumerate(hits):
        key = (h.get("sid"), h.get("range"))
        if IVAS or key in seen or len(rows) >= CONSOLE_BUTTONS: continue
        seen.add(key)
        rows.append([ibtn(f"⚡ {h.get('sid', '?')} {h.get('range', '?')}", cb=f"go:{i}", style="success")])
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
    ctx.user_data["countries"] = {iso: {"name": name, "dial": dial, "ranges": [str(h.get("range", "")).upper()], "total_ranges": 1}}
    await show_numbers(q, ctx, iso, 0)

async def show_history(q, ctx):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid), {})
    head = T(uid, "history_head", id=uid, name=u.get("name") or q.from_user.full_name, n=u.get("otps", 0), bal=f"{balance_of(u):.4f}", wallet=user_uid(u) or T(uid, "wallet_none"), refs=int(u.get("refs", 0)))
    rows = HISTORY.get(q.message.chat_id, [])[-10:][::-1]
    if not rows:
        await q.edit_message_text(head + T(uid, "history_none"))
        return
    lines = [f"{r['flag']} {r['svc']} {r['number']}\n   🔑 {r['code']} · {ago(int(r['time'] * 1000))}" for r in rows]
    await q.edit_message_text(head + "\n\n".join(lines))

# ----------------------------------------------------------------------
# iVAS SMS provider (rate limit: 10 requests / minute for the whole account)
# ----------------------------------------------------------------------
IVAS_POOL: dict = {"t": 0.0, "rows": []}   # numbers assigned to the account
IVAS_MSGS: dict = {"t": 0.0, "rows": []}   # recent messages (oldest first)
_IVAS_LOCK = asyncio.Lock()
_IVAS_STAMPS: list[float] = []

async def ivas_get(path: str, params: dict | None = None):
    """GET one endpoint. Own limiter keeps us under the provider's per-minute cap. Returns JSON or None."""
    async with _IVAS_LOCK:
        now = time.time()
        _IVAS_STAMPS[:] = [t for t in _IVAS_STAMPS if now - t < 60]
        if len(_IVAS_STAMPS) >= IVAS_MAX_PER_MIN:
            await asyncio.sleep(max(0.0, 60 - (now - _IVAS_STAMPS[0])) + 0.3)
        _IVAS_STAMPS.append(time.time())
    try:
        async with httpx.AsyncClient(timeout=20) as client:
            r = await client.get(f"{BASE_URL}/{path}", params=params,
                                 headers={"Authorization": f"Bearer {API_KEY}", "Accept": "application/json"})
        if r.status_code == 429:
            await asyncio.sleep(min(int(r.headers.get("Retry-After", "30") or 30), 90))
            return None
        if r.status_code != 200:
            print("ivas error:", path, r.status_code, r.text[:120])
            return None
        j = r.json()
        return j if j.get("success") else None
    except Exception as e:
        print("ivas request failed:", type(e).__name__)
        return None

def _iso_ms(s) -> int:
    try:
        return int(datetime.fromisoformat(str(s).replace("Z", "+00:00")).timestamp() * 1000)
    except Exception:
        return 0

async def ivas_numbers(force: bool = False) -> list:
    """All numbers on the account: [{"number": "2588...", "range_name": "MOZAMBIQUE 2950"}]"""
    if not force and IVAS_POOL["rows"] and time.time() - IVAS_POOL["t"] < IVAS_POOL_TTL:
        return IVAS_POOL["rows"]
    rows, page = [], 1
    while page <= 10:
        res = await ivas_get("numbers", {"per_page": 100, "page": page})
        if res is None:
            break
        for n in res.get("data") or []:
            num = re.sub(r"\D", "", str(n.get("number", "")))
            if num:
                rows.append({"number": num, "range_name": str(n.get("range_name") or "")})
        if page >= ((res.get("pagination") or {}).get("last_page") or page):
            break
        page += 1
    if rows:
        IVAS_POOL.update(t=time.time(), rows=rows)
    return IVAS_POOL["rows"]

async def ivas_collect():
    """Latest delivered messages as feed items (oldest first). None on failure."""
    start = time.strftime("%Y-%m-%d", time.gmtime(time.time() - 86400))
    res = await ivas_get("messages", {"per_page": 200, "start_date": start})
    if res is None:
        return None
    items = []
    for m in res.get("data") or []:
        ms = _iso_ms(m.get("received_at"))
        number = re.sub(r"\D", "", str(m.get("number", "")))
        message = str(m.get("message", ""))
        items.append({"key": f"{ms}|{number}|{message}", "time": ms, "number": number, "message": message,
                      "range": None, "range_name": str(m.get("range_name") or ""), "sid": m.get("source")})
    items.sort(key=lambda i: i["time"])
    IVAS_MSGS["rows"] = items[-200:]
    IVAS_MSGS["t"] = time.time()
    return items

def ivas_group(pool: list, service_name: str):
    """Group the account's numbers by country. Returns (countries, country_hits)."""
    hits_range, country_hits = {}, {}
    for it in IVAS_MSGS["rows"]:
        if str(it.get("sid") or "").lower() != service_name.lower():
            continue
        hits_range[it["range_name"]] = hits_range.get(it["range_name"], 0) + 1
        c = lookup_country(it["number"])
        if c: country_hits[c[0]] = country_hits.get(c[0], 0) + 1
    tmp = {}
    for row in pool:
        c = lookup_country(row["number"])
        if not c: continue
        iso, name, dial = c
        e = tmp.setdefault(iso, {"name": name, "dial": dial, "ranges": {}})
        e["ranges"][row["range_name"]] = e["ranges"].get(row["range_name"], 0) + 1
    countries = {}
    for iso, e in tmp.items():
        names = sorted(e["ranges"], key=lambda r: (-hits_range.get(r, 0), -e["ranges"][r]))
        countries[iso] = {"name": e["name"], "dial": e["dial"], "ranges": names[:MAX_RANGES],
                          "total_ranges": len(names), "stock": sum(e["ranges"].values())}
    return countries, country_hits

async def ivas_pick(range_name: str) -> list:
    """Pick NUMBERS_PER_TAP numbers of a range, free ones first, longest-idle ones if the range is busy."""
    pool = await ivas_numbers()
    mine = [r["number"] for r in pool if r["range_name"] == range_name]
    free = [n for n in mine if n not in OWNERS]
    random.shuffle(free)
    picked = free[:NUMBERS_PER_TAP]
    if len(picked) < NUMBERS_PER_TAP:
        busy = sorted((n for n in mine if n in OWNERS), key=lambda n: OWNERS[n].get("ts", 0))
        picked += busy[:NUMBERS_PER_TAP - len(picked)]
    return picked

# ----------------------------------------------------------------------
# OTP delivery
# ----------------------------------------------------------------------
async def collect_feed():
    if IVAS:
        items = await ivas_collect()
        return (items or []), items is not None, True
    items, keys = [], set()
    # own OTPs + console are fetched at the same time (faster cycle)
    own, res_console = await asyncio.gather(fetch_otps(), call("GET", "console"))
    own_ok = own is not None
    for o in own or []:
        key = f"{o.get('time')}|{o.get('message')}"
        if key in keys: continue
        keys.add(key)
        items.append({"key": key, "time": o.get("time", 0), "number": str(o.get("number", "")), "message": str(o.get("message", "")), "range": None, "sid": None})

    console_ok = False
    if True:  # console feed also powers the Traffic page
        res = res_console
        console_ok = code_of(res) == 200
        if console_ok:
            for h in (res.get("data") or {}).get("hits", []):
                key = f"{h.get('time')}|{h.get('message')}"
                if key in keys: continue
                keys.add(key)
                items.append({"key": key, "time": h.get("time", 0), "number": None, "message": str(h.get("message", "")), "range": h.get("range"), "sid": h.get("sid")})

    items.sort(key=lambda i: i["time"])
    return items, own_ok, console_ok

def describe(it: dict, owner):
    number = it.get("number")
    raw_range = str(it.get("range") or "")
    digits = number or re.sub(r"\D", "", raw_range)
    country = lookup_country(digits)
    iso = country[0] if country else "??"
    key = (owner or {}).get("svc") or detect_service(it.get("sid"), it["message"])
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    if key in services:
        icon, name = services[key].get("icon", "📩"), services[key]["name"]
    else:
        icon, name = "📩", str(it.get("sid") or "SMS")
    return {"number": number, "raw_range": raw_range, "digits": digits, "iso": iso, "flag": flag_of(iso) if country else "🌐", "icon": icon, "name": name}

def build_channel_post(it: dict, owner):
    d = describe(it, owner)
    number = d["number"]
    shown = f"+{mask_number(number)}" if number else d["raw_range"].upper()
    prefix = (owner or {}).get("range") or re.sub(r"\D", "", d["raw_range"]) or d["digits"][:6]
    msg = it["message"]

    text = (f"{d['flag']} #{d['iso']} {d['icon']} {html.escape(d['name'])} {html.escape(shown)} | {detect_lang(msg)}\n"
            f"<blockquote>{html.escape(hide_numbers(msg))}</blockquote>\n"
            f"<blockquote># Prefix: {html.escape(prefix)}</blockquote>")

    rows = []
    code = extract_code(msg)
    if code: rows.append([ibtn(f"{d['icon']} {code}", copy=code, style="success")])
    links = []
    if CHANNEL_URL: links.append(ibtn("📢 Channel", url=CHANNEL_URL, style="primary"))
    if BOT_URL: links.append(ibtn("🤖 Bot Link", url=BOT_URL, style="success"))
    if links: rows.append(links)
    return text, Markup(rows) if rows else None

def enqueue_channel(post):
    if CHANNEL_Q.full():
        try: CHANNEL_Q.get_nowait()
        except asyncio.QueueEmpty: pass
    CHANNEL_Q.put_nowait(post)

async def deliver_to_owner(bot, owner: dict, it: dict):
    number, msg = it["number"], it["message"]
    c = lookup_country(number)
    flag = flag_of(c[0]) if c else "🌐"
    country = c[1] if c else "Unknown"
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    svc = services.get(owner["svc"]) or {"name": owner["svc"], "icon": "📩"}
    code = extract_code(msg)

    chat_id = owner["chat_id"]
    u = DATA["users"].get(str(chat_id)) or {}
    bal = balance_of(u)

    head = (f"{svc.get('icon', '📩')} {svc['name'].upper()} Received.\n"
            f"{flag} {country}\n"
            f"📞 +{number}\n"
            f"💰 Earned: +${OTP_RATE:.4f}\n"
            f"👛 Balance: ${bal:.4f}")
    if code:
        text, markup = head, Markup([[ibtn(code, copy=code, style="success")]])
    else:
        text, markup = f"{head}\n\n{msg}", None
    await bot.send_message(chat_id, text, reply_markup=markup)

    rows = HISTORY.setdefault(chat_id, [])
    rows.append({"time": time.time(), "flag": flag, "svc": svc["name"], "number": number, "code": code or msg[:30]})
    del rows[:-30]
    DATA["history"][str(chat_id)] = rows
    mark_dirty()

async def handle_new_otp(bot, it: dict):
    owner = OWNERS.get(it["number"]) if it.get("number") else None
    if owner and is_banned(owner.get("chat_id")): owner = None      # banned users get no inbox OTP and no earning
    if it.get("number"): record_otp(it, owner)
    if CHANNEL_ID: enqueue_channel(build_channel_post(it, owner))   # queued instantly, sent in the background
    if owner:
        try: await deliver_to_owner(bot, owner, it)                  # inbox goes out right away
        except Exception as e: print("deliver failed:", owner.get("chat_id"), type(e).__name__, e)
    add_traffic(it, owner)

async def feed_loop(bot):
    seen: set[str] = set()
    first = True
    while True:
        try:
            items, own_ok, console_ok = await collect_feed()
            if first:
                if own_ok and (console_ok or not CHANNEL_ID):
                    last = DATA.get("last_time", 0)
                    catch_up = [i for i in items if i["number"] and last and i["time"] > last]
                    seen.update(i["key"] for i in items)
                    first = False
                    for i in items:
                        add_traffic(i)
                    for it in catch_up: await handle_new_otp(bot, it)
            else:
                fresh = [i for i in items if i["key"] not in seen]
                seen.update(i["key"] for i in items)
                if len(seen) > 3000: seen = {i["key"] for i in items}
                # users' own OTPs first, and all of them at the same time (inbox before channel)
                fresh.sort(key=lambda i: 0 if (i.get("number") and i["number"] in OWNERS) else 1)
                await asyncio.gather(*[handle_new_otp(bot, it) for it in fresh], return_exceptions=True)
            cutoff = time.time() - OWNER_TTL
            stale = [n for n, o in OWNERS.items() if o["ts"] < cutoff]
            for n in stale: OWNERS.pop(n, None)
            if stale: mark_dirty()
        except Exception as e: print("feed loop error:", type(e).__name__, e)
        await asyncio.sleep(FEED_EVERY)

async def channel_sender(bot):
    while True:
        text, markup = await CHANNEL_Q.get()
        for attempt in range(2):
            try:
                await bot.send_message(CHANNEL_ID, text, reply_markup=markup, parse_mode="HTML")
                break
            except RetryAfter as e: await asyncio.sleep(e.retry_after + 1)
            except Exception: break
        await asyncio.sleep(CHANNEL_GAP)

# ----------------------------------------------------------------------
# Firebase
# ----------------------------------------------------------------------
def mark_dirty():
    global DIRTY
    DIRTY = True

def _fb_url() -> str:
    return f"{FIREBASE_DB_URL.rstrip('/')}/{FIREBASE_PATH}.json"

_fb_token_cache = {"token": None, "expiry": 0.0}

def _fb_token_blocking() -> str | None:
    if not FIREBASE_SECRET: return None
    now = time.time()
    if _fb_token_cache["token"] and _fb_token_cache["expiry"] > now + 60:
        return _fb_token_cache["token"]
    scopes = ["https://www.googleapis.com/auth/firebase.database", "https://www.googleapis.com/auth/userinfo.email"]
    if FIREBASE_SECRET.strip().startswith("{"):
        info = json.loads(FIREBASE_SECRET)
        creds = service_account.Credentials.from_service_account_info(info, scopes=scopes)
    else:
        creds = service_account.Credentials.from_service_account_file(FIREBASE_SECRET, scopes=scopes)
    creds.refresh(GoogleRequest())
    _fb_token_cache["token"] = creds.token
    _fb_token_cache["expiry"] = now + 3500
    return creds.token

async def _fb_params():
    if not FIREBASE_SECRET: return None
    try:
        tok = await asyncio.to_thread(_fb_token_blocking)
    except Exception as e:
        print("Firebase token error:", type(e).__name__)
        return None
    return {"access_token": tok} if tok else None

def _normalize():
    for k in ("users", "days", "services", "countries", "withdrawals", "history", "manual_services"):
        if not isinstance(DATA.get(k), dict): DATA[k] = {}
    if not isinstance(DATA.get("totals"), dict): DATA["totals"] = {}
    DATA["totals"].setdefault("otps", 0)
    DATA["totals"].setdefault("earned", 0.0)
    rec = DATA.get("recent")
    if isinstance(rec, dict): rec = [rec[k] for k in sorted(rec, key=lambda x: int(x) if str(x).isdigit() else 0)]
    DATA["recent"] = [r for r in (rec or []) if isinstance(r, dict)]
    DATA.setdefault("last_time", 0)
    DATA.setdefault("wd_seq", 0)
    DATA["owners"] = OWNERS

    # If manual_services is empty in DB, populate default
    if not DATA["manual_services"]:
        DATA["manual_services"] = DEFAULT_SERVICES

    seeded = DATA.get("seeded_services")
    if isinstance(seeded, dict): seeded = list(seeded.values())
    if not isinstance(seeded, list): seeded = []
    for k in SEED_NEW:
        if k not in seeded:
            if k in DEFAULT_SERVICES:
                DATA["manual_services"].setdefault(k, dict(DEFAULT_SERVICES[k]))
            seeded.append(k)
            mark_dirty()
    DATA["seeded_services"] = seeded

    HISTORY.clear()
    for uid, rows in DATA["history"].items():
        if isinstance(rows, dict): rows = [rows[k] for k in sorted(rows, key=lambda x: int(x) if str(x).isdigit() else 0)]
        if isinstance(rows, list):
            try: HISTORY[int(uid)] = [r for r in rows if isinstance(r, dict)]
            except (ValueError, TypeError): continue

async def load_data():
    if not FIREBASE_DB_URL:
        print("WARNING: FIREBASE_DB_URL not set. Memory only.")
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
                if isinstance(owners, dict): OWNERS.update(owners)
            _normalize()
            print("Firebase data loaded.")
            return
        except Exception as e:
            last_err = f"{type(e).__name__} {getattr(getattr(e, 'response', None), 'status_code', '')}"
            await asyncio.sleep(3)
    raise RuntimeError(f"Could not load data from Firebase ({last_err}).")

async def save_data():
    global DIRTY
    if not FIREBASE_DB_URL:
        DIRTY = False
        return
    DATA["history"] = {str(k): v for k, v in HISTORY.items()}
    body = json.dumps(DATA)
    DIRTY = False
    try:
        async with httpx.AsyncClient(timeout=20) as c:
            r = await c.put(_fb_url(), params=await _fb_params(), content=body, headers={"Content-Type": "application/json"})
            r.raise_for_status()
    except Exception as e:
        DIRTY = True
        print("Firebase save failed:", type(e).__name__, getattr(getattr(e, "response", None), "status_code", ""))

async def saver():
    while True:
        await asyncio.sleep(SAVE_EVERY)
        if DIRTY: await save_data()

def touch_user(user):
    uid = str(user.id)
    name = user.full_name or ""
    uname = user.username or ""
    u = DATA["users"].get(uid)
    if u is None:
        DATA["users"][uid] = {"name": name, "username": uname, "joined": time.time(), "verified": False, "otps": 0, "earned": 0.0, "balance": 0.0, "lang": "en", "wallet": "", "ref_by": PENDING_REF.pop(user.id, ""), "refs": 0, "refs_used": 0}
        mark_dirty()
    elif u.get("name") != name or u.get("username", "") != uname:
        u["name"], u["username"] = name, uname
        mark_dirty()

def mark_verified(user):
    u = DATA["users"].get(str(user.id))
    if u is not None and not u.get("verified"):
        u["verified"] = True
        mark_dirty()
        credit_referral(u)

def record_otp(it: dict, owner):
    d = describe(it, owner)
    now = time.time()
    day = day_str(now)
    T_ = DATA["totals"]
    T_["otps"] += 1
    T_["earned"] = round(T_["earned"] + OTP_RATE, 4)
    row = DATA["days"].setdefault(day, {"otps": 0, "earned": 0.0})
    row["otps"] += 1
    row["earned"] = round(row["earned"] + OTP_RATE, 4)
    for k in sorted(DATA["days"])[:-60]: del DATA["days"][k]
    sk = fb_key(d["name"])
    DATA["services"][sk] = DATA["services"].get(sk, 0) + 1
    ck = fb_key(d["iso"])
    DATA["countries"][ck] = DATA["countries"].get(ck, 0) + 1
    u = DATA["users"].get(str(owner["chat_id"])) if owner else None
    if u is not None:
        u["otps"] = u.get("otps", 0) + 1
        u["earned"] = round(u.get("earned", 0) + OTP_RATE, 4)
        u["balance"] = round(balance_of(u) + OTP_RATE, 4)
    DATA["recent"].append({"t": now, "svc": d["name"], "iso": d["iso"], "number": mask_number(d["number"]), "user": (u or {}).get("name", "-"), "msg": it["message"], "sid": it.get("sid", ""), "range": d["raw_range"]})
    del DATA["recent"][:-100]
    DATA["last_time"] = max(DATA.get("last_time", 0), it.get("time", 0) or 0)
    mark_dirty()

# ======================================================================
# BROADCAST (manual posts from the admin panel)
# ======================================================================
BROADCASTS: list[dict] = []   # newest first, memory only
BC_BIG_LIMIT = 1024           # Telegram photo caption limit

def broadcast_channels() -> list:
    ids = []
    if CHANNEL_ID:
        ids.append(CHANNEL_ID)
    for c in JOIN_CHANNELS:
        cid = c.get("chat_id")
        if cid is not None and str(cid) not in [str(i) for i in ids]:
            ids.append(cid)
    return ids

def _clean(s) -> str:
    return str(s or "").replace("\r\n", "\n").replace("\r", "\n").strip()

def parse_buttons(raw: str) -> list:
    """Each line: Label | https://link  -> one button row."""
    rows = []
    for line in _clean(raw).split("\n"):
        if "|" not in line:
            continue
        label, _, url = line.partition("|")
        label, url = label.strip(), url.strip()
        if label and url.startswith(("http://", "https://", "tg://")):
            rows.append([ibtn(label, url=url, style="primary")])
    return rows

def build_broadcast(form: dict, photo: bytes | None) -> dict:
    kind = form.get("kind", "text")
    title = _clean(form.get("title"))
    body = _clean(form.get("body"))
    note = _clean(form.get("note"))
    rows = []

    if kind == "stock":
        country = _clean(form.get("country")) or "Unknown"
        service = _clean(form.get("service")) or "Unknown"
        qty = _clean(form.get("qty")) or "0"
        iso = iso_by_name(country)
        flag = flag_of(iso) if iso else "🌐"
        icon = "📩"
        for s in DATA.get("manual_services", DEFAULT_SERVICES).values():
            if s["name"].lower() == service.lower():
                icon = s.get("icon", "📩")
                break
        text = ("🔔 <b>NEW STOCK ADDED</b>\n\n"
                f"<blockquote>🌐 <b>COUNTRY</b> : {flag} {esc(country.upper())}\n"
                f"📱 <b>SERVICE</b> : {icon} {esc(service.upper())}\n"
                f"📈 <b>QUANTITY</b> : {esc(qty)}</blockquote>")
        if BOT_URL:
            rows.append([ibtn(f"{flag} NUMBER BOT", url=BOT_URL, style="primary")])
        photo = None
    else:
        parts = []
        if title: parts.append(f"<b>{esc(title)}</b>")
        if body: parts.append(body)          # admin may use <b> <i> <a href> <code>
        if note: parts.append(f"<blockquote><b># Note :</b> {esc(note)}</blockquote>")
        text = "\n".join(parts)
        if form.get("bot_btn") and BOT_URL:
            rows.append([ibtn("🤖 Bot Link", url=BOT_URL, style="success")])
        if form.get("chan_btn") and CHANNEL_URL:
            rows.append([ibtn("📢 Channel", url=CHANNEL_URL, style="primary")])

    rows += parse_buttons(form.get("buttons", ""))
    return {"text": text, "photo": photo, "markup": Markup(rows) if rows else None}

async def send_post(bot, chat_id, post: dict):
    text, photo, markup = post["text"], post["photo"], post["markup"]

    async def _send(parse_mode):
        if photo and len(text) <= BC_BIG_LIMIT:
            return await bot.send_photo(chat_id, photo=photo, caption=text or None, parse_mode=parse_mode, reply_markup=markup)
        if photo:  # caption too long: photo first, text below
            await bot.send_photo(chat_id, photo=photo)
        return await bot.send_message(chat_id, text or "—", parse_mode=parse_mode, reply_markup=markup)

    for attempt in range(3):
        try:
            try:
                await _send("HTML")
            except BadRequest as e:
                if "parse entities" in str(e).lower():
                    await _send(None)   # bad HTML typed by admin: send as plain text
                else:
                    raise
            return True
        except RetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)
        except Exception:
            return False
    return False

async def run_broadcast(bot, post: dict, chats: list, job: dict):
    for cid in chats:
        ok = await send_post(bot, cid, post)
        job["sent" if ok else "failed"] += 1
        await asyncio.sleep(0.06)
    job["status"] = "done"

# ======================================================================
# ADMIN WEB PANEL (login + sidebar, light modern UI)
# ======================================================================
esc = html.escape
COOKIE = "mx_sess"

def fmt_time(ts: float, fmt: str = "%H:%M:%S") -> str:
    return time.strftime(fmt, time.gmtime(ts + TZ_OFFSET * 3600))

WEB_CSS = """
<style>
:root{--bg:#080d19;--bg2:#0d1425;--card:#111b2e;--card2:#15223a;--border:#24334d;--text:#edf4ff;--muted:#91a2bd;--green:#39e6c1;--green-d:#082c2a;--blue:#69a7ff;--red:#ff6b81;--amber:#ffc66e;--side:268px;--r:18px;--shadow:0 14px 38px rgba(0,0,0,.20)}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;background:radial-gradient(900px 520px at 92% -8%,rgba(82,111,255,.13),transparent 62%),radial-gradient(760px 460px at 2% 4%,rgba(57,230,193,.08),transparent 60%),var(--bg);color:var(--text);font:14px/1.55 Inter,ui-sans-serif,system-ui,-apple-system,Segoe UI,sans-serif;letter-spacing:.05px}
a{color:inherit;text-decoration:none}
button,input,select,textarea{font:inherit}
.mono{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}
.sidebar{position:fixed;inset:0 auto 0 0;width:var(--side);background:rgba(12,19,34,.96);border-right:1px solid var(--border);padding:22px 15px;overflow-y:auto;z-index:50;transition:transform .25s;backdrop-filter:blur(18px)}
.logo{display:flex;align-items:center;gap:12px;padding:4px 10px 25px}
.logo i{width:44px;height:44px;border-radius:15px;background:linear-gradient(145deg,#36e7c0,#4b86ff 58%,#8c6bff);display:grid;place-items:center;color:#06121d;font:900 20px sans-serif;font-style:normal;box-shadow:0 8px 26px rgba(57,230,193,.2)}
.logo b{font-size:19px;letter-spacing:-.65px;color:#f4f8ff}
.grp{font-size:10px;color:#71839f;padding:17px 12px 7px;text-transform:uppercase;letter-spacing:1.5px;font-weight:800}
.nav a{display:flex;align-items:center;gap:13px;padding:11px 13px;border:1px solid transparent;border-radius:13px;color:#aab9d0;margin:3px 0;transition:background .18s,border-color .18s,color .18s}
.nav a span.ic{width:23px;text-align:center;font-size:17px;filter:saturate(.85)}
.nav a:hover{background:#17243a;border-color:#263956;color:#fff}
.nav a.on{background:linear-gradient(100deg,rgba(57,230,193,.17),rgba(105,167,255,.12));border-color:rgba(57,230,193,.28);color:#eafffb;font-weight:750;box-shadow:inset 3px 0 0 var(--green)}
.nav a em{margin-left:auto;background:var(--red);color:#180810;border-radius:20px;padding:1px 8px;font-size:11px;font-style:normal;font-weight:900}
.main{margin-left:var(--side);min-height:100vh}
.top{display:flex;align-items:center;gap:13px;padding:16px 30px;background:rgba(8,13,25,.78);backdrop-filter:blur(18px);border-bottom:1px solid rgba(65,87,122,.35);position:sticky;top:0;z-index:40}
.top h1{margin:0;font-size:18px;font-weight:750;letter-spacing:-.35px}
.top .sp{flex:1}
.burger{display:none;background:#142039;border:1px solid var(--border);color:var(--text);border-radius:11px;font-size:19px;padding:5px 11px;cursor:pointer}
.pill{background:rgba(57,230,193,.12);border:1px solid rgba(57,230,193,.22);color:#75f1d8;border-radius:30px;padding:6px 12px;font-size:11px;font-weight:800;letter-spacing:.4px}.pill.off{background:rgba(255,107,129,.12);border-color:rgba(255,107,129,.25);color:#ff9aaa}
.wrap{padding:26px 30px;max-width:1500px;margin:0 auto}
.overlay{display:none;position:fixed;inset:0;background:rgba(0,0,0,.62);z-index:45;backdrop-filter:blur(3px)}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(175px,1fr));gap:14px;margin-bottom:22px}
.card{background:linear-gradient(145deg,rgba(20,32,53,.98),rgba(15,25,43,.98));border:1px solid var(--border);border-radius:var(--r);padding:19px;box-shadow:var(--shadow)}
.stat{position:relative;overflow:hidden;min-height:105px;transition:transform .18s,border-color .18s}.stat:hover{transform:translateY(-2px);border-color:#3c587e}.stat:after{content:"";position:absolute;width:110px;height:110px;border-radius:50%;right:-45px;top:-56px;background:rgba(105,167,255,.08)}
.stat .k{color:var(--muted);font-size:10px;text-transform:uppercase;letter-spacing:1.1px;font-weight:800}
.stat .v{font-size:25px;font-weight:850;margin-top:7px;letter-spacing:-.8px;color:#f4f8ff;overflow-wrap:anywhere}
.stat.g{background:linear-gradient(135deg,rgba(21,74,72,.65),rgba(17,27,46,.98));border-color:rgba(57,230,193,.24)}
.stat.g .v{color:#76f2d9}
h2{margin:0 0 14px;font-size:20px;letter-spacing:-.45px}h3{margin:0 0 13px;font-size:14px;letter-spacing:.1px;color:#e8f0ff}
.cols{display:grid;grid-template-columns:2fr 1fr;gap:16px;margin-bottom:22px}
.bars{display:flex;align-items:flex-end;gap:10px;height:170px;padding-top:10px}.bars div{flex:1;text-align:center;font-size:10px;color:var(--muted);display:flex;flex-direction:column;justify-content:flex-end;height:100%;gap:5px}.bars i{display:block;background:linear-gradient(180deg,#55f0cf,#3987ff);border-radius:8px 8px 3px 3px;min-height:3px;box-shadow:0 0 16px rgba(57,230,193,.12)}.bars b{color:var(--text);font-size:11px}
.rank{display:flex;flex-direction:column;gap:12px}.rank .row{font-size:12px}.rank .row .t{display:flex;justify-content:space-between;margin-bottom:5px;color:#b9c7dc}.rank .row .t b{color:#f2f7ff}.rank .row .b{height:7px;background:#202e46;border-radius:8px;overflow:hidden}.rank .row .b i{display:block;height:100%;background:linear-gradient(90deg,var(--green),var(--blue));border-radius:8px}
.tablebox{overflow-x:auto;background:rgba(16,26,44,.92);border:1px solid var(--border);border-radius:16px;box-shadow:var(--shadow)}
table{width:100%;border-collapse:collapse;min-width:640px}th,td{padding:13px 15px;text-align:left;border-bottom:1px solid rgba(45,63,91,.72);font-size:13px;vertical-align:middle}th{color:#8fa2bf;font-size:10px;text-transform:uppercase;letter-spacing:1px;background:#101a2c;font-weight:850}td{color:#dce7f8}tbody tr:hover,tr:hover td{background:rgba(105,167,255,.045)}tr:last-child td{border-bottom:none}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:6px;padding:9px 15px;border-radius:11px;font-weight:750;border:1px solid #2b3c59;cursor:pointer;font-size:12px;background:#1a2942;color:#dce9ff;transition:transform .15s,filter .15s,border-color .15s}.btn:hover{filter:brightness(1.13);transform:translateY(-1px);border-color:#52719e}.btn.ok{background:linear-gradient(135deg,#49e8c5,#8af0d9);border-color:transparent;color:#06241f}.btn.no{background:rgba(255,107,129,.14);border-color:rgba(255,107,129,.25);color:#ff9aaa}.btn.sm{padding:6px 10px;font-size:11px}
.badge{padding:4px 10px;border-radius:30px;font-size:10px;font-weight:850;text-transform:uppercase;letter-spacing:.5px;border:1px solid transparent}.b-pending{background:rgba(255,198,110,.13);border-color:rgba(255,198,110,.2);color:#ffd18a}.b-paid{background:rgba(57,230,193,.12);border-color:rgba(57,230,193,.2);color:#72efd5}.b-rejected{background:rgba(255,107,129,.12);border-color:rgba(255,107,129,.2);color:#ff9aaa}.b-sending{background:rgba(105,167,255,.13);border-color:rgba(105,167,255,.2);color:#9dc4ff}.b-failed{background:rgba(255,107,129,.12);border-color:rgba(255,107,129,.2);color:#ff9aaa}
.tabs{display:flex;gap:8px;margin-bottom:15px;flex-wrap:wrap}.tabs a{padding:7px 13px;border-radius:30px;background:#111d31;border:1px solid var(--border);font-size:11px;font-weight:750;color:#aebdd3}.tabs a:hover{border-color:#55749f;color:#fff}.tabs a.on{background:rgba(57,230,193,.14);border-color:rgba(57,230,193,.35);color:#7df2da}
input[type=text],input[type=password],input[type=file],select,textarea{width:100%;padding:11px 13px;border:1px solid #2b3d5a;border-radius:11px;background:#0c1628;font:inherit;color:var(--text);outline:none}input::placeholder,textarea::placeholder{color:#657895}textarea{resize:vertical}input:focus,select:focus,textarea:focus{border-color:var(--green);box-shadow:0 0 0 3px rgba(57,230,193,.10)}
label.f{display:block;font-size:12px;font-weight:750;margin:0 0 6px;color:#bdcbe0}.fg{margin-bottom:14px}.row2{display:grid;grid-template-columns:1fr 1fr;gap:14px}.chk{display:flex;gap:12px;flex-wrap:wrap;margin:7px 0 16px}.chk label{display:flex;align-items:center;gap:8px;font-size:12px;background:#17243a;border:1px solid var(--border);padding:9px 13px;border-radius:11px;cursor:pointer;color:#c8d5e8}.chk input{accent-color:var(--green)}
.muted{color:var(--muted)}.hint{font-size:11px;color:var(--muted);margin-top:5px}.prog{height:8px;background:#24334d;border-radius:8px;overflow:hidden;min-width:90px}.prog i{display:block;height:100%;background:linear-gradient(90deg,var(--green),var(--blue));border-radius:8px}
/* Live console */
.console{background:#101a2c;border:1px solid var(--border);border-radius:20px;overflow:hidden;box-shadow:var(--shadow);max-width:900px}.c-head{display:flex;justify-content:space-between;align-items:center;padding:18px 20px 8px}.c-head .t{font-weight:750;letter-spacing:.5px;color:#dceaff}.live{background:rgba(57,230,193,.12);border:1px solid rgba(57,230,193,.2);color:#76efd7;border-radius:30px;padding:6px 13px;font-weight:800;font-size:11px}.live::before{content:"";display:inline-block;width:7px;height:7px;border-radius:50%;background:var(--green);margin-right:7px;box-shadow:0 0 10px var(--green);animation:pulse 1.4s infinite}@keyframes pulse{50%{opacity:.3}}
.c-tools{display:flex;gap:10px;padding:8px 20px 16px;border-bottom:1px solid var(--border)}.c-tools input{flex:1;font-family:ui-monospace,Menlo,monospace;font-size:12px}.next{border:1px solid var(--border);border-radius:11px;padding:10px 13px;font:11px ui-monospace,Menlo,monospace;color:var(--muted);white-space:nowrap;background:#0c1628}.next b{color:var(--green)}
.logs{max-height:68vh;overflow-y:auto;padding:16px 18px;display:flex;flex-direction:column;gap:11px;background:#0b1424}.log{background:#121f34;border:1px solid #263853;border-left:3px solid var(--green);border-radius:13px;padding:13px 15px}.log-top{display:flex;justify-content:space-between;align-items:flex-start;gap:10px;margin-bottom:10px}.log-time{color:#9bacbf;font-size:11px}.log-r{text-align:right;display:flex;flex-direction:column;align-items:flex-end;gap:4px}.chip{background:#1b2a43;border:1px solid #30425f;border-radius:8px;padding:3px 10px;font:750 12px ui-monospace,Menlo,monospace;letter-spacing:1px;color:#e8f4ff}.log-ctry{color:var(--muted);font-size:11px}.log-line{margin-bottom:6px}.log-svc{color:#86b5ff;font-weight:800}.log-sep{color:#61738e}.log-rng{font-size:12px;color:#c5d4e9}.log-msg{font-size:12px;color:#c4d1e4;word-break:break-word;line-height:1.6}.arrow{color:var(--green);font-weight:900}.c-foot{padding:12px 20px;font:11px ui-monospace,Menlo,monospace;color:var(--muted);border-top:1px solid var(--border);background:#101a2c}.empty{padding:30px;text-align:center;color:var(--muted)}
/* Login */
.lg{min-height:100vh;display:grid;place-items:center;padding:20px;background:radial-gradient(circle at 18% 12%,rgba(57,230,193,.13),transparent 38%),radial-gradient(circle at 90% 88%,rgba(105,167,255,.16),transparent 42%),var(--bg)}.lg .box{background:rgba(17,27,46,.96);border:1px solid var(--border);border-radius:23px;padding:34px 30px;width:100%;max-width:410px;box-shadow:0 24px 70px rgba(0,0,0,.38)}.lg .logo{justify-content:center;padding-bottom:8px}.lg p{text-align:center;color:var(--muted);margin:0 0 22px}.err{background:rgba(255,107,129,.13);border:1px solid rgba(255,107,129,.2);color:#ff9aaa;padding:10px 14px;border-radius:11px;margin-bottom:14px;font-size:12px}
.hero{display:flex;align-items:center;justify-content:space-between;gap:18px;padding:22px 24px;margin-bottom:19px;border:1px solid rgba(105,167,255,.22);border-radius:20px;background:linear-gradient(110deg,rgba(25,52,78,.95),rgba(22,35,62,.9) 55%,rgba(30,39,78,.85));box-shadow:var(--shadow)}.hero h2{margin:0 0 5px;font-size:21px}.hero p{margin:0;color:#a9bbd4;font-size:12px}.hero-actions{display:flex;gap:9px;flex-wrap:wrap}
@media(max-width:900px){.sidebar{transform:translateX(-100%)}.sidebar.open{transform:none;box-shadow:0 0 50px rgba(0,0,0,.55)}.overlay.open{display:block}.main{margin-left:0}.burger{display:block}.cols{grid-template-columns:1fr}.wrap{padding:16px}.top{padding:12px 16px}.row2{grid-template-columns:1fr}.console{border-radius:16px}.hero{align-items:flex-start;flex-direction:column}.hero-actions{width:100%}}
@media(max-width:520px){.grid{grid-template-columns:repeat(2,minmax(0,1fr));gap:9px}.card{padding:14px;border-radius:14px}.stat{min-height:94px}.stat .v{font-size:20px}.top h1{font-size:16px}.pill{font-size:9px;padding:5px 8px}.c-tools{flex-direction:column}.next{align-self:flex-start}.hero{padding:18px}.hero h2{font-size:18px}}
</style>
"""

NAV = [
    ("/", "▦", "Dashboard", None),
    ("/console", ">_", "Live Console", "Panel"),
    ("/broadcast", "✉", "Broadcast", None),
    ("/autopost", "⏰", "Auto Post", None),
    ("/withdrawals", "💳", "Withdrawals", "Account"),
    ("/users", "👤", "Users", None),
    ("/services", "⚙", "Services & Ranges", None),
    ("/rewards", "🎁", "Rewards", None),
]

def pending_count() -> int:
    return sum(1 for w in DATA["withdrawals"].values() if w.get("status") == "pending")

def render_page(title: str, content: str, active: str = "/") -> str:
    nav_html = []
    pend = pending_count()
    for href, ic, label, group in NAV:
        if group:
            nav_html.append(f"<div class='grp'>{esc(group)}</div>")
        badge = f"<em>{pend}</em>" if href == "/withdrawals" and pend else ""
        cls = " class='on'" if href == active else ""
        nav_html.append(f"<a href='{href}'{cls}><span class='ic'>{ic}</span>{esc(label)}{badge}</a>")
    nav_html.append("<div class='grp'>Session</div><a href='/logout'><span class='ic'>⎋</span>Logout</a>")
    initial = esc((BOT_NAME or "M")[:1].upper())
    return ("<!doctype html><html><head><meta charset='utf-8'>"
            "<meta name='viewport' content='width=device-width,initial-scale=1'>"
            f"<title>{esc(title)} — {esc(BOT_NAME)}</title>" + WEB_CSS + "</head><body>"
            "<div class='overlay' id='ov' onclick='tg()'></div>"
            f"<aside class='sidebar' id='sb'><div class='logo'><i>{initial}</i><b>{esc(BOT_NAME)}.</b></div>"
            "<nav class='nav'>" + "".join(nav_html) + "</nav></aside>"
            "<div class='main'><div class='top'><button class='burger' onclick='tg()'>☰</button>"
            f"<h1>{esc(title)}</h1><div class='sp'></div>{_pill()}</div>"
            f"<div class='wrap'>{content}</div></div>"
            "<script>function tg(){document.getElementById('sb').classList.toggle('open');"
            "document.getElementById('ov').classList.toggle('open');}</script>"
            "</body></html>")

def render_login(error: str = "") -> str:
    initial = esc((BOT_NAME or "M")[:1].upper())
    err = f"<div class='err'>{esc(error)}</div>" if error else ""
    return ("<!doctype html><html><head><meta charset='utf-8'>"
            "<meta name='viewport' content='width=device-width,initial-scale=1'>"
            f"<title>Login — {esc(BOT_NAME)}</title>" + WEB_CSS + "</head><body><div class='lg'><div class='box'>"
            f"<div class='logo'><i>{initial}</i><b>{esc(BOT_NAME)}.</b></div><p>Admin panel login</p>{err}"
            "<form method='post' action='/login'>"
            "<div class='fg'><label class='f'>Username</label><input type='text' name='u' autocomplete='username' required autofocus></div>"
            "<div class='fg'><label class='f'>Password</label><input type='password' name='p' autocomplete='current-password' required></div>"
            "<button class='btn ok' style='width:100%;padding:13px'>Sign in</button></form></div></div></body></html>")

# ---------- stats / dashboard ----------
def stats_snapshot() -> dict:
    T_ = DATA["totals"]
    today = day_str(time.time())
    td = DATA["days"].get(today, {"otps": 0, "earned": 0.0})
    users = DATA["users"]
    wds = list(DATA["withdrawals"].values())
    up = int(time.time() - START_TIME)
    return {
        "total_otps": T_["otps"], "total_earned": T_["earned"], "today_otps": td["otps"], "today_earned": td["earned"],
        "users": len(users), "verified": sum(1 for u in users.values() if u.get("verified")),
        "active_numbers": len(OWNERS), "otp_rate": OTP_RATE,
        "pending_withdrawals": sum(1 for w in wds if w["status"] == "pending"),
        "pending_amount": round(sum(w["amount"] for w in wds if w["status"] == "pending"), 4),
        "paid_amount": round(sum(w["amount"] for w in wds if w["status"] == "paid"), 4),
        "uptime": f"{up // 86400}d {up % 86400 // 3600}h {up % 3600 // 60}m",
    }

def rank_html(counter: dict, label_fn, top: int = 6) -> str:
    items = sorted(counter.items(), key=lambda kv: -kv[1])[:top]
    if not items:
        return "<p class='muted'>No data yet.</p>"
    mx = max(v for _, v in items) or 1
    return "<div class='rank'>" + "".join(
        f"<div class='row'><div class='t'><span>{esc(label_fn(k))}</span><b>{v}</b></div><div class='b'><i style='width:{v * 100 // mx}%'></i></div></div>"
        for k, v in items) + "</div>"

def page_dashboard():
    S = stats_snapshot()
    cards = [("Total OTPs", S["total_otps"], "g"), ("Total Earning", money(S["total_earned"]), "g"),
             ("Today OTPs", S["today_otps"], ""), ("Today Earning", money(S["today_earned"]), ""),
             ("Users", S["users"], ""), ("Verified", S["verified"], ""),
             ("Active Numbers", S["active_numbers"], ""), ("Rate / OTP", money(S["otp_rate"]), ""),
             ("Pending WDs", f"{S['pending_withdrawals']} ({money(S['pending_amount'])})", ""),
             ("Paid Out", money(S["paid_amount"]), ""), ("Uptime", S["uptime"], "")]
    cards_html = "".join(f"<div class='card stat {c}'><div class='k'>{esc(k)}</div><div class='v'>{esc(str(v))}</div></div>" for k, v, c in cards)

    days = []
    now = time.time()
    for i in range(6, -1, -1):
        d = day_str(now - i * 86400)
        days.append((d[5:], DATA["days"].get(d, {}).get("otps", 0)))
    mx = max([v for _, v in days] + [1])
    bars = "".join(f"<div><b>{v}</b><i style='height:{max(2, v * 130 // mx)}px'></i>{esc(d)}</div>" for d, v in days)

    svc_rank = rank_html(DATA["services"], lambda k: k)
    cty_rank = rank_html(DATA["countries"], lambda k: f"{flag_of(k)} {k}")

    latest = []
    for r in DATA.get("recent", [])[-8:][::-1]:
        latest.append(f"<tr><td class='mono'>{fmt_time(r['t'])}</td><td>{esc(r.get('svc', '-'))}</td><td>{flag_of(r.get('iso', ''))} {esc(r.get('iso', ''))}</td><td>{esc(r.get('user', '-'))}</td></tr>")
    latest_html = (f"<div class='tablebox'><table><tr><th>Time</th><th>Service</th><th>Country</th><th>User</th></tr>{''.join(latest)}</table></div>"
                   if latest else "<p class='muted'>No OTPs yet.</p>")

    return render_page("Dashboard", f"""
    <div class="hero"><div><h2>Welcome to {esc(BOT_NAME)} Control Center</h2><p>Monitor activity, manage payouts, and keep your services running smoothly.</p></div><div class="hero-actions"><a class="btn ok" href="/withdrawals">Review withdrawals</a><a class="btn" href="/console">Open live console</a></div></div>
    {maint_card()}
    <div class="grid">{cards_html}</div>
    <div class="cols">
      <div class="card"><h3>OTPs — last 7 days</h3><div class="bars">{bars}</div></div>
      <div class="card"><h3>Top services</h3>{svc_rank}</div>
    </div>
    <div class="cols">
      <div><h3>Latest OTPs of your users</h3>{latest_html}</div>
      <div class="card"><h3>Top countries</h3>{cty_rank}</div>
    </div>""", "/")

# ---------- live console (all OTPs) ----------
_LOG_CACHE = {"t": 0.0, "rows": [], "ok": True}

def _to_ms(t) -> int:
    try:
        t = int(t)
    except (TypeError, ValueError):
        return 0
    return t * 1000 if t < 10**11 else t

async def live_logs() -> dict:
    if IVAS:
        rows = []
        for it in reversed(IVAS_MSGS["rows"][-PANEL_LOG_MAX:]):
            digits = it["number"]
            c = lookup_country(digits)
            rows.append({"ms": it["time"], "time": fmt_time(it["time"] / 1000), "sid": str(it.get("sid") or "SMS"),
                         "range": (digits[:7] + "XXX") if digits else "N/A", "sender": "",
                         "country": c[1] if c else "Unknown", "message": hide_numbers(it["message"])})
        return {"rows": rows, "ok": bool(IVAS_MSGS["t"])}
    if time.time() - _LOG_CACHE["t"] < 3:
        return {"rows": _LOG_CACHE["rows"], "ok": _LOG_CACHE["ok"]}
    res_c, own = await asyncio.gather(call("GET", "console"), fetch_otps())
    rows, seen = [], set()
    ok = code_of(res_c) == 200 or own is not None

    def add(ms, sid, rng, sender, message, digits):
        key = f"{ms}|{message}"
        if key in seen: return
        seen.add(key)
        c = lookup_country(digits)
        rows.append({"ms": ms, "time": fmt_time(ms / 1000), "sid": str(sid or "SMS"), "range": rng,
                     "sender": str(sender or ""), "country": c[1] if c else "Unknown",
                     "message": hide_numbers(str(message or ""))})

    if code_of(res_c) == 200:
        for h in (res_c.get("data") or {}).get("hits", []):
            raw = str(h.get("range", "")).upper()
            digits = re.sub(r"\D", "", raw)
            shown = raw if "X" in raw else (digits + "XXX" if digits else "N/A")
            sender = h.get("sender") or h.get("operator") or h.get("carrier") or ""
            add(_to_ms(h.get("time")), h.get("sid"), shown, sender, h.get("message"), digits)
    for o in own or []:
        digits = re.sub(r"\D", "", str(o.get("number", "")))
        key = detect_service(None, str(o.get("message", "")))
        sid = DATA.get("manual_services", DEFAULT_SERVICES).get(key, {}).get("name", "SMS") if key else "SMS"
        add(_to_ms(o.get("time")), sid, (digits[:7] + "XXX") if digits else "N/A", "", o.get("message"), digits)

    rows.sort(key=lambda r: -r["ms"])
    rows = rows[:PANEL_LOG_MAX]
    if ok:
        _LOG_CACHE.update(t=time.time(), rows=rows, ok=True)
    else:
        rows = _LOG_CACHE["rows"]
    return {"rows": rows, "ok": ok}

def page_console():
    body = """
    <div class="console">
      <div class="c-head"><span class="t mono">&gt;_ Live Console</span><span class="live">LIVE</span></div>
      <div class="c-tools">
        <input type="text" id="flt" placeholder="Filter logs (sender, service, range)" oninput="draw()">
        <div class="next">Next update: <b id="cd">5s</b> ⟳</div>
      </div>
      <div class="logs" id="logs"><div class="empty">Loading…</div></div>
      <div class="c-foot">Last Updated: <span id="lu">--:--:--</span><br>Logs: <span id="lc">0</span> (Max 50)</div>
    </div>
    <script>
    var LOGS=[],CD=5,LU='--:--:--';
    function el(t,c,x){var e=document.createElement(t);if(c)e.className=c;if(x!==undefined)e.textContent=x;return e;}
    function draw(){
      var q=document.getElementById('flt').value.toLowerCase(),box=document.getElementById('logs'),n=0;
      box.innerHTML='';
      LOGS.forEach(function(l){
        var hay=(l.sender+' '+l.sid+' '+l.range+' '+l.country+' '+l.message).toLowerCase();
        if(q&&hay.indexOf(q)<0)return;
        n++;
        var card=el('div','log'),top=el('div','log-top'),r=el('div','log-r');
        top.appendChild(el('span','log-time mono',l.time));
        if(l.sender)r.appendChild(el('span','chip',l.sender));
        r.appendChild(el('span','log-ctry mono',l.country));
        top.appendChild(r);card.appendChild(top);
        var line=el('div','log-line');
        line.appendChild(el('span','log-svc',l.sid));
        line.appendChild(el('span','log-sep',' :: '));
        line.appendChild(el('span','log-rng mono',l.range));
        card.appendChild(line);
        var m=el('div','log-msg mono');
        m.appendChild(el('span','arrow','➜ '));
        m.appendChild(document.createTextNode(l.message));
        card.appendChild(m);box.appendChild(card);
      });
      if(!n)box.appendChild(el('div','empty','No logs'));
      document.getElementById('lc').textContent=n;
      document.getElementById('lu').textContent=LU;
    }
    function load(){
      fetch('/api/logs',{cache:'no-store'}).then(function(r){
        if(r.status===401){location.href='/login';return null;}
        return r.json();
      }).then(function(d){
        if(!d)return;
        LOGS=d.rows||[];LU=d.updated||LU;draw();
      }).catch(function(){});
    }
    setInterval(function(){
      CD--;
      if(CD<=0){CD=5;load();}
      document.getElementById('cd').textContent=CD+'s';
    },1000);
    load();
    </script>"""
    return render_page("Live Console", body, "/console")

# ---------- withdrawals ----------
def page_withdrawals(status: str = "all", info=None, flash: str = ""):
    items = sorted(DATA["withdrawals"].items(), key=lambda kv: (kv[1]["status"] != "pending", -kv[1].get("created", 0)))
    if status in ("pending", "sending", "paid", "rejected", "failed"):
        items = [kv for kv in items if kv[1]["status"] == status]
    items = items[:150]
    tok = csrf_token()
    rows = []
    for key, w in items:
        who = esc(w.get("name", "-")) + (f" (@{esc(w['username'])})" if w.get("username") else "")
        if w["status"] in ("pending", "sending"):
            act = (f"<form method='post' action='/wd/{esc(key)}/paid' style='display:inline'><input type='hidden' name='t' value='{tok}'><button class='btn ok sm'>Paid</button></form> "
                   f"<form method='post' action='/wd/{esc(key)}/reject' style='display:inline' onsubmit=\"return confirm('Reject this withdrawal?')\"><input type='hidden' name='t' value='{tok}'><button class='btn no sm'>Reject</button></form>")
        else:
            act = "—"
        rows.append(f"<tr><td>#{w['no']}</td><td>{who}</td><td><b>{money(w['amount'])}</b></td><td class='mono' style='font-size:12px;word-break:break-all'>{esc(w['address'])} <button type='button' class='btn sm' onclick=\"navigator.clipboard&&navigator.clipboard.writeText('{esc(w['address'])}')\">Copy</button></td>"
                    f"<td><span class='badge b-{w['status']}'>{w['status']}</span></td><td>{fmt_time(w.get('created', 0), '%Y-%m-%d %H:%M')}</td><td>{act}</td></tr>")
    tabs = "".join(f"<a href='/withdrawals?status={s}' class='{'on' if status == s else ''}'>{s.title()}</a>" for s in ("all", "pending", "paid", "rejected"))
    table = (f"<div class='tablebox'><table id='wd-table'><tr><th>No</th><th>User</th><th>Amount</th><th>Binance UID</th><th>Status</th><th>Time</th><th>Action</th></tr>{''.join(rows)}</table></div>"
             if rows else "<div class='card empty'>No withdrawals here.</div>")
    search = """<div class='fg' style='max-width:420px;margin:0 0 14px'><input type='text' placeholder='Search by request, user, UID or status…' oninput="filterRows(this.value,'wd-table')"></div>"""
    js = "<script>function filterRows(v,id){v=v.toLowerCase();var t=document.getElementById(id);if(!t)return;var r=t.querySelectorAll('tr');for(var i=1;i<r.length;i++){r[i].style.display=r[i].textContent.toLowerCase().indexOf(v)<0?'none':'';}}</script>"
    flash_html = f"<div class='card' style='background:rgba(57,230,193,.10);border-color:rgba(57,230,193,.22);color:#8df3dc;margin-bottom:16px'>{esc(flash)}</div>" if flash else ""
    return render_page("Withdrawals", flash_html + f"<div class='tabs'>{tabs}</div>{search}{table}{js}", "/withdrawals")

# ---------- users ----------
def _user_btn(uid, act, label, cls, confirm, tok) -> str:
    return (f"<form method='post' action='/users/{esc(str(uid))}/{act}' style='display:inline' onsubmit=\"return confirm('{confirm}')\">"
            f"<input type='hidden' name='t' value='{tok}'><button class='btn {cls} sm'>{label}</button></form> ")

def page_users(flash: str = ""):
    tok = csrf_token()
    banned = banned_map()
    top = sorted(DATA["users"].items(), key=lambda kv: -kv[1].get("earned", 0))[:300]
    rows = []
    for uid, u in top:
        is_b = uid in banned
        status = "<span class='badge b-rejected'>Banned</span>" if is_b else "<span class='badge b-paid'>Active</span>"
        act = (_user_btn(uid, "unban", "Unban", "ok", "Unban this user?", tok) if is_b
               else _user_btn(uid, "ban", "Ban", "no", "Ban this user from the bot?", tok))
        act += _user_btn(uid, "delete", "Delete", "no", "Delete this user and all their data?", tok)
        rows.append(f"<tr><td class='mono'>{esc(uid)}</td><td>{esc(u.get('name', '-'))}</td><td>@{esc(u.get('username', '-') or '-')}</td>"
                    f"<td>{u.get('otps', 0)}</td><td>{money(u.get('earned', 0))}</td><td>{money(balance_of(u))}</td><td>{int(u.get('refs', 0))}</td>"
                    f"<td>{'✅' if u.get('verified') else '—'}</td><td>{status}</td><td style='white-space:nowrap'>{act}</td></tr>")
    table = (f"<div class='tablebox'><table id='ut'><tr><th>ID</th><th>Name</th><th>Username</th><th>OTPs</th><th>Earned</th><th>Balance</th>"
             f"<th>Refers</th><th>Verified</th><th>Status</th><th>Action</th></tr>{''.join(rows)}</table></div>")
    brow = "".join(
        f"<tr><td class='mono'>{esc(str(k))}</td><td>{esc(str((b or {}).get('name', '-')))}</td>"
        f"<td>{'in bot' if k in DATA['users'] else 'deleted'}</td><td>{_user_btn(k, 'unban', 'Unban', 'ok', 'Unban this user?', tok)}</td></tr>"
        for k, b in banned.items())
    banned_html = (f"<h3 style='margin-top:26px'>Banned users ({len(banned)})</h3><div class='tablebox'><table>"
                   f"<tr><th>ID</th><th>Name</th><th>State</th><th>Action</th></tr>{brow}</table></div>") if banned else ""
    flash_html = f"<div class='card' style='background:rgba(57,230,193,.10);border-color:rgba(57,230,193,.22);color:#8df3dc;margin-bottom:16px'>{esc(flash)}</div>" if flash else ""
    js = ("<script>function fu(v){v=v.toLowerCase();var r=document.querySelectorAll('#ut tr');"
          "for(var i=1;i<r.length;i++){r[i].style.display=r[i].textContent.toLowerCase().indexOf(v)<0?'none':'';}}</script>")
    return render_page("Users", f"{flash_html}<div class='fg' style='max-width:380px'><input type='text' placeholder='Search users…' oninput='fu(this.value)'></div>"
                                f"<p class='muted'>Total users: {len(DATA['users'])}</p>{table}{banned_html}{js}", "/users")

# ---------- services ----------
def page_services():
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    tok = csrf_token()
    rows = []
    for key, s in services.items():
        ranges_str = ", ".join(s.get("ranges", [])) or "—"
        rows.append(f"<tr><td><b>{esc(key)}</b></td><td>{esc(s.get('icon', ''))} {esc(s['name'])}</td><td style='max-width:300px;word-break:break-word'>{esc(ranges_str)}</td>"
                    f"<td>{'All' if s.get('all_countries') else 'Top ' + str(OTHER_COUNTRIES)}</td>"
                    f"<td><a class='btn sm' href='/services/edit/{esc(key)}'>Edit</a> "
                    f"<form method='post' action='/services/delete/{esc(key)}' style='display:inline' onsubmit=\"return confirm('Delete this service?')\"><input type='hidden' name='t' value='{tok}'><button class='btn no sm'>Delete</button></form></td></tr>")
    table = f"<div class='tablebox'><table><tr><th>Key</th><th>Service</th><th>Manual ranges</th><th>Countries</th><th>Action</th></tr>{''.join(rows)}</table></div>"
    content = f"""
    <p class="muted">Manual ranges are merged with the provider's ranges. Digits only, comma separated (e.g. 880170, 447400).</p>
    {table}
    <div class="card" style="margin-top:20px">
      <h3>Add new service</h3>
      <form method="post" action="/services/add">
        <input type="hidden" name="t" value="{tok}">
        <div class="row2">
          <div class="fg"><label class="f">Key</label><input type="text" name="key" placeholder="telegram" required></div>
          <div class="fg"><label class="f">Name</label><input type="text" name="name" placeholder="Telegram" required></div>
        </div>
        <div class="row2">
          <div class="fg"><label class="f">Icon</label><input type="text" name="icon" placeholder="✈️"></div>
          <div class="fg"><label class="f">Ranges</label><input type="text" name="ranges" placeholder="880170, 447400"></div>
        </div>
        <div class="chk"><label><input type="checkbox" name="all_countries" value="1"> Show all countries</label></div>
        <button class="btn ok" type="submit">Add service</button>
      </form>
    </div>"""
    return render_page("Services & Ranges", content, "/services")

def page_service_edit(key):
    s = DATA.get("manual_services", DEFAULT_SERVICES).get(key)
    if not s:
        return render_page("Error", "<div class='card'>Service not found.</div>", "/services")
    ranges_str = ", ".join(s.get("ranges", []))
    content = f"""
    <div class="card" style="max-width:520px">
      <form method="post" action="/services/edit/{esc(key)}">
        <input type="hidden" name="t" value="{csrf_token()}">
        <div class="fg"><label class="f">Name</label><input type="text" name="name" value="{esc(s['name'])}"></div>
        <div class="fg"><label class="f">Icon</label><input type="text" name="icon" value="{esc(s.get('icon', ''))}"></div>
        <div class="fg"><label class="f">Manual ranges (comma separated)</label><textarea name="ranges" rows="4">{esc(ranges_str)}</textarea></div>
        <div class="chk"><label><input type="checkbox" name="all_countries" value="1" {'checked' if s.get('all_countries') else ''}> Show all countries</label></div>
        <button class="btn ok" type="submit">Save changes</button> <a class="btn" href="/services">Cancel</a>
      </form>
    </div>"""
    return render_page(f"Edit {s['name']}", content, "/services")

# ---------- broadcast ----------
def page_broadcast(flash: str = ""):
    n_ch = len(broadcast_channels())
    n_us = len(DATA["users"])
    jobs = []
    running = False
    for j in BROADCASTS[:10]:
        done = j["sent"] + j["failed"]
        pct = done * 100 // max(1, j["total"])
        if j["status"] == "running": running = True
        jobs.append(f"<tr><td class='mono'>{fmt_time(j['time'], '%m-%d %H:%M:%S')}</td><td>{esc(j['kind'])}</td><td>{esc(j['targets'])}</td>"
                    f"<td><div class='prog'><i style='width:{pct}%'></i></div></td><td>✅ {j['sent']} · ❌ {j['failed']} / {j['total']}</td>"
                    f"<td><span class='badge b-{'pending' if j['status'] == 'running' else 'paid'}'>{j['status']}</span></td></tr>")
    jobs_html = (f"<div class='tablebox'><table><tr><th>Time</th><th>Type</th><th>To</th><th>Progress</th><th>Result</th><th>Status</th></tr>{''.join(jobs)}</table></div>"
                 if jobs else "<p class='muted'>Nothing sent yet.</p>")
    refresh = "<script>setTimeout(function(){location.href='/broadcast'},3000)</script>" if running else ""
    flash_html = f"<div class='card' style='background:rgba(57,230,193,.10);border-color:rgba(57,230,193,.22);color:#8df3dc;margin-bottom:16px'>{esc(flash)}</div>" if flash else ""

    content = f"""
    {flash_html}
    <div class="card" style="max-width:760px">
      <h3>Send a manual post</h3>
      <p class="muted">Reaches {n_ch} channel(s) and/or {n_us} bot user(s) (their DM with the bot).</p>
      <form method="post" action="/broadcast/send" enctype="multipart/form-data" onsubmit="return confirm('Send this post now?')">
        <input type="hidden" name="t" value="{csrf_token()}">
        <div class="fg"><label class="f">Post type</label>
          <select name="kind" id="kind" onchange="sw()">
            <option value="stock">🔔 New Stock Added</option>
            <option value="photo">🖼 Photo post (image + caption + note)</option>
            <option value="text">📝 Text post</option>
          </select></div>

        <div id="g_stock">
          <div class="row2">
            <div class="fg"><label class="f">Country</label><input type="text" name="country" placeholder="Kyrgyzstan"></div>
            <div class="fg"><label class="f">Service</label><input type="text" name="service" placeholder="WhatsApp"></div>
          </div>
          <div class="fg"><label class="f">Quantity</label><input type="text" name="qty" placeholder="10000"></div>
        </div>

        <div id="g_post" style="display:none">
          <div id="g_photo" class="fg"><label class="f">Image</label><input type="file" name="photo" accept="image/*"></div>
          <div class="fg"><label class="f">Title (bold first line)</label><input type="text" name="title" placeholder="🇰🇬 Kyrgyzstan WhatsApp working. 100% Fresh Numbers Added 🔥"></div>
          <div class="fg"><label class="f">Message</label><textarea name="body" rows="3" placeholder="Optional. You may use &lt;b&gt;, &lt;i&gt;, &lt;a href=&quot;...&quot;&gt;"></textarea></div>
          <div class="fg"><label class="f">Note (shown in a quote block)</label><textarea name="note" rows="3"></textarea></div>
          <div class="chk">
            <label><input type="checkbox" name="bot_btn" value="1" checked> 🤖 Bot Link button</label>
            <label><input type="checkbox" name="chan_btn" value="1"> 📢 Channel button</label>
          </div>
        </div>

        <div class="fg"><label class="f">Extra link buttons (one per line: Label | https://link)</label>
          <textarea name="buttons" rows="2" placeholder="Nexus Number | https://t.me/example"></textarea></div>

        <label class="f">Send to</label>
        <div class="chk">
          <label><input type="checkbox" name="to_ch" value="1" checked> 📢 All channels ({n_ch})</label>
          <label><input type="checkbox" name="to_users" value="1" checked> 👥 All bot users ({n_us})</label>
          <label><input type="checkbox" name="to_test" value="1"> 🧪 Only me (test)</label>
        </div>
        <button class="btn ok" type="submit" style="padding:12px 24px">🚀 Send now</button>
      </form>
    </div>
    <h3 style="margin-top:26px">Recent sends</h3>{jobs_html}
    <script>
    function sw(){{var k=document.getElementById('kind').value;
      document.getElementById('g_stock').style.display=k==='stock'?'block':'none';
      document.getElementById('g_post').style.display=k==='stock'?'none':'block';
      document.getElementById('g_photo').style.display=k==='photo'?'block':'none';}}
    sw();
    </script>{refresh}"""
    return render_page("Broadcast", content, "/broadcast")

# ---------- auth / csrf ----------
def csrf_token() -> str:
    return hmac.new(ADMIN_PASS.encode(), b"wd-csrf", hashlib.sha256).hexdigest()[:32]

def make_session() -> str:
    exp = int(time.time()) + SESSION_TTL
    sig = hmac.new(ADMIN_PASS.encode(), f"sess|{ADMIN_USER}|{exp}".encode(), hashlib.sha256).hexdigest()
    return f"{exp}.{sig}"

def valid_session(val: str) -> bool:
    try:
        exp_s, sig = val.split(".", 1)
        exp = int(exp_s)
    except (ValueError, AttributeError):
        return False
    if exp < time.time():
        return False
    good = hmac.new(ADMIN_PASS.encode(), f"sess|{ADMIN_USER}|{exp}".encode(), hashlib.sha256).hexdigest()
    return hmac.compare_digest(sig, good)

LOGIN_FAILS: dict[str, list] = {}

def _client_ip(request) -> str:
    fwd = request.headers.get("X-Forwarded-For", "")
    return fwd.split(",")[0].strip() if fwd else (request.remote or "?")

@web.middleware
async def auth_mw(request, handler):
    if request.path == "/health": return await handler(request)
    if not ADMIN_PASS: return web.Response(status=503, text="Admin panel disabled: set ADMIN_PASS.")
    if request.path == "/login": return await handler(request)
    if valid_session(request.cookies.get(COOKIE, "")): return await handler(request)
    if request.path.startswith("/api/"):
        return web.json_response({"error": "auth"}, status=401)
    raise web.HTTPFound("/login")

def _ok_token(form) -> bool:
    return hmac.compare_digest(str(form.get("t", "")), csrf_token())

# ---------- handlers ----------
def _html(text): return web.Response(text=text, content_type="text/html")

async def web_login_page(request):
    if valid_session(request.cookies.get(COOKIE, "")): raise web.HTTPFound("/")
    return _html(render_login())

async def web_login_post(request):
    ip = _client_ip(request)
    now = time.time()
    fails = [t for t in LOGIN_FAILS.get(ip, []) if now - t < 300]
    LOGIN_FAILS[ip] = fails
    if len(fails) >= 5:
        return _html(render_login("Too many attempts. Try again in a few minutes."))
    form = await request.post()
    u, p = str(form.get("u", "")), str(form.get("p", ""))
    if hmac.compare_digest(u.encode(), ADMIN_USER.encode()) and hmac.compare_digest(p.encode(), ADMIN_PASS.encode()):
        LOGIN_FAILS.pop(ip, None)
        resp = web.HTTPFound("/")
        secure = request.secure or request.headers.get("X-Forwarded-Proto", "") == "https"
        resp.set_cookie(COOKIE, make_session(), max_age=SESSION_TTL, httponly=True, samesite="Lax", secure=secure)
        raise resp
    fails.append(now)
    return _html(render_login("Wrong username or password."))

async def web_logout(request):
    resp = web.HTTPFound("/login")
    resp.del_cookie(COOKIE)
    raise resp

async def web_dashboard(request): return _html(page_dashboard())
async def web_console(request): return _html(page_console())
async def web_withdrawals(request):
    info = await wallet_info_cached()
    return _html(page_withdrawals(request.query.get("status", "all"), info, request.query.get("m", "")))
async def web_users(request): return _html(page_users(request.query.get("m", "")))
async def web_services(request): return _html(page_services())
async def web_service_edit(request): return _html(page_service_edit(request.match_info["key"]))
async def web_broadcast(request): return _html(page_broadcast(request.query.get("m", "")))
async def web_health(request): return web.Response(text="ok")

async def web_api_logs(request):
    data = await live_logs()
    return web.json_response({"rows": data["rows"], "ok": data["ok"], "updated": fmt_time(time.time())})

async def web_wd_action(request):
    key, action = request.match_info["key"], request.match_info["action"]
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    w = DATA["withdrawals"].get(key)
    if w and w["status"] in ("pending", "sending") and action in ("paid", "reject"):
        uid = w["uid"]
        if action == "paid":
            w["status"] = "paid"
            msg = T(uid, "wd_paid", no=w["no"], amt=f"{w['amount']:.4f}")
        else:
            w["status"] = "rejected"
            u = DATA["users"].get(str(uid))
            if u is not None: u["balance"] = round(balance_of(u) + w["amount"], 4)
            msg = T(uid, "wd_rejected", no=w["no"], amt=f"{w['amount']:.4f}")
        w["done_at"] = time.time()
        mark_dirty()
        await save_data()
        try: await request.app["bot"].send_message(uid, msg)
        except Exception: pass
    raise web.HTTPSeeOther("/withdrawals")

def _split_ranges(raw: str) -> list:
    return [re.sub(r"\D", "", r) for r in str(raw).split(",") if re.sub(r"\D", "", r)]

async def web_service_add(request):
    form = await request.post()
    if not _ok_token(form): return web.Response(status=403, text="Bad token")
    key = re.sub(r"[^a-z0-9_]", "", str(form.get("key", "")).strip().lower())
    name = str(form.get("name", "")).strip()
    icon = str(form.get("icon", "")).strip() or "📩"
    if key and name:
        DATA["manual_services"][key] = {"name": name, "icon": icon, "style": "primary", "emoji_id": "",
                                        "all_countries": bool(form.get("all_countries")), "ranges": _split_ranges(form.get("ranges", ""))}
        mark_dirty()
        await save_data()
    raise web.HTTPSeeOther("/services")

async def web_service_edit_action(request):
    key = request.match_info["key"]
    form = await request.post()
    if not _ok_token(form): return web.Response(status=403, text="Bad token")
    s = DATA["manual_services"].get(key)
    if s:
        s["name"] = str(form.get("name", s["name"])).strip() or s["name"]
        s["icon"] = str(form.get("icon", s.get("icon", ""))).strip() or "📩"
        s["all_countries"] = bool(form.get("all_countries"))
        s["ranges"] = _split_ranges(form.get("ranges", ""))
        mark_dirty()
        await save_data()
    raise web.HTTPSeeOther("/services")

async def web_service_delete(request):
    key = request.match_info["key"]
    form = await request.post()
    if not _ok_token(form): return web.Response(status=403, text="Bad token")
    if key in DATA["manual_services"] and len(DATA["manual_services"]) > 1:
        del DATA["manual_services"][key]
        mark_dirty()
        await save_data()
    raise web.HTTPSeeOther("/services")

async def web_broadcast_send(request):
    form = await request.post()
    if not _ok_token(form): return web.Response(status=403, text="Bad token")
    bot = request.app["bot"]

    photo = None
    f = form.get("photo")
    if f is not None and getattr(f, "filename", "") and hasattr(f, "file"):
        photo = f.file.read()
        if not photo: photo = None
    kind = str(form.get("kind", "text"))
    fields = {k: str(form.get(k, "")) for k in ("kind", "title", "body", "note", "country", "service", "qty", "buttons")}
    fields["bot_btn"] = bool(form.get("bot_btn"))
    fields["chan_btn"] = bool(form.get("chan_btn"))

    if kind == "photo" and not photo:
        raise web.HTTPSeeOther("/broadcast?m=" + "Please choose an image for a photo post.".replace(" ", "+"))
    post = build_broadcast(fields, photo)
    if not post["text"].strip() and not post["photo"]:
        raise web.HTTPSeeOther("/broadcast?m=" + "Post+is+empty.")

    chats, labels = [], []
    if form.get("to_test"):
        if ADMIN_CHAT_ID:
            chats.append(ADMIN_CHAT_ID)
            labels.append("me")
    else:
        if form.get("to_ch"):
            chats += broadcast_channels()
            labels.append("channels")
        if form.get("to_users"):
            for uid in DATA["users"]:
                try: chats.append(int(uid))
                except ValueError: pass
            labels.append("users")
    if not chats:
        raise web.HTTPSeeOther("/broadcast?m=" + "No+target+selected+(for+test+set+ADMIN_CHAT_ID).")

    job = {"time": time.time(), "kind": kind, "targets": "+".join(labels), "total": len(chats), "sent": 0, "failed": 0, "status": "running"}
    BROADCASTS.insert(0, job)
    del BROADCASTS[20:]
    asyncio.create_task(run_broadcast(bot, post, chats, job))
    raise web.HTTPSeeOther("/broadcast?m=Sending+started.")

def make_web_app(bot=None) -> web.Application:
    app = web.Application(middlewares=[auth_mw], client_max_size=12 * 1024 * 1024)
    app["bot"] = bot
    app.router.add_get("/login", web_login_page)
    app.router.add_post("/login", web_login_post)
    app.router.add_get("/logout", web_logout)
    app.router.add_get("/", web_dashboard)
    app.router.add_get("/console", web_console)
    app.router.add_get("/api/logs", web_api_logs)
    app.router.add_get("/withdrawals", web_withdrawals)
    app.router.add_get("/users", web_users)
    app.router.add_get("/services", web_services)
    app.router.add_get("/services/edit/{key}", web_service_edit)
    app.router.add_post("/services/add", web_service_add)
    app.router.add_post("/services/edit/{key}", web_service_edit_action)
    app.router.add_post("/services/delete/{key}", web_service_delete)
    app.router.add_get("/broadcast", web_broadcast)
    app.router.add_post("/broadcast/send", web_broadcast_send)
    app.router.add_get("/health", web_health)
    app.router.add_get("/rewards", web_rewards)
    app.router.add_post("/rewards/add", web_reward_add)
    app.router.add_post("/rewards/delete/{key}", web_reward_delete)
    app.router.add_post("/users/{uid}/{action}", web_user_action)
    app.router.add_post("/withdrawals/settings", web_wd_settings)
    app.router.add_post("/maintenance", web_maintenance)
    app.router.add_get("/autopost", web_autopost)
    app.router.add_post("/autopost/save", web_autopost_save)
    app.router.add_post("/wd/{key}/{action}", web_wd_action)
    return app

# ----------------------------------------------------------------------
# Routers
# ----------------------------------------------------------------------
async def on_menu_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx): return
    ctx.user_data.pop("await", None)
    q = MsgQ(update.message)
    key = menu_key_of(update.message.text)
    if key == "btn_number": await show_services(q, ctx)
    elif key == "btn_withdraw": await show_withdraw(q, ctx)
    elif key == "btn_history": await show_history(q, ctx)
    elif key == "btn_lang": await show_language(q, ctx)
    elif key == "btn_help": await show_help(q, ctx)
    elif key == "btn_refer": await show_refer(q, ctx)
    elif key == "btn_traffic": await send_traffic(update.message, ctx)
    elif key == "btn_claim_menu": await claim_reward(q, ctx)

async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    data = q.data
    if data == "verify":
        await on_verify(q, ctx)
        return
    await q.answer()
    if not await ensure_access(update, ctx): return

    if data == "back_svc": await show_services(q, ctx)
    elif data.startswith("svc:"): await show_countries(q, ctx, data.split(":", 1)[1])
    elif data.startswith("cty:"): await show_numbers(q, ctx, data.split(":", 1)[1])
    elif data == "back_cty": await show_countries(q, ctx, ctx.user_data.get("svc_key", ""))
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
        else: await show_numbers(q, ctx, st["iso"], st["ri"])
    elif data == "plus":
        st = ctx.user_data.get("num")
        if not st or not st["numbers"]: return
        st["plus"] = not st["plus"]
        text, markup = render_numbers(ctx, q.from_user.id)
        await safe_edit(q, text, markup)
    elif data == "console": await show_console(q, ctx)
    elif data.startswith("go:"): await go_from_console(q, ctx, int(data.split(":")[1]))
    elif data.startswith("lang:"): await set_language(q, ctx, data.split(":", 1)[1])
    elif data == "wal_ok": await wallet_confirm(q, ctx)
    elif data == "wal_no": await wallet_cancel(q, ctx)
    elif data == "wd_ok": await wd_confirm(q, ctx)
    elif data == "wd_submit": await wd_submit(q, ctx)
    elif data == "wd_no": await wd_cancel(q, ctx)
    elif data == "claim": await claim_reward(q, ctx)
    elif data == "traffic": await traffic_refresh(q, ctx)

# ======================================================================
# REFER + REWARDS + TRAFFIC
# ======================================================================
PENDING_REF: dict = {}
BOT_REF: dict = {}
TRAFFIC: list = []
TRAFFIC_KEYS: set = set()
TRAFFIC_SNAP: dict = {"t": 0.0, "total": 0, "countries": [], "services": [], "ranges": []}
TRAFFIC_VIEWS: dict = {}
TRAFFIC_EVERY = int(_env("TRAFFIC_EVERY", "300"))        # seconds between auto updates (300 = 5 min)
TRAFFIC_WINDOW = int(_env("TRAFFIC_WINDOW", "1800"))     # seconds of history shown (1800 = 30 min)
TRAFFIC_VIEW_TTL = 3600                                  # keep auto-editing an opened Traffic message for 1 hour


def rewards() -> dict:
    if not isinstance(DATA.get("rewards"), dict):
        DATA["rewards"] = {}
    return DATA["rewards"]


# ---------- referral ----------
def credit_referral(u: dict):
    """Called when a user finishes verification: counts one referral for whoever invited them."""
    ref = str(u.get("ref_by") or "")
    if not ref or u.get("ref_done"):
        return
    r = DATA["users"].get(ref)
    if r is None:
        return
    u["ref_done"] = True
    r["refs"] = int(r.get("refs", 0)) + 1
    mark_dirty()
    bot = BOT_REF.get("bot")
    if bot:
        try:
            asyncio.get_running_loop().create_task(_notify_ref(bot, int(ref), u.get("name", ""), r["refs"]))
        except RuntimeError:
            pass


async def _notify_ref(bot, ref_uid: int, name: str, total: int):
    try:
        text = T(ref_uid, "ref_new", name=name or "User", n=total)
        if can_claim(ref_uid):
            text += "\n\n" + T(ref_uid, "task_done_msg")
        await bot.send_message(ref_uid, text, reply_markup=menu_markup(ref_uid))
    except Exception:
        pass


async def bot_username(bot) -> str:
    if not BOT_REF.get("username"):
        BOT_REF["username"] = (await bot.get_me()).username
    return BOT_REF["username"]


def refs_available(u: dict) -> int:
    return int(u.get("refs", 0)) - int(u.get("refs_used", 0))


def can_claim(uid) -> bool:
    u = DATA["users"].get(str(uid))
    if not u:
        return False
    r = current_reward(u)
    return bool(r and int(r.get("need", 0)) <= refs_available(u))


def current_reward(u: dict):
    """Reward of the user's current task: the next task number after the last claimed one (oldest reward of that task)."""
    done = int(u.get("task_done", 0))
    pool = [r for r in rewards().values() if int(r.get("task", 1)) > done]
    if not pool:
        return None
    t = min(int(r.get("task", 1)) for r in pool)
    return min((r for r in pool if int(r.get("task", 1)) == t), key=lambda r: r.get("no", 0))


async def show_refer(q, ctx):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid), {})
    avail = refs_available(u)
    uname = await bot_username(ctx.bot)
    link = f"https://t.me/{uname}?start=ref_{uid}"
    text = T(uid, "refer_head", link=link, n=int(u.get("refs", 0)), avail=avail)
    rows = [[ibtn(T(uid, "btn_copy_link"), copy=link, style="primary")]]
    r = current_reward(u)
    if r:
        need = int(r.get("need", 0))
        if need <= avail:
            rows.append([ibtn(T(uid, "btn_claim"), cb="claim", style="success")])   # only when the current task is complete
        else:
            text += T(uid, "refer_next", task=int(r.get("task", 1)), have=avail, need=need)
    await q.edit_message_text(text, reply_markup=Markup(rows))


async def claim_reward(q, ctx):
    uid = q.from_user.id
    u = DATA["users"].get(str(uid))
    if u is None:
        return
    r = current_reward(u)
    if not r or int(r.get("need", 0)) > refs_available(u):
        await q.answer(T(uid, "claim_none"), show_alert=True)
        await ctx.bot.send_message(q.message.chat_id, T(uid, "claim_none"), reply_markup=menu_markup(uid))
        await show_refer(q, ctx)
        return
    # take one reward out of stock, finish the task and restart the refer count BEFORE any await (no double claim)
    rewards().pop(r["id"], None)
    u["task_done"] = int(r.get("task", 1))
    u["refs_used"] = int(u.get("refs", 0))
    if r.get("type") == "balance":
        try:
            amt = float(r.get("value", 0))
        except (TypeError, ValueError):
            amt = 0.0
        u["balance"] = round(balance_of(u) + amt, 4)
        msg = T(uid, "claim_balance", amt=f"{amt:.4f}", bal=f"{balance_of(u):.4f}")
    else:
        msg = T(uid, "claim_text", title=r.get("title", ""), value=r.get("value", ""))
    claims = DATA.get("claims")
    if not isinstance(claims, list):
        claims = []
    claims.append({"t": time.time(), "uid": uid, "name": u.get("name", ""), "title": r.get("title", ""),
                   "task": int(r.get("task", 1)), "type": r.get("type", "text"), "value": str(r.get("value", ""))})
    DATA["claims"] = claims[-50:]
    mark_dirty()
    await save_data()
    await q.answer("🎁")
    await ctx.bot.send_message(q.message.chat_id, msg, reply_markup=menu_markup(uid))
    await show_refer(q, ctx)


# ---------- traffic ----------
def add_traffic(it: dict, owner=None):
    key = it.get("key")
    if key and key in TRAFFIC_KEYS:
        return
    ms = _to_ms(it.get("time"))
    ts = ms / 1000 if ms else time.time()
    if ts < time.time() - TRAFFIC_WINDOW:
        return
    if owner is None and it.get("number"):
        owner = OWNERS.get(it["number"])
    d = describe(it, owner)
    rng = (str(it.get("range_name") or "").strip() or d["raw_range"].upper()
           or ((d["digits"][:6] + "XXX") if d["digits"] else "N/A"))
    if key:
        TRAFFIC_KEYS.add(key)
    TRAFFIC.append({"t": ts, "k": key or "", "svc": d["name"], "icon": d["icon"], "iso": d["iso"], "flag": d["flag"], "range": rng})


def build_traffic():
    now = time.time()
    cut = now - TRAFFIC_WINDOW
    TRAFFIC[:] = [r for r in TRAFFIC if r["t"] >= cut][-20000:]
    TRAFFIC_KEYS.clear()
    TRAFFIC_KEYS.update(r["k"] for r in TRAFFIC if r["k"])
    ctry, svc, rng = {}, {}, {}
    for r in TRAFFIC:
        a = (r["flag"], r["iso"])
        ctry[a] = ctry.get(a, 0) + 1
        b = (r["icon"], r["svc"])
        svc[b] = svc.get(b, 0) + 1
        c = (r["icon"], r["svc"], r["flag"], r["iso"], r["range"])
        rng[c] = rng.get(c, 0) + 1

    def top(d, n):
        return sorted(d.items(), key=lambda kv: -kv[1])[:n]

    TRAFFIC_SNAP.update(t=now, total=len(TRAFFIC), countries=top(ctry, 5), services=top(svc, 5), ranges=top(rng, 8))


def traffic_text(uid) -> str:
    S = TRAFFIC_SNAP
    head = T(uid, "traffic_title", m=TRAFFIC_WINDOW // 60)
    if not S["total"]:
        return head + "\n\n" + T(uid, "traffic_empty")
    lines = [head, "━━━━━━━━━━━━━━━━━━━━", f"📨 OTPs: {S['total']}", "", T(uid, "traffic_ctry")]
    for i, ((flag, iso), n) in enumerate(S["countries"], 1):
        lines.append(f"{i}. {flag} {iso} — {n}")
    lines += ["", T(uid, "traffic_svc")]
    for i, ((icon, name), n) in enumerate(S["services"], 1):
        lines.append(f"{i}. {icon} {name} — {n}")
    lines += ["", T(uid, "traffic_rng")]
    for i, ((icon, name, flag, iso, rng), n) in enumerate(S["ranges"], 1):
        lines.append(f"{i}. {icon} {name} · {flag} {iso} · {rng} — {n}")
    lines += ["━━━━━━━━━━━━━━━━━━━━", T(uid, "traffic_foot", time=fmt_time(S["t"], "%H:%M"))]
    return "\n".join(lines)


def traffic_markup(uid) -> Markup:
    return Markup([[ibtn(T(uid, "btn_traffic_ref"), cb="traffic", style="primary")]])


def register_view(chat_id, message_id, uid):
    TRAFFIC_VIEWS[(chat_id, message_id)] = {"uid": uid, "ts": time.time()}
    while len(TRAFFIC_VIEWS) > 300:
        TRAFFIC_VIEWS.pop(next(iter(TRAFFIC_VIEWS)), None)


async def send_traffic(message, ctx):
    uid = message.from_user.id
    if not TRAFFIC_SNAP["t"] or not TRAFFIC_SNAP["total"]:
        build_traffic()
    m = await message.reply_text(traffic_text(uid), reply_markup=traffic_markup(uid))
    register_view(m.chat_id, m.message_id, uid)


async def traffic_refresh(q, ctx):
    uid = q.from_user.id
    build_traffic()
    await safe_edit(q, traffic_text(uid), traffic_markup(uid))
    register_view(q.message.chat_id, q.message.message_id, uid)


async def refresh_views(bot):
    now = time.time()
    for key in list(TRAFFIC_VIEWS):
        v = TRAFFIC_VIEWS.get(key)
        if not v:
            continue
        if now - v["ts"] > TRAFFIC_VIEW_TTL:
            TRAFFIC_VIEWS.pop(key, None)
            continue
        try:
            await bot.edit_message_text(traffic_text(v["uid"]), chat_id=key[0], message_id=key[1], reply_markup=traffic_markup(v["uid"]))
        except RetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)
        except BadRequest as e:
            if "not modified" not in str(e).lower():
                TRAFFIC_VIEWS.pop(key, None)
        except Exception:
            TRAFFIC_VIEWS.pop(key, None)
        await asyncio.sleep(0.05)


async def traffic_loop(bot):
    while True:
        try:
            build_traffic()
            await refresh_views(bot)
        except Exception as e:
            print("traffic loop error:", type(e).__name__, e)
        await asyncio.sleep(TRAFFIC_EVERY)


# ---------- admin panel: rewards ----------
def page_rewards(flash: str = ""):
    tok = csrf_token()
    items = sorted(rewards().values(), key=lambda r: (int(r.get("task", 1)), r.get("no", 0)))
    rows = []
    for r in items:
        val = str(r.get("value", ""))
        shown = esc(val if len(val) <= 60 else val[:57] + "...")
        rows.append(f"<tr><td class='mono'>{esc(r['id'])}</td><td><b>{int(r.get('task', 1))}</b></td><td>{esc(r.get('title', '-'))}</td><td>{int(r.get('need', 0))}</td>"
                    f"<td>{esc(r.get('type', 'text'))}</td><td class='mono' style='font-size:12px;word-break:break-all'>{shown}</td>"
                    f"<td><form method='post' action='/rewards/delete/{esc(r['id'])}' style='display:inline' onsubmit=\"return confirm('Delete this reward?')\">"
                    f"<input type='hidden' name='t' value='{tok}'><button class='btn no sm'>Delete</button></form></td></tr>")
    stock = (f"<div class='tablebox'><table><tr><th>ID</th><th>Task</th><th>Title</th><th>Refers needed</th><th>Type</th><th>Value</th><th>Action</th></tr>{''.join(rows)}</table></div>"
             if rows else "<div class='card empty'>No rewards in stock.</div>")

    claims = DATA.get("claims") or []
    if isinstance(claims, dict):
        claims = [claims[k] for k in sorted(claims, key=lambda x: int(x) if str(x).isdigit() else 0)]
    crow = "".join(
        f"<tr><td class='mono'>{fmt_time(c.get('t', 0), '%m-%d %H:%M')}</td><td>{esc(c.get('name', '-'))} <span class='muted'>({esc(str(c.get('uid', '')))})</span></td>"
        f"<td>{esc(c.get('title', ''))}</td><td class='mono' style='font-size:12px;word-break:break-all'>{esc(str(c.get('value', ''))[:60])}</td></tr>"
        for c in reversed(claims[-20:]) if isinstance(c, dict))
    claims_html = (f"<div class='tablebox'><table><tr><th>Time</th><th>User</th><th>Reward</th><th>Value</th></tr>{crow}</table></div>"
                   if crow else "<p class='muted'>No claims yet.</p>")
    flash_html = f"<div class='card' style='background:rgba(57,230,193,.10);border-color:rgba(57,230,193,.22);color:#8df3dc;margin-bottom:16px'>{esc(flash)}</div>" if flash else ""

    content = f"""
    {flash_html}
    <div class="card" style="max-width:760px">
      <h3>Add rewards</h3>
      <p class="muted">Each line becomes ONE reward in stock. Users go through tasks in order (1, 2, 3...). When a user completes the current task (refers counted fresh for each task) and taps Claim, the bot takes one reward of that task, gives it to the user, removes it from stock, and the user moves to the next task.</p>
      <form method="post" action="/rewards/add">
        <input type="hidden" name="t" value="{tok}">
        <div class="row2">
          <div class="fg"><label class="f">Title</label><input type="text" name="title" placeholder="Netflix premium code" required></div>
          <div class="fg"><label class="f">Refers needed (0 = no refer needed)</label><input type="text" name="need" value="0"></div>
          <div class="fg"><label class="f">Task number (1st, 2nd, 3rd...)</label><input type="text" name="task" value="1"></div>
        </div>
        <div class="fg"><label class="f">Reward type</label>
          <select name="type">
            <option value="text">Text / code / link (sent to the user)</option>
            <option value="balance">Balance (USD added to user balance)</option>
          </select></div>
        <div class="fg"><label class="f">Rewards (one per line)</label>
          <textarea name="values" rows="6" placeholder="CODE-001&#10;CODE-002&#10;CODE-003"></textarea>
          <div class="hint">For balance type, each line is an amount, e.g. 0.5</div></div>
        <button class="btn ok" type="submit">Add to stock</button>
      </form>
    </div>
    <h3 style="margin-top:26px">Stock ({len(items)})</h3>{stock}
    <h3 style="margin-top:26px">Recent claims</h3>{claims_html}"""
    return render_page("Rewards", content, "/rewards")


async def web_rewards(request):
    return _html(page_rewards(request.query.get("m", "")))


async def web_reward_add(request):
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    title = str(form.get("title", "")).strip() or "Reward"
    try:
        need = max(0, int(str(form.get("need", "0")).strip()))
    except ValueError:
        need = 0
    try:
        task = max(1, int(str(form.get("task", "1")).strip()))
    except ValueError:
        task = 1
    rtype = "balance" if form.get("type") == "balance" else "text"
    lines = [ln.strip() for ln in str(form.get("values", "")).replace("\r", "").split("\n") if ln.strip()]
    added = 0
    for v in lines[:500]:
        if rtype == "balance":
            try:
                if float(v) <= 0:
                    continue
            except ValueError:
                continue
        DATA["rw_seq"] = DATA.get("rw_seq", 0) + 1
        rid = f"r{DATA['rw_seq']}"
        rewards()[rid] = {"id": rid, "no": DATA["rw_seq"], "title": title, "task": task, "need": need, "type": rtype, "value": v}
        added += 1
    if added:
        mark_dirty()
        await save_data()
    raise web.HTTPSeeOther(f"/rewards?m=Added+{added}+reward(s).")


async def web_reward_delete(request):
    key = request.match_info["key"]
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    if rewards().pop(key, None) is not None:
        mark_dirty()
        await save_data()
    raise web.HTTPSeeOther("/rewards?m=Deleted.")


# ---------- ban / delete users ----------
def banned_map() -> dict:
    if not isinstance(DATA.get("banned"), dict):
        DATA["banned"] = {}
    return DATA["banned"]


def is_banned(uid) -> bool:
    return str(uid) in banned_map()


async def notify_banned(bot, chat_id):
    try:
        await bot.send_message(chat_id, T(chat_id, "banned"), reply_markup=ReplyKeyboardRemove())
    except Exception:
        pass


async def web_user_action(request):
    from urllib.parse import quote_plus
    uid, action = request.match_info["uid"], request.match_info["action"]
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    bot = request.app["bot"]
    u = DATA["users"].get(uid)
    msg = "Done."
    if action == "ban":
        banned_map()[uid] = {"name": (u or {}).get("name", ""), "username": (u or {}).get("username", ""), "t": time.time()}
        mark_dirty()
        await save_data()
        msg = "User banned."
        if uid.isdigit():
            await notify_banned(bot, int(uid))
    elif action == "unban":
        if banned_map().pop(uid, None) is not None:
            mark_dirty()
            await save_data()
            if uid.isdigit():
                try:
                    await bot.send_message(int(uid), T(int(uid), "unbanned"))
                except Exception:
                    pass
        msg = "User unbanned."
    elif action == "delete":
        pending = any(str(w.get("uid")) == uid and w.get("status") == "pending" for w in DATA["withdrawals"].values())
        if pending:
            msg = "Cannot delete: this user has a pending withdrawal. Mark it Paid or Reject it first."
        elif u is None:
            msg = "User not found."
        else:
            DATA["users"].pop(uid, None)
            DATA["history"].pop(uid, None)
            if uid.isdigit():
                HISTORY.pop(int(uid), None)
                VERIFIED.pop(int(uid), None)
            for n in [n for n, o in OWNERS.items() if str(o.get("chat_id")) == uid]:
                OWNERS.pop(n, None)
            mark_dirty()
            await save_data()
            msg = "User deleted."
    raise web.HTTPSeeOther("/users?m=" + quote_plus(msg))


# ======================================================================
# AUTOMATIC WITHDRAW (USDT BEP20 from the bot wallet, via web3)
# ======================================================================
WITHDRAW_PRIVATE_KEY = _env("WITHDRAW_PRIVATE_KEY", "").strip()
BSC_RPC_URL = _env("BSC_RPC_URL", "https://bsc-dataseed.binance.org").strip()
USDT_CONTRACT = "0x55d398326f99059fF775485246999027B3197955"   # USDT (BSC-USD), 18 decimals
USDT_DECIMALS = 18
MIN_BNB_GAS = 0.0005
ERC20_ABI = [
    {"constant": True, "inputs": [{"name": "_owner", "type": "address"}], "name": "balanceOf",
     "outputs": [{"name": "", "type": "uint256"}], "type": "function"},
    {"constant": False, "inputs": [{"name": "_to", "type": "address"}, {"name": "_value", "type": "uint256"}],
     "name": "transfer", "outputs": [{"name": "", "type": "bool"}], "type": "function"},
]
_PAY_LOCK = asyncio.Lock()
_WALLET_CACHE: dict = {"t": 0.0, "v": None}


def wd_settings() -> dict:
    st = DATA.get("wd_settings")
    if not isinstance(st, dict):
        st = DATA["wd_settings"] = {}
    st.setdefault("auto", bool(WITHDRAW_PRIVATE_KEY))
    st.setdefault("max", 5.0)
    st.setdefault("daily", 50.0)
    return st


def user_wd_today(uid) -> float:
    today = day_str(time.time())
    return round(sum(float(w.get("amount", 0)) for w in DATA["withdrawals"].values()
                     if str(w.get("uid")) == str(uid) and w.get("status") in ("pending", "sending", "paid")
                     and day_str(w.get("created", 0)) == today), 4)


def auto_ready(uid, u: dict) -> bool:
    return False   # payouts are sent by hand through Binance Pay (UID), then marked Paid in the panel


def _tx_html(w: dict) -> str:
    out = ""
    if w.get("tx"):
        out += f"<br><a class='mono' style='font-size:11px;color:#4f8cff' href='https://bscscan.com/tx/{esc(w['tx'])}' target='_blank'>TX ↗</a>"
    if w.get("note"):
        out += f"<br><span class='muted' style='font-size:11px'>{esc(str(w['note']))}</span>"
    return out


def _w3():
    from web3 import Web3
    return Web3(Web3.HTTPProvider(BSC_RPC_URL, request_kwargs={"timeout": 30}))


def _usdt(w3):
    from web3 import Web3
    return w3.eth.contract(address=Web3.to_checksum_address(USDT_CONTRACT), abi=ERC20_ABI)


def wallet_info() -> dict:
    """Blocking: address + USDT/BNB balances of the bot wallet."""
    w3 = _w3()
    acct = w3.eth.account.from_key(WITHDRAW_PRIVATE_KEY)
    usdt = _usdt(w3).functions.balanceOf(acct.address).call() / 10 ** USDT_DECIMALS
    bnb = w3.eth.get_balance(acct.address) / 1e18
    return {"address": acct.address, "usdt": usdt, "bnb": bnb}


async def wallet_info_cached():
    return None   # no bot wallet: payouts go through Binance Pay (UID)
    if _WALLET_CACHE["v"] and time.time() - _WALLET_CACHE["t"] < 30:
        return _WALLET_CACHE["v"]
    try:
        v = await asyncio.wait_for(asyncio.to_thread(wallet_info), 20)
    except Exception as e:
        v = {"error": type(e).__name__}
    _WALLET_CACHE.update(t=time.time(), v=v)
    return v


def _pay_precheck(amount: float):
    """Blocking. Returns an error text, or None when it is safe to send."""
    w3 = _w3()
    if w3.eth.chain_id != 56:
        return "RPC is not BSC mainnet (check BSC_RPC_URL)"
    acct = w3.eth.account.from_key(WITHDRAW_PRIVATE_KEY)
    usdt = _usdt(w3).functions.balanceOf(acct.address).call() / 10 ** USDT_DECIMALS
    bnb = w3.eth.get_balance(acct.address) / 1e18
    if usdt + 1e-9 < amount:
        return f"Bot wallet USDT too low ({usdt:.2f})"
    if bnb < MIN_BNB_GAS:
        return f"Bot wallet BNB too low for gas ({bnb:.5f})"
    return None


def _broadcast(address: str, amount: float) -> str:
    """Blocking. Signs and sends the USDT transfer, returns the TX hash."""
    from decimal import Decimal
    from web3 import Web3
    w3 = _w3()
    acct = w3.eth.account.from_key(WITHDRAW_PRIVATE_KEY)
    to = Web3.to_checksum_address(address.lower())
    value = int(Decimal(str(amount)) * (10 ** USDT_DECIMALS))
    tx = _usdt(w3).functions.transfer(to, value).build_transaction({
        "from": acct.address, "nonce": w3.eth.get_transaction_count(acct.address, "pending"),
        "gasPrice": w3.eth.gas_price, "chainId": 56})
    signed = acct.sign_transaction(tx)
    raw = getattr(signed, "raw_transaction", None) or signed.rawTransaction
    h = w3.eth.send_raw_transaction(raw).hex()
    return h if h.startswith("0x") else "0x" + h


def _receipt(txh: str):
    """Blocking. 1 = success, 0 = reverted, None = not confirmed yet."""
    try:
        r = _w3().eth.wait_for_transaction_receipt(txh, timeout=120, poll_latency=3)
        return int(r["status"])
    except Exception:
        return None


async def admin_note(bot, text: str):
    if ADMIN_CHAT_ID:
        try:
            await bot.send_message(ADMIN_CHAT_ID, text)
        except Exception:
            pass


async def auto_pay(bot, key: str):
    async with _PAY_LOCK:                                   # one payout at a time (safe nonces)
        w = DATA["withdrawals"].get(key)
        if not w or w.get("status") != "pending" or w.get("tx"):
            return                                          # never pay the same request twice
        uid, no, amt = w["uid"], w["no"], float(w["amount"])
        try:
            err = await asyncio.wait_for(asyncio.to_thread(_pay_precheck, amt), 60)
        except Exception as e:
            err = f"Check failed ({type(e).__name__})"
        if err:
            w["note"] = err
            mark_dirty()
            await save_data()
            await admin_note(bot, f"⚠️ Auto withdraw #{no} is waiting (still pending): {err}")
            return
        w["status"], w["note"] = "sending", ""
        mark_dirty()
        await save_data()
        try:
            txh = await asyncio.wait_for(asyncio.to_thread(_broadcast, w["address"], amt), 90)
        except Exception as e:
            w["status"], w["note"] = "pending", f"Send error ({type(e).__name__}): check the wallet before Paid/Reject"
            mark_dirty()
            await save_data()
            await admin_note(bot, f"⚠️ Auto withdraw #{no}: send error ({type(e).__name__}). Left pending, check the wallet first.")
            return
        w["tx"] = txh
        mark_dirty()
        await save_data()
        status = await asyncio.to_thread(_receipt, txh)
        if status == 1:
            w["status"], w["done_at"] = "paid", time.time()
            mark_dirty()
            await save_data()
            try:
                await bot.send_message(uid, T(uid, "wd_paid_tx", no=no, amt=f"{amt:.4f}", link=f"https://bscscan.com/tx/{txh}"))
            except Exception:
                pass
        elif status == 0:
            w["status"], w["done_at"] = "failed", time.time()
            u = DATA["users"].get(str(uid))
            if u is not None:
                u["balance"] = round(balance_of(u) + amt, 4)
            mark_dirty()
            await save_data()
            try:
                await bot.send_message(uid, T(uid, "wd_failed", no=no, amt=f"{amt:.4f}"))
            except Exception:
                pass
            await admin_note(bot, f"❌ Auto withdraw #{no} FAILED on chain and was refunded to the user.\nhttps://bscscan.com/tx/{txh}")
        else:
            w["status"], w["note"] = "pending", "TX sent but not confirmed yet: check the TX before Paid/Reject"
            mark_dirty()
            await save_data()
            await admin_note(bot, f"⚠️ Auto withdraw #{no}: TX not confirmed yet (left pending, no refund).\nhttps://bscscan.com/tx/{txh}")


def wd_settings_card(info, flash: str = "") -> str:
    st = wd_settings()
    flash_html = f"<div class='card' style='background:rgba(57,230,193,.10);border-color:rgba(57,230,193,.22);color:#8df3dc;margin-bottom:16px'>{esc(flash)}</div>" if flash else ""
    return f"""{flash_html}
    <div class="card" style="max-width:760px;margin-bottom:20px">
      <h3>Withdraw (Binance Pay, by UID)</h3>
      <p class="muted">Users save their Binance UID. For each request open Binance, then Pay, Send, Binance ID. Send the USDT, then press <b>Paid</b> here. <b>Reject</b> returns the money to the user.</p>
      <form method="post" action="/withdrawals/settings">
        <input type="hidden" name="t" value="{csrf_token()}">
        <div class="row2">
          <div class="fg"><label class="f">Max per withdrawal (USDT)</label><input type="text" name="max" value="{st['max']:g}"></div>
          <div class="fg"><label class="f">Daily limit per user (USDT)</label><input type="text" name="daily" value="{st['daily']:g}"></div>
        </div>
        <button class="btn ok" type="submit">Save settings</button>
      </form>
    </div>"""


async def web_wd_settings(request):
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    st = wd_settings()
    st["auto"] = False
    for k in ("max", "daily"):
        try:
            v = float(str(form.get(k, "")).strip())
            if v > 0:
                st[k] = v
        except ValueError:
            pass
    mark_dirty()
    await save_data()
    raise web.HTTPSeeOther("/withdrawals?m=Settings+saved.")


# ======================================================================
# MAINTENANCE MODE (bot ON / OFF from the admin panel)
# ======================================================================
def maint() -> dict:
    m = DATA.get("maintenance")
    if not isinstance(m, dict):
        m = DATA["maintenance"] = {}
    m.setdefault("on", False)
    m.setdefault("msg", "")
    return m


def is_admin(uid) -> bool:
    try:
        return bool(ADMIN_CHAT_ID) and int(uid) == ADMIN_CHAT_ID
    except (TypeError, ValueError):
        return False


def maint_text(uid) -> str:
    return (maint().get("msg") or "").strip() or T(uid, "maint_default")


async def notify_maint(bot, chat_id):
    try:
        await bot.send_message(chat_id, maint_text(chat_id))
    except Exception:
        pass


def _pill() -> str:
    if maint()["on"]:
        return "<span class='pill off'>● Maintenance</span>"
    return "<span class='pill'>● Online</span>"


def maint_card() -> str:
    m = maint()
    on = bool(m["on"])
    state = ("<span class='badge b-failed'>Maintenance: bot is OFF for users</span>" if on
             else "<span class='badge b-paid'>Bot is ON</span>")
    btn = ("<button class='btn ok' name='action' value='off'>▶ Turn bot ON</button>" if on
           else "<button class='btn no' name='action' value='on' onclick=\"return confirm('Turn maintenance ON? Users will not be able to use the bot.')\">⏸ Maintenance ON (bot OFF)</button>")
    return f"""<div class="card" style="margin-bottom:20px;max-width:760px">
      <h3>Bot status &nbsp;{state}</h3>
      <form method="post" action="/maintenance">
        <input type="hidden" name="t" value="{csrf_token()}">
        <div class="fg"><label class="f">Maintenance message (optional, empty = default message)</label>
          <textarea name="msg" rows="2">{esc(m.get('msg', ''))}</textarea></div>
        {btn} <button class="btn" name="action" value="save">Save message</button>
      </form>
      <p class="hint">While maintenance is ON, users cannot use the bot (the admin account still can). OTPs for numbers that were already taken are still delivered.</p>
    </div>"""


async def web_maintenance(request):
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    m = maint()
    act = str(form.get("action", ""))
    m["msg"] = str(form.get("msg", "")).strip()[:500]
    if act == "on":
        m["on"] = True
    elif act == "off":
        m["on"] = False
    mark_dirty()
    await save_data()
    raise web.HTTPSeeOther("/")


# ======================================================================
# AUTO POST (stock + announcement, every N hours)
# ======================================================================
def autopost() -> dict:
    a = DATA.get("autopost")
    if not isinstance(a, dict):
        a = DATA["autopost"] = {}
    a.setdefault("on", False)
    a.setdefault("hours", 3.0)
    a.setdefault("stock_on", True)
    a.setdefault("qty_min", 1000)
    a.setdefault("qty_max", 2000)
    a.setdefault("services", "")          # comma separated names, empty = all services
    a.setdefault("ann_on", True)
    a.setdefault("ann_text", "")
    a.setdefault("bot_btn", True)
    a.setdefault("chan_btn", False)
    a.setdefault("buttons", "")
    a.setdefault("to_ch", True)
    a.setdefault("to_users", True)
    a.setdefault("next_run", 0.0)
    a.setdefault("last_run", 0.0)
    return a


def build_auto_stock(a: dict):
    svcs = list(DATA.get("manual_services", DEFAULT_SERVICES).values())
    want = [s.strip().lower() for s in str(a.get("services", "")).split(",") if s.strip()]
    if want:
        svcs = [s for s in svcs if s.get("name", "").lower() in want]
    if not svcs:
        return None
    lo, hi = sorted((int(a["qty_min"]), int(a["qty_max"])))
    lines = []
    for s in svcs:
        qty = random.randint(lo, hi)
        lines.append(f"{s.get('icon', '📩')} <b>{esc(s['name'].upper())}</b> : {qty:,}")
    text = "🔔 <b>NEW STOCK ADDED</b>\n\n<blockquote>" + "\n".join(lines) + "</blockquote>"
    rows = []
    if BOT_URL:
        rows.append([ibtn("🤖 NUMBER BOT", url=BOT_URL, style="primary")])
    return {"text": text, "photo": None, "markup": Markup(rows) if rows else None}


def build_auto_announce(a: dict):
    text = _clean(a.get("ann_text"))
    if not text:
        return None
    rows = []
    if a.get("bot_btn") and BOT_URL:
        rows.append([ibtn("🤖 Bot Link", url=BOT_URL, style="success")])
    if a.get("chan_btn") and CHANNEL_URL:
        rows.append([ibtn("📢 Channel", url=CHANNEL_URL, style="primary")])
    rows += parse_buttons(a.get("buttons", ""))
    return {"text": text, "photo": None, "markup": Markup(rows) if rows else None}


async def run_autopost(bot, test: bool = False) -> int:
    a = autopost()
    posts = []
    if a["stock_on"]:
        p = build_auto_stock(a)
        if p: posts.append(("auto-stock", p))
    if a["ann_on"]:
        p = build_auto_announce(a)
        if p: posts.append(("auto-announce", p))
    if not posts:
        return 0

    chats, labels = [], []
    if test:
        if ADMIN_CHAT_ID:
            chats.append(ADMIN_CHAT_ID)
            labels.append("me")
    else:
        if a["to_ch"]:
            chats += broadcast_channels()
            labels.append("channels")
        if a["to_users"]:
            banned = banned_map()
            for uid in DATA["users"]:
                if uid in banned:
                    continue
                try: chats.append(int(uid))
                except ValueError: pass
            labels.append("users")
    if not chats:
        return 0

    jobs = []
    for kind, post in posts:
        job = {"time": time.time(), "kind": kind, "targets": "+".join(labels),
               "total": len(chats), "sent": 0, "failed": 0, "status": "running"}
        BROADCASTS.insert(0, job)
        jobs.append((job, post))
    del BROADCASTS[20:]

    for cid in chats:                       # each chat gets stock first, then the announcement
        for job, post in jobs:
            ok = await send_post(bot, cid, post)
            job["sent" if ok else "failed"] += 1
        await asyncio.sleep(0.06)
    for job, _ in jobs:
        job["status"] = "done"
    return len(posts)


async def autopost_loop(bot):
    while True:
        await asyncio.sleep(20)
        try:
            a = autopost()
            if not a["on"] or maint()["on"]:
                continue
            now = time.time()
            gap = max(0.25, float(a["hours"])) * 3600
            if not a["next_run"]:
                a["next_run"] = now + gap
                mark_dirty()
                continue
            if now >= a["next_run"]:
                a["last_run"] = now
                a["next_run"] = now + gap
                mark_dirty()
                await save_data()
                await run_autopost(bot)
        except Exception:
            pass


def page_autopost(flash: str = "") -> str:
    a = autopost()
    if a["on"] and a["next_run"]:
        left = max(0, int((a["next_run"] - time.time()) // 60))
        state = (f"<span class='badge b-paid'>ON</span> &nbsp;next post: <b>{fmt_time(a['next_run'], '%m-%d %H:%M')}</b>"
                 f" (in {left // 60}h {left % 60}m)")
    elif a["on"]:
        state = "<span class='badge b-paid'>ON</span> &nbsp;starting soon"
    else:
        state = "<span class='badge b-failed'>OFF</span>"
    last = f"<p class='hint'>Last auto post: {fmt_time(a['last_run'], '%m-%d %H:%M:%S')}</p>" if a["last_run"] else ""
    flash_html = f"<div class='card' style='background:rgba(57,230,193,.10);border-color:rgba(57,230,193,.22);color:#8df3dc;margin-bottom:16px'>{esc(flash)}</div>" if flash else ""
    ck = lambda k: "checked" if a.get(k) else ""
    n_ch, n_us = len(broadcast_channels()), len(DATA["users"])
    content = f"""{flash_html}
    <div class="card" style="max-width:760px">
      <h3>Auto stock + announcement &nbsp;{state}</h3>{last}
      <form method="post" action="/autopost/save">
        <input type="hidden" name="t" value="{csrf_token()}">
        <div class="chk"><label><input type="checkbox" name="on" value="1" {ck('on')}> ⏰ Auto post ON</label></div>
        <div class="fg"><label class="f">Repeat every (hours)</label>
          <input type="text" name="hours" value="{a['hours']:g}"></div>

        <h3 style="margin-top:20px">1) Stock message</h3>
        <div class="chk"><label><input type="checkbox" name="stock_on" value="1" {ck('stock_on')}> 🔔 Send "NEW STOCK ADDED"</label></div>
        <div class="row2">
          <div class="fg"><label class="f">Min quantity</label><input type="text" name="qty_min" value="{a['qty_min']}"></div>
          <div class="fg"><label class="f">Max quantity</label><input type="text" name="qty_max" value="{a['qty_max']}"></div>
        </div>
        <div class="fg"><label class="f">Services (comma separated, empty = all services)</label>
          <input type="text" name="services" value="{esc(a['services'])}" placeholder="WhatsApp, Facebook, Imo"></div>
        <p class="hint">Each service gets a random quantity between min and max every time.</p>

        <h3 style="margin-top:20px">2) Announcement</h3>
        <div class="chk"><label><input type="checkbox" name="ann_on" value="1" {ck('ann_on')}> 📣 Send announcement</label></div>
        <div class="fg"><label class="f">Announcement text (you may use &lt;b&gt; &lt;i&gt; &lt;a href&gt; &lt;code&gt;)</label>
          <textarea name="ann_text" rows="5">{esc(a['ann_text'])}</textarea></div>
        <div class="chk">
          <label><input type="checkbox" name="bot_btn" value="1" {ck('bot_btn')}> 🤖 Bot Link button</label>
          <label><input type="checkbox" name="chan_btn" value="1" {ck('chan_btn')}> 📢 Channel button</label>
        </div>
        <div class="fg"><label class="f">Extra link buttons (one per line: Label | https://link)</label>
          <textarea name="buttons" rows="2">{esc(a['buttons'])}</textarea></div>

        <label class="f">Send to</label>
        <div class="chk">
          <label><input type="checkbox" name="to_ch" value="1" {ck('to_ch')}> 📢 All channels ({n_ch})</label>
          <label><input type="checkbox" name="to_users" value="1" {ck('to_users')}> 👥 All bot users ({n_us})</label>
        </div>

        <button class="btn ok" name="action" value="save" type="submit">Save settings</button>
        <button class="btn" name="action" value="test" type="submit">🧪 Send test to me</button>
        <button class="btn no" name="action" value="now" type="submit" onclick="return confirm('Send stock + announcement to everyone now?')">🚀 Send now to all</button>
      </form>
      <p class="hint">Banned users are skipped. Auto posting pauses while maintenance mode is ON. "Send test" needs ADMIN_CHAT_ID.</p>
    </div>"""
    return render_page("Auto Post", content, "/autopost")


async def web_autopost(request):
    return _html(page_autopost(request.query.get("m", "")))


async def web_autopost_save(request):
    from urllib.parse import quote_plus
    form = await request.post()
    if not _ok_token(form):
        return web.Response(status=403, text="Bad token")
    a = autopost()
    act = str(form.get("action", "save"))
    now = time.time()
    was_on, old_hours = a["on"], a["hours"]

    a["on"] = bool(form.get("on"))
    try:
        a["hours"] = min(168.0, max(0.25, float(str(form.get("hours", "3")).strip().replace(",", "."))))
    except ValueError:
        pass
    for k in ("qty_min", "qty_max"):
        try:
            a[k] = min(10_000_000, max(1, int(float(str(form.get(k, "")).strip()))))
        except ValueError:
            pass
    a["services"] = _clean(form.get("services"))[:300]
    a["ann_text"] = _clean(form.get("ann_text"))[:3500]
    a["buttons"] = _clean(form.get("buttons"))[:1000]
    for k in ("stock_on", "ann_on", "bot_btn", "chan_btn", "to_ch", "to_users"):
        a[k] = bool(form.get(k))

    if a["on"] and (not was_on or not a["next_run"] or a["hours"] != old_hours):
        a["next_run"] = now + a["hours"] * 3600
    if not a["on"]:
        a["next_run"] = 0.0
    mark_dirty()
    await save_data()

    bot = request.app["bot"]
    msg = "Settings saved."
    if act == "test":
        if ADMIN_CHAT_ID:
            asyncio.create_task(run_autopost(bot, test=True))
            msg = "Test sent to you."
        else:
            msg = "Set ADMIN_CHAT_ID to use the test button."
    elif act == "now":
        asyncio.create_task(run_autopost(bot))
        if a["on"]:
            a["next_run"] = now + a["hours"] * 3600
            mark_dirty()
        msg = "Sending to everyone now. Check the Broadcast page for progress."
    raise web.HTTPSeeOther("/autopost?m=" + quote_plus(msg))


async def post_init(app):
    await load_data()
    BOT_REF["bot"] = app.bot
    await app.bot.set_my_commands([])
    tasks = [asyncio.create_task(feed_loop(app.bot)), asyncio.create_task(saver()), asyncio.create_task(traffic_loop(app.bot)), asyncio.create_task(autopost_loop(app.bot))]
    if CHANNEL_ID: tasks.append(asyncio.create_task(channel_sender(app.bot)))
    app.bot_data["tasks"] = tasks
    runner = web.AppRunner(make_web_app(app.bot))
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    app.bot_data["runner"] = runner

async def post_shutdown(app):
    for t in app.bot_data.get("tasks", []): t.cancel()
    runner = app.bot_data.get("runner")
    if runner: await runner.cleanup()
    DATA["history"] = {str(k): v for k, v in HISTORY.items()}
    await save_data()

def main():
    app = (Application.builder().token(BOT_TOKEN).post_init(post_init).post_shutdown(post_shutdown).build())
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("addwallet", addwallet_cmd))
    app.add_handler(MessageHandler(filters.Text(MENU_TEXTS), on_menu_text))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.add_handler(CallbackQueryHandler(on_button))
    app.run_polling()

if __name__ == "__main__":
    main()
