"""
Telegram number / OTP bot + advanced web admin panel.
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
import secrets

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

BOT_NAME = _env("BOT_NAME", "My Number Bot")
# ডিফল্ট রেট 0.005 করা হলো
OTP_RATE = float(_env("OTP_RATE", "0.005"))
MIN_WITHDRAW = float(_env("MIN_WITHDRAW", "0.5"))
NUMBERS_PER_TAP = int(_env("NUMBERS_PER_TAP", "3"))

CHANNEL_ID = _env("CHANNEL_ID", "")
CHANNEL_URL = _env("CHANNEL_URL", "")
BOT_URL = _env("BOT_URL", "")
OTP_GROUP_URL = _env("OTP_GROUP_URL", "")

JOIN_CHANNELS = json.loads(_env("JOIN_CHANNELS", "") or "[]")

# ডিফল্ট সার্ভিস
DEFAULT_SERVICES = {
    "whatsapp":  {"name": "WhatsApp",  "icon": "💬", "style": "primary", "emoji_id": "", "all_countries": True, "ranges": []},
    "facebook":  {"name": "Facebook",  "icon": "📘", "style": "danger",  "emoji_id": "", "all_countries": False, "ranges": []},
    "telegram":  {"name": "Telegram",  "icon": "✈️", "style": "danger",  "emoji_id": "", "all_countries": False, "ranges": []},
    "instagram": {"name": "Instagram", "icon": "📸", "style": "primary", "emoji_id": "", "all_countries": False, "ranges": []},
    "imo":       {"name": "Imo",       "icon": "💙", "style": "primary", "emoji_id": "", "all_countries": False, "ranges": []},
}
MAX_RANGES = 3
OTHER_COUNTRIES = 6
SHOW_HEAD = 4
MASK_LEN = 3
SHOW_TAIL = 3
# ======================================================================

BASE_URL = BASE_URL.rstrip("/")
HEADERS = {"mauthapi": API_KEY}

FEED_EVERY = 5
CHANNEL_GAP = 3
VERIFY_TTL = 600
OWNER_TTL = 3 * 3600
SAVE_EVERY = 30
CONSOLE_ROWS = 10
CONSOLE_BUTTONS = 6
MAX_COUNTRIES = 60

VERIFIED: dict[int, float] = {}
OWNERS: dict[str, dict] = {}
HISTORY: dict[int, list] = {}
CHANNEL_Q: asyncio.Queue = asyncio.Queue(maxsize=300)

START_TIME = time.time()
DATA: dict = {"users": {}, "totals": {"otps": 0, "earned": 0.0}, "days": {}, "services": {},
              "countries": {}, "recent": [], "owners": OWNERS, "last_time": 0,
              "withdrawals": {}, "wd_seq": 0, "history": {}, "manual_services": DEFAULT_SERVICES, "processed_otp_keys": []}
DIRTY = False
DATA_REV = 0
SAVE_LOCK = asyncio.Lock()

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

async def call(method: str, path: str, json: dict | None = None) -> dict:
    try:
        async with httpx.AsyncClient(timeout=20) as client:
            r = await client.request(method, f"{BASE_URL}/{path}", headers=HEADERS, json=json)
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
        if s["name"].lower() in low:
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
    return f"${float(x):,.3f}"

# ----------------------------------------------------------------------
# Languages
# ----------------------------------------------------------------------
STR = {
    "en": {
        "btn_number": "⚡ Get Number", "btn_withdraw": "💳 Withdraw", "btn_history": "👤 My History",
        "btn_lang": "🌐 Language", "btn_help": "🆘 Help",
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
        "history_head": ("👤 My History\n━━━━━━━━━━━━━━━━━━━━\n🆔 User ID: {id}\n👤 Name: {name}\n📨 OTPs received: {n}\n💰 Balance: ${bal}\n👛 Wallet: {wallet}\n━━━━━━━━━━━━━━━━━━━━\n\n"),
        "history_none": "No recent OTPs.",
        "lang_title": "🌐 Select your language / ভাষা বাছুন:",
        "lang_set": "✅ Language set to English.",
        "wd_head": ("💳 Withdraw\n\n💰 Balance: ${bal}\n🏦 Network: BSC (BEP20)\n📉 Minimum: ${min}"),
        "wd_low": "\n\n❌ You need at least ${min} to withdraw.",
        "wd_btn_start": "💳 Withdraw Now",
        "wd_ask": "👛 Send your BSC (BEP20) wallet address (starts with 0x):",
        "wd_bad": "❌ Invalid address. It must start with 0x and be 42 characters long. Send it again:",
        "wd_confirm": ("Please confirm your withdrawal:\n\n💵 Amount: ${amt}\n🏦 Network: BEP20\n👛 Wallet: {addr}"),
        "wd_btn_confirm": "✅ Confirm", "wd_btn_cancel": "✖ Cancel",
        "wd_done": "✅ Request #{no} submitted!\n💵 Amount: ${amt}\n⏳ Status: Pending. We will pay you soon.",
        "wd_cancelled": "Cancelled.",
        "wd_low_now": "❌ Your balance is below the minimum (${min}).",
        "wd_paid": "✅ Withdrawal #{no} paid!\n💵 ${amt} was sent to your wallet.",
        "wd_rejected": "❌ Withdrawal #{no} was rejected.\n💰 ${amt} was returned to your balance.",
        "help": ("🆘 Help & Support\n━━━━━━━━━━━━━━━━━━━━\n\nFacing any problem? Our admin is ready to help you.\n\n👤 Admin: {admin}\n\n💳 Add your wallet: /addwallet\n\n📩 Tap the button below and send your message.\n⏱ We reply as soon as possible.\n\n━━━━━━━━━━━━━━━━━━━━"),
        "help_none": "🆘 Help\n\nAdmin contact is not set yet.",
        "btn_contact": "💬 Contact Admin", "error": "Error: {msg}",
        "wallet_none": "Not added",
        "wallet_ask": "👛 Send your BSC (BEP20) wallet address (starts with 0x):",
        "wallet_bad": "❌ Invalid address. It must start with 0x and be 42 characters long. Send it again:",
        "wallet_confirm": ("Please check your wallet address:\\n\\n👛 {addr}\\n🏦 Network: BSC (BEP20)\\n\\nIs it correct?"),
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
        "history_head": ("👤 আমার হিস্ট্রি\n━━━━━━━━━━━━━━━━━━━━\n🆔 ইউজার আইডি: {id}\n👤 নাম: {name}\n📨 পাওয়া OTP: {n}\n💰 ব্যালেন্স: ${bal}\n👛 ওয়ালেট: {wallet}\n━━━━━━━━━━━━━━━━━━━━\n\n"),
        "history_none": "সাম্প্রতিক কোনো OTP নেই।",
        "lang_title": "🌐 আপনার ভাষা বাছুন / Select your language:",
        "lang_set": "✅ ভাষা বাংলা করা হয়েছে।",
        "wd_head": ("💳 উইথড্র\n\n💰 ব্যালেন্স: ${bal}\n🏦 নেটওয়ার্ক: BSC (BEP20)\n📉 সর্বনিম্ন: ${min}"),
        "wd_low": "\n\n❌ উইথড্র করতে অন্তত ${min} লাগবে।",
        "wd_btn_start": "💳 এখনই উইথড্র করুন",
        "wd_ask": "👛 আপনার BSC (BEP20) ওয়ালেট অ্যাড্রেস পাঠান (0x দিয়ে শুরু):",
        "wd_bad": "❌ অ্যাড্রেস ঠিক নয়। এটা 0x দিয়ে শুরু আর ৪২ অক্ষরের হতে হবে। আবার পাঠান:",
        "wd_confirm": ("উইথড্র কনফার্ম করুন:\n\n💵 পরিমাণ: ${amt}\n🏦 নেটওয়ার্ক: BEP20\n👛 ওয়ালেট: {addr}"),
        "wd_btn_confirm": "✅ কনফার্ম", "wd_btn_cancel": "✖ বাতিল",
        "wd_done": "✅ রিকুয়েস্ট #{no} জমা হয়েছে!\n💵 পরিমাণ: ${amt}\n⏳ অবস্থা: পেন্ডিং। শীঘ্রই পেমেন্ট করা হবে।",
        "wd_cancelled": "বাতিল করা হয়েছে।",
        "wd_low_now": "❌ আপনার ব্যালেন্স সর্বনিম্ন (${min}) এর কম।",
        "wd_paid": "✅ উইথড্র #{no} পেমেন্ট হয়েছে!\n💵 ${amt} আপনার ওয়ালেটে পাঠানো হয়েছে।",
        "wd_rejected": "❌ উইথড্র #{no} বাতিল হয়েছে।\n💰 ${amt} আপনার ব্যালেন্সে ফেরত গেছে।",
        "help": ("🆘 সাহায্য ও সাপোর্ট\n━━━━━━━━━━━━━━━━━━━━\n\nকোনো সমস্যায় পড়েছেন? আমাদের অ্যাডমিন আপনাকে সাহায্য করতে প্রস্তুত।\n\n👤 অ্যাডমিন: {admin}\n\n💳 ওয়ালেট যোগ করুন: /addwallet\n\n📩 নিচের বাটনে চেপে আপনার মেসেজ পাঠান।\n⏱ আমরা যত দ্রুত সম্ভব উত্তর দেব।\n\n━━━━━━━━━━━━━━━━━━━━"),
        "help_none": "🆘 সাহায্য\n\nঅ্যাডমিনের যোগাযোগ এখনো সেট করা হয়নি।",
        "btn_contact": "💬 অ্যাডমিনকে মেসেজ করুন", "error": "ত্রুটি: {msg}",
        "wallet_none": "যোগ করা হয়নি",
        "wallet_ask": "👛 আপনার BSC (BEP20) ওয়ালেট অ্যাড্রেস পাঠান (0x দিয়ে শুরু):",
        "wallet_bad": "❌ অ্যাড্রেস ঠিক নয়। এটা 0x দিয়ে শুরু আর ৪২ অক্ষরের হতে হবে। আবার পাঠান:",
        "wallet_confirm": ("আপনার ওয়ালেট অ্যাড্রেসটা দেখে নিন:\\n\\n👛 {addr}\\n🏦 নেটওয়ার্ক: BSC (BEP20)\\n\\nঠিক আছে?"),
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
    await q.edit_message_text(text, reply_markup=Markup([[ibtn(T(uid, "wd_btn_confirm"), cb="wd_ok", style="success"), ibtn(T(uid, "wd_btn_cancel"), cb="wd_no", style="danger")]]))

async def addwallet_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx): return
    ctx.user_data["await"] = "wallet"
    await update.message.reply_text(T(update.effective_user.id, "wallet_ask"))

async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not await ensure_access(update, ctx): return
    if ctx.user_data.get("await") != "wallet": return
    uid = update.effective_user.id
    addr = (update.message.text or "").strip()
    if not re.fullmatch(r"0x[a-fA-F0-9]{40}", addr):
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
        "amount": amt, "address": addr, "network": "BEP20", "status": "pending", "created": time.time()}
    mark_dirty()
    await save_data()
    await q.edit_message_text(T(uid, "wd_done", no=no, amt=f"{amt:.2f}"))
    if ADMIN_CHAT_ID:
        try:
            who = u.get("name", "") + (f" (@{u['username']})" if u.get("username") else "")
            await ctx.bot.send_message(ADMIN_CHAT_ID, f"💳 New withdrawal #{no}\n👤 {who} · id {uid}\n💵 ${amt:.2f}\n🏦 BSC (BEP20)\n👛 {addr}\n\nOpen the admin panel to mark it Paid or Reject.")
        except Exception: pass

async def wd_cancel(q, ctx):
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
    res = await call("GET", "liveaccess")
    
    services_api = (res.get("data") or {}).get("services", []) if code_of(res) == 200 else []
    entry = next((s for s in services_api if str(s.get("sid", "")).lower() == svc["name"].lower()), None)

    range_hits, country_hits = await service_activity(svc["name"])
    
    # ম্যানুয়াল রেঞ্জ এবং API রেঞ্জ একসাথে মেশানো হচ্ছে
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
    rid = re.sub(r"[^0-9]", "", rng)

    results = await asyncio.gather(*[call("POST", "getnum", {"rid": rid}) for _ in range(NUMBERS_PER_TAP)])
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
    res = await call("GET", "console")
    back = [ibtn(T(uid, "btn_refresh"), cb="console", style="primary"), ibtn(T(uid, "btn_back2"), cb="back_svc", style="primary")]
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
        if key in seen or len(rows) >= CONSOLE_BUTTONS: continue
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
    head = T(uid, "history_head", id=uid, name=u.get("name") or q.from_user.full_name, n=u.get("otps", 0), bal=f"{balance_of(u):.2f}", wallet=u.get("wallet") or T(uid, "wallet_none"))
    rows = HISTORY.get(q.message.chat_id, [])[-10:][::-1]
    if not rows:
        await q.edit_message_text(head + T(uid, "history_none"))
        return
    lines = [f"{r['flag']} {r['svc']} {r['number']}\n   🔑 {r['code']} · {ago(int(r['time'] * 1000))}" for r in rows]
    await q.edit_message_text(head + "\n\n".join(lines))

# ----------------------------------------------------------------------
# OTP delivery
# ----------------------------------------------------------------------
async def collect_feed():
    items, keys = [], set()
    own = await fetch_otps()
    own_ok = own is not None
    for o in own or []:
        key = hashlib.sha256("|".join(map(str, (o.get("time"), o.get("number"), o.get("message")))).encode("utf-8", "replace")).hexdigest()
        if key in keys: continue
        keys.add(key)
        items.append({"key": key, "time": o.get("time", 0), "number": str(o.get("number", "")), "message": str(o.get("message", "")), "range": None, "sid": None})

    console_ok = False
    if CHANNEL_ID:
        res = await call("GET", "console")
        console_ok = code_of(res) == 200
        if console_ok:
            for h in (res.get("data") or {}).get("hits", []):
                key = hashlib.sha256("|".join(map(str, (h.get("time"), h.get("sid"), h.get("range"), h.get("message")))).encode("utf-8", "replace")).hexdigest()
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
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    svc = services.get(owner["svc"]) or {"name": owner["svc"], "icon": "📩"}
    code = extract_code(msg)
    head = f"{flag} {svc['name']} {number}"
    if code:
        text, markup = head, Markup([[ibtn(f"{svc.get('icon', '📩')} {code}", copy=code, style="success")]])
    else:
        text, markup = f"{head}\n{msg}", None
    await bot.send_message(owner["chat_id"], text, reply_markup=markup)
    chat_id = owner["chat_id"]
    rows = HISTORY.setdefault(chat_id, [])
    rows.append({"time": time.time(), "flag": flag, "svc": svc["name"], "number": number, "code": code or msg[:30]})
    del rows[:-30]
    DATA["history"][str(chat_id)] = rows
    mark_dirty()

async def handle_new_otp(bot, it: dict):
    processed = DATA.setdefault("processed_otp_keys", [])
    event_key = it.get("key")
    if event_key and event_key in processed:
        return
    if event_key:
        processed.append(event_key)
        del processed[:-2000]
        mark_dirty()
    owner = OWNERS.get(it["number"]) if it.get("number") else None
    if it.get("number"): record_otp(it, owner)
    if owner:
        try: await deliver_to_owner(bot, owner, it)
        except Exception: pass
    if CHANNEL_ID: enqueue_channel(build_channel_post(it, owner))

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
                    for it in catch_up: await handle_new_otp(bot, it)
            else:
                fresh = [i for i in items if i["key"] not in seen]
                seen.update(i["key"] for i in items)
                if len(seen) > 3000: seen = {i["key"] for i in items}
                for it in fresh: await handle_new_otp(bot, it)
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
    global DIRTY, DATA_REV
    DIRTY = True
    DATA_REV += 1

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
    if not isinstance(DATA.get("processed_otp_keys"), list): DATA["processed_otp_keys"] = []
    DATA["owners"] = OWNERS
    
    # If manual_services is empty in DB, populate default
    if not DATA["manual_services"]:
        DATA["manual_services"] = DEFAULT_SERVICES
        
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
    async with SAVE_LOCK:
        DATA["history"] = {str(k): v for k, v in HISTORY.items()}
        revision = DATA_REV
        body = json.dumps(DATA, ensure_ascii=False)
        try:
            async with httpx.AsyncClient(timeout=20) as c:
                r = await c.put(_fb_url(), params=await _fb_params(), content=body,
                                headers={"Content-Type": "application/json"})
                r.raise_for_status()
            DIRTY = DATA_REV != revision
        except Exception as e:
            DIRTY = True
            print("Firebase save failed:", type(e).__name__,
                  getattr(getattr(e, "response", None), "status_code", ""))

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
        DATA["users"][uid] = {"name": name, "username": uname, "joined": time.time(), "verified": False, "otps": 0, "earned": 0.0, "balance": 0.0, "lang": "en", "wallet": ""}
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
    d = describe(it, owner)
    now = time.time()
    day = time.strftime("%Y-%m-%d", time.gmtime(now))
    T_ = DATA["totals"]
    T_["otps"] += 1
    T_["earned"] = round(T_["earned"] + OTP_RATE, 4)
    row = DATA["days"].setdefault(day, {"otps": 0, "earned": 0.0})
    row["otps"] += 1
    row["earned"] = round(row["earned"] + OTP_RATE, 4)
    for k in sorted(DATA["days"])[:-60]: del DATA["days"][k]
    DATA["services"][d["name"]] = DATA["services"].get(d["name"], 0) + 1
    DATA["countries"][d["iso"]] = DATA["countries"].get(d["iso"], 0) + 1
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
# NEW ADMIN WEB PANEL (3-dot menu + Beautiful UI)
# ======================================================================
esc = html.escape

WEB_CSS = """
<style>
:root { --bg: #0f1419; --surface: #18202a; --border: #243140; --text: #e6edf3; --muted: #8fa3b8; --primary: #3b82f6; --success: #22c55e; --danger: #ef4444; --warning: #f59e0b; }
body { margin: 0; background: var(--bg); color: var(--text); font: 14px/1.5 system-ui, sans-serif; }
a { color: var(--primary); text-decoration: none; }
.topbar { background: var(--surface); padding: 12px 20px; display: flex; justify-content: space-between; align-items: center; border-bottom: 1px solid var(--border); position: sticky; top: 0; z-index: 100; }
.topbar h1 { font-size: 18px; margin: 0; display: flex; align-items: center; gap: 10px; }
.menu-container { position: relative; }
.menu-btn { background: none; border: none; color: var(--text); font-size: 24px; cursor: pointer; padding: 0 10px; }
.dropdown { display: none; position: absolute; right: 0; top: 100%; background: var(--surface); border: 1px solid var(--border); border-radius: 8px; min-width: 180px; box-shadow: 0 4px 12px rgba(0,0,0,0.5); overflow: hidden; }
.dropdown a { display: block; padding: 10px 15px; color: var(--text); font-size: 14px; border-bottom: 1px solid var(--border); }
.dropdown a:hover { background: var(--border); }
.menu-container:hover .dropdown { display: block; }
.container { max-width: 1200px; margin: 20px auto; padding: 0 20px; }
.grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(180px, 1fr)); gap: 15px; margin-bottom: 30px; }
.card { background: var(--surface); border: 1px solid var(--border); border-radius: 12px; padding: 16px; }
.card .k { color: var(--muted); font-size: 12px; text-transform: uppercase; letter-spacing: 0.5px; }
.card .v { font-size: 24px; font-weight: 700; margin-top: 5px; }
table { width: 100%; border-collapse: collapse; background: var(--surface); border-radius: 12px; overflow: hidden; margin-bottom: 20px; }
th, td { padding: 12px 15px; text-align: left; border-bottom: 1px solid var(--border); }
th { background: var(--bg); color: var(--muted); font-weight: 600; font-size: 12px; text-transform: uppercase; letter-spacing: 0.5px; }
.btn { display: inline-block; padding: 6px 12px; border-radius: 6px; font-weight: 600; border: none; cursor: pointer; font-size: 12px; }
.btn-ok { background: var(--success); color: white; }
.btn-no { background: var(--danger); color: white; }
.badge { padding: 4px 8px; border-radius: 20px; font-size: 11px; font-weight: 700; }
.badge-pending { background: rgba(245, 158, 11, 0.2); color: var(--warning); }
.badge-paid { background: rgba(34, 197, 94, 0.2); color: var(--success); }
.badge-rejected { background: rgba(239, 68, 68, 0.2); color: var(--danger); }
/* Telegram Message Style for OTP Logs */
.otp-list { display: flex; flex-direction: column; gap: 10px; }
.otp-msg { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 12px; position: relative; }
.otp-header { display: flex; justify-content: space-between; margin-bottom: 6px; font-size: 12px; color: var(--muted); }
.otp-badge { background: var(--bg); padding: 2px 8px; border-radius: 4px; font-weight: 600; color: var(--text); border: 1px solid var(--border); }
.otp-content { font-size: 14px; margin-bottom: 6px; }
.otp-content .sid { color: var(--primary); font-weight: 700; }
.otp-content .range { font-weight: 600; }
.otp-code { display: inline-block; background: rgba(255,255,255,0.05); border: 1px dashed var(--border); padding: 6px 10px; border-radius: 6px; font-family: monospace; font-size: 14px; letter-spacing: 1px; margin-top: 4px; }
</style>
<script>
function toggleMenu() { document.getElementById('dropdown').classList.toggle('show'); }
window.onclick = function(event) { if (!event.target.matches('.menu-btn')) { var d = document.getElementById('dropdown'); if (d.classList.contains('show')) d.classList.remove('show'); } }
</script>
"""

def render_page(title: str, content: str) -> str:
    return f"""<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{esc(title)} — Admin</title>{WEB_CSS}</head><body>
<div class="topbar">
  <h1>📊 {esc(BOT_NAME)}</h1>
  <div class="menu-container">
    <button class="menu-btn" onclick="toggleMenu()">⋮</button>
    <div class="dropdown" id="dropdown">
      <a href="/">🏠 Dashboard</a>
      <a href="/withdrawals">💳 Withdrawals</a>
      <a href="/otp-logs">📨 OTP Logs</a>
      <a href="/services">⚙️ Services & Ranges</a>
      <a href="/users">👤 Users</a>
    </div>
  </div>
</div>
<div class="container">{content}</div>
</body></html>"""

def stats_snapshot() -> dict:
    T_ = DATA["totals"]
    today = time.strftime("%Y-%m-%d", time.gmtime())
    td = DATA["days"].get(today, {"otps": 0, "earned": 0.0})
    users = DATA["users"]
    wds = list(DATA["withdrawals"].values())
    return {
        "total_otps": T_["otps"], "total_earned": T_["earned"], "today_otps": td["otps"], "today_earned": td["earned"],
        "users": len(users), "verified": sum(1 for u in users.values() if u.get("verified")),
        "active_numbers": len(OWNERS), "otp_rate": OTP_RATE,
        "pending_withdrawals": sum(1 for w in wds if w["status"] == "pending"),
        "pending_amount": round(sum(w["amount"] for w in wds if w["status"] == "pending"), 4),
        "paid_amount": round(sum(w["amount"] for w in wds if w["status"] == "paid"), 4),
        "uptime": f"{int(time.time() - START_TIME) // 86400}d {int(time.time() - START_TIME) % 86400 // 3600}h {int(time.time() - START_TIME) % 3600 // 60}m"
    }

def page_dashboard():
    S = stats_snapshot()
    cards = [("Total OTPs", S["total_otps"]), ("Total Earning", money(S["total_earned"])), ("Today OTPs", S["today_otps"]), ("Today Earning", money(S["today_earned"])), ("Users", S["users"]), ("Verified", S["verified"]), ("Active Numbers", S["active_numbers"]), ("Rate/OTP", money(S["otp_rate"])), ("Pending WDs", f"{S['pending_withdrawals']} ({money(S['pending_amount'])})"), ("Paid Out", money(S["paid_amount"])), ("Uptime", S["uptime"])]
    cards_html = "".join(f"<div class='card'><div class='k'>{esc(k)}</div><div class='v'>{esc(str(v))}</div></div>" for k, v in cards)
    
    return render_page("Dashboard", f"""
    <h2 style="margin-top:0;">Overview</h2>
    <div class="grid">{cards_html}</div>
    """)

def page_withdrawals():
    items = sorted(DATA["withdrawals"].items(), key=lambda kv: (kv[1]["status"] != "pending", -kv[1].get("created", 0)))[:100]
    tok = csrf_token()
    rows = []
    for key, w in items:
        who = esc(w.get("name", "-")) + (f" (@{esc(w['username'])})" if w.get("username") else "")
        if w["status"] == "pending":
            act = (f"<form method='post' action='/wd/{esc(key)}/paid' style='display:inline'><input type='hidden' name='t' value='{tok}'><button class='btn btn-ok'>Paid</button></form> "
                   f"<form method='post' action='/wd/{esc(key)}/reject' style='display:inline' onsubmit=\"return confirm('Reject?')\"><input type='hidden' name='t' value='{tok}'><button class='btn btn-no'>Reject</button></form>")
        else:
            act = "—"
        badge_cls = f"badge-{w['status']}"
        rows.append(f"<tr><td>#{w['no']}</td><td>{who}</td><td>{money(w['amount'])}</td><td style='font-family:monospace;'>{esc(w['address'])}</td><td><span class='badge {badge_cls}'>{w['status']}</span></td><td>{time.strftime('%Y-%m-%d %H:%M', time.gmtime(w.get('created', 0)))}</td><td>{act}</td></tr>")
    
    table = f"<table><tr><th>No</th><th>User</th><th>Amount</th><th>Wallet</th><th>Status</th><th>Time</th><th>Action</th></tr>{''.join(rows)}</table>" if rows else "<p class='muted'>No withdrawals yet.</p>"
    return render_page("Withdrawals", f"<h2>💳 Withdrawals</h2>{table}")

def page_otp_logs():
    recent = DATA.get("recent", [])[-100:][::-1]
    rows = []
    for r in recent:
        svc_name = r.get("svc", "-")
        sid = r.get("sid", "")
        prefix = r.get("range", "")
        msg = r.get("msg", "")
        code = extract_code(msg)
        code_html = f"<div class='otp-code'>{esc(code)}</div>" if code else ""
        
        rows.append(f"""
        <div class="otp-msg">
            <div class="otp-header">
                <span>{time.strftime('%H:%M:%S', time.gmtime(r['t']))}</span>
                <span class="otp-badge">{esc(sid) if sid else 'API'}</span>
            </div>
            <div class="otp-content">
                <span class="sid">{esc(svc_name)}</span> :: <span class="range">{esc(prefix) if prefix else 'N/A'}</span>
            </div>
            <div style="font-size:12px; color:var(--muted); margin-bottom:8px; word-break:break-all;">
                ➡ {esc(hide_numbers(msg))}
            </div>
            {code_html}
        </div>""")
    
    content = f"<div class='otp-list'>{''.join(rows)}</div>" if rows else "<p class='muted'>No recent OTPs.</p>"
    return render_page("OTP Logs", f"<h2>📨 OTP Logs (Last 100)</h2>{content}")

def page_services():
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    tok = csrf_token()
    rows = []
    for key, s in services.items():
        ranges_str = ", ".join(s.get("ranges", []))
        rows.append(f"<tr><td><b>{esc(key)}</b></td><td>{esc(s.get('icon', ''))} {esc(s['name'])}</td><td>{esc(ranges_str)}</td><td><a href='/services/edit/{esc(key)}'>Edit</a></td></tr>")
    
    table = f"<table><tr><th>Key</th><th>Name</th><th>Manual Ranges</th><th>Action</th></tr>{''.join(rows)}</table>"
    content = f"""
    <h2>⚙️ Manage Services & Ranges</h2>
    <p style="color:var(--muted)">Add manual ranges here. They will be merged with the provider's ranges. Format: 880170, 447400 (digits only).</p>
    {table}
    <hr style="border-color:var(--border); margin:20px 0;">
    <h3>Add New Service</h3>
    <form method="post" action="/services/add" style="display:flex; gap:10px; flex-wrap:wrap;">
        <input type="hidden" name="t" value="{tok}">
        <input type="text" name="key" placeholder="Key (e.g. telegram)" required style="padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white;">
        <input type="text" name="name" placeholder="Name (e.g. Telegram)" required style="padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white;">
        <input type="text" name="icon" placeholder="Icon (e.g. ✈️)" style="padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white;">
        <input type="text" name="ranges" placeholder="Ranges (comma separated)" style="padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white; flex:1;">
        <button type="submit" class="btn btn-ok">Add Service</button>
    </form>
    """
    return render_page("Services", content)

def page_service_edit(key):
    services = DATA.get("manual_services", DEFAULT_SERVICES)
    s = services.get(key)
    if not s: return render_page("Error", "<p>Service not found.</p>")
    
    ranges_str = ", ".join(s.get("ranges", []))
    content = f"""
    <h2>Edit Service: {esc(s['name'])}</h2>
    <form method="post" action="/services/edit/{esc(key)}" style="display:flex; flex-direction:column; gap:15px; max-width:400px;">
        <input type="hidden" name="t" value="{csrf_token()}">
        <label>Name: <input type="text" name="name" value="{esc(s['name'])}" style="width:100%; padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white;"></label>
        <label>Icon: <input type="text" name="icon" value="{esc(s.get('icon', ''))}" style="width:100%; padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white;"></label>
        <label>Manual Ranges (comma separated):<br>
            <textarea name="ranges" rows="4" style="width:100%; padding:8px; border-radius:6px; border:1px solid var(--border); background:var(--bg); color:white;">{esc(ranges_str)}</textarea>
        </label>
        <button type="submit" class="btn btn-ok" style="padding:10px;">Save Changes</button>
    </form>
    """
    return render_page("Edit Service", content)

def page_users():
    top = sorted(DATA["users"].items(), key=lambda kv: -kv[1].get("earned", 0))[:100]
    rows = []
    for uid, u in top:
        rows.append(f"<tr><td>{esc(u.get('name', '-'))}</td><td>@{esc(u.get('username', '-'))}</td><td>{u.get('otps', 0)}</td><td>{money(u.get('earned', 0))}</td><td>{money(balance_of(u))}</td><td>{'✅' if u.get('verified') else '—'}</td></tr>")
    table = f"<table><tr><th>Name</th><th>Username</th><th>OTPs</th><th>Earned</th><th>Balance</th><th>Verified</th></tr>{''.join(rows)}</table>"
    return render_page("Users", f"<h2>👤 Top Users</h2>{table}")

# ----------------------------------------------------------------------
# Web Routes
# ----------------------------------------------------------------------
_CSRF_SECRET = secrets.token_bytes(32)

def csrf_token() -> str:
    return hmac.new(_CSRF_SECRET, ADMIN_PASS.encode(), hashlib.sha256).hexdigest()

@web.middleware
async def auth_mw(request, handler):
    if request.path == "/health": return await handler(request)
    if not ADMIN_PASS: return web.Response(status=503, text="Admin panel disabled: set ADMIN_PASS.")
    user = pw = ""
    hdr = request.headers.get("Authorization", "")
    if hdr.startswith("Basic "):
        try: user, _, pw = base64.b64decode(hdr[6:]).decode("utf-8").partition(":")
        except Exception: pass
    if not (hmac.compare_digest(user.encode(), ADMIN_USER.encode()) and hmac.compare_digest(pw.encode(), ADMIN_PASS.encode())):
        return web.Response(status=401, text="Unauthorized", headers={"WWW-Authenticate": 'Basic realm="Admin"'})
    return await handler(request)

async def web_dashboard(request): return web.Response(text=page_dashboard(), content_type="text/html")
async def web_withdrawals(request): return web.Response(text=page_withdrawals(), content_type="text/html")
async def web_otp_logs(request): return web.Response(text=page_otp_logs(), content_type="text/html")
async def web_users(request): return web.Response(text=page_users(), content_type="text/html")
async def web_services(request): return web.Response(text=page_services(), content_type="text/html")
async def web_service_edit(request): return web.Response(text=page_service_edit(request.match_info["key"]), content_type="text/html")
async def web_health(request): return web.Response(text="ok")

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
            if u is not None: u["balance"] = round(balance_of(u) + w["amount"], 4)
            msg = T(uid, "wd_rejected", no=w["no"], amt=f"{w['amount']:.2f}")
        w["done_at"] = time.time()
        mark_dirty()
        await save_data()
        try: await request.app["bot"].send_message(uid, msg)
        except Exception: pass
    raise web.HTTPSeeOther("/withdrawals")

async def web_service_add(request):
    form = await request.post()
    if not hmac.compare_digest(str(form.get("t", "")), csrf_token()):
        return web.Response(status=403, text="Bad token")
    key = form.get("key", "").strip().lower()
    name = form.get("name", "").strip()
    icon = form.get("icon", "📩").strip() or "📩"
    ranges = [r.strip() for r in form.get("ranges", "").split(",") if r.strip()]
    if (key and re.fullmatch(r"[a-z0-9_-]{1,40}", key) and name
            and len(name) <= 80 and len(icon) <= 16
            and len(ranges) <= 200 and all(re.fullmatch(r"\+?\d{1,8}", r) for r in ranges)):
        DATA["manual_services"][key] = {"name": name, "icon": icon, "style": "primary", "emoji_id": "", "all_countries": False, "ranges": ranges}
        mark_dirty()
        await save_data()
    raise web.HTTPSeeOther("/services")

async def web_service_edit_action(request):
    key = request.match_info["key"]
    form = await request.post()
    if not hmac.compare_digest(str(form.get("t", "")), csrf_token()):
        return web.Response(status=403, text="Bad token")
    s = DATA["manual_services"].get(key)
    if s:
        new_name = form.get("name", s["name"]).strip()
        new_icon = form.get("icon", s["icon"]).strip()
        new_ranges = [r.strip() for r in form.get("ranges", "").split(",") if r.strip()]
        if (new_name and len(new_name) <= 80 and len(new_icon) <= 16
                and len(new_ranges) <= 200
                and all(re.fullmatch(r"\+?\d{1,8}", r) for r in new_ranges)):
            s["name"], s["icon"], s["ranges"] = new_name, new_icon, new_ranges
            mark_dirty()
            await save_data()
    raise web.HTTPSeeOther("/services")

def make_web_app(bot=None) -> web.Application:
    app = web.Application(middlewares=[auth_mw])
    app["bot"] = bot
    app.router.add_get("/", web_dashboard)
    app.router.add_get("/withdrawals", web_withdrawals)
    app.router.add_get("/otp-logs", web_otp_logs)
    app.router.add_get("/users", web_users)
    app.router.add_get("/services", web_services)
    app.router.add_get("/services/edit/{key}", web_service_edit)
    app.router.add_post("/services/add", web_service_add)
    app.router.add_post("/services/edit/{key}", web_service_edit_action)
    app.router.add_get("/health", web_health)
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
    elif data == "wd_no": await wd_cancel(q, ctx)

async def post_init(app):
    await load_data()
    await app.bot.set_my_commands([])
    tasks = [asyncio.create_task(feed_loop(app.bot)), asyncio.create_task(saver())]
    if CHANNEL_ID: tasks.append(asyncio.create_task(channel_sender(app.bot)))
    app.bot_data["tasks"] = tasks
    runner = web.AppRunner(make_web_app(app.bot))
    await runner.setup()
    await web.TCPSite(runner, _env("WEB_HOST", "0.0.0.0"), PORT).start()
    if _env("WEB_HOST", "0.0.0.0") == "0.0.0.0":
        print("Admin panel binds publicly; deploy behind HTTPS/TLS reverse proxy.")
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
