import ast
import asyncio
import calendar
import cmath
import datetime
import hashlib
import hmac
import json
import math
import operator
import os
import re
import secrets
import shutil
import socket
import string
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
from pathlib import Path

import flet as ft

try:
    import pymupdf  # type: ignore

    _HAS_PYMUPDF = True
except Exception:
    pymupdf = None
    _HAS_PYMUPDF = False

try:
    import pypdf  # type: ignore

    _HAS_PYPDF = True
except Exception:
    pypdf = None
    _HAS_PYPDF = False

try:
    from PIL import Image, ImageOps  # type: ignore

    _HAS_PIL = True
except Exception:
    Image = None
    ImageOps = None
    _HAS_PIL = False


# ============================================================
#  PURE HELPERS
# ============================================================
def new_id() -> str:
    return uuid.uuid4().hex[:10]


def parse_date(raw):
    """Return YYYY-MM-DD for common formats, or None if the date is not valid."""
    s = (raw or "").strip()
    for fmt in ("%Y-%m-%d", "%d-%m-%Y", "%d/%m/%Y", "%Y/%m/%d"):
        try:
            return datetime.datetime.strptime(s, fmt).date().isoformat()
        except ValueError:
            continue
    return None


def nice_date(iso: str) -> str:
    try:
        d = datetime.date.fromisoformat(iso)
    except (TypeError, ValueError):
        return iso or ""
    delta = (d - datetime.date.today()).days
    if delta in (-1, 0, 1):
        return {-1: "Yesterday", 0: "Today", 1: "Tomorrow"}[delta]
    return d.strftime("%d %b" if d.year == datetime.date.today().year else "%d %b %Y")


def money(value: float, decimals: int = 0) -> str:
    """Indian digit grouping: 1234567 -> ₹12,34,567."""
    sign = "-" if value < 0 else ""
    text = f"{abs(value):.{decimals}f}"
    whole, _, frac = text.partition(".")
    if len(whole) > 3:
        head, tail = whole[:-3], whole[-3:]
        head = re.sub(r"(?<=\d)(?=(\d\d)+$)", ",", head)
        whole = f"{head},{tail}"
    return f"{sign}₹{whole}{'.' + frac if frac else ''}"


def parse_number(raw) -> float:
    value = float((raw or "").strip().replace(",", ""))
    if not math.isfinite(value):
        raise ValueError("not a finite number")
    return value


def engineering(value: float, unit: str) -> str:
    if value == 0:
        return f"0 {unit}"
    for scale, prefix in ((1e9, "G"), (1e6, "M"), (1e3, "k"), (1, ""), (1e-3, "m"), (1e-6, "µ"), (1e-9, "n")):
        if abs(value) >= scale:
            return f"{value / scale:.4g} {prefix}{unit}"
    return f"{value:.4g} {unit}"


# ---------- PIN ----------
def hash_pin(pin: str, salt: str = None) -> str:
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), bytes.fromhex(salt), 200_000)
    return f"pbkdf2${salt}${digest.hex()}"


def check_pin(pin: str, stored: str) -> bool:
    pin = pin or ""
    if stored.startswith("pbkdf2$"):
        return hmac.compare_digest(hash_pin(pin, stored.split("$")[1]), stored)
    # PINs saved by the previous version (plain SHA-256)
    return hmac.compare_digest(hashlib.sha256(pin.encode("utf-8")).hexdigest(), stored)


# ---------- Safe calculator (no eval) ----------
_BIN_OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Div: operator.truediv,
    ast.Pow: operator.pow,
}


def calculate(expr: str, degrees: bool = True, ans: float = 0.0) -> str:
    src = expr.replace("×", "*").replace("÷", "/").replace("^", "**").replace("√(", "sqrt(").replace("√", "sqrt")
    src = src.replace("ANS", f"({ans})").replace("Ans", f"({ans})")
    # implicit multiplication: 2π, 3(4+1), (2)(3), 2sin(30)
    src = re.sub(r"(?<=[0-9.π)e])(?=[π(asctl])|(?<=[π)e])(?=[0-9])", "*", src)
    src = src.replace("π", "pi")
    src += ")" * max(0, src.count("(") - src.count(")"))

    def to_rad(x):
        return math.radians(x) if degrees else x

    def from_rad(x):
        return math.degrees(x) if degrees else x

    def tangent(x):
        if abs(math.cos(to_rad(x))) < 1e-12:
            raise ValueError("undefined")
        return math.tan(to_rad(x))

    def factorial(x):
        if not float(x).is_integer() or int(x) < 0 or int(x) > 170:
            raise ValueError("factorial domain")
        return float(math.factorial(int(x)))

    def npr(n, r):
        ni, ri = int(n), int(r)
        if not (float(n).is_integer() and float(r).is_integer() and 0 <= ri <= ni <= 170):
            raise ValueError("nPr domain")
        return float(math.perm(ni, ri))

    def ncr(n, r):
        ni, ri = int(n), int(r)
        if not (float(n).is_integer() and float(r).is_integer() and 0 <= ri <= ni <= 170):
            raise ValueError("nCr domain")
        return float(math.comb(ni, ri))

    funcs = {
        "sin": lambda x: math.sin(to_rad(x)),
        "cos": lambda x: math.cos(to_rad(x)),
        "tan": tangent,
        "asin": lambda x: from_rad(math.asin(x)),
        "acos": lambda x: from_rad(math.acos(x)),
        "atan": lambda x: from_rad(math.atan(x)),
        "sinh": math.sinh,
        "cosh": math.cosh,
        "tanh": math.tanh,
        "sqrt": math.sqrt,
        "cbrt": lambda x: math.copysign(abs(x) ** (1.0 / 3.0), x),
        "log": math.log10,
        "ln": math.log,
        "abs": abs,
        "fact": factorial,
    }
    funcs2 = {"nPr": npr, "nCr": ncr, "mod": lambda a, b: a % b}
    names = {"pi": math.pi, "e": math.e}

    def walk(node):
        if isinstance(node, ast.Constant) and type(node.value) in (int, float):
            return float(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.BinOp) and type(node.op) in _BIN_OPS:
            return _BIN_OPS[type(node.op)](walk(node.left), walk(node.right))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            value = walk(node.operand)
            return -value if isinstance(node.op, ast.USub) else value
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            fname = node.func.id
            if fname in funcs and len(node.args) == 1:
                return funcs[fname](walk(node.args[0]))
            if fname in funcs2 and len(node.args) == 2:
                return funcs2[fname](walk(node.args[0]), walk(node.args[1]))
        raise ValueError("unsupported")

    result = walk(ast.parse(src, mode="eval").body)
    if isinstance(result, complex) or not math.isfinite(result):
        raise ValueError("not a real number")
    if abs(result) < 1e-12:
        result = 0.0
    # upper-case E so scientific notation is not confused with the constant e
    return f"{result:.12g}".replace("e", "E")


def solve_quadratic(a: float, b: float, c: float) -> str:
    if abs(a) < 1e-12:
        if abs(b) < 1e-12:
            return "Not a valid equation (a = 0, b = 0)."
        return f"Linear root: x = {-c / b:.6g}"
    disc = b * b - 4 * a * c
    h = -b / (2 * a)
    k = c - b * b / (4 * a)
    if disc > 1e-12:
        r1 = (-b + math.sqrt(disc)) / (2 * a)
        r2 = (-b - math.sqrt(disc)) / (2 * a)
        return f"Δ = {disc:.4g}  (2 real roots)\nx₁ = {r1:.6g}\nx₂ = {r2:.6g}\nVertex = ({h:.4g}, {k:.4g})"
    if abs(disc) <= 1e-12:
        return f"Δ = 0  (double root)\nx = {h:.6g}\nVertex = ({h:.4g}, {k:.4g})"
    imag = math.sqrt(-disc) / (2 * a)
    return f"Δ = {disc:.4g}  (complex roots)\nx = {h:.5g} ± {abs(imag):.5g}j\nVertex = ({h:.4g}, {k:.4g})"


def solve_linear_system(matrix: list[list[float]], rhs: list[float]) -> list[float]:
    """Solve Ax = b via Gaussian elimination with partial pivoting."""
    n = len(rhs)
    aug = [list(matrix[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-12:
            raise ValueError("No unique solution (singular system)")
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(col + 1, n):
            factor = aug[r][col] / aug[col][col]
            for c in range(col, n + 1):
                aug[r][c] -= factor * aug[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        val = aug[r][n] - sum(aug[r][c] * x[c] for c in range(r + 1, n))
        x[r] = val / aug[r][r]
    return x


# ============================================================
#  TAMIL CALENDAR ENGINE (OFFLINE ASTRONOMICAL — LAHIRI)
# ============================================================
TAMIL_MONTHS = [
    ("சித்திரை", "Chithirai"),
    ("வைகாசி", "Vaikasi"),
    ("ஆனி", "Aani"),
    ("ஆடி", "Aadi"),
    ("ஆவணி", "Aavani"),
    ("புரட்டாசி", "Purattasi"),
    ("ஐப்பசி", "Aippasi"),
    ("கார்த்திகை", "Karthigai"),
    ("மார்கழி", "Margazhi"),
    ("தை", "Thai"),
    ("மாசி", "Maasi"),
    ("பங்குனி", "Panguni"),
]

TAMIL_WEEKDAYS = [
    ("திங்கள்", "Mon"),
    ("செவ்வாய்", "Tue"),
    ("புதன்", "Wed"),
    ("வியாழன்", "Thu"),
    ("வெள்ளி", "Fri"),
    ("சனி", "Sat"),
    ("ஞாயிறு", "Sun"),
]

# 60-year Tamil cycle (index 0 = Prabhava; 1987-88 CE = Prabhava)
TAMIL_YEARS_60 = [
    "பிரபவ", "விபவ", "சுக்ல", "பிரமோதூத", "பிரஜோற்பத்தி", "ஆங்கீரச",
    "ஸ்ரீமுக", "பவ", "யுவ", "தாது", "ஈஸ்வர", "வெகுதான்ய",
    "பிரமாதி", "விக்கிரம", "விஷு", "சித்ரபானு", "சுபானு", "தாரண",
    "பார்த்திப", "விய", "சர்வஜித்", "சர்வதாரி", "விரோதி", "விக்ருதி",
    "கர", "நந்தன", "விஜய", "ஜய", "மன்மத", "துன்முகி",
    "ஹேவிளம்பி", "விளம்பி", "விகாரி", "சார்வரி", "பிலவ", "சுபகிருது",
    "சோபகிருது", "குரோதி", "விஸ்வாவசு", "பராபவ", "பிலவங்க", "கீலக",
    "சௌமிய", "சாதாரண", "விரோதிகிருது", "பரிதாபி", "பிரமாதீச", "ஆனந்த",
    "ராட்சச", "நள", "பிங்கள", "காளயுக்தி", "சித்தார்த்தி", "ரௌத்ரி",
    "துன்மதி", "துந்துபி", "ருத்ரோத்காரி", "ரக்தாட்சி", "குரோதன", "அட்சய",
]

TAMIL_TITHIS = [
    "பிரதமை", "துவிதியை", "திருதியை", "சதுர்த்தி", "பஞ்சமி",
    "சஷ்டி", "சப்தமி", "அஷ்டமி", "நவமி", "தசமி",
    "ஏகாதசி", "துவாதசி", "திரயோதசி", "சதுர்த்தசி", "பௌர்ணமி",
    "பிரதமை", "துவிதியை", "திருதியை", "சதுர்த்தி", "பஞ்சமி",
    "சஷ்டி", "சப்தமி", "அஷ்டமி", "நவமி", "தசமி",
    "ஏகாதசி", "துவாதசி", "திரயோதசி", "சதுர்த்தசி", "அமாவாசை",
]

TAMIL_NAKSHATRAS = [
    "அஸ்வினி", "பரணி", "கார்த்திகை", "ரோகிணி", "மிருகசீரிடம்", "திருவாதிரை",
    "புனர்பூசம்", "பூசம்", "ஆயில்யம்", "மகம்", "பூரம்", "உத்திரம்",
    "அஸ்தம்", "சித்திரை", "சுவாதி", "விசாகம்", "அனுஷம்", "கேட்டை",
    "மூலம்", "பூராடம்", "உத்திராடம்", "திருவோணம்", "அவிட்டம்", "சதயம்",
    "பூரட்டாதி", "உத்திரட்டாதி", "ரேவதி",
]

# Weekday-indexed timings (0=Monday .. 6=Sunday), standard 6 AM–6 PM IST
RAHU_KALAM = {
    0: "7:30 – 9:00 AM",
    1: "3:00 – 4:30 PM",
    2: "12:00 – 1:30 PM",
    3: "1:30 – 3:00 PM",
    4: "10:30 AM – 12:00 PM",
    5: "9:00 – 10:30 AM",
    6: "4:30 – 6:00 PM",
}
YAMAGANDAM = {
    0: "10:30 AM – 12:00 PM",
    1: "9:00 – 10:30 AM",
    2: "7:30 – 9:00 AM",
    3: "6:00 – 7:30 AM",
    4: "3:00 – 4:30 PM",
    5: "1:30 – 3:00 PM",
    6: "12:00 – 1:30 PM",
}
KULIGAI = {
    0: "1:30 – 3:00 PM",
    1: "12:00 – 1:30 PM",
    2: "10:30 AM – 12:00 PM",
    3: "9:00 – 10:30 AM",
    4: "7:30 – 9:00 AM",
    5: "6:00 – 7:30 AM",
    6: "3:00 – 4:30 PM",
}
# Nalla Neram (Morning, Evening) indexed by weekday (0=Monday .. 6=Sunday), IST
NALLA_NERAM = {
    0: ("6:15 – 7:15 AM", "3:00 – 4:00 PM"),
    1: ("7:45 – 8:45 AM", "4:45 – 5:45 PM"),
    2: ("9:15 – 10:15 AM", "4:45 – 5:45 PM"),
    3: ("10:45 – 11:45 AM", "12:15 – 1:15 PM"),
    4: ("9:15 – 10:15 AM", "4:45 – 5:45 PM"),
    5: ("7:45 – 8:45 AM", "4:45 – 5:45 PM"),
    6: ("7:45 – 8:45 AM", "3:15 – 4:15 PM"),
}


def _jd_utc(dt_utc: datetime.datetime) -> float:
    y, m = dt_utc.year, dt_utc.month
    d = dt_utc.day + (dt_utc.hour + dt_utc.minute / 60.0 + dt_utc.second / 3600.0) / 24.0
    if m <= 2:
        y -= 1
        m += 12
    a = y // 100
    b = 2 - a + a // 4
    return int(365.25 * (y + 4716)) + int(30.6001 * (m + 1)) + d + b - 1524.5


def _lahiri_ayanamsa(jd: float) -> float:
    t = (jd - 2451545.0) / 36525.0
    return 23.853056 + 1.39697128 * t + 0.0003086 * t * t


def _sun_sid_lon(d: datetime.date, hour_ist: float = 12.0) -> float:
    dt_utc = datetime.datetime(d.year, d.month, d.day) + datetime.timedelta(hours=hour_ist - 5.5)
    jd = _jd_utc(dt_utc)
    t = (jd - 2451545.0) / 36525.0
    l0 = (280.46646 + 36000.76983 * t + 0.0003032 * t * t) % 360.0
    m = math.radians((357.52911 + 35999.05029 * t - 0.0001537 * t * t) % 360.0)
    c = (1.914602 - 0.004817 * t) * math.sin(m) + (0.019993 - 0.000101 * t) * math.sin(2 * m) + 0.000289 * math.sin(3 * m)
    omega = math.radians(125.04 - 1934.136 * t)
    trop = (l0 + c - 0.00569 - 0.00478 * math.sin(omega)) % 360.0
    return (trop - _lahiri_ayanamsa(jd)) % 360.0


def _moon_sid_lon(d: datetime.date, hour_ist: float = 12.0) -> float:
    dt_utc = datetime.datetime(d.year, d.month, d.day) + datetime.timedelta(hours=hour_ist - 5.5)
    jd = _jd_utc(dt_utc)
    t = (jd - 2451545.0) / 36525.0
    lp = (218.3164477 + 481267.88123421 * t - 0.0015786 * t * t) % 360.0
    D = math.radians((297.8501921 + 445267.1114034 * t) % 360.0)
    M = math.radians((357.5291092 + 35999.0502909 * t) % 360.0)
    Mp = math.radians((134.9633964 + 477198.8675055 * t) % 360.0)
    F = math.radians((93.2720950 + 483202.0175233 * t) % 360.0)
    trop = (
        lp
        + 6.288774 * math.sin(Mp)
        + 1.274027 * math.sin(2 * D - Mp)
        + 0.658314 * math.sin(2 * D)
        + 0.213618 * math.sin(2 * Mp)
        - 0.185116 * math.sin(M)
        - 0.114332 * math.sin(2 * F)
        + 0.058793 * math.sin(2 * D - 2 * Mp)
        + 0.057066 * math.sin(2 * D - M - Mp)
        + 0.053322 * math.sin(2 * D + Mp)
        + 0.045758 * math.sin(2 * D - M)
    ) % 360.0
    return (trop - _lahiri_ayanamsa(jd)) % 360.0


def _tithi_at(d: datetime.date, hour_ist: float) -> int:
    diff = (_moon_sid_lon(d, hour_ist) - _sun_sid_lon(d, hour_ist)) % 360.0
    return int(diff // 12.0) + 1  # 1..30 (15=Pournami, 30=Amavasai)


def _nakshatra_at(d: datetime.date, hour_ist: float) -> int:
    return int(_moon_sid_lon(d, hour_ist) // (360.0 / 27.0))  # 0..26 (21=Thiruvonam)


def tamil_date_info(d: datetime.date) -> dict:
    """Compute Tamil month/day/year, tithi, nakshatra, viratham flags & Rahu Kalam."""
    m_idx = int(_sun_sid_lon(d, 18.0) // 30.0)
    t_day = 1
    prev = d - datetime.timedelta(days=1)
    while int(_sun_sid_lon(prev, 18.0) // 30.0) == m_idx and t_day < 35:
        t_day += 1
        prev -= datetime.timedelta(days=1)

    # Tamil solar year starts on Chithirai 1 (~Apr 14)
    start_greg = d.year if (d.month > 4 or (d.month == 4 and m_idx == 0)) else (d.year - 1)
    t_year = TAMIL_YEARS_60[(start_greg - 1987) % 60]

    t_am = _tithi_at(d, 6.0)
    t_noon = _tithi_at(d, 12.0)
    t_pm = _tithi_at(d, 18.0)
    t_next_am = _tithi_at(d + datetime.timedelta(days=1), 6.0)
    t_prev_pm = _tithi_at(d - datetime.timedelta(days=1), 18.0)

    n_am = _nakshatra_at(d, 6.0)
    n_pm = _nakshatra_at(d, 18.0)
    n_next_am = _nakshatra_at(d + datetime.timedelta(days=1), 6.0)
    n_prev_am = _nakshatra_at(d - datetime.timedelta(days=1), 6.0)

    # Single-day assignment rules so consecutive days aren't double-marked
    is_pournami = (t_pm == 15) or (t_am == 15 and t_prev_pm != 15 and t_next_am != 15)
    is_amavasai = (t_noon == 30) or (t_am == 30 and _tithi_at(d - datetime.timedelta(days=1), 12.0) != 30)
    is_thiruvonam = (n_am == 21) or (n_pm == 21 and n_prev_am != 21 and n_next_am != 21)
    is_ekadashi = t_am in (11, 26)
    is_pradosham = t_pm in (13, 28)
    is_krithigai = n_am == 2

    paksha = "வளர்பிறை" if t_am <= 15 else "தேய்பிறை"
    paksha_en = "Shukla" if t_am <= 15 else "Krishna"

    events = []
    if is_pournami:
        events.append(("பௌர்ணமி", "Pournami"))
    if is_amavasai:
        events.append(("அமாவாசை", "Amavasai"))
    if is_thiruvonam:
        events.append(("திருவோண விரதம்", "Thiruvona Viratham"))
    if is_ekadashi:
        events.append(("ஏகாதசி", "Ekadashi"))
    if is_pradosham:
        events.append(("பிரதோஷம்", "Pradosham"))
    if is_krithigai:
        events.append(("கார்த்திகை விரதம்", "Krithigai"))
    if m_idx == 0 and t_day == 1:
        events.append(("தமிழ் புத்தாண்டு", "Tamil New Year"))
    if m_idx == 9 and t_day == 1:
        events.append(("தைப் பொங்கல்", "Thai Pongal"))
    if m_idx == 9 and t_day == 2:
        events.append(("மாட்டுப் பொங்கல்", "Mattu Pongal"))

    wd = d.weekday()
    return {
        "month_idx": m_idx,
        "month_ta": TAMIL_MONTHS[m_idx][0],
        "month_en": TAMIL_MONTHS[m_idx][1],
        "day": t_day,
        "year_ta": t_year,
        "weekday_ta": TAMIL_WEEKDAYS[wd][0],
        "weekday_en": TAMIL_WEEKDAYS[wd][1],
        "tithi_num": t_am,
        "tithi_ta": TAMIL_TITHIS[t_am - 1],
        "paksha_ta": paksha,
        "paksha_en": paksha_en,
        "nak_idx": n_am,
        "nak_ta": TAMIL_NAKSHATRAS[n_am],
        "is_pournami": is_pournami,
        "is_amavasai": is_amavasai,
        "is_thiruvonam": is_thiruvonam,
        "is_ekadashi": is_ekadashi,
        "is_pradosham": is_pradosham,
        "is_krithigai": is_krithigai,
        "events": events,
        "rahu": RAHU_KALAM[wd],
        "yama": YAMAGANDAM[wd],
        "kuligai": KULIGAI[wd],
        "nalla_am": NALLA_NERAM[wd][0],
        "nalla_pm": NALLA_NERAM[wd][1],
    }


def solve_power_triangle(v=None, i=None, r=None, p=None):
    """Given any two of V, I, R, P return all four."""
    if sum(x is not None for x in (v, i, r, p)) != 2:
        raise ValueError("Enter exactly two values")
    if v is not None and i is not None:
        r, p = v / i, v * i
    elif v is not None and r is not None:
        i = v / r
        p = v * i
    elif v is not None and p is not None:
        i = p / v
        r = v / i
    elif i is not None and r is not None:
        v = i * r
        p = v * i
    elif i is not None and p is not None:
        v = p / i
        r = v / i
    else:
        v = math.sqrt(p * r)
        i = v / r
    return v, i, r, p


CONVERSIONS = {
    "m → ft": (lambda v: v * 3.280839895, "ft → m"),
    "ft → m": (lambda v: v / 3.280839895, "m → ft"),
    "cm → in": (lambda v: v / 2.54, "in → cm"),
    "in → cm": (lambda v: v * 2.54, "cm → in"),
    "km → mi": (lambda v: v / 1.609344, "mi → km"),
    "mi → km": (lambda v: v * 1.609344, "km → mi"),
    "kg → lb": (lambda v: v * 2.2046226218, "lb → kg"),
    "lb → kg": (lambda v: v / 2.2046226218, "kg → lb"),
    "°C → °F": (lambda v: v * 9 / 5 + 32, "°F → °C"),
    "°F → °C": (lambda v: (v - 32) * 5 / 9, "°C → °F"),
    "hp → kW": (lambda v: v * 0.745699872, "kW → hp"),
    "kW → hp": (lambda v: v / 0.745699872, "hp → kW"),
}


# ============================================================
#  PDF LAB ENGINE (SELF-CONTAINED: DESKTOP + ANDROID)
# ============================================================
PDF_PRESETS = {
    "Light": (250, 200, 82, "Best quality, mild reduction"),
    "Balanced": (180, 150, 62, "Recommended size & quality"),
    "Strong": (120, 96, 38, "Smallest file, ideal for uploads"),
}
PAGE_SIZES_PT = {
    "A4": (595.28, 841.89),
    "Letter": (612.0, 792.0),
    "Legal": (612.0, 1008.0),
    "Fit to Image": None,
}
MAX_DIM_OPTIONS = {
    "Original": 0,
    "2400 px": 2400,
    "1600 px": 1600,
    "1200 px": 1200,
}


def format_bytes(size: int) -> str:
    val = max(0.0, float(size))
    for unit in ("B", "KB", "MB", "GB"):
        if val < 1024 or unit == "GB":
            return f"{val:.0f} {unit}" if unit == "B" else f"{val:.2f} {unit}"
        val /= 1024.0
    return f"{size} B"


def unique_out_path(dest_dir: Path, stem: str, suffix: str = ".pdf") -> Path:
    safe_stem = re.sub(r'[<>:"/\\|?*]+', "_", stem).strip(" ._") or "output"
    candidate = dest_dir / f"{safe_stem}{suffix}"
    n = 2
    while candidate.exists():
        candidate = dest_dir / f"{safe_stem}_{n}{suffix}"
        n += 1
    return candidate


def _to_rgb_white_bg(img):
    img = ImageOps.exif_transpose(img)
    if img.mode in ("RGBA", "LA"):
        bg = Image.new("RGB", img.size, (255, 255, 255))
        bg.paste(img, mask=img.split()[-1])
        return bg
    if img.mode == "P":
        rgba = img.convert("RGBA")
        bg = Image.new("RGB", rgba.size, (255, 255, 255))
        bg.paste(rgba, mask=rgba.split()[-1])
        return bg
    return img if img.mode == "RGB" else img.convert("RGB")


def compress_pdf_file(
    input_path: str,
    output_dir: str,
    output_name: str = "",
    preset: str = "Balanced",
    custom_quality: int = 62,
    custom_dpi: int = 150,
    grayscale: bool = False,
    strip_meta: bool = True,
) -> dict:
    src = Path(input_path).expanduser()
    if not src.is_file():
        return {"ok": False, "message": "Source PDF file not found."}

    if preset in PDF_PRESETS:
        dpi_thr, dpi_tgt, quality, _ = PDF_PRESETS[preset]
    else:
        quality = max(15, min(95, int(custom_quality)))
        dpi_tgt = max(72, min(300, int(custom_dpi)))
        dpi_thr = max(dpi_tgt + 1, int(dpi_tgt * 1.15))

    out_dir = Path(output_dir).expanduser()
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = (output_name or "").strip()
    if stem.lower().endswith(".pdf"):
        stem = stem[:-4]
    dest = unique_out_path(out_dir, stem or f"{src.stem}_compressed", ".pdf")
    orig_bytes = src.stat().st_size

    try:
        if _HAS_PYMUPDF:
            backend = "PyMuPDF"
            fd1, tmp_lossy = tempfile.mkstemp(prefix=".knest_cmp_", suffix=".pdf", dir=str(out_dir))
            os.close(fd1)
            fd2, tmp_lossless = tempfile.mkstemp(prefix=".knest_cmp0_", suffix=".pdf", dir=str(out_dir))
            os.close(fd2)
            doc = None
            try:
                doc = pymupdf.open(str(src))
                if doc.is_encrypted:
                    raise ValueError("PDF is password-protected.")
                pages = len(doc)
                if strip_meta:
                    try:
                        doc.set_metadata({})
                        doc.del_xml_metadata()
                    except Exception:
                        pass
                doc.save(tmp_lossless, garbage=4, deflate=True, deflate_images=True, deflate_fonts=True, clean=True)
                safe_tgt = max(72, int(dpi_tgt))
                safe_thr = max(safe_tgt + 1, int(dpi_thr))
                try:
                    doc.rewrite_images(
                        dpi_threshold=safe_thr,
                        dpi_target=safe_tgt,
                        quality=max(15, min(95, int(quality))),
                        lossy=True,
                        lossless=True,
                        bitonal=True,
                        color=True,
                        gray=True,
                        set_to_gray=bool(grayscale),
                    )
                except Exception:
                    pass
                try:
                    doc.subset_fonts()
                except Exception:
                    pass
                doc.save(tmp_lossy, garbage=4, deflate=True, deflate_images=True, deflate_fonts=True, clean=True)
                doc.close()
                doc = None
                s1, s2 = Path(tmp_lossy).stat().st_size, Path(tmp_lossless).stat().st_size
                best_tmp, best_sz = (tmp_lossy, s1) if s1 <= s2 else (tmp_lossless, s2)
                if best_sz < orig_bytes:
                    os.replace(best_tmp, dest)
                else:
                    shutil.copy2(src, dest)
            finally:
                if doc is not None:
                    try:
                        doc.close()
                    except Exception:
                        pass
                for p in (tmp_lossy, tmp_lossless):
                    if os.path.exists(p):
                        try:
                            os.unlink(p)
                        except OSError:
                            pass
        elif _HAS_PYPDF:
            backend = "pypdf + Pillow"
            reader = pypdf.PdfReader(str(src))
            if reader.is_encrypted:
                raise ValueError("PDF is password-protected.")
            writer = pypdf.PdfWriter(clone_from=reader)
            pages = len(writer.pages)
            if strip_meta:
                try:
                    writer.metadata = None
                except Exception:
                    pass
            max_px = max(800, int(dpi_tgt * 11))
            for pg in writer.pages:
                if _HAS_PIL:
                    try:
                        for img_file in pg.images:
                            pil_img = img_file.image
                            if pil_img is None:
                                continue
                            work = _to_rgb_white_bg(pil_img)
                            if grayscale:
                                work = work.convert("L")
                            if max(work.size) > max_px:
                                work.thumbnail((max_px, max_px), Image.Resampling.LANCZOS)
                            buf = BytesIO()
                            work.save(buf, format="JPEG", quality=max(15, min(95, int(quality))), optimize=True)
                            raw_new = buf.getvalue()
                            if len(raw_new) < len(img_file.data):
                                img_file.replace(Image.open(BytesIO(raw_new)), quality=int(quality))
                    except Exception:
                        pass
                try:
                    pg.compress_content_streams()
                except Exception:
                    pass
            try:
                writer.compress_identical_objects(remove_duplicates=True, remove_unreferenced=True)
            except Exception:
                pass
            fd, tmp_out = tempfile.mkstemp(prefix=".knest_pypdf_", suffix=".pdf", dir=str(out_dir))
            os.close(fd)
            try:
                with open(tmp_out, "wb") as f:
                    writer.write(f)
                if Path(tmp_out).stat().st_size < orig_bytes:
                    os.replace(tmp_out, dest)
                else:
                    shutil.copy2(src, dest)
            finally:
                if os.path.exists(tmp_out):
                    try:
                        os.unlink(tmp_out)
                    except OSError:
                        pass
        else:
            return {"ok": False, "message": "PDF library missing (requires pypdf + pillow)."}

        out_bytes = dest.stat().st_size
        saved_bytes = max(0, orig_bytes - out_bytes)
        pct = ((orig_bytes - out_bytes) / max(orig_bytes, 1)) * 100.0
        msg = "Already well-optimized — kept original size." if out_bytes >= orig_bytes else f"Saved {pct:.1f}% ({format_bytes(saved_bytes)})."
        return {
            "ok": True,
            "output_path": str(dest),
            "original_bytes": orig_bytes,
            "compressed_bytes": out_bytes,
            "saved_bytes": saved_bytes,
            "saved_percent": max(0.0, pct),
            "pages": pages,
            "backend": backend,
            "message": msg,
        }
    except Exception as ex:
        if dest.exists():
            try:
                dest.unlink()
            except OSError:
                pass
        return {"ok": False, "message": f"Compression failed: {ex}"}


def images_to_pdf_file(
    image_paths: list[str],
    output_dir: str,
    output_name: str = "images_merged",
    page_size: str = "A4",
    orientation: str = "Auto",
    margin_pt: float = 16.0,
    quality: int = 82,
    max_dim_px: int = 2400,
    dpi: float = 150.0,
) -> dict:
    if not _HAS_PIL:
        return {"ok": False, "message": "Pillow is required for Image → PDF conversion."}
    valid = [Path(p).expanduser() for p in image_paths if p and Path(p).expanduser().is_file()]
    if not valid:
        return {"ok": False, "message": "Add at least one valid image."}

    out_dir = Path(output_dir).expanduser()
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = (output_name or "images_merged").strip()
    if stem.lower().endswith(".pdf"):
        stem = stem[:-4]
    dest = unique_out_path(out_dir, stem or "images_merged", ".pdf")

    base = PAGE_SIZES_PT.get(page_size)
    margin = max(0.0, min(72.0, float(margin_pt)))
    q = max(35, min(95, int(quality)))
    render_dpi = max(72.0, min(300.0, float(dpi)))
    cap = max(0, int(max_dim_px))

    pdf_pages = []
    try:
        for p in valid:
            with Image.open(p) as raw:
                img = _to_rgb_white_bg(raw)
                if cap > 0 and max(img.size) > cap:
                    img.thumbnail((cap, cap), Image.Resampling.LANCZOS)
                if base is None:
                    if margin > 0:
                        m_px = int((margin / 72.0) * render_dpi)
                        canvas = Image.new("RGB", (img.width + 2 * m_px, img.height + 2 * m_px), (255, 255, 255))
                        canvas.paste(img, (m_px, m_px))
                        img = canvas
                    pdf_pages.append(img.copy())
                else:
                    pw, ph = base
                    if orientation == "Landscape":
                        pw, ph = max(pw, ph), min(pw, ph)
                    elif orientation == "Portrait":
                        pw, ph = min(pw, ph), max(pw, ph)
                    elif img.width > img.height:
                        pw, ph = max(pw, ph), min(pw, ph)
                    else:
                        pw, ph = min(pw, ph), max(pw, ph)
                    cw = max(200, int((pw / 72.0) * render_dpi))
                    ch = max(200, int((ph / 72.0) * render_dpi))
                    m_px = int((margin / 72.0) * render_dpi)
                    aw, ah = max(100, cw - 2 * m_px), max(100, ch - 2 * m_px)
                    scale = min(aw / img.width, ah / img.height)
                    nw, nh = max(1, int(img.width * scale)), max(1, int(img.height * scale))
                    resized = img.resize((nw, nh), Image.Resampling.LANCZOS)
                    canvas = Image.new("RGB", (cw, ch), (255, 255, 255))
                    canvas.paste(resized, ((cw - nw) // 2, (ch - nh) // 2))
                    pdf_pages.append(canvas)

        pdf_pages[0].save(
            str(dest),
            format="PDF",
            save_all=True,
            append_images=pdf_pages[1:],
            resolution=render_dpi,
            quality=q,
            optimize=True,
        )
        if _HAS_PYMUPDF and dest.exists():
            fd, tmp = tempfile.mkstemp(prefix=".knest_imgpdf_", suffix=".pdf", dir=str(out_dir))
            os.close(fd)
            try:
                doc = pymupdf.open(str(dest))
                doc.save(tmp, garbage=4, deflate=True, clean=True)
                doc.close()
                if Path(tmp).stat().st_size < dest.stat().st_size:
                    os.replace(tmp, dest)
            except Exception:
                pass
            finally:
                if os.path.exists(tmp):
                    try:
                        os.unlink(tmp)
                    except OSError:
                        pass
        return {
            "ok": True,
            "output_path": str(dest),
            "output_bytes": dest.stat().st_size,
            "pages": len(pdf_pages),
            "message": f"Created {len(pdf_pages)}-page PDF.",
        }
    except Exception as ex:
        if dest.exists():
            try:
                dest.unlink()
            except OSError:
                pass
        return {"ok": False, "message": f"Conversion failed: {ex}"}
    finally:
        for im in pdf_pages:
            try:
                im.close()
            except Exception:
                pass


# ============================================================
#  LAPTOP <-> PHONE LOCAL WI-FI SYNC & FILE DROP
# ============================================================
SYNC_SAFE_KEYS = ("notes", "reminders", "transactions", "tickets", "pdf_links", "photos", "cinema_petti")
SYNC_VAULT_KEYS = ("docs", "passwords")
SYNC_MAX_UPLOAD = 100 * 1024 * 1024  # 100 MB safety cap


def get_lan_ip() -> str:
    """Return this device's primary local Wi-Fi/LAN IPv4 address."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.connect(("8.8.8.8", 80))
        return sock.getsockname()[0]
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "127.0.0.1"
    finally:
        sock.close()


def _safe_drop_name(raw_name: str) -> str:
    base = os.path.basename((raw_name or "file").strip())
    clean = re.sub(r'[<>:"/\\|?*\x00-\x1f]+', "_", base).strip(" .")
    return clean or "shared_file"


def _item_key(item: dict) -> str:
    if isinstance(item, dict) and item.get("id"):
        return str(item["id"])
    return hashlib.sha1(json.dumps(item, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()[:12]


def _item_stamp(item: dict) -> str:
    if not isinstance(item, dict):
        return ""
    return str(item.get("updated") or item.get("date") or "")


def merge_sync_data(local_data: dict, remote_data: dict, include_vault: bool = False) -> tuple[dict, dict]:
    """Non-destructive ID-based merge of KNEST collections.

    Returns (merged_dict, added_counts_dict).
    """
    keys = list(SYNC_SAFE_KEYS) + (list(SYNC_VAULT_KEYS) if include_vault else [])
    merged = {}
    added = {}
    for key in keys:
        loc_list = [x for x in (local_data.get(key) or []) if isinstance(x, dict)]
        rem_list = [x for x in (remote_data.get(key) or []) if isinstance(x, dict)]
        by_id: dict[str, dict] = {}
        order: list[str] = []
        for item in loc_list:
            k = _item_key(item)
            if k not in by_id:
                order.append(k)
            by_id[k] = dict(item)
        new_count = 0
        for item in rem_list:
            k = _item_key(item)
            if k not in by_id:
                order.append(k)
                by_id[k] = dict(item)
                new_count += 1
            else:
                if _item_stamp(item) > _item_stamp(by_id[k]):
                    by_id[k] = dict(item)
        merged[key] = [by_id[k] for k in order]
        if new_count:
            added[key] = new_count

    loc_folders = list(local_data.get("pdf_folders") or [])
    rem_folders = list(remote_data.get("pdf_folders") or [])
    merged["pdf_folders"] = sorted({str(f) for f in (loc_folders + rem_folders) if f}, key=str.lower)
    new_folders = len(merged["pdf_folders"]) - len(set(loc_folders))
    if new_folders > 0:
        added["pdf_folders"] = new_folders
    return merged, added


class KnestSyncServer:
    """Thread-safe local Wi-Fi HTTP sync & file-drop server (PIN-protected)."""

    def __init__(self, get_snapshot, apply_merge, drops_dir: str, on_event=None):
        self.get_snapshot = get_snapshot
        self.apply_merge = apply_merge
        self.drops_dir = drops_dir
        self.on_event = on_event
        self.lock = threading.Lock()
        self.httpd: ThreadingHTTPServer | None = None
        self.thread: threading.Thread | None = None
        self.ip = "127.0.0.1"
        self.port = 8765
        self.pin = ""
        self.allow_vault = False
        self.last_sync = ""
        self.received_files: list[str] = []

    @property
    def running(self) -> bool:
        return self.httpd is not None

    @property
    def address(self) -> str:
        return f"{self.ip}:{self.port}"

    def start(self, preferred_port: int = 8765) -> str:
        if self.running:
            return self.address
        os.makedirs(self.drops_dir, exist_ok=True)
        self.ip = get_lan_ip()
        self.pin = f"{secrets.randbelow(900000) + 100000}"
        server_ref = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, fmt, *args):
                return  # keep console clean

            def _send_json(self, code: int, obj: dict):
                raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
                self.send_response(code)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)

            def _check_pin(self) -> bool:
                given = (self.headers.get("X-Knest-Pin") or "").strip()
                if not given or not hmac.compare_digest(given, server_ref.pin):
                    self._send_json(401, {"ok": False, "error": "Invalid pairing PIN"})
                    return False
                return True

            def do_GET(self):
                if not self._check_pin():
                    return
                parsed = urllib.parse.urlparse(self.path)
                if parsed.path == "/api/ping":
                    self._send_json(
                        200,
                        {
                            "ok": True,
                            "app": "KNEST",
                            "host": socket.gethostname(),
                            "allow_vault": server_ref.allow_vault,
                            "time": datetime.datetime.now().strftime("%I:%M %p"),
                        },
                    )
                    return
                if parsed.path == "/api/sync":
                    qs = urllib.parse.parse_qs(parsed.query)
                    want_vault = (qs.get("vault", ["0"])[0] == "1") and server_ref.allow_vault
                    with server_ref.lock:
                        snap = server_ref.get_snapshot(want_vault)
                    self._send_json(200, {"ok": True, "include_vault": want_vault, "data": snap})
                    return
                if parsed.path == "/api/drops":
                    os.makedirs(server_ref.drops_dir, exist_ok=True)
                    files = []
                    for fn in sorted(os.listdir(server_ref.drops_dir), key=str.lower):
                        fp = os.path.join(server_ref.drops_dir, fn)
                        if os.path.isfile(fp):
                            files.append({"name": fn, "size": os.path.getsize(fp)})
                    self._send_json(200, {"ok": True, "files": files})
                    return
                if parsed.path.startswith("/api/drop/"):
                    fname = _safe_drop_name(urllib.parse.unquote(parsed.path[len("/api/drop/"):]))
                    fp = os.path.join(server_ref.drops_dir, fname)
                    if not os.path.isfile(fp):
                        self._send_json(404, {"ok": False, "error": "File not found"})
                        return
                    with open(fp, "rb") as f:
                        data = f.read()
                    self.send_response(200)
                    self.send_header("Content-Type", "application/octet-stream")
                    self.send_header("Content-Length", str(len(data)))
                    self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
                    self.end_headers()
                    self.wfile.write(data)
                    return
                self._send_json(404, {"ok": False, "error": "Unknown endpoint"})

            def do_POST(self):
                if not self._check_pin():
                    return
                parsed = urllib.parse.urlparse(self.path)
                try:
                    length = int(self.headers.get("Content-Length", "0"))
                except ValueError:
                    length = 0
                if length < 0 or length > SYNC_MAX_UPLOAD:
                    self._send_json(413, {"ok": False, "error": "Payload too large (max 100 MB)"})
                    return

                if parsed.path == "/api/sync":
                    raw = self.rfile.read(length) if length else b"{}"
                    try:
                        body = json.loads(raw.decode("utf-8"))
                    except (ValueError, UnicodeDecodeError):
                        self._send_json(400, {"ok": False, "error": "Invalid JSON"})
                        return
                    remote_data = body.get("data") if isinstance(body, dict) else None
                    if not isinstance(remote_data, dict):
                        self._send_json(400, {"ok": False, "error": "Missing data object"})
                        return
                    use_vault = bool(body.get("include_vault")) and server_ref.allow_vault
                    with server_ref.lock:
                        merged, added = server_ref.apply_merge(remote_data, use_vault)
                        server_ref.last_sync = datetime.datetime.now().strftime("%I:%M:%S %p")
                    if server_ref.on_event:
                        server_ref.on_event("sync", added)
                    self._send_json(200, {"ok": True, "include_vault": use_vault, "data": merged, "added": added})
                    return

                if parsed.path == "/api/upload":
                    qs = urllib.parse.parse_qs(parsed.query)
                    raw_name = _safe_drop_name(qs.get("name", ["shared_file"])[0])
                    stem, ext = os.path.splitext(raw_name)
                    dest = unique_out_path(Path(server_ref.drops_dir), stem, ext or ".bin")
                    os.makedirs(server_ref.drops_dir, exist_ok=True)
                    remaining = length
                    with open(dest, "wb") as f:
                        while remaining > 0:
                            chunk = self.rfile.read(min(65536, remaining))
                            if not chunk:
                                break
                            f.write(chunk)
                            remaining -= len(chunk)
                    server_ref.received_files.insert(0, dest.name)
                    if server_ref.on_event:
                        server_ref.on_event("file", dest.name)
                    self._send_json(200, {"ok": True, "saved": dest.name, "size": dest.stat().st_size})
                    return

                self._send_json(404, {"ok": False, "error": "Unknown endpoint"})

        try:
            self.httpd = ThreadingHTTPServer(("0.0.0.0", preferred_port), Handler)
        except OSError:
            self.httpd = ThreadingHTTPServer(("0.0.0.0", 0), Handler)
        self.port = self.httpd.server_address[1]
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self.thread.start()
        return self.address

    def stop(self):
        if self.httpd is not None:
            try:
                self.httpd.shutdown()
                self.httpd.server_close()
            except Exception:
                pass
            self.httpd = None
            self.thread = None
            self.pin = ""


def _normalize_host(raw: str) -> str:
    s = (raw or "").strip().rstrip("/")
    if not s:
        return ""
    if s.startswith("http://") or s.startswith("https://"):
        base = s
    else:
        base = f"http://{s}"
    if ":" not in base.split("//", 1)[1]:
        base += ":8765"
    return base


def sync_http_request(host: str, pin: str, method: str, path: str, data: bytes | None = None, content_type: str = "application/json", timeout: float = 12.0) -> tuple[int, bytes]:
    url = _normalize_host(host) + path
    headers = {"X-Knest-Pin": (pin or "").strip()}
    if data is not None:
        headers["Content-Type"] = content_type
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read()
    except urllib.error.HTTPError as ex:
        return ex.code, ex.read()


def format_sync_summary(added: dict) -> str:
    if not added:
        return "Already up to date!"
    labels = {
        "notes": "note",
        "reminders": "rem",
        "transactions": "tx",
        "tickets": "ticket",
        "pdf_links": "PDF",
        "pdf_folders": "folder",
        "photos": "photo",
        "cinema_petti": "cinema",
        "docs": "ID",
        "passwords": "login",
    }
    parts = [f"+{v} {labels.get(k, k)}" for k, v in added.items() if v > 0]
    return "Synced: " + ", ".join(parts)


# ============================================================
#  STORAGE
# ============================================================
DATA_NAME = "hub_mobile_data.json"
LIST_KEYS = ("notes", "reminders", "transactions", "docs", "passwords", "tickets", "pdf_links", "photos", "cinema_petti")
BACKUP_KEYS = LIST_KEYS + ("pdf_folders", "user_name", "accent_name", "budget")


class Store:
    def __init__(self):
        # Flet sets this to a writable, persistent folder on Android / iOS
        self.root = os.environ.get("FLET_APP_STORAGE_DATA") or os.getcwd()
        self.path = os.path.join(self.root, DATA_NAME)
        self.files_dir = os.path.join(self.root, "files")
        self.warning = ""
        legacy = os.path.abspath(DATA_NAME)
        if not os.path.exists(self.path) and legacy != os.path.abspath(self.path) and os.path.exists(legacy):
            try:
                shutil.copy2(legacy, self.path)
            except OSError:
                self.warning = "Could not move old data to app storage."
        self.data = self._read()

    def _read(self):
        if not os.path.exists(self.path):
            return {}
        try:
            with open(self.path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                raise ValueError("unexpected format")
            return data
        except (OSError, ValueError):
            # keep the damaged file instead of overwriting it on the next save
            bad = f"{self.path}.damaged-{int(time.time())}"
            try:
                os.replace(self.path, bad)
                self.warning = f"Data file was unreadable. A copy is kept as {os.path.basename(bad)}"
            except OSError:
                self.warning = "Data file is unreadable."
            return {}

    def get(self, key, default):
        value = self.data.get(key, default)
        return value if isinstance(value, type(default)) else default

    def put(self, **values) -> bool:
        self.data.update(values)
        tmp = self.path + ".tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.data, f, indent=2, ensure_ascii=False)
            os.replace(tmp, self.path)  # atomic: a crash cannot leave half a file
            return True
        except OSError:
            return False


def normalise_records(store: Store) -> dict:
    """Load lists, upgrade old formats and give every record a unique id."""
    today = datetime.date.today().isoformat()
    records = {}
    for key in LIST_KEYS:
        items = []
        for item in store.get(key, []):
            if key == "notes" and isinstance(item, str):
                item = {"title": item.strip()[:36] or "Untitled", "body": item, "updated": today}
            if isinstance(item, dict):
                item.setdefault("id", new_id())
                items.append(item)
        records[key] = items
    return records


# ============================================================
#  DESIGN TOKENS
# ============================================================
ACCENTS = {
    # name: (accent, soft background, seed, hero gradient start)
    "Electric Blue": ("#3b82f6", "#14213f", ft.Colors.BLUE, "#1d3a78"),
    "Cyan": ("#0891b2", "#0a2c38", ft.Colors.CYAN, "#0e4a5c"),
    "Violet": ("#8b5cf6", "#231650", ft.Colors.DEEP_PURPLE, "#3f2687"),
    "Amber": ("#d97706", "#33200a", ft.Colors.AMBER, "#6b3a0a"),
    "Coral": ("#f43f5e", "#3d101d", ft.Colors.PINK, "#7a1f36"),
}
SURFACE = "#070a11"
CARD = "#0f1522"
CARD_ALT = "#171f30"
FIELD = "#0b101b"
BORDER = "#1f2a3f"
TEXT = "#eef2f8"
MUTED = "#8b9ab3"
GOOD = "#4ade80"
BAD = "#fb7185"
WARN = "#fbbf24"


# ============================================================
#  APP
# ============================================================
def main(page: ft.Page):
    page.title = "KNEST"
    page.theme_mode = ft.ThemeMode.DARK
    page.padding = 0
    page.bgcolor = SURFACE
    if page.window:
        page.window.width = 414
        page.window.height = 850

    store = Store()
    records = normalise_records(store)
    today = datetime.date.today()

    state = {
        **records,
        "user_name": store.get("user_name", "Kirthik"),
        "profile_pic": store.get("profile_pic", ""),
        "accent_name": store.get("accent_name", "Electric Blue"),
        "pdf_folders": store.get("pdf_folders", []),
        "vault_pin": store.get("vault_pin", ""),
        "budget": float(store.data.get("budget") or 0),
        "vault_unlocked": False,
        "pin_fails": 0,
        "pin_locked_until": 0.0,
        "reveal_docs": False,
        "reveal_pwds": False,
        "tab": 0,
        "tools_sub": 0,
        "notes_sub": 0,
        "vault_sub": 0,
        "editing_note_id": None,
        "note_query": "",
        "pdf_cwd": "Root",
        "cal_year": today.year,
        "cal_month": today.month,
        "cal_selected": today.isoformat(),
        "tam_year": today.year,
        "tam_month": today.month,
        "tam_selected": today.isoformat(),
        "cinema_filter": "All",
        "cinema_query": "",
        "money_month": today.strftime("%Y-%m"),
        "tx_type": "Expense",
        "calc_expr": "",
        "calc_done": False,
        "calc_degrees": True,
        "calc_mode": 0,      # 0=Sci, 1=Prog, 2=Eq, 3=Cpx
        "calc_inv": False,
        "calc_mem": 0.0,
        "calc_ans": 0.0,
        "prog_base": "DEC",
        "prog_val": "",
        "calc_history": store.get("calc_history", []),
        "sw_running": False,
        "sw_start": 0.0,
        "sw_elapsed": 0.0,
        "sw_laps": [],
        "cd_end": 0.0,
        "cd_left": 0.0,
        # PDF Lab state
        "pdf_lab_sub": 0,
        "pdf_cmp_src": "",
        "pdf_cmp_name": "",
        "pdf_cmp_preset": "Balanced",
        "pdf_cmp_quality": 62,
        "pdf_cmp_dpi": 150,
        "pdf_cmp_gray": False,
        "pdf_cmp_strip": True,
        "pdf_cmp_busy": False,
        "pdf_cmp_result": None,
        "img2pdf_files": [],
        "img2pdf_name": "images_merged",
        "img2pdf_page_size": "A4",
        "img2pdf_orient": "Auto",
        "img2pdf_max_dim": "2400 px",
        "img2pdf_margin": 16,
        "img2pdf_quality": 82,
        "img2pdf_busy": False,
        "img2pdf_result": None,
        # Laptop <-> Phone Sync state
        "sync_last_host": store.get("sync_last_host", ""),
        "sync_tab": 1 if page.platform in (ft.PagePlatform.ANDROID, ft.PagePlatform.IOS) else 0,
        "sync_include_vault": False,
        "sync_last_status": "",
    }
    live = {}  # controls refreshed by the clock task

    # ---------- platform services ----------
    file_picker = ft.FilePicker()
    clipboard = ft.Clipboard()
    launcher = ft.UrlLauncher()
    sharer = ft.Share()

    def is_mobile():
        return page.platform in (ft.PagePlatform.ANDROID, ft.PagePlatform.IOS)

    # ---------- persistence ----------
    def save(*keys):
        if not store.put(**{k: state[k] for k in keys}):
            toast("Could not save — check storage space", error=True)

    # ---------- theme ----------
    def theme_colors():
        return ACCENTS.get(state["accent_name"], ACCENTS["Electric Blue"])

    def accent():
        return theme_colors()[0]

    def accent_soft():
        return theme_colors()[1]

    def apply_theme():
        page.theme = ft.Theme(color_scheme_seed=theme_colors()[2])

    apply_theme()

    # ========================================================
    #  UI BUILDING BLOCKS
    # ========================================================
    def toast(msg, error=False, action=None, on_action=None):
        bar = ft.SnackBar(
            content=ft.Text(msg, color="white", size=13),
            bgcolor="#9f1239" if error else "#222c42",
            behavior=ft.SnackBarBehavior.FLOATING,
            margin=ft.Margin.only(left=18, right=18, bottom=88),
            duration=5000 if action else 2200,
            action=ft.SnackBarAction(label=action, text_color="#93c5fd") if action else None,
            persist=False,
        )
        if on_action:
            bar.on_action = lambda _: on_action()
        page.show_dialog(bar)

    def close(dlg):
        dlg.open = False
        page.update()

    def dialog(title, controls, actions):
        dlg_w = min(330, max(250, (getattr(page, "width", None) or 360) - 64))
        dlg = ft.AlertDialog(
            title=ft.Text(title, size=18, weight=ft.FontWeight.BOLD),
            content=ft.Column(
                controls, tight=True, spacing=12, width=dlg_w, scroll=ft.ScrollMode.AUTO,
                horizontal_alignment=ft.CrossAxisAlignment.STRETCH,
            ),
            actions=actions,
            bgcolor=CARD,
        )
        page.show_dialog(dlg)
        return dlg

    def confirm(title, message, ok_label, on_ok):
        def go(_):
            close(dlg)
            on_ok()

        dlg = dialog(
            title,
            [ft.Text(message, size=13, color=MUTED)],
            [ft.TextButton("Cancel", on_click=lambda _: close(dlg)), primary(ok_label, go)],
        )

    def field(label, **kwargs):
        return ft.TextField(
            label=label,
            border={
                ft.ControlState.FOCUSED: ft.OutlineInputBorder(border_radius=12, side=ft.BorderSide(2, accent())),
                ft.ControlState.DEFAULT: ft.OutlineInputBorder(border_radius=12, side=ft.BorderSide(1, BORDER)),
            },
            filled=True,
            fill_color=FIELD,
            text_size=14,
            label_style=ft.TextStyle(color=MUTED, size=13),
            **kwargs,
        )

    def number_field(label, **kwargs):
        return field(label, keyboard_type=ft.KeyboardType.NUMBER, **kwargs)

    def dropdown(label, value, options, **kwargs):
        return ft.Dropdown(
            label=label,
            value=value,
            options=[ft.dropdown.Option(o) for o in options],
            border=ft.OutlineInputBorder(border_radius=12, side=ft.BorderSide(1, BORDER)),
            filled=True,
            fill_color=FIELD,
            text_size=14,
            **kwargs,
        )

    def button_style(radius=12):
        return ft.ButtonStyle(shape=ft.RoundedRectangleBorder(radius=radius))

    def primary(label, on_click, icon=None, **kwargs):
        kwargs.setdefault("height", 44)
        return ft.Button(label, icon=icon, on_click=on_click, bgcolor=accent(), color="white", style=button_style(), **kwargs)

    def secondary(label, on_click, icon=None, **kwargs):
        kwargs.setdefault("height", 44)
        return ft.Button(label, icon=icon, on_click=on_click, bgcolor=CARD_ALT, color=TEXT, style=button_style(), **kwargs)

    def icon_button(icon, on_click, color=MUTED, tooltip=None, size=20, **kwargs):
        return ft.IconButton(icon, icon_color=color, icon_size=size, on_click=on_click, tooltip=tooltip, **kwargs)

    def card(content, padding=14, bgcolor=CARD, radius=18, **kwargs):
        return ft.Container(
            content=content,
            padding=padding,
            bgcolor=bgcolor,
            border_radius=radius,
            border=ft.Border.all(1, BORDER),
            **kwargs,
        )

    def form_card(*controls):
        return card(ft.Column(list(controls), spacing=10, horizontal_alignment=ft.CrossAxisAlignment.STRETCH))

    def section(text, trailing=None):
        row = [ft.Text(text.upper(), size=11, weight=ft.FontWeight.BOLD, color=MUTED, expand=True)]
        if trailing:
            row.append(trailing)
        return ft.Container(ft.Row(row), padding=ft.Padding.only(left=2, top=6))

    def empty(icon, text):
        return ft.Container(
            ft.Column(
                [ft.Icon(icon, size=34, color="#33425f"), ft.Text(text, size=13, color=MUTED, text_align=ft.TextAlign.CENTER)],
                horizontal_alignment=ft.CrossAxisAlignment.CENTER,
                spacing=8,
            ),
            alignment=ft.Alignment(0, 0),
            padding=24,
        )

    def pill(text, fg, bg):
        return ft.Container(
            ft.Text(text, size=11, weight=ft.FontWeight.W_600, color=fg),
            bgcolor=bg,
            border_radius=20,
            padding=ft.Padding.symmetric(horizontal=10, vertical=4),
        )

    def badge(icon, color=None):
        return ft.Container(
            ft.Icon(icon, size=18, color=color or accent()),
            width=36,
            height=36,
            border_radius=11,
            bgcolor=CARD_ALT,
            alignment=ft.Alignment(0, 0),
        )

    def list_row(title, subtitle=None, leading=None, actions=(), on_click=None, subtitle_color=MUTED, struck=False):
        texts = [
            ft.Text(
                title,
                size=14,
                weight=ft.FontWeight.W_600,
                color=MUTED if struck else TEXT,
                max_lines=2,
                overflow=ft.TextOverflow.ELLIPSIS,
                style=ft.TextStyle(decoration=ft.TextDecoration.LINE_THROUGH) if struck else None,
            )
        ]
        if subtitle:
            texts.append(ft.Text(subtitle, size=12, color=subtitle_color, max_lines=2, overflow=ft.TextOverflow.ELLIPSIS))
        row = ([leading] if leading else []) + [ft.Column(texts, spacing=2, expand=True)] + list(actions)
        return card(ft.Row(row, spacing=10), padding=ft.Padding.only(left=12, right=6, top=8, bottom=8), radius=14, on_click=on_click)

    def segmented(labels, selected, on_pick):
        return ft.Container(
            ft.Row(
                [
                    ft.Container(
                        ft.Text(lbl, size=12, weight=ft.FontWeight.W_600, color="white" if i == selected else MUTED, no_wrap=True),
                        bgcolor=accent() if i == selected else ft.Colors.TRANSPARENT,
                        border_radius=10,
                        height=34,
                        alignment=ft.Alignment(0, 0),
                        expand=True,
                        on_click=lambda _, x=i: on_pick(x),
                    )
                    for i, lbl in enumerate(labels)
                ],
                spacing=2,
            ),
            bgcolor=CARD,
            border=ft.Border.all(1, BORDER),
            border_radius=13,
            padding=3,
        )

    def screen_title(title, subtitle, *actions):
        return ft.Row(
            [
                ft.Column(
                    [ft.Text(title, size=26, weight=ft.FontWeight.BOLD), ft.Text(subtitle, size=12, color=MUTED)],
                    spacing=0,
                    expand=True,
                ),
                *actions,
            ]
        )

    def set_state(key, value):
        state[key] = value
        refresh()

    # ========================================================
    #  SHARED ACTIONS
    # ========================================================
    def delete_record(key, item, label, extra=None):
        """Delete immediately, offer Undo. `extra` is a list of linked (key, item) pairs."""
        removed = []
        for k, it in [(key, item)] + list(extra or []):
            for pos, existing in enumerate(state[k]):
                if existing is it:
                    removed.append((k, pos, state[k].pop(pos)))
                    break
        if not removed:
            return
        path = item.get("file") or item.get("path")
        if path and path.startswith(store.files_dir):
            store.put(trash=store.get("trash", []) + [path])
        keys = {k for k, _, _ in removed}
        save(*keys)
        refresh()

        def undo():
            for k, pos, it in reversed(removed):
                state[k].insert(pos, it)
            save(*keys)
            refresh()

        toast(f"{label} deleted", action="Undo", on_action=undo)

    def delete_button(key, item, label):
        return icon_button(ft.Icons.DELETE_OUTLINE, lambda _: delete_record(key, item, label), tooltip="Delete")

    async def copy_text(text, what):
        try:
            await clipboard.set(text)
            toast(f"{what} copied")
        except Exception:
            toast("Could not copy", error=True)

    def copy_button(text, what):
        return icon_button(ft.Icons.CONTENT_COPY, lambda _: page.run_task(copy_text, text, what), tooltip=f"Copy {what.lower()}", size=18)

    def keep_copy(path):
        """On phones the picked file is a temporary cache copy, so keep our own."""
        if not is_mobile():
            return path
        try:
            os.makedirs(store.files_dir, exist_ok=True)
            target = os.path.join(store.files_dir, f"{new_id()}_{os.path.basename(path)}")
            shutil.copy2(path, target)
            return target
        except OSError:
            toast("Could not copy the file into the app", error=True)
            return path

    async def pick_file(callback, extensions):
        try:
            files = await file_picker.pick_files(
                allow_multiple=False,
                file_type=ft.FilePickerFileType.CUSTOM,
                allowed_extensions=extensions,
            )
        except Exception as ex:
            toast(f"File picker unavailable: {ex}", error=True)
            return
        if files and files[0].path:
            callback(keep_copy(files[0].path))
            page.update()

    async def pick_multi_files(callback, extensions):
        try:
            files = await file_picker.pick_files(
                allow_multiple=True,
                file_type=ft.FilePickerFileType.CUSTOM,
                allowed_extensions=extensions,
            )
        except Exception as ex:
            toast(f"File picker unavailable: {ex}", error=True)
            return
        paths = [keep_copy(f.path) for f in (files or []) if getattr(f, "path", None)]
        if paths:
            callback(paths)
            page.update()

    async def save_pdf_copy(src_path):
        if not src_path or not os.path.exists(src_path):
            toast("PDF not found", error=True)
            return
        try:
            with open(src_path, "rb") as f:
                payload = f.read()
            dest = await file_picker.save_file(
                file_name=os.path.basename(src_path),
                file_type=ft.FilePickerFileType.CUSTOM,
                allowed_extensions=["pdf"],
                src_bytes=payload,
            )
            if dest and not is_mobile() and not page.web:
                with open(dest, "wb") as f:
                    f.write(payload)
            if dest or page.web:
                toast("PDF saved to your device")
        except Exception as ex:
            toast(f"Could not save PDF: {ex}", error=True)

    def pdf_output_dir(src_path=""):
        if is_mobile():
            out = os.path.join(store.files_dir, "pdf_lab")
            os.makedirs(out, exist_ok=True)
            return out
        if src_path and os.path.isfile(src_path):
            return os.path.dirname(src_path)
        dl = os.path.join(os.path.expanduser("~"), "Downloads")
        if os.path.isdir(dl):
            return dl
        out = os.path.join(store.root, "output_pdfs")
        os.makedirs(out, exist_ok=True)
        return out

    def picker_button(label, callback, extensions, icon=ft.Icons.UPLOAD_FILE):
        return secondary(label, lambda _: page.run_task(pick_file, callback, extensions), icon=icon)

    async def open_target(target):
        target = (target or "").strip()
        if not target:
            return
        try:
            if re.match(r"^(https?://|www\.)", target, re.I):
                await launcher.launch_url(target if "://" in target else f"https://{target}")
            elif not os.path.exists(target):
                toast("File not found — it may have been moved", error=True)
            elif is_mobile():
                await sharer.share_files([ft.ShareFile(path=target)])
            elif sys.platform.startswith("win"):
                os.startfile(target)
            else:
                subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", target])
        except Exception as ex:
            toast(f"Could not open: {ex}", error=True)

    def open_button(target):
        return icon_button(ft.Icons.OPEN_IN_NEW, lambda _: page.run_task(open_target, target), color=accent(), tooltip="Open")

    def vault_open():
        return not state["vault_pin"] or state["vault_unlocked"]

    def try_pin(pin) -> bool:
        wait = state["pin_locked_until"] - time.monotonic()
        if wait > 0:
            toast(f"Too many attempts. Wait {int(wait) + 1}s", error=True)
            return False
        if check_pin(pin, state["vault_pin"]):
            state["pin_fails"] = 0
            if not state["vault_pin"].startswith("pbkdf2$"):
                state["vault_pin"] = hash_pin(pin)
                save("vault_pin")
            return True
        state["pin_fails"] += 1
        if state["pin_fails"] >= 5:
            state["pin_fails"] = 0
            state["pin_locked_until"] = time.monotonic() + 30
            toast("Too many attempts. Locked for 30s", error=True)
        else:
            toast("Incorrect PIN", error=True)
        return False

    # ========================================================
    #  SEARCH
    # ========================================================
    def search_index():
        """(kind, title, searchable text, destination)"""
        for n in state["notes"]:
            yield "Note", n.get("title", ""), n.get("body", ""), dict(tab=2, notes_sub=2, editing_note_id=n["id"])
        for c in state["cinema_petti"]:
            yield "Cinema", c.get("title", ""), f"{c.get('language', '')} {c.get('type', '')} {c.get('status', '')} {c.get('platform', '')}", dict(tab=2, notes_sub=3)
        for r in state["reminders"]:
            date = r.get("date", "")
            goto = dict(tab=2, notes_sub=0, cal_selected=date)
            if parse_date(date):
                d = datetime.date.fromisoformat(parse_date(date))
                goto.update(cal_year=d.year, cal_month=d.month, cal_selected=d.isoformat())
            yield "Reminder", r.get("text", ""), date, goto
        if not vault_open():
            return  # never reveal vault content while locked
        for d in state["docs"]:
            yield "ID", d.get("type", ""), "", dict(tab=4, vault_sub=0)
        for p in state["passwords"]:
            yield "Login", f"{p.get('site', '')} • {p.get('user', '')}", "", dict(tab=4, vault_sub=1)
        for t in state["tickets"]:
            yield "Ticket", t.get("title", ""), t.get("ref", ""), dict(tab=4, vault_sub=2)
        for f in state["pdf_links"]:
            yield "PDF", f.get("title", ""), f.get("folder", ""), dict(tab=4, vault_sub=3, pdf_cwd=f.get("folder", "Root"))
        for ph in state["photos"]:
            yield "Photo", ph.get("title", ""), "", dict(tab=4, vault_sub=4)

    def open_search(_=None):
        results = ft.Column(spacing=6, scroll=ft.ScrollMode.AUTO, height=280)

        def jump(goto):
            close(dlg)
            state.update(goto)
            switch_tab(goto["tab"])

        def run(e):
            q = (e.control.value or "").strip().lower()
            results.controls.clear()
            if q:
                for kind, title, extra, goto in search_index():
                    if q in f"{title} {extra}".lower():
                        results.controls.append(
                            card(
                                ft.Row([pill(kind, accent(), accent_soft()), ft.Text(title, size=13, expand=True, max_lines=1)]),
                                padding=10,
                                bgcolor=CARD_ALT,
                                radius=12,
                                on_click=lambda _, g=goto: jump(g),
                            )
                        )
                if not results.controls:
                    results.controls.append(ft.Text("No matches found.", color=MUTED, size=13))
            page.update()

        hint = [] if vault_open() else [ft.Text("Unlock the Vault to include its items.", size=11, color=MUTED)]
        dlg = dialog(
            "Search",
            [field("Search everything", autofocus=True, on_change=run), *hint, results],
            [ft.TextButton("Close", on_click=lambda _: close(dlg))],
        )

    # ========================================================
    #  LAPTOP <-> PHONE SYNC (LOCAL WI-FI)
    # ========================================================
    def sync_drops_dir() -> str:
        if is_mobile():
            d = os.path.join(store.files_dir, "drops")
        else:
            dl = os.path.join(os.path.expanduser("~"), "Downloads")
            d = os.path.join(dl, "KNEST_Drops") if os.path.isdir(dl) else os.path.join(store.root, "KNEST_Drops")
        os.makedirs(d, exist_ok=True)
        return d

    def _sync_snapshot(include_vault: bool) -> dict:
        keys = list(SYNC_SAFE_KEYS) + (list(SYNC_VAULT_KEYS) if (include_vault and vault_open()) else [])
        snap = {k: state[k] for k in keys}
        snap["pdf_folders"] = list(state["pdf_folders"])
        return snap

    def _sync_apply_merge(remote_data: dict, include_vault: bool):
        use_vault = bool(include_vault) and vault_open()
        merged, added = merge_sync_data(_sync_snapshot(use_vault), remote_data, use_vault)
        for k, v in merged.items():
            state[k] = v
        save(*merged.keys())
        return _sync_snapshot(use_vault), added

    sync_events = []

    def _on_sync_event(kind: str, info):
        sync_events.append((kind, info))

    sync_server = KnestSyncServer(_sync_snapshot, _sync_apply_merge, sync_drops_dir(), on_event=_on_sync_event)

    async def sync_event_watcher():
        while True:
            await asyncio.sleep(0.5)
            if sync_events:
                batch = list(sync_events)
                sync_events.clear()
                try:
                    for kind, info in batch:
                        if kind == "sync":
                            state["sync_last_status"] = format_sync_summary(info)
                            toast(f"Phone synced — {state['sync_last_status']}")
                        elif kind == "file":
                            toast(f"Received from phone: {info}")
                    refresh()
                except Exception:
                    return

    def open_sync(_=None):
        status_txt = ft.Text(state["sync_last_status"] or "Connect both devices to the same Wi-Fi or hotspot.", size=11.5, color=MUTED)
        host_in = field("Laptop IP:Port", value=state["sync_last_host"], hint_text="e.g. 192.168.1.12:8765")
        pin_in = field("6-digit Pairing PIN", keyboard_type=ft.KeyboardType.NUMBER)
        drops_col = ft.Column(spacing=6)
        body_col = ft.Column(spacing=10, horizontal_alignment=ft.CrossAxisAlignment.STRETCH)

        def rebuild_sync_body():
            s_tab = state["sync_tab"]
            tab_bar = segmented(["Host (Laptop)", "Connect (Phone)"], s_tab, lambda i: (state.__setitem__("sync_tab", i), rebuild_sync_body(), page.update()))
            controls = [tab_bar]

            if s_tab == 0:
                running = sync_server.running

                def toggle_server(_):
                    if sync_server.running:
                        sync_server.stop()
                        toast("Sync server stopped")
                    else:
                        sync_server.allow_vault = bool(state["sync_include_vault"]) and vault_open()
                        addr = sync_server.start()
                        toast(f"Sync running on {addr}")
                    rebuild_sync_body()
                    page.update()

                def on_vault_sw(e):
                    val = bool(e.control.value)
                    if val and not vault_open():
                        e.control.value = False
                        toast("Unlock the Vault first to allow Vault sync", error=True)
                        page.update()
                        return
                    state["sync_include_vault"] = val
                    sync_server.allow_vault = val

                def add_drop_file(path):
                    if not path or not os.path.isfile(path):
                        return
                    dd = sync_drops_dir()
                    stem, ext = os.path.splitext(_safe_drop_name(os.path.basename(path)))
                    dest = unique_out_path(Path(dd), stem, ext)
                    try:
                        shutil.copy2(path, dest)
                        toast(f"Added '{dest.name}' to share")
                    except OSError as ex:
                        toast(f"Could not share file: {ex}", error=True)
                    rebuild_sync_body()
                    page.update()

                controls.append(
                    primary(
                        "Stop Sync Server" if running else "Start Sync Server",
                        toggle_server,
                        ft.Icons.STOP_CIRCLE_OUTLINED if running else ft.Icons.WIFI_TETHERING,
                    )
                )
                if running:
                    controls.append(
                        card(
                            ft.Column(
                                [
                                    ft.Row([pill("LIVE", GOOD, "#66052e16"), ft.Text(f"Port {sync_server.port}", size=11, color=MUTED), ft.Container(expand=True), ft.Text(sync_server.last_sync or "Waiting...", size=10.5, color=MUTED)]),
                                    ft.Row([ft.Column([ft.Text("ADDRESS", size=9.5, color=MUTED, weight=ft.FontWeight.BOLD), ft.Text(sync_server.address, size=16, weight=ft.FontWeight.BOLD, color=accent(), selectable=True)], expand=True), copy_button(sync_server.address, "Address")]),
                                    ft.Row([ft.Column([ft.Text("PAIRING PIN", size=9.5, color=MUTED, weight=ft.FontWeight.BOLD), ft.Text(sync_server.pin, size=24, weight=ft.FontWeight.BOLD, color=TEXT, selectable=True)], expand=True), copy_button(sync_server.pin, "PIN")]),
                                ],
                                spacing=8,
                            ),
                            padding=12,
                        )
                    )
                controls.append(
                    ft.Switch(
                        label="Allow Vault IDs & Logins sync",
                        value=state["sync_include_vault"] and vault_open(),
                        active_color=accent(),
                        on_change=on_vault_sw,
                    )
                )
                dd = sync_drops_dir()
                drop_files = []
                if os.path.isdir(dd):
                    for fn in sorted(os.listdir(dd), key=str.lower)[:10]:
                        fp = os.path.join(dd, fn)
                        if os.path.isfile(fp):
                            drop_files.append(
                                list_row(
                                    fn,
                                    format_bytes(os.path.getsize(fp)),
                                    badge(ft.Icons.INSERT_DRIVE_FILE_OUTLINED, accent()),
                                    actions=[open_button(fp)],
                                )
                            )
                controls.append(section(f"Shared Folder ({os.path.basename(dd)})", ft.TextButton("Add file", on_click=lambda _: page.run_task(pick_file, add_drop_file, ["pdf", "png", "jpg", "jpeg", "webp", "txt", "json"]))))
                controls.extend(drop_files or [ft.Text("No files dropped yet. Files sent from your phone appear here.", size=11.5, color=MUTED)])
            else:
                def on_inc_vault(e):
                    val = bool(e.control.value)
                    if val and not vault_open():
                        e.control.value = False
                        toast("Unlock the Vault first to include IDs & Logins", error=True)
                        page.update()
                        return
                    state["sync_include_vault"] = val

                def save_host():
                    h = (host_in.value or "").strip()
                    if h:
                        state["sync_last_host"] = h
                        store.put(sync_last_host=h)

                async def do_ping():
                    h, p = (host_in.value or "").strip(), (pin_in.value or "").strip()
                    if not (h and p):
                        toast("Enter IP:Port and 6-digit PIN", error=True)
                        return
                    status_txt.value = "Checking connection..."
                    page.update()
                    try:
                        code, raw = await asyncio.to_thread(sync_http_request, h, p, "GET", "/api/ping")
                        info = json.loads(raw.decode("utf-8"))
                        if code == 200 and info.get("ok"):
                            save_host()
                            v_note = "Vault sync enabled" if info.get("allow_vault") else "Vault sync off on host"
                            status_txt.value = f"Connected to {info.get('host', 'Laptop')} ({v_note})"
                            toast("Connected!")
                        else:
                            status_txt.value = info.get("error", f"Error {code}")
                            toast(status_txt.value, error=True)
                    except Exception as ex:
                        status_txt.value = f"Could not reach laptop: {ex}"
                        toast("Connection failed — check Wi-Fi & IP", error=True)
                    page.update()

                async def do_sync():
                    h, p = (host_in.value or "").strip(), (pin_in.value or "").strip()
                    if not (h and p):
                        toast("Enter IP:Port and 6-digit PIN", error=True)
                        return
                    inc_v = bool(state["sync_include_vault"]) and vault_open()
                    status_txt.value = "Syncing data both ways..."
                    page.update()
                    try:
                        local_snap = _sync_snapshot(inc_v)
                        body = json.dumps({"include_vault": inc_v, "data": local_snap}, ensure_ascii=False).encode("utf-8")
                        code, raw = await asyncio.to_thread(sync_http_request, h, p, "POST", "/api/sync", body)
                        res = json.loads(raw.decode("utf-8"))
                        if code == 200 and res.get("ok"):
                            save_host()
                            merged, added = merge_sync_data(local_snap, res["data"], bool(res.get("include_vault")) and vault_open())
                            for k, v in merged.items():
                                state[k] = v
                            save(*merged.keys())
                            msg = format_sync_summary(added)
                            state["sync_last_status"] = msg
                            status_txt.value = msg
                            refresh()
                            toast(msg)
                        else:
                            status_txt.value = res.get("error", f"Error {code}")
                            toast(status_txt.value, error=True)
                    except Exception as ex:
                        status_txt.value = f"Sync failed: {ex}"
                        toast("Sync failed — check Wi-Fi & firewall", error=True)
                    page.update()

                async def send_file(path):
                    h, p = (host_in.value or "").strip(), (pin_in.value or "").strip()
                    if not (h and p):
                        toast("Enter IP:Port and 6-digit PIN first", error=True)
                        return
                    if not path or not os.path.isfile(path):
                        return
                    status_txt.value = f"Sending {os.path.basename(path)}..."
                    page.update()
                    try:
                        with open(path, "rb") as f:
                            payload = f.read()
                        qname = urllib.parse.quote(os.path.basename(path))
                        code, raw = await asyncio.to_thread(
                            sync_http_request, h, p, "POST", f"/api/upload?name={qname}", payload, "application/octet-stream", 45.0
                        )
                        res = json.loads(raw.decode("utf-8"))
                        if code == 200 and res.get("ok"):
                            save_host()
                            status_txt.value = f"Sent '{res.get('saved')}' ({format_bytes(res.get('size', 0))}) to laptop!"
                            toast("File sent to laptop!")
                        else:
                            status_txt.value = res.get("error", f"Error {code}")
                            toast(status_txt.value, error=True)
                    except Exception as ex:
                        status_txt.value = f"Send failed: {ex}"
                        toast("File send failed", error=True)
                    page.update()

                async def pull_file(fname):
                    h, p = (host_in.value or "").strip(), (pin_in.value or "").strip()
                    status_txt.value = f"Downloading {fname}..."
                    page.update()
                    try:
                        qname = urllib.parse.quote(fname)
                        code, payload = await asyncio.to_thread(sync_http_request, h, p, "GET", f"/api/drop/{qname}", None, "application/octet-stream", 45.0)
                        if code == 200:
                            stem, ext = os.path.splitext(_safe_drop_name(fname))
                            dest = unique_out_path(Path(sync_drops_dir()), stem, ext)
                            with open(dest, "wb") as f:
                                f.write(payload)
                            status_txt.value = f"Downloaded '{dest.name}'!"
                            toast(f"Saved '{dest.name}'")
                            if fname.lower().endswith(".pdf"):
                                save_pdf_to_library(str(dest))
                            elif fname.lower().endswith((".png", ".jpg", ".jpeg", ".webp")):
                                state["photos"].insert(0, {"id": new_id(), "title": stem, "path": str(dest)})
                                save("photos")
                            refresh()
                        else:
                            status_txt.value = f"Download failed ({code})"
                    except Exception as ex:
                        status_txt.value = f"Download error: {ex}"
                    page.update()

                async def list_laptop_files():
                    h, p = (host_in.value or "").strip(), (pin_in.value or "").strip()
                    if not (h and p):
                        toast("Enter IP:Port and 6-digit PIN", error=True)
                        return
                    drops_col.controls.clear()
                    try:
                        code, raw = await asyncio.to_thread(sync_http_request, h, p, "GET", "/api/drops")
                        res = json.loads(raw.decode("utf-8"))
                        if code == 200 and res.get("ok"):
                            save_host()
                            files = res.get("files") or []
                            if not files:
                                drops_col.controls.append(ft.Text("No files in laptop's KNEST_Drops folder.", size=11.5, color=MUTED))
                            for fobj in files:
                                fn = fobj["name"]
                                drops_col.controls.append(
                                    list_row(
                                        fn,
                                        format_bytes(fobj.get("size", 0)),
                                        badge(ft.Icons.FILE_DOWNLOAD_OUTLINED, accent()),
                                        actions=[icon_button(ft.Icons.DOWNLOAD, lambda _, x=fn: page.run_task(pull_file, x), color=accent())],
                                    )
                                )
                        else:
                            drops_col.controls.append(ft.Text(res.get("error", f"Error {code}"), size=12, color=BAD))
                    except Exception as ex:
                        drops_col.controls.append(ft.Text(f"Error: {ex}", size=12, color=BAD))
                    page.update()

                controls.extend(
                    [
                        host_in,
                        pin_in,
                        ft.Switch(
                            label="Include Vault IDs & Logins",
                            value=state["sync_include_vault"] and vault_open(),
                            active_color=accent(),
                            on_change=on_inc_vault,
                        ),
                        ft.Row(
                            [
                                secondary("Test", lambda _: page.run_task(do_ping), ft.Icons.WIFI_FIND, expand=True),
                                primary("Sync Now", lambda _: page.run_task(do_sync), ft.Icons.SYNC, expand=True),
                            ],
                            spacing=8,
                        ),
                        status_txt,
                        ft.Divider(height=4, color=BORDER),
                        ft.Row(
                            [
                                secondary("Send File", lambda _: page.run_task(pick_file, lambda path: page.run_task(send_file, path), ["pdf", "png", "jpg", "jpeg", "webp", "txt", "json"]), ft.Icons.UPLOAD_FILE, expand=True),
                                secondary("Get Files", lambda _: page.run_task(list_laptop_files), ft.Icons.FOLDER_SHARED_OUTLINED, expand=True),
                            ],
                            spacing=8,
                        ),
                        drops_col,
                    ]
                )

            body_col.controls = controls

        rebuild_sync_body()
        dlg = dialog(
            "Laptop Sync & Drop",
            [body_col],
            [ft.TextButton("Close", on_click=lambda _: close(dlg))],
        )

    # ========================================================
    #  SETTINGS & BACKUP
    # ========================================================
    def open_settings(_=None):
        has_pin = bool(state["vault_pin"])
        name_in = field("Display name", value=state["user_name"])
        accent_dd = dropdown("Accent colour", state["accent_name"], list(ACCENTS))
        budget_in = number_field("Monthly budget ₹ (0 = off)", value=f"{state['budget']:g}")
        picture = {"path": state["profile_pic"]}
        pic_in = field("Profile photo path or URL", value=state["profile_pic"])
        old_pin = field("Current PIN", password=True, visible=has_pin, keyboard_type=ft.KeyboardType.NUMBER)
        pin_in = field("New PIN, 4+ characters (optional)", password=True, keyboard_type=ft.KeyboardType.NUMBER)
        remove_pin = ft.Checkbox(label="Remove vault PIN", visible=has_pin)

        def picked(path):
            picture["path"] = path
            pic_in.value = path

        def apply(_):
            new_pin = (pin_in.value or "").strip()
            try:
                budget = parse_number(budget_in.value or "0")
                if budget < 0:
                    raise ValueError
            except ValueError:
                toast("Budget must be a positive number", error=True)
                return
            if new_pin and len(new_pin) < 4:
                toast("PIN needs at least 4 characters", error=True)
                return
            if has_pin and (new_pin or remove_pin.value) and not try_pin((old_pin.value or "").strip()):
                return
            if remove_pin.value:
                state["vault_pin"] = ""
            elif new_pin:
                state["vault_pin"] = hash_pin(new_pin)
            state["user_name"] = (name_in.value or "").strip() or "User"
            state["accent_name"] = accent_dd.value
            state["profile_pic"] = (pic_in.value or "").strip()
            state["budget"] = budget
            save("user_name", "accent_name", "profile_pic", "budget", "vault_pin")
            apply_theme()
            close(dlg)
            refresh()
            toast("Settings saved")

        def backup(action):
            if not vault_open():
                toast("Unlock the Vault first — backups include its contents", error=True)
                return
            close(dlg)
            action()

        dlg = dialog(
            "Settings",
            [
                name_in,
                accent_dd,
                budget_in,
                pic_in,
                picker_button("Choose photo", picked, ["png", "jpg", "jpeg", "webp"], ft.Icons.IMAGE_OUTLINED),
                section("Security"),
                old_pin,
                pin_in,
                remove_pin,
                section("Sync & Backup"),
                secondary("Laptop Wi-Fi Sync & File Drop", lambda _: (close(dlg), open_sync()), ft.Icons.SYNC),
                ft.Row(
                    [
                        secondary("Export", lambda _: backup(ask_export), ft.Icons.DOWNLOAD, expand=True),
                        secondary("Import", lambda _: backup(lambda: page.run_task(import_backup)), ft.Icons.UPLOAD, expand=True),
                    ]
                ),
                ft.Divider(height=6, color=BORDER),
                ft.Text(
                    "KNEST v2.0  •  Crafted by Kirthik",
                    size=11,
                    color=MUTED,
                    text_align=ft.TextAlign.CENTER,
                ),
            ],
            [ft.TextButton("Cancel", on_click=lambda _: close(dlg)), primary("Save", apply)],
        )

    def ask_export():
        confirm(
            "Export backup?",
            "The file is not encrypted. It contains your passwords and ID numbers, so keep it somewhere private. "
            "Attached scans, PDFs and photos are not included.",
            "Export",
            lambda: page.run_task(export_backup),
        )

    async def export_backup():
        payload = json.dumps({k: state[k] for k in BACKUP_KEYS}, indent=2, ensure_ascii=False).encode("utf-8")
        try:
            path = await file_picker.save_file(
                file_name=f"knest-backup-{datetime.date.today().isoformat()}.json",
                src_bytes=payload,
            )
            if path and not is_mobile() and not page.web:
                with open(path, "wb") as f:
                    f.write(payload)
            if path or page.web:
                toast("Backup saved")
        except Exception as ex:
            toast(f"Export failed: {ex}", error=True)

    async def import_backup():
        try:
            files = await file_picker.pick_files(
                file_type=ft.FilePickerFileType.CUSTOM, allowed_extensions=["json"], with_data=True
            )
            if not files:
                return
            raw = files[0].bytes
            if raw is None:
                with open(files[0].path, "rb") as f:
                    raw = f.read()
            data = json.loads(raw.decode("utf-8"))
            if not isinstance(data, dict) or not any(isinstance(data.get(k), list) for k in LIST_KEYS):
                raise ValueError("not a KNEST backup")
        except Exception as ex:
            toast(f"Import failed: {ex}", error=True)
            return

        def apply():
            temp = Store.__new__(Store)
            temp.data = data
            state.update(normalise_records(temp))
            state["pdf_folders"] = temp.get("pdf_folders", state["pdf_folders"])
            state["user_name"] = temp.get("user_name", state["user_name"])
            state["accent_name"] = temp.get("accent_name", state["accent_name"])
            if isinstance(data.get("budget"), (int, float)):
                state["budget"] = float(data["budget"])
            save(*BACKUP_KEYS)
            apply_theme()
            switch_tab(0)
            toast("Backup restored")

        confirm("Replace all data?", "Importing overwrites what is in the app now.", "Replace", apply)

    # ========================================================
    #  1. HOME
    # ========================================================
    def totals(transactions):
        inc = sum(t.get("amount", 0) for t in transactions if t.get("type") == "Income")
        exp = sum(t.get("amount", 0) for t in transactions if t.get("type") == "Expense")
        return inc, exp

    def in_month(month):
        return [t for t in state["transactions"] if str(t.get("date", "")).startswith(month)]

    def budget_bar(spent):
        budget = state["budget"]
        if budget <= 0:
            return []
        left = budget - spent
        color = BAD if left < 0 else (WARN if spent > budget * 0.8 else GOOD)
        return [
            ft.ProgressBar(value=min(spent / budget, 1), color=color, bgcolor="#22ffffff", bar_height=7, border_radius=6),
            ft.Text(
                f"{money(left)} left of {money(budget)}" if left >= 0 else f"{money(-left)} over your {money(budget)} budget",
                size=12,
                color=color,
            ),
        ]

    def goto(tab, **changes):
        state.update(changes)
        switch_tab(tab)

    def tile(title, subtitle, meta, on_click):
        return card(
            ft.Column(
                [
                    ft.Container(width=22, height=3, border_radius=2, bgcolor=accent()),
                    ft.Row(
                        [
                            ft.Text(title, size=15, weight=ft.FontWeight.W_600, expand=True, no_wrap=True),
                            ft.Text(meta, size=13, weight=ft.FontWeight.BOLD, color=accent()),
                        ]
                    ),
                    ft.Text(subtitle, size=11, color=MUTED, max_lines=1),
                ],
                spacing=6,
            ),
            expand=True,
            on_click=on_click,
        )

    def reminder_key(r):
        return parse_date(r.get("date")) or "9999"

    def build_home():
        now = datetime.datetime.now()
        greeting = "Good morning" if now.hour < 12 else ("Good afternoon" if now.hour < 17 else "Good evening")
        inc_all, exp_all = totals(state["transactions"])
        inc, exp = totals(in_month(now.strftime("%Y-%m")))
        pic = state["profile_pic"]
        valid_pic = bool(pic and (pic.startswith("http") or os.path.exists(pic)))

        header = ft.Row(
            [
                ft.CircleAvatar(
                    foreground_image_src=pic if valid_pic else None,
                    content=None if valid_pic else ft.Text(state["user_name"][:1].upper(), size=18, weight=ft.FontWeight.BOLD),
                    bgcolor=accent(),
                    color="white",
                    radius=23,
                ),
                ft.Column(
                    [
                        ft.Text(f"{greeting} • {now.strftime('%a, %d %b')}", size=11, color=MUTED),
                        ft.Text(state["user_name"], size=20, weight=ft.FontWeight.BOLD, max_lines=1),
                    ],
                    spacing=0,
                    expand=True,
                ),
                icon_button(ft.Icons.SYNC, open_sync, color=GOOD if sync_server.running else MUTED, tooltip="Laptop Sync"),
                icon_button(ft.Icons.SEARCH, open_search, tooltip="Search"),
                icon_button(ft.Icons.SETTINGS_OUTLINED, open_settings, tooltip="Settings"),
            ]
        )

        hero = ft.Container(
            ft.Column(
                [
                    ft.Row(
                        [
                            ft.Column(
                                [
                                    ft.Text("BALANCE", size=11, weight=ft.FontWeight.BOLD, color="#b8c4da"),
                                    ft.Text(money(inc_all - exp_all, 2), size=34, weight=ft.FontWeight.BOLD, color="white"),
                                ],
                                spacing=0,
                                expand=True,
                            ),
                            ft.Container(
                                icon_button(ft.Icons.ADD, lambda _: goto(3), color="white", tooltip="Add entry", size=22),
                                bgcolor=accent(),
                                border_radius=14,
                            ),
                        ]
                    ),
                    ft.Row(
                        [
                            pill(f"In {money(inc)}", GOOD, "#66052e16"),
                            pill(f"Out {money(exp)}", BAD, "#664c0519"),
                            ft.Text("this month", size=11, color="#b8c4da"),
                        ],
                        spacing=6,
                        wrap=True,
                    ),
                    *budget_bar(exp),
                ],
                spacing=12,
            ),
            gradient=ft.LinearGradient(
                begin=ft.Alignment(-1, -1), end=ft.Alignment(1, 1), colors=[theme_colors()[3], "#0d1321"]
            ),
            border_radius=24,
            padding=20,
            on_click=lambda _: goto(3),
        )

        open_rems = [r for r in state["reminders"] if not r.get("done")]
        vault_count = len(state["docs"]) + len(state["passwords"]) + len(state["tickets"])
        tiles = [
            ft.Row(
                [
                    tile("Notes", "Ideas and lists", str(len(state["notes"])), lambda _: goto(2, notes_sub=2, editing_note_id=None)),
                    tile("Calendar", "Reminders", str(len(open_rems)), lambda _: goto(2, notes_sub=0)),
                ],
                spacing=10,
            ),
            ft.Row(
                [
                    tile("Tamil Cal", "தமிழ் • விரதம்", "TA", lambda _: goto(2, notes_sub=1)),
                    tile("Cinema Petti", "Watchlist corner", str(len(state["cinema_petti"])), lambda _: goto(2, notes_sub=3)),
                ],
                spacing=10,
            ),
            ft.Row(
                [
                    tile("Calculator", "Scientific keypad", "SCI", lambda _: goto(1, tools_sub=0)),
                    tile("Circuit Lab", "Ohm, RC, polar", "EEE", lambda _: goto(1, tools_sub=1)),
                ],
                spacing=10,
            ),
            ft.Row(
                [
                    tile("PDF Compress", "Shrink PDF size", "LAB", lambda _: goto(1, tools_sub=2, pdf_lab_sub=0)),
                    tile("Image → PDF", "Merge & reorder", "NEW", lambda _: goto(1, tools_sub=2, pdf_lab_sub=1)),
                ],
                spacing=10,
            ),
            ft.Row(
                [
                    tile("Vault", "IDs, logins, tickets", str(vault_count), lambda _: goto(4, vault_sub=0)),
                    tile("PDF Library", "Nested folders", str(len(state["pdf_links"])), lambda _: goto(4, vault_sub=3)),
                ],
                spacing=10,
            ),
        ]

        today_iso = datetime.date.today().isoformat()
        upcoming = sorted((r for r in open_rems if reminder_key(r) >= today_iso), key=reminder_key)[:4]
        overdue = sum(1 for r in open_rems if reminder_key(r) < today_iso)

        def show_day(r):
            iso = parse_date(r.get("date")) or today_iso
            d = datetime.date.fromisoformat(iso)
            goto(2, notes_sub=0, cal_selected=iso, cal_year=d.year, cal_month=d.month)

        agenda = [
            list_row(r.get("text", ""), nice_date(r.get("date")), badge(ft.Icons.EVENT_OUTLINED), on_click=lambda _, x=r: show_day(x))
            for r in upcoming
        ] or [card(ft.Text("Nothing coming up.", size=13, color=MUTED), radius=14)]
        late = []
        if overdue:
            oldest = min((r for r in open_rems if reminder_key(r) < today_iso), key=reminder_key)
            late = [ft.TextButton(f"{overdue} overdue", on_click=lambda _: show_day(oldest), style=ft.ButtonStyle(color=BAD))]

        return [header, hero, *tiles, section("Upcoming", late[0] if late else None), *agenda]

    # ========================================================
    #  2. TOOLS
    # ========================================================
    def build_tools():
        sub = state["tools_sub"]
        out = [
            screen_title("Tools", "Calculate, solve, PDFs, time, convert"),
            segmented(["Calc", "Circuit", "PDF", "Timer", "Units"], sub, lambda i: set_state("tools_sub", i)),
        ]
        out += [build_calc, build_circuit, build_pdf_lab, build_timer, build_units][sub]()
        return out

    def save_pdf_to_library(path):
        if not path:
            return
        title = os.path.splitext(os.path.basename(path))[0]
        if any(item.get("path") == path for item in state["pdf_links"]):
            toast("Already in Vault PDFs")
            return
        state["pdf_links"].append({"id": new_id(), "folder": "Root", "title": title, "path": path})
        save("pdf_links")
        toast(f"Saved '{title}' to Vault PDFs")

    def build_pdf_lab():
        psub = state["pdf_lab_sub"]
        head = [segmented(["Compress PDF", "Image → PDF"], psub, lambda i: set_state("pdf_lab_sub", i))]
        return head + (build_pdf_compress() if psub == 0 else build_img_to_pdf())

    def build_pdf_compress():
        src = state["pdf_cmp_src"]
        src_ok = bool(src and os.path.isfile(src))
        src_size = os.path.getsize(src) if src_ok else 0
        preset = state["pdf_cmp_preset"]
        busy = state["pdf_cmp_busy"]
        res = state["pdf_cmp_result"]
        engine = "PyMuPDF" if _HAS_PYMUPDF else ("pypdf + Pillow" if _HAS_PYPDF else "Missing PDF libs")

        def picked_pdf(path):
            state["pdf_cmp_src"] = path
            state["pdf_cmp_result"] = None
            refresh()

        name_in = field("Output name (optional)", value=state["pdf_cmp_name"])
        name_in.on_change = lambda e: state.__setitem__("pdf_cmp_name", e.control.value or "")

        preset_row = segmented(
            ["Light", "Balanced", "Strong", "Custom"],
            ["Light", "Balanced", "Strong", "Custom"].index(preset) if preset in ("Light", "Balanced", "Strong", "Custom") else 1,
            lambda i: set_state("pdf_cmp_preset", ["Light", "Balanced", "Strong", "Custom"][i]),
        )

        q_lbl = ft.Text(f"JPEG Quality: {state['pdf_cmp_quality']}%", size=12, color=MUTED)
        d_lbl = ft.Text(f"Target DPI: {state['pdf_cmp_dpi']}", size=12, color=MUTED)

        def on_q(e):
            v = int(e.control.value)
            state["pdf_cmp_quality"] = v
            q_lbl.value = f"JPEG Quality: {v}%"
            page.update()

        def on_d(e):
            v = int(e.control.value)
            state["pdf_cmp_dpi"] = v
            d_lbl.value = f"Target DPI: {v}"
            page.update()

        custom_ctrls = []
        if preset == "Custom":
            custom_ctrls = [
                q_lbl,
                ft.Slider(min=20, max=95, divisions=15, value=state["pdf_cmp_quality"], active_color=accent(), on_change=on_q),
                d_lbl,
                ft.Slider(min=72, max=300, divisions=19, value=state["pdf_cmp_dpi"], active_color=accent(), on_change=on_d),
            ]

        async def run_compress():
            try:
                out_dir = pdf_output_dir(src)
                result = await asyncio.to_thread(
                    compress_pdf_file,
                    src,
                    out_dir,
                    state["pdf_cmp_name"],
                    state["pdf_cmp_preset"],
                    state["pdf_cmp_quality"],
                    state["pdf_cmp_dpi"],
                    state["pdf_cmp_gray"],
                    state["pdf_cmp_strip"],
                )
                state["pdf_cmp_result"] = result
                state["pdf_cmp_busy"] = False
                refresh()
                toast(result["message"], error=not result["ok"])
            except Exception as ex:
                state["pdf_cmp_busy"] = False
                refresh()
                toast(f"Compression error: {ex}", error=True)

        def start(_):
            if not src_ok:
                toast("Choose a PDF file first", error=True)
                return
            if state["pdf_cmp_busy"]:
                return
            state["pdf_cmp_busy"] = True
            state["pdf_cmp_result"] = None
            refresh()
            page.run_task(run_compress)

        out = [
            form_card(
                ft.Row(
                    [
                        ft.Text("SOURCE PDF", size=11, weight=ft.FontWeight.BOLD, color=MUTED, expand=True),
                        pill(engine, GOOD if (_HAS_PYMUPDF or _HAS_PYPDF) else BAD, CARD_ALT),
                    ]
                ),
                list_row(
                    os.path.basename(src) if src_ok else "No PDF selected",
                    f"{format_bytes(src_size)}" if src_ok else "Tap Choose PDF to load a file",
                    badge(ft.Icons.PICTURE_AS_PDF, WARN if src_ok else MUTED),
                    actions=[
                        icon_button(ft.Icons.CLOSE, lambda _: (state.update(pdf_cmp_src="", pdf_cmp_result=None), refresh()), tooltip="Clear")
                    ]
                    if src_ok
                    else [],
                ),
                picker_button("Choose PDF", picked_pdf, ["pdf"], ft.Icons.FOLDER_OPEN),
            ),
            form_card(
                ft.Text("COMPRESSION", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                preset_row,
                ft.Text(
                    PDF_PRESETS[preset][3] if preset in PDF_PRESETS else f"Custom: {state['pdf_cmp_quality']}% quality • {state['pdf_cmp_dpi']} DPI",
                    size=11,
                    color=MUTED,
                ),
                *custom_ctrls,
                ft.Row(
                    [
                        ft.Switch(label="Grayscale", value=state["pdf_cmp_gray"], active_color=accent(), on_change=lambda e: state.__setitem__("pdf_cmp_gray", bool(e.control.value))),
                        ft.Switch(label="Strip metadata", value=state["pdf_cmp_strip"], active_color=accent(), on_change=lambda e: state.__setitem__("pdf_cmp_strip", bool(e.control.value))),
                    ],
                    alignment=ft.MainAxisAlignment.SPACE_BETWEEN,
                ),
                name_in,
                primary("Compressing..." if busy else "Compress PDF", start, ft.Icons.COMPRESS, disabled=busy or not src_ok),
            ),
        ]

        if busy:
            out.append(card(ft.Row([ft.ProgressRing(width=20, height=20, stroke_width=2.5, color=accent()), ft.Text("Compressing PDF...", size=13, color=MUTED)], spacing=12, alignment=ft.MainAxisAlignment.CENTER)))

        if res:
            if res["ok"]:
                ratio = min(1.0, max(0.0, res["compressed_bytes"] / max(res["original_bytes"], 1)))
                out.append(
                    card(
                        ft.Column(
                            [
                                ft.Row(
                                    [
                                        ft.Icon(ft.Icons.CHECK_CIRCLE, color=GOOD, size=18),
                                        ft.Text("Done", size=15, weight=ft.FontWeight.BOLD, expand=True),
                                        pill(f"-{res['saved_percent']:.1f}%", GOOD, "#66052e16"),
                                    ],
                                    spacing=6,
                                ),
                                ft.Row(
                                    [
                                        ft.Text(format_bytes(res["original_bytes"]), size=14, weight=ft.FontWeight.BOLD),
                                        ft.Icon(ft.Icons.ARROW_FORWARD, size=16, color=MUTED),
                                        ft.Text(format_bytes(res["compressed_bytes"]), size=14, weight=ft.FontWeight.BOLD, color=GOOD),
                                        ft.Container(expand=True),
                                        ft.Text(f"{res['pages']} pg • {res['backend']}", size=11, color=MUTED),
                                    ],
                                    spacing=6,
                                ),
                                ft.ProgressBar(value=ratio, color=GOOD, bgcolor=CARD_ALT, height=6, border_radius=4),
                                ft.Text(os.path.basename(res["output_path"]), size=11, color=MUTED, max_lines=1),
                                ft.Row(
                                    [
                                        primary("Save Copy" if is_mobile() else "Open PDF", lambda _, p=res["output_path"]: page.run_task(save_pdf_copy if is_mobile() else open_target, p), ft.Icons.DOWNLOAD if is_mobile() else ft.Icons.OPEN_IN_NEW, expand=True),
                                        secondary("Share" if is_mobile() else "Add to Vault", lambda _, p=res["output_path"]: page.run_task(open_target, p) if is_mobile() else save_pdf_to_library(p), ft.Icons.SHARE if is_mobile() else ft.Icons.BOOKMARK_ADD_OUTLINED, expand=True),
                                    ],
                                    spacing=8,
                                ),
                                *(
                                    [secondary("Add to Vault PDFs", lambda _, p=res["output_path"]: save_pdf_to_library(p), ft.Icons.BOOKMARK_ADD_OUTLINED)]
                                    if is_mobile()
                                    else []
                                ),
                            ],
                            spacing=10,
                            horizontal_alignment=ft.CrossAxisAlignment.STRETCH,
                        )
                    )
                )
            else:
                out.append(card(ft.Text(res["message"], size=13, color=BAD)))
        return out

    def build_img_to_pdf():
        images = state["img2pdf_files"]
        busy = state["img2pdf_busy"]
        res = state["img2pdf_result"]

        def on_added(paths):
            added = 0
            for p in paths:
                if p not in images:
                    images.append(p)
                    added += 1
            if added:
                state["img2pdf_result"] = None
                toast(f"Added {added} image(s)")
            refresh()

        def move(idx, delta):
            nxt = idx + delta
            if 0 <= nxt < len(images):
                images[idx], images[nxt] = images[nxt], images[idx]
                refresh()

        def remove(idx):
            images.pop(idx)
            refresh()

        name_in = field("Output PDF name", value=state["img2pdf_name"])
        name_in.on_change = lambda e: state.__setitem__("img2pdf_name", e.control.value or "")
        ps_dd = dropdown("Page size", state["img2pdf_page_size"], list(PAGE_SIZES_PT.keys()), expand=True)
        ps_dd.on_select = lambda e: state.__setitem__("img2pdf_page_size", e.control.value)
        or_dd = dropdown("Orientation", state["img2pdf_orient"], ["Auto", "Portrait", "Landscape"], expand=True)
        or_dd.on_select = lambda e: state.__setitem__("img2pdf_orient", e.control.value)
        dim_dd = dropdown("Max image size", state["img2pdf_max_dim"], list(MAX_DIM_OPTIONS.keys()))
        dim_dd.on_select = lambda e: state.__setitem__("img2pdf_max_dim", e.control.value)

        m_lbl = ft.Text(f"Margin: {int(state['img2pdf_margin'])} pt", size=12, color=MUTED)
        q_lbl = ft.Text(f"Quality: {int(state['img2pdf_quality'])}%", size=12, color=MUTED)

        def on_m(e):
            v = int(e.control.value)
            state["img2pdf_margin"] = v
            m_lbl.value = f"Margin: {v} pt"
            page.update()

        def on_q(e):
            v = int(e.control.value)
            state["img2pdf_quality"] = v
            q_lbl.value = f"Quality: {v}%"
            page.update()

        async def run_convert():
            try:
                out_dir = pdf_output_dir()
                max_px = MAX_DIM_OPTIONS.get(state["img2pdf_max_dim"], 2400)
                result = await asyncio.to_thread(
                    images_to_pdf_file,
                    list(images),
                    out_dir,
                    state["img2pdf_name"],
                    state["img2pdf_page_size"],
                    state["img2pdf_orient"],
                    float(state["img2pdf_margin"]),
                    int(state["img2pdf_quality"]),
                    max_px,
                )
                state["img2pdf_result"] = result
                state["img2pdf_busy"] = False
                refresh()
                toast(result["message"], error=not result["ok"])
            except Exception as ex:
                state["img2pdf_busy"] = False
                refresh()
                toast(f"Conversion error: {ex}", error=True)

        def start(_):
            if not images:
                toast("Add at least one image first", error=True)
                return
            if state["img2pdf_busy"]:
                return
            state["img2pdf_busy"] = True
            state["img2pdf_result"] = None
            refresh()
            page.run_task(run_convert)

        out = [
            form_card(
                ft.Row(
                    [
                        ft.Text(f"IMAGES ({len(images)})", size=11, weight=ft.FontWeight.BOLD, color=MUTED, expand=True),
                        pill("Pillow" if _HAS_PIL else "Missing Pillow", GOOD if _HAS_PIL else BAD, CARD_ALT),
                    ]
                ),
                ft.Row(
                    [
                        primary(
                            "Add Images",
                            lambda _: page.run_task(pick_multi_files, on_added, ["png", "jpg", "jpeg", "webp", "bmp"]),
                            ft.Icons.ADD_PHOTO_ALTERNATE,
                            expand=True,
                        ),
                        *(
                            [secondary("Clear", lambda _: (images.clear(), state.__setitem__("img2pdf_result", None), refresh()), ft.Icons.DELETE_SWEEP_OUTLINED)]
                            if images
                            else []
                        ),
                    ],
                    spacing=8,
                ),
            ),
        ]

        if not images:
            out.append(empty(ft.Icons.COLLECTIONS_OUTLINED, "Add one or more photos to merge into a PDF."))
        else:
            for i, p in enumerate(images):
                ok = os.path.isfile(p)
                sz = format_bytes(os.path.getsize(p)) if ok else "Missing"
                thumb = (
                    ft.Container(
                        ft.Image(src=p, width=38, height=38, fit=ft.BoxFit.COVER, border_radius=8),
                        width=38,
                        height=38,
                        border_radius=8,
                        clip_behavior=ft.ClipBehavior.ANTI_ALIAS,
                    )
                    if ok
                    else badge(ft.Icons.BROKEN_IMAGE_OUTLINED)
                )
                out.append(
                    list_row(
                        f"{i + 1}. {os.path.basename(p)}",
                        sz,
                        thumb,
                        actions=[
                            icon_button(ft.Icons.ARROW_UPWARD, lambda _, idx=i: move(idx, -1), size=17, disabled=i == 0),
                            icon_button(ft.Icons.ARROW_DOWNWARD, lambda _, idx=i: move(idx, 1), size=17, disabled=i == len(images) - 1),
                            icon_button(ft.Icons.CLOSE, lambda _, idx=i: remove(idx), color=BAD, size=17),
                        ],
                    )
                )

        out.append(
            form_card(
                ft.Text("LAYOUT & EXPORT", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                name_in,
                ft.Row([ps_dd, or_dd], spacing=8),
                dim_dd,
                m_lbl,
                ft.Slider(min=0, max=48, divisions=12, value=state["img2pdf_margin"], active_color=accent(), on_change=on_m),
                q_lbl,
                ft.Slider(min=40, max=95, divisions=11, value=state["img2pdf_quality"], active_color=accent(), on_change=on_q),
                primary(
                    "Converting..." if busy else f"Convert {len(images)} Image(s) to PDF",
                    start,
                    ft.Icons.PICTURE_AS_PDF,
                    disabled=busy or not images,
                ),
            )
        )

        if busy:
            out.append(card(ft.Row([ft.ProgressRing(width=20, height=20, stroke_width=2.5, color=accent()), ft.Text("Building PDF...", size=13, color=MUTED)], spacing=12, alignment=ft.MainAxisAlignment.CENTER)))

        if res:
            if res["ok"]:
                out.append(
                    card(
                        ft.Column(
                            [
                                ft.Row(
                                    [
                                        ft.Icon(ft.Icons.CHECK_CIRCLE, color=GOOD, size=18),
                                        ft.Text("PDF Created", size=15, weight=ft.FontWeight.BOLD, expand=True),
                                        pill(f"{res['pages']} pg • {format_bytes(res['output_bytes'])}", GOOD, "#66052e16"),
                                    ],
                                    spacing=6,
                                ),
                                ft.Text(os.path.basename(res["output_path"]), size=12, color=MUTED, max_lines=1),
                                ft.Row(
                                    [
                                        primary("Save Copy" if is_mobile() else "Open PDF", lambda _, p=res["output_path"]: page.run_task(save_pdf_copy if is_mobile() else open_target, p), ft.Icons.DOWNLOAD if is_mobile() else ft.Icons.OPEN_IN_NEW, expand=True),
                                        secondary("Share" if is_mobile() else "Add to Vault", lambda _, p=res["output_path"]: page.run_task(open_target, p) if is_mobile() else save_pdf_to_library(p), ft.Icons.SHARE if is_mobile() else ft.Icons.BOOKMARK_ADD_OUTLINED, expand=True),
                                    ],
                                    spacing=8,
                                ),
                                *(
                                    [secondary("Add to Vault PDFs", lambda _, p=res["output_path"]: save_pdf_to_library(p), ft.Icons.BOOKMARK_ADD_OUTLINED)]
                                    if is_mobile()
                                    else []
                                ),
                            ],
                            spacing=10,
                            horizontal_alignment=ft.CrossAxisAlignment.STRETCH,
                        )
                    )
                )
            else:
                out.append(card(ft.Text(res["message"], size=13, color=BAD)))
        return out

    def build_calc():
        mode = state["calc_mode"]
        mode_bar = segmented(["Sci", "Prog", "Eq", "Cpx"], mode, lambda i: set_state("calc_mode", i))
        return [mode_bar] + [build_calc_sci, build_calc_prog, build_calc_eq, build_calc_cpx][mode]()

    def build_calc_sci():
        expr_lbl = ft.Text(state["calc_expr"] or "0", size=30, weight=ft.FontWeight.BOLD, text_align=ft.TextAlign.RIGHT, max_lines=2)
        preview = ft.Text(" ", size=13, color=MUTED, text_align=ft.TextAlign.RIGHT)
        mem = state["calc_mem"]

        def update_preview():
            preview.value = " "
            if state["calc_expr"] and not state["calc_done"]:
                try:
                    preview.value = f"= {calculate(state['calc_expr'], state['calc_degrees'], state['calc_ans'])}"
                except Exception:
                    pass

        def current_numeric():
            if not state["calc_expr"]:
                return state["calc_ans"]
            return float(calculate(state["calc_expr"], state["calc_degrees"], state["calc_ans"]).replace("E", "e"))

        def mem_op(op):
            try:
                if op == "MC":
                    state["calc_mem"] = 0.0
                    toast("Memory cleared")
                elif op == "MR":
                    val_s = f"{state['calc_mem']:.12g}".replace("e", "E")
                    state["calc_expr"] = ("" if state["calc_done"] else state["calc_expr"]) + val_s
                    state["calc_done"] = False
                elif op == "M+":
                    state["calc_mem"] += current_numeric()
                    toast(f"M = {state['calc_mem']:.6g}")
                elif op == "M-":
                    state["calc_mem"] -= current_numeric()
                    toast(f"M = {state['calc_mem']:.6g}")
                refresh()
            except Exception:
                toast("Evaluate a valid number first", error=True)

        def press(tok):
            expr = state["calc_expr"]
            if tok == "C":
                expr = ""
            elif tok == "⌫":
                expr = "" if state["calc_done"] else re.sub(r"(asin\(|acos\(|atan\(|sinh\(|cosh\(|tanh\(|sqrt\(|cbrt\(|fact\(|sin\(|cos\(|tan\(|log\(|ln\(|abs\(|ANS|.)$", "", expr)
            elif tok == "=":
                if not expr:
                    return
                try:
                    result = calculate(expr, state["calc_degrees"], state["calc_ans"])
                    try:
                        state["calc_ans"] = float(result.replace("E", "e"))
                    except ValueError:
                        pass
                except ZeroDivisionError:
                    toast("Cannot divide by zero", error=True)
                    return
                except Exception:
                    toast("Check the expression", error=True)
                    return
                state["calc_history"] = [f"{expr} = {result}"] + state["calc_history"][:24]
                state["calc_expr"], state["calc_done"] = result, True
                save("calc_history")
                refresh()
                return
            else:
                if tok in ("sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "log", "ln", "sqrt", "cbrt", "abs", "fact"):
                    tok += "("
                if state["calc_done"] and tok not in ("÷", "×", "-", "+", "^", "%"):
                    expr = ""
                expr += tok
            state["calc_expr"], state["calc_done"] = expr, False
            expr_lbl.value = expr or "0"
            update_preview()
            page.update()

        def key(lbl):
            bg, fg = CARD_ALT, TEXT
            if lbl == "=":
                bg, fg = accent(), "white"
            elif lbl in ("C", "⌫"):
                bg, fg = "#35111e", BAD
            elif lbl in ("÷", "×", "-", "+", "^", "%"):
                bg, fg = accent_soft(), accent()
            elif not (lbl.isdigit() or lbl == "."):
                bg, fg = "#111827", "#b7c3d8"
            disp = {"sqrt": "√", "cbrt": "∛", "fact": "n!"}.get(lbl, lbl)
            return ft.Container(
                ft.Icon(ft.Icons.BACKSPACE_OUTLINED, size=19, color=fg)
                if lbl == "⌫"
                else ft.Text(disp, size=17 if len(disp) == 1 else 12.5, weight=ft.FontWeight.W_600, color=fg),
                bgcolor=bg,
                border_radius=13,
                height=46,
                alignment=ft.Alignment(0, 0),
                expand=1,
                ink=True,
                on_click=lambda _, t=lbl: press(t),
            )

        inv = state["calc_inv"]
        row1 = ["asin", "acos", "atan", "sinh", "cosh"] if inv else ["sin", "cos", "tan", "log", "ln"]
        row2 = ["cbrt", "abs", "fact", "tanh", "÷"] if inv else ["sqrt", "(", ")", "^", "÷"]
        rows = [
            row1,
            row2,
            ["7", "8", "9", "C", "⌫"],
            ["4", "5", "6", "×", "-"],
            ["1", "2", "3", "+", "π"],
            ["0", ".", "e", "ANS", "="],
        ]
        update_preview()

        mem_bar = ft.Row(
            [
                ft.Container(
                    ft.Text(m, size=11, weight=ft.FontWeight.W_600, color=accent() if (m == "MR" and mem != 0) else MUTED),
                    bgcolor=accent_soft() if (m == "MR" and mem != 0) else CARD_ALT,
                    border_radius=8,
                    padding=ft.Padding.symmetric(horizontal=9, vertical=5),
                    expand=True,
                    alignment=ft.Alignment(0, 0),
                    on_click=lambda _, op=m: mem_op(op),
                )
                for m in ("MC", "MR", "M+", "M-")
            ],
            spacing=5,
        )

        display = ft.Container(
            ft.Column(
                [
                    ft.Row(
                        [
                            ft.Container(
                                ft.Text("DEG" if state["calc_degrees"] else "RAD", size=11, weight=ft.FontWeight.BOLD, color=accent()),
                                bgcolor=accent_soft(),
                                border_radius=8,
                                padding=ft.Padding.symmetric(horizontal=9, vertical=4),
                                on_click=lambda _: (state.__setitem__("calc_degrees", not state["calc_degrees"]), refresh()),
                            ),
                            ft.Container(
                                ft.Text("2nd" if not inv else "1st", size=11, weight=ft.FontWeight.BOLD, color="white" if inv else MUTED),
                                bgcolor=accent() if inv else CARD_ALT,
                                border_radius=8,
                                padding=ft.Padding.symmetric(horizontal=9, vertical=4),
                                on_click=lambda _: (state.__setitem__("calc_inv", not state["calc_inv"]), refresh()),
                            ),
                            *([pill(f"M {mem:g}", GOOD, "#66052e16")] if mem != 0 else []),
                            ft.Container(expand=True),
                            copy_button(state["calc_expr"] or "0", "Value"),
                        ],
                        spacing=6,
                    ),
                    expr_lbl,
                    preview,
                ],
                horizontal_alignment=ft.CrossAxisAlignment.END,
                spacing=2,
            ),
            bgcolor=FIELD,
            border_radius=16,
            padding=12,
        )

        def reuse(line):
            state["calc_expr"], state["calc_done"] = line.rsplit(" = ", 1)[-1], True
            refresh()

        out = [card(ft.Column([display, mem_bar, *[ft.Row([key(k) for k in r], spacing=5) for r in rows]], spacing=6), padding=10)]
        if state["calc_history"]:
            def clear(_):
                state["calc_history"] = []
                save("calc_history")
                refresh()

            out.append(section("History", ft.TextButton("Clear", on_click=clear)))
            out += [
                card(ft.Text(line, size=13), padding=10, radius=12, on_click=lambda _, x=line: reuse(x))
                for line in state["calc_history"][:8]
            ]
        return out

    def build_calc_prog():
        base_map = {"DEC": 10, "HEX": 16, "OCT": 8, "BIN": 2}
        base = state["prog_base"]
        val_in = field(f"Integer ({base})", value=state["prog_val"])
        hex_out = ft.Text("—", size=14, weight=ft.FontWeight.BOLD, color=accent(), expand=True, selectable=True)
        dec_out = ft.Text("—", size=14, weight=ft.FontWeight.BOLD, expand=True, selectable=True)
        oct_out = ft.Text("—", size=14, weight=ft.FontWeight.BOLD, expand=True, selectable=True)
        bin_out = ft.Text("—", size=13, weight=ft.FontWeight.BOLD, color=GOOD, expand=True, selectable=True)

        def group_bin(n):
            b = format(n, "b")
            pad = (-len(b)) % 4
            b = ("0" * pad) + b
            return " ".join(b[i:i + 4] for i in range(0, len(b), 4))

        def update_conv(_=None):
            raw = (val_in.value or "").strip().replace(" ", "")
            state["prog_val"] = raw
            if not raw:
                hex_out.value = dec_out.value = oct_out.value = bin_out.value = "—"
            else:
                try:
                    n = int(raw, base_map[base])
                    if n < 0:
                        hex_out.value = f"-0x{abs(n):X}"
                        dec_out.value = str(n)
                        oct_out.value = f"-0o{abs(n):o}"
                        bin_out.value = f"-{group_bin(abs(n))}"
                    else:
                        hex_out.value = f"0x{n:X}"
                        dec_out.value = str(n)
                        oct_out.value = f"0o{n:o}"
                        bin_out.value = group_bin(n)
                except ValueError:
                    hex_out.value = dec_out.value = oct_out.value = bin_out.value = "Invalid"
            page.update()

        val_in.on_change = update_conv
        update_conv()

        # Bitwise ops
        bw_a = field("A (dec or 0x..)", expand=True)
        bw_b = field("B (dec or 0x..)", expand=True)
        bw_out = ft.Text("Result: —", size=13, color=accent(), weight=ft.FontWeight.W_600, selectable=True)

        def parse_int(s):
            return int((s or "").strip(), 0)

        def do_bw(op):
            try:
                a = parse_int(bw_a.value)
                if op == "NOT":
                    r = ~a
                else:
                    b = parse_int(bw_b.value)
                    r = {"AND": a & b, "OR": a | b, "XOR": a ^ b, "<<": a << min(b, 64), ">>": a >> max(0, b)}[op]
                bw_out.value = f"{op}:  DEC {r}  |  HEX {r:#X}  |  BIN {bin(r)}"
            except ValueError:
                bw_out.value = "Enter valid integers (e.g. 25 or 0x19)"
            page.update()

        return [
            form_card(
                ft.Text("BASE CONVERTER", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                segmented(list(base_map), list(base_map).index(base), lambda i: set_state("prog_base", list(base_map)[i])),
                val_in,
                ft.Row([pill("HEX", accent(), accent_soft()), hex_out, copy_button(hex_out.value, "HEX")]),
                ft.Row([pill("DEC", TEXT, CARD_ALT), dec_out, copy_button(dec_out.value, "DEC")]),
                ft.Row([pill("OCT", TEXT, CARD_ALT), oct_out, copy_button(oct_out.value, "OCT")]),
                ft.Row([pill("BIN", GOOD, "#66052e16"), bin_out, copy_button(bin_out.value, "BIN")]),
            ),
            form_card(
                ft.Text("BITWISE OPS", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                ft.Row([bw_a, bw_b], spacing=8),
                ft.Row(
                    [secondary(op, lambda _, o=op: do_bw(o), expand=True, height=38) for op in ("AND", "OR", "XOR")],
                    spacing=6,
                ),
                ft.Row(
                    [secondary(op, lambda _, o=op: do_bw(o), expand=True, height=38) for op in ("NOT", "<<", ">>")],
                    spacing=6,
                ),
                bw_out,
            ),
        ]

    def build_calc_eq():
        # Quadratic solver
        qa, qb, qc = number_field("a", expand=True), number_field("b", expand=True), number_field("c", expand=True)
        q_out = ft.Text("ax² + bx + c = 0", size=13, color=accent(), weight=ft.FontWeight.W_600, selectable=True)

        def solve_q(_):
            try:
                q_out.value = solve_quadratic(parse_number(qa.value), parse_number(qb.value), parse_number(qc.value))
            except ValueError:
                q_out.value = "Enter valid numbers for a, b, c"
            page.update()

        # 2x2 Linear solver
        m2 = [[number_field("a₁", expand=True), number_field("b₁", expand=True), number_field("c₁", expand=True)],
              [number_field("a₂", expand=True), number_field("b₂", expand=True), number_field("c₂", expand=True)]]
        l2_out = ft.Text("a₁x + b₁y = c₁,  a₂x + b₂y = c₂", size=12.5, color=accent(), weight=ft.FontWeight.W_600, selectable=True)

        def solve_2(_):
            try:
                A = [[parse_number(m2[0][0].value), parse_number(m2[0][1].value)],
                     [parse_number(m2[1][0].value), parse_number(m2[1][1].value)]]
                b = [parse_number(m2[0][2].value), parse_number(m2[1][2].value)]
                x, y = solve_linear_system(A, b)
                l2_out.value = f"x = {x:.6g}   |   y = {y:.6g}"
            except ValueError as ex:
                l2_out.value = str(ex)
            page.update()

        # 3x3 Linear solver
        m3 = [[number_field(f"{'xyz'[c]}{r+1}", expand=True) for c in range(3)] + [number_field(f"d{r+1}", expand=True)] for r in range(3)]
        l3_out = ft.Text("Solve 3 equations in x, y, z", size=12.5, color=accent(), weight=ft.FontWeight.W_600, selectable=True)

        def solve_3(_):
            try:
                A = [[parse_number(m3[r][c].value) for c in range(3)] for r in range(3)]
                b = [parse_number(m3[r][3].value) for r in range(3)]
                x, y, z = solve_linear_system(A, b)
                l3_out.value = f"x = {x:.5g}  |  y = {y:.5g}  |  z = {z:.5g}"
            except ValueError as ex:
                l3_out.value = str(ex)
            page.update()

        return [
            form_card(
                ft.Text("QUADRATIC SOLVER", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                ft.Row([qa, qb, qc], spacing=6),
                primary("Solve Quadratic", solve_q),
                q_out,
            ),
            form_card(
                ft.Text("2×2 LINEAR SYSTEM", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                ft.Row(m2[0], spacing=5),
                ft.Row(m2[1], spacing=5),
                primary("Solve x, y", solve_2),
                l2_out,
            ),
            form_card(
                ft.Text("3×3 LINEAR SYSTEM", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                ft.Row(m3[0], spacing=4),
                ft.Row(m3[1], spacing=4),
                ft.Row(m3[2], spacing=4),
                primary("Solve x, y, z", solve_3),
                l3_out,
            ),
        ]

    def build_calc_cpx():
        z1a, z1b = number_field("z₁ Real", expand=True), number_field("z₁ Imag", expand=True)
        z2a, z2b = number_field("z₂ Real", expand=True), number_field("z₂ Imag", expand=True)
        out_lbl = ft.Text("Enter z₁ and z₂ (a + jb)", size=13, color=accent(), weight=ft.FontWeight.W_600, selectable=True)

        def fmt_z(z: complex) -> str:
            sign = "+" if z.imag >= 0 else "-"
            mag, ang = cmath.polar(z)
            return f"Rect:  {z.real:.5g} {sign} j{abs(z.imag):.5g}\nPolar: {mag:.5g} ∠ {math.degrees(ang):.2f}°"

        def run_op(op):
            try:
                z1 = complex(parse_number(z1a.value), parse_number(z1b.value))
                if op in ("|z₁|", "conj"):
                    out_lbl.value = f"|z₁| = {abs(z1):.6g}  ∠  {math.degrees(cmath.phase(z1)):.2f}°" if op == "|z₁|" else fmt_z(z1.conjugate())
                else:
                    z2 = complex(parse_number(z2a.value), parse_number(z2b.value))
                    res = {"+": z1 + z2, "-": z1 - z2, "×": z1 * z2, "÷": z1 / z2}[op]
                    out_lbl.value = f"z₁ {op} z₂:\n{fmt_z(res)}"
            except ZeroDivisionError:
                out_lbl.value = "Cannot divide by 0 + j0"
            except ValueError:
                out_lbl.value = "Enter valid numbers"
            page.update()

        return [
            form_card(
                ft.Text("COMPLEX ARITHMETIC", size=11, weight=ft.FontWeight.BOLD, color=MUTED),
                ft.Row([z1a, z1b], spacing=6),
                ft.Row([z2a, z2b], spacing=6),
                ft.Row([primary(op, lambda _, o=op: run_op(o), expand=True, height=40) for op in ("+", "-", "×", "÷")], spacing=6),
                ft.Row([secondary("|z₁|", lambda _: run_op("|z₁|"), expand=True, height=38), secondary("conj(z₁)", lambda _: run_op("conj"), expand=True, height=38)], spacing=6),
                out_lbl,
            )
        ]

    def build_circuit():
        # Ohm's law
        inputs = [number_field(lbl, expand=True) for lbl in ("V (volts)", "I (amps)", "R (ohms)", "P (watts)")]
        ohm_out = ft.Text("Fill any two values", size=13, color=accent(), selectable=True)

        def solve(_):
            try:
                values = [parse_number(c.value) if (c.value or "").strip() else None for c in inputs]
                v, i, r, p = solve_power_triangle(*values)
                ohm_out.value = "   ".join(
                    [f"V = {engineering(v, 'V')}", f"I = {engineering(i, 'A')}", f"R = {engineering(r, 'Ω')}", f"P = {engineering(p, 'W')}"]
                )
            except ZeroDivisionError:
                ohm_out.value = "These values would divide by zero"
            except ValueError as ex:
                ohm_out.value = str(ex) if "two" in str(ex) else "Invalid values"
            page.update()

        def clear(_):
            for c in inputs:
                c.value = ""
            ohm_out.value = "Fill any two values"
            page.update()

        # RC
        rc_r, rc_c = number_field("R (ohms)", expand=True), number_field("C (µF)", expand=True)
        rc_out = ft.Text("τ = RC,  f_c = 1 / 2πRC", size=13, color=accent(), selectable=True)

        def solve_rc(_):
            try:
                r, c = parse_number(rc_r.value), parse_number(rc_c.value) * 1e-6
                if r <= 0 or c <= 0:
                    raise ValueError
                tau = r * c
                rc_out.value = (
                    f"τ = {engineering(tau, 's')}   5τ = {engineering(5 * tau, 's')}   "
                    f"f_c = {engineering(1 / (2 * math.pi * tau), 'Hz')}"
                )
            except ValueError:
                rc_out.value = "Enter positive R and C"
            page.update()

        # Rect <-> polar
        cx_a, cx_b = field("Real / Magnitude", expand=True), field("Imag / Angle (°)", expand=True)
        cx_out = ft.Text("Result: —", size=13, color=accent(), selectable=True)

        def convert(to_polar):
            try:
                a, b = parse_number(cx_a.value), parse_number(cx_b.value)
                if to_polar:
                    mag, ang = cmath.polar(complex(a, b))
                    cx_out.value = f"{mag:.4f} ∠ {math.degrees(ang):.2f}°"
                else:
                    z = cmath.rect(a, math.radians(b))
                    cx_out.value = f"{z.real:.4f} {'+' if z.imag >= 0 else '-'} j{abs(z.imag):.4f}"
            except ValueError:
                cx_out.value = "Invalid input"
            page.update()

        heading = lambda t: ft.Text(t, size=15, weight=ft.FontWeight.W_600)
        return [
            form_card(
                heading("Ohm's law & power"),
                ft.Row(inputs[:2]),
                ft.Row(inputs[2:]),
                ft.Row([primary("Solve", solve, expand=True), secondary("Clear", clear)]),
                ohm_out,
            ),
            form_card(heading("RC time constant"), ft.Row([rc_r, rc_c]), primary("Calculate", solve_rc), rc_out),
            form_card(
                heading("Rectangular ↔ polar"),
                ft.Row([cx_a, cx_b]),
                ft.Row(
                    [
                        primary("Rect → Polar", lambda _: convert(True), expand=True),
                        secondary("Polar → Rect", lambda _: convert(False), expand=True),
                    ]
                ),
                cx_out,
            ),
        ]

    def stopwatch_value():
        running = time.monotonic() - state["sw_start"] if state["sw_running"] else 0.0
        return state["sw_elapsed"] + running

    def fmt_stopwatch(s):
        cs = int(s * 100)
        return f"{cs // 360000:02d}:{cs // 6000 % 60:02d}:{cs // 100 % 60:02d}.{cs % 100:02d}"

    def countdown_left():
        return max(0.0, state["cd_end"] - time.monotonic()) if state["cd_end"] else state["cd_left"]

    def fmt_countdown(s):
        total = math.ceil(s)
        return f"{total // 60:02d}:{total % 60:02d}"

    def build_timer():
        sw_txt = ft.Text(fmt_stopwatch(stopwatch_value()), size=42, weight=ft.FontWeight.BOLD)
        live["sw"] = sw_txt

        def toggle(_):
            if state["sw_running"]:
                state["sw_elapsed"] = stopwatch_value()
                state["sw_running"] = False
            else:
                state["sw_start"] = time.monotonic()
                state["sw_running"] = True
            refresh()

        def lap(_):
            if stopwatch_value() > 0:
                state["sw_laps"].insert(0, fmt_stopwatch(stopwatch_value()))
                refresh()

        def reset(_):
            state.update(sw_running=False, sw_elapsed=0.0, sw_laps=[])
            refresh()

        laps = [
            ft.Row([ft.Text(f"Lap {len(state['sw_laps']) - i}", size=12, color=MUTED, expand=True), ft.Text(v, size=13)])
            for i, v in enumerate(state["sw_laps"][:10])
        ]

        cd_active = bool(state["cd_end"])
        cd_txt = ft.Text(fmt_countdown(countdown_left()), size=42, weight=ft.FontWeight.BOLD, color=accent())
        live["cd"] = cd_txt
        minutes_in = number_field("Minutes", expand=True)

        def start(seconds):
            state["cd_end"], state["cd_left"] = time.monotonic() + seconds, seconds
            refresh()

        def start_custom(_):
            if state["cd_left"] and not (minutes_in.value or "").strip():
                start(state["cd_left"])
                return
            try:
                minutes = parse_number(minutes_in.value)
                if not 0 < minutes <= 999:
                    raise ValueError
            except ValueError:
                toast("Enter minutes between 0 and 999", error=True)
                return
            start(minutes * 60)

        def pause(_):
            state["cd_left"], state["cd_end"] = countdown_left(), 0.0
            refresh()

        def cancel(_):
            state["cd_left"], state["cd_end"] = 0.0, 0.0
            refresh()

        center = ft.CrossAxisAlignment.CENTER
        return [
            card(
                ft.Column(
                    [
                        section("Stopwatch"),
                        sw_txt,
                        ft.Row(
                            [
                                primary("Pause" if state["sw_running"] else "Start", toggle, expand=True),
                                secondary("Lap", lap, expand=True),
                                secondary("Reset", reset, expand=True),
                            ]
                        ),
                        *laps,
                    ],
                    horizontal_alignment=center,
                    spacing=10,
                )
            ),
            card(
                ft.Column(
                    [
                        section("Countdown"),
                        cd_txt,
                        ft.Row(
                            [secondary(f"{m}m", lambda _, s=m * 60: start(s), height=36, expand=True) for m in (1, 5, 10, 25)],
                            spacing=6,
                        ),
                        ft.Row(
                            [
                                minutes_in,
                                primary("Pause", pause) if cd_active else primary("Resume" if state["cd_left"] else "Start", start_custom),
                                secondary("Cancel", cancel),
                            ],
                            spacing=6,
                        ),
                        ft.Text("The alert appears while the app is open.", size=11, color=MUTED),
                    ],
                    horizontal_alignment=center,
                    spacing=10,
                )
            ),
        ]

    async def clock_task():
        while True:
            await asyncio.sleep(0.1)
            try:
                if state["cd_end"] and time.monotonic() >= state["cd_end"]:
                    state["cd_end"], state["cd_left"] = 0.0, 0.0
                    if state["tab"] == 1:
                        refresh()
                    dlg = dialog("Time's up", [ft.Text("Your countdown has finished.")], [ft.TextButton("OK", on_click=lambda _: close(dlg))])
                if state["tab"] == 1 and state["tools_sub"] == 3:
                    for name, running, value in (
                        ("sw", state["sw_running"], lambda: fmt_stopwatch(stopwatch_value())),
                        ("cd", state["cd_end"], lambda: fmt_countdown(countdown_left())),
                    ):
                        if running and name in live:
                            text = value()
                            if live[name].value != text:
                                live[name].value = text
                                live[name].update()
            except Exception:
                return  # page closed

    def build_units():
        choice = dropdown("Conversion", state.get("unit", "m → ft"), list(CONVERSIONS))
        value_in = number_field("Value", value=state.get("unit_value", ""))
        result = ft.Text("—", size=30, weight=ft.FontWeight.BOLD, color=accent(), selectable=True)

        def compute():
            state["unit"], state["unit_value"] = choice.value, value_in.value
            try:
                result.value = f"{CONVERSIONS[choice.value][0](parse_number(value_in.value)):,.6g} {choice.value.split('→ ')[1]}"
            except ValueError:
                result.value = "—"

        def changed(_):
            compute()
            page.update()

        def swap(_):
            choice.value = CONVERSIONS[choice.value][1]
            changed(None)

        choice.on_select = changed
        value_in.on_change = changed
        compute()
        return [form_card(choice, value_in, secondary("Swap direction", swap, ft.Icons.SWAP_VERT), result)]

    # ========================================================
    #  3. PLAN (calendar + notes)
    # ========================================================
    def build_plan():
        sub = state["notes_sub"]

        def pick(i):
            state["editing_note_id"] = None
            set_state("notes_sub", i)

        subtitles = [
            "English calendar & reminders",
            "தமிழ் நாட்காட்டி • விரதங்கள்",
            "Ideas, lists & notes",
            "Cinema Petti • Watchlist corner",
        ]
        head = [
            screen_title("Plan", subtitles[sub] if sub < len(subtitles) else "Plan"),
            segmented(["Calendar", "Tamil", "Notes", "Cinema"], sub, pick),
        ]
        return head + [build_calendar, build_tamil_calendar, build_notes, build_cinema_petti][sub]()

    def build_tamil_calendar():
        yr, mo, sel_iso = state["tam_year"], state["tam_month"], state["tam_selected"]
        today = datetime.date.today()
        today_iso = today.isoformat()
        try:
            sel_date = datetime.date.fromisoformat(sel_iso)
        except ValueError:
            sel_date = today
            sel_iso = today_iso

        def shift(delta):
            idx = yr * 12 + mo - 1 + delta
            state["tam_year"], state["tam_month"] = idx // 12, idx % 12 + 1
            refresh()

        def go_today(_):
            now = datetime.date.today()
            state.update(tam_year=now.year, tam_month=now.month, tam_selected=now.isoformat())
            refresh()

        # Precompute Tamil info for every day in the displayed Gregorian month
        num_days = calendar.monthrange(yr, mo)[1]
        month_info = {day: tamil_date_info(datetime.date(yr, mo, day)) for day in range(1, num_days + 1)}
        m_first = month_info[1]
        m_last = month_info[num_days]
        tamil_span = (
            f"{m_first['month_ta']}"
            if m_first["month_idx"] == m_last["month_idx"]
            else f"{m_first['month_ta']} – {m_last['month_ta']}"
        )

        # Color legend: Pournami (#fbbf24), Amavasai (#94a3b8), Thiruvonam (#22d3ee)
        POURNAMI_COL = "#fbbf24"
        AMAVASAI_COL = "#cbd5e1"
        THIRUVONAM_COL = "#22d3ee"

        rows = [
            ft.Row(
                [ft.Text(d, size=10.5, color=MUTED, text_align=ft.TextAlign.CENTER, expand=True) for d in ("தி", "செ", "பு", "வி", "வெ", "ச", "ஞா")],
                spacing=3,
            )
        ]
        for week in calendar.monthcalendar(yr, mo):
            cells = []
            for d in week:
                if d == 0:
                    cells.append(ft.Container(expand=True, height=48))
                else:
                    iso = f"{yr:04d}-{mo:02d}-{d:02d}"
                    info = month_info[d]
                    is_sel = iso == sel_iso
                    is_today = iso == today_iso
                    dots = []
                    if info["is_pournami"]:
                        dots.append(ft.Container(width=6, height=6, border_radius=3, bgcolor=POURNAMI_COL))
                    if info["is_amavasai"]:
                        dots.append(ft.Container(width=6, height=6, border_radius=3, bgcolor=AMAVASAI_COL, border=ft.Border.all(1, "#0b111e")))
                    if info["is_thiruvonam"]:
                        dots.append(ft.Container(width=6, height=6, border_radius=3, bgcolor=THIRUVONAM_COL))
                    bg = accent() if is_sel else (
                        "#2a2208" if info["is_pournami"] else (
                            "#092733" if info["is_thiruvonam"] else (
                                "#1e2536" if info["is_amavasai"] else FIELD
                            )
                        )
                    )
                    cells.append(
                        ft.Container(
                            ft.Column(
                                [
                                    ft.Text(
                                        str(d),
                                        size=11.5,
                                        weight=ft.FontWeight.BOLD if (is_sel or is_today or dots) else ft.FontWeight.NORMAL,
                                        color="white" if is_sel else TEXT,
                                    ),
                                    ft.Text(str(info["day"]), size=9, color="#dbeafe" if is_sel else MUTED),
                                    ft.Row(dots, spacing=2, alignment=ft.MainAxisAlignment.CENTER, height=6),
                                ],
                                spacing=1,
                                alignment=ft.MainAxisAlignment.CENTER,
                                horizontal_alignment=ft.CrossAxisAlignment.CENTER,
                            ),
                            height=48,
                            expand=True,
                            border_radius=10,
                            bgcolor=bg,
                            border=ft.Border.all(1.5, accent()) if (is_today and not is_sel) else None,
                            on_click=lambda _, x=iso: set_state("tam_selected", x),
                        )
                    )
            rows.append(ft.Row(cells, spacing=3))

        legend = ft.Row(
            [
                ft.Row([ft.Container(width=8, height=8, border_radius=4, bgcolor=POURNAMI_COL), ft.Text("பௌர்ணமி", size=10.5, color=MUTED)], spacing=4),
                ft.Row([ft.Container(width=8, height=8, border_radius=4, bgcolor=AMAVASAI_COL), ft.Text("அமாவாசை", size=10.5, color=MUTED)], spacing=4),
                ft.Row([ft.Container(width=8, height=8, border_radius=4, bgcolor=THIRUVONAM_COL), ft.Text("திருவோணம்", size=10.5, color=MUTED)], spacing=4),
            ],
            alignment=ft.MainAxisAlignment.SPACE_AROUND,
        )

        cal_card = card(
            ft.Column(
                [
                    ft.Row(
                        [
                            icon_button(ft.Icons.CHEVRON_LEFT, lambda _: shift(-1)),
                            ft.Column(
                                [
                                    ft.Text(f"{calendar.month_name[mo]} {yr}", size=15.5, weight=ft.FontWeight.BOLD, text_align=ft.TextAlign.CENTER),
                                    ft.Text(f"{m_first['year_ta']}  •  {tamil_span}", size=11, color=accent(), text_align=ft.TextAlign.CENTER),
                                ],
                                spacing=0,
                                expand=True,
                                horizontal_alignment=ft.CrossAxisAlignment.CENTER,
                            ),
                            ft.TextButton("Today", on_click=go_today),
                            icon_button(ft.Icons.CHEVRON_RIGHT, lambda _: shift(1)),
                        ],
                        vertical_alignment=ft.CrossAxisAlignment.CENTER,
                    ),
                    *rows,
                    legend,
                ],
                spacing=6,
            ),
            padding=12,
        )

        # Selected day detail card
        sel_info = tamil_date_info(sel_date)
        event_pills = [
            pill(
                f"{ta} ({en})",
                POURNAMI_COL if en == "Pournami" else (THIRUVONAM_COL if "Thiruvona" in en else (AMAVASAI_COL if en == "Amavasai" else accent())),
                CARD_ALT,
            )
            for ta, en in sel_info["events"]
        ]
        detail_card = card(
            ft.Column(
                [
                    ft.Row(
                        [
                            ft.Column(
                                [
                                    ft.Text(f"{sel_info['month_ta']} {sel_info['day']}  •  {sel_info['year_ta']}", size=17, weight=ft.FontWeight.BOLD),
                                    ft.Text(f"{sel_info['month_en']} {sel_info['day']}  •  {sel_info['weekday_ta']} ({sel_date.strftime('%d %b %Y')})", size=11.5, color=MUTED),
                                ],
                                spacing=2,
                                expand=True,
                            ),
                            pill(sel_info["paksha_ta"], accent(), accent_soft()),
                        ]
                    ),
                    *(
                        [ft.Row(event_pills, wrap=True, spacing=6, run_spacing=6)]
                        if event_pills
                        else []
                    ),
                    ft.Divider(height=1, color=BORDER),
                    ft.Column(
                        [
                            ft.Text("நல்ல நேரம் (Nalla Neram)", size=10.5, color=MUTED, weight=ft.FontWeight.W_600),
                            ft.Row(
                                [
                                    ft.Column([ft.Text("காலை (AM)", size=9.5, color=MUTED), ft.Text(sel_info["nalla_am"], size=12.5, weight=ft.FontWeight.W_600, color=GOOD)], expand=True),
                                    ft.Column([ft.Text("மாலை (PM)", size=9.5, color=MUTED), ft.Text(sel_info["nalla_pm"], size=12.5, weight=ft.FontWeight.W_600, color=GOOD)], expand=True),
                                ],
                                spacing=6,
                            ),
                        ],
                        spacing=4,
                    ),
                    ft.Divider(height=1, color=BORDER),
                    ft.Row(
                        [
                            ft.Column([ft.Text("ராகு காலம்", size=9.5, color=MUTED), ft.Text(sel_info["rahu"], size=11, weight=ft.FontWeight.W_600, color=BAD)], expand=True),
                            ft.Column([ft.Text("எமகண்டம்", size=9.5, color=MUTED), ft.Text(sel_info["yama"], size=11, weight=ft.FontWeight.W_600, color=WARN)], expand=True),
                            ft.Column([ft.Text("குளிகை", size=9.5, color=MUTED), ft.Text(sel_info["kuligai"], size=11, weight=ft.FontWeight.W_600, color=GOOD)], expand=True),
                        ],
                        spacing=4,
                    ),
                ],
                spacing=10,
            ),
            padding=14,
        )

        # Monthly special viratham list (Pournami, Amavasai, Thiruvona Viratham)
        special_rows = []
        for day in range(1, num_days + 1):
            info = month_info[day]
            iso = f"{yr:04d}-{mo:02d}-{day:02d}"
            labels = []
            col = accent()
            if info["is_pournami"]:
                labels.append("பௌர்ணமி (Pournami)")
                col = POURNAMI_COL
            if info["is_amavasai"]:
                labels.append("அமாவாசை (Amavasai)")
                col = AMAVASAI_COL
            if info["is_thiruvonam"]:
                labels.append("திருவோண விரதம் (Thiruvonam)")
                col = THIRUVONAM_COL
            if labels:
                special_rows.append(
                    list_row(
                        "  •  ".join(labels),
                        f"{iso}  •  {info['month_ta']} {info['day']} ({info['weekday_ta']})",
                        badge(ft.Icons.AUTO_AWESOME, col),
                        on_click=lambda _, x=iso: set_state("tam_selected", x),
                    )
                )

        return [
            cal_card,
            detail_card,
            section("Pournami • Amavasai • Thiruvona Viratham"),
            *(special_rows or [empty(ft.Icons.NIGHTS_STAY_OUTLINED, "No markers in this month.")]),
        ]

    def build_cinema_petti():
        items = state["cinema_petti"]
        flt = state["cinema_filter"]
        q = (state["cinema_query"] or "").strip().lower()
        statuses = ["Watchlist", "Watching", "Watched"]
        status_colors = {"Watchlist": (WARN, "#3b2706"), "Watching": (accent(), accent_soft()), "Watched": (GOOD, "#66052e16")}

        def open_item_editor(existing=None):
            t_in = field("Title", value=existing.get("title", "") if existing else "")
            type_dd = dropdown("Type", existing.get("type", "Movie") if existing else "Movie", ["Movie", "Series", "Anime", "Doc"], expand=True)
            lang_dd = dropdown("Language", existing.get("language", "Tamil") if existing else "Tamil", ["Tamil", "English", "Malayalam", "Hindi", "Telugu", "Kannada", "Other"], expand=True)
            st_dd = dropdown("Status", existing.get("status", "Watchlist") if existing else "Watchlist", statuses, expand=True)
            plat_dd = dropdown("Platform", existing.get("platform", "Theatre") if existing else "Theatre", ["Theatre", "Netflix", "Prime", "Hotstar", "SonyLIV", "Zee5", "Other"], expand=True)
            rate_in = number_field("Rating (1–10)", value=str(existing.get("rating", "")) if existing and existing.get("rating") else "", expand=True)
            prog_in = field("Progress (e.g. S2 E04)", value=existing.get("progress", "") if existing else "", expand=True)
            poster_in = field("Poster URL or path (optional)", value=existing.get("poster", "") if existing else "")
            note_in = field("Notes / Review", value=existing.get("notes", "") if existing else "", multiline=True, min_lines=2, max_lines=4)

            def picked_poster(path):
                poster_in.value = path

            def save_item(_):
                title = (t_in.value or "").strip()
                if not title:
                    toast("Enter a movie or show title", error=True)
                    return
                rating = ""
                raw_r = (rate_in.value or "").strip()
                if raw_r:
                    try:
                        rv = float(raw_r)
                        if 0 < rv <= 10:
                            rating = round(rv, 1)
                        else:
                            raise ValueError
                    except ValueError:
                        toast("Rating must be between 1 and 10", error=True)
                        return
                entry = {
                    "id": existing["id"] if existing else new_id(),
                    "title": title,
                    "type": type_dd.value or "Movie",
                    "language": lang_dd.value or "Tamil",
                    "status": st_dd.value or "Watchlist",
                    "platform": plat_dd.value or "Other",
                    "rating": rating,
                    "progress": (prog_in.value or "").strip(),
                    "poster": (poster_in.value or "").strip(),
                    "notes": (note_in.value or "").strip(),
                    "updated": datetime.date.today().isoformat(),
                }
                if existing:
                    idx = next((i for i, x in enumerate(items) if x["id"] == existing["id"]), None)
                    if idx is not None:
                        items[idx] = entry
                else:
                    items.insert(0, entry)
                save("cinema_petti")
                close(dlg)
                refresh()
                toast("Saved to Cinema Petti")

            dlg = dialog(
                "Edit Watch" if existing else "Add to Cinema Petti",
                [
                    t_in,
                    ft.Row([type_dd, lang_dd], spacing=6),
                    ft.Row([st_dd, plat_dd], spacing=6),
                    ft.Row([rate_in, prog_in], spacing=6),
                    poster_in,
                    picker_button("Pick Poster", picked_poster, ["png", "jpg", "jpeg", "webp"], ft.Icons.IMAGE_OUTLINED),
                    note_in,
                ],
                [ft.TextButton("Cancel", on_click=lambda _: close(dlg)), primary("Save", save_item)],
            )

        def cycle_status(item):
            cur = item.get("status", "Watchlist")
            nxt = statuses[(statuses.index(cur) + 1) % len(statuses)] if cur in statuses else "Watchlist"
            item["status"] = nxt
            save("cinema_petti")
            refresh()
            toast(f"{item['title']} → {nxt}")

        def pick_tonight(_):
            pool = [x for x in items if x.get("status", "Watchlist") != "Watched"]
            if not pool:
                toast("Add unwatched movies/series first!", error=True)
                return
            choice = secrets.choice(pool)
            dlg = dialog(
                "Tonight's Pick",
                [
                    ft.Row(
                        [
                            pill(choice.get("type", "Movie"), accent(), accent_soft()),
                            pill(choice.get("language", ""), TEXT, CARD_ALT),
                            pill(choice.get("platform", ""), GOOD, "#66052e16"),
                        ],
                        spacing=6,
                        wrap=True,
                    ),
                    ft.Text(choice.get("title", ""), size=20, weight=ft.FontWeight.BOLD),
                    ft.Text(choice.get("notes") or "Grab some popcorn and enjoy!", size=13, color=MUTED),
                ],
                [ft.TextButton("Close", on_click=lambda _: close(dlg)), primary("Pick another", lambda _: (close(dlg), pick_tonight(None)))],
            )

        counts = {s: sum(1 for x in items if x.get("status") == s) for s in statuses}
        summary = card(
            ft.Row(
                [
                    ft.Column([ft.Text("WATCHLIST", size=9.5, color=MUTED, weight=ft.FontWeight.BOLD), ft.Text(str(counts["Watchlist"]), size=20, weight=ft.FontWeight.BOLD, color=WARN)], expand=True, horizontal_alignment=ft.CrossAxisAlignment.CENTER),
                    ft.Column([ft.Text("WATCHING", size=9.5, color=MUTED, weight=ft.FontWeight.BOLD), ft.Text(str(counts["Watching"]), size=20, weight=ft.FontWeight.BOLD, color=accent())], expand=True, horizontal_alignment=ft.CrossAxisAlignment.CENTER),
                    ft.Column([ft.Text("WATCHED", size=9.5, color=MUTED, weight=ft.FontWeight.BOLD), ft.Text(str(counts["Watched"]), size=20, weight=ft.FontWeight.BOLD, color=GOOD)], expand=True, horizontal_alignment=ft.CrossAxisAlignment.CENTER),
                ]
            ),
            padding=12,
        )

        search_in = field("Search Cinema Petti", value=state["cinema_query"], prefix_icon=ft.Icons.SEARCH, expand=True)
        search_in.on_submit = lambda e: set_state("cinema_query", e.control.value or "")

        flt_labels = ["All", *statuses]
        flt_bar = segmented(flt_labels, flt_labels.index(flt) if flt in flt_labels else 0, lambda i: set_state("cinema_filter", flt_labels[i]))

        shown = [
            x
            for x in items
            if (flt == "All" or x.get("status") == flt)
            and (not q or q in f"{x.get('title', '')} {x.get('language', '')} {x.get('platform', '')} {x.get('notes', '')}".lower())
        ]

        cards_out = []
        for x in shown:
            st = x.get("status", "Watchlist")
            fg, bg = status_colors.get(st, (MUTED, CARD_ALT))
            meta_parts = [x.get("type", "Movie"), x.get("language", "")]
            if x.get("platform"):
                meta_parts.append(x["platform"])
            if x.get("progress"):
                meta_parts.append(x["progress"])
            poster = x.get("poster", "")
            has_poster = bool(poster and (poster.startswith("http") or os.path.isfile(poster)))
            lead = (
                ft.Container(
                    ft.Image(src=poster, width=42, height=58, fit=ft.BoxFit.COVER, border_radius=8),
                    width=42,
                    height=58,
                    border_radius=8,
                    clip_behavior=ft.ClipBehavior.ANTI_ALIAS,
                )
                if has_poster
                else badge(ft.Icons.MOVIE_OUTLINED if x.get("type") == "Movie" else ft.Icons.TV, fg)
            )
            rating_txt = f"★ {x['rating']}" if x.get("rating") else ""
            cards_out.append(
                card(
                    ft.Row(
                        [
                            lead,
                            ft.Column(
                                [
                                    ft.Row(
                                        [
                                            ft.Text(x.get("title", ""), size=14, weight=ft.FontWeight.W_600, expand=True, max_lines=1),
                                            *([ft.Text(rating_txt, size=11.5, weight=ft.FontWeight.BOLD, color=WARN)] if rating_txt else []),
                                        ],
                                        spacing=6,
                                    ),
                                    ft.Text(" • ".join(p for p in meta_parts if p), size=11, color=MUTED, max_lines=1),
                                    ft.Row(
                                        [
                                            ft.Container(
                                                pill(st, fg, bg),
                                                on_click=lambda _, item=x: cycle_status(item),
                                            ),
                                            *([ft.Text(x["notes"], size=10.5, color=MUTED, expand=True, max_lines=1)] if x.get("notes") else []),
                                        ],
                                        spacing=6,
                                        vertical_alignment=ft.CrossAxisAlignment.CENTER,
                                    ),
                                ],
                                spacing=4,
                                expand=True,
                            ),
                            delete_button("cinema_petti", x, "Item"),
                        ],
                        spacing=10,
                        vertical_alignment=ft.CrossAxisAlignment.CENTER,
                    ),
                    padding=10,
                    radius=14,
                    on_click=lambda _, item=x: open_item_editor(item),
                )
            )

        return [
            summary,
            ft.Row(
                [
                    primary("Add Watch", lambda _: open_item_editor(), ft.Icons.ADD, expand=True),
                    secondary("Pick Tonight", pick_tonight, ft.Icons.CASINO_OUTLINED, expand=True),
                ],
                spacing=8,
            ),
            ft.Row([search_in]),
            flt_bar,
            *(cards_out or [empty(ft.Icons.THEATERS_OUTLINED, "Cinema Petti is empty. Add your favorite movies, series or anime!")]),
        ]

    def build_calendar():
        yr, mo, sel = state["cal_year"], state["cal_month"], state["cal_selected"]
        today_iso = datetime.date.today().isoformat()

        def shift(delta):
            index = yr * 12 + mo - 1 + delta
            state["cal_year"], state["cal_month"] = index // 12, index % 12 + 1
            refresh()

        def go_today(_):
            now = datetime.date.today()
            state.update(cal_year=now.year, cal_month=now.month, cal_selected=now.isoformat())
            refresh()

        marked = {parse_date(r.get("date")) for r in state["reminders"] if not r.get("done")}
        rows = [ft.Row([ft.Text(d, size=11, color=MUTED, text_align=ft.TextAlign.CENTER, expand=True) for d in "MTWTFSS"], spacing=4)]
        for week in calendar.monthcalendar(yr, mo):
            cells = []
            for d in week:
                if not d:
                    cells.append(ft.Container(expand=True, height=42))
                    continue
                iso = f"{yr:04d}-{mo:02d}-{d:02d}"
                selected = iso == sel
                cells.append(
                    ft.Container(
                        ft.Column(
                            [
                                ft.Text(str(d), size=13, color="white" if selected else TEXT, weight=ft.FontWeight.BOLD if selected or iso == today_iso else None),
                                ft.Container(width=5, height=5, border_radius=3, bgcolor=("white" if selected else accent()) if iso in marked else ft.Colors.TRANSPARENT),
                            ],
                            spacing=1,
                            alignment=ft.MainAxisAlignment.CENTER,
                            horizontal_alignment=ft.CrossAxisAlignment.CENTER,
                        ),
                        bgcolor=accent() if selected else None,
                        border=ft.Border.all(1, accent()) if iso == today_iso else None,
                        border_radius=12,
                        height=42,
                        expand=True,
                        on_click=lambda _, x=iso: set_state("cal_selected", x),
                    )
                )
            rows.append(ft.Row(cells, spacing=4))

        header = ft.Row(
            [
                icon_button(ft.Icons.CHEVRON_LEFT, lambda _: shift(-1)),
                ft.Text(f"{calendar.month_name[mo]} {yr}", size=16, weight=ft.FontWeight.W_600, expand=True, text_align=ft.TextAlign.CENTER),
                ft.TextButton("Today", on_click=go_today),
                icon_button(ft.Icons.CHEVRON_RIGHT, lambda _: shift(1)),
            ]
        )

        rem_in = field("New reminder", expand=True)

        def add(_):
            text = (rem_in.value or "").strip()
            if not text:
                return
            state["reminders"].insert(0, {"id": new_id(), "date": sel, "text": text, "source": "manual", "done": False})
            save("reminders")
            refresh()

        rem_in.on_submit = add

        def toggle(r):
            r["done"] = not r.get("done")
            save("reminders")
            refresh()

        items = [
            list_row(
                r.get("text", ""),
                leading=icon_button(
                    ft.Icons.CHECK_CIRCLE if r.get("done") else ft.Icons.RADIO_BUTTON_UNCHECKED,
                    lambda _, x=r: toggle(x),
                    color=GOOD if r.get("done") else accent(),
                    tooltip="Mark done",
                ),
                actions=[delete_button("reminders", r, "Reminder")],
                struck=bool(r.get("done")),
            )
            for r in state["reminders"]
            if parse_date(r.get("date")) == sel
        ]

        return [
            card(ft.Column([header, *rows], spacing=4), padding=10),
            section(f"Reminders • {nice_date(sel)}"),
            ft.Row([rem_in, ft.Container(icon_button(ft.Icons.ADD, add, color="white"), bgcolor=accent(), border_radius=12)]),
            *(items or [empty(ft.Icons.EVENT_AVAILABLE, "Nothing on this day.")]),
        ]

    def note_order():
        return sorted(state["notes"], key=lambda n: (bool(n.get("pinned")), n.get("updated", "")), reverse=True)

    def build_notes():
        if state["editing_note_id"] is not None:
            return build_note_editor()
        listing = ft.Column(spacing=8)

        def fill():
            q = state["note_query"].lower()
            matches = [n for n in note_order() if q in f"{n.get('title', '')} {n.get('body', '')}".lower()]
            listing.controls = [
                list_row(
                    n.get("title") or "Untitled",
                    f"{nice_date(n.get('updated'))}  •  {' '.join((n.get('body') or '').split())[:80] or 'No content'}",
                    actions=[
                        icon_button(
                            ft.Icons.PUSH_PIN if n.get("pinned") else ft.Icons.PUSH_PIN_OUTLINED,
                            lambda _, x=n: pin(x),
                            color=accent() if n.get("pinned") else MUTED,
                            tooltip="Pin",
                            size=18,
                        )
                    ],
                    on_click=lambda _, nid=n["id"]: set_state("editing_note_id", nid),
                )
                for n in matches
            ] or [empty(ft.Icons.NOTE_ALT_OUTLINED, "No matching notes." if q else "No notes yet. Start your first one.")]

        def pin(n):
            n["pinned"] = not n.get("pinned")
            save("notes")
            refresh()

        def search(e):
            state["note_query"] = e.control.value or ""
            fill()
            page.update()

        fill()
        return [
            field("Search notes", value=state["note_query"], prefix_icon=ft.Icons.SEARCH, on_change=search),
            primary("New note", lambda _: set_state("editing_note_id", "__new__"), ft.Icons.ADD),
            listing,
        ]

    def build_note_editor():
        current = {"note": next((n for n in state["notes"] if n["id"] == state["editing_note_id"]), None)}
        note = current["note"] or {}
        title_in = field("Title", value=note.get("title", ""))
        body_in = field("Write your note…", value=note.get("body", ""), multiline=True, min_lines=14, max_lines=22, align_label_with_hint=True)
        status = ft.Text("Changes save automatically", size=11, color=MUTED)

        def autosave(_):
            title, body = (title_in.value or "").strip(), body_in.value or ""
            n = current["note"]
            if n is None:
                if not (title or body.strip()):
                    return
                n = current["note"] = {"id": new_id()}
                state["notes"].insert(0, n)
                state["editing_note_id"] = n["id"]
            n.update(title=title or "Untitled", body=body, updated=datetime.date.today().isoformat())
            save("notes")
            status.value = "Saved"
            status.update()

        title_in.on_change = autosave
        body_in.on_change = autosave

        def back(_):
            set_state("editing_note_id", None)

        def remove(_):
            n = current["note"]
            state["editing_note_id"] = None
            if n:
                delete_record("notes", n, "Note")
            else:
                refresh()

        return [
            ft.Row(
                [
                    icon_button(ft.Icons.ARROW_BACK, back, color=TEXT, tooltip="Back"),
                    ft.Column([ft.Text("Note", size=16, weight=ft.FontWeight.W_600), status], spacing=0, expand=True),
                    icon_button(ft.Icons.CONTENT_COPY, lambda _: page.run_task(copy_text, body_in.value or "", "Note"), tooltip="Copy"),
                    icon_button(ft.Icons.DELETE_OUTLINE, remove, color=BAD, tooltip="Delete"),
                ]
            ),
            title_in,
            body_in,
            primary("Done", back),
        ]

    # ========================================================
    #  4. MONEY
    # ========================================================
    CATEGORIES = {
        "Expense": ["Food", "Travel", "Parts", "Bills", "Study", "Fun"],
        "Income": ["Allowance", "Salary", "Freelance", "Refund"],
    }

    def build_money():
        month = state["money_month"]
        year, mon = map(int, month.split("-"))
        rows = sorted(in_month(month), key=lambda t: str(t.get("date", "")), reverse=True)
        inc, exp = totals(rows)
        kind = state["tx_type"]

        def shift(delta):
            index = year * 12 + mon - 1 + delta
            set_state("money_month", f"{index // 12:04d}-{index % 12 + 1:02d}")

        amount_in = number_field("Amount ₹", expand=True)
        cat_in = field("Category", expand=True)
        date_in = field("Date", value=datetime.date.today().isoformat(), width=140)

        def choose(name):
            cat_in.value = name
            page.update()

        def add(_):
            try:
                amount = parse_number(amount_in.value)
                if amount <= 0:
                    raise ValueError
            except ValueError:
                toast("Enter an amount above zero", error=True)
                return
            date = parse_date(date_in.value)
            if not date:
                toast("Date should look like 2026-12-31", error=True)
                return
            state["transactions"].insert(
                0, {"id": new_id(), "date": date, "type": kind, "category": (cat_in.value or "").strip() or "General", "amount": round(amount, 2)}
            )
            state["money_month"] = date[:7]
            save("transactions")
            refresh()

        amount_in.on_submit = add

        def stat(label, value, color):
            return ft.Column(
                [ft.Text(label, size=11, color=MUTED), ft.Text(money(value), size=18, weight=ft.FontWeight.BOLD, color=color)],
                spacing=0,
                expand=True,
                horizontal_alignment=ft.CrossAxisAlignment.CENTER,
            )

        summary = card(
            ft.Column(
                [
                    ft.Row(
                        [
                            icon_button(ft.Icons.CHEVRON_LEFT, lambda _: shift(-1)),
                            ft.Text(f"{calendar.month_name[mon]} {year}", size=15, weight=ft.FontWeight.W_600, expand=True, text_align=ft.TextAlign.CENTER),
                            icon_button(ft.Icons.CHEVRON_RIGHT, lambda _: shift(1)),
                        ]
                    ),
                    ft.Row([stat("Income", inc, GOOD), stat("Spent", exp, BAD), stat("Net", inc - exp, TEXT)]),
                    *budget_bar(exp),
                ],
                spacing=8,
            )
        )

        entry = form_card(
            segmented(["Expense", "Income"], 0 if kind == "Expense" else 1, lambda i: set_state("tx_type", ["Expense", "Income"][i])),
            ft.Row([amount_in, date_in]),
            ft.Row(
                [ft.Container(ft.Text(c, size=12), bgcolor=CARD_ALT, border_radius=18, padding=ft.Padding.symmetric(horizontal=12, vertical=7), on_click=lambda _, x=c: choose(x)) for c in CATEGORIES[kind]],
                wrap=True,
                spacing=6,
                run_spacing=6,
            ),
            ft.Row([cat_in]),
            primary(f"Add {kind.lower()}", add, ft.Icons.ADD),
        )

        out = [screen_title("Money", "Track what comes in and goes out"), summary, entry]

        by_cat = {}
        for t in rows:
            if t.get("type") == "Expense":
                by_cat[t.get("category", "General")] = by_cat.get(t.get("category", "General"), 0) + t.get("amount", 0)
        if by_cat:
            bars = [
                ft.Column(
                    [
                        ft.Row([ft.Text(c, size=12, expand=True), ft.Text(f"{money(a)}  •  {a / exp * 100:.0f}%", size=12, color=MUTED)]),
                        ft.ProgressBar(value=a / exp, color=accent(), bgcolor=CARD_ALT, bar_height=6, border_radius=4),
                    ],
                    spacing=4,
                )
                for c, a in sorted(by_cat.items(), key=lambda x: x[1], reverse=True)[:6]
                if exp
            ]
            out += [section("Where it went"), card(ft.Column(bars, spacing=10))]

        out.append(section("Entries"))
        for t in rows:
            income = t.get("type") == "Income"
            out.append(
                list_row(
                    t.get("category", "General"),
                    nice_date(t.get("date")),
                    badge(ft.Icons.SOUTH_WEST if income else ft.Icons.NORTH_EAST, GOOD if income else BAD),
                    actions=[
                        ft.Text(f"{'+' if income else '-'}{money(t.get('amount', 0), 2)}", weight=ft.FontWeight.BOLD, color=GOOD if income else BAD),
                        delete_button("transactions", t, "Entry"),
                    ],
                )
            )
        if not rows:
            out.append(empty(ft.Icons.RECEIPT_LONG_OUTLINED, "No entries this month."))
        return out

    # ========================================================
    #  5. VAULT
    # ========================================================
    def build_vault():
        if not vault_open():
            lock_w = min(280, max(220, (getattr(page, "width", None) or 360) - 64))
            pin_in = field("Vault PIN", password=True, can_reveal_password=True, autofocus=True, keyboard_type=ft.KeyboardType.NUMBER, width=lock_w)

            def unlock(_):
                if try_pin(pin_in.value):
                    state["vault_unlocked"] = True
                    refresh()

            pin_in.on_submit = unlock
            return [
                ft.Container(
                    ft.Column(
                        [
                            ft.Icon(ft.Icons.LOCK_OUTLINE, size=54, color=accent()),
                            ft.Text("Vault locked", size=22, weight=ft.FontWeight.BOLD),
                            ft.Text("It locks again when you leave this tab.", size=12, color=MUTED),
                            pin_in,
                            primary("Unlock", unlock, width=lock_w),
                            ft.Container(height=16),
                            ft.Text("KNEST  •  Crafted by Kirthik", size=11, color="#556580"),
                        ],
                        horizontal_alignment=ft.CrossAxisAlignment.CENTER,
                        spacing=14,
                    ),
                    alignment=ft.Alignment(0, 0),
                    padding=ft.Padding.only(top=90),
                )
            ]

        def lock(_):
            state.update(vault_unlocked=False, reveal_docs=False, reveal_pwds=False)
            refresh()

        sub = state["vault_sub"]
        actions = [icon_button(ft.Icons.LOCK_OUTLINE, lock, tooltip="Lock now")] if state["vault_pin"] else []
        out = [
            screen_title("Vault", "IDs, logins, tickets and files", *actions),
            segmented(["IDs", "Logins", "Tickets", "PDFs", "Photos"], sub, lambda i: set_state("vault_sub", i)),
        ]
        if not state["vault_pin"]:
            out.append(
                card(
                    ft.Row(
                        [
                            ft.Icon(ft.Icons.WARNING_AMBER, color=WARN),
                            ft.Text("No PIN set. Anyone with your phone can open this.", size=12, expand=True),
                            ft.TextButton("Set PIN", on_click=open_settings),
                        ]
                    ),
                    padding=10,
                )
            )
        return out + [vault_ids, vault_logins, vault_tickets, vault_pdfs, vault_photos][sub]()

    def reveal_toggle(key):
        def toggle(_):
            set_state(key, not state[key])

        return ft.TextButton("Hide" if state[key] else "Show", on_click=toggle)

    def vault_ids():
        types = ["Aadhaar Card", "PAN Card", "Voter ID", "Class 10 Marksheet", "Class 12 Marksheet", "ATM / Debit Card", "Credit Card", "Passport", "Custom ID..."]
        kind = dropdown("Document type", types[0], types)
        custom = field("Custom ID name", visible=False)
        number = field("Number / Roll no")
        picked = {"path": ""}
        file_lbl = ft.Text("No scan attached", size=12, color=MUTED, max_lines=1)

        def type_changed(_):
            custom.visible = kind.value == "Custom ID..."
            page.update()

        kind.on_select = type_changed

        def attached(path):
            picked["path"] = path
            file_lbl.value = os.path.basename(path)

        def add(_):
            value = (number.value or "").strip()
            name = (custom.value or "").strip() if kind.value == "Custom ID..." else kind.value
            if not (name and value):
                toast("Enter the document name and number", error=True)
                return
            state["docs"].insert(0, {"id": new_id(), "type": name, "number": value, "file": picked["path"]})
            save("docs")
            refresh()

        out = [
            form_card(kind, custom, number, picker_button("Attach scan / PDF", attached, ["pdf", "png", "jpg", "jpeg", "webp"]), file_lbl, primary("Save ID", add)),
            section("Saved", reveal_toggle("reveal_docs")),
        ]
        for d in state["docs"]:
            raw = str(d.get("number", ""))
            # never show more than the last 4, and nothing for very short values
            masked = "•" * max(4, len(raw) - 4) + (raw[-4:] if len(raw) > 4 else "")
            acts = ([open_button(d["file"])] if d.get("file") else []) + [copy_button(raw, "Number"), delete_button("docs", d, "ID")]
            out.append(list_row(d.get("type", ""), raw if state["reveal_docs"] else masked, actions=acts, subtitle_color=accent()))
        if not state["docs"]:
            out.append(empty(ft.Icons.BADGE_OUTLINED, "No documents saved."))
        return out

    def vault_logins():
        site, user = field("Site / App"), field("Username / Email")
        password = field("Password", password=True, can_reveal_password=True, expand=True)

        def generate(_):
            alphabet = string.ascii_letters + string.digits + "!@#$%&*?-_"
            while True:
                value = "".join(secrets.choice(alphabet) for _ in range(16))
                if any(c.islower() for c in value) and any(c.isupper() for c in value) and any(c.isdigit() for c in value):
                    break
            password.value = value
            page.update()

        def add(_):
            if not ((site.value or "").strip() and password.value):
                toast("Enter a site and password", error=True)
                return
            state["passwords"].insert(
                0, {"id": new_id(), "site": site.value.strip(), "user": (user.value or "").strip(), "password": password.value}
            )
            save("passwords")
            refresh()

        out = [
            form_card(site, user, ft.Row([password, icon_button(ft.Icons.AUTO_AWESOME, generate, color=accent(), tooltip="Generate strong password")]), primary("Save login", add)),
            section("Saved", reveal_toggle("reveal_pwds")),
        ]
        for p in sorted(state["passwords"], key=lambda x: x.get("site", "").lower()):
            secret = p.get("password", "")
            shown = secret if state["reveal_pwds"] else "••••••••••"
            acts = [copy_button(secret, "Password"), delete_button("passwords", p, "Login")]
            if p.get("user"):
                acts.insert(0, icon_button(ft.Icons.PERSON_OUTLINE, lambda _, u=p["user"]: page.run_task(copy_text, u, "Username"), tooltip="Copy username", size=18))
            out.append(list_row(p.get("site", ""), f"{p.get('user', '')}\n{shown}" if p.get("user") else shown, actions=acts))
        if not state["passwords"]:
            out.append(empty(ft.Icons.KEY_OUTLINED, "No logins saved."))
        return out

    def vault_tickets():
        kind = dropdown("Type", "Train", ["Train", "Flight", "Bus", "Event", "Movie"])
        title, ref = field("Title / Route"), field("PNR / Ref", expand=True)
        date = field("Date (YYYY-MM-DD)", value=datetime.date.today().isoformat(), expand=True)

        def add(_):
            name = (title.value or "").strip()
            when = parse_date(date.value)
            if not name:
                toast("Enter a ticket title or route", error=True)
                return
            if not when:
                toast("Date should look like 2026-12-31", error=True)
                return
            tid, code = new_id(), (ref.value or "").strip() or "—"
            state["tickets"].insert(0, {"id": tid, "type": kind.value, "title": name, "ref": code, "date": when})
            state["reminders"].insert(
                0, {"id": new_id(), "date": when, "text": f"[{kind.value}] {name} (Ref: {code})", "source": "ticket", "ticket_id": tid, "done": False}
            )
            d = datetime.date.fromisoformat(when)
            state.update(cal_year=d.year, cal_month=d.month, cal_selected=when)
            save("tickets", "reminders")
            refresh()
            toast(f"Saved and added to calendar ({nice_date(when)})")

        def linked(t):
            return [
                ("reminders", r)
                for r in state["reminders"]
                if r.get("ticket_id") == t["id"]
                or (
                    r.get("source") == "ticket"
                    and not r.get("ticket_id")
                    and r.get("date") == t.get("date")
                    and t.get("title", "") in r.get("text", "")
                )
            ]

        icons = {"Train": ft.Icons.TRAIN, "Flight": ft.Icons.FLIGHT, "Bus": ft.Icons.DIRECTIONS_BUS, "Event": ft.Icons.EVENT, "Movie": ft.Icons.MOVIE_OUTLINED}
        out = [form_card(kind, title, ft.Row([ref, date]), primary("Save and add to calendar", add, ft.Icons.CONFIRMATION_NUMBER_OUTLINED)), section("Saved")]
        for t in sorted(state["tickets"], key=lambda x: x.get("date", ""), reverse=True):
            out.append(
                list_row(
                    t.get("title", ""),
                    f"{nice_date(t.get('date'))}  •  Ref: {t.get('ref', '—')}",
                    badge(icons.get(t.get("type"), ft.Icons.CONFIRMATION_NUMBER_OUTLINED)),
                    actions=[
                        copy_button(t.get("ref", ""), "Reference"),
                        icon_button(ft.Icons.DELETE_OUTLINE, lambda _, x=t: delete_record("tickets", x, "Ticket", linked(x)), tooltip="Delete"),
                    ],
                )
            )
        if not state["tickets"]:
            out.append(empty(ft.Icons.CONFIRMATION_NUMBER_OUTLINED, "No tickets saved."))
        return out

    def vault_pdfs():
        cwd = state["pdf_cwd"]

        def inside(folder, parent):
            return folder == parent or folder.startswith(parent + "/")

        def go(path):
            set_state("pdf_cwd", path)

        parts = cwd.split("/")
        crumbs = []
        for i, part in enumerate(parts):
            crumbs.append(ft.TextButton(part, on_click=lambda _, t="/".join(parts[: i + 1]): go(t)))
            if i < len(parts) - 1:
                crumbs.append(ft.Text("/", color=MUTED))

        folder_in = field("New folder name", expand=True)

        def create(_):
            name = (folder_in.value or "").strip().replace("/", "-")
            if not name:
                return
            path = f"{cwd}/{name}"
            if path not in state["pdf_folders"]:
                state["pdf_folders"].append(path)
                save("pdf_folders")
            refresh()

        def remove_folder(path):
            def go_ahead():
                gone = [p["path"] for p in state["pdf_links"] if inside(p.get("folder", "Root"), path) and p.get("path", "").startswith(store.files_dir)]
                if gone:
                    store.put(trash=store.get("trash", []) + gone)
                state["pdf_folders"] = [f for f in state["pdf_folders"] if not inside(f, path)]
                state["pdf_links"] = [p for p in state["pdf_links"] if not inside(p.get("folder", "Root"), path)]
                save("pdf_folders", "pdf_links")
                refresh()

            count = sum(inside(p.get("folder", "Root"), path) for p in state["pdf_links"])
            confirm("Delete folder?", f"'{path.rsplit('/', 1)[-1]}' and the {count} PDF entries inside it will be removed.", "Delete", go_ahead)

        title, path_in = field("PDF title"), field("PDF path or URL", expand=True)

        def picked(path):
            path_in.value = path
            if not (title.value or "").strip():
                name = os.path.splitext(os.path.basename(path))[0]
                title.value = re.sub(r"^[0-9a-f]{10}_", "", name)

        def add(_):
            if not ((title.value or "").strip() and (path_in.value or "").strip()):
                toast("Enter a title and a path or URL", error=True)
                return
            state["pdf_links"].append({"id": new_id(), "folder": cwd, "title": title.value.strip(), "path": path_in.value.strip()})
            save("pdf_links")
            refresh()

        out = [
            ft.Row(
                [
                    icon_button(ft.Icons.ARROW_BACK, lambda _: go(cwd.rsplit("/", 1)[0]), disabled=cwd == "Root"),
                    ft.Row(crumbs, spacing=0, scroll=ft.ScrollMode.AUTO, expand=True),
                ]
            ),
            form_card(
                title,
                ft.Row([path_in, icon_button(ft.Icons.FOLDER_OPEN, lambda _: page.run_task(pick_file, picked, ["pdf"]), color=accent(), tooltip="Browse")]),
                primary(f"Add to {parts[-1]}", add),
                ft.Row([folder_in, secondary("New folder", create)]),
            ),
        ]

        prefix = cwd + "/"
        children = sorted({prefix + f[len(prefix):].split("/")[0] for f in state["pdf_folders"] if f.startswith(prefix)}, key=str.lower)
        for child in children:
            count = sum(inside(p.get("folder", "Root"), child) for p in state["pdf_links"])
            out.append(
                list_row(
                    child.rsplit("/", 1)[-1],
                    f"{count} PDF(s)",
                    badge(ft.Icons.FOLDER, "#60a5fa"),
                    actions=[icon_button(ft.Icons.DELETE_OUTLINE, lambda _, x=child: remove_folder(x), tooltip="Delete folder")],
                    on_click=lambda _, x=child: go(x),
                )
            )
        files = sorted((p for p in state["pdf_links"] if p.get("folder", "Root") == cwd), key=lambda p: p.get("title", "").lower())
        for p in files:
            out.append(
                list_row(
                    p.get("title", ""),
                    os.path.basename(p.get("path", "")) or p.get("path", ""),
                    badge(ft.Icons.PICTURE_AS_PDF, WARN),
                    actions=[
                        *(
                            [icon_button(ft.Icons.COMPRESS, lambda _, path=p.get("path"): goto(1, tools_sub=2, pdf_lab_sub=0, pdf_cmp_src=path, pdf_cmp_result=None), color=GOOD, tooltip="Compress")]
                            if p.get("path") and os.path.isfile(p.get("path"))
                            else []
                        ),
                        open_button(p.get("path")),
                        delete_button("pdf_links", p, "PDF"),
                    ],
                )
            )
        if not (children or files):
            out.append(empty(ft.Icons.FOLDER_OPEN, "This folder is empty."))
        return out

    def vault_photos():
        title, path_in = field("Photo title"), field("Image path or URL", expand=True)

        def picked(path):
            path_in.value = path
            if not (title.value or "").strip():
                name = os.path.splitext(os.path.basename(path))[0]
                title.value = re.sub(r"^[0-9a-f]{10}_", "", name)

        def add(_):
            if not (path_in.value or "").strip():
                toast("Choose an image or paste a URL", error=True)
                return
            state["photos"].insert(0, {"id": new_id(), "title": (title.value or "").strip() or "Photo", "path": path_in.value.strip()})
            save("photos")
            refresh()

        def preview(ph):
            src = ph.get("path", "")
            if not (src.startswith("http") or os.path.exists(src)):
                return ft.Icon(ft.Icons.BROKEN_IMAGE_OUTLINED, color=MUTED, size=36)
            return ft.Image(src=src, fit=ft.BoxFit.COVER, width=1000, height=130, error_content=ft.Icon(ft.Icons.BROKEN_IMAGE_OUTLINED, color=MUTED))

        def tile_for(ph):
            return card(
                ft.Column(
                    [
                        ft.Container(preview(ph), height=130, border_radius=12, clip_behavior=ft.ClipBehavior.HARD_EDGE, alignment=ft.Alignment(0, 0), bgcolor=FIELD),
                        ft.Text(ph.get("title", ""), size=13, weight=ft.FontWeight.W_600, max_lines=1),
                        ft.Row([open_button(ph.get("path")), delete_button("photos", ph, "Photo")], alignment=ft.MainAxisAlignment.END, spacing=0),
                    ],
                    spacing=4,
                ),
                padding=8,
                expand=True,
            )

        out = [
            form_card(
                title,
                ft.Row([path_in, icon_button(ft.Icons.FOLDER_OPEN, lambda _: page.run_task(pick_file, picked, ["png", "jpg", "jpeg", "webp"]), color=accent(), tooltip="Browse")]),
                primary("Add photo", add),
            )
        ]
        photos = state["photos"]
        for i in range(0, len(photos), 2):
            pair = [tile_for(p) for p in photos[i : i + 2]]
            out.append(ft.Row(pair + ([ft.Container(expand=True)] if len(pair) == 1 else []), spacing=10, vertical_alignment=ft.CrossAxisAlignment.START))
        if not photos:
            out.append(empty(ft.Icons.PHOTO_LIBRARY_OUTLINED, "No photos yet."))
        return out

    # ========================================================
    #  SHELL: content + floating navigation
    # ========================================================
    NAV = [
        (ft.Icons.GRID_VIEW_OUTLINED, ft.Icons.GRID_VIEW_ROUNDED, "Home"),
        (ft.Icons.TUNE_OUTLINED, ft.Icons.TUNE, "Tools"),
        (ft.Icons.CALENDAR_MONTH_OUTLINED, ft.Icons.CALENDAR_MONTH, "Plan"),
        (ft.Icons.ACCOUNT_BALANCE_WALLET_OUTLINED, ft.Icons.ACCOUNT_BALANCE_WALLET, "Money"),
        (ft.Icons.SHIELD_OUTLINED, ft.Icons.SHIELD, "Vault"),
    ]
    builders = [build_home, build_tools, build_plan, build_money, build_vault]
    content = ft.Container(expand=True, padding=ft.Padding.only(left=16, right=16, top=8))
    nav_row = ft.Row(alignment=ft.MainAxisAlignment.SPACE_AROUND, spacing=2)
    view = {"key": None, "column": None}

    def build_nav():
        nav_row.controls = []
        for i, (off, on, label) in enumerate(NAV):
            active = i == state["tab"]
            items = [ft.Icon(on if active else off, size=21, color="white" if active else MUTED)]
            if active:
                items.append(ft.Text(label, size=12, weight=ft.FontWeight.W_600, color="white"))
            nav_row.controls.append(
                ft.Container(
                    ft.Row(items, spacing=6, tight=True),
                    bgcolor=accent() if active else ft.Colors.TRANSPARENT,
                    border_radius=24,
                    padding=ft.Padding.symmetric(horizontal=13 if active else 9, vertical=10),
                    animate=ft.Animation(180, ft.AnimationCurve.EASE_OUT),
                    on_click=lambda _, x=i: switch_tab(x),
                )
            )

    def refresh():
        """Rebuild the current screen. Scroll position is kept if the screen is the same."""
        tab = state["tab"]
        sub = {1: (state["tools_sub"], state["pdf_lab_sub"], state["calc_mode"]), 2: (state["notes_sub"], state["editing_note_id"] is None), 4: (state["vault_sub"], state["pdf_cwd"], vault_open())}.get(tab)
        live.clear()
        controls = builders[tab]() + [ft.Container(height=90)]
        if view["key"] != (tab, sub):
            view["key"] = (tab, sub)
            view["column"] = ft.Column(spacing=12, scroll=ft.ScrollMode.AUTO, expand=True, horizontal_alignment=ft.CrossAxisAlignment.STRETCH)
            content.content = view["column"]
        view["column"].controls = controls
        build_nav()
        page.update()

    def switch_tab(index):
        if state["tab"] == 4 and index != 4:
            state.update(vault_unlocked=False, reveal_docs=False, reveal_pwds=False)
        state["tab"] = index
        refresh()

    nav = ft.Container(
        nav_row,
        bgcolor="#f2111827",
        border_radius=34,
        border=ft.Border.all(1, "#2a3852"),
        padding=ft.Padding.symmetric(horizontal=8, vertical=7),
        shadow=ft.BoxShadow(blur_radius=22, color="#aa000000", offset=ft.Offset(0, 8)),
    )
    # -------------------- OPENING SPLASH ANIMATION --------------------
    splash_logo = ft.Container(
        ft.Image(
            src="icon.png",
            width=96,
            height=96,
            fit=ft.BoxFit.COVER,
            error_content=ft.Icon(ft.Icons.AUTO_AWESOME, size=48, color=accent()),
        ),
        width=96,
        height=96,
        border_radius=26,
        clip_behavior=ft.ClipBehavior.ANTI_ALIAS,
        border=ft.Border.all(1.5, "#2b426b"),
        shadow=ft.BoxShadow(blur_radius=34, spread_radius=2, color="#663b82f6"),
        scale=0.82,
        opacity=0.0,
        animate_scale=ft.Animation(520, ft.AnimationCurve.EASE_OUT_BACK),
        animate_opacity=ft.Animation(420, ft.AnimationCurve.EASE_OUT),
    )
    splash_text = ft.Column(
        [
            ft.Text("KNEST", size=30, weight=ft.FontWeight.W_800, color="white"),
            ft.Text("Crafted by Kirthik", size=12.5, color=MUTED, weight=ft.FontWeight.W_500),
        ],
        horizontal_alignment=ft.CrossAxisAlignment.CENTER,
        spacing=4,
        opacity=0.0,
        animate_opacity=ft.Animation(460, ft.AnimationCurve.EASE_OUT),
    )
    splash_overlay = ft.Container(
        ft.Column(
            [splash_logo, ft.Container(height=14), splash_text],
            alignment=ft.MainAxisAlignment.CENTER,
            horizontal_alignment=ft.CrossAxisAlignment.CENTER,
        ),
        bgcolor="#070B14",
        alignment=ft.Alignment(0, 0),
        expand=True,
        opacity=1.0,
        animate_opacity=ft.Animation(380, ft.AnimationCurve.EASE_IN_OUT),
    )

    async def play_splash():
        try:
            await asyncio.sleep(0.08)
            splash_logo.scale = 1.0
            splash_logo.opacity = 1.0
            splash_text.opacity = 1.0
            page.update()
            await asyncio.sleep(1.05)
            splash_overlay.opacity = 0.0
            page.update()
            await asyncio.sleep(0.42)
            splash_overlay.visible = False
            page.update()
        except Exception:
            pass

    page.add(
        ft.SafeArea(
            ft.Stack([content, ft.Container(nav, left=14, right=14, bottom=12), splash_overlay], expand=True),
            avoid_intrusions_left=True,
            avoid_intrusions_top=True,
            avoid_intrusions_right=True,
            avoid_intrusions_bottom=True,
            maintain_bottom_view_padding=True,
            minimum_padding=ft.Padding.only(top=6, bottom=4),
            expand=True,
        )
    )

    # delete copied files belonging to records removed in an earlier session
    in_use = {r.get("file") or r.get("path") for k in ("docs", "pdf_links", "photos") for r in state[k]}
    for path in store.get("trash", []):
        if path not in in_use and os.path.exists(path):
            try:
                os.remove(path)
            except OSError:
                pass
    if store.data.get("trash"):
        store.put(trash=[])

    refresh()
    page.run_task(play_splash)
    page.run_task(clock_task)
    page.run_task(sync_event_watcher)
    if store.warning:
        toast(store.warning, error=True)


ft.run(main)
