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
import string
import subprocess
import sys
import time
import uuid

import flet as ft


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


def calculate(expr: str, degrees: bool = True) -> str:
    src = expr.replace("×", "*").replace("÷", "/").replace("^", "**")
    # implicit multiplication: 2π, 3(4+1), (2)(3), 2sin(30)
    src = re.sub(r"(?<=[0-9.π)e])(?=[π(sctle])|(?<=[π)e])(?=[0-9])", "*", src)
    src = src.replace("π", "pi")
    src += ")" * max(0, src.count("(") - src.count(")"))

    def to_rad(x):
        return math.radians(x) if degrees else x

    def tangent(x):
        if abs(math.cos(to_rad(x))) < 1e-12:
            raise ValueError("undefined")
        return math.tan(to_rad(x))

    funcs = {
        "sin": lambda x: math.sin(to_rad(x)),
        "cos": lambda x: math.cos(to_rad(x)),
        "tan": tangent,
        "sqrt": math.sqrt,
        "log": math.log10,
        "ln": math.log,
    }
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
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in funcs and len(node.args) == 1:
            return funcs[node.func.id](walk(node.args[0]))
        raise ValueError("unsupported")

    result = walk(ast.parse(src, mode="eval").body)
    if isinstance(result, complex) or not math.isfinite(result):
        raise ValueError("not a real number")
    if abs(result) < 1e-12:
        result = 0.0
    # upper-case E so scientific notation is not confused with the constant e
    return f"{result:.12g}".replace("e", "E")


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
#  STORAGE
# ============================================================
DATA_NAME = "hub_mobile_data.json"
LIST_KEYS = ("notes", "reminders", "transactions", "docs", "passwords", "tickets", "pdf_links", "photos")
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
        "money_month": today.strftime("%Y-%m"),
        "tx_type": "Expense",
        "calc_expr": "",
        "calc_done": False,
        "calc_degrees": True,
        "calc_history": store.get("calc_history", []),
        "sw_running": False,
        "sw_start": 0.0,
        "sw_elapsed": 0.0,
        "sw_laps": [],
        "cd_end": 0.0,
        "cd_left": 0.0,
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
        dlg = ft.AlertDialog(
            title=ft.Text(title, size=18, weight=ft.FontWeight.BOLD),
            content=ft.Column(
                controls, tight=True, spacing=12, width=330, scroll=ft.ScrollMode.AUTO,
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
            yield "Note", n.get("title", ""), n.get("body", ""), dict(tab=2, notes_sub=1, editing_note_id=n["id"])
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
                section("Backup"),
                ft.Row(
                    [
                        secondary("Export", lambda _: backup(ask_export), ft.Icons.DOWNLOAD, expand=True),
                        secondary("Import", lambda _: backup(lambda: page.run_task(import_backup)), ft.Icons.UPLOAD, expand=True),
                    ]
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
                    tile("Notes", "Ideas and lists", str(len(state["notes"])), lambda _: goto(2, notes_sub=1, editing_note_id=None)),
                    tile("Calendar", "Reminders", str(len(open_rems)), lambda _: goto(2, notes_sub=0)),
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
            screen_title("Tools", "Calculate, solve, time, convert"),
            segmented(["Calc", "Circuit", "Timer", "Units"], sub, lambda i: set_state("tools_sub", i)),
        ]
        out += [build_calc, build_circuit, build_timer, build_units][sub]()
        return out

    def build_calc():
        expr_lbl = ft.Text(state["calc_expr"] or "0", size=34, weight=ft.FontWeight.BOLD, text_align=ft.TextAlign.RIGHT, max_lines=2)
        preview = ft.Text(" ", size=14, color=MUTED, text_align=ft.TextAlign.RIGHT)

        def update_preview():
            preview.value = " "
            if state["calc_expr"] and not state["calc_done"]:
                try:
                    preview.value = f"= {calculate(state['calc_expr'], state['calc_degrees'])}"
                except Exception:
                    pass

        def press(tok):
            expr = state["calc_expr"]
            if tok == "C":
                expr = ""
            elif tok == "⌫":
                expr = "" if state["calc_done"] else re.sub(r"(sqrt\(|sin\(|cos\(|tan\(|log\(|ln\(|.)$", "", expr)
            elif tok == "=":
                if not expr:
                    return
                try:
                    result = calculate(expr, state["calc_degrees"])
                except ZeroDivisionError:
                    toast("Cannot divide by zero", error=True)
                    return
                except Exception:
                    toast("Check the expression", error=True)
                    return
                state["calc_history"] = [f"{expr} = {result}"] + state["calc_history"][:19]
                state["calc_expr"], state["calc_done"] = result, True
                save("calc_history")
                refresh()
                return
            else:
                if tok in ("sin", "cos", "tan", "log", "ln", "sqrt"):
                    tok += "("
                # after "=", a digit starts fresh but an operator continues from the answer
                if state["calc_done"] and tok not in ("÷", "×", "-", "+", "^"):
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
            elif lbl in ("÷", "×", "-", "+", "^"):
                bg, fg = accent_soft(), accent()
            elif not (lbl.isdigit() or lbl == "."):
                bg, fg = "#111827", "#b7c3d8"
            return ft.Container(
                ft.Icon(ft.Icons.BACKSPACE_OUTLINED, size=20, color=fg)
                if lbl == "⌫"
                else ft.Text(lbl, size=18 if len(lbl) == 1 else 14, weight=ft.FontWeight.W_600, color=fg),
                bgcolor=bg,
                border_radius=14,
                height=50,
                alignment=ft.Alignment(0, 0),
                expand=2 if lbl == "=" else 1,
                ink=True,
                on_click=lambda _, t=lbl: press(t),
            )

        rows = [
            ["sin", "cos", "tan", "log", "ln"],
            ["sqrt", "(", ")", "^", "÷"],
            ["7", "8", "9", "C", "⌫"],
            ["4", "5", "6", "×", "-"],
            ["1", "2", "3", "+", "π"],
            ["0", ".", "e", "="],
        ]
        update_preview()

        def toggle_mode(_):
            state["calc_degrees"] = not state["calc_degrees"]
            refresh()

        display = ft.Container(
            ft.Column(
                [
                    ft.Row(
                        [ft.TextButton("DEG" if state["calc_degrees"] else "RAD", on_click=toggle_mode), ft.Container(expand=True), copy_button(state["calc_expr"], "Value")]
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

        out = [card(ft.Column([display, *[ft.Row([key(k) for k in r], spacing=6) for r in rows]], spacing=6), padding=10)]
        if state["calc_history"]:

            def clear(_):
                state["calc_history"] = []
                save("calc_history")
                refresh()

            out.append(section("History", ft.TextButton("Clear", on_click=clear)))
            out += [
                card(ft.Text(line, size=13), padding=10, radius=12, on_click=lambda _, x=line: reuse(x))
                for line in state["calc_history"][:6]
            ]
        return out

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
                if state["tab"] == 1 and state["tools_sub"] == 2:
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

        head = [screen_title("Plan", "Calendar and notes"), segmented(["Calendar", "Notes"], sub, pick)]
        return head + (build_calendar() if sub == 0 else build_notes())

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
            pin_in = field("Vault PIN", password=True, can_reveal_password=True, autofocus=True, keyboard_type=ft.KeyboardType.NUMBER, width=280)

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
                            primary("Unlock", unlock, width=280),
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
                    actions=[open_button(p.get("path")), delete_button("pdf_links", p, "PDF")],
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
                    padding=ft.Padding.symmetric(horizontal=15 if active else 11, vertical=10),
                    animate=ft.Animation(180, ft.AnimationCurve.EASE_OUT),
                    on_click=lambda _, x=i: switch_tab(x),
                )
            )

    def refresh():
        """Rebuild the current screen. Scroll position is kept if the screen is the same."""
        tab = state["tab"]
        sub = {1: state["tools_sub"], 2: (state["notes_sub"], state["editing_note_id"] is None), 4: (state["vault_sub"], state["pdf_cwd"], vault_open())}.get(tab)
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
    page.add(
        ft.SafeArea(
            ft.Stack([content, ft.Container(nav, left=16, right=16, bottom=14)], expand=True),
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
    page.run_task(clock_task)
    if store.warning:
        toast(store.warning, error=True)


ft.run(main)
