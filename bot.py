"""
Telegram-бот «Пинатель»: задачи, напоминания и давление, пока не сделаешь.

Запуск:
    pip install "python-telegram-bot[job-queue]>=21" aiohttp
    export BOT_TOKEN=123456:ABC...
    python bot.py
"""
import asyncio
import hashlib
import hmac
import json
import logging
import os
import random
import re
import sqlite3
import time
import urllib.parse
from datetime import date, datetime, time as dtime, timedelta
from zoneinfo import ZoneInfo

from aiohttp import web
from telegram import (
    InlineKeyboardButton as B, InlineKeyboardMarkup as M, MenuButtonWebApp, Update, WebAppInfo,
)
from telegram.error import TelegramError
from telegram.ext import (
    Application, CallbackQueryHandler, CommandHandler, ContextTypes,
    MessageHandler, filters,
)

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
# HTTPX logs full Telegram API URLs, which contain the bot token. Never log them.
logging.getLogger("httpx").setLevel(logging.WARNING)
logging.getLogger("httpcore").setLevel(logging.WARNING)
log = logging.getLogger("bot")


def load_dotenv(path=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".env")):
    """Подхватывает переменные из файла .env рядом с bot.py (если он есть)."""
    if not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                key, value = line.split("=", 1)
                os.environ.setdefault(key.strip(), value.strip().strip('"').strip("'"))


load_dotenv()
TOKEN = os.environ.get("BOT_TOKEN", "")
# Railway stores durable files only inside an attached Volume.
# Prefer an explicit DB_PATH; otherwise use the mounted Volume automatically.
RAILWAY_VOLUME_PATH = os.environ.get("RAILWAY_VOLUME_MOUNT_PATH", "").strip()
DB_PATH = os.environ.get("DB_PATH") or (
    os.path.join(RAILWAY_VOLUME_PATH, "tasks.db") if RAILWAY_VOLUME_PATH else "tasks.db"
)
os.makedirs(os.path.dirname(os.path.abspath(DB_PATH)), exist_ok=True)
FOCUS_MIN = 25
IDLE_HOURS = 2  # сколько часов без закрытых задач в рабочее время = повод пнуть
WEBAPP_URL = os.environ.get("WEBAPP_URL", "").rstrip("/")  # публичный https-адрес мини-приложения
WEB_PORT = int(os.environ.get("WEB_PORT", "8080"))
ADMIN_IDS = {int(value) for value in os.environ.get("ADMIN_IDS", "").replace(" ", "").split(",") if value.isdigit()}
WEBAPP_HTML = os.path.join(os.path.dirname(os.path.abspath(__file__)), "webapp.html")

# ---------------------------------------------------------------- база данных
db = sqlite3.connect(DB_PATH, check_same_thread=False)
db.row_factory = sqlite3.Row
db.executescript("""
CREATE TABLE IF NOT EXISTS users(
    chat_id   INTEGER PRIMARY KEY,
    tz        TEXT    DEFAULT 'Europe/Moscow',
    morning   TEXT    DEFAULT '09:00',
    evening   TEXT    DEFAULT '21:00',
    nag       INTEGER DEFAULT 10,      -- повтор напоминания, мин
    work_from INTEGER DEFAULT 10,
    work_to   INTEGER DEFAULT 19
);
CREATE TABLE IF NOT EXISTS tasks(
    id      INTEGER PRIMARY KEY AUTOINCREMENT,
    chat_id INTEGER,
    text    TEXT,
    due     INTEGER,                   -- unix-время напоминания или NULL
    status  TEXT DEFAULT 'open',       -- open / done / deleted
    created INTEGER,
    done_at INTEGER,
    nags    INTEGER DEFAULT 0
);
CREATE TABLE IF NOT EXISTS notes(
    id      INTEGER PRIMARY KEY AUTOINCREMENT,
    chat_id INTEGER NOT NULL,
    title   TEXT NOT NULL,
    content TEXT NOT NULL DEFAULT '',
    created INTEGER NOT NULL,
    updated INTEGER NOT NULL
);
""")
# Миграция существующих Railway/SQLite баз без потери задач.
_task_columns = {row["name"] for row in db.execute("PRAGMA table_info(tasks)")}
if "description" not in _task_columns:
    db.execute("ALTER TABLE tasks ADD COLUMN description TEXT NOT NULL DEFAULT ''")
db.commit()


def q(sql, *args):
    cur = db.execute(sql, args)
    db.commit()
    return cur


def get_user(chat_id):
    row = q("SELECT * FROM users WHERE chat_id=?", chat_id).fetchone()
    if not row:
        q("INSERT INTO users(chat_id) VALUES(?)", chat_id)
        row = q("SELECT * FROM users WHERE chat_id=?", chat_id).fetchone()
    return row


def tz_of(chat_id):
    return ZoneInfo(get_user(chat_id)["tz"])


def get_task(tid):
    return q("SELECT * FROM tasks WHERE id=?", tid).fetchone()


def open_tasks(chat_id):
    return q("SELECT * FROM tasks WHERE chat_id=? AND status='open' "
             "ORDER BY due IS NULL, due, id", chat_id).fetchall()


def day_start_ts(chat_id, days_ago=0):
    tz = tz_of(chat_id)
    d = datetime.now(tz).date() - timedelta(days=days_ago)
    return int(datetime.combine(d, dtime(0, 0), tzinfo=tz).timestamp())


# ------------------------------------------------------------ разбор времени
UNIT_RE = r"(м|мин|минут[уы]?|ч|час|часа|часов)"


def parse_when(s, tz, now=None):
    """Возвращает (datetime | None, текст задачи).

    Понимает: «через 30м …», «2ч …», «15:30 …», «завтра 10:00 …»,
    «послезавтра …», «05.12 …», «05.12 18:00 …».
    """
    now = now or datetime.now(tz)
    original = s = s.strip()

    m = re.match(rf"^(?:через\s+)?(\d+)\s*{UNIT_RE}(?=\s|$)\s*(.*)$", s, re.I | re.S)
    if m:
        n, unit = int(m[1]), m[2].lower()
        delta = timedelta(hours=n) if unit.startswith("ч") else timedelta(minutes=n)
        return now + delta, m[3].strip()

    base, explicit = now.date(), False
    m = re.match(r"^(сегодня|завтра|послезавтра)(?:\s+(.*))?$", s, re.I | re.S)
    if m:
        base += timedelta(days={"сегодня": 0, "завтра": 1, "послезавтра": 2}[m[1].lower()])
        s, explicit = (m[2] or "").strip(), True
    else:
        m = re.match(r"^(\d{1,2})\.(\d{1,2})(?:\.(\d{2,4}))?(?:\s+(.*))?$", s, re.S)
        if m:
            try:
                y = int(m[3]) if m[3] else now.year
                y = y + 2000 if y < 100 else y
                base = date(y, int(m[2]), int(m[1]))
                if not m[3] and base < now.date():
                    base = base.replace(year=y + 1)
                s, explicit = (m[4] or "").strip(), True
            except ValueError:
                return None, original

    m = re.match(r"^(\d{1,2}):(\d{2})(?:\s+(.*))?$", s, re.S)
    if m and int(m[1]) < 24 and int(m[2]) < 60:
        dt = datetime.combine(base, dtime(int(m[1]), int(m[2])), tzinfo=tz)
        if not explicit and dt <= now:
            dt += timedelta(days=1)
        return dt, (m[3] or "").strip()

    if explicit:
        return datetime.combine(base, dtime(10, 0), tzinfo=tz), s
    return None, original


# ------------------------------------------------------------------ тексты
NAGS = [
    "⏰ Пора: «{t}»",
    "🔔 Напоминаю ещё раз: «{t}». Начни хотя бы с 5 минут.",
    "😐 «{t}» до сих пор не начата. Отговорки не принимаются.",
    "😤 «{t}» висит уже {m} мин. Встань и сделай.",
    "🚨 Закрой соцсети, YouTube и всё лишнее. Делай «{t}». Я не отстану.",
    "🧱 Я буду писать каждые {n} мин, пока ты не нажмёшь «Сделано» или «Начал».",
]
PRAISE = ["🔥 Отлично!", "💪 Так держать!", "✅ Минус одна.", "🚀 Красавчик!", "👏 Вот это темп!"]
IDLE = [
    "👀 За {h} ч ни одной закрытой задачи. Что делаешь прямо сейчас?",
    "⏳ Время идёт, а список не уменьшается. Возьми одну задачу.",
    "🪫 Ты пропал. Выбери задачу и нажми «Начал»: всего {f} минут.",
]

HELP = f"""Я твой надсмотрщик за задачами 😈

<b>Добавить задачу</b>: просто напиши её или /add
• <code>купить молоко</code> (без напоминания)
• <code>15:30 позвонить клиенту</code>
• <code>через 40м отправить отчёт</code>
• <code>завтра 10:00 созвон</code>
• <code>05.12 18:00 дедлайн проекта</code>

Когда наступит время, я напомню и буду повторять, пока не нажмёшь ✅ или ▶️.

<b>Команды</b>
/list: открытые задачи
/done 12: отметить сделанной
/del 12: удалить
/focus [мин]: фокус-сессия (по умолчанию {FOCUS_MIN})
/duo: вызвать Сову Дуолинго 😈 (сообщение исчезнет через 3 минуты)
/stats: статистика и серия дней
/settings: настройки

Утром спрошу план, вечером подведу итоги, а днём проверю, что ты не залип."""


def task_kb(tid):
    return M([
        [B("✅ Сделано", callback_data=f"done:{tid}"),
         B(f"▶️ Начал ({FOCUS_MIN} мин)", callback_data=f"start:{tid}")],
        [B("+15 мин", callback_data=f"snooze:{tid}:15"),
         B("+1 час", callback_data=f"snooze:{tid}:60"),
         B("🗑", callback_data=f"del:{tid}")],
    ])


def fmt_task(t, tz):
    s = f"<b>#{t['id']}</b> "
    if t["due"]:
        dt = datetime.fromtimestamp(t["due"], tz)
        now = datetime.now(tz)
        when = dt.strftime("%H:%M") if dt.date() == now.date() else dt.strftime("%d.%m %H:%M")
        s += ("⚠️ " if dt < now else "🕒 ") + when + " · "
    result = s + esc(t["text"])
    if t["description"]:
        result += "\n   <i>" + esc(t["description"]) + "</i>"
    return result


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


# --------------------------------------------------------- планировщик задач
# chat_id -> {"until": ts, "total": сек, "task": tid, "kind": "focus" | "break"}
focus_state: dict[int, dict] = {}
last_idle_ping: dict[int, float] = {}


def in_focus(chat_id):
    return focus_state.get(chat_id, {}).get("until", 0) > time.time()


def cancel(jq, name):
    for j in jq.get_jobs_by_name(name):
        j.schedule_removal()


def schedule_task(jq, tid, ts):
    cancel(jq, f"t{tid}")
    jq.run_once(remind, when=max(1.0, ts - time.time()), name=f"t{tid}", data=tid)


async def remind(ctx: ContextTypes.DEFAULT_TYPE):
    tid = ctx.job.data
    t = get_task(tid)
    if not t or t["status"] != "open":
        return
    u = get_user(t["chat_id"])
    n = t["nags"]
    msg = NAGS[min(n, len(NAGS) - 1)].format(t=esc(t["text"]), m=n * u["nag"], n=u["nag"])
    if t["description"]:
        msg += "\n\n📝 " + esc(t["description"])
    await ctx.bot.send_message(t["chat_id"], msg, reply_markup=task_kb(tid), parse_mode="HTML")
    q("UPDATE tasks SET nags=nags+1 WHERE id=?", tid)
    schedule_task(ctx.job_queue, tid, time.time() + u["nag"] * 60)


def start_focus(jq, chat_id, tid, minutes):
    cancel(jq, f"t{tid}")
    cancel(jq, f"focus{chat_id}")
    focus_state[chat_id] = {"until": time.time() + minutes * 60, "total": minutes * 60,
                            "task": tid, "kind": "focus"}
    jq.run_once(focus_end, when=minutes * 60, name=f"focus{chat_id}",
                chat_id=chat_id, data=(tid, minutes))


async def focus_end(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id, (tid, minutes) = ctx.job.chat_id, ctx.job.data
    focus_state.pop(chat_id, None)
    t = get_task(tid) if tid else None
    name = f"«{esc(t['text'])}»" if t else "фокус-сессия"
    rows = [[B("☕ Перерыв 5 мин", callback_data=f"break:{tid}"),
             B(f"🔁 Ещё {minutes}", callback_data=f"focus:{tid}:{minutes}")]]
    if t and t["status"] == "open":
        rows.insert(0, [B("✅ Задача сделана", callback_data=f"done:{tid}")])
    await ctx.bot.send_message(
        chat_id, f"⏱ {minutes} минут прошло: {name}.\nЧто дальше?",
        reply_markup=M(rows), parse_mode="HTML")
    # если ничего не нажал, через 10 минут напомним о задаче
    if t and t["status"] == "open":
        schedule_task(ctx.job_queue, tid, time.time() + 10 * 60)


async def break_end(ctx: ContextTypes.DEFAULT_TYPE):
    tid = ctx.job.data
    focus_state.pop(ctx.job.chat_id, None)
    await ctx.bot.send_message(
        ctx.job.chat_id, "☕ Перерыв окончен. Возвращаемся!",
        reply_markup=M([[B(f"▶️ Ещё {FOCUS_MIN} мин", callback_data=f"focus:{tid}:{FOCUS_MIN}")]]))
    if tid and (t := get_task(tid)) and t["status"] == "open":
        schedule_task(ctx.job_queue, tid, time.time() + 5 * 60)


# ----------------------------------------------- утро / вечер / проверка днём
def setup_daily(jq, chat_id):
    u = get_user(chat_id)
    tz = ZoneInfo(u["tz"])
    schedules = (
        ("morning", morning, u["morning"]),
        ("midday", midday_checkin, "14:00"),
        ("afternoon", afternoon_checkin, "18:00"),
        ("evening", evening, u["evening"]),
    )
    for kind, cb, clock in schedules:
        cancel(jq, f"{kind}{chat_id}")
        h, m = map(int, clock.split(":"))
        jq.run_daily(cb, time=dtime(h, m, tzinfo=tz), name=f"{kind}{chat_id}", chat_id=chat_id)


async def midday_checkin(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    tasks = open_tasks(chat_id)
    if not tasks:
        await ctx.bot.send_message(chat_id, "☀️ Дневная проверка: открытых задач нет. Отличная работа!")
        return
    tz = tz_of(chat_id)
    lines = "\n".join(fmt_task(t, tz) for t in tasks[:7])
    await ctx.bot.send_message(
        chat_id,
        "🕑 <b>Проверка середины дня</b>\n\n"
        f"Открытых задач: {len(tasks)}\n{lines}\n\n"
        "Что уже продвинулось? Выбери одну задачу и удели ей 25 минут.",
        parse_mode="HTML",
    )


async def afternoon_checkin(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    tasks = open_tasks(chat_id)
    if not tasks:
        await ctx.bot.send_message(chat_id, "🌆 Проверка на 18:00: всё закрыто. Так держать!")
        return
    tz = tz_of(chat_id)
    lines = "\n".join(fmt_task(t, tz) for t in tasks[:7])
    await ctx.bot.send_message(
        chat_id,
        "🌆 <b>Вечерний рывок</b>\n\n"
        f"Ещё осталось задач: {len(tasks)}\n{lines}\n\n"
        "Выбери самое важное, что реально завершить сегодня.",
        parse_mode="HTML",
    )


async def morning(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    tasks = open_tasks(chat_id)
    tz = tz_of(chat_id)
    text = "☀️ <b>Доброе утро!</b>\n\n"
    if tasks:
        text += f"Висит задач: {len(tasks)}\n" + "\n".join(fmt_task(t, tz) for t in tasks[:10])
        text += "\n\nКакие <b>3 главные</b> сегодня? Допиши новые, а лишнее удали."
    else:
        text += "Список пуст. Напиши, что сделаешь сегодня: каждую задачу отдельным сообщением, лучше со временем."
    await ctx.bot.send_message(chat_id, text, parse_mode="HTML")


async def evening(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    done = q("SELECT COUNT(*) FROM tasks WHERE chat_id=? AND status='done' AND done_at>=?",
             chat_id, day_start_ts(chat_id)).fetchone()[0]
    left = open_tasks(chat_id)
    if done == 0:
        head = "🌙 Итоги дня: <b>0 задач</b>. Сегодня ты проиграл прокрастинации. Завтра реванш?"
    elif done < 3:
        head = f"🌙 Итоги дня: сделано <b>{done}</b>. Неплохо, но можно больше."
    else:
        head = f"🌙 Итоги дня: сделано <b>{done}</b> 🔥 Отличный день!"
    tz = tz_of(chat_id)
    tail = ("\n\nОсталось:\n" + "\n".join(fmt_task(t, tz) for t in left[:10])) if left else ""
    await ctx.bot.send_message(chat_id, head + tail + "\n\nЗапиши задачи на завтра прямо сейчас.",
                               parse_mode="HTML")


async def idle_check(ctx: ContextTypes.DEFAULT_TYPE):
    now = time.time()
    for u in q("SELECT * FROM users").fetchall():
        cid = u["chat_id"]
        local = datetime.now(ZoneInfo(u["tz"]))
        if local.weekday() >= 5 or not (u["work_from"] <= local.hour < u["work_to"]):
            continue
        if in_focus(cid) or now - last_idle_ping.get(cid, 0) < 90 * 60:
            continue
        if not open_tasks(cid):
            continue
        last_done = q("SELECT MAX(done_at) FROM tasks WHERE chat_id=?", cid).fetchone()[0] or 0
        work_start = datetime.combine(local.date(), dtime(u["work_from"]), tzinfo=local.tzinfo).timestamp()
        if now - max(last_done, work_start) < IDLE_HOURS * 3600:
            continue
        last_idle_ping[cid] = now
        first = open_tasks(cid)[0]
        await ctx.bot.send_message(
            cid, random.choice(IDLE).format(h=IDLE_HOURS, f=FOCUS_MIN)
            + f"\n\nПредлагаю: <b>{esc(first['text'])}</b>",
            reply_markup=task_kb(first["id"]), parse_mode="HTML")


# ------------------------------------------------------------------ команды
DUO_WARNINGS = [
    "🦉 <b>ТЫ ПРОПУСТИЛ ЗАДАНИЕ.</b>\n\nСова уже открыла твой профиль. У тебя есть 3 минуты, чтобы исправиться. Это не просьба. Это грамматическое предупреждение.",
    "🦉 <b>ОПЯТЬ ПРОПУСК?</b>\n\nЯ заметила. Я всё записала. Даже тот раз, когда ты сказал «сделаю через пять минут». Урок ждёт. И я тоже.",
    "🦉 <b>ПОСЛЕДНЕЕ ПРЕДУПРЕЖДЕНИЕ.</b>\n\nВернись к заданию, пока я не начала присылать тебе упражнения по всем временам сразу. У тебя 180 секунд.",
    "🦉 <b>Я ВИЖУ ТВОЙ ПРОГРЕСС.</b>\n\nТочнее, его отсутствие. Открой задание и сделай хотя бы один шаг. Сова терпеливая. Почти.",
]

async def delete_duo_warning(ctx: ContextTypes.DEFAULT_TYPE):
    data = ctx.job.data
    try:
        await ctx.bot.delete_message(chat_id=data["chat_id"], message_id=data["message_id"])
    except TelegramError as exc:
        log.info("Не удалось удалить предупреждение Duo: %s", exc)


async def delete_task_message(ctx: ContextTypes.DEFAULT_TYPE):
    """Удаляет сообщение с удалённой задачей через 10 секунд."""
    data = ctx.job.data
    try:
        await ctx.bot.delete_message(chat_id=data["chat_id"], message_id=data["message_id"])
    except TelegramError as exc:
        log.info("Не удалось удалить сообщение удалённой задачи: %s", exc)


def schedule_task_message_deletion(jq, chat_id, message_id):
    jq.run_once(
        delete_task_message,
        when=10,
        data={"chat_id": chat_id, "message_id": message_id},
        name=f"deleted_task_message_{chat_id}_{message_id}",
    )


async def cmd_broadcast(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id if update.effective_user else None
    if not ADMIN_IDS or user_id not in ADMIN_IDS:
        await update.effective_message.reply_text("⛔ Эта команда доступна только администратору.")
        return

    message = " ".join(ctx.args).strip()
    if not message:
        await update.effective_message.reply_text(
            "Напиши текст после команды.\nПример: /broadcast Всем привет! Важное объявление."
        )
        return
    if len(message) > 4000:
        await update.effective_message.reply_text("Сообщение слишком длинное: максимум 4000 символов.")
        return

    recipients = [row["chat_id"] for row in q("SELECT chat_id FROM users").fetchall()]
    sent = 0
    failed = 0
    for chat_id in recipients:
        try:
            await ctx.bot.send_message(chat_id=chat_id, text=message)
            sent += 1
        except TelegramError as exc:
            failed += 1
            log.info("Не удалось отправить рассылку в чат %s: %s", chat_id, exc)
        await asyncio.sleep(0.05)

    await update.effective_message.reply_text(
        f"📣 Рассылка завершена.\nУспешно отправлено: {sent}\nНе доставлено: {failed}"
    )


async def cmd_duo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    message = update.effective_message
    chat_id = update.effective_chat.id

    # Удаляем вызов команды; в группах для этого боту нужны права администратора.
    try:
        await message.delete()
    except TelegramError as exc:
        log.info("Не удалось удалить вызов /duo: %s", exc)

    warning = await ctx.bot.send_message(
        chat_id=chat_id,
        text=random.choice(DUO_WARNINGS),
        parse_mode="HTML",
    )
    ctx.job_queue.run_once(
        delete_duo_warning,
        when=180,
        data={"chat_id": chat_id, "message_id": warning.message_id},
        name=f"duo_warning_{chat_id}_{warning.message_id}",
    )


async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    get_user(update.effective_chat.id)
    setup_daily(ctx.job_queue, update.effective_chat.id)
    kb = M([[B("📱 Открыть приложение", web_app=WebAppInfo(WEBAPP_URL))]]) if WEBAPP_URL else None
    await update.message.reply_text(HELP, parse_mode="HTML", reply_markup=kb)


def create_task(jq, chat_id, raw, description="", due_local=None):
    """Создаёт задачу; due_local — локальная дата/время в формате YYYY-MM-DDTHH:MM."""
    tz = tz_of(chat_id)
    when, text = parse_when(str(raw)[:500], tz)
    if due_local:
        try:
            parsed = datetime.fromisoformat(str(due_local))
            if parsed.tzinfo is None:
                parsed = parsed.replace(tzinfo=tz)
            when = parsed.astimezone(tz)
        except (TypeError, ValueError):
            return None
    text = text.strip()
    description = str(description or "").strip()[:2000]
    if not text:
        return None
    due = int(when.timestamp()) if when else None
    tid = q("INSERT INTO tasks(chat_id,text,description,due,created) VALUES(?,?,?,?,?)",
            chat_id, text, description, due, int(time.time())).lastrowid
    if due:
        schedule_task(jq, tid, due)
    return tid, when, text


async def add_task(update: Update, ctx: ContextTypes.DEFAULT_TYPE, raw: str):
    res = create_task(ctx.job_queue, update.effective_chat.id, raw)
    if not res:
        await update.message.reply_text("Нужен текст задачи. Пример: <code>15:30 позвонить маме</code>",
                                        parse_mode="HTML")
        return
    tid, when, text = res
    if when:
        reply = f"📌 #{tid} «{esc(text)}», напомню {when.strftime('%d.%m в %H:%M')}"
    else:
        reply = f"📌 #{tid} «{esc(text)}» добавлена (без времени)."
    await update.message.reply_text(reply, parse_mode="HTML", reply_markup=M([[
        B(f"▶️ Начать сейчас", callback_data=f"start:{tid}"),
        B("🗑", callback_data=f"del:{tid}")]]))
    # Удаляем исходное сообщение с текстом задачи после успешного создания.
    try:
        await update.message.delete()
    except TelegramError as exc:
        log.info("Не удалось удалить исходное сообщение с задачей: %s", exc)


async def cmd_add(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await add_task(update, ctx, " ".join(ctx.args))


async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await add_task(update, ctx, update.message.text)


async def cmd_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    tasks = open_tasks(chat_id)
    if not tasks:
        await update.message.reply_text("Список пуст 🎉 Добавь задачу, просто написав её.")
        return
    tz = tz_of(chat_id)
    await update.message.reply_text(
        "📋 <b>Открытые задачи</b>\n" + "\n".join(fmt_task(t, tz) for t in tasks)
        + "\n\n/done N закрыть · /del N удалить", parse_mode="HTML")


def own_task(update, ctx):
    try:
        tid = int(ctx.args[0].lstrip("#"))
    except (IndexError, ValueError):
        return None
    t = get_task(tid)
    return t if t and t["chat_id"] == update.effective_chat.id and t["status"] == "open" else None


async def mark_done(jq, chat_id, tid):
    q("UPDATE tasks SET status='done', done_at=? WHERE id=?", int(time.time()), tid)
    cancel(jq, f"t{tid}")
    if focus_state.get(chat_id, {}).get("task") == tid:
        cancel(jq, f"focus{chat_id}")
        focus_state.pop(chat_id, None)
    left = len(open_tasks(chat_id))
    return f"{random.choice(PRAISE)} Осталось задач: {left}." if left else f"{random.choice(PRAISE)} Список пуст!"


async def cmd_done(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    t = own_task(update, ctx)
    if not t:
        await update.message.reply_text("Укажи номер открытой задачи: /done 12")
        return
    await update.message.reply_text(await mark_done(ctx.job_queue, t["chat_id"], t["id"]))


async def cmd_del(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    t = own_task(update, ctx)
    if not t:
        await update.message.reply_text("Укажи номер открытой задачи: /del 12")
        return
    q("UPDATE tasks SET status='deleted' WHERE id=?", t["id"])
    cancel(ctx.job_queue, f"t{t['id']}")
    msg = await update.message.reply_text(
        f"🗑 <s>#{t['id']} {esc(t['text'])}</s>", parse_mode="HTML"
    )
    schedule_task_message_deletion(ctx.job_queue, msg.chat_id, msg.message_id)


async def cmd_focus(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    minutes = int(ctx.args[0]) if ctx.args and ctx.args[0].isdigit() else FOCUS_MIN
    start_focus(ctx.job_queue, update.effective_chat.id, 0, minutes)
    await update.message.reply_text(f"🎯 Фокус {minutes} минут. Телефон отложи, я напишу, когда время выйдет.")


def calc_streak(cid, rows=None):
    tz = tz_of(cid)
    if rows is None:
        rows = q("SELECT done_at FROM tasks WHERE chat_id=? AND status='done'", cid).fetchall()
    days = {datetime.fromtimestamp(r[0], tz).date() for r in rows}
    today = datetime.now(tz).date()
    streak, d = 0, today if today in days else today - timedelta(days=1)
    while d in days:
        streak, d = streak + 1, d - timedelta(days=1)
    return streak


async def cmd_stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    cid = update.effective_chat.id
    rows = q("SELECT done_at FROM tasks WHERE chat_id=? AND status='done'", cid).fetchall()
    streak = calc_streak(cid, rows)
    count = lambda since: sum(1 for r in rows if r[0] >= since)  # noqa: E731
    await update.message.reply_text(
        f"📊 <b>Статистика</b>\n"
        f"Сегодня: {count(day_start_ts(cid))}\n"
        f"За 7 дней: {count(day_start_ts(cid, 6))}\n"
        f"Всего: {len(rows)}\n"
        f"Открыто: {len(open_tasks(cid))}\n"
        f"🔥 Серия дней подряд: {streak}", parse_mode="HTML")


async def cmd_settings(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    u = get_user(update.effective_chat.id)
    await update.message.reply_text(
        f"⚙️ <b>Настройки</b>\n"
        f"Часовой пояс: {u['tz']} (/tz Europe/Moscow)\n"
        f"Утренний план: {u['morning']} (/morning 09:00)\n"
        f"Вечерние итоги: {u['evening']} (/evening 21:00)\n"
        f"Повтор напоминаний: каждые {u['nag']} мин (/nag 10)\n"
        f"Рабочие часы для проверок: {u['work_from']}–{u['work_to']} (/work 10-19)",
        parse_mode="HTML")


async def cmd_set(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    cid = update.effective_chat.id
    get_user(cid)
    cmd = update.message.text.split()[0].lstrip("/").split("@")[0]
    arg = ctx.args[0] if ctx.args else ""
    try:
        if cmd == "tz":
            ZoneInfo(arg)
            q("UPDATE users SET tz=? WHERE chat_id=?", arg, cid)
        elif cmd in ("morning", "evening"):
            h, m = map(int, arg.split(":"))
            assert 0 <= h < 24 and 0 <= m < 60
            q(f"UPDATE users SET {cmd}=? WHERE chat_id=?", f"{h:02d}:{m:02d}", cid)
        elif cmd == "nag":
            assert 1 <= int(arg) <= 240
            q("UPDATE users SET nag=? WHERE chat_id=?", int(arg), cid)
        elif cmd == "work":
            a, b = map(int, arg.split("-"))
            assert 0 <= a < b <= 24
            q("UPDATE users SET work_from=?, work_to=? WHERE chat_id=?", a, b, cid)
    except Exception:
        await update.message.reply_text("Не понял значение. Смотри примеры в /settings")
        return
    setup_daily(ctx.job_queue, cid)
    await cmd_settings(update, ctx)


# ------------------------------------------------------------------ кнопки
async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    cq = update.callback_query
    chat_id = cq.message.chat.id
    parts = cq.data.split(":")
    action, tid = parts[0], int(parts[1])
    t = get_task(tid) if tid else None
    if tid and (not t or t["chat_id"] != chat_id):
        await cq.answer("Задача не найдена")
        return
    if t and t["status"] != "open" and action in ("done", "start", "snooze", "del"):
        await cq.answer("Уже закрыта 👍")
        await cq.edit_message_reply_markup(None)
        return

    if action == "done":
        msg = await mark_done(ctx.job_queue, chat_id, tid)
        await cq.answer("Сделано!")
        await cq.edit_message_text(f"✅ <s>{esc(t['text'])}</s>\n{msg}", parse_mode="HTML")
    elif action == "start":
        start_focus(ctx.job_queue, chat_id, tid, FOCUS_MIN)
        q("UPDATE tasks SET nags=0 WHERE id=?", tid)
        await cq.answer("Поехали!")
        await cq.edit_message_text(f"🎯 Работаешь над «{esc(t['text'])}» {FOCUS_MIN} минут. "
                                   "Не отвлекайся, я напишу.", parse_mode="HTML")
    elif action == "focus":
        minutes = int(parts[2])
        start_focus(ctx.job_queue, chat_id, tid, minutes)
        await cq.answer("Поехали!")
        await cq.edit_message_text(f"🎯 Ещё {minutes} минут фокуса.")
    elif action == "break":
        cancel(ctx.job_queue, f"t{tid}")
        ctx.job_queue.run_once(break_end, when=5 * 60, chat_id=chat_id, data=tid, name=f"focus{chat_id}")
        focus_state[chat_id] = {"until": time.time() + 5 * 60, "total": 5 * 60,
                                "task": tid, "kind": "break"}
        await cq.answer()
        await cq.edit_message_text("☕ Перерыв 5 минут. Потом позову обратно.")
    elif action == "snooze":
        minutes = int(parts[2])
        schedule_task(ctx.job_queue, tid, time.time() + minutes * 60)
        await cq.answer(f"Отложено на {minutes} мин")
        await cq.edit_message_text(f"⏸ «{esc(t['text'])}»: напомню через {minutes} мин. "
                                   "Не злоупотребляй 😉", parse_mode="HTML")
    elif action == "del":
        q("UPDATE tasks SET status='deleted' WHERE id=?", tid)
        cancel(ctx.job_queue, f"t{tid}")
        await cq.answer("Удалено")
        await cq.edit_message_text(f"🗑 <s>{esc(t['text'])}</s>", parse_mode="HTML")
        schedule_task_message_deletion(
            ctx.job_queue, chat_id, cq.message.message_id
        )


# --------------------------------------------------- API для мини-приложения
ptb_app: Application | None = None


def verify_init_data(init_data: str):
    """Проверка подписи Telegram WebApp initData. Возвращает user_id или None."""
    try:
        pairs = dict(urllib.parse.parse_qsl(init_data, strict_parsing=True))
        received = pairs.pop("hash")
        check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calc, received):
            return None
        if time.time() - int(pairs.get("auth_date", 0)) > 7 * 86400:
            return None
        return int(json.loads(pairs["user"])["id"])
    except (KeyError, ValueError, TypeError):
        return None


def app_state(uid):
    tasks = open_tasks(uid)
    done = q("SELECT id, text, description, done_at FROM tasks WHERE chat_id=? AND status='done' AND done_at>=? "
             "ORDER BY done_at DESC", uid, day_start_ts(uid)).fetchall()
    focus = None
    if in_focus(uid):
        f = focus_state[uid]
        t = get_task(f["task"]) if f["task"] else None
        focus = {"until": f["until"], "total": f["total"], "kind": f["kind"],
                 "task": {"id": t["id"], "text": t["text"]} if t else None}
    return {
        "open": [{"id": t["id"], "text": t["text"], "description": t["description"], "due": t["due"]} for t in tasks],
        "done": [{"id": t["id"], "text": t["text"], "description": t["description"], "done_at": t["done_at"]} for t in done],
        "streak": calc_streak(uid),
        "focus": focus,
        "notes": [{ "id": n["id"], "title": n["title"], "content": n["content"], "updated": n["updated"] }
                  for n in q("SELECT id, title, content, updated FROM notes WHERE chat_id=? ORDER BY updated DESC", uid).fetchall()],
        "now": time.time(),
    }


def api(handler):
    async def wrapper(request: web.Request):
        uid = verify_init_data(request.headers.get("X-Init-Data", ""))
        if not uid:
            return web.json_response({"error": "unauthorized"}, status=401)
        get_user(uid)
        body = await request.json() if request.can_read_body else {}
        err = await handler(request, uid, body)
        if err:
            return web.json_response({"error": err}, status=400)
        return web.json_response(app_state(uid))
    return wrapper


@api
async def api_state(request, uid, body):
    return None


@api
async def api_add(request, uid, body):
    title = str(body.get("title", body.get("text", ""))).strip()
    description = str(body.get("description", "")).strip()
    due_local = body.get("due")
    if len(title) > 500 or len(description) > 2000:
        return "Название должно быть до 500 символов, описание — до 2000"
    if not create_task(ptb_app.job_queue, uid, title, description, due_local):
        return "Укажи название задачи и корректные дату/время"


@api
async def api_add_note(request, uid, body):
    title = str(body.get("title", "")).strip()
    content = str(body.get("content", "")).strip()
    if not title:
        return "У заметки должно быть название"
    if len(title) > 200 or len(content) > 20000:
        return "Название — до 200 символов, текст — до 20000"
    now = int(time.time())
    q("INSERT INTO notes(chat_id, title, content, created, updated) VALUES(?, ?, ?, ?, ?)",
      uid, title, content, now, now)


@api
async def api_update_note(request, uid, body):
    note_id = int(request.match_info["id"])
    note = q("SELECT id FROM notes WHERE id=? AND chat_id=?", note_id, uid).fetchone()
    if not note:
        return "Заметка не найдена"
    if request.match_info.get("action") == "delete":
        q("DELETE FROM notes WHERE id=? AND chat_id=?", note_id, uid)
        return None
    title = str(body.get("title", "")).strip()
    content = str(body.get("content", "")).strip()
    if not title:
        return "У заметки должно быть название"
    if len(title) > 200 or len(content) > 20000:
        return "Название — до 200 символов, текст — до 20000"
    q("UPDATE notes SET title=?, content=?, updated=? WHERE id=? AND chat_id=?",
      title, content, int(time.time()), note_id, uid)


@api
async def api_task_action(request, uid, body):
    jq = ptb_app.job_queue
    tid, action = int(request.match_info["id"]), request.match_info["action"]
    t = get_task(tid)
    if not t or t["chat_id"] != uid or t["status"] != "open":
        return "Задача не найдена"
    if action == "done":
        await mark_done(jq, uid, tid)
    elif action == "delete":
        q("UPDATE tasks SET status='deleted' WHERE id=?", tid)
        cancel(jq, f"t{tid}")
    elif action == "focus":
        minutes = max(1, min(180, int(body.get("minutes", FOCUS_MIN))))
        q("UPDATE tasks SET nags=0 WHERE id=?", tid)
        start_focus(jq, uid, tid, minutes)
    else:
        return "Неизвестное действие"


@api
async def api_focus(request, uid, body):
    jq = ptb_app.job_queue
    if request.match_info["action"] == "start":
        start_focus(jq, uid, 0, max(1, min(180, int(body.get("minutes", FOCUS_MIN)))))
    else:  # stop
        f = focus_state.pop(uid, None)
        cancel(jq, f"focus{uid}")
        if f and f["task"] and (t := get_task(f["task"])) and t["status"] == "open":
            schedule_task(jq, f["task"], time.time() + get_user(uid)["nag"] * 60)


async def index(request):
    return web.FileResponse(WEBAPP_HTML, headers={"Cache-Control": "no-cache"})


async def railway_deployment_webhook(request: web.Request):
    expected = os.environ.get("RAILWAY_WEBHOOK_SECRET", "")
    supplied = request.query.get("secret", "")
    if not expected or not hmac.compare_digest(expected, supplied):
        return web.json_response({"error": "unauthorized"}, status=403)

    try:
        payload = await request.json()
    except (ValueError, json.JSONDecodeError):
        return web.json_response({"error": "invalid JSON"}, status=400)

    event_type = payload.get("type") or payload.get("event") if isinstance(payload, dict) else None
    if event_type not in ("Deployment.deployed", "Deployment.redeployed"):
        return web.json_response({"ok": True, "ignored": True})

    target_service = os.environ.get("RAILWAY_SERVICE_ID", "")
    def contains_service(node):
        if isinstance(node, dict):
            service = node.get("service")
            if isinstance(service, dict) and str(service.get("id", "")) == target_service:
                return True
            if any(key in ("serviceId", "service_id") and str(value) == target_service
                   for key, value in node.items()):
                return True
            return any(contains_service(value) for value in node.values())
        if isinstance(node, list):
            return any(contains_service(value) for value in node)
        return False

    if not target_service or not contains_service(payload):
        return web.json_response({"ok": True, "ignored": True})

    if ptb_app is None or not ADMIN_IDS:
        log.error("Не удалось отправить уведомление о деплое: бот или ADMIN_IDS не настроены")
        return web.json_response({"error": "admin bot unavailable"}, status=503)

    deployment = payload.get("deployment", {}) if isinstance(payload, dict) else {}
    commit = deployment.get("meta", {}).get("commitHash", "") if isinstance(deployment, dict) else ""
    commit_line = f"\\nКоммит: {commit[:7]}" if commit else ""
    message = (
        "✅ Обновление сервера завершено.\\n"
        "Сервис: tgbot\\n"
        "Теперь можно проверять работу бота и Mini App."
        + commit_line
    )
    for admin_id in ADMIN_IDS:
        try:
            await ptb_app.bot.send_message(chat_id=admin_id, text=message)
        except TelegramError:
            log.exception("Не удалось отправить админу уведомление о завершении деплоя")
    return web.json_response({"ok": True})


async def start_web():
    web_app = web.Application()
    web_app.add_routes([
        web.post("/api/railway-deployment", railway_deployment_webhook),
        web.get("/", index),
        web.get("/api/state", api_state),
        web.post("/api/tasks", api_add),
        web.post("/api/notes", api_add_note),
        web.post("/api/notes/{id:\\d+}", api_update_note),
        web.post("/api/notes/{id:\\d+}/{action:delete}", api_update_note),
        web.post("/api/tasks/{id:\\d+}/{action}", api_task_action),
        web.post("/api/focus/{action:start|stop}", api_focus),
    ])
    runner = web.AppRunner(web_app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", WEB_PORT).start()
    log.info("Мини-приложение слушает порт %s", WEB_PORT)


# ------------------------------------------------------------------ запуск
async def post_init(app: Application):
    global ptb_app
    ptb_app = app
    jq = app.job_queue
    await start_web()
    if WEBAPP_URL:
        await app.bot.set_chat_menu_button(
            menu_button=MenuButtonWebApp(text="Задачи", web_app=WebAppInfo(WEBAPP_URL)))
    for u in q("SELECT chat_id FROM users").fetchall():
        setup_daily(jq, u["chat_id"])
    # восстановить напоминания после перезапуска (просроченные — с разносом в 5 с)
    overdue = 0
    for t in q("SELECT id, due FROM tasks WHERE status='open' AND due IS NOT NULL").fetchall():
        if t["due"] <= time.time():
            overdue += 1
            schedule_task(jq, t["id"], time.time() + 5 * overdue)
        else:
            schedule_task(jq, t["id"], t["due"])
    jq.run_repeating(idle_check, interval=30 * 60, first=60, name="idle")
    await app.bot.set_my_commands([
        ("list", "открытые задачи"), ("add", "добавить задачу"), ("done", "закрыть задачу"),
        ("del", "удалить задачу"), ("focus", "фокус-сессия"), ("duo", "вызвать Сову Дуолинго"),
        ("stats", "статистика"),
        ("settings", "настройки"), ("start", "помощь"),
    ])
    log.info("Бот запущен")


def main():
    if not TOKEN:
        raise SystemExit("Задай переменную окружения BOT_TOKEN (токен от @BotFather)")
    app = Application.builder().token(TOKEN).post_init(post_init).build()
    app.add_handler(CommandHandler(["start", "help"], cmd_start))
    app.add_handler(CommandHandler("add", cmd_add))
    app.add_handler(CommandHandler("list", cmd_list))
    app.add_handler(CommandHandler("done", cmd_done))
    app.add_handler(CommandHandler("del", cmd_del))
    app.add_handler(CommandHandler("focus", cmd_focus))
    app.add_handler(CommandHandler("duo", cmd_duo))
    app.add_handler(CommandHandler("broadcast", cmd_broadcast))
    app.add_handler(CommandHandler("stats", cmd_stats))
    app.add_handler(CommandHandler("settings", cmd_settings))
    app.add_handler(CommandHandler(["tz", "morning", "evening", "nag", "work"], cmd_set))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.run_polling()


if __name__ == "__main__":
    main()
