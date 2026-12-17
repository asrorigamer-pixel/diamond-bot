#!/usr/bin/env python3
"""XAU Diamond Bot - Garis Sakti + SnD (H4 -> M30 -> M5), notif hanya saat momen penting.

python bot_xau.py --cek    tes semua koneksi dan API key
python bot_xau.py --loop   pantau terus (di GitHub dipanggil otomatis)
python bot_xau.py --once   satu kali jalan
python bot_xau.py          sekali jalan
"""
import html
import json
import os
import re
import sys
import time
import traceback
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np
import pandas as pd
import requests
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# ============================ KONFIGURASI ============================
# KALIBRASI HARGA BROKER. Isi dengan: harga MT5 (XAUUSDm) dikurangi harga bot, pada detik yang sama.
# Contoh: MT5 3680.50 dan bot 3674.50 -> isi 6.0. MT5 lebih rendah 6 dolar -> isi -6.0. Isi 0.0 jika sama.
# Semua angka (harga, Garis Sakti, zona SnD, Entry, SL, TP1, TP2, banting setir) ikut bergeser otomatis.
# DEFAULT 0.0 SENGAJA: perbandingan candle MT5 vs bot menunjukkan selisih rutin hanya sekitar 0,5-1 dolar.
# Selisih 5-6 dolar yang terlihat dulu berasal dari jam screenshot yang berbeda (harga turun 5 dolar
# dalam 4 menit), bukan dari selisih feed. Isi hanya jika bot dan MT5 SELALU beda searah pada detik yang sama.
BROKER_PRICE_OFFSET = float(os.getenv("BROKER_PRICE_OFFSET") or 0.0)

BOT_NAME = "XAU Diamond Bot"
WIB = ZoneInfo("Asia/Jakarta")
NY = ZoneInfo("America/New_York")
LONDON = ZoneInfo("Europe/London")

TELEGRAM_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN") or ""
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID") or ""
GEMINI_KEYS = [k for k in [
    os.getenv("GEMINI_KEY_1") or "",
    os.getenv("GEMINI_KEY_2") or "",
    os.getenv("GEMINI_KEY_3") or "",
] if k]

CHARTIMG_KEYS = [k for k in [
    os.getenv("CHARTIMG_KEY_1") or "",
    os.getenv("CHARTIMG_KEY_2") or "",
    os.getenv("CHARTIMG_KEY_3") or "",
] if k]

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


def read_twelvedata_keys():
    """Dari environment TWELVEDATA_API_KEY atau file twelvedata.txt (boleh lebih dari satu key)."""
    raw = os.getenv("TWELVEDATA_API_KEY") or ""
    if not raw:
        try:
            with open(os.path.join(BASE_DIR, "twelvedata.txt"), encoding="utf-8") as fh:
                raw = fh.read()
        except OSError:
            raw = ""
    return [k for k in re.split(r"[\s,;]+", raw) if k]


TWELVEDATA_KEYS = read_twelvedata_keys()
MAX_DIFF_USD = float(os.getenv("MAX_DIFF_USD") or 3.0)   # selisih maks (dolar) terhadap sumber pembanding
MAX_AGE_MIN = float(os.getenv("MAX_AGE_MIN") or 8)       # umur maks candle M5 terakhir (menit sejak buka)

GEMINI_MODELS = ["gemini-3.5-flash-lite", "gemini-3.8-flash", "gemini-2.5-flash"]
# Selisih harga broker Anda terhadap harga spot (contoh: 0.35 atau -0.5)
BROKER_OFFSET = float(os.getenv("BROKER_OFFSET") or BROKER_PRICE_OFFSET)
SPREAD = float(os.getenv("SPREAD") or 0.3)      # spread emas dalam dolar, untuk uji riwayat
LOOP_MIN = float(os.getenv("LOOP_MINUTES") or 340)   # lama satu run pemantauan
MARKET_TITLE = "XAU/USD SCALPING"
DATA_SOURCE = "Twelve Data XAU/USD"
TV_SYMBOL = "OANDA:XAUUSD"
LATE_MOVE = "$2"
STATE_FILE = os.path.join(BASE_DIR, "state", "state.json")
NEWS_URL = "https://nfs.faireconomy.media/ff_calendar_thisweek.json"
NEWS_WINDOW_MIN = 30
# Ukuran scalping dalam dolar (Exness XAUUSDm: $1 = 1000 point)
MIN_SL, MAX_SL = 3.0, 8.0
ZONE_WIDTH = 2.0      # lebar area entry
MERGE = 2.0           # level berdekatan digabung
NEAR_DIST = 4.0       # jarak "mendekati area"
MAX_PLAN_DIST = 12.0  # rencana hanya untuk area yang jaraknya tidak lebih dari ini (dolar)
MINUTES = {"5m": 5, "30m": 30, "1h": 60}
BUF = 0.3            # penyangga di balik ekor candle
TF_PLAN = {"5m": (3000, 0), "30m": (1500, 300), "1h": (1500, 300)}   # (jumlah awal, jeda ambil ekor detik)
FRAMES, FRAME_TS, HIST = {}, {}, {"val": None, "ts": 0.0}
KEYPOS = 0
REF = {"ts": 0.0, "val": None}


# ============================ HELPER ================================
def mask(text):
    out = str(text)
    for secret in [TELEGRAM_TOKEN, *GEMINI_KEYS, *CHARTIMG_KEYS, *TWELVEDATA_KEYS]:
        if secret:
            out = out.replace(secret, "***")
    return out


def log(level, msg):
    print(f"[{level}] {datetime.now(WIB):%H:%M:%S} {mask(msg)}", flush=True)


def num(value, default=np.nan):
    try:
        x = float(value)
        return x if np.isfinite(x) else default
    except (TypeError, ValueError):
        return default


def fmt(price):
    return f"{price:,.2f}"


def esc(text, limit=250):
    return html.escape(str(text or "-")[:limit])


def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def save_state(state):
    os.makedirs(os.path.dirname(STATE_FILE), exist_ok=True)
    with open(STATE_FILE, "w", encoding="utf-8") as fh:
        json.dump(state, fh)


def market_open(now):
    t = now.astimezone(NY)
    if t.weekday() == 5 or (t.weekday() == 4 and t.hour >= 17):
        return False
    if t.weekday() == 6 and t.hour < 18:
        return False
    return t.hour != 17                      # jeda harian


def is_active(now):
    return market_open(now)


def poll_interval():
    """Jeda antar cek, diatur otomatis agar kuota harian Twelve Data (800 per key) tidak habis."""
    keys = max(len(TWELVEDATA_KEYS), 1)
    return max(30.0, 82800 * 1.4 / (0.85 * 800 * keys))


def session_now(now):
    """Jendela briefing: 3 jam sejak tiap pasar buka (otomatis ikut DST)."""
    wib, lon, ny = now.astimezone(WIB), now.astimezone(LONDON), now.astimezone(NY)
    if 8 <= ny.hour < 11:
        return "MALAM", "🌙 SESI NEW YORK"
    if 8 <= lon.hour < 11:
        return "SIANG", "☀️ SESI LONDON"
    if 7 <= wib.hour < 10:
        return "PAGI", "🌅 SESI ASIA"
    return None, None


# ============================ DATA ==================================
def make_frame(rows):
    df = pd.DataFrame(rows, columns=["ts", "Open", "High", "Low", "Close"]).dropna()
    df.index = pd.to_datetime(df.pop("ts"), unit="s", utc=True)
    df = df[~df.index.duplicated()].sort_index()
    # Buang candle di jam pasar emas tutup.
    return df[[market_open(t.to_pydatetime()) for t in df.index]]


def fetch_candles(interval, total):
    """Candle XAU/USD spot dari Twelve Data. Key dipakai bergiliran agar kuota harian merata."""
    global KEYPOS
    if not TWELVEDATA_KEYS:
        raise RuntimeError("API key Twelve Data belum diisi (secret TWELVEDATA_API_KEY)")
    name = {"5m": "5min", "30m": "30min", "1h": "1h"}[interval]
    error = "tidak diketahui"
    count = len(TWELVEDATA_KEYS)
    for step in range(count):
        idx = (KEYPOS + step) % count
        try:
            res = requests.get("https://api.twelvedata.com/time_series", timeout=30,
                               params={"symbol": "XAU/USD", "interval": name, "outputsize": total,
                                       "timezone": "UTC", "apikey": TWELVEDATA_KEYS[idx]})
            body = res.json()
            if body.get("status") != "ok":
                error = f"{body.get('code', res.status_code)} {body.get('message', '')}"[:200]
                log("WARN", f"Twelve Data {interval} key {idx + 1}: {error}")
                continue
            rows = [[datetime.fromisoformat(v["datetime"]).replace(tzinfo=timezone.utc).timestamp()]
                    + [num(v[k]) for k in ("open", "high", "low", "close")] for v in body["values"]]
            KEYPOS = (idx + 1) % count
            return make_frame(rows)
        except (requests.RequestException, ValueError, KeyError, TypeError, AttributeError) as exc:
            error = mask(exc)
            log("WARN", f"Twelve Data {interval} key {idx + 1} gagal: {error}")
    raise RuntimeError(f"Harga XAU/USD asli tidak bisa diambil: {error}")


def get_reference():
    """Harga pembanding dari sumber independen untuk memvalidasi data utama (disimpan 4 menit)."""
    if REF["val"] and time.time() - REF["ts"] < 240:
        return REF["val"]
    try:
        res = requests.get("https://api.gold-api.com/price/XAU", timeout=15)
        res.raise_for_status()
        price = num(res.json()["price"])
        if price > 500:
            REF.update(ts=time.time(), val=price)
            return price
    except (requests.RequestException, ValueError, KeyError, TypeError) as exc:
        log("WARN", f"Harga pembanding gagal: {exc}")
    return REF["val"] if time.time() - REF["ts"] < 900 else None


def load_market(now):
    """Candle XAU/USD asli. Jika basi atau tidak cocok dengan pembanding, tidak ada sinyal."""
    raw = get_frames()
    if min(len(v) for v in raw.values()) < 250:
        raise RuntimeError("Data candle kurang")
    age = (now - raw["5m"].index[-1].to_pydatetime()).total_seconds() / 60
    if market_open(now) and age > MAX_AGE_MIN:
        raise RuntimeError(f"Data basi {age:.0f} menit")
    price = float(raw["5m"]["Close"].iloc[-1])
    reference = get_reference()
    if reference and market_open(now) and abs(price - reference) > MAX_DIFF_USD:
        raise RuntimeError(f"Harga tidak cocok: Twelve Data {price:.2f} vs pembanding {reference:.2f}")
    data = {}
    for tf, df in raw.items():
        df = df + BROKER_OFFSET
        closed = df.index + pd.Timedelta(minutes=MINUTES[tf]) <= pd.Timestamp(now)
        data[tf] = df[closed]
        if tf == "5m":
            data["live"] = df[~closed]
    data["price"] = price + BROKER_OFFSET
    data["asof"] = now
    data["verified"] = bool(reference) and market_open(now)
    log("INFO", f"XAU/USD {price:.2f} (pembanding: {reference or 'tidak ada'})")
    return data


def resample(df, rule):
    out = df.resample(rule).agg({"Open": "first", "High": "max", "Low": "min", "Close": "last"})
    return out.dropna()


def get_frames():
    """Riwayat diambil sekali. Setelah itu hanya candle terbaru yang ditambahkan (hemat kuota API)."""
    now = time.time()
    out = {}
    for tf, (total, every) in TF_PLAN.items():
        if tf not in FRAMES:
            FRAMES[tf], FRAME_TS[tf] = fetch_candles(tf, total), now
        elif now - FRAME_TS[tf] >= every:
            tail, old = fetch_candles(tf, 12), FRAMES[tf]
            FRAMES[tf] = pd.concat([old[~old.index.isin(tail.index)], tail]).sort_index().tail(total + 300)
            FRAME_TS[tf] = now
        out[tf] = FRAMES[tf].copy()
    return out


def daily_bars(h1):
    """Hari trading berganti pukul 17.00 New York."""
    shifted = h1.copy()
    shifted.index = h1.index.tz_convert(NY).tz_localize(None) + pd.Timedelta(hours=7)
    return resample(shifted, "1D")


# ============================ ANALISIS ==============================
def atr(df, period=14):
    prev = df["Close"].shift(1)
    tr = pd.concat([df["High"] - df["Low"], (df["High"] - prev).abs(),
                    (df["Low"] - prev).abs()], axis=1).max(axis=1)
    value = num(tr.tail(period).mean(), 0.0)
    return value if value > 0 else 1.0


def sacred_lines(df, tf, max_lines=6):
    """Garis Sakti Bang Ran: harga tempat paling banyak tepi body candle berkumpul."""
    a = atr(df)
    body = df[["Open", "Close"]].to_numpy()
    prices = np.concatenate([body.max(axis=1), body.min(axis=1)])
    ids = np.concatenate([np.arange(len(df))] * 2)
    order = np.argsort(prices)
    prices, ids = prices[order], ids[order]
    ends = np.searchsorted(prices, prices + 0.3 * a, side="right")
    cand = sorted(((int(j - i), i, j) for i, j in enumerate(ends) if j - i >= 3), reverse=True)
    chosen = []
    for _, i, j in cand:
        price = float(np.median(prices[i:j]))
        if all(abs(price - c["price"]) > 1.2 * a for c in chosen):
            chosen.append({"price": price, "touches": len(set(ids[i:j])), "tf": tf})
        if len(chosen) >= max_lines:
            break
    best = max((c["touches"] for c in chosen), default=1)
    for c in chosen:
        r = c["touches"] / best
        c["power"] = "KUAT" if r >= 0.75 else "SEDANG" if r >= 0.5 else "LEMAH"
    return chosen


def snd_zones(df, tf):
    """SnD: base kecil lalu impuls. Zona yang sudah ditembus close dibuang.
    FRESH hanya jika harga belum pernah kembali menyentuhnya."""
    a = atr(df)
    o, h, lw, c = (df[k].to_numpy() for k in ("Open", "High", "Low", "Close"))
    zones = []
    for i in range(20, len(df) - 2):
        move = c[i + 1] - o[i + 1]
        if abs(c[i] - o[i]) > 0.7 * a or abs(move) < 1.2 * a:
            continue
        lo, hi = float(lw[i]), float(h[i])
        if move > 0:
            if (c[i + 2:] < lo).any():
                continue
            kind, side = "DEMAND", "BUY"
            bos = c[i + 1:i + 4].max() > h[i - 20:i].max()
            touched = (lw[i + 3:] <= hi).any()
        else:
            if (c[i + 2:] > hi).any():
                continue
            kind, side = "SUPPLY", "SELL"
            bos = c[i + 1:i + 4].min() < lw[i - 20:i].min()
            touched = (h[i + 3:] >= lo).any()
        status = ("SUDAH DITES" if touched else "FRESH") + (" + BOS" if bos else "")
        zones.append({"kind": kind, "side": side, "lo": lo, "hi": hi, "tf": tf, "status": status,
                      "fresh": not touched, "bos": bool(bos), "start": i})
    price = float(c[-1])
    out = []
    for kind in ("DEMAND", "SUPPLY"):
        pool = [z for z in zones if z["kind"] == kind and (z["fresh"] or z["bos"])]
        pool.sort(key=lambda z: abs((z["lo"] + z["hi"]) / 2 - price))
        out += pool[:3]
    return out


def swings(df, k=3):
    h, lw = df["High"].to_numpy(), df["Low"].to_numpy()
    highs = [i for i in range(k, len(df) - k) if h[i] == h[i - k:i + k + 1].max()]
    lows = [i for i in range(k, len(df) - k) if lw[i] == lw[i - k:i + k + 1].min()]
    return highs, lows


def channel(df, length=80):
    """Garis tren miring (channel) beserta garis tengah 50%."""
    part = df.tail(length)
    x = np.arange(len(part))
    slope, icpt = np.polyfit(x, part["Close"].to_numpy(), 1)
    base = slope * x + icpt
    upper = base + (part["High"].to_numpy() - base).max()
    lower = base + (part["Low"].to_numpy() - base).min()
    drift = slope * len(part) / atr(df)
    trend = "NAIK" if drift > 2 else "TURUN" if drift < -2 else "DATAR"
    return {"upper": upper, "lower": lower, "mid": (upper + lower) / 2, "trend": trend}


FIB_RATIOS = (0.618, 0.786, 0.886)


def rsi_series(close, period=14):
    """RSI cara Wilder."""
    delta = close.diff()
    gain = delta.clip(lower=0).ewm(alpha=1 / period, adjust=False).mean()
    loss = (-delta.clip(upper=0)).ewm(alpha=1 / period, adjust=False).mean()
    out = 100 - 100 / (1 + gain / loss.replace(0, np.nan))
    out = out.where(loss > 0, 100.0)
    out = out.where((loss > 0) | (gain > 0), 50.0)
    return out.fillna(50.0)


def _merge_ties(idx, k):
    """Puncak/lembah kembar yang menempel digabung jadi satu (ambil yang terakhir)."""
    out = []
    for i in idx:
        if out and i - out[-1] <= k:
            out[-1] = i
        else:
            out.append(i)
    return out


def divergence(df, k=3, lookback=70, fresh=15):
    """RSI divergence. BEARISH: harga bikin puncak lebih tinggi tapi RSI lebih rendah (tenaga naik habis).
    BULLISH: harga bikin lembah lebih rendah tapi RSI lebih tinggi (tenaga turun habis).
    Hanya yang baru terbentuk (puncak/lembah terakhir maksimal `fresh` candle lalu)."""
    n = len(df)
    if n < 40:
        return None
    r = rsi_series(df["Close"]).to_numpy()
    h, lw = df["High"].to_numpy(), df["Low"].to_numpy()
    base = max(n - lookback, k)
    highs = _merge_ties([i for i in range(base, n - k) if h[i] == h[i - k:i + k + 1].max()], k)
    lows = _merge_ties([i for i in range(base, n - k) if lw[i] == lw[i - k:i + k + 1].min()], k)
    found = []
    if len(highs) >= 2:
        i, j = highs[-2], highs[-1]
        if j - i >= 5 and n - 1 - j <= fresh and h[j] > h[i] and r[j] < r[i] - 2 and r[i] >= 55:
            found.append({"type": "BEARISH", "ago": n - 1 - j})
    if len(lows) >= 2:
        i, j = lows[-2], lows[-1]
        if j - i >= 5 and n - 1 - j <= fresh and lw[j] < lw[i] and r[j] > r[i] + 2 and r[i] <= 45:
            found.append({"type": "BULLISH", "ago": n - 1 - j})
    return min(found, key=lambda d: d["ago"]) if found else None


def overextended(df):
    """Harga sudah kejauhan lari (jenuh): RSI ekstrem atau jauh dari rata-rata 20 candle."""
    close = df["Close"]
    rsi_now = float(rsi_series(close).iloc[-1])
    stretch = (float(close.iloc[-1]) - float(close.ewm(span=20, adjust=False).mean().iloc[-1])) / atr(df)
    if rsi_now >= 70 or stretch >= 3:
        return "NAIK"
    if rsi_now <= 30 or stretch <= -3:
        return "TURUN"
    return None


def fib_levels(top, bottom, up):
    """Rasio emas 0.618 / 0.786 / 0.886 dari ayunan utama. Naik: area BUY di bawah puncak.
    Turun: area SELL di atas lembah."""
    span = top - bottom
    if span <= 0:
        return []
    if up:
        return [{"r": r, "price": top - r * span, "side": "BUY"} for r in FIB_RATIOS]
    return [{"r": r, "price": bottom + r * span, "side": "SELL"} for r in FIB_RATIOS]


def fib_hit(side, lo, hi, studies):
    """Level Fibonacci searah yang berhimpitan dengan area. Mengembalikan (rasio, timeframe) atau None."""
    best = None
    for st in studies:
        for f in st["fibs"]:
            if f["side"] == side and lo - MERGE * 0.5 <= f["price"] <= hi + MERGE * 0.5:
                if best is None or (best[0] >= 0.9 and f["r"] < 0.9):
                    best = (f["r"], st["tf"])
    return best


def study(df, tf):
    """Semua unsur satu timeframe."""
    highs, lows = swings(df)
    h, lw, n = df["High"].to_numpy(), df["Low"].to_numpy(), len(df)

    def trendline(idx, series):
        if len(idx) < 2:
            return None
        i, j = idx[-2], idx[-1]
        slope = (series[j] - series[i]) / (j - i)
        return {"i": i, "yi": float(series[i]), "slope": float(slope), "now": float(series[j] + slope * (n - j))}

    trend = "DATAR"
    if len(highs) >= 2 and len(lows) >= 2:
        up_h, up_l = h[highs[-1]] > h[highs[-2]], lw[lows[-1]] > lw[lows[-2]]
        if up_h and up_l:
            trend = "NAIK"
        elif not up_h and not up_l:
            trend = "TURUN"
    if trend == "DATAR":                      # struktur campur: pakai posisi terhadap rata-rata
        mean = float(df["Close"].tail(50).mean())
        gap = float(df["Close"].iloc[-1]) - mean
        trend = "NAIK" if gap > atr(df) else "TURUN" if gap < -atr(df) else "DATAR"
    if trend == "DATAR" and len(df) > 100:      # masih ragu: lihat arah bersih 100 candle terakhir
        net = float(df["Close"].iloc[-1] - df["Close"].iloc[-100])
        trend = "NAIK" if net > 4 * atr(df) else "TURUN" if net < -4 * atr(df) else "DATAR"
    part = df.tail(100)
    top, bottom = float(part["High"].max()), float(part["Low"].min())
    up = int(part["Low"].to_numpy().argmin()) < int(part["High"].to_numpy().argmax())
    return {"df": df, "channel": channel(df), "tf": tf, "a": atr(df), "trend": trend,
            "lines": sacred_lines(df, tf), "zones": snd_zones(df, tf),
            "res_line": trendline(highs, h), "sup_line": trendline(lows, lw),
            "swing_high": [float(h[i]) for i in highs[-6:]], "swing_low": [float(lw[i]) for i in lows[-6:]],
            "fibo": (bottom + 1.618 * (top - bottom)) if up else (top - 1.618 * (top - bottom)),
            "fibo_dir": "NAIK" if up else "TURUN",
            "fibs": fib_levels(top, bottom, up), "rsi": float(rsi_series(df["Close"]).iloc[-1]),
            "div": divergence(df), "over": overextended(df)}


def pattern(df):
    """Nama pola candle tutup terakhir."""
    d, p = df.iloc[-1], df.iloc[-2]
    rng = max(d["High"] - d["Low"], 0.01)
    body = abs(d["Close"] - d["Open"])
    up, down = d["High"] - max(d["Open"], d["Close"]), min(d["Open"], d["Close"]) - d["Low"]
    bull = d["Close"] > d["Open"]
    if bull and p["Close"] < p["Open"] and d["Close"] >= p["Open"] and d["Open"] <= p["Close"]:
        return "BULLISH ENGULFING"
    if not bull and p["Close"] > p["Open"] and d["Close"] <= p["Open"] and d["Open"] >= p["Close"]:
        return "BEARISH ENGULFING"
    if d["High"] <= p["High"] and d["Low"] >= p["Low"]:
        return "INSIDE BAR"
    if body <= 0.1 * rng:
        return "DOJI"
    if down >= 2 * body and down > 2 * up:
        return "PIN BAR BAWAH"
    if up >= 2 * body and up > 2 * down:
        return "PIN BAR ATAS"
    return "CANDLE BULLISH" if bull else "CANDLE BEARISH"


def build_areas(h4, m30, m5_zones, ref):
    """Area scalping sempit: gabungan SnD, Garis Sakti, garis tren, dan SnR M30/H4."""
    items = []                                   # (side, level, skor, label)
    for st in (m30, h4):
        tf = st["tf"]
        for z in st["zones"]:
            score = (2 if z["fresh"] else 1) + z["bos"] + (tf == "H4")
            items.append((z["side"], z["hi"] if z["side"] == "BUY" else z["lo"], score,
                          f"SnD {tf} {z['status']}"))
        for l in st["lines"]:
            if l["power"] != "LEMAH":
                items.append(("BUY" if l["price"] < ref else "SELL", l["price"],
                              2 if l["power"] == "KUAT" else 1, f"Garis Sakti {tf} {l['power']}"))
    for key, side, label in (("sup_line", "BUY", "Garis Tren M30"), ("res_line", "SELL", "Garis Tren M30")):
        if m30[key]:
            items.append((side, m30[key]["now"], 1, label))
    items += [("BUY", p, 1, "Support M30") for p in m30["swing_low"] if p < ref]
    items += [("SELL", p, 1, "Resisten M30") for p in m30["swing_high"] if p > ref]

    areas = []
    for side in ("BUY", "SELL"):
        sign = 1 if side == "BUY" else -1
        pool = sorted((x for x in items if x[0] == side), key=lambda x: -sign * x[1])
        groups = []
        for item in pool:
            if groups and abs(groups[-1][0][1] - item[1]) <= MERGE:
                groups[-1].append(item)
            else:
                groups.append([item])
        for group in groups:
            labels = {}
            for _, _, score, label in group:     # label sama tidak dihitung dua kali
                labels[label] = max(score, labels.get(label, 0))
            total = sum(labels.values())
            if total < 2:
                continue
            level = group[0][1]
            near_edge = level + sign * 0.3
            far_edge = near_edge - sign * ZONE_WIDTH
            lo, hi = sorted((near_edge, far_edge))
            names = list(labels)
            fib = fib_hit(side, lo, hi, (m30, h4))
            if fib:
                total += 2 if fib[0] < 0.9 else 1
                names.append(f"Fibo {fib[0]} {fib[1]}")
            if any(z["side"] == side and z["lo"] <= hi and z["hi"] >= lo for z in m5_zones):
                names.append("SnD M5")
                total += 1
            areas.append({"side": side, "lo": lo, "hi": hi, "level": near_edge,
                          "score": total, "labels": names, "fibo": fib,
                          "golden": bool(fib and any(l.startswith("Garis Sakti") for l in labels))})
    return areas


def make_setup(area, entry, levels, areas, a5, sl=None):
    """SL $3-5 (skalping). TP memakai level nyata di chart, jika tidak ada ditandai proyeksi."""
    side = area["side"]
    sign = 1 if side == "BUY" else -1
    if sl is None:
        risk = min(MAX_SL, max(MIN_SL, ZONE_WIDTH + 0.5, 1.2 * a5))
        sl = entry - sign * risk
    risk = (entry - sl) * sign
    if not 0 < risk <= MAX_SL + 0.01:
        return None
    against = [a["level"] for a in areas if a["side"] != side]
    ahead = sorted({round(t, 2) for t in levels + against if (t - entry) * sign > 0},
                   key=lambda t: abs(t - entry))
    narrow = any(a["side"] != side and a["score"] >= 3 and 0 < (a["level"] - entry) * sign < risk
                 for a in areas)
    first = next((t for t in ahead if 1.2 * risk <= abs(t - entry) <= 2.5 * risk), None)
    tp1 = first if first is not None else entry + sign * 1.5 * risk
    low2 = max(2 * risk, abs(tp1 - entry) + 0.5 * risk)
    second = next((t for t in ahead if low2 <= abs(t - entry) <= 5 * risk), None)
    tp2 = second if second is not None else entry + sign * max(3 * risk, abs(tp1 - entry) + risk)
    return {"side": side, "entry": entry, "sl": sl, "tp1": tp1, "tp2": tp2, "risk": risk, "area": area,
            "tp1_src": "level chart" if first is not None else "proyeksi",
            "tp2_src": "level chart" if second is not None else "proyeksi", "narrow": narrow}


def flip_setup(area, levels, areas, a5):
    """Banting setir: area jebol, masuk berlawanan saat harga kembali mengetes."""
    other = "SELL" if area["side"] == "BUY" else "BUY"
    edge = area["lo"] if other == "SELL" else area["hi"]
    flipped = dict(area, side=other, level=edge, fibo=None, golden=False)
    s = make_setup(flipped, edge, levels, [a for a in areas if a is not area], a5)
    if s:
        s["flip"] = True
    return s


def confirm(candle, area):
    """M5 menyentuh area lalu tutup memantul dengan ekor penolakan."""
    o, h, lw, c = (float(candle[k]) for k in ("Open", "High", "Low", "Close"))
    rng = max(h - lw, 0.01)
    if area["side"] == "BUY":
        return lw <= area["hi"] and c > o and c >= area["level"] and (min(o, c) - lw) >= 0.25 * rng
    return h >= area["lo"] and c < o and c <= area["level"] and (h - max(o, c)) >= 0.25 * rng


def levels_of(h4, m30):
    out = []
    for st in (h4, m30):
        out += [l["price"] for l in st["lines"]] + st["swing_high"] + st["swing_low"]
    return out


def daily_pattern(daily):
    done = daily.iloc[:-1]                       # hari yang sudah selesai
    closed = done["Close"]
    return pattern(done), "NAIK" if closed.iloc[-1] > closed.tail(20).mean() else "TURUN"


MIN_SCORE = 3          # hanya area dengan skor tumpukan unsur >= ini yang dikirim sebagai sinyal


def entry_setup(area, candle, levels, areas, a5):
    """Entry setelah M5 tutup menolak area. SL di balik ekor candle dan sisi jauh area."""
    side = area["side"]
    sign = 1 if side == "BUY" else -1
    price = float(candle["Close"])
    tip = float(candle["Low"] if side == "BUY" else candle["High"])
    distal = area["lo"] if side == "BUY" else area["hi"]
    sl = (min(tip, distal) if side == "BUY" else max(tip, distal)) - sign * BUF
    if (price - sl) * sign < MIN_SL:
        sl = price - sign * MIN_SL
    return make_setup(area, price, levels, areas, a5, sl)


def analyze(data):
    m5, price = data["5m"], data["price"]
    st = {"H4": study(resample(data["1h"], "4h").tail(200), "H4"),
          "M30": study(data["30m"].tail(300), "M30"),
          "M5": study(m5.tail(300), "M5")}
    a5 = atr(m5)
    last = m5.iloc[-1]
    recent = pd.concat([m5.tail(2), data["live"].tail(1)])
    areas = build_areas(st["H4"], st["M30"], st["M5"]["zones"], float(m5["Close"].iloc[-6]))
    levels = levels_of(st["H4"], st["M30"])
    daily = daily_bars(data["1h"])
    levels += [float(daily.iloc[-2]["High"]), float(daily.iloc[-2]["Low"])]
    main_trend = st["H4"]["trend"] if st["H4"]["trend"] != "DATAR" else st["M30"]["trend"]
    info = {"st": st, "a5": a5, "areas": areas, "levels": levels, "plans": {}, "status": [],
            "daily": daily, "trend": main_trend, "price": price, "asof": data.get("asof")}

    for area in sorted(areas, key=lambda a: (abs(a["level"] - price), -a["score"])):
        side = area["side"]
        sign = 1 if side == "BUY" else -1
        distance = (price - area["level"]) * sign         # positif = harga belum sampai area
        if abs(distance) > 15 * ZONE_WIDTH:
            continue
        plan = make_setup(area, area["level"], levels, areas, a5)
        if not plan:
            continue
        tag_structure(plan, info)
        distal = area["lo"] if side == "BUY" else area["hi"]
        touched = bool(recent["Low"].min() <= area["hi"] and recent["High"].max() >= area["lo"])
        touched_last = bool(last["Low"] <= area["hi"] and last["High"] >= area["lo"])
        confirmed = touched_last and confirm(last, area)
        # tembus hanya sah jika candle M5 TUTUP di luar area. Ekor/spike sesaat tidak dihitung,
        # kecuali harga sudah jauh melewati area (jatuh/naik deras).
        closed_break = (float(last["Close"]) - distal) * sign < -BUF
        crash_break = (price - distal) * sign < -max(3.0, 1.5 * a5)
        broke = closed_break or crash_break
        run = (price - float(m5["Close"].iloc[-7])) * (1 if side == "SELL" else -1)
        flip = flip_setup(area, levels, areas, a5) if broke else None
        info["status"].append({
            "area": area, "key": f"{side}{round(area['level'] / (2 * MERGE))}", "distance": distance,
            "plan": plan, "touched": touched, "broke": broke, "confirmed": confirmed,
            "entry": entry_setup(area, last, levels, areas, a5) if confirmed else None,
            "flip": flip if flip and not flip["narrow"] else None,
            "momentum": bool(run > 3 * a5), "candle_ts": float(last.name.timestamp())})
        if side not in info["plans"] and 0 <= distance <= MAX_PLAN_DIST:
            info["plans"][side] = plan
    studies = info["st"]
    info["energy"] = {k: {"rsi": v["rsi"], "div": v["div"], "over": v["over"]} for k, v in studies.items()}
    for s in info["status"]:
        want = "BULLISH" if s["area"]["side"] == "BUY" else "BEARISH"
        aligned = any((studies[tf]["div"] or {}).get("type") == want for tf in ("M5", "M30"))
        s["score"] = s["area"]["score"] + (1 if aligned else 0)      # tenaga lawan habis menambah bobot
        for item in (s["plan"], s["entry"], s["flip"]):
            if item:
                tag_energy(item, info)
    return info


def decide(info, state, now):
    """Ubah keadaan harga menjadi sinyal. Tiap area punya fase sendiri sehingga sinyal boleh
    berulang setiap harga kembali ke area setelah menjauh."""
    boxes = state.setdefault("areas", {})
    stamp = now.timestamp()
    out = []
    for st in info["status"]:
        if st.get("score", st["area"]["score"]) < MIN_SCORE:
            continue
        box = boxes.setdefault(st["key"], {"phase": "idle", "ts": 0, "conf": 0})
        if abs(st["distance"]) > 2 * NEAR_DIST and not st["touched"]:
            box["phase"] = "idle"                          # menjauh: siap sinyal baru
        kind = setup = None
        if st["broke"] and st["flip"] and box["phase"] != "broke":
            kind, setup, box["phase"] = "TEMBUS", st["flip"], "broke"
        elif st["confirmed"] and st["entry"] and box["conf"] != st["candle_ts"]:
            kind, setup, box["phase"], box["conf"] = "KONFIRMASI", st["entry"], "touched", st["candle_ts"]
        elif st["touched"] and not st["broke"] and box["phase"] in ("idle", "near") \
                and stamp - box["ts"] >= 300:
            kind, setup, box["phase"] = "SENTUH", st["plan"], "touched"
        elif 0 < st["distance"] <= max(NEAR_DIST, 1.5 * info["a5"]) and box["phase"] == "idle" \
                and stamp - box["ts"] >= 300:
            kind, setup, box["phase"] = "DEKAT", st["plan"], "near"
        if kind:
            box["ts"] = stamp
            setup["momentum"] = st["momentum"]
            setup["candle_ts"] = st["candle_ts"]
            out.append((kind, setup))
    order = {"TEMBUS": 0, "KONFIRMASI": 1, "SENTUH": 2, "DEKAT": 3}
    return sorted(out, key=lambda e: (order[e[0]], -e[1]["area"]["score"]))


def tag_structure(setup, info):
    """Tandai jika SL scalping berada di dalam zona SnD (ujung zona lebih jauh dari SL)."""
    side, sign = setup["side"], 1 if setup["side"] == "BUY" else -1
    area = setup["area"]
    far = [z["lo" if side == "BUY" else "hi"] for k in ("M30", "H4") for z in info["st"][k]["zones"]
           if z["side"] == side and z["lo"] <= area["hi"] and z["hi"] >= area["lo"]]
    if far:
        edge = min(far) if side == "BUY" else max(far)
        if (setup["sl"] - edge) * sign > 0:
            setup["sl_inside"] = edge
    return setup


def counter_trend(info, side):
    return (info["trend"] == "NAIK" and side == "SELL") or (info["trend"] == "TURUN" and side == "BUY")


# ============================ UJI RIWAYAT ===========================
def replay(data):
    """Putar ulang aturan entry (M5 tutup memantul di area) tanpa melihat masa depan."""
    m5, m30, h1 = data["5m"], data["30m"], data["1h"]
    highs, lows = m5["High"].to_numpy(), m5["Low"].to_numpy()
    end30 = m30.index + pd.Timedelta(minutes=30)
    end1h = h1.index + pd.Timedelta(minutes=60)
    cache, box = -1, None
    stats = {"all": [0, 0, 0.0], "trend": [0, 0, 0.0]}      # menang, kalah, total R
    busy = 0
    start = max(20, len(m5) - 2500)
    for i in range(start, len(m5) - 1):
        if i < busy:
            continue
        now = m5.index[i] + pd.Timedelta(minutes=5)
        n30, n1h = end30.searchsorted(now, "right"), end1h.searchsorted(now, "right")
        if n30 < 200 or n1h < 200:
            continue
        a5 = atr(m5.iloc[i - 19:i + 1])
        if n30 != cache:
            h4 = study(resample(h1.iloc[:n1h], "4h").tail(200), "H4")
            s30 = study(m30.iloc[:n30].tail(300), "M30")
            ref = float(s30["df"]["Close"].iloc[-1])
            areas = build_areas(h4, s30, snd_zones(m5.iloc[max(0, i - 299):i + 1], "M5"), ref)
            box = (areas, levels_of(h4, s30), h4["trend"] if h4["trend"] != "DATAR" else s30["trend"])
            cache = n30
        areas, levels, trend = box
        candle = m5.iloc[i]
        price = float(candle["Close"])
        for area in sorted(areas, key=lambda a: abs(a["level"] - price)):
            side = area["side"]
            sign = 1 if side == "BUY" else -1
            if area["score"] < MIN_SCORE or abs(price - area["level"]) > NEAR_DIST or not confirm(candle, area):
                continue
            s = entry_setup(area, candle, levels, areas, a5)
            if not s or s["narrow"]:
                continue
            for j in range(i + 1, min(i + 73, len(m5))):
                sl_hit = lows[j] <= s["sl"] if side == "BUY" else highs[j] >= s["sl"]
                tp_hit = highs[j] >= s["tp1"] if side == "BUY" else lows[j] <= s["tp1"]
                if sl_hit or tp_hit:                 # dua-duanya kena = dihitung SL
                    cost = SPREAD / s["risk"]
                    gain = -1 - cost if sl_hit else abs(s["tp1"] - price) / s["risk"] - cost
                    with_trend = (trend == "NAIK" and side == "BUY") or (trend == "TURUN" and side == "SELL")
                    for name in ["all"] + (["trend"] if with_trend else []):
                        stats[name][1 if sl_hit else 0] += 1
                        stats[name][2] += gain
                    busy = j + 1
                    break
            break
    stats["days"] = max((m5.index[-1] - m5.index[start]).days, 1)
    return stats


# ============================ GRAFIK ================================
BG, BULL, BEAR = "#000000", "#00f5e0", "#ff1fb4"
RED, TEAL, GOLD = "#ff5a5a", "#2fe6c0", "#ffd000"
BARS = {"H4": 90, "M30": 90, "M5": 90}      # tepat 90 candle di tiap timeframe
RIGHT_MARGIN = 0.22                          # ruang kosong di kanan = 22% lebar gambar
LINE_COLOR = {"KUAT": GOLD, "SEDANG": "#ff8c1a", "LEMAH": "#8f8f8f"}
FLIP_COLOR = "#ff9f1a"


def chart_lines(info, name):
    """Garis Sakti per gambar. H4 turun ke M30 dan M5, M30 turun ke M5. Angkanya diambil dari objek yang
    sama, jadi hasilnya identik di semua gambar. Garis turunan hanya yang KUAT dan SEDANG."""
    tfs = {"H4": ("H4",), "M30": ("M30", "H4"), "M5": ("M5", "M30", "H4")}[name]
    return [l for tf in tfs for l in info["st"][tf]["lines"] if tf == name or l["power"] != "LEMAH"]


def chart_zones(info, name):
    tfs = {"H4": ("H4",), "M30": ("M30", "H4"), "M5": ("M5", "M30", "H4")}[name]
    return [z for tf in tfs for z in info["st"][tf]["zones"]]


def draw_chart(data, info, setup, title, name):
    st = info["st"][name]
    full = st["df"]
    if name == "M5":
        full = pd.concat([full, data["live"].tail(1)])
    df = full.tail(BARS[name])
    n, price = len(df), data["price"]
    offset = len(st["df"]) - (n - (1 if name == "M5" and len(data["live"]) else 0))
    right = n / (1 - RIGHT_MARGIN)                # 90 candle + ruang kosong di kanan
    fig, ax = plt.subplots(figsize=(14, 8))
    fig.patch.set_facecolor(BG)
    ax.set_facecolor(BG)
    flip = None
    if name == "M5" and setup and not setup.get("flip"):          # skenario banting setir
        flip = flip_setup(setup["area"], info["levels"], info["areas"], info["a5"])
    lo, hi = float(df["Low"].min()), float(df["High"].max())
    if setup and name != "H4":
        lo, hi = min(lo, setup["sl"], setup["tp1"]), max(hi, setup["sl"], setup["tp1"])
        if name == "M5":
            lo, hi = min(lo, setup["tp2"]), max(hi, setup["tp2"])
            if flip:
                lo, hi = min(lo, flip["sl"], flip["tp1"]), max(hi, flip["sl"], flip["tp1"])
    pad = (hi - lo) * 0.07
    lo, hi = lo - pad, hi + pad
    gap = (hi - lo) / 34                          # tinggi satu label
    unit_in = 11.5 / (right + 1)                  # inci per satuan sumbu X (perkiraan)
    rects = []                                    # area terpakai: (x0, x1, y0, y1)

    def cw(s, size):
        return len(s) * size * 0.60 / 72 / unit_in

    def block(x0, x1, y0, y1):
        rects.append((x0, x1, y0, y1))

    def taken(r):
        return any(r[0] < b[1] and r[1] > b[0] and r[2] < b[3] and r[3] > b[2] for b in rects)

    def place(x, y, s, color, ha="left", must=False, size=9, bold=False, edge="none", face=BG, anchor=None):
        """Taruh label. Bila bentrok dengan label, panah, atau judul, digeser naik atau turun."""
        w = cw(s, size)
        x0 = x if ha == "left" else x - w
        for k in (0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9, 10, -10):
            yy = y + k * gap * 0.6
            r = (x0, x0 + w, yy - gap / 2, yy + gap / 2)
            if lo + gap / 2 < yy < hi - gap / 2 and not taken(r):
                break
        else:
            if not must:
                return False
            yy, r = y, (x0, x0 + w, y - gap / 2, y + gap / 2)
        rects.append(r)
        if anchor and abs(yy - y) > gap * 0.4:      # label bergeser: tarik garis tipis ke asalnya
            ax.plot([anchor, x0 if ha == "left" else x0 + w], [y, yy], color=color, linewidth=0.8, alpha=0.8, zorder=6)
        ax.text(x0, yy, s, color=color, va="center", ha="left", fontsize=size, zorder=7, clip_on=True,
                fontweight="bold" if bold else "normal",
                bbox={"facecolor": face, "edgecolor": edge, "alpha": 0.9 if face == BG else 1.0, "pad": 1.5})
        return True

    # judul pojok kiri atas dan area panah proyeksi tidak boleh tertimpa label
    block(-1, right * 0.27, hi - (hi - lo) * 0.14, hi)
    step = n * 0.04

    # candle: sumbu tajam dan utuh, badan lebih ramping
    for i, (o, h, lw, c) in enumerate(df[["Open", "High", "Low", "Close"]].to_numpy()):
        color = BULL if c >= o else BEAR
        ax.vlines(i, lw, h, color=color, linewidth=1.5, zorder=4)
        ax.add_patch(Rectangle((i - 0.30, min(o, c)), 0.60, max(abs(c - o), (hi - lo) / 900),
                               facecolor=color, edgecolor="none", linewidth=0, zorder=3))

    # setup utama: label wajib tampil, dipasang lebih dulu agar jadi prioritas
    sign = 0
    if setup and name != "H4":
        sign = 1 if setup["side"] == "BUY" else -1
        area = setup["area"]
        ax.add_patch(Rectangle((n - 14, area["lo"]), right - n + 14, area["hi"] - area["lo"],
                               facecolor=GOLD, alpha=0.6, edgecolor="#ffffff", linewidth=2, zorder=2))
        for value, color in ((setup["sl"], "#ff2d55"), (setup["tp1"], "#39ff14"), (setup["tp2"], "#39ff14")):
            if lo < value < hi:
                ax.hlines(value, n - 14, right, color=color, linewidth=2, zorder=5)
        place(right - 0.5, setup["entry"], f"◆ AREA {setup['side']} {area['lo']:.2f}-{area['hi']:.2f}",
              "#000000", ha="right", must=True, bold=True, edge="#ffffff", face=GOLD)
        if name == "M5":                          # area panah proyeksi: label lain tidak boleh menimpa
            ys = [price, setup["entry"], setup["tp1"], setup["sl"] - sign * setup["risk"] * 0.4]
            block(n - 1, n + 2 * step + 1, min(ys), max(ys))
        for value, label, color in ((setup["sl"], "SL", "#ff2d55"), (setup["tp1"], "TP1", "#39ff14"),
                                    (setup["tp2"], "TP2", "#39ff14")):
            place(right - 0.5, value, f"{label} {value:.2f}", color, ha="right", must=True, bold=True, edge=color)
    if flip:                                      # skenario 2: area gagal, banting setir
        opp = flip["side"]
        for value, label in ((flip["entry"], f"↯ BANTING {opp} (M5 tutup tembus)"), (flip["sl"], "↯ SL banting"),
                             (flip["tp1"], "↯ TP banting")):
            if lo < value < hi:
                ax.hlines(value, n - 14, right, color=FLIP_COLOR, linewidth=1.3, linestyle="--", zorder=5)
                place(right - 0.5, value, f"{label} {value:.2f}", FLIP_COLOR, ha="right", size=8, edge=FLIP_COLOR)

    # zona SnD (H4 turun ke M30, M30 turun ke M5)
    for z in chart_zones(info, name):
        if z["hi"] > lo and z["lo"] < hi:
            color = TEAL if z["side"] == "BUY" else RED
            y0, y1 = max(z["lo"], lo), min(z["hi"], hi)
            ax.add_patch(Rectangle((n * 0.3, y0), right - n * 0.3, y1 - y0, facecolor=color,
                                   alpha=0.16, edgecolor=color, linewidth=1.2, zorder=1))
            place(n * 0.32, (y0 + y1) / 2,
                  f"{z['kind'].title()} Zone {z['tf']} ({z['lo']:.2f} - {z['hi']:.2f}) - {z['status']}", color)

    # Garis Sakti: angka identik di semua gambar. Yang di luar gambar ditandai di tepi atas atau bawah
    lines = sorted(chart_lines(info, name), key=lambda x: ("KUAT", "SEDANG", "LEMAH").index(x["power"]))
    for l in lines:
        if lo < l["price"] < hi:
            color = LINE_COLOR[l["power"]]
            ax.axhline(l["price"], color=color, linewidth=1.6 if l["power"] == "KUAT" else 0.9,
                       linestyle="--", zorder=2)
            if l["power"] != "LEMAH":                # garis lemah tanpa label agar gambar tetap bersih
                place(0.5, l["price"], f"Garis Sakti {l['tf']} {l['power']} ({l['price']:.2f})", color,
                      must=l["power"] == "KUAT")
    above = sorted((l for l in lines if l["power"] == "KUAT" and l["price"] >= hi), key=lambda x: x["price"])[:2]
    below = sorted((l for l in lines if l["power"] == "KUAT" and l["price"] <= lo), key=lambda x: -x["price"])[:2]
    for k, l in enumerate(above):
        place(right * 0.30, hi - gap * (1.2 + k * 1.3), f"▲ Garis Sakti {l['tf']} KUAT {l['price']:.2f} (di atas gambar)",
              GOLD, size=8)
    for k, l in enumerate(below):
        place(right * 0.30, lo + gap * (1.2 + k * 1.3), f"▼ Garis Sakti {l['tf']} KUAT {l['price']:.2f} (di bawah gambar)",
              GOLD, size=8)

    # channel miring + garis tengah 50%, diperpanjang ke kanan dengan kemiringan yang sama
    ch = st["channel"]
    cx = np.arange(len(ch["upper"])) + len(st["df"]) - len(ch["upper"]) - offset
    ext = n + 7
    for part_name, style, label in (("upper", "-", "Channel atas"), ("mid", ":", "Channel 50%"),
                                    ("lower", "-", "Channel bawah")):
        series = np.asarray(ch[part_name], dtype=float)
        slope = float(series[-1] - series[-2]) if len(series) > 1 else 0.0
        x_end = float(cx[-1])
        end_y = float(series[-1]) + slope * (ext - x_end)
        ax.plot(list(cx[cx >= 0]) + [ext], list(series[cx >= 0]) + [end_y], color="#4d9fff", linestyle=style,
                linewidth=1.0, alpha=0.85, zorder=2)
        place(ext + 1.6, end_y, label, "#4d9fff", size=8, must=True, anchor=ext)

    # garis tren: penghubung puncak = Resistance (Atas), penghubung lembah = Support (Bawah)
    for key, color, label in (("res_line", "#ffffff", "Tren Atas (Resistance)"),
                              ("sup_line", "#fff35c", "Tren Bawah (Support)")):
        t = st[key]
        if not t:
            continue
        x0 = max(t["i"] - offset, 0)
        y0 = t["yi"] + t["slope"] * (x0 + offset - t["i"])
        y1 = y0 + t["slope"] * (ext - x0)
        broken = (key == "res_line" and y1 < price) or (key == "sup_line" and y1 > price)   # sudah ditembus harga
        ax.plot([x0, ext], [y0, y1], color=color, linewidth=1.5, zorder=4, linestyle="--" if broken else "-")
        place(ext + 1.6, y1, label, color, size=8, must=True, anchor=ext)

    if lo < st["fibo"] < hi:
        ax.axhline(st["fibo"], color="#b77bff", linewidth=1, linestyle=":")
        place(right - 0.5, st["fibo"], f"Fibo 161.8 ({st['fibo']:.2f})", "#b77bff", ha="right", size=8)

    if setup and name == "M5":                    # skenario 1: pantulan valid. Panah proyeksi (estimasi)
        def arrow(x0, y0, x1, y1, color, style, bend):
            ax.annotate("", xy=(x1, y1), xytext=(x0, y0), zorder=8,
                        arrowprops={"arrowstyle": "-|>", "color": color, "lw": 2.2, "linestyle": style,
                                    "connectionstyle": f"arc3,rad={bend}"})
        arrow(n - 1, price, n + step, setup["entry"], "#ffffff", "-", -0.25 * sign)
        arrow(n + step, setup["entry"], n + 2 * step, setup["tp1"], "#39ff14", "-", 0.2 * sign)
        arrow(n + step, setup["entry"], n + 2 * step, setup["sl"] - sign * setup["risk"] * 0.4,
              BEAR, "--", -0.2 * sign)

    ax.axhline(price, color="#26a69a", linewidth=1)
    ax.text(right + 0.5, price, f" {price:.2f} ", color="#ffffff", va="center", fontsize=10,
            fontweight="bold", clip_on=False, bbox={"facecolor": "#26a69a", "edgecolor": "none"})
    ax.text(0.01, 0.985, f"XAUUSD, {name}\nTren {name}: {st['trend']}", transform=ax.transAxes,
            color="#ffffff", fontsize=13, fontweight="bold", va="top",
            bbox={"facecolor": BG, "edgecolor": "none", "alpha": 0.8})
    ax.set_title(f"◆ {title} | {datetime.now(WIB):%d/%m %H:%M} WIB ◆", color=GOLD, fontsize=13,
                 fontweight="bold")
    tick = max(n // 7, 1)
    ax.set_xticks(range(0, n, tick))
    stamp = "%d/%m %H:%M" if name != "M5" else "%H:%M"
    ax.set_xticklabels([t.astimezone(WIB).strftime(stamp) for t in df.index[::tick]])
    ax.set_xlim(-1, right)
    ax.set_ylim(lo, hi)
    ax.yaxis.tick_right()
    ax.tick_params(colors="#e8e8e8", labelsize=9)
    ax.grid(color="#3a3f4b", linewidth=0.6, linestyle="--", alpha=0.7)
    for spine in ax.spines.values():
        spine.set_color("#5a6070")
    path = os.path.join(BASE_DIR, f"chart_{name}.png")
    fig.savefig(path, dpi=150, bbox_inches="tight", facecolor=BG)
    plt.close(fig)
    return path


# ============================ PESAN =================================
LESSON = {
    "H4": "H4 itu peta besar. Melawan arahnya seperti berenang melawan arus: boleh, tapi ambil untung cepat.",
    "M30": "M30 itu tempat menunggu. Makin banyak alasan menumpuk di satu harga, makin layak ditunggu.",
    "M5": "M5 itu pemicu. Masuk setelah candle M5 tutup memantul dari area, bukan menebak di tengah jalan.",
    "DEKAT": "Menunggu di area bikin SL kecil. Mengejar harga di tengah jalan bikin SL jauh dan mahal.",
    "SENTUH": "Harga menyentuh area belum tentu memantul. Tunggu candle M5 tutup. Ekor panjang tanda ditolak.",
    "TEMBUS": "Area yang jebol biasanya ganti peran: lantai jadi atap. Tunggu harga balik mengetes, jangan kejar.",
    "KONFIRMASI": "Masuk itu kalau harga sudah menyentuh area LALU candle M5 tutup menolak (ekor panjang). SL taruh di balik ekor.",
    "BRIEFING": "Bikin rencana sebelum harga datang. Kalau harga tidak sampai ke area, tidak ikut trading juga keputusan bagus.",
}
ROLE = {"H4": "PETA ARAH BESAR", "M30": "AREA TUNGGU", "M5": "PEMICU MASUK"}
SESSION_TIPS = {
    "PAGI": "Pagi biasanya pelan dan harga cuma bolak-balik di kotak sempit. Catat batas atas dan bawahnya. "
            "Nanti sesi Eropa sering menyapu salah satu sisi dulu, baru berbalik.",
    "SIANG": "Eropa baru buka. 15 menit pertama sering menipu: SL disapu dulu baru harga jalan. Sabar tunggu candle tutup.",
    "MALAM": "Amerika buka dan berita AS keluar (sekitar 20.30 WIB). Ini jam paling liar. Jangan buka posisi baru "
             "menjelang berita.",
}


def energy_phrase(st):
    """Kondisi tenaga pasar dengan bahasa sehari-hari."""
    d, over, rsi_now = st["div"], st["over"], st["rsi"]
    if d:
        return ("tenaga naik mulai habis" if d["type"] == "BEARISH" else "tenaga turun mulai habis")
    if over == "NAIK":
        return "jenuh naik, sudah kejauhan lari"
    if over == "TURUN":
        return "jenuh turun, sudah kejauhan jatuh"
    if (st["trend"] == "NAIK" and rsi_now >= 55) or (st["trend"] == "TURUN" and rsi_now <= 45):
        return "masih kuat"
    return "biasa saja (netral)"


def tf_caption(data, info, name):
    """Caption ringkas: arah, tenaga, 1 Garis Sakti, 1 zona SnD, 1 kalimat peran."""
    st, price = info["st"][name], data["price"]
    out = [f"💠 <b>{name}: {ROLE[name]}</b> | Harga <b>{fmt(price)}</b>",
           f"📈 Arah: <b>{st['trend']}</b> | Candle terakhir: {pattern(st['df']).lower()}",
           f"⚡ Tenaga pasar: <b>{energy_phrase(st)}</b> (RSI {st['rsi']:.0f})"]
    lines = [l for l in st["lines"] if l["power"] != "LEMAH"] or st["lines"]
    if lines:
        l = min(lines, key=lambda x: abs(x["price"] - price))
        out.append(f"🟡 Garis Sakti terdekat: <b>{fmt(l['price'])}</b> ({l['power'].lower()}, "
                   f"{'di atas' if l['price'] > price else 'di bawah'} harga)")
    if st["zones"]:
        z = min(st["zones"], key=lambda x: abs((x["lo"] + x["hi"]) / 2 - price))
        out.append(f"{'🟩' if z['side'] == 'BUY' else '🟥'} Zona terdekat: {'beli' if z['side'] == 'BUY' else 'jual'} "
                   f"<b>{fmt(z['lo'])}-{fmt(z['hi'])}</b> ({'masih segar' if z['fresh'] else 'pernah dites'})")
    lean = {"NAIK": "lebih aman cari BUY", "TURUN": "lebih aman cari SELL"}.get(st["trend"], "belum ada arah jelas, hati-hati")
    sentence = {"H4": f"H4 = peta arah besar: arahnya {st['trend']}, {lean}.",
                "M30": "M30 = area tunggu: sabar tunggu harga sampai ke area, jangan dikejar.",
                "M5": "M5 = pemicu masuk: baru masuk kalau candle M5 tutup memantul dari area."}[name]
    out.append(f"🧭 {sentence}")
    return "\n".join(out)


def baby_label(label):
    """Alasan area dengan bahasa sehari-hari."""
    parts = label.split()
    if label == "SnD M5":
        return "zona kecil M5 ikut menumpuk di sini"
    if label.startswith("SnD "):
        tf = parts[1]
        if "FRESH" in label:
            text = f"zona {tf} yang masih segar (belum pernah disentuh lagi)"
        else:
            text = f"zona {tf} yang pernah dites (masih berlaku, tenaganya berkurang)"
        return text + (", sebelumnya sempat menembus puncak/lembah" if "BOS" in label else "")
    if label.startswith("Garis Sakti "):
        return f"Garis Sakti {parts[2]} ({parts[3].lower()}, harga sering berhenti di sini)"
    if label.startswith("Garis Tren"):
        return "garis miring tren M30"
    if label.startswith("Support"):
        return "lantai (support) M30 tempat harga pernah memantul"
    if label.startswith("Resisten"):
        return "atap (resisten) M30 tempat harga pernah ditolak"
    if label.startswith("Fibo "):
        return f"rasio emas Fibonacci {parts[1]} ({parts[2]})"
    return label


def baby_reasons(labels):
    return "; ".join(baby_label(l) for l in labels)


def energy_lines(s):
    """Status tenaga pasar untuk blok setup."""
    e, side = s.get("energy") or {}, s["side"]
    out = []
    if e.get("div_tf"):
        way = "turun" if side == "BUY" else "naik"
        out.append(f"⚡ <b>Tenaga Lawan Habis</b>: harga masih maksa {way} tapi tenaganya sudah habis "
                   f"(RSI Divergence {e['div_tf']}).")
    if e.get("fibo"):
        r, tf = e["fibo"]
        if e.get("golden"):
            out.append(f"🎯 <b>Area Pilihan</b>: Garis Sakti pas bertemu rasio emas Fibonacci {r} ({tf}). "
                       "Titik balik favorit.")
        else:
            out.append(f"🎯 Ada rasio emas Fibonacci {r} ({tf}) di area ini. Nilai tambah.")
    if e.get("ext_good"):
        tf, over = e["ext_good"]
        out.append(f"🧊 Harga sudah kejauhan {'jatuh' if over == 'TURUN' else 'lari'} ({tf} jenuh). "
                   "Pantulan wajar muncul di sini.")
    if e.get("ext_bad"):
        tf, over = e["ext_bad"]
        out.append(f"🔥 <b>Hati-hati</b>: harga sudah kejauhan {'lari naik' if over == 'NAIK' else 'jatuh'} "
                   f"({tf} jenuh). Jangan dikejar, bisa jebakan.")
    return out


def tag_energy(setup, info):
    """Tambahkan status tenaga pasar (RSI divergence, Fibonacci, jenuh) ke setup."""
    side = setup["side"]
    want = "BULLISH" if side == "BUY" else "BEARISH"
    e = {"div_tf": None, "ext_good": None, "ext_bad": None}
    for tf in ("M5", "M30"):
        d = info["st"][tf]["div"]
        if d and d["type"] == want and e["div_tf"] is None:
            e["div_tf"] = tf
    for tf in ("M5", "M30"):
        over = info["st"][tf]["over"]
        if over and not (e["ext_good"] or e["ext_bad"]):
            good = (side == "BUY" and over == "TURUN") or (side == "SELL" and over == "NAIK")
            e["ext_good" if good else "ext_bad"] = (tf, over)
    e["fibo"], e["golden"] = setup["area"].get("fibo"), bool(setup["area"].get("golden"))
    setup["energy"] = e
    return setup


def lot_line(dr, d1, d2):
    return (f"💰 0.01 lot ≈ rugi ${dr:.2f} jika SL kena | TP1 +${d1:.2f} | TP2 +${d2:.2f} "
            "(emas: 1 lot = 100 oz, cek di MT5 sebelum entry)\n"
            f"🧮 Rumus lot = uang yang siap rugi ÷ (SL dolar × 100). Contoh siap rugi $10 → lot {10 / (dr * 100):.2f}")


def price_line(s, info):
    """Harga sekarang, jam data, dan jarak ke area. Agar jelas entry itu menunggu, bukan masuk sekarang."""
    price = info.get("price")
    if price is None:
        return "📍 Harga sekarang: tidak tersedia"
    sign = 1 if s["side"] == "BUY" else -1
    dist = (price - s["entry"]) * sign
    asof = info.get("asof")
    clock = f"{asof.astimezone(WIB):%H:%M:%S} WIB" if asof else "-"
    if dist > 0.5:
        note = f"jarak ke area ${dist:.2f}. Harga BELUM sampai, tunggu, jangan dikejar"
    elif dist < -MAX_SL:
        note = f"harga sudah ${-dist:.2f} melewati area. JANGAN masuk, tunggu retest"
    else:
        note = "harga sedang di area, tunggu M5 tutup menolak"
    return f"📍 Harga sekarang <code>{fmt(price)}</code> (data {clock}): {note}"


def setup_block(s, title, info):
    area, side = s["area"], s["side"]
    d1, d2, dr = abs(s["tp1"] - s["entry"]), abs(s["tp2"] - s["entry"]), s["risk"]
    out = [f"<b>{title}</b>"]
    if counter_trend(info, side):
        out += ["🔴🔴🔴 <b>PERINGATAN: MELAWAN TREN BESAR</b> 🔴🔴🔴",
                f"Tren utama {info['trend']}. Target pendek saja, keluar penuh di TP1."]
    if s["narrow"]:
        out.append("⚠️ Ada area lawan sangat dekat: ruang profit sempit, sebaiknya LEWATI")
    out += ["🟨🟨🟨🟨🟨🟨🟨🟨🟨🟨",
            f"<blockquote>💎 <b>AREA FINAL ENTRY {side}</b> {'🟢' if side == 'BUY' else '🔴'}\n"
            f"💎 <b>{fmt(area['lo'])} — {fmt(area['hi'])}</b></blockquote>",
            "🟦🟦🟦🟦🟦🟦🟦🟦🟦🟦",
            price_line(s, info),
            f"🛑 SL: <code>{fmt(s['sl'])}</code> (${dr:.2f} = {dr * 1000:.0f} point)",
            f"✅ TP1: <code>{fmt(s['tp1'])}</code> (+${d1:.2f}, RR 1:{d1 / dr:.1f}, {s['tp1_src']}) → SL ke BEP",
            f"🚀 TP2: <code>{fmt(s['tp2'])}</code> (+${d2:.2f}, RR 1:{d2 / dr:.1f}, {s['tp2_src']})",
            f"🧱 Alasan area ({len(area['labels'])} alasan menumpuk): {esc(baby_reasons(area['labels']), 600)}",
            lot_line(dr, d1, d2)]
    out += energy_lines(s)
    if s.get("sl_inside"):
        out.append(f"⚠️ SL ${dr:.2f} lebih ketat dari ujung zona ({fmt(s['sl_inside'])}). Ekor candle bisa "
                   "menyentuh SL lalu berbalik. Masuk hanya jika M5 tutup menolak area.")
    return out


def history_block(h):
    out = [f"📊 <b>UJI RIWAYAT {h['days']} HARI</b> (entry M5 konfirmasi, TP1 vs SL, spread ${SPREAD})"]
    for key, label in (("all", "Semua sinyal"), ("trend", "Searah tren")):
        win, loss, r = h[key]
        total = win + loss
        if not total:
            out.append(f"{label}: belum ada contoh")
            continue
        out.append(f"{label}: {total}x | TP1 {win} | SL {loss} | {100 * win / total:.0f}% | "
                   f"{r:+.1f}R {'✅' if r > 0 else '⚠️ NEGATIF'}")
    if h["all"][2] <= 0:
        out.append("⚠️ Belakangan aturan ini merugi. Latihan demo dulu.")
    elif h["all"][0] + h["all"][1] < 30:
        out.append("⚠️ Sampel kecil, belum bisa jadi patokan")
    return out


def outlook(info, setup):
    buy, up = setup["side"] == "BUY", "naik" if setup["side"] == "BUY" else "turun"
    return ["🔮 <b>PERKIRAAN GERAK</b> (skenario, bukan kepastian)",
            f"1️⃣ Harga mengetes {fmt(setup['entry'])}, M5 menolak → {up} ke {fmt(setup['tp1'])} "
            f"lalu {fmt(setup['tp2'])}",
            f"2️⃣ M5 tembus {fmt(setup['area']['lo' if buy else 'hi'])} → area gagal, "
            f"jangan tahan posisi, tunggu retest untuk {'SELL' if buy else 'BUY'}"]


def ohlc_lines(data, count=5):
    """Candle M5 terakhir apa adanya, agar bisa dicocokkan satu per satu dengan MT5."""
    out = ["🧾 <b>5 candle M5 tutup terakhir (jam UTC)</b>"]
    for stamp, row in data["5m"].tail(count).iterrows():
        out.append(f"<code>{stamp:%H:%M} O{row['Open']:.2f} H{row['High']:.2f} "
                   f"L{row['Low']:.2f} C{row['Close']:.2f}</code>")
    return out


def register_signal(state, setup, kind):
    """Catat sinyal entry valid untuk dilacak hasilnya (TP1, TP2, atau SL)."""
    state.setdefault("open", []).append({
        "side": setup["side"], "entry": setup["entry"], "sl": setup["sl"], "tp1": setup["tp1"],
        "tp2": setup["tp2"], "risk": setup["risk"], "ts": setup["candle_ts"] + 300,
        "seen": 0, "stage": 0})
    state["open"] = state["open"][-30:]


def _book(state, day, result, r):
    stats = state.setdefault("stats", {})
    for box in (stats.setdefault("days", {}).setdefault(day, {}), stats.setdefault("total", {})):
        box["n"] = box.get("n", 0) + (result != "EXP")
        box["exp"] = box.get("exp", 0) + (result == "EXP")
        box["sl"] = box.get("sl", 0) + (result == "SL")
        box["tp1"] = box.get("tp1", 0) + (result in ("TP1", "TP2"))
        box["tp2"] = box.get("tp2", 0) + (result == "TP2")
        box["r"] = round(box.get("r", 0.0) + r, 2)
    for old in sorted(stats["days"])[:-30]:
        del stats["days"][old]


def result_text(t, result, r):
    d1, d2 = abs(t["tp1"] - t["entry"]), abs(t["tp2"] - t["entry"])
    head = {"SL": f"❌ SL kena: rugi ${t['risk']:,.2f}",
            "TP1": f"✅ TP1 tercapai: +${d1:,.2f} (keluar penuh di TP1)",
            "TP2": f"🏆 TP2 tercapai: +${d2:,.2f} (TP1 +${d1:,.2f})",
            "EXP": "⚪ Kedaluwarsa 6 jam, tidak kena TP maupun SL (tidak dihitung)"}[result]
    return (f"📒 <b>HASIL SINYAL {t['side']}</b> entry {fmt(t['entry'])} | SL {fmt(t['sl'])} | "
            f"TP1 {fmt(t['tp1'])}\n{head}\nHasil: {r:+.2f}R")


def settle(state, data, now):
    """Cocokkan sinyal terbuka dengan candle M5 yang sudah tutup. Jika TP dan SL kena di candle
    yang sama, dihitung SL (konservatif)."""
    keep, notes = [], []
    m5 = data["5m"]
    for t in state.get("open", []):
        sign = 1 if t["side"] == "BUY" else -1
        result = None
        for idx, row in m5[m5.index >= pd.Timestamp(t["ts"], unit="s", tz="UTC")].iterrows():
            stamp = idx.timestamp()
            if stamp <= t["seen"]:
                continue
            hi, lo = float(row["High"]), float(row["Low"])
            sl = t["sl"] if t["stage"] == 0 else t["entry"]
            hit_sl = lo <= sl if sign > 0 else hi >= sl
            hit1 = hi >= t["tp1"] if sign > 0 else lo <= t["tp1"]
            hit2 = hi >= t["tp2"] if sign > 0 else lo <= t["tp2"]
            if t["stage"] == 0:
                if hit_sl:
                    result = "SL"
                elif hit1:
                    t["stage"] = 1
                    result = "TP2" if hit2 else None
            elif hit_sl:
                result = "TP1"                       # TP1 sudah kena, lalu kembali ke BEP
            elif hit2:
                result = "TP2"
            t["seen"] = stamp
            if result:
                break
        if result is None and now.timestamp() - t["ts"] > 6 * 3600:
            result = "TP1" if t["stage"] else "EXP"
        if result is None:
            keep.append(t)
            continue
        cost = SPREAD / t["risk"]
        d1 = abs(t["tp1"] - t["entry"])
        r = 0.0 if result == "EXP" else (-1 - cost if result == "SL" else d1 / t["risk"] - cost)
        _book(state, f"{now.astimezone(WIB):%Y-%m-%d}", result, r)
        note_streak(state, result, now)
        notes.append(result_text(t, result, r))
    state["open"] = keep
    return notes


def recap_text(state, day):
    stats = state.get("stats", {})
    today, total = stats.get("days", {}).get(day, {}), stats.get("total", {})

    def line(label, box):
        n = box.get("n", 0)
        if not n:
            return f"{label}: belum ada sinyal yang selesai"
        return (f"{label}: {n} sinyal | TP1 {box.get('tp1', 0)} (TP2 {box.get('tp2', 0)}) | "
                f"SL {box.get('sl', 0)} | {100 * box.get('tp1', 0) / n:.0f}% | {box.get('r', 0):+.1f}R")

    out = [f"📊 <b>REKAP HARIAN {BOT_NAME}</b> ({day})", line("Hari ini", today),
           line("Sejak bot jalan", total)]
    if today.get("exp"):
        out.append(f"⚪ {today['exp']} sinyal kedaluwarsa (tidak dihitung)")
    if state.get("open"):
        out.append(f"⏳ Masih terbuka: {len(state['open'])} sinyal")
    out.append("R = hasil jika keluar penuh di TP1, sudah dipotong spread.")
    if total.get("n", 0) and total.get("r", 0) < 0:
        out.append("⚠️ Total masih negatif. Lanjutkan di akun demo.")
    return "\n".join(out)


def build_message(kind, data, info, setup, events_news, history, ai, session):
    titles = {"DEKAT": "⏳ BERSIAP: HARGA MENDEKATI AREA",
              "SENTUH": "⚡ HARGA MENYENTUH AREA (M5 belum tutup)",
              "KONFIRMASI": "✅ M5 TUTUP MENOLAK AREA: ENTRY VALID SEKARANG",
              "TEMBUS": "🚨 BANTING SETIR: AREA DITEMBUS",
              "BRIEFING": f"📋 BRIEFING {session or 'MANUAL'}"}
    day, day_trend = daily_pattern(info["daily"])
    out = [f"💎 <b>{BOT_NAME} | {MARKET_TITLE}</b>",
           f"🕒 {datetime.now(WIB):%d-%m-%Y %H:%M} WIB | Harga <b>{fmt(data['price'])}</b>",
           f"<b>{titles[kind]}</b>",
           f"📅 Daily kemarin: <b>{day}</b> | Tren Daily {day_trend}",
           "📈 " + " | ".join(f"{k} <b>{v['trend']}</b>" for k, v in info["st"].items()),
           f"📡 {DATA_SOURCE}" + (" ✅ cocok pembanding" if data["verified"] else " ⚠️ belum diverifikasi")]
    if BROKER_OFFSET:
        out.append(f"🔧 Selisih broker {BROKER_OFFSET:+.2f} sudah dihitung")
    out += guard_lines(info, kind)
    out += ohlc_lines(data)
    out.append("")
    if kind == "BRIEFING":
        if not info["plans"]:
            out.append("▫️ Belum ada area scalping dekat harga. Tunggu, jangan dipaksakan.")
        for side in ("BUY", "SELL"):
            if side in info["plans"]:
                out += setup_block(info["plans"][side], f"RENCANA {side}", info) + [""]
        if info["plans"]:
            near = min(info["plans"].values(), key=lambda s: abs(s["entry"] - data["price"]))
            out += outlook(info, near)
    else:
        label = {"TEMBUS": "ENTRY SAAT RETEST", "KONFIRMASI": "ENTRY SEKARANG"}.get(kind, "RENCANA (belum entry)")
        out += setup_block(setup, label, info)
        if setup.get("momentum") and kind in ("DEKAT", "SENTUH"):
            out.append("⚠️ Harga datang dengan dorongan kuat. Jangan entry sebelum M5 tutup menolak.")
        if kind == "TEMBUS" and (setup.get("energy") or {}).get("ext_bad"):
            out.append("⚠️ <b>Tembusan ini bisa PALSU</b>: harga sudah kejauhan jalan dan tenaganya jenuh. "
                       "Jangan banting setir sebelum M5 tutup di luar area dan harga kembali mengetes.")
        if kind == "SENTUH":
            out.append("⏳ Tunggu M5 tutup. Jika menolak area, pesan ✅ KONFIRMASI menyusul.")
        if kind == "KONFIRMASI":
            out.append(f"📍 Entry = harga tutup M5 {fmt(setup['entry'])}. SL di balik ekor candle.")
            out += checklist(setup, info, data)
        out += [f"⏱ Cek harga Exness sekarang. Jika sudah lari lebih dari {LATE_MOVE} dari entry, LEWATI.", ""]
        out += outlook(info, setup)
    out += [""] + history_block(history)
    out += ["", f"🎓 <b>PELAJARAN</b>: {LESSON[kind]}"]
    if ai:
        out.append(f"🤖 {esc(ai, 500)}")
    today = datetime.now(WIB).date()
    red = [e for e in events_news[0] if e["time"].date() == today]
    out += ["", "🗞 <b>Berita merah USD hari ini</b>"]
    if not events_news[1]:
        out.append("⚠️ Jadwal gagal diambil, cek manual")
    else:
        out += [f"🔴 {e['time']:%H:%M} {esc(e['title'], 60)}" for e in red] or ["✅ Tidak ada"]
    out += ["", "🛑 1 posisi saja. Tanpa averaging. Risiko 1-2%. Sinyal bukan jaminan profit."]
    return "\n".join(out)


def ask_gemini(data, info, kind, setup):
    facts = {"jenis": kind, "harga": round(data["price"], 2),
             "tren": {k: v["trend"] for k, v in info["st"].items()},
             "tenaga_m30": energy_phrase(info["st"]["M30"]), "tenaga_m5": energy_phrase(info["st"]["M5"]),
             "pola_m5": pattern(info["st"]["M5"]["df"]), "pola_m30": pattern(info["st"]["M30"]["df"]),
             "kondisi_pasar": [r["code"] for r in info.get("guard", (0, []))[1]]}
    if setup:
        e = setup.get("energy") or {}
        facts["setup"] = {"arah": setup["side"], "jumlah_alasan_area": len(setup["area"]["labels"]),
                          "melawan_tren": counter_trend(info, setup["side"]),
                          "tenaga_lawan_habis": bool(e.get("div_tf")), "ada_fibonacci": bool(e.get("fibo")),
                          "harga_jenuh_searah_entry": bool(e.get("ext_bad"))}
    prompt = (f"Kamu teman yang jago trading {MARKET_TITLE.split()[0]} dan sedang mengajari pemula. "
              "Jelaskan dalam maksimal 3 kalimat pendek, pakai bahasa sehari-hari yang paling sederhana "
              "seperti ngobrol dengan teman. Hindari istilah rumit. Katakan apa yang sedang dilakukan pasar, "
              "lalu apa yang harus ditunggu di candle M5 berikutnya. Jika kondisi_pasar tidak kosong, ingatkan "
              "singkat untuk berhati-hati. Jangan sebut angka harga dan jangan janjikan profit. "
              f"DATA: {json.dumps(facts, default=str)}")
    body = {"contents": [{"parts": [{"text": prompt}]}]}
    for model in GEMINI_MODELS:
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        for n, key in enumerate(GEMINI_KEYS, 1):
            try:
                res = requests.post(url, json=body, headers={"x-goog-api-key": key}, timeout=30)
                if res.status_code == 200:
                    parts = res.json()["candidates"][0]["content"]["parts"]
                    out = "".join(p.get("text", "") for p in parts).strip()
                    if out:
                        log("INFO", f"Gemini OK: {model} key {n}")
                        return out.replace("*", "")
                log("WARN", f"Gemini {model} key {n}: HTTP {res.status_code}")
            except (requests.RequestException, ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
                log("WARN", f"Gemini {model} key {n}: {exc}")
    return None


def chartimg(setup, key):
    """Gambar TradingView OANDA:XAUUSD M5. Paket gratis: maks 3 garis."""
    body = {"symbol": "OANDA:XAUUSD", "interval": "5m", "theme": "dark",
            "timezone": "Asia/Jakarta", "width": 800, "height": 600}
    if setup:
        body["drawings"] = [
            {"name": "Horizontal Line", "input": {"price": round(setup[k] - BROKER_OFFSET, 2)},
             "override": {"lineColor": color, "lineWidth": 2}}
            for k, color in (("entry", "rgb(255,196,0)"), ("sl", "rgb(255,61,95)"),
                             ("tp1", "rgb(0,230,140)"))]
    res = requests.post("https://api.chart-img.com/v2/tradingview/advanced-chart",
                        json=body, headers={"x-api-key": key}, timeout=60)
    if res.status_code == 200 and res.headers.get("content-type", "").startswith("image"):
        return res.content
    raise ValueError(f"HTTP {res.status_code} {res.text[:150]}")


def tradingview_image(setup, path=os.path.join(BASE_DIR, "tradingview.png")):
    for n, key in enumerate(CHARTIMG_KEYS, 1):
        try:
            content = chartimg(setup, key)
            with open(path, "wb") as fh:
                fh.write(content)
            log("INFO", f"Chart-IMG OK key {n}")
            return path
        except (requests.RequestException, ValueError, OSError) as exc:
            log("WARN", f"Chart-IMG key {n}: {exc}")
        time.sleep(1.2)
    return None


def telegram(method, data, photo=None):
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/{method}"
    for attempt in range(1, 4):
        try:
            if photo:
                with open(photo, "rb") as fh:
                    res = requests.post(url, data=data, files={"photo": fh}, timeout=60)
            else:
                res = requests.post(url, data=data, timeout=30)
            if res.status_code == 200:
                log("INFO", f"Telegram {method} OK")
                return True
            log("WARN", f"Telegram {method} HTTP {res.status_code}: {res.text[:200]}")
            if res.status_code == 400 and "parse_mode" in data:
                data = {k: v for k, v in data.items() if k != "parse_mode"}
                for field in ("text", "caption"):
                    if field in data:
                        data[field] = html.unescape(re.sub(r"<[^>]+>", "", data[field]))
                continue
            time.sleep(5)
        except (requests.RequestException, OSError) as exc:
            log("WARN", f"Telegram percobaan {attempt}: {exc}")
            time.sleep(3)
    return False


def get_news():
    try:
        res = requests.get(NEWS_URL, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
        res.raise_for_status()
        out = [{"time": datetime.fromisoformat(i["date"]).astimezone(WIB), "title": i.get("title", "-")}
               for i in res.json() if i.get("country") == "USD" and i.get("impact") == "High"]
        log("INFO", f"Berita OK: {len(out)} berita merah minggu ini")
        return sorted(out, key=lambda e: e["time"]), True
    except (requests.RequestException, ValueError, KeyError, TypeError, AttributeError) as exc:
        log("WARN", f"Berita gagal: {exc}")
        return [], False


# ============================ UTAMA ==================================
def send_text(text):
    """Telegram maksimal 4096 karakter, jadi dipecah per baris."""
    chunk, ok = "", True
    for line in text.split("\n") + [None]:
        if line is None or (len(chunk) + len(line) > 3900 and "<blockquote>" not in chunk.split("</blockquote>")[-1]):
            ok = telegram("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": chunk, "parse_mode": "HTML"}) and ok
            chunk = ""
        if line is not None:
            chunk += line + "\n"
    return ok


def tv_allowed(kind):
    """Kuota Chart-IMG terbatas: gambar TradingView hanya untuk briefing dan entry valid."""
    return kind in ("BRIEFING", "KONFIRMASI")


def send_alert(kind, data, info, setup, news, history, session):
    chart_setup = setup or min(info["plans"].values(), default=None,
                               key=lambda s: abs(s["entry"] - data["price"]))
    title = {"BRIEFING": "BRIEFING", "DEKAT": "BERSIAP", "SENTUH": "SENTUH AREA",
             "KONFIRMASI": "ENTRY VALID", "TEMBUS": "BANTING SETIR"}[kind]
    names = ("H4", "M30", "M5") if kind == "BRIEFING" else ("M30", "M5")
    for name in names:                        # urutan wajib: besar ke kecil
        caption = tf_caption(data, info, name)
        try:
            path = draw_chart(data, info, chart_setup, title, name)
            sent = telegram("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "caption": caption,
                                          "parse_mode": "HTML"}, path)
        except Exception as exc:              # gambar gagal, deskripsi tetap dikirim
            log("ERROR", f"Gambar {name} gagal: {exc}")
            traceback.print_exc()
            sent = False
        if not sent:
            send_text(caption)
        time.sleep(1)
    tv = tradingview_image(chart_setup) if tv_allowed(kind) else None
    if tv:
        note = f"📺 TradingView {TV_SYMBOL} (pembanding harga)"
        if chart_setup:
            note += f" | garis Entry, SL, TP1 {chart_setup['side']}"
        telegram("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "caption": note}, tv)
    ai = ask_gemini(data, info, kind, chart_setup) if kind != "DEKAT" else None
    return send_text(build_message(kind, data, info, setup, news, history, ai, session))


def cached_news(state, now):
    """Kalender dibatasi aksesnya, jadi disimpan 1 jam."""
    box = state.get("news") or {}
    if now.timestamp() - box.get("ts", 0) < 3600:
        return ([{"time": datetime.fromisoformat(t).astimezone(WIB), "title": n}
                 for t, n in box.get("items", [])], True)
    events, ok = get_news()
    if ok:
        state["news"] = {"ts": now.timestamp(),
                         "items": [[e["time"].isoformat(), e["title"]] for e in events]}
        save_state(state)
    return events, ok


def filter_events(events, data):
    return events


# ============================ PENJAGA PASAR ==========================
NEWS_BEFORE, NEWS_AFTER = 30, 20          # menit sebelum / sesudah berita merah USD
SPIKE_HOLD, SPIKE_CAUTION, SPIKE_CLEAR = 2.5, 1.8, 1.9
QUIET_HOLD, QUIET_CAUTION, QUIET_CLEAR = 0.40, 0.55, 0.50
NEWS_NOTES = (("CPI", "data inflasi AS"), ("PPI", "data harga produsen AS"),
              ("NON-FARM", "data lapangan kerja AS (paling liar)"), ("NFP", "data lapangan kerja AS (paling liar)"),
              ("FOMC", "keputusan bunga bank sentral AS"), ("FEDERAL FUNDS", "keputusan bunga bank sentral AS"),
              ("POWELL", "pidato ketua bank sentral AS"), ("FED ", "omongan pejabat bank sentral AS"),
              ("JOBLESS", "data klaim pengangguran AS"), ("UNEMPLOYMENT", "data pengangguran AS"),
              ("GDP", "data pertumbuhan ekonomi AS"), ("ISM", "data aktivitas pabrik/jasa AS"),
              ("PMI", "data aktivitas bisnis AS"), ("RETAIL", "data belanja warga AS"),
              ("PCE", "data inflasi favorit bank sentral AS"), ("ADP", "data tenaga kerja swasta AS"))


def news_note(title):
    up = title.upper()
    return next((note for key, note in NEWS_NOTES if key in up), "data penting AS")


def note_streak(state, result, now):
    """Hitung SL beruntun dari hasil sinyal. TP memutus rentetan."""
    if result == "EXP":
        return
    box = state.setdefault("streak", {"n": 0, "ts": 0})
    if result == "SL":
        box["n"] = box.get("n", 0) + 1
        box["ts"] = now.timestamp()
    else:
        box["n"], box["ts"] = 0, now.timestamp()


def time_guard(now):
    """Jam rawan emas (waktu New York): jeda harian, pembukaan pasar, penutupan Jumat, pembukaan London/NY."""
    out = []
    ny, lon = now.astimezone(NY), now.astimezone(LONDON)
    minute = ny.hour * 60 + ny.minute

    def until(h, m):
        return ny.replace(hour=h, minute=m, second=0, microsecond=0)

    if ny.weekday() < 5 and 990 <= minute < 1020:
        out.append({"code": "TIME", "level": 2, "until": until(18, 30),
                    "text": "🕓 Menjelang jeda harian broker: selisih harga beli-jual melebar dan harga sering loncat tanpa alasan.",
                    "tip": "Jangan buka posisi baru. Tunggu pasar buka lagi dan tenang."})
    elif ny.weekday() in (6, 0, 1, 2, 3) and 1080 <= minute < 1110:
        out.append({"code": "TIME", "level": 2, "until": until(18, 30),
                    "text": "🔔 Pasar baru buka setelah jeda: selisih harga beli-jual masih lebar dan harga belum stabil.",
                    "tip": "Tunggu 30 menit pertama lewat."})
    elif ny.weekday() == 4 and 900 <= minute < 990:
        out.append({"code": "TIME", "level": 1, "until": until(16, 30),
                    "text": "📅 Jumat sore menjelang tutup pekan: banyak orang menutup posisi, harga sering acak.",
                    "tip": "Ambil TP1 saja dan jangan bawa posisi ke akhir pekan."})
    if lon.weekday() < 5 and lon.hour == 8 and lon.minute < 15:
        out.append({"code": "TIME", "level": 1, "until": lon.replace(minute=15, second=0, microsecond=0),
                    "text": "🇬🇧 15 menit pertama London buka: sering ada jebakan, SL disapu dulu baru harga jalan.",
                    "tip": "Tunggu candle M5 tutup jelas menolak area."})
    if ny.weekday() < 5 and minute // 15 == 9 * 4 + 2:
        out.append({"code": "TIME", "level": 1, "until": until(9, 45),
                    "text": "🇺🇸 Bursa saham Amerika baru buka (09.30 New York): harga sering menyapu dulu.",
                    "tip": "Tunggu 15 menit pertama lewat."})
    return out


def extra_guard(data):
    return []


def market_guard(data, info, state, now, news):
    """Nilai kondisi pasar. Level 0 aman, 1 hati-hati, 2 JANGAN ENTRY.
    Tiap alasan: {code, level, text, tip, until}."""
    reasons = []
    g = state.get("guard") or {}
    active = g.get("active", [])
    for e in news[0]:
        minutes = (e["time"] - now).total_seconds() / 60
        if -NEWS_AFTER <= minutes <= NEWS_BEFORE:
            when = "sebentar lagi" if minutes > 0 else "baru saja keluar"
            reasons.append({
                "code": "NEWS", "level": 2, "until": e["time"] + timedelta(minutes=NEWS_AFTER),
                "text": f"🗞 Berita merah USD {when}: <b>{esc(e['title'], 50)}</b> ({news_note(e['title'])}) "
                        f"jam {e['time']:%H:%M} WIB. Harga bisa loncat liar dan SL gampang kena.",
                "tip": "Jangan buka posisi baru. Kalau sudah punya posisi, geser SL ke titik impas."})
    if not data["verified"]:
        reasons.append({"code": "DATA", "level": 2, "until": None,
                        "text": "📡 Harga belum bisa dicocokkan dengan sumber pembanding, jadi tidak aman dipakai.",
                        "tip": "Tunggu sampai bot memastikan harganya cocok."})
    m5 = data["5m"]
    span = (m5["High"] - m5["Low"]).astype(float)
    base = float(span.tail(288).mean())
    if base > 0:
        recent = float(span.tail(3).mean()) / base
        live = data["live"].tail(1)
        live_x = float(live["High"].iloc[0] - live["Low"].iloc[0]) / base if len(live) else 0.0
        extreme = max(float(span.tail(2).max()) / base, live_x)
        calm = float(span.tail(12).mean()) / base
        info["vol"] = {"recent": recent, "calm": calm}
        hold_at = SPIKE_CLEAR if "SPIKE" in active else SPIKE_HOLD
        if recent >= hold_at or extreme >= 4.0:
            reasons.append({"code": "SPIKE", "level": 2, "until": None,
                            "text": f"🌪 Harga lagi ngamuk: gerakan 5 menit terakhir {max(recent, extreme / 2):.1f}x "
                                    "lebih besar dari biasanya.",
                            "tip": "Tunggu harga tenang, minimal 2-3 candle M5 normal."})
        elif recent >= SPIKE_CAUTION:
            reasons.append({"code": "SPIKE", "level": 1, "until": None,
                            "text": f"🌊 Gerakan harga mulai kencang ({recent:.1f}x dari biasanya).",
                            "tip": "SL gampang tersapu. Pakai lot lebih kecil."})
        hold_quiet = QUIET_CLEAR if "QUIET" in active else QUIET_HOLD
        if calm < hold_quiet:
            reasons.append({"code": "QUIET", "level": 2, "until": None,
                            "text": f"😴 Pasar lagi sepi: gerakannya cuma {calm:.1f}x dari biasanya. "
                                    "Harga cuma goyang-goyang, sinyal sering palsu.",
                            "tip": "Tunggu harga mulai bergerak lagi."})
        elif calm < QUIET_CAUTION:
            reasons.append({"code": "QUIET", "level": 1, "until": None,
                            "text": f"🥱 Pasar agak sepi ({calm:.1f}x dari biasanya). Tenaga pantulan bisa kecil.",
                            "tip": "Target TP1 saja, jangan serakah."})
    streak = state.get("streak") or {}
    since = now.timestamp() - streak.get("ts", 0)
    if streak.get("n", 0) >= 2 and since < 3 * 3600:
        until = datetime.fromtimestamp(streak["ts"] + 3 * 3600, timezone.utc)
        if streak["n"] >= 3:
            reasons.append({"code": "STREAK", "level": 2, "until": until,
                            "text": f"🧠 Sudah {streak['n']} kali SL beruntun. Emosi mulai ikut main, keputusan jadi buruk.",
                            "tip": "Berhenti dulu, istirahat. Jangan balas dendam ke pasar."})
        else:
            reasons.append({"code": "STREAK", "level": 1, "until": until,
                            "text": "🧠 2 kali SL beruntun. Hati-hati, jangan entry asal karena ingin balik modal.",
                            "tip": "Masuk hanya kalau semua centang di daftar cek terpenuhi."})
    reasons += time_guard(now) + extra_guard(data)
    level = max((r["level"] for r in reasons), default=0)
    return level, reasons


def hold_text(reasons, data, now):
    holds = [r for r in reasons if r["level"] >= 2]
    out = ["⛔⛔ <b>JANGAN ENTRY DULU</b> ⛔⛔",
           f"💎 {BOT_NAME} | 🕒 {now.astimezone(WIB):%H:%M} WIB | Harga <b>{fmt(data['price'])}</b>",
           "Kenapa:"]
    out += [f"• {r['text']}" for r in holds]
    ends = [r["until"] for r in holds if r["until"]]
    out.append(f"⏳ Perkiraan aman lagi: sekitar <b>{max(ends).astimezone(WIB):%H:%M} WIB</b>" if ends
               else "⏳ Saya kabari lagi kalau kondisinya sudah normal.")
    out.append("🛡 Yang aman dilakukan: " + " ".join(dict.fromkeys(r["tip"] for r in holds)))
    out.append("🎓 Pelajaran: menolak entry di jam jelek juga bagian dari strategi. Modal yang utuh bikin kamu bisa "
               "ikut peluang bagus berikutnya.")
    return "\n".join(out)


def guard_notify(state, data, level, reasons, now):
    """Kirim peringatan JANGAN ENTRY paling sering 1x per jam, dan 1 kabar saat kondisi normal lagi."""
    g = state.setdefault("guard", {})
    ts = now.timestamp()
    holds = [r for r in reasons if r["level"] >= 2]
    seen = g.setdefault("since", {})
    for code in list(seen):
        if code not in {r["code"] for r in holds}:
            del seen[code]
    for r in holds:
        seen.setdefault(r["code"], ts)
    ready = [r for r in holds if r["code"] != "DATA" or ts - seen["DATA"] >= 600]   # gangguan data sesaat tidak diumumkan
    if ready:
        fresh = {r["code"] for r in ready} - set(g.get("codes", []))
        if (not g.get("hold") or fresh) and ts - g.get("sent_ts", 0) >= 3600:
            if send_text(hold_text(ready, data, now)):
                g.update(hold=True, sent_ts=ts, codes=sorted(r["code"] for r in ready))
    elif not holds and g.get("hold"):
        if ts - g.get("res_ts", 0) >= 900 and send_text(
                f"✅ <b>Kondisi pasar sudah lebih tenang</b> | {BOT_NAME} | Harga <b>{fmt(data['price'])}</b>\n"
                "Boleh mulai cari setup lagi. Tetap tunggu M5 tutup menolak area dulu."):
            g.update(res_ts=ts)
        g.update(hold=False, codes=[])
    g["active"] = sorted({r["code"] for r in reasons})


def guard_lines(info, kind):
    """Blok kondisi pasar di awal pesan."""
    level, reasons = info.get("guard", (0, []))
    out = []
    if level >= 2:
        out += ["⛔ <b>PASAR TIDAK BERSAHABAT: JANGAN ENTRY DULU</b>"] + [f"• {r['text']}" for r in reasons if r["level"] >= 2]
    elif level == 1:
        out += ["⚠️ <b>HATI-HATI</b>, kondisi pasar kurang bagus:"] + [f"• {r['text']}" for r in reasons if r["level"] == 1]
        out.append("Kalau tetap masuk: lot lebih kecil, tunggu M5 tutup menolak area, ambil TP1 saja.")
    elif kind == "BRIEFING":
        out.append("✅ Kondisi pasar normal: tidak ada berita merah dekat dan gerakan harga wajar.")
    if kind == "BRIEFING":
        out.append(f"⚡ Tenaga pasar | M30: <b>{energy_phrase(info['st']['M30'])}</b> | M5: <b>{energy_phrase(info['st']['M5'])}</b>")
        vol = info.get("vol")
        if vol:
            out.append(f"🌡 Gerakan harga sekarang {vol['recent']:.1f}x dari biasanya (1.0x = normal)")
        tip = next((v for k, v in SESSION_TIPS.items() if k in (info.get("session_key") or "")), None)
        if tip:
            out.append(f"🧭 Tips sesi: {tip}")
    return out


def checklist(setup, info, data):
    """Daftar cek sebelum klik entry."""
    level, reasons = info.get("guard", (0, []))
    codes = {r["code"] for r in reasons if r["level"] >= 1}
    e = setup.get("energy") or {}
    area = setup["area"]
    rows = [(not counter_trend(info, setup["side"]), "Searah tren besar"),
            (area["score"] >= 3, f"Area kuat (skor {area['score']}, {len(area['labels'])} alasan menumpuk)"),
            ("NEWS" not in codes, "Tidak ada berita merah dekat"),
            (not codes & {"SPIKE", "QUIET", "SEPI"}, "Gerakan harga normal (tidak ngamuk, tidak sepi)"),
            (not e.get("ext_bad"), "Harga belum kejauhan lari")]
    out = ["✔️ <b>CEK SEBELUM KLIK ENTRY</b>"] + [f"{'✅' if ok else '❌'} {text}" for ok, text in rows]
    out.append("✅ Candle M5 sudah tutup menolak area")
    if e.get("div_tf"):
        out.append("➕ Bonus: tenaga lawan habis (RSI Divergence)")
    if any(not ok for ok, _ in rows):
        out.append("Ada ❌: lot lebih kecil atau lewati saja.")
    return out


def cycle(state, now, manual=False):
    """Satu putaran: ambil harga, analisa, kirim briefing atau sinyal bila ada momen."""
    news = cached_news(state, now)
    data = load_market(now)
    info = analyze(data)

    for note in settle(state, data, now):
        send_text(note)
    level, reasons = market_guard(data, info, state, now, news)
    info["guard"] = (level, reasons)
    day = f"{now.astimezone(WIB):%Y-%m-%d}"
    if now.astimezone(WIB).hour >= 23 and state.get("recap") != day:
        if send_text(recap_text(state, day)):
            state["recap"] = day
    guard_notify(state, data, level, reasons, now)
    queue = []
    key, session = session_now(now)
    info["session_key"] = key
    stamp = f"{now.astimezone(WIB):%Y-%m-%d}-{key}"
    if manual or (key and state.get("briefing") != stamp):
        queue.append(("BRIEFING", None))
    if level >= 2:
        log("SKIP", "Sinyal entry ditahan: " + "; ".join(r["code"] for r in reasons if r["level"] >= 2))
    else:
        queue += filter_events(decide(info, state, now), data)[:2]
    if not queue:
        save_state(state)
        return 0

    if HIST["val"] is None or time.time() - HIST["ts"] > 3600:
        HIST.update(val=replay(data), ts=time.time())
        log("INFO", f"Uji riwayat: {HIST['val']}")
    ok = True
    for kind, setup in queue:
        if not send_alert(kind, data, info, setup, news, HIST["val"], session):
            ok = False
            continue
        if kind == "BRIEFING":
            if key:
                state["briefing"] = stamp
        else:
            if kind == "KONFIRMASI":
                register_signal(state, setup, kind)
            state.setdefault("sent", []).append({"kind": kind, "side": setup["side"], "ts": now.timestamp(),
                                                 "level": setup["area"]["level"]})
    state["sent"] = state.get("sent", [])[-60:]
    save_state(state)
    return 0 if ok else 1


def run_cycle(manual):
    now = datetime.now(timezone.utc)
    log("INFO", f"{BOT_NAME} cek pasar ({'manual' if manual else 'otomatis'})")
    if not manual and not is_active(now):
        log("SKIP", "Di luar jadwal pasar")
        return 0
    return cycle(load_state(), now, manual)


def soon_active(now):
    return any(is_active(now + timedelta(minutes=30 * k)) for k in range(7))


def run_loop():
    """Terus memantau sampai LOOP_MINUTES habis, lalu GitHub menyambung dengan run berikutnya."""
    end = time.time() + LOOP_MIN * 60
    flag = os.path.join(os.path.dirname(STATE_FILE), "continue")
    try:
        os.remove(flag)
    except OSError:
        pass
    state = load_state()
    start = datetime.now(timezone.utc)
    if not soon_active(start):
        log("SKIP", "Pasar belum buka, tidak perlu memantau")
        return 0
    log("INFO", f"Mode pantau: cek tiap {poll_interval():.0f} detik selama {LOOP_MIN:.0f} menit")
    if start.timestamp() - state.get("alive", 0) > 3 * 3600 and is_active(start):
        if telegram("sendMessage", {"chat_id": TELEGRAM_CHAT_ID,
                                    "text": f"🟢 {BOT_NAME} aktif memantau {MARKET_TITLE.split()[0]}."}):
            state["alive"] = start.timestamp()
            save_state(state)
    while time.time() < end - 30:
        began, now = time.time(), datetime.now(timezone.utc)
        if is_active(now):
            try:
                cycle(state, now)
            except Exception as err:          # satu kegagalan tidak boleh menghentikan pemantauan
                report_error(err, state)
                traceback.print_exc()
        elif not soon_active(now):
            log("SKIP", "Pasar tutup, pemantauan selesai")
            return 0
        time.sleep(max(5.0, poll_interval() - (time.time() - began)))
    if soon_active(datetime.now(timezone.utc)):
        os.makedirs(os.path.dirname(flag), exist_ok=True)
        with open(flag, "w", encoding="utf-8") as fh:
            fh.write("lanjut")
    return 0


def check():
    """Tes tiap koneksi. Tidak mengirim sinyal."""
    results = []
    for name, value in (("TELEGRAM_BOT_TOKEN", TELEGRAM_TOKEN), ("TELEGRAM_CHAT_ID", TELEGRAM_CHAT_ID),
                        ("GEMINI_KEY_1", GEMINI_KEYS[:1]), ("CHARTIMG_KEY_1", CHARTIMG_KEYS[:1]),
                        ("TWELVEDATA_API_KEY", TWELVEDATA_KEYS[:1])):
        if not value:
            results.append(f"❌ Secret {name} belum diisi di GitHub (Settings > Secrets)")
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        print("\n".join(results), flush=True)
        return 1

    def test(name, action):
        try:
            results.append(f"✅ {name}: {action()}")
        except Exception as exc:          # tes diagnostik: semua kegagalan dilaporkan
            results.append(f"❌ {name}: {mask(exc)[:160]}")
        print(results[-1], flush=True)

    def candle():
        df = fetch_candles("5m", 300)
        return f"close {df['Close'].iloc[-1]:.2f} pukul {df.index[-1].tz_convert(WIB):%d/%m %H:%M} WIB"

    def reference():
        price = get_reference()
        if not price:
            raise ValueError("tidak ada harga")
        return f"{price:.2f}"

    def gemini(key):
        last = "gagal"
        for model in GEMINI_MODELS:
            res = requests.post(
                f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent",
                json={"contents": [{"parts": [{"text": "Balas: OK"}]}]},
                headers={"x-goog-api-key": key}, timeout=30)
            if res.status_code == 200:
                return model
            last = f"HTTP {res.status_code}"
        raise ValueError(last)

    test("Twelve Data XAU/USD", candle)
    test("Harga pembanding", reference)
    for n, key in enumerate(CHARTIMG_KEYS, 1):
        test(f"Chart-IMG key {n}", lambda: f"gambar {len(chartimg(None, key)) // 1024} KB")
        time.sleep(1.2)
    for n, key in enumerate(GEMINI_KEYS, 1):
        test(f"Gemini key {n}", lambda: gemini(key))
    results.append(f"ℹ️ Kalibrasi: BROKER_PRICE_OFFSET sekarang {BROKER_OFFSET:+.2f}. Rumus: harga MT5 XAUUSDm dikurangi "
                   "harga bot pada detik yang sama. Isi hasilnya di baris BROKER_PRICE_OFFSET paling atas file.")
    text = "🔧 HASIL CEK " + BOT_NAME + "\n" + "\n".join(results)
    sent = telegram("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": text})
    print("✅ Telegram terkirim" if sent else "❌ Telegram gagal", flush=True)
    return 0 if sent and results[0].startswith("✅") else 1


def report_error(err, state=None):
    """Lapor ke Telegram maksimal sekali per jam agar tidak membanjiri."""
    log("ERROR", f"{type(err).__name__}: {err}")
    state = load_state() if state is None else state
    if time.time() - state.get("error_ts", 0) < 3600:
        return
    if telegram("sendMessage", {"chat_id": TELEGRAM_CHAT_ID,
                                "text": f"🛑 {BOT_NAME}: TIDAK ADA SINYAL. {mask(err)[:400]}"}):
        state["error_ts"] = time.time()
        save_state(state)


class _Ping(BaseHTTPRequestHandler):
    """Jawaban 200 untuk ping UptimeRobot / Render ke / atau /health."""

    def _reply(self, body=True):
        data = b"Bot Running"
        self.send_response(200)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if body:
            self.wfile.write(data)

    def do_GET(self):
        self._reply()

    def do_HEAD(self):
        self._reply(False)

    def log_message(self, *args):
        return


_SERVER = {"on": False}


def start_health_server():
    """Server HTTP ringan di thread terpisah. Aman dipanggil berulang."""
    if _SERVER["on"]:
        return
    port = int(os.getenv("PORT") or 8080)
    try:
        server = ThreadingHTTPServer(("0.0.0.0", port), _Ping)
    except OSError as err:
        log("ERROR", f"Server kesehatan gagal di port {port}: {err}")
        return
    threading.Thread(target=server.serve_forever, daemon=True).start()
    _SERVER["on"] = True
    log("INFO", f"Server kesehatan aktif di port {port} (/ dan /health)")


def serve_forever():
    """Mode Render/VPS: pantau terus tanpa berhenti. Server kesehatan menerima ping di thread lain."""
    start_health_server()
    while True:
        try:
            run_loop()
        except Exception as err:
            report_error(err)
            print(mask(traceback.format_exc()), flush=True)
        time.sleep(300)                      # pasar tutup atau satu putaran selesai: tunggu lalu cek lagi


def main():
    mode = os.getenv("BOT_MODE", "")          # diisi workflow: cek / tes / otomatis
    if os.getenv("PORT") or "--serve" in sys.argv:
        start_health_server()                 # hanya aktif di Render/VPS; GitHub Actions tidak punya PORT
    if "--serve" in sys.argv or (os.getenv("RENDER") and not mode):
        return serve_forever()
    if mode == "cek" or "--cek" in sys.argv:
        return check()
    if mode == "tes" or "--once" in sys.argv:
        return run_cycle(True)
    if mode == "otomatis" or os.getenv("GITHUB_EVENT_NAME") == "schedule" or "--loop" in sys.argv:
        return run_loop()
    return run_cycle(True)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(0)
    except Exception as err:
        report_error(err)
        print(mask(traceback.format_exc()), flush=True)
        sys.exit(1)
