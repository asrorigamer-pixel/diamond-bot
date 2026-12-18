#!/usr/bin/env python3
"""XAU Sniper Compass - Sinkronisasi 3 Sesi Harian + 3 Metode Utama + Tombol Centang & Catatan Audit."""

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
BROKER_PRICE_OFFSET = float(os.getenv("BROKER_PRICE_OFFSET") or 0.0)
BOT_NAME = "✦ 𝗫𝗔𝗨 𝗦𝗡𝗜𝗣𝗘𝗥 𝗖𝗢𝗠𝗣𝗔𝗦𝗦 ✦"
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
    raw = os.getenv("TWELVEDATA_API_KEY") or ""
    if not raw:
        try:
            with open(os.path.join(BASE_DIR, "twelvedata.txt"), encoding="utf-8") as fh:
                raw = fh.read()
        except OSError:
            raw = ""
    return [k for k in re.split(r"[\s,;]+", raw) if k]

TWELVEDATA_KEYS = read_twelvedata_keys()
MAX_DIFF_USD = float(os.getenv("MAX_DIFF_USD") or 3.0)
MAX_AGE_MIN = float(os.getenv("MAX_AGE_MIN") or 8)

GEMINI_MODELS = ["gemini-2.5-flash", "gemini-2.0-flash"]
BROKER_OFFSET = float(os.getenv("BROKER_OFFSET") or BROKER_PRICE_OFFSET)
SPREAD = float(os.getenv("SPREAD") or 0.3)
LOOP_MIN = float(os.getenv("LOOP_MINUTES") or 340)
MARKET_TITLE = "XAU/USD SNIPER"
DATA_SOURCE = "Twelve Data XAU/USD"
TV_SYMBOL = "OANDA:XAUUSD"
LATE_MOVE = "$2"
STATE_FILE = os.path.join(BASE_DIR, "state", "state.json")
NEWS_URL = "https://nfs.faireconomy.media/ff_calendar_thisweek.json"

MIN_SL, MAX_SL = 3.0, 8.0
ZONE_WIDTH = 2.0
MERGE = 2.0
NEAR_DIST = 4.0
MAX_PLAN_DIST = 12.0
MINUTES = {"5m": 5, "30m": 30, "1h": 60}
BUF = 0.3
TF_PLAN = {"5m": (3000, 0), "30m": (1500, 300), "1h": (1500, 300)}
FRAMES, FRAME_TS, HIST = {}, {}, {"val": None, "ts": 0.0}
KEYPOS = 0
REF = {"ts": 0.0, "val": None}

MAX_SIGNALS_PER_DAY = 13
MIN_SCORE = 4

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
        json.dump(state, fh, indent=2, ensure_ascii=False)

def market_open(now):
    t = now.astimezone(NY)
    if t.weekday() == 5 or (t.weekday() == 4 and t.hour >= 17):
        return False
    if t.weekday() == 6 and t.hour < 18:
        return False
    return t.hour != 17

def poll_interval():
    keys = max(len(TWELVEDATA_KEYS), 1)
    return max(30.0, 82800 * 1.4 / (0.85 * 800 * keys))

def trading_window_wib(now):
    wib = now.astimezone(WIB)
    if wib.weekday() in (5, 6):
        return None, None
    hm = wib.hour * 60 + wib.minute
    if 8 * 60 + 30 <= hm <= 9 * 60 + 30:
        return "PAGI", "🌅 𝗦𝗘𝗦𝗜 𝗣𝗔𝗚𝗜 (𝗔𝗦𝗜𝗔)"
    if 14 * 60 + 20 <= hm <= 15 * 60 + 25:
        return "SIANG", "☀️ 𝗦𝗘𝗦𝗜 𝗦𝗜𝗔𝗡𝗚 (𝗘𝗥𝗢𝗣𝗔)"
    if 20 * 60 + 30 <= hm <= 23 * 60 + 30:
        return "MALAM", "🌙 𝗦𝗘𝗦𝗜 𝗠𝗔𝗟𝗔𝗠 (𝗡𝗘𝗪 𝗬𝗢𝗥𝗞)"
    return None, None

# ============================ DATA ==================================
def make_frame(rows):
    df = pd.DataFrame(rows, columns=["ts", "Open", "High", "Low", "Close"]).dropna()
    df.index = pd.to_datetime(df.pop("ts"), unit="s", utc=True)
    df = df[~df.index.duplicated()].sort_index()
    return df[[market_open(t.to_pydatetime()) for t in df.index]]

def fetch_candles(interval, total):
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
                continue
            rows = [[datetime.fromisoformat(v["datetime"]).replace(tzinfo=timezone.utc).timestamp()]
                    + [num(v[k]) for k in ("open", "high", "low", "close")] for v in body["values"]]
            KEYPOS = (idx + 1) % count
            return make_frame(rows)
        except Exception as exc:
            error = mask(exc)
    raise RuntimeError(f"Harga XAU/USD gagal diambil: {error}")

def get_reference():
    if REF["val"] and time.time() - REF["ts"] < 240:
        return REF["val"]
    try:
        res = requests.get("https://api.gold-api.com/price/XAU", timeout=15)
        res.raise_for_status()
        price = num(res.json()["price"])
        if price > 500:
            REF.update(ts=time.time(), val=price)
            return price
    except Exception:
        pass
    return REF["val"] if time.time() - REF["ts"] < 900 else None

def load_market(now):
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
    return data

def resample(df, rule):
    out = df.resample(rule).agg({"Open": "first", "High": "max", "Low": "min", "Close": "last"})
    return out.dropna()

def get_frames():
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
    shifted = h1.copy()
    shifted.index = h1.index.tz_convert(NY).tz_localize(None) + pd.Timedelta(hours=7)
    return resample(shifted, "1D")

# ============================ ANALISIS 3 METODE UTAMA ==============================
def atr(df, period=14):
    prev = df["Close"].shift(1)
    tr = pd.concat([df["High"] - df["Low"], (df["High"] - prev).abs(),
                    (df["Low"] - prev).abs()], axis=1).max(axis=1)
    value = num(tr.tail(period).mean(), 0.0)
    return value if value > 0 else 1.0

def sacred_lines(df, tf, max_lines=6):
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
    delta = close.diff()
    gain = delta.clip(lower=0).ewm(alpha=1 / period, adjust=False).mean()
    loss = (-delta.clip(upper=0)).ewm(alpha=1 / period, adjust=False).mean()
    out = 100 - 100 / (1 + gain / loss.replace(0, np.nan))
    out = out.where(loss > 0, 100.0)
    out = out.where((loss > 0) | (gain > 0), 50.0)
    return out.fillna(50.0)

def _merge_ties(idx, k):
    out = []
    for i in idx:
        if out and i - out[-1] <= k:
            out[-1] = i
        else:
            out.append(i)
    return out

def divergence(df, k=3, lookback=70, fresh=15):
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
    close = df["Close"]
    rsi_now = float(rsi_series(close).iloc[-1])
    stretch = (float(close.iloc[-1]) - float(close.ewm(span=20, adjust=False).mean().iloc[-1])) / atr(df)
    if rsi_now >= 70 or stretch >= 3:
        return "NAIK"
    if rsi_now <= 30 or stretch <= -3:
        return "TURUN"
    return None

def fib_levels(top, bottom, up):
    span = top - bottom
    if span <= 0:
        return []
    if up:
        return [{"r": r, "price": top - r * span, "side": "BUY"} for r in FIB_RATIOS]
    return [{"r": r, "price": bottom + r * span, "side": "SELL"} for r in FIB_RATIOS]

def fib_hit(side, lo, hi, studies):
    best = None
    for st in studies:
        for f in st["fibs"]:
            if f["side"] == side and lo - MERGE * 0.5 <= f["price"] <= hi + MERGE * 0.5:
                if best is None or (best[0] >= 0.9 and f["r"] < 0.9):
                    best = (f["r"], st["tf"])
    return best

def study(df, tf):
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
    if trend == "DATAR":
        mean = float(df["Close"].tail(50).mean())
        gap = float(df["Close"].iloc[-1]) - mean
        trend = "NAIK" if gap > atr(df) else "TURUN" if gap < -atr(df) else "DATAR"
    if trend == "DATAR" and len(df) > 100:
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

def build_areas(h4, m30, m5_zones, ref):
    items = []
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
            for _, _, score, label in group:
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

def confirm(candle, area):
    o, h, lw, c = (float(candle[k]) for k in ("Open", "High", "Low", "Close"))
    rng = max(h - lw, 0.01)
    if area["side"] == "BUY":
        return lw <= area["hi"] and c > o and c >= area["level"] and (min(o, c) - lw) >= 0.30 * rng
    return h >= area["lo"] and c < o and c <= area["level"] and (h - max(o, c)) >= 0.30 * rng

def levels_of(h4, m30):
    out = []
    for st in (h4, m30):
        out += [l["price"] for l in st["lines"]] + st["swing_high"] + st["swing_low"]
    return out

def entry_setup(area, candle, levels, areas, a5):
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
    areas = build_areas(st["H4"], st["M30"], st["M5"]["zones"], float(m5["Close"].iloc[-6]))
    levels = levels_of(st["H4"], st["M30"])
    daily = daily_bars(data["1h"])
    levels += [float(daily.iloc[-2]["High"]), float(daily.iloc[-2]["Low"])]
    h4_trend = st["H4"]["trend"]
    main_trend = h4_trend if h4_trend != "DATAR" else st["M30"]["trend"]
    info = {"st": st, "a5": a5, "areas": areas, "levels": levels, "plans": {}, "status": [],
            "daily": daily, "trend": main_trend, "h4_trend": h4_trend, "price": price, "asof": data.get("asof")}

    for area in sorted(areas, key=lambda a: (abs(a["level"] - price), -a["score"])):
        side = area["side"]
        sign = 1 if side == "BUY" else -1
        distance = (price - area["level"]) * sign
        if abs(distance) > 15 * ZONE_WIDTH:
            continue
        plan = make_setup(area, area["level"], levels, areas, a5)
        if not plan:
            continue
        touched_last = bool(last["Low"] <= area["hi"] and last["High"] >= area["lo"])
        confirmed = touched_last and confirm(last, area)
        info["status"].append({
            "area": area, "key": f"{side}{round(area['level'] / (2 * MERGE))}", "distance": distance,
            "plan": plan, "confirmed": confirmed,
            "entry": entry_setup(area, last, levels, areas, a5) if confirmed else None,
            "candle_ts": float(last.name.timestamp())})
        if side not in info["plans"] and 0 <= distance <= MAX_PLAN_DIST:
            info["plans"][side] = plan

    for s in info["status"]:
        want = "BULLISH" if s["area"]["side"] == "BUY" else "BEARISH"
        aligned = any((st[tf]["div"] or {}).get("type") == want for tf in ("M5", "M30"))
        s["score"] = s["area"]["score"] + (1 if aligned else 0)
    return info

def counter_h4(info, side):
    h4 = info["h4_trend"]
    return (h4 == "NAIK" and side == "SELL") or (h4 == "TURUN" and side == "BUY")

def decide_strict(info, state, now):
    boxes = state.setdefault("areas", {})
    out = []
    for st in info["status"]:
        side = st["area"]["side"]
        if counter_h4(info, side):
            continue
        if st.get("score", st["area"]["score"]) < MIN_SCORE:
            continue
        box = boxes.setdefault(st["key"], {"conf": 0})
        if st["confirmed"] and st["entry"] and not st["entry"]["narrow"] and box["conf"] != st["candle_ts"]:
            box["conf"] = st["candle_ts"]
            setup = st["entry"]
            setup["candle_ts"] = st["candle_ts"]
            setup["final_score"] = st["score"]
            out.append(("KONFIRMASI", setup))
    return sorted(out, key=lambda e: -e[1]["final_score"])

# ============================ GRAFIK ================================
BG, BULL, BEAR = "#000000", "#00f5e0", "#ff1fb4"
RED, TEAL, GOLD = "#ff5a5a", "#2fe6c0", "#ffd000"
BARS = {"H4": 90, "M30": 90, "M5": 90}
RIGHT_MARGIN = 0.22
LINE_COLOR = {"KUAT": GOLD, "SEDANG": "#ff8c1a", "LEMAH": "#8f8f8f"}

def draw_chart(data, info, setup, title, name):
    st = info["st"][name]
    full = st["df"]
    if name == "M5":
        full = pd.concat([full, data["live"].tail(1)])
    df = full.tail(BARS[name])
    n, price = len(df), data["price"]
    right = n / (1 - RIGHT_MARGIN)
    fig, ax = plt.subplots(figsize=(14, 8))
    fig.patch.set_facecolor(BG)
    ax.set_facecolor(BG)
    lo, hi = float(df["Low"].min()), float(df["High"].max())
    if setup and name != "H4":
        lo, hi = min(lo, setup["sl"], setup["tp1"]), max(hi, setup["sl"], setup["tp1"])
        if name == "M5":
            lo, hi = min(lo, setup["tp2"]), max(hi, setup["tp2"])
    pad = (hi - lo) * 0.07
    lo, hi = lo - pad, hi + pad

    for i, (o, h, lw, c) in enumerate(df[["Open", "High", "Low", "Close"]].to_numpy()):
        color = BULL if c >= o else BEAR
        ax.vlines(i, lw, h, color=color, linewidth=1.5, zorder=4)
        ax.add_patch(Rectangle((i - 0.30, min(o, c)), 0.60, max(abs(c - o), (hi - lo) / 900),
                               facecolor=color, edgecolor="none", zorder=3))

    if setup and name != "H4":
        area = setup["area"]
        ax.add_patch(Rectangle((n - 14, area["lo"]), right - n + 14, area["hi"] - area["lo"],
                               facecolor=GOLD, alpha=0.5, edgecolor="#ffffff", linewidth=1.8, zorder=2))
        for value, color, lbl in ((setup["sl"], "#ff2d55", "SL"), (setup["tp1"], "#39ff14", "TP1"), (setup["tp2"], "#39ff14", "TP2")):
            if lo < value < hi:
                ax.hlines(value, n - 14, right, color=color, linewidth=1.8, zorder=5)
                ax.text(right - 0.5, value, f"{lbl} {value:.2f}", color=color, ha="right", va="center", fontsize=9, fontweight="bold")

    tfs = {"H4": ("H4",), "M30": ("M30", "H4"), "M5": ("M5", "M30", "H4")}[name]
    for tf in tfs:
        for l in info["st"][tf]["lines"]:
            if (tf == name or l["power"] != "LEMAH") and lo < l["price"] < hi:
                ax.axhline(l["price"], color=LINE_COLOR[l["power"]], linewidth=1.3 if l["power"] == "KUAT" else 0.8, linestyle="--", zorder=2)
        for z in info["st"][tf]["zones"]:
            if z["hi"] > lo and z["lo"] < hi:
                color = TEAL if z["side"] == "BUY" else RED
                y0, y1 = max(z["lo"], lo), min(z["hi"], hi)
                ax.add_patch(Rectangle((n * 0.3, y0), right - n * 0.3, y1 - y0, facecolor=color, alpha=0.15, edgecolor=color, linewidth=1.0, zorder=1))

    ax.axhline(price, color="#26a69a", linewidth=1)
    ax.text(right + 0.5, price, f" {price:.2f} ", color="#ffffff", va="center", fontsize=10, fontweight="bold",
            clip_on=False, bbox={"facecolor": "#26a69a", "edgecolor": "none"})
    ax.set_title(f"◆ {title} ({name} - Tren {st['trend']}) | {datetime.now(WIB):%d/%m %H:%M} WIB ◆", color=GOLD, fontsize=12, fontweight="bold")
    ax.set_xlim(-1, right)
    ax.set_ylim(lo, hi)
    ax.yaxis.tick_right()
    ax.tick_params(colors="#e8e8e8", labelsize=9)
    ax.grid(color="#3a3f4b", linewidth=0.5, linestyle="--", alpha=0.6)
    path = os.path.join(BASE_DIR, f"chart_{name}.png")
    fig.savefig(path, dpi=140, bbox_inches="tight", facecolor=BG)
    plt.close(fig)
    return path

# ============================ TELEGRAM & INTERAKSI CENTANG ============================
def tg_api(method, data=None, photo=None):
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/{method}"
    try:
        if photo:
            with open(photo, "rb") as fh:
                res = requests.post(url, data=data, files={"photo": fh}, timeout=60)
        else:
            res = requests.post(url, json=data, timeout=25)
        return res.json() if res.status_code == 200 else None
    except Exception as exc:
        log("WARN", f"Telegram {method} gagal: {exc}")
        return None

def send_msg(text, reply_markup=None):
    payload = {"chat_id": TELEGRAM_CHAT_ID, "text": text, "parse_mode": "HTML"}
    if reply_markup:
        payload["reply_markup"] = reply_markup
    res = tg_api("sendMessage", payload)
    return res.get("result", {}).get("message_id") if res and res.get("ok") else None

def process_telegram_feedback(state, now):
    res = tg_api("getUpdates", {"offset": state.get("tg_offset", 0), "timeout": 1})
    if not res or not res.get("ok"):
        return False
    changed = False
    wib = now.astimezone(WIB)
    signals_log = state.setdefault("signals_log", {})

    for upd in res.get("result", []):
        state["tg_offset"] = upd["update_id"] + 1
        changed = True

        if "callback_query" in upd:
            cb = upd["callback_query"]
            cb_id = cb["id"]
            data = cb.get("data", "")
            msg_id = cb.get("message", {}).get("message_id")
            parts = data.split("|")
            if len(parts) == 3 and parts[0] == "xau":
                _, sig_id, status = parts
                sig = signals_log.get(sig_id)
                if sig:
                    sig["user_status"] = status
                    sig["clicked_at"] = wib.strftime("%Y-%m-%d %H:%M")
                    state["awaiting_note_sig"] = sig_id
                    lbl_map = {
                        "TP": "✅ KENA TP",
                        "SL": "❌ KENA SL",
                        "VALID_SKIP": "🎯 CHART VALID (SKIP)",
                        "INVALID": "⚠️ SINYAL INVALID / FAKEOUT"
                    }
                    lbl = lbl_map.get(status, status)
                    tg_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": f"Tercatat: {lbl}"})
                    if msg_id:
                        tg_api("editMessageText", {
                            "chat_id": TELEGRAM_CHAT_ID,
                            "message_id": msg_id,
                            "parse_mode": "HTML",
                            "text": (
                                f"{BOT_NAME}\n━━━━━━━━━━━━━━━━━━━━\n"
                                f"📌 <b>Sinyal {sig['side']} @ {fmt(sig['entry'])}</b> ({sig['session']})\n"
                                f"🏷 Status Hasil Anda: <b>{lbl}</b>\n\n"
                                f"✍️ <i>Silakan <b>Reply (Balas)</b> pesan ini jika ingin menambahkan catatan penjelasan titik kesalahan atau kevalidan chart.</i>"
                            )
                        })

        elif "message" in upd and "text" in upd["message"]:
            msg = upd["message"]
            txt = msg["text"].strip()
            low = txt.lower()

            if low.startswith("/rekap"):
                send_msg(build_daily_audit(state, wib))
            elif low.startswith("/mingguan"):
                send_msg(build_weekly_audit(state, wib))
            elif low.startswith("/tes") or low.startswith("/cek"):
                send_status_ping(now, is_test=True)
            elif "reply_to_message" in msg or state.get("awaiting_note_sig"):
                sig_id = state.get("awaiting_note_sig")
                if sig_id and sig_id in signals_log:
                    signals_log[sig_id]["user_note"] = txt
                    state["awaiting_note_sig"] = None
                    send_msg(f"📝 <b>Catatan Audit Tersimpan!</b>\nUntuk sinyal <b>{signals_log[sig_id]['side']} @ {fmt(signals_log[sig_id]['entry'])}</b>:\n<blockquote><i>\"{esc(txt, 400)}\"</i></blockquote>")

    return changed

# ============================ EVALUASI & AUDIT CHART AI ============================
def ask_gemini_audit(prompt):
    body = {"contents": [{"parts": [{"text": prompt}]}]}
    for model in GEMINI_MODELS:
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        for key in GEMINI_KEYS:
            try:
                res = requests.post(url, json=body, headers={"x-goog-api-key": key}, timeout=30)
                if res.status_code == 200:
                    parts = res.json()["candidates"][0]["content"]["parts"]
                    out = "".join(p.get("text", "") for p in parts).strip()
                    if out:
                        return out.replace("*", "")
            except Exception:
                continue
    return "Evaluasi AI sementara tidak tersedia. Silakan tinjau rasio TP/SL dan catatan manual Anda di atas."

def build_daily_audit(state, wib):
    day_str = wib.strftime("%Y-%m-%d")
    logs = [s for s in state.get("signals_log", {}).values() if s.get("date") == day_str]
    total = len(logs)
    tp = sum(1 for s in logs if s.get("user_status") == "TP" or s.get("auto_result") in ("TP1", "TP2"))
    sl = sum(1 for s in logs if s.get("user_status") == "SL" or s.get("auto_result") == "SL")
    inv = sum(1 for s in logs if s.get("user_status") == "INVALID")
    notes = [f"- {s['side']} @{fmt(s['entry'])} [{s.get('user_status', s.get('auto_result', 'OPEN'))}]: {s['user_note']}"
             for s in logs if s.get("user_note")]

    lines = [
        f"{BOT_NAME}",
        f"📊 <b>REKAP & PENILAIAN CHART HARIAN ({day_str})</b>",
        "━━━━━━━━━━━━━━━━━━━━",
        f"• Total Sinyal Terkirim: <b>{total}/{MAX_SIGNALS_PER_DAY}</b>",
        f"• ✅ Kena TP: <b>{tp}</b> | ❌ Kena SL: <b>{sl}</b> | ⚠️ Invalid/Fakeout: <b>{inv}</b>"
    ]
    if notes:
        lines.append("\n📝 <b>Catatan Observasi Anda Hari Ini:</b>\n" + "\n".join(notes))

    ai_prompt = (
        "Kamu adalah analis kuantitatif XAU/USD yang mengevaluasi akurasi sinyal bot scalping (H4 kiblat, M30 area, M5 konfirmasi). "
        "Berdasarkan data harian dan catatan user berikut, jelaskan dalam 2 paragraf singkat di mana letak kekuatan atau kelemahan "
        "pembacaan chart hari ini serta pengingat disiplin. Bahasa Indonesia santai dan tajam.\n"
        f"DATA: Total {total}, TP {tp}, SL {sl}, Invalid {inv}. Catatan user: {notes}"
    )
    lines.append("\n🧠 <b>Analisa Akurasi Hari Ini:</b>\n<i>" + esc(ask_gemini_audit(ai_prompt), 900) + "</i>")
    return "\n".join(lines)

def build_weekly_audit(state, wib):
    cutoff = (wib - timedelta(days=7)).strftime("%Y-%m-%d")
    logs = [s for s in state.get("signals_log", {}).values() if s.get("date", "") >= cutoff]
    total = len(logs)
    tp = sum(1 for s in logs if s.get("user_status") == "TP" or s.get("auto_result") in ("TP1", "TP2"))
    sl = sum(1 for s in logs if s.get("user_status") == "SL" or s.get("auto_result") == "SL")
    inv = sum(1 for s in logs if s.get("user_status") == "INVALID")
    by_sess = {}
    for s in logs:
        sess = s.get("session", "LAINNYA")
        by_sess.setdefault(sess, {"tp": 0, "sl": 0, "inv": 0})
        if s.get("user_status") == "TP" or s.get("auto_result") in ("TP1", "TP2"):
            by_sess[sess]["tp"] += 1
        elif s.get("user_status") == "SL" or s.get("auto_result") == "SL":
            by_sess[sess]["sl"] += 1
        elif s.get("user_status") == "INVALID":
            by_sess[sess]["inv"] += 1

    notes = [f"[{s['date']} {s['session']} {s['side']}] Status:{s.get('user_status')} | Note: {s.get('user_note', '-')}"
             for s in logs]

    lines = [
        f"{BOT_NAME}",
        f"🏆 <b>AUDIT KELEMAHAN & AKURASI MINGGUAN (SABTU)</b>",
        "━━━━━━━━━━━━━━━━━━━━",
        f"• Total Sinyal Sepekan: <b>{total}</b> setup",
        f"• ✅ TP: <b>{tp}</b> | ❌ SL: <b>{sl}</b> | ⚠️ Invalid: <b>{inv}</b>",
        "• Rincian Per Sesi: " + ", ".join(f"{k} (TP:{v['tp']} SL:{v['sl']} Inv:{v['inv']})" for k, v in by_sess.items())
    ]

    ai_prompt = (
        "Kamu adalah arsitek sistem trading XAU/USD (metode Garis Sakti Bang RAN, Fresh SnD/SnR, Fibonacci, konfirmasi M5). "
        "Hari ini hari Sabtu, waktunya audit mingguan untuk menemukan TITIK KEKURANGAN, KELEMAHAN, dan KESALAHAN kode bot berdasarkan "
        "hasil TP/SL dan catatan evaluasi langsung dari trader selama seminggu ini. Berikan kesimpulan jujur: "
        "1) Sesi mana yang paling lemah, 2) Pola kesalahan sinyal invalid/SL, 3) Saran konkret parameter kode yang harus di-upgrade minggu depan. "
        f"DATA MINGGUAN:\n" + "\n".join(notes[-25:])
    )
    lines.append("\n🔬 <b>Kesimpulan Audit & Titik Perbaikan Kode:</b>\n<i>" + esc(ask_gemini_audit(ai_prompt), 1500) + "</i>")
    return "\n".join(lines)

# ============================ NEWS & GUARD ============================
def get_news():
    try:
        res = requests.get(NEWS_URL, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
        res.raise_for_status()
        out = [{"time": datetime.fromisoformat(i["date"]).astimezone(WIB), "title": i.get("title", "-")}
               for i in res.json() if i.get("country") == "USD" and i.get("impact") == "High"]
        return sorted(out, key=lambda e: e["time"]), True
    except Exception:
        return [], False

def cached_news(state, now):
    box = state.get("news") or {}
    if now.timestamp() - box.get("ts", 0) < 3600:
        return ([{"time": datetime.fromisoformat(t).astimezone(WIB), "title": n} for t, n in box.get("items", [])], True)
    events, ok = get_news()
    if ok:
        state["news"] = {"ts": now.timestamp(), "items": [[e["time"].isoformat(), e["title"]] for e in events]}
    return events, ok

def news_blocked(news, now):
    for e in news[0]:
        mins = (e["time"] - now).total_seconds() / 60
        if -20 <= mins <= 30:
            return True, f"Berita merah USD: {e['title']} ({e['time']:%H:%M} WIB)"
    return False, ""

# ============================ STATUS PING & BRIEFING ============================
def send_status_ping(now, is_test=False):
    wib = now.astimezone(WIB)
    sess_key, sess_label = trading_window_wib(now)
    try:
        data = load_market(now)
        info = analyze(data)
        price_str = f"<b>{fmt(data['price'])}</b>"
        trend_str = f"H4: <b>{info['h4_trend']}</b> | M30: <b>{info['st']['M30']['trend']}</b> | M5: <b>{info['st']['M5']['trend']}</b>"
        if is_test:
            for tf_name in ("H4", "M30", "M5"):
                path = draw_chart(data, info, None, f"CEK CHART {tf_name}", tf_name)
                tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "caption": f"📊 <b>{tf_name}</b> | Tren: <b>{info['st'][tf_name]['trend']}</b>", "parse_mode": "HTML"}, path)
                time.sleep(0.7)
    except Exception as e:
        price_str = f"<i>(Pasar tutup / info: {esc(e, 80)})</i>"
        trend_str = "-"

    window_info = f"🟢 Sedang aktif di <b>{sess_label}</b>" if sess_key else "⏸ Di luar 3 jam wajib trading (Mode Standby)"
    title = "🧪 <b>HASIL TES & KONEKSI BOT</b>" if is_test else "🟢 <b>BOT SNIPER AKTIF MEMANTAU</b>"
    msg = (
        f"{BOT_NAME}\n"
        f"{title}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🕒 Waktu: <b>{wib:%d/%m/%Y %H:%M} WIB</b>\n"
        f"💰 Harga XAU/USD: {price_str}\n"
        f"📈 Struktur Tren: {trend_str}\n"
        f"🧭 Status Jadwal: {window_info}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"<i>Perintah cepat: /tes • /rekap • /mingguan</i>"
    )
    return send_msg(msg)

# ============================ SIKLUS UTAMA ============================
def send_signal_card(data, info, setup, sess_key, sess_label, state, now):
    wib = now.astimezone(WIB)
    day_str = wib.strftime("%Y-%m-%d")
    sig_id = f"{wib:%Y%m%d%H%M%S}"
    area = setup["area"]
    dr = setup["risk"]
    d1, d2 = abs(setup["tp1"] - setup["entry"]), abs(setup["tp2"] - setup["entry"])

    for tf_name in ("H4", "M30", "M5"):
        try:
            path = draw_chart(data, info, setup, f"SNIPER {setup['side']}", tf_name)
            cap = f"📊 <b>{tf_name}</b> | Tren: <b>{info['st'][tf_name]['trend']}</b> | Harga: <b>{fmt(data['price'])}</b>"
            tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "caption": cap, "parse_mode": "HTML"}, path)
            time.sleep(0.8)
        except Exception as e:
            log("ERROR", f"Gagal gambar {tf_name}: {e}")

    msg = (
        f"{BOT_NAME}\n"
        f"{sess_label} | 🕒 <b>{wib:%H:%M} WIB</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"<blockquote>💎 <b>SINYAL VALID {setup['side']}</b> {'🟢' if setup['side'] == 'BUY' else '🔴'}\n"
        f"🧭 Kiblat H4: <b>{info['h4_trend']}</b> | Skor Area: <b>{setup.get('final_score', area['score'])}</b></blockquote>\n\n"
        f"📍 Entry M5 Close: <code>{fmt(setup['entry'])}</code>\n"
        f"🛑 SL: <code>{fmt(setup['sl'])}</code> (${dr:.2f})\n"
        f"✅ TP1: <code>{fmt(setup['tp1'])}</code> (+${d1:.2f}, RR 1:{d1/dr:.1f})\n"
        f"🚀 TP2: <code>{fmt(setup['tp2'])}</code> (+${d2:.2f}, RR 1:{d2/dr:.1f})\n"
        f"🧱 Konfluensi: <i>{esc(', '.join(area['labels']), 300)}</i>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"👇 <b>Klik hasil realisasi / validitas chart di bawah ini:</b>"
    )

    kb = {"inline_keyboard": [
        [
            {"text": "✅ Kena TP", "callback_data": f"xau|{sig_id}|TP"},
            {"text": "❌ Kena SL", "callback_data": f"xau|{sig_id}|SL"}
        ],
        [
            {"text": "🎯 Chart Valid (Skip)", "callback_data": f"xau|{sig_id}|VALID_SKIP"},
            {"text": "⚠️ Invalid / Fakeout", "callback_data": f"xau|{sig_id}|INVALID"}
        ]
    ]}

    msg_id = send_msg(msg, kb)
    if msg_id:
        state.setdefault("signals_log", {})[sig_id] = {
            "id": sig_id,
            "date": day_str,
            "time": wib.strftime("%H:%M"),
            "session": sess_key,
            "side": setup["side"],
            "entry": setup["entry"],
            "sl": setup["sl"],
            "tp1": setup["tp1"],
            "tp2": setup["tp2"],
            "h4_trend": info["h4_trend"],
            "score": setup.get("final_score", area["score"]),
            "labels": area["labels"],
            "user_status": None,
            "user_note": "",
            "auto_result": "OPEN"
        }
        for old_k in sorted(state["signals_log"].keys())[:-150]:
            del state["signals_log"][old_k]
        return True
    return False

def auto_check_open_signals(state, data):
    m5 = data["5m"]
    last_hi = float(m5["High"].iloc[-1])
    last_lo = float(m5["Low"].iloc[-1])
    for sig in state.get("signals_log", {}).values():
        if sig.get("auto_result") != "OPEN":
            continue
        if sig["side"] == "BUY":
            if last_lo <= sig["sl"]:
                sig["auto_result"] = "SL"
            elif last_hi >= sig["tp2"]:
                sig["auto_result"] = "TP2"
            elif last_hi >= sig["tp1"]:
                sig["auto_result"] = "TP1"
        else:
            if last_hi >= sig["sl"]:
                sig["auto_result"] = "SL"
            elif last_lo <= sig["tp2"]:
                sig["auto_result"] = "TP2"
            elif last_lo <= sig["tp1"]:
                sig["auto_result"] = "TP1"

def cycle(state, now):
    wib = now.astimezone(WIB)
    day_str = wib.strftime("%Y-%m-%d")

    changed = process_telegram_feedback(state, now)

    if wib.weekday() == 5 and wib.hour >= 9 and state.get("weekly_audit_sent") != day_str:
        if send_msg(build_weekly_audit(state, wib)):
            state["weekly_audit_sent"] = day_str
            changed = True

    if wib.weekday() < 5 and (wib.hour * 60 + wib.minute) >= (23 * 60 + 35) and state.get("daily_audit_sent") != day_str:
        if send_msg(build_daily_audit(state, wib)):
            state["daily_audit_sent"] = day_str
            changed = True

    if not market_open(now):
        if changed:
            save_state(state)
        return

    data = load_market(now)
    auto_check_open_signals(state, data)

    sess_key, sess_label = trading_window_wib(now)
    if not sess_key:
        save_state(state)
        return

    today_sigs = [s for s in state.get("signals_log", {}).values() if s.get("date") == day_str]
    if len(today_sigs) >= MAX_SIGNALS_PER_DAY:
        save_state(state)
        return

    news = cached_news(state, now)
    blocked, reason = news_blocked(news, now)
    if blocked:
        log("SKIP", f"Ditahan karena {reason}")
        save_state(state)
        return

    info = analyze(data)
    events = decide_strict(info, state, now)
    for _, setup in events[:1]:
        send_signal_card(data, info, setup, sess_key, sess_label, state, now)

    save_state(state)

def run_loop():
    end = time.time() + LOOP_MIN * 60
    flag = os.path.join(os.path.dirname(STATE_FILE), "continue")
    try:
        os.remove(flag)
    except OSError:
        pass
    state = load_state()
    start = datetime.now(timezone.utc)
    log("INFO", f"{BOT_NAME} aktif memantau 3 sesi wajib trading...")
    if start.timestamp() - state.get("alive_ping", 0) > 1800:
        if send_status_ping(start, is_test=False):
            state["alive_ping"] = start.timestamp()
            save_state(state)

    while time.time() < end - 30:
        began, now = time.time(), datetime.now(timezone.utc)
        try:
            cycle(state, now)
        except Exception as err:
            log("ERROR", f"Cycle error: {err}")
            traceback.print_exc()
        time.sleep(max(5.0, poll_interval() - (time.time() - began)))
    os.makedirs(os.path.dirname(flag), exist_ok=True)
    with open(flag, "w", encoding="utf-8") as fh:
        fh.write("lanjut")
    return 0

def main():
    mode = os.getenv("BOT_MODE", "")
    now = datetime.now(timezone.utc)
    if mode in ("cek", "tes") or "--cek" in sys.argv or "--once" in sys.argv:
        send_status_ping(now, is_test=True)
        return 0
    return run_loop()

if __name__ == "__main__":
    sys.exit(main())
