#!/usr/bin/env python3
"""Repeat the realized-volatility noise test at other dates:
(1) each half of the 60-day 5-minute window; (2) hourly bars over the last ~730 days,
by calendar year. Output: results/power_test_rv_other_dates.json. Projection device only."""
import json, math, sys
from pathlib import Path
import numpy as np, pandas as pd
import yfinance as yf
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "empirical_ftt"))
from common_did import twoway_demean
CACHE = ROOT / "data" / "cache_intraday"; CACHE.mkdir(parents=True, exist_ok=True)
univ = sorted(pd.read_csv(ROOT / "data" / "ftt_universe.csv").ticker.unique())

def load(t, period, interval):
    cp = CACHE / f"{t}_{period}_{interval}.csv"
    if cp.exists():
        h = pd.read_csv(cp, index_col=0, parse_dates=True)
    else:
        h = yf.download(t, period=period, interval=interval, progress=False, auto_adjust=False, threads=False)
        if h is None or h.empty: return None
        if isinstance(h.columns, pd.MultiIndex): h.columns = [c[0] for c in h.columns]
        h.to_csv(cp)
    if h.empty: return None
    h = h.set_index(pd.to_datetime(h.index, utc=True).tz_convert("Europe/Paris"))
    return h[(h["Open"] > 0) & (h["Close"] > 0) & (h["High"] >= h["Low"])]

def daily(period, interval, min_bars):
    rows = []
    for t in univ:
        h = load(t, period, interval)
        if h is None: continue
        for d, g in h.groupby(h.index.date):
            if len(g) < min_bars: continue
            o, c, hi, lo = g["Open"].iloc[0], g["Close"].iloc[-1], g["High"].max(), g["Low"].min()
            r = np.diff(np.log(np.r_[o, g["Close"].to_numpy()]))
            rows.append((t, str(d), math.sqrt(float(np.sum(r**2)))*1e4, abs(math.log(c/o))*1e4,
                         math.sqrt(max(0.5*math.log(hi/lo)**2-(2*math.log(2)-1)*math.log(c/o)**2, 0))*1e4))
    return pd.DataFrame(rows, columns=["ticker", "date", "rv", "oc", "gk"])

def ratios(df):
    out = {"n_firm_days": int(len(df)), "n_firms": int(df.ticker.nunique()), "dates": [df.date.min(), df.date.max()]}
    sd = {}
    for col in ["oc", "gk", "rv"]:
        sub = df[["ticker", "date", col]].dropna().copy()
        lo, hi = sub[col].quantile([0.005, 0.995]); sub[col] = sub[col].clip(lo, hi)
        f, fi = np.unique(sub.ticker, return_inverse=True); dd, di = np.unique(sub.date, return_inverse=True)
        sd[col] = float(np.std(twoway_demean(sub[col].to_numpy(float), fi, di, len(f), len(dd))))
    oc = sd["oc"] * math.sqrt(math.pi / 2)
    out["ratio_gk_to_oc"] = sd["gk"] / oc; out["ratio_rv_to_oc"] = sd["rv"] / oc
    out["projected_se_rv_naive_bps"] = 4.4304 * math.sqrt(math.pi / 2) * out["ratio_rv_to_oc"]
    out["projected_se_rv_calibrated_bps"] = 4.1372 * out["ratio_rv_to_oc"] / out["ratio_gk_to_oc"]
    return out

res = {}
d5 = daily("60d", "5m", 60)
mid = sorted(d5.date.unique())[len(d5.date.unique()) // 2]
res["5m_first_half"] = ratios(d5[d5.date < mid]); res["5m_second_half"] = ratios(d5[d5.date >= mid])
d1 = daily("730d", "1h", 7)
for y in sorted({x[:4] for x in d1.date}):
    sub = d1[d1.date.str.startswith(y)]
    if sub.date.nunique() >= 40: res[f"1h_{y}"] = ratios(sub)
res["1h_all"] = ratios(d1)
(ROOT / "results" / "power_test_rv_other_dates.json").write_text(json.dumps(res, indent=2))
for k, v in res.items():
    print(f"{k:16s} days {v['dates'][0]}..{v['dates'][1]} firm-days {v['n_firm_days']:6d} GK/OC {v['ratio_gk_to_oc']:.3f} RV/OC {v['ratio_rv_to_oc']:.3f} SE_RV naive {v['projected_se_rv_naive_bps']:.2f} calibrated {v['projected_se_rv_calibrated_bps']:.2f}")
