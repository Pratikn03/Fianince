#!/usr/bin/env python3
"""Measure how much less noisy 5-minute realized volatility is than the daily
open-to-close and Garman-Klass proxies, on the most recent 60 days of free 5-minute
Yahoo data for the same FTT universe. Output: results/power_test_rv.json.
This is a projection device only; it uses no 2012-2013 data."""
import json, math, sys
from pathlib import Path
import numpy as np, pandas as pd
import yfinance as yf

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "empirical_ftt"))
from common_did import twoway_demean  # same FE absorption as the main runs

CACHE = ROOT / "data" / "cache_intraday"; CACHE.mkdir(parents=True, exist_ok=True)
univ = pd.read_csv(ROOT / "data" / "ftt_universe.csv")
rows, missing = [], []
for t in sorted(univ.ticker.unique()):
    cp = CACHE / f"{t}_60d_5m.csv"
    if cp.exists():
        h = pd.read_csv(cp, index_col=0, parse_dates=True)
    else:
        h = yf.download(t, period="60d", interval="5m", progress=False, auto_adjust=False, threads=False)
        if h is None or h.empty: missing.append(t); continue
        if isinstance(h.columns, pd.MultiIndex): h.columns = [c[0] for c in h.columns]
        h.to_csv(cp)
    if h.empty: missing.append(t); continue
    idx = pd.to_datetime(h.index, utc=True).tz_convert("Europe/Paris")
    h = h.set_index(idx)
    h = h[(h["Open"] > 0) & (h["Close"] > 0) & (h["High"] >= h["Low"])]
    for d, g in h.groupby(h.index.date):
        if len(g) < 60: continue  # require most of a ~102-bar session
        o, c, hi, lo = g["Open"].iloc[0], g["Close"].iloc[-1], g["High"].max(), g["Low"].min()
        r5 = np.diff(np.log(np.r_[o, g["Close"].to_numpy()]))
        rv = math.sqrt(float(np.sum(r5 ** 2))) * 1e4
        oc = abs(math.log(c / o)) * 1e4
        gk = math.sqrt(max(0.5 * math.log(hi / lo) ** 2 - (2 * math.log(2) - 1) * math.log(c / o) ** 2, 0)) * 1e4
        rows.append((t, str(d), rv, oc, gk, len(g)))
df = pd.DataFrame(rows, columns=["ticker", "date", "rv_bps", "oc_bps", "gk_bps", "bars"])

def resid_sd(col):
    sub = df[["ticker", "date", col]].dropna().copy()
    lo, hi = sub[col].quantile([0.005, 0.995]); sub[col] = sub[col].clip(lo, hi)
    f, fi = np.unique(sub.ticker, return_inverse=True); dd, di = np.unique(sub.date, return_inverse=True)
    r = twoway_demean(sub[col].to_numpy(float), fi, di, len(f), len(dd))
    return float(np.std(r)), float(sub[col].mean())

out = {"n_firm_days": int(len(df)), "n_firms": int(df.ticker.nunique()), "n_days": int(df.date.nunique()),
       "date_range": [df.date.min(), df.date.max()], "missing_tickers": missing, "median_bars_per_day": float(df.bars.median())}
for col in ["oc_bps", "gk_bps", "rv_bps"]:
    sd, mean = resid_sd(col); out[col] = {"resid_sd": sd, "mean": mean, "cv_resid": sd / mean}
# Compare on a common sigma scale: E|OC| = sqrt(2/pi)*sigma, so OC*sqrt(pi/2) estimates sigma; GK and RV estimate sigma directly.
oc_sig = out["oc_bps"]["resid_sd"] * math.sqrt(math.pi / 2)
out["ratio_gk_to_oc_sigma_units"] = out["gk_bps"]["resid_sd"] / oc_sig
out["ratio_rv_to_oc_sigma_units"] = out["rv_bps"]["resid_sd"] / oc_sig
# Validation against the actual 2012-13 stacked SEs (GK 4.1372, OC 4.4304, both in their own bps units)
out["observed_2012_ratio_gk_to_oc_sigma_units"] = 4.1372 / (4.4304 * math.sqrt(math.pi / 2))
# Projection: stacked OC SE 4.4304 bps of |OC| -> sigma units -> RV
out["projected_stacked_se_rv_bps"] = 4.4304 * math.sqrt(math.pi / 2) * out["ratio_rv_to_oc_sigma_units"]
out["projected_stacked_se_rv_bps_alt_cv"] = 4.4304 / out["oc_bps"]["mean"] * out["rv_bps"]["mean"] * (out["rv_bps"]["cv_resid"] / out["oc_bps"]["cv_resid"])
(ROOT / "results" / "power_test_rv.json").write_text(json.dumps(out, indent=2))
print(json.dumps({k: v for k, v in out.items() if k != "missing_tickers"}, indent=1)); print("missing:", len(missing), missing[:20])
