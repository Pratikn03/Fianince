#!/usr/bin/env python3
"""Supplementary Tick Size Pilot specifications, added after the level results showed a negative
average quoted-spread effect: (1) log quoted and log effective spread; (2) split by each stock's
pre-pilot (Apr-Sep 2016) median quoted spread: below $0.05 (tick binding) vs at or above $0.05.
Same designs, windows, assignment and estimator as tsp_did.py. Output: results/tsp_did_heterogeneity.json"""
import json, sys
from pathlib import Path
import numpy as np, pandas as pd
sys.path.insert(0, str(Path(__file__).resolve().parent))
import tsp_did as T
ROOT = Path(__file__).resolve().parents[2]
T.OUTCOMES = ["log_quoted_spread", "log_eff_spread", "quoted_spread", "eff_spread", "log_depth", "log_ex_shares"]
def prep(df):
    df["log_quoted_spread"] = np.log(df.quoted_spread.where(df.quoted_spread > 0))
    df["log_eff_spread"] = np.log(df.eff_spread.where(df.eff_spread > 0))
    return df
on = prep(T.load([f"2016{m:02d}" for m in range(4, 13)] + [f"2017{m:02d}" for m in range(1, 5)]))
pil = on[(on.Date >= "2016-10-01") & (on.Date <= "2016-12-31")].copy(); pil["lab1"] = pil.label.str.split("|").str[-1]
last_oct = pil[pil.Date == pil[pil.Date <= "2016-10-31"].Date.max()].set_index("Symbol").lab1
assign = pil.sort_values("Date").groupby("Symbol").lab1.last(); assign.update(last_oct)
on["grp"] = on.Symbol.map(assign); on = on[on.grp.notna()]
base = on[on.Date <= "2016-09-30"].groupby("Symbol").quoted_spread.median()
on["bin"] = np.where(on.Symbol.map(base) < 0.05, "narrow_lt_5c", "wide_ge_5c")
win = on[(on.Date <= "2016-09-30") | ((on.Date >= "2016-11-01") & (on.Date <= "2017-04-30"))]
R = {"bin_counts_turn_on": {b: {g: int(win[(win.bin == b) & (win.grp == g)].Symbol.nunique()) for g in ["C", "G1", "G2", "G3"]} for b in ["narrow_lt_5c", "wide_ge_5c"]}}
R["turn_on_all"] = {g: T.did(win, g, pd.Timestamp("2016-11-01")) for g in ["G1", "G2", "G3"]}
R["turn_on_by_bin"] = {b: {g: T.did(win[win.bin == b], g, pd.Timestamp("2016-11-01")) for g in ["G1", "G2", "G3"]} for b in ["narrow_lt_5c", "wide_ge_5c"]}
off = prep(T.load([f"2018{m:02d}" for m in range(4, 13)] + [f"2019{m:02d}" for m in range(1, 4)]))
pre18 = off[off.Date <= "2018-09-28"].copy(); pre18["lab1"] = pre18.label.str.split("|").str[-1]
a18 = pre18.groupby("Symbol").lab1.agg(lambda s: s.value_counts().idxmax())
off["grp"] = off.Symbol.map(a18); off = off[off.grp.notna()]
R["turn_off_all"] = {g: T.did(off, g, pd.Timestamp("2018-10-01")) for g in ["G1", "G2", "G3"]}
(ROOT / "results" / "tsp_did_heterogeneity.json").write_text(json.dumps(R, indent=2))
print("bins:", R["bin_counts_turn_on"])
for k in ["turn_on_all", "turn_off_all"]:
    print("==", k)
    for g, res in R[k].items():
        for y in ["log_quoted_spread", "log_eff_spread"]:
            r = res[y]; print(f"  {g} {y:18s} beta={r['beta']:+.4f} se={r['se']:.4f} p={r['p']:.4f} n={r['n_obs']}")
for b, d in R["turn_on_by_bin"].items():
    print("== turn_on", b)
    for g, res in d.items():
        for y in ["quoted_spread", "log_quoted_spread", "eff_spread", "log_eff_spread", "log_depth", "log_ex_shares"]:
            r = res.get(y)
            if r: print(f"  {g} {y:18s} beta={r['beta']:+.4f} se={r['se']:.4f} p={r['p']:.4f} stocks={r['n_stocks']}")
