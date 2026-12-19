#!/usr/bin/env python3
"""Share of stock-days with an NBBO quoted spread below $0.05, by assigned group, in the phase-in
post window (Nov 2016-Apr 2017) and the pre-pilot window (Apr-Sep 2016). Confirms that the B.I field
WA_NBBO_Spd behaves as a dollar spread (test stocks cannot quote inside a nickel after phase-in).
Output: results/tsp_tick_floor_check.json"""
import json, sys
from pathlib import Path
import pandas as pd
sys.path.insert(0, str(Path(__file__).resolve().parent))
import tsp_did as T
ROOT = Path(__file__).resolve().parents[2]
on = T.load([f"2016{m:02d}" for m in range(4, 13)] + [f"2017{m:02d}" for m in range(1, 5)])
pil = on[(on.Date >= "2016-10-01") & (on.Date <= "2016-12-31")].copy(); pil["lab1"] = pil.label.str.split("|").str[-1]
last_oct = pil[pil.Date == pil[pil.Date <= "2016-10-31"].Date.max()].set_index("Symbol").lab1
assign = pil.sort_values("Date").groupby("Symbol").lab1.last(); assign.update(last_oct)
on["grp"] = on.Symbol.map(assign); on = on[on.grp.notna() & on.quoted_spread.notna()]
out = {}
for name, (a, b) in {"pre_pilot_2016-04_09": ("2016-04-01", "2016-09-30"), "post_phase_in_2016-11_2017-04": ("2016-11-01", "2017-04-30")}.items():
    w = on[(on.Date >= a) & (on.Date <= b)]
    out[name] = {g: {"share_below_0.05": float((w[w.grp == g].quoted_spread < 0.0499).mean()), "stock_days": int((w.grp == g).sum())} for g in ["C", "G1", "G2", "G3"]}
(ROOT / "results" / "tsp_tick_floor_check.json").write_text(json.dumps(out, indent=2))
print(json.dumps(out, indent=1))
