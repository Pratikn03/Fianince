"""Precision from placebo dates only, before the plans are frozen. Never opens files after 31 Jan 2026 and never forms a window
that contains a tax change. usage: python -I india_design.py NSEDIR"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.stats as st
from india_core import *
x, bad, short = load(sys.argv[1], "20260131"); y = series(x)
print("days", len(x), "unreadable", bad, "short sessions dropped", short)
print("days per year", x.groupby(x.index.year).size().to_dict())
pl = placebos(y, 0, "2026-01"); k = blocks(pl, 6); t = st.t.ppf(.975, k - 1); f = np.sqrt(1 + 1 / k)
print("placebo windows", len(pl), "non-overlapping", k, pl.index[0], pl.index[-1])
for c in ("D", "I", "S", "F", "O", "FI", "FS", "DFII"):
    sd = pl[c].std(ddof=1); print(f"  {c}: mean {pl[c].mean():+.3f} sd {sd:.3f} 95% half-width {t*sd*f:.3f} MDE80 {(t + st.t.ppf(.8, k-1))*sd*f:.3f}")
z = x.copy(); m = (z.index >= "2019-04-01") & (z.index < "2019-07-01")                # self-test: remove 20 log points of proprietary futures volume
for p in ("FI", "FS"):
    n = z.loc[m, ("PRO", p)] * np.exp(-.2); z.loc[m, ("TOTAL", p)] += n - z.loc[m, ("PRO", p)]; z.loc[m, ("PRO", p)] = n
g = delta(series(z), "2019-01", "2019-04").D - delta(y, "2019-01", "2019-04").D; print("self-test: injected -0.200, recovered", round(g, 6)); assert abs(g + .2) < 1e-9
fy = x[(x.index >= "2023-04-01") & (x.index <= "2024-03-31")]
v = {c: float(fy[c].sum().sum()) for c in ("CLIENT", "DII", "FII", "PRO")}
print("FY24 long+short contracts", v)
print("FY24 gross profit per contract, Rs: PRO", 33000e7 / v["PRO"], "FII", 28000e7 / v["FII"], "CLIENT+DII", -61000e7 / (v["CLIENT"] + v["DII"]))
