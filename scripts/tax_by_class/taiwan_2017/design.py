"""Precision from days up to 27 April 2017 only (the last session before the cut). Never opens a later file.
usage: python -I design.py RAWDIR DEVCACHE"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import scipy.stats as ss
from core import adjust, dealers, hac, monthly, panel, placebo, ranges, turnover

RAW, CACHE = sys.argv[1:3]
LAST, FIRST = "20170427", "2015-06-01"
y, stock, x = panel(RAW, CACHE, LAST)
y = y[y.index >= FIRST]
assert y.index.max() <= np.datetime64("2017-04-27")
print("days", len(y), y.index.min().date(), y.index.max().date())
a, b = adjust(y, y.index)
print("mean margin bp", round(y.m.mean(), 2), "coef", np.round(b, 3))
print("by quarter", y.m.groupby(y.index.to_period("Q")).mean().round(1).to_dict())


def show(name, v):
    v = np.asarray(v, float)
    ac = [round(float(np.corrcoef(v[k:], v[:-k])[0, 1]), 2) for k in (1, 2, 5, 10, 20)]
    for n in (40, 60, 80, 120):
        if len(v) < 2 * n + 10:
            continue
        p = placebo(v, n)
        k = len(v) // (2 * n)
        t = ss.t.ppf(0.975, max(k - 1, 1))
        nw = np.sqrt(2 * hac(v, 10) / n)
        print(f"  {name:12s} n={n:3d} daily sd {v.std():7.3f} placebo sd {p.std(ddof=1):6.3f} max|p| {np.abs(p).max():6.3f} "
              f"windows {len(p)} non-overlapping {k} t {t:.2f} HAC se {nw:6.3f}")
    print("      autocorrelation 1,2,5,10,20:", ac)


show("margin raw", y.m)
show("margin adj", a)
show("log value", y.lv)
show("log share", np.log(y.share))
z = ranges(CACHE, "20160701", "20161230")
z = z[z.n > 100]
s = stock[stock.date >= FIRST].copy()
s["range"] = s.code.map(z.range)
s = s[(~s.code.str.startswith(("00", "91"))) & s.range.notna()]
code = s.groupby("code").range.first()
q = code.quantile([1 / 3, 2 / 3]).to_numpy()
print("range cuts", q, "stocks", len(code))
s["g"] = np.where(s.range <= q[0], "lo", np.where(s.range > q[1], "hi", "mid"))
g = s.groupby(["date", "g"])[["b", "s"]].sum().unstack()
show("lo-hi value", np.log(g["b"]["lo"]) - np.log(g["b"]["hi"]))
for k in ("lo", "mid", "hi"):
    mk = (g["s"][k] / g["b"][k] - 1) * 1e4
    print("  margin", k, round(mk.mean(), 1), "sd", round(mk.std(), 1), "share", round((g["b"][k] / g["b"].sum(axis=1)).mean(), 3))
tv = turnover([CACHE], dict(zip(code.index, np.where(code <= q[0], "lo", np.where(code > q[1], "hi", "mid")), strict=True)), "20150601", "20161230")
ls = np.log((g["b"] + g["s"]) / 2 / tv.reindex(g.index)).dropna()
print("day-trade share of turnover", np.exp(ls).mean().round(3).to_dict())
show("hi-lo share", ls.hi - ls.lo)
if os.path.isdir(RAW + "/BFI82U"):
    d = dealers(RAW, LAST)
    d = d[d.index >= FIRST]
    f = monthly([CACHE, RAW], "FMTQIK", LAST)[1].reindex(d.index)
    pr = d.PROP_B + d.PROP_S
    show("prop share", np.log(pr / (2 * f)))
    show("prop-hedge", np.log(pr / (d.HEDGE_B + d.HEDGE_S)))
    print("prop share of turnover", round(float((pr / (2 * f)).mean()), 4))
