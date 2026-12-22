"""Precision and predicted size, before the plan is frozen. Uses placebo windows only: none touches July-December 2024, none contains
a tax change, nothing after 31 January 2026 is opened. usage: python -I design.py NSEDIR"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import scipy.stats as st  # noqa: E402
from core import BLIND, COLS, EVENT, LAST, estimate, outcomes, placebos, precision, reference, windows  # noqa: E402

x, y, bad, short = outcomes(sys.argv[1], "20260131")
n = int(((y.index >= EVENT) & (y.index <= LAST)).sum())
w = windows(y.index, EVENT, n)
print("days", len(y), "unreadable", bad, "short sessions", short)
print("event window: N =", n, "pre", y.index[w[0]].date(), y.index[w[1] - 1].date(), "post", y.index[w[2]].date(), y.index[w[3] - 1].date())
y.loc[(y.index >= BLIND[0]) & (y.index <= BLIND[1])] = np.nan  # the event half-year cannot be used by anything below
ref = reference()
print("reference sizes", {k: round(v, 3) for k, v in ref.items()})
for m in (n, 21):
    p, k = placebos(y, m)
    print("window length", m, "placebos", len(p), "non-overlapping", k)
    for c in COLS:
        q = precision(p[c], k)
        print(f"  {c}: mean {p[c].mean():+.4f} se {q['se']:.4f} half-width {q['half_width']:.4f} MDE80 {q['mde80']:.4f}")
    if m == n:
        s = precision(p.D, k)["se"]
        t = st.t.ppf(0.975, k - 1)
        for r in ("D_mid_tax_only", "D_high_tax_only"):
            z = ref[r] / s
            print(f"  power against {r} ({ref[r]:+.3f}): {st.nct.cdf(-t, k - 1, z) + st.nct.sf(t, k - 1, z):.3f}")
v = y.copy()
a = windows(v.index, np.datetime64("2019-05-01"), n)
v.iloc[a[2] : a[3], v.columns.get_loc("D")] -= 0.2
print("self-test: injected -0.2, recovered", round(float(estimate(v, a).D - estimate(y, a).D), 9))
