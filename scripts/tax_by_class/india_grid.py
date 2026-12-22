"""Choice of window and outcome by placebo precision only (no window contains a tax change; nothing after 31 Jan 2026 is opened).
usage: python -I india_grid.py NSEDIR"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scipy.stats as st
from india_core import *
x, bad, short = load(sys.argv[1], "20260131"); y = series(x); print(x.index[-1].date())
for n in (1, 2, 3):
    for gap in (0, 1, 2, 3):
        pl = placebos(y, gap, "2026-01", n=n); k = blocks(pl, 2 * n + gap); f = (st.t.ppf(.975, k - 1) + st.t.ppf(.8, k - 1)) * np.sqrt(1 + 1 / k)
        print(f"n={n} gap={gap} blocks={k} MDE80:", {c: round(float(f * pl[c].std(ddof=1)), 3) for c in ("D", "I", "S", "F", "FI", "FS", "DFII")})
