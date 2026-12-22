"""Post-hoc (A2): proprietary share of futures by trading days to monthly expiry (last Tuesday, or the day before if closed)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from india_core import *
x, _, _ = load(sys.argv[1], "20260630"); y = series(x)["2025-10-01":]; ex = []
for m in pd.period_range("2025-09", "2026-07", freq="M"):
    t = m.to_timestamp("M").normalize()
    while t.weekday() != 1: t -= pd.Timedelta(days=1)
    ex.append(t)
def cyc(d): return next(e for e in ex if e >= d)
c = pd.Series([cyc(d) for d in y.index], y.index); k = y.groupby(c.values).cumcount(ascending=False)
t = pd.DataFrame({"F": y.F, "D": y.D, "c": c.dt.strftime("%y-%m-%d"), "k": k})
print(t.pivot(index="k", columns="c", values="F").round(2).to_string())
pre = t["2026-01-01":"2026-03-31"]; base = pre[pre.index < "2026-03-10"].groupby("k")[["F", "D"]].mean()
for a, b, n in (("2026-03-10", "2026-03-20", "10-20 Mar"), ("2026-03-23", "2026-03-30", "23-30 Mar"), ("2026-04-01", "2026-04-10", "1-10 Apr"), ("2026-04-01", "2026-06-30", "Apr-Jun")):
    w = t[a:b]; print(n, "minus same distance to expiry in Jan-9 Mar:", (w[["F", "D"]] - base.reindex(w.k).values).mean().round(3).to_dict(), len(w))
