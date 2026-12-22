"""Precision from windows that end before the tax rise was announced (24 Feb 2021). usage: python -I hk_design.py HKDIR"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scipy.stats as st
from hk_core import *
C, V, tax = load(sys.argv[1], "2021-02-23")
print("days", len(C), C.index[0].date(), C.index[-1].date(), "groups", tax.value_counts().to_dict())
t0s = range(TR + PRE + GAP + 1, len(C) - POST, 20)
pl = pd.DataFrame({str(C.index[t].date()): stats(C, V, tax, t) for t in t0s}).T
k = (len(C) - TR - 1) // (PRE + GAP + POST); t = st.t.ppf(.975, k - 1); t8 = st.t.ppf(.8, k - 1)
print("placebo windows", len(pl), "non-overlapping", k, "stocks", pl.n.min(), pl.n.max(), "exempt", pl.n_ex.min(), pl.n_ex.max())
for c in ("slope", "terc", "slope_ex", "agg", "share_low"):
    q = pl[c].dropna(); sd = q.std(ddof=1); f = np.sqrt(1 + 1 / k)
    print(f"{c}: mean {q.mean():+.3f} sd {sd:.3f}  single-event MDE80 {(t+t8)*sd*f:.3f}; two-event signed mean MDE80 {(t+t8)*sd/np.sqrt(2):.3f}")
s = cross(C, V, len(C) - POST); s = s[s.index.map(tax) == "taxed"]
print("last pre-event window: daily sd quantiles", s.sd.quantile([.05, .17, .5, .83, .95]).round(4).to_dict(), "z", s.z.quantile([.17, .5, .83]).round(4).to_dict())
