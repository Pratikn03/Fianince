"""PRE-EVENT ONLY: how much of the placebo spread is wallet sampling noise, and what more wallets would buy."""
import analyze as A
import numpy as np
from common import DATA, pload
from scipy import stats

cond = pload(f"{DATA}/cond.pkl")
P = [A.load(p, cond) for p in A.PLACEBO]
rng = np.random.default_rng(0)
for name, (who, part) in A.VARIANTS.items():
    Y = [A.index(A.cells(d, A.pick(d, who)), part) for d in P]
    W = A.weights(Y)
    b = np.array([A.slope(y, W, A.X) for y in Y])
    s = []
    for d in P:
        k, n = A.pick(d, who), len(d["cls"])
        s.append(np.var([A.slope(A.index(A.cells(d, k, np.bincount(rng.integers(0, n, n), minlength=n) * 1.), part), W, A.X) for _ in range(100)], ddof=1))
    tot, sam = b.var(ddof=1), np.mean(s)
    m = (stats.t.ppf(.975, 4) + stats.t.ppf(.8, 4)) * np.sqrt(1.2)
    print(f"{name:55s} sd {tot**.5:.4f} sampling {sam**.5:.4f} MDE now {m*tot**.5:.3f} with 4x wallets {m*np.sqrt(max(tot-sam*.75, sam*.25)):.3f} lag1 {np.corrcoef(b[1:], b[:-1])[0,1]:.2f} lag2 {np.corrcoef(b[2:], b[:-2])[0,1]:.2f} trend p {stats.linregress(range(10), b).pvalue:.2f}")
