"""Independent check of a1/a2 point estimates (ISO-NE): pandas for the rows, statsmodels GLM for the fit. Usage: check_slope.py EXTRACTDIR"""
import sys, numpy as np, pandas as pd, statsmodels.api as sm
Z = np.load(f"{sys.argv[1]}/isone.npz"); d = pd.DataFrame({k: Z[k] for k in ("i", "l", "day", "h", "q", "s", "d")}); d = d[(d.s + d.d) > 0]
g = d.groupby(["i", "day", "h"]); d["n"] = g.q.transform("size"); d["tot"] = g.q.transform("sum")
hrs = d[d.n >= 3].drop_duplicates(["i", "day", "h"]).groupby("i").size(); G = d.groupby("i")[["s", "d"]].sum(); ok = G.index[(G.min(axis=1) >= .1 * G.sum(axis=1)) & (hrs.reindex(G.index).fillna(0) >= 200)]
x = d[d.i.isin(ok) & (d.n >= 3) & (d.q != 0)]; r = x.assign(z=x.tot == x.q).groupby(["i", "day", "h"]).agg(y=("z", "mean"), n=("n", "first")).reset_index(); r["lm"] = np.log(r.n - 1)
print("a1", sm.GLM(r.y, sm.add_constant(r[["lm"]]), family=sm.families.Poisson()).fit().params["lm"])
k = r[r.groupby("i").y.transform("sum") > 0]; D = pd.get_dummies(k.i, dtype=float); D["lm"] = k.lm; print("a2", sm.GLM(k.y, D, family=sm.families.Poisson()).fit(maxiter=200).params["lm"], len(ok), len(r))
