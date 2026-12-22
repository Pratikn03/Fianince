"""Implementation B: own reading of the raw CSVs, own benefit measure, weighted fractional logit. Usage: second.py RAW"""
import sys, zipfile, csv, io, collections, datetime
import numpy as np, statsmodels.api as sm
raw = sys.argv[1]; Sup = collections.defaultdict(float); Off = collections.defaultdict(float); days = collections.defaultdict(set); phys = set(); W = collections.defaultdict(float)
ym = [(2009, m) for m in range(8, 13)] + [(2010, m) for m in range(1, 13)] + [(2011, m) for m in range(1, 10)]
for y, m in ym:
    win = "phys" if (y, m) < (2010, 4) else "ben" if (y, m) < (2010, 10) else "base" if (y, m) < (2011, 4) else "post"
    with zipfile.ZipFile(f"{raw}/{y}{m:02d}_bids_cb_csv.zip") as z:
        for n in z.namelist():
            seen = set(); H = collections.defaultdict(lambda: [0., 0.])
            with z.open(n) as f:
                it = csv.reader(io.TextIOWrapper(f, "utf-8-sig", errors="replace")); next(it)
                for r in it:
                    if len(r) < 8: continue
                    t = r[6].strip()
                    if t in "FP" and t:
                        if win != "post": phys.add(r[1].strip())
                        continue
                    if win == "phys" or t not in ("I", "D"): continue
                    try: q = abs(float(r[4]))
                    except ValueError: continue
                    if q == 0: continue
                    k = tuple(r)
                    if k in seen: continue
                    seen.add(k); H[r[1].strip(), r[2].strip()][t == "D"] += round(q, 1)
            for (c, h), (a, b) in H.items():
                W[win, c] += a
                if win == "ben": Off[c] += min(a, b)
                if a > 0: days[win, c].add(h[:10])
ids = sorted(c for w, c in list(days) if w == "ben" and len(days["ben", c]) >= 20 and len(days["base", c]) >= 10)
b = np.array([Off[c] / W["ben", c] for c in ids]); B = np.array([W["base", c] for c in ids]); P = np.array([W["post", c] for c in ids]); ph = np.array([c in phys for c in ids], float)
X = np.column_stack([b, np.ones(len(b)), ph]); n = len(b); w = (B + P) / (B + P).mean()
r = sm.GLM(P / (B + P), X, family=sm.families.Binomial(), var_weights=w).fit(tol=1e-13, maxiter=200)
p = r.fittedvalues; Hs = np.linalg.inv((X * (w * p * (1 - p))[:, None]).T @ X); u = X * (w * (P / (B + P) - p))[:, None]; se = (Hs @ u.T @ u @ Hs * n / (n - 1))[0, 0] ** .5
print("n", n, "beta", r.params[0], "se", se, "base", B.sum(), "post", P.sum())
