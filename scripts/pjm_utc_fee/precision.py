"""Precision, from reports whose data end on 30 September 2020 only. Writes precision.json next to this file."""
import json, math, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gradient as G, tables
DROP = ["NORTHWEST", "SOUTHIMP", "SOUTHEXP"]
out = {"placebo_" + n: G.estimate(G.sample(r, DROP)) for n, r in
       [("2018_to_2019", "2019q3-som-pjm-sec3"), ("2019_to_2020", "2020q3-som-pjm-sec3")]}
s = math.sqrt(np.mean([v["sigma"] ** 2 for v in out.values()]))
base = [(c, k, min(max(p / m, -.5), 1.5), m) for c, (a, b) in tables.paths("2020q3-som-pjm-sec3").items()
        for k, (m, p) in b["rows"].items() if not any(d in k[0] + k[1] for d in DROP)]
cens = 1 - np.mean([v["observed"] / v["n"] for v in out.values()])
rng, est = np.random.default_rng(1), []
from scipy.stats import norm
for _ in range(2000):                      # event-year margins, no true slope, same noise and share below the floor
    y = rng.normal(0, s, len(base)); fl = norm.ppf(cens) * s
    rows = [(c, k, m, max(v, fl), v > fl, w) for (c, k, m, w), v in zip(base, y)]
    X, yy, seen = G.design(rows)
    if seen.sum() > 6: est.append(G.fit(X, yy, seen)[0])
sd = float(np.std(est))
out["event_design"] = dict(paths=len(base), margin_sd=float(np.std([b[2] for b in base])), margins=[round(b[2], 3) for b in base],
                           noise=s, share_below_floor=float(cens), se=sd, mde=2.8 * sd)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "precision.json"), "w"), indent=1, default=float)
print(json.dumps(out, indent=1, default=float))
