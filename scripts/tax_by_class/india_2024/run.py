"""Frozen analysis of India's 1 October 2024 tax rise; run once after the freeze. usage: python -I run.py NSEDIR OUT.json"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
import pandas as pd  # noqa: E402
from core import COLS, EVENT, LAST, estimate, interval, outcomes, placebos, reference, windows  # noqa: E402

for line in open(os.path.join(HERE, "PLAN.sha256")):
    if line.strip() and not line.startswith("#"):
        h, name = line.split()
        assert hashlib.sha256(open(os.path.join(HERE, name), "rb").read()).hexdigest() == h, name + " changed after the freeze"

x, y, bad, short = outcomes(sys.argv[1], "20260131")
n = int(((y.index >= EVENT) & (y.index <= LAST)).sum())
ALL = COLS + ["FI", "FS", "OI", "OS", "VFI", "VFS", "VOI", "VOS"]


def test(cols, day, n_post, n_pre=None, gap=0):
    w = windows(y.index, day, n_post, n_pre, gap)
    p, k = placebos(y, n_post, n_pre, gap)
    e = estimate(y, w)
    days = [str(y.index[i].date()) for i in (w[0], w[1] - 1, w[2], w[3] - 1)]
    return {"days": days, **{c: interval(e[c], p[c], k) for c in cols}}, p


main, pl = test(ALL, EVENT, n)
r, ref = main["D"], reference()
target = ref["D_mid_tax_only"]
signs = {np.sign(v) for k, v in ref.items() if k.startswith("D_")}
gates = {"G1_detectable_at_most_reference": bool(r["mde80"] <= abs(target)), "G2_one_predicted_sign": len(signs) == 1}
sig = (r["lo"] > 0 or r["hi"] < 0) and r["p_rank"] < 0.05

pre_start = y.index[windows(y.index, EVENT, n)[0]]
lead, _ = test(["D", "F"], pre_start, n)
c1 = lead["D"]["p_t"] > 0.05
c2 = main["I"]["est"] < 0 and main["S"]["est"] < 0
c3 = main["F"]["est"] < 0
if sig and r["est"] < 0 and c1 and c2 and c3:
    old = "SUPPORTS"
elif sig and r["est"] > 0 and c1:
    old = "AGAINST"
elif not sig and r["lo"] > target:
    old = "NULL"
else:
    old = "UNINFORMATIVE"
verdict = old if all(gates.values()) else "UNINFORMATIVE"

wk = int(((y.index >= EVENT) & (y.index <= "2024-11-19")).sum())
octo = int(((y.index >= EVENT) & (y.index <= "2024-10-31")).sum())
gap = int(((y.index >= "2024-07-23") & (y.index < EVENT)).sum())
second = {
    "centred_on_placebo_mean": {c: main[c]["est"] - float(pl[c].mean()) for c in ("D", "F", "O")},
    "to_19_nov": test(["D", "I", "S", "F"], EVENT, wk)[0],
    "october_only": test(["D", "I", "S", "F"], EVENT, octo)[0],
    "base_before_budget": test(["D", "I", "S", "F"], EVENT, n, n, gap)[0],
}
w = windows(y.index, EVENT, n)
shares = {}
for p in ("FI", "FS", "OI", "OS"):
    a, b = x.iloc[w[0] : w[1]], x.iloc[w[2] : w[3]]
    shares[p] = {c: [float(z[c, p].sum() / z["TOTAL", p].sum()) for z in (a, b)] for c in ("PRO", "FII", "CLIENT", "DII")}
frozen = [q.strip("# \n") for q in open(os.path.join(HERE, "PLAN.sha256")) if q.startswith("#")][0]
res = {
    "status": "exploratory, not registered, not blind; " + frozen,
    "run_utc": pd.Timestamp.now("UTC").strftime("%Y-%m-%dT%H:%M:%SZ"),
    "verdict": verdict,
    "gates": gates,
    "label_without_gates": old,
    "reference": ref,
    "trading_days_each_side": n,
    "primary": main,
    "checks": {"C1_lead": lead, "C1": bool(c1), "C2_legs": bool(c2), "C3_futures": bool(c3)},
    "secondary": second,
    "shares_pre_post": shares,
    "seen_before_freeze": {"D_three_months": -0.004517487428967071, "lo": -0.16193208681628943, "hi": 0.1528971119583553},
}
json.dump(res, open(sys.argv[2], "w"), indent=1)
print(json.dumps(res, indent=1))
