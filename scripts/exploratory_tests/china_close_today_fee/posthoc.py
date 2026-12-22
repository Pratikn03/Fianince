"""POST HOC, written after the frozen run. Same date rule as the scheduled cuts, in months without a fee change.

First trading day of each month, methanol (MA) and glass (FG): the contract five months from delivery against the other months,
none with a fee change in days -12..+10. A life-cycle effect behind the scheduled cuts would show here too.
"""
import json
import sys

import numpy as np
import pandas as pd

from analyze import did, liquid, panel
from events import load

work, out = sys.argv[1:3]
P = panel(f"{work}/quotes.csv")
f = load(f"{work}/fees.csv")
deliv = f.groupby("id").deliv.first()
R = f.pivot(index="date", columns="id", values="R").reindex(P["days"])
chg = (R.diff() != 0) & R.notna() & R.shift().notna()
D = P["days"]
rows = []
for t in range(24, len(D) - 11):
    if D[t].month == D[t - 1].month:
        continue
    for p in ("MA", "FG"):
        ids = [i for i in R.columns if i[:2] == p and deliv[i] > D[t + 10]]
        ids = [i for i in ids if pd.notna(R[i].iloc[t - 13]) and pd.notna(R[i].iloc[t + 10])]
        ids = [i for i in ids if not chg[i].iloc[t - 12 : t + 11].any()]
        gap = {i: (deliv[i].year - D[t].year) * 12 + deliv[i].month - D[t].month for i in ids}
        a = liquid(P, t, [i for i in ids if gap[i] == 5])
        c = liquid(P, t, [i for i in ids if gap[i] != 5])
        if a and c:
            rows.append({"p": p, "date": str(D[t].date()), "D": did(P, t, a, c), "delivery_month": int(a[0][3:5])})
d = pd.DataFrame(rows)
g = d[~d.delivery_month.isin([1, 5, 9])]
q = {}
ma = g[g.p == "MA"]
for nm, z in (("all", d), ("not_main_months", g), ("not_main_months_MA", ma), ("not_main_MA_2022_on", ma[ma.date > "2022"])):
    v = z.D.dropna()
    q[nm] = {"n": len(v), "mean": v.mean(), "sd": v.std(), "median": v.median(), "max": v.max()}
    q[nm]["share_above_1"] = float(np.mean(v > 1))
json.dump(q, open(f"{out}/posthoc.json", "w"), indent=1, default=float)
print(json.dumps(q, indent=1, default=float))
