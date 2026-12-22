"""Checker's own recomputation from the raw T86 files. No session after 2018-12-28 is opened."""
import glob
import gzip
import json
import os
import sys

import numpy as np
import scipy.stats as ss

B = os.path.expanduser("~/Downloads/Machine_Markets_Local_Backups/")
rows = {}
for p in glob.glob(B + "P1T_raw_dev_2013_2016/T86/*.gz") + glob.glob(B + "taiwan_2018_dealers/T86/*.gz"):
    d = os.path.basename(p)[:8]
    if not "20141201" <= d <= "20181228":
        continue
    j = json.load(gzip.open(p))
    assert j["date"] == d
    f = [x.strip() for x in j["fields"]]
    b, s = f.index("自營商買進股數(自行買賣)"), f.index("自營商賣出股數(自行買賣)")
    m = g = 0
    for r in j["data"]:
        c = r[0].strip()
        if len(c) == 4 and c.isdigit() and c[0] != "0" and not c.startswith("91"):
            x, y = int(r[b].replace(",", "")), int(r[s].replace(",", ""))
            m += 2 * min(x, y)
            g += x + y
    rows[d] = (m, g)
days = sorted(rows)
a = np.array([rows[d] for d in days], float)
k = sum(d < "20180428" for d in days)


def lv(i, n):
    return np.log(a[i:i + n, 0].sum() / a[i:i + n, 1].sum())


def st(i, n=60):
    return lv(i, n) - lv(i - n, n)


e = st(k)
print("sessions", len(days), "pre", k, "windows", days[k - 60], days[k - 1], days[k], days[k + 59], "est", e)


def show(name, z, df):
    z = np.array(z)
    r = np.sqrt((z ** 2).mean())
    t = ss.t.ppf(.975, df)
    print(f"{name}: n {len(z)} rms {r:.4f} ci [{e - t * r:.3f}, {e + t * r:.3f}] p {2 * ss.t.sf(e / r, df):.3f} max {abs(z).max():.3f} rank {(1 + (abs(z) >= e).sum()) / (1 + len(z)):.3f}")


idx = list(range(60, k - 59, 5))
show("frozen grid", [st(i) for i in idx], 6)
cut = sum(d < "20170428" for d in days)
show("excluding windows spanning the 28 Apr 2017 cut", [st(i) for i in idx if i + 60 <= cut or i - 60 >= cut], 5)
show("every session", [st(i) for i in range(60, k - 59)], 6)
dis = [i for i in range(k - 60, 59, -120)]
show("disjoint pairs, counted back from the event", [st(i) for i in dis], len(dis))
print([(days[i], round(st(i), 3)) for i in dis])
for q in range(0, 120, 20):
    dd = [i for i in range(k - 60 - q, 59, -120)]
    show(f"disjoint pairs, offset {q}", [st(i) for i in dd], len(dd))
print("equal-day mean of log ratio", np.log(a[k:k + 60, 0] / a[k:k + 60, 1]).mean() - np.log(a[k - 60:k, 0] / a[k - 60:k, 1]).mean())
json.dump({"est": e}, open(sys.argv[1], "w"))
