"""Shared pieces for the Indian futures-tax tests. Import by path; no contents are printed."""
import csv, glob, os
import numpy as np, pandas as pd
CH = ["2012-07", "2013-06", "2016-06", "2023-04", "2024-10", "2026-04"]          # months with a securities transaction tax change
EV = {"2026": dict(pre="2026-01", post="2026-04", gap=0, dose=3.0), "2013": dict(pre="2013-03", post="2013-06", gap=0, dose=-0.7),
      "2024": dict(pre="2024-07", post="2024-10", gap=0, dose=0.75), "2023": dict(pre="2023-01", post="2023-04", gap=0, dose=0.25)}
ANN = {"2026": ("2025-11", 2), "2013": ("2012-12", 3)}                              # pre window that ends before the announcement, and gap
def load(d, last):
    """class volumes (long + short contracts) by day; files dated after `last` (YYYYMMDD) are not opened"""
    out, bad = [], []
    for f in sorted(glob.glob(d + "/pv/*.csv")):
        s = os.path.basename(f)[:8]
        if s > last: break
        rows = list(csv.reader(open(f, encoding="latin-1")))
        hi = next((i for i, r in enumerate(rows) if r and r[0].strip().upper().replace("_", " ") == "CLIENT TYPE"), None)
        if hi is None: bad.append(s); continue
        h = [x.strip() for x in rows[hi]]; rec = {"date": s}
        try:
            for r in rows[hi + 1:]:
                c = r[0].strip().upper()
                if c not in ("CLIENT", "DII", "FII", "PRO", "TOTAL"): continue
                v = {k: float(x.replace(",", "") or 0) for k, x in zip(h[1:], r[1:]) if k}
                rec[c, "FI"] = v["Future Index Long"] + v["Future Index Short"]
                rec[c, "FS"] = v["Future Stock Long"] + v["Future Stock Short"]
                rec[c, "OI"] = sum(v[f"Option Index {a} {b}"] for a in ("Call", "Put") for b in ("Long", "Short"))
                rec[c, "OS"] = sum(v[f"Option Stock {a} {b}"] for a in ("Call", "Put") for b in ("Long", "Short"))
            assert ("PRO", "OS") in rec and ("TOTAL", "OS") in rec
            for p in ("FI", "FS", "OI", "OS"):
                assert abs(sum(rec[c, p] for c in ("CLIENT", "DII", "FII", "PRO")) - rec["TOTAL", p]) <= 4
        except Exception: bad.append(s); continue
        out.append(rec)
    x = pd.DataFrame(out); x.index = pd.to_datetime(x.pop("date")); x.columns = pd.MultiIndex.from_tuples(x.columns)
    t = x["TOTAL", "FS"]; keep = t >= 0.2 * t.rolling(41, center=True, min_periods=10).median()     # drops short special sessions
    return x[keep], bad, int((~keep).sum())
def series(x):
    y = pd.DataFrame(index=x.index)
    for p in ("FI", "FS", "OI", "OS"):
        y[p] = np.log(x["PRO", p] / (x["TOTAL", p] - x["PRO", p]))
        y["V" + p] = np.log(x["TOTAL", p])
        y["FII" + p] = np.log(x["PRO", p] / x["FII", p])
    y["I"], y["S"] = y.FI - y.OI, y.FS - y.OS
    y["D"] = (y.I + y.S) / 2; y["F"] = (y.FI + y.FS) / 2; y["O"] = (y.OI + y.OS) / 2
    y["DFII"] = (y.FIIFI - y.FIIOI + y.FIIFS - y.FIIOS) / 2
    return y
def M(a, k=0): return pd.Period(a, "M") + k
def win(y, start, n=3): p = y.index.to_period("M"); return y[(p >= M(start)) & (p < M(start) + n)]
def delta(y, pre, post, n=3): return win(y, post, n).mean() - win(y, pre, n).mean()
def placebos(y, gap, last, first="2012-01", n=3):
    """same-shape windows with no tax change inside (pre start, post end]; post end <= last"""
    r, a = {}, M(first)
    while a + 2 * n + gap - 1 <= M(last):
        e = a + 2 * n + gap - 1
        if not any(a < M(c) <= e for c in CH) and win(y, a, n).shape[0] >= 14 * n and win(y, a + n + gap, n).shape[0] >= 14 * n:
            r[str(a + n + gap)] = delta(y, a, a + n + gap, n)
        a += 1
    return pd.DataFrame(r).T
def blocks(pl, length):
    """number of non-overlapping windows that fit among the placebo dates"""
    k, lastp = 0, None
    for s in pl.index:
        if lastp is None or (M(s) - lastp).n >= length: k += 1; lastp = M(s)
    return k
