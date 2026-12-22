"""Raw files -> one compact book per market. Usage: extract.py {ercot|isone} RAWDIR OUTDIR
Rows: participant x location x hour. q net cleared, s/d gross cleared supply/demand (0.001 MW). ISO-NE also qs (net submitted),
rows with only submitted MW have cl = 0; near = participant-hour has a segment priced within $5 of the hub LMP."""
import sys, os, glob, io, zipfile, json, datetime as dt
import numpy as np, pandas as pd
from multiprocessing import Pool
src, raw, out = sys.argv[1:4]
D0, D1 = pd.Timestamp("2024-08-01"), pd.Timestamp("2026-07-31")
DST = {pd.Timestamp(x) for x in ("2024-11-03", "2025-03-09", "2025-11-02", "2026-03-08")}
mw = lambda x: np.rint(x.astype(float) * 1000).astype("int64")
def ercot(f):
    P = []; day = None
    with zipfile.ZipFile(f) as z:
        for tag, sgn, col in (("EnergyOnlyOfferAwards", 1, "Energy Only Offer Award in MW"), ("EnergyBidAwards", -1, "Energy Only Bid Award in MW")):
            n = [x for x in z.namelist() if tag in x]; assert len(n) == 1, (f, n)
            d = pd.read_csv(z.open(n[0]), dtype=str); d.columns = [c.strip() for c in d.columns]
            days = d["Delivery Date"].unique(); assert len(days) == 1; day = pd.to_datetime(days[0]); v = mw(d[col])
            wrong = int((v * sgn < 0).sum())   # offers must be >= 0 and bids <= 0 as published
            P.append(pd.DataFrame(dict(i=d["QSE Name"].str.strip(), l=d["Settlement Point"].str.strip(), h=d["Hour Ending"].str.split(":").str[0].astype(int), s=np.abs(v) * (sgn > 0), d=np.abs(v) * (sgn < 0), wrong=wrong)))
    if not D0 <= day <= D1: return None
    x = pd.concat(P); info = dict(day=str(day.date()), raw=len(x), wrong=sum(p.wrong.iloc[0] for p in P), nozero=int(((x.s + x.d) > 0).sum()))
    x = x[(x.s + x.d) > 0]; g = x.groupby(["i", "l", "h"], sort=False)[["s", "d"]].sum().reset_index(); g["q"] = g.s - g.d; g["day"] = (day - D0).days
    return info, g
def isone(f):
    k = os.path.basename(f)[:8]; day = pd.Timestamp(k); p = f"{raw}/isone_lmp/{k}.csv"
    if not os.path.exists(p): return None
    L = [r.replace('"', "").split(",") for r in open(p) if "INTERNAL_HUB" in r]; lmp = {r[2]: float(r[6]) for r in L}
    d = pd.read_csv(io.StringIO("".join(r for j, r in enumerate(open(f)) if j == 4 or r.startswith('"D"'))), dtype=str, index_col=False)
    raw_n = len(d); d = d[d["Bid Type"].isin(["INC", "DEC"])].reset_index(drop=True); A = []
    for j in range(1, 51):
        a = d[[f"Segment {j} Price", f"Segment {j} MW"]]; ok = a.iloc[:, 1].notna()
        if not ok.any(): continue
        A.append(pd.DataFrame(dict(i=d["Masked Lead Participant ID"][ok], l=d["Masked Location ID"][ok], hh=d["Hour"][ok], inc=d["Bid Type"][ok] == "INC", pr=a.iloc[:, 0][ok].astype(float), m=mw(a.iloc[:, 1][ok]))))
    x = pd.concat(A); info = dict(day=str(day.date()), raw=raw_n, segments=len(x), negative=int((x.m < 0).sum()), noprice=int(x.pr.isna().sum()), nolmp=int((~x.hh.isin(list(lmp))).sum()))
    x["lm"] = x.hh.map(lmp); x = x[x.m > 0]; c = np.where(x.inc, x.pr <= x.lm, x.pr >= x.lm); x["h"] = x.hh.str[:2].astype(int)
    x["s"] = x.m * (c & x.inc); x["d"] = x.m * (c & ~x.inc); x["ss"] = x.m * x.inc; x["ds"] = x.m * ~x.inc; x["near"] = (x.pr - x.lm).abs() <= 5
    g = x.groupby(["i", "l", "h"], sort=False).agg(s=("s", "sum"), d=("d", "sum"), ss=("ss", "sum"), ds=("ds", "sum"), near=("near", "max")).reset_index()
    g["near"] = g.groupby(["i", "h"]).near.transform("max"); g["q"] = g.s - g.d; g["day"] = (day - D0).days
    return info, g
if __name__ == "__main__":
    F = sorted(glob.glob(f"{raw}/ercot/*.zip" if src == "ercot" else f"{raw}/isone_bids/*.csv"))
    with Pool(8) as p: r = [x for x in p.imap(ercot if src == "ercot" else isone, F, chunksize=4) if x]
    info = pd.DataFrame([a for a, _ in r]); dup = info.day.duplicated()
    if dup.any(): r = [x for x, b in zip(r, dup) if not b]     # republished day: first file kept, counted
    x = pd.concat([g for (a, g) in r if pd.Timestamp(a["day"]) not in DST], ignore_index=True)
    o = {c: x[c].to_numpy() for c in x.columns if c not in "il"}; names = {}
    for c in "il": o[c], u = pd.factorize(x[c], sort=True); names[c] = [str(v) for v in u]
    os.makedirs(out, exist_ok=True); np.savez(f"{out}/{src}.npz", **o); json.dump(names, open(f"{out}/{src}_names_PRIVATE.json", "w"))
    alld = {str(d.date()) for d in pd.date_range(D0, D1)}; miss = sorted(alld - set(info.day))
    q = dict(files=len(F), days=int(len(set(info.day))), missing=miss, duplicate_files=int(dup.sum()), rows=len(x), **{c: int(info[c].sum()) for c in info.columns if c != "day"})
    mon = np.array([d.year * 12 + d.month for d in pd.date_range(D0, D1)]); m = pd.DataFrame(dict(i=o["i"], m=mon[o["day"]])).drop_duplicates()
    ms = sorted(m.m.unique()); st = {b: set(m.i[m.m == b]) for b in ms}; seen = [len(st[a] & st[b]) / len(st[a]) for a, b in zip(ms, ms[1:])]
    q.update(participants=len(names["i"]), locations=len(names["l"]), months=len(ms), month_to_month_seen_min=min(seen), month_to_month_seen_median=float(np.median(seen)))
    json.dump(q, open(f"{out}/{src}_qa.json", "w"), indent=1); print(q)
