"""Reduce each monthly bid archive to participant-hour virtual totals and netting-atom counts.
Usage: python -I extract.py RAWDIR OUTDIR [YYYYMM ...]   (data only: nothing in the files is executed)"""
import sys, os, zipfile, pickle
from multiprocessing import Pool
import numpy as np, pandas as pd
raw, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True)
BINS = [1, 2, 3, 6, 11, 26, 10**9]; LAB = ["1", "2", "3-5", "6-10", "11-25", "26+"]
def tenths(x): return np.rint(x * 10).astype("int64")
def atom(v, keys):
    """v: mp, node, q (signed tenths). Share of non-zero positions whose other-node net is exactly zero."""
    g = v.groupby(["mp"] + keys + ["node"], sort=False)["q"].sum().reset_index()
    k = g.groupby(["mp"] + keys, sort=False)["q"]
    g["tot"] = k.transform("sum"); g["n"] = k.transform("size")
    g = g[g.q != 0]; z = (g.tot - g.q) == 0; w = g.q.abs()
    b = pd.cut(g.n, BINS, right=False, labels=LAB)
    return pd.DataFrame(dict(b=b, pos=1, zpos=z.astype(int), mwh=w / 10, zmwh=w * z / 10)).groupby("b", observed=False).sum()
def month(ym):
    days, parts, phys, info = [], [], set(), dict(rows=0, dup=0, badrows=0, neg=0, types={})
    with zipfile.ZipFile(os.path.join(raw, ym + "_bids_cb_csv.zip")) as z:
        for n in sorted(z.namelist()):
            if not n.lower().endswith(".csv"): continue
            with z.open(n) as f:
                d = pd.read_csv(f, encoding="utf-8-sig", dtype=str, on_bad_lines="skip", index_col=False)
            d.columns = [c.strip() for c in d.columns]
            info["rows"] += len(d); k = d.duplicated(); info["dup"] += int(k.sum()); d = d[~k]
            t = d["Type of Bid"].str.strip()
            for a, c in t.value_counts().items(): info["types"][a] = info["types"].get(a, 0) + int(c)
            phys |= set(d.loc[t.isin(["F", "P"]), "Market Participant Code"].str.strip().dropna())
            m = t.isin(["I", "D"]); d = d[m]; t = t[m]
            mw = pd.to_numeric(d["MW"], errors="coerce"); dt = pd.to_datetime(d["Date/Time Beginning (EST)"], format="mixed", errors="coerce")
            ok = mw.notna() & dt.notna() & d["Market Participant Code"].notna(); info["badrows"] += int((~ok).sum())
            info["neg"] += int((mw < 0).sum())
            v = pd.DataFrame(dict(mp=d["Market Participant Code"].str.strip(), node=d["Bid ID"].str.strip(), day=dt.dt.normalize(), h=dt.dt.hour, sup=t == "I", x=tenths(mw.abs().fillna(0))))[ok]
            days.append(n[:8]); parts.append(v[v.x > 0])
    v = pd.concat(parts, ignore_index=True)
    v["S"] = v.x * v["sup"]; v["D"] = v.x * ~v["sup"]; v["q"] = v.S - v.D
    nd = v.groupby(["mp", "day", "h", "node"], sort=False)[["S", "D"]].sum().reset_index()
    nd["On"] = np.minimum(nd.S, nd.D)
    ph = nd.groupby(["mp", "day", "h"], sort=False).agg(S=("S", "sum"), D=("D", "sum"), On=("On", "sum"), nodes=("node", "size")).reset_index()
    at = {p: atom(v[["mp", "day", "h", "node", "q"]], k) for p, k in (("hour", ["day", "h"]), ("day", ["day"]), ("month", []))}
    r = dict(ym=ym, days=days, phys=phys, info=info, ph=ph, atom=at, nodes=set(v.node), mpnode=set(zip(v.mp, v.node)))
    pickle.dump(r, open(os.path.join(out, ym + ".pkl"), "wb")); return ym, len(days), info
if __name__ == "__main__":
    ms = sys.argv[3:] or sorted(f[:6] for f in os.listdir(raw) if f.endswith("_bids_cb_csv.zip"))
    with Pool(3) as p:
        for r in p.imap_unordered(month, ms): print(*r, flush=True)
