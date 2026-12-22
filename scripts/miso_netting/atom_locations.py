"""Amendments 3 and 4. Usage: atom_locations.py RAW EXTRACT RESULTS"""
import sys, os, json, pickle, zipfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import numpy as np, pandas as pd
LAB = ["1", "2", "3-5", "6-10", "11-25", "26+"]; BINS = [1, 2, 3, 6, 11, 26, 10**9]
raw, ex, res = sys.argv[1:4]
def tab(v, keys):
    g = v.groupby(keys + ["loc"], sort=False).q.sum().reset_index(); k = g.groupby(keys, sort=False).q
    g["tot"] = k.transform("sum"); g["n"] = k.transform("size"); g = g[g.q != 0]; z = g.tot == g.q; w = g.q.abs() / 10
    return pd.DataFrame(dict(b=pd.cut(g.n, BINS, right=False, labels=LAB), pos=1, zpos=z.astype(int), mwh=w, zmwh=w * z)).groupby("b", observed=False).sum()
def month(m):
    H = Dd = 0; off = []; nl = []
    with zipfile.ZipFile(f"{raw}/{m}_bids_cb_csv.zip") as z:
        for n in sorted(z.namelist()):
            d = pd.read_csv(z.open(n), encoding="utf-8-sig", dtype=str, usecols=range(8), index_col=False); d.columns = ["r", "mp", "t", "e", "mw", "lmp", "ty", "id"]
            d = d[d.ty.isin(["I", "D"])]; d["x"] = np.rint(pd.to_numeric(d.mw).abs() * 10).astype("int64")
            f = d.sort_values(["id", "t"]).drop_duplicates(["id", "t"]).groupby("id").lmp.agg(lambda s: "|".join(s.fillna("")))
            d["loc"] = d.id.map(dict(zip(f.index, pd.factorize(f)[0]))); nl.append(f.nunique()); d = d[d.x > 0]
            d["S"] = d.x * (d.ty == "I"); d["D"] = d.x * (d.ty == "D"); d["q"] = d.S - d.D
            H = H + tab(d, ["mp", "t"]); Dd = Dd + tab(d, ["mp"])
            c = d.groupby(["mp", "t", "loc"])[["S", "D"]].sum(); c["o"] = np.minimum(c.S, c.D); off.append(c.groupby("mp").o.sum())
    return m, H, Dd, pd.concat(off).groupby(level=0).sum(), float(np.mean(nl))
if __name__ == "__main__":
    from core import did, jack
    ms = [p.strftime("%Y%m") for p in pd.period_range("2010-04", "2011-09", freq="M")]
    with Pool(4) as p: Q = {r[0]: r[1:] for r in p.map(month, ms, chunksize=1)}
    fmt = lambda t: {str(i): dict(positions=int(r.pos), zero_share=float(r.zpos / r.pos) if r.pos else None, zero_share_mwh=float(r.zmwh / r.mwh) if r.mwh else None) for i, r in pd.concat([t, t.sum().to_frame("all").T]).iterrows()}
    out = {w: {k: fmt(sum(Q[m][j] for m in ms if a <= m <= b)) for j, k in enumerate(("hour", "day"))} for w, a, b in (("pre", "201004", "201103"), ("post", "201104", "201109"))}
    out["locations_per_day"] = {m: Q[m][3] for m in ms}
    ph = {m: pickle.load(open(f"{ex}/{m}.pkl", "rb")) for m in [p.strftime("%Y%m") for p in pd.period_range("2009-08", "2012-12", freq="M")]}
    phys = set().union(*(ph[m]["phys"] for m in ph if m <= "201103")); cat = lambda a, b: pd.concat([ph[m]["ph"] for m in ph if a <= m <= b])
    A, B, P = cat("201004", "201009"), cat("201010", "201103"), cat("201104", "201109"); dy = lambda x: x[x.S > 0].groupby("mp").day.nunique()
    ids = sorted(set(dy(A)[lambda s: s >= 20].index) & set(dy(B)[lambda s: s >= 10].index)); on = sum((Q[m][2] for m in ms if m <= "201009"), start=pd.Series(dtype=float)) if 0 else pd.concat([Q[m][2] for m in ms if m <= "201009"]).groupby(level=0).sum()
    b = (on.reindex(ids).fillna(0) / A.groupby("mp").S.sum().reindex(ids)).values; ty = np.array([int(i in phys) for i in ids]); y = [x.groupby("mp").S.sum().reindex(ids).fillna(0).values / 10 for x in (B, P)]
    r = did(*y, b, ty); r["jack_se"] = jack(*y, b, ty)[0]; r["b_mean"], r["b_max"], r["n_positive"] = float(b.mean()), float(b.max()), int((b > 0).sum()); out["R6_location_netting"] = r
    def bal(a1, a2, p1, p2):
        o = {}
        for k, (a, c) in dict(base=(a1, a2), post=(p1, p2)).items():
            t = cat(a, c); t = t[(t.S > 0) & (t.D > 0)]; o[k] = (t.S == t.D).groupby(t.mp).agg(["sum", "size"])
        v = pd.concat(o, axis=1).fillna(0).values; f = lambda v: v[2] / v[3] - v[0] / v[1]; rng = np.random.default_rng(20110401); t = v.sum(0)
        s = np.array([f(v[rng.integers(0, len(v), len(v))].sum(0)) for _ in range(4999)]); return dict(base=t[0] / t[1], post=t[2] / t[3], change=f(t), lo=float(np.quantile(s, .025)), hi=float(np.quantile(s, .975)), n=len(v))
    out["exact_balance_posthoc"] = {"2011-04-01": bal("201010", "201103", "201104", "201109"), "2010-04-01": bal("200910", "201003", "201004", "201009"), "2012-04-01": bal("201110", "201203", "201204", "201209")}
    json.dump(out, open(f"{res}/amendment3.json", "w"), indent=1); print(json.dumps(out, indent=None))
