"""Usage: analyze.py {ercot|isone} EXTRACTDIR OUTJSON {placebo|observed}. Run placebo first: it is written before the observed atoms."""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, pandas as pd
from core import *
src, ex, outp, mode = sys.argv[1:5]; B = 1999; SEED = 20261221; BAND = (-.75, -.25)
z = np.load(f"{ex}/{src}.npz"); Z = {k: z[k] for k in z.files}
D = pd.date_range("2024-08-01", "2026-07-31"); iso = D.isocalendar(); wk = (iso.year * 100 + iso.week).to_numpy().astype(int); mo = (D.year * 100 + D.month).to_numpy()
full = {w for w, c in zip(*np.unique(wk, return_counts=True)) if c == 7}
BINS = [1, 2, 3, 6, 11, 26, 10**9]; LAB = ["1", "2", "3-5", "6-10", "11-25", "26+"]
def book(kind="cleared"):
    q, s, d = (Z["ss"] - Z["ds"], Z["ss"], Z["ds"]) if kind == "submitted" else (Z["q"], Z["s"], Z["d"])
    k = (s + d) > 0
    if kind == "clear": k &= ~Z["near"].astype(bool)
    b = dict(i=Z["i"][k].astype(np.int64), l=Z["l"][k].astype(np.int64), day=Z["day"][k].astype(np.int64), h=Z["h"][k].astype(np.int64), q=q[k].astype(np.int64), s=s[k], d=d[k]); b["t"] = b["day"] * 25 + b["h"]; return b
def eligible(b, two=True):
    a = atoms(b["i"], b["t"], b["q"]); N = int(b["i"].max()) + 1; n = np.bincount(a["i"], a["n"] >= 3, N); s, d = np.bincount(b["i"], b["s"], N), np.bincount(b["i"], b["d"], N)
    e = n >= 200; return e & (np.minimum(s, d) >= .1 * (s + d)) if two else e
def sub(b, keep): m = keep[b["i"]]; r = {k: v[m] for k, v in b.items()}; r["i"] = np.unique(r["i"], return_inverse=True)[1]; return r
def per(b, p):
    if p == "hour": return b["i"], b["l"], b["t"], b["q"]
    c = b["day"] if p == "day" else (wk if p == "week" else mo)[b["day"]]; k = np.isin(c, list(full)) if p == "week" else np.ones(len(c), bool)
    return aggregate(b["i"][k], b["l"][k], c[k], b["q"][k])
def hourrows(b):
    a = atoms(b["i"], b["t"], b["q"]); k = (a["n"] >= 3); return a, k
def brows(b):
    """Stacked rows for (b): participant, period type, H, mean M_rest, a_ip, whole-book zero."""
    a, _ = hourrows(b); R = []
    for j, p in enumerate(("hour", "day", "week", "month")):
        if p == "hour": i, H, M, n0, nz, tot = a["i"], np.ones(len(a["i"])), a["n"] - 1., a["npos"], a["nzero"], a["tot"]
        else:
            i_, l_, c_, q_ = per(b, p); x = atoms(i_, c_, q_); dy = a["p"] // 25; c = dy if p == "day" else (wk if p == "week" else mo)[dy]
            g = pd.DataFrame(dict(i=a["i"], c=c, m=a["n"] - 1.)).groupby(["i", "c"]).m.agg(["size", "mean"]).reindex(pd.MultiIndex.from_arrays([x["i"], x["p"]])); i, H, M, n0, nz, tot = x["i"], g["size"].to_numpy(float), g["mean"].to_numpy(), x["npos"], x["nzero"], x["tot"]
        k = M >= 2; R.append(pd.DataFrame(dict(i=i[k], j=j, H=H[k], M=M[k], n0=n0[k], nz=nz[k], w0=(tot[k] == 0) * 1.)))
    return pd.concat(R, ignore_index=True)
def bslope(R, whole, B):
    r = R if whole else R[R.n0 > 0]; y = r.w0 if whole else r.nz / r.n0
    c = pd.DataFrame(dict(i=r.i, j=r.j, H=r.H, M=r.M, y=y)).groupby(["i", "j", "H", "M"]).y.agg(["sum", "size"]).reset_index()
    u, k = np.unique(c.i, return_inverse=True); wj = (1 / c.groupby("j")["size"].sum())[c.j].to_numpy() * len(r); X = np.log(c[["H", "M"]].to_numpy()); s, n = c["sum"].to_numpy(), c["size"].to_numpy(float)
    o = boot(lambda w: ppml(s / n, X, k, w[k] * n * wj, True), len(u), B, SEED); o["order"] = ["log H", "log M_rest"]; o["mean_by_period"] = {p: float(y[r.j == j].mean()) for j, p in enumerate(("hour", "day", "week", "month"))}; o["rows_by_period"] = {p: int((r.j == j).sum()) for j, p in enumerate(("hour", "day", "week", "month"))}; return o
def aslopes(b, B):
    a, k = hourrows(b); p = k & (a["npos"] > 0); y = a["nzero"][p] / a["npos"][p]; w = (a["tot"][k] == 0) * 1.; o = {}
    for n, fe in (("a1", False), ("a2", True)):
        o[n] = slope(a["i"][p], a["n"][p] - 1, y, fe, B, SEED); o["S1_" + n] = slope(a["i"][k], a["n"][k], w, fe, B, SEED)
    return o
def verdict(r, j=0):
    lo, hi = r["lo"][j], r["hi"][j]
    if not np.isfinite(lo + hi) or r["failed"] > .05: return "UNINFORMATIVE"
    v = "SUPPORTS" if lo >= BAND[0] and hi <= BAND[1] else "AGAINST" if hi < BAND[0] or lo > BAND[1] else "UNINFORMATIVE"
    return v
def note(r, j=0): r["verdict"], r["falls"], r["contains_minus_half"] = verdict(r, j), bool(r["hi"][j] < 0), bool(r["lo"][j] <= -.5 <= r["hi"][j]); return r
def lotcells(b):
    a, k = hourrows(b); g = a["g"]; r = a["tot"][g] - b["q"]; k = k[g] & (b["q"] != 0); odd = b["day"] % 2 == 1; mb = np.digitize(a["n"][g] - 1, [2, 5, 10, 25]); C = []
    for i in range(int(b["i"].max()) + 1):
        o = (b["i"] == i) & odd; d = lot(b["q"][o]) if (b["q"][o] != 0).any() else 1
        for m in (1, 2, 3, 4):
            c = (b["i"] == i) & k & (mb == m); x, e = r[c & odd], r[c & ~odd]
            if len(x) >= 200 and len(e) >= 200: s, mu = x.std(), x.mean(); p = pred(d, s); C.append((i, m, d / 1000, s / 1000, mu / 1000, p, p * np.exp(-mu**2 / (2 * s * s)) if s > 0 else p, (e == 0).mean(), len(e)))
    return pd.DataFrame(C, columns="i mbin lot sd mean pred pred_drift obs n".split())
def lotfit(C, col):
    u, c = np.unique(C.i, return_inverse=True); w0 = 1 / np.bincount(c)[c]; x = np.log(np.maximum(C[col].to_numpy(), 1e-300)); x = np.maximum(x, -30); y, p = C.obs.to_numpy(), C[col].to_numpy()
    o = boot(lambda w: np.r_[ppml(y, x, c, w[c] * w0, False), (w[c] * w0 * y).sum() / (w[c] * w0 * p).sum()], len(u), B, SEED); (l1, l2), (h1, h2) = o["lo"], o["hi"]
    o.update(order=["b", "ratio"], cells=len(C), participants=len(u), median_lot=float(C.lot.median()), median_sd=float(C.sd.median()), mean_pred=float(np.average(p, weights=w0)), mean_obs=float(np.average(y, weights=w0)), cells_zero_obs=int((y == 0).sum()))
    ok = np.isfinite(l1 + h1) and o["failed"] <= .05
    o["verdict"] = "UNINFORMATIVE" if not ok else "SUPPORTS" if l1 <= 1 <= h1 and l1 > 0 and h1 - l1 < 1 and l2 >= .5 and h2 <= 2 else "AGAINST" if l1 > 1 or h1 < 1 or h2 < .5 or l2 > 2 else "UNINFORMATIVE"; return o
def table(b):
    T = {}
    for p in ("hour", "day", "week", "month"):
        i, l, c, q = per(b, p); a = atoms(i, c, q); g = a["g"]; nz = q != 0; zero = nz & (a["tot"][g] == q); bn = np.digitize(a["n"][g], BINS[1:]); w = np.abs(q) / 1000; ph = np.digitize(a["n"], BINS[1:])
        T[p] = {x: dict(positions=int(nz[bn == j].sum()), atom=float(zero[bn == j].sum() / max(nz[bn == j].sum(), 1)), atom_mwh=float(w[zero & (bn == j)].sum() / max(w[bn == j].sum(), 1e-9)), books=int((ph == j).sum()), whole_book_zero=float((a["tot"][ph == j] == 0).mean()) if (ph == j).any() else None) for j, x in enumerate(LAB)}
    return T
b0 = book(); el = eligible(b0); b = sub(b0, el); out = json.load(open(outp)) if os.path.exists(outp) else {}; me = out.setdefault(src, {})
rng = np.random.default_rng(SEED); names = json.load(open(f"{ex}/{src}_qa.json")); me["qa"] = names
if mode == "placebo":
    a, k = hourrows(b); hrs = names["days"] * 24
    me["sample"] = dict(participants_all=int(len(np.unique(b0["i"]))), active_rule=int(eligible(b0, False).sum()), eligible=int(el.sum()), eligible_share_of_MWh=float((b["s"] + b["d"]).sum() / (b0["s"] + b0["d"]).sum()), participant_hours=int(len(a["i"])), participant_hours_Mrest2=int(k.sum()), idle_share_eligible=float(1 - len(a["i"]) / (el.sum() * hrs)), M_quantiles_hours=np.quantile(a["n"], [.1, .25, .5, .75, .9]).tolist())
    def draw(kind):
        c = dict(b)
        if kind == "d1": c["q"] = b["q"] * rng.choice([-1, 1], len(b["q"]))
        else:
            _, f = group([b["i"], b["l"], mo[b["day"]]]); g, _ = group([b["i"], b["l"], mo[b["day"]]]); o1 = np.argsort(g, kind="stable"); o2 = np.lexsort((rng.random(len(g)), g)); q = b["q"].copy(); q[o1] = b["q"][o2]; c["q"] = q
        return c
    for kind in ("d1", "d2"):
        S = []
        for r in range(20):
            c = draw(kind); a, k = hourrows(c); p = k & (a["npos"] > 0); y = a["nzero"][p] / a["npos"][p]; L = [ppml(yy, np.log(mm), ii, np.ones(len(yy)), fe)[0] for yy, mm, ii in ((y, a["n"][p] - 1, a["i"][p]),) for fe in (False, True)]; w = (a["tot"][k] == 0).mean()
            S.append(L + [y.mean(), w])
            if r == 0: first = aslopes(c, 499); fb = {n: bslope(brows(c), n == "whole", 499) for n in ("rest", "whole")} if kind == "d1" else None
        S = np.array(S); me[kind] = dict(mean=dict(zip(["a1", "a2", "atom", "whole_book"], S.mean(0).tolist())), sd_over_draws=dict(zip(["a1", "a2", "atom", "whole_book"], S.std(0, ddof=1).tolist())), draw1={n: note(v) for n, v in first.items()}, draw1_b={n: note(v) for n, v in fb.items()} if fb else None)
        print(kind, me[kind]["mean"], flush=True)
else:
    assert "d1" in me and "d2" in me; me["table_all"] = table(b0); me["table_eligible"] = table(b); me["a"] = {n: note(v) for n, v in aslopes(b, B).items()}
    v1, v2 = me["a"]["a1"]["verdict"], me["a"]["a2"]["verdict"]; few = int(el.sum()) < 10
    R = brows(b); me["b"] = {n: note(bslope(R, n == "whole", B)) for n in ("rest", "whole")}
    C = lotcells(b); me["c"] = dict(primary=lotfit(C, "pred"), drift=lotfit(C, "pred_drift"), by_bin={str(m): dict(cells=len(x), pred=float(x.pred.mean()), obs=float(x.obs.mean()), median_lot=float(x.lot.median()), median_sd=float(x.sd.median())) for m, x in C.groupby("mbin")}, spearman=float(C[["pred", "obs"]].corr("spearman").iloc[0, 1]), median_abs_mean_over_sd=float((C["mean"].abs() / C.sd).median()))
    me["verdicts"] = {k: "UNINFORMATIVE" if few else v for k, v in dict(a="UNINFORMATIVE" if v1 == "SUPPORTS" and v2 == "AGAINST" else v1, b=me["b"]["rest"]["verdict"], c=me["c"]["primary"]["verdict"], S1_a=me["a"]["S1_a1"]["verdict"], S1_b=me["b"]["whole"]["verdict"]).items()}
    me["observed_over_placebo"] = {}
    a, k = hourrows(b); p = k & (a["npos"] > 0); u = np.unique(a["i"][p]); y = np.bincount(a["i"][p], a["nzero"][p] / a["npos"][p], el.sum()); n = np.bincount(a["i"][p], minlength=el.sum()).astype(float); yw = np.bincount(a["i"][k], a["tot"][k] == 0, el.sum()); nw = np.bincount(a["i"][k], minlength=el.sum()).astype(float)
    for kind in ("d1", "d2"):
        E, W = np.zeros(el.sum()), np.zeros(el.sum())
        rng = np.random.default_rng(SEED + 1)
        g, _ = group([b["i"], b["l"], mo[b["day"]]]); o1 = np.argsort(g, kind="stable")
        for r in range(20):
            if kind == "d1": q = b["q"] * rng.choice([-1, 1], len(b["q"]))
            else: q = b["q"].copy(); q[o1] = b["q"][np.lexsort((rng.random(len(g)), g))]
            x = atoms(b["i"], b["t"], q); kk = x["n"] >= 3; pp = kk & (x["npos"] > 0); E += np.bincount(x["i"][pp], x["nzero"][pp] / x["npos"][pp], el.sum()) / 20; W += np.bincount(x["i"][kk], x["tot"][kk] == 0, el.sum()) / 20
        me["observed_over_placebo"][kind] = dict(atom=boot(lambda w: (w * y).sum() / (w * E).sum(), el.sum(), B, SEED), whole_book=boot(lambda w: (w * yw).sum() / (w * W).sum(), el.sum(), B, SEED))
    loo = [aone[0] for j in range(int(el.sum())) for aone in [ppml((a["nzero"][p] / a["npos"][p]), np.log(a["n"][p] - 1), a["i"][p], (a["i"][p] != j) * 1., False)]]; me["loo_a1"] = [float(np.nanmin(loo)), float(np.nanmax(loo))]
    dy = a["p"] // 25; me["by_year_a1"] = [slope(a["i"][m], a["n"][m] - 1, a["nzero"][m] / a["npos"][m], False, 499, SEED) for m in (p & (dy < 365), p & (dy >= 365))]
    ph = y / np.maximum(n, 1); me["concentration"] = dict(participants_with_no_atom=int((y == 0).sum()), top3_share_of_atoms=float(np.sort(y)[-3:].sum() / y.sum()), median_participant_atom=float(np.median(ph)), median_participant_whole=float(np.median(yw / np.maximum(nw, 1))))
    def sens(bk, two=True): e = eligible(bk, two); c = sub(bk, e); r = aslopes(c, 499); return dict(eligible=int(e.sum()), **{n: note(v) for n, v in r.items()}, b=note(bslope(brows(c), False, 499)))
    me["sens"] = dict(F1_one_sided_included=sens(b0, False))
    if src == "isone": me["sens"]["I1_submitted"] = sens(book("submitted")); me["sens"]["I2_unambiguous_clearing"] = sens(book("clear"))
json.dump(out, open(outp, "w"), indent=1); print(json.dumps(me.get("verdicts", me["sample"])))
