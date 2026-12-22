"""Frozen analysis. Usage: analyze.py pre EXTRACT RESULTS | analyze.py full EXTRACT RESULTS RAW"""
import sys, os, json, pickle, datetime, zipfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, pandas as pd
from scipy import stats
from core import did, jack, permute, event, dhs
T = pd.Timestamp; stage, ex, res = sys.argv[1:4]; os.makedirs(res, exist_ok=True)
W = dict(benefit=("2010-04-01", "2010-10-01"), base=("2010-10-01", "2011-04-01"), post=("2011-04-01", "2011-10-01"))
def load(a, b):
    ms = [p.strftime("%Y%m") for p in pd.period_range(a, b, freq="M")]
    return {m: pickle.load(open(f"{ex}/{m}.pkl", "rb")) for m in ms}
def stack(L):
    p = pd.concat([r["ph"] for r in L.values()], ignore_index=True); p["O"] = np.minimum(p.S, p.D)
    p["bal"] = (p.S == p.D) & (p.S > 0); p["Sm"] = p.S * (p.D >= p.S)
    d = p.groupby(["mp", "day"])[["S", "D", "O", "On", "Sm"]].sum().reset_index(); d["U"] = d.S - d.O
    return p, d
def win(d, w): return d[(d.day >= T(w[0])) & (d.day < T(w[1]))]
def tot(d, w, c="S"): return win(d, w).groupby("mp")[c].sum()
def sample(d, w, phys, m1=20, m2=10):
    a = win(d, w["benefit"]); a = a[a.S > 0]; k1 = a.groupby("mp").day.nunique()
    c = win(d, w["base"]); k2 = c[c.S > 0].groupby("mp").day.nunique()
    ids = sorted(set(k1[k1 >= m1].index) & set(k2[k2 >= m2].index)); g = a.groupby("mp")[["S", "O", "On", "Sm"]].sum().loc[ids]
    s = pd.DataFrame(dict(b=g.O / g.S, bnode=g.On / g.S, bmarg=g.Sm / g.S)); s["phys"] = [int(i in phys) for i in ids]; return s
def est(s, d, w0, w1, x="b", c="S", extra=None, perm=False):
    B, P = (tot(d, w, c).reindex(s.index).fillna(0).values / 10 for w in (w0, w1)); X = s[x].values
    r = did(B, P, X if extra is None else np.column_stack([X, extra]), s.phys.values)
    if extra is None: r["jack_se"], r["loo_min"], r["loo_max"] = jack(B, P, X, s.phys.values)
    if perm: r["perm_p"] = permute(B, P, X, s.phys.values, r["beta"])
    r["base_mwh"], r["post_mwh"] = float(B.sum()), float(P.sum()); return r
def monthly(s, d, a, n):
    k = d.day.dt.to_period("M"); q = d.assign(k=k).pivot_table(index="mp", columns="k", values="S", aggfunc="sum")
    return q.reindex(index=s.index, columns=pd.period_range(a, periods=n, freq="M")).fillna(0).values / 10
def info(s): return dict(n=len(s), physical=int(s.phys.sum()), b_ge_05=int((s.b >= .05).sum()), b_lt_05=int((s.b < .05).sum()), b_quantiles=[float(v) for v in s.b.quantile([0, .25, .5, .75, .9, 1])], b_mean=float(s.b.mean()))
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()

L = load("2009-08", "2011-03"); phys = set().union(*(r["phys"] for r in L.values()))
if stage == "pre":
    p, d = stack({m: r for m, r in L.items() if m >= "201004"}); s = sample(d, W, phys)
    r = est(s, d, ("2010-10-01", "2011-01-01"), ("2011-01-01", "2011-04-01"))
    out = dict(written_utc=now(), sample=info(s), split=r, mde=2.8 * r["se"], mde_jack=2.8 * r["jack_se"], sesoi=.285)
    json.dump(out, open(f"{res}/miso_netting_mde.json", "w"), indent=1); print(json.dumps(out, indent=1)); sys.exit()
mde = json.load(open(f"{res}/miso_netting_mde.json")); raw = sys.argv[4]
L.update(load("2011-04", "2012-12")); p, d = stack(L); R = dict(run_utc=now(), mde=mde)
# QA
q = {}; act = {m: set(r["ph"].loc[r["ph"].S + r["ph"].D > 0, "mp"]) for m, r in L.items()}; ms = sorted(L)
ret = {a: len(act[a] & act[b]) / max(1, len(act[a])) for a, b in zip(ms, ms[1:])}; med = float(np.median(list(ret.values())))
nret = {a: len(L[a]["nodes"] & L[b]["nodes"]) / max(1, len(L[a]["nodes"])) for a, b in zip(ms, ms[1:])}
miss = {m: pd.Period(m, "M").days_in_month - len(set(L[m]["days"])) for m in ms}
q = dict(code_retention=ret, median=med, node_id_retention=nret, missing_days=miss, active_codes={m: len(act[m]) for m in ms},
         rows=sum(r["info"]["rows"] for r in L.values()), duplicates=sum(r["info"]["dup"] for r in L.values()), bad=sum(r["info"]["badrows"] for r in L.values()), negative_mw_rows=sum(r["info"]["neg"] for r in L.values()),
         types={t: sum(r["info"]["types"].get(t, 0) for r in L.values()) for t in "IDFP"})
q["pass"] = bool(all(miss[m] <= 5 for m in ms if "201004" <= m <= "201109") and all(ret[m] >= med / 2 for m in ms if "201010" <= m <= "201109")); R["qa"] = q
# primary
s = sample(d, W, phys); R["sample"] = info(s); pr = est(s, d, W["base"], W["post"], perm=True); R["primary"] = pr
co, lp = event(monthly(s, d, "2010-10", 12), s.b.values, s.phys.values, 5, range(5))
R["event_study"] = dict(coef={str(pd.Period("2010-10", "M") + j): v for j, v in co.items()}, reference="2011-03", lead_joint_p=lp)
# placebos
def shift(w, y): return {k: tuple(str((T(x) + pd.DateOffset(years=y)).date()) for x in v) for k, v in w.items()}
PW = {"2010-04-01": dict(shift(W, -1), benefit=("2009-08-01", "2009-10-01")), "2012-04-01": shift(W, 1),
      "2011-01-01": dict(benefit=W["benefit"], base=("2010-10-01", "2011-01-01"), post=("2011-01-01", "2011-04-01")),
      "2011-07-01": dict(benefit=W["benefit"], base=("2011-04-01", "2011-07-01"), post=("2011-07-01", "2011-10-01"))}
R["placebo"] = {}
for k, w in PW.items():
    z = sample(d, w, phys, 10 if k == "2010-04-01" else 20); R["placebo"][k] = dict(est(z, d, w["base"], w["post"], perm=True), sample=info(z))
B, P = (tot(d, W[k]).reindex(s.index).fillna(0).values / 10 for k in ("base", "post"))
R["s1_equal_weight"] = dhs(B, P, s.b.values, s.phys.values)
R["s2_outcomes"] = {c: est(s, d, W["base"], W["post"], c=c) for c in ("O", "U", "D")}
# matched share
def mchange(w):
    a = pd.DataFrame({(k, c): tot(d, w[k], c) for k in ("base", "post") for c in "OS"}).fillna(0); v = a.values; f = lambda v: v[2] / v[3] - v[0] / v[1]
    rng = np.random.default_rng(20110401); n = len(v); t = v.sum(0); bs = np.array([f(v[rng.integers(0, n, n)].sum(0)) for _ in range(4999)])
    return dict(base=t[0] / t[1], post=t[2] / t[3], change=f(t), lo=float(np.quantile(bs, .025)), hi=float(np.quantile(bs, .975)), se=float(bs.std()), p=float(2 * stats.norm.sf(abs(f(t)) / bs.std())), n=n)
R["s3_matched"] = {"2011-04-01": mchange(W), "2010-04-01": mchange(PW["2010-04-01"]), "2012-04-01": mchange(PW["2012-04-01"])}
pp = p.assign(m=p.day.dt.to_period("M").astype(str)); two = pp[(pp.S > 0) & (pp.D > 0)]
mm = pp.groupby("m").agg(S=("S", "sum"), D=("D", "sum"), O=("O", "sum")) / 10; mm["matched"] = mm.O / mm.S; mm["exact_balance_share"] = two.groupby("m").bal.mean()
sh = pp[pp.S > 0]; mm["supply_share_net_positive"] = 1 - pp.groupby("m").Sm.sum() / pp.groupby("m").S.sum(); mm["supply_hours_zero_demand"] = (sh.D == 0).groupby(sh.m).mean()
mm["supply_codes"] = sh.groupby("m").mp.nunique(); R["monthly"] = mm.reset_index().to_dict("records")
# entry
sup = d[d.S > 0].groupby("mp").day.apply(lambda x: np.sort(x.unique())); seen_first = {}
for m in ms:
    for c in act[m] | L[m]["phys"]: seen_first.setdefault(c, m)
def entry(t, h=6):
    t = T(t); a, b = t - pd.DateOffset(months=8), t + pd.DateOffset(months=h)
    e = [c for c, x in sup.items() if ((x >= t) & (x < b)).any() and not ((x >= a) & (x < t)).any()]
    return e, sum(seen_first[c] >= t.strftime("%Y%m") for c in e)
E = {t: entry(t) for t in ("2011-04-01", "2010-04-01", "2012-04-01")}; n1, n0a, n0b = (len(E[t][0]) for t in E)
pv = float(stats.binom.sf(n1 - 1, n1 + n0a + n0b, 1 / 3)); newE = set(E["2011-04-01"][0]); po = tot(d, W["post"])
R["s4_entry"] = dict(counts={t: dict(entrants=len(e), wholly_new=k) for t, (e, k) in E.items()}, p_one_sided=pv, verdict="SUPPORTS" if n1 > max(n0a, n0b) and pv < .05 else "NULL",
    entrant_share_post_supply=float(po[po.index.isin(newE)].sum() / po.sum()), monthly={m: len(entry(m[:4] + "-" + m[4:] + "-01", 1)[0]) for m in ms if m >= "201004"})
ps = {"6.1": R["s1_equal_weight"]["p"], "6.2_O": R["s2_outcomes"]["O"]["p"], "6.2_U": R["s2_outcomes"]["U"]["p"], "6.2_D": R["s2_outcomes"]["D"]["p"], "6.3": R["s3_matched"]["2011-04-01"]["p"], "6.4": pv}
run = 0; H = {}
for i, (k, v) in enumerate(sorted(ps.items(), key=lambda t: t[1])): run = max(run, min(1, v * (len(ps) - i))); H[k] = run
R["holm"] = H
# dose groups
if (s.b == 0).mean() > 1 / 3: g = np.where(s.b == 0, 0, np.where(s.b <= s.b[s.b > 0].median(), 1, 2))
else: rk = s.b.rank(method="min") / len(s); g = np.where(rk <= 1 / 3, 0, np.where(rk <= 2 / 3, 1, 2))
R["dose"] = [dict(group=int(k), n=int((g == k).sum()), b_mean=float(s.b[g == k].mean()), log_growth=float(np.log(P[g == k].sum() / B[g == k].sum())), median_growth=float(np.median(2 * (P - B)[g == k] / (P + B)[g == k]))) for k in range(3)]
for k in (1, 2): R["dose"][k]["vs_group0"] = did(B, P, np.column_stack([g == k, g == 3 - k]), s.phys.values)
# atom
def atom(a, b):
    o = {}
    for k in ("hour", "day", "month"):
        t = sum(L[m]["atom"][k] for m in ms if a <= m <= b); u = t.sum(); t.loc["all"] = u
        o[k] = {str(i): dict(positions=int(r.pos), zero_share=float(r.zpos / r.pos) if r.pos else None, zero_share_mwh=float(r.zmwh / r.mwh) if r.mwh else None) for i, r in t.iterrows()}
    return o
R["atom"] = dict(pre=atom("201004", "201103"), post=atom("201104", "201109"))
# robustness
r2 = dict(W, base=("2010-10-01", "2010-12-01")); big = s.index[np.argmax(B)]; f = s[s.phys == 0]
R["robust"] = {"R1_nonphysical": est(f, d, W["base"], W["post"], perm=True), "R2_base_before_filing": est(s, d, r2["base"], W["post"]), "R3_post_AprMay": est(s, d, W["base"], ("2011-04-01", "2011-06-01")),
  "R4_size_control": est(s, d, W["base"], W["post"], extra=np.log(B)), "R5_post_to_Mar2012": est(s, d, W["base"], ("2011-04-01", "2012-04-01")), "R6_node_netting": est(s, d, W["base"], W["post"], x="bnode"),
  "R7_marginal_share": est(s, d, W["base"], W["post"], x="bmarg"), "R8_drop_largest": est(s.drop(big), d, W["base"], W["post"])}
R["concentration"] = dict(top1_base_share=float(B.max() / B.sum()), top5=float(np.sort(B)[-5:].sum() / B.sum()), sample_share_of_all_base_supply=float(B.sum() * 10 / tot(d, W["base"]).sum()), exits=int((P == 0).sum()))
# prices
def hubs(m, tag):
    out = []
    with zipfile.ZipFile(f"{raw}/{m}_{tag}") as z:
        for n in sorted(z.namelist()):
            t = z.read(n).decode("utf-8-sig", "replace").splitlines(); h = next(i for i, x in enumerate(t) if x.upper().startswith("NODE,"))
            for x in t[h + 1:]:
                c = [v.strip().strip('"') for v in x.split(",")]
                if len(c) >= 27 and c[0].upper().endswith(".HUB") and c[2].upper() == "LMP": out.append((n[:8], c[0], np.array([float(v or "nan") for v in c[3:27]])))
    return {(a, b): v for a, b, v in out}
try:
    A = [(k[0], np.nanmean(v - rt[k]), np.nanmean(abs(v - rt[k])), k[1]) for m in ms if "200910" <= m <= "201109" for da, rt in [(hubs(m, "da_lmp_csv.zip"), hubs(m, "rt_lmp_final_csv.zip"))] for k, v in da.items() if k in rt]
    h = pd.DataFrame(A, columns=["day", "prem", "abs", "hub"]); h["day"] = pd.to_datetime(h.day); common = h.groupby("hub").day.nunique(); common = common[common == common.max()].index
    z = h[h.hub.isin(common)].groupby("day")[["prem", "abs"]].mean()
    def nw(y, x, L=14):
        X = np.column_stack([np.ones(len(x)), x]); H = np.linalg.inv(X.T @ X); b = H @ X.T @ y; u = X * (y - X @ b)[:, None]; M = u.T @ u
        for l in range(1, L + 1): G = u[l:].T @ u[:-l]; M += (1 - l / (L + 1)) * (G + G.T)
        se = (H @ M @ H)[1, 1] ** .5; return dict(before=float(b[0]), change=float(b[1]), se=float(se), t=float(b[1] / se))
    pz = {}
    for c in ("prem", "abs"):
        e = z.loc["2010-10-01":"2011-09-30", c]; o = z.loc["2009-10-01":"2010-09-30", c]
        a1, a0 = nw(e.values, (e.index >= T("2011-04-01")).astype(float)), nw(o.values, (o.index >= T("2010-04-01")).astype(float)); pz[c] = dict(event=a1, year_earlier=a0, shows_change=bool(abs(a1["t"]) > 1.96 and abs(a1["change"]) > abs(a0["change"])))
    R["prices"] = dict(hubs=list(common), days=len(z), **pz)
except Exception as err: R["prices"] = dict(error=repr(err))
# verdict
b, si = pr["beta"], (pr["lo"] > 0 or pr["hi"] < 0) and pr["perm_p"] < .05; sp = lambda r, g: r["beta"] * g > 0 and (r["lo"] > 0 or r["hi"] < 0); PL = R["placebo"]
C = dict(C1=lp >= .05, C2=not sp(PL["2010-04-01"], 1), C3=sum(sp(r, 1) for r in PL.values()) < 2, C4=R["s1_equal_weight"]["beta"] > 0); I = R["sample"]
if not q["pass"] or I["n"] < 20 or I["b_ge_05"] < 8 or I["b_lt_05"] < 8: v = "UNINFORMATIVE"
elif b > 0 and si and all(C.values()): v = "SUPPORTS"
elif b < 0 and si and C["C1"] and not sp(PL["2010-04-01"], -1): v = "AGAINST"
elif not si and mde["mde"] <= .285 and pr["hi"] < .285: v = "NULL"
else: v = "UNINFORMATIVE"
R["checks"] = {k: bool(x) for k, x in C.items()}; R["verdict"] = v
pd.DataFrame(dict(b=s.b.values, phys=s.phys.values, base=B, post=P)).to_csv(f"{ex}/primary_input.csv", index=False)
json.dump(R, open(f"{res}/miso_netting.json", "w"), indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o)); print("verdict", v, json.dumps(pr), R["checks"])
