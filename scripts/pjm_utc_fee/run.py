"""Runs the plan and its amendments. usage: run.py OUT.json"""
import json, math, os, re, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gradient as G, tables as T
Q = {y: f"{y}q3-som-pjm-sec3" for y in (2018, 2019, 2020, 2021)}
A = {2018: "2018-som-pjm-sec3", 2019: "som19s3", 2020: "2020-som-pjm-sec3", 2021: "2021-som-pjm-sec3"}
PLAN, MORE = ["NORTHWEST", "SOUTHIMP", "SOUTHEXP"], ["NIPSCO"]
clip = lambda m: min(max(m, -.5), 1.5)
gone = lambda k, d: any(x in k[0] or x in k[1] for x in d)

def single(report):
    """The one top-ten list per year printed from 2021 on: [first year, second year] as {path: MW}."""
    L = open(T.DOCS + report + ".txt", errors="replace").read().splitlines()
    i = next(n for n, l in enumerate(L) if re.search(r"Table 3-\d+ Cleared up to congestion bids by top 10", l))
    out, cur = [], {}
    for l in L[i + 1:]:
        m = T.ROW.match(l)
        if m and m.group(1).startswith("PJM total"):
            out.append(cur); cur = {}
            if len(out) == 2: break
        elif m and not m.group(1).startswith("Top ten"):
            cur[T.split_names(m.group(1))] = T.num(m.group(2))
    assert [len(x) for x in out] == [10, 10]
    return out

def frozen_rows(drop, raw=False, post="2021q3-som-pjm-sec3"):
    after = single(post)[1]; floor = min(after.values()); rows = []
    for c, (_, b) in T.paths(Q[2020]).items():
        for k, (mw, p) in b["rows"].items():
            if not gone(k, drop):
                rows.append((c, k, p / mw if raw else clip(p / mw), math.log(after.get(k, floor) / mw), k in after, mw))
    return rows

def q4_rows(year, drop, raw=False):
    q = T.paths(Q[year]); a = T.paths(A[year]); rows, skipped = [], 0
    for c in T.CATS:
        base, ann = q[c][1]["rows"], a[c][1]["rows"]; floor = min(v[0] for v in ann.values())
        for k, (mw, p) in base.items():
            if gone(k, drop): continue
            late = (ann[k][0] if k in ann else floor) - mw
            if late <= 0: skipped += 1; continue
            rows.append((c, k, p / mw if raw else clip(p / mw), math.log(3 * late / mw), k in ann, mw))
    return rows, skipped

def monthly():
    """{(year, month): dict(utc, inc, dec)} average hourly cleared MW, from the annual reports."""
    out = {}
    for r in ("2018-som-pjm-sec3", "som19s3", "2020-som-pjm-sec3", "2021-som-pjm-sec3"):
        L = open(T.DOCS + r + ".txt", errors="replace").read().splitlines()
        for kind, pat in (("utc", r"Table 3-\d+ Average hourly cleared and submitted up to congestion bids by"),
                          ("id", r"Table 3-\d+ .*cleared and submitted INC.* by month")):
            i = next(n for n, l in enumerate(L) if re.search(pat, l))
            got = 0
            for l in L[i: i + 60]:
                m = re.search(r"(20\d\d)\s+(" + "|".join(T.MON) + r")\s+([\d,]+)\s+([\d,]+)\s+([\d,]+)\s+([\d,]+)(?:\s+([\d,]+))?", l)
                if m:
                    d = out.setdefault((int(m[1]), T.MON.index(m[2]) + 1), {})
                    v = [T.num(x) for x in m.groups()[2:] if x]
                    if kind == "utc": d["utc"] = v[0]
                    else: d["inc"], d["dec"] = v[0], v[4]
                    got += 1
                    if got == 24: break
            assert got == 24, (r, kind, got)
    return out

def nw(x, d, lags=3):
    X = np.column_stack([np.ones(len(x)), d]); b = np.linalg.lstsq(X, x, rcond=None)[0]; u = X * (x - X @ b)[:, None]
    S = u.T @ u
    for l in range(1, lags + 1):
        g = u[l:].T @ u[:-l]; S += (1 - l / (lags + 1)) * (g + g.T)
    B = np.linalg.inv(X.T @ X); return float(b[1]), float(math.sqrt((B @ S @ B)[1, 1]))

def aggregate(M, year):
    pre = [(year - 1, 11), (year - 1, 12)] + [(year, m) for m in range(1, 11)]
    post = [(year, 11), (year, 12)] + [(year + 1, m) for m in range(1, 11)]
    if not all(k in M for k in pre + post): return None
    d = np.r_[np.zeros(12), np.ones(12)]; f = lambda s: np.array([math.log(s(M[k])) for k in pre + post]); o = {}
    for n, s in (("did", lambda v: v["utc"] / (v["inc"] + v["dec"])), ("utc", lambda v: v["utc"]), ("inc", lambda v: v["inc"]), ("dec", lambda v: v["dec"])):
        b, se = nw(f(s), d); o[n] = dict(log_change=b, se=se, ci=[b - 1.96 * se, b + 1.96 * se], percent=100 * (math.exp(b) - 1))
    y = f(lambda v: v["utc"] / (v["inc"] + v["dec"]))[:12]; o["pretrend_per_month"] = float(np.polyfit(range(12), y, 1)[0])
    o["levels_mw"] = {n: [float(np.mean([M[k][n] for k in p])) for p in (pre, post)] for n in ("utc", "inc", "dec")}
    return o

def loo(rows):
    X, y, s = G.design(rows); p = G.fit(X, y, s)
    v = [G.fit(X[i], y[i], s[i], p)[0] for i in (np.arange(len(y)) != j for j in range(len(y))) if s[i].sum() > X.shape[1]]
    return [float(min(v)), float(max(v))]

if __name__ == "__main__":
    E = G.estimate; R = {}
    fr = frozen_rows(PLAN + MORE); R["primary"] = E(fr); R["primary"]["leave_one_out"] = loo(fr)
    R["primary_plan_drop_list"] = E(frozen_rows(PLAN)); R["primary_no_class_effects"] = E(frozen_rows(PLAN + MORE), fe=False)
    R["primary_unclipped"] = E(frozen_rows(PLAN + MORE, raw=True))
    for y in (2020, 2019, 2018):
        r, sk = q4_rows(y, ["NORTHWEST", "NIPSCO"]); k = f"q4_{y}"
        R[k] = E(r); R[k].update(no_bound=sk, leave_one_out=loo(r), no_class_effects=E(r, fe=False)["slope"],
             mean_change_seen=float(np.mean([v[3] for v in r if v[4]])))
    prev = {}
    for c, (a, b) in T.paths(Q[2020]).items():
        for k, (mw, p) in a["rows"].items(): prev[k] = clip(p / mw)
    r = [(c, k, prev[k], y, s, w) for c, k, m, y, s, w in q4_rows(2020, ["NORTHWEST", "NIPSCO"])[0] if k in prev]
    R["q4_2020_margin_from_2019"] = E(r)
    P = R["primary"]; seen = P["observed"]
    ok = P["n"] >= 15 and seen >= 6; lo, hi = P["ci"]
    R["verdict"] = ("SUPPORTS" if ok and lo > 0 and P["p_perm"] < .05 and P["slope"] > .534 else
                    "AGAINST" if ok and ((hi < 0 and P["p_perm"] < .05) or hi < .5) else "UNINFORMATIVE")
    M = monthly(); R["aggregate"] = aggregate(M, 2020)
    R["aggregate_placebo"] = {str(y): aggregate(M, y) for y in (2019, 2018)}
    R["months"] = {f"{y}-{m:02d}": v for (y, m), v in sorted(M.items()) if (2020, 6) <= (y, m) <= (2021, 3)}
    q20 = T.paths(Q[2020]); tot = {2020: sum(t[1]["total"] for t in q20.values())}
    nwmw = sum(v[0] for t in q20.values() for k, v in t[1]["rows"].items() if gone(k, ["NORTHWEST"]))
    R["class_2020"] = {c: dict(mw=t[1]["total"], margin=t[1]["profit"] / t[1]["total"]) for c, t in q20.items()}
    R["northwest"] = dict(top_ten_mw=nwmw, share_of_2020=nwmw / tot[2020], total_2020=tot[2020])
    json.dump(R, open(sys.argv[1], "w"), indent=1, default=float); print(json.dumps(R, indent=1, default=float))
