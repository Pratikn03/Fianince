"""Runs the frozen plan. usage: main.py OUT.json PRE.pkl POST.pkl"""
import json, os, sys
import numpy as np
from scipy.stats import fisher_exact
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import analyze as A
T = A.DAY0
rows, blocks = A.load(sys.argv[2:3]); rows = {k: v for k, v in rows.items() if k[1] < T}; blocks = {k: v for k, v in blocks.items() if k < T}
r2, b2 = A.load(sys.argv[3:4]); rows.update({k: v for k, v in r2.items() if k[1] >= T}); blocks.update({k: v for k, v in b2.items() if k >= T})
d = (rows, blocks); PL = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "precision.json"))); r = {}
pl = PL["placebos"]
r["A_share"] = a = A.share_days(d, T); r["B_growth"] = g = A.growth(d, T); r["B_ppml"] = A.ppml(d, T); r["C_entry"] = A.entry(d, T)
lr = [o["share"]["log_ratio"] for o in pl.values()]; gs = [o["growth"]["slope"] for o in pl.values()]
def rule(est, placebo, interest):
    lo, hi = est["ci"]; v = est.get("log_ratio", est.get("slope"))
    if lo > 0 and v > max(placebo): return "SUPPORTS"
    if (hi < 0 and v < min(placebo)) or hi < interest: return "AGAINST"
    return "UNINFORMATIVE"
r["A_verdict"], r["B_verdict"] = rule(a, lr, 0.33), rule(g, gs, 0.5)
e = r["C_entry"]; po = sum(o["entry"]["offsetting"] for o in pl.values()); pn = sum(o["entry"]["entrants"] for o in pl.values())
r["C_test"] = dict(event_share=e["offsetting"] / e["entrants"], placebo_share=po / pn,
                   p_one_sided=float(fisher_exact([[e["offsetting"], e["entrants"] - e["offsetting"]], [po, pn - po]], "greater")[1]))
r["C_verdict"] = "SUPPORTS" if r["C_test"]["p_one_sided"] < .05 and r["C_test"]["event_share"] > max(o["entry"]["offsetting"] / o["entry"]["entrants"] for o in pl.values()) else "NOT SUPPORTED"
v = {r["A_verdict"], r["B_verdict"]}
r["verdict"] = "SUPPORTS" if v == {"SUPPORTS"} else "AGAINST" if "AGAINST" in v and "SUPPORTS" not in v else "UNINFORMATIVE"
r["secondary"] = dict(pooled=A.share(d, T), days_60_to_120=A.share_days(d, T, a=60, b=120), all_positions=A.share(d, T, den="pos"), two_touch_of_all=A.share(d, T, "two", "pos"), token=A.share(d, T, "off_t", "two_t"))
(B, _), (P, _) = A.window(d, T - 60, T), A.window(d, T, T + 60); I = A.I; stay = set(B) & set(P)
z = lambda W, S: (sum(W[c][I["off"]] for c in S), sum(W[c][I["two"]] for c in S))
r["split"] = {n: dict(off=float(o), two=float(t), share=float(o / t)) for n, (o, t) in dict(before_stay=z(B, stay), after_stay=z(P, stay),
             before_leave=z(B, set(B) - stay), after_new=z(P, set(P) - stay)).items()}
w0 = {c: B[c][I["off"]] / B[c][I["two"]] for c in stay if B[c][I["two"]] >= 10 and P[c][I["two"]] >= 10}
r["within_contract"] = dict(contracts=len(w0), mean_change_points=100 * float(np.mean([P[c][I["off"]] / P[c][I["two"]] - w0[c] for c in w0])),
                            moved_up=int(sum(P[c][I["off"]] / P[c][I["two"]] > w0[c] + .05 for c in w0)), moved_down=int(sum(P[c][I["off"]] / P[c][I["two"]] < w0[c] - .05 for c in w0)))
b, c, x, y = A.panel(d, T); q = 2 * (y - x) / (x + y)
r["dose"] = {n: dict(n=int(m.sum()), growth=float(q[m].mean()), se=float(q[m].std(ddof=1) / m.sum() ** .5)) for n, m in
             {"none (<0.5%)": b < .005, "0.5-5%": (b >= .005) & (b < .05), "5% and more": b >= .05}.items()}
r["robust"] = dict(min_20=A.growth(d, T, min_ben=20, min_base=10))
for n in ("off", "two", "pos", "n"):
    r.setdefault("months", {})[n] = [float(sum(v[I[n]] for (_, t), v in rows.items() if T + 30 * k <= t < T + 30 * k + 30)) for k in range(-12, 4)]
json.dump(r, open(sys.argv[1], "w"), indent=1, default=float); print(json.dumps(r, default=float))
