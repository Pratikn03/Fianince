"""Precision and natural variation from blocks before the rule change only. usage: precision.py PRE.pkl"""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import analyze as A
d = A.load([sys.argv[1]]); assert max(k[1] for k in d[0]) <= A.DAY0
d = ({k: v for k, v in d[0].items() if k[1] < A.DAY0}, {k: v for k, v in d[1].items() if k < A.DAY0})
P = [A.DAY0 - 60 - 30 * j for j in range(8)]; out = {}
for t in P:
    o = dict(share=A.share_days(d, t), pooled=A.share(d, t), share_of_all_positions=A.share(d, t, den="pos"), token=A.share(d, t, "off_t", "two_t"),
             growth=A.growth(d, t), ppml=A.ppml(d, t), entry=A.entry(d, t)); out[str(t)] = o
g = lambda f: [f(o) for o in out.values()]
summ = dict(share_log_ratios=g(lambda o: round(o["share"]["log_ratio"], 3)), share_se=g(lambda o: round(o["share"]["se"], 3)),
            levels=g(lambda o: round(o["share"]["after"], 4)),
            growth=g(lambda o: round(o["growth"]["slope"], 3)), growth_se=g(lambda o: round(o["growth"]["se"], 3)),
            ppml=g(lambda o: round(o["ppml"]["slope"], 3)), ppml_se=g(lambda o: round(o["ppml"]["se"], 3)),
            n=g(lambda o: (o["growth"]["n"], o["growth"]["with_benefit"])), entry=g(lambda o: (o["entry"]["offsetting"], o["entry"]["two_touch"], o["entry"]["entrants"])))
for k in ("share", "growth", "ppml"):
    s = np.median(summ[k + "_se"]); summ[k + "_mde"] = float(2.8 * s)
summ["share_log_ratio_sd"] = float(np.std(summ["share_log_ratios"], ddof=1))
json.dump(dict(summary=summ, placebos=out), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "precision.json"), "w"), indent=1, default=float)
print(json.dumps(summ))
