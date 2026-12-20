"""Re-run only the 'drop top 0.1% weekly swappers' robustness variant (it failed in the first run because of a
DuckDB open-result bug in build_trades, fixed since; AMENDMENTS A20) and patch it into raw_E1.json / raw_E3.json.
usage: python -I rob_top.py E1|E3"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv = [sys.argv[0], sys.argv[1], "--B", "9999"]
import analyze as A
from build_panel import *  # noqa
from power_rule import events
import datetime as dt
import pandas as pd

name = sys.argv[1]
ev = events()[name]
t_last = ev.week_start(ev.post[1] + 1)
if ev.post_cut:
    t_last = min(t_last, ev.post_cut)
S = Store(ev.chain, day_iso(t_last - 1))
P = pools_table(S, A.STEP0)
treated, control, _ = eligible_pairs(S, P, ev, A.STEP0)
d = pd.read_parquet(os.path.join(DATA, f"panel_{name}.parquet"))
keep = set(d.pair.unique())
pb, _ = peg_filter(S, P, ev, [tuple(map(int, p.split("-"))) for p in keep if tuple(map(int, p.split("-"))) in set(treated)],
                   ev.pre_start, t_last)
t_from = int(dt.datetime.fromisoformat(S.dates[0]).replace(tzinfo=dt.timezone.utc).timestamp())
w0, w1 = day_iso(ev.pre_start), day_iso(t_last - 1)
top = S.q(f"""WITH W AS (SELECT from_address fa, (epoch(dte::DATE) - {ev.sat0})//{WEEK} w, sum(n) n FROM swapedges
                        WHERE dte BETWEEN '{w0}' AND '{w1}' GROUP BY 1,2),
              Q AS (SELECT w, quantile_cont(n, 0.999) q FROM W GROUP BY 1)
              SELECT DISTINCT fa FROM W JOIN Q USING (w) WHERE W.n > Q.q""")
pan, _, _, _ = A.assemble(ev, S, P, t_from, pairs=(treated, control, []), drop_addrs=set(top.fa))
dd = A.finalize(pan, ev, keep, pb)
ds = A.did_sample(dd, ev)
out = {"n_addresses_dropped": int(len(top)), "Y1": A.ppml_safe(ds, "y1", ci=False, ri=False),
       "Y2": A.ols_safe(ds, "y2", ci=False, ri=False), "rerun_note": "re-run after the build_trades fix (A20)"}
f = os.path.join(DATA, f"raw_{name}.json")
R = json.load(open(f))
R[name]["robustness"]["drop_top_0.1pct_weekly_swappers"] = out
json.dump(R, open(f, "w"), indent=1, default=str)
print(name, json.dumps(out, default=str)[:600])
