"""Adds plan sections 5.2-5.4 and writes the results file. usage: finalize.py RESULTS.json OUT.json"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run, tables as T
r = json.load(open(sys.argv[1])); P = T.paths(run.Q[2020])
after = dict(import_=4164644, export=4180434, wheel=626144, internal=38946924)          # monitor, 2021 Q3 report, Table 3-28
after["import"] = after.pop("import_"); cl = {}
for c in T.CATS:
    t = P[c][1]; g = {n: sum(v[0] for k, v in t["rows"].items() if run.gone(k, d)) for n, d in
                      (("northwest", ["NORTHWEST"]), ("any_closed_or_merged", run.PLAN + run.MORE))}
    cl[c] = dict(margin=t["profit"] / t["total"], mw_2020=t["total"], mw_2021=after[c], change=after[c] / t["total"] - 1,
                 change_without_northwest=after[c] / (t["total"] - g["northwest"]) - 1,
                 change_without_closed_or_merged=after[c] / (t["total"] - g["any_closed_or_merged"]) - 1)
r["classes_jan_sep"] = cl; r.pop("class_2020")
a, b = sum(v["mw_2020"] for v in cl.values()), sum(after.values())
r["northwest"].update(total_2021=b, change=b / a - 1, change_without_northwest=b / (a - r["northwest"]["top_ten_mw"]) - 1)
one = run.single("2021q3-som-pjm-sec3")[1]; before = {k: v for t in P.values() for k, v in t[1]["rows"].items()}
fr = run.frozen_rows(run.PLAN + run.MORE)
r["stayers_leavers"] = dict(margin_seen_2021=sum(v[2] for v in fr if v[4]) / sum(v[4] for v in fr), margin_not_seen=sum(v[2] for v in fr if not v[4]) / sum(not v[4] for v in fr))
r["status"] = "exploratory, frozen plan, amended after part of the outcome was seen"; r["plan"] = dict(frozen_utc="2026-12-22T04:46:02Z", commit="4bc43e78", sha256="15b0bb8d902d472ba85fd0facd286af53907865df92801f234074f656497437c")
r["verdict_as_frozen"] = "NOT COMPUTABLE"; r["verdict_amended"] = r.pop("verdict")
json.dump(r, open(sys.argv[2], "w"), indent=1); print(json.dumps({k: r[k] for k in ("classes_jan_sep", "northwest", "stayers_leavers")}, indent=0))
