"""Usage: finalize.py OUTJSON RESULTJSON. Copies aggregates, adds the cross-market verdicts; asserts that no name or code is present."""
import sys, json
o = json.load(open(sys.argv[1])); V = {k: [o[s]["verdicts"][k] for s in ("ercot", "isone")] for k in o["ercot"]["verdicts"]}
o["cross_market"] = {k: v[0] if v[0] == v[1] else "NO JOINT VERDICT (ERCOT %s, ISO-NE %s)" % tuple(v) for k, v in V.items()}
o["plan"] = dict(sha256="27c19b8963d94b0edf5eb9b55d56512f1d262a3815afce70f9f3e17a86029b56", frozen_utc="2026-12-22T04:36:35Z", status="exploratory, not registered")
def clean(x): return {k: clean(v) for k, v in x.items()} if isinstance(x, dict) else [clean(v) for v in x] if isinstance(x, list) else None if isinstance(x, float) and x != x else x
o = clean(o); t = json.dumps(o, indent=1); D = sys.argv[3]
for s in ("ercot", "isone"):
    for n in json.load(open(f"{D}/{s}_names_PRIVATE.json"))["i"]: assert f'"{n}"' not in t
open(sys.argv[2], "w").write(t); print(o["cross_market"])
