"""Merge outputs into the results file. Usage: finalize.py RESULTS OUTFILE"""
import json, sys, re
r, o = sys.argv[1:3]; R = json.load(open(r + "/miso_netting.json")); A = json.load(open(r + "/amendment3.json"))
R["atom_by_bid_id_INVALID_see_amendment_3"] = R.pop("atom"); R["robust"]["R6_by_bid_id_INVALID_see_amendment_3"] = R["robust"].pop("R6_node_netting")
R["atom_by_location"] = {k: A[k] for k in ("pre", "post", "locations_per_day")}; R["robust"]["R6_location_netting"] = A["R6_location_netting"]; R["exact_balance_posthoc"] = A["exact_balance_posthoc"]
R["second_implementation"] = open(r + "/second.txt").read().strip()
R["plan"] = dict(sha256="f6268f51328fbfa7037ba611e3ff5dd4ffa27803016e1b657116f3d5b325f9bb", frozen_utc="2026-12-22T03:25:42Z", commit="da5f19319910806823c5e4d9f4021b30fe084f05", kind="exploratory, frozen plan, not registered")
json.dump(R, open(o, "w"), indent=1)
