"""Merge outputs. usage: python -I finalize.py OUTDIR RESULTS.json"""
import json, sys
o = sys.argv[1]; r = {e: json.load(open(f"{o}/india_{e}.json")) for e in ("2026", "2013")}
d = r["2026"]["dose"]; w = [(v["bp"], v["est"], v["se"]) for k, v in d.items() if k != "2026"]
s = sum(b * b / e**2 for b, _, e in w); m = sum(b * g / e**2 for b, g, e in w) / s
json.dump({"status": "exploratory, plans frozen 2026-12-22T05:00:16Z, commit b4a034e6", "india_stt_2026": r["2026"], "india_stt_2013": r["2013"],
  "posthoc_2026": json.load(open(o + "/posthoc_2026.json")), "posthoc_dose_slope_without_2026": dict(est=m, lo=m - 1.96 * s**-.5, hi=m + 1.96 * s**-.5),
  "second_implementation_D": {"2026": -0.2580643502304716, "2013": 0.05169439653648111},
  "hong_kong": "not run: detectable effect several times the predicted one; see scripts/tax_by_class/hk_stamp_duty/NOT_RUN.md",
  "korea": "not run: exchange investor-type data need a login (secondary sources)"}, open(sys.argv[2], "w"), indent=1); print(m, m - 1.96 * s**-.5, m + 1.96 * s**-.5)
print(r["2026"]["D"]["est"], r["2013"]["D"]["est"])
