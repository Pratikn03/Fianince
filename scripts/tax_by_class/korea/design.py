"""Precision of a before/after comparison of trader-class shares on KOSPI, from months before June 2019 only.
There is no control product in this table, so this is NOT the India design. It asks only whether the fallback could see the effect.
usage: python -I design.py RAWDIR [OUT.json]"""
import glob
import json
import math
import sys

import numpy as np
import pandas as pd
import scipy.stats as st

RAW = sys.argv[1]
LAST = "201905"
CUTS = {"2019-06": -5, "2021-01": -2, "2023-01": -3, "2024-01": -2, "2025-01": -3, "2026-01": 5}  # bp of sale value, both markets
WHO = {"AA": "INST", "AB": "INDIV", "AC": "FOREIGN", "BA": "INST", "BB": "INDIV", "BC": "FOREIGN", "A": "ALL", "B": "ALL"}


def load():
    rec = {}
    for p in glob.glob(RAW + "/ecos/*.json"):
        with open(p) as f:
            rows = json.load(f)["StatisticSearch"]["row"]
        for r in rows:
            assert r["TIME"] <= LAST and r["ITEM_CODE2"] == "VA"
            k = r["ITEM_CODE1"][3:]
            rec.setdefault(r["TIME"], {})[k[0], WHO[k]] = float(r["DATA_VALUE"])
    x = pd.DataFrame(rec).T.sort_index()
    assert len(x) == 185 and not x.isna().any().any()
    assert (abs(x["A", "ALL"] / x["B", "ALL"] - 1) < 1e-4).all()  # total sales equal total purchases
    return x


def main():
    x = load()
    out = {"months": [x.index[0], x.index[-1]], "cuts_bp": CUTS, "rows": []}
    tot = x["A", "ALL"] + x["B", "ALL"]
    for c in ("FOREIGN", "INDIV", "INST"):
        v = x["A", c] + x["B", c]
        y = np.log(v / (tot - v)).to_numpy()
        for n in (3, 6):
            pl = np.array([y[k:k + n].mean() - y[k - n:k].mean() for k in range(n, len(y) - n + 1)])
            blocks = len(y) // (2 * n)
            sd = pl.std(ddof=1) * math.sqrt(1 + 1 / blocks)
            m = st.t.ppf(.975, blocks - 1) + st.t.ppf(.8, blocks - 1)
            pooled = 5 * sd / math.sqrt(sum(b * b for b in CUTS.values()))  # all six events, slope per bp, scaled to 5 bp
            out["rows"].append({"class": c, "months_each_side": n, "placebos": len(pl), "blocks": blocks, "se": sd,
                                "mde80_one_event": m * sd, "mde80_six_events_per_5bp": m * pooled})
    # reference sizes, ASSUMPTIONS: unit elasticity to round-trip cost; 30 bp tax plus 10 bp (low-margin class) or 30 bp (others) of other cost
    out["ref_central"] = math.log(40 / 35) - math.log(60 / 55)
    out["ref_upper"] = math.log(30 / 25)  # the class pays nothing but the tax and nobody else responds
    for r in out["rows"]:
        print({k: round(float(v), 3) if isinstance(v, float) else v for k, v in r.items()})
    print("reference for a 5 bp change: central", round(out["ref_central"], 3), "upper", round(out["ref_upper"], 3))
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as f:
            json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
