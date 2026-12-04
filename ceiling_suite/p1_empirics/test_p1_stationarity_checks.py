"""Offline test of the data part (Part B) of p1_stationarity_checks.py on a synthetic panel. No market data.

The synthetic economy has a foreign rule with two horizons,
    u_t = r u_{t-1} + c1 x_{t-1} + c2 x_{t-2} + eta_t,   response to the level c1 + c2, to the last change -c2,
and level-only rules for the other two classes. The test checks that `encompassing` recovers both responses, that
the level-only and change-only specifications return responses of opposite sign in this economy, that the unit-root
tests see stationary flows, and that every function returns finite numbers. It writes
test_p1_stationarity_checks_results.json next to this file.
"""
import json
import sys
from pathlib import Path

import numpy as np

import p1_stationarity_checks as sc

HERE = Path(__file__).resolve().parent
LEVEL, CHANGE = 0.30, -1.50                 # foreign response to the level and to the last change
R = np.array([0.35, 0.41, 0.33])
W_OTHERS = (0.065, -0.022)
A = np.array([0.957, 0.006, 0.029, -0.011, -0.009])
KAPPA, SD_PRICE, SD_FLOW = 0.0037, 0.0188, np.array([0.25, 0.09, 0.118])


def simulate(rng, n, T, burn=300):
    total = T + burn
    x = np.zeros((n, total))
    u = np.zeros((n, 3, total))
    c2 = -CHANGE
    c1 = LEVEL - c2
    for t in range(5, total):
        x[:, t] = x[:, t - 5:t][:, ::-1] @ A + KAPPA * u[:, :, t - 1].sum(1) + rng.normal(0, SD_PRICE, n)
        eta = rng.standard_normal((n, 3)) * SD_FLOW
        u[:, :, t] = u[:, :, t - 1] * R + eta
        u[:, 0, t] += c1 * x[:, t - 1] + c2 * x[:, t - 2]
        u[:, 1, t] += W_OTHERS[0] * x[:, t - 1]
        u[:, 2, t] += W_OTHERS[1] * x[:, t - 1]
    x, u = x[:, burn:], u[:, :, burn:]
    usable = np.zeros((n, T), bool)
    usable[:, 1:-1] = True
    return {"x": x, "u": {"Foreign": u[:, 0], "Trust": u[:, 1], "DealerTotal": u[:, 2]}, "usable": usable,
            "U": np.arange(n), "limit": np.zeros((n, T))}


def main():
    n, T, B = 120, 700, 199
    rng = np.random.default_rng(7)
    prep = simulate(rng, n, T)
    mask = np.ones(T, bool)
    res = sc.run_part_b(prep, mask, B)
    enc = res["encompassing"]["Foreign"]
    lev, dif = res["rules_level"]["Foreign"]["w"], res["rules_first_differenced"]["Foreign"]["w"]
    inn = res["rules_innovations"]["Foreign"]["w"]
    inside = lambda v, truth: v["ci95"][0] - 3 * v["se"] <= truth <= v["ci95"][1] + 3 * v["se"]
    checks = {
        "encompassing recovers the level response": inside(enc["response_to_level"], LEVEL),
        "encompassing recovers the response to the last change": inside(enc["response_to_last_change"], CHANGE),
        "level-only specification: positive foreign response": lev["est"] > 0,
        "change-only specification: negative foreign response": dif["est"] < 0,
        "innovations specification: negative foreign response": inn["est"] < 0,
        "T11.3 rule returns False in this economy": res["T11_3"]["passed"] is False,
        "flows pass the ADF test in more than 90% of stocks": all(
            res["per_stock"]["series"][c]["share_adf_p_below_0_05"] > 0.9 for c in sc.CLASSES),
        "T11.2 rule returns True on stationary flows": res["per_stock"]["T11_2_passed"] is True,
        "local projections finite at lags 0, 1, 2, 3, 5": all(
            np.isfinite(res["local_projections"][c][str(h)]["est"]) for c in sc.CLASSES for h in sc.LAGS_LP),
        "foreign local projection at lag 1 negative, as built": res["local_projections"]["Foreign"]["1"]["est"] < 0,
    }
    out = {"design": {"n": n, "T": T, "B": B, "level": LEVEL, "change": CHANGE}, "checks": checks,
           "encompassing_foreign": enc, "level_w": lev, "first_differenced_w": dif, "innovations_w": inn,
           "local_projections_foreign": res["local_projections"]["Foreign"],
           "per_stock_rules": res["per_stock"]["rules"], "passed": bool(all(checks.values()))}
    (HERE / "test_p1_stationarity_checks_results.json").write_text(json.dumps(out, indent=1, default=float))
    for k, v in checks.items():
        print("PASS" if v else "FAIL", k)
    print("level", round(lev["est"], 4), "first-differenced", round(dif["est"], 4), "innovations", round(inn["est"], 4),
          "encompassing level/change", round(enc["response_to_level"]["est"], 4),
          round(enc["response_to_last_change"]["est"], 4))
    print("local projections, foreign:", {h: round(v["est"], 4) for h, v in res["local_projections"]["Foreign"].items()})
    sys.exit(0 if out["passed"] else 1)


if __name__ == "__main__":
    main()
