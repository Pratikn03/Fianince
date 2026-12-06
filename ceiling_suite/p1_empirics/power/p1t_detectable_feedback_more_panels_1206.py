"""More panels for the post hoc power simulation of the registered P1T statistics (blind panel round 12, R4-014;
written and run 6 December 2026; post hoc, not registered; simulation only, no market data and no holdout file read).

p1t_detectable_feedback.py used 4 panels per value of lambda (seed 20261128). This script repeats its design with
PANELS panels per lambda and a new seed, so that the expected statistic, the expected reverse-causality check and the
two values of lambda quoted in the paper carry Monte Carlo intervals. The design values (284 stocks, 1,000 fit origins,
1,216 evaluation days) and the observed statistics are taken from the saved output of the first run
(p1t_detectable_feedback_results.json), not from the holdout results. The simulation and the statistics are the first
script's, copied without change; the executor's functions compute the statistics.
"""
import datetime
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import p1t_executor as px  # noqa: E402

P1M = json.loads((HERE.parent / "results/p1m_results.json").read_text())["runs"]["primary"]
FIRST = json.loads((HERE / "p1t_detectable_feedback_results.json").read_text())
OUT = HERE / "p1t_detectable_feedback_more_panels_1206_results.json"
SEED = 20261206
N_STOCKS, N_FIT, N_EVAL = FIRST["n_stocks"], FIRST["n_fit"], FIRST["n_eval"]
BURN = 400
LAMBDAS = (0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 8.5, 9.0, 10.0)
PANELS = int(sys.argv[1]) if len(sys.argv) > 1 else 24
CLASSES = ("Foreign", "Trust", "Dealers")


def simulate(lam, rng):
    th = P1M["theta"]
    a = np.array(th["a"]); kap = th["kappa"]; r = np.array(th["r"]); w = np.array(th["w"]).copy()
    w[0] *= lam
    s2x = P1M["equations"]["price"]["sigma2"]
    s2u = np.array([P1M["equations"][c]["sigma2"] for c in CLASSES])
    T = BURN + N_FIT + N_EVAL + 3
    N = N_STOCKS
    x = np.zeros((N, T)); u = np.zeros((3, N, T))
    ex = rng.normal(0, np.sqrt(s2x), (N, T)); eu = rng.normal(0, 1, (3, N, T)) * np.sqrt(s2u)[:, None, None]
    p = len(a)
    for t in range(1, T):
        xs = sum(a[j] * x[:, t - 1 - j] for j in range(p) if t - 1 - j >= 0)
        x[:, t] = xs + kap * u[:, :, t - 1].sum(0) + ex[:, t]
        u[:, :, t] = r[:, None] * u[:, :, t - 1] + w[:, None] * x[:, t - 1][None, :] + eu[:, :, t]
    sl = slice(BURN, T)
    x = x[:, sl]; u = u[:, :, sl]
    T = x.shape[1]
    prep = {"x": x, "u": {"Foreign": u[0], "Trust": u[1], "DealerOwn": u[2], "Hedge": np.zeros((N, T))},
            "limit": np.zeros((N, T)), "U": np.arange(N)}
    us = np.ones((N, T), bool); us[:, 0] = False; us[:, -1] = False
    prep["usable"] = us
    fit_mask = np.zeros(T, bool); fit_mask[1:N_FIT + 1] = True
    eval_mask = np.zeros(T, bool); eval_mask[N_FIT + 1:N_FIT + 1 + N_EVAL] = True
    return prep, fit_mask, eval_mask


def stats(lam, rng):
    prep, fm, em = simulate(lam, rng)
    D, _ = px.panel_D(px.panel_L(prep, fm, em, "Foreign"))
    xr, usr = px.residual_basis(prep, fm)
    Drc, _ = px.panel_D(px.panel_L(prep, fm, em, "Foreign", x=xr, usable=usr))
    return D, Drc


def crossing(lams, vals, target):
    for k in range(1, len(lams)):
        if (vals[k - 1] - target) * (vals[k] - target) <= 0 and vals[k] != vals[k - 1]:
            return float(lams[k - 1] + (target - vals[k - 1]) * (lams[k] - lams[k - 1]) / (vals[k] - vals[k - 1]))
    return None


def main():
    rng = np.random.default_rng(SEED)
    draws = {}
    rows = []
    for lam in LAMBDAS:
        d = np.array([stats(lam, rng) for _ in range(PANELS)])
        draws[lam] = d
        se = d.std(0, ddof=1) / np.sqrt(PANELS)
        rows.append({"lambda": lam, "E_D": float(d[:, 0].mean()), "mc_se_D": float(se[0]),
                     "E_D_rc": float(d[:, 1].mean()), "mc_se_D_rc": float(se[1]),
                     "sd_D_across_panels": float(d[:, 0].std(ddof=1)),
                     "sd_D_rc_across_panels": float(d[:, 1].std(ddof=1))})
        print(rows[-1], flush=True)
    lams = list(LAMBDAS)
    obs_D = FIRST["observed"]["D"]
    upper = FIRST["observed"]["D_rc_ci95"][1]
    # Monte Carlo intervals for the two crossings: resample panels within each lambda (percentile, 2,000 resamples)
    brng = np.random.default_rng(SEED + 1)
    cD, cRC = [], []
    for _ in range(2000):
        mD, mRC = [], []
        for lam in lams:
            idx = brng.integers(0, PANELS, PANELS)
            mD.append(draws[lam][idx, 0].mean()); mRC.append(draws[lam][idx, 1].mean())
        cD.append(crossing(lams, mD, obs_D)); cRC.append(crossing(lams, mRC, upper))

    def pct(v):
        ok = [x for x in v if x is not None]
        return {"share_with_a_crossing": len(ok) / len(v),
                "ci95": [float(np.percentile(ok, 2.5)), float(np.percentile(ok, 97.5))] if ok else None}
    r1 = [r for r in rows if r["lambda"] == 1.0][0]
    out = {"spec": __doc__.split("\n\n")[0], "computed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "seed": SEED, "panels_per_lambda": PANELS, "n_stocks": N_STOCKS, "n_fit": N_FIT, "n_eval": N_EVAL,
           "observed_from_first_run_output": {"D": obs_D, "D_rc_upper95": upper}, "grid": rows,
           "at_estimate": {"E_D": r1["E_D"], "E_D_ci95": [r1["E_D"] - 1.96 * r1["mc_se_D"], r1["E_D"] + 1.96 * r1["mc_se_D"]],
                           "E_D_rc": r1["E_D_rc"],
                           "E_D_rc_ci95": [r1["E_D_rc"] - 1.96 * r1["mc_se_D_rc"], r1["E_D_rc"] + 1.96 * r1["mc_se_D_rc"]],
                           "observed_over_expected": obs_D / r1["E_D"],
                           "observed_over_expected_ci95": [obs_D / (r1["E_D"] + 1.96 * r1["mc_se_D"]),
                                                           obs_D / (r1["E_D"] - 1.96 * r1["mc_se_D"])]},
           "lambda_matching_observed_D": crossing(lams, [r["E_D"] for r in rows], obs_D),
           "lambda_matching_observed_D_mc": pct(cD),
           "lambda_at_upper95_of_check": crossing(lams, [r["E_D_rc"] for r in rows], upper),
           "lambda_at_upper95_of_check_mc": pct(cRC),
           "first_run": {"panels": FIRST["reps"], "lambda_matching_observed_D":
                         FIRST["power_at_estimate"]["lambda_matching_observed_D"],
                         "lambda_at_upper95": FIRST["lambda_at_upper95"]}}
    OUT.write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "grid"}, indent=1))


if __name__ == "__main__":
    main()
