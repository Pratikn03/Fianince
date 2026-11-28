"""How large could foreign feedback in Taiwan be, given the registered P1T reverse-causality check? (post hoc, not
registered; simulation only, no market data are read.)

Inputs, all already public:
- the P1M development-period estimates (results/p1m_results.json): persistences a_j, impact kappa, class rules
  (r_c, w_c), residual variances;
- the registered P1T holdout outcome (results/p1t_holdout_results_full_A4.json): the reverse-causality check
  D_rc = -0.0065 with 95% interval [-0.0316, 0.0165], and the window lengths (1,000 fit origins, 1,216 holdout days,
  284 stocks).

The simulation draws panels from the P1M closed loop, x_t = sum_j a_j x_{t-j} + kappa U_{t-1} + e_t and
u_{c,t} = r_c u_{c,t-1} + w_c x_{t-1} + eta_{c,t}, with the foreign response scaled to lambda * w_F, and applies the
registered statistic and the registered reverse-causality check, using the executor's own functions
(p1t_executor.panel_L, residual_basis, panel_D). It reports E[D] and E[D_rc] as functions of lambda, and the lambda at
which E[D_rc] reaches the check's observed upper 95% bound and its 80%-power detectable size.
"""
import datetime
import hashlib
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import p1t_executor as px  # noqa: E402

P1M = json.loads((HERE.parent / "results/p1m_results.json").read_text())["runs"]["primary"]
HOLD = json.loads((HERE.parent / "results/p1t_holdout_results_full_A4.json").read_text())
SEED = 20261128
N_STOCKS = HOLD["diagnostics"]["reverse_causality"]["n_stocks"]          # 284
N_FIT = HOLD["n_days"]["fit_origins"]                                      # 1000
N_EVAL = HOLD["n_days"]["holdout"]                                         # 1216
BURN = 400
LAMBDAS = (0.0, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 8.5, 9.0, 9.5, 10.0)
REPS = 4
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
    rows = []
    for lam in LAMBDAS:
        d = np.array([stats(lam, rng) for _ in range(REPS)])
        rows.append({"lambda": lam, "E_D": float(d[:, 0].mean()), "sd_D_across_reps": float(d[:, 0].std(ddof=1)),
                     "E_D_rc": float(d[:, 1].mean()), "sd_D_rc_across_reps": float(d[:, 1].std(ddof=1))})
        print(rows[-1], flush=True)
    rc = HOLD["diagnostics"]["reverse_causality"]
    lo, hi = rc["ci95"]
    se = (hi - lo) / (2 * 1.959964)
    mde80 = (1.644854 + 0.841621) * se           # one-sided 5% test, 80% power
    lams = [r["lambda"] for r in rows]; erc = [r["E_D_rc"] for r in rows]
    th = P1M["theta"]; kap = th["kappa"]; wF = th["w"][0]; rF = th["r"][0]
    S = float(np.sum(th["a"]) + sum(kap * w / (1 - r) for w, r in zip(th["w"], th["r"])))
    out = {"spec": "post hoc power of the registered P1T reverse-causality check (simulation, not registered)",
           "computed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           "executor_sha256": hashlib.sha256((HERE.parent / "p1t_executor.py").read_bytes()).hexdigest(),
           "seed": SEED, "reps": REPS, "n_stocks": N_STOCKS, "n_fit": N_FIT, "n_eval": N_EVAL,
           "observed": {"D": HOLD["primary_file"]["primary"]["D"], "D_rc": rc["D"], "D_rc_ci95": rc["ci95"],
                        "D_rc_se_from_ci": se, "D_rc_mde80": mde80},
           "grid": rows, "kappa": kap, "w_F_dev": wF, "r_F_dev": rF, "budget_S_dev": S}
    for name, target in (("upper95", hi), ("mde80", mde80)):
        lam = crossing(lams, erc, target)
        out[f"lambda_at_{name}"] = lam
        out[f"H_F_at_{name}"] = None if lam is None else float(kap * lam * wF / (1 - rF))
    out["H_F_dev"] = float(kap * wF / (1 - rF))
    # power at the development estimate (lambda = 1), with the realized standard errors of the registered statistics
    from scipy.stats import norm
    plo, phi_ = HOLD["primary_file"]["primary"]["ci95"]
    se_D = (phi_ - plo) / (2 * 1.959964)
    r1 = [r for r in rows if r["lambda"] == 1.0][0]
    out["power_at_estimate"] = {
        "D_se_from_ci": se_D, "E_D": r1["E_D"], "E_D_rc": r1["E_D_rc"],
        "primary_power_one_sided_5pct": float(1 - norm.cdf(1.644854 - r1["E_D"] / se_D)),
        "check_power_one_sided_5pct": float(1 - norm.cdf(1.644854 - r1["E_D_rc"] / se)),
        "lambda_matching_observed_D": crossing(lams, [r["E_D"] for r in rows], HOLD["primary_file"]["primary"]["D"])}
    (HERE / "p1t_detectable_feedback_results.json").write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "grid"}, indent=1))


if __name__ == "__main__":
    main()
