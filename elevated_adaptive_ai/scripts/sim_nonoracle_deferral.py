#!/usr/bin/env python3
"""
Out-of-Sample (Non-Oracle) Calibration & Regime-Shift Robustness Benchmark
for the Finite-Sample Deferral Experiment (Section 7.4 / Supplement Section S-app:primitives).

Evaluates strictly on the exact archived simulation draws in:
  repo/validation/paper1/decision_revision/deferral_draws.csv

1. Calibration (Training) Split: 'archived' run (N = 800, a = 0.20).
   Learns:
     - Non-oracle ceiling-only cutoff tau_hat minimizing training mean loss across {0.49, 0.51, 0.53}.
     - Optimal deferral half-width delta_hat in {0.00, 0.002, 0.005, 0.01, 0.015, 0.02, 0.03, 0.04}
       for Known-a and Estimated-a rules separately.
2. Out-of-Sample In-Distribution Test: 'second' run (N = 1,600, a = 0.20).
3. Out-of-Sample Regime-Shift Test: 'grid' run at a = 0.10 (N = 800) and a = 0.30 (N = 800),
   holding the policy ceilings fixed at {0.49, 0.51, 0.53} so the supervisor must adapt
   without knowing whether true persistence shifted.

Outputs:
  - results_nonoracle_deferral.json
  - fig_nonoracle_deferral.pdf
"""
import csv
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

DRAWS_PATH = Path("/working_dir/c_c042c2fbbf71b268/repo/validation/paper1/decision_revision/deferral_draws.csv")
CEILINGS = (0.49, 0.51, 0.53)
DELAY = 0.01
BREACH = 0.25


def truth_S(a, width):
    r = 0.6 + width * np.array([-1.0, 1.0]) / math.sqrt(3.0)
    return a + float(np.sum(0.12 / (1.0 - r)))


def load_rows():
    rows = []
    with open(DRAWS_PATH, newline="") as f:
        for r in csv.DictReader(f):
            rows.append({
                "run": r["run"],
                "a": float(r["a"]),
                "width": float(r["width"]),
                "S12": float(r["S12"]),
                "a_fitted": float(r["a_fitted"]) if r["a_fitted"] not in ("", "nan", "NaN") else math.nan,
                "S_fitted": float(r["S_fitted"]) if r["S_fitted"] not in ("", "nan", "NaN") else math.nan,
                "status": r["status"],
            })
    return rows


def eval_loss_for_theta(theta, S, a, ceiling):
    return (1.0 - theta) * (S - a) + BREACH * (a + theta * (S - a) > ceiling)


def eval_screened_rule(est, S, a, ceiling, band, pay_delay=True):
    """Exact deferral decision logic matching deferral.py."""
    tol = 8.0 * np.finfo(float).eps * max(1.0, abs(ceiling), abs(band))
    valid = np.isfinite(est)
    half = valid & (est < ceiling - band - tol)
    third = valid & (est > ceiling + band + tol)
    defer = ~(half | third)
    theta = np.where(half, 0.5, 1.0 / 3.0)
    losses = eval_loss_for_theta(theta, S, a, ceiling) + (DELAY * defer if pay_delay else 0.0)
    return losses, defer


def eval_ceiling_only(tau, S, a, ceiling):
    theta = (1.0 / 3.0) if ceiling < tau else 0.5
    return eval_loss_for_theta(np.full_like(S, theta), S, a, ceiling)


def extract_arrays(subset):
    S = np.array([truth_S(r["a"], r["width"]) for r in subset])
    a = np.array([r["a"] for r in subset])
    S12 = np.array([r["S12"] for r in subset])
    af = np.array([r["a_fitted"] for r in subset])
    bad = np.array([r["status"] != "ok" for r in subset])
    est_known = 0.5 * (S12 + a)
    est_fitted = np.where(bad, np.nan, 0.5 * (S12 + af))
    return S, a, est_known, est_fitted


def mean_across_ceilings(loss_fn):
    per_c = [loss_fn(c) for c in CEILINGS]
    avg_per_draw = np.mean(np.column_stack(per_c), axis=1)
    return {
        "by_ceiling": {f"{c:.2f}": float(np.mean(l)) for c, l in zip(CEILINGS, per_c)},
        "mean": float(np.mean(avg_per_draw)),
        "se": float(np.std(avg_per_draw, ddof=1) / math.sqrt(len(avg_per_draw))),
        "per_draw": avg_per_draw,
    }


def main():
    rows = load_rows()
    train_rows = [r for r in rows if r["run"] == "archived" and abs(r["a"] - 0.2) < 1e-9]
    test_id_rows = [r for r in rows if r["run"] == "second" and abs(r["a"] - 0.2) < 1e-9]
    test_a01_rows = [r for r in rows if r["run"] == "grid" and abs(r["a"] - 0.1) < 1e-9]
    test_a03_rows = [r for r in rows if r["run"] == "grid" and abs(r["a"] - 0.3) < 1e-9]
    test_shift_rows = test_a01_rows + test_a03_rows

    print(f"Loaded counts: train={len(train_rows)}, test_id={len(test_id_rows)}, "
          f"grid_a01={len(test_a01_rows)}, grid_a03={len(test_a03_rows)}")

    # 1. Calibrate non-oracle parameters strictly on train_rows ('archived', N=800)
    S_tr, a_tr, ek_tr, ef_tr = extract_arrays(train_rows)

    tau_grid = np.linspace(0.45, 0.55, 101)
    best_tau, best_tau_loss = None, 1e9
    for tau in tau_grid:
        m = mean_across_ceilings(lambda c: eval_ceiling_only(tau, S_tr, a_tr, c))["mean"]
        if m < best_tau_loss:
            best_tau_loss = m
            best_tau = float(tau)

    band_grid = [0.0, 0.002, 0.005, 0.01, 0.015, 0.02, 0.03, 0.04]
    best_band_known, best_bk_loss = None, 1e9
    best_band_fitted, best_bf_loss = None, 1e9
    for b in band_grid:
        mk = mean_across_ceilings(lambda c: eval_screened_rule(ek_tr, S_tr, a_tr, c, b, True)[0])["mean"]
        mf = mean_across_ceilings(lambda c: eval_screened_rule(ef_tr, S_tr, a_tr, c, b, True)[0])["mean"]
        if mk < best_bk_loss:
            best_bk_loss, best_band_known = mk, float(b)
        if mf < best_bf_loss:
            best_bf_loss, best_band_fitted = mf, float(b)

    print(f"Calibrated on archived (N=800): tau_hat={best_tau:.3f} (train loss={best_tau_loss:.5f}), "
          f"band_known_hat={best_band_known:.3f} (train={best_bk_loss:.5f}), "
          f"band_fitted_hat={best_band_fitted:.3f} (train={best_bf_loss:.5f})")

    # 2. Evaluate all rules out-of-sample across splits
    splits = {
        "in_dist_a02": test_id_rows,
        "shift_a01": test_a01_rows,
        "shift_a03": test_a03_rows,
        "shift_pooled": test_shift_rows,
    }

    summary = {
        "calibration": {
            "train_N": len(train_rows),
            "tau_hat": best_tau,
            "band_known_hat": best_band_known,
            "band_fitted_hat": best_band_fitted,
        },
        "splits": {},
    }

    for name, subset in splits.items():
        S, a, ek, ef = extract_arrays(subset)
        rules_res = {}

        r_half = mean_across_ceilings(lambda c: eval_loss_for_theta(np.full_like(S, 0.5), S, a, c))
        r_third = mean_across_ceilings(lambda c: eval_loss_for_theta(np.full_like(S, 1.0/3.0), S, a, c))
        r_oracle_c = mean_across_ceilings(lambda c: eval_ceiling_only(0.50, S, a, c))
        r_cal_c = mean_across_ceilings(lambda c: eval_ceiling_only(best_tau, S, a, c))
        r_kf_fix = mean_across_ceilings(lambda c: eval_screened_rule(ek, S, a, c, 0.02, True)[0])
        r_kf_cal = mean_across_ceilings(lambda c: eval_screened_rule(ek, S, a, c, best_band_known, True)[0])
        r_ef_fix = mean_across_ceilings(lambda c: eval_screened_rule(ef, S, a, c, 0.02, True)[0])
        r_ef_cal = mean_across_ceilings(lambda c: eval_screened_rule(ef, S, a, c, best_band_fitted, True)[0])
        r_ef_imm = mean_across_ceilings(lambda c: eval_screened_rule(ef, S, a, c, 0.02, False)[0])

        # Paired differences vs calibrated ceiling-only
        diff_kf_cal = r_kf_cal["per_draw"] - r_cal_c["per_draw"]
        diff_ef_cal = r_ef_cal["per_draw"] - r_cal_c["per_draw"]

        for rk, rv in [
            ("always_half", r_half),
            ("always_third", r_third),
            ("ceiling_oracle_050", r_oracle_c),
            ("ceiling_calibrated", r_cal_c),
            ("known_a_band002", r_kf_fix),
            ("known_a_calibrated", r_kf_cal),
            ("fitted_a_band002", r_ef_fix),
            ("fitted_a_immediate", r_ef_imm),
            ("fitted_a_calibrated", r_ef_cal),
        ]:
            rules_res[rk] = {
                "by_ceiling": rv["by_ceiling"],
                "mean": rv["mean"],
                "se": rv["se"],
            }

        def _strat_se(d):
            keys = sorted(set((r["a"], r["width"]) for r in subset))
            nt = len(d)
            vs = 0.0
            for k in keys:
                idx = [i for i, r in enumerate(subset) if (r["a"], r["width"]) == k]
                wt = len(idx) / nt
                v = float(np.var(d[idx], ddof=1)) if len(idx) > 1 else 0.0
                vs += (wt ** 2) * (v / len(idx))
            return math.sqrt(vs)

        rules_res["paired_known_cal_minus_ceil_cal"] = {
            "diff": float(np.mean(diff_kf_cal)),
            "stratified_se": float(_strat_se(diff_kf_cal)),
        }
        rules_res["paired_fitted_cal_minus_ceil_cal"] = {
            "diff": float(np.mean(diff_ef_cal)),
            "stratified_se": float(_strat_se(diff_ef_cal)),
        }

        summary["splits"][name] = {"N": len(subset), "rules": rules_res}
        print(f"\n=== Split: {name} (N={len(subset)}) ===")
        for rk in ["always_half", "always_third", "ceiling_calibrated", "known_a_band002",
                   "known_a_calibrated", "fitted_a_band002", "fitted_a_calibrated"]:
            rv = rules_res[rk]
            print(f"  {rk:22s}: mean={rv['mean']:.5f} (0.49={rv['by_ceiling']['0.49']:.4f}, "
                  f"0.51={rv['by_ceiling']['0.51']:.4f}, 0.53={rv['by_ceiling']['0.53']:.4f})")
        print(f"  Paired Known-a(cal) - Ceil(cal): {rules_res['paired_known_cal_minus_ceil_cal']['diff']:+.5f} "
              f"(SE {rules_res['paired_known_cal_minus_ceil_cal']['stratified_se']:.5f})")
        print(f"  Paired Fitted-a(cal) - Ceil(cal): {rules_res['paired_fitted_cal_minus_ceil_cal']['diff']:+.5f} "
              f"(SE {rules_res['paired_fitted_cal_minus_ceil_cal']['stratified_se']:.5f})")

    with open("results_nonoracle_deferral.json", "w") as f:
        json.dump(summary, f, indent=2)

    # Plot publication-grade 2-panel vector PDF
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 8.5,
        "axes.titlesize": 9.2,
        "axes.labelsize": 8.5,
        "legend.fontsize": 7.3,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 8.0,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.05), dpi=300)

    # Panel A: In-distribution (a=0.20, N=1600) mean loss across rules
    labels_A = ["Ceil-only\n(cal.)", "Known $a$\n(cal.)", "Known $a$\n($\\delta{=}0.02$)",
                "Fitted $a$\n(cal.)", "Fitted $a$\n($\\delta{=}0.02$)", "Always\n$1/3$"]
    keys_A = ["ceiling_calibrated", "known_a_calibrated", "known_a_band002",
              "fitted_a_calibrated", "fitted_a_band002", "always_third"]
    vals_A = [summary["splits"]["in_dist_a02"]["rules"][k]["mean"] for k in keys_A]
    colors_A = ["#566573", "#1E8449", "#82E0AA", "#1F618D", "#85C1E9", "#BDC3C7"]
    xA = np.arange(len(labels_A))
    barsA = ax1.bar(xA, vals_A, color=colors_A, width=0.62, edgecolor="#2C3E50", linewidth=0.5)
    for b, v in zip(barsA, vals_A):
        ax1.text(b.get_x() + b.get_width()/2, v + 0.004, f"{v:.3f}", ha="center", va="bottom", fontsize=7.0)
    ax1.set_xticks(xA)
    ax1.set_xticklabels(labels_A, fontsize=7.0)
    ax1.set_ylim(0.30, 0.44)
    ax1.set_ylabel("Mean loss across ceilings (lower is better)")
    ax1.set_title(r"Panel A: In-distribution ($a=0.20$)", fontweight="bold", pad=6)
    ax1.grid(True, axis="y", alpha=0.25, ls=":")

    # Panel B: Regime shift (a=0.10, a=0.20, a=0.30) comparing Ceil-only (cal) vs Known-a (cal) vs Fitted-a (cal)
    regimes = ["shift_a01", "in_dist_a02", "shift_a03"]
    reg_labels = [r"$a=0.10$" + "\n(shifted)", r"$a=0.20$" + "\n(train)", r"$a=0.30$" + "\n(shifted)"]
    xB = np.arange(len(regimes))
    w = 0.27
    v_ceil = [summary["splits"][r]["rules"]["ceiling_calibrated"]["mean"] for r in regimes]
    v_known = [summary["splits"][r]["rules"]["known_a_calibrated"]["mean"] for r in regimes]
    v_fit = [summary["splits"][r]["rules"]["fitted_a_calibrated"]["mean"] for r in regimes]

    b1 = ax2.bar(xB - w, v_ceil, width=w, color="#C0392B", edgecolor="#2C3E50", lw=0.5, label="Ceiling-only (cal.)")
    b2 = ax2.bar(xB, v_known, width=w, color="#1E8449", edgecolor="#2C3E50", lw=0.5, label=r"Known $a$ (cal. $\hat\delta$)")
    b3 = ax2.bar(xB + w, v_fit, width=w, color="#1F618D", edgecolor="#2C3E50", lw=0.5, label=r"Fitted $a$ (cal. $\hat\delta$)")

    for bars in (b1, b2, b3):
        for b in bars:
            v = b.get_height()
            ax2.text(b.get_x() + b.get_width()/2, v + 0.006, f"{v:.3f}", ha="center", va="bottom", fontsize=6.2)

    ax2.set_xticks(xB)
    ax2.set_xticklabels(reg_labels)
    ax2.set_ylim(0.25, 0.66)
    ax2.set_ylabel("Mean loss across ceilings (lower is better)")
    ax2.set_title("Panel B: Out-of-sample persistence shift", fontweight="bold", pad=6)
    ax2.grid(True, axis="y", alpha=0.25, ls=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    fig.tight_layout(pad=1.1, w_pad=2.0)
    fig.savefig("fig_nonoracle_deferral.pdf", bbox_inches="tight")
    plt.close(fig)
    print("\nSaved results_nonoracle_deferral.json and fig_nonoracle_deferral.pdf")


if __name__ == "__main__":
    main()
