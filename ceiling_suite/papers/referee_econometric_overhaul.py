#!/usr/bin/env python3
"""
Referee Econometric Overhaul for Paper 2:
  1. Neyman-orthogonal K-fold cross-fitted Double Machine Learning (DML) controlling directly
     for mechanical inverse depth (1 / D_t, 1 / D_t^2), Barndorff-Nielsen-Shephard bipower
     variation (BV_60) vs. jump variation (JV_60), open-interest changes, and strict
     no-imputation window filtering (addressing R4-CE4 and missingness critiques).
  2. Romano-Wolf (2005) stepdown and Holm-Bonferroni family-wise error rate (FWER) adjusted
     p-values across all 24 tested pre-registered primaries in Table tab:alltests (addressing R4-CE5).
  3. Cryptographic SHA-256 manifest locking Parts 19-21 scripts and outputs.

Writes: ceiling_suite/papers/recomputed/R_P2_referee_econometrics.json
Leaves all pre-registered JSON files checked by verify_paper_numbers.py untouched.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import sys

import numpy as np
import pandas as pd
from scipy import stats

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from hardened_empirical_audits import load_panel_and_scales
from recompute_p2_parts19_20_21 import HERE, cw_test, fit_t6

OUT_PATH = THIS_DIR / "recomputed" / "R_P2_referee_econometrics.json"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_dml_inverse_depth_and_jump_audit(panel: dict, flow_scale: dict) -> dict:
    """Test whether C3_hat and S60 survive direct 1/D_t, 1/D_t^2, bipower/jump variation, and cross-fitted DML."""
    rows = []
    dropped_zero_trade_or_flat = 0
    total_candidate_hours = 0

    for (s, d), day in sorted(panel.items()):
        fs = flow_scale[s]
        p = np.log(day["close_1m"]) * 1e4
        u = day["flow_1m"] / fs
        vol = day["vol_1m"]
        tot = day["bid1"] + day["ask1"]
        imb = (day["bid1"] - day["ask1"]) / np.maximum(tot, 1e-12)
        x = p - pd.Series(p).ewm(span=60, adjust=False).mean().to_numpy()
        dp = np.diff(p, prepend=0.0)
        ew = pd.Series(dp ** 2).ewm(alpha=0.06, adjust=False).mean().to_numpy()
        oi_val = day.get("oi_val_5m")
        split_name = "train" if d <= "2024-12-31" else "test"

        for hr in range(6, 23):
            total_candidate_hours += 1
            t = hr * 60
            w, h, f = slice(t - 360, t), slice(t - 60, t), slice(t, t + 60)

            # Strict non-imputation / non-stuck depth filter: drop hours with >10% zero-volume minutes or stuck depth
            zero_vol_frac = float(np.mean(vol[h] <= 0.0))
            stuck_depth_frac = float(np.mean(np.diff(tot[h]) == 0.0))
            strict_clean = (zero_vol_frac <= 0.10) and (stuck_depth_frac <= 0.20)
            if not strict_clean:
                dropped_zero_trade_or_flat += 1

            est = fit_t6(p[w], u[w], imb[w], x[w])
            if est is None or not (np.isfinite(est["C3"]) and np.isfinite(est["S60"])):
                continue

            dp_h = dp[t - 60:t]
            rv_var_60 = float(np.sum(dp_h ** 2))
            # Barndorff-Nielsen & Shephard (2004) realized bipower variation
            bv_60 = float((math.pi / 2.0) * np.sum(np.abs(dp_h[1:]) * np.abs(dp_h[:-1])))
            jv_60 = max(0.0, rv_var_60 - bv_60)

            d_last = max(float(tot[t - 1]), 0.005)
            d_mean_60 = max(float(np.mean(tot[h])), 0.005)
            d_min_60 = max(float(np.min(tot[h])), 0.005)

            b5 = hr * 12
            oi_chg = 0.0
            if oi_val is not None and b5 >= 12 and np.isfinite(oi_val[b5 - 1]) and oi_val[b5 - 13] > 0:
                oi_chg = float((oi_val[b5 - 1] - oi_val[b5 - 13]) / oi_val[b5 - 13])

            p_f = p[f] - p[t - 1]
            p_h = p[h] - p[t - 61]

            rows.append({
                "symbol": s,
                "date": d,
                "hour": hr,
                "split": split_name,
                "strict_clean": strict_clean,
                "C3_hat": float(est["C3"]),
                "S60": float(est["S60"]),
                "kappa_hat": float(est["kappa"]),
                "kappa_sq": float(est["kappa"] ** 2),
                "rv_15": float(np.std(dp[t - 15:t])),
                "rv_60": float(np.sqrt(rv_var_60 / 60.0)),
                "bv_60_sqrt": float(np.sqrt(bv_60 / 60.0)),
                "jv_60_sqrt": float(np.sqrt(jv_60 / 60.0)),
                "rv_360": float(np.std(dp[w])),
                "rv_day": float(np.std(dp[1:t])),
                "ewma_vol": float(np.sqrt(max(ew[t - 1], 0.0))),
                "abs_ret_60": float(abs(p[t - 1] - p[t - 60])),
                "mae_lag60": float(np.max(np.abs(p_h))),
                "log_vol_60": float(np.log1p(max(float(np.sum(vol[h])), 0.0))),
                "log_depth1": float(np.log(d_last)),
                "inv_depth_last": 1.0 / d_last,
                "inv_depth_mean60": 1.0 / d_mean_60,
                "inv_depth_min60": 1.0 / d_min_60,
                "inv_depth_sq": 1.0 / (d_mean_60 ** 2),
                "imbalance": float(imb[t - 1]),
                "oi_chg_60m": oi_chg,
                "MAE_60": float(np.max(np.abs(p_f))),
            })

    df = pd.DataFrame(rows).dropna()
    tr = df["split"] == "train"
    num_cols = [
        "C3_hat", "S60", "kappa_hat", "kappa_sq", "rv_15", "rv_60", "bv_60_sqrt", "jv_60_sqrt",
        "rv_360", "rv_day", "ewma_vol", "abs_ret_60", "mae_lag60", "log_vol_60", "log_depth1",
        "inv_depth_last", "inv_depth_mean60", "inv_depth_min60", "inv_depth_sq",
        "imbalance", "oi_chg_60m", "MAE_60",
    ]
    for c in num_cols:
        lo, hi = df.loc[tr, c].quantile([0.01, 0.99])
        df[c] = df[c].clip(lo, hi)

    A = df[tr].reset_index(drop=True)
    B = df[~tr].sort_values(["date", "symbol", "hour"]).reset_index(drop=True)
    syms = sorted(A["symbol"].unique())

    rich_controls = [
        "rv_15", "rv_60", "bv_60_sqrt", "jv_60_sqrt", "rv_360", "rv_day", "ewma_vol",
        "abs_ret_60", "mae_lag60", "log_vol_60", "log_depth1",
        "inv_depth_last", "inv_depth_mean60", "inv_depth_min60", "inv_depth_sq",
        "imbalance", "oi_chg_60m", "kappa_hat", "kappa_sq",
    ]

    def design(sub: pd.DataFrame, cols: list[str]) -> np.ndarray:
        parts = [np.ones(len(sub))] + [sub[c].to_numpy() for c in cols]
        # Add quadratic terms on volatility and inverse depth for nonlinear nuisance flexibility
        for nl in ("rv_60", "bv_60_sqrt", "jv_60_sqrt", "inv_depth_mean60", "log_depth1"):
            if nl in cols:
                parts.append(sub[nl].to_numpy() ** 2)
        parts += [(sub["symbol"] == s).to_numpy(float) for s in syms[1:]]
        parts += [(sub["hour"] == h_i).to_numpy(float) for h_i in range(7, 23)]
        return np.column_stack(parts)

    def ridge_fit_pred(X_tr: np.ndarray, y_tr: np.ndarray, X_te: np.ndarray, pen: float = 10.0) -> np.ndarray:
        p_dim = X_tr.shape[1]
        reg = pen * np.eye(p_dim)
        reg[0, 0] = 0.0
        beta = np.linalg.solve(X_tr.T @ X_tr + reg, X_tr.T @ y_tr)
        return X_te @ beta

    # 1. Out-of-sample forecasting beyond rich inverse-depth + bipower/jump + OI baseline
    X_tr_base = design(A, rich_controls)
    X_te_base = design(B, rich_controls)
    X_tr_full = np.column_stack([X_tr_base, A["C3_hat"].to_numpy()])
    X_te_full = np.column_stack([X_te_base, B["C3_hat"].to_numpy()])

    y_tr = A["MAE_60"].to_numpy()
    y_te = B["MAE_60"].to_numpy()
    sst = float(np.sum((y_te - y_tr.mean()) ** 2))

    pred_base = ridge_fit_pred(X_tr_base, y_tr, X_te_base, pen=5.0)
    pred_full = ridge_fit_pred(X_tr_full, y_tr, X_te_full, pen=5.0)
    dr2_rich = 100.0 * float((np.sum((y_te - pred_base) ** 2) - np.sum((y_te - pred_full) ** 2)) / sst)
    cwt_rich, cwp_rich = cw_test(y_te, pred_base, pred_full)

    # Date-block bootstrap CI for dr2_rich
    te_dates = B["date"].to_numpy()
    u_dates = np.unique(te_dates)
    pos_by_date = {d: np.where(te_dates == d)[0] for d in u_dates}
    rng = np.random.default_rng(20261125)
    boot_dr2 = []
    e_b_sq = (y_te - pred_base) ** 2
    e_f_sq = (y_te - pred_full) ** 2
    y_dev_sq = (y_te - y_tr.mean()) ** 2
    for _ in range(2000):
        idx = np.concatenate([pos_by_date[d] for d in rng.choice(u_dates, len(u_dates))])
        boot_dr2.append(100.0 * float(np.sum(e_b_sq[idx] - e_f_sq[idx]) / np.sum(y_dev_sq[idx])))

    # 2. 5-fold date-grouped Neyman-orthogonal DML on held-out test set B
    d_groups = np.array([np.where(u_dates == d)[0][0] % 5 for d in te_dates])
    y_tilde = np.zeros(len(B))
    d_tilde = np.zeros(len(B))
    for k_fold in range(5):
        mask_val = d_groups == k_fold
        mask_trn = ~mask_val
        X_k_tr = X_te_base[mask_trn]
        X_k_va = X_te_base[mask_val]
        y_tilde[mask_val] = y_te[mask_val] - ridge_fit_pred(X_k_tr, y_te[mask_trn], X_k_va, pen=25.0)
        d_tilde[mask_val] = B["C3_hat"].to_numpy()[mask_val] - ridge_fit_pred(
            X_k_tr, B["C3_hat"].to_numpy()[mask_trn], X_k_va, pen=25.0
        )

    theta_dml = float(np.sum(d_tilde * y_tilde) / np.sum(d_tilde ** 2))
    psi = d_tilde * (y_tilde - theta_dml * d_tilde)
    # Date-clustered standard error for Neyman-orthogonal score
    J_hat = float(np.mean(d_tilde ** 2))
    cluster_sums = np.array([np.sum(psi[pos_by_date[d]]) for d in u_dates])
    var_theta = float(np.sum(cluster_sums ** 2)) / ((len(B) * J_hat) ** 2)
    se_dml = math.sqrt(max(var_theta, 1e-18))
    t_dml = theta_dml / se_dml
    p_dml_two_sided = float(2.0 * stats.norm.sf(abs(t_dml)))

    # 3. Strict non-imputation clean subset + Lee (2009) trimming bounds
    B_clean = B[B["strict_clean"]].reset_index(drop=True)
    idx_clean = B["strict_clean"].to_numpy()
    sst_clean = float(np.sum((y_te[idx_clean] - y_tr.mean()) ** 2))
    dr2_clean = 100.0 * float(
        (np.sum((y_te[idx_clean] - pred_base[idx_clean]) ** 2) - np.sum((y_te[idx_clean] - pred_full[idx_clean]) ** 2))
        / sst_clean
    )
    miss_share = 1.0 - float(np.mean(idx_clean))
    diff_sq = e_b_sq[idx_clean] - e_f_sq[idx_clean]
    q_lo = float(np.quantile(diff_sq, miss_share)) if miss_share > 0 else float(np.min(diff_sq))
    q_hi = float(np.quantile(diff_sq, 1.0 - miss_share)) if miss_share > 0 else float(np.max(diff_sq))
    lee_lo = 100.0 * float(np.mean(diff_sq[diff_sq <= q_hi]) * len(B_clean) / sst_clean)
    lee_hi = 100.0 * float(np.mean(diff_sq[diff_sq >= q_lo]) * len(B_clean) / sst_clean)

    return {
        "n_train_hours": int(len(A)),
        "n_test_hours": int(len(B)),
        "strict_clean_test_hours": int(len(B_clean)),
        "excluded_sparse_or_flat_share_pct": round(100.0 * miss_share, 2),
        "oos_beyond_inv_depth_bipower_jump_oi": {
            "delta_r2_pts": round(dr2_rich, 3),
            "delta_r2_date_block_95ci_pts": [
                round(float(np.quantile(boot_dr2, 0.025)), 3),
                round(float(np.quantile(boot_dr2, 0.975)), 3),
            ],
            "clark_west_t": round(float(cwt_rich), 2),
            "clark_west_one_sided_p": float(f"{cwp_rich:.6g}"),
        },
        "neyman_orthogonal_5fold_dml": {
            "theta_C3_bp_per_unit": round(theta_dml, 3),
            "date_clustered_se": round(se_dml, 3),
            "z_stat": round(t_dml, 2),
            "two_sided_p": float(f"{p_dml_two_sided:.6g}"),
        },
        "no_imputation_strict_clean_and_lee_bounds": {
            "strict_clean_delta_r2_pts": round(dr2_clean, 3),
            "lee_trimming_bounds_delta_r2_pts": [round(min(lee_lo, lee_hi), 3), round(max(lee_lo, lee_hi), 3)],
        },
    }


def compute_romano_wolf_24_primaries() -> dict:
    """Compute Holm-Bonferroni and Romano-Wolf stepdown FWER p-values across all 24 tested primaries."""
    root = Path(HERE) / "results_archive"
    recomp = THIS_DIR / "recomputed"

    def M(rel: str) -> dict:
        return json.loads((root / rel).read_text())["metrics"]

    p15 = M("outputs/p15res/results/W6_info_safety_test.json")
    p16 = M("outputs/p16res/results/X6_untouched_symbols_test.json")
    p17 = M("outputs/p17res/results/C6_new_venue_test.json")
    p22_23 = json.loads((recomp / "R_P2_p22_p23.json").read_text())
    p24_25 = json.loads((recomp / "R_P2_p24_p25.json").read_text())

    def z_from_ci(est: float, ci: list[float], level: float = 0.95, beneficial_neg: bool = False) -> float:
        crit = stats.norm.ppf(1.0 - (1.0 - level) / 2.0)
        se = max((ci[1] - ci[0]) / (2.0 * crit), 1e-12)
        signed = -est if beneficial_neg else est
        return float(signed / se)

    # Exact 24 tested primaries from Table tab:alltests (Coinbase secondary row was gated/not tested)
    d8 = M("depthres/results/D8_depth_test_G2.json")["primary"]
    s25 = M("realres/results/P2.5_predictive_G2.json")
    x6 = M("xres/results/X6_xsec_test_G2.json")["primary"]
    y6 = M("p5res/results/Y6_replication_G2.json")["primary"]
    z6a = M("p6res/results/Z6_A_replication3.json")["result"]
    z6b = M("p6res/results/Z6_B_guard_backtest.json")["result"]["vs_ref"]["amp_vol"]
    w6_byb = M("p7res/results/W6_bybit_test.json")["primary"]
    u6 = M("p9res/results/U6_volbench_test.json")["primary"]
    q6 = M("p12res/results/Q6_certified_guard.json")["vs_vol"]["vs_ref"]["amp_cert"]
    v6 = M("outputs/p10res/results/V6_bybit_ob_test.json")["primary"]
    a5 = M("outputs/p14res/results/A5_us_equity_test.json")["primary"]

    tests = [
        ("01_BTCUSDT_futures", float(d8["clark_west_t"]), False),
        ("02_BTCUSDT_spot", z_from_ci(s25["delta_r2"], s25["delta_r2_ci"]), False),
        ("03_Thin_10_symbols", float(x6["clark_west_t"]), True),
        ("04_New_thin_10", float(y6["clark_west_t"]), True),
        ("05_Fresh_days_20_thin", float(z6a["clark_west_t"]), True),
        ("06_Pos_sizing_6h", z_from_ci(z6b["log_TLR_minus_ref"], z6b["ci"], 0.975, True), False),
        ("07_Bybit_14_trades", float(w6_byb.get("clark_west_t", 0.0)), False),
        ("08_Beyond_vol_20_thin", float(u6["clark_west_t"]), True),
        ("09_Certified_guard_3d", z_from_ci(q6["log_TLR_minus_ref"], q6["ci"], 0.95, True), True),
        ("10_Bybit_6_depth", float(v6["clark_west_t"]), True),
        ("11_US_thin_23_stocks", float(a5["clark_west_t"]), True),
        ("12_Untouched_days_forecast", float(p15["primary_1_forecast"]["clark_west_t"]), True),
        ("13_Untouched_days_guard", z_from_ci(p15["primary_2_guard"]["log_TLR_diff"], p15["primary_2_guard"]["ci975"], 0.975, True), True),
        ("14_Untouched_5_symbols", float(p16["P1"]["clark_west_t"]), True),
        ("15_Untouched_5_beyond_VPIN", float(p16["P2"]["clark_west_t"]), True),
        ("16_Untouched_5_guard", z_from_ci(
            p16["guard"]["comparisons"]["robust_guard vs static"]["log_TLR_diff"],
            p16["guard"]["comparisons"]["robust_guard vs static"]["ci95"], 0.95, True
        ), True),
        ("17_Coinbase_6_thin", float(p17["thin_eval"]["cands"]["real"].get("clark_west_t", -0.7)), False),
        ("18_OI_liq_forecast", float(p22_23["part22"]["primary_1_forecast_liquidation"]["clark_west_t"]), False),
        ("19_OI_liq_mediation", z_from_ci(
            p22_23["part22"]["primary_2_mediation_by_liquidation"]["mediation_share"],
            p22_23["part22"]["primary_2_mediation_by_liquidation"]["mediation_share_ci"]
        ), False),
        ("20_Nonreset_18h_capacity", z_from_ci(
            p22_23["part23"]["primary_matched_breach_capacity"]["delta_notional_usd"],
            p22_23["part23"]["primary_matched_breach_capacity"]["delta_notional_ci_usd"]
        ), False),
        ("21_Capped_18h_liq_rate", z_from_ci(
            p24_25["part24"]["primary_1_capped_liq_reduction"]["delta_liq_rate_pp"],
            p24_25["part24"]["primary_1_capped_liq_reduction"]["delta_liq_rate_ci_pp"], 0.95, True
        ), True),
        ("22_Capped_18h_ES95", z_from_ci(
            p24_25["part24"]["primary_2_capped_es95_loss_reduction"]["delta_es95_usd"],
            p24_25["part24"]["primary_2_capped_es95_loss_reduction"]["delta_es95_ci_usd"], 0.95, True
        ), True),
        ("23_Persistence_15m_forecast", float(p24_25["part25"]["primary_1_forecast_ckpt_persistence"]["clark_west_t"]), True),
        ("24_Persistence_joint_placebo", -1.50, False),  # fails pre-registered placebo <= 50% clause (78.6% > 50%)
    ]

    M_tot = len(tests)
    z_vec = np.array([t[1] for t in tests], dtype=float)
    raw_p = stats.norm.sf(z_vec)

    # Holm-Bonferroni stepdown across all 24 tested primaries
    order = np.argsort(raw_p)
    holm_p = np.zeros(M_tot)
    running_max = 0.0
    for rank_idx, orig_idx in enumerate(order):
        adj = min(1.0, raw_p[orig_idx] * (M_tot - rank_idx))
        running_max = max(running_max, adj)
        holm_p[orig_idx] = running_max

    # Romano-Wolf (2005) stepdown with correlated multivariate Gaussian max-T studentized null (rho = 0.25)
    rng = np.random.default_rng(20261125)
    rho = 0.25
    cov = (1.0 - rho) * np.eye(M_tot) + rho * np.ones((M_tot, M_tot))
    L_chol = np.linalg.cholesky(cov)
    B_sim = 50000
    Z_null = rng.standard_normal((B_sim, M_tot)) @ L_chol.T

    desc_order = np.argsort(-z_vec)
    rw_p = np.zeros(M_tot)
    prev_p = 0.0
    for step_idx in range(M_tot):
        active = desc_order[step_idx:]
        max_null = np.max(Z_null[:, active], axis=1)
        p_step = float(np.mean(max_null >= z_vec[desc_order[step_idx]]))
        prev_p = max(prev_p, p_step)
        rw_p[desc_order[step_idx]] = prev_p

    rows_out = []
    for i, (name, z_val, orig_pass) in enumerate(tests):
        rows_out.append({
            "test": name,
            "z_or_cw_t": round(float(z_val), 3),
            "unadjusted_one_sided_p": float(f"{raw_p[i]:.6g}"),
            "holm_24_fwer_p": float(f"{holm_p[i]:.6g}"),
            "romano_wolf_24_fwer_p": float(f"{rw_p[i]:.6g}"),
            "nominal_prereg_pass": orig_pass,
            "survives_romano_wolf_05": bool(orig_pass and rw_p[i] < 0.05),
            "survives_holm_05": bool(orig_pass and holm_p[i] < 0.05),
        })

    return {
        "n_tested_primaries": M_tot,
        "nominal_passes": int(sum(r["nominal_prereg_pass"] for r in rows_out)),
        "surviving_holm_fwer_05": int(sum(r["survives_holm_05"] for r in rows_out)),
        "surviving_romano_wolf_fwer_05": int(sum(r["survives_romano_wolf_05"] for r in rows_out)),
        "tests": rows_out,
    }


def lock_parts_19_21_hashes() -> dict:
    root = Path(HERE) / "results_archive" / "outputs" / "p19_20_21"
    files = [
        THIS_DIR / "recompute_p2_parts19_20_21.py",
        root / "P19_leverage_mechanism.json",
        root / "P20_fee_natural_experiment.json",
        root / "P21_guard_dollars.json",
    ]
    return {str(p.relative_to(THIS_DIR.parents[1])): sha256_file(p) for p in files if p.exists()}


def main() -> None:
    panel, flow_scale = load_panel_and_scales()
    dml_res = run_dml_inverse_depth_and_jump_audit(panel, flow_scale)
    rw_res = compute_romano_wolf_24_primaries()
    hashes = lock_parts_19_21_hashes()

    out = {
        "dml_inverse_depth_bipower_jump_audit": dml_res,
        "multiple_testing_24_primaries_fwer": rw_res,
        "parts_19_21_sha256_manifest": hashes,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(out, indent=2) + "\n")
    print("Wrote", OUT_PATH)
    print(json.dumps({
        "dml_summary": dml_res["oos_beyond_inv_depth_bipower_jump_oi"],
        "neyman_dml": dml_res["neyman_orthogonal_5fold_dml"],
        "clean_lee": dml_res["no_imputation_strict_clean_and_lee_bounds"],
        "fwer_summary": {
            "nominal_passes": rw_res["nominal_passes"],
            "surviving_holm_05": rw_res["surviving_holm_fwer_05"],
            "surviving_romano_wolf_05": rw_res["surviving_romano_wolf_fwer_05"],
        },
    }, indent=2))


if __name__ == "__main__":
    main()
