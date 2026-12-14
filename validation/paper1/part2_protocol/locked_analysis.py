"""Workstream E8: Pre-Committed Locked-Analysis Econometric Engine.

Governance invariants:
  - Hard-refuses to execute on real data unless lock_status == "UNLOCKED_BY_CUSTODIAN"
    with a complete custodian unlock receipt.
  - Supports `--synthetic-dry-run` ONLY on datasets explicitly declaring
    `is_synthetic_fixture == True`, watermarking every output artifact as
    `SYNTHETIC_DRY_RUN_NOT_EMPIRICAL_EVIDENCE`.
  - Implements the complete pre-committed E4/E8 analysis battery:
      1. Single primary regulatory-loss outcome (prudential breach penalty + lambda * cost)
      2. Exact within-stratum Randomization Inference (RI) for the 3 primary contrasts
      3. Cluster-robust CR2 (Bell-McCaffrey) & CR1 (Liang-Zeger) OLS with stratification FEs
         and Lin (2013) covariate adjustment
      4. Treatment-on-the-Treated (ToT / LATE) via 2SLS IV with first-stage F-statistics
      5. Direct + Spillover exposure regression separating direct, spillover, and total effects
      6. Heavy-tail robust inference battery (Winsorized, Huber M-estimator, stratified
         van Elteren rank RI + Hodges-Lehmann shift)
      7. Holm-Bonferroni & Romano-Wolf stepdown multiplicity control
      8. Lee (2009) attrition trimming bounds & Placebo / Negative-control checks
      9. Pre-specified heterogeneity analysis & Secondary Mechanism / Participant families
         (subject to E2 Data-Access Gate claim stripping)
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import pandas as pd
from scipy import stats

from . import ARMS, LIVE_EXECUTION_STATUS, PRIMARY_CONTRASTS, PROTOCOL_ID
from .monitoring_gate import LOCK_UNLOCKED_TOKEN
from .randomization import (
    DEFAULT_STRAT_COVARIATES,
    compute_exposure_matrix,
    derive_deterministic_seed,
    generate_stratified_permutations,
    stratified_cluster_randomize,
)
from .schema import (
    CLAIM_TIER_MECHANISM_DECOMPOSITION,
    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
    CLAIM_TIER_PARTICIPANT_WELFARE,
    CLAIM_TIER_PRUDENTIAL_MARKET,
)

DRY_RUN_WATERMARK = "SYNTHETIC_DRY_RUN_NOT_EMPIRICAL_EVIDENCE"

# Pre-locked primary regulatory-loss constants (E4 / E6)
DEFAULT_PRUDENTIAL_CEILING_BPS = 30.0
DEFAULT_BREACH_PENALTY_WEIGHT_PSI = 0.05
DEFAULT_INTERVENTION_COST_WEIGHT_LAMBDA = 1.0
DEFAULT_EVALUATION_HORIZON_DAYS = 30

CONTRAST_DEFINITIONS: tuple[tuple[str, str, str], ...] = PRIMARY_CONTRASTS

MECHANISM_OUTCOMES: tuple[str, ...] = (
    "realized_feedback_budget",
    "pricing_error_var",
    "stability_margin",
    "fast_class_flow_response",
    "dealer_adverse_selection_bps",
)

PARTICIPANT_OUTCOMES: tuple[tuple[str, str, bool], ...] = (
    # (column_name, required_claim_tier, run_heavy_tail_battery)
    ("liquidation_incidence", CLAIM_TIER_PARTICIPANT_LIQUIDATION, False),
    ("liquidation_loss_usd", CLAIM_TIER_PARTICIPANT_LIQUIDATION, True),
    ("max_drawdown", CLAIM_TIER_PARTICIPANT_WELFARE, True),
    ("realized_leverage", CLAIM_TIER_PARTICIPANT_WELFARE, False),
    ("margin_utilization", CLAIM_TIER_PARTICIPANT_WELFARE, False),
    ("turnover", CLAIM_TIER_PARTICIPANT_WELFARE, False),
    ("execution_slippage_bps", CLAIM_TIER_PARTICIPANT_WELFARE, False),
    ("net_pnl_after_fees_usd", CLAIM_TIER_PARTICIPANT_WELFARE, True),
)


class LockedProtocolViolationError(RuntimeError):
    """Raised when E8 analysis is invoked without valid custodian unlock or proper dry-run flag."""


def verify_custodian_unlock(
    lock_state: Mapping[str, Any],
    dataset_metadata: Mapping[str, Any],
    synthetic_dry_run: bool = False,
) -> dict[str, Any]:
    """Enforce E6/E8 custodian unlock gate before any outcome computation."""
    if synthetic_dry_run:
        if dataset_metadata.get("is_synthetic_fixture") is not True:
            raise LockedProtocolViolationError(
                "E8 SAFETY VIOLATION: --synthetic-dry-run may ONLY execute on datasets with "
                "dataset_metadata['is_synthetic_fixture'] == True. Refusing to bypass lock on non-synthetic data."
            )
        return {
            "execution_mode": DRY_RUN_WATERMARK,
            "empirical_evidence_claim": False,
            "live_partner_data_status": LIVE_EXECUTION_STATUS,
            "custodian_unlock_verified": False,
            "note": "Executed strictly on synthetic software verification fixture; NOT empirical evidence.",
        }

    if str(lock_state.get("lock_status")) != LOCK_UNLOCKED_TOKEN:
        raise LockedProtocolViolationError(
            f"E8 LOCK VIOLATION: lock_status='{lock_state.get('lock_status')}' "
            f"(required: '{LOCK_UNLOCKED_TOKEN}'). Real outcome analysis is hard-blocked "
            "until independent custodian unlock."
        )

    receipt = lock_state.get("custodian_unlock_receipt")
    if not isinstance(receipt, Mapping):
        raise LockedProtocolViolationError(
            "E8 LOCK VIOLATION: Missing custodian_unlock_receipt in lock manifest."
        )
    required_receipt_fields = (
        "custodian_id",
        "unlock_timestamp_utc",
        "dataset_sha256",
        "code_hashes_verified",
    )
    missing = [f for f in required_receipt_fields if not receipt.get(f)]
    if missing or receipt.get("code_hashes_verified") is not True:
        raise LockedProtocolViolationError(
            f"E8 LOCK VIOLATION: Incomplete or unverified custodian_unlock_receipt (missing/invalid: {missing})."
        )

    return {
        "execution_mode": "CUSTODIAN_UNLOCKED_PROSPECTIVE_EXECUTION",
        "empirical_evidence_claim": True,
        "live_partner_data_status": "UNLOCKED_BY_CUSTODIAN",
        "custodian_unlock_verified": True,
        "custodian_id": str(receipt["custodian_id"]),
        "unlock_timestamp_utc": str(receipt["unlock_timestamp_utc"]),
    }


def compute_primary_regulatory_loss(
    prudential_metric: np.ndarray | pd.Series,
    intervention_cost: np.ndarray | pd.Series,
    prudential_ceiling: float = DEFAULT_PRUDENTIAL_CEILING_BPS,
    breach_penalty_weight: float = DEFAULT_BREACH_PENALTY_WEIGHT_PSI,
    cost_weight_lambda: float = DEFAULT_INTERVENTION_COST_WEIGHT_LAMBDA,
) -> tuple[np.ndarray, np.ndarray]:
    """Compute pre-specified single primary outcome:
        regulatory_loss = psi * max(0, M_hat - M_bar)^2 + lambda * intervention_cost.
    """
    m_arr = np.asarray(prudential_metric, dtype=float)
    c_arr = np.asarray(intervention_cost, dtype=float)
    breach = np.maximum(0.0, m_arr - float(prudential_ceiling))
    breach_penalty = float(breach_penalty_weight) * (breach**2)
    reg_loss = breach_penalty + float(cost_weight_lambda) * c_arr
    return reg_loss, breach_penalty


def _sym_inv_sqrt(mat: np.ndarray, floor: float = 1e-6) -> np.ndarray:
    """Symmetric inverse square root (I - H_gg)^(-1/2) via eigendecomposition."""
    vals, vecs = np.linalg.eigh(mat)
    vals_clipped = np.maximum(vals, floor)
    inv_sqrt = 1.0 / np.sqrt(vals_clipped)
    return (vecs * inv_sqrt[None, :]) @ vecs.T


def fit_ols_cluster_robust(
    y: np.ndarray,
    X: np.ndarray,
    cluster_ids: Sequence[Any],
) -> dict[str, Any]:
    """Fit OLS with exact CR2 (Bell-McCaffrey) and CR1 (Liang-Zeger) cluster-robust covariance."""
    y_arr = np.asarray(y, dtype=float)
    X_arr = np.asarray(X, dtype=float)
    N, p = X_arr.shape

    beta, *_ = np.linalg.lstsq(X_arr, y_arr, rcond=None)
    resid = y_arr - X_arr @ beta

    XtX_inv = np.linalg.pinv(X_arr.T @ X_arr)
    clusters = np.asarray(cluster_ids)
    unique_c = np.unique(clusters)
    G = len(unique_c)

    meat_cr1 = np.zeros((p, p), dtype=float)
    meat_cr2 = np.zeros((p, p), dtype=float)

    for c_id in unique_c:
        idx = np.flatnonzero(clusters == c_id)
        Xg = X_arr[idx]
        eg = resid[idx]
        # CR1 score
        sg1 = Xg.T @ eg
        meat_cr1 += np.outer(sg1, sg1)
        # CR2 score: A_g = (I - H_gg)^(-1/2)
        Hgg = Xg @ XtX_inv @ Xg.T
        I_minus_H = np.eye(len(idx)) - Hgg
        Ag = _sym_inv_sqrt(I_minus_H)
        eg_cr2 = Ag @ eg
        sg2 = Xg.T @ eg_cr2
        meat_cr2 += np.outer(sg2, sg2)

    cr1_scale = (G / max(G - 1, 1)) * ((N - 1) / max(N - p, 1))
    V_cr1 = cr1_scale * (XtX_inv @ meat_cr1 @ XtX_inv)
    V_cr2 = XtX_inv @ meat_cr2 @ XtX_inv

    df_resid = max(G - p, 2)
    return {
        "beta": beta,
        "resid": resid,
        "V_cr1": V_cr1,
        "V_cr2": V_cr2,
        "se_cr1": np.sqrt(np.maximum(np.diag(V_cr1), 1e-18)),
        "se_cr2": np.sqrt(np.maximum(np.diag(V_cr2), 1e-18)),
        "n_obs": N,
        "n_params": p,
        "n_clusters": G,
        "df_cluster": df_resid,
    }


def _build_lin_design_matrix(
    df: pd.DataFrame,
    covariates: Sequence[str],
    include_lin_interactions: bool = True,
) -> tuple[np.ndarray, list[str], dict[str, int]]:
    """Construct design matrix with intercept, arm dummies (C baseline), stratum FEs,
    centered covariates, and optional Lin (2013) treatment x centered-covariate interactions.
    """
    G = len(df)
    cols: list[np.ndarray] = [np.ones(G)]
    names: list[str] = ["intercept"]

    # Arm indicators (C is omitted reference)
    arm_col_idx: dict[str, int] = {}
    arm_indicators: dict[str, np.ndarray] = {}
    for arm in ARMS[1:]:
        ind = (df["arm"].to_numpy() == arm).astype(float)
        arm_col_idx[arm] = len(cols)
        arm_indicators[arm] = ind
        cols.append(ind)
        names.append(f"arm_{arm}")

    # Stratum FEs (first stratum omitted)
    strata = df["stratum_id"].to_numpy()
    unique_strata = sorted(np.unique(strata))
    for s in unique_strata[1:]:
        cols.append((strata == s).astype(float))
        names.append(f"stratum_{s}")

    # Centered pre-treatment covariates
    present_covs = [c for c in covariates if c in df.columns]
    centered_covs: dict[str, np.ndarray] = {}
    for c in present_covs:
        vals = df[c].astype(float).to_numpy()
        vals_c = vals - np.mean(vals)
        sd = float(np.std(vals_c))
        if sd > 1e-12:
            centered_covs[c] = vals_c / sd
            cols.append(centered_covs[c])
            names.append(f"cov_{c}")

    # Lin (2013) interactions (automatically bounded so G - p >= 12)
    if include_lin_interactions and centered_covs:
        max_lin_covs = 4 if G >= 80 else (2 if G >= 48 else 0)
        lin_covs = list(centered_covs.keys())[:max_lin_covs]
        for arm in ARMS[1:]:
            for c in lin_covs:
                if len(cols) + 1 <= G - 10:
                    cols.append(arm_indicators[arm] * centered_covs[c])
                    names.append(f"lin_{arm}_x_{c}")

    return np.column_stack(cols), names, arm_col_idx


def _contrast_vector(
    n_params: int,
    arm_col_idx: Mapping[str, int],
    arm1: str,
    arm2: str,
) -> np.ndarray:
    """Return parameter contrast vector c such that c'beta = mu(arm1) - mu(arm2)."""
    c = np.zeros(n_params, dtype=float)
    if arm1 != "C":
        c[arm_col_idx[arm1]] += 1.0
    if arm2 != "C":
        c[arm_col_idx[arm2]] -= 1.0
    return c


def holm_adjust(pvals: Sequence[float]) -> list[float]:
    """Holm-Bonferroni stepdown FWER adjustment."""
    p = np.asarray(pvals, dtype=float)
    H = len(p)
    order = np.argsort(p)
    adj_sorted = np.empty(H, dtype=float)
    running_max = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, float(p[idx]) * (H - rank))
        running_max = max(running_max, val)
        adj_sorted[rank] = running_max
    adj = np.empty(H, dtype=float)
    adj[order] = adj_sorted
    return [round(float(x), 6) for x in adj]


def randomization_inference_three_contrasts(
    y: np.ndarray,
    strata: np.ndarray,
    arms: np.ndarray,
    covariate_residualized: bool = False,
    X_cov: np.ndarray | None = None,
    n_perm: int = 1999,
    seed: int = 20261230,
) -> dict[str, Any]:
    """Exact within-stratum studentized Randomization Inference + Romano-Wolf & Holm FWER.

    Returns raw RI p-values, Holm p-values, Romano-Wolf stepdown p-values, and
    permutation-based studentized 95% confidence intervals for the 3 primary contrasts.
    """
    y_work = np.asarray(y, dtype=float).copy()
    G = len(y_work)

    # Optional pre-treatment covariate residualization (invariant under sharp null)
    if covariate_residualized and X_cov is not None and X_cov.shape[1] > 0:
        X_aug = np.column_stack([np.ones(G), X_cov])
        b_cov, *_ = np.linalg.lstsq(X_aug, y_work, rcond=None)
        y_work = y_work - X_aug @ b_cov

    # Subtract stratum means (strictly invariant to within-stratum permutation)
    for s in np.unique(strata):
        idx = np.flatnonzero(strata == s)
        y_work[idx] -= np.mean(y_work[idx])

    arm_to_idx = {a: i for i, a in enumerate(ARMS)}
    obs_idx = np.array([arm_to_idx[a] for a in arms], dtype=np.int8)

    perms = generate_stratified_permutations(strata, arms, n_perm=n_perm, seed=seed)
    all_assign = np.vstack([obs_idx[None, :], perms])  # (1 + B, G)
    M_arms = [(all_assign.T == a_idx).astype(float) for a_idx in range(len(ARMS))]

    means = []
    vars_ = []
    cnts = []
    for a_idx in range(len(ARMS)):
        Ma = M_arms[a_idx]  # (G, 1 + B)
        cnt = np.maximum(Ma.sum(axis=0), 1.0)
        s1 = y_work @ Ma
        s2 = (y_work**2) @ Ma
        mu = s1 / cnt
        var = np.maximum((s2 - cnt * (mu**2)) / np.maximum(cnt - 1.0, 1.0), 1e-12)
        means.append(mu)
        vars_.append(var)
        cnts.append(cnt)

    contrast_pairs = [(arm_to_idx[a1], arm_to_idx[a2], label) for a1, a2, label in CONTRAST_DEFINITIONS]
    H = len(contrast_pairs)
    T_all = np.empty((H, 1 + n_perm), dtype=float)
    diff_obs = np.empty(H, dtype=float)
    se_obs = np.empty(H, dtype=float)

    for h, (i1, i2, _) in enumerate(contrast_pairs):
        diff = means[i1] - means[i2]
        se = np.sqrt(vars_[i1] / cnts[i1] + vars_[i2] / cnts[i2])
        T_all[h] = diff / np.maximum(se, 1e-12)
        diff_obs[h] = float(diff[0])
        se_obs[h] = float(se[0])

    abs_obs = np.abs(T_all[:, 0])
    abs_perm = np.abs(T_all[:, 1:])

    raw_p = [
        float((1.0 + np.sum(abs_perm[h] >= abs_obs[h] - 1e-12)) / (1.0 + n_perm))
        for h in range(H)
    ]
    holm_p = holm_adjust(raw_p)

    # Romano-Wolf stepdown across H = 3 contrasts
    order = np.argsort(-abs_obs)
    rw_sorted = np.empty(H, dtype=float)
    for k in range(H):
        rem_idx = order[k:]
        rem_max = np.max(abs_perm[rem_idx], axis=0)
        p_k = float((1.0 + np.sum(rem_max >= abs_obs[order[k]] - 1e-12)) / (1.0 + n_perm))
        rw_sorted[k] = p_k if k == 0 else max(rw_sorted[k - 1], p_k)
    rw_p = np.empty(H, dtype=float)
    rw_p[order] = rw_sorted

    # Permutation-calibrated studentized 95% CI
    ri_results: dict[str, dict[str, Any]] = {}
    for h, (a1, a2, label) in enumerate(CONTRAST_DEFINITIONS):
        q95 = float(np.quantile(abs_perm[h], 0.95))
        ri_results[label] = {
            "contrast": f"{a1} vs {a2}",
            "ri_diff_estimate": round(float(diff_obs[h]), 5),
            "ri_studentized_t": round(float(T_all[h, 0]), 4),
            "ri_se": round(float(se_obs[h]), 5),
            "ri_ci95_low": round(float(diff_obs[h] - q95 * se_obs[h]), 5),
            "ri_ci95_high": round(float(diff_obs[h] + q95 * se_obs[h]), 5),
            "ri_pvalue_raw": round(raw_p[h], 6),
            "ri_pvalue_holm": holm_p[h],
            "ri_pvalue_romano_wolf": round(float(rw_p[h]), 6),
        }

    return {
        "n_perm": n_perm,
        "contrasts": ri_results,
    }


def fit_tot_2sls_cluster_robust(
    df: pd.DataFrame,
    outcome_col: str,
    compliance_col: str = "realized_compliance",
    covariates: Sequence[str] = DEFAULT_STRAT_COVARIATES,
) -> dict[str, Any]:
    """Estimate Treatment-on-the-Treated (ToT / LATE) via 2SLS using randomized arm assignment as IV."""
    y = df[outcome_col].astype(float).to_numpy()
    comp = df[compliance_col].astype(float).to_numpy()
    arms = df["arm"].to_numpy()
    strata = df["stratum_id"].to_numpy()
    clusters = df["cluster_id"].to_numpy()
    G = len(df)

    # Exogenous controls W: intercept + stratum FEs + centered baseline covariates
    w_cols = [np.ones(G)]
    for s in sorted(np.unique(strata))[1:]:
        w_cols.append((strata == s).astype(float))
    for c in covariates:
        if c in df.columns:
            v = df[c].astype(float).to_numpy()
            v = v - np.mean(v)
            sd = float(np.std(v))
            if sd > 1e-12:
                w_cols.append(v / sd)
    W = np.column_stack(w_cols)

    # Instruments Z (3 randomized active arm dummies) & Endogenous D (3 realized compliance intensities)
    Z = np.column_stack([(arms == a).astype(float) for a in ARMS[1:]])
    D = np.column_stack([comp * (arms == a).astype(float) for a in ARMS[1:]])

    # Stage 1: D_hat = P_[Z,W] D and partial first-stage F-statistics
    ZW = np.column_stack([Z, W])
    B_fs, *_ = np.linalg.lstsq(ZW, D, rcond=None)
    D_hat = ZW @ B_fs

    first_stage_f: dict[str, float] = {}
    arm_compliance_means: dict[str, float] = {}
    for j, arm in enumerate(ARMS[1:]):
        arm_mask = arms == arm
        arm_compliance_means[arm] = round(float(np.mean(comp[arm_mask])), 4) if np.any(arm_mask) else 0.0
        # Partial F of Z on D_j controlling for W
        b_r, *_ = np.linalg.lstsq(W, D[:, j], rcond=None)
        rss_r = float(np.sum((D[:, j] - W @ b_r) ** 2))
        rss_u = float(np.sum((D[:, j] - D_hat[:, j]) ** 2))
        df1 = Z.shape[1]
        df2 = max(G - ZW.shape[1], 1)
        f_stat = ((rss_r - rss_u) / df1) / max(rss_u / df2, 1e-12)
        first_stage_f[arm] = round(float(f_stat), 2)

    # Stage 2: OLS of y on [D_hat, W], with structural residuals u = y - [D, W] beta_2sls
    X_hat = np.column_stack([D_hat, W])
    X_actual = np.column_stack([D, W])
    beta_2sls, *_ = np.linalg.lstsq(X_hat, y, rcond=None)
    u_struct = y - X_actual @ beta_2sls

    # Cluster-robust sandwich covariance for 2SLS
    XhXh_inv = np.linalg.pinv(X_hat.T @ X_hat)
    p = X_hat.shape[1]
    meat = np.zeros((p, p), dtype=float)
    unique_c = np.unique(clusters)
    n_c = len(unique_c)
    for cid in unique_c:
        idx = np.flatnonzero(clusters == cid)
        xg = X_hat[idx]
        ug = u_struct[idx]
        sg = xg.T @ ug
        meat += np.outer(sg, sg)
    scale = (n_c / max(n_c - 1, 1)) * ((G - 1) / max(G - p, 1))
    V_2sls = scale * (XhXh_inv @ meat @ XhXh_inv)

    arm_idx = {arm: j for j, arm in enumerate(ARMS[1:])}
    df_t = max(n_c - p, 2)
    t_crit = float(stats.t.ppf(0.975, df=df_t))

    contrasts_out: dict[str, dict[str, Any]] = {}
    for a1, a2, label in CONTRAST_DEFINITIONS:
        c_vec = _contrast_vector(p, arm_idx, a1, a2)
        est = float(c_vec @ beta_2sls)
        se = float(math.sqrt(max(float(c_vec @ V_2sls @ c_vec), 1e-18)))
        t_val = est / se
        pval = float(2.0 * stats.t.sf(abs(t_val), df=df_t))
        contrasts_out[label] = {
            "contrast": f"{a1} vs {a2}",
            "tot_2sls_estimate": round(est, 5),
            "se_cluster": round(se, 5),
            "ci95_low": round(est - t_crit * se, 5),
            "ci95_high": round(est + t_crit * se, 5),
            "t_stat": round(t_val, 4),
            "pvalue": round(pval, 6),
        }

    return {
        "mean_compliance_by_arm": arm_compliance_means,
        "first_stage_partial_f": first_stage_f,
        "min_first_stage_f": round(min(first_stage_f.values()), 2),
        "weak_instrument_warning": bool(min(first_stage_f.values()) < 10.0),
        "contrasts": contrasts_out,
    }


def fit_spillover_exposure_model(
    df: pd.DataFrame,
    outcome_col: str,
    linkage_weights: np.ndarray,
    covariates: Sequence[str] = DEFAULT_STRAT_COVARIATES,
) -> dict[str, Any]:
    """Estimate Direct + Spillover exposure model using cross-cluster economic linkage matrix W."""
    exp_df, diag = compute_exposure_matrix(df, linkage_weights)
    y = df[outcome_col].astype(float).to_numpy()
    G = len(df)

    # Design: intercept + 3 active arms + exposure_any_treated + stratum FEs + centered covariates
    X_base, names_base, arm_idx = _build_lin_design_matrix(
        df, covariates=covariates, include_lin_interactions=False
    )
    e_treated = exp_df["exposure_any_treated"].to_numpy()
    X_full = np.column_stack([X_base, e_treated])
    exp_col = X_base.shape[1]

    fit = fit_ols_cluster_robust(y, X_full, df["cluster_id"].to_numpy())
    beta = fit["beta"]
    V_cr2 = fit["V_cr2"]
    df_t = fit["df_cluster"]
    t_crit = float(stats.t.ppf(0.975, df=df_t))

    spill_est = float(beta[exp_col])
    spill_se = float(math.sqrt(max(float(V_cr2[exp_col, exp_col]), 1e-18)))
    spill_p = float(2.0 * stats.t.sf(abs(spill_est / spill_se), df=df_t))

    direct_contrasts: dict[str, dict[str, Any]] = {}
    for a1, a2, label in CONTRAST_DEFINITIONS:
        c_vec = _contrast_vector(X_full.shape[1], arm_idx, a1, a2)
        est = float(c_vec @ beta)
        se = float(math.sqrt(max(float(c_vec @ V_cr2 @ c_vec), 1e-18)))
        p_val = float(2.0 * stats.t.sf(abs(est / se), df=df_t))
        direct_contrasts[label] = {
            "contrast": f"{a1} vs {a2}",
            "direct_effect_estimate": round(est, 5),
            "se_cr2": round(se, 5),
            "ci95_low": round(est - t_crit * se, 5),
            "ci95_high": round(est + t_crit * se, 5),
            "pvalue": round(p_val, 6),
        }

    # Total market effect (all clusters moved from C to arm a: direct_a + gamma_spill)
    total_effects: dict[str, dict[str, float]] = {}
    for arm in ARMS[1:]:
        c_tot = np.zeros(X_full.shape[1], dtype=float)
        c_tot[arm_idx[arm]] = 1.0
        c_tot[exp_col] = 1.0
        est = float(c_tot @ beta)
        se = float(math.sqrt(max(float(c_tot @ V_cr2 @ c_tot), 1e-18)))
        total_effects[f"all_{arm}_vs_all_C"] = {
            "total_effect_estimate": round(est, 5),
            "se_cr2": round(se, 5),
            "ci95_low": round(est - t_crit * se, 5),
            "ci95_high": round(est + t_crit * se, 5),
        }

    return {
        "exposure_diagnostics": diag,
        "spillover_slope_treated_neighbors": {
            "estimate": round(spill_est, 5),
            "se_cr2": round(spill_se, 5),
            "ci95_low": round(spill_est - t_crit * spill_se, 5),
            "ci95_high": round(spill_est + t_crit * spill_se, 5),
            "pvalue": round(spill_p, 6),
        },
        "direct_contrasts": direct_contrasts,
        "total_market_effects": total_effects,
    }


def _fit_huber_irls(
    y: np.ndarray,
    X: np.ndarray,
    k: float = 1.345,
    max_iter: int = 50,
    tol: float = 1e-7,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Huber M-estimator via IRLS with MAD scale estimate and sandwich covariance."""
    N, p = X.shape
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    weights = np.ones(N, dtype=float)
    for _ in range(max_iter):
        resid = y - X @ beta
        mad = float(np.median(np.abs(resid - np.median(resid))))
        scale = max(1.4826 * mad, 1e-8)
        u = resid / scale
        abs_u = np.abs(u)
        weights = np.where(abs_u <= k, 1.0, k / np.maximum(abs_u, 1e-12))
        Xw = X * np.sqrt(weights)[:, None]
        yw = y * np.sqrt(weights)
        beta_new, *_ = np.linalg.lstsq(Xw, yw, rcond=None)
        if np.max(np.abs(beta_new - beta)) < tol:
            beta = beta_new
            break
        beta = beta_new

    resid = y - X @ beta
    mad = float(np.median(np.abs(resid - np.median(resid))))
    scale = max(1.4826 * mad, 1e-8)
    u = resid / scale
    psi = np.clip(u, -k, k) * scale
    psi_prime = (np.abs(u) <= k).astype(float)
    # Huber sandwich covariance (M-estimator asymptotic variance)
    B_mat = X.T @ (psi_prime[:, None] * X)
    B_inv = np.linalg.pinv(B_mat)
    meat = X.T @ ((psi**2)[:, None] * X)
    df_corr = N / max(N - p, 1)
    V_huber = df_corr * (B_inv @ meat @ B_inv)
    return beta, V_huber, weights


def heavy_tail_robust_battery(
    df: pd.DataFrame,
    outcome_col: str,
    covariates: Sequence[str] = DEFAULT_STRAT_COVARIATES,
    n_perm: int = 999,
    seed: int = 20261231,
) -> dict[str, Any]:
    """Heavy-tail robust inference battery: Winsorized (2.5%), Huber M-estimator, and
    stratified van Elteren rank RI + Hodges-Lehmann shift.
    """
    y = df[outcome_col].astype(float).to_numpy()
    strata = df["stratum_id"].to_numpy()
    arms = df["arm"].to_numpy()
    clusters = df["cluster_id"].to_numpy()

    # 1. Symmetric 2.5% / 97.5% Winsorized OLS-CR2 + RI
    lo, hi = float(np.quantile(y, 0.025)), float(np.quantile(y, 0.975))
    y_win = np.clip(y, lo, hi)
    X_des, _, arm_idx = _build_lin_design_matrix(
        df, covariates=covariates, include_lin_interactions=False
    )
    fit_win = fit_ols_cluster_robust(y_win, X_des, clusters)
    ri_win = randomization_inference_three_contrasts(
        y_win, strata, arms, n_perm=n_perm, seed=seed
    )

    # 2. Huber M-estimator (k=1.345)
    beta_h, V_h, _ = _fit_huber_irls(y, X_des, k=1.345)
    df_t = max(len(df) - X_des.shape[1], 2)
    t_crit = float(stats.t.ppf(0.975, df=df_t))

    # 3. Stratified Rank RI (van Elteren) + within-stratum Hodges-Lehmann shift
    y_rank = np.empty_like(y)
    for s in np.unique(strata):
        idx = np.flatnonzero(strata == s)
        r = stats.rankdata(y[idx])
        y_rank[idx] = (r - np.mean(r)) / max(len(idx), 1)
    ri_rank = randomization_inference_three_contrasts(
        y_rank, strata, arms, n_perm=n_perm, seed=seed + 1
    )

    out_contrasts: dict[str, dict[str, Any]] = {}
    for a1, a2, label in CONTRAST_DEFINITIONS:
        c_vec = _contrast_vector(X_des.shape[1], arm_idx, a1, a2)
        # Winsorized
        w_est = float(c_vec @ fit_win["beta"])
        w_se = float(math.sqrt(max(float(c_vec @ fit_win["V_cr2"] @ c_vec), 1e-18)))
        # Huber
        h_est = float(c_vec @ beta_h)
        h_se = float(math.sqrt(max(float(c_vec @ V_h @ c_vec), 1e-18)))
        h_p = float(2.0 * stats.t.sf(abs(h_est / h_se), df=df_t))
        # Within-stratum Hodges-Lehmann shift (median of pairwise differences within strata)
        pair_diffs = []
        for s in np.unique(strata):
            y1 = y[(strata == s) & (arms == a1)]
            y2 = y[(strata == s) & (arms == a2)]
            if len(y1) > 0 and len(y2) > 0:
                pair_diffs.extend((y1[:, None] - y2[None, :]).ravel().tolist())
        hl_shift = float(np.median(pair_diffs)) if pair_diffs else float("nan")

        out_contrasts[label] = {
            "contrast": f"{a1} vs {a2}",
            "winsorized_2p5pct": {
                "estimate": round(w_est, 5),
                "se_cr2": round(w_se, 5),
                "ci95_low": round(w_est - t_crit * w_se, 5),
                "ci95_high": round(w_est + t_crit * w_se, 5),
                "ri_pvalue_raw": ri_win["contrasts"][label]["ri_pvalue_raw"],
                "ri_pvalue_romano_wolf": ri_win["contrasts"][label]["ri_pvalue_romano_wolf"],
            },
            "huber_m_estimator": {
                "estimate": round(h_est, 5),
                "se_sandwich": round(h_se, 5),
                "ci95_low": round(h_est - t_crit * h_se, 5),
                "ci95_high": round(h_est + t_crit * h_se, 5),
                "pvalue": round(h_p, 6),
            },
            "rank_van_elteren_hodges_lehmann": {
                "hodges_lehmann_shift": round(hl_shift, 5),
                "rank_ri_pvalue_raw": ri_rank["contrasts"][label]["ri_pvalue_raw"],
                "rank_ri_pvalue_romano_wolf": ri_rank["contrasts"][label]["ri_pvalue_romano_wolf"],
            },
        }

    return {
        "outcome": outcome_col,
        "kurtosis_excess": round(float(stats.kurtosis(y, fisher=True)), 3),
        "skewness": round(float(stats.skew(y)), 3),
        "winsor_bounds_2p5_97p5": [round(lo, 4), round(hi, 4)],
        "contrasts": out_contrasts,
    }


def compute_lee_attrition_bounds(
    df: pd.DataFrame,
    outcome_col: str,
    observed_col: str = "outcome_observed",
) -> dict[str, dict[str, Any]]:
    """Compute Lee (2009) sharp trimming bounds for differential attrition across the 3 contrasts."""
    obs_flag = (
        df[observed_col].astype(bool).to_numpy()
        if observed_col in df.columns
        else ~df[outcome_col].isna().to_numpy()
    )
    arms = df["arm"].to_numpy()
    y_all = df[outcome_col].astype(float).to_numpy()

    bounds: dict[str, dict[str, Any]] = {}
    for a1, a2, label in CONTRAST_DEFINITIONS:
        m1 = arms == a1
        m2 = arms == a2
        r1 = float(np.mean(obs_flag[m1])) if np.any(m1) else 0.0
        r2 = float(np.mean(obs_flag[m2])) if np.any(m2) else 0.0
        y1 = np.sort(y_all[m1 & obs_flag])
        y2 = np.sort(y_all[m2 & obs_flag])

        if len(y1) == 0 or len(y2) == 0:
            bounds[label] = {"status": "INSUFFICIENT_OBSERVED_DATA"}
            continue

        naive = float(np.mean(y1) - np.mean(y2))
        if abs(r1 - r2) < 1e-12:
            lo_b = naive
            hi_b = naive
            trim_frac = 0.0
        elif r1 > r2:
            trim_frac = (r1 - r2) / r1
            k_trim = int(round(trim_frac * len(y1)))
            k_trim = min(k_trim, len(y1) - 1)
            lo_b = float(np.mean(y1[: len(y1) - k_trim]) - np.mean(y2)) if k_trim > 0 else naive
            hi_b = float(np.mean(y1[k_trim:]) - np.mean(y2)) if k_trim > 0 else naive
        else:
            trim_frac = (r2 - r1) / r2
            k_trim = int(round(trim_frac * len(y2)))
            k_trim = min(k_trim, len(y2) - 1)
            lo_b = float(np.mean(y1) - np.mean(y2[k_trim:])) if k_trim > 0 else naive
            hi_b = float(np.mean(y1) - np.mean(y2[: len(y2) - k_trim])) if k_trim > 0 else naive

        bounds[label] = {
            "contrast": f"{a1} vs {a2}",
            "retention_arm1": round(r1, 4),
            "retention_arm2": round(r2, 4),
            "trimming_fraction": round(trim_frac, 4),
            "naive_diff": round(naive, 5),
            "lee_lower_bound": round(min(lo_b, hi_b), 5),
            "lee_upper_bound": round(max(lo_b, hi_b), 5),
        }

    return bounds


def run_heterogeneity_analysis(
    df: pd.DataFrame,
    outcome_col: str,
    subgroup_cols: Sequence[str] = (
        "baseline_fast_class_share",
        "baseline_vol",
        "baseline_leverage",
    ),
) -> dict[str, Any]:
    """Pre-specified subgroup heterogeneity for T-C vs T-A and U-A vs C above/below median."""
    results: dict[str, Any] = {}
    raw_pvals: list[float] = []
    keys: list[str] = []

    for col in subgroup_cols:
        if col not in df.columns:
            continue
        med = float(df[col].median())
        high = (df[col].astype(float).to_numpy() >= med).astype(float)

        for a1, a2, label in CONTRAST_DEFINITIONS[:2]:  # Focal contrasts: T-C vs T-A and U-A vs C
            sub = df[df["arm"].isin([a1, a2])].copy()
            h_sub = (sub[col].astype(float).to_numpy() >= med).astype(float)
            treat = (sub["arm"].to_numpy() == a1).astype(float)
            y_sub = sub[outcome_col].astype(float).to_numpy()

            X_h = np.column_stack([np.ones(len(sub)), treat, h_sub, treat * h_sub])
            fit = fit_ols_cluster_robust(y_sub, X_h, sub["cluster_id"].to_numpy())
            beta = fit["beta"]
            V = fit["V_cr2"]
            df_t = fit["df_cluster"]
            t_crit = float(stats.t.ppf(0.975, df=df_t))

            low_est = float(beta[1])
            inter_est = float(beta[3])
            high_est = low_est + inter_est
            inter_se = float(math.sqrt(max(float(V[3, 3]), 1e-18)))
            inter_p = float(2.0 * stats.t.sf(abs(inter_est / inter_se), df=df_t))

            k_name = f"{col}__{label}"
            keys.append(k_name)
            raw_pvals.append(inter_p)
            results[k_name] = {
                "moderator": col,
                "median_split": round(med, 4),
                "contrast": f"{a1} vs {a2}",
                "below_median_effect": round(low_est, 5),
                "above_median_effect": round(high_est, 5),
                "interaction_diff_high_minus_low": round(inter_est, 5),
                "interaction_se_cr2": round(inter_se, 5),
                "interaction_ci95": [
                    round(inter_est - t_crit * inter_se, 5),
                    round(inter_est + t_crit * inter_se, 5),
                ],
                "interaction_pvalue_raw": round(inter_p, 6),
            }

    if raw_pvals:
        holm_p = holm_adjust(raw_pvals)
        for k_name, hp in zip(keys, holm_p):
            results[k_name]["interaction_pvalue_holm"] = hp

    return results


def _evaluate_outcome_contrasts(
    df: pd.DataFrame,
    outcome_col: str,
    covariates: Sequence[str],
    n_perm: int,
    seed: int,
    include_lin: bool = True,
) -> dict[str, Any]:
    """Run CR2 + CR1 OLS (with stratum FEs + Lin adjustment) and exact RI for one outcome."""
    valid_df = df.dropna(subset=[outcome_col]).reset_index(drop=True)
    y = valid_df[outcome_col].astype(float).to_numpy()
    X_des, _, arm_idx = _build_lin_design_matrix(
        valid_df, covariates=covariates, include_lin_interactions=include_lin
    )
    fit = fit_ols_cluster_robust(y, X_des, valid_df["cluster_id"].to_numpy())
    beta = fit["beta"]
    V_cr2 = fit["V_cr2"]
    V_cr1 = fit["V_cr1"]
    df_t = fit["df_cluster"]
    t_crit = float(stats.t.ppf(0.975, df=df_t))

    # Control arm baseline mean & SD for economic magnitude & standardized effect reporting
    ctrl_vals = y[valid_df["arm"].to_numpy() == "C"]
    ctrl_mean = float(np.mean(ctrl_vals)) if len(ctrl_vals) > 0 else float(np.mean(y))
    ctrl_sd = float(np.std(ctrl_vals, ddof=1)) if len(ctrl_vals) > 1 else max(float(np.std(y, ddof=1)), 1e-8)
    ctrl_sd = max(ctrl_sd, 1e-8)

    # Pre-treatment covariates for RI residualization
    present_covs = [c for c in covariates if c in valid_df.columns]
    X_cov = (
        np.column_stack([valid_df[c].astype(float).to_numpy() for c in present_covs])
        if present_covs
        else None
    )
    ri = randomization_inference_three_contrasts(
        y,
        valid_df["stratum_id"].to_numpy(),
        valid_df["arm"].to_numpy(),
        covariate_residualized=include_lin,
        X_cov=X_cov,
        n_perm=n_perm,
        seed=seed,
    )

    arm_means = {
        a: round(float(np.mean(y[valid_df["arm"].to_numpy() == a])), 5)
        for a in ARMS
        if np.any(valid_df["arm"].to_numpy() == a)
    }

    contrasts_out: dict[str, dict[str, Any]] = {}
    cr2_pvals: list[float] = []
    labels_order: list[str] = []

    for a1, a2, label in CONTRAST_DEFINITIONS:
        c_vec = _contrast_vector(X_des.shape[1], arm_idx, a1, a2)
        est = float(c_vec @ beta)
        se_cr2 = float(math.sqrt(max(float(c_vec @ V_cr2 @ c_vec), 1e-18)))
        se_cr1 = float(math.sqrt(max(float(c_vec @ V_cr1 @ c_vec), 1e-18)))
        p_cr2 = float(2.0 * stats.t.sf(abs(est / se_cr2), df=df_t))

        bench_vals = y[valid_df["arm"].to_numpy() == a2]
        bench_mean = float(np.mean(bench_vals)) if len(bench_vals) > 0 else ctrl_mean
        pct_change = (100.0 * est / abs(bench_mean)) if abs(bench_mean) > 1e-9 else None

        ri_c = ri["contrasts"][label]
        cr2_pvals.append(p_cr2)
        labels_order.append(label)
        contrasts_out[label] = {
            "contrast": f"{a1} vs {a2}",
            "itt_lin_estimate": round(est, 5),
            "standardized_effect_ctrl_sd": round(est / ctrl_sd, 4),
            "relative_pct_vs_benchmark": None if pct_change is None else round(pct_change, 2),
            "se_cr2": round(se_cr2, 5),
            "se_cr1": round(se_cr1, 5),
            "ci95_cr2": [round(est - t_crit * se_cr2, 5), round(est + t_crit * se_cr2, 5)],
            "ci95_ri_studentized": [ri_c["ri_ci95_low"], ri_c["ri_ci95_high"]],
            "pvalue_cr2_raw": round(p_cr2, 6),
            "ri_pvalue_raw": ri_c["ri_pvalue_raw"],
            "ri_pvalue_holm": ri_c["ri_pvalue_holm"],
            "ri_pvalue_romano_wolf": ri_c["ri_pvalue_romano_wolf"],
        }

    holm_cr2 = holm_adjust(cr2_pvals)
    for lbl, hp in zip(labels_order, holm_cr2):
        contrasts_out[lbl]["pvalue_cr2_holm"] = hp

    return {
        "outcome": outcome_col,
        "n_clusters_analyzed": int(len(valid_df)),
        "control_arm_mean": round(ctrl_mean, 5),
        "control_arm_sd": round(ctrl_sd, 5),
        "arm_means": arm_means,
        "contrasts": contrasts_out,
    }


def run_locked_analysis(
    cluster_df: pd.DataFrame,
    lock_state: Mapping[str, Any],
    dataset_metadata: Mapping[str, Any],
    linkage_weights: np.ndarray | None = None,
    permitted_claim_tiers: Sequence[str] = (
        CLAIM_TIER_PRUDENTIAL_MARKET,
        CLAIM_TIER_MECHANISM_DECOMPOSITION,
        CLAIM_TIER_PARTICIPANT_LIQUIDATION,
        CLAIM_TIER_PARTICIPANT_WELFARE,
    ),
    synthetic_dry_run: bool = False,
    n_perm: int = 999,
    seed: int = 20261230,
) -> dict[str, Any]:
    """Execute the full pre-committed E8 locked analysis pipeline."""
    auth = verify_custodian_unlock(
        lock_state=lock_state,
        dataset_metadata=dataset_metadata,
        synthetic_dry_run=synthetic_dry_run,
    )

    df = cluster_df.copy()
    # Compute primary regulatory loss if components are provided and column not already present
    if "regulatory_loss" not in df.columns:
        if {"realized_prudential_metric_bps", "realized_intervention_cost_bps"}.issubset(df.columns):
            reg_loss, breach_pen = compute_primary_regulatory_loss(
                df["realized_prudential_metric_bps"],
                df["realized_intervention_cost_bps"],
            )
            df["regulatory_loss"] = reg_loss
            df["prudential_breach_penalty"] = breach_pen
        else:
            raise ValueError(
                "cluster_df must contain 'regulatory_loss' or both "
                "'realized_prudential_metric_bps' and 'realized_intervention_cost_bps'."
            )

    # 1. Primary Outcome Analysis (ITT + Lin + CR2/CR1 + Stratified RI + Holm/Romano-Wolf)
    primary_itt = _evaluate_outcome_contrasts(
        df,
        outcome_col="regulatory_loss",
        covariates=DEFAULT_STRAT_COVARIATES,
        n_perm=n_perm,
        seed=seed,
        include_lin=True,
    )

    # 2. Primary Outcome Treatment-on-the-Treated (2SLS IV)
    primary_tot = (
        fit_tot_2sls_cluster_robust(df, outcome_col="regulatory_loss")
        if "realized_compliance" in df.columns
        else {"status": "SKIPPED_NO_COMPLIANCE_COLUMN"}
    )

    # 3. Direct + Spillover Exposure Model
    spillover_res = (
        fit_spillover_exposure_model(df, outcome_col="regulatory_loss", linkage_weights=linkage_weights)
        if linkage_weights is not None
        else {"status": "SKIPPED_NO_LINKAGE_MATRIX"}
    )

    # 4. Primary Heavy-Tail Robust Battery
    primary_heavy_tail = heavy_tail_robust_battery(
        df, outcome_col="regulatory_loss", n_perm=n_perm, seed=seed + 10
    )

    # 5. Lee Attrition Bounds
    lee_bounds = compute_lee_attrition_bounds(df, outcome_col="regulatory_loss")

    # 6. Placebo & Negative-Control Battery
    placebo_checks: dict[str, Any] = {}
    if "pre_regulatory_loss" in df.columns:
        placebo_checks["pre_treatment_outcome_placebo"] = _evaluate_outcome_contrasts(
            df,
            outcome_col="pre_regulatory_loss",
            covariates=DEFAULT_STRAT_COVARIATES,
            n_perm=n_perm,
            seed=seed + 20,
            include_lin=False,
        )
    if "negative_control_outcome" in df.columns:
        placebo_checks["negative_control_outcome"] = _evaluate_outcome_contrasts(
            df,
            outcome_col="negative_control_outcome",
            covariates=DEFAULT_STRAT_COVARIATES,
            n_perm=n_perm,
            seed=seed + 30,
            include_lin=False,
        )

    # 7. Pre-Specified Heterogeneity Analysis
    heterogeneity = run_heterogeneity_analysis(df, outcome_col="regulatory_loss")

    # 8. Secondary Mechanism Family (gated by MECHANISM_DECOMPOSITION)
    permitted_set = set(permitted_claim_tiers)
    mechanism_results: dict[str, Any] = {
        "interpretation_domain": "PRUDENTIAL_AND_MECHANISM_NOT_PARTICIPANT_WELFARE",
        "gate_permitted": CLAIM_TIER_MECHANISM_DECOMPOSITION in permitted_set,
        "outcomes": {},
    }
    if CLAIM_TIER_MECHANISM_DECOMPOSITION in permitted_set:
        for i, col in enumerate(MECHANISM_OUTCOMES):
            if col in df.columns:
                mechanism_results["outcomes"][col] = _evaluate_outcome_contrasts(
                    df,
                    outcome_col=col,
                    covariates=DEFAULT_STRAT_COVARIATES,
                    n_perm=max(299, n_perm // 2),
                    seed=seed + 100 + i,
                    include_lin=True,
                )

    # 9. Secondary Participant Family (strictly gated by E2 Data-Access Gate!)
    participant_results: dict[str, Any] = {
        "interpretation_domain": "PARTICIPANT_LEVEL_DISTINCT_FROM_PRUDENTIAL_CEILING",
        "liquidation_tier_permitted": CLAIM_TIER_PARTICIPANT_LIQUIDATION in permitted_set,
        "welfare_tier_permitted": CLAIM_TIER_PARTICIPANT_WELFARE in permitted_set,
        "outcomes": {},
        "stripped_outcomes": [],
    }
    for i, (col, req_tier, run_ht) in enumerate(PARTICIPANT_OUTCOMES):
        if req_tier not in permitted_set:
            participant_results["stripped_outcomes"].append(
                {
                    "outcome": col,
                    "reason": f"STRIPPED_BY_E2_DATA_ACCESS_GATE (missing permitted tier '{req_tier}')",
                }
            )
            continue
        if col in df.columns:
            entry = _evaluate_outcome_contrasts(
                df,
                outcome_col=col,
                covariates=DEFAULT_STRAT_COVARIATES,
                n_perm=max(299, n_perm // 2),
                seed=seed + 200 + i,
                include_lin=True,
            )
            if run_ht:
                entry["heavy_tail_robust_battery"] = heavy_tail_robust_battery(
                    df, outcome_col=col, n_perm=max(299, n_perm // 2), seed=seed + 300 + i
                )
            participant_results["outcomes"][col] = entry

    return {
        "protocol_id": PROTOCOL_ID,
        **auth,
        "primary_outcome_specification": {
            "formula": "regulatory_loss = psi * max(0, M_hat - M_bar)^2 + lambda * intervention_cost",
            "prudential_ceiling_M_bar_bps": DEFAULT_PRUDENTIAL_CEILING_BPS,
            "breach_penalty_weight_psi": DEFAULT_BREACH_PENALTY_WEIGHT_PSI,
            "cost_weight_lambda": DEFAULT_INTERVENTION_COST_WEIGHT_LAMBDA,
            "evaluation_horizon_days": DEFAULT_EVALUATION_HORIZON_DAYS,
            "interpretation_note": (
                "Prudential regulatory loss measures target-breach penalty plus intervention cost. "
                "Improvement in prudential loss is NOT equivalent to a participant welfare theorem."
            ),
        },
        "primary_itt_lin_cr2_ri": primary_itt,
        "primary_tot_2sls_iv": primary_tot,
        "primary_direct_and_spillover": spillover_res,
        "primary_heavy_tail_robustness": primary_heavy_tail,
        "attrition_lee_bounds": lee_bounds,
        "placebo_and_negative_controls": placebo_checks,
        "prespecified_heterogeneity": heterogeneity,
        "secondary_mechanism_family": mechanism_results,
        "secondary_participant_family": participant_results,
    }


def generate_synthetic_fixture(
    n_clusters: int = 120,
    seed: int = 20261240,
    true_tot_effects: Mapping[str, float] | None = None,
    true_spillover: float = -3.0,
    mean_compliance: float = 0.85,
    heavy_tail_liquidation: bool = True,
) -> tuple[pd.DataFrame, np.ndarray, dict[str, Any]]:
    """Generate a clearly watermarked SYNTHETIC cluster-level fixture for E8 software verification.

    NEVER empirical data — strictly for verifying unbiased estimator recovery in unit tests
    and --synthetic-dry-run checks.
    """
    rng = np.random.default_rng(derive_deterministic_seed(seed, salt="SYNTHETIC_FIXTURE_E8"))
    tot = dict(
        true_tot_effects
        if true_tot_effects is not None
        else {
            "C": 0.0,
            "U-A": -10.0,
            "T-A": -6.0,
            "T-C": -18.0,
        }
    )

    base = pd.DataFrame(
        {
            "cluster_id": [f"SYN_CLU_{g:03d}" for g in range(n_clusters)],
            "baseline_vol": rng.lognormal(mean=3.2, sigma=0.30, size=n_clusters),
            "baseline_volume": rng.lognormal(mean=14.0, sigma=0.60, size=n_clusters),
            "baseline_leverage": rng.uniform(2.0, 10.0, size=n_clusters),
            "baseline_fast_class_share": rng.beta(3.0, 5.0, size=n_clusters),
        }
    )
    assigned = stratified_cluster_randomize(base, seed=seed, min_stratum_size=8)

    # Sparse economic linkage matrix W with genuine cross-cluster exposure variation
    W = np.zeros((n_clusters, n_clusters), dtype=float)
    for g in range(n_clusters):
        # Connect each cluster to 6 random peers (sparse market/dealer network)
        n_nbrs = int(rng.integers(2, 9))
        nbrs = rng.choice([h for h in range(n_clusters) if h != g], size=n_nbrs, replace=False)
        raw_w = rng.uniform(0.05, 0.25, size=n_nbrs)
        if raw_w.sum() > 1.0:
            raw_w /= raw_w.sum()
        W[g, nbrs] = raw_w
    exp_df, _ = compute_exposure_matrix(assigned, W)
    e_treated = exp_df["exposure_any_treated"].to_numpy()

    arms = assigned["arm"].to_numpy()
    # Partial compliance (zero for C, mean_compliance for active arms)
    comp = np.where(
        arms == "C",
        0.0,
        np.clip(rng.normal(mean_compliance, 0.08, size=n_clusters), 0.40, 1.0),
    )

    # Pre-treatment baseline predictors & baseline placebo outcome
    vol_z = (assigned["baseline_vol"].to_numpy() - assigned["baseline_vol"].mean()) / assigned["baseline_vol"].std()
    fast_z = (
        assigned["baseline_fast_class_share"].to_numpy() - assigned["baseline_fast_class_share"].mean()
    ) / assigned["baseline_fast_class_share"].std()
    lev_z = (assigned["baseline_leverage"].to_numpy() - assigned["baseline_leverage"].mean()) / assigned["baseline_leverage"].std()

    pre_loss = 35.0 + 4.0 * vol_z + 3.0 * fast_z + rng.normal(0.0, 3.0, size=n_clusters)
    neg_ctrl = 10.0 + 1.5 * vol_z + rng.normal(0.0, 2.0, size=n_clusters)

    # Realized primary regulatory loss (known ground-truth ToT + spillover + covariates + noise)
    arm_tot_vec = np.array([tot[a] for a in arms], dtype=float)
    # Mild true heterogeneity in T-C by fast-class share
    het_bonus = np.where(arms == "T-C", -4.0 * (fast_z > 0).astype(float), 0.0)
    reg_loss = (
        40.0
        + 4.5 * vol_z
        + 3.5 * fast_z
        + 1.5 * lev_z
        + comp * (arm_tot_vec + het_bonus)
        + true_spillover * e_treated
        + rng.normal(0.0, 3.0, size=n_clusters)
    )

    # Secondary mechanism outcomes
    assigned["realized_compliance"] = comp
    assigned["regulatory_loss"] = reg_loss
    assigned["pre_regulatory_loss"] = pre_loss
    assigned["negative_control_outcome"] = neg_ctrl
    assigned["outcome_observed"] = True

    assigned["realized_feedback_budget"] = 0.85 + 0.10 * fast_z + 0.01 * comp * arm_tot_vec + rng.normal(0.0, 0.05, size=n_clusters)
    assigned["pricing_error_var"] = 25.0 + 3.0 * vol_z + 0.5 * comp * arm_tot_vec + rng.normal(0.0, 2.0, size=n_clusters)
    assigned["stability_margin"] = 0.20 - 0.02 * fast_z - 0.008 * comp * arm_tot_vec + rng.normal(0.0, 0.02, size=n_clusters)
    assigned["fast_class_flow_response"] = 1.0 + 0.2 * fast_z + 0.02 * comp * arm_tot_vec + rng.normal(0.0, 0.10, size=n_clusters)
    assigned["dealer_adverse_selection_bps"] = 4.5 + 0.6 * vol_z + 0.06 * comp * arm_tot_vec + rng.normal(0.0, 0.4, size=n_clusters)

    # Secondary participant outcomes (including heavy-tailed Student-t3 / Pareto liquidation loss & PnL)
    liq_noise = (
        (rng.standard_t(df=3.0, size=n_clusters) / math.sqrt(3.0)) * 5000.0
        if heavy_tail_liquidation
        else rng.normal(0.0, 5000.0, size=n_clusters)
    )
    assigned["liquidation_incidence"] = np.clip(
        0.08 + 0.02 * lev_z + 0.002 * comp * arm_tot_vec + rng.normal(0.0, 0.015, size=n_clusters),
        0.0,
        1.0,
    )
    assigned["liquidation_loss_usd"] = np.maximum(
        0.0, 25000.0 + 4000.0 * lev_z + 600.0 * comp * arm_tot_vec + liq_noise
    )
    assigned["max_drawdown"] = np.clip(
        0.18 + 0.03 * vol_z + 0.003 * comp * arm_tot_vec + rng.normal(0.0, 0.02, size=n_clusters),
        0.01,
        0.95,
    )
    assigned["realized_leverage"] = np.maximum(
        1.0, assigned["baseline_leverage"].to_numpy() + 0.08 * comp * arm_tot_vec + rng.normal(0.0, 0.4, size=n_clusters)
    )
    assigned["margin_utilization"] = np.clip(
        0.55 + 0.06 * lev_z + 0.008 * comp * arm_tot_vec + rng.normal(0.0, 0.05, size=n_clusters),
        0.05,
        0.99,
    )
    assigned["turnover"] = np.maximum(
        0.1, 12.0 + 1.5 * fast_z + 0.15 * comp * arm_tot_vec + rng.normal(0.0, 1.0, size=n_clusters)
    )
    assigned["execution_slippage_bps"] = np.maximum(
        0.2, 6.0 + 0.8 * vol_z + 0.05 * comp * arm_tot_vec + rng.normal(0.0, 0.5, size=n_clusters)
    )
    pnl_noise = (rng.standard_t(df=3.0, size=n_clusters) / math.sqrt(3.0)) * 3000.0
    assigned["net_pnl_after_fees_usd"] = (
        -1500.0 - 200.0 * comp * arm_tot_vec + pnl_noise
    )

    meta = {
        "is_synthetic_fixture": True,
        "watermark": DRY_RUN_WATERMARK,
        "ground_truth_tot": tot,
        "ground_truth_spillover": true_spillover,
        "ground_truth_mean_compliance": mean_compliance,
    }
    return assigned, W, meta


def _cli() -> None:
    parser = argparse.ArgumentParser(
        description="Paper 1 Part II (E8): Pre-Committed Locked-Analysis Engine."
    )
    parser.add_argument(
        "--lock-file",
        required=True,
        help="Path to PRE_REGISTRATION_LOCK.json",
    )
    parser.add_argument(
        "--synthetic-dry-run",
        action="store_true",
        help="Run pipeline verification strictly on a labelled synthetic fixture (NOT empirical evidence).",
    )
    parser.add_argument(
        "--output",
        default=None,
        help="Optional output JSON path.",
    )
    parser.add_argument(
        "--n-perm",
        type=int,
        default=499,
        help="Number of stratified RI permutations.",
    )
    args = parser.parse_args()
    lock_state = json.loads(Path(args.lock_file).read_text(encoding="utf-8"))

    if args.synthetic_dry_run:
        df, W, meta = generate_synthetic_fixture(n_clusters=120, seed=20261240)
        res = run_locked_analysis(
            cluster_df=df,
            lock_state=lock_state,
            dataset_metadata=meta,
            linkage_weights=W,
            synthetic_dry_run=True,
            n_perm=args.n_perm,
        )
        out_str = json.dumps(res, indent=2)
        if args.output:
            Path(args.output).write_text(out_str + "\n", encoding="utf-8")
        print(f"[{DRY_RUN_WATERMARK}]")
        print("Primary ITT (Lin + CR2 + RI) synthetic dry-run recovery:")
        for lbl, c in res["primary_itt_lin_cr2_ri"]["contrasts"].items():
            print(
                f"  - {lbl} ({c['contrast']}): est={c['itt_lin_estimate']}, "
                f"CR2_CI={c['ci95_cr2']}, RW_p={c['ri_pvalue_romano_wolf']}"
            )
    else:
        # Attempt to run without dry-run immediately enforces the custodian unlock gate
        verify_custodian_unlock(
            lock_state=lock_state,
            dataset_metadata={"is_synthetic_fixture": False},
            synthetic_dry_run=False,
        )
        print("Custodian unlock verified; pass real unlocked dataset via Python API.")


if __name__ == "__main__":
    _cli()
