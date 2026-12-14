"""Workstream E3: Four-Arm Stratified Cluster Randomization, Calibration Parity, & Interference Exposure.

Implements:
  - Four experimental arms: C (Control), U-A (Uniform, Aggregate-price),
    T-A (Targeted, Aggregate-price), T-C (Targeted, Class-tagged).
  - Pre-randomization calibration parity verification (identical prudential ceiling
    and comparable ex ante intervention cost across U-A, T-A, T-C).
  - Deterministic multivariate stratified cluster randomization on baseline
    (volatility, volume, leverage, class composition share).
  - Design-respecting within-stratum permutation generator for exact E5/E8 RI.
  - Baseline covariate balance audit (pairwise SMDs + omnibus randomization F-test).
  - Washout window enforcement and cross-arm exposure / interference matrix calculation.
"""

from __future__ import annotations

import hashlib
from dataclasses import asdict, dataclass
from typing import Any, Mapping, Sequence

import numpy as np
import pandas as pd

from . import ARMS, PROTOCOL_ID

DEFAULT_STRAT_COVARIATES = (
    "baseline_vol",
    "baseline_volume",
    "baseline_leverage",
    "baseline_fast_class_share",
)


class RandomizationError(ValueError):
    """Raised when E3 randomization, calibration parity, or washout invariants fail."""


@dataclass
class CalibrationParityReport:
    passed: bool
    target_prudential_ceiling: float
    max_ceiling_abs_error: float
    max_cost_rel_disparity: float
    arm_specs: dict[str, dict[str, float]]
    violations: list[str]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class BalanceAuditReport:
    max_abs_smd: float
    pairwise_smds: dict[str, dict[str, float]]
    omnibus_f_stat: float
    omnibus_ri_pvalue: float
    passed_warning_threshold: bool
    passed_alert_threshold: bool
    arm_counts: dict[str, int]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def derive_deterministic_seed(
    master_seed: int,
    salt: str = PROTOCOL_ID,
) -> int:
    """Derive a reproducible 32-bit integer seed from master_seed and protocol salt."""
    digest = hashlib.sha256(f"{salt}::{master_seed}".encode("utf-8")).digest()
    return int.from_bytes(digest[:4], byteorder="big")


def verify_arm_calibration_parity(
    arm_calibrations: Mapping[str, Mapping[str, float]],
    target_prudential_ceiling: float,
    ceiling_rel_tol: float = 0.01,
    max_cost_rel_disparity: float = 0.05,
) -> CalibrationParityReport:
    """Verify U-A, T-A, and T-C are calibrated to identical prudential ceiling and comparable cost.

    Each active arm entry must provide:
      - 'calibrated_prudential_ceiling': ex ante target prudential metric ceiling
      - 'expected_intervention_cost': ex ante expected regulatory/execution cost
    """
    active_arms = ("U-A", "T-A", "T-C")
    violations: list[str] = []
    specs: dict[str, dict[str, float]] = {}

    for arm in active_arms:
        if arm not in arm_calibrations:
            violations.append(f"Missing calibration specification for active arm '{arm}'.")
            continue
        spec = arm_calibrations[arm]
        if "calibrated_prudential_ceiling" not in spec or "expected_intervention_cost" not in spec:
            violations.append(
                f"Arm '{arm}' must declare 'calibrated_prudential_ceiling' and 'expected_intervention_cost'."
            )
            continue
        specs[arm] = {
            "calibrated_prudential_ceiling": float(spec["calibrated_prudential_ceiling"]),
            "expected_intervention_cost": float(spec["expected_intervention_cost"]),
        }

    if len(specs) < len(active_arms):
        return CalibrationParityReport(
            passed=False,
            target_prudential_ceiling=float(target_prudential_ceiling),
            max_ceiling_abs_error=float("inf"),
            max_cost_rel_disparity=float("inf"),
            arm_specs=specs,
            violations=violations,
        )

    ceilings = np.array([specs[a]["calibrated_prudential_ceiling"] for a in active_arms])
    costs = np.array([specs[a]["expected_intervention_cost"] for a in active_arms])

    abs_errs = np.abs(ceilings - float(target_prudential_ceiling))
    max_abs_err = float(np.max(abs_errs))
    rel_ceiling_err = max_abs_err / max(abs(float(target_prudential_ceiling)), 1e-12)
    if rel_ceiling_err > ceiling_rel_tol:
        violations.append(
            f"Active arms violate identical prudential ceiling parity: "
            f"max relative error {rel_ceiling_err:.4f} > tolerance {ceiling_rel_tol:.4f}."
        )

    mean_cost = float(np.mean(costs))
    if mean_cost <= 0:
        violations.append("Active arms expected_intervention_cost must be strictly positive.")
        cost_disparity = float("inf")
    else:
        cost_disparity = float((np.max(costs) - np.min(costs)) / mean_cost)
        if cost_disparity > max_cost_rel_disparity:
            violations.append(
                f"Active arms violate comparable intervention cost parity: "
                f"relative spread {cost_disparity:.4f} > tolerance {max_cost_rel_disparity:.4f}."
            )

    return CalibrationParityReport(
        passed=(len(violations) == 0),
        target_prudential_ceiling=float(target_prudential_ceiling),
        max_ceiling_abs_error=max_abs_err,
        max_cost_rel_disparity=cost_disparity,
        arm_specs=specs,
        violations=violations,
    )


def _assign_recursive_strata(
    df: pd.DataFrame,
    covariates: Sequence[str],
    min_stratum_size: int = 8,
) -> np.ndarray:
    """Deterministically partition clusters into multivariate strata of size >= min_stratum_size.

    Uses exact multiples of 4 wherever possible so every stratum supports balanced
    1:1:1:1 assignment across (C, U-A, T-A, T-C).
    """
    n = len(df)
    if n < 4:
        raise RandomizationError(f"Need at least 4 clusters for 4-arm randomization; got {n}.")
    if min_stratum_size < 4 or min_stratum_size % 4 != 0:
        raise RandomizationError("min_stratum_size must be a multiple of 4 and >= 4.")

    # Standardize covariates deterministically (for tie-breaking stability)
    cov_matrix = np.column_stack(
        [df[c].astype(float).to_numpy() for c in covariates]
    )
    cluster_ids = df["cluster_id"].astype(str).to_numpy()

    strata = np.full(n, -1, dtype=int)
    next_stratum_id = 0

    def recurse(indices: np.ndarray, depth: int) -> None:
        nonlocal next_stratum_id
        m = len(indices)
        # Can split into two children each of size >= min_stratum_size
        if m < 2 * min_stratum_size:
            strata[indices] = next_stratum_id
            next_stratum_id += 1
            return

        col = depth % len(covariates)
        # Deterministic lexical sort by (covariate_value, cluster_id)
        order = np.lexsort((cluster_ids[indices], cov_matrix[indices, col]))
        sorted_idx = indices[order]

        # Choose split point as a multiple of 4 nearest to half while keeping both >= min_stratum_size
        n_blocks = m // 4
        left_blocks = n_blocks // 2
        left_n = max(min_stratum_size, left_blocks * 4)
        right_n = m - left_n
        if right_n < min_stratum_size:
            strata[indices] = next_stratum_id
            next_stratum_id += 1
            return

        recurse(sorted_idx[:left_n], depth + 1)
        recurse(sorted_idx[left_n:], depth + 1)

    recurse(np.arange(n), depth=0)
    return strata


def stratified_cluster_randomize(
    clusters_df: pd.DataFrame,
    seed: int = 20261214,
    covariates: Sequence[str] = DEFAULT_STRAT_COVARIATES,
    min_stratum_size: int = 8,
    protocol_salt: str = PROTOCOL_ID,
) -> pd.DataFrame:
    """Assign clusters deterministically to arms (C, U-A, T-A, T-C) via stratified block randomization.

    Returns a copy of clusters_df with added columns:
      - 'stratum_id': deterministic multivariate stratum label (e.g. 'S00')
      - 'arm': assigned experimental arm in ('C', 'U-A', 'T-A', 'T-C')
      - 'assignment_hash': SHA-256 audit hash of (protocol_salt, seed, cluster_id, stratum_id, arm)
    """
    required = ("cluster_id", *covariates)
    missing = [c for c in required if c not in clusters_df.columns]
    if missing:
        raise RandomizationError(f"clusters_df missing required columns: {missing}")
    if clusters_df["cluster_id"].duplicated().any():
        raise RandomizationError("cluster_id must be unique in clusters_df.")
    for c in covariates:
        if clusters_df[c].isna().any():
            raise RandomizationError(f"Stratification covariate '{c}' contains NaN values.")

    # Canonical sort by cluster_id so input row order never affects assignment
    out = clusters_df.sort_values("cluster_id").reset_index(drop=True).copy()
    eff_min_size = min_stratum_size if len(out) >= 2 * min_stratum_size else 4
    strata_int = _assign_recursive_strata(out, covariates, min_stratum_size=eff_min_size)
    out["stratum_id"] = [f"S{s:02d}" for s in strata_int]

    rng = np.random.default_rng(derive_deterministic_seed(seed, salt=protocol_salt))
    arms_assigned = np.empty(len(out), dtype=object)

    # Track remainder pool across strata if any stratum is not a multiple of 4
    remainder_deck: list[str] = []
    for s_label in sorted(out["stratum_id"].unique()):
        idx = np.flatnonzero(out["stratum_id"].to_numpy() == s_label)
        m = len(idx)
        q, r = divmod(m, len(ARMS))
        block = list(ARMS) * q
        if r > 0:
            while len(remainder_deck) < r:
                extra = list(ARMS)
                rng.shuffle(extra)
                remainder_deck.extend(extra)
            block.extend(remainder_deck[:r])
            remainder_deck = remainder_deck[r:]
        rng.shuffle(block)
        arms_assigned[idx] = block

    out["arm"] = arms_assigned
    out["assignment_hash"] = [
        hashlib.sha256(
            f"{protocol_salt}|{seed}|{cid}|{sid}|{arm}".encode("utf-8")
        ).hexdigest()[:16]
        for cid, sid, arm in zip(out["cluster_id"], out["stratum_id"], out["arm"])
    ]
    return out


def generate_stratified_permutations(
    strata: Sequence[str] | np.ndarray,
    observed_arms: Sequence[str] | np.ndarray,
    n_perm: int = 999,
    seed: int = 20261215,
) -> np.ndarray:
    """Generate design-respecting within-stratum permutations of arm assignments.

    Returns an integer array of shape (n_perm, G) where entries encode
    arm index in ARMS = ('C', 'U-A', 'T-A', 'T-C') -> (0, 1, 2, 3).
    """
    strata_arr = np.asarray(strata)
    arm_to_idx = {a: i for i, a in enumerate(ARMS)}
    obs_idx = np.array([arm_to_idx[a] for a in observed_arms], dtype=np.int8)
    n = len(obs_idx)

    rng = np.random.default_rng(seed)
    perms = np.empty((n_perm, n), dtype=np.int8)

    unique_strata = np.unique(strata_arr)
    stratum_indices = [np.flatnonzero(strata_arr == s) for s in unique_strata]

    for idx in stratum_indices:
        base_vals = obs_idx[idx]
        m = len(idx)
        # Vectorized within-stratum random permutations using argsort of uniform draws
        keys = rng.random((n_perm, m))
        order = np.argsort(keys, axis=1)
        perms[:, idx] = base_vals[order]

    return perms


def check_covariate_balance(
    assigned_df: pd.DataFrame,
    covariates: Sequence[str] = DEFAULT_STRAT_COVARIATES,
    n_perm: int = 499,
    seed: int = 20261216,
    warning_smd: float = 0.10,
    alert_smd: float = 0.20,
) -> BalanceAuditReport:
    """Audit baseline covariate balance across the 4 randomized arms (pre-treatment ONLY)."""
    arm_counts = {a: int((assigned_df["arm"] == a).sum()) for a in ARMS}
    pairwise_smds: dict[str, dict[str, float]] = {}
    max_abs_smd = 0.0

    for cov in covariates:
        x = assigned_df[cov].astype(float).to_numpy()
        overall_sd = float(np.std(x, ddof=1))
        if overall_sd < 1e-12:
            overall_sd = 1.0
        cov_smds: dict[str, float] = {}
        for i, a1 in enumerate(ARMS):
            for a2 in ARMS[i + 1 :]:
                x1 = x[assigned_df["arm"].to_numpy() == a1]
                x2 = x[assigned_df["arm"].to_numpy() == a2]
                pooled_sd = float(
                    np.sqrt(
                        0.5
                        * (
                            (np.var(x1, ddof=1) if len(x1) > 1 else overall_sd**2)
                            + (np.var(x2, ddof=1) if len(x2) > 1 else overall_sd**2)
                        )
                    )
                )
                denom = pooled_sd if pooled_sd > 1e-12 else overall_sd
                smd = float((np.mean(x1) - np.mean(x2)) / denom)
                cov_smds[f"{a1}_vs_{a2}"] = round(smd, 4)
                max_abs_smd = max(max_abs_smd, abs(smd))
        pairwise_smds[cov] = cov_smds

    # Omnibus multivariate balance test (sum of arm-level F-statistics across standardized covariates)
    X = np.column_stack([assigned_df[c].astype(float).to_numpy() for c in covariates])
    X = (X - X.mean(axis=0)) / np.where(X.std(axis=0, ddof=1) > 1e-12, X.std(axis=0, ddof=1), 1.0)
    strata = assigned_df["stratum_id"].to_numpy()
    obs_arms = assigned_df["arm"].to_numpy()
    arm_to_idx = {a: i for i, a in enumerate(ARMS)}
    obs_idx = np.array([arm_to_idx[a] for a in obs_arms], dtype=np.int8)

    def _omnibus_stat(arm_codes: np.ndarray) -> float:
        stat = 0.0
        for a_i in range(len(ARMS)):
            mask = arm_codes == a_i
            cnt = int(mask.sum())
            if cnt > 0:
                mean_vec = X[mask].mean(axis=0)
                stat += cnt * float(np.sum(mean_vec**2))
        return stat

    obs_f = _omnibus_stat(obs_idx)
    perms = generate_stratified_permutations(strata, obs_arms, n_perm=n_perm, seed=seed)
    perm_stats = np.array([_omnibus_stat(perms[b]) for b in range(n_perm)])
    ri_pval = float((1 + np.sum(perm_stats >= obs_f - 1e-12)) / (1 + n_perm))

    return BalanceAuditReport(
        max_abs_smd=round(max_abs_smd, 4),
        pairwise_smds=pairwise_smds,
        omnibus_f_stat=round(obs_f, 4),
        omnibus_ri_pvalue=round(ri_pval, 4),
        passed_warning_threshold=(max_abs_smd <= warning_smd),
        passed_alert_threshold=(max_abs_smd <= alert_smd),
        arm_counts=arm_counts,
    )


def audit_washout_windows(
    schedule_df: pd.DataFrame,
    min_washout_hours: float = 72.0,
) -> dict[str, Any]:
    """Verify minimum washout separation between consecutive periods within any shared unit.

    Required columns: ['unit_group_id', 'cluster_id', 'period_start_utc', 'period_end_utc'].
    """
    required = ("unit_group_id", "cluster_id", "period_start_utc", "period_end_utc")
    missing = [c for c in required if c not in schedule_df.columns]
    if missing:
        raise RandomizationError(f"schedule_df missing required columns: {missing}")

    df = schedule_df.copy()
    df["period_start_utc"] = pd.to_datetime(df["period_start_utc"], utc=True)
    df["period_end_utc"] = pd.to_datetime(df["period_end_utc"], utc=True)

    violations: list[dict[str, Any]] = []
    min_observed_hours = float("inf")

    for unit, grp in df.groupby("unit_group_id"):
        g = grp.sort_values("period_start_utc").reset_index(drop=True)
        for i in range(1, len(g)):
            gap_hours = (
                g.loc[i, "period_start_utc"] - g.loc[i - 1, "period_end_utc"]
            ).total_seconds() / 3600.0
            min_observed_hours = min(min_observed_hours, gap_hours)
            if gap_hours < min_washout_hours - 1e-9:
                violations.append(
                    {
                        "unit_group_id": str(unit),
                        "prior_cluster": str(g.loc[i - 1, "cluster_id"]),
                        "next_cluster": str(g.loc[i, "cluster_id"]),
                        "observed_washout_hours": round(float(gap_hours), 3),
                        "required_washout_hours": float(min_washout_hours),
                    }
                )

    return {
        "passed": len(violations) == 0,
        "min_washout_hours_required": float(min_washout_hours),
        "min_observed_washout_hours": None
        if min_observed_hours == float("inf")
        else round(float(min_observed_hours), 3),
        "n_violations": len(violations),
        "violations": violations,
    }


def compute_exposure_matrix(
    assigned_df: pd.DataFrame,
    linkage_weights: np.ndarray,
) -> tuple[pd.DataFrame, dict[str, float]]:
    """Compute cross-arm interference / spillover exposure matrix E_{g,a} = sum_{h != g} W_{gh} 1{Z_h = a}.

    Args:
        assigned_df: DataFrame with 'cluster_id', 'stratum_id', 'arm' aligned with rows/cols of linkage_weights.
        linkage_weights: G x G non-negative economic linkage matrix (beneficial-owner overlap,
            shared dealer desk, or cross-asset return correlation). Diagonal is zeroed and
            rows with positive sum are normalized to sum to 1 (or retained if already sub-stochastic).
    """
    G = len(assigned_df)
    W = np.asarray(linkage_weights, dtype=float).copy()
    if W.shape != (G, G):
        raise RandomizationError(f"linkage_weights shape {W.shape} != ({G}, {G}).")
    if np.any(W < -1e-12):
        raise RandomizationError("linkage_weights must be non-negative.")

    np.fill_diagonal(W, 0.0)
    row_sums = W.sum(axis=1, keepdims=True)
    # Normalize rows whose sum exceeds 1; preserve sub-stochastic rows so isolated clusters have 0 exposure
    scale = np.where(row_sums > 1.0, row_sums, 1.0)
    W_norm = W / scale

    arms = assigned_df["arm"].to_numpy()
    exp_df = pd.DataFrame({"cluster_id": assigned_df["cluster_id"].to_numpy()})
    for arm in ARMS:
        ind = (arms == arm).astype(float)
        exp_df[f"exposure_{arm.replace('-', '_')}"] = W_norm @ ind

    treated_ind = (arms != "C").astype(float)
    targeted_ind = np.isin(arms, ["T-A", "T-C"]).astype(float)
    exp_df["exposure_any_treated"] = W_norm @ treated_ind
    exp_df["exposure_targeted"] = W_norm @ targeted_ind
    exp_df["total_neighbor_weight"] = W_norm.sum(axis=1)

    # Compute collinearity / identifiability VIF of exposure_any_treated given arm + stratum FEs
    y_e = exp_df["exposure_any_treated"].to_numpy()
    if np.std(y_e) < 1e-12:
        r2_exposure = 0.0
        vif_exposure = 1.0
    else:
        design_cols = [np.ones(G)]
        for arm in ARMS[1:]:
            design_cols.append((arms == arm).astype(float))
        strata = assigned_df["stratum_id"].to_numpy()
        unique_s = np.unique(strata)
        for s in unique_s[1:]:
            design_cols.append((strata == s).astype(float))
        X_des = np.column_stack(design_cols)
        beta, *_ = np.linalg.lstsq(X_des, y_e, rcond=None)
        resid = y_e - X_des @ beta
        tss = float(np.sum((y_e - np.mean(y_e)) ** 2))
        rss = float(np.sum(resid**2))
        r2_exposure = max(0.0, min(0.9999, 1.0 - rss / tss)) if tss > 1e-12 else 0.0
        vif_exposure = float(1.0 / max(1.0 - r2_exposure, 1e-6))

    diagnostics = {
        "mean_treated_exposure": round(float(np.mean(y_e)), 4),
        "sd_treated_exposure": round(float(np.std(y_e, ddof=1)), 4) if G > 1 else 0.0,
        "exposure_r2_on_arm_and_strata": round(r2_exposure, 4),
        "exposure_vif": round(vif_exposure, 4),
    }
    return exp_df, diagnostics
