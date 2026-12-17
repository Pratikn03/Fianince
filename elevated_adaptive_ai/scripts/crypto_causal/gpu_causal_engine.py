#!/usr/bin/env python3
"""
Reusable PyTorch MPS GPU-Accelerated Econometric & Bootstrap Engine.

Implements:
1. MPS GPU-accelerated Two-Way Fixed Effects (TWFE) alternating projections
   and vectorized Wild Cluster Bootstrap (B = 1,000) for Romano-Wolf
   stepdown FWER + Benjamini-Hochberg FDR, with CPU float64 parity verification.
2. Strictly zero-leakage pre-shock wallet EMA memory bucketing
   (Fast_Momentum, Slow_EMA, Contrarian_Reversal, Infrequent) plus
   post-shock Sybil/relabeling detection (is_new_post_shock_wallet).
3. 1-minute [minute_ts, market] panel construction with ADF & KPSS
   stationarity tests and summary statistics on x_bps.
4. Three theoretical tests:
   - Test A: Awakening / Non-identifiability (|x_bps| & persistence shift vs
     anchor return spectrum variance ratio & lag-1 autocorrelation).
   - Test B: Signed lagged flow regression (Prop 3.6(iii) vs Thm 6.9(ii)).
   - Test C: Slow-EMA reactivation & Sybil relabeling DiD.
"""

from __future__ import annotations

import argparse
import time
import warnings
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import pandas as pd
import torch
from scipy import stats
from statsmodels.tsa.stattools import adfuller, kpss


def get_mps_device() -> torch.device:
    """Verify MPS availability and return the MPS torch.device."""
    if not torch.backends.mps.is_available():
        raise RuntimeError(
            "PyTorch MPS backend is not available. "
            "This engine requires Apple Silicon MPS acceleration."
        )
    return torch.device("mps")


# ---------------------------------------------------------------------------
# 1. MPS GPU-Accelerated TWFE Demeaning, Cluster-Robust OLS, & Romano-Wolf
# ---------------------------------------------------------------------------

def twfe_demean_mps(
    Z: torch.Tensor,
    fe1_idx: torch.Tensor,
    fe2_idx: torch.Tensor,
    n_fe1: int,
    n_fe2: int,
    max_iter: int = 100,
    tol: float = 1e-6,
) -> torch.Tensor:
    """
    Vectorized two-way fixed effects alternating projections on MPS GPU.
    Demeans all columns of Z [N, K] simultaneously by fe1 and fe2.
    """
    Z_dm = Z.clone()
    counts1 = torch.zeros(n_fe1, device=Z.device, dtype=Z.dtype)
    counts1.index_add_(0, fe1_idx, torch.ones(Z.shape[0], device=Z.device, dtype=Z.dtype))
    counts1 = counts1.clamp(min=1.0).unsqueeze(1)

    counts2 = torch.zeros(n_fe2, device=Z.device, dtype=Z.dtype)
    counts2.index_add_(0, fe2_idx, torch.ones(Z.shape[0], device=Z.device, dtype=Z.dtype))
    counts2 = counts2.clamp(min=1.0).unsqueeze(1)

    sums1 = torch.zeros((n_fe1, Z.shape[1]), device=Z.device, dtype=Z.dtype)
    sums2 = torch.zeros((n_fe2, Z.shape[1]), device=Z.device, dtype=Z.dtype)

    for _ in range(max_iter):
        prev = Z_dm.clone()
        sums1.zero_()
        sums1.index_add_(0, fe1_idx, Z_dm)
        Z_dm = Z_dm - (sums1 / counts1)[fe1_idx]

        sums2.zero_()
        sums2.index_add_(0, fe2_idx, Z_dm)
        Z_dm = Z_dm - (sums2 / counts2)[fe2_idx]

        if torch.max(torch.abs(Z_dm - prev)).item() < tol:
            break
    return Z_dm


def twfe_demean_cpu_f64(
    Z: np.ndarray,
    fe1_idx: np.ndarray,
    fe2_idx: np.ndarray,
    n_fe1: int,
    n_fe2: int,
    max_iter: int = 200,
    tol: float = 1e-11,
) -> np.ndarray:
    """Reference CPU float64 two-way fixed effects alternating projections."""
    Z_dm = Z.astype(np.float64, copy=True)
    counts1 = np.bincount(fe1_idx, minlength=n_fe1).astype(np.float64).clip(min=1.0)[:, None]
    counts2 = np.bincount(fe2_idx, minlength=n_fe2).astype(np.float64).clip(min=1.0)[:, None]

    for _ in range(max_iter):
        prev = Z_dm.copy()
        sums1 = np.zeros((n_fe1, Z_dm.shape[1]), dtype=np.float64)
        np.add.at(sums1, fe1_idx, Z_dm)
        Z_dm -= (sums1 / counts1)[fe1_idx]

        sums2 = np.zeros((n_fe2, Z_dm.shape[1]), dtype=np.float64)
        np.add.at(sums2, fe2_idx, Z_dm)
        Z_dm -= (sums2 / counts2)[fe2_idx]

        if np.max(np.abs(Z_dm - prev)) < tol:
            break
    return Z_dm


def _solve_standardized_ols_mps(
    X_dm: torch.Tensor,
    y_dm: torch.Tensor,
    ridge: float = 1e-8,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    Standardize columns of X_dm and y_dm to unit std before solving (X'X)^{-1} X'y
    on MPS float32 to preserve numerical precision, then unscale beta and residuals.
    Returns: (beta, resid, XtX_inv_unscaled, col_scales)
    """
    x_scale = torch.sqrt(torch.mean(X_dm * X_dm, dim=0)).clamp(min=1e-8)
    y_scale = torch.sqrt(torch.mean(y_dm * y_dm)).clamp(min=1e-8)

    Xs = X_dm / x_scale.unsqueeze(0)
    ys = y_dm / y_scale

    XtX = Xs.T @ Xs
    if ridge > 0:
        XtX = XtX + ridge * torch.eye(XtX.shape[0], device=XtX.device, dtype=XtX.dtype)
    Xty = Xs.T @ ys

    beta_s = torch.linalg.solve(XtX, Xty.unsqueeze(1)).squeeze(1)
    XtX_inv_s = torch.linalg.solve(XtX, torch.eye(XtX.shape[0], device=XtX.device, dtype=XtX.dtype))

    beta = beta_s * (y_scale / x_scale)
    resid = y_dm - X_dm @ beta

    scale_outer = torch.outer(x_scale, x_scale)
    XtX_inv = XtX_inv_s / scale_outer
    return beta, resid, XtX_inv, x_scale


@dataclass
class OLSResult:
    beta: np.ndarray
    se_cluster: np.ndarray
    t_stats: np.ndarray
    p_values: np.ndarray
    resid: np.ndarray
    n_obs: int
    n_clusters: int
    df_resid: int


def fit_twfe_cluster_mps(
    y: np.ndarray,
    X: np.ndarray,
    fe1_idx: np.ndarray,
    fe2_idx: np.ndarray,
    cluster_idx: np.ndarray,
    n_fe1: int,
    n_fe2: int,
    n_clusters: int,
    device: Optional[torch.device] = None,
) -> Tuple[OLSResult, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    Fit TWFE OLS with cluster-robust sandwich SEs on MPS GPU.
    Returns (OLSResult, X_dm_mps, y_dm_mps, resid_mps, XtX_inv_mps).
    """
    if device is None:
        device = get_mps_device()

    N, P = X.shape
    y_t = torch.tensor(np.ascontiguousarray(y, dtype=np.float32), device=device).reshape(-1, 1)
    X_t = torch.tensor(np.ascontiguousarray(X, dtype=np.float32), device=device)
    fe1_t = torch.tensor(np.ascontiguousarray(fe1_idx, dtype=np.int64), device=device)
    fe2_t = torch.tensor(np.ascontiguousarray(fe2_idx, dtype=np.int64), device=device)
    cl_t = torch.tensor(np.ascontiguousarray(cluster_idx, dtype=np.int64), device=device)

    # Center overall before alternating projections to keep float32 well-conditioned
    Z = torch.cat([y_t, X_t], dim=1)
    Z = Z - Z.mean(dim=0, keepdim=True)
    Z_dm = twfe_demean_mps(Z, fe1_t, fe2_t, n_fe1, n_fe2)

    y_dm = Z_dm[:, 0]
    X_dm = Z_dm[:, 1:]

    beta, resid, XtX_inv, _ = _solve_standardized_ols_mps(X_dm, y_dm)

    # Cluster-robust sandwich variance:
    # V = adj * XtX_inv @ (sum_c s_c s_c') @ XtX_inv
    scores = X_dm * resid.unsqueeze(1)  # [N, P]
    cl_scores = torch.zeros((n_clusters, P), device=device, dtype=torch.float32)
    cl_scores.index_add_(0, cl_t, scores)
    meat = cl_scores.T @ cl_scores  # [P, P]

    eff_fe = max(1, (n_fe1 - 1) + (n_fe2 - 1))
    df_resid = max(1, N - P - eff_fe)
    c_adj = (n_clusters / max(1, n_clusters - 1)) * ((N - 1) / df_resid)
    V = c_adj * (XtX_inv @ meat @ XtX_inv)
    se = torch.sqrt(torch.diag(V).clamp(min=1e-24))
    t_stat = beta / se

    t_np = t_stat.detach().cpu().numpy().astype(np.float64)
    p_np = 2.0 * stats.t.sf(np.abs(t_np), df=max(1, n_clusters - 1))

    res = OLSResult(
        beta=beta.detach().cpu().numpy().astype(np.float64),
        se_cluster=se.detach().cpu().numpy().astype(np.float64),
        t_stats=t_np,
        p_values=p_np,
        resid=resid.detach().cpu().numpy().astype(np.float64),
        n_obs=N,
        n_clusters=n_clusters,
        df_resid=df_resid,
    )
    return res, X_dm, y_dm, resid, XtX_inv


def fit_twfe_cluster_cpu_f64(
    y: np.ndarray,
    X: np.ndarray,
    fe1_idx: np.ndarray,
    fe2_idx: np.ndarray,
    cluster_idx: np.ndarray,
    n_fe1: int,
    n_fe2: int,
    n_clusters: int,
) -> OLSResult:
    """Reference CPU float64 TWFE OLS with cluster-robust sandwich SEs."""
    N, P = X.shape
    Z = np.column_stack([y.astype(np.float64), X.astype(np.float64)])
    Z -= Z.mean(axis=0, keepdims=True)
    Z_dm = twfe_demean_cpu_f64(Z, fe1_idx, fe2_idx, n_fe1, n_fe2)

    y_dm = Z_dm[:, 0]
    X_dm = Z_dm[:, 1:]

    XtX = X_dm.T @ X_dm + 1e-12 * np.eye(P, dtype=np.float64)
    Xty = X_dm.T @ y_dm
    beta = np.linalg.solve(XtX, Xty)
    XtX_inv = np.linalg.inv(XtX)
    resid = y_dm - X_dm @ beta

    scores = X_dm * resid[:, None]
    cl_scores = np.zeros((n_clusters, P), dtype=np.float64)
    np.add.at(cl_scores, cluster_idx, scores)
    meat = cl_scores.T @ cl_scores

    eff_fe = max(1, (n_fe1 - 1) + (n_fe2 - 1))
    df_resid = max(1, N - P - eff_fe)
    c_adj = (n_clusters / max(1, n_clusters - 1)) * ((N - 1) / df_resid)
    V = c_adj * (XtX_inv @ meat @ XtX_inv)
    se = np.sqrt(np.clip(np.diag(V), 1e-24, None))
    t_stat = beta / se
    p_np = 2.0 * stats.t.sf(np.abs(t_stat), df=max(1, n_clusters - 1))

    return OLSResult(
        beta=beta,
        se_cluster=se,
        t_stats=t_stat,
        p_values=p_np,
        resid=resid,
        n_obs=N,
        n_clusters=n_clusters,
        df_resid=df_resid,
    )


def verify_cpu_gpu_parity(
    y: np.ndarray,
    X: np.ndarray,
    fe1_idx: np.ndarray,
    fe2_idx: np.ndarray,
    cluster_idx: np.ndarray,
    n_fe1: int,
    n_fe2: int,
    n_clusters: int,
    tol: float = 1e-3,
) -> Dict[str, float]:
    """
    Compare CPU float64 OLS/t-stats against MPS float32 and assert max_abs_diff < tol.
    """
    cpu_res = fit_twfe_cluster_cpu_f64(
        y, X, fe1_idx, fe2_idx, cluster_idx, n_fe1, n_fe2, n_clusters
    )
    mps_res, _, _, _, _ = fit_twfe_cluster_mps(
        y, X, fe1_idx, fe2_idx, cluster_idx, n_fe1, n_fe2, n_clusters
    )

    beta_diff = float(np.max(np.abs(cpu_res.beta - mps_res.beta)))
    se_diff = float(np.max(np.abs(cpu_res.se_cluster - mps_res.se_cluster)))
    t_diff = float(np.max(np.abs(cpu_res.t_stats - mps_res.t_stats)))
    max_diff = max(beta_diff, se_diff, t_diff)

    if max_diff >= tol:
        raise AssertionError(
            f"CPU float64 vs MPS float32 parity check failed: "
            f"max_diff={max_diff:.6e} >= tol={tol:.6e} "
            f"(beta_diff={beta_diff:.6e}, se_diff={se_diff:.6e}, t_diff={t_diff:.6e})"
        )

    return {
        "beta_max_abs_diff": beta_diff,
        "se_max_abs_diff": se_diff,
        "t_max_abs_diff": t_diff,
        "max_abs_diff": max_diff,
    }


def bh_fdr_qvalues(p_values: np.ndarray) -> np.ndarray:
    """Compute Benjamini-Hochberg FDR q-values."""
    p = np.asarray(p_values, dtype=np.float64)
    m = len(p)
    if m == 0:
        return p
    order = np.argsort(p)
    ranked = p[order]
    q_ranked = ranked * m / np.arange(1, m + 1, dtype=np.float64)
    q_ranked = np.minimum.accumulate(q_ranked[::-1])[::-1]
    q_ranked = np.clip(q_ranked, 0.0, 1.0)
    q = np.empty_like(p)
    q[order] = q_ranked
    return q


def romano_wolf_cluster_bootstrap_mps(
    X_dm_list: List[torch.Tensor],
    resid_list: List[torch.Tensor],
    XtX_inv_list: List[torch.Tensor],
    cluster_idx: np.ndarray,
    n_clusters: int,
    n_fe1: int,
    n_fe2: int,
    obs_t_stats: np.ndarray,
    target_col: int = 0,
    B: int = 1000,
    seed: int = 42,
    device: Optional[torch.device] = None,
) -> Tuple[np.ndarray, float]:
    """
    Vectorized Wild Cluster Bootstrap (Rademacher weights) on MPS GPU for
    Romano-Wolf stepdown FWER p-values across M hypotheses simultaneously.

    Uses a shared [C, B] Rademacher weight matrix across all M hypotheses
    to preserve cross-hypothesis dependence, and recomputes the exact
    cluster-robust sandwich SE for every bootstrap draw b = 1..B.

    Returns (rw_pvalues, elapsed_seconds).
    """
    if device is None:
        device = get_mps_device()

    t0 = time.perf_counter()
    M = len(X_dm_list)
    cl_t = torch.tensor(np.ascontiguousarray(cluster_idx, dtype=np.int64), device=device)

    gen = torch.Generator(device="cpu")
    gen.manual_seed(seed)
    W_cpu = (torch.randint(0, 2, (n_clusters, B), generator=gen, dtype=torch.int8) * 2 - 1).to(
        torch.float32
    )
    W = W_cpu.to(device)  # [C, B]

    T_boot = torch.empty((B, M), device=device, dtype=torch.float32)

    for m in range(M):
        X_dm = X_dm_list[m]
        resid = resid_list[m]
        XtX_inv = XtX_inv_list[m]
        N, P = X_dm.shape

        scores = X_dm * resid.unsqueeze(1)
        A = torch.zeros((n_clusters, P), device=device, dtype=torch.float32)
        A.index_add_(0, cl_t, scores)

        XX = X_dm.unsqueeze(2) * X_dm.unsqueeze(1)  # [N, P, P]
        G = torch.zeros((n_clusters, P, P), device=device, dtype=torch.float32)
        G.index_add_(0, cl_t, XX)

        delta_beta = XtX_inv @ (A.T @ W)  # [P, B]

        q0 = XtX_inv[target_col, :]  # [P]
        a_proj = A @ q0  # [C]
        g_proj = torch.einsum("p,cpq->cq", q0, G)  # [C, P]

        s_boot = W * a_proj.unsqueeze(1) - g_proj @ delta_beta  # [C, B]

        eff_fe = max(1, (n_fe1 - 1) + (n_fe2 - 1))
        df_resid = max(1, N - P - eff_fe)
        c_adj = (n_clusters / max(1, n_clusters - 1)) * ((N - 1) / df_resid)

        var_boot = c_adj * torch.sum(s_boot * s_boot, dim=0)  # [B]
        se_boot = torch.sqrt(var_boot.clamp(min=1e-24))

        T_boot[:, m] = torch.abs(delta_beta[target_col, :]) / se_boot

    if device.type == "mps":
        torch.mps.synchronize()
    elapsed = time.perf_counter() - t0

    T_boot_np = T_boot.detach().cpu().numpy().astype(np.float64)
    abs_obs = np.abs(np.asarray(obs_t_stats, dtype=np.float64))

    order = np.argsort(-abs_obs)
    rw_sorted = np.zeros(M, dtype=np.float64)
    running_max = 0.0
    for s in range(M):
        rem_idx = order[s:]
        max_boot = np.max(T_boot_np[:, rem_idx], axis=1)
        p_raw = (1.0 + np.sum(max_boot >= abs_obs[order[s]])) / (B + 1.0)
        running_max = max(running_max, p_raw)
        rw_sorted[s] = min(1.0, running_max)

    rw_pvals = np.empty(M, dtype=np.float64)
    rw_pvals[order] = rw_sorted
    return rw_pvals, elapsed


# ---------------------------------------------------------------------------
# 2. Pre-Shock Wallet EMA Memory Bucketing (Zero Leakage)
# ---------------------------------------------------------------------------

def _normalize_side(side_series: pd.Series) -> np.ndarray:
    """Map buy/sell strings or +/-1 numeric sides to +1.0 / -1.0."""
    if pd.api.types.is_numeric_dtype(side_series):
        vals = side_series.to_numpy(dtype=np.float64)
        return np.where(vals >= 0, 1.0, -1.0)
    s = side_series.astype(str).str.strip().str.lower()
    is_buy = s.isin(["buy", "b", "long", "1", "+1", "bid"])
    return np.where(is_buy, 1.0, -1.0)


def fit_pre_shock_wallet_buckets(
    trades: pd.DataFrame,
    shock_ts: Any,
    min_trades_for_bucket: int = 5,
    fast_span_min: int = 5,
    slow_span_min: int = 30,
) -> Tuple[pd.DataFrame, pd.DataFrame]:
    """
    Strictly filter trades to timestamp_utc < shock_ts to fit per-wallet:
      - rho_order_w: lag-1 signed order autocorrelation
      - r_ema_fast_w: correlation of signed order with 5-min trailing anchor return EMA
      - r_ema_slow_w: correlation of signed order with 30-min trailing anchor return EMA
      - wallet_bucket: Fast_Momentum, Slow_EMA, Contrarian_Reversal, Infrequent

    Also flags `is_new_post_shock_wallet` (wallets with 0 pre-shock trades
    appearing at >= shock_ts) on the returned annotated trades DataFrame.
    """
    df = trades.copy()
    df["timestamp_utc"] = pd.to_datetime(df["timestamp_utc"], utc=True)
    shock_dt = pd.to_datetime(shock_ts, utc=True)

    df["signed_side"] = _normalize_side(df["side"])
    df["minute_ts"] = df["timestamp_utc"].dt.floor("1min")

    pre = df[df["timestamp_utc"] < shock_dt].copy()
    if len(pre) == 0:
        raise ValueError("No pre-shock trades found strictly before shock_ts.")
    assert pre["timestamp_utc"].max() < shock_dt, "Pre-shock filter leakage detected!"

    pre_sorted = pre.sort_values(["market", "timestamp_utc"])
    anchor_1m = (
        pre_sorted.groupby(["market", "minute_ts"], as_index=False)["oracle_or_ref_price"]
        .last()
        .sort_values(["market", "minute_ts"])
    )
    anchor_1m["log_f"] = np.log(anchor_1m["oracle_or_ref_price"].astype(np.float64))
    anchor_1m["ret_1m"] = anchor_1m.groupby("market")["log_f"].diff().fillna(0.0)

    anchor_1m["ema_fast"] = (
        anchor_1m.groupby("market")["ret_1m"]
        .transform(lambda s: s.ewm(span=fast_span_min, adjust=False).mean().shift(1))
        .fillna(0.0)
    )
    anchor_1m["ema_slow"] = (
        anchor_1m.groupby("market")["ret_1m"]
        .transform(lambda s: s.ewm(span=slow_span_min, adjust=False).mean().shift(1))
        .fillna(0.0)
    )

    pre_merged = pre_sorted.merge(
        anchor_1m[["market", "minute_ts", "ema_fast", "ema_slow"]],
        on=["market", "minute_ts"],
        how="left",
    )
    pre_merged["ema_fast"] = pre_merged["ema_fast"].fillna(0.0)
    pre_merged["ema_slow"] = pre_merged["ema_slow"].fillna(0.0)

    pre_merged = pre_merged.sort_values(["wallet_id", "timestamp_utc"])
    wallet_rows: List[Dict[str, Any]] = []

    for wid, grp in pre_merged.groupby("wallet_id", sort=False):
        n_tr = len(grp)
        s = grp["signed_side"].to_numpy(dtype=np.float64)
        ef = grp["ema_fast"].to_numpy(dtype=np.float64)
        es = grp["ema_slow"].to_numpy(dtype=np.float64)

        if n_tr >= 3 and np.std(s[:-1]) > 1e-12 and np.std(s[1:]) > 1e-12:
            rho_order = float(np.corrcoef(s[:-1], s[1:])[0, 1])
        else:
            rho_order = 0.0

        if n_tr >= min_trades_for_bucket and np.std(s) > 1e-12:
            r_fast = float(np.corrcoef(s, ef)[0, 1]) if np.std(ef) > 1e-12 else 0.0
            r_slow = float(np.corrcoef(s, es)[0, 1]) if np.std(es) > 1e-12 else 0.0
        else:
            r_fast = 0.0
            r_slow = 0.0

        if n_tr < min_trades_for_bucket:
            bucket = "Infrequent"
        elif 0.5 * (r_fast + r_slow) < -0.05:
            bucket = "Contrarian_Reversal"
        elif r_slow > r_fast and r_slow > 0.02:
            bucket = "Slow_EMA"
        elif r_fast >= 0.02 or rho_order > 0.05:
            bucket = "Fast_Momentum"
        elif rho_order < -0.05:
            bucket = "Contrarian_Reversal"
        else:
            bucket = "Infrequent"

        wallet_rows.append(
            {
                "wallet_id": wid,
                "n_trades_pre": n_tr,
                "rho_order_w": rho_order,
                "r_ema_fast_w": r_fast,
                "r_ema_slow_w": r_slow,
                "wallet_bucket": bucket,
            }
        )

    wallet_stats = pd.DataFrame(wallet_rows)
    pre_wallets = set(wallet_stats["wallet_id"].tolist())

    df["is_new_post_shock_wallet"] = (df["timestamp_utc"] >= shock_dt) & (
        ~df["wallet_id"].isin(pre_wallets)
    )

    df = df.merge(
        wallet_stats[["wallet_id", "wallet_bucket"]],
        on="wallet_id",
        how="left",
    )
    df.loc[df["is_new_post_shock_wallet"], "wallet_bucket"] = "New_Post_Shock"
    df["wallet_bucket"] = df["wallet_bucket"].fillna("Infrequent")

    return df, wallet_stats


# ---------------------------------------------------------------------------
# 3. 1-Minute Panel Construction & Stationarity Checks
# ---------------------------------------------------------------------------

def build_minute_panel(
    annotated_trades: pd.DataFrame,
    shock_ts: Any,
    treated_markets: Optional[Sequence[str]] = None,
) -> pd.DataFrame:
    """
    Aggregate trade-level annotated DataFrame to [minute_ts, market] panel with:
      x_bps = (ln(exec_price) - ln(oracle_or_ref_price)) * 10000
      abs_x_bps, signed_flow_usd, fast_flow_usd, slow_flow_usd,
      new_wallet_flow_share, slow_flow_share, active_slow_wallets, active_new_wallets.
    """
    df = annotated_trades.copy()
    df["timestamp_utc"] = pd.to_datetime(df["timestamp_utc"], utc=True)
    shock_dt = pd.to_datetime(shock_ts, utc=True)
    df["minute_ts"] = df["timestamp_utc"].dt.floor("1min")

    df["x_bps_trade"] = (
        np.log(df["exec_price"].astype(np.float64))
        - np.log(df["oracle_or_ref_price"].astype(np.float64))
    ) * 1e4
    df["abs_size_usd"] = df["size_usd"].astype(np.float64).abs()
    df["signed_flow_trade"] = df["signed_side"].astype(np.float64) * df["abs_size_usd"]
    df["wx_trade"] = df["x_bps_trade"] * df["abs_size_usd"]

    df["fast_flow_trade"] = np.where(
        df["wallet_bucket"] == "Fast_Momentum", df["signed_flow_trade"], 0.0
    )
    df["slow_flow_trade"] = np.where(
        df["wallet_bucket"] == "Slow_EMA", df["signed_flow_trade"], 0.0
    )
    df["slow_vol_trade"] = np.where(
        df["wallet_bucket"] == "Slow_EMA", df["abs_size_usd"], 0.0
    )
    df["new_vol_trade"] = np.where(
        df["is_new_post_shock_wallet"], df["abs_size_usd"], 0.0
    )
    df["slow_wid"] = np.where(df["wallet_bucket"] == "Slow_EMA", df["wallet_id"], None)
    df["new_wid"] = np.where(df["is_new_post_shock_wallet"], df["wallet_id"], None)

    grouped = df.groupby(["minute_ts", "market"], as_index=False).agg(
        total_volume_usd=("abs_size_usd", "sum"),
        wx_sum=("wx_trade", "sum"),
        signed_flow_usd=("signed_flow_trade", "sum"),
        fast_flow_usd=("fast_flow_trade", "sum"),
        slow_flow_usd=("slow_flow_trade", "sum"),
        slow_vol_usd=("slow_vol_trade", "sum"),
        new_vol_usd=("new_vol_trade", "sum"),
        oracle_or_ref_price=("oracle_or_ref_price", "last"),
        active_slow_wallets=("slow_wid", "nunique"),
        active_new_wallets=("new_wid", "nunique"),
        n_trades=("wallet_id", "count"),
    )

    vol = grouped["total_volume_usd"].replace(0.0, np.nan)
    grouped["x_bps"] = (grouped["wx_sum"] / vol).fillna(0.0)
    grouped["abs_x_bps"] = grouped["x_bps"].abs()
    grouped["new_wallet_flow_share"] = (grouped["new_vol_usd"] / vol).fillna(0.0)
    grouped["slow_flow_share"] = (grouped["slow_vol_usd"] / vol).fillna(0.0)

    grouped = grouped.sort_values(["market", "minute_ts"]).reset_index(drop=True)
    grouped["log_f"] = np.log(grouped["oracle_or_ref_price"].astype(np.float64))
    grouped["r_anchor_bps"] = (
        grouped.groupby("market")["log_f"].diff().fillna(0.0) * 1e4
    )

    grouped["post"] = (grouped["minute_ts"] >= shock_dt).astype(np.float64)
    if treated_markets is not None:
        t_set = set(treated_markets)
        grouped["treated"] = grouped["market"].isin(t_set).astype(np.float64)
    else:
        grouped["treated"] = 1.0
    grouped["did"] = grouped["post"] * grouped["treated"]

    grouped["day"] = grouped["minute_ts"].dt.strftime("%Y-%m-%d")
    grouped["market_day"] = grouped["market"].astype(str) + "_" + grouped["day"]
    grouped["hour_of_day"] = grouped["minute_ts"].dt.hour
    grouped["minute_of_day"] = grouped["minute_ts"].dt.hour * 60 + grouped["minute_ts"].dt.minute
    grouped["date_hour_block"] = grouped["minute_ts"].dt.strftime("%Y-%m-%d_%H")

    return grouped.drop(columns=["wx_sum", "slow_vol_usd", "new_vol_usd", "log_f"])


def check_stationarity_and_summary(panel: pd.DataFrame) -> Dict[str, Any]:
    """
    Run ADF and KPSS stationarity tests on x_bps and compute summary stats
    (mean, sd, p10, p90) pooled and per market.
    """
    x = panel["x_bps"].dropna().to_numpy(dtype=np.float64)
    summary = {
        "n_obs": int(len(x)),
        "mean": float(np.mean(x)),
        "sd": float(np.std(x, ddof=1)) if len(x) > 1 else 0.0,
        "p10": float(np.percentile(x, 10)),
        "p90": float(np.percentile(x, 90)),
    }

    per_market: Dict[str, Any] = {}
    for mkt, grp in panel.groupby("market"):
        xm = grp.sort_values("minute_ts")["x_bps"].dropna().to_numpy(dtype=np.float64)
        if len(xm) >= 20 and np.std(xm) > 1e-12:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                adf_stat, adf_p, _, _, _, _ = adfuller(xm, autolag="AIC")
                kpss_stat, kpss_p, _, _ = kpss(xm, regression="c", nlags="auto")
            per_market[str(mkt)] = {
                "n_obs": int(len(xm)),
                "mean": float(np.mean(xm)),
                "sd": float(np.std(xm, ddof=1)),
                "p10": float(np.percentile(xm, 10)),
                "p90": float(np.percentile(xm, 90)),
                "adf_stat": float(adf_stat),
                "adf_pvalue": float(adf_p),
                "kpss_stat": float(kpss_stat),
                "kpss_pvalue": float(kpss_p),
            }
        else:
            per_market[str(mkt)] = {"n_obs": int(len(xm)), "note": "insufficient_variation"}

    return {"pooled": summary, "per_market": per_market}


# ---------------------------------------------------------------------------
# 4. TWFE DiD + Placebo + BH FDR + Romano-Wolf + Three Theoretical Tests
# ---------------------------------------------------------------------------

def _encode_fe_and_clusters(
    df: pd.DataFrame,
    fe1_col: str = "market_day",
    fe2_col: str = "hour_of_day",
    cluster_col: str = "date_hour_block",
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, int, int, int]:
    fe1_idx, fe1_uniques = pd.factorize(df[fe1_col], sort=True)
    fe2_idx, fe2_uniques = pd.factorize(df[fe2_col], sort=True)
    cl_idx, cl_uniques = pd.factorize(df[cluster_col], sort=True)
    return (
        fe1_idx.astype(np.int64),
        fe2_idx.astype(np.int64),
        cl_idx.astype(np.int64),
        len(fe1_uniques),
        len(fe2_uniques),
        len(cl_uniques),
    )


def _variance_ratio(ret: np.ndarray, q: int) -> float:
    """Lo-MacKinlay variance ratio VR(q) = Var(sum_{j=0}^{q-1} r_{t+j}) / (q * Var(r_t))."""
    if len(ret) < q + 5:
        return np.nan
    v1 = np.var(ret, ddof=1)
    if v1 <= 1e-18:
        return np.nan
    rq = np.convolve(ret, np.ones(q, dtype=np.float64), mode="valid")
    vq = np.var(rq, ddof=1)
    return float(vq / (q * v1))


def _lag1_autocorr(x: np.ndarray) -> float:
    if len(x) < 5 or np.std(x[:-1]) < 1e-12 or np.std(x[1:]) < 1e-12:
        return np.nan
    return float(np.corrcoef(x[:-1], x[1:])[0, 1])


def run_full_causal_suite(
    panel: pd.DataFrame,
    shock_ts: Any,
    B: int = 1000,
    fe1_col: str = "market_day",
    fe2_col: str = "hour_of_day",
    cluster_col: str = "date_hour_block",
    seed: int = 42,
    run_parity_check: bool = True,
) -> Dict[str, Any]:
    """
    Run the full econometric suite on MPS GPU:
      - Stationarity & summary stats
      - Test A: Awakening / Non-identifiability (abs_x_bps DiD + x_bps persistence vs return spectrum)
      - Test B: Signed lagged flow regression (Prop 3.6(iii) vs Thm 6.9(ii))
      - Test C: Slow-EMA reactivation & Sybil relabeling DiD
      - Pre-shock placebo DiD (midpoint of pre-shock window)
      - BH FDR q-values & Romano-Wolf stepdown FWER p-values (B=1,000) across hypothesis family
    """
    device = get_mps_device()
    df = panel.sort_values(["market", "minute_ts"]).reset_index(drop=True).copy()
    shock_dt = pd.to_datetime(shock_ts, utc=True)

    df["x_bps_next"] = df.groupby("market")["x_bps"].shift(-1)
    df["signed_flow_musd"] = df["signed_flow_usd"] / 1e6
    df["did_x_flow"] = df["did"] * df["signed_flow_musd"]

    stationarity = check_stationarity_and_summary(df)

    spectrum: Dict[str, Any] = {}
    for regime, mask in [("pre", df["post"] == 0), ("post", df["post"] == 1)]:
        sub = df[mask]
        vrs_5, vrs_15, ac_r, ac_x = [], [], [], []
        for _, mgrp in sub.groupby("market"):
            r = mgrp["r_anchor_bps"].to_numpy(dtype=np.float64)
            x = mgrp["x_bps"].to_numpy(dtype=np.float64)
            vrs_5.append(_variance_ratio(r, 5))
            vrs_15.append(_variance_ratio(r, 15))
            ac_r.append(_lag1_autocorr(r))
            ac_x.append(_lag1_autocorr(x))
        spectrum[regime] = {
            "vr_5": float(np.nanmean(vrs_5)),
            "vr_15": float(np.nanmean(vrs_15)),
            "ret_lag1_autocorr": float(np.nanmean(ac_r)),
            "x_bps_lag1_persistence_S_hat": float(np.nanmean(ac_x)),
            "mean_abs_x_bps": float(sub["abs_x_bps"].mean()),
        }

    fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl = _encode_fe_and_clusters(
        df, fe1_col=fe1_col, fe2_col=fe2_col, cluster_col=cluster_col
    )
    X_did = df[["did", "r_anchor_bps"]].to_numpy(dtype=np.float64)

    parity_report: Optional[Dict[str, float]] = None
    if run_parity_check:
        parity_report = verify_cpu_gpu_parity(
            df["abs_x_bps"].to_numpy(dtype=np.float64),
            X_did,
            fe1_idx,
            fe2_idx,
            cl_idx,
            n_fe1,
            n_fe2,
            n_cl,
            tol=1e-3,
        )

    hypotheses = [
        ("TestA_abs_x_bps", "abs_x_bps"),
        ("TestC_active_slow_wallets", "active_slow_wallets"),
        ("TestC_slow_flow_share", "slow_flow_share"),
        ("TestC_new_wallet_flow_share", "new_wallet_flow_share"),
    ]

    did_results: Dict[str, Any] = {}
    X_dm_list: List[torch.Tensor] = []
    resid_list: List[torch.Tensor] = []
    XtX_inv_list: List[torch.Tensor] = []
    raw_pvals: List[float] = []
    obs_tstats: List[float] = []

    for h_name, col in hypotheses:
        y_vec = df[col].to_numpy(dtype=np.float64)
        res, X_dm, _, resid, XtX_inv = fit_twfe_cluster_mps(
            y_vec, X_did, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl, device=device
        )
        X_dm_list.append(X_dm)
        resid_list.append(resid)
        XtX_inv_list.append(XtX_inv)
        raw_pvals.append(float(res.p_values[0]))
        obs_tstats.append(float(res.t_stats[0]))
        did_results[h_name] = {
            "coef": float(res.beta[0]),
            "se": float(res.se_cluster[0]),
            "t_stat": float(res.t_stats[0]),
            "p_value": float(res.p_values[0]),
            "n_obs": res.n_obs,
            "n_clusters": res.n_clusters,
        }

    bh_q = bh_fdr_qvalues(np.array(raw_pvals))
    rw_p, rw_elapsed = romano_wolf_cluster_bootstrap_mps(
        X_dm_list,
        resid_list,
        XtX_inv_list,
        cl_idx,
        n_cl,
        n_fe1,
        n_fe2,
        np.array(obs_tstats),
        target_col=0,
        B=B,
        seed=seed,
        device=device,
    )
    for i, (h_name, _) in enumerate(hypotheses):
        did_results[h_name]["bh_q_value"] = float(bh_q[i])
        did_results[h_name]["rw_fwer_p_value"] = float(rw_p[i])

    # Test B: Signed lagged flow regression
    df_b = df.dropna(subset=["x_bps_next"]).reset_index(drop=True)
    fe1_b, fe2_b, cl_b, n_fe1_b, n_fe2_b, n_cl_b = _encode_fe_and_clusters(
        df_b, fe1_col=fe1_col, fe2_col=fe2_col, cluster_col=cluster_col
    )
    X_b = df_b[["signed_flow_musd", "did_x_flow", "r_anchor_bps", "x_bps"]].to_numpy(
        dtype=np.float64
    )
    res_b, _, _, _, _ = fit_twfe_cluster_mps(
        df_b["x_bps_next"].to_numpy(dtype=np.float64),
        X_b,
        fe1_b,
        fe2_b,
        cl_b,
        n_fe1_b,
        n_fe2_b,
        n_cl_b,
        device=device,
    )
    test_b = {
        "delta_signed_flow_musd": {
            "coef": float(res_b.beta[0]),
            "se": float(res_b.se_cluster[0]),
            "t_stat": float(res_b.t_stats[0]),
            "p_value": float(res_b.p_values[0]),
        },
        "delta_post_interaction": {
            "coef": float(res_b.beta[1]),
            "se": float(res_b.se_cluster[1]),
            "t_stat": float(res_b.t_stats[1]),
            "p_value": float(res_b.p_values[1]),
        },
        "phi_r_anchor_bps": {
            "coef": float(res_b.beta[2]),
            "se": float(res_b.se_cluster[2]),
            "t_stat": float(res_b.t_stats[2]),
            "p_value": float(res_b.p_values[2]),
        },
        "rho_x_bps": {
            "coef": float(res_b.beta[3]),
            "se": float(res_b.se_cluster[3]),
            "t_stat": float(res_b.t_stats[3]),
            "p_value": float(res_b.p_values[3]),
        },
        "n_obs": res_b.n_obs,
        "n_clusters": res_b.n_clusters,
    }

    # Pre-shock Placebo DiD at midpoint of pre-shock window
    pre_df = df[df["minute_ts"] < shock_dt].copy()
    placebo_results: Dict[str, Any] = {}
    if len(pre_df) >= 20:
        t_min = pre_df["minute_ts"].min()
        t_max = pre_df["minute_ts"].max()
        placebo_ts = t_min + (t_max - t_min) / 2
        pre_df["placebo_post"] = (pre_df["minute_ts"] >= placebo_ts).astype(np.float64)
        pre_df["placebo_did"] = pre_df["placebo_post"] * pre_df["treated"]
        fe1_p, fe2_p, cl_p, n_fe1_p, n_fe2_p, n_cl_p = _encode_fe_and_clusters(
            pre_df, fe1_col=fe1_col, fe2_col=fe2_col, cluster_col=cluster_col
        )
        X_p = pre_df[["placebo_did", "r_anchor_bps"]].to_numpy(dtype=np.float64)
        for h_name, col in hypotheses:
            res_p, _, _, _, _ = fit_twfe_cluster_mps(
                pre_df[col].to_numpy(dtype=np.float64),
                X_p,
                fe1_p,
                fe2_p,
                cl_p,
                n_fe1_p,
                n_fe2_p,
                n_cl_p,
                device=device,
            )
            placebo_results[h_name] = {
                "coef": float(res_p.beta[0]),
                "se": float(res_p.se_cluster[0]),
                "t_stat": float(res_p.t_stats[0]),
                "p_value": float(res_p.p_values[0]),
                "n_obs": res_p.n_obs,
                "n_clusters": res_p.n_clusters,
            }

    return {
        "mps_available": True,
        "cpu_gpu_parity": parity_report,
        "stationarity": stationarity,
        "test_a_awakening_spectrum": spectrum,
        "did_family": did_results,
        "romano_wolf_B": B,
        "romano_wolf_mps_seconds": float(rw_elapsed),
        "test_b_signed_lagged_flow": test_b,
        "placebo_did": placebo_results,
    }


# ---------------------------------------------------------------------------
# 5. Self-Test (--self-test)
# ---------------------------------------------------------------------------

def _generate_synthetic_trades(seed: int = 123) -> Tuple[pd.DataFrame, pd.Timestamp, List[str]]:
    """
    Generate synthetic high-frequency trades across 4 markets (2 treated, 2 control)
    over 48 hours (24h pre-shock, 24h post-shock) with:
      - Fast_Momentum, Slow_EMA, Contrarian_Reversal, Infrequent wallets
      - Post-shock awakening shift in x_bps on treated markets
      - Post-shock suppression of Slow_EMA reactivation + Sybil new-wallet relabeling
    """
    rng = np.random.default_rng(seed)
    t0 = pd.Timestamp("2026-01-10 12:00:00+00:00")
    shock_ts = pd.Timestamp("2026-01-11 12:00:00+00:00")
    n_mins = 48 * 60
    minutes = pd.date_range(t0, periods=n_mins, freq="1min", tz="UTC")
    markets = ["BTC-PERP", "ETH-PERP", "SOL-PERP", "AVAX-PERP"]
    treated_markets = ["BTC-PERP", "ETH-PERP"]

    oracle_paths: Dict[str, np.ndarray] = {}
    ret_paths: Dict[str, np.ndarray] = {}
    for m in markets:
        r = rng.normal(0.0, 0.0008, size=n_mins)
        ret_paths[m] = r
        oracle_paths[m] = 100.0 * np.exp(np.cumsum(r))

    fast_wallets = [f"w_fast_{i}" for i in range(15)]
    slow_wallets = [f"w_slow_{i}" for i in range(15)]
    contra_wallets = [f"w_contra_{i}" for i in range(10)]
    infreq_wallets = [f"w_infreq_{i}" for i in range(30)]
    sybil_wallets = [f"w_sybil_{i}" for i in range(25)]

    rows: List[Dict[str, Any]] = []
    for m in markets:
        is_treated = m in treated_markets
        r = ret_paths[m]
        ema5 = pd.Series(r).ewm(span=5, adjust=False).mean().shift(1).fillna(0.0).to_numpy()
        ema30 = pd.Series(r).ewm(span=30, adjust=False).mean().shift(1).fillna(0.0).to_numpy()
        F = oracle_paths[m]

        x_prev = 0.0
        for t_idx in range(n_mins):
            ts = minutes[t_idx]
            is_post = ts >= shock_ts
            n_tr = rng.integers(3, 6)
            net_flow = 0.0
            for _ in range(n_tr):
                u = rng.random()
                if is_post and is_treated:
                    if u < 0.30:
                        wid = rng.choice(fast_wallets)
                        s = 1.0 if ema5[t_idx] + rng.normal(0, 0.0003) >= 0 else -1.0
                    elif u < 0.38:
                        wid = rng.choice(slow_wallets)
                        s = 1.0 if ema30[t_idx] + rng.normal(0, 0.0001) >= 0 else -1.0
                    elif u < 0.55:
                        wid = rng.choice(contra_wallets)
                        s = -1.0 if ema5[t_idx] + rng.normal(0, 0.0003) >= 0 else 1.0
                    elif u < 0.85:
                        wid = rng.choice(sybil_wallets)
                        s = 1.0 if ema30[t_idx] + rng.normal(0, 0.0002) >= 0 else -1.0
                    else:
                        wid = rng.choice(infreq_wallets)
                        s = 1.0 if rng.random() > 0.5 else -1.0
                else:
                    if u < 0.30:
                        wid = rng.choice(fast_wallets)
                        s = 1.0 if ema5[t_idx] + rng.normal(0, 0.0003) >= 0 else -1.0
                    elif u < 0.60:
                        wid = rng.choice(slow_wallets)
                        s = 1.0 if ema30[t_idx] + rng.normal(0, 0.0001) >= 0 else -1.0
                    elif u < 0.80:
                        wid = rng.choice(contra_wallets)
                        s = -1.0 if ema5[t_idx] + rng.normal(0, 0.0003) >= 0 else 1.0
                    else:
                        wid = rng.choice(infreq_wallets)
                        s = 1.0 if rng.random() > 0.5 else -1.0

                sz = float(rng.lognormal(mean=8.0, sigma=0.7))
                net_flow += s * sz

                shock_shift = 2.5 if (is_post and is_treated) else 0.0
                flow_coef = 0.02 if not (is_post and is_treated) else -0.01
                x_bps = (
                    0.45 * x_prev
                    + flow_coef * (net_flow / 1e4)
                    + rng.normal(shock_shift * (1 if rng.random() > 0.5 else -1), 1.5)
                )
                exec_p = F[t_idx] * np.exp(x_bps / 1e4)
                rows.append(
                    {
                        "timestamp_utc": ts + pd.Timedelta(seconds=int(rng.integers(0, 59))),
                        "market": m,
                        "side": "buy" if s > 0 else "sell",
                        "size_usd": sz,
                        "wallet_id": wid,
                        "exec_price": exec_p,
                        "oracle_or_ref_price": F[t_idx],
                    }
                )
                x_prev = x_bps

    return pd.DataFrame(rows), shock_ts, treated_markets


def run_self_test() -> None:
    print("=== GPU Causal Engine Self-Test ===")
    device = get_mps_device()
    print(f"MPS available: True | device: {device}")

    trades, shock_ts, treated_markets = _generate_synthetic_trades()
    print(f"Synthetic trades generated: {len(trades):,} rows across {trades['market'].nunique()} markets")

    annotated, wallet_stats = fit_pre_shock_wallet_buckets(trades, shock_ts)
    print("Pre-shock wallet bucket counts:")
    print(wallet_stats["wallet_bucket"].value_counts().to_dict())
    n_new = int(annotated.loc[annotated["is_new_post_shock_wallet"], "wallet_id"].nunique())
    print(f"New post-shock (Sybil/relabeled) wallets flagged: {n_new}")

    panel = build_minute_panel(annotated, shock_ts, treated_markets=treated_markets)
    print(f"1-min panel shape: {panel.shape}")

    results = run_full_causal_suite(panel, shock_ts, B=1000, run_parity_check=True)
    parity = results["cpu_gpu_parity"]
    print(
        f"CPU float64 vs MPS float32 parity: max_abs_diff = {parity['max_abs_diff']:.3e} "
        f"(beta={parity['beta_max_abs_diff']:.3e}, se={parity['se_max_abs_diff']:.3e}, "
        f"t={parity['t_max_abs_diff']:.3e}) [PASS < 1e-3]"
    )
    print(
        f"Romano-Wolf B={results['romano_wolf_B']} on MPS completed in "
        f"{results['romano_wolf_mps_seconds']:.4f} s"
    )
    print("Pooled x_bps summary:", results["stationarity"]["pooled"])
    print("DiD Family Results (coef, cluster SE, raw p, BH q, RW FWER p):")
    for k, v in results["did_family"].items():
        print(
            f"  {k}: coef={v['coef']:.4f}, se={v['se']:.4f}, "
            f"p={v['p_value']:.4f}, bh_q={v['bh_q_value']:.4f}, rw_p={v['rw_fwer_p_value']:.4f}"
        )
    print("Test B (Signed Lagged Flow):", results["test_b_signed_lagged_flow"])
    print("Self-test PASSED.")


def main() -> None:
    parser = argparse.ArgumentParser(description="MPS GPU-Accelerated Causal Econometric Engine")
    parser.add_argument("--self-test", action="store_true", help="Run MPS GPU & parity self-test")
    args = parser.parse_args()
    if args.self_test:
        run_self_test()
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
