#!/usr/bin/env python3
"""
Frontier 3: Structural Estimation of M_t and Lambda_ret(M_t) on Account-Tagged Data.

Implements and validates:
  1. Two-Stage Structural Whittle-GMM / Kalman-Filter Estimator on real public
     account-tagged GMX v2 data (gmx_v2_1m_panel.csv.gz + gmx_v2_trades.csv.gz):
     - Stage 1: Estimate structural parameters (a_hat, kappa_hat, rho_F_hat,
       sigma_F2_hat, sigma_xi2_hat), wallet-level memory clusters r_k in [0, 1),
       time-varying cluster weights w_{k,t}, merged measure M_hat_t (budget S_M_t),
       and inverted time-varying dealer risk-bearing A_eff_hat_t.
     - Stage 2: Construct the structural dealer liquidity discriminant series
       Lambda_ret_hat_t = Lambda_ret(M_hat_t, A_eff_hat_t).
  2. Direct Structural Tests:
     - Test S1: Early-warning power of Lambda_ret_hat_t for out-of-sample extreme
       volatility / basis-blowout episodes (AUROC and lead-lag correlation vs.
       raw lagged volatility and raw lagged spread |x_{t-1}|).
     - Test S2: Structural counterfactual of Theorem 2A optimal Huber-L1 kinked
       fee tau* vs. smooth quadratic tax on the estimated real-data M_hat_t
       (measuring exact volatility reduction and dormant-wallet suppression).
     - Test S3: Synthetic SEC CAT-schema validation (known true M_t, A_eff_t,
       and Lambda_ret_t) verifying parameter recovery RMSE.

Outputs:
  elevated_adaptive_ai/scripts/theory_probes/results_frontier3_structural_estimator.json
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import pandas as pd
from scipy import optimize, stats

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
CRYPTO_DATA_DIR = REPO_ROOT / "elevated_adaptive_ai" / "scripts" / "crypto_causal" / "data"
NAV_CSV = REPO_ROOT / "data" / "nav" / "proshares_historical_nav.csv"
GMX_PANEL_CSV = CRYPTO_DATA_DIR / "gmx_v2_1m_panel.csv.gz"
GMX_TRADES_CSV = CRYPTO_DATA_DIR / "gmx_v2_trades.csv.gz"
OUT_JSON = SCRIPT_DIR / "results_frontier3_structural_estimator.json"


def compute_auroc(y_true: np.ndarray, y_score: np.ndarray) -> float:
    """Exact trapezoidal / Mann-Whitney AUROC without external dependencies."""
    y_true = np.asarray(y_true, dtype=np.int64)
    y_score = np.asarray(y_score, dtype=np.float64)
    mask = np.isfinite(y_score)
    y_true = y_true[mask]
    y_score = y_score[mask]
    n_pos = int(np.sum(y_true == 1))
    n_neg = int(np.sum(y_true == 0))
    if n_pos == 0 or n_neg == 0:
        return float("nan")
    ranks = stats.rankdata(y_score, method="average")
    sum_pos_ranks = float(np.sum(ranks[y_true == 1]))
    auc = (sum_pos_ranks - n_pos * (n_pos + 1) / 2.0) / (n_pos * n_neg)
    return float(auc)


def compute_ema_series(x: np.ndarray, r: float) -> np.ndarray:
    """Compute lagged EMA y_t(r) = sum_{s>=0} r^s * x_{t-1-s}."""
    n = len(x)
    y = np.zeros(n, dtype=np.float64)
    acc = 0.0
    for t in range(1, n):
        val = x[t - 1]
        if np.isfinite(val):
            acc = r * acc + val
        else:
            acc = r * acc
        y[t] = acc
    return y


def compute_lambda_ret(
    a_bar: float,
    rho_F: float,
    sigma_F2: float,
    sigma_xi2: float,
    S_M: float,
    A_eff: float,
) -> float:
    """Exact CARA-DREE dealer liquidity discriminant Lambda_ret(M_t, A_eff_t)."""
    c1 = 1.0 - a_bar
    c2 = A_eff * sigma_xi2 + c1 * S_M
    c0 = A_eff * sigma_F2 / max((1.0 - rho_F) ** 2, 1e-6)
    return float(c1 ** 2 - 4.0 * c2 * c0)


def invert_A_eff_from_kappa(
    kappa_t: float,
    a_bar: float,
    rho_F: float,
    sigma_F2: float,
    sigma_xi2: float,
    S_M: float,
) -> float:
    """
    Invert the steady-state CARA quadratic:
      (A_eff * sigma_xi2 + (1 - a_bar) * S_M) * kappa^2 - (1 - a_bar) * kappa
        + A_eff * sigma_F2 / (1 - rho_F)^2 = 0
    for A_eff >= 0.
    """
    if not np.isfinite(kappa_t) or kappa_t <= 1e-8:
        return 0.0
    c1 = 1.0 - a_bar
    V_news = sigma_F2 / max((1.0 - rho_F) ** 2, 1e-6)
    num = c1 * kappa_t * (1.0 - kappa_t * S_M)
    den = (kappa_t ** 2) * sigma_xi2 + V_news
    if den <= 1e-12:
        return 0.0
    return float(max(0.0, num / den))


def _to_epoch_sec(s: pd.Series) -> pd.Series:
    if pd.api.types.is_numeric_dtype(s):
        return s.astype(np.int64)
    dt = pd.to_datetime(s, utc=True)
    return (dt - pd.Timestamp("1970-01-01", tz="UTC")).dt.total_seconds().round().astype(np.int64)


def estimate_stage1_and_stage2(
    panel_df: pd.DataFrame,
    trades_df: pd.DataFrame,
    flow_scale_usd: float = 1e5,
    r_grid: Tuple[float, ...] = (0.0, 0.25, 0.50, 0.70, 0.85, 0.93),
    n_clusters: int = 3,
    min_wallet_trades: int = 5,
    rolling_hours: int = 6,
) -> Dict[str, Any]:
    """
    Two-Stage Structural Whittle-GMM / Kalman-Filter Estimator on account-tagged
    panel + trade data.
    """
    # ------------------------------------------------------------------
    # 1A. Clean 1-minute panel: compute dF_t, x_t, dp_t, Q_t by market
    # ------------------------------------------------------------------
    df = panel_df.copy()
    if "is_router_filtered" in df.columns:
        df = df[~df["is_router_filtered"].fillna(False)].copy()
    df["minute_ts"] = _to_epoch_sec(df["minute_ts"])
    df = df.sort_values(["market", "minute_ts"]).reset_index(drop=True)

    # Demean x_bps within each market (market fixed effect for structural pricing error)
    df["x_bps"] = pd.to_numeric(df["x_bps"], errors="coerce")
    df["oracle_or_ref_price"] = pd.to_numeric(df["oracle_or_ref_price"], errors="coerce")
    df["signed_flow_usd"] = pd.to_numeric(df["signed_flow_usd"], errors="coerce").fillna(0.0)

    # Forward-fill oracle price within market only for fundamental return calculation
    df["oracle_ff"] = df.groupby("market")["oracle_or_ref_price"].ffill()
    df["log_F"] = np.log(df["oracle_ff"].clip(lower=1e-12))
    df["dF_bps"] = df.groupby("market")["log_F"].diff() * 1e4

    # Market-demeaned x_t and Q_t (in units of flow_scale_usd)
    mkt_mean_x = df.groupby("market")["x_bps"].transform("mean")
    df["x_dm"] = df["x_bps"] - mkt_mean_x
    df["Q_scaled"] = df["signed_flow_usd"] / flow_scale_usd

    # Lagged values on exact 1-minute grid
    df["minute_diff"] = df.groupby("market")["minute_ts"].diff()
    df["x_lag1"] = df.groupby("market")["x_dm"].shift(1)
    df["dF_lag1"] = df.groupby("market")["dF_bps"].shift(1)
    df["Q_lag1"] = df.groupby("market")["Q_scaled"].shift(1)

    # Observed price return dp_t = dF_t + (x_t - x_{t-1})
    df["dp_bps"] = df["dF_bps"] + (df["x_dm"] - df["x_lag1"])

    # Valid consecutive 1-minute fundamental pairs
    f_mask = (df["minute_diff"] == 60) & df["dF_bps"].notna() & df["dF_lag1"].notna()
    dF_cur = df.loc[f_mask, "dF_bps"].to_numpy(dtype=np.float64)
    dF_lag = df.loc[f_mask, "dF_lag1"].to_numpy(dtype=np.float64)
    # Trim extreme 0.1% oracle spikes for robust AR(1)
    q_lo, q_hi = np.quantile(dF_cur, [0.001, 0.999])
    f_trim = (dF_cur >= q_lo) & (dF_cur <= q_hi) & (dF_lag >= q_lo) & (dF_lag <= q_hi)
    dF_cur_t = dF_cur[f_trim]
    dF_lag_t = dF_lag[f_trim]

    rho_F_hat = float(np.dot(dF_lag_t, dF_cur_t) / max(np.dot(dF_lag_t, dF_lag_t), 1e-12))
    rho_F_hat = float(np.clip(rho_F_hat, -0.5, 0.95))
    resid_F = dF_cur_t - rho_F_hat * dF_lag_t
    sigma_F2_hat = float(np.var(resid_F))
    se_rho_F = float(np.sqrt(sigma_F2_hat / max(np.dot(dF_lag_t, dF_lag_t), 1e-12)))

    # Valid consecutive 1-minute pricing-error pairs: x_t = a * x_{t-1} + kappa * Q_t + xi_t
    x_mask = (
        (df["minute_diff"] == 60)
        & df["x_dm"].notna()
        & df["x_lag1"].notna()
        & df["Q_scaled"].notna()
    )
    y_x = df.loc[x_mask, "x_dm"].to_numpy(dtype=np.float64)
    X_x = np.column_stack([
        df.loc[x_mask, "x_lag1"].to_numpy(dtype=np.float64),
        df.loc[x_mask, "Q_scaled"].to_numpy(dtype=np.float64),
    ])
    # OLS / GMM structural estimate
    XtX = X_x.T @ X_x
    beta_x = np.linalg.solve(XtX + 1e-12 * np.eye(2), X_x.T @ y_x)
    a_hat = float(np.clip(beta_x[0], 0.0, 0.99))
    kappa_hat = float(max(beta_x[1], 1e-6))
    resid_x = y_x - X_x @ np.array([a_hat, kappa_hat])
    sigma_xi2_hat = float(np.var(resid_x))
    cov_beta = sigma_xi2_hat * np.linalg.inv(XtX + 1e-12 * np.eye(2))
    se_a = float(np.sqrt(cov_beta[0, 0]))
    se_kappa = float(np.sqrt(cov_beta[1, 1]))

    # Whittle frequency-domain spectral likelihood refinement for (a, kappa)
    # on the longest contiguous active market series (ETH)
    eth_sub = df[df["market"] == "ETH"].sort_values("minute_ts")
    eth_x = eth_sub["x_dm"].fillna(0.0).to_numpy(dtype=np.float64)
    eth_q = eth_sub["Q_scaled"].to_numpy(dtype=np.float64)
    n_eth = len(eth_x)
    if n_eth >= 128:
        freqs = 2.0 * np.pi * np.fft.rfftfreq(n_eth)[1:]
        fft_x = np.fft.rfft(eth_x)[1:]
        fft_q = np.fft.rfft(eth_q)[1:]

        def whittle_obj(params: np.ndarray) -> float:
            a_p, k_p, s2_p = params
            if not (0.0 <= a_p < 0.99 and k_p > 0.0 and s2_p > 1e-6):
                return 1e18
            transfer = 1.0 - a_p * np.exp(-1j * freqs)
            innov_fft = transfer * fft_x - k_p * fft_q
            I_innov = (np.abs(innov_fft) ** 2) / n_eth
            # Whittle log-likelihood: sum(log(s2_p) + I_innov / s2_p)
            return float(np.mean(np.log(s2_p) + I_innov / s2_p))

        w_res = optimize.minimize(
            whittle_obj,
            x0=np.array([a_hat, kappa_hat, max(sigma_xi2_hat, 1.0)]),
            method="Nelder-Mead",
            options={"maxiter": 300},
        )
        a_whittle = float(w_res.x[0])
        kappa_whittle = float(w_res.x[1])
        sigma_xi2_whittle = float(w_res.x[2])
    else:
        a_whittle, kappa_whittle, sigma_xi2_whittle = a_hat, kappa_hat, sigma_xi2_hat

    # ------------------------------------------------------------------
    # 1B. Wallet-Level Memory Clusters r_k and Time-Varying Weights w_{k,t}
    # ------------------------------------------------------------------
    tr = trades_df.copy()
    if "is_router_filtered" in tr.columns:
        tr = tr[~tr["is_router_filtered"].fillna(False)].copy()
    tr["minute_ts"] = _to_epoch_sec(tr["minute_ts"])
    tr["signed_flow_usd"] = pd.to_numeric(tr["signed_flow_usd"], errors="coerce").fillna(0.0)
    tr["u_scaled"] = tr["signed_flow_usd"] / flow_scale_usd

    # Build per-market EMA signal table y_t(r) on the 1-minute grid
    ema_cols = [f"y_r_{i}" for i in range(len(r_grid))]
    ema_frames = []
    for mkt, grp in df.groupby("market", sort=False):
        grp_s = grp.sort_values("minute_ts")
        dp_arr = grp_s["dp_bps"].fillna(0.0).to_numpy(dtype=np.float64)
        # Clip extreme 1-minute return spikes at +/- 200 bps so EMA stays well-conditioned
        dp_arr = np.clip(dp_arr, -200.0, 200.0)
        sub_ema = pd.DataFrame({
            "market": mkt,
            "minute_ts": grp_s["minute_ts"].to_numpy(dtype=np.int64),
        })
        for i, r_val in enumerate(r_grid):
            sub_ema[f"y_r_{i}"] = compute_ema_series(dp_arr, r_val)
        ema_frames.append(sub_ema)
    ema_df = pd.concat(ema_frames, ignore_index=True)

    tr_merged = tr.merge(ema_df, on=["market", "minute_ts"], how="left")
    for c in ema_cols:
        tr_merged[c] = tr_merged[c].fillna(0.0)

    # Estimate per-wallet optimal memory r_hat_i and sensitivity w_hat_i via profile R^2
    wallet_counts = tr_merged.groupby("wallet_id")["u_scaled"].count()
    active_wallets = wallet_counts[wallet_counts >= min_wallet_trades].index
    tr_active = tr_merged[tr_merged["wallet_id"].isin(active_wallets)].copy()

    u_arr = tr_active["u_scaled"].to_numpy(dtype=np.float64)
    Y_arr = tr_active[ema_cols].to_numpy(dtype=np.float64)
    w_ids = tr_active["wallet_id"].to_numpy()

    # Sort by wallet_id for fast grouped slice estimation
    order = np.argsort(w_ids, kind="mergesort")
    w_ids_s = w_ids[order]
    u_s = u_arr[order]
    Y_s = Y_arr[order]
    uniq_w, idx_start, counts_w = np.unique(w_ids_s, return_index=True, return_counts=True)

    wallet_r = np.zeros(len(uniq_w), dtype=np.float64)
    wallet_w = np.zeros(len(uniq_w), dtype=np.float64)
    wallet_r2 = np.zeros(len(uniq_w), dtype=np.float64)

    for idx_w in range(len(uniq_w)):
        s0 = idx_start[idx_w]
        s1 = s0 + counts_w[idx_w]
        uw = u_s[s0:s1]
        Yw = Y_s[s0:s1]
        uu = float(np.dot(uw, uw))
        if uu <= 1e-12:
            continue
        best_r2 = -1.0
        best_r = r_grid[0]
        best_w = 0.0
        for j, r_val in enumerate(r_grid):
            yj = Yw[:, j]
            yy = float(np.dot(yj, yj))
            if yy <= 1e-12:
                continue
            w_cand = float(np.dot(yj, uw) / yy)
            r2_cand = (w_cand ** 2) * yy / uu
            if r2_cand > best_r2:
                best_r2 = r2_cand
                best_r = r_val
                best_w = w_cand
        wallet_r[idx_w] = best_r
        wallet_w[idx_w] = best_w
        wallet_r2[idx_w] = max(0.0, best_r2)

    # Cluster wallets into K=3 memory atoms: Fast [0, 0.35), Medium [0.35, 0.78), Slow [0.78, 1.0)
    cluster_bins = [(0.0, 0.35), (0.35, 0.78), (0.78, 1.0)]
    cluster_names = ["fast", "medium", "slow"]
    cluster_r = []
    cluster_counts = []
    wallet_cluster_map: Dict[Any, int] = {}
    for k, (lo, hi) in enumerate(cluster_bins):
        mask_k = (wallet_r >= lo) & (wallet_r < hi)
        n_k = int(np.sum(mask_k))
        r_k = float(np.mean(wallet_r[mask_k])) if n_k > 0 else float(0.5 * (lo + hi))
        cluster_r.append(r_k)
        cluster_counts.append(n_k)
        for wid_k in uniq_w[mask_k]:
            wallet_cluster_map[wid_k] = k

    # Map every trade to its cluster (untagged / <min_wallet_trades default to fast cluster 0)
    tr_merged["cluster_k"] = tr_merged["wallet_id"].map(wallet_cluster_map).fillna(0).astype(int)
    tr_merged["hour_ts"] = (tr_merged["minute_ts"] // 3600) * 3600

    # Compute hourly cluster-level sufficient statistics: sum(u * y_k) and sum(y_k^2)
    # Using the cluster representative EMA y(r_k)
    # Map each cluster_k to nearest r_grid index for exact signal evaluation
    cluster_grid_idx = [int(np.argmin([abs(r_val - rk) for r_val in r_grid])) for rk in cluster_r]
    y_cluster_vals = np.zeros(len(tr_merged), dtype=np.float64)
    k_arr = tr_merged["cluster_k"].to_numpy(dtype=np.int64)
    Y_tr = tr_merged[ema_cols].to_numpy(dtype=np.float64)
    for k in range(n_clusters):
        mk = k_arr == k
        y_cluster_vals[mk] = Y_tr[mk, cluster_grid_idx[k]]
    tr_merged["y_k"] = y_cluster_vals
    tr_merged["uy_k"] = tr_merged["u_scaled"] * tr_merged["y_k"]
    tr_merged["yy_k"] = tr_merged["y_k"] ** 2

    # Aggregate hourly panel metrics and hourly cluster sufficient stats
    df["hour_ts"] = (df["minute_ts"] // 3600) * 3600
    hourly_panel = (
        df[x_mask]
        .groupby("hour_ts", as_index=False)
        .agg(
            n_obs=("x_dm", "count"),
            mean_abs_x=("x_dm", lambda s: float(np.mean(np.abs(s)))),
            var_x=("x_dm", lambda s: float(np.var(s)) if len(s) > 1 else 0.0),
            var_dp=("dp_bps", lambda s: float(np.var(s.dropna())) if s.dropna().shape[0] > 1 else 0.0),
            sum_x2=("x_lag1", lambda s: float(np.sum(s ** 2))),
            sum_q2=("Q_scaled", lambda s: float(np.sum(s ** 2))),
            sum_xq=("x_lag1", lambda s: 0.0),  # placeholder filled below
        )
        .sort_values("hour_ts")
        .reset_index(drop=True)
    )
    # Exact hourly cross-moments for rolling kappa_t
    df_xm = df.loc[x_mask, ["hour_ts", "x_dm", "x_lag1", "Q_scaled"]].copy()
    df_xm["dx_resid_a"] = df_xm["x_dm"] - a_hat * df_xm["x_lag1"]
    df_xm["q_dx"] = df_xm["Q_scaled"] * df_xm["dx_resid_a"]
    df_xm["q2"] = df_xm["Q_scaled"] ** 2
    df_xm["xi2"] = (df_xm["x_dm"] - a_hat * df_xm["x_lag1"] - kappa_hat * df_xm["Q_scaled"]) ** 2
    hourly_xm = df_xm.groupby("hour_ts", as_index=False)[["q_dx", "q2", "xi2"]].sum()

    df_fm = df.loc[f_mask, ["hour_ts", "dF_bps", "dF_lag1"]].copy()
    df_fm["f_resid2"] = (df_fm["dF_bps"] - rho_F_hat * df_fm["dF_lag1"]) ** 2
    df_fm["n_f"] = 1
    hourly_fm = df_fm.groupby("hour_ts", as_index=False)[["f_resid2", "n_f"]].sum()

    hourly = hourly_panel.merge(hourly_xm, on="hour_ts", how="left").merge(hourly_fm, on="hour_ts", how="left")
    hourly = hourly.fillna(0.0).sort_values("hour_ts").reset_index(drop=True)

    # Hourly cluster sufficient stats
    for k in range(n_clusters):
        sub_k = tr_merged[tr_merged["cluster_k"] == k].groupby("hour_ts", as_index=False)[["uy_k", "yy_k"]].sum()
        sub_k = sub_k.rename(columns={"uy_k": f"uy_{k}", "yy_k": f"yy_{k}"})
        hourly = hourly.merge(sub_k, on="hour_ts", how="left")
    hourly = hourly.fillna(0.0).sort_values("hour_ts").reset_index(drop=True)

    # ------------------------------------------------------------------
    # 1C & Stage 2: Rolling-Window Structural Estimation of w_{k,t}, A_eff_t, Lambda_ret_t
    # ------------------------------------------------------------------
    n_hrs = len(hourly)
    W = rolling_hours
    w_hat_series = np.zeros((n_hrs, n_clusters), dtype=np.float64)
    S_M_series = np.zeros(n_hrs, dtype=np.float64)
    kappa_t_series = np.full(n_hrs, kappa_hat, dtype=np.float64)
    A_eff_series = np.zeros(n_hrs, dtype=np.float64)
    Lambda_ret_series = np.zeros(n_hrs, dtype=np.float64)
    sigma_F2_t_series = np.full(n_hrs, sigma_F2_hat, dtype=np.float64)
    sigma_xi2_t_series = np.full(n_hrs, sigma_xi2_hat, dtype=np.float64)

    # Number of active market-minutes per hour ~ 17 * 60; normalize cluster flow
    # sensitivity to per-market per-minute scale by dividing by n_markets_active (~17)
    n_markets = float(df["market"].nunique())

    for t in range(n_hrs):
        lo = max(0, t - W + 1)
        sl = hourly.iloc[lo:t + 1]
        n_obs_w = max(float(sl["n_obs"].sum()), 1.0)
        n_f_w = max(float(sl["n_f"].sum()), 1.0)

        # Rolling kappa_t, sigma_xi2_t, sigma_F2_t
        q2_sum = float(sl["q2"].sum())
        q_dx_sum = float(sl["q_dx"].sum())
        if q2_sum > 1e-8:
            kap_t = max(1e-5, q_dx_sum / q2_sum)
        else:
            kap_t = kappa_hat
        kappa_t_series[t] = kap_t

        s_xi2_t = max(1e-3, float(sl["xi2"].sum()) / n_obs_w)
        s_F2_t = max(1e-3, float(sl["f_resid2"].sum()) / n_f_w)
        sigma_xi2_t_series[t] = s_xi2_t
        sigma_F2_t_series[t] = s_F2_t

        # Rolling cluster weights w_{k,t} (positive feedback weights, Ridge-regularized)
        S_M_t = 0.0
        for k in range(n_clusters):
            uy_sum = float(sl[f"uy_{k}"].sum())
            yy_sum = float(sl[f"yy_{k}"].sum()) + 100.0  # mild Ridge shrinkage
            w_k_raw = max(0.0, uy_sum / yy_sum) / n_markets
            w_hat_series[t, k] = w_k_raw
            S_M_t += w_k_raw / max(1.0 - cluster_r[k], 1e-3)
        S_M_series[t] = S_M_t

        # Invert A_eff_t from exact dealer equilibrium quadratic
        A_eff_t = invert_A_eff_from_kappa(
            kappa_t=kap_t,
            a_bar=a_hat,
            rho_F=rho_F_hat,
            sigma_F2=s_F2_t,
            sigma_xi2=s_xi2_t,
            S_M=S_M_t,
        )
        A_eff_series[t] = A_eff_t
        Lambda_ret_series[t] = compute_lambda_ret(
            a_bar=a_hat,
            rho_F=rho_F_hat,
            sigma_F2=s_F2_t,
            sigma_xi2=s_xi2_t,
            S_M=S_M_t,
            A_eff=A_eff_t,
        )

    hourly["S_M_hat"] = S_M_series
    hourly["kappa_hat_t"] = kappa_t_series
    hourly["A_eff_hat_t"] = A_eff_series
    hourly["Lambda_ret_hat_t"] = Lambda_ret_series
    hourly["sigma_F2_t"] = sigma_F2_t_series
    hourly["sigma_xi2_t"] = sigma_xi2_t_series
    for k, cname in enumerate(cluster_names):
        hourly[f"w_hat_{cname}"] = w_hat_series[:, k]

    return {
        "n_panel_rows": int(len(df)),
        "n_trades_clean": int(len(tr_merged)),
        "n_unique_wallets_total": int(tr_merged["wallet_id"].nunique()),
        "n_active_wallets_clustered": int(len(uniq_w)),
        "n_hours": int(n_hrs),
        "structural_params": {
            "a_hat": a_hat,
            "se_a": se_a,
            "kappa_hat": kappa_hat,
            "se_kappa": se_kappa,
            "rho_F_hat": rho_F_hat,
            "se_rho_F": se_rho_F,
            "sigma_F2_hat": sigma_F2_hat,
            "sigma_xi2_hat": sigma_xi2_hat,
            "whittle_a": a_whittle,
            "whittle_kappa": kappa_whittle,
            "whittle_sigma_xi2": sigma_xi2_whittle,
        },
        "clusters": [
            {
                "name": cluster_names[k],
                "r_k": float(cluster_r[k]),
                "n_wallets": int(cluster_counts[k]),
                "mean_w_hat": float(np.mean(w_hat_series[:, k])),
            }
            for k in range(n_clusters)
        ],
        "series_summary": {
            "S_M_hat_mean": float(np.mean(S_M_series)),
            "S_M_hat_std": float(np.std(S_M_series)),
            "A_eff_hat_mean": float(np.mean(A_eff_series)),
            "A_eff_hat_std": float(np.std(A_eff_series)),
            "Lambda_ret_hat_mean": float(np.mean(Lambda_ret_series)),
            "Lambda_ret_hat_std": float(np.std(Lambda_ret_series)),
            "Lambda_ret_hat_min": float(np.min(Lambda_ret_series)),
            "Lambda_ret_hat_max": float(np.max(Lambda_ret_series)),
        },
        "hourly_df": hourly,
    }


def run_test_s1_early_warning(hourly: pd.DataFrame) -> Dict[str, Any]:
    """
    Test S1: Out-of-sample early-warning power of Lambda_ret_hat_t for extreme
    volatility / basis-blowout episodes vs. raw lagged volatility and spread.
    """
    df = hourly.copy().sort_values("hour_ts").reset_index(drop=True)
    # Use second half as strict out-of-sample evaluation window
    split_idx = len(df) // 2
    train_df = df.iloc[:split_idx]
    oos_df = df.iloc[split_idx:].copy().reset_index(drop=True)

    # Define blowout threshold from training half (top 10% of |x_t| or var_dp)
    x_thresh = float(np.quantile(train_df["mean_abs_x"], 0.90))
    v_thresh = float(np.quantile(train_df["var_dp"], 0.90))

    oos_df["blowout_basis"] = (oos_df["mean_abs_x"] >= x_thresh).astype(int)
    oos_df["blowout_vol"] = (oos_df["var_dp"] >= v_thresh).astype(int)

    # 1-hour ahead predictors (lagged by 1 hour so strictly predictive)
    oos_df["neg_Lambda_lag1"] = -oos_df["Lambda_ret_hat_t"].shift(1)
    oos_df["abs_x_lag1"] = oos_df["mean_abs_x"].shift(1)
    oos_df["var_dp_lag1"] = oos_df["var_dp"].shift(1)
    oos_valid = oos_df.dropna(subset=["neg_Lambda_lag1", "abs_x_lag1", "var_dp_lag1"]).copy()

    # Contemporaneous correlation between Lambda_ret_hat_t and |x_t|, var(dp_t)
    corr_contemp_x, p_contemp_x = stats.pearsonr(oos_valid["Lambda_ret_hat_t"], oos_valid["mean_abs_x"])
    corr_contemp_v, p_contemp_v = stats.pearsonr(oos_valid["Lambda_ret_hat_t"], oos_valid["var_dp"])

    # Lead-lag correlations: Lambda_ret_{t-h} vs |x_t| and var(dp_t)
    lead_lag = {}
    for h in [1, 2, 4, 6]:
        lam_lag = oos_df["Lambda_ret_hat_t"].shift(h)
        m = lam_lag.notna() & oos_df["mean_abs_x"].notna()
        cx, px = stats.pearsonr(lam_lag[m], oos_df.loc[m, "mean_abs_x"])
        cv, pv = stats.pearsonr(lam_lag[m], oos_df.loc[m, "var_dp"])
        lead_lag[f"lag_{h}h"] = {
            "corr_Lambda_vs_abs_x": float(cx),
            "p_abs_x": float(px),
            "corr_Lambda_vs_var_dp": float(cv),
            "p_var_dp": float(pv),
        }

    auroc_basis_lambda = compute_auroc(oos_valid["blowout_basis"].to_numpy(), oos_valid["neg_Lambda_lag1"].to_numpy())
    auroc_basis_abs_x = compute_auroc(oos_valid["blowout_basis"].to_numpy(), oos_valid["abs_x_lag1"].to_numpy())
    auroc_basis_vol = compute_auroc(oos_valid["blowout_basis"].to_numpy(), oos_valid["var_dp_lag1"].to_numpy())

    auroc_vol_lambda = compute_auroc(oos_valid["blowout_vol"].to_numpy(), oos_valid["neg_Lambda_lag1"].to_numpy())
    auroc_vol_abs_x = compute_auroc(oos_valid["blowout_vol"].to_numpy(), oos_valid["abs_x_lag1"].to_numpy())
    auroc_vol_vol = compute_auroc(oos_valid["blowout_vol"].to_numpy(), oos_valid["var_dp_lag1"].to_numpy())

    return {
        "n_train_hours": int(len(train_df)),
        "n_oos_hours": int(len(oos_valid)),
        "train_90pct_abs_x_bps": x_thresh,
        "train_90pct_var_dp_bps2": v_thresh,
        "oos_basis_blowout_rate": float(oos_valid["blowout_basis"].mean()),
        "oos_vol_blowout_rate": float(oos_valid["blowout_vol"].mean()),
        "contemporaneous": {
            "corr_Lambda_vs_abs_x": float(corr_contemp_x),
            "p_abs_x": float(p_contemp_x),
            "corr_Lambda_vs_var_dp": float(corr_contemp_v),
            "p_var_dp": float(p_contemp_v),
        },
        "lead_lag": lead_lag,
        "oos_1h_auroc_basis_blowout": {
            "neg_Lambda_ret_lag1": auroc_basis_lambda,
            "raw_abs_x_lag1": auroc_basis_abs_x,
            "raw_var_dp_lag1": auroc_basis_vol,
        },
        "oos_1h_auroc_vol_blowout": {
            "neg_Lambda_ret_lag1": auroc_vol_lambda,
            "raw_abs_x_lag1": auroc_vol_abs_x,
            "raw_var_dp_lag1": auroc_vol_vol,
        },
    }


def run_test_s2_counterfactual(stage1_res: Dict[str, Any]) -> Dict[str, Any]:
    """
    Test S2: Structural Counterfactual of Theorem 2A Kinked Fee tau* vs. Smooth
    Quadratic Tax, calibrated directly to the estimated GMX v2 structural
    parameters and wallet memory clusters M_hat_t.
    """
    sp_est = stage1_res["structural_params"]
    clusters = stage1_res["clusters"]

    a = sp_est["a_hat"]
    kappa = sp_est["kappa_hat"]
    rho_F = sp_est["rho_F_hat"]
    sigma_F = math.sqrt(sp_est["sigma_F2_hat"])
    sigma_xi = math.sqrt(sp_est["sigma_xi2_hat"])

    r_fast = clusters[0]["r_k"]
    r_med = clusters[1]["r_k"]
    r_slow = clusters[2]["r_k"]

    # Pre-policy active fast + medium weights from real data; slow cluster starts
    # dormant (w_slow = 0) to test Theorem 2A dormant-wallet suppression vs. smooth tax awakening
    w_fast_0 = max(clusters[0]["mean_w_hat"], 0.05)
    w_med_0 = max(clusters[1]["mean_w_hat"], 0.02)

    def simulate_policy(
        c_quad: float,
        tau_kink: float,
        T_pre: int = 2000,
        T_post: int = 8000,
        n_seeds: int = 16,
    ) -> Dict[str, Any]:
        T_tot = T_pre + T_post
        alpha_lr_fast = 1e-4
        alpha_lr_slow = 2e-5
        c_base_fast = 0.02
        c_base_slow = 0.04

        pre_vx, post_vx, post_vdp, post_wslow, wake_flags = [], [], [], [], []
        for seed in range(n_seeds):
            rng = np.random.default_rng(30300 + seed)
            dF = x = y_f = y_m = y_s = 0.0
            w_f = w_fast_0
            w_m = w_med_0
            w_s = 0.0  # dormant slow cluster pre-policy
            yf_p = ym_p = ys_p = 0.0
            uf_p = um_p = us_p = 0.0

            xs = np.zeros(T_tot, dtype=np.float64)
            dps = np.zeros(T_tot, dtype=np.float64)
            ws_arr = np.zeros(T_tot, dtype=np.float64)

            for t in range(T_tot):
                in_post = t >= T_pre
                c_q_eff = c_quad if in_post else 0.0
                tau_eff = tau_kink if in_post else 0.0

                u_f = w_f * y_f
                u_m = w_m * y_m
                u_s = w_s * y_s

                zeta = rng.normal(0.0, sigma_F)
                xi = rng.normal(0.0, sigma_xi)
                dF_t = rho_F * dF + zeta
                x_t = a * x + kappa * (u_f + u_m + u_s) + xi
                x_t = float(np.clip(x_t, -500.0, 500.0))
                dp_t = dF_t + (x_t - x)

                if t > 0:
                    # Fast & medium adaptive learning (unconstrained sign)
                    gf = np.clip(yf_p * (dp_t - (c_base_fast + c_q_eff) * uf_p), -100.0, 100.0)
                    wf_tilde = w_f + alpha_lr_fast * gf
                    tf = alpha_lr_fast * tau_eff * min(abs(yf_p), 50.0)
                    w_f = float(np.sign(wf_tilde) * max(0.0, abs(wf_tilde) - tf))
                    w_f = float(np.clip(w_f, -2.0, 2.0))

                    gm = np.clip(ym_p * (dp_t - (c_base_fast + c_q_eff) * um_p), -100.0, 100.0)
                    wm_tilde = w_m + alpha_lr_fast * gm
                    tm = alpha_lr_fast * tau_eff * min(abs(ym_p), 50.0)
                    w_m = float(np.sign(wm_tilde) * max(0.0, abs(wm_tilde) - tm))
                    w_m = float(np.clip(w_m, -2.0, 2.0))

                    # Slow cluster (nonnegative momentum constraint w_s >= 0)
                    gs = np.clip(ys_p * (dp_t - (c_base_slow + c_q_eff) * us_p), -100.0, 100.0)
                    ws_tilde = w_s + alpha_lr_slow * gs
                    ts = alpha_lr_slow * tau_eff * min(abs(ys_p), 50.0)
                    w_s = float(max(0.0, ws_tilde - ts))
                    w_s = float(np.clip(w_s, 0.0, 2.0))

                yf_n = r_fast * y_f + dp_t
                ym_n = r_med * y_m + dp_t
                ys_n = r_slow * y_s + dp_t
                yf_p, ym_p, ys_p = y_f, y_m, y_s
                uf_p, um_p, us_p = u_f, u_m, u_s
                dF, x, y_f, y_m, y_s = dF_t, x_t, yf_n, ym_n, ys_n

                xs[t] = x
                dps[t] = dp_t
                ws_arr[t] = w_s

            pre_vx.append(float(np.var(xs[500:T_pre])))
            post_vx.append(float(np.var(xs[T_pre + 2000:])))
            post_vdp.append(float(np.var(dps[T_pre + 2000:])))
            tail_ws = float(np.mean(ws_arr[-2000:]))
            post_wslow.append(tail_ws)
            wake_flags.append(1.0 if tail_ws > 0.02 else 0.0)

        return {
            "c_quad": float(c_quad),
            "tau_kink": float(tau_kink),
            "mean_pre_var_x": float(np.mean(pre_vx)),
            "mean_post_var_x": float(np.mean(post_vx)),
            "mean_post_var_dp": float(np.mean(post_vdp)),
            "mean_post_w_slow": float(np.mean(post_wslow)),
            "dormant_wake_frac": float(np.mean(wake_flags)),
        }

    baseline = simulate_policy(c_quad=0.0, tau_kink=0.0)
    smooth_quad = simulate_policy(c_quad=0.50, tau_kink=0.0)
    kinked_tau_star = simulate_policy(c_quad=0.0, tau_kink=0.80)

    # Compute relative reductions vs baseline
    def rel_red(val: float, base: float) -> float:
        return float((base - val) / max(base, 1e-12))

    return {
        "calibrated_params": {
            "a": a,
            "kappa": kappa,
            "rho_F": rho_F,
            "sigma_F": sigma_F,
            "sigma_xi": sigma_xi,
            "r_clusters": [r_fast, r_med, r_slow],
        },
        "baseline_tau0": baseline,
        "smooth_quadratic_tax": smooth_quad,
        "theorem_2A_kinked_fee_tau_star": kinked_tau_star,
        "comparisons": {
            "kinked_vs_baseline_var_x_reduction": rel_red(
                kinked_tau_star["mean_post_var_x"], baseline["mean_post_var_x"]
            ),
            "kinked_vs_smooth_var_x_reduction": rel_red(
                kinked_tau_star["mean_post_var_x"], smooth_quad["mean_post_var_x"]
            ),
            "kinked_vs_smooth_var_dp_reduction": rel_red(
                kinked_tau_star["mean_post_var_dp"], smooth_quad["mean_post_var_dp"]
            ),
            "smooth_wake_frac": smooth_quad["dormant_wake_frac"],
            "kinked_wake_frac": kinked_tau_star["dormant_wake_frac"],
        },
    }


def run_test_s3_synthetic_cat_validation() -> Dict[str, Any]:
    """
    Test S3: Synthetic SEC CAT-Schema Validation.
    Generates an account-tagged synthetic dataset with known ground-truth
    (a, kappa, rho_F, M_t, A_eff_t, Lambda_ret_t) and verifies parameter recovery
    RMSE of the Two-Stage Structural Estimator.
    """
    rng = np.random.default_rng(20261217)
    T = 14400  # 10 days of 1-minute bars (240 hours)
    n_accounts = 90
    true_a = 0.65
    true_rho_F = 0.20
    true_sigma_F = 2.0
    true_sigma_xi = 1.5
    true_r_clusters = [0.0, 0.55, 0.88]
    acct_clusters = np.repeat([0, 1, 2], n_accounts // 3)

    # Time-varying true cluster weights and VaR tightening wave over 240 hours
    t_idx = np.arange(T, dtype=np.float64)
    phase = 2.0 * np.pi * t_idx / T
    w_true_t = np.zeros((T, 3), dtype=np.float64)
    w_true_t[:, 0] = 0.025 + 0.010 * np.sin(phase)
    w_true_t[:, 1] = 0.015 + 0.008 * np.cos(phase)
    w_true_t[:, 2] = 0.008 + 0.006 * np.sin(2.0 * phase)

    S_M_true_t = (
        w_true_t[:, 0] / (1.0 - true_r_clusters[0])
        + w_true_t[:, 1] / (1.0 - true_r_clusters[1])
        + w_true_t[:, 2] / (1.0 - true_r_clusters[2])
    )
    # Time-varying effective risk-bearing A_eff_t (calm -> tightened -> calm)
    A_eff_true_t = 0.006 + 0.004 * (1.0 - np.cos(phase))

    # Solve exact equilibrium kappa_t and Lambda_ret_t at each minute
    kappa_true_t = np.zeros(T, dtype=np.float64)
    Lambda_true_t = np.zeros(T, dtype=np.float64)
    V_news = (true_sigma_F ** 2) / ((1.0 - true_rho_F) ** 2)
    for t in range(T):
        c1 = 1.0 - true_a
        c2 = A_eff_true_t[t] * (true_sigma_xi ** 2) + c1 * S_M_true_t[t]
        c0 = A_eff_true_t[t] * V_news
        lam = c1 ** 2 - 4.0 * c2 * c0
        Lambda_true_t[t] = lam
        kappa_true_t[t] = (c1 - math.sqrt(max(lam, 1e-12))) / (2.0 * c2)

    # Simulate fundamental, pricing error, and account-level CAT trades
    dF = np.zeros(T, dtype=np.float64)
    x = np.zeros(T, dtype=np.float64)
    dp = np.zeros(T, dtype=np.float64)
    Q = np.zeros(T, dtype=np.float64)
    y_state = np.zeros(3, dtype=np.float64)

    trade_rows: List[Dict[str, Any]] = []
    base_ts = 1715299200
    F_price = 1000.0

    for t in range(1, T):
        zeta = rng.normal(0.0, true_sigma_F)
        xi = rng.normal(0.0, true_sigma_xi)
        dF[t] = true_rho_F * dF[t - 1] + zeta
        F_price *= math.exp(dF[t] * 1e-4)

        # Account-level order flow from adaptive signals + idiosyncratic noise
        # Sample 12 active accounts per minute to mimic realistic sparse CAT tape
        active_accts = rng.choice(n_accounts, size=12, replace=False)
        q_t = 0.0
        for aid in active_accts:
            ck = int(acct_clusters[aid])
            # Individual account sensitivity scales to cluster sum w_true_t[t, ck]
            w_ind = w_true_t[t, ck] / (12.0 / 3.0)
            u_aid = w_ind * y_state[ck] + rng.normal(0.0, 0.08)
            q_t += u_aid
            trade_rows.append({
                "minute_ts": base_ts + t * 60,
                "market": "SYN_CAT",
                "wallet_id": f"CAT_ACCT_{aid:03d}",
                "signed_flow_usd": u_aid * 1e5,
                "is_router_filtered": False,
            })
        Q[t] = q_t
        x[t] = true_a * x[t - 1] + kappa_true_t[t] * Q[t] + xi
        dp[t] = dF[t] + (x[t] - x[t - 1])
        for k in range(3):
            y_state[k] = true_r_clusters[k] * y_state[k] + dp[t]

    syn_panel = pd.DataFrame({
        "minute_ts": base_ts + np.arange(T) * 60,
        "market": "SYN_CAT",
        "oracle_or_ref_price": 1000.0 * np.exp(np.cumsum(dF) * 1e-4),
        "x_bps": x,
        "signed_flow_usd": Q * 1e5,
        "is_router_filtered": False,
    })
    syn_trades = pd.DataFrame(trade_rows)

    est = estimate_stage1_and_stage2(
        panel_df=syn_panel,
        trades_df=syn_trades,
        flow_scale_usd=1e5,
        r_grid=(0.0, 0.25, 0.55, 0.72, 0.88, 0.94),
        min_wallet_trades=20,
        rolling_hours=6,
    )

    # Aggregate ground truth to hourly for exact RMSE comparison
    truth_hourly = pd.DataFrame({
        "hour_ts": ((base_ts + np.arange(T) * 60) // 3600) * 3600,
        "S_M_true": S_M_true_t,
        "A_eff_true": A_eff_true_t,
        "Lambda_true": Lambda_true_t,
        "kappa_true": kappa_true_t,
    }).groupby("hour_ts", as_index=False).mean()

    comp = est["hourly_df"].merge(truth_hourly, on="hour_ts", how="inner")
    # Skip first 6-hour burn-in for rolling window
    comp = comp.iloc[6:].reset_index(drop=True)

    rmse_Lambda = float(np.sqrt(np.mean((comp["Lambda_ret_hat_t"] - comp["Lambda_true"]) ** 2)))
    corr_Lambda = float(stats.pearsonr(comp["Lambda_ret_hat_t"], comp["Lambda_true"])[0])
    rmse_A_eff = float(np.sqrt(np.mean((comp["A_eff_hat_t"] - comp["A_eff_true"]) ** 2)))
    rmse_S_M = float(np.sqrt(np.mean((comp["S_M_hat"] - comp["S_M_true"]) ** 2)))
    rmse_kappa_t = float(np.sqrt(np.mean((comp["kappa_hat_t"] - comp["kappa_true"]) ** 2)))

    sp_e = est["structural_params"]
    return {
        "T_minutes": T,
        "n_accounts": n_accounts,
        "n_trades": int(len(syn_trades)),
        "true_params": {
            "a": true_a,
            "rho_F": true_rho_F,
            "mean_kappa": float(np.mean(kappa_true_t)),
            "sigma_F2": true_sigma_F ** 2,
            "sigma_xi2": true_sigma_xi ** 2,
            "r_clusters": true_r_clusters,
        },
        "estimated_params": {
            "a_hat": sp_e["a_hat"],
            "rho_F_hat": sp_e["rho_F_hat"],
            "kappa_hat": sp_e["kappa_hat"],
            "sigma_F2_hat": sp_e["sigma_F2_hat"],
            "sigma_xi2_hat": sp_e["sigma_xi2_hat"],
            "r_clusters_hat": [c["r_k"] for c in est["clusters"]],
        },
        "recovery_metrics": {
            "abs_err_a": float(abs(sp_e["a_hat"] - true_a)),
            "abs_err_rho_F": float(abs(sp_e["rho_F_hat"] - true_rho_F)),
            "abs_err_kappa": float(abs(sp_e["kappa_hat"] - float(np.mean(kappa_true_t)))),
            "rmse_Lambda_ret_t": rmse_Lambda,
            "corr_Lambda_ret_t": corr_Lambda,
            "rmse_A_eff_t": rmse_A_eff,
            "rmse_S_M_t": rmse_S_M,
            "rmse_kappa_t": rmse_kappa_t,
        },
    }


def main() -> None:
    t0 = time.time()
    print("=== Frontier 3: Two-Stage Structural Estimator on Account-Tagged Data ===")
    print(f"Loading GMX v2 1m panel: {GMX_PANEL_CSV}")
    print(f"Loading GMX v2 trades:   {GMX_TRADES_CSV}")

    panel_df = pd.read_csv(GMX_PANEL_CSV)
    trades_df = pd.read_csv(GMX_TRADES_CSV)
    nav_rows = int(sum(1 for _ in open(NAV_CSV, "rb")) - 1) if NAV_CSV.exists() else 0

    stage12 = estimate_stage1_and_stage2(panel_df=panel_df, trades_df=trades_df)
    hourly_df = stage12.pop("hourly_df")

    print(
        f"  Stage 1 & 2 complete: {stage12['n_panel_rows']} panel rows, "
        f"{stage12['n_trades_clean']} clean trades, "
        f"{stage12['n_active_wallets_clustered']} clustered wallets, "
        f"{stage12['n_hours']} hours"
    )
    sp_e = stage12["structural_params"]
    print(
        f"  Structural params: a_hat={sp_e['a_hat']:.4f} (SE={sp_e['se_a']:.4f}), "
        f"kappa_hat={sp_e['kappa_hat']:.4f} (SE={sp_e['se_kappa']:.4f}), "
        f"rho_F_hat={sp_e['rho_F_hat']:.4f} (SE={sp_e['se_rho_F']:.4f})"
    )
    print(f"  Lambda_ret_hat_t summary: {stage12['series_summary']}")

    print("\nRunning Test S1 (Early-Warning Power of Lambda_ret_hat_t)...")
    test_s1 = run_test_s1_early_warning(hourly_df)
    print(f"  OOS AUROC (basis blowout): Lambda_ret={test_s1['oos_1h_auroc_basis_blowout']['neg_Lambda_ret_lag1']:.4f}, "
          f"|x|_lag1={test_s1['oos_1h_auroc_basis_blowout']['raw_abs_x_lag1']:.4f}, "
          f"var_dp_lag1={test_s1['oos_1h_auroc_basis_blowout']['raw_var_dp_lag1']:.4f}")
    print(f"  OOS AUROC (vol blowout):   Lambda_ret={test_s1['oos_1h_auroc_vol_blowout']['neg_Lambda_ret_lag1']:.4f}, "
          f"|x|_lag1={test_s1['oos_1h_auroc_vol_blowout']['raw_abs_x_lag1']:.4f}, "
          f"var_dp_lag1={test_s1['oos_1h_auroc_vol_blowout']['raw_var_dp_lag1']:.4f}")

    print("\nRunning Test S2 (Theorem 2A Kinked Fee tau* vs. Smooth Quadratic Tax)...")
    test_s2 = run_test_s2_counterfactual(stage12)
    print(f"  Comparisons: {test_s2['comparisons']}")

    print("\nRunning Test S3 (Synthetic SEC CAT-Schema Validation)...")
    test_s3 = run_test_s3_synthetic_cat_validation()
    print(f"  Recovery metrics: {test_s3['recovery_metrics']}")

    out = {
        "data_inventory": {
            "gmx_v2_1m_panel_path": str(GMX_PANEL_CSV),
            "gmx_v2_trades_path": str(GMX_TRADES_CSV),
            "proshares_nav_path": str(NAV_CSV),
            "proshares_nav_rows": nav_rows,
            "fred_vix_cached_on_disk": False,
        },
        "stage1_and_stage2_gmx_v2": stage12,
        "test_s1_early_warning": test_s1,
        "test_s2_counterfactual_theorem_2A": test_s2,
        "test_s3_synthetic_cat_validation": test_s3,
        "runtime_seconds": float(time.time() - t0),
    }

    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {OUT_JSON} in {out['runtime_seconds']:.2f}s")


if __name__ == "__main__":
    main()
