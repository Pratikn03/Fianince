#!/usr/bin/env python3
"""
Test 8 (Linear vs Smooth Cost Curve Test) + dYdX v4 & Uniswap v3 MPS GPU Mechanism Checks.

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_test8_dydx_uniswap.json
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np
import pandas as pd

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from gpu_causal_engine import (
    _encode_fe_and_clusters,
    build_minute_panel,
    check_stationarity_and_summary,
    fit_pre_shock_wallet_buckets,
    fit_twfe_cluster_mps,
    get_mps_device,
    verify_cpu_gpu_parity,
)

DYDX_PANEL_PATH = SCRIPT_DIR / "data" / "dydx_1m_panel.csv.gz"
UNI_SWAPS_PATH = SCRIPT_DIR / "data" / "uniswap_arb_swaps.csv.gz"
UNI_PANEL_PATH = SCRIPT_DIR / "data" / "uniswap_arb_1m_panel.csv.gz"
GMX_RESULTS_PATH = SCRIPT_DIR / "results_gmx_tests_5_7_9.json"
OUT_PATH = SCRIPT_DIR / "results_test8_dydx_uniswap.json"

DYDX_ACTIVE_MARKETS = [
    "ETH-USD",
    "BTC-USD",
    "SOL-USD",
    "ARB-USD",
    "LINK-USD",
    "AVAX-USD",
    "DOGE-USD",
]


def run_dydx_checks() -> Dict[str, Any]:
    """
    dYdX v4:
      - Stationarity (ADF/KPSS) & summary stats on x_bps across 7 active markets.
      - Aggregate signed-flow test (Prop 3.6(iii) vs Thm 6.9(ii)) on MPS GPU + CPU float64 parity.
      - Wallet-level EMA bucketing skipped because wallet_id == 'UNAVAILABLE_ANONYMIZED_FEED'.
    """
    device = get_mps_device()
    df = pd.read_csv(DYDX_PANEL_PATH)
    df["timestamp_utc"] = pd.to_datetime(df["timestamp_utc"], utc=True)
    df = df[df["market"].isin(DYDX_ACTIVE_MARKETS)].copy()
    df = df.sort_values(["market", "timestamp_utc"]).reset_index(drop=True)
    df["minute_ts"] = df["timestamp_utc"]

    # Check wallet anonymization
    unique_wallets = df["wallet_id"].dropna().unique().tolist()

    # Stationarity & summary stats
    stationarity = check_stationarity_and_summary(df)

    # Anchor returns and next-minute x_bps
    df["log_f"] = np.log(df["oracle_or_ref_price"].astype(np.float64))
    df["r_anchor_bps"] = df.groupby("market")["log_f"].diff().fillna(0.0) * 1e4
    df["x_bps_next"] = df.groupby("market")["x_bps"].shift(-1)
    df["signed_flow_usd"] = df["trade_buy_usd"] - df["trade_sell_usd"]
    df["signed_flow_musd"] = df["signed_flow_usd"] / 1e6

    df["day"] = df["minute_ts"].dt.strftime("%Y-%m-%d")
    df["market_day"] = df["market"].astype(str) + "_" + df["day"]
    df["hour_of_day"] = df["minute_ts"].dt.hour
    df["date_hour_block"] = df["minute_ts"].dt.strftime("%Y-%m-%d_%H")

    df_reg = df.dropna(subset=["signed_flow_musd", "x_bps_next", "x_bps", "r_anchor_bps"]).reset_index(
        drop=True
    )

    fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl = _encode_fe_and_clusters(
        df_reg, fe1_col="market_day", fe2_col="hour_of_day", cluster_col="date_hour_block"
    )
    X = df_reg[["signed_flow_musd", "r_anchor_bps", "x_bps"]].to_numpy(dtype=np.float64)
    y = df_reg["x_bps_next"].to_numpy(dtype=np.float64)

    parity = verify_cpu_gpu_parity(y, X, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl, tol=1e-3)
    res, _, _, _, _ = fit_twfe_cluster_mps(
        y, X, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl, device=device
    )

    return {
        "n_panel_rows_7_active": int(len(df)),
        "active_markets": DYDX_ACTIVE_MARKETS,
        "wallet_id_status": unique_wallets,
        "wallet_ema_bucketing_skipped_reason": (
            "UNAVAILABLE_ANONYMIZED_FEED: dYdX v4 /v4/trades/ public feed omits wallet addresses."
        ),
        "stationarity": stationarity,
        "signed_flow_regression": {
            "n_obs_with_trade_flow": res.n_obs,
            "n_clusters_date_hour": res.n_clusters,
            "delta_signed_flow_musd": {
                "coef": float(res.beta[0]),
                "se": float(res.se_cluster[0]),
                "t_stat": float(res.t_stats[0]),
                "p_value": float(res.p_values[0]),
            },
            "phi_r_anchor_bps": {
                "coef": float(res.beta[1]),
                "se": float(res.se_cluster[1]),
                "t_stat": float(res.t_stats[1]),
                "p_value": float(res.p_values[1]),
            },
            "rho_x_bps": {
                "coef": float(res.beta[2]),
                "se": float(res.se_cluster[2]),
                "t_stat": float(res.t_stats[2]),
                "p_value": float(res.p_values[2]),
            },
        },
        "cpu_gpu_parity": parity,
    }


def run_uniswap_and_test8(gmx_results: Dict[str, Any]) -> Dict[str, Any]:
    """
    Uniswap v3 Arbitrum:
      - Retained non-router swaps (is_router_filtered == False).
      - Fit pre-split wallet EMA buckets on first half of window.
      - Test 8: Compare Slow_EMA wallet participation & flow share across 5 bps vs 30 bps
        linear fee tiers vs GMX v2 smooth POSITION_IMPACT_FACTOR DiD.
      - Signed-flow regression on Uniswap v3 1-minute panel on MPS GPU + CPU float64 parity.
    """
    device = get_mps_device()
    swaps = pd.read_csv(UNI_SWAPS_PATH)
    swaps = swaps[~swaps["is_router_filtered"]].copy()
    swaps["timestamp_utc"] = pd.to_datetime(swaps["timestamp_utc"], utc=True)
    swaps = swaps.sort_values("timestamp_utc").reset_index(drop=True)

    t_min = swaps["timestamp_utc"].min()
    t_max = swaps["timestamp_utc"].max()
    pre_split = t_min + (t_max - t_min) / 2

    # Fit wallet EMA buckets strictly on first half (pre_split)
    annotated, wallet_stats = fit_pre_shock_wallet_buckets(
        swaps, pre_split, min_trades_for_bucket=3, fast_span_min=5, slow_span_min=30
    )

    # Build 1-minute panel from annotated swaps
    # Treat 30 bps (fee_tier == 3000) as high-fee linear tier vs 5 bps (fee_tier == 500)
    markets_30bps = (
        swaps.loc[swaps["fee_tier"] == 3000, "market"].unique().tolist()
    )
    panel_swaps = build_minute_panel(annotated, pre_split, treated_markets=markets_30bps)

    # Compare 5 bps vs 30 bps Slow_EMA & Fast_Momentum participation (post-split and full window)
    tier_comparison: Dict[str, Any] = {}
    for tier_label, fee_val in [("5bps_linear", 500), ("30bps_linear", 3000)]:
        sub_swaps = annotated[annotated["fee_tier"] == fee_val]
        post_swaps = sub_swaps[sub_swaps["timestamp_utc"] >= pre_split]
        tot_vol = float(post_swaps["size_usd"].sum())
        slow_vol = float(post_swaps.loc[post_swaps["wallet_bucket"] == "Slow_EMA", "size_usd"].sum())
        fast_vol = float(
            post_swaps.loc[post_swaps["wallet_bucket"] == "Fast_Momentum", "size_usd"].sum()
        )
        new_vol = float(post_swaps.loc[post_swaps["is_new_post_shock_wallet"], "size_usd"].sum())

        sub_panel = panel_swaps[panel_swaps["market"].isin(sub_swaps["market"].unique())]
        post_panel = sub_panel[sub_panel["post"] == 1.0]

        tier_comparison[tier_label] = {
            "n_swaps_total": int(len(sub_swaps)),
            "n_swaps_post_split": int(len(post_swaps)),
            "n_unique_wallets_post_split": int(post_swaps["wallet_id"].nunique()),
            "n_slow_wallets_post_split": int(
                post_swaps.loc[post_swaps["wallet_bucket"] == "Slow_EMA", "wallet_id"].nunique()
            ),
            "n_fast_wallets_post_split": int(
                post_swaps.loc[post_swaps["wallet_bucket"] == "Fast_Momentum", "wallet_id"].nunique()
            ),
            "slow_flow_share_post_split": float(slow_vol / tot_vol) if tot_vol > 0 else 0.0,
            "fast_flow_share_post_split": float(fast_vol / tot_vol) if tot_vol > 0 else 0.0,
            "new_wallet_flow_share_post_split": float(new_vol / tot_vol) if tot_vol > 0 else 0.0,
            "mean_active_slow_wallets_per_min": float(post_panel["active_slow_wallets"].mean())
            if len(post_panel) > 0
            else 0.0,
            "mean_abs_x_bps_post_split": float(post_panel["abs_x_bps"].mean())
            if len(post_panel) > 0
            else 0.0,
        }

    # Signed-flow regression on pre-built uniswap_arb_1m_panel.csv.gz on MPS GPU
    upanel = pd.read_csv(UNI_PANEL_PATH)
    upanel["timestamp_utc"] = pd.to_datetime(upanel["timestamp_utc"], utc=True)
    upanel = upanel.sort_values(["market", "timestamp_utc"]).reset_index(drop=True)
    upanel["minute_ts"] = upanel["timestamp_utc"]
    upanel["log_f"] = np.log(upanel["oracle_or_ref_price"].astype(np.float64))
    upanel["r_anchor_bps"] = upanel.groupby("market")["log_f"].diff().fillna(0.0) * 1e4
    upanel["x_bps_next"] = upanel.groupby("market")["x_bps"].shift(-1)
    upanel["signed_flow_musd"] = (upanel["buy_usd"] - upanel["sell_usd"]) / 1e6
    upanel["day"] = upanel["minute_ts"].dt.strftime("%Y-%m-%d")
    upanel["market_day"] = upanel["market"].astype(str) + "_" + upanel["day"]
    upanel["hour_of_day"] = upanel["minute_ts"].dt.hour
    upanel["date_hour_block"] = upanel["minute_ts"].dt.strftime("%Y-%m-%d_%H")

    stationarity = check_stationarity_and_summary(upanel)

    ureg = upanel.dropna(subset=["x_bps_next", "signed_flow_musd", "r_anchor_bps", "x_bps"]).reset_index(
        drop=True
    )
    fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl = _encode_fe_and_clusters(
        ureg, fe1_col="market_day", fe2_col="hour_of_day", cluster_col="date_hour_block"
    )
    X_u = ureg[["signed_flow_musd", "r_anchor_bps", "x_bps"]].to_numpy(dtype=np.float64)
    y_u = ureg["x_bps_next"].to_numpy(dtype=np.float64)

    parity = verify_cpu_gpu_parity(y_u, X_u, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl, tol=1e-3)
    res_u, _, _, _, _ = fit_twfe_cluster_mps(
        y_u, X_u, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_cl, device=device
    )

    gmx_did = gmx_results["test5_full"]["did_family"]
    test8_summary = {
        "uniswap_linear_fee_tiers": tier_comparison,
        "gmx_smooth_impact_did_reference": {
            "TestC_active_slow_wallets": gmx_did["TestC_active_slow_wallets"],
            "TestC_slow_flow_share": gmx_did["TestC_slow_flow_share"],
            "TestC_new_wallet_flow_share": gmx_did["TestC_new_wallet_flow_share"],
        },
    }

    return {
        "n_retained_swaps": int(len(swaps)),
        "pre_split_ts": str(pre_split),
        "pre_split_wallet_buckets": wallet_stats["wallet_bucket"].value_counts().to_dict(),
        "stationarity": stationarity,
        "test8_linear_vs_smooth_cost_curve": test8_summary,
        "signed_flow_regression": {
            "n_obs": res_u.n_obs,
            "n_clusters_date_hour": res_u.n_clusters,
            "delta_signed_flow_musd": {
                "coef": float(res_u.beta[0]),
                "se": float(res_u.se_cluster[0]),
                "t_stat": float(res_u.t_stats[0]),
                "p_value": float(res_u.p_values[0]),
            },
            "phi_r_anchor_bps": {
                "coef": float(res_u.beta[1]),
                "se": float(res_u.se_cluster[1]),
                "t_stat": float(res_u.t_stats[1]),
                "p_value": float(res_u.p_values[1]),
            },
            "rho_x_bps": {
                "coef": float(res_u.beta[2]),
                "se": float(res_u.se_cluster[2]),
                "t_stat": float(res_u.t_stats[2]),
                "p_value": float(res_u.p_values[2]),
            },
        },
        "cpu_gpu_parity": parity,
    }


def main() -> None:
    t0 = time.perf_counter()
    device = get_mps_device()
    print(f"Running Test 8 + dYdX v4 & Uniswap v3 checks on {device}...")

    with open(GMX_RESULTS_PATH) as f:
        gmx_results = json.load(f)

    dydx_res = run_dydx_checks()
    uni_res = run_uniswap_and_test8(gmx_results)

    elapsed = time.perf_counter() - t0
    out = {
        "mps_available": True,
        "runtime_seconds": float(elapsed),
        "dydx_v4": dydx_res,
        "uniswap_v3_and_test8": uni_res,
    }
    with open(OUT_PATH, "w") as f:
        json.dump(out, f, indent=2, default=str)

    print(f"Completed in {elapsed:.2f} s. Saved to {OUT_PATH}")


if __name__ == "__main__":
    main()
