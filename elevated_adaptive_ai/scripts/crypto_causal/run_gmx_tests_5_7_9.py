#!/usr/bin/env python3
"""
Run Tests 5, 7, and 9 on the GMX v2 dataset using gpu_causal_engine.py on MPS GPU.

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_gmx_tests_5_7_9.json
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np
import pandas as pd
from scipy import stats

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from gpu_causal_engine import (
    _normalize_side,
    build_minute_panel,
    fit_pre_shock_wallet_buckets,
    fit_twfe_cluster_mps,
    get_mps_device,
    run_full_causal_suite,
)

DATA_PATH = SCRIPT_DIR / "data" / "gmx_v2_trades.csv.gz"
OUT_PATH = SCRIPT_DIR / "results_gmx_tests_5_7_9.json"
SHOCK_TS_STR = "2024-06-07T13:12:14+00:00"
TREATED_MARKETS = ["BTC", "BTC_PLUS", "ETH", "ETH_PLUS", "SOL", "LINK"]


def _compute_realized_wallet_metrics(
    trades_sub: pd.DataFrame,
    min_trades: int = 5,
    fast_span_min: int = 5,
) -> pd.DataFrame:
    """Compute realized per-wallet rho_order_w and r_ema_fast_w on a trade slice."""
    if len(trades_sub) == 0:
        return pd.DataFrame(columns=["wallet_id", "n_trades", "rho_order_w", "r_ema_fast_w"])

    df = trades_sub.sort_values(["market", "timestamp_utc"]).copy()
    df["minute_ts"] = df["timestamp_utc"].dt.floor("1min")

    anchor_1m = (
        df.groupby(["market", "minute_ts"], as_index=False)["oracle_or_ref_price"]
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

    merged = df.merge(
        anchor_1m[["market", "minute_ts", "ema_fast"]],
        on=["market", "minute_ts"],
        how="left",
    )
    merged["ema_fast"] = merged["ema_fast"].fillna(0.0)
    merged = merged.sort_values(["wallet_id", "timestamp_utc"])

    rows: List[Dict[str, Any]] = []
    for wid, grp in merged.groupby("wallet_id", sort=False):
        n_tr = len(grp)
        if n_tr < min_trades:
            continue
        s = grp["signed_side"].to_numpy(dtype=np.float64)
        ef = grp["ema_fast"].to_numpy(dtype=np.float64)
        rho = (
            float(np.corrcoef(s[:-1], s[1:])[0, 1])
            if np.std(s[:-1]) > 1e-12 and np.std(s[1:]) > 1e-12
            else 0.0
        )
        r_fast = (
            float(np.corrcoef(s, ef)[0, 1])
            if np.std(s) > 1e-12 and np.std(ef) > 1e-12
            else 0.0
        )
        rows.append(
            {
                "wallet_id": wid,
                "n_trades": n_tr,
                "rho_order_w": rho,
                "r_ema_fast_w": r_fast,
            }
        )
    return pd.DataFrame(rows)


def run_test_7(
    annotated_trades: pd.DataFrame,
    wallet_stats: pd.DataFrame,
    shock_dt: pd.Timestamp,
) -> Dict[str, Any]:
    """
    Test 7:
      (a) Strategic Relabeling / Sybil Births: hourly birth rate & new-wallet flow share DiD
          (after 7-day burn-in) + post-shock is_new_post_shock_wallet share.
      (b) Pre-shock EMA tag accuracy decay across post-shock Weeks 1, 2, 3.
    """
    device = get_mps_device()
    df = annotated_trades.copy()
    df["timestamp_utc"] = pd.to_datetime(df["timestamp_utc"], utc=True)
    df["hour_ts"] = df["timestamp_utc"].dt.floor("1h")
    df["abs_size_usd"] = df["size_usd"].astype(np.float64).abs()

    # Wallet first-seen timestamp for symmetric birth-rate DiD
    first_seen = df.groupby("wallet_id")["timestamp_utc"].transform("min")
    df["is_birth_trade"] = df["timestamp_utc"] == first_seen
    burnin_end = df["timestamp_utc"].min() + pd.Timedelta(days=7)

    # Identify wallets that appear post-burnin and trade >= 3 times (HF births)
    w_counts = df.groupby("wallet_id")["timestamp_utc"].count()
    hf_wallets = set(w_counts[w_counts >= 3].index.tolist())
    df["is_hf_birth_trade"] = df["is_birth_trade"] & df["wallet_id"].isin(hf_wallets)

    post_burnin = df[df["timestamp_utc"] >= burnin_end].copy()
    post_burnin["birth_wid"] = np.where(post_burnin["is_birth_trade"], post_burnin["wallet_id"], None)
    post_burnin["birth_vol"] = np.where(post_burnin["is_birth_trade"], post_burnin["abs_size_usd"], 0.0)
    post_burnin["hf_birth_wid"] = np.where(
        post_burnin["is_hf_birth_trade"], post_burnin["wallet_id"], None
    )

    hourly = post_burnin.groupby(["hour_ts", "market"], as_index=False).agg(
        total_vol=("abs_size_usd", "sum"),
        new_births=("birth_wid", "nunique"),
        hf_births=("hf_birth_wid", "nunique"),
        birth_vol=("birth_vol", "sum"),
        n_trades=("wallet_id", "count"),
    )
    hourly["birth_vol_share"] = (hourly["birth_vol"] / hourly["total_vol"].replace(0.0, np.nan)).fillna(0.0)
    hourly["post"] = (hourly["hour_ts"] >= shock_dt).astype(np.float64)
    hourly["treated"] = hourly["market"].isin(set(TREATED_MARKETS)).astype(np.float64)
    hourly["did"] = hourly["post"] * hourly["treated"]
    hourly["day"] = hourly["hour_ts"].dt.strftime("%Y-%m-%d")
    hourly["hour_of_day"] = hourly["hour_ts"].dt.hour

    mkt_idx, mkt_u = pd.factorize(hourly["market"], sort=True)
    day_idx, day_u = pd.factorize(hourly["day"], sort=True)
    # Cluster by day
    X_h = hourly[["did"]].to_numpy(dtype=np.float64)

    births_did = {}
    for col in ["new_births", "hf_births", "birth_vol_share"]:
        res, _, _, _, _ = fit_twfe_cluster_mps(
            hourly[col].to_numpy(dtype=np.float64),
            X_h,
            mkt_idx,
            day_idx,
            day_idx,
            len(mkt_u),
            len(day_u),
            len(day_u),
            device=device,
        )
        births_did[col] = {
            "coef": float(res.beta[0]),
            "se": float(res.se_cluster[0]),
            "t_stat": float(res.t_stats[0]),
            "p_value": float(res.p_values[0]),
            "n_obs": res.n_obs,
            "n_clusters": res.n_clusters,
        }

    # Post-shock is_new_post_shock_wallet summary (treated vs control)
    post_only = df[df["timestamp_utc"] >= shock_dt].copy()
    post_only["treated"] = post_only["market"].isin(set(TREATED_MARKETS))
    sybil_summary = {}
    for grp_name, mask in [("treated", post_only["treated"]), ("control", ~post_only["treated"])]:
        sub = post_only[mask]
        tot_vol = float(sub["abs_size_usd"].sum())
        new_vol = float(sub.loc[sub["is_new_post_shock_wallet"], "abs_size_usd"].sum())
        sybil_summary[grp_name] = {
            "n_trades": int(len(sub)),
            "n_new_wallets": int(sub.loc[sub["is_new_post_shock_wallet"], "wallet_id"].nunique()),
            "n_total_wallets": int(sub["wallet_id"].nunique()),
            "new_wallet_trade_share": float(sub["is_new_post_shock_wallet"].mean()),
            "new_wallet_volume_share": float(new_vol / tot_vol) if tot_vol > 0 else 0.0,
        }

    # Part 7b: Pre-shock EMA tag accuracy decay (pre wallets with >= 10 trades)
    pre_eligible = wallet_stats[wallet_stats["n_trades_pre"] >= 10].copy()
    weeks = [
        ("week_1", shock_dt, shock_dt + pd.Timedelta(days=7)),
        ("week_2", shock_dt + pd.Timedelta(days=7), shock_dt + pd.Timedelta(days=14)),
        ("week_3", shock_dt + pd.Timedelta(days=14), df["timestamp_utc"].max() + pd.Timedelta(seconds=1)),
    ]

    tag_decay: Dict[str, Any] = {"n_pre_eligible_wallets": int(len(pre_eligible))}
    for w_name, w_start, w_end in weeks:
        w_trades = df[(df["timestamp_utc"] >= w_start) & (df["timestamp_utc"] < w_end)]
        realized = _compute_realized_wallet_metrics(w_trades, min_trades=5, fast_span_min=5)
        merged_w = pre_eligible.merge(realized, on="wallet_id", suffixes=("_pre", "_post"))
        if len(merged_w) >= 5:
            r_ema, p_ema = stats.pearsonr(merged_w["r_ema_fast_w_pre"], merged_w["r_ema_fast_w_post"])
            r_rho, p_rho = stats.pearsonr(merged_w["rho_order_w_pre"], merged_w["rho_order_w_post"])
            sp_ema, sp_ema_p = stats.spearmanr(merged_w["r_ema_fast_w_pre"], merged_w["r_ema_fast_w_post"])
            tag_decay[w_name] = {
                "n_active_wallets": int(len(merged_w)),
                "pearson_r_ema_fast": float(r_ema),
                "pearson_p_ema_fast": float(p_ema),
                "spearman_r_ema_fast": float(sp_ema),
                "spearman_p_ema_fast": float(sp_ema_p),
                "pearson_r_rho_order": float(r_rho),
                "pearson_p_rho_order": float(p_rho),
            }
        else:
            tag_decay[w_name] = {"n_active_wallets": int(len(merged_w)), "note": "insufficient_wallets"}

    return {
        "hourly_birth_did": births_did,
        "post_shock_sybil_summary": sybil_summary,
        "ema_tag_decay": tag_decay,
    }


def _spectral_metrics(x: np.ndarray) -> Tuple[float, float]:
    """Compute dominant FFT frequency (cycles/min) and high-freq power share (>0.1 cycles/min)."""
    if len(x) < 16 or np.std(x) < 1e-12:
        return 0.0, 0.0
    xc = x - np.mean(x)
    fft_vals = np.fft.rfft(xc)
    power = np.abs(fft_vals) ** 2
    freqs = np.fft.rfftfreq(len(xc), d=1.0)  # cycles per minute
    # Exclude DC component (index 0)
    if len(power) <= 1:
        return 0.0, 0.0
    power_ac = power[1:]
    freqs_ac = freqs[1:]
    tot_p = float(np.sum(power_ac))
    if tot_p <= 1e-18:
        return 0.0, 0.0
    dom_freq = float(freqs_ac[int(np.argmax(power_ac))])
    hf_share = float(np.sum(power_ac[freqs_ac > 0.1]) / tot_p)
    return dom_freq, hf_share


def _fit_ols_1d(X: np.ndarray, y: np.ndarray) -> Tuple[np.ndarray, float, float, float]:
    """Return (beta, r2, aic, rss)."""
    n, k = X.shape
    beta, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
    resid = y - X @ beta
    rss = float(np.sum(resid ** 2))
    tss = float(np.sum((y - np.mean(y)) ** 2))
    r2 = 1.0 - rss / tss if tss > 1e-18 else 0.0
    aic = n * np.log(max(rss / n, 1e-18)) + 2 * k
    return beta, r2, aic, rss


def run_test_9(
    annotated_trades: pd.DataFrame,
    panel: pd.DataFrame,
    wallet_stats: pd.DataFrame,
) -> Dict[str, Any]:
    """
    Test 9: Multi-Horizon Crowding Cliff across all 17 GMX v2 markets.
    Computes J_hat_m (Fast_Momentum / positive-EMA wallet count), Var(x_{m,t}),
    lag-1 autocorr, and spectral oscillation frequency for pre and post regimes,
    then tests nonlinear threshold/cliff (piecewise hinge & step jump) vs smooth linear.
    """
    pos_ema_wallets = set(
        wallet_stats.loc[wallet_stats["r_ema_fast_w"] > 0.0, "wallet_id"].tolist()
    )
    fast_wallets = set(
        wallet_stats.loc[wallet_stats["wallet_bucket"] == "Fast_Momentum", "wallet_id"].tolist()
    )

    tr = annotated_trades.copy()
    tr["is_pos_ema"] = tr["wallet_id"].isin(pos_ema_wallets)
    tr["is_fast_bucket"] = tr["wallet_id"].isin(fast_wallets)

    market_rows: List[Dict[str, Any]] = []
    for mkt, pgrp in panel.groupby("market"):
        for regime, post_val in [("pre", 0.0), ("post", 1.0)]:
            psub = pgrp[pgrp["post"] == post_val].sort_values("minute_ts")
            tsub = tr[(tr["market"] == mkt) & ((tr["timestamp_utc"] >= pd.Timestamp(SHOCK_TS_STR)) == (post_val == 1.0))]
            x = psub["x_bps"].to_numpy(dtype=np.float64)
            var_x = float(np.var(x, ddof=1)) if len(x) > 1 else 0.0
            ac1 = float(np.corrcoef(x[:-1], x[1:])[0, 1]) if len(x) > 5 and np.std(x[:-1]) > 1e-12 else 0.0
            dom_f, hf_share = _spectral_metrics(x)
            j_pos = int(tsub.loc[tsub["is_pos_ema"], "wallet_id"].nunique())
            j_fast = int(tsub.loc[tsub["is_fast_bucket"], "wallet_id"].nunique())
            market_rows.append(
                {
                    "market": str(mkt),
                    "regime": regime,
                    "n_minutes": int(len(psub)),
                    "J_hat_pos_ema": j_pos,
                    "J_hat_fast_bucket": j_fast,
                    "var_x_bps": var_x,
                    "lag1_autocorr_x": ac1,
                    "dom_spectral_freq": dom_f,
                    "hf_spectral_share": hf_share,
                }
            )

    mdf = pd.DataFrame(market_rows)

    def _compare_models(j_vals: np.ndarray, y_vals: np.ndarray) -> Dict[str, Any]:
        n = len(y_vals)
        X_lin = np.column_stack([np.ones(n), j_vals])
        b_lin, r2_lin, aic_lin, rss_lin = _fit_ols_1d(X_lin, y_vals)

        # Grid search threshold J* over interior quantiles
        qs = np.unique(np.quantile(j_vals, np.linspace(0.15, 0.85, 29)))
        best_hinge = {"aic": np.inf}
        best_step = {"aic": np.inf}

        for j_star in qs:
            hinge = np.maximum(0.0, j_vals - j_star)
            if np.std(hinge) > 1e-12:
                X_h = np.column_stack([np.ones(n), j_vals, hinge])
                b_h, r2_h, aic_h, rss_h = _fit_ols_1d(X_h, y_vals)
                if aic_h < best_hinge["aic"]:
                    f_stat = ((rss_lin - rss_h) / 1.0) / max(rss_h / max(n - 3, 1), 1e-18)
                    f_p = float(stats.f.sf(f_stat, 1, max(n - 3, 1)))
                    best_hinge = {
                        "j_star": float(j_star),
                        "r2": float(r2_h),
                        "aic": float(aic_h),
                        "f_vs_linear": float(f_stat),
                        "f_pvalue": f_p,
                        "slope_pre_cliff": float(b_h[1]),
                        "slope_jump_post_cliff": float(b_h[2]),
                    }

            step = (j_vals >= j_star).astype(np.float64)
            if np.std(step) > 1e-12:
                X_s = np.column_stack([np.ones(n), j_vals, step])
                b_s, r2_s, aic_s, rss_s = _fit_ols_1d(X_s, y_vals)
                if aic_s < best_step["aic"]:
                    f_stat = ((rss_lin - rss_s) / 1.0) / max(rss_s / max(n - 3, 1), 1e-18)
                    f_p = float(stats.f.sf(f_stat, 1, max(n - 3, 1)))
                    best_step = {
                        "j_star": float(j_star),
                        "r2": float(r2_s),
                        "aic": float(aic_s),
                        "f_vs_linear": float(f_stat),
                        "f_pvalue": f_p,
                        "step_jump": float(b_s[2]),
                    }

        return {
            "n_obs": int(n),
            "linear": {
                "r2": float(r2_lin),
                "aic": float(aic_lin),
                "slope": float(b_lin[1]),
            },
            "piecewise_hinge": best_hinge,
            "step_jump": best_step,
        }

    pooled_var = _compare_models(
        mdf["J_hat_pos_ema"].to_numpy(dtype=np.float64),
        mdf["var_x_bps"].to_numpy(dtype=np.float64),
    )
    pooled_ac1 = _compare_models(
        mdf["J_hat_pos_ema"].to_numpy(dtype=np.float64),
        np.abs(mdf["lag1_autocorr_x"].to_numpy(dtype=np.float64)),
    )
    pre_only = mdf[mdf["regime"] == "pre"]
    pre_var = _compare_models(
        pre_only["J_hat_pos_ema"].to_numpy(dtype=np.float64),
        pre_only["var_x_bps"].to_numpy(dtype=np.float64),
    )

    return {
        "market_regime_table": market_rows,
        "crowding_cliff_pooled_var_x": pooled_var,
        "crowding_cliff_pooled_abs_ac1": pooled_ac1,
        "crowding_cliff_pre_only_var_x": pre_var,
    }


def main() -> None:
    t_start = time.perf_counter()
    device = get_mps_device()
    print(f"Running GMX v2 Tests 5, 7, 9 on {device}...")

    trades = pd.read_csv(DATA_PATH)
    trades["timestamp_utc"] = pd.to_datetime(trades["timestamp_utc"], utc=True)
    shock_dt = pd.to_datetime(SHOCK_TS_STR, utc=True)
    print(f"Loaded {len(trades):,} GMX v2 trades across {trades['market'].nunique()} markets.")

    # Pre-shock wallet bucketing (zero leakage)
    annotated, wallet_stats = fit_pre_shock_wallet_buckets(trades, shock_dt)
    print("Pre-shock wallet buckets:", wallet_stats["wallet_bucket"].value_counts().to_dict())

    # 1-min panel
    panel = build_minute_panel(annotated, shock_dt, treated_markets=TREATED_MARKETS)
    print(f"1-min panel shape: {panel.shape}")

    # Test 5: Full 17-market suite
    print("Running Test 5 (full 17 markets, B=1000 Romano-Wolf on MPS)...")
    test5_full = run_full_causal_suite(panel, shock_dt, B=1000, run_parity_check=True)

    # Test 5 Robustness: Exclude OP and DOGE
    print("Running Test 5 robustness (excluding OP and DOGE, B=1000 on MPS)...")
    panel_no_op_doge = panel[~panel["market"].isin(["OP", "DOGE"])].reset_index(drop=True)
    test5_no_op_doge = run_full_causal_suite(
        panel_no_op_doge, shock_dt, B=1000, run_parity_check=False
    )

    # Test 7: Sybil Births & EMA Tag Decay
    print("Running Test 7 (Sybil births DiD & EMA tag decay)...")
    test7 = run_test_7(annotated, wallet_stats, shock_dt)

    # Test 9: Multi-Horizon Crowding Cliff
    print("Running Test 9 (Multi-Horizon Crowding Cliff across 17 markets)...")
    test9 = run_test_9(annotated, panel, wallet_stats)

    total_elapsed = time.perf_counter() - t_start
    output = {
        "dataset": str(DATA_PATH),
        "n_trades": int(len(trades)),
        "n_markets": int(trades["market"].nunique()),
        "shock_ts": SHOCK_TS_STR,
        "treated_markets": TREATED_MARKETS,
        "wallet_bucket_counts": wallet_stats["wallet_bucket"].value_counts().to_dict(),
        "n_new_post_shock_wallets": int(
            annotated.loc[annotated["is_new_post_shock_wallet"], "wallet_id"].nunique()
        ),
        "total_runtime_seconds": float(total_elapsed),
        "test5_full": test5_full,
        "test5_excl_op_doge": test5_no_op_doge,
        "test7_relabeling_and_decay": test7,
        "test9_crowding_cliff": test9,
    }

    with open(OUT_PATH, "w") as f:
        json.dump(output, f, indent=2, default=str)

    print(f"Completed in {total_elapsed:.2f} s. Results saved to {OUT_PATH}")


if __name__ == "__main__":
    main()
