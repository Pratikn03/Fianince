#!/usr/bin/env python3
"""
Test 3: Intraday 3:45-4:00 PM ET Rebalancing Window DiD & Placebo/Reversal Checks.

Tests whether the leveraged ETF (LETF) intraday tracking-return wedge
    w_{i,t} = (r^{LETF}_{i,t} - L_i * r^{und}_{i,t}) * 10000  (bps)
responds differentially to predetermined cumulative rebalancing pressure
    Z^{intraday}_{i,t-1} = L_i * (L_i - 1) * R^{cum}_{i,t-1}
during the 15:45-16:00 ET closing rebalancing window (D^{close}_t = 1{15:45 <= t < 16:00}),
using ETF x day fixed effects and date-clustered standard errors.

Also runs:
  1. Next-morning reversal check (09:30-10:00 ET wedge on prior-day 15:45-16:00 ET Z^{intraday}).
  2. 12:00-12:15 ET placebo window DiD check.
  3. 1-minute bar (last 7 days) robustness check.

Usage:
  source .venv/bin/activate
  python3 elevated_adaptive_ai/scripts/test3_intraday_rebal_window.py
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pandas as pd
import yfinance as yf
from scipy.stats import t as student_t

PAIRS = [
    {"letf": "SSO", "und": "SPY", "L": 2.0},
    {"letf": "SPXL", "und": "SPY", "L": 3.0},
    {"letf": "SDS", "und": "SPY", "L": -2.0},
    {"letf": "TQQQ", "und": "QQQ", "L": 3.0},
    {"letf": "SQQQ", "und": "QQQ", "L": -3.0},
]
TICKERS = ["TQQQ", "SQQQ", "QQQ", "SPXL", "SSO", "SDS", "SPY"]
OUT_PATH = Path(__file__).resolve().parent / "results_test3_intraday_rebal.json"


def fetch_intraday_close(period: str, interval: str) -> pd.DataFrame:
    """Download intraday bars via yfinance and filter strictly to 09:30-16:00 ET."""
    raw = yf.download(
        TICKERS,
        period=period,
        interval=interval,
        auto_adjust=True,
        progress=False,
    )
    if raw.empty:
        raise RuntimeError(f"yfinance returned empty DataFrame for period={period}, interval={interval}")
    close = raw["Close"].copy()
    if close.index.tz is None:
        close.index = close.index.tz_localize("America/New_York")
    else:
        close.index = close.index.tz_convert("America/New_York")

    # Filter strictly to regular trading hours [09:30, 16:00)
    hhmm = close.index.hour * 100 + close.index.minute
    close = close.loc[(hhmm >= 930) & (hhmm < 1600)].sort_index()
    return close


def build_intraday_panel(
    close: pd.DataFrame,
    bar_minutes: int,
    min_bars_per_day: int,
) -> tuple[pd.DataFrame, dict]:
    """
    Construct the ETF-bar panel with R^{cum}, Z^{intraday}, w_{i,t}, and window dummies.
    Drops half-days (< min_bars_per_day complete bars) and missing-bar timestamps.
    """
    # Compute prior-day official RTH close per ticker before dropping half-days
    # (on half-days like Black Friday, the 12:55 bar is the actual prior-day close).
    close_clean_rows = close.dropna(how="any")
    daily_last = close_clean_rows.groupby(close_clean_rows.index.date).last()
    prev_day_map = {}
    dates_sorted = list(daily_last.index)
    for idx in range(1, len(dates_sorted)):
        prev_day_map[dates_sorted[idx]] = daily_last.loc[dates_sorted[idx - 1]]

    # Identify half-days and missing-bar timestamps
    counts_per_day = close.groupby(close.index.date).apply(lambda df: int(df.notna().all(axis=1).sum()))
    half_days = [str(d) for d, cnt in counts_per_day.items() if cnt < min_bars_per_day]
    valid_days = {d for d, cnt in counts_per_day.items() if cnt >= min_bars_per_day and d in prev_day_map}

    n_missing_ts = int(close.isna().any(axis=1).sum())
    close_rth = close_clean_rows.loc[pd.Series(close_clean_rows.index.date, index=close_clean_rows.index).isin(valid_days)].copy()

    expected_delta = pd.Timedelta(minutes=bar_minutes)
    records = []
    for pair in PAIRS:
        letf = pair["letf"]
        und = pair["und"]
        lev = pair["L"]

        sub = pd.DataFrame(
            {
                "p_letf": close_rth[letf],
                "p_und": close_rth[und],
            },
            index=close_rth.index,
        )
        sub["date"] = sub.index.date
        sub["p_und_prev_close"] = sub["date"].map(lambda d: float(prev_day_map[d][und]))
        sub["r_cum"] = (sub["p_und"] / sub["p_und_prev_close"]) - 1.0
        sub["z_intraday"] = lev * (lev - 1.0) * sub["r_cum"]

        # Within-day exact bar-to-bar returns (no overnight jump, no gap across missing bars)
        dt_diff = sub.index.to_series().diff()
        same_day = sub["date"] == sub["date"].shift(1)
        contiguous = same_day & (dt_diff == expected_delta)

        sub["r_letf"] = np.where(contiguous, (sub["p_letf"] / sub["p_letf"].shift(1)) - 1.0, np.nan)
        sub["r_und"] = np.where(contiguous, (sub["p_und"] / sub["p_und"].shift(1)) - 1.0, np.nan)
        sub["w_bps"] = (sub["r_letf"] - lev * sub["r_und"]) * 10000.0
        sub["z_lag"] = np.where(contiguous, sub["z_intraday"].shift(1), np.nan)
        sub["w_lag"] = sub["w_bps"].shift(1).where(contiguous & contiguous.shift(1, fill_value=False))

        sub["hhmm"] = sub.index.hour * 100 + sub.index.minute
        sub["d_close"] = ((sub["hhmm"] >= 1545) & (sub["hhmm"] < 1600)).astype(float)
        sub["d_placebo"] = ((sub["hhmm"] >= 1200) & (sub["hhmm"] < 1215)).astype(float)
        sub["letf"] = letf
        sub["und"] = und
        sub["L"] = lev
        sub["date_str"] = sub["date"].astype(str)
        sub["etf_day"] = sub["letf"] + "_" + sub["date_str"]
        sub["r_und_bps"] = sub["r_und"] * 10000.0
        sub["abs_r_und_bps"] = np.abs(sub["r_und_bps"])

        records.append(sub.dropna(subset=["w_bps", "z_lag"]))

    panel = pd.concat(records, axis=0).sort_index()
    meta = {
        "bar_minutes": bar_minutes,
        "n_raw_timestamps": int(len(close)),
        "n_missing_bar_timestamps_dropped": n_missing_ts,
        "half_days_dropped": half_days,
        "n_trading_days_in_panel": int(panel["date_str"].nunique()),
        "date_start": str(panel["date_str"].min()),
        "date_end": str(panel["date_str"].max()),
        "n_obs": int(len(panel)),
        "n_etf_day_fe": int(panel["etf_day"].nunique()),
    }
    return panel, meta


def within_fe_cluster_ols(
    df: pd.DataFrame,
    y_col: str,
    x_cols: list[str],
    fe_col: str,
    cluster_col: str,
) -> dict:
    """
    Exact two-way / entity-day within-transformation OLS with finite-sample
    Liang-Zeger cluster-robust standard errors.
    """
    work = df[[y_col, *x_cols, fe_col, cluster_col]].dropna().copy()
    n = len(work)
    k = len(x_cols)
    fe_groups = work[fe_col].to_numpy()
    n_fe = int(pd.Series(fe_groups).nunique())

    # Demean y and X within fe_col
    cols = [y_col, *x_cols]
    demeaned = work[cols] - work.groupby(fe_col)[cols].transform("mean")
    y = demeaned[y_col].to_numpy(dtype=float)
    X = demeaned[x_cols].to_numpy(dtype=float)

    XtX_inv = np.linalg.inv(X.T @ X)
    beta = XtX_inv @ (X.T @ y)
    resid = y - X @ beta

    # Cluster-robust meat matrix
    clusters = work[cluster_col].to_numpy()
    uniq_c, inv_c = np.unique(clusters, return_inverse=True)
    G = len(uniq_c)
    scores = X * resid[:, None]
    sum_scores = np.zeros((G, k))
    np.add.at(sum_scores, inv_c, scores)
    meat = sum_scores.T @ sum_scores

    dof_resid = max(n - k - n_fe, 1)
    adj = (G / max(G - 1, 1)) * ((n - 1) / dof_resid)
    cov = adj * (XtX_inv @ meat @ XtX_inv)
    se = np.sqrt(np.maximum(np.diag(cov), 0.0))
    tstat = beta / np.where(se > 0, se, np.nan)
    pval = 2.0 * student_t.sf(np.abs(tstat), df=max(G - 1, 1))

    ss_res = float(np.sum(resid ** 2))
    ss_tot = float(np.sum(y ** 2))
    within_r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else np.nan

    params = {}
    for i, nm in enumerate(x_cols):
        params[nm] = {
            "coef": float(beta[i]),
            "cluster_se": float(se[i]),
            "t_stat": float(tstat[i]),
            "p_value": float(pval[i]),
        }

    return {
        "n_obs": int(n),
        "n_fe": int(n_fe),
        "n_clusters": int(G),
        "within_r2": float(within_r2),
        "params": params,
    }


def run_did_suite(panel: pd.DataFrame) -> dict:
    """Run baseline DiD, controlled DiD, and 12:00-12:15 placebo DiD."""
    df = panel.copy()
    df["z_x_close"] = df["z_lag"] * df["d_close"]
    df["z_x_placebo"] = df["z_lag"] * df["d_placebo"]

    baseline = within_fe_cluster_ols(
        df,
        y_col="w_bps",
        x_cols=["z_lag", "d_close", "z_x_close"],
        fe_col="etf_day",
        cluster_col="date_str",
    )

    controlled = within_fe_cluster_ols(
        df.dropna(subset=["w_lag"]),
        y_col="w_bps",
        x_cols=["z_lag", "d_close", "z_x_close", "w_lag", "r_und_bps", "abs_r_und_bps"],
        fe_col="etf_day",
        cluster_col="date_str",
    )

    # Placebo 12:00-12:15 ET (both excluding closing window and controlling for closing window)
    placebo_excl_close = within_fe_cluster_ols(
        df.loc[df["d_close"] == 0.0],
        y_col="w_bps",
        x_cols=["z_lag", "d_placebo", "z_x_placebo"],
        fe_col="etf_day",
        cluster_col="date_str",
    )

    placebo_with_close = within_fe_cluster_ols(
        df,
        y_col="w_bps",
        x_cols=["z_lag", "d_close", "z_x_close", "d_placebo", "z_x_placebo"],
        fe_col="etf_day",
        cluster_col="date_str",
    )

    return {
        "baseline_did": baseline,
        "controlled_did": controlled,
        "placebo_1200_1215_excl_close": placebo_excl_close,
        "placebo_1200_1215_joint": placebo_with_close,
    }


def run_next_morning_reversal(panel: pd.DataFrame) -> dict:
    """
    Next-morning reversal check:
    Regress next-day 09:30-10:00 ET wedge w_{i,t} on prior-day 15:45-16:00 ET Z^{intraday}.
    Tests both bar-level (09:35-09:55 bars) and morning-window mean wedge with ETF FE,
    clustered by date.
    """
    # Prior-day closing Z^{intraday}: mean of z_intraday over 15:45-15:55 on day d-1
    close_z = (
        panel.loc[panel["d_close"] == 1.0]
        .groupby(["letf", "date_str"])["z_intraday"]
        .mean()
        .reset_index()
        .sort_values(["letf", "date_str"])
    )
    close_z["prev_close_z"] = close_z.groupby("letf")["z_intraday"].shift(1)
    close_z = close_z.dropna(subset=["prev_close_z"])[["letf", "date_str", "prev_close_z"]]

    morning = panel.loc[(panel["hhmm"] >= 930) & (panel["hhmm"] < 1000)].copy()
    morning = morning.merge(close_z, on=["letf", "date_str"], how="inner")

    bar_level = within_fe_cluster_ols(
        morning,
        y_col="w_bps",
        x_cols=["prev_close_z"],
        fe_col="letf",
        cluster_col="date_str",
    )

    morning_mean = (
        morning.groupby(["letf", "date_str"], as_index=False)
        .agg(w_bps_mean=("w_bps", "mean"), w_bps_sum=("w_bps", "sum"), prev_close_z=("prev_close_z", "first"))
    )
    window_mean = within_fe_cluster_ols(
        morning_mean,
        y_col="w_bps_mean",
        x_cols=["prev_close_z"],
        fe_col="letf",
        cluster_col="date_str",
    )
    window_cum = within_fe_cluster_ols(
        morning_mean,
        y_col="w_bps_sum",
        x_cols=["prev_close_z"],
        fe_col="letf",
        cluster_col="date_str",
    )

    return {
        "morning_bar_level_0935_0955": bar_level,
        "morning_window_mean_0935_0955": window_mean,
        "morning_window_cum_0935_0955": window_cum,
    }


def main() -> None:
    # 1. Primary 60-day 5-minute panel
    close_5m = fetch_intraday_close(period="60d", interval="5m")
    panel_5m, meta_5m = build_intraday_panel(close_5m, bar_minutes=5, min_bars_per_day=70)
    did_5m = run_did_suite(panel_5m)
    rev_5m = run_next_morning_reversal(panel_5m)

    # Summary stats by window
    summary_5m = {
        "mean_w_bps_close_window": float(panel_5m.loc[panel_5m["d_close"] == 1.0, "w_bps"].mean()),
        "std_w_bps_close_window": float(panel_5m.loc[panel_5m["d_close"] == 1.0, "w_bps"].std()),
        "mean_w_bps_non_close": float(panel_5m.loc[panel_5m["d_close"] == 0.0, "w_bps"].mean()),
        "std_w_bps_non_close": float(panel_5m.loc[panel_5m["d_close"] == 0.0, "w_bps"].std()),
        "mean_abs_z_lag": float(panel_5m["z_lag"].abs().mean()),
        "std_z_lag": float(panel_5m["z_lag"].std()),
    }

    # 2. Robustness: 7-day 1-minute panel
    close_1m = fetch_intraday_close(period="7d", interval="1m")
    panel_1m, meta_1m = build_intraday_panel(close_1m, bar_minutes=1, min_bars_per_day=300)
    did_1m = run_did_suite(panel_1m)

    results = {
        "test": "Test 3: Intraday 3:45-4:00 PM ET Rebalancing Window",
        "primary_5m_60d": {
            "meta": meta_5m,
            "summary": summary_5m,
            "did": did_5m,
            "next_morning_reversal": rev_5m,
        },
        "robustness_1m_7d": {
            "meta": meta_1m,
            "did": did_1m,
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2))
    print(f"Saved results to {OUT_PATH}")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
