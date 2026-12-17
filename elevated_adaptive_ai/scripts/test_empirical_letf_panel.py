#!/usr/bin/env python3
"""
Clean econometric empirical test for "What Public Prices Certify" (Sections 3.3, 6.5, 7.3).

Fixes the three referee catches from route2_daily_fullscale.py:
  1. Explicitly distinguishes daily tracking-return wedge (r_LETF - L * r_und) from level
     ETF-NAV premium (p_t - NAV_t) instead of mislabeling tracking-return autocorrelation as S.
  2. Adds ETF fixed effects and exact Liang-Zeger date-clustered standard errors (pure NumPy/SciPy,
     no statsmodels dependency) so |L(L-1)| does not absorb cross-ETF leverage scaling.
  3. Drops the neural-network classifier and directly tests Theorem 6.9(ii) vs. Prop. 3.6(iii):
     whether signed predetermined rebalancing / underlying return news predicts next-day ETF
     wedge continuation (under-reaction drift) vs. reversal (inventory risk premium).

Usage:
  Live 2010-present US Leveraged ETF panel (requires yfinance):
      python3 test_empirical_letf_panel.py
  Offline synthetic verification (no internet required):
      python3 test_empirical_letf_panel.py --smoke
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import numpy as np
import pandas as pd
from scipy.stats import norm

PAIRS = [
    {"letf": "SSO", "und": "SPY", "L": 2.0},
    {"letf": "SPXL", "und": "SPY", "L": 3.0},
    {"letf": "SDS", "und": "SPY", "L": -2.0},
    {"letf": "TQQQ", "und": "QQQ", "L": 3.0},
    {"letf": "SQQQ", "und": "QQQ", "L": -3.0},
]
START_DATE = "2010-02-15"


def ols_fe_date_clustered(df: pd.DataFrame, y_col: str, x_cols: list[str], fe_col: str = "letf", cluster_col: str = "date") -> dict:
    """Exact OLS with entity fixed effects and finite-sample Liang-Zeger date-clustered SEs."""
    dummies = pd.get_dummies(df[fe_col], drop_first=True, dtype=float)
    X_df = pd.concat([pd.Series(1.0, index=df.index, name="const"), df[x_cols].astype(float), dummies], axis=1)
    names = list(X_df.columns)
    X = X_df.to_numpy()
    y = df[y_col].to_numpy(dtype=float)

    n, k = X.shape
    XtX_inv = np.linalg.inv(X.T @ X)
    beta = XtX_inv @ (X.T @ y)
    resid = y - X @ beta

    # Exact cluster-robust meat matrix
    groups = df[cluster_col].to_numpy()
    uniq_g, inv_g = np.unique(groups, return_inverse=True)
    G = len(uniq_g)
    meat = np.zeros((k, k))
    scores = X * resid[:, None]
    sum_scores = np.zeros((G, k))
    np.add.at(sum_scores, inv_g, scores)
    meat = sum_scores.T @ sum_scores

    # Standard finite-sample cluster adjustment (G/(G-1)) * ((n-1)/(n-k))
    adj = (G / max(G - 1, 1)) * ((n - 1) / max(n - k, 1))
    cov = adj * (XtX_inv @ meat @ XtX_inv)
    se = np.sqrt(np.maximum(np.diag(cov), 0.0))
    tstat = beta / np.where(se > 0, se, np.nan)
    pval = 2.0 * norm.sf(np.abs(tstat))

    ss_res = float(np.sum(resid ** 2))
    ss_tot = float(np.sum((y - y.mean()) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else np.nan

    res = {"r2": r2, "n_obs": int(n), "n_clusters": int(G), "params": {}}
    for i, nm in enumerate(names):
        if nm in x_cols:
            res["params"][nm] = {
                "coef": float(beta[i]),
                "date_clustered_se": float(se[i]),
                "t_stat": float(tstat[i]),
                "p_value": float(pval[i]),
            }
    return res


def build_synthetic_panel(seed: int = 20261217, n_days: int = 1200) -> pd.DataFrame:
    rng = np.random.default_rng(seed)
    dates = pd.bdate_range("2020-01-02", periods=n_days)
    rows = []
    for pair in PAIRS:
        lev = pair["L"]
        rmult = lev * (lev - 1.0)
        r_und = np.zeros(n_days)
        for t in range(1, n_days):
            r_und[t] = 0.08 * r_und[t - 1] + rng.normal(0.0, 0.012)
        wedge = np.zeros(n_days)
        for t in range(1, n_days):
            wedge[t] = -0.22 * wedge[t - 1] + 0.35 * rmult * (r_und[t - 1] * 100.0) + rng.normal(0.0, 12.0)
        sub = pd.DataFrame({
            "date": dates,
            "letf": pair["letf"],
            "L": lev,
            "wedge_bps": wedge,
            "wedge_next_bps": pd.Series(wedge).shift(-1).to_numpy(),
            "abs_wedge_bps": np.abs(wedge),
            "abs_wedge_next_bps": pd.Series(np.abs(wedge)).shift(-1).to_numpy(),
            "r_und_pct": r_und * 100.0,
            "abs_r_und_pct": np.abs(r_und * 100.0),
            "vol5_und_pct": pd.Series(r_und * 100.0).rolling(5).std().to_numpy(),
            "z_rebal_pct": rmult * (r_und * 100.0),
            "abs_z_rebal_pct": np.abs(rmult * (r_und * 100.0)),
        }).dropna()
        rows.append(sub)
    return pd.concat(rows, ignore_index=True).sort_values(["date", "letf"]).reset_index(drop=True)


def build_live_panel() -> pd.DataFrame:
    import yfinance as yf

    tickers = sorted({p["letf"] for p in PAIRS} | {p["und"] for p in PAIRS})
    df = yf.download(tickers, start=START_DATE, interval="1d", progress=False, auto_adjust=False)
    close = df["Close"].dropna(how="all")

    rows = []
    for pair in PAIRS:
        letf, und, lev = pair["letf"], pair["und"], pair["L"]
        rmult = lev * (lev - 1.0)
        s_letf = close[letf].dropna()
        s_und = close[und].dropna()
        idx = s_letf.index.intersection(s_und.index)
        r_letf = s_letf.loc[idx].pct_change()
        r_und = s_und.loc[idx].pct_change()
        # Daily tracking-return wedge (~ first difference of log ETF-NAV premium, NOT level x_t)
        wedge_bps = (r_letf - lev * r_und) * 10000.0
        sub = pd.DataFrame({
            "date": idx,
            "letf": letf,
            "L": lev,
            "wedge_bps": wedge_bps,
            "wedge_next_bps": wedge_bps.shift(-1),
            "abs_wedge_bps": wedge_bps.abs(),
            "abs_wedge_next_bps": wedge_bps.abs().shift(-1),
            "r_und_pct": r_und * 100.0,
            "abs_r_und_pct": (r_und * 100.0).abs(),
            "vol5_und_pct": (r_und * 100.0).rolling(5).std(),
            "z_rebal_pct": rmult * (r_und * 100.0),
            "abs_z_rebal_pct": (rmult * (r_und * 100.0)).abs(),
        }).dropna()
        rows.append(sub)
    return pd.concat(rows, ignore_index=True).sort_values(["date", "letf"]).reset_index(drop=True)


def run_tests(panel: pd.DataFrame, mode: str) -> dict:
    # Test 1: Tracking-return AR(1) with ETF fixed effects & date-clustered SEs
    t1 = ols_fe_date_clustered(panel, "wedge_next_bps", ["wedge_bps"])
    # Test 2: Exogenous rebalancing magnitude |z_rebal(t)| -> |wedge(t+1)|
    t2 = ols_fe_date_clustered(
        panel,
        "abs_wedge_next_bps",
        ["abs_z_rebal_pct", "abs_wedge_bps", "abs_r_und_pct", "vol5_und_pct"],
    )
    # Test 3: Theorem 6.9(ii) vs. Prop. 3.6(iii) directional continuation/reversal test
    t3 = ols_fe_date_clustered(
        panel,
        "wedge_next_bps",
        ["z_rebal_pct", "r_und_pct", "wedge_bps"],
    )
    return {
        "mode": mode,
        "sample_start": str(panel["date"].min().date()),
        "sample_end": str(panel["date"].max().date()),
        "n_etf_days": int(len(panel)),
        "n_trading_days": int(panel["date"].nunique()),
        "test1_tracking_return_ar1": {
            "note": "Tracking-return autocorrelation (NOT level feedback budget S)",
            **t1["params"]["wedge_bps"],
        },
        "test2_rebal_magnitude_fe": {
            "r2": t2["r2"],
            "f_stat": float(t2["params"]["abs_z_rebal_pct"]["t_stat"] ** 2),
            **t2["params"]["abs_z_rebal_pct"],
        },
        "test3_thm69_signed_drift_fe": {
            "note": "z_rebal_pct > 0 tests under-reaction continuation (Thm 6.9(ii)) vs. < 0 reversal (Prop 3.6(iii))",
            "r2": t3["r2"],
            "z_rebal_pct": t3["params"]["z_rebal_pct"],
            "r_und_pct": t3["params"]["r_und_pct"],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true", help="Run offline synthetic smoke test")
    args = parser.parse_args()

    panel = build_synthetic_panel() if args.smoke else build_live_panel()
    mode = "synthetic_smoke" if args.smoke else "live_yfinance_2010_present"
    out = run_tests(panel, mode=mode)
    if not args.smoke:
        out_path = Path(__file__).resolve().parent / "results_empirical_letf_clean.json"
        out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
