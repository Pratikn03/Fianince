#!/usr/bin/env python3
"""
First stage (five markets) of the exploratory GMX v2 leverage study, Arbitrum, May-June 2024

Unregistered and exploratory. Tests no theorem or prediction of the paper, whose wording governs (see README.md). The
appendix takes only the high-frequency fits from this script; the 17-market extension is run_full_gmx_study.py.
Schedule, constants (largest leverage offered by the web interface):
  - Wave 1 (2024-05-29 14:12 UTC): BTC/USD, ETH/USD
  - Wave 2 (2024-06-07 13:23 UTC): SOL/USD and LINK/USD to 100x, ARB/USD to 75x (this script treats all five alike)

The JSON holds every number computed here.
"""

import datetime
import gzip
import json
import math
from collections import defaultdict
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

DATA_DIR = Path(__file__).resolve().parent / "data"
OUT_DIR = Path(__file__).resolve().parent / "results"

MARKETS = {
    "BTC": {"wave": 1, "shock_ts": int(datetime.datetime(2024, 5, 29, 14, 12, 0, tzinfo=datetime.UTC).timestamp())},
    "ETH": {"wave": 1, "shock_ts": int(datetime.datetime(2024, 5, 29, 14, 12, 0, tzinfo=datetime.UTC).timestamp())},
    "SOL": {"wave": 2, "shock_ts": int(datetime.datetime(2024, 6, 7, 13, 23, 0, tzinfo=datetime.UTC).timestamp())},
    "LINK": {"wave": 2, "shock_ts": int(datetime.datetime(2024, 6, 7, 13, 23, 0, tzinfo=datetime.UTC).timestamp())},
    "ARB": {"wave": 2, "shock_ts": int(datetime.datetime(2024, 6, 7, 13, 23, 0, tzinfo=datetime.UTC).timestamp())},
}

# Windows that leave out the two rollout dates (May 29 and June 7)
W0_START = int(datetime.datetime(2024, 5, 10, 0, 0, 0, tzinfo=datetime.UTC).timestamp())
W0_END = int(datetime.datetime(2024, 5, 29, 0, 0, 0, tzinfo=datetime.UTC).timestamp())
W1_START = int(datetime.datetime(2024, 5, 30, 0, 0, 0, tzinfo=datetime.UTC).timestamp())
W1_END = int(datetime.datetime(2024, 6, 7, 0, 0, 0, tzinfo=datetime.UTC).timestamp())
W2_START = int(datetime.datetime(2024, 6, 8, 0, 0, 0, tzinfo=datetime.UTC).timestamp())
W2_END = int(datetime.datetime(2024, 6, 25, 0, 0, 0, tzinfo=datetime.UTC).timestamp())


def assign_window(ts: np.ndarray) -> np.ndarray:
    w = np.full(len(ts), -1, dtype=np.int8)
    w[(ts >= W0_START) & (ts < W0_END)] = 0
    w[(ts >= W1_START) & (ts < W1_END)] = 1
    w[(ts >= W2_START) & (ts < W2_END)] = 2
    return w


def load_all_markets() -> pd.DataFrame:
    frames = []
    for sym, meta in MARKETS.items():
        path = DATA_DIR / f"gmx_v2_{sym.lower()}_20240510_20240625.jsonl.gz"
        rows = []
        with gzip.open(path, "rt", encoding="utf-8") as gz:
            for line in gz:
                rows.append(json.loads(line))
        df = pd.DataFrame(rows)
        df["market"] = sym
        df["wave"] = meta["wave"]
        df["shock_ts"] = meta["shock_ts"]
        df["window"] = assign_window(df["ts"].to_numpy())
        # Valid leverage only on increases with positive collateral and realistic bounds
        lev = df["leverage"].to_numpy(dtype=float)
        is_inc = (df["type"] == "increase").to_numpy()
        valid_lev = is_inc & (lev >= 0.1) & (lev <= 150.0)
        df["valid_lev"] = np.where(valid_lev, lev, np.nan)
        df["is_gt55x"] = np.where(valid_lev, (lev > 55.0).astype(float), np.nan)
        df["is_gt75x"] = np.where(valid_lev, (lev > 75.0).astype(float), np.nan)
        df["is_liq"] = (df["order_type"] == 7).astype(float)
        df["hour_bin"] = df["ts"] // 3600
        df["day_bin"] = df["ts"] // 86400
        frames.append(df)
    return pd.concat(frames, ignore_index=True)


def date_block_bootstrap_did(
    panel: pd.DataFrame,
    outcome: str,
    treat_col: str,
    n_boot: int = 1999,
    seed: int = 20261210,
) -> dict:
    """
    Two-way fixed effects (market + hour_bin) difference-in-differences with a bootstrap that resamples calendar days
    (multinomial day weights). It allows for dependence across markets within a day, not within a market over days, so
    the intervals are too narrow: the limit varies over five markets.
    """
    sub = panel[["market", "hour_bin", "day_bin", outcome, treat_col]].dropna().copy()
    if len(sub) < 20:
        return {"beta": None, "se_day_boot": None, "ci95": [None, None], "p_two_sided": None, "n_obs": len(sub)}

    y_all = sub[outcome].to_numpy(dtype=float)
    d_all = sub[treat_col].to_numpy(dtype=float)
    mkt_codes = pd.Categorical(sub["market"]).codes.astype(np.int64)
    hr_codes = pd.Categorical(sub["hour_bin"]).codes.astype(np.int64)
    day_codes = pd.Categorical(sub["day_bin"]).codes.astype(np.int64)
    n_m = int(mkt_codes.max()) + 1
    n_h = int(hr_codes.max()) + 1
    n_days = int(day_codes.max()) + 1

    def fit_twfe_weighted(obs_w: np.ndarray) -> float:
        # Weighted least squares by 12 rounds of alternating demeaning, weights obs_w >= 0
        # Because hour_bin is nested inside day_bin, giving duplicated days separate hour FEs
        # is the same as weighting every observation in day c by its multiplicity w_c.
        y = y_all.copy()
        d = d_all.copy()
        h_wsum = np.bincount(hr_codes, weights=obs_w, minlength=n_h)
        h_wsum_safe = np.where(h_wsum > 0, h_wsum, 1.0)
        m_wsum = np.bincount(mkt_codes, weights=obs_w, minlength=n_m)
        m_wsum_safe = np.where(m_wsum > 0, m_wsum, 1.0)
        for _ in range(12):
            y -= (np.bincount(hr_codes, weights=obs_w * y, minlength=n_h) / h_wsum_safe)[hr_codes]
            d -= (np.bincount(hr_codes, weights=obs_w * d, minlength=n_h) / h_wsum_safe)[hr_codes]
            y -= (np.bincount(mkt_codes, weights=obs_w * y, minlength=n_m) / m_wsum_safe)[mkt_codes]
            d -= (np.bincount(mkt_codes, weights=obs_w * d, minlength=n_m) / m_wsum_safe)[mkt_codes]
        denom = float(np.sum(obs_w * d * d))
        if denom < 1e-12:
            return float("nan")
        return float(np.sum(obs_w * d * y) / denom)

    ones = np.ones(len(sub), dtype=float)
    beta = fit_twfe_weighted(ones)

    rng = np.random.default_rng(seed)
    boots = np.empty(n_boot, dtype=float)
    probs = np.full(n_days, 1.0 / n_days)
    for b in range(n_boot):
        day_w = rng.multinomial(n_days, probs).astype(float)
        boots[b] = fit_twfe_weighted(day_w[day_codes])
    boots = boots[np.isfinite(boots)]
    se = float(np.std(boots, ddof=1)) if len(boots) > 10 else float("nan")
    ci = [float(np.percentile(boots, 2.5)), float(np.percentile(boots, 97.5))] if len(boots) > 10 else [None, None]
    p_val = float(2.0 * min(np.mean(boots <= 0.0), np.mean(boots >= 0.0))) if len(boots) > 10 else None
    return {
        "beta": round(beta, 6) if np.isfinite(beta) else None,
        "se_day_boot": round(se, 6) if np.isfinite(se) else None,
        "ci95": [round(ci[0], 6), round(ci[1], 6)] if ci[0] is not None else [None, None],
        "p_two_sided": round(min(1.0, p_val), 5) if p_val is not None else None,
        "n_obs": int(len(sub)),
        "n_days": int(n_days),
    }


def run_test_1_staggered_did(df: pd.DataFrame) -> dict:
    """Hourly difference-in-differences across the five markets (descriptive; none of them stays unchanged)."""
    # Build market x hour panel on windows 0, 1 and 2 (rollout dates left out)
    clean = df[df["window"].isin([0, 1, 2])].copy()
    clean["abs_basis_bps"] = clean["basis_bps"].abs()
    clean["treated_active"] = (
        ((clean["wave"] == 1) & (clean["window"].isin([1, 2])))
        | ((clean["wave"] == 2) & (clean["window"] == 2))
    ).astype(float)

    grp = clean.groupby(["market", "wave", "window", "hour_bin", "day_bin", "treated_active"], as_index=False).agg(
        n_trades=("id", "count"),
        n_inc=("valid_lev", lambda s: int(s.notna().sum())),
        share_gt55x=("is_gt55x", "mean"),
        share_gt75x=("is_gt75x", "mean"),
        mean_lev=("valid_lev", "mean"),
        p95_lev=("valid_lev", lambda s: float(np.nanpercentile(s, 95)) if s.notna().any() else np.nan),
        volume_usd=("size_delta_usd", "sum"),
        liq_share=("is_liq", "mean"),
        abs_basis_bps=("abs_basis_bps", "mean"),
        abs_net_flow_usd=("signed_flow_usd", lambda s: abs(float(s.sum()))),
    )
    grp["log_volume"] = np.log1p(grp["volume_usd"])
    grp["log_abs_net_flow"] = np.log1p(grp["abs_net_flow_usd"])

    # Summary means by wave x window
    summary = {}
    for wave in [1, 2]:
        summary[f"wave{wave}"] = {}
        for w in [0, 1, 2]:
            sub = clean[(clean["wave"] == wave) & (clean["window"] == w)]
            vlev = sub["valid_lev"].dropna()
            summary[f"wave{wave}"][f"W{w}"] = {
                "n_trades": int(len(sub)),
                "n_valid_inc": int(len(vlev)),
                "unique_wallets": int(sub["account"].nunique()),
                "share_gt55x": round(float((vlev > 55).mean()), 5) if len(vlev) else None,
                "share_gt75x": round(float((vlev > 75).mean()), 5) if len(vlev) else None,
                "mean_lev": round(float(vlev.mean()), 3) if len(vlev) else None,
                "p95_lev": round(float(np.percentile(vlev, 95)), 3) if len(vlev) else None,
                "liq_share": round(float(sub["is_liq"].mean()), 5) if len(sub) else None,
                "mean_abs_basis_bps": round(float(sub["abs_basis_bps"].dropna().mean()), 4) if sub["abs_basis_bps"].notna().any() else None,
            }

    outcomes = ["share_gt55x", "share_gt75x", "p95_lev", "mean_lev", "log_volume", "log_abs_net_flow", "liq_share", "abs_basis_bps"]

    # 1. Wave 1 (W0 vs W1: BTC/ETH raised, SOL/LINK/ARB not yet raised)
    p_w01 = grp[grp["window"].isin([0, 1])].copy()
    did_wave1 = {y: date_block_bootstrap_did(p_w01, y, "treated_active") for y in outcomes}

    # 2. Wave 2 (W1 vs W2: SOL/LINK/ARB raised; the comparison markets BTC/ETH are already raised)
    p_w12 = grp[grp["window"].isin([1, 2])].copy()
    p_w12["wave2_turnon"] = ((p_w12["wave"] == 2) & (p_w12["window"] == 2)).astype(float)
    did_wave2 = {y: date_block_bootstrap_did(p_w12, y, "wave2_turnon") for y in outcomes}

    # 3. Pooled two-way fixed-effects regression across W0 + W1 + W2 (mixes the comparisons above)
    did_pooled = {y: date_block_bootstrap_did(grp, y, "treated_active") for y in outcomes}

    # 4. Split check inside W0 (May 10-19 vs May 20-28, Wave 1 vs Wave 2)
    p_pre = grp[grp["window"] == 0].copy()
    mid_ts = int(datetime.datetime(2024, 5, 20, 0, 0, 0, tzinfo=datetime.UTC).timestamp()) // 3600
    p_pre["placebo_treat"] = ((p_pre["wave"] == 1) & (p_pre["hour_bin"] >= mid_ts)).astype(float)
    pretrend_placebo = {y: date_block_bootstrap_did(p_pre, y, "placebo_treat") for y in outcomes}

    return {
        "summary_by_wave_window": summary,
        "did_wave1_W1_vs_W0": did_wave1,
        "did_wave2_W2_vs_W1": did_wave2,
        "did_pooled_staggered": did_pooled,
        "pretrend_placebo_W0": pretrend_placebo,
    }


def run_test_2_wallet_incidence(df: pd.DataFrame) -> dict:
    """
    Which addresses take up the higher limit. Cohorts from W0 increases (May 10-28, before either change), thresholds
    chosen during the study:
      H: largest W0 leverage >= 35x      (key "H_cap_constrained_ge35x"; whether the limit bound them is not observed)
      M: largest W0 leverage in [15x, 35x)
      L: largest W0 leverage < 15x       (key "L_unconstrained_lt15x")
    A gap between H and L includes reversion to the mean and is partly expected by construction.
    """
    w0 = df[df["window"] == 0]
    w0_inc = w0[w0["valid_lev"].notna()]
    wallet_pre = w0_inc.groupby("account").agg(
        pre_max_lev=("valid_lev", "max"),
        pre_mean_lev=("valid_lev", "mean"),
        pre_n_inc=("valid_lev", "count"),
        pre_vol_usd=("size_delta_usd", "sum"),
    )

    def label_cohort(max_lev: float) -> str:
        if max_lev >= 35.0:
            return "H_cap_constrained_ge35x"
        if max_lev >= 15.0:
            return "M_mid_15_35x"
        return "L_unconstrained_lt15x"

    wallet_pre["cohort"] = wallet_pre["pre_max_lev"].map(label_cohort)
    cohort_map = wallet_pre["cohort"].to_dict()

    # Post-treatment window per market (W1+W2 for Wave 1; W2 for Wave 2)
    is_post_mkt = ((df["wave"] == 1) & (df["window"].isin([1, 2]))) | ((df["wave"] == 2) & (df["window"] == 2))
    is_pre_mkt = (df["window"] == 0)

    df_post = df[is_post_mkt].copy()
    df_post["cohort"] = df_post["account"].map(cohort_map).fillna("NEW_post_shock_wallet")

    # 1. Volume and records above 55x after the change by W0 cohort; "NEW_post_shock_wallet" = no W0 increase in these five
    # markets (says nothing about relabeling)
    post_gt55 = df_post[df_post["is_gt55x"] == 1.0]
    tot_gt55_trades = len(post_gt55)
    tot_gt55_vol = float(post_gt55["size_delta_usd"].sum())
    post_decomp = {}
    for coh, g in post_gt55.groupby("cohort"):
        post_decomp[coh] = {
            "n_gt55x_trades": int(len(g)),
            "share_gt55x_trades": round(len(g) / max(1, tot_gt55_trades), 4),
            "gt55x_volume_usd": round(float(g["size_delta_usd"].sum()), 2),
            "share_gt55x_volume": round(float(g["size_delta_usd"].sum()) / max(1e-9, tot_gt55_vol), 4),
            "unique_wallets": int(g["account"].nunique()),
        }

    # 2. Wallets with an increase both before and after the change (a selected group)
    pre_w = df[is_pre_mkt & df["valid_lev"].notna()].groupby("account").agg(
        pre_mean_lev=("valid_lev", "mean"),
        pre_max_lev=("valid_lev", "max"),
        pre_gt55=("is_gt55x", "mean"),
        pre_vol=("size_delta_usd", "sum"),
        pre_n=("id", "count"),
    )
    post_w = df[is_post_mkt & df["valid_lev"].notna()].groupby("account").agg(
        post_mean_lev=("valid_lev", "mean"),
        post_max_lev=("valid_lev", "max"),
        post_gt55=("is_gt55x", "mean"),
        post_vol=("size_delta_usd", "sum"),
        post_n=("id", "count"),
    )
    # Also include liquidation rates across ALL orders (not just increases)
    pre_liq = df[is_pre_mkt].groupby("account")["is_liq"].mean().rename("pre_liq")
    post_liq = df[is_post_mkt].groupby("account")["is_liq"].mean().rename("post_liq")

    panel_w = pre_w.join(post_w, how="inner").join(pre_liq).join(post_liq)
    panel_w["cohort"] = panel_w["pre_max_lev"].map(label_cohort)
    panel_w["d_mean_lev"] = panel_w["post_mean_lev"] - panel_w["pre_mean_lev"]
    panel_w["d_max_lev"] = panel_w["post_max_lev"] - panel_w["pre_max_lev"]
    panel_w["d_gt55"] = panel_w["post_gt55"] - panel_w["pre_gt55"]
    panel_w["d_log_vol"] = np.log1p(panel_w["post_vol"]) - np.log1p(panel_w["pre_vol"])
    panel_w["d_liq"] = panel_w["post_liq"] - panel_w["pre_liq"]

    cohort_stats = {}
    for coh in ["H_cap_constrained_ge35x", "M_mid_15_35x", "L_unconstrained_lt15x"]:
        g = panel_w[panel_w["cohort"] == coh]
        cohort_stats[coh] = {
            "n_returning_wallets": int(len(g)),
            "pre_mean_lev": round(float(g["pre_mean_lev"].mean()), 3),
            "post_mean_lev": round(float(g["post_mean_lev"].mean()), 3),
            "d_mean_lev": round(float(g["d_mean_lev"].mean()), 3),
            "d_max_lev": round(float(g["d_max_lev"].mean()), 3),
            "post_gt55_share": round(float(g["post_gt55"].mean()), 4),
            "d_log_vol": round(float(g["d_log_vol"].mean()), 4),
            "d_liq_rate": round(float(g["d_liq"].mean()), 5),
        }

    # Welch t and Mann-Whitney U statistics, H against L (unclustered)
    gH = panel_w[panel_w["cohort"] == "H_cap_constrained_ge35x"]
    gL = panel_w[panel_w["cohort"] == "L_unconstrained_lt15x"]
    h_vs_l_tests = {}
    for col in ["d_mean_lev", "d_max_lev", "d_gt55", "d_log_vol", "d_liq"]:
        t_stat, p_t = stats.ttest_ind(gH[col].dropna(), gL[col].dropna(), equal_var=False)
        u_stat, p_u = stats.mannwhitneyu(gH[col].dropna(), gL[col].dropna(), alternative="two-sided")
        h_vs_l_tests[col] = {
            "diff_H_minus_L": round(float(gH[col].mean() - gL[col].mean()), 5),
            "welch_t": round(float(t_stat), 3),
            "welch_p": float(f"{p_t:.3e}"),
            "mw_p": float(f"{p_u:.3e}"),
        }

    return {
        "n_w0_wallets_total": int(len(wallet_pre)),
        "w0_cohort_counts": {k: int(v) for k, v in wallet_pre["cohort"].value_counts().items()},
        "post_gt55x_decomposition_incl_new_wallets": post_decomp,
        "within_wallet_panel_stats": cohort_stats,
        "H_vs_L_heterogeneity_tests": h_vs_l_tests,
    }


def ols_nw(y: np.ndarray, X: np.ndarray, max_lag: int = 6) -> dict:
    """OLS with Newey-West HAC standard errors."""
    n, k = X.shape
    if n <= k + 5:
        return {"beta": [None] * k, "se": [None] * k, "t": [None] * k, "r2": None, "n": n}
    xtx_inv = np.linalg.pinv(X.T @ X)
    beta = xtx_inv @ (X.T @ y)
    resid = y - X @ beta
    # Newey-West meat
    S = np.zeros((k, k))
    for i in range(n):
        xi = X[i : i + 1].T
        S += (resid[i] ** 2) * (xi @ xi.T)
    for lag in range(1, min(max_lag, n - 1) + 1):
        w = 1.0 - lag / (max_lag + 1.0)
        Gl = np.zeros((k, k))
        for i in range(lag, n):
            Gl += resid[i] * resid[i - lag] * np.outer(X[i], X[i - lag])
        S += w * (Gl + Gl.T)
    cov = xtx_inv @ S @ xtx_inv
    se = np.sqrt(np.maximum(np.diag(cov), 1e-18))
    tstat = beta / se
    ss_tot = float(np.sum((y - np.mean(y)) ** 2))
    r2 = 1.0 - float(np.sum(resid ** 2)) / ss_tot if ss_tot > 1e-15 else 0.0
    return {
        "beta": [round(float(b), 6) for b in beta],
        "se": [round(float(s), 6) for s in se],
        "t": [round(float(t), 3) for t in tstat],
        "r2": round(r2, 5),
        "n": int(n),
    }


def run_test_3_highfreq_rules(df: pd.DataFrame) -> dict:
    """
    Descriptive autoregressions of cohort flow, u_{g,t} = r_g u_{g,t-1} + w_g x_{t-1}, on BTC and ETH at 5-minute,
    15-minute and 1-hour bars. x is the gap between execution and oracle price, on GMX a contract-computed impact term and
    not a pricing error set by a market. Also reported:
      - |r_H - r_L|, the difference of two imprecise estimates (and the same by number of records)
      - realized price impact per dollar, H against L
      - the same equation with the lagged return in place of x
    The fits are outside the assumptions of the paper's theorems; no inference about its barrier is drawn from them.
    """
    # Wallet labels from W0 ("Algo" = at least 15 records in W0, "Retail" = fewer; the names are labels, not findings)
    w0 = df[df["window"] == 0]
    w0_lev = w0[w0["valid_lev"].notna()].groupby("account")["valid_lev"].max()
    w0_cnt = w0.groupby("account")["id"].count()
    lev_cohort = {a: ("H" if v >= 35.0 else ("M" if v >= 15.0 else "L")) for a, v in w0_lev.items()}
    freq_cohort = {a: ("Algo_ge15" if c >= 15 else "Retail_lt15") for a, c in w0_cnt.items()}

    results = {"markets": {}, "price_impact_homogeneity": {}}

    for sym in ["BTC", "ETH"]:
        sub = df[df["market"] == sym].copy()
        sub["lev_coh"] = sub["account"].map(lev_cohort).fillna("New")
        sub["freq_coh"] = sub["account"].map(freq_cohort).fillna("New")

        # Realized price impact per dollar across cohorts (|priceImpactUsd| / sizeDeltaUsd in bps)
        nz = sub[(sub["size_delta_usd"] >= 100.0) & (sub["window"] == 0)].copy()
        nz["imp_bps"] = (nz["price_impact_usd"].abs() / nz["size_delta_usd"]) * 1e4
        imp_summary = {}
        for c in ["H", "M", "L"]:
            g = nz[nz["lev_coh"] == c]["imp_bps"]
            imp_summary[c] = {"n": int(len(g)), "mean_bps": round(float(g.mean()), 4), "median_bps": round(float(g.median()), 4)}
        gH_imp = nz[nz["lev_coh"] == "H"]["imp_bps"]
        gL_imp = nz[nz["lev_coh"] == "L"]["imp_bps"]
        t_imp, p_imp = stats.ttest_ind(gH_imp, gL_imp, equal_var=False)
        results["price_impact_homogeneity"][sym] = {
            "cohorts": imp_summary,
            "H_vs_L_diff_bps": round(float(gH_imp.mean() - gL_imp.mean()), 4),
            "welch_t": round(float(t_imp), 3),
            "welch_p": float(f"{p_imp:.3e}"),
        }

        results["markets"][sym] = {}
        for bar_sec, bar_name in [(300, "5min"), (900, "15min"), (3600, "1hour")]:
            bar_res = {}
            for w_label, w_vals in [("W0_pre", [0]), ("W12_post", [1, 2])]:
                wsub = sub[sub["window"].isin(w_vals)].copy()
                t0 = int(wsub["ts"].min()) // bar_sec * bar_sec
                t1 = int(wsub["ts"].max()) // bar_sec * bar_sec
                grid = np.arange(t0, t1 + bar_sec, bar_sec)
                wsub["bar"] = (wsub["ts"] // bar_sec) * bar_sec

                # Aggregate bar variables: last exec price, VWAP basis_bps, total signed flow
                agg = wsub.groupby("bar").agg(
                    last_px=("exec_price_raw", "last"),
                    last_idx=("index_price_raw", "last"),
                    basis_bps=("basis_bps", "mean"),
                    agg_flow=("signed_flow_usd", "sum"),
                ).reindex(grid)
                agg["agg_flow"] = agg["agg_flow"].fillna(0.0)
                agg["last_px"] = agg["last_px"].ffill()
                agg["basis_bps"] = agg["basis_bps"].ffill().fillna(0.0)
                # Log return in bps
                agg["ret_bps"] = np.log(agg["last_px"] / agg["last_px"].shift(1)) * 1e4
                agg["ret_bps"] = agg["ret_bps"].replace([np.inf, -np.inf], np.nan).fillna(0.0)

                # Cohort signed flows (standardized by std of non-zero or overall bar flow)
                coh_flows = {}
                for col_name, groups in [("lev_coh", ["H", "M", "L"]), ("freq_coh", ["Algo_ge15", "Retail_lt15"])]:
                    for gname in groups:
                        s = wsub[wsub[col_name] == gname].groupby("bar")["signed_flow_usd"].sum().reindex(grid).fillna(0.0)
                        coh_flows[gname] = s.to_numpy(dtype=float)

                # Standardize x_basis and x_ret so w_g is comparable (flow in $100k per standard deviation of the gap or return)
                x_basis = agg["basis_bps"].to_numpy(dtype=float)
                x_ret = agg["ret_bps"].to_numpy(dtype=float)
                sd_b = float(np.std(x_basis)) or 1.0
                sd_r = float(np.std(x_ret)) or 1.0
                xb = x_basis / sd_b
                xr = x_ret / sd_r

                fits = {}
                for name, flow in [("Aggregate", agg["agg_flow"].to_numpy(dtype=float))] + list(coh_flows.items()):
                    # Scale flow by $100k
                    u = flow / 1e5
                    # Model 1: u_t = c + r u_{t-1} + w_basis * basis_{t-1}
                    X1 = np.column_stack([np.ones(len(u) - 1), u[:-1], xb[:-1]])
                    f1 = ols_nw(u[1:], X1, max_lag=6)
                    # Model 2: u_t = c + r u_{t-1} + w_ret * ret_{t-1}
                    X2 = np.column_stack([np.ones(len(u) - 1), u[:-1], xr[:-1]])
                    f2 = ols_nw(u[1:], X2, max_lag=6)
                    # The equation for the gap itself is fitted after this loop
                    fits[name] = {
                        "basis_rule": {"r": f1["beta"][1], "r_se": f1["se"][1], "r_t": f1["t"][1], "w": f1["beta"][2], "w_se": f1["se"][2], "w_t": f1["t"][2], "r2": f1["r2"]},
                        "ret_rule": {"r": f2["beta"][1], "r_se": f2["se"][1], "r_t": f2["t"][1], "w": f2["beta"][2], "w_se": f2["se"][2], "w_t": f2["t"][2], "r2": f2["r2"]},
                    }

                # Basis equation: x_t = c + a x_{t-1} + kappa * U_{t-1}
                u_agg = agg["agg_flow"].to_numpy(dtype=float) / 1e5
                X_eq = np.column_stack([np.ones(len(xb) - 1), xb[:-1], u_agg[:-1]])
                f_eq = ols_nw(xb[1:], X_eq, max_lag=6)

                # Difference of the fitted lag coefficients between cohorts
                rH = fits["H"]["basis_rule"]["r"]
                rL = fits["L"]["basis_rule"]["r"]
                rA = fits["Algo_ge15"]["basis_rule"]["r"]
                rR = fits["Retail_lt15"]["basis_rule"]["r"]
                d_eta_HL = abs(rH - rL) if (rH is not None and rL is not None) else None
                d_eta_AR = abs(rA - rR) if (rA is not None and rR is not None) else None

                # "paper1_2cohort_wall_HL_inv_deta6" below is the fitted gap to the power -6. It is not used in the paper: the gap has
                # no usable precision and the cohorts are sorted on leverage, not on memory
                bar_res[w_label] = {
                    "n_bars": int(len(grid)),
                    "basis_sd_bps": round(sd_b, 4),
                    "ret_sd_bps": round(sd_r, 4),
                    "basis_ar1_eq": {"a": f_eq["beta"][1], "a_se": f_eq["se"][1], "kappa": f_eq["beta"][2], "kappa_se": f_eq["se"][2], "kappa_t": f_eq["t"][2], "r2": f_eq["r2"]},
                    "delta_eta_H_vs_L": round(d_eta_HL, 5) if d_eta_HL is not None else None,
                    "delta_eta_Algo_vs_Retail": round(d_eta_AR, 5) if d_eta_AR is not None else None,
                    "paper1_2cohort_wall_HL_inv_deta6": round(d_eta_HL ** (-6), 1) if (d_eta_HL and d_eta_HL > 1e-4) else None,
                    "cohort_fits": fits,
                }
            results["markets"][sym][bar_name] = bar_res
    return results


def run_test_4_cross_market_oos(df: pd.DataFrame) -> dict:
    """
    Correlations across five markets between W0 statistics and later leverage. In sample, five observations, no
    prediction is made; not used in the paper.
    """
    w0 = df[df["window"] == 0]
    w0_lev = w0[w0["valid_lev"].notna()].groupby("account")["valid_lev"].max()
    is_H = {a: (v >= 35.0) for a, v in w0_lev.items()}

    rows = []
    for sym, meta in MARKETS.items():
        s0 = df[(df["market"] == sym) & (df["window"] == 0)]
        post_w = [1, 2] if meta["wave"] == 1 else [2]
        sp = df[(df["market"] == sym) & (df["window"].isin(post_w))]

        # Share of W0 volume and increases from cohort H (>= 35x)
        s0_inc = s0[s0["valid_lev"].notna()].copy()
        s0_inc["is_H"] = s0_inc["account"].map(is_H).fillna(False)
        w0_H_trade_share = float(s0_inc["is_H"].mean())
        w0_H_vol_share = float(s0_inc.loc[s0_inc["is_H"], "size_delta_usd"].sum() / max(1.0, s0_inc["size_delta_usd"].sum()))

        # Market-level W0 statistics: hourly return volatility and mean absolute gap
        h0 = s0.groupby("hour_bin").agg(px=("exec_price_raw", "last"), basis=("basis_bps", "mean"))
        h0["ret"] = np.log(h0["px"] / h0["px"].shift(1)) * 1e4
        w0_ret_vol = float(h0["ret"].dropna().std())
        w0_abs_basis = float(s0["basis_bps"].abs().dropna().mean())
        w0_vol_usd = float(s0["size_delta_usd"].sum())

        # Outcomes after the change
        post_gt55 = float(sp["is_gt55x"].dropna().mean())
        post_gt75 = float(sp["is_gt75x"].dropna().mean())
        d_mean_lev = float(sp["valid_lev"].dropna().mean() - s0["valid_lev"].dropna().mean())
        d_liq = float(sp["is_liq"].mean() - s0["is_liq"].mean())

        rows.append({
            "market": sym,
            "wave": meta["wave"],
            "w0_tagged_H_trade_share": round(w0_H_trade_share, 4),
            "w0_tagged_H_vol_share": round(w0_H_vol_share, 4),
            "w0_price_ret_vol_bps": round(w0_ret_vol, 3),
            "w0_price_abs_basis_bps": round(w0_abs_basis, 3),
            "w0_agg_vol_M": round(w0_vol_usd / 1e6, 2),
            "post_gt55x_share": round(post_gt55, 4),
            "post_gt75x_share": round(post_gt75, 4),
            "d_mean_lev": round(d_mean_lev, 3),
            "d_liq_rate": round(d_liq, 5),
        })
    rdf = pd.DataFrame(rows)
    corrs = {}
    for pred in ["w0_tagged_H_trade_share", "w0_tagged_H_vol_share", "w0_price_ret_vol_bps", "w0_price_abs_basis_bps"]:
        corrs[pred] = {}
        for y in ["post_gt55x_share", "post_gt75x_share", "d_mean_lev", "d_liq_rate"]:
            r_p, p_p = stats.pearsonr(rdf[pred], rdf[y])
            r_s, p_s = stats.spearmanr(rdf[pred], rdf[y])
            corrs[pred][y] = {"pearson_r": round(float(r_p), 4), "pearson_p": round(float(p_p), 4), "spearman_rho": round(float(r_s), 4)}
    return {"market_table": rows, "cross_market_correlations_N5": corrs}


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("Loading downloaded GMX v2 Arbitrum dataset...", flush=True)
    df = load_all_markets()
    print(f"Loaded {len(df):,} total position changes across {df['account'].nunique():,} unique wallets.", flush=True)

    print("1. Hourly difference-in-differences and split check...", flush=True)
    t1 = run_test_1_staggered_did(df)

    print("2. Within-wallet contrasts...", flush=True)
    t2 = run_test_2_wallet_incidence(df)

    print("3. High-frequency descriptive fits (5m / 15m / 1h)...", flush=True)
    t3 = run_test_3_highfreq_rules(df)

    print("4. Correlations across the five markets...", flush=True)
    t4 = run_test_4_cross_market_oos(df)

    # Key names and label values below are kept as first saved; README.md says what they mean.
    out = {
        "metadata": {
            "dataset": "GMX v2 Arbitrum On-Chain Perpetuals (May 10 - June 25, 2024)",
            "status": "EXPLORATORY_POST_CLOSURE_PILOT",
            "total_trades": int(len(df)),
            "unique_wallets_all_markets": int(df["account"].nunique()),
            "windows_utc": {
                "W0_pre_both": ["2024-05-10T00:00:00Z", "2024-05-29T00:00:00Z"],
                "W1_wave1_only": ["2024-05-30T00:00:00Z", "2024-06-07T00:00:00Z"],
                "W2_both_treated": ["2024-06-08T00:00:00Z", "2024-06-25T00:00:00Z"],
            },
        },
        "test1_staggered_did": t1,
        "test2_wallet_incidence": t2,
        "test3_highfreq_rules": t3,
        "test4_cross_market_oos": t4,
    }
    out_path = OUT_DIR / "gmx_v2_empirical_pilot_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved full results to {out_path}", flush=True)

    # Concise console summary
    print("\n=== 1. Hourly regression, pooled, five markets (intervals by resampled days, too narrow) ===")
    for k, v in t1["did_pooled_staggered"].items():
        print(f"  {k:18s}: beta={v['beta']}  se={v['se_day_boot']}  ci95={v['ci95']}  p={v['p_two_sided']}")
    print("\n=== 1b. Wave 1 (W1 vs W0: BTC/ETH vs SOL/LINK/ARB, not yet raised) ===")
    for k, v in t1["did_wave1_W1_vs_W0"].items():
        print(f"  {k:18s}: beta={v['beta']}  se={v['se_day_boot']}  ci95={v['ci95']}  p={v['p_two_sided']}")
    print("\n=== 1c. Split check inside W0 ===")
    for k in ["share_gt55x", "p95_lev", "mean_lev", "liq_share", "abs_basis_bps"]:
        v = t1["pretrend_placebo_W0"][k]
        print(f"  {k:18s}: beta={v['beta']}  p={v['p_two_sided']}")

    print("\n=== 2. Within-wallet changes by W0 cohort (H >=35x, L <15x) ===")
    for coh, st in t2["within_wallet_panel_stats"].items():
        print(f"  {coh:25s}: n={st['n_returning_wallets']:4d} pre={st['pre_mean_lev']:5.1f}x -> post={st['post_mean_lev']:5.1f}x (d_lev={st['d_mean_lev']:+6.2f}x, d_max={st['d_max_lev']:+6.2f}x, post>55x={st['post_gt55_share']:.3f}, d_liq={st['d_liq_rate']:+.4f})")
    for col, tst in t2["H_vs_L_heterogeneity_tests"].items():
        print(f"  H vs L {col:12s}: diff={tst['diff_H_minus_L']:+.4f}  t={tst['welch_t']:.2f}  p={tst['welch_p']:.2e}")
    print("\n=== 2b. Volume above 55x after the change by W0 cohort ===")
    for coh, st in t2["post_gt55x_decomposition_incl_new_wallets"].items():
        print(f"  {coh:25s}: trades={st['n_gt55x_trades']:5d} ({100*st['share_gt55x_trades']:5.1f}%) vol_share={100*st['share_gt55x_volume']:5.1f}% wallets={st['unique_wallets']}")

    print("\n=== 3. High-frequency descriptive fits (15min, W0 vs W12) ===")
    for sym in ["BTC", "ETH"]:
        print(f"  [{sym}] Price impact H vs L diff: {t3['price_impact_homogeneity'][sym]['H_vs_L_diff_bps']:+.4f} bps (p={t3['price_impact_homogeneity'][sym]['welch_p']:.2e})")
        for wl in ["W0_pre", "W12_post"]:
            b15 = t3["markets"][sym]["15min"][wl]
            eq = b15["basis_ar1_eq"]
            print(f"  [{sym} 15min {wl}] bars={b15['n_bars']} basis_AR1 a={eq['a']} kappa={eq['kappa']} (t={eq['kappa_t']}) d_eta(H,L)={b15['delta_eta_H_vs_L']} d_eta(Algo,Ret)={b15['delta_eta_Algo_vs_Retail']}")
            for cname in ["Aggregate", "H", "L", "Algo_ge15", "Retail_lt15"]:
                br = b15["cohort_fits"][cname]["basis_rule"]
                rr = b15["cohort_fits"][cname]["ret_rule"]
                print(f"    {cname:12s}: basis(r={br['r']:+.3f} t={br['r_t']:+.1f}, w={br['w']:+.3f} t={br['w_t']:+.1f}) | ret(w={rr['w']:+.3f} t={rr['w_t']:+.1f})")


if __name__ == "__main__":
    main()
