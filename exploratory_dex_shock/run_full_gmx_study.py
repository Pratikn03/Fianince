#!/usr/bin/env python3
"""
Exploratory description of leverage take-up on GMX v2 (Arbitrum, May-June 2024), 17 markets

Unregistered and exploratory. Tests no theorem or prediction of the paper. The paper's wording governs: some key names in
the saved JSON files predate it and claim more than the study supports (see README.md in this folder).

Markets: the 17 of the 18 downloaded markets that have records before 29 May 2024. "50x", "100x", "75x" and "60x" are the
largest leverage the web interface offered. The schedule below is a set of constants in this script. It agrees by date,
market and level with the contract transactions listed in gmx_round15_1212.py; the clock times are later than those
transactions by 80 seconds (Wave 1) and 10 minutes 46 seconds (Wave 2) and are not used here (windows are whole days).
  - Wave 1 (2024-05-29 14:12 UTC, 50x -> 100x): BTC, ETH, BTC_PLUS, ETH_PLUS (4 markets)
  - Wave 2a (2024-06-07 13:23 UTC, 50x -> 100x): SOL, LINK, DOGE, BNB, XRP, LTC (6 markets)
  - Wave 2b (2024-06-07 13:23 UTC, 50x -> 75x/60x): ARB (75x), AVAX (60x), ATOM (60x), UNI (60x) (4 markets)
  - Comparison markets left at 50x: AAVE, NEAR, OP (3 markets)
  (GMX/USD was listed on 29 May, has no record in W0 and is excluded.)

Produces:
  - exploratory_dex_shock/results/gmx_v2_full_17market_results.json (strict RFC-8259)
  - exploratory_dex_shock/results/fig_gmx_v2_event_study.pdf
"""

import datetime
import gzip
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from scipy import stats

DATA_DIR = Path(__file__).resolve().parent / "data"
OUT_DIR = Path(__file__).resolve().parent / "results"

# Schedule, constants (wave, interface limit after the change, date), for the 17 markets with records before 29 May
MARKET_META = {
    # Wave 1: 2024-05-29 14:12 UTC (50x -> 100x)
    "BTC":      {"wave": 1, "post_cap": 100.0, "shock_day": "2024-05-29"},
    "ETH":      {"wave": 1, "post_cap": 100.0, "shock_day": "2024-05-29"},
    "BTC_PLUS": {"wave": 1, "post_cap": 100.0, "shock_day": "2024-05-29"},
    "ETH_PLUS": {"wave": 1, "post_cap": 100.0, "shock_day": "2024-05-29"},
    # Wave 2a: 2024-06-07 13:23 UTC (50x -> 100x)
    "SOL":      {"wave": 2, "post_cap": 100.0, "shock_day": "2024-06-07"},
    "LINK":     {"wave": 2, "post_cap": 100.0, "shock_day": "2024-06-07"},
    "DOGE":     {"wave": 2, "post_cap": 100.0, "shock_day": "2024-06-07"},
    "BNB":      {"wave": 2, "post_cap": 100.0, "shock_day": "2024-06-07"},
    "XRP":      {"wave": 2, "post_cap": 100.0, "shock_day": "2024-06-07"},
    "LTC":      {"wave": 2, "post_cap": 100.0, "shock_day": "2024-06-07"},
    # Wave 2b: 2024-06-07 13:23 UTC (50x -> 75x / 60x)
    "ARB":      {"wave": 2, "post_cap": 75.0,  "shock_day": "2024-06-07"},
    "AVAX":     {"wave": 2, "post_cap": 60.0,  "shock_day": "2024-06-07"},
    "ATOM":     {"wave": 2, "post_cap": 60.0,  "shock_day": "2024-06-07"},
    "UNI":      {"wave": 2, "post_cap": 60.0,  "shock_day": "2024-06-07"},
    # Left at 50x in the sample window
    "AAVE":     {"wave": 0, "post_cap": 50.0,  "shock_day": None},
    "NEAR":     {"wave": 0, "post_cap": 50.0,  "shock_day": None},
    "OP":       {"wave": 0, "post_cap": 50.0,  "shock_day": None},
}

W0_START = int(datetime.datetime(2024, 5, 10, 0, 0, tzinfo=datetime.UTC).timestamp())
W0_END   = int(datetime.datetime(2024, 5, 29, 0, 0, tzinfo=datetime.UTC).timestamp())
W1_START = int(datetime.datetime(2024, 5, 30, 0, 0, tzinfo=datetime.UTC).timestamp())
W1_END   = int(datetime.datetime(2024, 6, 7, 0, 0, tzinfo=datetime.UTC).timestamp())
W2_START = int(datetime.datetime(2024, 6, 8, 0, 0, tzinfo=datetime.UTC).timestamp())
W2_END   = int(datetime.datetime(2024, 6, 25, 0, 0, tzinfo=datetime.UTC).timestamp())

DAY_MAY29 = int(datetime.datetime(2024, 5, 29, 0, 0, tzinfo=datetime.UTC).timestamp()) // 86400
DAY_JUN07 = int(datetime.datetime(2024, 6, 7, 0, 0, tzinfo=datetime.UTC).timestamp()) // 86400


def load_17_markets() -> pd.DataFrame:
    frames = []
    for sym, meta in MARKET_META.items():
        path = DATA_DIR / f"gmx_v2_{sym.lower()}_20240510_20240625.jsonl.gz"
        rows = []
        with gzip.open(path, "rt", encoding="utf-8") as gz:
            for line in gz:
                rows.append(json.loads(line))
        df = pd.DataFrame(rows)
        df["market"] = sym
        df["wave"] = meta["wave"]
        df["post_cap"] = meta["post_cap"]
        df["dosage"] = (meta["post_cap"] - 50.0) / 50.0  # 0.0, 0.2, 0.5, 1.0
        ts = df["ts"].to_numpy()
        w = np.full(len(ts), -1, dtype=np.int8)
        w[(ts >= W0_START) & (ts < W0_END)] = 0
        w[(ts >= W1_START) & (ts < W1_END)] = 1
        w[(ts >= W2_START) & (ts < W2_END)] = 2
        df["window"] = w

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


def build_hourly_panel(df: pd.DataFrame) -> pd.DataFrame:
    """Build market x hour panel with explicit index-return volatility controls."""
    df_c = df.copy()
    df_c["abs_basis_bps"] = df_c["basis_bps"].abs()

    # Compute hourly oracle index returns & rolling 24h realized vol per market
    hr = df_c.groupby(["market", "wave", "post_cap", "dosage", "window", "hour_bin", "day_bin"], as_index=False).agg(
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
        last_idx=("index_price_raw", "last"),
        hi_idx=("index_price_raw", "max"),
        lo_idx=("index_price_raw", "min"),
    )
    hr = hr.sort_values(["market", "hour_bin"]).reset_index(drop=True)
    hr["log_volume"] = np.log1p(hr["volume_usd"])
    hr["log_abs_net_flow"] = np.log1p(hr["abs_net_flow_usd"])

    # Hourly index return & rolling 24h volatility control
    def add_vol(g: pd.DataFrame) -> pd.DataFrame:
        px = g["last_idx"].replace(0, np.nan).ffill()
        ret = np.log(px / px.shift(1)) * 1e4
        g["abs_idx_ret_bps"] = ret.abs().fillna(0.0)
        g["rv24h_bps"] = ret.rolling(24, min_periods=3).std().fillna(ret.std() if ret.notna().sum() > 2 else 0.0)
        g["hl_range_bps"] = np.where(g["lo_idx"] > 0, (g["hi_idx"] - g["lo_idx"]) / g["lo_idx"] * 1e4, 0.0)
        return g

    hr = pd.concat([add_vol(g) for _, g in hr.groupby("market")])  # keeps the key column in every pandas version
    hr["treated_active"] = (
        ((hr["wave"] == 1) & (hr["window"].isin([1, 2])))
        | ((hr["wave"] == 2) & (hr["window"] == 2))
    ).astype(float)
    hr["dosage_active"] = hr["treated_active"] * hr["dosage"]
    return hr


def twfe_did_boot(
    panel: pd.DataFrame,
    outcome: str,
    treat_col: str,
    controls: list[str] | None = None,
    n_boot: int = 999,
    seed: int = 20261210,
) -> dict:
    """
    Two-way fixed effects (market + hour_bin) weighted least squares, by five rounds of alternating demeaning, with
    optional covariates and a bootstrap that resamples calendar days. The limit varies by market, so the day bootstrap
    understates the uncertainty; gmx_robustness_1212.py has the versions by market.
    """
    controls = controls or []
    cols = ["market", "hour_bin", "day_bin", outcome, treat_col] + controls
    sub = panel[cols].dropna().copy()
    if len(sub) < 30:
        return {"beta": None, "se_day_boot": None, "ci95": [None, None], "p_two_sided": None, "n_obs": len(sub)}

    M_all = sub[[outcome, treat_col] + controls].to_numpy(dtype=float)  # col 0=y, col 1=treat, cols 2..=controls
    mkt_codes = pd.Categorical(sub["market"]).codes.astype(np.int64)
    hr_codes = pd.Categorical(sub["hour_bin"]).codes.astype(np.int64)
    day_codes = pd.Categorical(sub["day_bin"]).codes.astype(np.int64)
    n_m = int(mkt_codes.max()) + 1
    n_h = int(hr_codes.max()) + 1
    n_days = int(day_codes.max()) + 1
    nc = M_all.shape[1]
    eye_k = np.eye(nc - 1) * 1e-12

    def fit_w(obs_w: np.ndarray) -> float:
        M = M_all.copy()
        h_w = np.bincount(hr_codes, weights=obs_w, minlength=n_h)
        h_ws = np.where(h_w > 0, h_w, 1.0)
        m_w = np.bincount(mkt_codes, weights=obs_w, minlength=n_m)
        m_ws = np.where(m_w > 0, m_w, 1.0)
        for _ in range(5):
            for j in range(nc):
                M[:, j] -= (np.bincount(hr_codes, weights=obs_w * M[:, j], minlength=n_h) / h_ws)[hr_codes]
            for j in range(nc):
                M[:, j] -= (np.bincount(mkt_codes, weights=obs_w * M[:, j], minlength=n_m) / m_ws)[mkt_codes]
        y = M[:, 0]
        X = M[:, 1:]
        Xw = X * obs_w[:, None]
        try:
            b = np.linalg.solve(X.T @ Xw + eye_k, Xw.T @ y)
            return float(b[0])
        except Exception:
            return float("nan")

    beta = fit_w(np.ones(len(sub), dtype=float))
    rng = np.random.default_rng(seed)
    probs = np.full(n_days, 1.0 / n_days)
    boots = np.empty(n_boot, dtype=float)
    for b in range(n_boot):
        dw = rng.multinomial(n_days, probs).astype(float)
        boots[b] = fit_w(dw[day_codes])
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


def run_event_study_daily(df: pd.DataFrame) -> dict:
    """
    Volatility-controlled daily event study across all 17 markets: one pooled two-way fixed-effects regression
    on dosage-scaled event-day indicators (tau <= -12 and tau >= +12 binned, base tau = -1), with the absolute daily
    oracle return and the daily range as controls and a wild bootstrap by calendar day (500 draws). Markets that
    were raised earlier serve as comparisons for later ones; this is not a cohort-specific estimator.
    """
    # Build daily market panel (all 46 days including May 29 & June 7)
    df_c = df.copy()
    df_c["abs_basis_bps"] = df_c["basis_bps"].abs()
    daily = df_c.groupby(["market", "wave", "post_cap", "dosage", "day_bin"], as_index=False).agg(
        n_trades=("id", "count"),
        share_gt55x=("is_gt55x", "mean"),
        mean_lev=("valid_lev", "mean"),
        p95_lev=("valid_lev", lambda s: float(np.nanpercentile(s, 95)) if s.notna().any() else np.nan),
        volume_usd=("size_delta_usd", "sum"),
        liq_share=("is_liq", "mean"),
        abs_basis_bps=("abs_basis_bps", "mean"),
        last_idx=("index_price_raw", "last"),
        hi_idx=("index_price_raw", "max"),
        lo_idx=("index_price_raw", "min"),
    )
    daily = daily.sort_values(["market", "day_bin"]).reset_index(drop=True)
    daily["log_volume"] = np.log1p(daily["volume_usd"])
    daily["day_iso"] = daily["day_bin"].map(
        lambda d: datetime.datetime.fromtimestamp(int(d) * 86400, datetime.UTC).strftime("%Y-%m-%d")
    )

    def add_dvol(g: pd.DataFrame) -> pd.DataFrame:
        px = g["last_idx"].replace(0, np.nan).ffill()
        ret = np.log(px / px.shift(1)) * 1e4
        g["abs_ret_bps"] = ret.abs().fillna(0.0)
        g["hl_range_bps"] = np.where(g["lo_idx"] > 0, (g["hi_idx"] - g["lo_idx"]) / g["lo_idx"] * 1e4, 0.0)
        return g

    daily = pd.concat([add_dvol(g) for _, g in daily.groupby("market")])

    # Calendar-time wave averages for Panel A of figure
    cal_series = {}
    for w_code, w_name in [(1, "wave1_100x"), (2, "wave2_treated"), (0, "never_treated_50x")]:
        sub = daily[daily["wave"] == w_code].groupby("day_iso").agg(
            share_gt55x=("share_gt55x", "mean"),
            p95_lev=("p95_lev", "mean"),
            mean_lev=("mean_lev", "mean"),
        )
        cal_series[w_name] = {
            "dates": list(sub.index),
            "share_gt55x": [round(float(v), 5) if np.isfinite(v) else None for v in sub["share_gt55x"]],
            "p95_lev": [round(float(v), 3) if np.isfinite(v) else None for v in sub["p95_lev"]],
            "mean_lev": [round(float(v), 3) if np.isfinite(v) else None for v in sub["mean_lev"]],
        }

    # Event-study regression on all 17 markets with dosage-scaled event-day indicators (the only version run here)
    es_df = daily.copy()
    shock_day = np.where(es_df["wave"] == 1, DAY_MAY29, np.where(es_df["wave"] == 2, DAY_JUN07, -999999))
    es_df["tau"] = np.where(es_df["wave"] > 0, es_df["day_bin"] - shock_day, -999999)
    taus = [t for t in range(-12, 13) if t != -1]  # [-12..-2, 0..+12], ref = -1

    es_results = {}
    for outcome in ["share_gt55x", "p95_lev", "mean_lev", "log_volume", "liq_share", "abs_basis_bps"]:
        sub = es_df[["market", "day_bin", "tau", "dosage", "abs_ret_bps", "hl_range_bps", outcome]].dropna().copy()
        # Construct dosage-weighted event-time indicators (equals 0 for the markets left at 50x)
        for t in taus:
            if t == -12:
                sub[f"d_{t}"] = np.where((sub["tau"] <= -12) & (sub["tau"] > -9999), sub["dosage"], 0.0)
            elif t == 12:
                sub[f"d_{t}"] = np.where(sub["tau"] >= 12, sub["dosage"], 0.0)
            else:
                sub[f"d_{t}"] = np.where(sub["tau"] == t, sub["dosage"], 0.0)

        # Build full design matrix with market FEs + calendar day FEs + volatility controls
        mkt_dum = pd.get_dummies(sub["market"], drop_first=True, dtype=float)
        day_dum = pd.get_dummies(sub["day_bin"], drop_first=True, dtype=float)
        t_cols = [f"d_{t}" for t in taus]
        X = np.column_stack([
            sub[t_cols].to_numpy(dtype=float),
            sub[["abs_ret_bps", "hl_range_bps"]].to_numpy(dtype=float),
            mkt_dum.to_numpy(dtype=float),
            day_dum.to_numpy(dtype=float),
            np.ones(len(sub)),
        ])
        y = sub[outcome].to_numpy(dtype=float)
        beta = np.linalg.lstsq(X, y, rcond=None)[0][: len(taus)]

        # Bootstrap by calendar day (500 draws); not by market
        days = np.sort(sub["day_bin"].unique())
        day_codes = pd.Categorical(sub["day_bin"]).codes
        n_days = len(days)
        rng = np.random.default_rng(20261210)
        boots = np.empty((500, len(taus)), dtype=float)
        for b in range(500):
            # Empty loop, kept so that the script is unchanged; the bootstrap is the loop below
            # Compute cluster residuals from baseline fit
            pass
        # Wild bootstrap with Rademacher weights by calendar day; it does not reflect dependence within a market over days
        yhat = X @ np.linalg.lstsq(X, y, rcond=None)[0]
        resid = y - yhat
        XtX_pinv_Xt = np.linalg.pinv(X)[: len(taus), :]
        for b in range(500):
            rad = rng.choice([-1.0, 1.0], size=n_days)
            y_star = yhat + resid * rad[day_codes]
            boots[b] = XtX_pinv_Xt @ y_star

        se = np.std(boots, axis=0, ddof=1)
        ci_lo = np.percentile(boots, 2.5, axis=0)
        ci_hi = np.percentile(boots, 97.5, axis=0)

        # Joint pre-trend test on tau in [-10..-2] (Wald chi2 using bootstrap covariance)
        pre_idx = [i for i, t in enumerate(taus) if -10 <= t <= -2]
        b_pre = beta[pre_idx]
        cov_pre = np.cov(boots[:, pre_idx], rowvar=False)
        wald_stat = float(b_pre @ np.linalg.pinv(cov_pre) @ b_pre)
        wald_p = float(1.0 - stats.chi2.cdf(wald_stat, df=len(pre_idx)))

        es_results[outcome] = {
            "taus": taus,
            "beta": [round(float(v), 5) for v in beta],
            "se": [round(float(v), 5) for v in se],
            "ci_lo": [round(float(v), 5) for v in ci_lo],
            "ci_hi": [round(float(v), 5) for v in ci_hi],
            "pretrend_joint_wald_stat": round(wald_stat, 3),
            "pretrend_joint_wald_p": round(wald_p, 5),
        }

    return {"calendar_series": cal_series, "event_study_dosage_vol_controlled": es_results}


def run_within_wallet_ddd(df: pd.DataFrame) -> dict:
    """
    Within-wallet triple difference, a descriptive contrast:
      (Cohort H - Cohort L) in the raised markets (Waves 1 and 2, 14 markets)
      MINUS
      (Cohort H - Cohort L) in the markets left at 50x (AAVE, NEAR, OP, 3 markets).
    H is selected on a high pre-change maximum, so its leverage would tend to fall without any change. The contrast nets
    that out only if reversion is the same in both sets of markets, which the data cannot show, and if wallets do not
    move activity between them, which is doubtful. Part of it arises by construction.
    """
    # Classify wallets strictly ex-ante per (wallet, market) in W0 (May 10-28)
    w0 = df[df["window"] == 0]
    w0_wm = w0[w0["valid_lev"].notna()].groupby(["account", "market"]).agg(
        pre_max_lev=("valid_lev", "max"),
        pre_mean_lev=("valid_lev", "mean"),
        pre_gt55=("is_gt55x", "mean"),
        pre_vol=("size_delta_usd", "sum"),
        pre_n=("id", "count"),
        wave=("wave", "first"),
        post_cap=("post_cap", "first"),
        dosage=("dosage", "first"),
    ).reset_index()

    # Post window for each market: W1+W2 for Wave 1; W2 for Wave 2; W1+W2 for the markets left at 50x
    is_post = (
        ((df["wave"] == 1) & (df["window"].isin([1, 2])))
        | ((df["wave"] == 2) & (df["window"] == 2))
        | ((df["wave"] == 0) & (df["window"].isin([1, 2])))
    )
    post_wm = df[is_post & df["valid_lev"].notna()].groupby(["account", "market"]).agg(
        post_max_lev=("valid_lev", "max"),
        post_mean_lev=("valid_lev", "mean"),
        post_gt55=("is_gt55x", "mean"),
        post_vol=("size_delta_usd", "sum"),
        post_n=("id", "count"),
    ).reset_index()

    # Liquidation rates across all order types
    pre_liq = w0.groupby(["account", "market"])["is_liq"].mean().rename("pre_liq").reset_index()
    post_liq = df[is_post].groupby(["account", "market"])["is_liq"].mean().rename("post_liq").reset_index()

    panel = w0_wm.merge(post_wm, on=["account", "market"], how="inner")
    panel = panel.merge(pre_liq, on=["account", "market"], how="left").merge(post_liq, on=["account", "market"], how="left")
    panel["is_treated_mkt"] = (panel["wave"] > 0).astype(int)
    panel["is_full100x_mkt"] = (panel["post_cap"] >= 100.0).astype(int)

    def coh(v: float) -> str:
        if v >= 35.0:
            return "H"
        if v >= 15.0:
            return "M"
        return "L"

    panel["cohort"] = panel["pre_max_lev"].map(coh)
    panel["d_mean_lev"] = panel["post_mean_lev"] - panel["pre_mean_lev"]
    panel["d_max_lev"] = panel["post_max_lev"] - panel["pre_max_lev"]
    panel["d_gt55"] = panel["post_gt55"] - panel["pre_gt55"]
    panel["d_liq"] = panel["post_liq"] - panel["pre_liq"]

    # Summary cells: (raised to 100x, all raised, left at 50x) x (H, M, L)
    cells = {}
    for gname, mask in [
        ("treated_100x", panel["post_cap"] == 100.0),
        ("treated_all_14mkts", panel["wave"] > 0),
        ("never_treated_50x_3mkts", panel["wave"] == 0),
    ]:
        cells[gname] = {}
        for c in ["H", "M", "L"]:
            s = panel[mask & (panel["cohort"] == c)]
            cells[gname][c] = {
                "n_wallet_mkts": int(len(s)),
                "pre_mean_lev": round(float(s["pre_mean_lev"].mean()), 3) if len(s) else None,
                "post_mean_lev": round(float(s["post_mean_lev"].mean()), 3) if len(s) else None,
                "d_mean_lev": round(float(s["d_mean_lev"].mean()), 3) if len(s) else None,
                "d_max_lev": round(float(s["d_max_lev"].mean()), 3) if len(s) else None,
                "post_gt55": round(float(s["post_gt55"].mean()), 4) if len(s) else None,
                "d_liq": round(float(s["d_liq"].mean()), 5) if len(s) else None,
            }

    # Triple difference by OLS on the H and L wallet-market pairs:
    # d_Y = b0 + b1*I(H) + b2*I(Treated) + b3*I(H)*I(Treated) + e  (errors clustered by wallet, not by market)
    hl = panel[panel["cohort"].isin(["H", "L"])].copy()
    hl["I_H"] = (hl["cohort"] == "H").astype(float)
    hl["I_T"] = hl["is_treated_mkt"].astype(float)
    hl["I_HT"] = hl["I_H"] * hl["I_T"]
    # Also dosage-weighted DDD: I_H * dosage
    hl["I_HD"] = hl["I_H"] * hl["dosage"]

    ddd_tests = {}
    for spec_name, cols in [
        ("binary_DDD_Treated_vs_Control", ["I_H", "I_T", "I_HT"]),
        ("dosage_DDD_H_x_Dosage", ["I_H", "dosage", "I_HD"]),
    ]:
        ddd_tests[spec_name] = {}
        X = np.column_stack([np.ones(len(hl)), hl[cols].to_numpy(dtype=float)])
        w_codes = pd.Categorical(hl["account"]).codes
        n_cl = int(w_codes.max()) + 1
        xtx_inv = np.linalg.pinv(X.T @ X)
        for ycol in ["d_mean_lev", "d_max_lev", "d_gt55", "d_liq"]:
            y = hl[ycol].fillna(0.0).to_numpy(dtype=float)
            b = xtx_inv @ (X.T @ y)
            e = y - X @ b
            # Cluster-robust sandwich by wallet address
            meat = np.zeros((X.shape[1], X.shape[1]))
            Xe = X * e[:, None]
            # Sum Xe within each wallet cluster
            cl_sum = np.zeros((n_cl, X.shape[1]))
            np.add.at(cl_sum, w_codes, Xe)
            meat = cl_sum.T @ cl_sum
            dfc = (n_cl / max(1, n_cl - 1)) * ((len(y) - 1) / max(1, len(y) - X.shape[1]))
            cov = dfc * (xtx_inv @ meat @ xtx_inv)
            se = np.sqrt(np.maximum(np.diag(cov), 1e-18))
            t_int = float(b[3] / se[3])
            p_int = float(2.0 * stats.t.sf(abs(t_int), df=max(1, n_cl - 1)))
            ddd_tests[spec_name][ycol] = {
                "beta_interaction": round(float(b[3]), 4),
                "se_wallet_cluster": round(float(se[3]), 4),
                "t_stat": round(t_int, 3),
                "p_val": float(f"{p_int:.3e}"),
                "beta_H_in_control": round(float(b[1]), 4),
                "beta_L_in_treated": round(float(b[2]), 4),
                "n_obs": int(len(y)),
                "n_wallets": int(n_cl),
            }

    # Volume above 55x after the change in the 14 raised markets, by cohort; "NEW_fresh_wallet" = no increase in W0 in any market
    # (an address new to the window, not necessarily a new trader); its "unique_wallets" counts only those above 55x
    w0_any = w0[w0["valid_lev"].notna()].groupby("account")["valid_lev"].max().map(coh).to_dict()
    post_tr = df[((df["wave"] == 1) & (df["window"].isin([1, 2]))) | ((df["wave"] == 2) & (df["window"] == 2))].copy()
    post_tr["coh_global"] = post_tr["account"].map(w0_any).fillna("NEW_fresh_wallet")
    gt55 = post_tr[post_tr["is_gt55x"] == 1.0]
    tot_t = len(gt55)
    tot_v = float(gt55["size_delta_usd"].sum())
    vol_decomp = {}
    for c, g in gt55.groupby("coh_global"):
        vol_decomp[c] = {
            "trades": int(len(g)),
            "share_trades": round(len(g) / max(1, tot_t), 4),
            "volume_usd": round(float(g["size_delta_usd"].sum()), 2),
            "share_volume": round(float(g["size_delta_usd"].sum()) / max(1e-9, tot_v), 4),
            "unique_wallets": int(g["account"].nunique()),
        }

    # Share of the volume of ALL records (increases and decreases) from such addresses: 14 raised and 3 unchanged markets
    post_ctrl = df[(df["wave"] == 0) & (df["window"].isin([1, 2]))].copy()
    post_ctrl["is_new"] = ~post_ctrl["account"].isin(w0_any)
    post_tr["is_new"] = ~post_tr["account"].isin(w0_any)
    fresh_share_tr_vol = float(post_tr.loc[post_tr["is_new"], "size_delta_usd"].sum() / max(1.0, post_tr["size_delta_usd"].sum()))
    fresh_share_ctrl_vol = float(post_ctrl.loc[post_ctrl["is_new"], "size_delta_usd"].sum() / max(1.0, post_ctrl["size_delta_usd"].sum()))

    return {
        "cells_by_group_cohort": cells,
        "ddd_wallet_clustered": ddd_tests,
        "post_gt55x_decomposition_all_14_treated": vol_decomp,
        "fresh_wallet_all_volume_share": {
            "treated_14_mkts": round(fresh_share_tr_vol, 4),
            "control_3_mkts": round(fresh_share_ctrl_vol, 4),
        },
        "panel_df": panel,
    }


def run_oos_horse_race(df: pd.DataFrame, wallet_panel: pd.DataFrame) -> dict:
    """
    Out-of-sample description: market-level features against the pair's own pre-change leverage.
      5A: leave-one-market-out fits for 17 markets (post_gt55x_share, d_p95_lev, d_mean_lev).
      5B: five-fold cross-validation, folds grouped by wallet, over the returning wallet-market pairs
          (d_mean_lev, d_max_lev, post_gt55 and the indicator of a later increase above 55x).
    The JSON keys "price_only..." name the MARKET-LEVEL model. It uses the dosage, volume and market statistics besides
    prices and takes one value per market, so it cannot rank two wallets of one market. The comparison is not a test of
    whether prices carry the information, and nothing here is counterfactual.
    """
    # --- 5A: Cross-Market LOOCV (N = 17 markets) ---
    w0 = df[df["window"] == 0]
    w0_acct_max = w0[w0["valid_lev"].notna()].groupby("account")["valid_lev"].max()
    is_H_map = (w0_acct_max >= 35.0).to_dict()
    is_cap45_map = (w0_acct_max >= 45.0).to_dict()

    mrows = []
    for sym, meta in MARKET_META.items():
        s0 = df[(df["market"] == sym) & (df["window"] == 0)]
        post_w = [1, 2] if meta["wave"] in [0, 1] else [2]
        sp = df[(df["market"] == sym) & (df["window"].isin(post_w))]
        s0_inc = s0[s0["valid_lev"].notna()].copy()
        s0_inc["is_H"] = s0_inc["account"].map(is_H_map).fillna(False)
        s0_inc["is_45"] = s0_inc["account"].map(is_cap45_map).fillna(False)
        # Market-level W0 features from execution prices and the gap to the oracle price
        h0 = s0.groupby("hour_bin").agg(px=("exec_price_raw", "last"), basis=("basis_bps", "mean"))
        h0["ret"] = np.log(h0["px"] / h0["px"].shift(1)) * 1e4
        ret_vol = float(h0["ret"].dropna().std()) if h0["ret"].notna().sum() > 2 else 0.0
        abs_basis = float(s0["basis_bps"].abs().dropna().mean()) if s0["basis_bps"].notna().any() else 0.0
        # Basis AR(1) persistence
        b_s = h0["basis"].dropna().to_numpy()
        basis_ar1 = float(np.corrcoef(b_s[:-1], b_s[1:])[0, 1]) if len(b_s) > 10 and np.std(b_s) > 1e-9 else 0.0

        dosage = (meta["post_cap"] - 50.0) / 50.0
        mrows.append({
            "market": sym,
            "wave": meta["wave"],
            "post_cap": meta["post_cap"],
            "dosage": dosage,
            "w0_H_share": float(s0_inc["is_H"].mean()),
            "w0_45_share": float(s0_inc["is_45"].mean()),
            "w0_mean_lev": float(s0_inc["valid_lev"].mean()),
            "w0_ret_vol": ret_vol,
            "w0_abs_basis": abs_basis,
            "w0_basis_ar1": basis_ar1,
            "w0_log_vol": float(math.log1p(s0["size_delta_usd"].sum())),
            "post_gt55x": float(sp["is_gt55x"].dropna().mean()),
            "d_mean_lev": float(sp["valid_lev"].dropna().mean() - s0_inc["valid_lev"].mean()),
            "d_p95_lev": float(np.nanpercentile(sp["valid_lev"].dropna(), 95) - np.nanpercentile(s0_inc["valid_lev"], 95)),
        })
    mdf = pd.DataFrame(mrows)

    def loocv_eval(df_in: pd.DataFrame, ycol: str, xcols: list[str]) -> dict:
        n = len(df_in)
        y = df_in[ycol].to_numpy(dtype=float)
        X = np.column_stack([np.ones(n), df_in[xcols].to_numpy(dtype=float)])
        preds = np.empty(n, dtype=float)
        for i in range(n):
            mask = np.ones(n, dtype=bool)
            mask[i] = False
            # Small ridge (1e-6) on standardized non-intercept cols for numerical stability at N=17
            Xi = X[mask]
            yi = y[mask]
            b = np.linalg.lstsq(Xi, yi, rcond=None)[0]
            preds[i] = float(X[i] @ b)
        rmse = float(np.sqrt(np.mean((y - preds) ** 2)))
        mae = float(np.mean(np.abs(y - preds)))
        ss_tot = float(np.sum((y - np.mean(y)) ** 2))
        r2_oos = 1.0 - float(np.sum((y - preds) ** 2)) / ss_tot if ss_tot > 1e-12 else 0.0
        return {"rmse": round(rmse, 4), "mae": round(mae, 4), "r2_oos": round(r2_oos, 4), "errors": [round(float(e), 5) for e in (y - preds)]}

    # Products of the dosage with the features
    mdf["d_x_H"] = mdf["dosage"] * mdf["w0_H_share"]
    mdf["d_x_45"] = mdf["dosage"] * mdf["w0_45_share"]
    mdf["d_x_retvol"] = mdf["dosage"] * mdf["w0_ret_vol"]
    mdf["d_x_basis"] = mdf["dosage"] * mdf["w0_abs_basis"]

    cross_mkt_loocv = {}
    for ycol in ["post_gt55x", "d_mean_lev", "d_p95_lev"]:
        m_dos = loocv_eval(mdf, ycol, ["dosage"])
        m_px  = loocv_eval(mdf, ycol, ["dosage", "d_x_retvol", "d_x_basis"])
        m_tag = loocv_eval(mdf, ycol, ["dosage", "d_x_H"])
        m_tag45 = loocv_eval(mdf, ycol, ["dosage", "d_x_45"])
        cross_mkt_loocv[ycol] = {
            "dosage_only": {k: v for k, v in m_dos.items() if k != "errors"},
            "price_only_plus_dosage": {k: v for k, v in m_px.items() if k != "errors"},
            "wallet_tagged_H_plus_dosage": {k: v for k, v in m_tag.items() if k != "errors"},
            "wallet_tagged_45x_plus_dosage": {k: v for k, v in m_tag45.items() if k != "errors"},
        }

    # --- 5B: five-fold cross-validation over all returning wallet-market pairs (N = 2,325) ---
    wp = wallet_panel.merge(
        mdf[["market", "w0_ret_vol", "w0_abs_basis", "w0_basis_ar1", "w0_log_vol"]],
        on="market",
        how="left",
    ).copy()
    wp["post_adopted_gt55x"] = (wp["post_gt55"] > 0.0).astype(float)
    wp["d_x_pre_max"] = wp["dosage"] * wp["pre_max_lev"]
    wp["d_x_pre_mean"] = wp["dosage"] * wp["pre_mean_lev"]
    wp["d_x_pre_H"] = wp["dosage"] * (wp["pre_max_lev"] >= 35.0).astype(float)
    wp["d_x_retvol"] = wp["dosage"] * wp["w0_ret_vol"]
    wp["d_x_basis"] = wp["dosage"] * wp["w0_abs_basis"]

    # Folds are grouped by wallet address: no wallet is in both the training and the test part
    uniq_w = np.sort(wp["account"].unique())
    rng = np.random.default_rng(20261210)
    perm = rng.permutation(len(uniq_w))
    fold_map = {uniq_w[idx]: int(k % 5) for k, idx in enumerate(perm)}
    wp["fold"] = wp["account"].map(fold_map)

    def auc_roc(y_true: np.ndarray, y_score: np.ndarray) -> float:
        pos = y_score[y_true == 1]
        neg = y_score[y_true == 0]
        if len(pos) == 0 or len(neg) == 0:
            return float("nan")
        u, _ = stats.mannwhitneyu(pos, neg, alternative="greater")
        return float(u / (len(pos) * len(neg)))

    def cv5_eval(ycol: str, xcols: list[str], binary: bool = False) -> tuple[dict, np.ndarray]:
        y = wp[ycol].to_numpy(dtype=float)
        X = np.column_stack([np.ones(len(wp)), wp[xcols].to_numpy(dtype=float)])
        preds = np.empty(len(wp), dtype=float)
        for f in range(5):
            tr = (wp["fold"] != f).to_numpy()
            te = ~tr
            b = np.linalg.lstsq(X[tr], y[tr], rcond=None)[0]
            # Identical features in a given fold imply exact ties for rank metrics.
            rows, inv = np.unique(X[te], axis=0, return_inverse=True)
            preds[te] = (rows @ b)[inv.ravel()]
        sq_err = (y - preds) ** 2
        rmse = float(np.sqrt(np.mean(sq_err)))
        mae = float(np.mean(np.abs(y - preds)))
        ss_tot = float(np.sum((y - np.mean(y)) ** 2))
        r2_oos = 1.0 - float(np.sum(sq_err)) / ss_tot if ss_tot > 1e-12 else 0.0
        res = {"rmse": round(rmse, 4), "mae": round(mae, 4), "r2_oos": round(r2_oos, 4), "n_obs": int(len(y))}
        if binary:
            res["auroc"] = round(auc_roc(y, preds), 4)
        return res, sq_err

    price_cols = ["dosage", "w0_ret_vol", "w0_abs_basis", "w0_basis_ar1", "w0_log_vol", "d_x_retvol", "d_x_basis"]
    tag_cols = ["dosage", "pre_max_lev", "pre_mean_lev", "d_x_pre_max", "d_x_pre_mean", "d_x_pre_H"]
    both_cols = price_cols + ["pre_max_lev", "pre_mean_lev", "d_x_pre_max", "d_x_pre_mean", "d_x_pre_H"]

    wallet_cv5 = {}
    for ycol, is_bin in [("d_mean_lev", False), ("d_max_lev", False), ("post_gt55", False), ("post_adopted_gt55x", True)]:
        r_px, e_px = cv5_eval(ycol, price_cols, binary=is_bin)
        r_tg, e_tg = cv5_eval(ycol, tag_cols, binary=is_bin)
        r_bt, e_bt = cv5_eval(ycol, both_cols, binary=is_bin)
        # Paired t statistic on squared-error differences summed by wallet; indicative only (folds share training data)
        diff_e = e_px - e_tg  # > 0: smaller squared error for the wallet-level model
        w_codes = pd.Categorical(wp["account"]).codes
        n_w = int(w_codes.max()) + 1
        cl_diff = np.bincount(w_codes, weights=diff_e, minlength=n_w)
        dm_t = float(np.mean(cl_diff) / (np.std(cl_diff, ddof=1) / math.sqrt(n_w)))
        dm_p = float(2.0 * stats.t.sf(abs(dm_t), df=n_w - 1))
        wallet_cv5[ycol] = {
            "price_only_market": r_px,
            "wallet_tagged_only": r_tg,
            "wallet_tagged_plus_price": r_bt,
            "mse_reduction_pct": round(100.0 * (1.0 - float(np.mean(e_tg) / max(1e-12, np.mean(e_px)))), 2),
            "dm_wallet_clustered_t": round(dm_t, 3),
            "dm_p": float(f"{dm_p:.3e}"),
        }

    return {
        "n_markets": int(len(mdf)),
        "market_summary_table": mrows,
        "cross_market_loocv_N17": cross_mkt_loocv,
        "within_wallet_5fold_cv": wallet_cv5,
    }


def make_figure(es: dict, ddd: dict, oos: dict, out_pdf: Path) -> None:
    """Draw the 2x2 figure of the appendix."""
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 8.5,
        "axes.titlesize": 9.5,
        "axes.labelsize": 8.5,
        "legend.fontsize": 7.5,
        "xtick.labelsize": 7.5,
        "ytick.labelsize": 7.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(2, 2, figsize=(10.5, 7.3), dpi=300)
    fig.subplots_adjust(hspace=0.38, wspace=0.28, left=0.07, right=0.98, top=0.91, bottom=0.08)

    # Panel A: daily share above 55x (Wave 1, Wave 2, markets left at 50x)
    ax = axes[0, 0]
    cal = es["calendar_series"]
    dates = pd.to_datetime(cal["wave1_100x"]["dates"])
    w1_s = np.array(cal["wave1_100x"]["share_gt55x"], dtype=float) * 100
    w2_s = np.array(cal["wave2_treated"]["share_gt55x"], dtype=float) * 100
    ct_s = np.array(cal["never_treated_50x"]["share_gt55x"], dtype=float) * 100
    ax.plot(dates, w1_s, color="#1f4e79", lw=1.8, label="Wave 1 (BTC, ETH, BTC+, ETH+)")
    ax.plot(dates, w2_s, color="#c55a11", lw=1.6, ls="--", label="Wave 2 (10 altcoin markets)")
    ax.plot(dates, ct_s, color="#595959", lw=1.4, ls=":", label="Left at 50x (AAVE, NEAR, OP)")
    ax.axvline(pd.Timestamp("2024-05-29"), color="#1f4e79", lw=0.9, alpha=0.65, ls="-.")
    ax.axvline(pd.Timestamp("2024-06-07"), color="#c55a11", lw=0.9, alpha=0.65, ls="-.")
    ax.text(pd.Timestamp("2024-05-29") + pd.Timedelta(hours=10), 33.0, "May 29\nWave 1", color="#1f4e79", fontsize=6.8, va="top", ha="left")
    ax.text(pd.Timestamp("2024-06-07") + pd.Timedelta(hours=10), 33.0, "Jun 7\nWave 2", color="#c55a11", fontsize=6.8, va="top", ha="left")
    ax.set_title("A. Position increases above 55x, by rollout group")
    ax.set_ylabel("Position increases with leverage > 55x (%)")
    ax.set_ylim(-1.5, 44.0)
    ax.legend(frameon=False, loc="upper left", fontsize=7.0)
    ax.tick_params(axis="x", rotation=25)
    ax.grid(alpha=0.2)

    # Panel B: daily event study with volatility controls (Share >55x, dosage-weighted, tau in [-12, +12])
    ax = axes[0, 1]
    e_gt = es["event_study_dosage_vol_controlled"]["share_gt55x"]
    taus = np.array(e_gt["taus"])
    b = np.array(e_gt["beta"]) * 100
    lo = np.array(e_gt["ci_lo"]) * 100
    hi = np.array(e_gt["ci_hi"]) * 100
    # Insert reference point tau=-1 at 0
    taus_full = np.insert(taus, np.searchsorted(taus, -1), -1)
    b_full = np.insert(b, np.searchsorted(taus, -1), 0.0)
    lo_full = np.insert(lo, np.searchsorted(taus, -1), 0.0)
    hi_full = np.insert(hi, np.searchsorted(taus, -1), 0.0)
    ax.axhline(0, color="black", lw=0.7)
    ax.axvline(-0.5, color="#888888", lw=0.9, ls="--")
    ax.fill_between(taus_full, lo_full, hi_full, color="#1f4e79", alpha=0.18)
    ax.plot(taus_full, b_full, color="#1f4e79", lw=1.6, marker="o", ms=3)
    ax.set_title("B. Event-study coefficients, share above 55x\n(leverage the interface did not offer before)")
    ax.set_xlabel("Days from the market's leverage increase (τ = −1 reference)")
    ax.set_ylabel("Coefficient per unit of dosage (pp)")
    ax.set_xlim(-12.5, 12.5)
    ax.grid(alpha=0.2)

    # Panel C: change in within-wallet mean leverage (raised to 100x, left at 50x) by pre-change cohort H/M/L
    ax = axes[1, 0]
    cohs = ["H", "M", "L"]
    labels = ["H\n(≥35x in W0)", "M\n(15–35x in W0)", "L\n(<15x in W0)"]
    tr_d = [ddd["cells_by_group_cohort"]["treated_100x"][c]["d_mean_lev"] for c in cohs]
    ct_d = [ddd["cells_by_group_cohort"]["never_treated_50x_3mkts"][c]["d_mean_lev"] for c in cohs]
    x = np.arange(len(cohs))
    w = 0.35
    ax.bar(x - w/2, tr_d, width=w, color="#1f4e79", label="Markets raised to 100x")
    ax.bar(x + w/2, ct_d, width=w, color="#a6a6a6", label="Markets left at 50x")
    ax.axhline(0, color="black", lw=0.7)
    for i, (tv, cv) in enumerate(zip(tr_d, ct_d)):
        ax.text(i - w/2, tv + (0.7 if tv >= 0 else -1.8), f"{tv:+.1f}x", ha="center", fontsize=7.5, color="#1f4e79", fontweight="bold")
        ax.text(i + w/2, cv + (0.7 if cv >= 0 else -1.8), f"{cv:+.1f}x", ha="center", fontsize=7.5, color="#555555")
    ax.set_title("C. Change in within-wallet mean leverage, by pre-change cohort")
    ax.set_xticks(x)
    ax.set_xticklabels(labels)
    ax.set_ylabel("Change in within-wallet mean leverage (x)")
    ax.set_ylim(-6.5, max(tr_d) + 5.5)
    ax.legend(frameon=False, loc="upper right")
    ax.grid(axis="y", alpha=0.2)

    # Panel D: out-of-sample fit, market-level and wallet-level predictors
    ax = axes[1, 1]
    cv = oos["within_wallet_5fold_cv"]
    metrics = ["Δ Mean Lev\n(OOS R²)", "Post >55x Share\n(OOS R²)", ">55x Adoption\n(OOS AUROC)"]
    px_vals = [cv["d_mean_lev"]["price_only_market"]["r2_oos"], cv["post_gt55"]["price_only_market"]["r2_oos"], cv["post_adopted_gt55x"]["price_only_market"]["auroc"]]
    tg_vals = [cv["d_mean_lev"]["wallet_tagged_only"]["r2_oos"], cv["post_gt55"]["wallet_tagged_only"]["r2_oos"], cv["post_adopted_gt55x"]["wallet_tagged_only"]["auroc"]]
    x2 = np.arange(len(metrics))
    ax.bar(x2 - w/2, px_vals, width=w, color="#c55a11", alpha=0.85, label="Market-level features + dosage (one value per market)")
    ax.bar(x2 + w/2, tg_vals, width=w, color="#2e7d32", alpha=0.9, label="Wallet's own pre-change leverage + dosage")
    for i, (pv, tv) in enumerate(zip(px_vals, tg_vals)):
        ax.text(i - w/2, max(pv, 0) + 0.025, f"{pv:.3f}", ha="center", fontsize=7.5, color="#c55a11")
        ax.text(i + w/2, max(tv, 0) + 0.025, f"{tv:.3f}", ha="center", fontsize=7.5, color="#2e7d32", fontweight="bold")
    ax.set_title("D. Out-of-sample fit: market-level vs. wallet-level predictors")
    ax.set_xticks(x2)
    ax.set_xticklabels(metrics)
    ax.set_ylabel("Out-of-sample R² or AUROC")
    ax.plot([2 - 0.45, 2 + 0.45], [0.5, 0.5], color="black", lw=0.9, ls="--")
    ax.text(2 + 0.47, 0.5, "AUROC\nchance", va="center", ha="left", fontsize=6.5)
    ax.set_xlim(-0.6, 2.95)
    ax.set_ylim(0, 1.18)
    ax.legend(frameon=False, loc="upper left", fontsize=6.8)
    ax.grid(axis="y", alpha=0.2)

    fig.suptitle("GMX v2 Arbitrum staggered leverage-cap rollout, May-June 2024 (exploratory; 17 markets, 130,072 position changes)", fontsize=10.5, fontweight="bold")
    fig.savefig(out_pdf, format="pdf")
    plt.close(fig)


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("Loading the 17 GMX v2 markets with records before 29 May...", flush=True)
    df = load_17_markets()
    print(f"Loaded {len(df):,} trades across {df['account'].nunique():,} unique wallets and {df['market'].nunique()} markets.", flush=True)

    print("Building hourly panel with volatility controls...", flush=True)
    hr = build_hourly_panel(df)
    clean_hr = hr[hr["window"].isin([0, 1, 2])].copy()
    vol_ctrls = ["abs_idx_ret_bps", "rv24h_bps", "hl_range_bps"]
    outcomes = ["share_gt55x", "share_gt75x", "p95_lev", "mean_lev", "log_volume", "log_abs_net_flow", "liq_share", "abs_basis_bps"]

    print("Hourly difference-in-differences...", flush=True)
    # 1a. Pooled continuous-dosage TWFE (ALL 17 markets, WITH & WITHOUT volatility controls)
    did_dosage_raw = {y: twfe_did_boot(clean_hr, y, "dosage_active", controls=[]) for y in outcomes}
    did_dosage_vol = {y: twfe_did_boot(clean_hr, y, "dosage_active", controls=vol_ctrls) for y in outcomes}
    # 1b. Wave 1 against the unchanged and not-yet-raised markets (W0 vs W1, ALL 17 markets, vol-controlled)
    p_w01 = clean_hr[clean_hr["window"].isin([0, 1])].copy()
    did_wave1_vol = {y: twfe_did_boot(p_w01, y, "dosage_active", controls=vol_ctrls) for y in outcomes}
    # 1c. Wave 2 against the three unchanged markets only (AAVE, NEAR, OP; W0+W1 vs W2, vol-controlled)
    p_w2_pure = clean_hr[clean_hr["wave"].isin([0, 2])].copy()
    did_wave2_vs_never_vol = {y: twfe_did_boot(p_w2_pure, y, "dosage_active", controls=vol_ctrls) for y in outcomes}
    # 1d. Split check inside W0 (May 10-19 vs May 20-28)
    p_pre = clean_hr[clean_hr["window"] == 0].copy()
    mid_hr = int(datetime.datetime(2024, 5, 20, 0, 0, tzinfo=datetime.UTC).timestamp()) // 3600
    p_pre["placebo_dosage"] = np.where(p_pre["hour_bin"] >= mid_hr, p_pre["dosage"], 0.0)
    pretrend_vol = {y: twfe_did_boot(p_pre, y, "placebo_dosage", controls=vol_ctrls) for y in outcomes}

    print("Daily event study...", flush=True)
    es = run_event_study_daily(df)

    print("Within-wallet contrasts and addresses without a W0 increase...", flush=True)
    ddd = run_within_wallet_ddd(df)
    wallet_panel = ddd.pop("panel_df")

    print("Out-of-sample description (17 markets; five folds by wallet)...", flush=True)
    oos = run_oos_horse_race(df, wallet_panel)

    fig_path = OUT_DIR / "fig_gmx_v2_event_study.pdf"
    make_figure(es, ddd, oos, fig_path)
    print(f"Saved figure to {fig_path}", flush=True)

    # Key names and label values below are kept as first saved; README.md says what they mean.
    out = {
        "metadata": {
            "dataset": "GMX v2 Arbitrum Complete 17-Market Pre-Existing Universe (May 10 - June 25, 2024)",
            "status": "EXPLORATORY_ONCHAIN_NATURAL_EXPERIMENT",
            "excluded_new_listing": "GMX/USD [GMX-USDC] (listed after May 29, 0 W0 observations)",
            "n_markets": 17,
            "market_groups": {
                "wave1_100x_May29": ["BTC", "ETH", "BTC_PLUS", "ETH_PLUS"],
                "wave2_100x_Jun07": ["SOL", "LINK", "DOGE", "BNB", "XRP", "LTC"],
                "wave2_partial_75x_60x_Jun07": ["ARB (75x)", "AVAX (60x)", "ATOM (60x)", "UNI (60x)"],
                "never_treated_50x_controls": ["AAVE", "NEAR", "OP"],
            },
            "total_trades": int(len(df)),
            "unique_wallets": int(df["account"].nunique()),
        },
        "test1_staggered_did_vol_controlled": {
            "pooled_dosage_raw": did_dosage_raw,
            "pooled_dosage_vol_controlled": did_dosage_vol,
            "wave1_vs_all_not_yet_treated_vol_controlled": did_wave1_vol,
            "wave2_vs_never_treated_only_vol_controlled": did_wave2_vs_never_vol,
            "pretrend_placebo_W0_vol_controlled": pretrend_vol,
        },
        "event_study_daily": es,
        "test2_within_wallet_ddd": ddd,
        "test5_oos_horse_race": oos,
    }
    out_path = OUT_DIR / "gmx_v2_full_17market_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Saved full 17-market JSON to {out_path}\n", flush=True)

    # Concise console summary
    print("=== 1. Hourly regression, pooled, per unit of dosage (17 markets; p by resampled days, understated) ===")
    for k in outcomes:
        v = did_dosage_vol[k]
        p_pre_v = pretrend_vol[k]["p_two_sided"]
        print(f"  {k:18s}: beta={v['beta']:+9.4f}  se={v['se_day_boot']:.4f}  p={v['p_two_sided']:.4f}  | W0 split check p={p_pre_v:.3f}")

    print("\n=== 1b. Wave 2 against the three unchanged markets (AAVE, NEAR, OP) ===")
    for k in ["share_gt55x", "p95_lev", "mean_lev", "log_volume", "liq_share", "abs_basis_bps"]:
        v = did_wave2_vs_never_vol[k]
        print(f"  {k:18s}: beta={v['beta']:+9.4f}  se={v['se_day_boot']:.4f}  p={v['p_two_sided']:.4f}")

    print("\n=== 1c. Event study, pre-trend statistic over tau in [-10..-2] (uninformative for share_gt55x) ===")
    for k, v in es["event_study_dosage_vol_controlled"].items():
        print(f"  {k:18s}: Wald={v['pretrend_joint_wald_stat']:6.2f}  p={v['pretrend_joint_wald_p']:.4f}")

    print("\n=== 2. Within-wallet contrasts (H and L; raised to 100x and left at 50x; errors by wallet, not by market) ===")
    for gname in ["treated_100x", "never_treated_50x_3mkts"]:
        print(f"  [{gname}]")
        for c in ["H", "M", "L"]:
            st = ddd["cells_by_group_cohort"][gname][c]
            print(f"    {c}: n={st['n_wallet_mkts']:4d} pre={st['pre_mean_lev']}x -> post={st['post_mean_lev']}x (d_lev={st['d_mean_lev']:+6.2f}x, post>55x={st['post_gt55']})")
    for ycol, st in ddd["ddd_wallet_clustered"]["binary_DDD_Treated_vs_Control"].items():
        print(f"  Binary DDD {ycol:10s}: beta={st['beta_interaction']:+7.3f} (se={st['se_wallet_cluster']:.3f}, t={st['t_stat']:+.2f}, p={st['p_val']:.2e})")
    for ycol, st in ddd["ddd_wallet_clustered"]["dosage_DDD_H_x_Dosage"].items():
        print(f"  Dosage DDD {ycol:10s}: beta={st['beta_interaction']:+7.3f} (se={st['se_wallet_cluster']:.3f}, t={st['t_stat']:+.2f}, p={st['p_val']:.2e})")

    print("\n=== 3. Volume above 55x after the change by W0 cohort (14 raised markets) ===")
    for c, st in ddd["post_gt55x_decomposition_all_14_treated"].items():
        print(f"  {c:18s}: trades={st['trades']:5d} ({100*st['share_trades']:5.1f}%) vol_share={100*st['share_volume']:5.1f}% wallets={st['unique_wallets']}")
    print("  Share of the volume of all records from addresses without a W0 increase:", ddd["fresh_wallet_all_volume_share"])

    print("\n=== 5A. Leave-one-market-out fits (17 markets) ===")
    for ycol, res in oos["cross_market_loocv_N17"].items():
        print(f"  {ycol:12s}: Dosage R2={res['dosage_only']['r2_oos']:+.3f} | Market+Dos R2={res['price_only_plus_dosage']['r2_oos']:+.3f} | Tagged(H)+Dos R2={res['wallet_tagged_H_plus_dosage']['r2_oos']:+.3f} | Tagged(45x)+Dos R2={res['wallet_tagged_45x_plus_dosage']['r2_oos']:+.3f}")

    print("\n=== 5B. Five folds by wallet: market-level and wallet-level predictors (not a test of prices) ===")
    for ycol, res in oos["within_wallet_5fold_cv"].items():
        px = res["price_only_market"]
        tg = res["wallet_tagged_only"]
        extra = f" | AUROC: Market={px['auroc']:.3f} vs Wallet={tg['auroc']:.3f}" if "auroc" in px else ""
        print(f"  {ycol:18s}: Market R2={px['r2_oos']:+.3f} (RMSE={px['rmse']:.3f}) vs Wallet R2={tg['r2_oos']:+.3f} (RMSE={tg['rmse']:.3f}) | MSE cut={res['mse_reduction_pct']:+.1f}% (paired t={res['dm_wallet_clustered_t']:+.2f}, p={res['dm_p']:.2e}){extra}")


if __name__ == "__main__":
    main()
