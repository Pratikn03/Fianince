#!/usr/bin/env python3
"""
Test S4: Real-Market Smoking Gun — U.S. ETF-NAV + Dealer-Funding Test (2010-2026).

Tests the CARA-DREE dealer liquidity discriminant Lambda_ret(M_t, A_eff_t) in a
strictly causal expanding-window out-of-sample (OOS) protocol (zero lookahead):

1. Data (100% public & reproducible):
   - Official ProShares historical daily NAVs (`data/nav/proshares_historical_nav.csv`)
     joined with split-adjusted Close & Volume from yfinance:
       * Equity: TQQQ (+3x QQQ), SQQQ (-3x QQQ), SSO (+2x SPY), SDS (-2x SPY)
       * Treasury: TBT (-2x TLT), UBT (+2x TLT)
       * Corporate Credit: SJB (-1x HYG), UJB (+2x HYG), HYHG (HY hedged), IGHG (IG hedged)
   - iShares/BlackRock (LQD, HYG, TLT) & SPY/QQQ:
     Automated CSV/XLS NAV endpoints on ishares.com redirect to HTML product pages;
     therefore exact NAVs are unavailable via public automated download. We document
     this explicitly (zero fabrication / zero silent substitution) and evaluate LQD,
     HYG, TLT, SPY, QQQ on Amihud illiquidity blowouts using funding/macro signals
     and benchmarks.
   - Public FRED macro & dealer-funding series:
     VIXCLS, BAMLH0A0HYM2, TEDRATE, SOFR, IORB, IOER.

2. Strictly Causal Expanding-Window Protocol (burn-in = 252 trading days):
   - At each date t >= 252, using ONLY data <= t:
     * Estimate (a_hat_t, kappa_hat_t, rho_F_t, sigma_F2_t, sigma_xi2_t, S_M_t, A_eff_t)
     * Compute Lambda_ret_hat_t and funding-augmented Lambda_ret_fund_t
     * Compute causal 95th percentile thresholds q95_x(t) and q95_amihud(t)
   - Predict 1-day and 5-day ahead blowouts:
     * NAV dislocation blowout: |x_{t+1}| > q95_x(t), max_{1..5} |x_{t+h}| > q95_x(t)
     * Amihud illiquidity blowout: Amihud_{t+1} > q95_amihud(t), max_{1..5} Amihud_{t+h} > q95_amihud(t)
   - Benchmarks: (a) |x_t|, (b) 20d realized vol, (c) VIXCLS, (d) Amihud illiquidity.
   - Metrics: DeLong AUROC + p-value (vs 0.50 and paired vs benchmarks),
     Brier Skill Score (BSS) via strictly causal logistic calibration,
     Diebold-Mariano (DM) and Clark-West (CW) tests with Newey-West HAC SEs.
   - Crisis windows: Aug 2015, Feb 2018 (Volmageddon), Mar 2020 (COVID), Aug 2024 (Yen carry).

Outputs:
  elevated_adaptive_ai/scripts/theory_probes/results_test_s4_etf_nav_funding.json
"""
from __future__ import annotations

import io
import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import pandas as pd
import requests
import yfinance as yf
from scipy import optimize, stats

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
PROSHARES_NAV_CSV = REPO_ROOT / "data" / "nav" / "proshares_historical_nav.csv"
CACHE_DIR = SCRIPT_DIR / ".cache_s4"
OUT_JSON = SCRIPT_DIR / "results_test_s4_etf_nav_funding.json"

START_DATE = "2010-02-15"
END_DATE = "2026-12-17"
MIN_BURN_IN = 252
ROLLING_WIN = 60

PROSHARES_SPECS = [
    {"ticker": "TQQQ", "und": "QQQ", "L": 3.0, "asset_class": "equity"},
    {"ticker": "SQQQ", "und": "QQQ", "L": -3.0, "asset_class": "equity"},
    {"ticker": "SSO", "und": "SPY", "L": 2.0, "asset_class": "equity"},
    {"ticker": "SDS", "und": "SPY", "L": -2.0, "asset_class": "equity"},
    {"ticker": "TBT", "und": "TLT", "L": -2.0, "asset_class": "treasury"},
    {"ticker": "UBT", "und": "TLT", "L": 2.0, "asset_class": "treasury"},
    {"ticker": "SJB", "und": "HYG", "L": -1.0, "asset_class": "credit"},
    {"ticker": "UJB", "und": "HYG", "L": 2.0, "asset_class": "credit"},
    {"ticker": "HYHG", "und": "HYG", "L": 1.0, "asset_class": "credit"},
    {"ticker": "IGHG", "und": "LQD", "L": 1.0, "asset_class": "credit"},
]

SPOT_AMIHUD_TICKERS = ["LQD", "HYG", "TLT", "SPY", "QQQ"]

CRISIS_WINDOWS = {
    "aug_2015": ("2015-08-01", "2015-09-15"),
    "feb_2018_volmageddon": ("2018-01-25", "2018-03-01"),
    "mar_2020_covid": ("2020-02-20", "2020-04-30"),
    "aug_2024_yen_carry": ("2024-07-25", "2024-08-31"),
}


# ---------------------------------------------------------------------------
# Data Fetching with Local Cache
# ---------------------------------------------------------------------------

def fetch_fred_series(series_id: str) -> pd.DataFrame:
    """Fetch daily FRED CSV series with local caching and zero fabrication."""
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cache_path = CACHE_DIR / f"fred_{series_id}.csv"
    if cache_path.exists() and cache_path.stat().st_size > 100:
        df = pd.read_csv(cache_path)
    else:
        url = f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
        resp = requests.get(url, timeout=30)
        resp.raise_for_status()
        cache_path.write_text(resp.text)
        df = pd.read_csv(io.StringIO(resp.text))
    date_col, val_col = df.columns[0], df.columns[1]
    df = df.rename(columns={date_col: "Date", val_col: series_id})
    df["Date"] = pd.to_datetime(df["Date"])
    df[series_id] = pd.to_numeric(df[series_id], errors="coerce")
    return df.dropna(subset=[series_id]).sort_values("Date").reset_index(drop=True)


def fetch_yf_series(ticker: str) -> pd.DataFrame:
    """Fetch daily OHLCV from yfinance (auto_adjust=False) with local caching."""
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cache_path = CACHE_DIR / f"yf_{ticker}.csv"
    if cache_path.exists() and cache_path.stat().st_size > 100:
        df = pd.read_csv(cache_path)
        df["Date"] = pd.to_datetime(df["Date"])
        return df.sort_values("Date").reset_index(drop=True)

    df = yf.download(
        ticker,
        start=START_DATE,
        end=END_DATE,
        auto_adjust=False,
        progress=False,
    )
    if isinstance(df.columns, pd.MultiIndex):
        df.columns = df.columns.get_level_values(0)
    df = df.reset_index()
    df["Date"] = pd.to_datetime(df["Date"]).dt.tz_localize(None)
    out = df[["Date", "Close", "Adj Close", "Volume"]].sort_values("Date").reset_index(drop=True)
    out.to_csv(cache_path, index=False)
    return out


def check_ishares_nav_access() -> Dict[str, Any]:
    """Probe iShares public endpoints to document whether historical NAV CSVs are reachable."""
    headers = {"User-Agent": "Mozilla/5.0"}
    probe_urls = {
        "LQD": "https://www.ishares.com/us/products/239566/ishares-iboxx-investment-grade-corporate-bond-etf/1521942788811.ajax?fileType=xls&dataType=fund",
        "HYG": "https://www.ishares.com/us/products/239565/ishares-iboxx-high-yield-corporate-bond-etf/1521942788811.ajax?fileType=xls&dataType=fund",
        "TLT": "https://www.ishares.com/us/products/239454/ishares-20-year-treasury-bond-etf/1521942788811.ajax?fileType=xls&dataType=fund",
    }
    report: Dict[str, Any] = {}
    for tk, url in probe_urls.items():
        try:
            r = requests.get(url, headers=headers, timeout=12)
            is_html = r.text.lstrip().startswith("<!DOCTYPE html") or "<html" in r.text[:200].lower()
            report[tk] = {
                "http_status": int(r.status_code),
                "is_html_redirect": bool(is_html),
                "official_nav_available": False if is_html else True,
            }
        except Exception as exc:
            report[tk] = {"error": str(exc), "official_nav_available": False}
    return report


def build_macro_funding_table() -> pd.DataFrame:
    """Build daily FRED macro + dealer-funding panel (strictly backward-filled)."""
    series_ids = ["VIXCLS", "BAMLH0A0HYM2", "TEDRATE", "SOFR", "IORB", "IOER"]
    dfs = {sid: fetch_fred_series(sid) for sid in series_ids}

    all_dates = pd.date_range(start=START_DATE, end=END_DATE, freq="B")
    macro = pd.DataFrame({"Date": all_dates})
    for sid, df in dfs.items():
        macro = macro.merge(df, on="Date", how="left")

    # Strictly causal forward-fill (only past/current observations, max 5 business days)
    for sid in series_ids:
        macro[sid] = macro[sid].ffill(limit=5)

    # Reserve rate: IORB from Jul 2021+, IOER before Jul 2021
    macro["reserve_rate"] = macro["IORB"].combine_first(macro["IOER"])
    macro["sofr_iorb_bps"] = (macro["SOFR"] - macro["reserve_rate"]) * 100.0
    macro["ted_bps"] = macro["TEDRATE"] * 100.0
    # Continuous funding spread: SOFR-IORB when available (2018+), else TEDRATE
    macro["funding_spread_bps"] = macro["sofr_iorb_bps"].combine_first(macro["ted_bps"])
    return macro


# ---------------------------------------------------------------------------
# Structural CARA-DREE Equations (Proposition 3.6)
# ---------------------------------------------------------------------------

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
    """Invert steady-state CARA quadratic for A_eff >= 0."""
    if not np.isfinite(kappa_t) or kappa_t <= 1e-8:
        return 0.0
    c1 = 1.0 - a_bar
    V_news = sigma_F2 / max((1.0 - rho_F) ** 2, 1e-6)
    num = c1 * kappa_t * (1.0 - kappa_t * S_M)
    den = (kappa_t ** 2) * sigma_xi2 + V_news
    if den <= 1e-12:
        return 0.0
    return float(max(0.0, num / den))


# ---------------------------------------------------------------------------
# Statistical Evaluation: DeLong AUROC, Causal BSS, DM & Clark-West
# ---------------------------------------------------------------------------

def _compute_midrank(x: np.ndarray) -> np.ndarray:
    """Fast midrank computation for DeLong (1988)."""
    j = np.argsort(x)
    z = x[j]
    n = len(x)
    t = np.zeros(n, dtype=np.float64)
    i = 0
    while i < n:
        k = i
        while k < n and z[k] == z[i]:
            k += 1
        t[i:k] = 0.5 * (i + k - 1) + 1.0
        i = k
    out = np.empty(n, dtype=np.float64)
    out[j] = t
    return out


def delong_roc_variance(y_true: np.ndarray, y_score: np.ndarray) -> Tuple[float, float]:
    """Exact DeLong (1988) AUROC and its asymptotic variance."""
    y_true = np.asarray(y_true, dtype=np.int64)
    y_score = np.asarray(y_score, dtype=np.float64)
    pos = y_score[y_true == 1]
    neg = y_score[y_true == 0]
    m, n = len(pos), len(neg)
    if m < 2 or n < 2:
        return float("nan"), float("nan")

    tx = _compute_midrank(pos)
    ty = _compute_midrank(neg)
    tz = _compute_midrank(np.concatenate([pos, neg]))

    auc = (np.sum(tz[:m]) - m * (m + 1.0) / 2.0) / (m * n)
    v01 = (tz[:m] - tx) / n
    v10 = 1.0 - (tz[m:] - ty) / m
    sx = np.var(v01, ddof=1)
    sy = np.var(v10, ddof=1)
    var = sx / m + sy / n
    return float(auc), float(max(var, 1e-15))


def delong_paired_test(
    y_true: np.ndarray, score_a: np.ndarray, score_b: np.ndarray
) -> Dict[str, float]:
    """Paired DeLong test comparing AUROC(score_a) vs AUROC(score_b)."""
    mask = np.isfinite(y_true) & np.isfinite(score_a) & np.isfinite(score_b)
    y = np.asarray(y_true[mask], dtype=np.int64)
    sa = np.asarray(score_a[mask], dtype=np.float64)
    sb = np.asarray(score_b[mask], dtype=np.float64)
    pos_idx = y == 1
    neg_idx = y == 0
    m, n = int(np.sum(pos_idx)), int(np.sum(neg_idx))
    if m < 5 or n < 5:
        return {"delta_auc": float("nan"), "z_stat": float("nan"), "p_value": float("nan")}

    def _v_components(s: np.ndarray) -> Tuple[float, np.ndarray, np.ndarray]:
        pos, neg = s[pos_idx], s[neg_idx]
        tx = _compute_midrank(pos)
        ty = _compute_midrank(neg)
        tz = _compute_midrank(np.concatenate([pos, neg]))
        auc = (np.sum(tz[:m]) - m * (m + 1.0) / 2.0) / (m * n)
        v01 = (tz[:m] - tx) / n
        v10 = 1.0 - (tz[m:] - ty) / m
        return float(auc), v01, v10

    auc_a, v01_a, v10_a = _v_components(sa)
    auc_b, v01_b, v10_b = _v_components(sb)
    s01 = np.cov(v01_a, v01_b, ddof=1)
    s10 = np.cov(v10_a, v10_b, ddof=1)
    var_diff = (s01[0, 0] + s01[1, 1] - 2.0 * s01[0, 1]) / m + (
        s10[0, 0] + s10[1, 1] - 2.0 * s10[0, 1]
    ) / n
    if var_diff <= 1e-15:
        return {"delta_auc": float(auc_a - auc_b), "z_stat": 0.0, "p_value": 1.0}
    z = (auc_a - auc_b) / math.sqrt(var_diff)
    p = float(2.0 * (1.0 - stats.norm.cdf(abs(z))))
    return {"delta_auc": float(auc_a - auc_b), "z_stat": float(z), "p_value": p}


def causal_logistic_probs(
    score: np.ndarray, y: np.ndarray, horizon: int, min_train: int = 120, refit_every: int = 21
) -> np.ndarray:
    """
    Strictly causal expanding-window logistic calibration:
    At date t, transform score[t] via expanding-window rank-probit on {score[s] : s <= t}
    and fit 1D L2-regularized logistic regression on {z[s], y[s]} for s <= t - horizon.
    """
    n = len(score)
    probs = np.full(n, np.nan, dtype=np.float64)
    w, b = 0.0, -2.94  # ~5% prior log-odds
    last_fit = -refit_every

    # Precompute causal expanding-window rank-probit of score
    z_causal = np.full(n, np.nan, dtype=np.float64)
    for t in range(60, n):
        if not np.isfinite(score[t]):
            continue
        hist = score[: t + 1]
        hist = hist[np.isfinite(hist)]
        if len(hist) >= 60:
            # Fraction <= score[t]
            u = (np.sum(hist < score[t]) + 0.5 * np.sum(hist == score[t])) / len(hist)
            u = float(np.clip(u, 0.005, 0.995))
            z_causal[t] = float(stats.norm.ppf(u))

    for t in range(MIN_BURN_IN + min_train + horizon, n):
        if not np.isfinite(z_causal[t]):
            continue
        if t - last_fit >= refit_every:
            end_tr = t - horizon + 1
            z_tr = z_causal[:end_tr]
            y_tr = y[:end_tr]
            valid = np.isfinite(z_tr) & np.isfinite(y_tr)
            if np.sum(valid) >= min_train:
                zv = z_tr[valid]
                yv = y_tr[valid]
                n_pos = float(np.sum(yv))
                if 2 <= n_pos < len(yv) - 2:
                    p0 = np.clip(n_pos / len(yv), 0.01, 0.99)
                    b0 = math.log(p0 / (1.0 - p0))

                    def _loss(params: np.ndarray) -> float:
                        ww, bb = params
                        logits = np.clip(ww * zv + bb, -15.0, 15.0)
                        p = 1.0 / (1.0 + np.exp(-logits))
                        p = np.clip(p, 1e-7, 1.0 - 1e-7)
                        nll = -np.mean(yv * np.log(p) + (1.0 - yv) * np.log(1.0 - p))
                        return float(nll + 1e-2 * (ww ** 2 + (bb - b0) ** 2))

                    res = optimize.minimize(_loss, x0=np.array([0.3, b0]), method="BFGS")
                    w = float(res.x[0])
                    b = float(res.x[1])
                    last_fit = t

        logit = np.clip(w * z_causal[t] + b, -15.0, 15.0)
        probs[t] = float(1.0 / (1.0 + np.exp(-logit)))
    return probs


def newey_west_mean_test(d: np.ndarray, max_lag: int = 5) -> Tuple[float, float]:
    """One-sided / two-sided Newey-West HAC t-stat for mean(d)."""
    d = d[np.isfinite(d)]
    n = len(d)
    if n < 30:
        return float("nan"), float("nan")
    mu = float(np.mean(d))
    e = d - mu
    gamma0 = float(np.mean(e * e))
    lrv = gamma0
    for lag in range(1, min(max_lag, n - 1) + 1):
        w = 1.0 - lag / (max_lag + 1.0)
        g = float(np.mean(e[lag:] * e[:-lag]))
        lrv += 2.0 * w * g
    lrv = max(lrv, 1e-15)
    se = math.sqrt(lrv / n)
    t_stat = mu / se
    p_val = float(2.0 * (1.0 - stats.norm.cdf(abs(t_stat))))
    return float(t_stat), p_val


def evaluate_predictor_suite(
    y: np.ndarray,
    predictors: Dict[str, np.ndarray],
    struct_key: str,
    horizon: int,
    dates: np.ndarray,
) -> Dict[str, Any]:
    """Evaluate all predictors on AUROC (DeLong), BSS, DM, and CW + crisis windows."""
    valid_y = np.isfinite(y)
    # Causal climatology baseline: expanding mean of y up to t - horizon
    clim = np.full(len(y), np.nan, dtype=np.float64)
    for t in range(120 + horizon, len(y)):
        yv = y[: t - horizon + 1]
        yv = yv[np.isfinite(yv)]
        if len(yv) >= 30:
            clim[t] = float(np.mean(yv))

    results: Dict[str, Any] = {"predictors": {}, "paired_vs_struct": {}, "crisis_windows": {}}
    probs_map: Dict[str, np.ndarray] = {}

    for name, score in predictors.items():
        mask = valid_y & np.isfinite(score)
        n_obs = int(np.sum(mask))
        n_pos = int(np.sum(y[mask] == 1))
        auc, var_auc = delong_roc_variance(y[mask], score[mask])
        se_auc = math.sqrt(var_auc) if np.isfinite(var_auc) else float("nan")
        z_50 = (auc - 0.5) / se_auc if np.isfinite(se_auc) and se_auc > 0 else float("nan")
        p_50 = float(2.0 * (1.0 - stats.norm.cdf(abs(z_50)))) if np.isfinite(z_50) else float("nan")

        probs = causal_logistic_probs(score, y, horizon=horizon)
        probs_map[name] = probs
        pmask = mask & np.isfinite(probs) & np.isfinite(clim)
        if np.sum(pmask) >= 50:
            brier_m = float(np.mean((probs[pmask] - y[pmask]) ** 2))
            brier_c = float(np.mean((clim[pmask] - y[pmask]) ** 2))
            bss = 1.0 - brier_m / max(brier_c, 1e-12)
        else:
            brier_m, brier_c, bss = float("nan"), float("nan"), float("nan")

        results["predictors"][name] = {
            "n_obs": n_obs,
            "n_pos": n_pos,
            "base_rate": float(n_pos / max(n_obs, 1)),
            "auroc": auc,
            "delong_se": se_auc,
            "delong_p_vs_050": p_50,
            "brier": brier_m,
            "brier_clim": brier_c,
            "bss": bss,
        }

    # Paired comparisons: struct_key vs each benchmark
    s_score = predictors[struct_key]
    s_prob = probs_map[struct_key]
    for name, b_score in predictors.items():
        if name == struct_key:
            continue
        delong_diff = delong_paired_test(y, s_score, b_score)
        b_prob = probs_map[name]
        pmask = valid_y & np.isfinite(s_prob) & np.isfinite(b_prob)
        if np.sum(pmask) >= 50:
            e_s = (y[pmask] - s_prob[pmask]) ** 2
            e_b = (y[pmask] - b_prob[pmask]) ** 2
            # DM: positive means structural has lower squared error (better)
            d_dm = e_b - e_s
            dm_t, dm_p = newey_west_mean_test(d_dm, max_lag=max(5, horizon))
            # Clark-West adjustment: e_b - [e_s - (p_b - p_s)^2]
            d_cw = e_b - (e_s - (b_prob[pmask] - s_prob[pmask]) ** 2)
            cw_t, cw_p = newey_west_mean_test(d_cw, max_lag=max(5, horizon))
        else:
            dm_t, dm_p, cw_t, cw_p = float("nan"), float("nan"), float("nan"), float("nan")

        results["paired_vs_struct"][name] = {
            "delong_delta_auc": delong_diff["delta_auc"],
            "delong_z": delong_diff["z_stat"],
            "delong_p": delong_diff["p_value"],
            "dm_t": dm_t,
            "dm_p": dm_p,
            "cw_t": cw_t,
            "cw_p": cw_p,
        }

    # Crisis windows AUROC
    dt_series = pd.to_datetime(dates)
    for cname, (c_start, c_end) in CRISIS_WINDOWS.items():
        cmask = (dt_series >= pd.Timestamp(c_start)) & (dt_series <= pd.Timestamp(c_end))
        c_res: Dict[str, Any] = {}
        for name, score in predictors.items():
            m = cmask & valid_y & np.isfinite(score)
            n_c = int(np.sum(m))
            n_p = int(np.sum(y[m] == 1)) if n_c > 0 else 0
            if n_c >= 10 and 2 <= n_p <= n_c - 2:
                auc_c, var_c = delong_roc_variance(y[m], score[m])
                c_res[name] = {
                    "n_obs": n_c,
                    "n_pos": n_p,
                    "auroc": auc_c,
                    "delong_se": math.sqrt(var_c) if np.isfinite(var_c) else float("nan"),
                }
            else:
                c_res[name] = {"n_obs": n_c, "n_pos": n_p, "auroc": float("nan")}
        results["crisis_windows"][cname] = c_res

    return results


# ---------------------------------------------------------------------------
# Strictly Causal Expanding-Window Structural Estimator per ETF
# ---------------------------------------------------------------------------

def run_etf_causal_structural(
    df: pd.DataFrame, has_official_nav: bool
) -> pd.DataFrame:
    """
    Run strictly causal expanding-window estimation at each date t >= MIN_BURN_IN
    using ONLY data <= t.
    """
    df = df.sort_values("Date").reset_index(drop=True)
    n = len(df)

    # Pre-allocate strictly causal output arrays
    cols = [
        "a_hat", "kappa_hat", "rho_F_hat", "A_eff_hat", "Lambda_ret_hat",
        "Lambda_ret_fund_hat", "q95_x_train", "q95_amihud_train",
        "abs_x_curr", "rvol_20d", "amihud_5d",
    ]
    out = {c: np.full(n, np.nan, dtype=np.float64) for c in cols}

    r_etf = df["r_etf"].to_numpy(dtype=np.float64)
    dF = df["dF_bps"].to_numpy(dtype=np.float64)
    amihud = df["amihud"].to_numpy(dtype=np.float64)
    dvol = df["dollar_vol"].to_numpy(dtype=np.float64)
    vix = df["VIXCLS"].to_numpy(dtype=np.float64)
    hy_oas = df["BAMLH0A0HYM2"].to_numpy(dtype=np.float64)
    f_spread = df["funding_spread_bps"].to_numpy(dtype=np.float64)
    x = df["x_bps"].to_numpy(dtype=np.float64) if has_official_nav else np.full(n, np.nan)

    # Causal rolling 20d rvol & 5d Amihud
    for t in range(20, n):
        rw = r_etf[t - 19 : t + 1]
        if np.sum(np.isfinite(rw)) >= 15:
            out["rvol_20d"][t] = float(np.nanstd(rw) * math.sqrt(252.0) * 100.0)
    for t in range(5, n):
        aw = amihud[t - 4 : t + 1]
        if np.sum(np.isfinite(aw)) >= 3:
            out["amihud_5d"][t] = float(np.nanmean(aw))

    if has_official_nav:
        out["abs_x_curr"] = np.abs(x)

    # Causal expanding-window estimation for t >= MIN_BURN_IN
    for t in range(MIN_BURN_IN, n):
        # 1. Causal 95th percentile thresholds using ONLY s <= t
        ami_hist = amihud[: t + 1]
        ami_hist = ami_hist[np.isfinite(ami_hist)]
        if len(ami_hist) >= 60:
            out["q95_amihud_train"][t] = float(np.quantile(ami_hist, 0.95))

        if not has_official_nav:
            continue

        x_hist = x[: t + 1]
        x_fin = x_hist[np.isfinite(x_hist)]
        if len(x_fin) >= 120:
            out["q95_x_train"][t] = float(np.quantile(np.abs(x_fin), 0.95))

        # 2. Causal signed flow Q_s standardized by expanding median dollar volume
        dvol_hist = dvol[: t + 1]
        med_dvol = float(np.nanmedian(dvol_hist[dvol_hist > 0])) if np.any(dvol_hist > 0) else 1.0
        Q_hist = np.sign(r_etf[: t + 1]) * (dvol_hist / max(med_dvol, 1.0))
        Q_hist = np.clip(np.nan_to_num(Q_hist, nan=0.0), -10.0, 10.0)

        # 3. Fundamental AR(1) (rho_F, sigma_F2) on dF_s <= t
        dF_hist = dF[: t + 1]
        dF_cur = dF_hist[1:]
        dF_lag = dF_hist[:-1]
        f_ok = np.isfinite(dF_cur) & np.isfinite(dF_lag)
        if np.sum(f_ok) < 60:
            continue
        dc, dl = dF_cur[f_ok], dF_lag[f_ok]
        denom_f = float(np.dot(dl, dl))
        rho_F_t = float(np.clip(np.dot(dl, dc) / max(denom_f, 1e-12), -0.5, 0.95))
        resid_f = dc - rho_F_t * dl
        sigma_F2_exp = float(np.var(resid_f))
        # Local 60d fundamental variance shrunk 50/50 toward expanding
        loc_f = resid_f[-min(ROLLING_WIN, len(resid_f)) :]
        sigma_F2_loc = 0.5 * float(np.var(loc_f)) + 0.5 * sigma_F2_exp

        # 4. Pricing-error equation x_s = alpha + a * x_{s-1} + kappa * Q_s + xi_s for s <= t
        x_cur = x_hist[1:]
        x_lag = x_hist[:-1]
        q_cur = Q_hist[1:]
        x_ok = np.isfinite(x_cur) & np.isfinite(x_lag) & np.isfinite(q_cur)
        if np.sum(x_ok) < 60:
            continue
        yx = x_cur[x_ok]
        xl_ok = x_lag[x_ok]
        q_ok = q_cur[x_ok]
        Xx = np.column_stack([np.ones(len(yx)), xl_ok, q_ok])
        beta = np.linalg.solve(Xx.T @ Xx + 1e-8 * np.eye(3), Xx.T @ yx)
        alpha_t = float(beta[0])
        a_t = float(np.clip(beta[1], 0.0, 0.99))
        kappa_exp = float(max(beta[2], 1e-5))
        resid_xi = yx - alpha_t - a_t * xl_ok - beta[2] * q_ok
        sigma_xi2_exp = float(max(np.var(resid_xi), 1e-4))
        sigma_xi2_loc = 0.5 * float(max(np.var(resid_xi[-min(ROLLING_WIN, len(resid_xi)) :]), 1e-4)) + 0.5 * sigma_xi2_exp

        # Local 60d kappa_t shrunk 50/50 toward expanding kappa_exp
        sl_start = max(0, len(yx) - ROLLING_WIN)
        dx_loc = yx[sl_start:] - alpha_t - a_t * xl_ok[sl_start:]
        q_loc = q_ok[sl_start:]
        q2_loc = float(np.dot(q_loc, q_loc))
        if q2_loc > 1e-6:
            kappa_raw_loc = max(float(np.dot(q_loc, dx_loc) / q2_loc), 1e-5)
            kappa_loc = 0.5 * kappa_raw_loc + 0.5 * kappa_exp
        else:
            kappa_loc = kappa_exp

        # 5. Feedback budget S_M_t from causal flow sensitivity to lagged return
        dp_hist = dF_hist + np.concatenate([[0.0], np.diff(np.nan_to_num(x_hist, nan=0.0))])
        dp_lag = dp_hist[:-1]
        q_next = Q_hist[1:]
        m_ok = np.isfinite(dp_lag) & np.isfinite(q_next)
        if np.sum(m_ok) >= 60:
            dpl, qn = dp_lag[m_ok], q_next[m_ok]
            s_raw = float(np.dot(dpl, qn) / max(np.dot(dpl, dpl), 1e-8))
            S_M_t = float(np.clip(s_raw, 0.0, 0.85 / max(kappa_exp, 1e-4)))
        else:
            S_M_t = 0.0

        # 6. Invert expanding baseline A_eff_base, scale by local liquidity stress (kappa_loc / kappa_exp),
        # and evaluate Lambda_ret_t at local (sigma_F2_loc, sigma_xi2_loc)
        A_eff_base = invert_A_eff_from_kappa(
            kappa_exp, a_t, rho_F_t, sigma_F2_exp, sigma_xi2_exp, S_M_t
        )
        A_eff_t = A_eff_base * float(np.clip(kappa_loc / max(kappa_exp, 1e-5), 0.25, 4.0))
        lam_t = compute_lambda_ret(
            a_t, rho_F_t, sigma_F2_loc, sigma_xi2_loc, S_M_t, A_eff_t
        )

        # 7. Funding-augmented A_eff_fund_t using causal expanding z-score of HY OAS + funding spread
        z_components = []
        for arr in (hy_oas[: t + 1], f_spread[: t + 1]):
            fin = arr[np.isfinite(arr)]
            if len(fin) >= 30 and np.isfinite(arr[-1]):
                sd_a = max(float(np.std(fin)), 1e-6)
                z_components.append(float(np.clip((arr[-1] - np.mean(fin)) / sd_a, -3.0, 3.0)))
        z_fund = float(np.mean(z_components)) if z_components else 0.0
        A_eff_fund_t = A_eff_t * math.exp(0.5 * z_fund)
        lam_fund_t = compute_lambda_ret(
            a_t, rho_F_t, sigma_F2_loc, sigma_xi2_loc, S_M_t, A_eff_fund_t
        )

        out["a_hat"][t] = a_t
        out["kappa_hat"][t] = kappa_loc
        out["rho_F_hat"][t] = rho_F_t
        out["A_eff_hat"][t] = A_eff_t
        out["Lambda_ret_hat"][t] = lam_t
        out["Lambda_ret_fund_hat"][t] = lam_fund_t

    for k, v in out.items():
        df[k] = v
    return df


# ---------------------------------------------------------------------------
# Main Pipeline
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.time()
    print("[Test S4] Checking iShares NAV endpoint reachability...")
    ishares_status = check_ishares_nav_access()

    print("[Test S4] Fetching FRED macro & dealer-funding series...")
    macro = build_macro_funding_table()

    print("[Test S4] Loading official ProShares historical NAV CSV...")
    nav_df = pd.read_csv(PROSHARES_NAV_CSV)
    nav_df["Date"] = pd.to_datetime(nav_df["Date"])
    nav_df["NAV"] = pd.to_numeric(nav_df["NAV"], errors="coerce")

    und_cache: Dict[str, pd.DataFrame] = {}
    all_unds = sorted({s["und"] for s in PROSHARES_SPECS} | set(SPOT_AMIHUD_TICKERS))
    for tk in all_unds:
        print(f"[Test S4] Fetching yfinance OHLCV for {tk}...")
        udf = fetch_yf_series(tk)
        udf["r_etf"] = udf["Adj Close"].pct_change()
        udf["dF_bps"] = np.log(udf["Adj Close"].clip(lower=1e-8)).diff() * 1e4
        udf["dollar_vol"] = udf["Close"] * udf["Volume"]
        udf["amihud"] = np.where(
            udf["dollar_vol"] > 0, np.abs(udf["r_etf"]) / (udf["dollar_vol"] / 1e6), np.nan
        )
        und_cache[tk] = udf

    results: Dict[str, Any] = {
        "test": "Test S4: Real-Market U.S. ETF-NAV + Dealer-Funding OOS Test",
        "protocol": {
            "burn_in_days": MIN_BURN_IN,
            "rolling_window_days": ROLLING_WIN,
            "strictly_causal": True,
            "proshares_nav_source": str(PROSHARES_NAV_CSV),
            "ishares_nav_probe": ishares_status,
            "fred_series": ["VIXCLS", "BAMLH0A0HYM2", "TEDRATE", "SOFR", "IORB", "IOER"],
        },
        "proshares_official_nav_etfs": {},
        "spot_amihud_only_etfs": {},
    }

    # ------------------------------------------------------------------
    # 1. ProShares Official NAV ETFs (10 ETFs across Equity, Treasury, Credit)
    # ------------------------------------------------------------------
    for spec in PROSHARES_SPECS:
        tk, und, lev, ac = spec["ticker"], spec["und"], spec["L"], spec["asset_class"]
        print(f"[Test S4] Running causal OOS pipeline for ProShares {tk} ({ac}, L={lev}, und={und})...")
        sub_nav = (
            nav_df[(nav_df["Ticker"] == tk) & (nav_df["Date"] >= START_DATE)][["Date", "NAV"]]
            .dropna()
            .sort_values("Date")
            .drop_duplicates("Date")
        )
        px = fetch_yf_series(tk)
        px["r_etf"] = px["Adj Close"].pct_change()
        px["dollar_vol"] = px["Close"] * px["Volume"]
        px["amihud"] = np.where(
            px["dollar_vol"] > 0, np.abs(px["r_etf"]) / (px["dollar_vol"] / 1e6), np.nan
        )

        udf = und_cache[und][["Date", "dF_bps"]].copy()
        m = sub_nav.merge(px, on="Date", how="inner").merge(udf, on="Date", how="inner")
        m = m.merge(macro[["Date", "VIXCLS", "BAMLH0A0HYM2", "funding_spread_bps"]], on="Date", how="left")
        m = m[(m["Close"] > 0) & (m["NAV"] > 0)].sort_values("Date").reset_index(drop=True)
        m["x_bps"] = (np.log(m["Close"]) - np.log(m["NAV"])) * 1e4

        m_est = run_etf_causal_structural(m, has_official_nav=True)
        dates = m_est["Date"].to_numpy()

        # Construct strictly forward targets (1d and 5d)
        abs_x = np.abs(m_est["x_bps"].to_numpy(dtype=np.float64))
        q95_x = m_est["q95_x_train"].to_numpy(dtype=np.float64)
        ami = m_est["amihud"].to_numpy(dtype=np.float64)
        q95_a = m_est["q95_amihud_train"].to_numpy(dtype=np.float64)

        n = len(m_est)
        y_x_1d = np.full(n, np.nan)
        y_x_5d = np.full(n, np.nan)
        y_a_1d = np.full(n, np.nan)
        y_a_5d = np.full(n, np.nan)

        for t in range(n - 1):
            if np.isfinite(q95_x[t]) and np.isfinite(abs_x[t + 1]):
                y_x_1d[t] = float(abs_x[t + 1] > q95_x[t])
            if np.isfinite(q95_a[t]) and np.isfinite(ami[t + 1]):
                y_a_1d[t] = float(ami[t + 1] > q95_a[t])
        for t in range(n - 5):
            if np.isfinite(q95_x[t]) and np.all(np.isfinite(abs_x[t + 1 : t + 6])):
                y_x_5d[t] = float(np.max(abs_x[t + 1 : t + 6]) > q95_x[t])
            if np.isfinite(q95_a[t]) and np.all(np.isfinite(ami[t + 1 : t + 6])):
                y_a_5d[t] = float(np.max(ami[t + 1 : t + 6]) > q95_a[t])

        # Stress score = -Lambda_ret (higher = closer to liquidity fold / smaller Lambda_ret)
        preds = {
            "neg_Lambda_ret": -m_est["Lambda_ret_hat"].to_numpy(dtype=np.float64),
            "neg_Lambda_ret_fund": -m_est["Lambda_ret_fund_hat"].to_numpy(dtype=np.float64),
            "abs_x_lag1": m_est["abs_x_curr"].to_numpy(dtype=np.float64),
            "rvol_20d": m_est["rvol_20d"].to_numpy(dtype=np.float64),
            "vix": m_est["VIXCLS"].to_numpy(dtype=np.float64),
            "amihud_5d": m_est["amihud_5d"].to_numpy(dtype=np.float64),
        }

        results["proshares_official_nav_etfs"][tk] = {
            "ticker": tk,
            "underlying": und,
            "leverage": lev,
            "asset_class": ac,
            "data_source": "official_proshares_nav_csv + yfinance",
            "date_start": str(m_est["Date"].iloc[0].date()),
            "date_end": str(m_est["Date"].iloc[-1].date()),
            "n_total_days": int(n),
            "nav_blowout_1d": evaluate_predictor_suite(y_x_1d, preds, "neg_Lambda_ret_fund", 1, dates),
            "nav_blowout_5d": evaluate_predictor_suite(y_x_5d, preds, "neg_Lambda_ret_fund", 5, dates),
            "amihud_blowout_1d": evaluate_predictor_suite(y_a_1d, preds, "neg_Lambda_ret_fund", 1, dates),
            "amihud_blowout_5d": evaluate_predictor_suite(y_a_5d, preds, "neg_Lambda_ret_fund", 5, dates),
        }

    # ------------------------------------------------------------------
    # 2. Spot/Bond ETFs without Public Historical NAV (Amihud-only)
    # ------------------------------------------------------------------
    for tk in SPOT_AMIHUD_TICKERS:
        print(f"[Test S4] Running Amihud-only OOS benchmarks for {tk} (no public NAV CSV)...")
        m = und_cache[tk].copy()
        m = m.merge(macro[["Date", "VIXCLS", "BAMLH0A0HYM2", "funding_spread_bps"]], on="Date", how="left")
        m = m.sort_values("Date").reset_index(drop=True)
        m_est = run_etf_causal_structural(m, has_official_nav=False)
        dates = m_est["Date"].to_numpy()
        ami = m_est["amihud"].to_numpy(dtype=np.float64)
        q95_a = m_est["q95_amihud_train"].to_numpy(dtype=np.float64)
        n = len(m_est)
        y_a_1d = np.full(n, np.nan)
        y_a_5d = np.full(n, np.nan)
        for t in range(n - 1):
            if np.isfinite(q95_a[t]) and np.isfinite(ami[t + 1]):
                y_a_1d[t] = float(ami[t + 1] > q95_a[t])
        for t in range(n - 5):
            if np.isfinite(q95_a[t]) and np.all(np.isfinite(ami[t + 1 : t + 6])):
                y_a_5d[t] = float(np.max(ami[t + 1 : t + 6]) > q95_a[t])

        # Causal expanding z-score of funding stress
        hy = m_est["BAMLH0A0HYM2"].to_numpy(dtype=np.float64)
        fs = m_est["funding_spread_bps"].to_numpy(dtype=np.float64)
        fund_z = np.full(n, np.nan)
        for t in range(MIN_BURN_IN, n):
            zc = []
            for arr in (hy[: t + 1], fs[: t + 1]):
                fin = arr[np.isfinite(arr)]
                if len(fin) >= 30 and np.isfinite(arr[-1]):
                    zc.append(float(np.clip((arr[-1] - np.mean(fin)) / max(float(np.std(fin)), 1e-6), -3.0, 3.0)))
            if zc:
                fund_z[t] = float(np.mean(zc))

        preds = {
            "funding_stress_z": fund_z,
            "rvol_20d": m_est["rvol_20d"].to_numpy(dtype=np.float64),
            "vix": m_est["VIXCLS"].to_numpy(dtype=np.float64),
            "amihud_5d": m_est["amihud_5d"].to_numpy(dtype=np.float64),
        }
        results["spot_amihud_only_etfs"][tk] = {
            "ticker": tk,
            "data_source": "yfinance_ohlcv_only (ishares/sponsor historical NAV CSV blocked or unavailable)",
            "date_start": str(m_est["Date"].iloc[0].date()),
            "date_end": str(m_est["Date"].iloc[-1].date()),
            "n_total_days": int(n),
            "amihud_blowout_1d": evaluate_predictor_suite(y_a_1d, preds, "funding_stress_z", 1, dates),
            "amihud_blowout_5d": evaluate_predictor_suite(y_a_5d, preds, "funding_stress_z", 5, dates),
        }

    results["runtime_sec"] = round(time.time() - t0, 2)
    OUT_JSON.write_text(json.dumps(results, indent=2))
    print(f"[Test S4] Done in {results['runtime_sec']}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
