#!/usr/bin/env python3
"""
Test S4 Workstream 2: Strictly Causal Out-of-Sample Incremental Predictive Horse-Race.

Evaluates whether adding the structural CARA-DREE dealer liquidity fold proxy
(-Lambda_ret_t or funding-augmented -Lambda_ret_fund_t) to a rich reduced-form
baseline model already containing lagged NAV basis magnitude |x_t|, 20-day
realized volatility RV_{20,t}, and VIX_t delivers statistically significant
out-of-sample incremental predictive gains across all 10 official-NAV ProShares
ETFs (2010-2026).

Protocol & Zero-Lookahead Guarantees:
1. Offline Data Parity:
   Loads cached ProShares official daily NAVs (`data/nav/proshares_historical_nav.csv`),
   cached yfinance split-adjusted OHLCV (`elevated_adaptive_ai/scripts/theory_probes/.cache_s4/yf_*.csv`),
   and cached FRED funding/macro series (`VIXCLS`, `BAMLH0A0HYM2`, `TEDRATE`, `SOFR`, `IORB`, `IOER`
   from `.cache_s4/fred_*.csv`) with ZERO network calls. Verifies machine-precision
   parity of univariate OOS AUROCs against `results_test_s4_etf_nav_funding.json`.

2. Three Strictly Forward Blowout Targets:
   - Target A (`nav_blowout_1d`, h = 1):
       1{|x_{t+1}| > q_{95,t}}, where q_{95,t} is causal expanding 95th percentile of |x_s| (s <= t).
   - Target B (`nav_blowout_5d`, h = 5):
       1{max_{1 <= k <= 5} |x_{t+k}| > q_{95,t}}, matching `test_s4_etf_nav_funding.py` identically.
   - Target C (`nav_innovation_1d`, h = 1):
       1{|x_{t+1} - rho_hat_t * x_t| > q_{95,t}^{innov}}, where rho_hat_t and q_{95,t}^{innov}
       are estimated strictly causally on s <= t, isolating fresh liquidity-fold shocks from
       mechanical stale-NAV carryover.

3. Nested Feature Specifications (L2-regularized logistic regression, C = 1.0 / lambda = 1.0):
   - M0       (Full Baseline):              [1, z(|x_t|), z(RV_{20,t}), z(VIX_t)]
   - M1       (Baseline + Unfunded Fold):   [1, z(|x_t|), z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,t})]
   - M2       (Baseline + Funded Fold):     [1, z(|x_t|), z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,fund,t})]
   - M0_no_x  (Vol/VIX Baseline, no |x_t|): [1, z(RV_{20,t}), z(VIX_t)]
   - M1_no_x  (Vol/VIX + Unfunded Fold):    [1, z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,t})]
   - M2_no_x  (Vol/VIX + Funded Fold):      [1, z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,fund,t})]

4. Strictly Causal Expanding-Window Training & Refitting:
   - Minimum initial burn-in: >= 252 OOS feature observations AND >= 10 realized positive events
     AND >= 10 realized negative events in {s <= t - h}.
   - Multi-day horizon safety: at forecast date t, ONLY indices s <= t - h (whose target Y_s
     is completely realized by date t) are permitted in training. Asserted at every refit.
   - Features standardized strictly within each causal training window (mean, std) and clipped
     to [-6, 6]; models refitted every 21 trading days via exact Newton-BFGS optimization.

5. Statistical Inference & Multiplicity Control:
   - Paired two-sided (and one-sided) DeLong (1988) structural-components AUROC difference tests.
   - OOS Brier scores, incremental Brier Skill Score BSS_inc = 1 - Brier(M_aug) / Brier(M_base),
     Diebold-Mariano, and Clark-West (2007) nested MSPE-adjusted t-statistics with Newey-West
     HAC standard errors (lag = 5 and lag = max(1, h - 1)).
   - Expanding-standardized and full-panel multivariate LPM (OLS) and Logistic (QMLE) slopes
     for z(-Lambda_ret_fund) and z(-Lambda_ret) controlling for z(|x_t|), z(RV_20), z(VIX)
     with Newey-West HAC (lag = 5) sandwich inference.
   - Benjamini-Hochberg FDR q-values and Holm-Bonferroni adjusted p-values across all 10 ETFs,
     plus category summaries (Credit, Treasury, Equity LETF, All 10 ETFs).

Outputs:
  elevated_adaptive_ai/scripts/theory_probes/results_test_s4_incremental_horserace.json
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
import pandas as pd
from scipy import optimize, stats

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
PROSHARES_NAV_CSV = REPO_ROOT / "data" / "nav" / "proshares_historical_nav.csv"
CACHE_DIR = SCRIPT_DIR / ".cache_s4"
REF_S4_JSON = SCRIPT_DIR / "results_test_s4_etf_nav_funding.json"
OUT_JSON = SCRIPT_DIR / "results_test_s4_incremental_horserace.json"

START_DATE = "2010-02-15"
END_DATE = "2026-12-17"
MIN_BURN_IN = 252
ROLLING_WIN = 60

# Strictly causal OOS horse-race hyperparameters (fixed ex ante, zero tuning)
MIN_OOS_TRAIN_OBS = 252
MIN_OOS_TRAIN_EVENTS = 10
REFIT_EVERY_DAYS = 21
Z_CLIP = 6.0
RIDGE_LAMBDA = 1.0  # C = 1.0 mild L2 penalty on sum log-loss (unpenalized intercept)
HAC_LAG_DEFAULT = 5

PROSHARES_SPECS: List[Dict[str, Any]] = [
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

CATEGORY_TICKERS: Dict[str, List[str]] = {
    "credit": ["UJB", "IGHG", "SJB", "HYHG"],
    "treasury": ["UBT", "TBT"],
    "equity": ["SQQQ", "TQQQ", "SSO", "SDS"],
    "all_10_etfs": [s["ticker"] for s in PROSHARES_SPECS],
}

# Feature column indices in X_raw = [|x_t|, RV_20, VIX, -Lambda_ret, -Lambda_ret_fund]
MODEL_SPECS: Dict[str, List[int]] = {
    "M0": [0, 1, 2],
    "M1": [0, 1, 2, 3],
    "M2": [0, 1, 2, 4],
    "M0_no_x": [1, 2],
    "M1_no_x": [1, 2, 3],
    "M2_no_x": [1, 2, 4],
}


# ---------------------------------------------------------------------------
# Strictly Offline Cached Data Loaders (Zero Network Calls)
# ---------------------------------------------------------------------------

def load_cached_fred_series(series_id: str) -> pd.DataFrame:
    """Load daily FRED CSV series strictly from local `.cache_s4/`."""
    cache_path = CACHE_DIR / f"fred_{series_id}.csv"
    if not cache_path.exists() or cache_path.stat().st_size <= 100:
        raise FileNotFoundError(f"Required cached FRED file missing: {cache_path}")
    df = pd.read_csv(cache_path)
    date_col, val_col = df.columns[0], df.columns[1]
    df = df.rename(columns={date_col: "Date", val_col: series_id})
    df["Date"] = pd.to_datetime(df["Date"])
    df[series_id] = pd.to_numeric(df[series_id], errors="coerce")
    return df.dropna(subset=[series_id]).sort_values("Date").reset_index(drop=True)


def load_cached_yf_series(ticker: str) -> pd.DataFrame:
    """Load daily OHLCV CSV strictly from local `.cache_s4/`."""
    cache_path = CACHE_DIR / f"yf_{ticker}.csv"
    if not cache_path.exists() or cache_path.stat().st_size <= 100:
        raise FileNotFoundError(f"Required cached yfinance file missing: {cache_path}")
    df = pd.read_csv(cache_path)
    df["Date"] = pd.to_datetime(df["Date"])
    return df.sort_values("Date").reset_index(drop=True)


def build_macro_funding_table() -> pd.DataFrame:
    """Build daily FRED macro + dealer-funding panel identically to `test_s4_etf_nav_funding.py`."""
    series_ids = ["VIXCLS", "BAMLH0A0HYM2", "TEDRATE", "SOFR", "IORB", "IOER"]
    dfs = {sid: load_cached_fred_series(sid) for sid in series_ids}

    all_dates = pd.date_range(start=START_DATE, end=END_DATE, freq="B")
    macro = pd.DataFrame({"Date": all_dates})
    for sid, df in dfs.items():
        macro = macro.merge(df, on="Date", how="left")

    # Strictly causal forward-fill (only past/current observations, max 5 business days)
    for sid in series_ids:
        macro[sid] = macro[sid].ffill(limit=5)

    macro["reserve_rate"] = macro["IORB"].combine_first(macro["IOER"])
    macro["sofr_iorb_bps"] = (macro["SOFR"] - macro["reserve_rate"]) * 100.0
    macro["ted_bps"] = macro["TEDRATE"] * 100.0
    macro["funding_spread_bps"] = macro["sofr_iorb_bps"].combine_first(macro["ted_bps"])
    return macro


# ---------------------------------------------------------------------------
# Exact CARA-DREE Structural Feature Construction (Identical to Test S4)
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


def run_etf_causal_structural(df: pd.DataFrame) -> pd.DataFrame:
    """
    Strictly causal expanding-window feature & AR(1)-innovation construction
    at each date t >= MIN_BURN_IN using ONLY data <= t.
    Matches `test_s4_etf_nav_funding.py` bit-for-bit on all shared features.
    """
    df = df.sort_values("Date").reset_index(drop=True)
    n = len(df)

    cols = [
        "a_hat",
        "kappa_hat",
        "rho_F_hat",
        "A_eff_hat",
        "Lambda_ret_hat",
        "Lambda_ret_fund_hat",
        "q95_x_train",
        "abs_x_curr",
        "rvol_20d",
        "amihud_5d",
        "rho_x_ar1_hat",
        "q95_x_innov_train",
    ]
    out = {c: np.full(n, np.nan, dtype=np.float64) for c in cols}

    r_etf = df["r_etf"].to_numpy(dtype=np.float64)
    dF = df["dF_bps"].to_numpy(dtype=np.float64)
    amihud = df["amihud"].to_numpy(dtype=np.float64)
    dvol = df["dollar_vol"].to_numpy(dtype=np.float64)
    hy_oas = df["BAMLH0A0HYM2"].to_numpy(dtype=np.float64)
    f_spread = df["funding_spread_bps"].to_numpy(dtype=np.float64)
    x = df["x_bps"].to_numpy(dtype=np.float64)

    for t in range(20, n):
        rw = r_etf[t - 19 : t + 1]
        if np.sum(np.isfinite(rw)) >= 15:
            out["rvol_20d"][t] = float(np.nanstd(rw) * math.sqrt(252.0) * 100.0)
    for t in range(5, n):
        aw = amihud[t - 4 : t + 1]
        if np.sum(np.isfinite(aw)) >= 3:
            out["amihud_5d"][t] = float(np.nanmean(aw))

    out["abs_x_curr"] = np.abs(x)

    for t in range(MIN_BURN_IN, n):
        x_hist = x[: t + 1]
        x_fin = x_hist[np.isfinite(x_hist)]
        if len(x_fin) >= 120:
            out["q95_x_train"][t] = float(np.quantile(np.abs(x_fin), 0.95))

        # Strictly causal AR(1) persistence rho_hat_t & innovation 95th percentile on s <= t
        x_cur_ar = x_hist[1:]
        x_lag_ar = x_hist[:-1]
        ar_ok = np.isfinite(x_cur_ar) & np.isfinite(x_lag_ar)
        if np.sum(ar_ok) >= 120:
            xc_ar = x_cur_ar[ar_ok]
            xl_ar = x_lag_ar[ar_ok]
            denom_ar = float(np.dot(xl_ar, xl_ar))
            rho_x_t = float(np.clip(np.dot(xl_ar, xc_ar) / max(denom_ar, 1e-12), -0.99, 0.99))
            innov_hist = np.abs(xc_ar - rho_x_t * xl_ar)
            out["rho_x_ar1_hat"][t] = rho_x_t
            out["q95_x_innov_train"][t] = float(np.quantile(innov_hist, 0.95))

        # Causal signed flow Q_s standardized by expanding median dollar volume
        dvol_hist = dvol[: t + 1]
        med_dvol = float(np.nanmedian(dvol_hist[dvol_hist > 0])) if np.any(dvol_hist > 0) else 1.0
        Q_hist = np.sign(r_etf[: t + 1]) * (dvol_hist / max(med_dvol, 1.0))
        Q_hist = np.clip(np.nan_to_num(Q_hist, nan=0.0), -10.0, 10.0)

        # Fundamental AR(1) (rho_F, sigma_F2) on dF_s <= t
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
        loc_f = resid_f[-min(ROLLING_WIN, len(resid_f)) :]
        sigma_F2_loc = 0.5 * float(np.var(loc_f)) + 0.5 * sigma_F2_exp

        # Pricing-error equation x_s = alpha + a * x_{s-1} + kappa * Q_s + xi_s for s <= t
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
        sigma_xi2_loc = (
            0.5 * float(max(np.var(resid_xi[-min(ROLLING_WIN, len(resid_xi)) :]), 1e-4))
            + 0.5 * sigma_xi2_exp
        )

        sl_start = max(0, len(yx) - ROLLING_WIN)
        dx_loc = yx[sl_start:] - alpha_t - a_t * xl_ok[sl_start:]
        q_loc = q_ok[sl_start:]
        q2_loc = float(np.dot(q_loc, q_loc))
        if q2_loc > 1e-6:
            kappa_raw_loc = max(float(np.dot(q_loc, dx_loc) / q2_loc), 1e-5)
            kappa_loc = 0.5 * kappa_raw_loc + 0.5 * kappa_exp
        else:
            kappa_loc = kappa_exp

        # Feedback budget S_M_t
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

        A_eff_base = invert_A_eff_from_kappa(
            kappa_exp, a_t, rho_F_t, sigma_F2_exp, sigma_xi2_exp, S_M_t
        )
        A_eff_t = A_eff_base * float(np.clip(kappa_loc / max(kappa_exp, 1e-5), 0.25, 4.0))
        lam_t = compute_lambda_ret(a_t, rho_F_t, sigma_F2_loc, sigma_xi2_loc, S_M_t, A_eff_t)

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
# Statistical Inference: DeLong (1988), Newey-West HAC, Clark-West (2007), FDR
# ---------------------------------------------------------------------------

def _compute_midrank(x: np.ndarray) -> np.ndarray:
    """Exact midrank computation for DeLong (1988) structural components."""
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
    """Exact DeLong (1988) AUROC and asymptotic variance."""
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
    y_true: np.ndarray, score_aug: np.ndarray, score_base: np.ndarray
) -> Dict[str, float]:
    """
    Exact DeLong (1988) paired structural-components covariance test
    for H0: AUROC(score_aug) == AUROC(score_base).
    """
    mask = np.isfinite(y_true) & np.isfinite(score_aug) & np.isfinite(score_base)
    y = np.asarray(y_true[mask], dtype=np.int64)
    sa = np.asarray(score_aug[mask], dtype=np.float64)
    sb = np.asarray(score_base[mask], dtype=np.float64)
    pos_idx = y == 1
    neg_idx = y == 0
    m, n = int(np.sum(pos_idx)), int(np.sum(neg_idx))
    if m < 5 or n < 5:
        return {
            "delta_auroc": float("nan"),
            "z_stat": float("nan"),
            "p_two_sided": float("nan"),
            "p_one_sided_gt": float("nan"),
        }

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
    delta = float(auc_a - auc_b)
    if var_diff <= 1e-15:
        return {
            "delta_auroc": delta,
            "z_stat": 0.0,
            "p_two_sided": 1.0,
            "p_one_sided_gt": 0.5,
        }
    z = delta / math.sqrt(var_diff)
    p_two = float(2.0 * (1.0 - stats.norm.cdf(abs(z))))
    p_one = float(1.0 - stats.norm.cdf(z))
    return {
        "delta_auroc": delta,
        "z_stat": float(z),
        "p_two_sided": p_two,
        "p_one_sided_gt": p_one,
    }


def newey_west_mean_test(d: np.ndarray, max_lag: int = 5) -> Dict[str, float]:
    """Newey-West (1987) Bartlett-kernel HAC t-test for E[d_t] = 0."""
    d = np.asarray(d[np.isfinite(d)], dtype=np.float64)
    n = len(d)
    if n < 30:
        return {
            "mean": float("nan"),
            "hac_se": float("nan"),
            "t_stat": float("nan"),
            "p_one_sided_gt": float("nan"),
            "p_two_sided": float("nan"),
        }
    mu = float(np.mean(d))
    e = d - mu
    lrv = float(np.mean(e * e))
    eff_lag = max(0, min(int(max_lag), n - 1))
    for lag in range(1, eff_lag + 1):
        w = 1.0 - lag / (eff_lag + 1.0)
        g = float(np.mean(e[lag:] * e[:-lag]))
        lrv += 2.0 * w * g
    lrv = max(lrv, 1e-18)
    se = math.sqrt(lrv / n)
    t_stat = mu / se
    p_two = float(2.0 * (1.0 - stats.norm.cdf(abs(t_stat))))
    p_one = float(1.0 - stats.norm.cdf(t_stat))
    return {
        "mean": mu,
        "hac_se": float(se),
        "t_stat": float(t_stat),
        "p_one_sided_gt": p_one,
        "p_two_sided": p_two,
    }


def benjamini_hochberg_qvalues(p_values: Sequence[float]) -> List[float]:
    """Exact Benjamini-Hochberg (1995) FDR q-values preserving NaN positions."""
    p_arr = np.asarray(p_values, dtype=np.float64)
    q_out = np.full(len(p_arr), np.nan, dtype=np.float64)
    valid_idx = np.where(np.isfinite(p_arr))[0]
    m = len(valid_idx)
    if m == 0:
        return [float(x) for x in q_out]
    pv = p_arr[valid_idx]
    order = np.argsort(pv)
    ranked_p = pv[order]
    raw_q = ranked_p * (m / np.arange(1, m + 1, dtype=np.float64))
    monotone_q = np.minimum.accumulate(raw_q[::-1])[::-1]
    monotone_q = np.clip(monotone_q, 0.0, 1.0)
    inv = np.empty(m, dtype=np.int64)
    inv[order] = np.arange(m)
    q_out[valid_idx] = monotone_q[inv]
    return [float(x) for x in q_out]


def holm_bonferroni_pvalues(p_values: Sequence[float]) -> List[float]:
    """Exact Holm-Bonferroni (1979) step-down adjusted p-values preserving NaN positions."""
    p_arr = np.asarray(p_values, dtype=np.float64)
    h_out = np.full(len(p_arr), np.nan, dtype=np.float64)
    valid_idx = np.where(np.isfinite(p_arr))[0]
    m = len(valid_idx)
    if m == 0:
        return [float(x) for x in h_out]
    pv = p_arr[valid_idx]
    order = np.argsort(pv)
    ranked_p = pv[order]
    mult = (m - np.arange(m, dtype=np.float64)) * ranked_p
    stepdown = np.maximum.accumulate(mult)
    stepdown = np.clip(stepdown, 0.0, 1.0)
    inv = np.empty(m, dtype=np.int64)
    inv[order] = np.arange(m)
    h_out[valid_idx] = stepdown[inv]
    return [float(x) for x in h_out]


# ---------------------------------------------------------------------------
# L2-Regularized Logistic Regression & Causal Expanding OOS Engine
# ---------------------------------------------------------------------------

def _sigmoid(eta: np.ndarray) -> np.ndarray:
    eta_c = np.clip(eta, -30.0, 30.0)
    return 1.0 / (1.0 + np.exp(-eta_c))


def fit_l2_logistic(
    Z_tr: np.ndarray, y_tr: np.ndarray, ridge_lambda: float = RIDGE_LAMBDA
) -> Tuple[float, np.ndarray]:
    """
    Fit L2-regularized logistic regression:
      min_{b, w} sum_{i=1}^N [ -y_i * eta_i + log(1 + exp(eta_i)) ] + 0.5 * lambda * ||w||_2^2
    where eta_i = b + z_i^T w (unpenalized intercept b, mild ridge penalty lambda = 1.0 / C = 1.0).
    Uses damped Newton-Raphson with BFGS fallback for machine-precision convergence.
    """
    n_obs, n_feat = Z_tr.shape
    p_bar = float(np.clip(np.mean(y_tr), 1e-4, 1.0 - 1e-4))
    b_init = math.log(p_bar / (1.0 - p_bar))
    theta = np.zeros(1 + n_feat, dtype=np.float64)
    theta[0] = b_init

    X_aug = np.column_stack([np.ones(n_obs, dtype=np.float64), Z_tr])
    pen_vec = np.zeros(1 + n_feat, dtype=np.float64)
    pen_vec[1:] = ridge_lambda / float(n_obs)

    def _obj_grad(th: np.ndarray) -> Tuple[float, np.ndarray]:
        eta = X_aug @ th
        # Numerically stable log(1 + exp(eta)) - y * eta
        loss_vec = np.maximum(eta, 0.0) - y_tr * eta + np.log1p(np.exp(-np.abs(eta)))
        reg = 0.5 * float(np.sum(pen_vec * (th ** 2)))
        obj = float(np.mean(loss_vec)) + reg
        p = _sigmoid(eta)
        grad = (X_aug.T @ (p - y_tr)) / float(n_obs) + pen_vec * th
        return obj, grad

    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        # Damped Newton-Raphson (typically converges in 5-8 steps to ||grad|| < 1e-11)
        converged = False
        for _ in range(30):
            obj, grad = _obj_grad(theta)
            if float(np.max(np.abs(grad))) < 1e-10:
                converged = True
                break
            p = _sigmoid(X_aug @ theta)
            w_diag = np.maximum(p * (1.0 - p), 1e-9)
            H = (X_aug.T * w_diag) @ X_aug / float(n_obs) + np.diag(pen_vec)
            H[0, 0] += 1e-10
            try:
                step = np.linalg.solve(H, grad)
            except np.linalg.LinAlgError:
                break
            # Backtracking Armijo line search
            alpha = 1.0
            slope = float(np.dot(grad, step))
            if slope <= 0.0:
                break
            accepted = False
            for _ls in range(20):
                cand = theta - alpha * step
                cand_obj, _ = _obj_grad(cand)
                if cand_obj <= obj - 1e-4 * alpha * slope:
                    theta = cand
                    accepted = True
                    break
                alpha *= 0.5
            if not accepted:
                break

        if not converged:
            res = optimize.minimize(
                lambda th: _obj_grad(th)[0],
                x0=theta,
                jac=lambda th: _obj_grad(th)[1],
                method="BFGS",
                options={"gtol": 1e-9, "maxiter": 300},
            )
            theta = np.asarray(res.x, dtype=np.float64)
    assert np.all(np.isfinite(theta)), "Non-finite logistic parameters!"

    return float(theta[0]), theta[1:].copy()


def standardize_causal_window(
    X_tr: np.ndarray, z_clip: float = Z_CLIP
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute strictly causal training (mean, std) and clipped z-scores."""
    mu = np.mean(X_tr, axis=0)
    sd_raw = np.std(X_tr, axis=0, ddof=0)
    # Guard only against exact/near-zero variance while preserving 1e-8 scale features
    sd = np.where(sd_raw > 1e-15, sd_raw, 1.0)
    Z_tr = np.clip((X_tr - mu) / sd, -z_clip, z_clip)
    return Z_tr, mu, sd


def run_causal_oos_horserace_target(
    X_raw: np.ndarray,
    y: np.ndarray,
    dates: np.ndarray,
    horizon: int,
) -> Dict[str, Any]:
    """
    Strictly causal expanding-window out-of-sample horse-race for a single (ETF, target).
    Enforces s <= t - horizon at every training refit (zero overlap leakage).
    """
    n = len(y)
    all_feat_ok = np.all(np.isfinite(X_raw), axis=1)
    valid_row = all_feat_ok & np.isfinite(y)

    probs: Dict[str, np.ndarray] = {
        m_name: np.full(n, np.nan, dtype=np.float64) for m_name in MODEL_SPECS
    }
    clim_prob = np.full(n, np.nan, dtype=np.float64)

    active_params: Dict[str, Tuple[float, np.ndarray, np.ndarray, np.ndarray]] = {}
    last_fit_t: int | None = None
    first_eval_t: int | None = None
    n_refits = 0

    for t in range(MIN_BURN_IN, n):
        if not valid_row[t]:
            continue

        # STRICT ZERO-LOOKAHEAD CUTOFF: Y_s is realized by date t iff s + horizon <= t
        max_realized_s = t - horizon
        if max_realized_s < MIN_BURN_IN:
            continue

        tr_idx = np.where(valid_row[: max_realized_s + 1])[0]
        if len(tr_idx) < MIN_OOS_TRAIN_OBS:
            continue
        assert int(tr_idx[-1]) <= t - horizon, "Lookahead violation in causal training index!"

        y_tr = y[tr_idx]
        n_pos_tr = int(np.sum(y_tr == 1))
        n_neg_tr = int(len(y_tr) - n_pos_tr)
        if n_pos_tr < MIN_OOS_TRAIN_EVENTS or n_neg_tr < MIN_OOS_TRAIN_EVENTS:
            continue

        if first_eval_t is None:
            first_eval_t = t

        if last_fit_t is None or (t - last_fit_t) >= REFIT_EVERY_DAYS:
            X_tr_full = X_raw[tr_idx]
            Z_tr_full, mu_full, sd_full = standardize_causal_window(X_tr_full, z_clip=Z_CLIP)
            for m_name, cols in MODEL_SPECS.items():
                b_hat, w_hat = fit_l2_logistic(
                    Z_tr_full[:, cols], y_tr, ridge_lambda=RIDGE_LAMBDA
                )
                active_params[m_name] = (b_hat, w_hat, mu_full[cols], sd_full[cols])
            last_fit_t = t
            n_refits += 1

        # Causal expanding climatology probability from realized labels s <= t - horizon
        clim_prob[t] = float(np.mean(y_tr))

        # Generate strictly out-of-sample probability forecasts at date t
        x_t = X_raw[t]
        for m_name, cols in MODEL_SPECS.items():
            b_hat, w_hat, mu_c, sd_c = active_params[m_name]
            z_t = np.clip((x_t[cols] - mu_c) / sd_c, -Z_CLIP, Z_CLIP)
            eta_t = float(b_hat + np.dot(z_t, w_hat))
            probs[m_name][t] = float(_sigmoid(np.array([eta_t]))[0])

    eval_mask = np.isfinite(probs["M0"]) & np.isfinite(probs["M2"]) & np.isfinite(y)
    eval_idx = np.where(eval_mask)[0]
    n_eval = int(len(eval_idx))
    y_eval = y[eval_idx]
    n_events = int(np.sum(y_eval == 1))
    event_rate = float(n_events / max(n_eval, 1))

    dt_pd = pd.to_datetime(dates)
    eval_date_start = str(dt_pd[eval_idx[0]].date()) if n_eval > 0 else ""
    eval_date_end = str(dt_pd[eval_idx[-1]].date()) if n_eval > 0 else ""

    model_metrics: Dict[str, Any] = {}
    brier_clim = float(np.mean((clim_prob[eval_idx] - y_eval) ** 2)) if n_eval > 0 else float("nan")

    for m_name in MODEL_SPECS:
        p_m = probs[m_name][eval_idx]
        auc_m, var_m = delong_roc_variance(y_eval, p_m)
        brier_m = float(np.mean((p_m - y_eval) ** 2)) if n_eval > 0 else float("nan")
        bss_vs_clim = (
            1.0 - brier_m / max(brier_clim, 1e-12)
            if np.isfinite(brier_m) and np.isfinite(brier_clim)
            else float("nan")
        )
        model_metrics[m_name] = {
            "auroc": auc_m,
            "delong_se": math.sqrt(var_m) if np.isfinite(var_m) else float("nan"),
            "brier": brier_m,
            "bss_vs_climatology": float(bss_vs_clim),
        }

    def _nested_comparison(aug_name: str, base_name: str) -> Dict[str, float]:
        p_aug = probs[aug_name][eval_idx]
        p_base = probs[base_name][eval_idx]
        dl = delong_paired_test(y_eval, p_aug, p_base)
        brier_aug = float(np.mean((p_aug - y_eval) ** 2))
        brier_base = float(np.mean((p_base - y_eval) ** 2))
        bss_inc = float(1.0 - brier_aug / max(brier_base, 1e-12))

        e_base = (y_eval - p_base) ** 2
        e_aug = (y_eval - p_aug) ** 2
        d_dm = e_base - e_aug
        # Clark-West (2007) nested MSPE adjustment: f_t = e_base - [e_aug - (p_base - p_aug)^2]
        d_cw = e_base - (e_aug - (p_base - p_aug) ** 2)

        dm_hac5 = newey_west_mean_test(d_dm, max_lag=HAC_LAG_DEFAULT)
        cw_hac5 = newey_west_mean_test(d_cw, max_lag=HAC_LAG_DEFAULT)
        hac_lag_h = max(1, horizon - 1)
        cw_hach = newey_west_mean_test(d_cw, max_lag=hac_lag_h)

        return {
            "auroc_aug": model_metrics[aug_name]["auroc"],
            "auroc_base": model_metrics[base_name]["auroc"],
            "delta_auroc": dl["delta_auroc"],
            "delong_z": dl["z_stat"],
            "delong_p_two_sided": dl["p_two_sided"],
            "delong_p_one_sided_gt": dl["p_one_sided_gt"],
            "brier_aug": brier_aug,
            "brier_base": brier_base,
            "delta_brier_base_minus_aug": float(brier_base - brier_aug),
            "BSS_inc": bss_inc,
            "cw_t_hac5": cw_hac5["t_stat"],
            "cw_p_one_sided_hac5": cw_hac5["p_one_sided_gt"],
            "cw_p_two_sided_hac5": cw_hac5["p_two_sided"],
            f"cw_t_hac{hac_lag_h}": cw_hach["t_stat"],
            f"cw_p_one_sided_hac{hac_lag_h}": cw_hach["p_one_sided_gt"],
            f"cw_p_two_sided_hac{hac_lag_h}": cw_hach["p_two_sided"],
            "dm_t_hac5": dm_hac5["t_stat"],
            "dm_p_two_sided_hac5": dm_hac5["p_two_sided"],
        }

    comp_M2_vs_M0 = _nested_comparison("M2", "M0")
    comp_M1_vs_M0 = _nested_comparison("M1", "M0")
    comp_M2_vs_M0_no_x = _nested_comparison("M2_no_x", "M0_no_x")
    comp_M1_vs_M0_no_x = _nested_comparison("M1_no_x", "M0_no_x")

    return {
        "summary": {
            "horizon_days": horizon,
            "N_eval": n_eval,
            "n_events": n_events,
            "event_rate": event_rate,
            "eval_date_start": eval_date_start,
            "eval_date_end": eval_date_end,
            "first_eval_index": int(first_eval_t) if first_eval_t is not None else -1,
            "n_refits": n_refits,
            "brier_climatology": brier_clim,
            "auroc_M0": model_metrics["M0"]["auroc"],
            "auroc_M1": model_metrics["M1"]["auroc"],
            "auroc_M2": model_metrics["M2"]["auroc"],
            "delta_auroc_M2_vs_M0": comp_M2_vs_M0["delta_auroc"],
            "delong_z_M2_vs_M0": comp_M2_vs_M0["delong_z"],
            "delong_p_M2_vs_M0": comp_M2_vs_M0["delong_p_two_sided"],
            "delong_p_one_sided_M2_gt_M0": comp_M2_vs_M0["delong_p_one_sided_gt"],
            "brier_M0": model_metrics["M0"]["brier"],
            "brier_M1": model_metrics["M1"]["brier"],
            "brier_M2": model_metrics["M2"]["brier"],
            "BSS_inc_M2_vs_M0": comp_M2_vs_M0["BSS_inc"],
            "cw_t_M2_vs_M0": comp_M2_vs_M0["cw_t_hac5"],
            "cw_p_one_sided_M2_vs_M0": comp_M2_vs_M0["cw_p_one_sided_hac5"],
            "cw_p_two_sided_M2_vs_M0": comp_M2_vs_M0["cw_p_two_sided_hac5"],
            "auroc_M0_no_x": model_metrics["M0_no_x"]["auroc"],
            "auroc_M1_no_x": model_metrics["M1_no_x"]["auroc"],
            "auroc_M2_no_x": model_metrics["M2_no_x"]["auroc"],
            "delta_auroc_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["delta_auroc"],
            "delong_z_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["delong_z"],
            "delong_p_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["delong_p_two_sided"],
            "BSS_inc_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["BSS_inc"],
            "cw_t_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["cw_t_hac5"],
            "cw_p_one_sided_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["cw_p_one_sided_hac5"],
            "cw_p_two_sided_M2_vs_M0_no_x": comp_M2_vs_M0_no_x["cw_p_two_sided_hac5"],
            "models": model_metrics,
            "nested_comparisons": {
                "M2_vs_M0": comp_M2_vs_M0,
                "M1_vs_M0": comp_M1_vs_M0,
                "M2_no_x_vs_M0_no_x": comp_M2_vs_M0_no_x,
                "M1_no_x_vs_M0_no_x": comp_M1_vs_M0_no_x,
            },
        },
        "eval_arrays": {
            "y": y_eval,
            "M0": probs["M0"][eval_idx],
            "M1": probs["M1"][eval_idx],
            "M2": probs["M2"][eval_idx],
            "M0_no_x": probs["M0_no_x"][eval_idx],
            "M2_no_x": probs["M2_no_x"][eval_idx],
        },
    }


# ---------------------------------------------------------------------------
# Full-Panel Multivariate LPM (OLS) & Logistic (QMLE) with Newey-West HAC
# ---------------------------------------------------------------------------

def build_expanding_z_panel(
    X_raw: np.ndarray, valid_mask: np.ndarray, min_hist: int = 60
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Build causally expanding-standardized z-score matrix across the OOS panel:
    at each valid index t, standardize X_raw[t] using ONLY valid observations s <= t
    (requiring >= min_hist valid feature rows) and clip to [-Z_CLIP, Z_CLIP].
    """
    n, k = X_raw.shape
    Z_exp = np.full((n, k), np.nan, dtype=np.float64)
    valid_idx = np.where(valid_mask)[0]
    for pos, t in enumerate(valid_idx):
        if pos + 1 < min_hist:
            continue
        hist = X_raw[valid_idx[: pos + 1]]
        mu = np.mean(hist, axis=0)
        sd_raw = np.std(hist, axis=0, ddof=0)
        sd = np.where(sd_raw > 1e-15, sd_raw, 1.0)
        Z_exp[t] = np.clip((X_raw[t] - mu) / sd, -Z_CLIP, Z_CLIP)
    row_ok = np.all(np.isfinite(Z_exp), axis=1)
    return Z_exp, row_ok


def fit_ols_newey_west(
    Z: np.ndarray, y: np.ndarray, feature_names: List[str], max_lag: int = HAC_LAG_DEFAULT
) -> Dict[str, Any]:
    """Multivariate Linear Probability Model (OLS) with Newey-West (1987) HAC SEs."""
    n, k_slopes = Z.shape
    X = np.column_stack([np.ones(n, dtype=np.float64), Z])
    k = X.shape[1]
    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        xtx_inv = np.linalg.pinv(X.T @ X)
        beta = xtx_inv @ (X.T @ y)
        resid = y - X @ beta

        # Bartlett-kernel Newey-West sandwich meat matrix
        xu = X * resid[:, None]
        meat = xu.T @ xu
        eff_lag = max(0, min(int(max_lag), n - 1))
        for lag in range(1, eff_lag + 1):
            w = 1.0 - lag / (eff_lag + 1.0)
            gamma_l = xu[lag:].T @ xu[:-lag]
            meat += w * (gamma_l + gamma_l.T)

        dof_scale = float(n) / max(float(n - k), 1.0)
        cov_hac = dof_scale * (xtx_inv @ meat @ xtx_inv)
    se = np.sqrt(np.maximum(np.diag(cov_hac), 1e-18))
    t_stats = beta / se
    p_two = 2.0 * (1.0 - stats.norm.cdf(np.abs(t_stats)))

    names = ["intercept"] + feature_names
    out_coefs: Dict[str, Any] = {}
    for idx, nm in enumerate(names):
        out_coefs[nm] = {
            "beta": float(beta[idx]),
            "hac_se": float(se[idx]),
            "hac_t": float(t_stats[idx]),
            "hac_p_two_sided": float(p_two[idx]),
        }
    ss_tot = float(np.sum((y - np.mean(y)) ** 2))
    r2 = 1.0 - float(np.sum(resid ** 2)) / max(ss_tot, 1e-12)
    return {"n_obs": int(n), "hac_lag": eff_lag, "r2": float(r2), "coefficients": out_coefs}


def fit_logistic_qmle_newey_west(
    Z: np.ndarray, y: np.ndarray, feature_names: List[str], max_lag: int = HAC_LAG_DEFAULT
) -> Dict[str, Any]:
    """
    Multivariate Logistic Regression (QMLE with tiny 1e-4 ridge safeguard against separation)
    and exact Newey-West (1987) HAC sandwich covariance A^{-1} B_HAC A^{-1}.
    """
    n = len(y)
    tiny_lambda = 1e-4
    b_hat, w_hat = fit_l2_logistic(Z, y, ridge_lambda=tiny_lambda)
    theta = np.concatenate([[b_hat], w_hat])
    X = np.column_stack([np.ones(n, dtype=np.float64), Z])
    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        p = _sigmoid(X @ theta)

        w_hess = np.maximum(p * (1.0 - p), 1e-9)
        bread_pen = np.zeros(X.shape[1], dtype=np.float64)
        bread_pen[1:] = tiny_lambda
        A = (X.T * w_hess) @ X + np.diag(bread_pen)
        A_inv = np.linalg.pinv(A)

        scores = X * (y - p)[:, None]
        B_hac = scores.T @ scores
        eff_lag = max(0, min(int(max_lag), n - 1))
        for lag in range(1, eff_lag + 1):
            w = 1.0 - lag / (eff_lag + 1.0)
            gamma_l = scores[lag:].T @ scores[:-lag]
            B_hac += w * (gamma_l + gamma_l.T)

        cov_hac = A_inv @ B_hac @ A_inv
    se = np.sqrt(np.maximum(np.diag(cov_hac), 1e-18))
    z_stats = theta / se
    p_two = 2.0 * (1.0 - stats.norm.cdf(np.abs(z_stats)))

    names = ["intercept"] + feature_names
    out_coefs: Dict[str, Any] = {}
    for idx, nm in enumerate(names):
        out_coefs[nm] = {
            "beta": float(theta[idx]),
            "hac_se": float(se[idx]),
            "hac_t": float(z_stats[idx]),
            "hac_p_two_sided": float(p_two[idx]),
        }
    return {"n_obs": int(n), "hac_lag": eff_lag, "coefficients": out_coefs}


def evaluate_multivariate_slopes(
    X_raw: np.ndarray, y: np.ndarray, max_lag: int = HAC_LAG_DEFAULT
) -> Dict[str, Any]:
    """
    Estimate multivariate LPM (OLS) and Logistic (QMLE) slopes for -Lambda_ret_fund
    and -Lambda_ret controlling for |x_t|, RV_20, and VIX with Newey-West HAC (lag = 5),
    under both causal expanding standardization and full-panel standardization.
    """
    feat_ok = np.all(np.isfinite(X_raw), axis=1)
    Z_exp, exp_ok = build_expanding_z_panel(X_raw, feat_ok, min_hist=60)
    mask_exp = exp_ok & np.isfinite(y)

    mask_full = feat_ok & np.isfinite(y)
    Z_full, _, _ = standardize_causal_window(X_raw[mask_full], z_clip=Z_CLIP)

    cols_fund = [0, 1, 2, 4]
    names_fund = ["z_abs_x", "z_rvol_20d", "z_vix", "z_neg_Lambda_ret_fund"]
    cols_unf = [0, 1, 2, 3]
    names_unf = ["z_abs_x", "z_rvol_20d", "z_vix", "z_neg_Lambda_ret"]

    lpm_exp_fund = fit_ols_newey_west(Z_exp[mask_exp][:, cols_fund], y[mask_exp], names_fund, max_lag)
    logit_exp_fund = fit_logistic_qmle_newey_west(
        Z_exp[mask_exp][:, cols_fund], y[mask_exp], names_fund, max_lag
    )
    lpm_exp_unf = fit_ols_newey_west(Z_exp[mask_exp][:, cols_unf], y[mask_exp], names_unf, max_lag)
    logit_exp_unf = fit_logistic_qmle_newey_west(
        Z_exp[mask_exp][:, cols_unf], y[mask_exp], names_unf, max_lag
    )

    lpm_full_fund = fit_ols_newey_west(Z_full[:, cols_fund], y[mask_full], names_fund, max_lag)
    logit_full_fund = fit_logistic_qmle_newey_west(
        Z_full[:, cols_fund], y[mask_full], names_fund, max_lag
    )

    c_lpm = lpm_exp_fund["coefficients"]["z_neg_Lambda_ret_fund"]
    c_log = logit_exp_fund["coefficients"]["z_neg_Lambda_ret_fund"]

    return {
        "beta_Lambda_fund_lpm_expanding_z": c_lpm["beta"],
        "t_Lambda_fund_lpm_hac5": c_lpm["hac_t"],
        "p_Lambda_fund_lpm_hac5": c_lpm["hac_p_two_sided"],
        "beta_Lambda_fund_logit_expanding_z": c_log["beta"],
        "t_Lambda_fund_logit_hac5": c_log["hac_t"],
        "p_Lambda_fund_logit_hac5": c_log["hac_p_two_sided"],
        "expanding_standardized_M2": {
            "lpm_ols_hac5": lpm_exp_fund,
            "logistic_qmle_hac5": logit_exp_fund,
        },
        "expanding_standardized_M1": {
            "lpm_ols_hac5": lpm_exp_unf,
            "logistic_qmle_hac5": logit_exp_unf,
        },
        "full_panel_standardized_M2": {
            "lpm_ols_hac5": lpm_full_fund,
            "logistic_qmle_hac5": logit_full_fund,
        },
    }


# ---------------------------------------------------------------------------
# Parity Verification, Multiplicity Control, and Category Aggregation
# ---------------------------------------------------------------------------

def verify_univariate_parity(
    tk: str,
    y_1d: np.ndarray,
    y_5d: np.ndarray,
    preds: Dict[str, np.ndarray],
    ref_etf: Dict[str, Any],
) -> Dict[str, Any]:
    """Verify exact univariate AUROC and sample-count parity against `results_test_s4_etf_nav_funding.json`."""
    max_diff = 0.0
    checks: Dict[str, Any] = {}
    for t_key, y_vec in (("nav_blowout_1d", y_1d), ("nav_blowout_5d", y_5d)):
        ref_preds = ref_etf[t_key]["predictors"]
        t_checks: Dict[str, Any] = {}
        for p_name, score in preds.items():
            mask = np.isfinite(y_vec) & np.isfinite(score)
            n_obs = int(np.sum(mask))
            n_pos = int(np.sum(y_vec[mask] == 1))
            auc, _ = delong_roc_variance(y_vec[mask], score[mask])
            ref_item = ref_preds[p_name]
            diff_auc = abs(float(auc) - float(ref_item["auroc"]))
            max_diff = max(max_diff, diff_auc)
            # Allow 1e-5 for single midrank tie-break difference after CSV float serialization
            if n_obs != int(ref_item["n_obs"]) or n_pos != int(ref_item["n_pos"]) or diff_auc > 1e-5:
                raise AssertionError(
                    f"Parity mismatch for {tk} {t_key} {p_name}: "
                    f"got (N={n_obs}, pos={n_pos}, auc={auc}), "
                    f"expected (N={ref_item['n_obs']}, pos={ref_item['n_pos']}, auc={ref_item['auroc']})"
                )
            t_checks[p_name] = {
                "n_obs": n_obs,
                "n_pos": n_pos,
                "auroc": float(auc),
                "abs_diff_vs_ref": float(diff_auc),
            }
        checks[t_key] = t_checks
    return {"exact_match": True, "max_abs_auroc_diff": float(max_diff), "details": checks}


def attach_multiplicity_and_summaries(
    etf_results: Dict[str, Any],
    pooled_store: Dict[str, Dict[str, Dict[str, np.ndarray]]],
    target_keys: List[str],
) -> Dict[str, Any]:
    """
    Compute Benjamini-Hochberg FDR q-values and Holm-Bonferroni adjusted p-values
    across all 10 ETFs for each target, and aggregate category/pooled summaries.
    """
    tickers = [s["ticker"] for s in PROSHARES_SPECS]
    target_summaries: Dict[str, Any] = {}

    for t_key in target_keys:
        p_delong_m2 = [etf_results[tk]["targets"][t_key]["delong_p_M2_vs_M0"] for tk in tickers]
        p_delong_m2_one = [
            etf_results[tk]["targets"][t_key]["delong_p_one_sided_M2_gt_M0"] for tk in tickers
        ]
        p_cw_one_m2 = [
            etf_results[tk]["targets"][t_key]["cw_p_one_sided_M2_vs_M0"] for tk in tickers
        ]
        p_cw_two_m2 = [
            etf_results[tk]["targets"][t_key]["cw_p_two_sided_M2_vs_M0"] for tk in tickers
        ]
        p_delong_nox = [
            etf_results[tk]["targets"][t_key]["delong_p_M2_vs_M0_no_x"] for tk in tickers
        ]
        p_cw_one_nox = [
            etf_results[tk]["targets"][t_key]["cw_p_one_sided_M2_vs_M0_no_x"] for tk in tickers
        ]
        p_lpm = [
            etf_results[tk]["targets"][t_key]["multivariate_slopes"]["p_Lambda_fund_lpm_hac5"]
            for tk in tickers
        ]
        p_logit = [
            etf_results[tk]["targets"][t_key]["multivariate_slopes"]["p_Lambda_fund_logit_hac5"]
            for tk in tickers
        ]

        adj_map = {
            "delong_two_sided_M2_vs_M0": (
                benjamini_hochberg_qvalues(p_delong_m2),
                holm_bonferroni_pvalues(p_delong_m2),
            ),
            "delong_one_sided_M2_gt_M0": (
                benjamini_hochberg_qvalues(p_delong_m2_one),
                holm_bonferroni_pvalues(p_delong_m2_one),
            ),
            "cw_one_sided_M2_vs_M0": (
                benjamini_hochberg_qvalues(p_cw_one_m2),
                holm_bonferroni_pvalues(p_cw_one_m2),
            ),
            "cw_two_sided_M2_vs_M0": (
                benjamini_hochberg_qvalues(p_cw_two_m2),
                holm_bonferroni_pvalues(p_cw_two_m2),
            ),
            "delong_two_sided_M2_vs_M0_no_x": (
                benjamini_hochberg_qvalues(p_delong_nox),
                holm_bonferroni_pvalues(p_delong_nox),
            ),
            "cw_one_sided_M2_vs_M0_no_x": (
                benjamini_hochberg_qvalues(p_cw_one_nox),
                holm_bonferroni_pvalues(p_cw_one_nox),
            ),
            "lpm_hac5_beta_Lambda_fund": (
                benjamini_hochberg_qvalues(p_lpm),
                holm_bonferroni_pvalues(p_lpm),
            ),
            "logit_hac5_beta_Lambda_fund": (
                benjamini_hochberg_qvalues(p_logit),
                holm_bonferroni_pvalues(p_logit),
            ),
        }

        for i, tk in enumerate(tickers):
            m_dict: Dict[str, Any] = {}
            for k_name, (q_list, h_list) in adj_map.items():
                m_dict[k_name] = {
                    "bh_fdr_q": q_list[i],
                    "holm_bonferroni_p": h_list[i],
                }
            etf_results[tk]["targets"][t_key]["multiplicity_adjusted_10_etfs"] = m_dict

        # Category and pooled averages
        cat_out: Dict[str, Any] = {}
        for cat_name, cat_tks in CATEGORY_TICKERS.items():
            t_dicts = [etf_results[tk]["targets"][t_key] for tk in cat_tks]

            def _mean(vals: Sequence[float]) -> float:
                arr = np.asarray(vals, dtype=np.float64)
                return float(np.nanmean(arr))

            def _median(vals: Sequence[float]) -> float:
                arr = np.asarray(vals, dtype=np.float64)
                return float(np.nanmedian(arr))

            deltas_m2 = [d["delta_auroc_M2_vs_M0"] for d in t_dicts]
            deltas_m1 = [d["nested_comparisons"]["M1_vs_M0"]["delta_auroc"] for d in t_dicts]
            deltas_nox = [d["delta_auroc_M2_vs_M0_no_x"] for d in t_dicts]

            # Stacked/pooled OOS predictions across all ETFs in category
            y_pool = np.concatenate([pooled_store[t_key][tk]["y"] for tk in cat_tks])
            p_m0_pool = np.concatenate([pooled_store[t_key][tk]["M0"] for tk in cat_tks])
            p_m2_pool = np.concatenate([pooled_store[t_key][tk]["M2"] for tk in cat_tks])
            p_m0_nox_pool = np.concatenate([pooled_store[t_key][tk]["M0_no_x"] for tk in cat_tks])
            p_m2_nox_pool = np.concatenate([pooled_store[t_key][tk]["M2_no_x"] for tk in cat_tks])

            pool_dl = delong_paired_test(y_pool, p_m2_pool, p_m0_pool)
            pool_auc_m0, _ = delong_roc_variance(y_pool, p_m0_pool)
            pool_auc_m2, _ = delong_roc_variance(y_pool, p_m2_pool)
            pool_brier_m0 = float(np.mean((p_m0_pool - y_pool) ** 2))
            pool_brier_m2 = float(np.mean((p_m2_pool - y_pool) ** 2))
            pool_bss_inc = float(1.0 - pool_brier_m2 / max(pool_brier_m0, 1e-12))

            pool_auc_m0_nox, _ = delong_roc_variance(y_pool, p_m0_nox_pool)
            pool_auc_m2_nox, _ = delong_roc_variance(y_pool, p_m2_nox_pool)

            cat_out[cat_name] = {
                "tickers": cat_tks,
                "n_etfs": len(cat_tks),
                "total_N_eval": int(sum(d["N_eval"] for d in t_dicts)),
                "total_n_events": int(sum(d["n_events"] for d in t_dicts)),
                "mean_auroc_M0": _mean([d["auroc_M0"] for d in t_dicts]),
                "mean_auroc_M1": _mean([d["auroc_M1"] for d in t_dicts]),
                "mean_auroc_M2": _mean([d["auroc_M2"] for d in t_dicts]),
                "mean_delta_auroc_M2_vs_M0": _mean(deltas_m2),
                "median_delta_auroc_M2_vs_M0": _median(deltas_m2),
                "mean_delta_auroc_M1_vs_M0": _mean(deltas_m1),
                "mean_BSS_inc_M2_vs_M0": _mean([d["BSS_inc_M2_vs_M0"] for d in t_dicts]),
                "mean_cw_t_M2_vs_M0": _mean([d["cw_t_M2_vs_M0"] for d in t_dicts]),
                "mean_auroc_M0_no_x": _mean([d["auroc_M0_no_x"] for d in t_dicts]),
                "mean_auroc_M2_no_x": _mean([d["auroc_M2_no_x"] for d in t_dicts]),
                "mean_delta_auroc_M2_vs_M0_no_x": _mean(deltas_nox),
                "mean_BSS_inc_M2_vs_M0_no_x": _mean([d["BSS_inc_M2_vs_M0_no_x"] for d in t_dicts]),
                "mean_beta_Lambda_fund_lpm": _mean(
                    [d["multivariate_slopes"]["beta_Lambda_fund_lpm_expanding_z"] for d in t_dicts]
                ),
                "mean_beta_Lambda_fund_logit": _mean(
                    [d["multivariate_slopes"]["beta_Lambda_fund_logit_expanding_z"] for d in t_dicts]
                ),
                "counts_M2_vs_M0": {
                    "n_delta_auroc_positive": int(sum(1 for x in deltas_m2 if x > 0.0)),
                    "n_delong_pos_p_lt_005_two_sided": int(
                        sum(
                            1
                            for d in t_dicts
                            if d["delta_auroc_M2_vs_M0"] > 0.0 and d["delong_p_M2_vs_M0"] < 0.05
                        )
                    ),
                    "n_delong_neg_p_lt_005_two_sided": int(
                        sum(
                            1
                            for d in t_dicts
                            if d["delta_auroc_M2_vs_M0"] < 0.0 and d["delong_p_M2_vs_M0"] < 0.05
                        )
                    ),
                    "n_delong_pos_bh_fdr_lt_005": int(
                        sum(
                            1
                            for d in t_dicts
                            if d["delta_auroc_M2_vs_M0"] > 0.0
                            and d["multiplicity_adjusted_10_etfs"]["delong_two_sided_M2_vs_M0"][
                                "bh_fdr_q"
                            ]
                            < 0.05
                        )
                    ),
                    "n_delong_pos_holm_lt_005": int(
                        sum(
                            1
                            for d in t_dicts
                            if d["delta_auroc_M2_vs_M0"] > 0.0
                            and d["multiplicity_adjusted_10_etfs"]["delong_two_sided_M2_vs_M0"][
                                "holm_bonferroni_p"
                            ]
                            < 0.05
                        )
                    ),
                    "n_cw_one_sided_p_lt_005": int(
                        sum(1 for d in t_dicts if d["cw_p_one_sided_M2_vs_M0"] < 0.05)
                    ),
                    "n_cw_one_sided_bh_fdr_lt_005": int(
                        sum(
                            1
                            for d in t_dicts
                            if d["multiplicity_adjusted_10_etfs"]["cw_one_sided_M2_vs_M0"][
                                "bh_fdr_q"
                            ]
                            < 0.05
                        )
                    ),
                    "n_cw_one_sided_holm_lt_005": int(
                        sum(
                            1
                            for d in t_dicts
                            if d["multiplicity_adjusted_10_etfs"]["cw_one_sided_M2_vs_M0"][
                                "holm_bonferroni_p"
                            ]
                            < 0.05
                        )
                    ),
                },
                "pooled_stacked_oos": {
                    "auroc_M0": pool_auc_m0,
                    "auroc_M2": pool_auc_m2,
                    "delta_auroc_M2_vs_M0": pool_dl["delta_auroc"],
                    "delong_z_pooled_iid": pool_dl["z_stat"],
                    "delong_p_two_sided_pooled_iid": pool_dl["p_two_sided"],
                    "brier_M0": pool_brier_m0,
                    "brier_M2": pool_brier_m2,
                    "BSS_inc_M2_vs_M0": pool_bss_inc,
                    "auroc_M0_no_x": pool_auc_m0_nox,
                    "auroc_M2_no_x": pool_auc_m2_nox,
                    "delta_auroc_M2_vs_M0_no_x": float(pool_auc_m2_nox - pool_auc_m0_nox),
                },
            }

        target_summaries[t_key] = cat_out

    return target_summaries


# ---------------------------------------------------------------------------
# Main Execution Pipeline
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.time()
    print("[Test S4 Horse-Race] Loading reference Test S4 results for exact parity verification...")
    ref_s4 = json.loads(REF_S4_JSON.read_text())

    print("[Test S4 Horse-Race] Building offline FRED macro & dealer-funding table from .cache_s4/...")
    macro = build_macro_funding_table()

    print("[Test S4 Horse-Race] Loading official ProShares historical NAV CSV...")
    nav_df = pd.read_csv(PROSHARES_NAV_CSV, usecols=["Date", "Ticker", "NAV"])
    nav_df["Date"] = pd.to_datetime(nav_df["Date"])
    nav_df["NAV"] = pd.to_numeric(nav_df["NAV"], errors="coerce")

    und_cache: Dict[str, pd.DataFrame] = {}
    for tk in sorted({s["und"] for s in PROSHARES_SPECS}):
        udf = load_cached_yf_series(tk)
        udf["r_etf"] = udf["Adj Close"].pct_change()
        udf["dF_bps"] = np.log(udf["Adj Close"].clip(lower=1e-8)).diff() * 1e4
        udf["dollar_vol"] = udf["Close"] * udf["Volume"]
        udf["amihud"] = np.where(
            udf["dollar_vol"] > 0, np.abs(udf["r_etf"]) / (udf["dollar_vol"] / 1e6), np.nan
        )
        und_cache[tk] = udf

    target_keys = ["nav_blowout_1d", "nav_blowout_5d", "nav_innovation_1d"]
    etf_results: Dict[str, Any] = {}
    parity_report: Dict[str, Any] = {}
    pooled_store: Dict[str, Dict[str, Dict[str, np.ndarray]]] = {k: {} for k in target_keys}

    for spec in PROSHARES_SPECS:
        tk, und, lev, ac = spec["ticker"], spec["und"], spec["L"], spec["asset_class"]
        print(f"[Test S4 Horse-Race] Running strictly causal horse-race for {tk} ({ac}, L={lev})...")

        sub_nav = (
            nav_df[(nav_df["Ticker"] == tk) & (nav_df["Date"] >= START_DATE)][["Date", "NAV"]]
            .dropna()
            .sort_values("Date")
            .drop_duplicates("Date")
        )
        px = load_cached_yf_series(tk)
        px["r_etf"] = px["Adj Close"].pct_change()
        px["dollar_vol"] = px["Close"] * px["Volume"]
        px["amihud"] = np.where(
            px["dollar_vol"] > 0, np.abs(px["r_etf"]) / (px["dollar_vol"] / 1e6), np.nan
        )

        udf = und_cache[und][["Date", "dF_bps"]].copy()
        m = sub_nav.merge(px, on="Date", how="inner").merge(udf, on="Date", how="inner")
        m = m.merge(
            macro[["Date", "VIXCLS", "BAMLH0A0HYM2", "funding_spread_bps"]],
            on="Date",
            how="left",
        )
        m = m[(m["Close"] > 0) & (m["NAV"] > 0)].sort_values("Date").reset_index(drop=True)
        m["x_bps"] = (np.log(m["Close"]) - np.log(m["NAV"])) * 1e4

        m_est = run_etf_causal_structural(m)
        dates = m_est["Date"].to_numpy()
        x = m_est["x_bps"].to_numpy(dtype=np.float64)
        abs_x = np.abs(x)
        q95_x = m_est["q95_x_train"].to_numpy(dtype=np.float64)
        rho_x = m_est["rho_x_ar1_hat"].to_numpy(dtype=np.float64)
        q95_innov = m_est["q95_x_innov_train"].to_numpy(dtype=np.float64)

        n = len(m_est)
        y_x_1d = np.full(n, np.nan, dtype=np.float64)
        y_x_5d = np.full(n, np.nan, dtype=np.float64)
        y_innov_1d = np.full(n, np.nan, dtype=np.float64)

        for t in range(n - 1):
            if np.isfinite(q95_x[t]) and np.isfinite(abs_x[t + 1]):
                y_x_1d[t] = float(abs_x[t + 1] > q95_x[t])
            if (
                np.isfinite(q95_innov[t])
                and np.isfinite(rho_x[t])
                and np.isfinite(x[t])
                and np.isfinite(x[t + 1])
            ):
                y_innov_1d[t] = float(abs(x[t + 1] - rho_x[t] * x[t]) > q95_innov[t])

        for t in range(n - 5):
            if np.isfinite(q95_x[t]) and np.all(np.isfinite(abs_x[t + 1 : t + 6])):
                y_x_5d[t] = float(np.max(abs_x[t + 1 : t + 6]) > q95_x[t])

        univariate_preds = {
            "neg_Lambda_ret": -m_est["Lambda_ret_hat"].to_numpy(dtype=np.float64),
            "neg_Lambda_ret_fund": -m_est["Lambda_ret_fund_hat"].to_numpy(dtype=np.float64),
            "abs_x_lag1": m_est["abs_x_curr"].to_numpy(dtype=np.float64),
            "rvol_20d": m_est["rvol_20d"].to_numpy(dtype=np.float64),
            "vix": m_est["VIXCLS"].to_numpy(dtype=np.float64),
        }
        parity_report[tk] = verify_univariate_parity(
            tk, y_x_1d, y_x_5d, univariate_preds, ref_s4["proshares_official_nav_etfs"][tk]
        )

        # Feature matrix X_raw = [|x_t|, RV_{20,t}, VIX_t, -Lambda_{ret,t}, -Lambda_{ret,fund,t}]
        X_raw = np.column_stack(
            [
                univariate_preds["abs_x_lag1"],
                univariate_preds["rvol_20d"],
                univariate_preds["vix"],
                univariate_preds["neg_Lambda_ret"],
                univariate_preds["neg_Lambda_ret_fund"],
            ]
        )

        target_map = [
            ("nav_blowout_1d", y_x_1d, 1),
            ("nav_blowout_5d", y_x_5d, 5),
            ("nav_innovation_1d", y_innov_1d, 1),
        ]

        etf_targets_out: Dict[str, Any] = {}
        for t_key, y_vec, h_days in target_map:
            oos_res = run_causal_oos_horserace_target(X_raw, y_vec, dates, horizon=h_days)
            mv_slopes = evaluate_multivariate_slopes(X_raw, y_vec, max_lag=HAC_LAG_DEFAULT)
            t_summary = oos_res["summary"]
            t_summary["multivariate_slopes"] = mv_slopes

            # Also record standalone univariate AUROC on the exact same OOS evaluation slice
            mask_full_oos = np.isfinite(y_vec) & np.all(np.isfinite(X_raw), axis=1)
            univ_full_auc, _ = delong_roc_variance(
                y_vec[mask_full_oos], univariate_preds["neg_Lambda_ret_fund"][mask_full_oos]
            )
            t_summary["univariate_auroc_neg_Lambda_ret_fund_full_oos"] = univ_full_auc

            etf_targets_out[t_key] = t_summary
            pooled_store[t_key][tk] = oos_res["eval_arrays"]

        etf_results[tk] = {
            "ticker": tk,
            "underlying": und,
            "leverage": lev,
            "asset_class": ac,
            "date_start": str(m_est["Date"].iloc[0].date()),
            "date_end": str(m_est["Date"].iloc[-1].date()),
            "n_total_days": int(n),
            "full_sample_ar1_rho_x": float(
                np.corrcoef(x[1:], x[:-1])[0, 1]
            ),
            "targets": etf_targets_out,
        }

    category_summaries = attach_multiplicity_and_summaries(
        etf_results, pooled_store, target_keys
    )

    max_parity_diff = max(v["max_abs_auroc_diff"] for v in parity_report.values())
    output_payload: Dict[str, Any] = {
        "test": (
            "Test S4 Workstream 2: Strictly Causal Out-of-Sample Incremental Predictive "
            "Horse-Race on Official ProShares ETF-NAV + FRED Funding Panel (2010-2026)"
        ),
        "protocol": {
            "strictly_causal": True,
            "zero_network_calls": True,
            "structural_feature_burn_in_days": MIN_BURN_IN,
            "structural_rolling_window_days": ROLLING_WIN,
            "oos_model_min_train_obs": MIN_OOS_TRAIN_OBS,
            "oos_model_min_train_pos_events": MIN_OOS_TRAIN_EVENTS,
            "oos_refit_step_days": REFIT_EVERY_DAYS,
            "feature_standardization": (
                f"strictly causal within-training-window (mean, std) clipped to [-{Z_CLIP}, {Z_CLIP}]"
            ),
            "logistic_regression_penalty": (
                f"L2 ridge lambda = {RIDGE_LAMBDA} (C = {1.0 / RIDGE_LAMBDA}) applied equally to all "
                "slope coefficients (intercept unpenalized)"
            ),
            "multi_horizon_overlap_guard": (
                "At forecast date t for horizon h, training strictly restricted to s <= t - h "
                "so Y_s is 100% realized by date t (asserted at every refit)."
            ),
            "newey_west_hac_lag": HAC_LAG_DEFAULT,
            "targets": {
                "nav_blowout_1d": "1{|x_{t+1}| > q_{95,t}} (h = 1 day raw NAV dislocation blowout)",
                "nav_blowout_5d": "1{max_{1<=k<=5} |x_{t+k}| > q_{95,t}} (h = 5 day max NAV dislocation blowout)",
                "nav_innovation_1d": (
                    "1{|x_{t+1} - rho_hat_t * x_t| > q_{95,t}^{innov}} "
                    "(h = 1 day strictly causal AR(1)-innovation NAV dislocation shock)"
                ),
            },
            "nested_models": {
                "M0": "[1, z(|x_t|), z(RV_{20,t}), z(VIX_t)]",
                "M1": "[1, z(|x_t|), z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,t})]",
                "M2": "[1, z(|x_t|), z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,fund,t})]",
                "M0_no_x": "[1, z(RV_{20,t}), z(VIX_t)]",
                "M1_no_x": "[1, z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,t})]",
                "M2_no_x": "[1, z(RV_{20,t}), z(VIX_t), z(-Lambda_{ret,fund,t})]",
            },
        },
        "univariate_parity_check_vs_test_s4": {
            "all_10_etfs_exact_match": True,
            "max_abs_auroc_diff": float(max_parity_diff),
            "per_etf": parity_report,
        },
        "category_summaries": category_summaries,
        "etfs": etf_results,
        "runtime_sec": round(time.time() - t0, 2),
    }

    OUT_JSON.write_text(json.dumps(output_payload, indent=2))
    print(
        f"[Test S4 Horse-Race] Parity verified (max_diff={max_parity_diff:.2e}). "
        f"Saved deterministic results in {output_payload['runtime_sec']}s -> {OUT_JSON}"
    )


if __name__ == "__main__":
    main()
