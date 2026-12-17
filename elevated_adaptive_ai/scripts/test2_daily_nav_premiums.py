#!/usr/bin/env python3
"""
Test 2: Actual Daily ETF Close-vs-NAV Level Premiums (2010-02-15 to present).

Empirical test of leveraged ETF close-vs-NAV premiums x_{i,t}:
  x_{i,t} = 10000 * (P_{i,t} - NAV_{i,t}) / NAV_{i,t}  (bps)
  z^{rebal}_{i,t} = L_i * (L_i - 1) * r^{und}_{i,t} * 100  (pct pts)

Data sources:
- ProShares official historical daily NAV & Shares Outstanding CSV:
    https://accounts.profunds.com/etfdata/historical_nav.csv (SSO, SDS, TQQQ, SQQQ)
- Direxion (SPXL):
    https://www.direxion.com/data-downloads returns HTTP 403; product page has no historical NAV CSV.
- yfinance:
    Provides split-adjusted Close (auto_adjust=False) for SSO, SDS, TQQQ, SQQQ and
    underlying Adj Close returns for SPY, QQQ. Historical NAV series (^SSO-NV, etc.)
    are not available in yfinance (only a single latest navPrice snapshot in Ticker.info).

Regressions (ETF fixed effects + Liang-Zeger date-clustered SEs, plus two-way date+ticker
clustered SEs and Newey-West HAC lag 5):
  A. Level feedback budget S_hat: x_{i,t+1} = alpha_i + S * x_{i,t} + eps
     (AR(1), AR(2), AR(5), pre-2020 vs 2020-present split, 0.5%/99.5% winsorized).
  B. Rebalancing magnitude:
     |x_{i,t+1}| = alpha_i + beta*|z^{rebal}_{i,t}| + gamma_1*|x_{i,t}|
                   + gamma_2*|r^{und}_{i,t}| + gamma_3*vol5_{i,t} + u
  C. Theorem 6.9(ii) vs Proposition 3.6(iii) signed test:
     x_{i,t+1} = alpha_i + delta*z^{rebal}_{i,t} + phi*r^{und}_{i,t} + rho*x_{i,t} + v
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pandas as pd
import requests
import statsmodels.api as sm
import yfinance as yf
from statsmodels.tsa.stattools import adfuller

REPO_ROOT = Path(__file__).resolve().parents[2]
DATA_NAV_DIR = REPO_ROOT / "data" / "nav"
PROSHARES_NAV_CSV = DATA_NAV_DIR / "proshares_historical_nav.csv"
PROSHARES_NAV_URL = "https://accounts.profunds.com/etfdata/historical_nav.csv"
DIREXION_URL = "https://www.direxion.com/data-downloads"
OUT_JSON = Path(__file__).resolve().parent / "results_test2_daily_nav.json"

START_DATE = "2010-02-15"
END_DATE = "2026-12-17"

ETF_SPECS = [
    {"ticker": "SSO", "und": "SPY", "L": 2.0, "issuer": "ProShares"},
    {"ticker": "SDS", "und": "SPY", "L": -2.0, "issuer": "ProShares"},
    {"ticker": "TQQQ", "und": "QQQ", "L": 3.0, "issuer": "ProShares"},
    {"ticker": "SQQQ", "und": "QQQ", "L": -3.0, "issuer": "ProShares"},
]


def ensure_proshares_nav_csv() -> dict:
    """Download ProShares historical_nav.csv if not already cached locally."""
    DATA_NAV_DIR.mkdir(parents=True, exist_ok=True)
    status = {"proshares_url": PROSHARES_NAV_URL, "direxion_url": DIREXION_URL}
    if PROSHARES_NAV_CSV.exists() and PROSHARES_NAV_CSV.stat().st_size > 1_000_000:
        status["proshares_download"] = "cached_local"
    else:
        headers = {"User-Agent": "Mozilla/5.0"}
        resp = requests.get(PROSHARES_NAV_URL, headers=headers, timeout=60)
        status["proshares_http_status"] = resp.status_code
        resp.raise_for_status()
        PROSHARES_NAV_CSV.write_bytes(resp.content)
        status["proshares_download"] = "downloaded"

    status["direxion_note"] = (
        "HTTP 403 on https://www.direxion.com/data-downloads; "
        "product page provides no historical NAV CSV; SPXL excluded."
    )
    status["yfinance_nav_note"] = (
        "yfinance ^SSO-NV / ^TQQQ-NV / ^SPXL-NV fail (possibly delisted / no timezone); "
        "Ticker.info['navPrice'] provides only a single latest snapshot."
    )
    return status


def download_yf_series(ticker: str) -> pd.DataFrame:
    """Download daily OHLCV from yfinance with auto_adjust=False (split-adjusted Close)."""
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
    return df[["Date", "Close", "Adj Close"]].sort_values("Date").reset_index(drop=True)


def build_panel() -> pd.DataFrame:
    """Construct the inner-joined daily panel for SSO, SDS, TQQQ, SQQQ."""
    nav_df = pd.read_csv(PROSHARES_NAV_CSV)
    nav_df["Date"] = pd.to_datetime(nav_df["Date"])
    tickers = [s["ticker"] for s in ETF_SPECS]
    nav_df = nav_df[
        nav_df["Ticker"].isin(tickers) & (nav_df["Date"] >= START_DATE)
    ].copy()

    und_cache: dict[str, pd.DataFrame] = {}
    for und in sorted({s["und"] for s in ETF_SPECS}):
        udf = download_yf_series(und)
        udf["r_und"] = udf["Adj Close"].pct_change()
        udf["vol5"] = udf["r_und"].rolling(5).std()
        und_cache[und] = udf[["Date", "r_und", "vol5"]].dropna().reset_index(drop=True)

    frames = []
    for spec in ETF_SPECS:
        tk = spec["ticker"]
        und = spec["und"]
        lev = spec["L"]

        sub_nav = (
            nav_df[nav_df["Ticker"] == tk][["Date", "NAV", "Shares Outstanding (000)"]]
            .sort_values("Date")
            .drop_duplicates("Date")
            .reset_index(drop=True)
        )
        sub_nav["so_lag1"] = sub_nav["Shares Outstanding (000)"].shift(1)
        # Avoid division by zero when early 2010 SQQQ shares outstanding rounded to 0.0
        valid_so = (sub_nav["Shares Outstanding (000)"] > 0) & (sub_nav["so_lag1"] > 0)
        sub_nav["delta_so"] = np.where(
            valid_so,
            (sub_nav["Shares Outstanding (000)"] - sub_nav["so_lag1"]) / sub_nav["so_lag1"],
            np.nan,
        )

        etf_px = download_yf_series(tk)[["Date", "Close"]].rename(columns={"Close": "P_close"})
        und_df = und_cache[und]

        m = pd.merge(sub_nav, etf_px, on="Date", how="inner")
        m = pd.merge(m, und_df, on="Date", how="inner")
        m = m.sort_values("Date").reset_index(drop=True)

        m["ticker"] = tk
        m["und"] = und
        m["L"] = lev
        m["x"] = 10000.0 * (m["P_close"] - m["NAV"]) / m["NAV"]
        m["z_rebal"] = lev * (lev - 1.0) * m["r_und"] * 100.0
        m["r_und_pct"] = m["r_und"] * 100.0
        m["vol5_pct"] = m["vol5"] * 100.0

        # Leads and lags strictly within each ETF
        m["x_next"] = m["x"].shift(-1)
        m["x_lag1"] = m["x"].shift(1)
        m["x_lag2"] = m["x"].shift(2)
        m["x_lag3"] = m["x"].shift(3)
        m["x_lag4"] = m["x"].shift(4)

        frames.append(m)

    panel = pd.concat(frames, ignore_index=True)

    # 0.5% / 99.5% winsorized x (computed across pooled x, then shifted within ETF)
    lo, hi = panel["x"].quantile([0.005, 0.995])
    panel["x_win"] = panel["x"].clip(lo, hi)
    panel = panel.sort_values(["ticker", "Date"]).reset_index(drop=True)
    panel["x_win_next"] = panel.groupby("ticker")["x_win"].shift(-1)
    panel["x_win_lag1"] = panel.groupby("ticker")["x_win"].shift(1)
    panel["x_win_lag2"] = panel.groupby("ticker")["x_win"].shift(2)
    panel["x_win_lag3"] = panel.groupby("ticker")["x_win"].shift(3)
    panel["x_win_lag4"] = panel.groupby("ticker")["x_win"].shift(4)

    return panel


def fit_fe_ols(
    df: pd.DataFrame,
    y_col: str,
    x_cols: list[str],
    compute_extra_ses: bool = False,
) -> dict:
    """
    Fit OLS with ETF fixed effects (explicit ticker dummies) and Liang-Zeger
    date-clustered SEs, plus optional two-way (date, ticker) and Newey-West HAC(5).
    """
    cols = [y_col, *x_cols, "ticker", "Date"]
    sub = df[cols].dropna().copy()
    sub = sub.sort_values(["ticker", "Date"]).reset_index(drop=True)

    dummies = pd.get_dummies(sub["ticker"], prefix="fe", drop_first=True, dtype=float)
    X = pd.concat([pd.Series(1.0, index=sub.index, name="const"), sub[x_cols], dummies], axis=1)
    y = sub[y_col].astype(float)

    base_model = sm.OLS(y, X)
    date_codes = pd.Categorical(sub["Date"]).codes
    res_date = base_model.fit(cov_type="cluster", cov_kwds={"groups": date_codes})

    out: dict = {
        "n_obs": int(res_date.nobs),
        "n_dates": int(sub["Date"].nunique()),
        "n_etfs": int(sub["ticker"].nunique()),
        "r2": float(res_date.rsquared),
        "r2_adj": float(res_date.rsquared_adj),
        "params": {c: float(res_date.params[c]) for c in x_cols},
        "se_date_cluster": {c: float(res_date.bse[c]) for c in x_cols},
        "t_date_cluster": {c: float(res_date.tvalues[c]) for c in x_cols},
        "p_date_cluster": {c: float(res_date.pvalues[c]) for c in x_cols},
    }

    if compute_extra_ses:
        ticker_codes = pd.Categorical(sub["ticker"]).codes
        res_ticker = base_model.fit(cov_type="cluster", cov_kwds={"groups": ticker_codes})
        res_hc1 = base_model.fit(cov_type="HC1")
        res_hac5 = base_model.fit(cov_type="HAC", cov_kwds={"maxlags": 5})

        cov_date = res_date.cov_params().loc[x_cols, x_cols].to_numpy()
        cov_ticker = res_ticker.cov_params().loc[x_cols, x_cols].to_numpy()
        cov_hc1 = res_hc1.cov_params().loc[x_cols, x_cols].to_numpy()
        cov_2way = cov_date + cov_ticker - cov_hc1

        # Cameron-Gelbach-Miller PSD check
        eigvals = np.linalg.eigvalsh(cov_2way)
        psd_clipped = bool(np.any(eigvals < 0))
        if psd_clipped:
            vecs = np.linalg.eigh(cov_2way)
            cov_2way = vecs.eigenvectors @ np.diag(np.maximum(vecs.eigenvalues, 0.0)) @ vecs.eigenvectors.T

        se_2way = np.sqrt(np.diag(cov_2way))
        out["se_twoway_date_ticker"] = {c: float(se_2way[i]) for i, c in enumerate(x_cols)}
        out["twoway_psd_clipped"] = psd_clipped
        out["se_hac5"] = {c: float(res_hac5.bse[c]) for c in x_cols}
        out["t_hac5"] = {c: float(res_hac5.tvalues[c]) for c in x_cols}

    # If multiple lags in AR(p), compute sum of coefficients and Wald SE
    if all(c.startswith("x") for c in x_cols) and len(x_cols) > 1:
        r_vec = np.zeros(len(X.columns))
        for c in x_cols:
            r_vec[X.columns.get_loc(c)] = 1.0
        cov_full = res_date.cov_params().to_numpy()
        s_sum = float(sum(res_date.params[c] for c in x_cols))
        s_se = float(np.sqrt(r_vec @ cov_full @ r_vec))
        out["S_hat_sum"] = s_sum
        out["S_hat_sum_se_date_cluster"] = s_se

    return out


def compute_diagnostics(panel: pd.DataFrame) -> dict:
    """Compute summary stats of x_{i,t} (bps) and per-ETF ADF unit-root tests."""
    def stats_dict(s: pd.Series) -> dict:
        return {
            "n": int(s.notna().sum()),
            "mean": float(s.mean()),
            "sd": float(s.std()),
            "p10": float(s.quantile(0.10)),
            "p50": float(s.quantile(0.50)),
            "p90": float(s.quantile(0.90)),
            "min": float(s.min()),
            "max": float(s.max()),
        }

    by_ticker = {}
    adf_results = {}
    for tk in [s["ticker"] for s in ETF_SPECS]:
        sub = panel[panel["ticker"] == tk].sort_values("Date")
        by_ticker[tk] = stats_dict(sub["x"])
        adf_stat, adf_p, used_lag, nobs, crit, _ = adfuller(sub["x"].dropna(), autolag="AIC")
        adf_results[tk] = {
            "adf_stat": float(adf_stat),
            "p_value": float(adf_p),
            "used_lag": int(used_lag),
            "nobs": int(nobs),
            "crit_1pct": float(crit["1%"]),
            "crit_5pct": float(crit["5%"]),
        }

    return {
        "pooled_x_bps": stats_dict(panel["x"]),
        "pooled_x_winsorized_bps": stats_dict(panel["x_win"]),
        "by_ticker_x_bps": by_ticker,
        "adf_unit_root": adf_results,
    }


def main() -> None:
    data_status = ensure_proshares_nav_csv()
    panel = build_panel()

    diagnostics = compute_diagnostics(panel)

    # Regression A: Level feedback budget S_hat
    reg_a_ar1 = fit_fe_ols(panel, "x_next", ["x"], compute_extra_ses=True)
    reg_a_ar2 = fit_fe_ols(panel, "x_next", ["x", "x_lag1"])
    reg_a_ar5 = fit_fe_ols(panel, "x_next", ["x", "x_lag1", "x_lag2", "x_lag3", "x_lag4"])
    reg_a_pre2020 = fit_fe_ols(panel[panel["Date"] < "2020-01-01"], "x_next", ["x"])
    reg_a_post2020 = fit_fe_ols(panel[panel["Date"] >= "2020-01-01"], "x_next", ["x"])
    reg_a_win_ar1 = fit_fe_ols(panel, "x_win_next", ["x_win"])

    # Regression B: Rebalancing magnitude
    panel["abs_x_next"] = panel["x_next"].abs()
    panel["abs_z_rebal"] = panel["z_rebal"].abs()
    panel["abs_x"] = panel["x"].abs()
    panel["abs_r_und_pct"] = panel["r_und_pct"].abs()
    panel["abs_x_win_next"] = panel["x_win_next"].abs()
    panel["abs_x_win"] = panel["x_win"].abs()
    panel["abs_delta_so"] = panel["delta_so"].abs()

    reg_b = fit_fe_ols(
        panel,
        "abs_x_next",
        ["abs_z_rebal", "abs_x", "abs_r_und_pct", "vol5_pct"],
        compute_extra_ses=True,
    )
    reg_b_win = fit_fe_ols(
        panel,
        "abs_x_win_next",
        ["abs_z_rebal", "abs_x_win", "abs_r_und_pct", "vol5_pct"],
    )
    reg_b_so = fit_fe_ols(
        panel,
        "abs_x_next",
        ["abs_z_rebal", "abs_x", "abs_r_und_pct", "vol5_pct", "abs_delta_so"],
    )

    # Regression C: Theorem 6.9(ii) vs Proposition 3.6(iii) signed test
    reg_c = fit_fe_ols(
        panel,
        "x_next",
        ["z_rebal", "r_und_pct", "x"],
        compute_extra_ses=True,
    )
    reg_c_win = fit_fe_ols(
        panel,
        "x_win_next",
        ["z_rebal", "r_und_pct", "x_win"],
    )
    reg_c_so = fit_fe_ols(
        panel,
        "x_next",
        ["z_rebal", "r_und_pct", "x", "delta_so"],
    )

    results = {
        "data_status": data_status,
        "sample_window": {
            "min_date": str(panel["Date"].min().date()),
            "max_date": str(panel["Date"].max().date()),
            "total_rows": int(len(panel)),
            "tickers": [s["ticker"] for s in ETF_SPECS],
        },
        "diagnostics": diagnostics,
        "regression_A_feedback_budget": {
            "ar1": reg_a_ar1,
            "ar2": reg_a_ar2,
            "ar5": reg_a_ar5,
            "pre_2020_ar1": reg_a_pre2020,
            "post_2020_ar1": reg_a_post2020,
            "winsorized_ar1": reg_a_win_ar1,
        },
        "regression_B_rebalancing_magnitude": {
            "baseline": reg_b,
            "winsorized": reg_b_win,
            "with_abs_delta_so": reg_b_so,
        },
        "regression_C_signed_test": {
            "baseline": reg_c,
            "winsorized": reg_c_win,
            "with_delta_so": reg_c_so,
        },
    }

    OUT_JSON.write_text(json.dumps(results, indent=2))
    print(f"Saved results to {OUT_JSON}")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
