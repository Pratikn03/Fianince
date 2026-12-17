#!/usr/bin/env python3
"""
Test 10: Dealer Liquidity-Fold vs Under-Reaction (Prop 3.6 vs Thm 6.9).

Pulls real daily VIXCLS, SOFR, and EFFR from FRED, joins with:
  1. Test 2 ProShares daily NAV premiums x_{i,t} (2010-2026; data/nav/proshares_historical_nav.csv + yfinance)
  2. GMX v2 1-minute & daily basis/depth panel (2024-05-10 to 2024-06-24; gmx_v2_1m_panel.csv.gz)

Tests Proposition 3.6 (dealer risk-bearing capacity Lambda_ret(M) -> 0 fold:
spreads/basis |x_t| widen during extreme volatility / funding-stress episodes,
and signed flow reversal strengthens rather than oscillatory Schur-boundary runaway)
vs Theorem 6.9 (under-reaction / Schur-boundary runaway).

Uses PyTorch MPS GPU for TWFE demeaning, cluster-robust SEs, and Romano-Wolf
stepdown FWER (B=1,000), with CPU float64 parity verification (< 1e-4).

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_test10_dealer_fold.json
"""
from __future__ import annotations

import io
import json
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
import requests
import yfinance as yf
from statsmodels.tsa.stattools import adfuller, kpss

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gpu_causal_engine import (
    bh_fdr_qvalues,
    fit_twfe_cluster_mps,
    get_mps_device,
    romano_wolf_cluster_bootstrap_mps,
    verify_cpu_gpu_parity,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
PROSHARES_NAV_CSV = REPO_ROOT / "data" / "nav" / "proshares_historical_nav.csv"
GMX_PANEL_CSV = Path(__file__).resolve().parent / "data" / "gmx_v2_1m_panel.csv.gz"
OUT_JSON = Path(__file__).resolve().parent / "results_test10_dealer_fold.json"

FRED_BASE = "https://fred.stlouisfed.org/graph/fredgraph.csv?id="
START_DATE = "2010-02-15"
END_DATE = "2026-12-17"
BOOT_REPS = 1000
BOOT_SEED = 20261217

ETF_SPECS = [
    {"ticker": "SSO", "und": "SPY", "L": 2.0},
    {"ticker": "SDS", "und": "SPY", "L": -2.0},
    {"ticker": "TQQQ", "und": "QQQ", "L": 3.0},
    {"ticker": "SQQQ", "und": "QQQ", "L": -3.0},
]


def fetch_fred_series(series_id: str) -> pd.DataFrame:
    """Fetch daily FRED CSV series with zero fabrication."""
    url = f"{FRED_BASE}{series_id}"
    resp = requests.get(url, timeout=30)
    resp.raise_for_status()
    df = pd.read_csv(io.StringIO(resp.text))
    date_col = df.columns[0]
    val_col = df.columns[1]
    df = df.rename(columns={date_col: "Date", val_col: series_id})
    df["Date"] = pd.to_datetime(df["Date"])
    df[series_id] = pd.to_numeric(df[series_id], errors="coerce")
    return df.dropna(subset=[series_id]).sort_values("Date").reset_index(drop=True)


def download_yf_series(ticker: str) -> pd.DataFrame:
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
    return df[["Date", "Close", "Adj Close", "Volume"]].sort_values("Date").reset_index(drop=True)


def build_proshares_panel() -> pd.DataFrame:
    nav_df = pd.read_csv(PROSHARES_NAV_CSV)
    nav_df["Date"] = pd.to_datetime(nav_df["Date"])
    tickers = [s["ticker"] for s in ETF_SPECS]
    nav_df = nav_df[nav_df["Ticker"].isin(tickers) & (nav_df["Date"] >= START_DATE)].copy()

    und_cache: dict[str, pd.DataFrame] = {}
    for und in sorted({s["und"] for s in ETF_SPECS}):
        udf = download_yf_series(und)
        udf["r_und"] = udf["Adj Close"].pct_change()
        udf["vol5"] = udf["r_und"].rolling(5).std()
        und_cache[und] = udf[["Date", "r_und", "vol5"]].dropna().reset_index(drop=True)

    frames = []
    for spec in ETF_SPECS:
        tk, und, lev = spec["ticker"], spec["und"], spec["L"]
        sub_nav = (
            nav_df[nav_df["Ticker"] == tk][["Date", "NAV", "Shares Outstanding (000)"]]
            .sort_values("Date")
            .drop_duplicates("Date")
            .reset_index(drop=True)
        )
        sub_nav["so_lag1"] = sub_nav["Shares Outstanding (000)"].shift(1)
        valid_so = (sub_nav["Shares Outstanding (000)"] > 0) & (sub_nav["so_lag1"] > 0)
        sub_nav["delta_so"] = np.where(
            valid_so,
            (sub_nav["Shares Outstanding (000)"] - sub_nav["so_lag1"]) / sub_nav["so_lag1"],
            np.nan,
        )
        etf_px = download_yf_series(tk)[["Date", "Close"]].rename(columns={"Close": "P_close"})
        m = pd.merge(sub_nav, etf_px, on="Date", how="inner")
        m = pd.merge(m, und_cache[und], on="Date", how="inner")
        m = m.sort_values("Date").reset_index(drop=True)

        m["ticker"] = tk
        m["und"] = und
        m["L"] = lev
        m = m[(m["P_close"] > 0) & (m["NAV"] > 0)].copy()
        m["x_bps"] = (np.log(m["P_close"]) - np.log(m["NAV"])) * 1e4
        m["abs_x_bps"] = np.abs(m["x_bps"])
        m["z_rebal"] = lev * (lev - 1.0) * m["r_und"] * 100.0
        m["abs_r_und_pct"] = np.abs(m["r_und"]) * 100.0
        m["x_next"] = m["x_bps"].shift(-1)
        m["x_lag1"] = m["x_bps"].shift(1)
        m["abs_x_next"] = m["abs_x_bps"].shift(-1)
        frames.append(m)

    return pd.concat(frames, ignore_index=True)


def run_mps_twfe_suite(
    df: pd.DataFrame,
    specs: list[dict[str, Any]],
    fe1_col: str,
    fe2_col: str,
    cluster_col: str,
    device: Any,
) -> dict[str, Any]:
    """Run a family of TWFE regressions on MPS GPU with CPU float64 parity & Romano-Wolf."""
    X_dm_list = []
    resid_list = []
    XtX_inv_list = []
    obs_t = []
    raw_p = []
    results = []
    parity_max = 0.0

    # Align on common non-null rows per spec or full df?
    # Romano-Wolf requires shared cluster_idx across hypotheses; use common valid mask across specs
    needed_cols = {fe1_col, fe2_col, cluster_col}
    for sp in specs:
        needed_cols.add(sp["y"])
        needed_cols.update(sp["x"])
    sub = df[list(needed_cols)].dropna().copy().reset_index(drop=True)

    fe1_idx = pd.Categorical(sub[fe1_col]).codes
    fe2_idx = pd.Categorical(sub[fe2_col]).codes
    cl_idx = pd.Categorical(sub[cluster_col]).codes
    n_fe1 = int(fe1_idx.max()) + 1
    n_fe2 = int(fe2_idx.max()) + 1
    n_clusters = int(cl_idx.max()) + 1

    for sp in specs:
        y = sub[sp["y"]].to_numpy(dtype=np.float64)
        X = sub[sp["x"]].to_numpy(dtype=np.float64)
        target_col = sp.get("target_col", 0)

        parity = verify_cpu_gpu_parity(
            y, X, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_clusters, tol=1e-4
        )
        parity_max = max(parity_max, parity["max_abs_diff"])

        res, X_dm, _, resid, XtX_inv = fit_twfe_cluster_mps(
            y, X, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_clusters, device=device
        )
        X_dm_list.append(X_dm)
        resid_list.append(resid)
        XtX_inv_list.append(XtX_inv)
        obs_t.append(float(res.t_stats[target_col]))
        raw_p.append(float(res.p_values[target_col]))

        results.append({
            "id": sp["id"],
            "description": sp["desc"],
            "target_var": sp["x"][target_col],
            "beta": float(res.beta[target_col]),
            "se_cluster": float(res.se_cluster[target_col]),
            "t_stat": float(res.t_stats[target_col]),
            "p_unadj": float(res.p_values[target_col]),
            "all_betas": {col: float(res.beta[i]) for i, col in enumerate(sp["x"])},
            "all_t_stats": {col: float(res.t_stats[i]) for i, col in enumerate(sp["x"])},
            "n_obs": res.n_obs,
            "n_clusters": res.n_clusters,
            "cpu_gpu_max_abs_diff": parity["max_abs_diff"],
        })

    obs_t_arr = np.array(obs_t, dtype=np.float64)
    raw_p_arr = np.array(raw_p, dtype=np.float64)
    q_bh = bh_fdr_qvalues(raw_p_arr)
    p_rw, rw_secs = romano_wolf_cluster_bootstrap_mps(
        X_dm_list,
        resid_list,
        XtX_inv_list,
        cl_idx,
        n_clusters,
        n_fe1,
        n_fe2,
        obs_t_arr,
        target_col=0,  # we pass target_col=0 when target is first column in all specs
        B=BOOT_REPS,
        seed=BOOT_SEED,
        device=device,
    )

    for i, r in enumerate(results):
        r["q_bh"] = float(q_bh[i])
        r["p_romano_wolf"] = float(p_rw[i])

    return {
        "n_obs": int(len(sub)),
        "n_clusters": n_clusters,
        "n_fe1": n_fe1,
        "n_fe2": n_fe2,
        "cpu_f64_vs_mps_f32_max_abs_diff": float(parity_max),
        "romano_wolf_mps_seconds": float(rw_secs),
        "hypotheses": results,
    }


def main() -> None:
    device = get_mps_device()
    print(f"MPS device verified: {device}")

    # 1. Fetch FRED daily VIXCLS, SOFR, EFFR
    vix = fetch_fred_series("VIXCLS")
    sofr = fetch_fred_series("SOFR")
    effr = fetch_fred_series("EFFR")

    fred_meta = {
        "VIXCLS": {"rows": int(len(vix)), "start": str(vix["Date"].min().date()), "end": str(vix["Date"].max().date())},
        "SOFR": {"rows": int(len(sofr)), "start": str(sofr["Date"].min().date()), "end": str(sofr["Date"].max().date())},
        "EFFR": {"rows": int(len(effr)), "start": str(effr["Date"].min().date()), "end": str(effr["Date"].max().date())},
    }
    print("FRED fetched:", fred_meta)

    # 2. ProShares Daily Panel (2010-2026) joined with VIXCLS + EFFR + SOFR
    pro = build_proshares_panel()
    pro = pro.merge(vix, on="Date", how="inner")
    pro = pro.merge(effr, on="Date", how="left")
    pro = pro.merge(sofr, on="Date", how="left")
    pro["year"] = pro["Date"].dt.year

    # Stationarity on x_bps
    x_clean = pro["x_bps"].dropna().to_numpy()
    adf_pro = adfuller(x_clean, maxlag=12, autolag="AIC")
    kpss_pro = kpss(x_clean, regression="c", nlags="auto")

    vix_p90 = float(pro["VIXCLS"].quantile(0.90))
    effr_p90 = float(pro["EFFR"].quantile(0.90))
    pro["high_vix"] = (pro["VIXCLS"] >= vix_p90).astype(float)
    pro["high_effr"] = (pro["EFFR"] >= effr_p90).astype(float)
    pro["stress_vix_z"] = (pro["VIXCLS"] - pro["VIXCLS"].mean()) / pro["VIXCLS"].std()
    pro["x_x_high_vix"] = pro["x_bps"] * pro["high_vix"]
    pro["z_x_high_vix"] = pro["z_rebal"] * pro["high_vix"]
    pro["x_x_high_effr"] = pro["x_bps"] * pro["high_effr"]
    pro["z_x_high_effr"] = pro["z_rebal"] * pro["high_effr"]

    # Subsample with SOFR (2018-04-03 onward)
    pro_sofr = pro.dropna(subset=["SOFR"]).copy()
    sofr_p90 = float(pro_sofr["SOFR"].quantile(0.90))
    vix_p90_sofr = float(pro_sofr["VIXCLS"].quantile(0.90))
    pro_sofr["high_vix"] = (pro_sofr["VIXCLS"] >= vix_p90_sofr).astype(float)
    pro_sofr["high_sofr"] = (pro_sofr["SOFR"] >= sofr_p90).astype(float)
    pro_sofr["x_x_high_vix"] = pro_sofr["x_bps"] * pro_sofr["high_vix"]
    pro_sofr["z_x_high_vix"] = pro_sofr["z_rebal"] * pro_sofr["high_vix"]
    pro_sofr["x_x_high_sofr"] = pro_sofr["x_bps"] * pro_sofr["high_sofr"]
    pro_sofr["z_x_high_sofr"] = pro_sofr["z_rebal"] * pro_sofr["high_sofr"]

    # Family 1: ProShares Full Sample (2010-2026) TWFE (ticker + year FE, date-clustered)
    pro_specs = [
        {
            "id": "PRO_H1_abs_x_high_vix",
            "desc": "Prop 3.6 Fold: |x_t| on High-VIX (top decile), controlling for |r_und|",
            "y": "abs_x_bps",
            "x": ["high_vix", "abs_r_und_pct"],
        },
        {
            "id": "PRO_H2_abs_x_high_effr",
            "desc": "Prop 3.6 Funding Fold: |x_t| on High-EFFR (top decile), controlling for |r_und|",
            "y": "abs_x_bps",
            "x": ["high_effr", "abs_r_und_pct"],
        },
        {
            "id": "PRO_H3_rebal_reversal_high_vix",
            "desc": "Prop 3.6(iii) vs Thm 6.9(ii): x_{t+1} on z_rebal * High-VIX interaction",
            "y": "x_next",
            "x": ["z_x_high_vix", "z_rebal", "x_bps", "x_x_high_vix", "high_vix"],
        },
        {
            "id": "PRO_H4_ar1_shift_high_vix",
            "desc": "Schur Runaway vs Fold: x_{t+1} on x_t * High-VIX interaction",
            "y": "x_next",
            "x": ["x_x_high_vix", "x_bps", "high_vix", "z_rebal"],
        },
    ]
    res_pro_full = run_mps_twfe_suite(pro, pro_specs, "ticker", "year", "Date", device)

    # Family 2: ProShares SOFR Subsample (2018-2026)
    pro_sofr_specs = [
        {
            "id": "SOFR_H1_abs_x_high_sofr",
            "desc": "Prop 3.6 Funding Fold (2018-2026): |x_t| on High-SOFR (top decile)",
            "y": "abs_x_bps",
            "x": ["high_sofr", "abs_r_und_pct"],
        },
        {
            "id": "SOFR_H2_abs_x_high_vix",
            "desc": "Prop 3.6 Vol Fold (2018-2026): |x_t| on High-VIX (top decile)",
            "y": "abs_x_bps",
            "x": ["high_vix", "abs_r_und_pct"],
        },
        {
            "id": "SOFR_H3_rebal_reversal_high_sofr",
            "desc": "Prop 3.6(iii) vs Thm 6.9(ii): x_{t+1} on z_rebal * High-SOFR",
            "y": "x_next",
            "x": ["z_x_high_sofr", "z_rebal", "x_bps", "x_x_high_sofr", "high_sofr"],
        },
    ]
    res_pro_sofr = run_mps_twfe_suite(pro_sofr, pro_sofr_specs, "ticker", "year", "Date", device)

    # 3. GMX v2 1-minute & Daily Basis/Depth joined with VIXCLS + SOFR
    gmx = pd.read_csv(
        GMX_PANEL_CSV,
        usecols=["minute_ts", "market", "x_bps", "signed_flow_usd", "size_usd", "n_trades"],
    )
    gmx["ts"] = pd.to_datetime(gmx["minute_ts"], utc=True)
    gmx["Date"] = gmx["ts"].dt.tz_convert(None).dt.normalize()
    gmx["minute_of_day"] = gmx["ts"].dt.hour * 60 + gmx["ts"].dt.minute
    gmx["market_day"] = gmx["market"] + "_" + gmx["Date"].dt.strftime("%Y-%m-%d")

    gmx = gmx.sort_values(["market", "ts"]).reset_index(drop=True)
    gmx["x_lag1"] = gmx.groupby("market")["x_bps"].shift(1)
    gmx["flow_lag1_musd"] = gmx.groupby("market")["signed_flow_usd"].shift(1) / 1e6

    # Merge daily VIXCLS and SOFR (forward-fill weekend/holiday FRED onto 24/7 crypto dates)
    fred_daily = pd.merge(vix, sofr, on="Date", how="outer").sort_values("Date")
    cal = pd.DataFrame({"Date": pd.date_range(gmx["Date"].min() - pd.Timedelta(days=5), gmx["Date"].max(), freq="D")})
    fred_cal = cal.merge(fred_daily, on="Date", how="left").ffill()
    gmx = gmx.merge(fred_cal, on="Date", how="inner")

    gmx_active = gmx.dropna(subset=["x_bps", "x_lag1", "flow_lag1_musd", "VIXCLS", "SOFR"]).copy()
    gmx_active["abs_x_bps"] = np.abs(gmx_active["x_bps"])
    gmx_vix_p80 = float(gmx_active["VIXCLS"].quantile(0.80))
    gmx_sofr_med = float(gmx_active["SOFR"].median())
    gmx_active["high_vix"] = (gmx_active["VIXCLS"] >= gmx_vix_p80).astype(float)
    gmx_active["high_sofr"] = (gmx_active["SOFR"] >= gmx_sofr_med).astype(float)
    gmx_active["flow_x_high_vix"] = gmx_active["flow_lag1_musd"] * gmx_active["high_vix"]
    gmx_active["x_x_high_vix"] = gmx_active["x_lag1"] * gmx_active["high_vix"]

    # Stationarity on GMX x_bps
    gmx_x = gmx_active["x_bps"].to_numpy()
    adf_gmx = adfuller(gmx_x[:50000], maxlag=12, autolag="AIC")
    kpss_gmx = kpss(gmx_x[:50000], regression="c", nlags="auto")

    # GMX Daily panel for basis & depth
    gmx_daily = (
        gmx_active.groupby(["market", "Date"], as_index=False)
        .agg(
            mean_abs_x_bps=("abs_x_bps", "mean"),
            total_vol_musd=("size_usd", lambda s: s.sum() / 1e6),
            VIXCLS=("VIXCLS", "first"),
            SOFR=("SOFR", "first"),
            high_vix=("high_vix", "first"),
            high_sofr=("high_sofr", "first"),
        )
    )
    gmx_daily["week"] = gmx_daily["Date"].dt.isocalendar().week.astype(int)

    gmx_daily_specs = [
        {
            "id": "GMX_DAILY_abs_x_vix",
            "desc": "GMX v2 Daily: mean |x_bps| on VIXCLS (market + week FE, date-clustered)",
            "y": "mean_abs_x_bps",
            "x": ["VIXCLS", "total_vol_musd"],
        },
        {
            "id": "GMX_DAILY_vol_vix",
            "desc": "GMX v2 Daily: volume ($M) on VIXCLS (market + week FE, date-clustered)",
            "y": "total_vol_musd",
            "x": ["VIXCLS", "mean_abs_x_bps"],
        },
    ]
    res_gmx_daily = run_mps_twfe_suite(gmx_daily, gmx_daily_specs, "market", "week", "Date", device)

    # GMX 1-minute intraday signed flow reversal under High-VIX (market*day + minute_of_day FE)
    gmx_1m_specs = [
        {
            "id": "GMX_1M_flow_reversal_high_vix",
            "desc": "GMX v2 1m: x_t on flow_{t-1} * High-VIX (market x day + minute_of_day FE)",
            "y": "x_bps",
            "x": ["flow_x_high_vix", "flow_lag1_musd", "x_lag1", "x_x_high_vix"],
        },
        {
            "id": "GMX_1M_ar1_high_vix",
            "desc": "GMX v2 1m: x_t on x_{t-1} * High-VIX (market x day + minute_of_day FE)",
            "y": "x_bps",
            "x": ["x_x_high_vix", "x_lag1", "flow_lag1_musd", "flow_x_high_vix"],
        },
    ]
    res_gmx_1m = run_mps_twfe_suite(gmx_active, gmx_1m_specs, "market_day", "minute_of_day", "Date", device)

    out = {
        "test": "Test 10: Dealer Liquidity-Fold vs Under-Reaction (Prop 3.6 vs Thm 6.9)",
        "mps_device": str(device),
        "bootstrap_reps": BOOT_REPS,
        "fred_sources": fred_meta,
        "thresholds": {
            "proshares_vix_p90": vix_p90,
            "proshares_effr_p90": effr_p90,
            "proshares_sofr_p90": sofr_p90,
            "gmx_vix_p80": gmx_vix_p80,
            "gmx_sofr_median": gmx_sofr_med,
        },
        "stationarity": {
            "proshares_x_bps": {
                "adf_stat": float(adf_pro[0]),
                "adf_pval": float(adf_pro[1]),
                "kpss_stat": float(kpss_pro[0]),
                "kpss_pval": float(kpss_pro[1]),
            },
            "gmx_x_bps": {
                "adf_stat": float(adf_gmx[0]),
                "adf_pval": float(adf_gmx[1]),
                "kpss_stat": float(kpss_gmx[0]),
                "kpss_pval": float(kpss_gmx[1]),
            },
        },
        "proshares_full_2010_2026": res_pro_full,
        "proshares_sofr_2018_2026": res_pro_sofr,
        "gmx_daily_2024": res_gmx_daily,
        "gmx_1m_2024": res_gmx_1m,
    }

    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"Saved {OUT_JSON}")
    for fam_name in ["proshares_full_2010_2026", "proshares_sofr_2018_2026", "gmx_daily_2024", "gmx_1m_2024"]:
        fam = out[fam_name]
        print(f"\n=== {fam_name} (N={fam['n_obs']}, clusters={fam['n_clusters']}, parity={fam['cpu_f64_vs_mps_f32_max_abs_diff']:.2e}) ===")
        for h in fam["hypotheses"]:
            print(f"  {h['id']}: beta={h['beta']:.4f}, se={h['se_cluster']:.4f}, t={h['t_stat']:.2f}, p_rw={h['p_romano_wolf']:.4f}, q_bh={h['q_bh']:.4f}")


if __name__ == "__main__":
    main()
