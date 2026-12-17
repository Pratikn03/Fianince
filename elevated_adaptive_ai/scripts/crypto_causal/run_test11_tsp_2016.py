#!/usr/bin/env python3
"""
Test 11: 2016 FINRA Tick Size Pilot + Temporal-Gap Audit.

1. Reuses FINRA Tick Size Pilot archives (TSPilotSecurities.txt, TSPilotChanges.txt,
   Appendix B.IV 201609 vs 201610, Appendix C.II 201609 vs 201610).
2. Probes whether free public 2016 intraday 1-minute equity bars exist via yfinance.
   Logs INTRADAY_2016_NOT_PUBLICLY_FREE when yfinance rejects 2016 1m/5m requests.
3. Pulls 2016 daily OHLCV (2016-06-01 to 2016-12-31) via yfinance for a stratified
   sample of Treated (G1, G2, G3) vs Control (C) Tick Size Pilot tickers.
4. Runs:
   - Pre-shock placebo TWFE DiD (2016-06-01 to 2016-09-30, placebo at 2016-08-01)
   - Overlapping 2016 TWFE DiD (Symbol + Date FE, Date-clustered SEs) on
     hl_spread_bps, abs_ret_bps, log_dollar_vol, ret_autocov, and FINRA B.IV
     MM participation (log_mm_shares, insd_qt_share_ratio, at_qt_share_ratio)
   - MPS GPU Romano-Wolf stepdown FWER (B=1,000) + BH FDR + CPU float64 parity (< 1e-4).

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_test11_tsp_2016.json
"""
from __future__ import annotations

import io
import json
import sys
import zlib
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

OUT_JSON = Path(__file__).resolve().parent / "results_test11_tsp_2016.json"
BOOT_REPS = 1000
BOOT_SEED = 20261217
FINRA_HEADERS = {"User-Agent": "AcademicResearch/1.0 (contact@university.edu)"}

TSP_URLS = {
    "changes": "http://tsp.finra.org/finra_org/ticksizepilot/TSPilotChanges.txt",
    "securities": "http://tsp.finra.org/finra_org/ticksizepilot/TSPilotSecurities.txt",
    "biv_201609": (
        "http://tsp.finra.org/finra_org/ticksizepilot/TSPAppendixBCStatistics/"
        "BIV/201609/v1/FINRA_MMParticipationStatistics_201609.dat.gzip"
    ),
    "biv_201610": (
        "http://tsp.finra.org/finra_org/ticksizepilot/TSPAppendixBCStatistics/"
        "BIV/201610/v1/FINRA_MMParticipationStatistics_201610.dat.gzip"
    ),
    "cii_201609": (
        "http://tsp.finra.org/finra_org/ticksizepilot/TSPAppendixBCStatistics/"
        "CII/201609/v0/CNSLD_MMProfitabilityStatistics_201609.dat"
    ),
    "cii_201610": (
        "http://tsp.finra.org/finra_org/ticksizepilot/TSPAppendixBCStatistics/"
        "CII/201610/v0/CNSLD_MMProfitabilityStatistics_201610.dat"
    ),
}


def download_finra_text(url: str) -> str:
    resp = requests.get(url, headers=FINRA_HEADERS, timeout=30)
    resp.raise_for_status()
    return resp.text


def download_finra_gzip_dat(url: str) -> pd.DataFrame:
    resp = requests.get(url, headers=FINRA_HEADERS, timeout=60)
    resp.raise_for_status()
    text = zlib.decompress(resp.content, 16 + zlib.MAX_WBITS).decode("utf-8", errors="replace")
    lines = [ln for ln in text.splitlines() if ln.startswith(("F|", "D|"))]
    return pd.read_csv(io.StringIO("\n".join(lines)), sep="|", low_memory=False)


def probe_2016_intraday() -> dict[str, Any]:
    """Probe whether free public 2016 1-minute equity bars are available."""
    try:
        df = yf.download("SPY", start="2016-09-20", end="2016-09-25", interval="1m", progress=False)
        if df is not None and not df.empty:
            return {"status": "AVAILABLE", "rows": int(len(df))}
    except Exception as exc:
        return {"status": "INTRADAY_2016_NOT_PUBLICLY_FREE", "detail": str(exc)}
    return {
        "status": "INTRADAY_2016_NOT_PUBLICLY_FREE",
        "detail": "yfinance 1m bars are restricted to last 30 days (5m to last 60 days); 2016 intraday TAQ/bars require paid WRDS/Polygon.",
    }


def run_mps_twfe_did(
    df: pd.DataFrame,
    outcomes: list[tuple[str, str]],
    treat_cols: list[str],
    fe1_col: str,
    fe2_col: str,
    cluster_col: str,
    device: Any,
) -> dict[str, Any]:
    """Run TWFE DiD on MPS GPU across outcomes x treatment groups with Romano-Wolf (B=1,000)."""
    needed = list(dict.fromkeys([fe1_col, fe2_col, cluster_col, *treat_cols] + [y for y, _ in outcomes]))
    sub = df[needed].dropna().copy().reset_index(drop=True)

    fe1_idx = pd.Categorical(sub[fe1_col]).codes.astype(np.int64)
    fe2_idx = pd.Categorical(sub[fe2_col]).codes.astype(np.int64)
    cl_idx = pd.Categorical(sub[cluster_col]).codes.astype(np.int64)
    n_fe1 = int(fe1_idx.max()) + 1
    n_fe2 = int(fe2_idx.max()) + 1
    n_clusters = int(cl_idx.max()) + 1

    X = sub[treat_cols].to_numpy(dtype=np.float64)

    X_dm_list = []
    resid_list = []
    XtX_inv_list = []
    obs_t = []
    raw_p = []
    hyps = []
    parity_max = 0.0

    # We test each outcome and each treatment column (by putting target_col at col 0 in a reordered X for RW)
    for y_col, y_desc in outcomes:
        y = sub[y_col].to_numpy(dtype=np.float64)
        for t_idx, t_col in enumerate(treat_cols):
            cols_reord = [t_col] + [c for c in treat_cols if c != t_col]
            X_reord = sub[cols_reord].to_numpy(dtype=np.float64)

            parity = verify_cpu_gpu_parity(
                y, X_reord, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_clusters, tol=1e-4
            )
            parity_max = max(parity_max, parity["max_abs_diff"])

            res, X_dm, _, resid, XtX_inv = fit_twfe_cluster_mps(
                y, X_reord, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_clusters, device=device
            )
            X_dm_list.append(X_dm)
            resid_list.append(resid)
            XtX_inv_list.append(XtX_inv)
            obs_t.append(float(res.t_stats[0]))
            raw_p.append(float(res.p_values[0]))
            hyps.append({
                "id": f"{y_col}__{t_col}",
                "outcome": y_col,
                "description": y_desc,
                "treatment": t_col,
                "beta": float(res.beta[0]),
                "se_cluster": float(res.se_cluster[0]),
                "t_stat": float(res.t_stats[0]),
                "p_unadj": float(res.p_values[0]),
                "n_obs": res.n_obs,
                "n_clusters": res.n_clusters,
                "cpu_gpu_max_abs_diff": parity["max_abs_diff"],
            })

    q_bh = bh_fdr_qvalues(np.array(raw_p, dtype=np.float64))
    p_rw, rw_secs = romano_wolf_cluster_bootstrap_mps(
        X_dm_list,
        resid_list,
        XtX_inv_list,
        cl_idx,
        n_clusters,
        n_fe1,
        n_fe2,
        np.array(obs_t, dtype=np.float64),
        target_col=0,
        B=BOOT_REPS,
        seed=BOOT_SEED,
        device=device,
    )
    for i, h in enumerate(hyps):
        h["q_bh"] = float(q_bh[i])
        h["p_romano_wolf"] = float(p_rw[i])

    return {
        "n_obs": int(len(sub)),
        "n_symbols": n_fe1,
        "n_dates": n_fe2,
        "n_clusters": n_clusters,
        "cpu_f64_vs_mps_f32_max_abs_diff": float(parity_max),
        "romano_wolf_mps_seconds": float(rw_secs),
        "hypotheses": hyps,
    }


def main() -> None:
    device = get_mps_device()
    print(f"MPS device verified: {device}")

    # 1. Probe 2016 intraday availability
    intraday_probe = probe_2016_intraday()
    print("2016 Intraday Probe:", intraday_probe)

    # 2. FINRA Tick Size Pilot downloads (reusing test4_causal_pilot_design.py logic)
    sec_text = download_finra_text(TSP_URLS["securities"])
    chg_text = download_finra_text(TSP_URLS["changes"])
    df_chg = pd.read_csv(io.StringIO(chg_text), sep="|")
    valid_groups = {"C", "G1", "G2", "G3"}
    df_chg = df_chg[df_chg["Tick_Size_Pilot_Program_Group"].isin(valid_groups)].copy()
    df_chg["Posting_Date"] = pd.to_numeric(df_chg["Posting_Date"], errors="coerce")
    df_chg["Effective_Date"] = pd.to_numeric(df_chg["Effective_Date"], errors="coerce")
    df_chg = df_chg.sort_values(["Posting_Date", "Effective_Date"])
    sym_to_grp = (
        df_chg.groupby("Ticker_Symbol")["Tick_Size_Pilot_Program_Group"]
        .apply(lambda s: next((x for x in s if x in ("G1", "G2", "G3")), "C"))
        .to_dict()
    )

    # C.II Profitability
    cii_frames = []
    for ym in ["201609", "201610"]:
        txt = download_finra_text(TSP_URLS[f"cii_{ym}"])
        lines = [ln for ln in txt.splitlines() if ln.startswith(("F|", "D|"))]
        cii_frames.append(pd.read_csv(io.StringIO("\n".join(lines)), sep="|"))
    df_cii = pd.concat(cii_frames, ignore_index=True)
    cii_summary = (
        df_cii.groupby(["Test_Group", df_cii["Date"].astype(str).str[:6]])[
            ["Tot_MM_Rlzd_Profit", "Tot_MM_Unrltzd_Profit"]
        ]
        .agg(["count", "mean"])
    )
    cii_dict = {
        f"{grp}_{ym}": {
            "days": int(cii_summary.loc[(grp, ym), ("Tot_MM_Rlzd_Profit", "count")]),
            "mean_realized_profit": float(cii_summary.loc[(grp, ym), ("Tot_MM_Rlzd_Profit", "mean")]),
            "mean_unrealized_profit": float(cii_summary.loc[(grp, ym), ("Tot_MM_Unrltzd_Profit", "mean")]),
        }
        for (grp, ym) in cii_summary.index
    }

    # B.IV MM Participation
    biv_09 = download_finra_gzip_dat(TSP_URLS["biv_201609"])
    biv_10 = download_finra_gzip_dat(TSP_URLS["biv_201610"])
    biv = pd.concat([biv_09, biv_10], ignore_index=True)
    biv["Test_Group"] = biv["Symbol"].map(sym_to_grp)
    biv = biv[biv["Test_Group"].isin(valid_groups)].copy()

    num_cols = [
        "Share_Prtcp_Buy", "Share_Prtcp_Sell",
        "Trade_Prtcp_Buy", "Trade_Prtcp_Sell",
        "Insd_Qt_Shr_Prtcp_Buy", "Insd_Qt_Shr_Prtcp_Sell",
        "At_Qt_Shr_Prtcp_Buy", "At_Qt_Shr_Prtcp_Sell",
    ]
    for col in num_cols:
        biv[col] = pd.to_numeric(biv[col], errors="coerce").fillna(0.0)

    biv_panel = biv.groupby(["Symbol", "Date", "Test_Group"], as_index=False)[num_cols].sum()
    biv_panel["mm_shares"] = biv_panel["Share_Prtcp_Buy"] + biv_panel["Share_Prtcp_Sell"]
    biv_panel = biv_panel[biv_panel["mm_shares"] > 0].copy()
    biv_panel["log_mm_shares"] = np.log1p(biv_panel["mm_shares"])
    biv_panel["insd_qt_share_ratio"] = (
        biv_panel["Insd_Qt_Shr_Prtcp_Buy"] + biv_panel["Insd_Qt_Shr_Prtcp_Sell"]
    ) / biv_panel["mm_shares"]
    biv_panel["at_qt_share_ratio"] = (
        biv_panel["At_Qt_Shr_Prtcp_Buy"] + biv_panel["At_Qt_Shr_Prtcp_Sell"]
    ) / biv_panel["mm_shares"]
    biv_panel["post"] = (biv_panel["Date"] >= 20161003).astype(float)
    for g in ["G1", "G2", "G3"]:
        biv_panel[f"did_{g}"] = ((biv_panel["Test_Group"] == g).astype(float)) * biv_panel["post"]

    pre_syms = set(biv_panel.loc[biv_panel["post"] == 0, "Symbol"].unique())
    post_syms = set(biv_panel.loc[biv_panel["post"] == 1, "Symbol"].unique())
    balanced_syms = sorted(pre_syms & post_syms)
    biv_panel = biv_panel[biv_panel["Symbol"].isin(balanced_syms)].copy()

    # Run FINRA B.IV TWFE DiD on MPS GPU
    biv_res = run_mps_twfe_did(
        biv_panel,
        outcomes=[
            ("log_mm_shares", "Log(1 + MM Participated Shares)"),
            ("insd_qt_share_ratio", "Inside-Quote MM Share Ratio"),
            ("at_qt_share_ratio", "At-Quote MM Share Ratio"),
        ],
        treat_cols=["did_G1", "did_G2", "did_G3"],
        fe1_col="Symbol",
        fe2_col="Date",
        cluster_col="Date",
        device=device,
    )

    # 3. Stratified sample of TSP tickers for 2016 daily OHLCV (2016-06-01 to 2016-12-31)
    rng = np.random.default_rng(BOOT_SEED)
    sym_grp_df = biv_panel[["Symbol", "Test_Group"]].drop_duplicates()
    # Keep standard alphanumeric equity tickers (no spaces/slashes/dots) for yfinance
    sym_grp_df = sym_grp_df[sym_grp_df["Symbol"].str.match(r"^[A-Z]{1,5}$")].copy()

    sample_targets = {"C": 150, "G1": 80, "G2": 80, "G3": 80}
    sampled_syms: list[str] = []
    for grp, n_draw in sample_targets.items():
        pool = sorted(sym_grp_df.loc[sym_grp_df["Test_Group"] == grp, "Symbol"].tolist())
        chosen = rng.choice(pool, size=min(n_draw, len(pool)), replace=False).tolist()
        sampled_syms.extend(chosen)

    print(f"Downloading 2016 daily OHLCV for {len(sampled_syms)} stratified TSP tickers...")
    raw = yf.download(
        sampled_syms,
        start="2016-06-01",
        end="2016-12-31",
        interval="1d",
        auto_adjust=False,
        progress=False,
        threads=True,
    )

    ohlcv_frames = []
    close_df = raw["Close"]
    high_df = raw["High"]
    low_df = raw["Low"]
    vol_df = raw["Volume"]
    dates_idx = pd.to_datetime(close_df.index).tz_localize(None)

    for sym in sampled_syms:
        if sym not in close_df.columns:
            continue
        s_df = pd.DataFrame({
            "Date": dates_idx,
            "Close": pd.to_numeric(close_df[sym], errors="coerce").to_numpy(),
            "High": pd.to_numeric(high_df[sym], errors="coerce").to_numpy(),
            "Low": pd.to_numeric(low_df[sym], errors="coerce").to_numpy(),
            "Volume": pd.to_numeric(vol_df[sym], errors="coerce").to_numpy(),
        }).dropna().reset_index(drop=True)
        if len(s_df) < 100:
            continue
        s_df = s_df[(s_df["Close"] > 0) & (s_df["High"] > 0) & (s_df["Low"] > 0) & (s_df["Volume"] > 0)].copy()
        s_df = s_df.sort_values("Date").reset_index(drop=True)
        s_df["Symbol"] = sym
        s_df["Test_Group"] = sym_to_grp[sym]
        s_df["ret_bps"] = np.log(s_df["Close"] / s_df["Close"].shift(1)) * 1e4
        s_df["ret_lag1_bps"] = s_df["ret_bps"].shift(1)
        s_df["ret_autocov"] = (s_df["ret_bps"] * s_df["ret_lag1_bps"]) / 1e4
        s_df["abs_ret_bps"] = np.abs(s_df["ret_bps"])
        mid = 0.5 * (s_df["High"] + s_df["Low"])
        s_df["hl_spread_bps"] = ((s_df["High"] - s_df["Low"]) / mid) * 1e4
        s_df["log_dollar_vol"] = np.log1p(s_df["Close"] * s_df["Volume"])
        ohlcv_frames.append(s_df)

    daily_panel = pd.concat(ohlcv_frames, ignore_index=True)
    daily_panel["post"] = (daily_panel["Date"] >= pd.Timestamp("2016-10-03")).astype(float)
    for g in ["G1", "G2", "G3"]:
        daily_panel[f"did_{g}"] = ((daily_panel["Test_Group"] == g).astype(float)) * daily_panel["post"]

    # Stationarity diagnostics on hl_spread_bps and ret_bps
    hl_vals = daily_panel["hl_spread_bps"].dropna().to_numpy()
    ret_vals = daily_panel["ret_bps"].dropna().to_numpy()
    adf_hl = adfuller(hl_vals[:20000], maxlag=12, autolag="AIC")
    kpss_hl = kpss(hl_vals[:20000], regression="c", nlags="auto")
    adf_ret = adfuller(ret_vals[:20000], maxlag=12, autolag="AIC")

    # Pre-shock placebo window: 2016-06-01 to 2016-09-30, placebo at 2016-08-01
    placebo_df = daily_panel[daily_panel["Date"] < pd.Timestamp("2016-10-03")].copy()
    placebo_df["post_placebo"] = (placebo_df["Date"] >= pd.Timestamp("2016-08-01")).astype(float)
    for g in ["G1", "G2", "G3"]:
        placebo_df[f"did_{g}"] = ((placebo_df["Test_Group"] == g).astype(float)) * placebo_df["post_placebo"]

    ohlcv_outcomes = [
        ("hl_spread_bps", "High-Low Range Spread Proxy (bps)"),
        ("abs_ret_bps", "Absolute Daily Return |r_t| (bps)"),
        ("log_dollar_vol", "Log(1 + Dollar Volume)"),
        ("ret_autocov", "Daily Return Autocovariance r_t * r_{t-1} (bps^2)"),
    ]

    res_placebo = run_mps_twfe_did(
        placebo_df,
        outcomes=ohlcv_outcomes,
        treat_cols=["did_G1", "did_G2", "did_G3"],
        fe1_col="Symbol",
        fe2_col="Date",
        cluster_col="Date",
        device=device,
    )

    res_actual = run_mps_twfe_did(
        daily_panel,
        outcomes=ohlcv_outcomes,
        treat_cols=["did_G1", "did_G2", "did_G3"],
        fe1_col="Symbol",
        fe2_col="Date",
        cluster_col="Date",
        device=device,
    )

    grp_counts = daily_panel.groupby("Test_Group")["Symbol"].nunique().to_dict()

    out = {
        "test": "Test 11: 2016 FINRA Tick Size Pilot + Temporal-Gap Audit",
        "mps_device": str(device),
        "bootstrap_reps": BOOT_REPS,
        "intraday_2016_probe": intraday_probe,
        "finra_securities_lines": len(sec_text.splitlines()),
        "finra_cii_profitability_summary": cii_dict,
        "finra_biv_twfe_did": biv_res,
        "daily_2016_sample": {
            "date_start": str(daily_panel["Date"].min().date()),
            "date_end": str(daily_panel["Date"].max().date()),
            "n_tickers_loaded": int(daily_panel["Symbol"].nunique()),
            "group_ticker_counts": {k: int(v) for k, v in grp_counts.items()},
            "stationarity": {
                "hl_spread_bps": {
                    "adf_stat": float(adf_hl[0]),
                    "adf_pval": float(adf_hl[1]),
                    "kpss_stat": float(kpss_hl[0]),
                    "kpss_pval": float(kpss_hl[1]),
                },
                "ret_bps": {
                    "adf_stat": float(adf_ret[0]),
                    "adf_pval": float(adf_ret[1]),
                },
            },
        },
        "daily_2016_placebo_did": res_placebo,
        "daily_2016_actual_did": res_actual,
    }

    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"Saved {OUT_JSON}")
    for name in ["finra_biv_twfe_did", "daily_2016_placebo_did", "daily_2016_actual_did"]:
        sec = out[name]
        print(f"\n=== {name} (N={sec['n_obs']}, syms={sec['n_symbols']}, clusters={sec['n_clusters']}, parity={sec['cpu_f64_vs_mps_f32_max_abs_diff']:.2e}) ===")
        for h in sec["hypotheses"]:
            print(f"  {h['id']}: beta={h['beta']:.4f}, se={h['se_cluster']:.4f}, t={h['t_stat']:.2f}, p_rw={h['p_romano_wolf']:.4f}, q_bh={h['q_bh']:.4f}")


if __name__ == "__main__":
    main()
