#!/usr/bin/env python3
"""
H3_sec31_midas.py
Pre-Registered Two-Way Exogenous Fee-Shock Test of Theorem A on U.S. Equities (SEC MIDAS).
- Verifies H3_spec.json SHA-256 and enforces single-open lock (H3_unlock.json).
- Runs 30-rep Monte Carlo simulation gate (with AR(1) serial correlation & cross-sectional shocks).
- Auto-downloads 2025 Q2, 2026 Q1, and 2026 Q2 SEC MIDAS individual-security ZIPs from sec.gov.
- Uses daily portfolio time-series Newey-West HAC (lag=3) + High-vs-Low PriceRank DiD (JF standard).
"""
from __future__ import annotations
import datetime as dt
import hashlib
import json
import pathlib
import subprocess
import urllib.request
import zipfile
from typing import Dict, List, Tuple

import numpy as np
import pandas as pd
from scipy import stats

USER_AGENT = "PratikNiroula-MSU-Mankato-Research/1.0 (pratik.niroula@mnsu.edu)"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def holm_bonferroni(pvals: Dict[str, float]) -> Dict[str, float]:
    keys = list(pvals.keys())
    m = len(keys)
    order = sorted(range(m), key=lambda i: pvals[keys[i]])
    adj = [0.0] * m
    running_max = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[keys[idx]])
        running_max = max(running_max, val)
        adj[idx] = running_max
    return {keys[i]: float(adj[i]) for i in range(m)}


def ols_newey_west(y: np.ndarray, X: np.ndarray, max_lag: int = 3) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """OLS with Newey-West Bartlett-kernel HAC standard errors."""
    y = np.asarray(y, dtype=np.float64)
    X = np.asarray(X, dtype=np.float64)
    T, k = X.shape
    XtX_inv = np.linalg.inv(X.T @ X)
    beta = XtX_inv @ (X.T @ y)
    u = y - X @ beta

    # Meat matrix S
    Xu = X * u[:, None]
    S = Xu.T @ Xu
    for lag in range(1, max_lag + 1):
        w = 1.0 - lag / (max_lag + 1.0)
        G = Xu[lag:].T @ Xu[:-lag]
        S = S + w * (G + G.T)

    # Small-sample DOF correction T / (T - k)
    cov = (T / max(T - k, 1)) * (XtX_inv @ S @ XtX_inv)
    se = np.sqrt(np.maximum(np.diag(cov), 1e-18))
    t_stat = beta / se
    p_val = 2.0 * stats.t.sf(np.abs(t_stat), df=max(T - k, 1))
    return beta, se, t_stat, p_val


def evaluate_daily_series(daily_df: pd.DataFrame, alpha: float = 0.05) -> Dict:
    """
    daily_df columns required:
      date, event_id (1 or 2), fee_rate (27.8, 0.0, 20.6), post (0 or 1),
      mean_log_ctr, mean_odd_lot_share, did_log_ctr (high_price - low_price),
      did_odd_lot_share (high_price - low_price)
    """
    df = daily_df.sort_values(["event_id", "date"]).reset_index(drop=True)
    # Pooled regression: Y_t = a1*I(e=1) + a2*I(e=2) + beta * (fee_rate_t / 10.0)
    # Scaling fee_rate by /10.0 puts beta in units of "per $10/M fee change"
    e1 = (df["event_id"] == 1).astype(float).to_numpy()
    e2 = (df["event_id"] == 2).astype(float).to_numpy()
    fee10 = (df["fee_rate"].to_numpy(dtype=np.float64)) / 10.0
    X_pool = np.column_stack([e1, e2, fee10])

    def run_metric(col: str, direction: str) -> Dict:
        y = df[col].to_numpy(dtype=np.float64)
        b, se, t, p = ols_newey_west(y, X_pool, max_lag=3)

        # Also compute separate Event 1 (cut) and Event 2 (hike) post-vs-pre shifts
        sub1 = df[df["event_id"] == 1]
        X1 = np.column_stack([np.ones(len(sub1)), sub1["post"].to_numpy(dtype=np.float64)])
        b1, se1, t1, p1 = ols_newey_west(sub1[col].to_numpy(dtype=np.float64), X1, max_lag=3)

        sub2 = df[df["event_id"] == 2]
        X2 = np.column_stack([np.ones(len(sub2)), sub2["post"].to_numpy(dtype=np.float64)])
        b2, se2, t2, p2 = ols_newey_west(sub2[col].to_numpy(dtype=np.float64), X2, max_lag=3)

        return {
            "pooled_beta_per_10usdM": float(b[2]),
            "pooled_hac_se": float(se[2]),
            "pooled_hac_t": float(t[2]),
            "pooled_p_two_sided": float(p[2]),
            "event1_cut_shift": float(b1[1]),
            "event1_cut_hac_t": float(t1[1]),
            "event1_cut_p": float(p1[1]),
            "event2_hike_shift": float(b2[1]),
            "event2_hike_hac_t": float(t2[1]),
            "event2_hike_p": float(p2[1]),
            "direction_expected": direction,
        }

    m1 = run_metric("mean_log_ctr", "positive")
    m2 = run_metric("mean_odd_lot_share", "negative")
    m3 = run_metric("did_log_ctr", "positive")

    raw_p = {
        "H3_P1_Pooled_CTR_FeeSlope": m1["pooled_p_two_sided"],
        "H3_P2_Pooled_OddLot_FeeSlope": m2["pooled_p_two_sided"],
        "H3_P3_DiD_TightVsWideSpread_CTR": m3["pooled_p_two_sided"],
    }
    holm_p = holm_bonferroni(raw_p)

    m1["p_holm"] = holm_p["H3_P1_Pooled_CTR_FeeSlope"]
    m1["pass"] = bool((m1["pooled_beta_per_10usdM"] > 0) and (m1["p_holm"] < alpha))

    m2["p_holm"] = holm_p["H3_P2_Pooled_OddLot_FeeSlope"]
    m2["pass"] = bool((m2["pooled_beta_per_10usdM"] < 0) and (m2["p_holm"] < alpha))

    m3["p_holm"] = holm_p["H3_P3_DiD_TightVsWideSpread_CTR"]
    m3["pass"] = bool((m3["pooled_beta_per_10usdM"] > 0) and (m3["p_holm"] < alpha))

    return {
        "ok": True,
        "n_days_total": int(len(df)),
        "n_days_event1": int((df["event_id"] == 1).sum()),
        "n_days_event2": int((df["event_id"] == 2).sum()),
        "H3_P1_Pooled_CTR_FeeSlope": m1,
        "H3_P2_Pooled_OddLot_FeeSlope": m2,
        "H3_P3_DiD_TightVsWideSpread_CTR": m3,
        "all_three_pass": bool(m1["pass"] and m2["pass"] and m3["pass"]),
    }


def run_h3_simulation_gate(n_reps: int = 30, alpha: float = 0.05, seed: int = 20261224) -> Dict:
    """Monte Carlo calibration with AR(1) serial correlation (rho=0.35) to verify HAC Null FPR & Alt Power."""
    rng = np.random.default_rng(seed)
    null_hits = {"P1": 0, "P2": 0, "P3": 0}
    alt_hits = {"P1": 0, "P2": 0, "P3": 0}

    def ar1(n: int, rho: float, sd: float) -> np.ndarray:
        e = np.zeros(n)
        for i in range(n):
            e[i] = (rho * e[i - 1] if i > 0 else 0.0) + rng.normal(0.0, sd)
        return e

    for mode in ("null", "alt"):
        for _ in range(n_reps):
            rows = []
            for ev, pre_f, post_f in [(1, 27.8, 0.0), (2, 0.0, 20.6)]:
                fee = np.array([pre_f] * 15 + [post_f] * 15, dtype=np.float64)
                post = np.array([0] * 15 + [1] * 15, dtype=int)
                e_ctr = ar1(30, 0.35, 0.03)
                e_ols = ar1(30, 0.35, 0.008)
                e_did = ar1(30, 0.35, 0.025)
                if mode == "null":
                    y_ctr = 3.0 + 0.1 * ev + e_ctr
                    y_ols = 0.62 + 0.02 * ev + e_ols
                    y_did = 0.45 + e_did
                else:
                    y_ctr = 3.0 + 0.1 * ev + 0.045 * (fee / 10.0) + e_ctr
                    y_ols = 0.62 + 0.02 * ev - 0.012 * (fee / 10.0) + e_ols
                    y_did = 0.45 + 0.035 * (fee / 10.0) + e_did
                for d_i in range(30):
                    rows.append({
                        "date": ev * 100 + d_i,
                        "event_id": ev,
                        "fee_rate": fee[d_i],
                        "post": post[d_i],
                        "mean_log_ctr": y_ctr[d_i],
                        "mean_odd_lot_share": y_ols[d_i],
                        "did_log_ctr": y_did[d_i],
                        "did_odd_lot_share": 0.0,
                    })
            res = evaluate_daily_series(pd.DataFrame(rows), alpha=alpha)
            tgt = null_hits if mode == "null" else alt_hits
            tgt["P1"] += int(res["H3_P1_Pooled_CTR_FeeSlope"]["pass"])
            tgt["P2"] += int(res["H3_P2_Pooled_OddLot_FeeSlope"]["pass"])
            tgt["P3"] += int(res["H3_P3_DiD_TightVsWideSpread_CTR"]["pass"])

    report = {
        "n_reps": n_reps,
        "alpha": alpha,
        "null_fpr": {k: round(v / n_reps, 4) for k, v in null_hits.items()},
        "alt_power": {k: round(v / n_reps, 4) for k, v in alt_hits.items()},
    }
    report["gate_pass"] = bool(
        all(v <= 0.15 for v in report["null_fpr"].values())
        and all(v >= 0.90 for v in report["alt_power"].values())
    )
    return report


def download_sec_zip(url: str, dest: pathlib.Path) -> pathlib.Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists() and dest.stat().st_size > 100000:
        return dest
    # Use curl with compliant SEC User-Agent (handles SEC chunked encoding reliably)
    res = subprocess.run(
        ["curl", "-sSL", "--fail", "-A", USER_AGENT, "--max-time", "180", "-o", str(dest), url],
        capture_output=True, text=True
    )
    if res.returncode != 0 or not dest.exists() or dest.stat().st_size < 100000:
        # Fallback to urllib
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        with urllib.request.urlopen(req, timeout=180) as r, open(dest, "wb") as f:
            f.write(r.read())
    return dest


def load_midas_zip(zip_path: pathlib.Path) -> pd.DataFrame:
    with zipfile.ZipFile(zip_path) as zf:
        csv_names = [n for n in zf.namelist() if n.lower().endswith(".csv")]
        if not csv_names:
            raise RuntimeError(f"No CSV inside {zip_path}")
        with zf.open(csv_names[0]) as f:
            df = pd.read_csv(
                f,
                usecols=[
                    "Date", "Security", "Ticker", "McapRank", "PriceRank",
                    "Cancels", "LitTrades", "OddLots", "TradesForOddLots",
                    "Hidden", "TradesForHidden"
                ],
                low_memory=False,
            )
    df = df[df["Security"] == "Stock"].copy()
    df["Date"] = pd.to_datetime(df["Date"].astype(str), format="%Y%m%d", errors="coerce")
    df = df.dropna(subset=["Date", "Ticker", "Cancels", "LitTrades", "OddLots", "TradesForOddLots"])
    df = df[df["TradesForOddLots"] > 0].copy()
    df["log_ctr"] = np.log((df["Cancels"].astype(float) + 1.0) / (df["LitTrades"].astype(float) + 1.0))
    df["odd_lot_share"] = df["OddLots"].astype(float) / df["TradesForOddLots"].astype(float)
    df["PriceRank"] = pd.to_numeric(df["PriceRank"], errors="coerce")
    return df


def build_event_daily_panel(df: pd.DataFrame, event_id: int, eff_date_str: str, fee_pre: float, fee_post: float, half_win: int = 15) -> Tuple[pd.DataFrame, Dict]:
    eff_dt = pd.Timestamp(eff_date_str)
    all_dates = sorted(df["Date"].unique())
    pre_dates = [d for d in all_dates if d < eff_dt][-half_win:]
    post_dates = [d for d in all_dates if d >= eff_dt][:half_win]
    win_dates = set(pre_dates + post_dates)
    sub = df[df["Date"].isin(win_dates)].copy()
    sub["post"] = (sub["Date"] >= eff_dt).astype(int)

    # Filter to balanced liquid stocks (>=10 pre days, >=10 post days, mean LitTrades >= 100)
    pre_cnt = sub[sub["post"] == 0].groupby("Ticker")["Date"].nunique()
    post_cnt = sub[sub["post"] == 1].groupby("Ticker")["Date"].nunique()
    mean_lt = sub.groupby("Ticker")["LitTrades"].mean()
    good_tickers = set(pre_cnt[pre_cnt >= 10].index) & set(post_cnt[post_cnt >= 10].index) & set(mean_lt[mean_lt >= 100].index)
    sub = sub[sub["Ticker"].isin(good_tickers)].copy()

    # Freeze each stock's PriceRank to its pre-event median so group membership cannot shift post-event
    pre_rank = sub[sub["post"] == 0].groupby("Ticker")["PriceRank"].median()
    sub["pre_price_rank"] = sub["Ticker"].map(pre_rank)

    rows = []
    for d in sorted(sub["Date"].unique()):
        day = sub[sub["Date"] == d]
        hi = day[day["pre_price_rank"] >= 8.0]
        lo = day[day["pre_price_rank"] <= 3.0]
        is_post = int(d >= eff_dt)
        rows.append({
            "date": d.strftime("%Y-%m-%d"),
            "event_id": event_id,
            "post": is_post,
            "fee_rate": fee_post if is_post else fee_pre,
            "n_stocks": int(len(day)),
            "mean_log_ctr": float(day["log_ctr"].mean()),
            "mean_odd_lot_share": float(day["odd_lot_share"].mean()),
            "hi_log_ctr": float(hi["log_ctr"].mean()),
            "lo_log_ctr": float(lo["log_ctr"].mean()),
            "did_log_ctr": float(hi["log_ctr"].mean() - lo["log_ctr"].mean()),
            "did_odd_lot_share": float(hi["odd_lot_share"].mean() - lo["odd_lot_share"].mean()),
        })
    meta = {
        "event_id": event_id,
        "effective_date": eff_date_str,
        "n_qualifying_stocks": int(len(good_tickers)),
        "pre_start": str(pre_dates[0].date()) if pre_dates else None,
        "pre_end": str(pre_dates[-1].date()) if pre_dates else None,
        "post_start": str(post_dates[0].date()) if post_dates else None,
        "post_end": str(post_dates[-1].date()) if post_dates else None,
    }
    return pd.DataFrame(rows), meta


def run_preregistered_h3(base_dir: pathlib.Path, allow_unlock: bool = False) -> Dict:
    spec_path = base_dir / "H3_spec.json"
    unlock_path = base_dir / "H3_unlock.json"
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    unlock = json.loads(unlock_path.read_text(encoding="utf-8"))

    actual_sha = sha256_file(spec_path)
    if actual_sha != unlock["spec_sha256"]:
        raise RuntimeError(f"Spec SHA-256 mismatch! Expected {unlock['spec_sha256']}, got {actual_sha}")
    if unlock["opens"] >= unlock["max_opens"]:
        raise RuntimeError(f"H3_unlock.json already LOCKED (opens={unlock['opens']}). Do not re-run.")
    if not allow_unlock:
        raise RuntimeError("Set allow_unlock=True explicitly to consume the single pre-registered open.")

    sim_report = run_h3_simulation_gate()
    if not sim_report["gate_pass"]:
        raise RuntimeError(f"Simulation gate failed: {sim_report}")

    raw_dir = base_dir / "data_raw_h3"
    manifest = []
    zips = {}
    for key, url in spec["source_urls"].items():
        print(f"Downloading SEC MIDAS {key}...", flush=True)
        zp = download_sec_zip(url, raw_dir / f"individual_security_{key}.zip")
        zips[key] = zp
        manifest.append({"quarter": key, "url": url, "bytes": zp.stat().st_size, "sha256": sha256_file(zp)})

    print("Parsing 2025 Q2 (Event 1: May 14, 2025 cut)...", flush=True)
    df_25q2 = load_midas_zip(zips["2025_q2"])
    ev1 = spec["events"]["event1_cut"]
    daily1, meta1 = build_event_daily_panel(
        df_25q2, 1, ev1["effective_date"], ev1["fee_before_per_million"], ev1["fee_after_per_million"], ev1["window_trading_days_each_side"]
    )
    del df_25q2

    print("Parsing 2026 Q1 + Q2 (Event 2: April 6, 2026 hike)...", flush=True)
    df_26 = pd.concat([load_midas_zip(zips["2026_q1"]), load_midas_zip(zips["2026_q2"])], ignore_index=True)
    ev2 = spec["events"]["event2_hike"]
    daily2, meta2 = build_event_daily_panel(
        df_26, 2, ev2["effective_date"], ev2["fee_before_per_million"], ev2["fee_after_per_million"], ev2["window_trading_days_each_side"]
    )
    del df_26

    daily_all = pd.concat([daily1, daily2], ignore_index=True)
    daily_all.to_csv(base_dir / "H3_daily_panel.csv", index=False)

    eval_res = evaluate_daily_series(daily_all, alpha=spec["multiple_testing"]["alpha"])

    results = {
        "experiment_id": spec["experiment_id"],
        "spec_sha256": actual_sha,
        "executed_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "simulation_gate": sim_report,
        "manifest": manifest,
        "event_metadata": {"event1_cut": meta1, "event2_hike": meta2},
        "results": eval_res,
    }
    (base_dir / "H3_results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")

    unlock["opens"] = int(unlock["opens"]) + 1
    unlock["locked_at_utc"] = results["executed_at_utc"]
    unlock_path.write_text(json.dumps(unlock, indent=2), encoding="utf-8")

    if eval_res.get("ok"):
        p1 = eval_res["H3_P1_Pooled_CTR_FeeSlope"]
        p2 = eval_res["H3_P2_Pooled_OddLot_FeeSlope"]
        p3 = eval_res["H3_P3_DiD_TightVsWideSpread_CTR"]
        tex = (
            "% Auto-generated by H3_sec31_midas.py (single-open pre-registered run)\n"
            f"\\newcommand{{\\HThreeStocksEvOne}}{{{meta1['n_qualifying_stocks']:,}}}\n"
            f"\\newcommand{{\\HThreeStocksEvTwo}}{{{meta2['n_qualifying_stocks']:,}}}\n"
            f"\\newcommand{{\\HThreePOneBeta}}{{{p1['pooled_beta_per_10usdM']:.4f}}}\n"
            f"\\newcommand{{\\HThreePOneT}}{{{p1['pooled_hac_t']:.2f}}}\n"
            f"\\newcommand{{\\HThreePOnePHolm}}{{{p1['p_holm']:.2e}}}\n"
            f"\\newcommand{{\\HThreePTwoBeta}}{{{p2['pooled_beta_per_10usdM']:.4f}}}\n"
            f"\\newcommand{{\\HThreePTwoT}}{{{p2['pooled_hac_t']:.2f}}}\n"
            f"\\newcommand{{\\HThreePTwoPHolm}}{{{p2['p_holm']:.2e}}}\n"
            f"\\newcommand{{\\HThreePThreeBeta}}{{{p3['pooled_beta_per_10usdM']:.4f}}}\n"
            f"\\newcommand{{\\HThreePThreeT}}{{{p3['pooled_hac_t']:.2f}}}\n"
            f"\\newcommand{{\\HThreePThreePHolm}}{{{p3['p_holm']:.2e}}}\n"
        )
        (base_dir / "H3_numbers.tex").write_text(tex, encoding="utf-8")

    return results


if __name__ == "__main__":
    rep = run_h3_simulation_gate()
    print(json.dumps(rep, indent=2))
    assert rep["gate_pass"], "H3 simulation gate failed!"
    print("H3 SIMULATION GATE PASSED.")
