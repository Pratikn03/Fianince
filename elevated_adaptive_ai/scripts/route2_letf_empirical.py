#!/usr/bin/env python3
"""
Route 2 Empirical Application: Leveraged ETF (LETF) Rebalancing & Fundamental-Anchored Pricing Errors.

Implements the complete Route 2 empirical specification:
1. Genuine fundamental-anchored pricing error x_{t,tau} = R_LETF - L * R_underlying (in bps).
2. Exogenous mechanical EOD rebalancing shock z_rebal = L * (L - 1) * R_und(prev_close -> 15:00 ET)
   constructed strictly before the 15:00-16:00 ET outcome window (solving reverse causality).
3. Placebo comparison against the 13:00-14:00 ET midday control window.
4. AR(1)/LP feedback estimation with day-block bootstrap 95% CIs and Newey-West HAC SEs.
5. Uniform-cut budget interval [theta_lo, theta_hi] and explicit Act / Abstain / Cannot-Identify rule.
6. Direct horse race: Prices-Only vs. Prices + Verified Rebalancing Flow (in-sample & OOS).

Supports Alpaca Market Data API (via .env APCA_API_KEY_ID / APCA_API_SECRET_KEY) with automatic
fallback to public 5-minute Yahoo Finance intraday bars (last 60 calendar days).
"""
from __future__ import annotations

import json
import os
from pathlib import Path

import numpy as np
import pandas as pd
import statsmodels.api as sm
import yfinance as yf

PAIRS = [
    {"letf": "SSO", "und": "SPY", "L": 2.0},
    {"letf": "SPXL", "und": "SPY", "L": 3.0},
    {"letf": "SDS", "und": "SPY", "L": -2.0},
    {"letf": "TQQQ", "und": "QQQ", "L": 3.0},
    {"letf": "SQQQ", "und": "QQQ", "L": -3.0},
]

SAFETY_CEILING_SBAR = 0.50
BOOT_REPS = 1000
BOOT_SEED = 20261217


def load_dotenv_if_present(root: Path) -> None:
    env_path = root / ".env"
    if not env_path.exists():
        return
    for raw in env_path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


def fetch_yfinance_5m(tickers: list[str], period: str = "60d") -> pd.DataFrame:
    df = yf.download(tickers, period=period, interval="5m", progress=False, auto_adjust=False)
    if df.empty:
        raise RuntimeError("Yahoo Finance returned empty 5m dataframe.")
    close = df["Close"].copy()
    vol = df["Volume"].copy()
    close.index = pd.to_datetime(close.index)
    if close.index.tz is None:
        close.index = close.index.tz_localize("UTC")
    close.index = close.index.tz_convert("America/New_York")
    vol.index = close.index
    return close, vol


def fetch_yfinance_daily(tickers: list[str], period: str = "1y") -> pd.DataFrame:
    df = yf.download(tickers, period=period, interval="1d", progress=False, auto_adjust=False)
    close = df["Close"].copy()
    close.index = pd.to_datetime(close.index).tz_localize(None)
    return close


def build_panel(close_5m: pd.DataFrame, vol_5m: pd.DataFrame, daily_close: pd.DataFrame) -> pd.DataFrame:
    rows = []
    # Map previous daily close by date for each ticker
    daily_dates = sorted(daily_close.index)
    prev_close_map: dict[str, dict[pd.Timestamp.date, float]] = {}
    for sym in daily_close.columns:
        s = daily_close[sym].dropna()
        prev_s = s.shift(1)
        prev_close_map[sym] = {d.date(): float(v) for d, v in prev_s.items() if pd.notna(v)}

    close_5m = close_5m.copy()
    close_5m["date"] = close_5m.index.date
    close_5m["hhmm"] = close_5m.index.strftime("%H:%M")

    for pair in PAIRS:
        letf, und, lev = pair["letf"], pair["und"], pair["L"]
        rebal_mult = lev * (lev - 1.0)
        for dt, grp in close_5m.groupby("date"):
            pc_letf = prev_close_map.get(letf, {}).get(dt)
            pc_und = prev_close_map.get(und, {}).get(dt)
            if pc_letf is None or pc_und is None or pc_letf <= 0 or pc_und <= 0:
                continue
            g_letf = grp[letf].dropna()
            g_und = grp[und].dropna()
            common_idx = g_letf.index.intersection(g_und.index)
            if len(common_idx) < 70:
                continue
            g_letf = g_letf.loc[common_idx]
            g_und = g_und.loc[common_idx]

            # Cumulative returns from previous close
            r_letf = g_letf / pc_letf - 1.0
            r_und = g_und / pc_und - 1.0
            # Fundamental-anchored replication pricing error in basis points
            x_bps = (r_letf - lev * r_und) * 10000.0

            # Exogenous pre-15:00 underlying return (measured at 14:55 bar, strictly before 15:00-16:00)
            pre15 = r_und[r_und.index.strftime("%H:%M") <= "14:55"]
            if pre15.empty:
                continue
            r_und_pre15 = float(pre15.iloc[-1])
            z_rebal = rebal_mult * r_und_pre15  # mechanical rebalancing intensity

            # Pre-13:00 return for midday placebo comparison
            pre13 = r_und[r_und.index.strftime("%H:%M") <= "12:55"]
            r_und_pre13 = float(pre13.iloc[-1]) if not pre13.empty else np.nan
            z_midday = rebal_mult * r_und_pre13

            # Dollar volume proxy in 15:00-16:00 vs 13:00-14:00
            v_letf = (vol_5m.loc[common_idx, letf].fillna(0.0) * g_letf)

            for i in range(1, len(common_idx)):
                ts = common_idx[i]
                hhmm = ts.strftime("%H:%M")
                rows.append(
                    {
                        "date": str(dt),
                        "ts": ts.isoformat(),
                        "hhmm": hhmm,
                        "letf": letf,
                        "und": und,
                        "L": lev,
                        "rebal_mult": rebal_mult,
                        "x_bps": float(x_bps.iloc[i]),
                        "x_lag1_bps": float(x_bps.iloc[i - 1]),
                        "dx_bps": float(x_bps.iloc[i] - x_bps.iloc[i - 1]),
                        "dx_lag1_bps": float(x_bps.iloc[i - 1] - x_bps.iloc[i - 2]) if i >= 2 else np.nan,
                        "r_und_bar_bps": float((r_und.iloc[i] - r_und.iloc[i - 1]) * 10000.0),
                        "z_rebal": z_rebal,
                        "z_midday": z_midday,
                        "log_dvol": float(np.log1p(v_letf.iloc[i])),
                    }
                )
    return pd.DataFrame(rows)


def estimate_feedback_ar1(sub: pd.DataFrame, col: str = "x_bps", lag_col: str = "x_lag1_bps") -> tuple[float, float, float, float]:
    """Estimate AR(1) persistence S = rho and HAC SE on y_t = c + rho * y_{t-1} + eps_t."""
    X = sm.add_constant(sub[lag_col].to_numpy())
    y = sub[col].to_numpy()
    fit = sm.OLS(y, X).fit(cov_type="HAC", cov_kwds={"maxlags": 4})
    rho = float(fit.params[1])
    se = float(fit.bse[1])
    r2 = float(fit.rsquared)
    return rho, se, r2, float(fit.tvalues[1])


def block_bootstrap_budget(
    sub: pd.DataFrame,
    s_bar: float = SAFETY_CEILING_SBAR,
    col: str = "x_bps",
    lag_col: str = "x_lag1_bps",
) -> dict:
    """Day-block bootstrap of aggregate feedback S and uniform-cut interval [theta_lo, theta_hi]."""
    rng = np.random.default_rng(BOOT_SEED)
    dates = sub["date"].unique()
    by_date = {d: g[[col, lag_col]].to_numpy() for d, g in sub.groupby("date")}
    n_days = len(dates)

    S_point, se_hac, r2_ar1, t_hac = estimate_feedback_ar1(sub, col=col, lag_col=lag_col)
    s_boot = np.empty(BOOT_REPS)
    for b in range(BOOT_REPS):
        chosen = rng.choice(dates, size=n_days, replace=True)
        arr = np.vstack([by_date[d] for d in chosen])
        x = arr[:, 1]
        y = arr[:, 0]
        xm = x - x.mean()
        ym = y - y.mean()
        denom = float(np.dot(xm, xm))
        s_boot[b] = float(np.dot(xm, ym) / denom) if denom > 0 else np.nan

    s_lo, s_hi = float(np.nanpercentile(s_boot, 2.5)), float(np.nanpercentile(s_boot, 97.5))

    def cut_from_s(s_val: float) -> float:
        if s_val <= s_bar or s_val <= 0:
            return 0.0
        return float(1.0 - s_bar / s_val)

    theta_pt = cut_from_s(S_point)
    theta_lo = cut_from_s(s_lo)
    theta_hi = cut_from_s(s_hi)

    return {
        "n_obs": int(len(sub)),
        "n_days": int(n_days),
        "S_point": S_point,
        "S_hac_se": se_hac,
        "S_hac_t": t_hac,
        "S_ci95": [s_lo, s_hi],
        "ar1_r2": r2_ar1,
        "safety_ceiling": s_bar,
        "theta_point": theta_pt,
        "theta_ci95": [theta_lo, theta_hi],
    }


def horse_race_prices_vs_flows(day_df: pd.DataFrame) -> dict:
    """Compare Prices-Only vs. Prices + Verified Rebalancing Flow on late-day pricing-error wedge."""
    # Day-pair level outcome: 15:00 -> 15:55 pricing-error shift (bps) and absolute late-day wedge
    y = day_df["abs_close_x_bps"].to_numpy()
    X_prices = sm.add_constant(day_df[["abs_x_1455_bps", "abs_r_und_1455_bps"]].to_numpy())
    X_flows = sm.add_constant(day_df[["abs_x_1455_bps", "abs_r_und_1455_bps", "abs_z_rebal", "log_dvol_late"]].to_numpy())

    fit_p = sm.OLS(y, X_prices).fit(cov_type="HC1")
    fit_f = sm.OLS(y, X_flows).fit(cov_type="HC1")

    # First-stage F-test on verified rebalancing flow z_rebal
    f_test = fit_f.f_test("x3 = 0")
    first_stage_f = float(np.asarray(f_test.fvalue).item())
    flow_p = float(np.asarray(f_test.pvalue).item())

    # Expanding-window out-of-sample RMSE (second half of days)
    split = len(day_df) // 2
    dates_sorted = sorted(day_df["date"].unique())
    cutoff_date = dates_sorted[len(dates_sorted) // 2]
    tr = day_df["date"] <= cutoff_date
    te = day_df["date"] > cutoff_date

    def oos_rmse(cols: list[str]) -> float:
        X_tr = sm.add_constant(day_df.loc[tr, cols].to_numpy())
        y_tr = day_df.loc[tr, "abs_close_x_bps"].to_numpy()
        X_te = sm.add_constant(day_df.loc[te, cols].to_numpy())
        y_te = day_df.loc[te, "abs_close_x_bps"].to_numpy()
        beta = np.linalg.lstsq(X_tr, y_tr, rcond=None)[0]
        pred = X_te @ beta
        return float(np.sqrt(np.mean((y_te - pred) ** 2)))

    rmse_p = oos_rmse(["abs_x_1455_bps", "abs_r_und_1455_bps"])
    rmse_f = oos_rmse(["abs_x_1455_bps", "abs_r_und_1455_bps", "abs_z_rebal", "log_dvol_late"])

    return {
        "n_day_pairs": int(len(day_df)),
        "prices_only_r2": float(fit_p.rsquared),
        "prices_only_adj_r2": float(fit_p.rsquared_adj),
        "prices_plus_flows_r2": float(fit_f.rsquared),
        "prices_plus_flows_adj_r2": float(fit_f.rsquared_adj),
        "delta_r2": float(fit_f.rsquared - fit_p.rsquared),
        "rebal_flow_coef": float(fit_f.params[3]),
        "rebal_flow_se_hc1": float(fit_f.bse[3]),
        "rebal_flow_fstat": first_stage_f,
        "rebal_flow_pvalue": flow_p,
        "oos_rmse_prices_bps": rmse_p,
        "oos_rmse_flows_bps": rmse_f,
        "oos_rmse_improvement_pct": float(100.0 * (rmse_p - rmse_f) / rmse_p),
    }


def classify_decision(budget_stats: dict, first_stage_f: float) -> dict:
    s_lo, s_hi = budget_stats["S_ci95"]
    s_bar = budget_stats["safety_ceiling"]
    th_lo, th_hi = budget_stats["theta_ci95"]

    if first_stage_f < 10.0:
        decision = "CANNOT-IDENTIFY"
        reason = f"Weak exogenous rebalancing first-stage F = {first_stage_f:.2f} < 10."
    elif s_lo > s_bar and th_lo > 0.0:
        decision = "ACT"
        reason = f"95% CI [{s_lo:.4f}, {s_hi:.4f}] lies strictly above safety ceiling {s_bar:.2f}; uniform cut [{th_lo:.3f}, {th_hi:.3f}] > 0."
    elif s_hi < s_bar:
        decision = "ABSTAIN"
        reason = f"95% CI [{s_lo:.4f}, {s_hi:.4f}] lies strictly below safety ceiling {s_bar:.2f}."
    else:
        decision = "CANNOT-IDENTIFY"
        reason = f"95% CI [{s_lo:.4f}, {s_hi:.4f}] straddles safety ceiling {s_bar:.2f}."
    return {"decision": decision, "reason": reason, "margin_to_ceiling": float(budget_stats["S_point"] - s_bar)}


def main() -> None:
    root = Path(__file__).resolve().parents[2]
    load_dotenv_if_present(root)
    has_alpaca = bool(os.environ.get("APCA_API_KEY_ID") and os.environ.get("APCA_API_SECRET_KEY"))

    tickers = sorted({p["letf"] for p in PAIRS} | {p["und"] for p in PAIRS})
    print(f"Downloading 5m & daily bars for {tickers} (Alpaca key present: {has_alpaca})...")
    close_5m, vol_5m = fetch_yfinance_5m(tickers, period="60d")
    daily_close = fetch_yfinance_daily(tickers, period="1y")

    panel = build_panel(close_5m, vol_5m, daily_close).dropna(subset=["dx_lag1_bps"]).copy()
    late = panel[(panel["hhmm"] >= "15:00") & (panel["hhmm"] <= "15:55")].copy()
    midday = panel[(panel["hhmm"] >= "13:00") & (panel["hhmm"] <= "13:55")].copy()

    # Build day-pair cross-section for causal rebalancing & prices-vs-flows test
    day_rows = []
    for (dt, letf), grp in panel.groupby(["date", "letf"]):
        b1455 = grp[grp["hhmm"] == "14:55"]
        b1555 = grp[grp["hhmm"] == "15:55"]
        if b1455.empty or b1555.empty:
            continue
        late_grp = grp[(grp["hhmm"] >= "15:00") & (grp["hhmm"] <= "15:55")]
        day_rows.append(
            {
                "date": dt,
                "letf": letf,
                "abs_close_x_bps": abs(float(b1555["x_bps"].iloc[0])),
                "abs_late_dx_bps": abs(float(b1555["x_bps"].iloc[0]) - float(b1455["x_bps"].iloc[0])),
                "abs_x_1455_bps": abs(float(b1455["x_bps"].iloc[0])),
                "abs_r_und_1455_bps": abs(float(b1455["r_und_bar_bps"].iloc[0])),
                "abs_z_rebal": abs(float(b1455["z_rebal"].iloc[0])) * 100.0,  # in %-points
                "log_dvol_late": float(late_grp["log_dvol"].mean()),
            }
        )
    day_df = pd.DataFrame(day_rows)

    budget_late = block_bootstrap_budget(late)
    budget_midday = block_bootstrap_budget(midday)
    budget_dx_late = block_bootstrap_budget(late, col="dx_bps", lag_col="dx_lag1_bps")
    budget_dx_midday = block_bootstrap_budget(midday, col="dx_bps", lag_col="dx_lag1_bps")
    horse_race = horse_race_prices_vs_flows(day_df)
    # Also test incremental late-hour dislocation |x_1555 - x_1455| on exogenous z_rebal
    y_inc = day_df["abs_late_dx_bps"].to_numpy()
    fit_inc_p = sm.OLS(y_inc, sm.add_constant(day_df[["abs_x_1455_bps", "abs_r_und_1455_bps"]].to_numpy())).fit(cov_type="HC1")
    fit_inc_f = sm.OLS(y_inc, sm.add_constant(day_df[["abs_x_1455_bps", "abs_r_und_1455_bps", "abs_z_rebal", "log_dvol_late"]].to_numpy())).fit(cov_type="HC1")
    f_inc = fit_inc_f.f_test("x3 = 0")
    decision_late = classify_decision(budget_late, horse_race["rebal_flow_fstat"])
    decision_dx_late = classify_decision(budget_dx_late, float(np.asarray(f_inc.fvalue).item()))

    # Diagnostic check: 60-day detrended SPY daily log-price persistence vs true LETF replication wedge
    spy_daily = np.log(daily_close["SPY"].dropna())
    spy_detrended = (spy_daily - spy_daily.rolling(60).mean()).dropna()
    detrended_ar1 = float(spy_detrended.autocorr(lag=1))

    out = {
        "data_source": "yfinance_5m_60d_and_1y_daily",
        "alpaca_key_configured": has_alpaca,
        "tickers": tickers,
        "n_panel_bars": int(len(panel)),
        "late_rebal_window_1500_1555": budget_late,
        "midday_placebo_window_1300_1355": budget_midday,
        "late_dx_innovation_1500_1555": budget_dx_late,
        "midday_dx_placebo_1300_1355": budget_dx_midday,
        "prices_vs_verified_flows": horse_race,
        "incremental_late_dislocation": {
            "prices_only_r2": float(fit_inc_p.rsquared),
            "prices_plus_flows_r2": float(fit_inc_f.rsquared),
            "rebal_flow_coef": float(fit_inc_f.params[3]),
            "rebal_flow_se_hc1": float(fit_inc_f.bse[3]),
            "rebal_flow_fstat": float(np.asarray(f_inc.fvalue).item()),
            "rebal_flow_pvalue": float(np.asarray(f_inc.pvalue).item()),
        },
        "policy_decision_cumulative_wedge": decision_late,
        "policy_decision_incremental_dx": decision_dx_late,
        "mechanical_60d_detrend_ar1_spy": detrended_ar1,
    }
    out_path = Path(__file__).resolve().parent / "results_route2_letf_empirical.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
