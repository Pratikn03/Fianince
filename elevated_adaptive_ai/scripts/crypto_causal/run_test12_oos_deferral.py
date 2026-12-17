#!/usr/bin/env python3
"""
Test 12: Real-Data Out-of-Sample Deferral Backtest (2010-2019 Train -> 2020-2026 Test).

Applies the exact decision-theoretic deferral framework and loss function from
`sim_nonoracle_deferral.py` to real ProShares daily NAV level errors x_{i,t}
(SSO, SDS, TQQQ, SQQQ; SPXL excluded due to Direxion HTTP 403 / no historical NAV CSV):
  L(theta; S, a, c) = (1 - theta) * (S - a) + BREACH * 1{a + theta*(S - a) > c} + DELAY * 1{defer}
  with BREACH = 0.25, DELAY = 0.01.

Split:
  - Train: 2010-02-23 to 2019-12-31 (calibration of tau_hat, band_known_hat, band_fitted_hat)
  - Test OOS: 2020-01-01 to 2026-12-16 (full OOS, plus 2020 COVID shock and 2022 vol regime)

Evaluates under:
  1. Literal paper ceilings (0.49, 0.51, 0.53) from `sim_nonoracle_deferral.py`.
  2. Data-calibrated ceilings (25th, 50th, 75th percentiles of 0.5*(S + a) in 2010-2019 train)
     so the policy ceilings straddle the empirical persistence distribution of daily NAV errors.

Uses PyTorch MPS (float32) for B=1,000 date-block bootstrap SEs of paired loss differences
with CPU float64 parity verification.

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_test12_oos_deferral.json
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np
import pandas as pd
import torch

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))

import test2_daily_nav_premiums as t2  # noqa: E402
import sim_nonoracle_deferral as sim_def  # noqa: E402

OUT_JSON = Path(__file__).resolve().parent / "results_test12_oos_deferral.json"
WINDOW_DAYS = 60
STRIDE_DAYS = 5
BOOT_REPS = 1000
BOOT_SEED = 20261217


def ar1_slope(x: np.ndarray) -> float:
    """OLS AR(1) slope on a 1D array."""
    if len(x) < 10:
        return float("nan")
    xl = x[:-1]
    xn = x[1:]
    v = np.var(xl, ddof=1)
    if v <= 1e-12:
        return 0.0
    return float(np.cov(xl, xn, ddof=1)[0, 1] / v)


def build_real_episodes(panel: pd.DataFrame) -> pd.DataFrame:
    """
    Construct rolling non-overlapping-target episodes per ETF:
      - Trailing window [t - WINDOW_DAYS, t): gives S12 = max(0, ar1_trail)
      - Forward window [t, t + WINDOW_DAYS): gives realized S = max(0, ar1_fwd)
      - Expanding baseline persistence up to t: a_fitted = max(0, ar1_expanding)
      - Oracle/regime baseline persistence: a_known = max(0, ar1_regime_etf)
    """
    episodes = []
    for tk, grp in panel.groupby("ticker"):
        g = grp.sort_values("Date").reset_index(drop=True)
        dates = g["Date"].to_numpy()
        x_vals = g["x"].to_numpy(dtype=float)

        # Regime-level oracle `a` per ETF (pre-2020 vs post-2020, clipped at 0)
        pre_mask = g["Date"] < pd.Timestamp("2020-01-01")
        post_mask = g["Date"] >= pd.Timestamp("2020-01-01")
        a_pre = max(0.0, ar1_slope(x_vals[pre_mask]))
        a_post = max(0.0, ar1_slope(x_vals[post_mask]))

        for idx in range(WINDOW_DAYS, len(g) - WINDOW_DAYS + 1, STRIDE_DAYS):
            dt = pd.Timestamp(dates[idx])
            dt_end_fwd = pd.Timestamp(dates[idx + WINDOW_DAYS - 1])
            trail_x = x_vals[idx - WINDOW_DAYS : idx]
            fwd_x = x_vals[idx : idx + WINDOW_DAYS]
            exp_x = x_vals[:idx]

            rho_trail = ar1_slope(trail_x)
            rho_fwd = ar1_slope(fwd_x)
            rho_exp = ar1_slope(exp_x)

            S12 = max(0.0, rho_trail)
            S_realized = max(0.0, rho_fwd)
            a_known = a_pre if dt < pd.Timestamp("2020-01-01") else a_post
            a_fitted = max(0.0, rho_exp)

            episodes.append({
                "ticker": tk,
                "date": dt,
                "date_fwd_end": dt_end_fwd,
                "S": float(S_realized),
                "S12": float(S12),
                "a_known": float(a_known),
                "a_fitted": float(a_fitted),
                "raw_rho_trail": float(rho_trail),
                "raw_rho_fwd": float(rho_fwd),
            })

    return pd.DataFrame(episodes).sort_values(["date", "ticker"]).reset_index(drop=True)


def eval_rule_across_ceilings(
    est: np.ndarray,
    S: np.ndarray,
    a: np.ndarray,
    ceilings: tuple[float, ...],
    band: float,
    pay_delay: bool = True,
) -> dict:
    """Evaluate screened deferral rule across a tuple of ceilings."""
    per_c_losses = []
    per_c_defer = []
    per_c_half = []
    per_c_third = []
    tol = 8.0 * np.finfo(float).eps * max(1.0, float(np.max(np.abs(ceilings))), abs(band))
    valid = np.isfinite(est)
    for c in ceilings:
        half = valid & (est < c - band - tol)
        third = valid & (est > c + band + tol)
        defer = ~(half | third)
        theta = np.where(half, 0.5, 1.0 / 3.0)
        losses = sim_def.eval_loss_for_theta(theta, S, a, c) + (sim_def.DELAY * defer if pay_delay else 0.0)
        per_c_losses.append(losses)
        per_c_defer.append(defer.astype(float))
        per_c_half.append(half.astype(float))
        per_c_third.append(third.astype(float))

    avg_loss_draw = np.mean(np.column_stack(per_c_losses), axis=1)
    return {
        "by_ceiling": {f"{c:.4f}": float(np.mean(l)) for c, l in zip(ceilings, per_c_losses)},
        "mean_loss": float(np.mean(avg_loss_draw)),
        "se_loss": float(np.std(avg_loss_draw, ddof=1) / math.sqrt(len(avg_loss_draw))),
        "defer_rate": float(np.mean(per_c_defer)),
        "half_rate": float(np.mean(per_c_half)),
        "third_rate": float(np.mean(per_c_third)),
        "per_draw": avg_loss_draw,
    }


def eval_ceiling_only_across(
    tau: float,
    S: np.ndarray,
    a: np.ndarray,
    ceilings: tuple[float, ...],
) -> dict:
    per_c_losses = []
    per_c_half = []
    for c in ceilings:
        theta = (1.0 / 3.0) if c < tau else 0.5
        losses = sim_def.eval_loss_for_theta(np.full_like(S, theta), S, a, c)
        per_c_losses.append(losses)
        per_c_half.append(1.0 if theta == 0.5 else 0.0)
    avg_loss_draw = np.mean(np.column_stack(per_c_losses), axis=1)
    return {
        "by_ceiling": {f"{c:.4f}": float(np.mean(l)) for c, l in zip(ceilings, per_c_losses)},
        "mean_loss": float(np.mean(avg_loss_draw)),
        "se_loss": float(np.std(avg_loss_draw, ddof=1) / math.sqrt(len(avg_loss_draw))),
        "defer_rate": 0.0,
        "half_rate": float(np.mean(per_c_half)),
        "third_rate": float(1.0 - np.mean(per_c_half)),
        "per_draw": avg_loss_draw,
    }


def eval_fixed_theta_across(
    theta: float,
    S: np.ndarray,
    a: np.ndarray,
    ceilings: tuple[float, ...],
) -> dict:
    per_c_losses = [sim_def.eval_loss_for_theta(np.full_like(S, theta), S, a, c) for c in ceilings]
    avg_loss_draw = np.mean(np.column_stack(per_c_losses), axis=1)
    return {
        "by_ceiling": {f"{c:.4f}": float(np.mean(l)) for c, l in zip(ceilings, per_c_losses)},
        "mean_loss": float(np.mean(avg_loss_draw)),
        "se_loss": float(np.std(avg_loss_draw, ddof=1) / math.sqrt(len(avg_loss_draw))),
        "defer_rate": 0.0,
        "half_rate": 1.0 if theta == 0.5 else 0.0,
        "third_rate": 1.0 if abs(theta - 1.0 / 3.0) < 1e-9 else 0.0,
        "per_draw": avg_loss_draw,
    }


def mps_paired_diff_bootstrap(
    dates: np.ndarray,
    diff_vec: np.ndarray,
    B: int = BOOT_REPS,
    seed: int = BOOT_SEED,
) -> dict:
    """Date-clustered bootstrap of paired loss difference on PyTorch MPS (float32) with CPU float64 parity."""
    _, date_idx = np.unique(dates, return_inverse=True)
    n_dates = int(date_idx.max()) + 1
    S_d = np.bincount(date_idx, weights=diff_vec, minlength=n_dates).astype(np.float64)
    S_n = np.bincount(date_idx, minlength=n_dates).astype(np.float64)

    rng = np.random.default_rng(seed)
    draws = rng.integers(0, n_dates, size=(B, n_dates), dtype=np.int64)

    means_cpu = S_d[draws].sum(axis=1) / S_n[draws].sum(axis=1)

    device = torch.device("mps")
    draws_t = torch.from_numpy(draws).to(device)
    t_Sd = torch.tensor(S_d, dtype=torch.float32, device=device)
    t_Sn = torch.tensor(S_n, dtype=torch.float32, device=device)
    means_mps = (t_Sd[draws_t].sum(dim=1) / t_Sn[draws_t].sum(dim=1)).cpu().numpy()

    max_diff = float(np.max(np.abs(means_cpu - means_mps)))
    obs_mean = float(np.mean(diff_vec))
    se_boot = float(np.std(means_cpu, ddof=1))
    t_stat = obs_mean / se_boot if se_boot > 0 else 0.0
    p_two = float(2.0 * min(np.mean(means_cpu <= 0.0), np.mean(means_cpu >= 0.0)))

    return {
        "mean_diff": obs_mean,
        "boot_se": se_boot,
        "t_stat": float(t_stat),
        "p_boot_two_sided": p_two,
        "ci95": [float(np.quantile(means_cpu, 0.025)), float(np.quantile(means_cpu, 0.975))],
        "mps_vs_cpu_max_abs_diff": max_diff,
        "parity_ok_lt_1e4": bool(max_diff < 1e-4),
    }


def run_benchmark(
    train_df: pd.DataFrame,
    splits: dict[str, pd.DataFrame],
    ceilings: tuple[float, ...],
    label: str,
) -> dict:
    """Calibrate on train_df (2010-2019) and evaluate OOS on all test splits."""
    S_tr = train_df["S"].to_numpy()
    a_tr = train_df["a_known"].to_numpy()
    ek_tr = 0.5 * (train_df["S12"].to_numpy() + train_df["a_known"].to_numpy())
    ef_tr = 0.5 * (train_df["S12"].to_numpy() + train_df["a_fitted"].to_numpy())

    c_min, c_max = min(ceilings), max(ceilings)
    tau_grid = np.linspace(c_min - 0.04, c_max + 0.04, 101)
    best_tau, best_tau_loss = float(tau_grid[0]), 1e9
    for tau in tau_grid:
        m = eval_ceiling_only_across(float(tau), S_tr, a_tr, ceilings)["mean_loss"]
        if m < best_tau_loss:
            best_tau_loss, best_tau = m, float(tau)

    band_grid = [0.0, 0.002, 0.005, 0.01, 0.015, 0.02, 0.03, 0.04]
    best_bk, best_bk_loss = 0.02, 1e9
    best_bf, best_bf_loss = 0.02, 1e9
    for b in band_grid:
        mk = eval_rule_across_ceilings(ek_tr, S_tr, a_tr, ceilings, b, True)["mean_loss"]
        mf = eval_rule_across_ceilings(ef_tr, S_tr, a_tr, ceilings, b, True)["mean_loss"]
        if mk < best_bk_loss:
            best_bk_loss, best_bk = mk, float(b)
        if mf < best_bf_loss:
            best_bf_loss, best_bf = mf, float(b)

    out_splits = {}
    for sname, sdf in splits.items():
        S = sdf["S"].to_numpy()
        a = sdf["a_known"].to_numpy()
        ek = 0.5 * (sdf["S12"].to_numpy() + sdf["a_known"].to_numpy())
        ef = 0.5 * (sdf["S12"].to_numpy() + sdf["a_fitted"].to_numpy())
        dates = sdf["date"].to_numpy()

        rules = {
            "always_half": eval_fixed_theta_across(0.5, S, a, ceilings),
            "always_third": eval_fixed_theta_across(1.0 / 3.0, S, a, ceilings),
            "ceiling_calibrated": eval_ceiling_only_across(best_tau, S, a, ceilings),
            "known_a_band002": eval_rule_across_ceilings(ek, S, a, ceilings, 0.02, True),
            "known_a_calibrated": eval_rule_across_ceilings(ek, S, a, ceilings, best_bk, True),
            "fitted_a_band002": eval_rule_across_ceilings(ef, S, a, ceilings, 0.02, True),
            "fitted_a_calibrated": eval_rule_across_ceilings(ef, S, a, ceilings, best_bf, True),
        }

        diff_fitted_vs_ceil = rules["fitted_a_calibrated"]["per_draw"] - rules["ceiling_calibrated"]["per_draw"]
        diff_known_vs_ceil = rules["known_a_calibrated"]["per_draw"] - rules["ceiling_calibrated"]["per_draw"]

        boot_fitted = mps_paired_diff_bootstrap(dates, diff_fitted_vs_ceil)
        boot_known = mps_paired_diff_bootstrap(dates, diff_known_vs_ceil)

        clean_rules = {}
        for rk, rv in rules.items():
            clean_rules[rk] = {k: v for k, v in rv.items() if k != "per_draw"}

        out_splits[sname] = {
            "n_episodes": int(len(sdf)),
            "n_dates": int(sdf["date"].nunique()),
            "mean_S_realized": float(np.mean(S)),
            "mean_S12_trail": float(np.mean(sdf["S12"])),
            "mean_a_known": float(np.mean(a)),
            "mean_a_fitted": float(np.mean(sdf["a_fitted"])),
            "rules": clean_rules,
            "paired_fitted_cal_minus_ceil_cal": boot_fitted,
            "paired_known_cal_minus_ceil_cal": boot_known,
            "fitted_beats_ceiling_only": bool(boot_fitted["mean_diff"] < 0.0),
        }

    return {
        "regime_label": label,
        "ceilings": [float(c) for c in ceilings],
        "calibration_2010_2019": {
            "train_n_episodes": int(len(train_df)),
            "tau_hat": best_tau,
            "train_loss_ceiling_cal": float(best_tau_loss),
            "band_known_hat": best_bk,
            "train_loss_known_cal": float(best_bk_loss),
            "band_fitted_hat": best_bf,
            "train_loss_fitted_cal": float(best_bf_loss),
        },
        "splits": out_splits,
    }


def main() -> None:
    mps_avail = torch.backends.mps.is_available()
    print(f"PyTorch {torch.__version__} | MPS available: {mps_avail}")
    if not mps_avail:
        raise RuntimeError("MPS GPU is required for Test 12.")

    t2.ensure_proshares_nav_csv()
    panel = t2.build_panel()
    ep_df = build_real_episodes(panel)

    # Strict non-overlapping train/test split
    train_df = ep_df[ep_df["date_fwd_end"] <= pd.Timestamp("2019-12-31")].copy()
    test_oos = ep_df[ep_df["date"] >= pd.Timestamp("2020-01-01")].copy()
    test_covid = ep_df[
        (ep_df["date"] >= pd.Timestamp("2020-02-01")) & (ep_df["date"] <= pd.Timestamp("2020-06-30"))
    ].copy()
    test_2022 = ep_df[
        (ep_df["date"] >= pd.Timestamp("2022-01-01")) & (ep_df["date"] <= pd.Timestamp("2022-12-31"))
    ].copy()

    splits = {
        "oos_2020_2026": test_oos,
        "covid_2020_shock": test_covid,
        "vol_2022_regime": test_2022,
    }

    # 1. Literal paper ceilings (0.49, 0.51, 0.53)
    res_literal = run_benchmark(
        train_df,
        splits,
        sim_def.CEILINGS,
        "Literal sim_nonoracle_deferral.py ceilings (0.49, 0.51, 0.53)",
    )

    # 2. Data-calibrated ceilings from 2010-2019 training quantiles (p25, p50, p75 of 0.5*(S + a_known))
    tr_mid = 0.5 * (train_df["S"].to_numpy() + train_df["a_known"].to_numpy())
    q25, q50, q75 = np.quantile(tr_mid, [0.25, 0.50, 0.75])
    cal_ceilings = (round(float(q25), 4), round(float(q50), 4), round(float(q75), 4))
    res_calibrated = run_benchmark(
        train_df,
        splits,
        cal_ceilings,
        "Train-calibrated (2010-2019) quantile ceilings (p25, p50, p75 of 0.5*(S+a))",
    )

    out = {
        "test": "Test 12: Real-Data Out-of-Sample Deferral Backtest (2010-2019 Train -> 2020-2026 Test)",
        "mps_available": mps_avail,
        "data_note": (
            "ProShares daily NAV level errors (SSO, SDS, TQQQ, SQQQ; 2010-02-23 to 2026-12-16). "
            "SPXL (Direxion) excluded due to HTTP 403 / no historical NAV CSV (matching test2_daily_nav_premiums.py)."
        ),
        "episode_params": {
            "window_days": WINDOW_DAYS,
            "stride_days": STRIDE_DAYS,
            "train_episodes": int(len(train_df)),
            "oos_2020_2026_episodes": int(len(test_oos)),
            "covid_2020_episodes": int(len(test_covid)),
            "vol_2022_episodes": int(len(test_2022)),
        },
        "literal_paper_ceilings": res_literal,
        "train_calibrated_ceilings": res_calibrated,
    }

    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"Saved Test 12 results to {OUT_JSON}")

    for bname, bres in [("LITERAL CEILINGS (0.49, 0.51, 0.53)", res_literal),
                        (f"TRAIN-CALIBRATED CEILINGS {cal_ceilings}", res_calibrated)]:
        print(f"\n=== {bname} ===")
        cal = bres["calibration_2010_2019"]
        print(f"  Train (N={cal['train_n_episodes']}): tau_hat={cal['tau_hat']:.4f}, "
              f"band_known={cal['band_known_hat']:.3f}, band_fitted={cal['band_fitted_hat']:.3f}")
        for sname, sv in bres["splits"].items():
            print(f"  Split {sname} (N={sv['n_episodes']}, mean_S={sv['mean_S_realized']:.4f}):")
            for rk in ["always_half", "always_third", "ceiling_calibrated", "known_a_calibrated", "fitted_a_calibrated"]:
                rv = sv["rules"][rk]
                print(f"    {rk:20s}: loss={rv['mean_loss']:.5f} (SE={rv['se_loss']:.5f}), "
                      f"defer={rv['defer_rate']*100:5.1f}%, half={rv['half_rate']*100:5.1f}%, third={rv['third_rate']*100:5.1f}%")
            pf = sv["paired_fitted_cal_minus_ceil_cal"]
            print(f"    Paired Fitted - Ceil: {pf['mean_diff']:+.5f} (boot SE={pf['boot_se']:.5f}, "
                  f"p={pf['p_boot_two_sided']:.4f}, MPS_diff={pf['mps_vs_cpu_max_abs_diff']:.2e}, "
                  f"beats_ceil={sv['fitted_beats_ceiling_only']})")


if __name__ == "__main__":
    main()
