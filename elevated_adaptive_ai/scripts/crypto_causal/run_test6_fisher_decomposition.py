#!/usr/bin/env python3
"""
Test 6: Empirical Fisher-Loss Decomposition (Basis x_t vs Returns Delta p_t).

Decomposes the finite-sample Fisher information ratio I_x(a) / I_{Delta p}(a)
for AR(1) persistence `a` across:
  1. Real ProShares daily NAV premiums x_t (SSO L=2, SDS L=-2, TQQQ L=3, SQQQ L=-3)
     and underlying daily returns r_t (SPY, QQQ) from 2010-2026.
  2. Real 5-minute intraday causal basis x_t (SPY/ES=F, QQQ/NQ=F) vs returns dp_t.

Explicitly reports:
  - Basis Fisher information per obs: I_x(a) = 1 / (1 - a^2)
  - Exact Whittle (asymptotic) return Fisher info I_{Delta p, inf}(a) and ratio
  - Exact Toeplitz lag-L return Fisher info I_{Delta p, L}(a) and ratio for L in {8, 13, 20}
  - Explicit two-factor decomposition:
      * Variance masking: (sigma_F / sigma_e)^2
      * First-differencing attenuation: (1 - a)^2 / (2 * (1 - a)) = (1 - a) / 2
  - B=1,000 date-block bootstrap 95% CIs computed on PyTorch MPS (float32) with
    exact CPU float64 parity verification.

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_test6_fisher.json
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd
import torch
from scipy.linalg import toeplitz

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))

import test2_daily_nav_premiums as t2  # noqa: E402
import test4_causal_pilot_design as t4  # noqa: E402

OUT_JSON = Path(__file__).resolve().parent / "results_test6_fisher.json"
HORIZONS_L = [8, 13, 20]
BOOT_REPS = 1000
BOOT_SEED = 20261217


def fit_ar1(x: np.ndarray, x_lag: np.ndarray) -> tuple[float, float, float]:
    """Fit x_t = c + a * x_{t-1} + e_t by OLS; return (c, a, sigma_e)."""
    valid = np.isfinite(x) & np.isfinite(x_lag)
    xv = x[valid]
    xl = x_lag[valid]
    X = np.column_stack([np.ones(len(xl)), xl])
    beta, _, _, _ = np.linalg.lstsq(X, xv, rcond=None)
    resid = xv - X @ beta
    sigma_e = float(np.std(resid, ddof=2))
    return float(beta[0]), float(beta[1]), sigma_e


def whittle_fisher_dp(a: float, sigma_F: float, sigma_e: float, n_grid: int = 20001) -> float:
    """
    Exact asymptotic Gaussian (Whittle) Fisher information per observation
    for persistence `a` from first-differenced price returns Delta p_t = Delta F_t + Delta x_t:
      S_{Delta p}(w) = sigma_F^2 + 2(1 - cos w) * sigma_e^2 / (1 + a^2 - 2 a cos w).
    """
    if abs(a) >= 0.999999:
        a = np.sign(a) * 0.999999
    w = np.linspace(-np.pi, np.pi, n_grid)
    dw = w[1] - w[0]
    s_F2 = sigma_F ** 2
    s_e2 = sigma_e ** 2
    denom = 1.0 + a ** 2 - 2.0 * a * np.cos(w)
    S = s_F2 + 2.0 * (1.0 - np.cos(w)) * s_e2 / denom
    dS_da = 2.0 * (1.0 - np.cos(w)) * s_e2 * (-(2.0 * a - 2.0 * np.cos(w)) / (denom ** 2))
    integrand = (dS_da / S) ** 2
    return float(np.sum(integrand) * dw / (4.0 * np.pi))


def toeplitz_fisher_dp(L: int, a: float, sigma_F: float, sigma_e: float) -> float:
    """
    Exact Gaussian Toeplitz Fisher information per observation for `a`
    from a length-(L+1) block of returns Delta p_t:
      I_{Delta p, L}(a) = (1 / (2*(L+1))) * tr((Sigma_{L+1}^{-1} dSigma_{L+1}/da)^2).
    """
    if abs(a) >= 0.999999:
        a = np.sign(a) * 0.999999
    s_F2 = sigma_F ** 2
    s_e2 = sigma_e ** 2

    g = np.zeros(L + 1, dtype=np.float64)
    dg = np.zeros(L + 1, dtype=np.float64)
    g[0] = s_F2 + 2.0 * s_e2 / (1.0 + a)
    dg[0] = -2.0 * s_e2 / ((1.0 + a) ** 2)
    for k in range(1, L + 1):
        g[k] = -s_e2 * (1.0 - a) * (a ** (k - 1)) / (1.0 + a)
        term1 = -s_e2 * (-2.0 / ((1.0 + a) ** 2)) * (a ** (k - 1))
        term2 = -s_e2 * ((1.0 - a) / (1.0 + a)) * ((k - 1) * (a ** (k - 2)) if k >= 2 else 0.0)
        dg[k] = term1 + term2

    Sig = toeplitz(g)
    dSig = toeplitz(dg)
    M = np.linalg.solve(Sig, dSig)
    return float(0.5 * np.trace(M @ M) / (L + 1))


def decompose_fisher(a: float, sigma_F: float, sigma_e: float) -> dict:
    """Compute basis vs return Fisher info, lag-L ratios, and two-factor decomposition."""
    a_clip = float(np.clip(a, -0.99999, 0.99999))
    I_x = 1.0 / (1.0 - a_clip ** 2)
    I_dp_whittle = whittle_fisher_dp(a_clip, sigma_F, sigma_e)
    ratio_whittle = I_x / I_dp_whittle if I_dp_whittle > 0 else float("inf")

    by_L = {}
    for L in HORIZONS_L:
        I_dp_L = toeplitz_fisher_dp(L, a_clip, sigma_F, sigma_e)
        by_L[str(L)] = {
            "I_dp_L": I_dp_L,
            "fisher_ratio_Ix_over_IdpL": I_x / I_dp_L if I_dp_L > 0 else float("inf"),
        }

    var_masking = (sigma_F / sigma_e) ** 2
    diff_atten = ((1.0 - a_clip) ** 2) / (2.0 * (1.0 - a_clip))  # = (1 - a) / 2
    # Note: in spectral density ratio, variance masking enters squared in Fisher info:
    # (sigma_F / sigma_e)^4, while first-differencing attenuation reduces I_dp by (1 - a)/2.
    combined_sq_masking_over_atten = (var_masking ** 2) / diff_atten if diff_atten > 0 else float("inf")

    return {
        "a_hat": float(a),
        "sigma_e_bps": float(sigma_e),
        "sigma_F_bps": float(sigma_F),
        "sigma_F_over_sigma_e": float(sigma_F / sigma_e),
        "I_x_per_obs": float(I_x),
        "I_dp_whittle_per_obs": float(I_dp_whittle),
        "fisher_ratio_whittle": float(ratio_whittle),
        "by_horizon_L": by_L,
        "decomposition": {
            "variance_masking_ratio_sq": float(var_masking),
            "variance_masking_fourth_power": float(var_masking ** 2),
            "first_diff_attenuation_1minus_a_over_2": float(diff_atten),
            "inverse_attenuation_2_over_1minus_a": float(1.0 / diff_atten) if diff_atten > 0 else float("inf"),
            "masking_sq_over_attenuation": float(var_masking / diff_atten) if diff_atten > 0 else float("inf"),
            "masking_fourth_over_attenuation": float(combined_sq_masking_over_atten),
        },
    }


def mps_block_bootstrap_ar1(
    dates: np.ndarray,
    x: np.ndarray,
    x_lag: np.ndarray,
    sigma_F_series: np.ndarray,
    B: int = BOOT_REPS,
    seed: int = BOOT_SEED,
) -> dict:
    """
    Date-clustered bootstrap (B=1000) of AR(1) persistence `a` and `sigma_e` on PyTorch MPS (float32)
    with exact CPU float64 parity check on centered values.
    """
    unique_dates, date_idx = np.unique(dates, return_inverse=True)
    n_dates = len(unique_dates)

    # Center variables on CPU float64 first for numerical stability on MPS float32
    x_c = (x - np.mean(x)).astype(np.float64)
    xl_c = (x_lag - np.mean(x_lag)).astype(np.float64)
    sf_c = sigma_F_series.astype(np.float64)

    # Pre-aggregate sufficient statistics per date on CPU float64:
    # sum_xl2, sum_xl_x, sum_x2, sum_xl, sum_x, sum_sf2, count
    S_xl2 = np.bincount(date_idx, weights=xl_c * xl_c, minlength=n_dates)
    S_xlx = np.bincount(date_idx, weights=xl_c * x_c, minlength=n_dates)
    S_x2 = np.bincount(date_idx, weights=x_c * x_c, minlength=n_dates)
    S_xl = np.bincount(date_idx, weights=xl_c, minlength=n_dates)
    S_x = np.bincount(date_idx, weights=x_c, minlength=n_dates)
    S_sf2 = np.bincount(date_idx, weights=sf_c * sf_c, minlength=n_dates)
    S_n = np.bincount(date_idx, minlength=n_dates).astype(np.float64)

    rng = np.random.default_rng(seed)
    draws = rng.integers(0, n_dates, size=(B, n_dates), dtype=np.int64)

    # CPU float64 exact computation
    def _eval_cpu(idx_mat: np.ndarray):
        n_b = S_n[idx_mat].sum(axis=1)
        xl2_b = S_xl2[idx_mat].sum(axis=1)
        xlx_b = S_xlx[idx_mat].sum(axis=1)
        x2_b = S_x2[idx_mat].sum(axis=1)
        xl_b = S_xl[idx_mat].sum(axis=1)
        x_b = S_x[idx_mat].sum(axis=1)
        sf2_b = S_sf2[idx_mat].sum(axis=1)

        var_xl = xl2_b - (xl_b ** 2) / n_b
        cov_xlx = xlx_b - (xl_b * x_b) / n_b
        var_x = x2_b - (x_b ** 2) / n_b
        a_b = cov_xlx / var_xl
        sse_b = np.maximum(var_x - a_b * cov_xlx, 1e-12)
        se_b = np.sqrt(sse_b / (n_b - 2.0))
        sf_b = np.sqrt(sf2_b / n_b)
        return a_b, se_b, sf_b

    a_cpu, se_cpu, sf_cpu = _eval_cpu(draws)

    # MPS float32 computation
    device = torch.device("mps")
    draws_t = torch.from_numpy(draws).to(device)
    t_S_n = torch.tensor(S_n, dtype=torch.float32, device=device)
    t_S_xl2 = torch.tensor(S_xl2, dtype=torch.float32, device=device)
    t_S_xlx = torch.tensor(S_xlx, dtype=torch.float32, device=device)
    t_S_x2 = torch.tensor(S_x2, dtype=torch.float32, device=device)
    t_S_xl = torch.tensor(S_xl, dtype=torch.float32, device=device)
    t_S_x = torch.tensor(S_x, dtype=torch.float32, device=device)
    t_S_sf2 = torch.tensor(S_sf2, dtype=torch.float32, device=device)

    n_b_t = t_S_n[draws_t].sum(dim=1)
    xl2_b_t = t_S_xl2[draws_t].sum(dim=1)
    xlx_b_t = t_S_xlx[draws_t].sum(dim=1)
    x2_b_t = t_S_x2[draws_t].sum(dim=1)
    xl_b_t = t_S_xl[draws_t].sum(dim=1)
    x_b_t = t_S_x[draws_t].sum(dim=1)
    sf2_b_t = t_S_sf2[draws_t].sum(dim=1)

    var_xl_t = xl2_b_t - (xl_b_t ** 2) / n_b_t
    cov_xlx_t = xlx_b_t - (xl_b_t * x_b_t) / n_b_t
    var_x_t = x2_b_t - (x_b_t ** 2) / n_b_t
    a_mps = (cov_xlx_t / var_xl_t).cpu().numpy()
    sse_mps = torch.clamp(var_x_t - (cov_xlx_t / var_xl_t) * cov_xlx_t, min=1e-12)
    se_mps = torch.sqrt(sse_mps / (n_b_t - 2.0)).cpu().numpy()
    sf_mps = torch.sqrt(sf2_b_t / n_b_t).cpu().numpy()

    max_diff_a = float(np.max(np.abs(a_cpu - a_mps)))
    max_diff_se = float(np.max(np.abs(se_cpu - se_mps)))

    # Compute Whittle Fisher ratio across bootstrap draws
    ratios_boot = np.array([
        (1.0 / (1.0 - np.clip(a_cpu[b], -0.99999, 0.99999) ** 2))
        / whittle_fisher_dp(float(a_cpu[b]), float(sf_cpu[b]), float(se_cpu[b]), n_grid=2001)
        for b in range(B)
    ])

    return {
        "boot_reps": B,
        "a_ci95": [float(np.quantile(a_cpu, 0.025)), float(np.quantile(a_cpu, 0.975))],
        "sigma_e_ci95": [float(np.quantile(se_cpu, 0.025)), float(np.quantile(se_cpu, 0.975))],
        "fisher_ratio_whittle_ci95": [
            float(np.quantile(ratios_boot, 0.025)),
            float(np.quantile(ratios_boot, 0.975)),
        ],
        "mps_vs_cpu_parity": {
            "max_abs_diff_a": max_diff_a,
            "max_abs_diff_sigma_e": max_diff_se,
            "parity_ok_lt_1e4": bool(max_diff_a < 1e-4 and max_diff_se < 1e-4),
        },
    }


def main() -> None:
    mps_avail = torch.backends.mps.is_available()
    print(f"PyTorch {torch.__version__} | MPS available: {mps_avail}")
    if not mps_avail:
        raise RuntimeError("MPS GPU is required for Test 6.")

    # 1. ProShares Daily NAV Panel (SSO L=2, SDS L=-2, TQQQ L=3, SQQQ L=-3)
    t2.ensure_proshares_nav_csv()
    panel = t2.build_panel()
    panel = panel.sort_values(["ticker", "Date"]).reset_index(drop=True)
    panel["r_und_bps"] = panel["r_und"] * 10000.0
    panel["x_log_bps"] = 10000.0 * (np.log(panel["P_close"]) - np.log(panel["NAV"]))
    panel["x_log_lag1"] = panel.groupby("ticker")["x_log_bps"].shift(1)

    daily_results = {}
    for spec in t2.ETF_SPECS:
        tk = spec["ticker"]
        lev = spec["L"]
        sub = panel[panel["ticker"] == tk].dropna(subset=["x", "x_lag1", "r_und_bps"]).copy()
        _, a_hat, sigma_e = fit_ar1(sub["x"].to_numpy(), sub["x_lag1"].to_numpy())
        sigma_F_und = float(sub["r_und_bps"].std(ddof=1))
        sigma_F_lev = abs(lev) * sigma_F_und

        res_und = decompose_fisher(a_hat, sigma_F_und, sigma_e)
        res_lev = decompose_fisher(a_hat, sigma_F_lev, sigma_e)
        boot = mps_block_bootstrap_ar1(
            sub["Date"].to_numpy(),
            sub["x"].to_numpy(),
            sub["x_lag1"].to_numpy(),
            sub["r_und_bps"].to_numpy(),
        )
        daily_results[tk] = {
            "ticker": tk,
            "underlying": spec["und"],
            "L": lev,
            "n_obs": int(len(sub)),
            "unlevered_sigma_F": res_und,
            "levered_L_sigma_F": res_lev,
            "bootstrap_mps": boot,
        }

    # Pooled daily (demeaned within ETF)
    sub_pool = panel.dropna(subset=["x", "x_lag1", "r_und_bps"]).copy()
    sub_pool["x_dm"] = sub_pool["x"] - sub_pool.groupby("ticker")["x"].transform("mean")
    sub_pool["x_lag1_dm"] = sub_pool["x_lag1"] - sub_pool.groupby("ticker")["x_lag1"].transform("mean")
    _, a_pool, se_pool = fit_ar1(sub_pool["x_dm"].to_numpy(), sub_pool["x_lag1_dm"].to_numpy())
    sf_pool = float(sub_pool["r_und_bps"].std(ddof=1))
    boot_pool = mps_block_bootstrap_ar1(
        sub_pool["Date"].to_numpy(),
        sub_pool["x_dm"].to_numpy(),
        sub_pool["x_lag1_dm"].to_numpy(),
        sub_pool["r_und_bps"].to_numpy(),
    )
    daily_results["POOLED_FE"] = {
        "n_obs": int(len(sub_pool)),
        "unlevered_sigma_F": decompose_fisher(a_pool, sf_pool, se_pool),
        "bootstrap_mps": boot_pool,
    }

    # 2. Intraday 5-minute Causal Basis (SPY/ES=F, QQQ/NQ=F)
    close_5m, vol_5m = t4.fetch_intraday_basis_data()
    intraday_results = {}
    for pair in t4.BASIS_PAIRS:
        df = t4.build_causal_basis_panel(close_5m, vol_5m, pair["etf"], pair["fut"])
        df["log_fut"] = np.log(df["p_fut"])
        df["ret_fut_bps"] = 1e4 * df.groupby("date")["log_fut"].diff()
        sub = df.dropna(subset=["x_bps", "x_lag1", "ret_fut_bps"]).copy()

        _, a_hat, sigma_e = fit_ar1(sub["x_bps"].to_numpy(), sub["x_lag1"].to_numpy())
        sigma_F = float(sub["ret_fut_bps"].std(ddof=1))
        sigma_dp = float(sub["ret_etf_bps"].std(ddof=1))

        res_fut = decompose_fisher(a_hat, sigma_F, sigma_e)
        boot = mps_block_bootstrap_ar1(
            sub["date"].to_numpy(),
            sub["x_bps"].to_numpy(),
            sub["x_lag1"].to_numpy(),
            sub["ret_fut_bps"].to_numpy(),
        )
        intraday_results[pair["label"]] = {
            "etf": pair["etf"],
            "fut": pair["fut"],
            "n_obs": int(len(sub)),
            "n_days": int(sub["date"].nunique()),
            "sigma_dp_etf_bps": sigma_dp,
            "decomposition_results": res_fut,
            "bootstrap_mps": boot,
        }

    out = {
        "test": "Test 6: Empirical Fisher-Loss Decomposition (Basis x_t vs Returns Delta p_t)",
        "mps_available": mps_avail,
        "horizons_L": HORIZONS_L,
        "proshares_daily_nav": daily_results,
        "intraday_5m_basis": intraday_results,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"Saved Test 6 results to {OUT_JSON}")

    print("\n=== ProShares Daily NAV (Unlevered Underlying sigma_F) ===")
    for k, v in daily_results.items():
        d = v["unlevered_sigma_F"]
        dec = d["decomposition"]
        print(
            f"  {k:10s}: n={v['n_obs']:5d}, a={d['a_hat']:+.4f}, s_e={d['sigma_e_bps']:.2f}bps, "
            f"s_F={d['sigma_F_bps']:.2f}bps, (s_F/s_e)^2={dec['variance_masking_ratio_sq']:.1f}, "
            f"(1-a)/2={dec['first_diff_attenuation_1minus_a_over_2']:.4f}, "
            f"WhittleRatio={d['fisher_ratio_whittle']:.1f}, "
            f"L8={d['by_horizon_L']['8']['fisher_ratio_Ix_over_IdpL']:.1f}, "
            f"L13={d['by_horizon_L']['13']['fisher_ratio_Ix_over_IdpL']:.1f}, "
            f"L20={d['by_horizon_L']['20']['fisher_ratio_Ix_over_IdpL']:.1f}, "
            f"MPS_diff_a={v['bootstrap_mps']['mps_vs_cpu_parity']['max_abs_diff_a']:.2e}"
        )

    print("\n=== Intraday 5-min Causal Basis (SPY/ES=F, QQQ/NQ=F) ===")
    for k, v in intraday_results.items():
        d = v["decomposition_results"]
        dec = d["decomposition"]
        print(
            f"  {k:10s}: n={v['n_obs']:5d}, a={d['a_hat']:+.5f}, s_e={d['sigma_e_bps']:.2f}bps, "
            f"s_F={d['sigma_F_bps']:.2f}bps, (s_F/s_e)^2={dec['variance_masking_ratio_sq']:.1f}, "
            f"(1-a)/2={dec['first_diff_attenuation_1minus_a_over_2']:.6f}, "
            f"WhittleRatio={d['fisher_ratio_whittle']:.1f}, "
            f"L8={d['by_horizon_L']['8']['fisher_ratio_Ix_over_IdpL']:.1f}, "
            f"L13={d['by_horizon_L']['13']['fisher_ratio_Ix_over_IdpL']:.1f}, "
            f"L20={d['by_horizon_L']['20']['fisher_ratio_Ix_over_IdpL']:.1f}, "
            f"MPS_diff_a={v['bootstrap_mps']['mps_vs_cpu_parity']['max_abs_diff_a']:.2e}"
        )


if __name__ == "__main__":
    main()
