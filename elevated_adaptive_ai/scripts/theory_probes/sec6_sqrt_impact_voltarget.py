#!/usr/bin/env python3
"""
Theory Probe: Square-Root Impact & Volatility-Targeted Desks (Section 6)
Stress-tests Theorems 6.6 (Regime II / Schur boundary) and 6.8 (Uniform-tax
slow-EMA awakening vs Linear FTT L1 deadband) from:
  - sim_sec6_position_caps.py
  - sim_sec6_linear_ftt.py

Vectorized float64 Monte Carlo across n_seeds=64 and T=5,000 steps.
Outputs:
  - elevated_adaptive_ai/scripts/theory_probes/results_sec6_sqrt_voltarget.json
"""
import json
import os
import time
import numpy as np
from scipy.stats import kurtosis


def compute_max_drawdown(dp_series: np.ndarray) -> np.ndarray:
    """Compute max drawdown of cumulative price p_t = cumsum(dp_t) along axis=1 (seeds, T)."""
    p = np.cumsum(dp_series, axis=1)
    running_max = np.maximum.accumulate(p, axis=1)
    dd = running_max - p
    return np.max(dd, axis=1)


def run_exp1_regime2(
    impact_mode: str = "sqrt",
    kappa_val: float = 0.10,
    J: int = 2,
    vol_target: float | None = None,
    U_max: float = np.inf,
    T: int = 5000,
    burn: int = 1500,
    n_seeds: int = 64,
    a: float = 0.70,
    r: float = 0.0,
    rho_F: float = 0.60,
    sigma_F: float = 1.0,
    sigma_eps: float = 1.0,
    c: float = 0.08,
    alpha_lr: float = 0.002,
    lam_vol: float = 0.05,
    sigma_min: float = 0.25,
    seed_base: int = 202600,
) -> dict:
    """
    Vectorized Regime II simulation (Theorem 6.6 benchmark) across n_seeds=64.
    impact_mode: 'linear' or 'sqrt' (aggregate order flow U_t = J * u_t).
    vol_target: None (no vol-targeting, gamma_t=1) or float target_vol.
    """
    rng = np.random.default_rng(seed_base)
    dF = np.zeros(n_seeds, dtype=np.float64)
    x = np.zeros(n_seeds, dtype=np.float64)
    y = np.zeros(n_seeds, dtype=np.float64)
    w = np.zeros(n_seeds, dtype=np.float64)

    sigma2_hat = np.full(n_seeds, sigma_F**2 + sigma_eps**2, dtype=np.float64)
    u_prev = np.zeros(n_seeds, dtype=np.float64)
    y_prev = np.zeros(n_seeds, dtype=np.float64)
    gamma_prev = np.ones(n_seeds, dtype=np.float64)
    sat_prev = np.zeros(n_seeds, dtype=np.float64)

    xs = np.zeros((n_seeds, T), dtype=np.float64)
    dps = np.zeros((n_seeds, T), dtype=np.float64)
    phis_lin = np.zeros((n_seeds, T), dtype=np.float64)
    phis_eff = np.zeros((n_seeds, T), dtype=np.float64)
    sats = np.zeros((n_seeds, T), dtype=np.float64)
    diverged = np.zeros(n_seeds, dtype=bool)

    zetas = rng.normal(0.0, sigma_F, size=(n_seeds, T))
    epsilons = rng.normal(0.0, sigma_eps, size=(n_seeds, T))

    for t in range(T):
        active = ~diverged
        if not np.any(active):
            break

        if vol_target is not None:
            sigma_hat = np.sqrt(np.maximum(sigma2_hat, sigma_min**2))
            gamma = vol_target / sigma_hat
        else:
            gamma = np.ones(n_seeds, dtype=np.float64)

        raw_u = gamma * w * y
        if np.isfinite(U_max):
            u = np.clip(raw_u, -U_max, U_max)
            sat = (np.abs(raw_u) >= U_max).astype(np.float64)
        else:
            u = raw_u
            sat = np.zeros(n_seeds, dtype=np.float64)

        U_agg = J * u
        if impact_mode == "linear":
            impact = kappa_val * U_agg
        elif impact_mode == "sqrt":
            impact = kappa_val * np.sign(U_agg) * np.sqrt(np.abs(U_agg))
        else:
            raise ValueError(f"Unknown impact_mode: {impact_mode}")

        dF_t = rho_F * dF + zetas[:, t]
        x_t = a * x + impact + epsilons[:, t]
        dp_t = dF_t + (x_t - x)

        if t > 0:
            upd = active & (sat_prev < 0.5)
            grad = gamma_prev * y_prev * (dp_t - c * u_prev)
            w_new = np.clip(w + alpha_lr * np.clip(grad, -50.0, 50.0), -25.0, 25.0)
            w = np.where(upd, w_new, w)

        y_next = r * y + dp_t
        if vol_target is not None:
            sigma2_hat = (1.0 - lam_vol) * sigma2_hat + lam_vol * (dp_t**2)

        u_prev = np.where(active, u, u_prev)
        y_prev = np.where(active, y, y_prev)
        gamma_prev = np.where(active, gamma, gamma_prev)
        sat_prev = np.where(active, sat, sat_prev)
        dF = np.where(active, dF_t, dF)
        x = np.where(active, x_t, x)
        y = np.where(active, y_next, y)

        newly_div = active & ((np.abs(x) > 1e5) | (~np.isfinite(x)))
        diverged = diverged | newly_div

        xs[:, t] = np.where(diverged, np.nan, x)
        dps[:, t] = np.where(diverged, np.nan, dp_t)
        phis_lin[:, t] = kappa_val * J * w
        phis_eff[:, t] = kappa_val * J * gamma * w
        sats[:, t] = sat

    fin = ~diverged
    n_fin = int(np.sum(fin))
    Phi_max = 1.0 - a * r  # = 1.0

    if n_fin == 0:
        return {
            "impact_mode": impact_mode,
            "kappa": kappa_val,
            "J": J,
            "vol_target": vol_target,
            "U_max": None if not np.isfinite(U_max) else float(U_max),
            "diverge_frac": 1.0,
            "schur_breach_frac": 1.0,
            "median_var_x": float("inf"),
            "q25_var_x": float("inf"),
            "q75_var_x": float("inf"),
            "median_var_dp": float("inf"),
            "median_kurtosis_x": float("inf"),
            "median_kurtosis_dp": float("inf"),
            "median_max_excursion_x": float("inf"),
            "p95_max_excursion_x": float("inf"),
            "median_max_drawdown_p": float("inf"),
            "median_final_phi_lin": float("inf"),
            "median_final_phi_eff": float("inf"),
            "sat_rate": 0.0,
            "spike_rate_dp_gt_5": float("nan"),
        }

    xs_post = xs[fin, burn:]
    dps_post = dps[fin, burn:]
    phis_lin_fin = phis_lin[fin, :]
    phis_eff_fin = phis_eff[fin, :]

    var_x = np.var(xs_post, axis=1)
    var_dp = np.var(dps_post, axis=1)
    # Fisher=False => normal distribution has kurtosis 3.0
    kurt_x = kurtosis(xs_post, axis=1, fisher=False)
    kurt_dp = kurtosis(dps_post, axis=1, fisher=False)
    max_exc_x = np.max(np.abs(xs_post), axis=1)
    max_dd_p = compute_max_drawdown(dps_post)
    spike_rate = np.mean(np.abs(dps_post) > 5.0, axis=1)

    # Schur breach: either linear Phi >= 1 or effective vol-targeted Phi >= 1
    breach_lin = np.max(phis_lin_fin, axis=1) >= Phi_max
    breach_eff = np.max(phis_eff_fin, axis=1) >= Phi_max
    schur_breach = np.where(diverged, 1.0, 0.0)
    schur_breach[fin] = (breach_lin | breach_eff).astype(np.float64)

    return {
        "impact_mode": impact_mode,
        "kappa": float(kappa_val),
        "J": int(J),
        "vol_target": vol_target,
        "U_max": None if not np.isfinite(U_max) else float(U_max),
        "diverge_frac": float(np.mean(diverged)),
        "schur_breach_frac": float(np.mean(schur_breach)),
        "median_var_x": float(np.median(var_x)),
        "q25_var_x": float(np.percentile(var_x, 25)),
        "q75_var_x": float(np.percentile(var_x, 75)),
        "median_var_dp": float(np.median(var_dp)),
        "median_kurtosis_x": float(np.median(kurt_x)),
        "median_kurtosis_dp": float(np.median(kurt_dp)),
        "median_max_excursion_x": float(np.median(max_exc_x)),
        "p95_max_excursion_x": float(np.percentile(max_exc_x, 95)),
        "median_max_drawdown_p": float(np.median(max_dd_p)),
        "median_final_phi_lin": float(np.median(np.mean(phis_lin_fin[:, -1000:], axis=1))),
        "median_final_phi_eff": float(np.median(np.mean(phis_eff_fin[:, -1000:], axis=1))),
        "sat_rate": float(np.mean(sats[fin, burn:])),
        "spike_rate_dp_gt_5": float(np.mean(spike_rate)),
    }


def run_exp2_ftt_vs_quad(
    impact_mode: str = "sqrt",
    tax_type: str = "linear_ftt",
    tau_val: float = 0.0,
    vol_target: float | None = None,
    U2_agg_cap: float = np.inf,
    J2: int = 100,
    c2: float = 0.05,
    T_pre: int = 1500,
    T_post: int = 3500,
    burn_post: int = 1500,
    n_seeds: int = 64,
    a: float = 0.38,
    r2: float = 0.85,
    rho_F: float = 0.70,
    sigma_F: float = 1.0,
    sigma_eps: float = 1.0,
    kappa_val: float = 0.10,
    c1: float = 0.0120,
    J1: int = 1,
    alpha_lr1: float = 0.001,
    lam_vol: float = 0.05,
    sigma_min: float = 0.25,
    seed_base: int = 402600,
) -> dict:
    """
    Vectorized Theorem 6.8 benchmark (slow-EMA wallet awakening) across n_seeds=64,
    total T = T_pre + T_post = 5,000 steps.
    tax_type: 'none', 'quad_tax' (adds tau_val * u^2 / 2 => c_eff = c + tau_val),
              or 'linear_ftt' (adds tau_val * |u| => L1 soft-thresholding).
    """
    alpha_lr2 = 5e-5 / (J2 * kappa_val)
    T_tot = T_pre + T_post
    u2_per_desk_cap = U2_agg_cap / J2 if np.isfinite(U2_agg_cap) else np.inf

    rng = np.random.default_rng(seed_base)
    dF = np.zeros(n_seeds, dtype=np.float64)
    x = np.zeros(n_seeds, dtype=np.float64)
    y1 = np.zeros(n_seeds, dtype=np.float64)
    y2 = np.zeros(n_seeds, dtype=np.float64)
    w1 = np.full(n_seeds, 5.872, dtype=np.float64)  # Phi_1* = 0.5872
    w2 = np.zeros(n_seeds, dtype=np.float64)        # strictly dormant

    sigma2_hat = np.full(n_seeds, sigma_F**2 + sigma_eps**2, dtype=np.float64)
    u1_prev = np.zeros(n_seeds, dtype=np.float64)
    y1_prev = np.zeros(n_seeds, dtype=np.float64)
    u2_prev = np.zeros(n_seeds, dtype=np.float64)
    y2_prev = np.zeros(n_seeds, dtype=np.float64)
    gamma_prev = np.ones(n_seeds, dtype=np.float64)
    sat2_prev = np.zeros(n_seeds, dtype=np.float64)

    xs = np.zeros((n_seeds, T_tot), dtype=np.float64)
    dps = np.zeros((n_seeds, T_tot), dtype=np.float64)
    phi1s = np.zeros((n_seeds, T_tot), dtype=np.float64)
    phi2s = np.zeros((n_seeds, T_tot), dtype=np.float64)
    diverged = np.zeros(n_seeds, dtype=bool)

    zetas = rng.normal(0.0, sigma_F, size=(n_seeds, T_tot))
    epsilons = rng.normal(0.0, sigma_eps, size=(n_seeds, T_tot))

    for t in range(T_tot):
        active = ~diverged
        if not np.any(active):
            break

        in_post = t >= T_pre
        tau_eff = tau_val if in_post else 0.0

        if vol_target is not None:
            sigma_hat = np.sqrt(np.maximum(sigma2_hat, sigma_min**2))
            gamma = vol_target / sigma_hat
        else:
            gamma = np.ones(n_seeds, dtype=np.float64)

        u1 = gamma * w1 * y1
        raw_u2 = gamma * w2 * y2
        if np.isfinite(u2_per_desk_cap):
            u2 = np.clip(raw_u2, -u2_per_desk_cap, u2_per_desk_cap)
            sat2 = (np.abs(raw_u2) >= u2_per_desk_cap).astype(np.float64)
        else:
            u2 = raw_u2
            sat2 = np.zeros(n_seeds, dtype=np.float64)

        U_agg = J1 * u1 + J2 * u2
        if impact_mode == "linear":
            impact = kappa_val * U_agg
        elif impact_mode == "sqrt":
            impact = kappa_val * np.sign(U_agg) * np.sqrt(np.abs(U_agg))
        else:
            raise ValueError(f"Unknown impact_mode: {impact_mode}")

        dF_t = rho_F * dF + zetas[:, t]
        x_t = a * x + impact + epsilons[:, t]
        dp_t = dF_t + (x_t - x)

        if t > 0:
            c1_eff = c1 + (tau_eff if tax_type == "quad_tax" else 0.0)
            c2_eff = c2 + (tau_eff if tax_type == "quad_tax" else 0.0)

            g1 = np.clip(gamma_prev * y1_prev * (dp_t - c1_eff * u1_prev), -50.0, 50.0)
            w1_tilde = w1 + alpha_lr1 * g1
            if tax_type == "linear_ftt" and tau_eff > 0.0:
                thresh1 = alpha_lr1 * tau_eff * np.minimum(gamma_prev * np.abs(y1_prev), 20.0)
                w1_new = np.sign(w1_tilde) * np.maximum(0.0, np.abs(w1_tilde) - thresh1)
            else:
                w1_new = w1_tilde
            w1 = np.where(active, np.clip(w1_new, -20.0, 20.0), w1)

            upd2 = active & (sat2_prev < 0.5)
            g2 = np.clip(gamma_prev * y2_prev * (dp_t - c2_eff * u2_prev), -50.0, 50.0)
            w2_tilde = w2 + alpha_lr2 * g2
            if tax_type == "linear_ftt" and tau_eff > 0.0:
                thresh2 = alpha_lr2 * tau_eff * np.minimum(gamma_prev * np.abs(y2_prev), 20.0)
                w2_new = np.maximum(0.0, w2_tilde - thresh2)
            else:
                w2_new = np.maximum(0.0, w2_tilde)
            w2 = np.where(upd2, np.clip(w2_new, 0.0, 20.0 / J2), w2)

        y1_next = dp_t
        y2_next = r2 * y2 + dp_t
        if vol_target is not None:
            sigma2_hat = (1.0 - lam_vol) * sigma2_hat + lam_vol * (dp_t**2)

        u1_prev = np.where(active, u1, u1_prev)
        y1_prev = np.where(active, y1, y1_prev)
        u2_prev = np.where(active, u2, u2_prev)
        y2_prev = np.where(active, y2, y2_prev)
        gamma_prev = np.where(active, gamma, gamma_prev)
        sat2_prev = np.where(active, sat2, sat2_prev)
        dF = np.where(active, dF_t, dF)
        x = np.where(active, x_t, x)
        y1 = np.where(active, y1_next, y1)
        y2 = np.where(active, y2_next, y2)

        newly_div = active & ((np.abs(x) > 1e5) | (~np.isfinite(x)))
        diverged = diverged | newly_div

        xs[:, t] = np.where(diverged, np.nan, x)
        dps[:, t] = np.where(diverged, np.nan, dp_t)
        phi1s[:, t] = kappa_val * J1 * w1
        phi2s[:, t] = kappa_val * J2 * w2

    fin = ~diverged
    pre_vx = np.var(xs[:, 300:T_pre], axis=1)

    if not np.any(fin):
        return {
            "impact_mode": impact_mode,
            "tax_type": tax_type,
            "tau_val": float(tau_val),
            "vol_target": vol_target,
            "J2": int(J2),
            "median_pre_var_x": float(np.nanmedian(pre_vx)),
            "median_post_var_x": float("inf"),
            "median_post_phi1": float("inf"),
            "median_post_phi2": float("inf"),
            "max_post_phi2_median": float("inf"),
            "sustained_wake_frac": 1.0,
            "any_wake_frac": 1.0,
            "diverge_frac": 1.0,
            "median_kurtosis_dp": float("inf"),
        }

    post_xs = xs[fin, T_pre + burn_post:]
    post_dps = dps[fin, T_pre + burn_post:]
    post_vx = np.var(post_xs, axis=1)
    tail_phi1 = np.mean(phi1s[fin, -1000:], axis=1)
    tail_phi2 = np.mean(phi2s[fin, -1000:], axis=1)
    max_phi2 = np.max(phi2s[fin, T_pre:], axis=1)
    kurt_dp = kurtosis(post_dps, axis=1, fisher=False)

    wake_sustained = np.where(diverged, 1.0, 0.0)
    wake_sustained[fin] = (tail_phi2 > 0.05).astype(np.float64)

    wake_any = np.where(diverged, 1.0, 0.0)
    wake_any[fin] = (max_phi2 > 0.05).astype(np.float64)

    return {
        "impact_mode": impact_mode,
        "tax_type": tax_type,
        "tau_val": float(tau_val),
        "vol_target": vol_target,
        "J2": int(J2),
        "median_pre_var_x": float(np.median(pre_vx)),
        "median_post_var_x": float(np.median(post_vx)),
        "median_post_phi1": float(np.median(tail_phi1)),
        "median_post_phi2": float(np.median(tail_phi2)),
        "max_post_phi2_median": float(np.median(max_phi2)),
        "sustained_wake_frac": float(np.mean(wake_sustained)),
        "any_wake_frac": float(np.mean(wake_any)),
        "diverge_frac": float(np.mean(diverged)),
        "median_kurtosis_dp": float(np.median(kurt_dp)),
    }


def main():
    t0 = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "results_sec6_sqrt_voltarget.json")

    print("=== EXPERIMENT 1: Regime II (Theorem 6.6) — Linear vs Sqrt Impact + Vol-Targeting ===")
    base_j1_lin = run_exp1_regime2(impact_mode="linear", J=1, vol_target=None, U_max=np.inf)
    base_j1_sqrt = run_exp1_regime2(impact_mode="sqrt", J=1, vol_target=None, U_max=np.inf)
    print(f"Baseline J=1 Linear: Var(x)={base_j1_lin['median_var_x']:.3f}, Kurt(dp)={base_j1_lin['median_kurtosis_dp']:.2f}, MaxExc={base_j1_lin['median_max_excursion_x']:.2f}")
    print(f"Baseline J=1 Sqrt  : Var(x)={base_j1_sqrt['median_var_x']:.3f}, Kurt(dp)={base_j1_sqrt['median_kurtosis_dp']:.2f}, MaxExc={base_j1_sqrt['median_max_excursion_x']:.2f}")

    exp1_configs = [
        # Non-breaching J=2 baseline (exact Panel A params from sim_sec6_position_caps.py)
        ("linear", 0.10, 2, None, np.inf),
        ("linear", 0.10, 2, None, 8.0),
        ("sqrt",   0.10, 2, None, np.inf),
        ("sqrt",   0.10, 2, 2.0,  np.inf),
        # Schur-boundary crossing regime: J=6, 8, 12 (or kappa=0.25, J=4)
        ("linear", 0.10, 6, None, np.inf),
        ("linear", 0.10, 6, None, 8.0),
        ("sqrt",   0.10, 6, None, np.inf),
        ("sqrt",   0.10, 6, 1.5,  np.inf),
        ("sqrt",   0.10, 6, 3.0,  np.inf),
        ("sqrt",   0.10, 6, 3.0,  8.0),
        ("linear", 0.10, 10, None, np.inf),
        ("linear", 0.10, 10, None, 8.0),
        ("sqrt",   0.10, 10, None, np.inf),
        ("sqrt",   0.10, 10, 1.5,  np.inf),
        ("sqrt",   0.10, 10, 3.0,  np.inf),
        ("sqrt",   0.10, 10, 3.0,  8.0),
        # Stronger impact kappa=0.25, J=4 (deep Schur breach)
        ("linear", 0.25, 4, None, np.inf),
        ("linear", 0.25, 4, None, 8.0),
        ("sqrt",   0.25, 4, None, np.inf),
        ("sqrt",   0.25, 4, 1.5,  np.inf),
        ("sqrt",   0.25, 4, 3.0,  np.inf),
        ("sqrt",   0.25, 4, 3.0,  8.0),
    ]
    exp1_results = []
    for imp, kap, J, vt, cap in exp1_configs:
        r = run_exp1_regime2(impact_mode=imp, kappa_val=kap, J=J, vol_target=vt, U_max=cap)
        ref_vx = base_j1_lin["median_var_x"] if imp == "linear" else base_j1_sqrt["median_var_x"]
        r["var_ratio_vs_j1"] = float(r["median_var_x"] / ref_vx) if np.isfinite(r["median_var_x"]) else float("inf")
        exp1_results.append(r)
        print(
            f"  [{imp:6s}] k={kap:.2f} J={J:2d} vt={str(vt):>4s} cap={str(cap):>4s} | "
            f"div={r['diverge_frac']:.2f}, breach={r['schur_breach_frac']:.2f}, "
            f"Var(x)={r['median_var_x']:8.2f} (ratio={r['var_ratio_vs_j1']:6.2f}x), "
            f"Kurt(dp)={r['median_kurtosis_dp']:6.2f}, MaxExc={r['median_max_excursion_x']:6.2f}, "
            f"MaxDD={r['median_max_drawdown_p']:7.2f}, Phi_eff={r['median_final_phi_eff']:.3f}"
        )

    print("\n=== EXPERIMENT 2: Slow-EMA Awakening (Theorem 6.8) — Linear FTT vs Quadratic Tax ===")
    exp2_results = []
    scenarios = [
        ("linear", None),
        ("sqrt", None),
        ("sqrt", 1.5),
        ("sqrt", 2.5),
    ]
    policies = [
        ("none", 0.0),
        ("quad_tax", 0.50),
        ("quad_tax", 1.00),
        ("quad_tax", 2.00),
        ("linear_ftt", 0.05),
        ("linear_ftt", 0.15),
        ("linear_ftt", 0.30),
        ("linear_ftt", 0.60),
        ("linear_ftt", 1.20),
    ]
    for imp, vt in scenarios:
        print(f"\n  --- Scenario: impact={imp}, vol_target={vt} ---")
        for ptype, tau in policies:
            r = run_exp2_ftt_vs_quad(impact_mode=imp, tax_type=ptype, tau_val=tau, vol_target=vt)
            exp2_results.append(r)
            print(
                f"    {ptype:10s} tau={tau:4.2f} | pre_Var={r['median_pre_var_x']:5.2f}, "
                f"post_Var={r['median_post_var_x']:6.2f}, Phi1={r['median_post_phi1']:.3f}, "
                f"Phi2={r['median_post_phi2']:.3f} (max={r['max_post_phi2_median']:.3f}), "
                f"wake={r['sustained_wake_frac']:.2f}, div={r['diverge_frac']:.2f}, "
                f"Kurt(dp)={r['median_kurtosis_dp']:.2f}"
            )

    payload = {
        "meta": {
            "T_exp1": 5000,
            "T_exp2": 5000,
            "n_seeds": 64,
            "elapsed_sec": round(time.time() - t0, 3),
        },
        "exp1_baselines": {
            "J1_linear": base_j1_lin,
            "J1_sqrt": base_j1_sqrt,
        },
        "exp1_regime2": exp1_results,
        "exp2_ftt_vs_quad": exp2_results,
    }
    with open(out_path, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nSaved {out_path} in {payload['meta']['elapsed_sec']}s")


if __name__ == "__main__":
    main()
