#!/usr/bin/env python3
"""
Linear Financial Transaction Tax (L1 deadband) & Moderate-Scale Crowding Robustness
for Section 6 (Theorem 6.4 / Adaptive Return-Feedback Learning).

Fixes:
  - Includes explicit tau_lin = 0.00 counterfactual baseline row.
  - Uses small averaging step alpha_lr2 = 5e-5 / (J2 * kappa) (10x smaller than before)
    so pre-policy dormant slow desks stay tightly near Phi_2 = 0.
  - Reports sustained post-burn-in wake rate: fraction of seeds with mean(Phi_2[-3000:]) > 0.05.

Outputs:
  - results_sec6_linear_ftt.json
"""
import json
import numpy as np


def simulate_linear_ftt(tau_lin, J2=100, c2=0.05, T_pre=3000, T_post=20000, burn_post=8000,
                        n_seeds=20, a=0.38, r2=0.85, rho_F=0.70, sigma_F=1.0, sigma_eps=1.0,
                        kappa=0.10, c1=0.0120, J1=1, alpha_lr1=0.001):
    alpha_lr2 = 5e-5 / (J2 * kappa)  # small step so pre-policy reflection noise is negligible
    T_tot = T_pre + T_post

    pre_vx, post_vx, post_phi1, post_phi2, wake_list, div_list = [], [], [], [], [], []

    for seed in range(n_seeds):
        rng = np.random.default_rng(402600 + seed)
        dF = x = y1 = y2 = 0.0
        w1 = 5.872  # Phi_1* = 0.5872
        w2 = 0.0    # strictly dormant at tau=0

        u1_prev = y1_prev = u2_prev = y2_prev = 0.0
        xs = np.zeros(T_tot)
        phi1s = np.zeros(T_tot)
        phi2s = np.zeros(T_tot)
        diverged = False

        for t in range(T_tot):
            in_post = (t >= T_pre)
            tau_eff = tau_lin if in_post else 0.0

            u1 = w1 * y1
            u2 = w2 * y2

            zeta = rng.normal(0.0, sigma_F)
            eps = rng.normal(0.0, sigma_eps)
            dF_t = rho_F * dF + zeta
            x_t = a * x + kappa * (J1 * u1 + J2 * u2) + eps
            dp_t = dF_t + (x_t - x)

            if t > 0:
                g1 = np.clip(y1_prev * (dp_t - c1 * u1_prev), -50.0, 50.0)
                w1_tilde = w1 + alpha_lr1 * g1
                thresh1 = alpha_lr1 * tau_eff * min(abs(y1_prev), 20.0)
                w1 = float(np.sign(w1_tilde) * max(0.0, abs(w1_tilde) - thresh1))
                w1 = float(np.clip(w1, -20.0, 20.0))

                g2 = np.clip(y2_prev * (dp_t - c2 * u2_prev), -50.0, 50.0)
                w2_tilde = w2 + alpha_lr2 * g2
                thresh2 = alpha_lr2 * tau_eff * min(abs(y2_prev), 20.0)
                w2 = float(max(0.0, w2_tilde - thresh2))
                w2 = float(np.clip(w2, 0.0, 20.0 / J2))

            y1_next = dp_t
            y2_next = r2 * y2 + dp_t
            u1_prev, y1_prev, u2_prev, y2_prev = u1, y1, u2, y2
            dF, x, y1, y2 = dF_t, x_t, y1_next, y2_next

            if abs(x) > 1e5 or not np.isfinite(x):
                diverged = True
                break

            xs[t] = x
            phi1s[t] = kappa * J1 * w1
            phi2s[t] = kappa * J2 * w2

        pre_vx.append(float(np.var(xs[500:T_pre])))
        if diverged:
            post_vx.append(np.inf)
            post_phi1.append(np.inf)
            post_phi2.append(np.inf)
            wake_list.append(1.0)
            div_list.append(1.0)
        else:
            tail_phi2 = float(np.mean(phi2s[-3000:]))
            post_vx.append(float(np.var(xs[T_pre + burn_post:])))
            post_phi1.append(float(np.mean(phi1s[-3000:])))
            post_phi2.append(tail_phi2)
            wake_list.append(1.0 if tail_phi2 > 0.05 else 0.0)
            div_list.append(0.0)

    fin_vx = [v for v in post_vx if np.isfinite(v)]
    return {
        "J2": int(J2),
        "tau_lin": float(tau_lin),
        "median_pre_var_x": float(np.median(pre_vx)),
        "median_post_var_x": float(np.median(post_vx)) if fin_vx else float("inf"),
        "median_post_phi1": float(np.median([v for v in post_phi1 if np.isfinite(v)])) if fin_vx else float("inf"),
        "median_post_phi2": float(np.median([v for v in post_phi2 if np.isfinite(v)])) if fin_vx else float("inf"),
        "sustained_wake_frac": float(np.mean(wake_list)),
        "diverge_frac": float(np.mean(div_list)),
    }


def main():
    results = []
    for J2 in [25, 100]:
        print(f"\n=== Moderate desk count J2 = {J2} (c2 = 0.05) ===")
        for tau in [0.00, 0.05, 0.15, 0.30, 0.60, 1.20]:
            r = simulate_linear_ftt(tau, J2=J2, c2=0.05)
            results.append(r)
            print(f"  tau_lin={tau:4.2f}: pre_Var(x)={r['median_pre_var_x']:5.2f}, "
                  f"post_Var(x)={r['median_post_var_x']:6.2f}, Phi1={r['median_post_phi1']:.3f}, "
                  f"Phi2={r['median_post_phi2']:.3f}, wake(>0.05)={r['sustained_wake_frac']:.2f}, div={r['diverge_frac']:.2f}")

    with open("results_sec6_linear_ftt.json", "w") as f:
        json.dump(results, f, indent=2)
    print("\nSaved results_sec6_linear_ftt.json")


if __name__ == "__main__":
    main()
