#!/usr/bin/env python3
"""
Bounded-Order / Position-Cap Robustness Simulation for Section 6
(Adaptive Return-Feedback Learning and Collapse of the Uniform-Cut Safe Harbor).

Uses the exact strictly causal timing of Equations (eq:adapt_fund)-(eq:adapt_pnl):
  - At date t, desk i observes y_t = r * y_{t-1} + dp_{t-1} and submits
    u_{i,t} = clip(w_{i,t} * y_t, -U_max, U_max).
  - Execution occurs at p_t: dF_t = rho_F * dF_{t-1} + zeta_t,
    x_t = a * x_{t-1} + kappa * sum_i u_{i,t} + eps_t, dp_t = dF_t + (x_t - x_{t-1}).
  - Realized strictly causal P&L of date-(t-1) order is
    pi_{i,t-1} = u_{i,t-1} * dp_t - (c_i / 2) * u_{i,t-1}^2,
    yielding stochastic gradient g_{i,t} = y_{t-1} * (dp_t - c_i * u_{i,t-1})
    (zeroed when |w_{i,t-1} y_{t-1}| >= U_max by the exact chain rule on clip).

Panel A (Theorem 6.2 benchmark):
  a=0.70, r=0, rho_F=0.60, sigma_F=1, sigma_eps=1, kappa=0.10, c=0.08, J=2 vs J=1.
Panel B (Theorem 6.4 benchmark):
  a=0.38, r_1=0, r_2=0.85, rho_F=0.70, sigma_F=1, sigma_eps=1, kappa=0.10,
  c_1=0.0120, c_2=0.01, J_1=1, J_2=10000, tau_tx=2.0.

Outputs:
  - results_sec6_position_caps.json
  - fig_sec6_position_caps.pdf
"""
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def simulate_regime2_capped(U_max, J=2, T=25000, burn=10000, n_seeds=24,
                            a=0.70, r=0.0, rho_F=0.60, sigma_F=1.0,
                            sigma_eps=1.0, kappa=0.10, c=0.08, alpha_lr=0.002):
    """Strictly causal discrete-time simulation of Regime II with per-desk order cap U_max."""
    var_x_list = []
    var_dp_list = []
    final_phi_list = []
    schur_breach_list = []
    sat_rate_list = []
    diverge_list = []
    Phi_max = 1.0 - a * r  # = 1.0

    for seed in range(n_seeds):
        rng = np.random.default_rng(202600 + seed)
        dF = 0.0
        x = 0.0
        y = 0.0
        w = 0.0

        u_prev = 0.0
        y_prev = 0.0
        sat_prev = 0.0

        xs = np.zeros(T)
        dps = np.zeros(T)
        phis = np.zeros(T)
        sats = np.zeros(T)
        diverged = False

        for t in range(T):
            # 1. Submit date-t order using y_t
            raw_u = w * y
            if np.isfinite(U_max):
                u = float(np.clip(raw_u, -U_max, U_max))
                sat = 1.0 if abs(raw_u) >= U_max else 0.0
            else:
                u = raw_u
                sat = 0.0

            # 2. Execute at p_t
            zeta = rng.normal(0.0, sigma_F)
            eps = rng.normal(0.0, sigma_eps)
            dF_t = rho_F * dF + zeta
            x_t = a * x + kappa * J * u + eps
            dp_t = dF_t + (x_t - x)

            # 3. Strictly causal gradient for date-(t-1) order evaluated at dp_t
            if t > 0 and sat_prev < 0.5:
                grad = y_prev * (dp_t - c * u_prev)
                w = float(np.clip(w + alpha_lr * np.clip(grad, -50.0, 50.0), -25.0, 25.0))

            # 4. Advance state
            y_next = r * y + dp_t
            u_prev, y_prev, sat_prev = u, y, sat
            dF, x, y = dF_t, x_t, y_next

            if abs(x) > 1e5 or not np.isfinite(x):
                diverged = True
                break

            xs[t] = x
            dps[t] = dp_t
            phis[t] = kappa * J * w
            sats[t] = sat

        if diverged:
            var_x_list.append(np.inf)
            var_dp_list.append(np.inf)
            final_phi_list.append(np.inf)
            schur_breach_list.append(1.0)
            sat_rate_list.append(0.0)
            diverge_list.append(1.0)
        else:
            var_x_list.append(float(np.var(xs[burn:])))
            var_dp_list.append(float(np.var(dps[burn:])))
            final_phi_list.append(float(np.mean(phis[-3000:])))
            schur_breach_list.append(1.0 if np.max(phis) >= Phi_max else 0.0)
            sat_rate_list.append(float(np.mean(sats[burn:])))
            diverge_list.append(0.0)

    finite_vx = [v for v in var_x_list if np.isfinite(v)]
    finite_vp = [v for v in var_dp_list if np.isfinite(v)]
    finite_phi = [v for v in final_phi_list if np.isfinite(v)]
    return {
        "U_max": None if not np.isfinite(U_max) else float(U_max),
        "J": int(J),
        "median_var_x": float(np.median(var_x_list)) if finite_vx else float("inf"),
        "q25_var_x": float(np.percentile(finite_vx, 25)) if len(finite_vx) == n_seeds else float("inf"),
        "q75_var_x": float(np.percentile(finite_vx, 75)) if len(finite_vx) == n_seeds else float("inf"),
        "median_var_dp": float(np.median(var_dp_list)) if finite_vp else float("inf"),
        "median_final_phi": float(np.median(finite_phi)) if finite_phi else float("inf"),
        "schur_breach_frac": float(np.mean(schur_breach_list)),
        "sat_rate": float(np.mean(sat_rate_list)),
        "diverge_frac": float(np.mean(diverge_list)),
    }


def simulate_nonid_capped(U2_agg_cap, policy="uniform_tax", tau_tx=2.0,
                          T_pre=3000, T_post=18000, burn_post=6000, n_seeds=24,
                          a=0.38, r2=0.85, rho_F=0.70, sigma_F=1.0, sigma_eps=1.0,
                          kappa=0.10, c1=0.0120, c2=0.01, J1=1, J2=10000,
                          alpha_lr1=0.002, alpha_lr2=5e-7):
    """
    Strictly causal discrete-time simulation of Theorem 6.4 (Population P_B) under
    aggregate slow-class order cap |J2 * u_{2,j,t}| <= U2_agg_cap.
    Note: alpha_lr2 * J2 * kappa = 5e-4 satisfies the Remark 6.2 averaging regime alpha_lr = o(J^{-1}).
    """
    pre_var_x = []
    post_var_x = []
    post_var_dp = []
    post_phi1 = []
    post_phi2 = []
    wake_frac = []
    sat2_rate = []
    diverge_list = []

    u2_per_desk_cap = U2_agg_cap / J2 if np.isfinite(U2_agg_cap) else np.inf
    T_tot = T_pre + T_post

    for seed in range(n_seeds):
        rng = np.random.default_rng(302600 + seed)
        dF = 0.0
        x = 0.0
        y1 = 0.0
        y2 = 0.0
        w1 = 5.872   # Phi_1* = 0.5872
        w2 = 0.0     # strictly dormant at tau=0

        u1_prev = 0.0
        y1_prev = 0.0
        u2_prev = 0.0
        y2_prev = 0.0
        sat2_prev = 0.0

        xs = np.zeros(T_tot)
        dps = np.zeros(T_tot)
        phi1s = np.zeros(T_tot)
        phi2s = np.zeros(T_tot)
        sats2 = np.zeros(T_tot)
        diverged = False

        for t in range(T_tot):
            in_post = (t >= T_pre)
            c1_eff = c1 + (tau_tx if in_post else 0.0)
            c2_eff = c2 + (tau_tx if in_post else 0.0)

            u1 = w1 * y1
            if in_post and policy == "targeted_halt":
                u2 = 0.0
                sat2 = 0.0
            else:
                raw_u2 = w2 * y2
                if np.isfinite(u2_per_desk_cap):
                    u2 = float(np.clip(raw_u2, -u2_per_desk_cap, u2_per_desk_cap))
                    sat2 = 1.0 if abs(raw_u2) >= u2_per_desk_cap else 0.0
                else:
                    u2 = raw_u2
                    sat2 = 0.0

            zeta = rng.normal(0.0, sigma_F)
            eps = rng.normal(0.0, sigma_eps)
            dF_t = rho_F * dF + zeta
            x_t = a * x + kappa * (J1 * u1 + J2 * u2) + eps
            dp_t = dF_t + (x_t - x)

            if t > 0:
                g1 = y1_prev * (dp_t - c1_eff * u1_prev)
                w1 = float(np.clip(w1 + alpha_lr1 * np.clip(g1, -50.0, 50.0), -20.0, 20.0))

                if not (in_post and policy == "targeted_halt"):
                    if sat2_prev < 0.5:
                        g2 = y2_prev * (dp_t - c2_eff * u2_prev)
                        w2 = float(np.clip(w2 + alpha_lr2 * np.clip(g2, -50.0, 50.0), 0.0, 0.05))

            y1_next = dp_t
            y2_next = r2 * y2 + dp_t
            u1_prev, y1_prev = u1, y1
            u2_prev, y2_prev, sat2_prev = u2, y2, sat2
            dF, x, y1, y2 = dF_t, x_t, y1_next, y2_next

            if abs(x) > 1e5 or not np.isfinite(x):
                diverged = True
                break

            xs[t] = x
            dps[t] = dp_t
            phi1s[t] = kappa * J1 * w1
            phi2s[t] = kappa * J2 * w2
            sats2[t] = sat2

        pre_var_x.append(float(np.var(xs[500:T_pre])))
        if diverged:
            post_var_x.append(np.inf)
            post_var_dp.append(np.inf)
            post_phi1.append(np.inf)
            post_phi2.append(np.inf)
            wake_frac.append(1.0)
            sat2_rate.append(0.0)
            diverge_list.append(1.0)
        else:
            post_var_x.append(float(np.var(xs[T_pre + burn_post:])))
            post_var_dp.append(float(np.var(dps[T_pre + burn_post:])))
            post_phi1.append(float(np.mean(phi1s[-3000:])))
            post_phi2.append(float(np.mean(phi2s[-3000:])))
            wake_frac.append(1.0 if np.max(phi2s[T_pre:]) > 0.1 else 0.0)
            sat2_rate.append(float(np.mean(sats2[T_pre + burn_post:])))
            diverge_list.append(0.0)

    finite_pvx = [v for v in post_var_x if np.isfinite(v)]
    finite_phi2 = [v for v in post_phi2 if np.isfinite(v)]
    return {
        "U2_agg_cap": None if not np.isfinite(U2_agg_cap) else float(U2_agg_cap),
        "policy": policy,
        "median_pre_var_x": float(np.median(pre_var_x)),
        "median_post_var_x": float(np.median(post_var_x)) if finite_pvx else float("inf"),
        "q25_post_var_x": float(np.percentile(finite_pvx, 25)) if len(finite_pvx) == n_seeds else float("inf"),
        "q75_post_var_x": float(np.percentile(finite_pvx, 75)) if len(finite_pvx) == n_seeds else float("inf"),
        "median_post_var_dp": float(np.median([v for v in post_var_dp if np.isfinite(v)])) if finite_pvx else float("inf"),
        "median_post_phi1": float(np.median([v for v in post_phi1 if np.isfinite(v)])) if finite_pvx else float("inf"),
        "median_post_phi2": float(np.median(finite_phi2)) if finite_phi2 else float("inf"),
        "wake_frac": float(np.mean(wake_frac)),
        "sat2_rate": float(np.mean(sat2_rate)),
        "diverge_frac": float(np.mean(diverge_list)),
    }


def main():
    print("Running Panel A: Regime II (Theorem 6.2) with hard per-desk order caps...")
    baseline_j1 = simulate_regime2_capped(np.inf, J=1)
    print(f"  J=1 stable baseline: Var(x)={baseline_j1['median_var_x']:.3f}, "
          f"final_Phi={baseline_j1['median_final_phi']:.4f}, breach={baseline_j1['schur_breach_frac']:.2f}")

    caps_A = [1.0, 2.0, 4.0, 8.0, 16.0, 32.0, np.inf]
    res_A = []
    for cap in caps_A:
        r = simulate_regime2_capped(cap, J=2)
        res_A.append(r)
        print(f"  J=2 U_max={cap}: Var(x)={r['median_var_x']:.2f}, final_Phi={r['median_final_phi']:.3f}, "
              f"breach={r['schur_breach_frac']:.2f}, sat={r['sat_rate']:.2f}, div={r['diverge_frac']:.2f}")

    print("\nRunning Panel B: Uniform-tax awakening (Theorem 6.4) with aggregate slow-class order caps...")
    caps_B = [2.0, 5.0, 10.0, 20.0, 40.0, np.inf]
    res_B_tax = []
    for cap in caps_B:
        r = simulate_nonid_capped(cap, policy="uniform_tax")
        res_B_tax.append(r)
        print(f"  Tax U2_cap={cap}: pre_Var(x)={r['median_pre_var_x']:.2f}, post_Var(x)={r['median_post_var_x']:.2f}, "
              f"Phi1={r['median_post_phi1']:.3f}, Phi2={r['median_post_phi2']:.3f}, "
              f"wake={r['wake_frac']:.2f}, sat={r['sat2_rate']:.2f}, div={r['diverge_frac']:.2f}")

    res_B_halt = simulate_nonid_capped(np.inf, policy="targeted_halt")
    print(f"  Targeted Halt: pre_Var(x)={res_B_halt['median_pre_var_x']:.2f}, "
          f"post_Var(x)={res_B_halt['median_post_var_x']:.2f}, Phi1={res_B_halt['median_post_phi1']:.3f}")

    out = {
        "panel_A_baseline_J1": baseline_j1,
        "panel_A_J2_caps": res_A,
        "panel_B_uniform_tax_caps": res_B_tax,
        "panel_B_targeted_halt": res_B_halt,
    }
    with open("results_sec6_position_caps.json", "w") as f:
        json.dump(out, f, indent=2)

    # Plot publication-grade 2-panel vector PDF
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 8.5,
        "axes.titlesize": 9.2,
        "axes.labelsize": 8.5,
        "legend.fontsize": 7.3,
        "xtick.labelsize": 8.0,
        "ytick.labelsize": 8.0,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.95), dpi=300)

    # Panel A
    fin_A = [r for r in res_A if r["U_max"] is not None]
    xs_A = [r["U_max"] for r in fin_A]
    ys_A = [r["median_var_x"] for r in fin_A]
    q25_A = [r["q25_var_x"] for r in fin_A]
    q75_A = [r["q75_var_x"] for r in fin_A]

    ax1.fill_between(xs_A, q25_A, q75_A, color="#C0392B", alpha=0.18)
    ax1.plot(xs_A, ys_A, "-o", color="#C0392B", lw=1.6, ms=4.5, label=r"$J=2$ capped adaptive desks")
    ax1.axhline(baseline_j1["median_var_x"], color="#1F618D", ls="--", lw=1.3,
                label=rf"$J=1$ stable ($\mathrm{{Var}}(x)={baseline_j1['median_var_x']:.2f}$)")
    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Per-desk hard order cap $U_{\max}$")
    ax1.set_ylabel(r"Post-learning $\mathrm{Var}(x_t)$ (log scale)")
    ax1.set_title("Panel A: Regime II escape under order caps", fontweight="bold", pad=6)
    ax1.grid(True, which="major", alpha=0.25, ls=":")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    # Panel B
    fin_B = [r for r in res_B_tax if r["U2_agg_cap"] is not None]
    xs_B = [r["U2_agg_cap"] for r in fin_B]
    ys_B = [r["median_post_var_x"] for r in fin_B]
    q25_B = [r["q25_post_var_x"] for r in fin_B]
    q75_B = [r["q75_post_var_x"] for r in fin_B]
    pre_ref = float(np.median([r["median_pre_var_x"] for r in fin_B]))

    ax2.fill_between(xs_B, q25_B, q75_B, color="#D35400", alpha=0.18)
    ax2.plot(xs_B, ys_B, "-s", color="#D35400", lw=1.6, ms=4.5, label=r"Uniform tax ($\tau_{\mathrm{tx}}=2.0$)")
    ax2.axhline(pre_ref, color="#566573", ls=":", lw=1.3,
                label=rf"Pre-policy ($\mathrm{{Var}}(x)={pre_ref:.2f}$)")
    ax2.axhline(res_B_halt["median_post_var_x"], color="#1E8449", ls="--", lw=1.3,
                label=rf"Targeted slow halt ($\mathrm{{Var}}(x)={res_B_halt['median_post_var_x']:.2f}$)")
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Aggregate slow-class order cap $U_{2,\max}^{\mathrm{agg}}$")
    ax2.set_ylabel(r"Post-policy $\mathrm{Var}(x_t)$ (log scale)")
    ax2.set_title("Panel B: Tax awakening under order caps", fontweight="bold", pad=6)
    ax2.grid(True, which="major", alpha=0.25, ls=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    fig.tight_layout(pad=1.0)
    fig.savefig("fig_sec6_position_caps.pdf", bbox_inches="tight")
    plt.close(fig)
    print("\nSaved results_sec6_position_caps.json and fig_sec6_position_caps.pdf")


if __name__ == "__main__":
    main()
