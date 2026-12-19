"""
Frontier Paradigm Benchmark — Certifiable Market Design for Adaptive Markets (v37).

Purely endogenous non-Gaussian (Student-t, df=4), nonlinear square-root price impact
Phi(Q) = kappa * sign(Q) * |Q|^(1/2), adaptive online projected-gradient sleeves with
exact next-period return P&L pi_{k,t} = u_{k,t} * Delta p_{t+1} - (c_k / 2) u_{k,t}^2 - tau(.),
and multi-strategy background desks with configurable zero-atom mass p_atom = P(u0 = 0).

No ad hoc crowding penalties are injected; dormant-sleeve awakening emerges endogenously
from square-root price impact and next-period return mean reversion when a fee suppresses w1.
Under net_l1, both sleeves net symmetrically against total firm flow u_net = u0 + u1 + u2.
"""

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT_DIR = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT_DIR / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
SCRIPT_DIR = Path(__file__).resolve().parent


def sqrt_impact(q: float, kappa: float = 0.85) -> float:
    return kappa * np.sign(q) * np.sqrt(abs(q))


def simulate_market(
    regime: str,
    population: str,
    seed: int,
    T: int = 5800,
    T_burn: int = 200,
    T_pre: int = 1450,
    p0_atom: float = 0.0,
    tau_q: float = 0.28,
    tau_1: float = 0.45,
    kappa: float = 0.85,
):
    """
    Simulate an adaptive nonlinear-impact market with Student-t (df=4) shocks.
    population in {"P_A", "P_B"}:
      P_A: active fast adaptive sleeve (w1) + background desk (u0)
      P_B: identical to P_A + dormant slow adaptive sleeve (w2 >= 0, initialized at 0)
    regime in {"none", "smooth_quad", "net_l1", "gross_l1"}:
      applied at t >= T_pre.
    """
    rng = np.random.default_rng(seed)
    # Heavy-tailed Student-t (df=4), rescaled to unit variance (Var(t_4) = 2)
    eps_F = rng.standard_t(df=4, size=T) / np.sqrt(2.0)
    xi = rng.standard_t(df=4, size=T) / np.sqrt(2.0) * 0.35
    # Background desk u0: zero with prob p0_atom, else continuous Student-t(df=5)
    u0_mask = (rng.random(T) >= p0_atom).astype(float)
    u0_raw = rng.standard_t(df=5, size=T) / np.sqrt(5.0 / 3.0) * 0.55
    u0 = u0_mask * u0_raw

    rho_F = 0.72
    a_x = 0.25
    beta_F = 0.65
    r1, r2 = 0.15, 0.85

    # Adaptive weights (w1 near unregulated interior equilibrium; w2 starts dormant)
    w1 = 2.85
    w2 = 0.00
    lr1 = 0.010
    lr2 = 0.025
    c1, c2 = 0.012, 0.005  # intrinsic quadratic trading frictions

    # Batch-averaged Huber-clipped online gradient for slow sleeve (window B=250)
    # to suppress heavy-tailed Student-t4 reflection noise at w2=0.
    B_win = 250
    grad2_buf = []
    thresh2_buf = []

    x_hist = np.zeros(T)
    w1_hist = np.zeros(T)
    w2_hist = np.zeros(T)

    g_F = 0.0
    F_prev = 0.0
    p_prev = 0.0
    x_prev = 0.0
    y1 = 0.0
    y2 = 0.0

    # Previous-period trade state for exact next-period return P&L: u_{k,t-1} * dp_t
    has_prev_trade = False
    prev_y1 = 0.0
    prev_y2 = 0.0
    prev_u0 = 0.0
    prev_u1 = 0.0
    prev_u2 = 0.0
    prev_active_fee = False

    for t in range(T):
        g_F = rho_F * g_F + 0.55 * eps_F[t]
        dF = g_F
        F_t = F_prev + dF

        u1 = w1 * y1
        u2 = (w2 * y2) if population == "P_B" else 0.0
        Q_t = xi[t] + u0[t] + u1 + u2

        # Nonlinear square-root impact + mean-reverting inventory pricing error
        x_t = a_x * x_prev + sqrt_impact(Q_t, kappa=kappa) - beta_F * dF
        p_t = F_t + x_t
        dp_t = p_t - p_prev

        x_hist[t] = x_t
        w1_hist[t] = w1
        w2_hist[t] = w2

        # Realized next-period P&L for trades placed at t-1: u_{k,t-1} * dp_t
        if has_prev_trade and t >= T_burn:
            u_net_prev = prev_u0 + prev_u1 + prev_u2

            # Fast sleeve online gradient (purely endogenous)
            grad1 = prev_y1 * dp_t - c1 * w1 * (prev_y1 ** 2)
            if prev_active_fee:
                if regime == "smooth_quad":
                    grad1 -= tau_q * prev_u1 * prev_y1
                elif regime == "net_l1":
                    if abs(u_net_prev) > 1e-12:
                        grad1 -= tau_1 * np.sign(u_net_prev) * prev_y1
                elif regime == "gross_l1":
                    if abs(prev_u1) > 1e-12:
                        grad1 -= tau_1 * np.sign(prev_u1) * prev_y1
            w1 = float(np.clip(w1 + lr1 * np.clip(grad1, -1.5, 1.5), 0.0, 3.2))

            # Slow sleeve online gradient (purely endogenous, symmetric firm-wide u_net)
            if population == "P_B":
                gross_margin = prev_y2 * dp_t - c2 * w2 * (prev_y2 ** 2)
                fee_grad = 0.0
                kink_thresh = 0.0
                if prev_active_fee:
                    if regime == "smooth_quad":
                        fee_grad = tau_q * prev_u2 * prev_y2
                    elif regime == "net_l1":
                        if abs(u_net_prev) > 1e-12:
                            fee_grad = tau_1 * np.sign(u_net_prev) * prev_y2
                        else:
                            kink_thresh = tau_1 * abs(prev_y2)
                    elif regime == "gross_l1":
                        if w2 == 0.0:
                            kink_thresh = tau_1 * abs(prev_y2)
                        else:
                            fee_grad = tau_1 * np.sign(prev_u2) * prev_y2

                grad2_buf.append(float(np.clip(gross_margin - fee_grad, -1.0, 1.0)))
                thresh2_buf.append(kink_thresh)

                if len(grad2_buf) == B_win:
                    mean_g = float(np.mean(grad2_buf))
                    mean_th = float(np.mean(thresh2_buf))
                    grad2_buf.clear()
                    thresh2_buf.clear()
                    if w2 == 0.0:
                        if mean_g > mean_th:
                            w2 = float(np.clip(w2 + lr2 * B_win * (mean_g - mean_th), 0.0, 4.0))
                    else:
                        w2 = float(np.clip(w2 + lr2 * B_win * mean_g, 0.0, 4.0))

        # Save current-period trade state for next-period mark-to-market
        has_prev_trade = True
        prev_y1 = y1
        prev_y2 = y2
        prev_u0 = u0[t]
        prev_u1 = u1
        prev_u2 = u2
        prev_active_fee = (t >= T_pre)

        # Update EMA signals using realized return dp_t
        y1 = r1 * y1 + (1.0 - r1) * dp_t
        y2 = r2 * y2 + (1.0 - r2) * dp_t
        F_prev = F_t
        p_prev = p_t
        x_prev = x_t

    pre = slice(T_burn, T_pre)
    post = slice(T_pre + 1800, T)
    return {
        "pre_var_x": float(np.var(x_hist[pre])),
        "post_var_x": float(np.var(x_hist[post])),
        "pre_w1": float(np.mean(w1_hist[pre])),
        "post_w1": float(np.mean(w1_hist[post])),
        "pre_w2": float(np.mean(w2_hist[pre])),
        "post_w2": float(np.mean(w2_hist[post])),
        "max_pre_w2": float(np.max(w2_hist[:T_pre])),
        "woke_post": bool(np.mean(w2_hist[post]) > 0.05),
    }


def verify_clarke_atom_law(seed: int = 20261218):
    """Verify exact Clarke subdifferential half-width p_atom * E[|s| | u0 = 0] via Monte Carlo."""
    rng = np.random.default_rng(seed)
    N = 200_000
    y = rng.standard_t(df=4, size=N) / np.sqrt(2.0)
    u_cont = rng.standard_t(df=5, size=N) / np.sqrt(5.0 / 3.0) * 0.55
    eps = 1e-4

    rows = []
    for p0 in [0.0, 0.25, 0.50, 0.75, 1.0]:
        is_atom = rng.random(N) < p0
        u0 = np.where(is_atom, 0.0, u_cont)
        f_plus = np.mean(np.abs(u0 + eps * y))
        f_zero = np.mean(np.abs(u0))
        f_minus = np.mean(np.abs(u0 - eps * y))
        d_right = (f_plus - f_zero) / eps
        d_left = (f_zero - f_minus) / eps
        emp_halfwidth = 0.5 * (d_right - d_left)
        emp_center = 0.5 * (d_right + d_left)
        ey_abs = float(np.mean(np.abs(y)))
        theo_halfwidth = p0 * ey_abs
        rows.append({
            "p0": p0,
            "d_left": float(d_left),
            "d_right": float(d_right),
            "emp_center": float(emp_center),
            "emp_halfwidth": float(emp_halfwidth),
            "theo_halfwidth": float(theo_halfwidth),
            "abs_err": float(abs(emp_halfwidth - theo_halfwidth)),
        })
    return rows


def main():
    seeds = list(range(40))
    regimes = ["none", "smooth_quad", "net_l1", "gross_l1"]
    summary = {}

    for reg in regimes:
        pa_runs = [simulate_market(reg, "P_A", s) for s in seeds]
        pb_runs = [simulate_market(reg, "P_B", s) for s in seeds]

        pre_gap = [abs(a["pre_var_x"] - b["pre_var_x"]) for a, b in zip(pa_runs, pb_runs)]
        post_gap = [abs(a["post_var_x"] - b["post_var_x"]) for a, b in zip(pa_runs, pb_runs)]
        var_ratio_pb = [b["post_var_x"] / a["post_var_x"] for a, b in zip(pa_runs, pb_runs)]

        summary[reg] = {
            "pre_var_x_PA": float(np.mean([a["pre_var_x"] for a in pa_runs])),
            "pre_var_x_PB": float(np.mean([b["pre_var_x"] for b in pb_runs])),
            "max_pre_gap": float(np.max(pre_gap)),
            "max_pre_w2_PB": float(np.max([b["max_pre_w2"] for b in pb_runs])),
            "post_var_x_PA": float(np.mean([a["post_var_x"] for a in pa_runs])),
            "post_var_x_PB": float(np.mean([b["post_var_x"] for b in pb_runs])),
            "mean_post_cert_gap": float(np.mean(post_gap)),
            "mean_var_ratio_PB_over_PA": float(np.mean(var_ratio_pb)),
            "overshoot_pct": float(100.0 * (np.mean([b["post_var_x"] for b in pb_runs]) / np.mean([a["post_var_x"] for a in pa_runs]) - 1.0)),
            "post_w1_PA": float(np.mean([a["post_w1"] for a in pa_runs])),
            "post_w1_PB": float(np.mean([b["post_w1"] for b in pb_runs])),
            "pre_w2_PB": float(np.mean([b["pre_w2"] for b in pb_runs])),
            "post_w2_PB": float(np.mean([b["post_w2"] for b in pb_runs])),
            "wake_rate_PB": float(np.mean([b["woke_post"] for b in pb_runs])),
        }

    # Atom sweep under net_l1 (symmetric u_net = u0 + u1 + u2)
    atom_sim = []
    for p0 in [0.0, 0.25, 0.50, 0.75, 1.0]:
        pa_r = [simulate_market("net_l1", "P_A", s, p0_atom=p0) for s in range(24)]
        pb_r = [simulate_market("net_l1", "P_B", s, p0_atom=p0) for s in range(24)]
        atom_sim.append({
            "p0": p0,
            "post_w1_PA": float(np.mean([a["post_w1"] for a in pa_r])),
            "post_w2_PB": float(np.mean([b["post_w2"] for b in pb_r])),
            "wake_rate_PB": float(np.mean([b["woke_post"] for b in pb_r])),
            "cert_gap": float(np.mean([abs(a["post_var_x"] - b["post_var_x"]) for a, b in zip(pa_r, pb_r)])),
        })

    clarke_rows = verify_clarke_atom_law()

    results = {
        "regimes": summary,
        "clarke_atom_law": clarke_rows,
        "atom_sim_net_l1": atom_sim,
    }
    (SCRIPT_DIR / "frontier_benchmark_results.json").write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))

    # --- Figure 1 ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))
    labels = ["No Fee\n($\\tau\\equiv 0$)", "Smooth Quad.\n($\\tau'(0)=0$)", "Netted $L_1$\n($p_{\\mathrm{atom}}=0$)", "Gross Sleeve $L_1$\n(Protocol)"]
    x = np.arange(len(labels))
    w = 0.36

    pa_v = [summary[r]["post_var_x_PA"] for r in regimes]
    pb_v = [summary[r]["post_var_x_PB"] for r in regimes]
    ax1.bar(x - w/2, pa_v, w, label=r"Observed $\mathcal{P}_A$ (no dormant)", color="#2b5c8f")
    ax1.bar(x + w/2, pb_v, w, label=r"Twin $\mathcal{P}_B$ (dormant slow sleeve)", color="#c94c4c")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylabel(r"Post-policy $\mathrm{Var}(x_t)$", fontsize=9.5)
    ax1.set_title("(a) Endogenous Certifiability Gap ($\\sqrt{|Q|}$ Impact)", fontsize=10)
    ax1.legend(frameon=False, fontsize=8)
    ax1.grid(axis="y", alpha=0.25)

    w2_vals = [summary[r]["post_w2_PB"] for r in regimes]
    wake_pct = [100.0 * summary[r]["wake_rate_PB"] for r in regimes]
    bars = ax2.bar(x, w2_vals, 0.5, color=["#6b7280", "#d97706", "#dc2626", "#15803d"])
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.5)
    ax2.set_ylabel(r"Post-policy slow weight $\bar{w}_2$ in $\mathcal{P}_B$", fontsize=9.5)
    ax2.set_title("(b) Endogenous Awakening (Student-$t_4$ Shocks)", fontsize=10)
    ax2.grid(axis="y", alpha=0.25)
    for b, pct in zip(bars, wake_pct):
        ax2.text(b.get_x() + b.get_width()/2, b.get_height() + 0.02, f"{pct:.0f}%", ha="center", va="bottom", fontsize=8.5, fontweight="bold")
    ax2.set_ylim(0, max(w2_vals) * 1.25 + 0.12)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig_frontier_certifiability.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- Figure 2 ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.5))
    p0s = [r["p0"] for r in clarke_rows]
    emp_hw = [r["emp_halfwidth"] for r in clarke_rows]
    theo_hw = [r["theo_halfwidth"] for r in clarke_rows]
    ax1.plot(p0s, theo_hw, "-", color="#1f2937", lw=2.0, label=r"Exact Clarke law: $p_{\mathrm{atom}}\,\mathbb{E}[|s| \mid u_0=0]$")
    ax1.scatter(p0s, emp_hw, color="#dc2626", s=45, zorder=5, label="Monte Carlo ($N=2\\times 10^5$, $t_4$)")
    ax1.set_xlabel(r"Background-flow zero-atom mass $p_{\mathrm{atom}} = \mathbb{P}(u_0 = 0)$", fontsize=9)
    ax1.set_ylabel(r"Clarke subdifferential half-width at $w=0$", fontsize=9)
    ax1.set_title("(a) Model-Free Kink Shrinkage Law", fontsize=10)
    ax1.legend(frameon=False, fontsize=8)
    ax1.grid(alpha=0.25)

    sim_p0 = [r["p0"] for r in atom_sim]
    sim_w2 = [r["post_w2_PB"] for r in atom_sim]
    ax2.plot(sim_p0, sim_w2, "o-", color="#2b5c8f", lw=2.0)
    ax2.set_xlabel(r"Background-flow zero-atom mass $p_{\mathrm{atom}} = \mathbb{P}(u_0 = 0)$", fontsize=9)
    ax2.set_ylabel(r"Post-policy slow weight $\bar{w}_2$ (Netted $L_1$)", fontsize=9)
    ax2.set_title("(b) Netted-$L_1$ Awakening vs. Zero-Atom Mass $p_{\mathrm{atom}}$", fontsize=10)
    ax2.grid(alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig_frontier_atom_kink.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Saved figures successfully.")


if __name__ == "__main__":
    main()
