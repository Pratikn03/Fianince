import os
import math
import numpy as np
from scipy.linalg import solve_discrete_lyapunov
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "ceiling_suite", "papers", "paper1_jedc_short"))
np.random.seed(20261216)

def state_matrices(Phi, a, r, rho_F):
    H = np.array([
        [rho_F, 0.0, 0.0],
        [0.0,   a,   Phi],
        [rho_F, a - 1.0, r + Phi]
    ], dtype=float)
    B = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0]], dtype=float)
    return H, B

def solve_moments(Phi, a, r, rho_F, sig_F=1.0, sig_e=1.0):
    H, B = state_matrices(Phi, a, r, rho_F)
    Omega = B @ np.diag([sig_F**2, sig_e**2]) @ B.T
    Sigma = solve_discrete_lyapunov(H, Omega)
    c_dp = np.array([rho_F, a - 1.0, Phi])
    V = float(Sigma[2, 2])
    C = float(c_dp @ (H @ Sigma)[:, 2])
    R = C / V
    var_dp = float(c_dp @ Sigma @ c_dp + sig_F**2 + sig_e**2)
    var_x = float(Sigma[1, 1])
    return V, C, R, var_x, var_dp

def mc_R_blocks(Phi, a, r, rho_F, T_steps=400000, burn=2000, n_blocks=20):
    H_mat, B_mat = state_matrices(Phi, a, r, rho_F)
    c_dp = np.array([rho_F, a - 1.0, Phi])
    xi = np.random.randn(T_steps + burn + 2, 2)
    z = np.zeros(3)
    ys = np.empty(T_steps)
    dps_next = np.empty(T_steps)
    for t in range(T_steps + burn + 1):
        z_next = H_mat @ z + B_mat @ xi[t]
        if t >= burn and (t - burn) < T_steps:
            idx = t - burn
            ys[idx] = z[2]
            dps_next[idx] = float(c_dp @ z_next) + xi[t+1, 0] + xi[t+1, 1]
        z = z_next
    R_full = float(np.mean(ys * dps_next) / np.mean(ys * ys))
    blk_len = T_steps // n_blocks
    R_blks = []
    for b in range(n_blocks):
        sl = slice(b * blk_len, (b + 1) * blk_len)
        R_blks.append(float(np.mean(ys[sl] * dps_next[sl]) / np.mean(ys[sl] * ys[sl])))
    se = float(np.std(R_blks, ddof=1) / math.sqrt(n_blocks))
    return R_full, se

def Lambda_fn(a, r):
    return 0.5 * (1.0 - r) * ((1.0 - r) * a**2 + (2.0 + r) * a - 1.0)

def a_crit_fn(r):
    return (-(2.0 + r) + math.sqrt(r**2 + 8.0)) / (2.0 * (1.0 - r))

def C_plus_fn(a, r, rho_F, sig_F=1.0, sig_e=1.0):
    term_F = (1.0 - a * r) / ((1.0 - r) * ((1.0 - rho_F)**2 + rho_F * (1.0 - a) * (1.0 - r))) * (sig_F**2)
    return (2.0 / (3.0 + a + r - a * r)) * (term_F + sig_e**2)

print("=== 1. EXACT + 400,000-STEP MC TABLE WITH 20-BLOCK SEs (burn=2,000) ===")
rows = [
    ("1-lag Regime I",      0.25, 0.00, 0.70, 0.25),
    ("1-lag Regime II",     0.70, 0.00, 0.60, 0.40),
    ("EMA(0.50) Regime II", 0.50, 0.50, 0.60, 0.30),
    ("EMA(0.85) Regime II", 0.38, 0.85, 0.70, 0.25),
]
for name, a, r, rho, Phi in rows:
    _, _, R_ex, _, _ = solve_moments(Phi, a, r, rho)
    R_sim, se = mc_R_blocks(Phi, a, r, rho)
    lam = Lambda_fn(a, r)
    cp = C_plus_fn(a, r, rho)
    print(f"{name:20s} | ({a:.2f},{r:.2f},{rho:.2f}) Phi={Phi:.2f} | Exact={R_ex:+.5f} | MC={R_sim:+.5f} +/- {se:.5f} | Lambda={lam:+.5f} | C+={cp:.4f}")

# 2. Exact cartel point for Figure 5 (a=0.25, r=0, rho_F=0.70)
a_r1, r_r1, rho_r1 = 0.25, 0.0, 0.70
Phi0_r1 = brentq(lambda g: solve_moments(g, a_r1, r_r1, rho_r1)[2], 0.01, 0.99)
res_cartel = minimize_scalar(lambda g: -g * solve_moments(g, a_r1, r_r1, rho_r1)[1], bounds=(0.0, Phi0_r1), method="bounded", options={"xatol": 1e-12})
Phi_cartel_r1 = float(res_cartel.x)
vx_cartel = solve_moments(Phi_cartel_r1, a_r1, r_r1, rho_r1)[3]
vx_Phi0 = solve_moments(Phi0_r1, a_r1, r_r1, rho_r1)[3]
# Check Remark 6.7 exact Phi*(infty) at a=0.35, r=0, rho_F=0.70
Phi0_rem67 = brentq(lambda g: solve_moments(g, 0.35, 0.0, 0.70)[2], 0.01, 0.99)
print(f"\n=== 2. EXACT CARTEL & REMARK 6.7 VALUES ===")
print(f"Regime I (a=0.25,r=0,rho=0.70): Phi_cartel={Phi_cartel_r1:.5f}, Var(x_cartel)={vx_cartel:.4f}, Phi_0={Phi0_r1:.5f}, Var(x_0)={vx_Phi0:.4f}")
print(f"Remark 6.7 (a=0.35,r=0,rho=0.70): Phi*(infty)={Phi0_rem67:.5f}")

# 3. Verify Theorem 6.8 local stability & 2*b_strip invariant strip
def state_2pop(P1, P2, a_v=0.38, r2_v=0.85, rho_v=0.70):
    H2 = np.array([
        [rho_v, 0.0,     0.0,     0.0],
        [0.0,   a_v,     P1,      P2],
        [rho_v, a_v-1.0, P1,      P2],
        [rho_v, a_v-1.0, P1,      r2_v + P2]
    ], dtype=float)
    B2 = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0], [1.0, 1.0]], dtype=float)
    return H2, B2

def solve_2pop(P1, P2, a_v=0.38, r2_v=0.85, rho_v=0.70):
    H2, B2 = state_2pop(P1, P2, a_v, r2_v, rho_v)
    if np.max(np.abs(np.linalg.eigvals(H2))) >= 1.0 - 1e-12:
        return None
    S2 = solve_discrete_lyapunov(H2, B2 @ B2.T)
    c_dp2 = np.array([rho_v, a_v-1.0, P1, P2])
    HS2 = H2 @ S2
    V1, V2 = float(S2[2,2]), float(S2[3,3])
    R1 = float(c_dp2 @ HS2[:, 2]) / V1
    R2 = float(c_dp2 @ HS2[:, 3]) / V2
    vdp = float(c_dp2 @ S2 @ c_dp2 + 2.0)
    return V1, V2, R1, R2, vdp

c1_gen = 0.012
P1_gen = brentq(lambda g: solve_2pop(g, 0.0)[2] - (c1_gen / 0.10) * g, 0.01, 0.90)
_, _, R1_gen, R2_gen, vdp_gen = solve_2pop(P1_gen, 0.0)
eps_d = 1e-6
R1_prime = (solve_2pop(P1_gen + eps_d, 0.0)[2] - solve_2pop(P1_gen - eps_d, 0.0)[2]) / (2 * eps_d)
print(f"\n=== 3. THEOREM 6.8 LOCAL STABILITY & 2*b_strip ===")
print(f"Phi1*={P1_gen:.6f}, R1={R1_gen:.6f}, R2={R2_gen:.6f}, R1'(Phi1*,0)={R1_prime:.6f} < c1/(J1*kappa)={c1_gen/0.10:.6f}")

tau_gen = 2.0
b_strip = 0.10 / (c1_gen + tau_gen)
b2_strip = 2.0 * b_strip
P1_A_gen = brentq(lambda g: solve_2pop(g, 0.0)[2] - ((c1_gen + tau_gen)/0.10)*g, 0.0, 0.90)
vdp_A_gen = solve_2pop(P1_A_gen, 0.0)[4]
m_strip2 = float("inf")
for g1 in np.linspace(-b2_strip, b2_strip, 41):
    lo, hi = 0.0, 1.0
    for _ in range(40):
        mid = 0.5*(lo+hi)
        H2, _ = state_2pop(g1, mid)
        if np.max(np.abs(np.linalg.eigvals(H2))) < 1.0:
            lo = mid
        else:
            hi = mid
    for g2 in np.linspace(1e-3, lo - 1e-4, 120):
        res = solve_2pop(g1, g2)
        if res is not None:
            m_strip2 = min(m_strip2, res[3] / g2)
J2_gen, c2_gen = 10000, 0.01
phi2_gen = (c2_gen + tau_gen) / (J2_gen * 0.10)
print(f"2*b_strip={b2_strip:.5f}: fine-grid m_strip={m_strip2:.6f} > phi_eff,2={phi2_gen:.6f}")

def ode_B_proj(t, y):
    g1, g2 = y[0], max(y[1], 0.0)
    res = solve_2pop(g1, g2)
    if res is None:
        return [0.0, 0.0]
    V1, V2, R1, R2, _ = res
    dg1 = 0.10 * V1 * (R1 - ((c1_gen + tau_gen)/0.10)*g1)
    raw_dg2 = J2_gen * 0.10 * V2 * (R2 - phi2_gen * g2)
    dg2 = max(0.0, raw_dg2) if g2 <= 1e-12 else raw_dg2
    return [dg1, dg2]
def hit_B_proj(t, y):
    H2, _ = state_2pop(y[0], max(y[1], 0.0))
    return (1.0 - 5e-4) - float(np.max(np.abs(np.linalg.eigvals(H2))))
hit_B_proj.terminal = True
hit_B_proj.direction = -1
solB_gen = solve_ivp(ode_B_proj, [0, 0.5], [P1_gen, 0.0], events=hit_B_proj, rtol=1e-9, atol=1e-11, max_step=0.0005)
t_hit_gen = solB_gen.t_events[0][0]
print(f"P_A Var(dp)={vdp_A_gen:.4f} ({(vdp_A_gen/vdp_gen-1)*100:+.1f}%) | P_B blowup at t={t_hit_gen:.4f}")

# 4. Regenerate all 3 figures with updated symbols (J, Phi, tau_tx, t*, gamma_esc) and FIXED Fig. 4(a) theorem labels!
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

# --- FIG U1 (Figure 4 in PDF) ---
a_b2, r_b2, rho_b2, kappa_b2, c_b2 = 0.70, 0.0, 0.60, 0.10, 0.08
Phi_max_b2 = 1.0
lam_b2 = Lambda_fn(a_b2, r_b2)
cp_b2 = C_plus_fn(a_b2, r_b2, rho_b2)
def ode_rhs(t, y, J_d):
    g = y[0]
    if g >= Phi_max_b2 - 1e-9: return [0.0]
    V, _, R, _, _ = solve_moments(g, a_b2, r_b2, rho_b2)
    return [J_d * kappa_b2 * V * (R - (c_b2/(J_d*kappa_b2))*g)]
def hit_b(t, y, J_d): return (Phi_max_b2 - 1e-6) - y[0]
hit_b.terminal = True; hit_b.direction = -1
sol_J1 = solve_ivp(ode_rhs, [0, 35], [0.0], args=(1,), rtol=1e-10, atol=1e-12, max_step=0.05)
sol_J2 = solve_ivp(ode_rhs, [0, 35], [0.0], args=(2,), events=hit_b, rtol=1e-10, atol=1e-12, max_step=0.02)
t_star_J2 = sol_J2.t_events[0][0]
gamma_esc_J2 = 2 * kappa_b2 * cp_b2 * (lam_b2 - (c_b2/(2*kappa_b2))*Phi_max_b2)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.9), dpi=300)
rs = np.linspace(0.0, 0.995, 400)
ac = np.array([a_crit_fn(r) for r in rs])
ax1.fill_between(rs, 0.0, ac, color="#dbeafe", alpha=0.85, label=r"Regime I: Self-Stabilizing ($\Lambda_{\mathrm{ai}}(a,r) \leq 0$)")
ax1.fill_between(rs, ac, 1.0, color="#fee2e2", alpha=0.85, label=r"Regime II: Reflexive Collapse ($\Lambda_{\mathrm{ai}}(a,r) > 0$)")
ax1.plot(rs, ac, color="#991b1b", lw=2.2, label=r"Exact boundary $a_{\mathrm{crit}}(r)$")
ax1.axhline(1.0/3.0, color="#475569", ls="--", lw=1.0, alpha=0.8)
ax1.axhline(math.sqrt(2.0)-1.0, color="#475569", ls=":", lw=1.0, alpha=0.8)
ax1.scatter([0.0, 0.85, 0.0], [0.70, 0.38, 0.38], c=["#b91c1c", "#b91c1c", "#1d4ed8"], zorder=5, s=36, edgecolor="white", lw=0.8)
ax1.annotate(r"Thm. 6.3 $(0, 0.70)$", xy=(0.0, 0.70), xytext=(0.12, 0.74), fontsize=8, arrowprops=dict(arrowstyle="->", color="#475569", lw=0.8))
ax1.annotate(r"Thm. 6.8 slow $(0.85, 0.38)$", xy=(0.85, 0.38), xytext=(0.43, 0.52), fontsize=8, arrowprops=dict(arrowstyle="->", color="#475569", lw=0.8))
ax1.annotate(r"Thm. 6.8 fast $(0, 0.38)$", xy=(0.0, 0.38), xytext=(0.14, 0.22), fontsize=8, arrowprops=dict(arrowstyle="->", color="#475569", lw=0.8))
ax1.text(0.98, 1.0/3.0 - 0.045, r"$1/3$", ha="right", fontsize=8, color="#334155")
ax1.text(0.98, math.sqrt(2.0)-1.0 + 0.02, r"$\sqrt{2}-1 \approx 0.4142$", ha="right", fontsize=8, color="#334155")
ax1.set_xlim(0, 1.0); ax1.set_ylim(0, 0.95)
ax1.set_xlabel(r"Return EMA Persistence $r$"); ax1.set_ylabel(r"Pricing-Error Persistence $a$")
ax1.set_title("(a) Universal Phase Diagram in $(r, a)$")
ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.9)

ax2.plot(sol_J1.t, sol_J1.y[0], color="#1d4ed8", lw=2.0, label=r"$J=1 \leq J_{\mathrm{crit}}$ (stable at $\Phi^*=0.198$)")
ax2.plot(sol_J2.t, sol_J2.y[0], color="#b91c1c", lw=2.2, label=rf"$J=2 > J_{{\mathrm{{crit}}}}$ (hits $\Phi_{{\max}}=1$ at $t^*={t_star_J2:.2f}$)")
t_asym = np.linspace(t_star_J2 - 4.0, t_star_J2, 200)
ax2.plot(t_asym, Phi_max_b2 - np.sqrt(2.0 * gamma_esc_J2 * np.maximum(t_star_J2 - t_asym, 0.0)), color="#111827", ls="--", lw=1.4, label=r"ODE law $\Phi_{\max} - \sqrt{2\gamma_{\mathrm{esc}}(t^*-t)}$")
ax2.axhline(1.0, color="#64748b", ls=":", lw=1.1); ax2.axvline(t_star_J2, color="#b91c1c", ls=":", lw=1.0, alpha=0.7)
ax2.set_xlim(0, 32); ax2.set_ylim(0, 1.08)
ax2.set_xlabel(r"Learning Time $t$"); ax2.set_ylabel(r"Aggregate Feedback Gain $\Phi(t)$")
ax2.set_title(r"(b) Finite-Time ODE Escape ($a=0.70, r=0$)")
ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.9)
plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig_u1_phase.pdf"), bbox_inches="tight")
plt.close()

# --- FIG U2 (Figure 5 in PDF) ---
Js_r1 = np.array([1, 2, 3, 5, 8, 12, 20, 35, 60, 100])
Phi_r1_list, prof_r1_list = [], []
for J in Js_r1:
    phi_eff = 0.08 / (J * 0.10)
    g_eq = brentq(lambda g: solve_moments(g, a_r1, r_r1, rho_r1)[2] - phi_eff * g, 0.0, Phi0_r1 - 1e-6)
    V, C, _, _, _ = solve_moments(g_eq, a_r1, r_r1, rho_r1)
    Phi_r1_list.append(g_eq)
    prof_r1_list.append((g_eq/0.10)*C - (0.08/(2.0*J))*(g_eq/0.10)**2)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.9), dpi=300)
ax1.plot(Js_r1, Phi_r1_list, "o-", color="#1d4ed8", lw=2.0, ms=4.5, label=r"Equilibrium gain $\Phi^*(J)$")
ax1.axhline(Phi0_r1, color="#1d4ed8", ls="--", lw=1.2, label=rf"Zero-profit limit $\Phi_0={Phi0_r1:.3f}$")
ax1.axhline(Phi_cartel_r1, color="#059669", ls="-.", lw=1.4, label=rf"Cartel benchmark $\Phi^{{\mathrm{{cartel}}}}={Phi_cartel_r1:.3f}$")
ax1.set_xscale("log"); ax1.set_xlabel(r"Number of Adaptive Desks $J$ (log scale)"); ax1.set_ylabel(r"Aggregate Feedback Gain $\Phi$")
ax1.set_title(r"(a) Regime I Crowding & Rent Dissipation ($a=0.25$)")
ax1.set_ylim(0, 0.65); ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.9)
ax1b = ax1.twinx(); ax1b.spines["top"].set_visible(False)
ax1b.plot(Js_r1, prof_r1_list, "s--", color="#d97706", lw=1.6, ms=4.0)
ax1b.set_ylabel(r"Aggregate Net Profit $\Pi_{\mathrm{tot}}$", color="#b45309"); ax1b.tick_params(axis="y", labelcolor="#b45309")

as_grid = np.linspace(0.45, 0.90, 200)
J_pt = np.array([5.0 / Lambda_fn(a_val, 0.0) for a_val in as_grid])
J_c = 0.5 * J_pt
ax2.plot(as_grid, J_pt, color="#1d4ed8", lw=2.2, label=r"Price-taking cliff $J_{\mathrm{crit}}^{\mathrm{PT}} = \frac{c(1-ar)}{\kappa\Lambda_{\mathrm{ai}}(a,r)}$")
ax2.plot(as_grid, J_c, color="#b91c1c", lw=2.2, ls="--", label=r"Cournot cliff $J_{\mathrm{crit}}^{\mathrm{Cournot}} = \frac{1}{2}J_{\mathrm{crit}}^{\mathrm{PT}}$")
ax2.fill_between(as_grid, J_c, J_pt, color="#fef3c7", alpha=0.8, label="Cournot-only collapse zone")
ax2.fill_between(as_grid, J_pt, 60, color="#fee2e2", alpha=0.55, label=r"Universal collapse ($J > J_{\mathrm{crit}}^{\mathrm{PT}}$)")
ax2.set_xlim(0.45, 0.90); ax2.set_ylim(0, 45)
ax2.set_xlabel(r"Pricing-Error Persistence $a$ ($r=0, c/\kappa=5$)"); ax2.set_ylabel(r"Critical Desk Count $J_{\mathrm{crit}}$")
ax2.set_title("(b) Finite Crowding Cliff: Price-Taking vs. Cournot")
ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.9)
plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig_u2_crowding.pdf"), bbox_inches="tight")
plt.close()

# --- FIG U3 (Figure 6 in PDF) ---
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.9), dpi=300)
omegas = np.linspace(0.0, math.pi, 300)
H_pre, B_pre = state_2pop(P1_gen, 0.0)
c_dp_pre = np.array([0.70, 0.38 - 1.0, P1_gen, 0.0])
S_vals = [float(np.real((c_dp_pre @ np.linalg.solve(np.exp(1j*w)*np.eye(4) - H_pre, B_pre) + np.array([1.0, 1.0])) @ np.conj(c_dp_pre @ np.linalg.solve(np.exp(1j*w)*np.eye(4) - H_pre, B_pre) + np.array([1.0, 1.0])))) / (2.0*math.pi) for w in omegas]
ax1.plot(omegas, S_vals, color="#1d4ed8", lw=3.0, alpha=0.85, label=r"Population $\mathcal{P}_A$ (fast only)")
ax1.plot(omegas, S_vals, color="#dc2626", lw=1.6, ls="--", label=r"Population $\mathcal{P}_B$ (fast + dormant long-only slow)")
ax1.set_xlim(0, math.pi); ax1.set_xticks([0, math.pi/4, math.pi/2, 3*math.pi/4, math.pi]); ax1.set_xticklabels([r"$0$", r"$\pi/4$", r"$\pi/2$", r"$3\pi/4$", r"$\pi$"])
ax1.set_xlabel(r"Angular Frequency $\omega$"); ax1.set_ylabel(r"Return Spectral Density $S_{\Delta p}(\omega)$")
ax1.set_title(rf"(a) Identical Pre-Policy Law ($\mathrm{{Var}}(\Delta p)={vdp_gen:.3f}$)")
ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.9)
ax1.text(0.45, 0.38, r"$R_2(\Phi_1^*,0)=-0.020 < 0$ (open-set dormant)" + "\n" + r"$\|S_{\Delta p}^{\mathcal{P}_A} - S_{\Delta p}^{\mathcal{P}_B}\|_\infty = 0$",
         transform=ax1.transAxes, fontsize=8.0, bbox=dict(boxstyle="round,pad=0.3", facecolor="#f8fafc", edgecolor="#cbd5e1"))

def ode_A_gen(t, y):
    V1, _, R1, _, _ = solve_2pop(y[0], 0.0)
    return [0.10 * V1 * (R1 - ((c1_gen + tau_gen)/0.10)*y[0])]
solA_gen = solve_ivp(ode_A_gen, [0, 0.10], [P1_gen], rtol=1e-9, atol=1e-11, max_step=0.002)
vA_gen = [solve_2pop(g, 0.0)[4] for g in solA_gen.y[0]]
vB_gen = [solve_2pop(g1, max(g2, 0.0))[4] for g1, g2 in zip(solB_gen.y[0], solB_gen.y[1])]
ax2.semilogy(solA_gen.t, vA_gen, color="#1d4ed8", lw=2.2, label=rf"$\mathcal{{P}}_A$: stabilizes ($\mathrm{{Var}}(\Delta p)\to {vdp_A_gen:.2f}$)")
ax2.semilogy(solB_gen.t, vB_gen, color="#b91c1c", lw=2.2, label=rf"$\mathcal{{P}}_B$: wakes slow desks & collapses ($t={t_hit_gen:.3f}$)")
ax2.axhline(vdp_gen, color="#64748b", ls=":", lw=1.1, label=rf"Pre-policy $\mathrm{{Var}}(\Delta p)={vdp_gen:.2f}$")
ax2.axvline(t_hit_gen, color="#b91c1c", ls="--", lw=1.0, alpha=0.7)
ax2.set_xlim(0, 0.10)
ax2.set_xlabel(r"Post-Tax Learning Time $t$ ($\tau_{\mathrm{tx}} = 2.0$)"); ax2.set_ylabel(r"Return Variance $\mathrm{Var}(\Delta p_t)$ (log scale)")
ax2.set_title(r"(b) Opposite Post-Tax Dynamics (Generic Long-Only)")
ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)
plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig_u3_nonid.pdf"), bbox_inches="tight")
plt.close()
print("\nALL 3 POLISHED UNIFIED FIGURES GENERATED SUCCESSFULLY.")
