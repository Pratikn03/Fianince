import os
import math
import numpy as np
import sympy as sp
from scipy.linalg import solve_discrete_lyapunov
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "ceiling_suite", "papers", "paper1_jedc_short"))

print("=== 1. EXACT RATIONAL VERIFICATION OF m_strip ===")
a_q = sp.Rational(38, 100)
r_q = sp.Rational(85, 100)
rho_q = sp.Rational(70, 100)
b_q = sp.Rational(105, 2012)  # (1 + 0.05) * 0.10 / (0.012 + 2.0)

f, g = sp.symbols("f g", real=True)
H2 = sp.Matrix([
    [rho_q, 0,       0,       0],
    [0,     a_q,     f,       g],
    [rho_q, a_q - 1, f,       g],
    [rho_q, a_q - 1, f, r_q + g],
])
B2 = sp.Matrix([[1, 0], [0, 1], [1, 1], [1, 1]])
Om2 = B2 * B2.T

def G_edge(fv):
    return (1 - a_q*r_q - fv*(1 + r_q) + fv*r_q*(a_q + r_q + fv - fv*r_q)) / (1 - fv*r_q)

Gb = sp.simplify(G_edge(b_q))
print(f"b = {b_q} = {float(b_q):.10f}")
print(f"G(b) = {Gb} = {float(Gb):.10f}")

# Solve 10x10 linear system for f = b_q, symbolic g
s_vars = {}
S_mat = sp.zeros(4, 4)
unknowns = []
for i in range(4):
    for j in range(i, 4):
        v = sp.Symbol(f"s{i}{j}")
        s_vars[(i, j)] = v
        S_mat[i, j] = v
        S_mat[j, i] = v
        unknowns.append(v)

H2_b = H2.subs(f, b_q)
diff_b = S_mat - H2_b * S_mat * H2_b.T - Om2
eqs_b = [diff_b[i, j] for i in range(4) for j in range(i, 4)]

A_b, rhs_b = sp.linear_eq_to_matrix(eqs_b, unknowns)
sol_b = A_b.LUsolve(rhs_b)
S_b = S_mat.subs(dict(zip(unknowns, sol_b)))
c_dp_b = sp.Matrix([rho_q, a_q - 1, b_q, g])
V2_b = sp.together(S_b[3, 3])
C2_b = sp.together((c_dp_b.T * (H2_b * S_b)[:, 3])[0])
R2_b = sp.cancel(C2_b / V2_b)
m_corner = sp.cancel(R2_b.subs(g, Gb) / Gb)
print(f"Exact rational m at corner (b, G(b)) = {m_corner}")
print(f"Decimal value = {float(m_corner):.12f}")
expected_m = sp.Rational(10869031091136, 4945390881950125)
print(f"Matches 10869031091136 / 4945390881950125 exactly? {m_corner == expected_m}")

J2_suff = math.ceil(float((sp.Rational(1, 100) + 2) / (sp.Rational(1, 10) * m_corner)))
print(f"Exact sufficient J2 = ceil((c2+tau)/(kappa*m_corner)) = {J2_suff}")

# Verify dense 2D grid minimum on [-b, b] x (0, G(f))
def solve_2pop_num(P1, P2):
    H = np.array([
        [0.70, 0.0,     0.0,     0.0],
        [0.0,  0.38,    P1,      P2],
        [0.70, 0.38-1,  P1,      P2],
        [0.70, 0.38-1,  P1, 0.85+P2]
    ], dtype=float)
    B = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0], [1.0, 1.0]], dtype=float)
    S = solve_discrete_lyapunov(H, B @ B.T)
    c_dp = np.array([0.70, -0.62, P1, P2])
    HS = H @ S
    V1, V2 = float(S[2,2]), float(S[3,3])
    R1 = float(c_dp @ HS[:, 2]) / V1
    R2 = float(c_dp @ HS[:, 3]) / V2
    vdp = float(c_dp @ S @ c_dp + 2.0)
    return V1, V2, R1, R2, vdp

b_num = float(b_q)
min_ratio = float("inf")
min_pt = None
for fv in np.linspace(-b_num, b_num, 81):
    gf = float(G_edge(fv))
    for v in np.concatenate([np.linspace(1e-4, 0.99, 80), [0.995, 0.999, 0.9999, 0.99999]]):
        gv = v * gf
        _, _, _, R2v, _ = solve_2pop_num(fv, gv)
        ratio = R2v / gv
        if ratio < min_ratio:
            min_ratio = ratio
            min_pt = (fv, gv, v)
print(f"Dense 2D grid min R2/g = {min_ratio:.10f} at f={min_pt[0]:.6f}, v={min_pt[2]:.5f} (corner exact={float(m_corner):.10f})")
assert min_ratio >= float(m_corner) - 1e-9, "Found value below corner!"

print("\n=== 2. 3-WAY LEARNING ISOLATION TABLE (Fixed Return Model & Tax) ===")
c1_gen, c2_gen, kappa = 0.012, 0.01, 0.10
P1_star = brentq(lambda x: solve_2pop_num(x, 0.0)[2] - (c1_gen/kappa)*x, 0.01, 0.90)
_, _, R1_star, R2_star, vdp_pre = solve_2pop_num(P1_star, 0.0)
print(f"Pre-tax baseline (Phi1*={P1_star:.6f}, Phi2=0): Var(dp)={vdp_pre:.6f}, R2={R2_star:.6f}")

for label, tau_tx, J2 in [("Moderate tax (tau_tx=0.10, J2=1,000)", 0.10, 1000), ("High tax (tau_tx=2.0, J2=10,000)", 2.0, 10000)]:
    vdp_frozen = vdp_pre
    P1_A = brentq(lambda x: solve_2pop_num(x, 0.0)[2] - ((c1_gen+tau_tx)/kappa)*x, 0.0, 0.90)
    vdp_A = solve_2pop_num(P1_A, 0.0)[4]
    phi2 = (c2_gen + tau_tx) / (J2 * kappa)
    def ode_B(t, y):
        g1, g2 = y[0], max(y[1], 0.0)
        gf = float(G_edge(g1))
        if g2 >= gf - 1e-7:
            return [0.0, 0.0]
        V1, V2, R1, R2, _ = solve_2pop_num(g1, g2)
        dg1 = kappa * V1 * (R1 - ((c1_gen+tau_tx)/kappa)*g1)
        raw2 = J2 * kappa * V2 * (R2 - phi2*g2)
        dg2 = max(0.0, raw2) if g2 <= 1e-12 else raw2
        return [dg1, dg2]
    def hit_B(t, y):
        return (float(G_edge(y[0])) - 5e-4) - max(y[1], 0.0)
    hit_B.terminal = True; hit_B.direction = -1
    solB = solve_ivp(ode_B, [0, 5.0], [P1_star, 0.0], events=hit_B, rtol=1e-9, atol=1e-11, max_step=0.002 if tau_tx==2.0 else 0.01)
    if len(solB.t_events[0]) > 0:
        t_hit = solB.t_events[0][0]
        f_hit = solB.y_events[0][0][0]
        print(f"{label}: Frozen={vdp_frozen:.4f} (0.0%) | Fast-only={vdp_A:.4f} ({(vdp_A/vdp_pre-1)*100:+.1f}%, Phi1={P1_A:.4f}) | Mixed=Boundary arrival at t={t_hit:.4f} (Phi1={f_hit:.5f})")
    else:
        g1f, g2f = solB.y[:, -1]
        vdp_B = solve_2pop_num(g1f, g2f)[4]
        print(f"{label}: Frozen={vdp_frozen:.4f} (0.0%) | Fast-only={vdp_A:.4f} ({(vdp_A/vdp_pre-1)*100:+.1f}%, Phi1={P1_A:.4f}) | Mixed={vdp_B:.4f} ({(vdp_B/vdp_pre-1)*100:+.1f}%, Phi1={g1f:.4f}, Phi2={g2f:.4f})")

# 3. Regenerate fig_u3_nonid.pdf with updated wording (nonnegative momentum w_{2,j} >= 0, J_2=10,000 in panel b, frozen-weights line)
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.9), dpi=300)
omegas = np.linspace(0.0, math.pi, 300)
H_pre = np.array([[0.70,0,0,0],[0,0.38,P1_star,0],[0.70,-0.62,P1_star,0],[0.70,-0.62,P1_star,0.85]], dtype=float)
B_pre = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0], [1.0, 1.0]], dtype=float)
c_dp_pre = np.array([0.70, -0.62, P1_star, 0.0])
S_vals = [float(np.real((c_dp_pre @ np.linalg.solve(np.exp(1j*w)*np.eye(4) - H_pre, B_pre) + np.array([1.0, 1.0])) @ np.conj(c_dp_pre @ np.linalg.solve(np.exp(1j*w)*np.eye(4) - H_pre, B_pre) + np.array([1.0, 1.0])))) / (2.0*math.pi) for w in omegas]
ax1.plot(omegas, S_vals, color="#1d4ed8", lw=3.0, alpha=0.85, label=r"Population $\mathcal{P}_A$ (fast only)")
ax1.plot(omegas, S_vals, color="#dc2626", lw=1.6, ls="--", label=r"Population $\mathcal{P}_B$ (fast + dormant slow, $w_{2,j}\geq 0$)")
ax1.set_xlim(0, math.pi); ax1.set_xticks([0, math.pi/4, math.pi/2, 3*math.pi/4, math.pi]); ax1.set_xticklabels([r"$0$", r"$\pi/4$", r"$\pi/2$", r"$3\pi/4$", r"$\pi$"])
ax1.set_xlabel(r"Angular Frequency $\omega$"); ax1.set_ylabel(r"Return Spectral Density $S_{\Delta p}(\omega)$")
ax1.set_title(rf"(a) Identical Pre-Policy Law ($\mathrm{{Var}}(\Delta p)={vdp_pre:.3f}$)")
ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.9)
ax1.text(0.43, 0.38, r"$R_2(\Phi_1^*,0)=-0.020 < 0$ (open-set dormant)" + "\n" + r"$\|S_{\Delta p}^{\mathcal{P}_A} - S_{\Delta p}^{\mathcal{P}_B}\|_\infty = 0$",
         transform=ax1.transAxes, fontsize=8.0, bbox=dict(boxstyle="round,pad=0.3", facecolor="#f8fafc", edgecolor="#cbd5e1"))

tau_hi, J2_hi = 2.0, 10000
P1_A_hi = brentq(lambda x: solve_2pop_num(x, 0.0)[2] - ((c1_gen+tau_hi)/kappa)*x, 0.0, 0.90)
vdp_A_hi = solve_2pop_num(P1_A_hi, 0.0)[4]
def ode_A_hi(t, y):
    V1, _, R1, _, _ = solve_2pop_num(y[0], 0.0)
    return [kappa * V1 * (R1 - ((c1_gen + tau_hi)/kappa)*y[0])]
solA_hi = solve_ivp(ode_A_hi, [0, 0.10], [P1_star], rtol=1e-9, atol=1e-11, max_step=0.002)
phi2_hi = (c2_gen + tau_hi) / (J2_hi * kappa)
def ode_B_hi(t, y):
    g1, g2 = y[0], max(y[1], 0.0)
    if g2 >= float(G_edge(g1)) - 1e-7: return [0.0, 0.0]
    V1, V2, R1, R2, _ = solve_2pop_num(g1, g2)
    dg1 = kappa * V1 * (R1 - ((c1_gen+tau_hi)/kappa)*g1)
    raw2 = J2_hi * kappa * V2 * (R2 - phi2_hi*g2)
    return [dg1, max(0.0, raw2) if g2 <= 1e-12 else raw2]
def hit_B_hi(t, y):
    return (float(G_edge(y[0])) - 5e-4) - max(y[1], 0.0)
hit_B_hi.terminal = True; hit_B_hi.direction = -1
solB_hi = solve_ivp(ode_B_hi, [0, 0.2], [P1_star, 0.0], events=hit_B_hi, rtol=1e-9, atol=1e-11, max_step=0.0005)
t_hit_hi = solB_hi.t_events[0][0]
vA_hi = [solve_2pop_num(x, 0.0)[4] for x in solA_hi.y[0]]
vB_hi = [solve_2pop_num(g1, max(g2, 0.0))[4] for g1, g2 in zip(solB_hi.y[0], solB_hi.y[1])]

ax2.semilogy(solA_hi.t, vA_hi, color="#1d4ed8", lw=2.2, label=rf"$\mathcal{{P}}_A$ (fast only): stabilizes ($\mathrm{{Var}}(\Delta p)\to {vdp_A_hi:.2f}$)")
ax2.semilogy(solB_hi.t, vB_hi, color="#b91c1c", lw=2.2, label=rf"$\mathcal{{P}}_B$ ($J_2=10^4$): wakes slow & hits $\partial\mathcal{{S}}_2$ ($t={t_hit_hi:.3f}$)")
ax2.axhline(vdp_pre, color="#64748b", ls=":", lw=1.2, label=rf"Frozen weights (no learning): $\mathrm{{Var}}(\Delta p)={vdp_pre:.2f}$")
ax2.axvline(t_hit_hi, color="#b91c1c", ls="--", lw=1.0, alpha=0.7)
ax2.set_xlim(0, 0.10)
ax2.set_xlabel(r"Post-Tax Learning Time $t$ ($\tau_{\mathrm{tx}} = 2.0, J_2 = 10{,}000$)"); ax2.set_ylabel(r"Return Variance $\mathrm{Var}(\Delta p_t)$ (log scale)")
ax2.set_title(r"(b) Opposite Post-Tax Dynamics ($w_{2,j} \geq 0$)")
ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)
plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig_u3_nonid.pdf"), bbox_inches="tight")
plt.close()
print("\nFIG U3 REGENERATED SUCCESSFULLY.")
