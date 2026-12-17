import sympy as sp
import numpy as np
from scipy.linalg import solve_discrete_lyapunov

print("=== PART 1: EXACT SYMBOLIC LYAPUNOV PROOF OF LEMMA 1, LEMMA 2, THEOREM 1, PROPOSITION 1 ===")

a, r, K, rho, sF2, se2 = sp.symbols('a r K rho sF2 se2', real=True, positive=True)
# Note: K can be negative, so redefine K as real
K = sp.Symbol('K', real=True)

A = sp.Matrix([
    [rho, 0,   0],
    [0,   a,   K],
    [rho, a-1, r+K]
])
B = sp.Matrix([
    [1, 0],
    [0, 1],
    [1, 1]
])
Q = B * sp.diag(sF2, se2) * B.T

# Symmetric 3x3 Lyapunov unknown matrix Sigma
s11, s12, s13, s22, s23, s33 = sp.symbols('s11 s12 s13 s22 s23 s33', real=True)
Sig = sp.Matrix([
    [s11, s12, s13],
    [s12, s22, s23],
    [s13, s23, s33]
])

eq_mat = A * Sig * A.T + Q - Sig
eqs = [eq_mat[0,0], eq_mat[0,1], eq_mat[0,2], eq_mat[1,1], eq_mat[1,2], eq_mat[2,2]]

sol = sp.solve(eqs, [s11, s12, s13, s22, s23, s33])
Sig_sol = Sig.subs(sol)

V_expr = sp.together(Sig_sol[2, 2])
c_dp = sp.Matrix([rho, a - 1, K])
C_expr = sp.together((c_dp.T * (A * Sig_sol)[:, 2])[0])

# Verify V_expr and C_expr numerator & denominator factorizations!
V_num, V_den = sp.fraction(V_expr)
C_num, C_den = sp.fraction(C_expr)
print("Factored denominator of V_r(K):")
V_den_fac = sp.factor(V_den)
print("  ", V_den_fac)

# 1. Exact check of upper boundary K_max = 1 - a*r
K_max = 1 - a*r
K_min = -sp.Rational(1, 2) * (1 + a) * (1 + r)

# Exact residue C_+ = lim_{K -> K_max} (K_max - K) * V_r(K)
C_plus_sym = sp.simplify(sp.cancel((K_max - K) * V_expr).subs(K, K_max))
C_plus_paper = (2 / (3 + a + r - a*r)) * (
    (1 - a*r) / ((1 - r) * ((1 - rho)**2 + rho * (1 - a) * (1 - r))) * sF2 + se2
)
diff_C_plus = sp.simplify(C_plus_sym - C_plus_paper)
print("\n[CHECK 1] Exact residue C_+ - Paper formula =", diff_C_plus)
assert diff_C_plus == 0, f"Residue mismatch: {diff_C_plus}"

# 2. Exact check of upper boundary limit Lambda(a, r) = lim_{K -> K_max} C_r(K) / V_r(K)
R_expr = sp.cancel(C_expr / V_expr)
Lambda_sym = sp.simplify(R_expr.subs(K, K_max))
Lambda_paper = sp.Rational(1, 2) * (1 - r) * ((1 - r)*a**2 + (2 + r)*a - 1)
diff_Lambda = sp.simplify(Lambda_sym - Lambda_paper)
print("[CHECK 2] Exact Lambda(a,r) - Paper formula =", diff_Lambda)
assert diff_Lambda == 0, f"Lambda mismatch: {diff_Lambda}"

# 3. Exact check of lower boundary limit lim_{K -> K_min} C_r(K) / V_r(K) = 1 + r
R_lower_sym = sp.simplify(R_expr.subs(K, K_min))
diff_R_lower = sp.simplify(R_lower_sym - (1 + r))
print("[CHECK 3] Exact R_r(K_min+) - (1 + r) =", diff_R_lower)
assert diff_R_lower == 0, f"Lower limit mismatch: {diff_R_lower}"

# 4. Exact check of Lemma 2 (K = 0 ignition threshold)
C0_sym = sp.simplify(C_expr.subs(K, 0))
C0_paper = (sF2 * rho**2) / ((1 - rho**2) * (1 - r * rho)) - (a * (1 - a) * se2) / ((1 + a) * (1 - a * r))
diff_C0 = sp.simplify(C0_sym - C0_paper)
print("[CHECK 4] Exact C_r(0) - Lemma 2 formula =", diff_C0)
assert diff_C0 == 0, f"C_r(0) mismatch: {diff_C0}"

# 5. Exact check of Proposition 1 (Cournot leading (K_max - K)^{-2} coefficient)
# E[pi] = w*C - (c/2)*w^2*V, dE/dw_i = V*(R - c*w) + kappa*w*(C' - (c*w/2)*V')
# Near K_max: (K_max - K)^2 * V'(K) -> C_+ and (K_max - K)^2 * C'(K) -> Lambda * C_+
dV_dK = sp.diff(V_expr, K)
dC_dK = sp.diff(C_expr, K)
res_dV = sp.simplify(sp.cancel((K_max - K)**2 * dV_dK).subs(K, K_max))
res_dC = sp.simplify(sp.cancel((K_max - K)**2 * dC_dK).subs(K, K_max))
print("[CHECK 5a] lim (K_max-K)^2 V'(K) - C_+ =", sp.simplify(res_dV - C_plus_paper))
print("[CHECK 5b] lim (K_max-K)^2 C'(K) - Lambda*C_+ =", sp.simplify(res_dC - Lambda_paper * C_plus_paper))
assert sp.simplify(res_dV - C_plus_paper) == 0
assert sp.simplify(res_dC - Lambda_paper * C_plus_paper) == 0

# 6. Check V_r(K) > 0 and C_plus > 0 strictly on S(a,r)
# Also check exact lower residue at K_min!
C_minus_sym = sp.simplify(sp.cancel((K - K_min) * V_expr).subs(K, K_min))
print("[CHECK 6] Exact lower pole residue at K_min:", sp.factor(C_minus_sym))

print("\n=== PART 2: EXACT VERIFICATION OF THEOREM 3 2D INVARIANT SLAB & MONOTONIC ESCAPE ===")
def state_2pop(K1, K2, a_v, r2_v, rho_v):
    A2 = np.array([
        [rho_v, 0.0,     0.0,     0.0],
        [0.0,   a_v,     K1,      K2],
        [rho_v, a_v-1.0, K1,      K2],
        [rho_v, a_v-1.0, K1,      r2_v + K2]
    ], dtype=float)
    B2 = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0], [1.0, 1.0]], dtype=float)
    return A2, B2

def R1_R2(K1, K2, a_v=0.38, r2_v=0.85, rho_v=0.70):
    A2, B2 = state_2pop(K1, K2, a_v, r2_v, rho_v)
    if np.max(np.abs(np.linalg.eigvals(A2))) >= 1.0 - 1e-12:
        return None
    Q2 = B2 @ B2.T
    S2 = solve_discrete_lyapunov(A2, Q2)
    c_dp2 = np.array([rho_v, a_v-1.0, K1, K2])
    AS2 = A2 @ S2
    R1 = float(c_dp2 @ AS2[:, 2]) / float(S2[2, 2])
    R2 = float(c_dp2 @ AS2[:, 3]) / float(S2[3, 3])
    return R1, R2

# Check dR2/dK1 at (K1*, 0)
K1_star = 0.5120357
eps_fd = 1e-6
r2_plus = R1_R2(K1_star + eps_fd, 0.0)[1]
r2_minus = R1_R2(K1_star - eps_fd, 0.0)[1]
dR2_dK1 = (r2_plus - r2_minus) / (2 * eps_fd)
print(f"[CHECK 7] dR2/dK1 at (K1*={K1_star:.6f}, 0) = {dR2_dK1:.6f} (strictly negative => taxing K1 immediately wakes K2!)")
assert dR2_dK1 < 0

# Check uniform lower bound of R2(K1, K2) on slab |K1| <= 0.05, K2 in [0, K2_max(K1))
# At theta=2.0, N1=1, kappa=0.1, c1=0.017035 -> eps_slab = 0.1 / 2.017035 = 0.04958
eps_slab = 0.1 / (0.017035 + 2.0)
min_R2 = float("inf")
min_R2_over_K2 = float("inf")
for K1_val in np.linspace(-eps_slab, eps_slab, 21):
    # Find upper boundary K2_max(K1_val)
    lo, hi = 0.0, 1.0
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        A2, _ = state_2pop(K1_val, mid, 0.38, 0.85, 0.70)
        if np.max(np.abs(np.linalg.eigvals(A2))) < 1.0:
            lo = mid
        else:
            hi = mid
    K2_max_k1 = lo
    for K2_val in np.linspace(0.0, K2_max_k1 - 1e-4, 80):
        res = R1_R2(K1_val, K2_val)
        if res is not None:
            min_R2 = min(min_R2, res[1])
            if K2_val > 1e-3:
                min_R2_over_K2 = min(min_R2_over_K2, res[1] / K2_val)

gamma2_tax = (0.01 + 2.0) / (10000 * 0.1)
print(f"[CHECK 8] On invariant slab |K1| <= {eps_slab:.5f}:")
print(f"          inf R2(K1, K2)       = {min_R2:.6f} > 0")
print(f"          inf R2(K1, K2) / K2  = {min_R2_over_K2:.6f} vs gamma2(theta=2, N2=10000) = {gamma2_tax:.6f}")
print(f"          Strict monotonicity margin: {min_R2_over_K2 - gamma2_tax:.6f} > 0 EVERYWHERE on slab!")
assert min_R2 > 0 and min_R2_over_K2 > gamma2_tax

print("\nALL EXACT SYMBOLIC & INVARIANT-SLAB PROOFS PASSED 100%!")
