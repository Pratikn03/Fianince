"""Checks for Proposition B (first-order robustness: own impact, law shift, state-dependent fees).

Part 1 (symbolic, exact): toy linear economy in which the entering sleeve moves prices AND the
law of its own signal.  Pricing error x_t = phi x_{t-1} + lam*(xi_t + u_t), signal s_t = -x_{t-1},
sleeve flow u_t = w s_t, execution at p_t (includes own impact), held to t+1, F a martingale
independent of everything.  With b(w) = phi - lam*w and V(w) = lam^2 sig^2 / (1 - b^2):
   Pi_gross(w) = E[u_t (x_{t+1} - x_t)] = w * b (1 - b) V(w).
 Price-taking marginal profit g = d/dw at 0 = phi (1-phi) V(0) = phi lam^2 sig^2/(1+phi).
 We verify  Pi_gross(w) = w g + O(w^2), i.e. own impact + law shift are o(w).
 Fees under the law P^(w):  quadratic c u^2 -> E = c w^2 V(w)  (marginal 0);
 L1 kink k|u| -> E = k w sqrt(2V(w)/pi)  -> marginal k*E_tau|s| at the law without the sleeve.
Part 2 (Monte Carlo): state-dependent fee tau(u;z) = a(z) u_+ + b(z) u_- + c(z) u^2 with
 public state Z; marginal fee should be E[a(Z) s_+ + b(Z) s_-].
Part 3 (Monte Carlo, non-Gaussian, nonlinear impact): square-root own-impact cost
 E[|w s|^{3/2}]/w -> 0 for Student-t signals.
"""
import numpy as np
import sympy as sp

w, phi, lam, sig, c, k = sp.symbols('w phi lam sigma c k', positive=True)
b = phi - lam * w
V = lam**2 * sig**2 / (1 - b**2)
Pi = w * b * (1 - b) * V
g = sp.simplify(sp.diff(Pi, w).subs(w, 0))
print("g (price-taking marginal profit) =", sp.factor(g))
assert sp.simplify(g - phi * lam**2 * sig**2 / (1 + phi)) == 0
rem = sp.simplify((Pi - w * g) / w)
print("(Pi - w g)/w at w->0:", sp.limit(rem, w, 0))
assert sp.limit(rem, w, 0) == 0
quad_marg = sp.limit(c * w**2 * V / w, w, 0)
l1_marg = sp.limit(k * w * sp.sqrt(2 * V / sp.pi) / w, w, 0)
print("quadratic-fee marginal under P^(w):", quad_marg)
print("L1-fee marginal under P^(w):", sp.simplify(l1_marg), " vs k*E_tau|s| =",
      sp.simplify(k * sp.sqrt(2 * V.subs(w, 0) / sp.pi)))
assert quad_marg == 0
assert sp.simplify(l1_marg - k * sp.sqrt(2 * V.subs(w, 0) / sp.pi)) == 0
# numeric illustration: D+Pi under quadratic fee equals g > 0 (awakening), under kink k >= g/mu locked
vals = {phi: sp.Rational(1, 2), lam: 1, sig: 1}
gnum = float(g.subs(vals)); mu = float(sp.sqrt(2 * V.subs(w, 0) / sp.pi).subs(vals))
print(f"numeric: g={gnum:.6f}, mu={mu:.6f}, locking kink g/mu={gnum/mu:.6f}")
for ww in [1e-1, 1e-2, 1e-3, 1e-4]:
    Pin = float(Pi.subs(vals).subs(w, ww)); Vn = float(V.subs(vals).subs(w, ww))
    net_quad = (Pin - 1.0 * ww**2 * Vn) / ww
    net_kink = (Pin - (gnum / mu) * 1.01 * ww * np.sqrt(2 * Vn / np.pi)) / ww
    print(f"  w={ww:7.0e}: Pi_gross/w={Pin/ww:.6f}  net/w quad(c=1)={net_quad:.6f}  net/w kink(1.01 g/mu)={net_kink:+.6f}")

# The firm-level background fee shift (netted assessment) is NOT o(w) in this economy:
theta = sp.symbols('theta', positive=True)
# background u0 = theta * s (same signal family); Var(u0) under P^(w) = theta^2 V(w)
bg = k * sp.sqrt(2 * theta**2 * V / sp.pi)
beta = sp.simplify(sp.diff(bg, w).subs(w, 0))
print("background fee shift beta = d/dw E_{P^(w)}[k|u0|] at 0:", sp.simplify(beta), "(nonzero in general)")

rng = np.random.default_rng(7)
N = 4_000_000
Z = rng.standard_normal(N)
s = rng.standard_t(5, N) + 0.3 * Z
a = 0.2 + 0.1 * np.tanh(Z) ** 2      # state-dependent right kink
bb = 0.4 + 0.2 * (Z > 0)             # state-dependent left kink
cz = 1.0 + Z ** 2                    # state-dependent curvature
target = np.mean(a * np.maximum(s, 0) + bb * np.maximum(-s, 0))
print("Part 2 state-dependent fee: target E[a s+ + b s-] =", round(target, 5))
for ww in [1e-1, 1e-2, 1e-3]:
    u = ww * s
    fee = a * np.maximum(u, 0) + bb * np.maximum(-u, 0) + cz * u ** 2
    print(f"  w={ww:6.0e}: E[tau(ws;Z)]/w = {np.mean(fee)/ww:.5f}")
for ww in [1e-1, 1e-2, 1e-3]:
    u = ww * s
    print(f"  smooth-in-each-state (a=b=0): w={ww:6.0e}: E[c(Z)(ws)^2]/w = {np.mean(cz*u**2)/ww:.6f}")

s4 = rng.standard_t(4, N)
for ww in [1e-1, 1e-2, 1e-3, 1e-4]:
    print(f"Part 3 sqrt-impact own cost: w={ww:6.0e}: E|ws|^1.5 / w = {np.mean(np.abs(ww*s4)**1.5)/ww:.6f}")
