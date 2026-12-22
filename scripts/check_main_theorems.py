#!/usr/bin/env python3
"""Numerical checks of the main-text results (independent of the proofs). Prints PASS/FAIL; exits 1 on failure."""
import math, sys
import numpy as np
from math import erf, sqrt, pi, exp
rng = np.random.default_rng(20261222); n = 2_000_000; ok = True
def chk(name, cond, info=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name, info)
Phi = lambda x: .5 * (1 + erf(x / sqrt(2))); phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)
# Theorem netting atom (i),(iii): one-sided derivatives of E|u0 + w s| at 0, with an atom of mass p at u0 = 0
p = .3; u0 = np.where(rng.random(n) < p, 0., rng.standard_t(5, n)); s = rng.standard_t(4, n) + .2
f = lambda w: np.mean(np.abs(u0 + w * s)); h = 1e-4
a, b = np.mean(np.sign(u0) * s), np.mean(np.abs(s) * (u0 == 0))
chk("netting atom: right/left derivative", abs((f(h) - f(0)) / h - (a + b)) < 5e-3 and abs((f(0) - f(-h)) / h - (a - b)) < 5e-3, f"{(f(h)-f(0))/h:.4f} vs {a+b:.4f}")
chk("netting atom: surviving share equals p_atom for an independent signal", abs(b / np.mean(np.abs(s)) - p) < 3e-3, f"{b/np.mean(np.abs(s)):.4f} vs {p}")
# Theorem gross kink: marginal fee of an asymmetric kink a u+ + b u-
A, B = .7, .4; tau = lambda u: A * np.maximum(u, 0) + B * np.maximum(-u, 0)
chk("gross kink: marginal fee E[a s+ + b s-]", abs(np.mean(tau(h * s)) / h - np.mean(A * np.maximum(s, 0) + B * np.maximum(-s, 0))) < 1e-9)
# Proposition billing units (ii): merged unit pays E[tau'(u0)] E[s] at the margin (atomless u0 independent of s)
v0 = rng.normal(.5, 1, n); c = np.mean(np.where(v0 > 0, A, -B)); g = lambda w: np.mean(tau(v0 + w * s) - tau(v0))
chk("merging: marginal fee E[tau'(u0)]E[s]", abs((g(h) - g(-h)) / (2 * h) - c * s.mean()) < 5e-3, f"{(g(h)-g(-h))/(2*h):.4f} vs {c*s.mean():.4f}")
# Theorem natural-variance witness: symmetric copycat equilibrium under a quadratic fee, Var(m) -> mu0^2/lam^2
mu0, lam, cq = 1., .8, 3.
def var_m(N):
    # unknowns w1 (incumbent, signal z) and w (each copycat, signal 1{z=1}); solve the two first-order conditions
    Mx = np.array([[lam + cq, lam * N / 2], [lam, lam * N / 2 + cq]]); w1, w = np.linalg.solve(Mx, [mu0, mu0])
    m = {1: w1 + N * w, -1: -w1}; return ((m[1] - m[-1]) / 2) ** 2, w1, w
V = [var_m(N)[0] for N in (1, 10, 100, 10_000, 10_000_000)]
chk("witness: Var(m) increases to mu0^2/lam^2 in the copycat limit", all(x < y for x, y in zip(V, V[1:])) and abs(V[-1] - (mu0 / lam) ** 2) < 1e-3, f"{V[-1]:.5f} vs {(mu0/lam)**2:.5f}")
chk("witness: fixed-incumbent copycat exposure 2 mu0/(2c + N lam)", abs(np.linalg.solve([[lam * 9 / 2 + cq]], [mu0])[0] - 2 * mu0 / (2 * cq + 9 * lam)) < 1e-12)
chk("budgeted barrier worked numbers N*=8, W_9(2)=18/85", abs(2 * 2 * .2 / (2 * .1 - .5 * .2) - 8) < 1e-12 and abs(2 * 9 * .1 / (2 * 2 + 9 * .5) - 18 / 85) < 1e-12)
# Theorem (M,B) scaling (i): exact P(S = 0) for sums of MB trinomial steps against the local limit
q = .3; step = np.array([q, 1 - 2 * q, q]); out = []
for MB in (16, 64, 256, 1024):
    d = np.array([1.]);
    for _ in range(MB): d = np.convolve(d, step)
    out.append(d[len(d) // 2] * sqrt(2 * pi * MB * 2 * q))
chk("(MB)^(-1/2) local limit for i.i.d. lattice steps", abs(out[-1] - 1) < 2e-3 and all(abs(x - 1) > abs(y - 1) for x, y in zip(out, out[1:])), str(np.round(out, 4)))
# Theorem Kyle with fees (i): linear equilibrium, and its two worked instances
def kyle(N, c, sv2, su2=1.):
    lo, hi = 1e-9, 10.
    for _ in range(200):
        l = (lo + hi) / 2; beta = 1 / ((N + 1) * l + c); r = N * beta * sv2 / (N * N * beta * beta * sv2 + su2) - l
        lo, hi = (l, hi) if r > 0 else (lo, l)
    return l, 1 / ((N + 1) * l + c)
chk("Kyle with quadratic fee: worked instances", np.allclose(kyle(1, 0, 1), (.5, 1), atol=1e-6) and np.allclose(kyle(1, 1, 4 / 3), (.5, .5), atol=1e-6))
chk("Kyle with quadratic fee: intensity positive and decreasing in c", all(kyle(3, c0, 1)[1] > kyle(3, c1, 1)[1] > 0 for c0, c1 in ((0, .5), (.5, 2), (2, 50))))
# Theorem Gaussian Kyle-Nash (A): lambda* from the soft-thresholded strategy, against simulation
for N, z in ((1, .5), (2, .25), (3, 1.)):
    Az = 2 * (1 - Phi(z)); Bz = 2 * ((1 + z * z) * (1 - Phi(z)) - z * phi(z)); l = sqrt(N) / (N + 1) * sqrt((N + 1) * Az - N * Bz)
    v = rng.standard_normal(n); u = rng.standard_normal(n); x = np.sign(v) * np.maximum(np.abs(v) - z, 0) / ((N + 1) * l); y = N * x + u
    chk(f"Kyle-Nash linear pricing fixed point N={N}, z={z}", abs(np.cov(v, y)[0, 1] / y.var() - l) < 4e-3, f"{np.cov(v,y)[0,1]/y.var():.4f} vs {l:.4f}")
H = lambda N, z: (N + 1) * 2 * (1 - Phi(z)) - N * 2 * ((1 + z * z) * (1 - Phi(z)) - z * phi(z))
chk("Kyle-Nash: impact decreasing at 0 for N=1, increasing for N>=2", H(1, 1e-4) < H(1, 0) and all(H(N, 1e-4) > H(N, 0) for N in (2, 3, 7)))
# Theorem kink bridge (iii): KL attenuation bound under pooled soft-thresholding
th, s1, s2 = 1.2, 1., 1.05; z1 = rng.standard_normal(n); Q1, Q2 = s1 * z1, s2 * z1; S = lambda x: np.sign(x) * np.maximum(np.abs(x) - th, 0)
lhs = np.mean((S(Q1) - S(Q2)) ** 2); rhs = sqrt(3) * min(1, sqrt(4 * (1 - Phi(th / max(s1, s2))))) * np.mean((Q1 - Q2) ** 2)
chk("kink bridge: thresholded gap bounded by tail factor", lhs <= rhs, f"{lhs:.5f} <= {rhs:.5f}")
# Theorem audited kink: spread twin pays p*tau, conditioning twin pays nothing
pa = .25; uu = np.where(rng.random(n) < pa, 0., rng.standard_normal(n)); sg = rng.choice([-1., 1.], n)
fee = lambda sig, t: t * (np.mean(np.sign(uu) * sig) + np.mean(np.abs(sig) * (uu == 0)))
chk("audited kink: balanced spread twin pays p_atom * tau", abs(fee(sg, 4.) - 1.) < 5e-3, f"{fee(sg,4.):.4f}")
chk("audited kink: conditioning twin pays zero at any rate", abs(fee(sg * (uu != 0), 400.)) < .5, f"{fee(sg*(uu!=0),400.):.4f}")
print("ALL PASS" if ok else "SOME FAILED"); sys.exit(0 if ok else 1)
