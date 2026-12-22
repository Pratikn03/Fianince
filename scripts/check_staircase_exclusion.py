"""Numerical check of the covariance and Stein lower bounds and the step bound used for large-jump flat steps.

Random nondecreasing staircases Q; every posterior quantity is a finite sum over cells on which Q is constant.
Checks, at each jump t with q0 = Q(t+):
  (1) -L'(y) >= D w_+ L  and  p'(y) >= D (w_+ L + w_- R), pointwise on a grid of y;
  (2) if w_-(q0) <= 1/2:  pbar'(q0) >= E[-U L(q0+U)] >= c(D) E[L(q0+U)];
  (3) if w_-(q0) <= 1/2:  E[R(q0+U)] >= h exp(-b^2/2)/8 for a step (t, t+h) with t+h <= b;
  (4) total mass of steps with w_-(q0) > 1/2 and jumps >= s is at most the sum over r of exp(-r^2 s^2/2).
A pass is evidence for the constants, not a proof."""
import sys

import numpy as np
from scipy.stats import norm

rng = np.random.default_rng(20261222)
G = np.linspace(-9, 9, 6001)
GW = norm.pdf(G) * (G[1] - G[0])


def c(d):
    return d / (np.sqrt(np.pi / 2) * (d + 4) + 2)


def moments(edges, q, t, y):
    """posterior masses and first absolute moments about t of each cell, at each y (rows)"""
    lo, hi = edges[:-1], edges[1:]
    mass = norm.cdf(hi) - norm.cdf(lo)
    first = norm.pdf(lo) - norm.pdf(hi) - t * mass  # integral of (v - t) phi
    e = -0.5 * (y[:, None] - q[None, :]) ** 2
    k = np.exp(e - e.max(1, keepdims=True))
    z = (k * mass).sum(1)
    return k * mass / z[:, None], k * first / z[:, None]


worst = {"cov_L": np.inf, "cov_p": np.inf, "stein_vs_p": np.inf, "stein": np.inf, "step_R": np.inf, "swamped": np.inf}
used = swamped_steps = 0
for trial in range(400):
    n = rng.integers(2, 25)
    b = 2.0
    inner = np.sort(rng.uniform(0.0, b, n))
    if trial % 2:
        inner = np.sort(b * rng.beta(0.3, 0.3, n))  # clustered cuts: very uneven step widths
    s = rng.choice([0.05, 0.5, 1.5, 3.0, 5.0])
    jumps = s + rng.exponential(rng.choice([0.01, 1.0, 5.0]), n)
    edges = np.concatenate([[-np.inf], inner, [np.inf]])
    q = np.concatenate([[0.0], np.cumsum(jumps)]) - rng.uniform(0, 3)
    bad = 0.0
    for j in range(1, n + 1):
        t, q0, d = edges[j], q[j], q[j] - q[j - 1]
        left = np.arange(n + 1) < j
        y = np.append(q0 + G, q0)
        m, f = moments(edges, q, t, y)
        wm, L, R = m[:, left].sum(1), -f[:, left].sum(1), f[:, ~left].sum(1)
        wp = m[:, ~left].sum(1)
        EQ = (m * q).sum(1)
        dL = -((-f[:, left] * q[left]).sum(1) - L * EQ)  # -L' = -Cov(V_-, Q | Y)
        dp = (f * q).sum(1) - f.sum(1) * EQ
        tol = 1e-9 * (1 + abs(q).max())
        worst["cov_L"] = min(worst["cov_L"], (dL - d * wp * L + tol).min())
        worst["cov_p"] = min(worst["cov_p"], (dp - d * (wp * L + wm * R) + tol).min())
        if wm[-1] <= 0.5:
            used += 1
            I = -(GW * G * L[:-1]).sum()
            EL, ER, r = (GW * L[:-1]).sum(), (GW * R[:-1]).sum(), (GW * dp[:-1]).sum()
            worst["stein_vs_p"] = min(worst["stein_vs_p"], r - I + 1e-8)
            if EL > 1e-10:
                worst["stein"] = min(worst["stein"], I / (c(d) * EL))
            h = min(edges[j + 1], b) - t
            if h > 1e-9:
                worst["step_R"] = min(worst["step_R"], ER / (h * np.exp(-b * b / 2) / 8))
        else:
            swamped_steps += 1
            bad += norm.cdf(edges[j + 1]) - norm.cdf(t)
    smin = jumps.min()
    bound = np.exp(-0.5 * (np.arange(1, 4000) * smin) ** 2).sum()
    worst["swamped"] = min(worst["swamped"], bound - bad)

ok = (min(worst["cov_L"], worst["cov_p"], worst["stein_vs_p"], worst["swamped"]) >= 0
      and min(worst["stein"], worst["step_R"]) >= 1)
for k, v in worst.items():
    print(f"{k:11s} worst {v:.4g}  (needs >= {1 if k in ('stein', 'step_R') else 0})")
print(f"steps used {used}, left-swamped {swamped_steps}")
print("PASS" if ok else "FAIL")
sys.exit(not ok)
