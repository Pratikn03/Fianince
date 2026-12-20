"""Record-length guidance for the composition barrier (supplement table; 19 December 2026).

Model: Main eq. (baseline), exponential memory, merged weights, known (a, kappa). Hard pair: the K-node Gauss-Legendre
(G) and Gauss-Radau (R) rules on [-1, 1], unit mass, mapped to rates r_c + dEta * s and scaled to total weight W.

Columns (all computed below; nothing is fitted):
  T_nec       passive record started from rest: no test has both errors below 1/4 unless T > 1/(kappa^2 ||c||^2),
              c = dk * psi (dk = k_G - k_R, psi = closed-loop MA coefficients under G).  [Companion Thm n:dual; exact
              for this pair; sigma-free.]
  T_nec_cf    the closed-form necessary length of Supplement Corollary (univ, exponential case):
              (1 - rbar)^(4K) (1 - S_G)^2 / (4 kappa^2 W^2) * dEta^-(4K-2)  (loose, sigma-free).
  T_suff      sufficient length from the constants of Main Theorem n:passiveupper (tap-error bound, probability
              1 - 2 beta), with the kernel-to-parameter step LINEARIZED at the G and R configurations (the larger of
              the two inverse-Jacobian norms is used). Parameters: rescaled offsets s and normalized weights w/W,
              Euclidean accuracy eps = half the (s, w/W) distance between G and R (key *_dec; the decision task), and
              eps = 0.1 (key *_eps01). Constants-loose: Chebyshev-type beta^-1, margin^-4, and first-order inversion.
  N_nec/s2    reset experiments, full impulse response, N(0, sigma^2) noise per tap: N > sigma^2/||dUpsilon||^2.
  N_suff/s2   reset experiments, exact inversion from taps 1..2K, linearized; Gaussian norm concentration at
              confidence 1 - 2 beta: N >= sigma^2 (sqrt(2K) + sqrt(2 log(1/(2 beta))))^2 ||J^-1||^2 / eps^2.
Panels A and B (parameters in PANELS); the table printed in the supplement uses the *_dec columns.
"""
import json
import sys
import mpmath as mp
import numpy as np
from numpy.polynomial import legendre as Lg

mp.mp.dps = 50
BETA, EPS01 = mp.mpf("0.05"), mp.mpf("0.1")
# Panel A: fast memories (r_c = 0.5); Panel B: daily half-lives near 5 and 9 days (r_c = 0.9, dEta = 0.025)
PANELS = {
    "A": dict(A="0.2", KAP="0.5", RC="0.5", W="0.2", MARGIN="0.4", DETAS=["0.2", "0.1", "0.05", "0.02"], NT=600),
    "B": dict(A="0.6", KAP="0.5", RC="0.9", W="0.06", MARGIN="0.08", DETAS=["0.025", "0.0125"], NT=2500),
}


def gauss(K):
    x, _ = Lg.leggauss(K)
    xs = [mp.findroot(lambda t: mp.legendre(K, t), mp.mpf(float(v))) for v in x]
    return xs, moment_weights(xs, K)


def radau(K):
    c = [0] * (K + 1); c[K - 1] = 1; c[K] = 1
    x = np.sort(np.real(Lg.legroots(c)))
    xs = [mp.mpf(-1)] + [mp.findroot(lambda t: mp.legendre(K - 1, t) + mp.legendre(K, t), mp.mpf(float(v)))
                         for v in x[1:]]
    return xs, moment_weights(xs, K)


def moment_weights(xs, K):
    Am = mp.matrix([[x ** j for x in xs] for j in range(K)])
    b = mp.matrix([(1 + (-1) ** j) / mp.mpf(2 * (j + 1)) for j in range(K)])
    return list(mp.lu_solve(Am, b))


def kernel(xs, ws, dEta, n=None):
    n = NT if n is None else n
    rates = [RC + dEta * x for x in xs]
    return [mp.fsum(W * w * r ** m for r, w in zip(rates, ws)) for m in range(n)]


def budget(xs, ws, dEta):
    return A + KAP * mp.fsum(W * w / (1 - (RC + dEta * x)) for x, w in zip(xs, ws))


def impulse(k, n):
    """Probe response: v0 = kappa, v_{t+1} = a v_t + kappa sum_{m<=t} k_m v_{t-m}."""
    v = [KAP] + [mp.mpf(0)] * (n - 1)
    for t in range(n - 1):
        v[t + 1] = A * v[t] + KAP * mp.fsum(k[m] * v[t - m] for m in range(t + 1))
    return v


def ma_coeffs(k, n):
    """x_t = a x_{t-1} + kappa sum_m k_m x_{t-1-m} + eps_t: psi_0 = 1."""
    return [c / KAP for c in impulse(k, n)]


def conv(u, v, n):
    return [mp.fsum(u[m] * v[j - m] for m in range(j + 1)) for j in range(n)]


def jac_kernel(xs, ws, dEta, K):
    """d k_{0..2K-1} / d(s, w/W)."""
    J = mp.matrix(2 * K, 2 * K)
    for u in range(2 * K):
        for i in range(K):
            r = RC + dEta * xs[i]
            J[u, i] = W * u * ws[i] * dEta * r ** (u - 1) if u > 0 else 0
            J[u, K + i] = W * r ** u
    return J


def jac_taps(xs, ws, dEta, K, h=None):
    """d upsilon_{1..2K} / d(s, w/W), by exact forward-mode differentiation of the recursion."""
    n = 2 * K + 1
    k = kernel(xs, ws, dEta, n)
    v = impulse(k, n)
    P = 2 * K
    dk = []
    for i in range(K):
        r = RC + dEta * xs[i]
        dk.append([W * ws[i] * dEta * m * r ** (m - 1) if m > 0 else mp.mpf(0) for m in range(n)])
    for i in range(K):
        r = RC + dEta * xs[i]
        dk.append([W * r ** m for m in range(n)])
    J = mp.matrix(P, P)
    for p in range(P):
        dv = [mp.mpf(0)] * n
        for t in range(n - 1):
            dv[t + 1] = A * dv[t] + KAP * mp.fsum(dk[p][m] * v[t - m] + k[m] * dv[t - m] for m in range(t + 1))
        for t in range(1, n):
            J[t - 1, p] = dv[t]
    return J


def smin(J):
    return min(mp.svd_r(J, compute_uv=False))



def c_series(k, dk, n):
    """c = dk * psi, psi the MA coefficients of x: c_t = dk_t + a c_{t-1} + kappa sum_{m<t} k_m c_{t-1-m}."""
    c = [mp.mpf(0)] * n
    for t in range(n):
        c[t] = dk[t] + (A * c[t - 1] + KAP * mp.fsum(k[m] * c[t - 1 - m] for m in range(t)) if t > 0 else 0)
    return c


def run_panel(name, P):
    global A, KAP, RC, W, NT
    A, KAP, RC, W = (mp.mpf(P[x]) for x in ("A", "KAP", "RC", "W"))
    MARGIN = mp.mpf(P["MARGIN"]); NT = P["NT"]
    rows = []
    for K in (2, 3):
        gx, gw = gauss(K); rx, rw = radau(K)
        mom = [mp.fsum(w * x ** p for x, w in zip(gx, gw)) - mp.fsum(w * x ** p for x, w in zip(rx, rw)) for p in range(2 * K)]
        assert all(abs(m) < mp.mpf(10) ** -40 for m in mom[:2 * K - 1]) and abs(mom[2 * K - 1]) > mp.mpf(10) ** -3
        dpair = mp.sqrt(mp.fsum((x - y) ** 2 for x, y in zip(gx + gw, rx + rw)))
        for dEta in (mp.mpf(d) for d in P["DETAS"]):
            rbar = RC + dEta
            SG, SR = budget(gx, gw, dEta), budget(rx, rw, dEta)
            assert max(SG, SR) <= 1 - MARGIN
            kG, kR = kernel(gx, gw, dEta), kernel(rx, rw, dEta)
            dk = [x - y for x, y in zip(kG, kR)]
            vG, vR = impulse(kG, NT), impulse(kR, NT)
            c = c_series(kG, dk, NT)
            tail = max(abs(kG[-1]), abs(vG[-1]) / KAP, abs(c[-1]) / max(abs(x) for x in c))
            assert tail < mp.mpf(10) ** -15, tail
            T_nec = 1 / (KAP ** 2 * mp.fsum(x ** 2 for x in c))
            T_nec_cf = (1 - rbar) ** (4 * K) * (1 - SG) ** 2 / (4 * KAP ** 2 * W ** 2) * dEta ** (-(4 * K - 2))
            sig = min(smin(jac_kernel(gx, gw, dEta, K)), smin(jac_kernel(rx, rw, dEta, K)))
            sigv = min(smin(jac_taps(gx, gw, dEta, K)), smin(jac_taps(rx, rw, dEta, K)))
            dv2 = mp.fsum((x - y) ** 2 for x, y in zip(vG, vR))
            row = {"panel": name, "K": K, "dEta": float(dEta), "S_G": float(SG), "S_R": float(SR),
                   "pair_distance": float(dpair), "T_nec": float(T_nec), "T_nec_closed_form": float(T_nec_cf),
                   "N_nec_over_sigma2": float(1 / dv2), "sigma_min_kernel_jacobian": float(sig),
                   "sigma_min_tap_jacobian": float(sigv), "truncation_tail": float(tail)}
            for tag, eps in (("dec", dpair / 2), ("eps01", EPS01)):
                estar = eps * sig
                L = 2 * K
                while 8 * mp.sqrt(L) * W * rbar ** L / ((1 - rbar) * MARGIN ** 2) > estar / 2:
                    L += 1
                row[f"L_{tag}"] = L
                row[f"T_suff_{tag}"] = float(max(128 * L ** 2 / (MARGIN ** 4 * BETA),
                                                 2048 * L / (KAP ** 2 * MARGIN ** 4 * BETA * estar ** 2)))
                row[f"N_suff_over_sigma2_{tag}"] = float((mp.sqrt(2 * K) + mp.sqrt(2 * mp.log(1 / (2 * BETA)))) ** 2
                                                         / (sigv ** 2 * eps ** 2))
            rows.append(row)
            print(row, flush=True)
    return rows


rows = []
for name, P in PANELS.items():
    rows += run_panel(name, P)
ratios = {}
for K in (2, 3):
    r = [x for x in rows if x["K"] == K and x["panel"] == "A"]
    ratios[K] = [r[i]["T_nec"] / r[i - 1]["T_nec"] for i in (1, 2)]
    rb = [x for x in rows if x["K"] == K and x["panel"] == "B"]
    ratios[f"B{K}"] = [rb[1]["T_nec"] / rb[0]["T_nec"]]
print("T_nec ratios on halving dEta:", ratios, flush=True)
out = {"params": {"panels": PANELS, "beta": 0.05, "confidence": "1 - 2 beta = 0.9",
                  "obs_per_year_daily": 252, "obs_per_year_minute": 390 * 252},
       "rows": rows, "T_nec_halving_ratios": ratios}
json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "finite_sample_table.json", "w"), indent=1)
