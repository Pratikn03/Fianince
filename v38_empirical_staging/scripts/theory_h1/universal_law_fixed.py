"""Fixed information-slope computation for universal_law_check.py (19 Dec 2026).

What is fixed. The original script estimates the Fisher information for the first weight, 1/[F^{-1}]_{00} with
F = J^T J, from a central finite-difference Jacobian J of the closed-loop impulse response, in double precision.
For K = 3 the matrix F has condition number of order 1e14 to 1e17 at the spacings used, so its smallest eigenvalues,
and the information for one weight, are below double-precision resolution: the computed F has negative eigenvalues,
the information can come out negative and its logarithm NaN (the archived power/K=3 cell), or positive but meaningless.
This version computes J exactly (analytic tap derivatives and forward-mode differentiation of the response recursion)
in 60-digit arithmetic and inverts F in the same precision. Model, families, centres, scales, spacings, record length
and the fitted slope (first three spacings, as in the original) are unchanged; the slope over all four spacings is
also reported.
"""
import json
import sys
import numpy as np
from numpy.polynomial import legendre as Lg
import mpmath as mp

mp.mp.dps = 60
T = 300                     # response length, as in the original response2(k, T=300)
M = 400                     # taps in the original; only lags < T enter a response of length T
a, kappa, W = mp.mpf("0.3"), mp.mpf("0.5"), mp.mpf("0.2")
CENTRE = {"power": mp.mpf("2.5"), "hump": mp.mpf("0.5"), "window": mp.mpf(8)}
SCALE = {"power": mp.mpf(1), "hump": mp.mpf("0.2"), "window": mp.mpf(3)}
Ds = [mp.mpf("0.4"), mp.mpf("0.2"), mp.mpf("0.1"), mp.mpf("0.05")]
NL = min(T, M)
c15 = mp.mpf("1.5")


def tap(fam, th, m):
    if fam == "power":
        return (m + 1) ** (-th)
    if fam == "hump":
        return (m + 1) * th ** m * (1 - th) ** 2
    E = mp.e ** ((m - th) / c15)
    return 1 / ((1 + E) * th)


def dtap(fam, th, m):
    if fam == "power":
        return -mp.log(m + 1) * (m + 1) ** (-th)
    if fam == "hump":
        return (m + 1) * ((m * th ** (m - 1) if m > 0 else 0) * (1 - th) ** 2 - 2 * th ** m * (1 - th))
    E = mp.e ** ((m - th) / c15)
    return -1 / (th ** 2 * (1 + E)) + E / (c15 * th * (1 + E) ** 2)


def gauss(K):
    x, w = Lg.leggauss(K)
    return x, w / 2


def radau(K):
    c = [0] * (K + 1); c[K - 1] = 1; c[K] = 1
    x = np.sort(np.real(Lg.legroots(c)))
    V = np.vander(x, K, increasing=True).T
    mom = np.array([(1 + (-1) ** j) / (2 * (j + 1)) for j in range(K)])
    return x, np.linalg.solve(V, mom)


def mp_gauss(K):
    """Gauss-Legendre nodes and weights (unit mass) in full precision, refined from numpy by mpmath root polishing."""
    x, w = gauss(K)
    xs = [mp.findroot(lambda t: mp.legendre(K, t), mp.mpf(float(xi))) for xi in x]
    # weights from the moment equations of orders 0..K-1
    A = mp.matrix([[xi ** j for xi in xs] for j in range(K)])
    b = mp.matrix([(1 + (-1) ** j) / mp.mpf(2 * (j + 1)) for j in range(K)])
    return xs, list(mp.lu_solve(A, b))


def response_and_jacobian(fam, w, th):
    """h_t and dh_t/d(w_1..w_K, th_1..th_K), t < T, by forward-mode differentiation of the recursion."""
    K = len(w)
    P = 2 * K
    taps_i = [[tap(fam, th[i], m) for m in range(NL)] for i in range(K)]
    dtaps_i = [[dtap(fam, th[i], m) for m in range(NL)] for i in range(K)]
    k = [mp.fsum(w[i] * taps_i[i][m] for i in range(K)) for m in range(NL)]
    dk = [[taps_i[i][m] for m in range(NL)] for i in range(K)] + \
         [[w[i] * dtaps_i[i][m] for m in range(NL)] for i in range(K)]
    h = [mp.mpf(0)] * T
    dh = [[mp.mpf(0)] * T for _ in range(P)]
    h[0] = kappa
    for t in range(1, T):
        n = min(t, NL)
        h[t] = a * h[t - 1] + kappa * mp.fsum(k[m] * h[t - 1 - m] for m in range(n))
        for p in range(P):
            dh[p][t] = a * dh[p][t - 1] + kappa * mp.fsum(dk[p][m] * h[t - 1 - m] + k[m] * dh[p][t - 1 - m]
                                                          for m in range(n))
    return k, h, dh


def info_first_weight(fam, K, D, nodes, wts):
    th = [CENTRE[fam] + SCALE[fam] * D * s for s in nodes]
    w = [W * x for x in wts]
    k, h, dh = response_and_jacobian(fam, w, th)
    assert kappa * mp.fsum(abs(x) for x in k) + a < 1, "unstable"
    P = 2 * K
    F = mp.matrix(P, P)
    for i in range(P):
        for j in range(P):
            F[i, j] = mp.fsum(dh[i][t] * dh[j][t] for t in range(T))
    Finv = mp.inverse(F)
    ev = mp.eigsy(F, eigvals_only=True)
    lam = 1 / Finv[0, 0]
    return lam, min(ev), max(ev) / min(ev)


def slope(xs, ys):
    lx = [float(mp.log(x)) for x in xs]; ly = [float(mp.log(y)) for y in ys]
    return float(np.polyfit(lx, ly, 1)[0])


out = {}
for fam in ("power", "hump", "window"):
    for K in (2, 3):
        gx, gw = mp_gauss(K)
        lams, mins, conds = [], [], []
        for D in Ds:
            lam, emin, cond = info_first_weight(fam, K, D, gx, gw)
            lams.append(lam); mins.append(emin); conds.append(cond)
            print(fam, K, float(D), "info_first_weight", mp.nstr(lam, 8), "min_eig", mp.nstr(emin, 6),
                  "cond", mp.nstr(cond, 4), flush=True)
        out[f"{fam}_K{K}"] = {
            "info_first_weight": [mp.nstr(x, 12) for x in lams],
            "min_eig_F": [mp.nstr(x, 8) for x in mins],
            "cond_F": [mp.nstr(x, 6) for x in conds],
            "slope_information_for_weight_first3": slope(Ds[:3], lams[:3]),
            "slope_information_for_weight_all4": slope(Ds, lams),
            "predicted_information_slope": 4 * K - 2,
        }
        print(fam, K, out[f"{fam}_K{K}"]["slope_information_for_weight_first3"],
              out[f"{fam}_K{K}"]["slope_information_for_weight_all4"], flush=True)
json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "universal_law_fixed_results.json", "w"), indent=1)
