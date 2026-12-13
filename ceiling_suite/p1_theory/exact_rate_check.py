"""Numerical checks for the exact-rate and raw-price theorem (Main Theorem n:exactrate, 29 November 2026).

Checks, all on the setting of Main Theorem n:eqcut(iv):
  (a) h(z), the harmonic measure of the unit circle at z in the slit disk {|w|<1} minus [0, rbar], computed by a
      disk automorphism (slit -> [-a, a]), the Joukowski map and a harmonic series fitted to the boundary values;
      compared with gamma(z) = log(z/rbar)/log(1/rbar), the harmonic measure of the outer circle in the annulus,
      and cross-checked by a Brownian walk-on-spheres simulation (run `python exact_rate_check.py wos`, which adds
      the comparison to the results file).
  (b) The modulus omega(delta) = sup{ |int dnu/(z-r)| : ||(int r^t dnu)_t||_2 <= delta, |nu|(TV) <= 1, nu on [0,rbar] }
      solved as a second-order cone program; local slopes in log delta are compared with h(z). The worst case of
      truncation at the best depth is computed in closed form; its slopes are compared with gamma(z).
  (c) Fisher information (Whittle) about the truncation functional sum_j phi_j z^-(j+1) from returns
      Delta p = Delta F + Delta x versus from the pricing error x, on the realization of Supplement Section S-sec:eqcut.
  (d) Simulation: the post-cut budget estimated from returns alone, by the moment estimator of n:exactrate(i)
      (return autocovariances -> pricing-error autocovariances -> Yule-Walker) and by a Whittle fit, against the
      pricing-error estimator of n:eqcut(iv).
  (e) The identity S* = Xi(D_theta, S_M(1)) and the derivative of Xi used in the nondegeneracy condition.
Writes exact_rate_check_results.json next to this file.
"""
import json
from fractions import Fraction
from math import ceil, isqrt, log
import time
import warnings
from pathlib import Path

import numpy as np

from equilibrium_uniform_cut_check import (SM, ar_coeffs, gauss_pair, kappa_minus, long_ar, post_cut_from_phi,
                                           reduced, roots, simulate_ar)

warnings.filterwarnings('ignore')
OUT = Path(__file__).with_name('exact_rate_check_results.json')


def zeta_of(wp, a):
    s = np.sqrt(wp * wp - a * a + 0j)
    z1, z2 = (wp + s) / a, (wp - s) / a
    return np.where(np.abs(z1) >= np.abs(z2), z1, z2)


def harm(z, rbar, N=50, M=3000):
    a = (1 - np.sqrt(1 - rbar ** 2)) / rbar                     # automorphism w -> (w-a)/(1-aw) sends [0,rbar] to [-a,a]
    th = np.linspace(0, np.pi, M)
    zc = zeta_of(np.exp(1j * th), a)                              # Joukowski: w' = (a/2)(zeta + 1/zeta), |zeta| > 1
    B = lambda r, t: np.column_stack([np.log(r)] + [(r ** n - r ** (-n)) * np.cos(n * t) for n in range(1, N)])
    X = B(np.abs(zc), np.angle(zc))
    sc = np.abs(X).max(0)
    coef = np.linalg.lstsq(X / sc, np.ones(M), rcond=None)[0]
    resid = float(np.abs((X / sc) @ coef - 1).max())
    wp = (z - a) / (1 - a * z)
    zz = zeta_of(np.array([wp + 0j]), a)
    return float(((B(np.abs(zz), np.angle(zz)) / sc) @ coef)[0]), resid


def gamma(z, rbar):
    return float(np.log(z / rbar) / np.log(1 / rbar))


def modulus(z, delta, rbar, L=160, N=700):
    import cvxpy as cp
    r = rbar * (1 - np.cos(np.linspace(0, np.pi, N))) / 2
    V = np.vstack([r ** t for t in range(L)])
    nu = cp.Variable(N)
    pr = cp.Problem(cp.Maximize((1 / (z - r)) @ nu), [cp.norm(V @ nu, 2) <= delta, cp.norm(nu, 1) <= 1])
    pr.solve(solver='CLARABEL')
    return float(pr.value)


def truncation_worst(z, delta, rbar):
    return min(delta * np.sqrt(sum(z ** (-2 * (t + 1)) for t in range(L))) + (rbar / z) ** L / (z - rbar)
               for L in range(1, 400))


def realization():
    prim = (0.4, 0.16 / 0.85, 1.0, 0.25)
    (wG, rG), _ = gauss_pair(2, 0.6, 0.05, 0.2, 0.8, 0.4)
    D = max(d for d, s in roots(1.0, wG, rG, prim) if s > 0)
    phi, red = ar_coeffs(D, 1.0, wG, rG, prim, 120)
    Dt = max(d for d, s in roots(0.5, wG, rG, prim) if s > 0)
    S_true = reduced(Dt, 0.5, wG, rG, prim)['S_direct']
    sig_e = red['kappa_star'] * np.sqrt(prim[3])                 # x-innovation = (kappa/D) xi
    A = np.zeros((120, 120)); A[0] = phi; A[1:, :-1] = np.eye(119)
    rho = float(max(abs(np.linalg.eigvals(A))))
    return prim, wG, rG, D, Dt, phi, S_true, sig_e, rho


def acov(y, L):
    n = len(y)
    f = np.fft.rfft(y, 2 * n)
    power = f * np.conj(f)
    # Release the transform before the inverse FFT allocates its work arrays.
    # This is algebraically identical but lets the 32-million-record check run
    # in the memory-constrained reproduction environment.
    del f
    return np.fft.irfft(power)[:L + 1] / n



def price_record_log_depths(return_count, rbar, covariance_radius):
    """Return the Yule–Walker order and covariance inversion depth in Theorem 7.4(i).

    covariance_radius is a common geometric covariance radius for the model class.
    """
    if return_count < 2 or not 0 < rbar < 1 or not 0 < covariance_radius < 1:
        raise ValueError("require at least two returns and both radii in (0, 1)")
    order = _logarithmic_order(return_count, rbar)
    depth = max(order + 1, _logarithmic_order(return_count, covariance_radius))
    return order, depth


def _logarithmic_order(return_count, radius):
    return ceil(log(return_count) / (-2 * log(radius)))


def price_record_cut_budget(
    prices, prim, theta, rbar, margin, return_lag_depth=None, *, covariance_radius=None,
):
    """Theorem 7.4(i) plug-in from a price record with known dealer primitives.

    Supply the deterministic return_lag_depth or a common covariance_radius
    to compute it from the record length.
    Returns (budget, post-cut root, pre-cut root), with NaNs on fallback.
    """
    from scipy.linalg import LinAlgError, solve, toeplitz

    prices = np.asarray(prices, dtype=float)
    if prices.ndim != 1 or prices.size < 3 or not np.isfinite(prices).all():
        raise ValueError("prices must be a finite one-dimensional record of length at least three")
    if not 0 <= theta < 1 or not (0 < rbar < 1 and margin > 0):
        raise ValueError("theta must lie in [0, 1), with 0 < rbar < 1 and a positive margin")
    abar, A, sF2, sX2 = prim
    if theta == 0:
        return abar, 1.0, np.nan

    returns = np.diff(prices)
    T = len(returns)
    if return_lag_depth is None:
        if covariance_radius is None:
            raise ValueError("supply return_lag_depth or covariance_radius")
        L, return_lag_depth = price_record_log_depths(T, rbar, covariance_radius)
    else:
        if covariance_radius is not None:
            raise ValueError("supply only one of return_lag_depth and covariance_radius")
        L = _logarithmic_order(T, rbar)
    if not L + 1 <= return_lag_depth < T:
        raise ValueError("return_lag_depth must be at least L + 1 and shorter than the return record")
    dmin = abar + 2 * A * np.sqrt(sF2 * sX2)
    floor = max(dmin, rbar) + margin
    if not floor < 1:
        raise ValueError("the dealer and memory margins must allow a nonempty root interval")

    # The FFT computes the lagged products with denominator T; rescale to T-i.
    lags = np.arange(return_lag_depth + 1)
    covariance = acov(returns, return_lag_depth) * (T / (T - lags))
    c = np.array([-np.dot(lags[h + 1:] - h, covariance[h + 1:]) for h in range(L + 1)])
    try:
        phi = solve(toeplitz(c[:L]), c[1:], assume_a="pos")
    except LinAlgError:
        return np.nan, np.nan, np.nan
    # Refinement eventually puts a grid point inside the fixed left-hand slope interval.
    return post_cut_from_phi(phi, prim, theta, search_floor=floor, grid_points=max(4001, isqrt(T) + 1))

def price_record_ceiling_decision(
    prices, prim, theta, rbar, margin, return_lag_depth=None, *,
    radius, ceiling, covariance_radius=None,
):
    """Return True for below the ceiling, False for above, or None to abstain.

    The caller supplies the confidence radius for the estimated budget.
    """
    radius, ceiling = float(radius), float(ceiling)
    if not np.isfinite(radius) or radius < 0 or not np.isfinite(ceiling):
        raise ValueError("radius must be finite and nonnegative, and ceiling must be finite")
    budget, _, _ = price_record_cut_budget(
        prices, prim, theta, rbar, margin, return_lag_depth,
        covariance_radius=covariance_radius,
    )
    if not np.isfinite(budget):
        return None

    # Exact comparisons of the supplied binary floats preserve strict endpoints.
    estimate, error, threshold = map(Fraction, (float(budget), radius, ceiling))
    if estimate + error < threshold:
        return True
    if threshold < estimate - error:
        return False
    return None


def main():
    res = {}
    # (a)
    tab = []
    for rb in (0.5, 0.629, 0.7, 0.9):
        for frac in (0.1, 0.3, 0.5, 0.8):
            z = round(rb + (1 - rb) * frac, 3)
            h, resid = harm(z, rb)
            tab.append(dict(rbar=rb, z=z, gamma=gamma(z, rb), h=h, boundary_residual=resid))
    res['h_vs_gamma'] = tab
    # (b)
    mods = {}
    for z in (0.75, 0.85):
        ds = 10.0 ** -np.arange(3, 9, 1.0)
        om = [modulus(z, d, 0.7) for d in ds]
        tr = [truncation_worst(z, d, 0.7) for d in ds]
        mods[str(z)] = dict(rbar=0.7, h=harm(z, 0.7)[0], gamma=gamma(z, 0.7), deltas=ds.tolist(), modulus=om,
                            modulus_local_slopes=np.diff(np.log(om)).tolist() and (np.diff(np.log(om)) / np.diff(np.log(ds))).tolist(),
                            truncation=tr, truncation_local_slopes=(np.diff(np.log(tr)) / np.diff(np.log(ds))).tolist())
    res['modulus'] = mods
    # (c), (e)
    prim, wG, rG, D, Dt, phi, S_true, sig_e, rho = realization()
    abar = prim[0]
    s1 = SM(1.0, wG, rG)
    Xi = lambda d: 1 - 0.5 * s1 * (1 - abar / d) * kappa_minus(d, *prim) / (1 - d)
    res['realization'] = dict(D_pre=D, D_theta=Dt, S_true=S_true, Xi_at_D_theta=Xi(Dt), dXi_dD=(Xi(Dt + 1e-6) - Xi(Dt - 1e-6)) / 2e-6,
                              sigma_e=sig_e, sigma_F=1.0, closed_loop_radius=rho, rbar=float(rG.max()),
                              gamma_at_D_theta=gamma(Dt, rG.max()), h_at_D_theta=harm(Dt, rG.max())[0])
    om = np.linspace(-np.pi, np.pi, 20001)[:-1]
    e = np.exp(-1j * om)
    j = np.arange(len(phi))
    Phi = (phi[None, :] * e[:, None] ** (j + 1)).sum(1)
    fx = sig_e ** 2 / (2 * np.pi * np.abs(1 - Phi) ** 2)
    fdp = prim[2] / (2 * np.pi) + np.abs(1 - e) ** 2 * fx
    fis = []
    for L in (8, 13, 20):
        G = np.array([2 * np.real(e ** (k + 1) / (1 - Phi)) for k in range(L)])
        Gp = G * (np.abs(1 - e) ** 2 * fx / fdp)[None, :]
        Ix, Ip = (G @ G.T) / len(om) / 2, (Gp @ Gp.T) / len(om) / 2
        for z in (Dt, 0.75):
            l = z ** (-(np.arange(L) + 1.0))
            fis.append(dict(L=L, z=z, variance_ratio_returns_over_x=float(l @ np.linalg.solve(Ip, l) / (l @ np.linalg.solve(Ix, l)))))
    res['fisher'] = fis
    # (d)
    from scipy.linalg import solve, toeplitz
    from scipy.optimize import minimize
    NS = 2048

    def whittle(dp, L):
        n = len(dp) // NS
        P = (np.abs(np.fft.rfft(dp[:n * NS].reshape(n, NS), axis=1)) ** 2 / (2 * np.pi * NS)).mean(0)[1:-1]
        w = np.arange(1, NS // 2) * 2 * np.pi / NS
        ee = np.exp(-1j * w)
        E = ee[None, :] ** (np.arange(L)[:, None] + 1)

        def nll(p):
            f = prim[2] / (2 * np.pi) + np.abs(1 - ee) ** 2 * np.exp(p[L]) / (2 * np.pi * np.abs(1 - p[:L] @ E) ** 2)
            return np.sum(np.log(f) + P / f)
        best = None
        for init in (np.r_[0.3, np.zeros(L - 1), np.log(0.05)], np.r_[0.15, 0.1, np.zeros(L - 2), np.log(0.04)]):
            r = minimize(nll, init, method='L-BFGS-B', options=dict(maxiter=5000))
            best = r if best is None or r.fun < best.fun else best
        return best.x[:L]

    rng = np.random.default_rng(20261129)
    sims = []
    for T in (125000, 500000, 2000000, 8000000, 32000000):
        L = int(np.ceil(np.log(T) / (2 * np.log(1 / rG.max()))))
        Lp = int(np.ceil(np.log(T) / (2 * np.log(1 / rho)))) + 5
        ex, mo, wh = [], [], []
        t0 = time.time()
        for rep in range(20):
            x = simulate_ar(phi, T + 1, rng, sigma=sig_e)
            dp = np.diff(x) + rng.standard_normal(T) * np.sqrt(prim[2])
            if T <= 500000:
                S1, _, _ = post_cut_from_phi(long_ar(x, L), prim, 0.5)
                ex.append(abs(S1 - S_true))
            del x
            d = acov(dp, Lp + 1)
            c = np.array([-sum((i - h) * d[i] for i in range(h + 1, Lp + 1)) for h in range(L + 1)])
            try:
                S2, _, _ = post_cut_from_phi(solve(toeplitz(c[:L]), c[1:L + 1]), prim, 0.5)
            except Exception:
                S2 = np.nan
            mo.append(abs(S2 - S_true) if np.isfinite(S2) else np.inf)
            if T <= 8000000:
                S3, _, _ = post_cut_from_phi(whittle(dp, L), prim, 0.5)
                wh.append(abs(S3 - S_true) if np.isfinite(S3) else np.inf)
        row = dict(T=T, L=L, Lprime=Lp, reps=20,
                   x_record_median=float(np.median(ex)) if ex else None,
                   returns_moment_median=float(np.median(mo)), returns_moment_no_root_share=float(np.mean(~np.isfinite(mo))),
                   returns_whittle_median=float(np.median(wh)) if wh else None,
                   returns_whittle_no_root_share=float(np.mean(~np.isfinite(wh))) if wh else None, seconds=round(time.time() - t0))
        sims.append(row)
        print(row, flush=True)
    res['returns_simulation'] = sims
    OUT.write_text(json.dumps(res, indent=1, default=float))
    print('wrote', OUT)


def wos(z, rbar, n=200000, eps=1e-5, seed=0):
    rng = np.random.default_rng(seed)
    w = np.full(n, z + 0j); done = np.zeros(n, bool); hit = np.zeros(n, bool)
    while not done.all():
        a = ~done; wa = w[a]
        d1 = 1 - np.abs(wa); d2 = np.abs(wa - np.clip(wa.real, 0, rbar)); d = np.minimum(d1, d2)
        o1 = d1 < eps; o2 = (d2 < eps) & ~o1
        idx = np.where(a)[0]
        hit[idx[o1]] = True; done[idx[o1 | o2]] = True
        mv = ~(o1 | o2)
        w[idx[mv]] = wa[mv] + d[mv] * np.exp(1j * rng.uniform(0, 2 * np.pi, mv.sum()))
    return float(hit.mean())


if __name__ == '__main__' and 'wos' in __import__('sys').argv[1:]:
    res = json.loads(OUT.read_text())
    rows = []
    for z in (0.75, 0.85, 0.95):
        rows.append(dict(rbar=0.7, z=z, h_series=harm(z, 0.7)[0], h_walk_on_spheres=wos(z, 0.7), paths=200000))
    res['walk_on_spheres'] = rows
    OUT.write_text(json.dumps(res, indent=1, default=float))
    print(rows)
elif __name__ == '__main__':
    main()
