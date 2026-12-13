"""Class targets near a cutoff, and the largest root of the dealer equation (synthetic; reads no data).

Part 1 (Main Theorem 7.1(iv)). Two classes with weight 0.10 each. Class B has memory 0.50 + 0.75 D, class A 0.50 -/+ 0.50 D in
markets 0 and 1. The rule halts memories below 0.50; ceiling 0.45, a = 0.30, kappa = 0.50. Halting A leaves 0.40 in the limit,
halting nothing 0.50. The records are N independent reset experiments, each 30 price responses and two flow responses per
class, with independent noise of standard deviation 0.01. N5 is the count at which the Gaussian test has 5% errors.

Part 2 (Technical Appendix, Proposition on unknown dealer primitives). With d = 1 - phi_0, D = d + abar, b = 1 - D and
rho = sigma_F/sigma_e > 1 the slope of the dealer equation at the candidate root, before any cut, is
  slope = 1 - b (1 + rho^2) / (d (rho^2 - 1)) - (1/d) sum_i c_i r_i / (D - r_i).
Strict convexity and F(1) > 0 make the candidate the largest root if and only if slope >= 0.

Writes targets_and_roots.json; --check compares.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

from purchase import same

OUT = Path(__file__).with_name('targets_and_roots.json')
A0, KAPPA, LAGS, TAU, CUTOFF, CEILING = 0.30, 0.50, 30, 0.01, 0.50, 0.45
Z5 = 1.6448536269514722


# ------------------------------------------------------------------------------------------------- part 1 ---
def record(classes):
    """Price responses v_0..v_29 (v_0 = kappa) and each class's flow at the first two dates after the reset."""
    v = [KAPPA]
    k = [sum(w * r ** m for r, w in classes) for m in range(LAGS)]
    for t in range(1, LAGS):
        v.append(A0 * v[-1] + KAPPA * sum(k[m] * v[t - 1 - m] for m in range(t)))
    flows = [x for r, w in classes for x in (w * v[0], w * (r * v[0] + v[1]))]
    return np.array(v), np.array(flows)


def halted_budget(classes):
    if any(r == CUTOFF for r, _ in classes):
        raise ValueError('a memory at the cutoff: state which side it belongs to')
    return A0 + sum(KAPPA * w / (1 - r) for r, w in classes if r > CUTOFF)


def cutoff_rows():
    out = []
    for D in (0.05, 0.025, 0.0125, 0.00625):
        m = [[(0.5 - 0.5 * D, 0.1), (0.5 + 0.75 * D, 0.1)], [(0.5 + 0.5 * D, 0.1), (0.5 + 0.75 * D, 0.1)]]
        (v0, f0), (v1, f1) = (record(x) for x in m)
        sep2 = (np.sum((v0 - v1) ** 2) + np.sum((f0 - f1) ** 2)) / TAU ** 2
        out.append(dict(half_width=D, budgets_after_rule=[halted_budget(x) for x in m],
                        cutoff_distance=min(abs(r - CUTOFF) for x in m for r, _ in x),
                        second_flow_change=float(f1[1] - f0[1]), flow_share_of_separation=float(np.sum((f0 - f1) ** 2) / TAU ** 2 / sep2),
                        resets_for_5_percent=math.ceil((2 * Z5) ** 2 / sep2)))
    return out


def contribution_bound(samples=20000, seed=1212):
    """|g - g'| <= kappa |w - w'|/(1 - R) + kappa W |r - r'|/(1 - R)^2 for g = kappa w/(1 - r), r <= R: largest ratio found."""
    rng = np.random.default_rng(seed)
    W, R = 0.5, 0.9
    w, w2 = rng.uniform(0, W, (2, samples))
    r, r2 = rng.uniform(0, R, (2, samples))
    left = np.abs(KAPPA * w / (1 - r) - KAPPA * w2 / (1 - r2))
    right = KAPPA * np.abs(w - w2) / (1 - R) + KAPPA * W * np.abs(r - r2) / (1 - R) ** 2
    return float(np.max(left / right))


def largest(classes, tie=1e-12):
    """Index of the class with the largest contribution, or None when the two largest tie."""
    g = [KAPPA * w / (1 - r) for r, w in classes]
    order = sorted(range(len(g)), key=lambda i: -g[i])
    return None if len(g) > 1 and g[order[0]] - g[order[1]] <= tie else order[0]


# ------------------------------------------------------------------------------------------------- part 2 ---
def slope(abar, rho, phi0, atoms):
    d = 1 - phi0
    D = d + abar
    return 1 - (1 - D) * (1 + rho ** 2) / (d * (rho ** 2 - 1)) - sum(c * r / (D - r) for c, r in atoms) / d


def equation(y, abar, rho, phi0, atoms, theta=1.0):
    """The dealer equation at z = D + y written in the law of the record and (abar, rho) (proof of the proposition)."""
    d, b = 1 - phi0, phi0 - abar
    D, s = d + abar, 4 * d * d * rho ** 2 / (1 + rho ** 2) ** 2
    v, z = d + y, d + abar + y
    h = (d + math.sqrt(d * d - s)) / (v + math.sqrt(v * v - s))
    mass0 = phi0 - sum(c for c, _ in atoms)
    return y - b + theta * h / d * (mass0 * D - abar + sum(c * z * (D - r) / (z - r) for c, r in atoms))


def upper_tail(abar, rho, phi0, atoms):
    """Root of the equation in (D, 1), or None, by bisection on a strictly convex function that is positive at z = 1."""
    b = phi0 - abar
    f = lambda y: equation(y, abar, rho, phi0, atoms)  # noqa: E731
    assert f(b) > 0
    if slope(abar, rho, phi0, atoms) >= 0:
        return None
    lo, hi = 1e-9, b
    assert f(lo) < 0
    for _ in range(200):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if f(m) < 0 else (lo, m)
    return 1 - phi0 + abar + (lo + hi) / 2


def one_group(rho):
    """One group: abar = r = 0.20, w = 0.15, sigma_xi = sigma_e = 1, A = 0.60/(1 + rho^2). phi_0 = 0.40, atom 0.15."""
    phi0, atoms = 0.40, [(0.15, 0.20)]
    m = slope(0.2, rho, phi0, atoms)

    def central(h):
        return (equation(h, 0.2, rho, phi0, atoms) - equation(-h, 0.2, rho, phi0, atoms)) / (2 * h)
    fd = (4 * central(1e-4) - central(2e-4)) / 3  # Richardson: the h^2 term cancels
    assert abs(fd - m) < 1e-5 * max(1, abs(m)) and abs(equation(0.0, 0.2, rho, phi0, atoms)) < 1e-15
    up = upper_tail(0.2, rho, phi0, atoms) if abs(m) > 1e-12 else None
    return dict(rho=rho, slope=0.0 if abs(m) < 1e-12 else m, largest_root=up or 0.8,
                verdict='fold' if abs(m) < 1e-12 else 'kept' if m > 0 else 'rejected')


def random_checks(n=4000, seed=12121):
    """Random laws: the slope test against a root search, and that it survives raising abar or rho."""
    rng = np.random.default_rng(seed)
    kept = rejected = 0
    for _ in range(n):
        k = rng.integers(1, 4)
        atoms = list(zip(rng.uniform(0.005, 0.2, k), rng.uniform(0.05, 0.9, k)))
        mass = sum(c for c, _ in atoms)
        a0 = rng.uniform(0.01, 0.6)
        phi0 = a0 + mass
        if phi0 + sum(c * r / (1 - r) for c, r in atoms) >= 0.98:
            continue
        d, rmax = 1 - phi0, max(r for _, r in atoms)
        amax = a0 * d / (1 - a0)
        alo = max(0.0, rmax - d)
        if amax <= alo:
            continue
        abar, rho = rng.uniform(alo, amax) + 1e-9, 1 + rng.exponential(1.0) + 1e-3
        if abar > amax:
            continue
        m = slope(abar, rho, phi0, atoms)
        ys = np.linspace(1e-6, phi0 - abar, 400)
        crosses = min(equation(y, abar, rho, phi0, atoms) for y in ys) < -1e-13
        if abs(m) > 1e-3:
            assert crosses == (m < 0), (m, atoms, abar, rho)
        if m >= 0:
            kept += 1
            assert slope(rng.uniform(abar, amax), rho + rng.exponential(2.0), phi0, atoms) >= -1e-12
        else:
            rejected += 1
    return dict(kept=kept, rejected=rejected)


def certify(bracket, curve, error, floor, admissible, solver_error=1e-12, grid=2001):
    """The certificate of the appendix for a computed principal root.

    curve: estimated F on the admissible interval; error: bound on |estimate - F| there; floor: certified lower bound of
    F' on the bracket. Returns ('certified', root, radius) or ('deferred', reason). The tail is checked with the
    estimate's own values on a grid and, as a grid proves nothing between its points, with the supplied Lipschitz bound.
    """
    (l, u), (lo, hi), (F, lipschitz) = bracket, admissible, curve
    if not lo <= l < u <= hi:
        return 'deferred', 'the bracket is not inside the admissible interval'
    if floor <= 0:
        return 'deferred', 'no positive slope bound on the bracket'
    if not (F(l) < -error and F(u) > error):
        return 'deferred', 'the end points do not separate the root from the error band'
    z = np.linspace(u, hi, grid)
    if min(F(x) for x in z) - lipschitz * (hi - u) / (grid - 1) / 2 <= error:
        return 'deferred', 'a larger root is not excluded'
    a, b = l, u
    while b - a > solver_error:
        m = (a + b) / 2
        a, b = (m, b) if F(m) < 0 else (a, m)
    return 'certified', (a + b) / 2, (error + solver_error * lipschitz) / floor


def certificate_cases():
    phi0, atoms = 0.40, [(0.15, 0.20)]
    out = {}

    def case(name, rho, bracket, error, floor, shift=0.0):
        F = lambda z: equation(z - 0.8, 0.2, rho, phi0, atoms) + shift  # noqa: E731
        s = 4 * (1 - phi0) ** 2 * rho ** 2 / (1 + rho ** 2) ** 2
        r = certify(bracket, (F, 12.0), error, floor, (0.2 + math.sqrt(s) + 1e-9, 1.0))  # low-impact domain
        z = np.linspace(*bracket, 401)
        assert r[0] == 'deferred' or min(np.diff([F(x) for x in z]) / np.diff(z)) >= floor, f'{name}: slope bound {floor} is false'
        out[name] = list(r[:2]) if r[0] == 'deferred' else [r[0], round(r[1], 9), r[2]]
    case('two roots, bracket at the larger one', 1.1, (0.85, 0.89), 1e-3, 0.39)  # the smallest slope there is 0.3944
    case('two roots, bracket at the smaller one', 1.1, (0.798, 0.81), 1e-4, 0.5)
    case('bracket between the two roots', 1.1, (0.81, 0.83), 1e-3, 0.5)
    case('regular single root', 3.0, (0.77, 0.83), 1e-3, 0.3)
    case('fold: no slope bound', math.sqrt(15 / 7), (0.79, 0.83), 1e-3, 0.0)
    case('no sign change', 3.0, (0.82, 0.86), 1e-3, 0.3)
    case('bracket outside the admissible interval', 3.0, (0.50, 0.83), 1e-3, 0.3)
    wave = lambda z: 0.5 * (z - 0.80) if z < 0.84 else 0.02 - 2.0 * (z - 0.84) if z < 0.86 else -0.02 + (z - 0.86)  # noqa: E731
    r = certify((0.78, 0.82), (wave, 2.0), 1e-3, 0.5, (0.75, 1.0))
    out['a first crossing with a second one above it'] = list(r[:2])
    case('error band too wide', 3.0, (0.79, 0.81), 0.05, 0.3)
    return out


def result():
    perm = [[(0.45, 0.1), (0.5375, 0.1)], [(0.5375, 0.1), (0.45, 0.1)]]
    assert np.allclose(record(perm[0])[0], record(perm[1])[0], atol=1e-16) and largest(perm[0]) == 1 and largest(perm[1]) == 0
    assert largest([(0.5, 0.1), (0.5, 0.1)]) is None
    tied = [(0.50, 0.10), (0.75, 0.05)]                      # equal contributions, different weights and memories
    assert largest(tied) is None and abs(KAPPA * .10 / .50 - KAPPA * .05 / .25) < 1e-15
    f = record(tied)[1]
    assert abs(f[0] - f[2]) > 1e-3 and abs(f[1] - f[3]) > 1e-3    # the tags tell the two classes apart all the same
    rng = np.random.default_rng(17)                          # the class picked from estimates within eps loses at most 2 eps
    for _ in range(2000):
        g = rng.uniform(0, 1, 4)
        eps = rng.uniform(0, .3)
        assert g.max() - g[np.argmax(g + rng.uniform(-eps, eps, 4))] <= 2 * eps + 1e-12
    try:
        halted_budget([(0.5, 0.1)])
        raise AssertionError('a memory at the cutoff must be refused')
    except ValueError:
        pass
    return dict(cutoff=cutoff_rows(), limits_after_rule=[A0 + KAPPA * .1 / .5, A0 + 2 * KAPPA * .1 / .5],
                contribution_bound_largest_ratio=contribution_bound(),
                one_group=[one_group(x) for x in (1.1, math.sqrt(15 / 7), 3.0)], random_laws=random_checks(),
                certificate=certificate_cases())


def main():
    r = json.loads(json.dumps(result()))
    assert [x['resets_for_5_percent'] for x in r['cutoff']] == [25, 100, 400, 1603]
    assert all(x['budgets_after_rule'][0] < CEILING < x['budgets_after_rule'][1] for x in r['cutoff'])
    assert r['contribution_bound_largest_ratio'] <= 1
    assert [x['verdict'] for x in r['one_group']] == ['rejected', 'fold', 'kept']
    if '--check' in sys.argv:
        same(r, json.loads(OUT.read_text()))
        print('targets_and_roots.json: every field reproduced')
        return
    OUT.write_text(json.dumps(r, indent=1) + '\n')
    print(json.dumps(r, indent=1))


if __name__ == '__main__':
    main()
