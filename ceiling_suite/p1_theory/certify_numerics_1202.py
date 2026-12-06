"""Certify, by ball arithmetic, every deterministic value quoted in the numerical checks of Theorems 7.3 and 7.4.

Uses Arb (python-flint) at 200 bits. Every quantity is an interval that provably contains the exact value; a printed
number is certified when the whole interval rounds to it (half a unit in its last digit). Simulation medians, fitted
slopes of simulated errors, the walk-on-spheres estimates and the second-order cone program of Section S18(b) are
illustrations and are not certified here; the theorems are machine-checked in Lean without them.

Certified:
  Theorem 7.4 (Section S18, numerical check (a)): the eight pairs (gamma, h) and h, gamma at rbar = 0.7, z = 0.75 and
    0.85, with h from the elliptic formula of Section S18 written as F(phi, m)/K(m) (incomplete and complete elliptic
    integrals of the first kind, m = (A^2 - 4)/A^2, sin^2 phi = (A^2 - x^2)/(A^2 - 4)); gamma = log(z/rbar)/log(1/rbar).
  Theorem 7.3 (Section on the equilibrium cut, numerical checks (b), (c), (d)): roots of F(D; theta) = D - 1 +
    theta kappa_-(D) S_M(D): on a grid of 4,000 cells covering the branch interval, every cell has either a certified
    constant sign of F or a certified sign change together with a certified constant sign of dF/dD, so the roots are
    exactly the bracketed ones, each unique in its cell; the principal root is the largest. The budgets are evaluated on
    the root enclosures. (Numerical checks (d) and (e), fitted slopes, are illustrations.)
Writes certify_numerics_1202_results.json. Exit status 0 iff every printed value is certified.
"""
import json
import sys
from pathlib import Path

from flint import arb, acb, ctx

ctx.prec = 200
OUT = Path(__file__).with_name('certify_numerics_1202_results.json')
HERE = Path(__file__).resolve().parent
SUPP = HERE.parent / 'papers' / 'paper1_jedc_short' / 'Paper1_JEDC_online_supplement.tex'


def A(x):
    return arb(str(x)) if not isinstance(x, arb) else x


def lo(x):
    return float(x.lower())


def hi(x):
    return float(x.upper())


def rounds_to(x, printed):
    """True iff every point of the ball x lies in [p - h, p + h), p the printed decimal, h half a unit in its last
    digit (so the whole ball rounds to `printed`)."""
    d = len(printed.split('.')[1]) if '.' in printed else 0
    half = arb(5) / arb(10) ** (d + 1)
    p = arb(printed)
    return bool((x - (p - half)).lower() >= 0) and bool(((p + half) - x).lower() > 0)


# ------------------------------------------------------------------------------------------- Theorem 7.4 ---
def h_elliptic(b, z):
    b, z = A(b), A(z)
    a = b / (1 + (1 - b * b).sqrt())
    w = (z - a) / (1 - a * z)
    AA = a + 1 / a
    x = w + 1 / w
    m = (AA * AA - 4) / (AA * AA)
    phi = ((AA * AA - x * x) / (AA * AA - 4)).sqrt().asin()
    num = acb.elliptic_f(acb(phi), acb(m))
    den = acb(m).elliptic_k()
    h = num / den
    assert abs(float(h.imag.mid())) < 1e-50 and h.imag.rad() < 1e-50
    return h.real


def gamma(b, z):
    b, z = A(b), A(z)
    return (z / b).log() / (1 / b).log()


EXACT_PAIRS = [  # (rbar, z, gamma printed, h printed) from Supplement Section S18, numerical check (a)
    ('0.5', '0.55', '0.138', '0.335'), ('0.5', '0.65', '0.379', '0.570'), ('0.5', '0.75', '0.585', '0.725'),
    ('0.5', '0.9', '0.848', '0.902'), ('0.9', '0.91', '0.105', '0.294'), ('0.9', '0.93', '0.311', '0.516'),
    ('0.9', '0.95', '0.513', '0.676'), ('0.9', '0.98', '0.808', '0.877'),
]
MODULUS_POINTS = [('0.7', '0.75', '0.1934', '0.4018'), ('0.7', '0.85', '0.5444', '0.6981')]


# ------------------------------------------------------------------------------------------- Theorem 7.3 ---
def kappa_minus(D, prim):
    abar, Aa, sF2, sX2 = prim
    disc = (D - abar) ** 2 - 4 * Aa ** 2 * sF2 * sX2
    return D * ((D - abar) - disc.sqrt()) / (2 * Aa * sX2)


def SM(D, w, r):
    return sum((wi / (D - ri) for wi, ri in zip(w, r)), arb(0))


def F(D, th, w, r, prim):
    return D - 1 + th * kappa_minus(D, prim) * SM(D, w, r)


def dF(D, th, w, r, prim):
    """dF/dD, from the closed forms of kappa_-' and S_M'."""
    abar, Aa, sF2, sX2 = prim
    q = (D - abar) ** 2 - 4 * Aa ** 2 * sF2 * sX2
    sq = q.sqrt()
    kap = D * ((D - abar) - sq) / (2 * Aa * sX2)
    dkap = (((D - abar) - sq) + D * (1 - (D - abar) / sq)) / (2 * Aa * sX2)
    dSM = -sum((wi / (D - ri) ** 2 for wi, ri in zip(w, r)), arb(0))
    return 1 + th * (dkap * SM(D, w, r) + kap * dSM)


def budget(D, th, w, r, prim):
    """S* at a root D: a* + kappa* sum_i w~_i/(1 - r_i), w~_i = th w_i (D - abar)/(D - r_i)."""
    abar = prim[0]
    kap = kappa_minus(D, prim)
    return abar / D + kap / D * sum((th * wi * (D - abar) / (D - ri) / (1 - ri) for wi, ri in zip(w, r)), arb(0))


def ball(a, b):
    """A ball containing the interval [a, b]."""
    a, b = A(a), A(b)
    c = (a + b) / 2
    rad = ((b - a) / 2).abs_upper() + c.rad() if hasattr(arb, 'abs_upper') else (((b - a) / 2) + c.rad()).upper()
    return arb(c.mid(), rad)


def sign_on(f, a, b, depth=0, max_depth=40):
    """+1 if f > 0 on [a, b], -1 if f < 0, else None (bisection on interval enclosures)."""
    v = f(ball(a, b))
    if v.lower() > 0:
        return 1
    if v.upper() < 0:
        return -1
    if depth >= max_depth:
        return None
    m = (A(a) + A(b)) / 2
    s1 = sign_on(f, a, m, depth + 1, max_depth)
    s2 = sign_on(f, m, b, depth + 1, max_depth)
    return s1 if (s1 is not None and s1 == s2) else None


def certify_root(f, guess, width='1e-30'):
    """A ball containing a root of f near `guess`, by a certified sign change on [guess - width, guess + width]."""
    g, wdt = A(guess), A(width)
    a, b = g - wdt, g + wdt
    fa, fb = f(arb(a.mid())), f(arb(b.mid()))
    if (fa.upper() < 0 and fb.lower() > 0) or (fa.lower() > 0 and fb.upper() < 0):
        return ball(a.mid(), b.mid())
    raise ValueError(f'no certified sign change around {guess}')


def refine_root(f, a, b, iters=200):
    """Float-free bisection on certified signs between a and b (f(a) f(b) < 0); returns (a, b) narrowed."""
    a, b = A(a), A(b)
    sa = 1 if f(arb(a.mid())).lower() > 0 else -1
    for _ in range(iters):
        m = arb(((a + b) / 2).mid())
        fm = f(m)
        if fm.lower() > 0:
            sm = 1
        elif fm.upper() < 0:
            sm = -1
        else:
            break
        if sm == sa:
            a = m
        else:
            b = m
    return a, b


def gauss_pair_K2(rc='0.6', deta='0.1', W_eff='0.2', D='0.8', abar='0.4'):
    rc, deta, W_eff, D, abar = map(A, (rc, deta, W_eff, D, abar))
    s = 1 / arb(3).sqrt()
    out = {}
    # 2-point Gauss: nodes -s, s, weights 1/2; left Gauss-Radau: nodes -1, 1/3, weights 1/4, 3/4
    for name, nodes, wts in (('Gauss', [-s, s], [arb(1) / 2, arb(1) / 2]),
                             ('Gauss-Radau', [arb(-1), arb(1) / 3], [arb(1) / 4, arb(3) / 4])):
        r = [rc + deta * x for x in nodes]
        w = [W_eff * om * (D - ri) / (D - abar) for om, ri in zip(wts, r)]
        out[name] = (w, r)
    return out


def all_roots(th, w, r, prim, lo_D, grid=4000):
    """Certified enclosures of every root of F(.; th) on [lo_D, 1]: sign of F certified on each grid cell; a cell
    without a certified sign is split. Returns list of (a, b) brackets with certified opposite signs at the ends."""
    f = lambda D: F(D, th, w, r, prim)  # noqa: E731
    pts = [A(lo_D) + (1 - A(lo_D)) * k / grid for k in range(grid + 1)]
    vals = []
    for p in pts:
        v = f(arb(p.mid()))
        vals.append(1 if v.lower() > 0 else (-1 if v.upper() < 0 else 0))
    brackets = []
    for k in range(grid):
        if vals[k] * vals[k + 1] < 0:
            # the root in this cell is unique: dF/dD has a certified constant sign on the whole cell
            if sign_on(lambda D: dF(D, th, w, r, prim), pts[k], pts[k + 1], max_depth=12) is None:
                raise ValueError('could not certify a unique root in a cell')
            brackets.append((pts[k], pts[k + 1]))
        elif vals[k] == 0 or vals[k + 1] == 0:
            raise ValueError('grid point with uncertified sign')
        else:
            # no sign change at the ends: certify that F keeps its sign on the whole cell
            s = sign_on(f, pts[k], pts[k + 1], max_depth=12)
            if s is None:
                raise ValueError(f'could not certify the sign of F on [{float(pts[k].mid())}, {float(pts[k+1].mid())}]')
    return brackets


def theorem_7_3_checks():
    res = {}
    prim = (A('0.4'), A('0.16') / A('0.85'), A('1.0'), A('0.25'))
    abar, Aa, sF2, sX2 = prim
    pair = gauss_pair_K2()
    w, r = pair['Gauss']
    dmin = abar + 2 * Aa * (sF2 * sX2).sqrt()
    lo_D = max(float(dmin.upper()), float(max(x.upper() for x in r))) + 1e-12
    out = {}
    for th in ('1', '0.5'):
        thv = A(th)
        brs = all_roots(thv, w, r, prim, lo_D)
        rts = []
        for a, b in brs:
            a2, b2 = refine_root(lambda D: F(D, thv, w, r, prim), a, b)
            Dball = ball(a2.mid(), b2.mid())
            rts.append(dict(D=Dball, S=budget(Dball, thv, w, r, prim)))
        out[th] = rts
    # principal root: the largest; lower root: the other one (two roots on this branch interval)
    pre, post = out['1'], out['0.5']
    assert len(pre) == 2 and len(post) == 2, (len(pre), len(post))
    pre_lower, pre_principal = sorted(pre, key=lambda t: float(t['D'].mid()))
    post_lower, post_principal = sorted(post, key=lambda t: float(t['D'].mid()))
    fixed = pre_principal['S'] * 0 + (abar / pre_principal['D']) + arb('0.5') * (pre_principal['S'] - abar / pre_principal['D'])
    res['b'] = {
        'post_principal_root': (post_principal['D'], '0.954'),
        'pre_principal_budget': (pre_principal['S'], '0.650'),
        'post_principal_budget': (post_principal['S'], '0.487'),
        'fixed_impact_budget': (fixed, '0.557'),
        'post_lower_root': (post_lower['D'], '0.702'),
        'pre_lower_budget': (pre_lower['S'], '0.755'),
        'post_lower_budget': (post_lower['S'], '0.913'),
    }
    # (c) one group at 0.7 (weight 0.02) and groups at 0 and 0.93 matched at the pre-cut root and at 1
    prim2 = (A('0.6'), A('0.2'), A('1.0'), A('0.25'))
    w1, r1 = [A('0.02')], [A('0.7')]
    dmin2 = prim2[0] + 2 * prim2[1] * (prim2[2] * prim2[3]).sqrt()
    lo2 = max(float(dmin2.upper()), 0.7) + 1e-12
    brs = all_roots(arb(1), w1, r1, prim2, lo2)
    a, b = max(brs, key=lambda t: float(t[0].mid()))
    a2, b2 = refine_root(lambda D: F(D, arb(1), w1, r1, prim2), a, b)
    D = ball(a2.mid(), b2.mid())
    r2 = [arb(0), A('0.93')]
    # weights solving S_M2(D) = S_M1(D), S_M2(1) = S_M1(1) (Cramer's rule on balls)
    a11, a12, a21, a22 = 1 / (D - r2[0]), 1 / (D - r2[1]), 1 / (1 - r2[0]), 1 / (1 - r2[1])
    c1, c2 = SM(D, w1, r1), SM(arb(1), w1, r1)
    det = a11 * a22 - a12 * a21
    w2 = [(c1 * a22 - a12 * c2) / det, (a11 * c2 - a21 * c1) / det]
    S1 = budget(D, arb(1), w1, r1, prim2)
    S2 = budget(D, arb(1), w2, r2, prim2)
    # D is also the principal (largest) pre-cut root of the two-group population
    lo_2 = max(float(dmin2.upper()), 0.93) + 1e-12
    a_, b_ = max(all_roots(arb(1), w2, r2, prim2, lo_2), key=lambda t: float(t[0].mid()))
    assert bool((D - a_).lower() > 0) and bool((b_ - D).lower() > 0), 'D is not the principal root of population 2'
    posts = []
    for w_, r_ in ((w1, r1), (w2, r2)):
        lo_ = max(float(dmin2.upper()), max(float(x.upper()) for x in r_)) + 1e-12
        brs = all_roots(arb('0.5'), w_, r_, prim2, lo_)
        a, b = max(brs, key=lambda t: float(t[0].mid()))
        a2, b2 = refine_root(lambda D_: F(D_, arb('0.5'), w_, r_, prim2), a, b)
        Dp = ball(a2.mid(), b2.mid())
        posts.append(budget(Dp, arb('0.5'), w_, r_, prim2))
    res['c'] = {
        'D': (D, '0.9533'), 'w_at_0': (w2[0], '0.062054'), 'w_at_0.93': (w2[1], '0.00032288'),
        'S_star_one_group': (S1, '0.6871'), 'S_star_two_groups': (S2, '0.6871'),
        'post_budget_one_group': (posts[0], '0.6379'), 'post_budget_two_groups': (posts[1], '0.6286'),
    }
    return res


def main():
    report = {'h_gamma_pairs': [], 'modulus_points': [], 'theorem_7_3': {}, 'all_certified': True}
    ok = True
    for b, z, g_p, h_p in EXACT_PAIRS + MODULUS_POINTS:
        g, h = gamma(b, z), h_elliptic(b, z)
        cg, ch = rounds_to(g, g_p), rounds_to(h, h_p)
        rec = dict(rbar=b, z=z, gamma=[lo(g), hi(g)], gamma_printed=g_p, gamma_certified=cg,
                   h=[lo(h), hi(h)], h_printed=h_p, h_certified=ch, h_greater_than_gamma=bool((h - g).lower() > 0))
        key = 'h_gamma_pairs' if (b, z, g_p, h_p) in EXACT_PAIRS else 'modulus_points'
        report[key].append(rec)
        ok &= cg and ch and rec['h_greater_than_gamma']
    t73 = theorem_7_3_checks()
    for part, items in t73.items():
        report['theorem_7_3'][part] = {}
        for name, (x, printed) in items.items():
            c = rounds_to(x, printed)
            report['theorem_7_3'][part][name] = dict(enclosure=[lo(x), hi(x)], printed=printed, certified=c)
            ok &= c
    report['all_certified'] = ok
    report['precision_bits'] = ctx.prec
    OUT.write_text(json.dumps(report, indent=1))
    for k in ('h_gamma_pairs', 'modulus_points'):
        for rec in report[k]:
            print(k, rec['rbar'], rec['z'], 'gamma', rec['gamma_printed'], rec['gamma_certified'],
                  'h', rec['h_printed'], rec['h_certified'])
    for part, items in report['theorem_7_3'].items():
        for name, rec in items.items():
            print('7.3', part, name, rec['printed'], rec['certified'], rec['enclosure'])
    print('all certified:', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
