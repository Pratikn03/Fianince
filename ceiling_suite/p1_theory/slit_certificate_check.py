"""Numerical validation of the explicit slit-disk annulus certificate (Paper 1, Lean Revision 36, workstream W1).

Conventions are those of `Paper1Revision35.SlitAnnulusCert b`:
  annulus R < |zeta| < 1, outer circle -> unit circle, inner circle -> slit [0, b],
  Psi(zeta0(z)) = z and |zeta0(z)| = R^(1 - hSlit b z) for z in (b, 1).

Explicit formula (validated below).  With q = R^4 and the theta-type product
      P(x) = (1 - x) * prod_{n>=1} (1 - q^n x)(1 - q^n / x),
      Psi(zeta) = R^2 * P(-zeta/R)^2 / (zeta * P(-R zeta)^2).
Equivalently, in u = log zeta, Psi(e^u) = kappa * (wp(u - l - i pi) - wp(2 l)) where wp is the Weierstrass
function of the lattice 4 l Z + 2 pi i Z, l = -log R, and (dPsi/du)^2 = c Psi (Psi - b)(Psi - 1/b).
R is fixed by Psi(R) = b; equivalently l = pi K(b') / (2 K(b)), b' = sqrt(1 - b^2) (Groetzsch ring modulus).

Checks (for several b): Psi(R) = b; |Psi| = 1 on |zeta| = 1; Psi(inner circle) in [0, b]; |Psi| < 1 and Psi
not in the slit in the open annulus; injectivity on a grid; Psi' != 0; the cubic ODE with a constant c;
the wp representation; the identity |zeta0(z)| = R^(1 - hSlit b z) with hSlit the elliptic formula of Rev35;
the modulus formula for l; the collar bound with collar_c = min(kappa, 1), kappa = log(1/b)/log(1/R), from
|Psi(zeta)| <= |zeta|^kappa; the slit-distance ratio dist(Psi, [0,b]) / (|zeta| - R)^2; hSlit monotone, in
(0, 1) and > gamma(z) = log(z/b)/log(1/b).
"""
import json
import mpmath as mp

mp.mp.dps = 20


def P(x, q, N=60):
    s = 1 - x
    for n in range(1, N + 1):
        qn = q ** n
        s *= (1 - qn * x) * (1 - qn / x)
    return s


def Psi(zeta, R):
    q = R ** 4
    return R ** 2 * P(-zeta / R, q) ** 2 / (zeta * P(-R * zeta, q) ** 2)


def b_of_R(R):
    return mp.re(Psi(mp.mpf(R), R))


def R_of_b(b):
    return mp.findroot(lambda R: b_of_R(R) - b, (mp.mpf('1e-6') + 0 * b, mp.mpf(1) - mp.mpf('1e-6')),
                       solver='anderson')


def R_of_b_bisect(b):
    lo, hi = mp.mpf('1e-12'), mp.mpf(1) - mp.mpf('1e-12')
    # b_of_R is increasing in R
    for _ in range(200):
        mid = (lo + hi) / 2
        if b_of_R(mid) < b:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def hSlit(b, z):
    a = b / (1 + mp.sqrt(1 - b ** 2))
    w = (z - a) / (1 - a * z)
    A = a + 1 / a
    x = w + 1 / w
    rho = lambda t: ((t ** 2 - 4) * (A ** 2 - t ** 2)) ** (-mp.mpf(1) / 2)
    return mp.quad(rho, [x, A]) / mp.quad(rho, [2, A])


def wp(z, w1, w2, N=40):
    """Weierstrass wp via the q-series for periods w1 (real) and w2 (Im w2/w1 > 0)."""
    tau = w2 / w1
    qq = mp.exp(1j * mp.pi * tau)
    v = mp.pi * z / w1
    s = 1 / mp.sin(v) ** 2 - mp.mpf(1) / 3
    for n in range(1, N + 1):
        s += 8 * n * qq ** (2 * n) / (1 - qq ** (2 * n)) * (1 - mp.cos(2 * n * v))
    return (mp.pi / w1) ** 2 * s


def wp_bruteforce(z, w1, w2, M=60):
    s = 1 / z ** 2
    for m in range(-M, M + 1):
        for n in range(-M, M + 1):
            if m == 0 and n == 0:
                continue
            l = m * w1 + n * w2
            s += 1 / (z - l) ** 2 - 1 / l ** 2
    return s


def check(b):
    b = mp.mpf(b)
    out = {'b': float(b)}
    R = R_of_b_bisect(b)
    l = -mp.log(R)
    out['R'] = float(R)
    out['Psi(R)-b'] = float(abs(Psi(R, R) - b))
    out['Psi(1)'] = complex(Psi(mp.mpf(1), R)).__repr__()
    out['Psi(-R)'] = float(abs(Psi(-R, R)))
    # modulus formula
    bp = mp.sqrt(1 - b ** 2)
    l_formula = mp.pi * mp.ellipk(bp ** 2) / (2 * mp.ellipk(b ** 2))
    out['l_minus_piK(b\')/2K(b)'] = float(abs(l - l_formula))
    # outer / inner circles
    th = [2 * mp.pi * k / 97 for k in range(97)]
    out['max_outer_||Psi|-1|'] = float(max(abs(abs(Psi(mp.expj(t), R)) - 1) for t in th))
    inner_vals = [Psi(R * mp.expj(t), R) for t in th]
    out['max_inner_|Im|'] = float(max(abs(mp.im(v)) for v in inner_vals))
    out['inner_re_range'] = [float(min(mp.re(v) for v in inner_vals)), float(max(mp.re(v) for v in inner_vals))]
    # interior
    kappa = mp.log(1 / b) / mp.log(1 / R)
    out['kappa'] = float(kappa)
    collar_c = min(kappa, 1)
    worst_inside, worst_collar, worst_kappa, worst_slit, worst_deriv = 0, mp.inf, -mp.inf, mp.inf, mp.inf
    pts, vals = [], []
    nr, nt = 40, 120
    for i in range(nr + 1):
        r = R + (1 - R) * mp.mpf(i) / nr
        if i == nr:
            r = mp.mpf(1)
        for k in range(nt):
            t = 2 * mp.pi * (k + 0.37) / nt
            zeta = r * mp.expj(t)
            v = Psi(zeta, R)
            av = abs(v)
            # |Psi| <= |zeta|^kappa
            worst_kappa = max(worst_kappa, av - r ** kappa)
            if i < nr:
                worst_collar = min(worst_collar, (1 - av) / (1 - r))
            # distance to slit [0,b]
            xr = min(max(mp.re(v), 0), b)
            d = abs(v - xr)
            if r > R:
                worst_slit = min(worst_slit, d / (r - R) ** 2)
            if 0 < i < nr:
                worst_inside = max(worst_inside, av)
                pts.append(zeta)
                vals.append(v)
                dPsi = mp.diff(lambda s: Psi(s, R), zeta)
                worst_deriv = min(worst_deriv, abs(dPsi))
    out['max_|Psi|_open_annulus'] = float(worst_inside)
    out['max(|Psi|-|zeta|^kappa)'] = float(worst_kappa)
    out['min (1-|Psi|)/(1-|zeta|)'] = float(worst_collar)
    out['collar_c=min(kappa,1)'] = float(collar_c)
    out['min dist(Psi,slit)/(|zeta|-R)^2'] = float(worst_slit)
    out['min |Psi\'| on grid'] = float(worst_deriv)
    # injectivity on grid: minimal |Psi(p)-Psi(q)| / |p-q| over grid pairs (coarse)
    import itertools
    sub = list(zip(pts, vals))[::7]
    mininj = mp.inf
    for (p1, v1), (p2, v2) in itertools.combinations(sub, 2):
        mininj = min(mininj, abs(v1 - v2) / abs(p1 - p2))
    out['min |dPsi|/|dzeta| over grid pairs'] = float(mininj)
    # ODE (dPsi/du)^2 = c Psi (Psi-b)(Psi-1/b)
    cs = []
    for u in [mp.mpc(-l / 3, 0.4), mp.mpc(-l / 2, 2.0), mp.mpc(-0.1 * l, -1.3), mp.mpc(0.5 * l, 0.7)]:
        F = lambda uu: Psi(mp.exp(uu), R)
        d = mp.diff(F, u)
        v = F(u)
        cs.append(d ** 2 / (v * (v - b) * (v - 1 / b)))
    out['ODE_c_values'] = [complex(c).__repr__() for c in cs]
    out['ODE_c_spread'] = float(max(abs(c - cs[0]) for c in cs))
    # wp representation, lattice 4l Z + 2 pi i Z
    w1, w2 = 4 * l, 2j * mp.pi
    e = wp(2 * l, w1, w2)
    u0 = mp.mpc(-0.3 * l, 0.9)
    kap = Psi(mp.exp(u0), R) / (wp(u0 - l - 1j * mp.pi, w1, w2) - e)
    errs = []
    for u in [mp.mpc(-0.7 * l, 2.2), mp.mpc(-0.2 * l, -0.5), mp.mpc(0.3 * l, 1.1)]:
        errs.append(abs(Psi(mp.exp(u), R) - kap * (wp(u - l - 1j * mp.pi, w1, w2) - e)))
    out['wp_kappa'] = complex(kap).__repr__()
    out['wp_rep_err'] = float(max(errs))
    out['wp_qseries_vs_bruteforce'] = float(abs(wp(u0, w1, w2) - wp_bruteforce(u0, w1, w2, 40)))
    # zeta0 identity
    errs = []
    hs = []
    for frac in [0.05, 0.2, 0.5, 0.8, 0.95]:
        z = b + (1 - b) * mp.mpf(frac)
        t = mp.findroot(lambda s: mp.re(Psi(s, R)) - z, R + (1 - R) * mp.mpf(frac))
        h = hSlit(b, z)
        hs.append((float(z), float(h)))
        errs.append(abs(t - R ** (1 - h)))
        gamma = mp.log(z / b) / mp.log(1 / b)
        assert h > gamma and 0 < h < 1, (z, h, gamma)
    out['max |zeta0 - R^(1-h)|'] = float(max(errs))
    out['h_samples'] = hs
    out['h_increasing'] = all(hs[i][1] < hs[i + 1][1] for i in range(len(hs) - 1))
    return out


if __name__ == '__main__':
    res = [check(b) for b in ['0.1', '0.3', '0.5', '0.8', '0.95']]
    for r in res:
        for k, v in r.items():
            print(f'{k:40s} {v}')
        print('-' * 60)
    with open(__file__.replace('.py', '_results.json'), 'w') as f:
        json.dump(res, f, indent=1)
