"""Numerical checks for Supplement Propositions prop:audit_exact and prop:atom_activity. Exact pmf convolution, no data files."""

import math

import numpy as np
from scipy.optimize import nnls
from scipy.special import dawsn

rng = np.random.default_rng(7)
TOL = 1e-9
C0 = 0.905


def share(p, x):
    return p + (1 - p) * np.minimum(x, 1)


def central(n):
    return math.comb(n, n // 2) / 2.0**n


def bern_sum(nus):
    out = np.array([1.0])
    for v in nus:
        out = np.convolve(out, [1 - v, v])
    return out


def pairs_any(p):
    return min(1.0, 2 * (1 - p.max()))


def pairs_unit(p):
    """Max sum q_j with q_{j-1}+q_j <= 2 p_j: greedy on a path is optimal."""
    tot, prev = 0.0, 0.0
    for j in range(len(p) - 1):
        q = max(0.0, min(2 * p[j] - prev, 2 * p[j + 1]))
        tot, prev = tot + q, q
    return tot


def r_of(p):
    e = np.concatenate([[0], p, [0]])
    a, b = e[:-1], e[1:]
    ok = a + b > 0
    return math.sqrt(0.5 * np.sum((a[ok] - b[ok]) ** 2 / (a[ok] + b[ok])))


def random_sym(k):
    h = rng.dirichlet(np.ones(k + 1) * rng.choice([0.3, 1, 5]))
    p = np.concatenate([h[:0:-1] / 2, [h[0]], h[1:] / 2])
    return p


def check_linear():
    """Exact frontier for linear kinks, capped fine, and the three inequality forms."""
    worst_paper = 9.0
    for _ in range(20000):
        p, x, g = rng.uniform(0.01, 0.99), rng.uniform(0, 1), rng.uniform(0.2, 3)
        m, phi = rng.uniform(1.1, 6), rng.uniform(0.05, 4)
        q = x / m
        tmin = max(g, g / share(p, x), (g - q * phi) / p)

        def lock(t, p=p, q=q, m=m, phi=phi, g=g):
            return min(t, p * t + q * min(m * (1 - p) * t, phi)) >= g

        assert lock(tmin * (1 + 1e-9)) and not lock(tmin * (1 - 1e-9))
        f = share(p, x) ** 2
        assert f <= x + (1 - x) * p**2 + TOL
        worst_paper = min(worst_paper, (x + p**2) / f)
        s = share(p, x)
        for D in (lambda r: r**1.5, lambda r: np.expm1(r), lambda r: max(r, 5 * r - 8)):
            assert s * D(g / s) >= D(g) - TOL
    # additive form of the paper fails for beta = 1/2 and for a convex kinked loss
    p, x = 0.01, 0.1
    assert share(p, x) ** 0.5 > x + p**0.5

    def kinked(r):
        return r if r <= 4 else r + 1e6 * (r - 4)

    p, x = 0.2, 0.1
    assert (x + kinked(1) / kinked(1 / p)) * kinked(1 / share(p, x)) < 1
    print("1. linear-kink frontier ok; min slack of (x+p^2)/s^2 =", round(worst_paper, 4))


def fee_effect(p, sig):
    """sig: slopes on cells -K-1..K. Returns G, H for gbar units (half jumps)."""
    jump = np.diff(sig)
    k = len(p) // 2
    return jump[k] / 2, float(jump @ p) / 2


def check_general():
    """Random convex fees against [x+(1-x)r]^-2 and the convex-loss bound."""
    tight = 0.0
    for _ in range(20000):
        k = int(rng.integers(1, 9))
        p = random_sym(k)
        e = np.concatenate([[0], p, [0]])
        pi = (e[:-1] + e[1:]) / 2
        inc = rng.exponential(size=k + 1) * (rng.random(k + 1) < 0.6)
        inc2 = rng.exponential(size=k + 1) * (rng.random(k + 1) < 0.6)
        sig = np.concatenate([-np.cumsum(inc2)[::-1], np.cumsum(inc)])
        x = rng.choice([0, rng.random(), 1])
        G, H = fee_effect(p, sig)
        width = x * G + (1 - x) * min(G, H)
        if width < 1e-9:
            continue
        sig = sig / width
        A = float(pi @ sig**2)
        r = r_of(p)
        bound = (x + (1 - x) * r) ** -2
        assert A >= bound - 1e-7
        tight = max(tight, bound / A)
        kap = 0.5 * np.abs(np.diff(e)).sum()
        assert r >= p[k] - TOL and r >= kap - TOL
        if x == 0:
            for D in (lambda t: t, lambda t: t**1.3, lambda t: np.maximum(t, 6 * t - 9)):
                assert pi @ D(np.abs(sig)) >= kap * D(1 / kap) - 1e-7
    print("2. general convex fees ok; closest bound/value =", round(tight, 4))
    print("   n   p0^-2    staircase=n+1   ratio   linear-loss outer kink")
    for n in (4, 16, 64, 256):
        p = np.array([math.comb(n, i) / 2.0**n for i in range(n + 1)])
        e = np.concatenate([[0], p, [0]])
        pi = (e[:-1] + e[1:]) / 2
        k = n // 2
        sig = 2 * (np.arange(-k - 1, k + 1) + 0.5)
        G, H = fee_effect(p, sig)
        A = pi @ sig**2
        assert abs(G - 1) < 1e-9 and abs(H - 1) < 1e-9 and abs(A - n - 1) < 1e-6
        assert abs(r_of(p) ** 2 - 1 / (n + 1)) < 1e-9
        lam = 1 + (1 - p[k]) / p[-1]
        out = np.ones(k + 1)
        out[-1] = lam
        sig2 = np.concatenate([-out[::-1], out])
        G2, H2 = fee_effect(p, sig2)
        assert abs(G2 - 1) < 1e-6 and abs(H2 - 1) < 1e-6
        print(f"  {n:3d} {p[k]**-2:8.2f} {A:10.2f} {A*p[k]**2:12.4f} {pi@np.abs(sig2):10.4f}")
    # numerical optimum for x between 0 and 1 (cone projection, symmetric fees)
    n, k = 64, 32
    p = np.array([math.comb(n, i) / 2.0**n for i in range(n + 1)])
    ph = p[k:]
    pih = np.concatenate([ph[:-1] + ph[1:], [ph[-1]]])
    for x in (0.0, 0.02, 0.1, 0.5, 1.0):
        c = (1 - x) * ph.copy()
        c[0] += x
        keep = pih > 1e-14
        c, w = c[keep], np.sqrt(pih[keep])
        A = np.tril(np.ones((len(c), len(c)))) * w[:, None]
        b = np.linalg.solve(A.T, c)
        d, _ = nnls(A, b)
        val = 1 / np.sum((A @ d) ** 2)
        lo, hi = (x + (1 - x) * r_of(p)) ** -2, share(p[k], x) ** -2
        assert lo - 1e-6 <= val <= hi + 1e-6
        print(f"   x={x:4.2f}: lower {lo:7.3f} <= optimum {val:7.3f} <= linear kink {hi:7.3f}")


def check_bang():
    """Corner optimality: holds iff r^2 D'(r) is nonincreasing (elasticity >= 2)."""
    x = np.linspace(0, 1, 4001)
    p = 0.1
    r = 1 / share(p, x)
    for eps in (0.5, 1.5, 2.0, 2.5, 4.0):
        # D' = r |x'(r)| = r^-eps  =>  D up to constants
        D = np.log(r) if eps == 1 else (r ** (1 - eps) - 1) / (1 - eps)
        gap = (D - ((1 - x) * D[0] + x * D[-1])).min()
        assert (gap >= -1e-9) == (eps >= 2)
    c_m = 10.0
    L = 0.5 * r**2 + c_m * x
    i = int(L.argmin())
    print(f"3. corner test ok; quadratic example: {L[0]:.2f}, {L[-1]:.2f}, "
          f"interior {L[i]:.2f} at q={x[i]/2:.3f}")


def check_atoms():
    y = np.linspace(0.01, 20, 200001)
    c = math.sqrt(2 * (2 * y * dawsn(y)).max() / math.pi)
    assert c <= C0
    worst = 0.0
    for _ in range(3000):
        ps = [rng.dirichlet(np.ones(int(rng.integers(2, 5))) * rng.choice([0.2, 1, 9]))
              for _ in range(int(rng.integers(1, 40)))]
        s = np.array([1.0])
        for q in ps:
            s = np.convolve(s, q)
        law = bern_sum([pairs_any(q) for q in ps])
        up = sum(v * central(i) for i, v in enumerate(law))
        lam = sum(pairs_any(q) for q in ps)
        assert s.max() <= up + TOL and up <= C0 / math.sqrt(lam) + TOL
        v = sum((q * np.arange(len(q)) ** 2).sum() - (q @ np.arange(len(q))) ** 2 for q in ps)
        assert s.max() >= 1 / math.sqrt(1 + 12 * v) - TOL
        l1 = bern_sum([pairs_unit(q) for q in ps])
        assert r_of(s) ** 2 <= sum(w / (i + 1) for i, w in enumerate(l1)) + TOL
        worst = max(worst, s.max() / up)
    print(f"4. atom bounds ok; constant {c:.4f}; closest max-atom/upper = {worst:.4f}")
    print("   local limit theorem: n, P(S=0), Gaussian value, error, proved bound")
    step = np.array([0.15, 0.2, 0.3, 0.2, 0.15])
    z = np.arange(-2, 3)
    var, beta = step @ z**2, step @ np.abs(z) ** 3
    nu = pairs_unit(step)
    for n in (50, 200, 800, 3200):
        s = np.array([1.0])
        for bit in bin(n)[2:]:
            s = np.convolve(s, s)
            if bit == "1":
                s = np.convolve(s, step)
        p0 = s[len(s) // 2]
        lam, v = (n - 1) * nu, n * var
        gau = 1 / math.sqrt(2 * math.pi * v)
        bd = (math.pi**3 / 12 * n * beta / lam**2
              + 3 * math.pi**4.5 / 64 * n * var**2 / lam**2.5
              + math.exp(-v * math.pi**2 / 2) / (math.pi**2 * v))
        assert abs(p0 - gau) <= bd
        print(f"   {n:5d} {p0:.6f} {gau:.6f} {abs(p0-gau):.2e} {bd:.2e}")


def check_dependent():
    """X_i=f(xi_i,xi_{i+1}), xi fair bits: exact law of S_B by transfer matrix."""
    fs = {"xi_i+xi_{i+1}-1": lambda a, b: a + b - 1,
          "xi_{i+1}-xi_i (telescopes)": lambda a, b: b - a,
          "xi_i*xi_{i+1}": lambda a, b: a * b}
    print("5. one-dependent flows: a, then max atom * sqrt(B) at B=50,200,800")
    for name, f in fs.items():
        # Y = f(l, xi) + f(xi, r) given l, r
        a = np.mean([float(f(u, 0) + f(0, v) != f(u, 1) + f(1, v))
                     for u in (0, 1) for v in (0, 1)])
        row = []
        for B in (50, 200, 800):
            off = B
            st = np.zeros((2, 2 * B + 3))
            st[:, off] = 0.5
            for _ in range(B):
                new = np.zeros_like(st)
                for u in (0, 1):
                    for v in (0, 1):
                        new[v] += 0.5 * np.roll(st[u], f(u, v))
                st = new
            mx = st.sum(0).max()
            K = math.ceil((B - 1) / 3)
            if a > 0:
                assert mx <= C0 / math.sqrt(a * K) + TOL
            else:
                assert mx >= 1 / math.sqrt(1 + 24 * 0.5) - TOL
            row.append(mx * math.sqrt(B))
        print(f"   {name:28s} a={a:.2f} ", " ".join(f"{t:.3f}" for t in row))


if __name__ == "__main__":
    check_linear()
    check_general()
    check_bang()
    check_atoms()
    check_dependent()
    print("all checks passed")
