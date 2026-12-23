"""Checks for the bounds on Kyle equilibria with a proportional fee (Section sec:kyle_fee_bounds).

The proofs are by hand. Part 1 verifies every decimal constant of the section in exact
rational arithmetic. Parts 2 to 4 are floating-point tests, not proofs:
2. pure monotone equilibria at a fee, computed by iterating the best-reply map on a grid
   (N <= 1000), with identities, bounds and the global optimality of the order;
3. the ordering of the signs of the order (lem:kfb_sign) and the weight inequality of
   thm:kfb_pure, on random price functions that need not be monotone;
4. the entropy inequality (lem:kfb_ent) on random profiles that are not equilibria.
Two negative controls must be rejected.
"""

import sys
from fractions import Fraction as Fr
from math import isqrt

import numpy as np

SQ2PI = np.sqrt(2 * np.pi)


# ---------- 1. exact constants ----------
class Iv:
    """Closed interval of positive rationals."""

    def __init__(self, lo, hi=None):
        self.lo, self.hi = Fr(lo), Fr(lo if hi is None else hi)
        assert 0 <= self.lo <= self.hi

    def __add__(self, o):
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __mul__(self, o):
        return Iv(self.lo * o.lo, self.hi * o.hi)

    def __truediv__(self, o):
        return Iv(self.lo / o.hi, self.hi / o.lo)

    def sqrt(self):
        d = 10**20
        lo = isqrt(self.lo.numerator * d * d // self.lo.denominator)
        hi = isqrt(-(-self.hi.numerator * d * d // self.hi.denominator)) + 1
        return Iv(Fr(lo, d), Fr(hi, d))


def atan_inv(n, terms=20):
    """Alternating series for arctan(1/n)."""
    s = [Fr((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(terms + 1)]
    a, b = sum(s[:-1]), sum(s)
    return Iv(min(a, b), max(a, b))


def constants():
    def i(x):
        return Iv(Fr(x))

    pi = i(16) * atan_inv(5) - i(4) * atan_inv(239)
    f, e = Fr(1), Fr(0)
    for k in range(25):
        e += f
        f /= k + 1
    e = Iv(e, e + 2 * f)
    c, k = (i(2) / pi).sqrt(), (pi / (i(2) * e)).sqrt()
    b3 = i(3).sqrt().sqrt()
    # integral of exp(-x^2/2) over [0,1]: alternating series
    t, fac, part = Fr(0), 1, []
    for j in range(14):
        t += Fr((-1) ** j, 2**j * fac * (2 * j + 1))
        fac *= j + 1
        part.append(t)
    kap1 = c * Iv(min(part[-2:]), max(part[-2:]))
    sth = ((c * c + i(4) * k).sqrt() - c) / i(2)
    h = (c.sqrt() + b3).sqrt()
    tot = i(4) + i(2) * i(2).sqrt() * h + i(4) * i(3).sqrt()
    r3 = i(3).sqrt()
    return {
        "k in (.760,.761)": k.lo > Fr("0.760") and k.hi < Fr("0.761"),
        "c in (.797,.798)": c.lo > Fr("0.797") and c.hi < Fr("0.798"),
        "theta > .313": (sth * sth).lo > Fr("0.313"),
        "c sqrt k < .696": (c * k.sqrt()).hi < Fr("0.696"),
        "k/sqrt c > .851": (k / c.sqrt()).lo > Fr("0.851"),
        "sqrt c < .894": c.sqrt().hi < Fr("0.894"),
        "k/c > .952": (k / c).lo > Fr("0.952"),
        "sqrt3/.313 < 5.6": (r3 / i("0.313")).hi < Fr("5.6"),
        "kappa(1) > .6826": kap1.lo > Fr("0.6826"),
        "sqrt3/kappa(1) < 2.54": (r3 / kap1).hi < Fr("2.54"),
        "1/kappa(1) < 1.47": (i(1) / kap1).hi < Fr("1.47"),
        "sqrt(sqrt c + 3^(1/4)) < 1.487": h.hi < Fr("1.487"),
        "net profit constant < 15.2": tot.hi < Fr("15.2"),
        "control: theta > .314 is refused": not (sth * sth).lo > Fr("0.314"),
    }


# ---------- 2. equilibria ----------
def phi(x):
    return np.exp(-x * x / 2) / SQ2PI


def kappa(z):
    x, w = np.polynomial.legendre.leggauss(60)
    return z * (w * phi(z * (x + 1) / 2)).sum()


C, K, B3 = np.sqrt(2 / np.pi), np.sqrt(np.pi / (2 * np.e)), 3**0.25


def equilibrium(n_tr, z, nv=900, dy=0.05, vmax=7.0, iters=3000):
    """Iterate price -> smoothed price -> order, with F(q)=v-z inverted by interpolation."""
    v = z + (vmax - z) * (np.arange(nv) + 0.5) / nv
    wv = phi(v) * (vmax - z) / nv
    atom = kappa(z)
    q = (v - z) / np.sqrt(max(z, 1 / n_tr))
    top = 4 * q[-1] + 30
    y = np.arange(0, top, dy)
    s = np.arange(-160, 161) * dy
    ker = phi(s) * dy
    for it in range(iters):
        ex = y[:, None] * q - q * q / 2
        m = np.maximum(ex.max(1), 0)[:, None]
        e1 = np.exp(ex - m) * wv
        e2 = np.exp(-y[:, None] * q - q * q / 2 - m) * wv
        p = ((e1 - e2) @ v) / ((e1 + e2).sum(1) + atom * np.exp(-m[:, 0]))
        full = np.concatenate([-p[:0:-1], p])
        g = np.convolve(full, ker, "same")[len(p) - 1 :]
        dg = np.convolve(full, -s * ker, "same")[len(p) - 1 :]
        cut = len(y) - 200
        big = g[:cut] + y[:cut] * dg[:cut] / n_tr
        big = np.maximum.accumulate(big) + 1e-13 * np.arange(cut)
        new = np.interp(v - z, big, y[:cut])
        err = np.abs((new - q) * np.sqrt(wv)).max()
        q = new
        if err < 1e-11:
            break
    pm, pa = np.interp(q, y[:cut], g[:cut]), np.interp(q, y[:cut], dg[:cut])
    # E p(Y)^2 by integration over y (independent of m and a)
    rho = sum(phi(y[:, None] + sg * q) @ wv for sg in (-1, 1)) + atom * phi(y)
    wt = np.full(len(y), dy)
    wt[0] = dy / 2
    ep2 = 2 * (rho * p * p * wt).sum()
    u = v - pm
    v2in = atom - 2 * z * phi(z)
    r = {"w": 1 - ep2, "evu": 2 * (wv * v * u).sum() + v2in, "gross": 2 * (wv * q * u).sum()}
    r["ea"] = 2 * (wv * pa).sum() + atom * dg[0]
    r["vol"] = 2 * (wv * q).sum()
    r["net"] = 2 * (wv * q * q * pa).sum() / n_tr
    r["corr"] = 2 * (wv * v * q * pa).sum() / n_tr
    r["u2a2"] = 2 * (wv * (u * u + pa * pa)).sum() + atom * dg[0] ** 2 + v2in
    r["ey"] = 2 * (rho * y * wt).sum()
    # global optimality for one trader, total order t on both sides of 0
    t = np.concatenate([-y[cut - 1 : 0 : -4], y[:cut:4]])
    gt = np.concatenate([-g[cut - 1 : 0 : -4], g[:cut:4]])
    dev = -np.inf
    for j in range(0, nv, 25):
        x = t - (1 - 1 / n_tr) * q[j]
        gain = x * (v[j] - gt) - z * np.abs(x) - q[j] / n_tr * (u[j] - z)
        dev = max(dev, gain.max())
    r["dev"], r["it"] = dev, it
    return r


def failures(r, n_tr, z, tol=2e-4):
    w, s, b, kz = r["w"], np.sqrt(r["w"]), B3 / np.sqrt(n_tr), kappa(z)
    margins = {
        "thm A": z * C + b * s - w,
        "thm B": s * (np.sqrt(w * (1 - w)) / z + C) - K,
        "entropy": s * r["ey"] - K,
        ".313": w - 0.313 * min(z, 1),
        "pure lower": w - kz,
        "monotone upper": kz + b * s - w,
        "volume": np.sqrt(w * (1 - w)) - r["ea"],
        "projection": w - r["u2a2"],
        "net lower": r["net"] - n_tr * max(w - C * z, 0) ** 2 / np.sqrt(3 * w),
        "optimality": -r["dev"],
    }
    if z <= 1 <= n_tr * z:
        margins["net upper"] = 15.2 * s * (n_tr * z) ** -0.2 - r["net"]
    ids = {
        "w=E[Vu]": w - r["evu"],
        "gross=E[a]": r["gross"] - r["ea"],
        "gross=fee+net": r["gross"] - z * r["vol"] - r["net"],
        "w=P+E[VXa]/N": w - kz - r["corr"],
    }
    return [k for k, x in margins.items() if x < -tol] + [k for k, x in ids.items() if abs(x) > tol]


# ---------- 3. order of signs at an arbitrary price function ----------
def sign_order(rng, trials=300):
    pairs = bad = 0
    for _ in range(trials):
        n_tr, z = int(rng.integers(1, 6)), rng.uniform(0.02, 1)
        t = np.linspace(-12, 12, 241)
        price = 0.4 * t + sum(
            rng.normal(0, 0.8) * np.sin(rng.uniform(0.2, 2.5) * t + rng.uniform(0, 6)) for _ in range(3)
        )
        sg = []
        for v in np.linspace(-4, 4, 41):
            x = t[None, :] - (1 - 1 / n_tr) * t[:, None]
            val = x * (v - price) - z * np.abs(x)
            own = t / n_tr * (v - price) - z * np.abs(t) / n_tr
            ok = (val <= own[:, None] + 1e-12).all(1)
            # the lemma has |u| > z strictly at nonzero orders
            ok &= (np.abs(t) < 1e-9) | ((v - price) * np.sign(t) > z + 1e-9)
            sg.append(np.sign(np.round(t[ok], 9)))
        hi = -2.0
        for a in sg:
            if len(a):
                pairs += 1
                bad += a.min() < hi
                hi = max(hi, a.max())
    return pairs, bad


def weight_inequality(rng, trials=20000):
    """(v-v0) u >= min(z|v-v0|, (v-v0)^2) for every admissible no-trade interval."""
    worst = np.inf
    for _ in range(trials):
        z, c0 = rng.uniform(0.01, 2), rng.normal()
        lo, hi = np.sort(c0 + z * rng.uniform(-1, 1, 2))
        v0 = min(max(c0, lo), hi)
        v = rng.normal(0, 2)
        u = z + rng.exponential() if v > hi else -z - rng.exponential() if v < lo else v - c0
        worst = min(worst, (v - v0) * u - min(z * abs(v - v0), (v - v0) ** 2))
    return worst


# ---------- 4. entropy inequality ----------
def entropy_min(rng, trials=80):
    v = np.linspace(-7, 7, 1401)
    wv = phi(v) * (v[1] - v[0])
    best = np.inf
    for _ in range(trials):
        k = int(rng.integers(1, 4))
        pr = rng.dirichlet(np.ones(k))
        xs = []
        for _ in range(k):
            pw, sc = rng.uniform(0.6, 2), np.exp(rng.uniform(-1, 3))
            xs.append(sc * np.sign(v) * np.abs(v) ** pw + rng.normal(0, 0.3))
        lim = min(max(np.abs(x[np.abs(v) < 5]).max() for x in xs) + 9, 2000)
        y = np.linspace(-lim, lim, max(4001, int(lim * 8)))
        w = ey = 0.0
        for ch in np.array_split(y, max(1, len(y) // 2000)):
            f = sum(a * phi(ch[:, None] - x) for a, x in zip(pr, xs, strict=True)) * wv
            rho = f.sum(1)
            pm = np.divide(f @ v, rho, out=np.zeros_like(rho), where=rho > 1e-200)
            w += (f @ v**2 - rho * pm**2).sum() * (y[1] - y[0])
            ey += (rho * np.abs(ch)).sum() * (y[1] - y[0])
        best = min(best, np.sqrt(w) * ey)
    return best


def main():
    fails = 0
    res = constants()
    fails += sum(not x for x in res.values())
    print("constants, exact:", "ok" if all(res.values()) else [k for k, x in res.items() if not x])
    keep = None
    for n_tr, z in [(1, 0.5), (2, 0.2), (3, 1.0), (10, 0.1), (30, 0.5), (100, 0.1), (1000, 0.2)]:
        r = equilibrium(n_tr, z)
        bad = failures(r, n_tr, z)
        fails += bool(bad)
        keep = r if (n_tr, z) == (100, 0.1) else keep
        print(
            f"N={n_tr:<5d} z={z:<4g} P(|V|<=z)={kappa(z):.5f} w={r['w']:.5f} gross={r['ea']:.4f} "
            f"net={r['net']:.4f} dev={r['dev']:.0e} it={r['it']} {bad or 'ok'}"
        )
    rng = np.random.default_rng(11)
    pairs, wrong = sign_order(rng)
    worst = weight_inequality(rng)
    fails += wrong > 0 or pairs < 200 or worst < -1e-12
    print(f"sign order: {pairs} values with an equilibrium order, {wrong} violations; weight margin {worst:.1e}")
    ent = entropy_min(rng)
    fails += ent < K
    print(f"entropy: min sqrt(w)E|Y| = {ent:.4f} >= {K:.4f}")
    lin = {"w": 1 / 101, "evu": 1 / 101, "gross": 10 / 101, "ea": 10 / 101, "vol": 10 * C, "net": 10 / 101}
    lin |= {"corr": 1 / 101, "u2a2": 1 / 101, "ey": np.sqrt(101) * C, "dev": 0.0}
    c1, c2 = failures(lin, 100, 0.1), failures(keep, 100, 0.2)
    print("control 1 (no-fee linear order at fee .1):", c1)
    print("control 2 (fee .1 equilibrium at fee .2):", c2)
    fails += not ("pure lower" in c1 and "thm B" in c1 and "pure lower" in c2)
    print("ALL PASS" if not fails else f"{fails} FAILURES")
    return int(bool(fails))


if __name__ == "__main__":
    sys.exit(main())
