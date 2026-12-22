"""Numerical check of the score-pricing bound E^2 <= q(1-q), equality only for linear Q, and of the tail slope c/(1+c^2)."""
import sys
import numpy as np

v = np.linspace(-9, 9, 6001)
dv = v[1] - v[0]
phi = np.exp(-v**2 / 2) / np.sqrt(2 * np.pi)


def stats(Q):
    Qv = Q(v)
    y = np.linspace(-abs(Qv).max() - 9, abs(Qv).max() + 9, 12001)
    dy = y[1] - y[0]
    f = np.zeros_like(y)
    m = np.zeros_like(y)
    s = np.zeros_like(y)
    for a, b, w in zip(v, Qv, phi * dv):
        k = w * np.exp(-(y - b) ** 2 / 2) / np.sqrt(2 * np.pi)
        f += k
        m += a * k
        s += (y - b) * k
    ok = f > 1e-290
    q = np.sum(m[ok] ** 2 / f[ok]) * dy
    e = np.sum(m[ok] * s[ok] / f[ok]) * dy
    info = np.sum(s[ok] ** 2 / f[ok]) * dy
    return q, e, info


bad = 0
rows = [("linear %.2f" % c, lambda x, c=c: c * x, True) for c in (0.5, 1.0, 2**0.5, 3**0.5, 3.0)]
rows += [
    ("cube root", np.cbrt, False),
    ("v+0.1v^3", lambda x: x + 0.1 * x**3, False),
    ("step sign", lambda x: 2 * np.sign(x), False),
    ("soft threshold", lambda x: np.sign(x) * np.maximum(abs(x) - 0.7, 0), False),
    ("staircase", lambda x: 1.5 * np.round(x), False),
    ("not monotone: sin", lambda x: 2 * np.sin(2 * x), False),
    ("tanh", lambda x: 3 * np.tanh(x), False),
]
for name, Q, lin in rows:
    q, e, info = stats(Q)
    gap = q * (1 - q) - e**2
    good = e**2 <= q * info + 1e-8 and e**2 <= (1 - q) * (1 - info) + 1e-8
    good = good and (abs(gap) < 1e-7 if lin else gap > 1e-5)
    bad += not good
    print("%-18s q=%.5f E=%.5f I=%.5f q(1-q)-E^2=%.2e %s" % (name, q, e, info, gap, "PASS" if good else "FAIL"))
for N in range(1, 7):
    c = N**0.5
    slope = c / (1 + c * c)
    good = abs(N / ((N + 1) * slope) - c) < 1e-12 and abs(slope - N**0.5 / (N + 1)) < 1e-12
    bad += not good
for c in (0.7, 1.4):
    y0 = 40.0
    vv = np.linspace(0, 60, 60001)
    # scaled variable: v = 10 vv, y = 10 y0; exponent divided by 100
    k = np.argmax(-(vv**2) / 2 - (y0 - c * vv - np.tanh(10 * vv) / 10) ** 2 / 2)
    ratio = vv[k] / y0
    good = abs(ratio - c / (1 + c * c)) < 5e-3
    bad += not good
    print("tail c=%.1f mode/y=%.4f target %.4f %s" % (c, ratio, c / (1 + c * c), "PASS" if good else "FAIL"))
print("failures:", bad)
sys.exit(bad > 0)
