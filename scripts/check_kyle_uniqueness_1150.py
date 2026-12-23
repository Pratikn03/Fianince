"""Checks for the uniqueness theorem without a fee, N <= 1150, and for the limit of its method, N >= 1240.

Technical Appendix, sec. kyle_1150.  Data and C++ programs are in scripts/kyle_certificate_1150/.
1. verify.cpp (compiled here with clang++ or g++): F > 0 for y > v > 0, h <= 20, in interval arithmetic with the
   processor set to round upward and its own exponential.  This is the computer step of the uniqueness theorem.
2. With --second: second.cpp, a separately written program (rounding to nearest with explicit widening, automatic
   second derivatives of G, another grid) repeats the two largest parts.  Its exponential is that of the system library.
3. The obstruction path for N >= 1240, in 60-digit interval arithmetic (mpmath.iv).
4. The algebra: the formula for F, the split of L into the two moment relations, the lemma on the weights,
   and the differential equation in the limit N = infinity (sympy).
5. F > 0 at random points, from the definition of G with numerical derivatives, h < 20 and h >= 20 (not a proof).

usage: check_kyle_uniqueness_1150.py [--second]      (about one minute)
"""

import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import sympy as sp
from mpmath import diff, exp, floor, iv, log, mp, mpf

HERE = Path(__file__).resolve().parent / "kyle_certificate_1150"
TABLE = HERE / "table_K1150.txt"
N_MAX, N_NOGO, GROWTH = 1150, 1240, 10**4
FLAGS = ["-O3", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread", "-w"]


def run_program(name, n):
    cxx = shutil.which("clang++") or shutil.which("g++")
    if cxx is None:
        print("no C++ compiler found")
        return False
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "prog"
        subprocess.run([cxx, *FLAGS, str(HERE / name), "-o", str(exe)], check=True)
        cmd = [str(exe), str(TABLE), str(n), str(os.cpu_count() or 4)]
        out = subprocess.run(cmd, capture_output=True, text=True, check=False)
    print(out.stdout.rstrip())
    return out.returncode == 0 and out.stdout.rstrip().endswith("ALL PROVED")


def poly_mul(p, q):
    out = {}
    for e, f in p.items():
        for g, h in q.items():
            out[e + g] = out.get(e + g, iv.mpf(0)) + f * h
    return out


def obstruction(n):
    """Enclose int phi0 (L + y' - 1 - v (y - v)) dv + phi0(R) (R + (GROWTH - 1) y(R)) and test that it is negative."""
    iv.dps = 60
    data = json.loads((HERE / "nogo_path.json").read_text())
    eps = iv.mpf(1) / n
    k = 1 + eps
    v = [iv.mpf(a) for a, _ in data]
    s = [iv.mpf(b) for _, b in data]
    ok = s[0].a == 0 and s[0].b == 0 and v[0].a > 0 and all(b.a >= 0 for b in s)
    tot = iv.mpf(0)
    for i in range(len(v) - 1):
        d, a = v[i + 1] - v[i], v[i]
        rho = (s[i + 1] - s[i]) / d
        r = 1 + rho
        ok = ok and d.a > 0 and r.a > 0
        x, y0 = 1 / r, a + s[i]
        ell = iv.log(x)
        sx = x * (iv.exp(-eps * ell) + eps * x) / k - x
        c0 = (iv.exp(2 * k * ell) - iv.exp(k * ell)) / k + r - 1
        c = x * y0 - a  # the bracket is sx (y0 + r t)^2 + (s_i + rho t) c + c0 with v = a + t
        q = [sx * y0 * y0 + s[i] * c + c0, 2 * sx * y0 * r + rho * c, sx * r * r]
        z1 = {1: a, 2: iv.mpf(1) / 2}  # exp(-z) = 1 - z + z^2/2 - z^3/6 + [0,1] z^4/24, z = a t + t^2/2
        z2 = poly_mul(z1, z1)
        poly = {0: iv.mpf(1)}
        parts = (z1, iv.mpf(-1)), (z2, iv.mpf(1) / 2), (poly_mul(z2, z1), -iv.mpf(1) / 6)
        for p, f in (*parts, (poly_mul(z2, z2), iv.mpf([0, 1]) / 24)):
            for e, g in p.items():
                poly[e] = poly.get(e, iv.mpf(0)) + f * g
        cell = iv.mpf(0)
        for j in range(3):
            cell += q[j] * sum((g * d ** (e + j + 1) / (e + j + 1) for e, g in poly.items()), iv.mpf(0))
        tot += cell * iv.exp(-a * a / 2)
    end = iv.exp(-(v[-1] ** 2) / 2) * (v[-1] + (GROWTH - 1) * (v[-1] + s[-1]))
    print(f"N = {n}: integral in [{mp.nstr(mpf(tot.a), 9)}, {mp.nstr(mpf(tot.b), 9)}],", end=" ")
    print("end term <=", mp.nstr(mpf(end.b), 5), " pieces", len(v) - 1)
    return ok and (tot + end).b < 0


def algebra():
    v, y, x, e, al, be, t, a2, c = sp.symbols("v y x e alpha beta tau A c", positive=True)
    k, n = 1 + e, 1 / e
    ell = y**2 * (x ** (1 - e) + e * x**2) / k - v * y * x + (x ** (2 * k) - x**k) / k
    m = (y**2 * x ** (1 - e) - x**k) / k
    res = []
    # Q = sqrt(N) y x^-e, u = y x/(N+1), a = sqrt(N) x^k/(N+1), mu = sqrt(N)/(N+1)
    q, u, a, mu = sp.sqrt(n) * y * x**-e, y * x / (n + 1), sp.sqrt(n) * x**k / (n + 1), sp.sqrt(n) / (n + 1)
    unit = k * n / (n + 1) ** 2
    res.append(sp.simplify(a**2 - (v - u) * u - unit * (ell - m)))
    res.append(sp.simplify(mu * (q * u - a) - unit * m))
    # the weights
    f = al * (ell - m) + be * m
    at = {y: v, x: 1}
    res.append(sp.simplify(f.subs(at) - (be - al) * (v**2 - 1) / k))
    p = sp.diff(f, x).subs(at)
    cond = sp.diff(p, v) - v * p + sp.diff(f, y).subs(at)
    res.append(sp.simplify(cond + (be - al) * v * ((1 - e) * v**2 - 5 + e) / k))
    # the formula for F, tested on a sample g(tau, A) at rational points
    g = sp.exp(-t / (3 + a2)) + sp.log(1 + t * a2) / (1 + t)
    sub = {t: v * (y - v), a2: v**2}
    big = (y - v) * g.subs(sub)
    lhs = ell + sp.diff(big, v) + sp.diff(big, y) / x - v * big
    h, z, s = y / v - 1, 1 / x - 1, (x ** (1 - e) + e * x**2) / k
    e1, g1 = t * sp.diff(g, t), a2 * sp.diff(g, a2)
    rhs = (x ** (2 * k) - x**k) / k + z - (1 - g) * z + a2 * (1 + h) ** 2 * (s - x)
    rhs += t * ((1 + h) * x - g) + (h + z) * e1 + 2 * h * g1
    dif = lhs - rhs.subs(sub)
    rnd = random.Random(1)
    for _ in range(10):
        w = {v: sp.Rational(rnd.randint(1, 30), 10), y: sp.Rational(rnd.randint(31, 90), 10)}
        w |= {x: sp.Rational(rnd.randint(1, 30), 10), e: sp.Rational(1, rnd.randint(2, 50))}
        res.append(0 if abs(dif.subs(w).evalf(40)) < 1e-30 else 1)
    r = v**2 - 1 + c * sp.exp(v**2 / 4)
    res.append(sp.simplify(2 * sp.diff(r, v) - v * r - 5 * v + v**3))
    return all(q == 0 for q in res)


def spot(n, points=600):
    mp.dps = 50
    w = [int(q) for q in TABLE.read_text().split()]
    nt, na, nh = w[:3]
    t0, dt, a0, da, h0, dh = (mpf(q) / 2**20 for q in w[3:9])
    co = [mpf(q) / 2**20 for q in w[9:]]
    eps = mpf(1) / n

    def basis(s, m):
        s = min(max(s, mpf(0)), mpf(m))
        i = min(int(floor(s)), m - 1)
        u = s - i
        return i, [(1 - u) ** 3 / 6, (3 * u**3 - 6 * u**2 + 4) / 6, (1 + 3 * u + 3 * u**2 - 3 * u**3) / 6, u**3 / 6]

    def big_g(v, y):
        h, a = y / v - 1, v * v
        d0 = mpf("0.62") + mpf("3.9") * h + mpf("0.9") * h / (h + mpf("0.5")) + mpf("1.15") / (1 + mpf("0.0088") * a)
        i, b = basis((log(h * a) - t0) / dt, nt)
        j, c = basis((log(a) - a0) / da, na)
        s = sum(b[p] * c[q] * co[(i + p) * (na + 3) + j + q] for p in range(4) for q in range(4))
        i, b = basis((log(h) - h0) / dh, nh)
        s += sum(b[p] * co[(nt + 3) * (na + 3) + i + p] for p in range(4))
        r = 1 / (1 + h * a / d0)
        return (y - v) * r * (1 + (1 - r) * s)

    def f(v, y, x):
        k = 1 + eps
        ell = y * y * (x ** (1 - eps) + eps * x * x) / k - v * y * x + (x ** (2 * k) - x**k) / k
        return ell + diff(lambda q: big_g(q, y), v) + diff(lambda q: big_g(v, q), y) / x - v * big_g(v, y)

    rnd = random.Random(11)
    low = mpf(10)
    for i in range(points):
        a = exp(rnd.uniform(-6, 25))
        h = exp(rnd.uniform(3, 9)) if i % 5 == 0 else exp(rnd.uniform(-16, 2.99))
        t = h * a
        near = min(1 / (1 + t) ** mpf(rnd.uniform(0.3, 2)), mpf("0.9999"))
        for x in (exp(-exp(rnd.uniform(-8, 4))), near, mpf(1), mpf("1.3")):
            low = min(low, f(a ** mpf("0.5"), a ** mpf("0.5") * (1 + h), x))
    print("smallest F at", 4 * points, "random points:", mp.nstr(low, 4))
    return low > 0


def main():
    checks = [("uniqueness certificate, N <= 1150", lambda: run_program("verify.cpp", N_MAX))]
    if "--second" in sys.argv[1:]:
        checks.append(("second program, N <= 1150", lambda: run_program("second.cpp", N_MAX)))
    checks += [
        ("obstruction, N >= 1240", lambda: obstruction(N_NOGO)),
        ("algebra", algebra),
        ("random points", lambda: spot(N_MAX)),
    ]
    ok = True
    for name, fun in checks:
        good = fun()
        ok = ok and good
        print(f"[{'PASS' if good else 'FAIL'}] {name}", flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
