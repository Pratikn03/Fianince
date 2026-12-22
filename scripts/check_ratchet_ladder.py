"""Numerical checks for the Supplement section "Beyond entry at the margin": prop:wid_ratchet, thm:wid_search and
prop:wid_ident. Exact rational arithmetic for the entry count, seeded random search elsewhere; no data files."""
import math
import random
import sys
from fractions import Fraction as Fr

random.seed(11)
BAD = []


def ok(name, cond, info=""):
    print(("ok   " if cond else "FAIL ") + name, info)
    if not cond:
        BAD.append(name)


# ---------- prop:wid_ratchet: the forced number of entry periods equals N_phi(V)
def ladder_entries(phi, top):
    """Largest k with phi^k(1) < top."""
    n, x = 0, Fr(1)
    while phi(x) < top:
        n, x = n + 1, phi(x)
    return n


def forced_entries(phi, top):
    """Entry periods left to the best rule on a rate grid of step 1/4: raise the running maximum as far as allowed."""
    n, m = 0, Fr(1)
    while True:
        cap = phi(m)
        rate = max([Fr(j, 4) for j in range(1, 400) if Fr(j, 4) <= cap] + [cap])
        if rate >= top:
            return n
        n, m = n + 1, rate


same = [ladder_entries(phi, top) == forced_entries(phi, top)
        for phi in (lambda v: 2 * v, lambda v: v + 3, lambda v: Fr(3, 2) * v)
        for top in (Fr(1), Fr(2), Fr(5, 2), Fr(7), Fr(16), Fr(33))]
ok("ratchet: ladder attains the forced count", all(same), f"{len(same)} cases")
closed = all(ladder_entries(lambda v, r=r: r * v, top) == next(k for k in range(99) if r ** (k + 1) >= top)
             for r in (Fr(3, 2), Fr(2), Fr(3)) for top in (Fr(2), Fr(9, 2), Fr(8), Fr(100)))
ok("ratchet: count is ceil(log_rho(V/tau_0)) - 1", closed)


# ---------- thm:wid_search (i): equal steps, in units with alpha = h = 1
def search_cost(v, step):
    k = math.ceil(v / step)
    return (k - 1) + 0.5 * ((k * step) ** 2 - v * v)


for c in (0.7, 1.0, 1.4):
    sup = max(search_cost(j * c + 1e-9, c) / (j * c) for j in range(2000, 2100))
    ok(f"search: step {c} costs c + 1/c per unit of V", abs(sup - c - 1 / c) < 2e-3, f"{sup:.4f}")
ok("search: S(V) <= 2V + 1/2", all(search_cost(v, 1.0) <= 2 * v + 0.5 + 1e-9 for v in (random.uniform(1e-3, 500) for _ in range(20000))))


# ---------- thm:wid_search (ii): the rule of the proof against its bound
def regret(v, horizon):
    cost, t = 0.0, 0

    def play(r):
        nonlocal cost, t
        t += 1
        cost += 1.0 if v > r else 0.5 * (r * r - v * v)
        return v > r

    k = 1
    while play(float(k)):
        if t >= horizon:
            return cost
        k += 1
    a, b, r0 = k - 1.0, float(k), float(k)
    while r0 * (b - a) > 0.5 and t < horizon:
        mid = 0.5 * (a + b)
        if play(mid):
            a = mid
        else:
            b = mid
    for _ in range(max(0, math.ceil(math.log2(math.log2(horizon))))):
        parts = math.ceil(1 / (r0 * (b - a)))
        width, top, low = (b - a) / parts, b, a
        for j in range(1, parts):
            if t >= horizon:
                break
            if play(top - j * width):
                low = top - j * width
                break
            b = top - j * width
        a = max(low, b - width)
    return cost + (horizon - t) * 0.5 * (b * b - v * v)


worst = 0.0
for _ in range(2000):
    v, horizon = math.exp(random.uniform(-4, 5)), int(2 ** random.uniform(1, 22))
    worst = max(worst, regret(v, horizon) / (6 * v + 2 * math.ceil(math.log2(math.log2(horizon))) + 5.5))
ok("regret: upper bound", worst <= 1, f"largest ratio {worst:.3f}")


# ---------- thm:wid_search (iii): the lemma E X <= 5 (1 + J) and the constants of the proof
def psi(d):
    return math.log2(math.log2(2 / d))


def level(gaps):
    """E X and J for a level whose gaps are listed from top to bottom."""
    tot = sum(gaps)
    top, charged, n, j_cost, ex = tot, 0.0, 0, 0.0, 0.0
    for i, g in enumerate(gaps):
        if i:
            charged, n = charged + top, n + 1
        j_cost += g / tot * (charged - n * (top - g / 2))
        ex += g / tot * (psi(g) - psi(tot))
        top -= g
    return ex, j_cost


def lemma_ratio(logs, d):
    e = [2.0**u for u in logs]
    s = sum(e)
    ex, j_cost = level([max(d * u / s, 1e-280) for u in e])
    return ex / (5 * (1 + j_cost))


best = 0.0
for _ in range(120):
    d, n = 2 ** -random.uniform(0, 30), random.randint(1, 40)
    logs = [random.uniform(-30, 0) for _ in range(n)]
    cur = lemma_ratio(logs, d)
    for _ in range(300):
        new = logs[:]
        new[random.randrange(n)] += random.gauss(0, 3)
        r = lemma_ratio(new, d)
        if r > cur:
            cur, logs = r, new
    best = max(best, cur)
ok("regret: E X <= 5 (1 + J) under hill climbing", best <= 1, f"largest ratio {best:.3f}")
ok("regret: sum of 2^((1-2^j)/3) is below 1.53", sum(2 ** ((1 - 2**j) / 3) for j in range(1, 12)) < 1.53)
ok("regret: sqrt(T)/8 exceeds the bound", all(math.sqrt(2.0**e) / 8 >= (math.log2(e) - 1) / 10 - 1 for e in range(1, 400)))

# ---------- prop:wid_ident: the secant value for friction with marginal cost x^p
v, t1, t2 = 3.0, 1.0, 2.0
for p, sign in ((0.5, -1), (1.0, 0), (2.0, 1)):
    x1, x2 = (v - t1) ** (1 / p), (v - t2) ** (1 / p)
    gap = t2 + x2 * (t2 - t1) / (x1 - x2) - v
    ok(f"secant: p = {p}", abs(gap) < 1e-12 if sign == 0 else gap * sign > 1e-6, f"secant minus v {gap:+.4f}")

if BAD:
    sys.exit("failed: " + ", ".join(BAD))
print("all checks passed")
