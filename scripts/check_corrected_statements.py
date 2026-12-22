"""Checks for two corrected supplement theorems. Run: python -I check_corrected_statements.py
A. thm:s12_pooling_DK  B. thm:s12_partial_kink. These are checks, not proofs; the proofs are in the paper."""
from fractions import Fraction as F
import math
import numpy as np
rng = np.random.default_rng(20261221)
bad = 0
def ok(name, cond):
    global bad
    bad += not cond
    print(("PASS " if cond else "FAIL ") + name)

def rank(s, W, l):
    s = [F(x) for x in s]; K = len(s); D = len(W); J = []
    for d in range(D):
        for m in range(l + 1):
            r = [F(0)] * (K * (D + 1))
            for k in range(K):
                r[k] = W[d][k] * m * s[k] ** (m - 1) if m else F(0)
                r[K + d * K + k] = s[k] ** m
            J.append(r)
    rk = 0                                   # exact elimination over the rationals
    for c in range(K * (D + 1)):
        p = next((i for i in range(rk, len(J)) if J[i][c] != 0), None)
        if p is None: continue
        J[rk], J[p] = J[p], J[rk]
        for i in range(rk + 1, len(J)):
            if J[i][c] != 0:
                f = J[i][c] / J[rk][c]; J[i] = [a - f * b for a, b in zip(J[i], J[rk])]
        rk += 1
    return rk
def first(s, W):
    K = len(s); D = len(W)
    return next((l for l in range(2 * K + 1) if rank(s, W, l) == K * (D + 1)), None)
def rnd(D, K): return [[F(int(x), 97) for x in rng.integers(40, 160, K)] for _ in range(D)]

for K, D in [(3, 2), (4, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 4), (6, 5)]:
    s = [F(2 * k - K + 1, K) for k in range(K)]
    want = K - 1 + math.ceil(K / D); got = first(s, rnd(D, K))
    ok(f"A(i)(a) K={K} D={D}: first full-rank order {got}, K-1+ceil(K/D)={want}, Kruskal order 2K-D={2*K-D}", got == want and 2 * K - D >= want)
for K, D, r in [(3, 2, 1), (4, 3, 2), (4, 3, 1), (5, 4, 2), (6, 5, 3)]:
    s = [F(2 * k - K + 1, K) for k in range(K)]
    B = rnd(r, K)
    W = B + [[sum(c * B[i][k] for i, c in enumerate(co)) for k in range(K)] for co in [[F(int(x), 7) for x in rng.integers(1, 20, r)] for _ in range(D - r)]]
    want = K - 1 + math.ceil(K / r); got = first(s, W)
    ok(f"A(ii) K={K} D={D} rank {r}: first full-rank order {got}, K-1+ceil(K/rank)={want}", got == want)
sA, wA = [F(1, 5), F(1, 2), F(4, 5)], [F(1)] * 3
sB, wB = [F(3, 20), F(1, 2), F(17, 20)], [F(36, 49), F(75, 49), F(36, 49)]
eq = [sum(w * x ** m for w, x in zip(wA, sA)) == sum(w * x ** m for w, x in zip(wB, sB)) for m in range(6)]
ok(f"A(ii) printed pair: moments 0..5 equal {eq}", eq == [True] * 4 + [False] * 2)
# a pair agreeing through order 4=2K-2: nodes are the zeros of p_3 + t p_2
sa = np.array([.2, .5, .8]); p3 = np.poly(sa); p2 = np.poly([.5 - math.sqrt(.06), .5 + math.sqrt(.06)])
ok("A(ii) p_2 orthogonal to 1, x", all(abs(sum(np.polyval(p2, sa) * sa ** j)) < 1e-12 for j in (0, 1)))
q = p3 + .05 * np.concatenate([[0], p2]); sb = np.sort(np.roots(q).real)
wb = np.linalg.solve(np.vander(sb, 3, increasing=True).T, [sum(sa ** j) for j in range(3)])
d = [abs(sum(wb * sb ** j) - sum(sa ** j)) for j in range(6)]
ok(f"A(ii) pair equal through order 4 only: nodes {np.round(sb,4)}, weights {np.round(wb,4)}, gaps {['%.1e'%x for x in d]}", max(d[:5]) < 1e-12 and d[5] > 1e-6 and min(wb) > 0)

n = 4000; lam, gb = 1.3, 1.0; viol = 0; best = 0
for _ in range(400):
    rho = gb * np.clip(rng.standard_t(3, n) * .5, -1, 1); k = rng.uniform(0, gb); cm = rng.uniform(0, 1)
    b = (lam / (lam + cm)) ** 2 * np.mean(np.maximum(abs(rho) - k, 0) ** 2)
    opt = np.sign(rho) * np.maximum(abs(rho) - k, 0)
    for s in (rng.normal(size=n), rho, np.sign(rho), opt, opt + .1 * rng.normal(size=n)):
        w = max(np.mean(s * rho) - k * np.mean(abs(s)), 0) / ((lam + cm) * np.mean(s ** 2))
        v = lam ** 2 * w ** 2 * np.mean(s ** 2); viol += v > b * (1 + 1e-9) + 1e-15
        if s is opt and b > 0: best = max(best, abs(v / b - 1))
    viol += b > (lam / (lam + cm) * (gb - k)) ** 2 + 1e-12
ok(f"B bound holds in 2,000 random cases (violations {viol}); soft-threshold twin attains it (max rel. gap {best:.1e})", viol == 0 and best < 1e-9)
p, k = 9e-4, .7
ok("B printed example p(gbar-k)^2 = 8.1e-5", abs(p * (1 - k) ** 2 - 8.1e-5) < 1e-15)
print("failures:", bad)
raise SystemExit(bad > 0)
