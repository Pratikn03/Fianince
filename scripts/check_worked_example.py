"""Recompute every number in the introduction's worked example (exact fractions).

Model, from the paper's definitions: a trade of size x earns f*x gross, costs x^2/2 in
friction and the fee its billing unit bears. All piecewise-quadratic optima here lie on
the grid of multiples of 1/6, which is searched by brute force; concavity plus a local
check on a finer step confirms each grid optimum.
"""
from fractions import Fraction as Fr
from itertools import pairwise

HALF = Fr(1, 2)
GRID = [Fr(i, 6) for i in range(-60, 61)]  # -10..10
FINE = Fr(1, 1000)


def best(obj, grid=GRID):
    """Unique maximizer of a concave objective on the grid, checked locally off it."""
    top = max(obj(x) for x in grid)
    arg = [x for x in grid if obj(x) == top]
    assert len(arg) == 1, arg
    x = arg[0]
    for y in (x - FINE, x + FINE):
        if y >= min(grid):
            assert obj(y) < top
    return x


def unit(f, buy, sell):
    """Flow of a billing unit with no-fee flow f at the given buy and sell rates."""
    return best(lambda x: f * x - HALF * x * x - buy * max(x, 0) - sell * max(-x, 0))


SELL = [w for w in GRID if w >= 0]


def d_sells(profit, fee, other):
    """D's sale w >= 0; it bears the change it causes in its billing unit's fee."""
    return best(lambda w: profit * w - HALF * w * w - (fee(other - w) - fee(other)), SELL)


def d_margin(profit, fee, other):
    """One-sided derivative of D's net gain at zero (exact for piecewise-linear fees)."""
    eps = Fr(1, 10**6)
    return profit - (fee(other - eps) - fee(other)) / eps


def kink(rate):
    return lambda x: rate * abs(x)


def show(name, got, want):
    assert got == want, (name, got, want)
    print(f"ok  {name}: {', '.join(map(str, got)) if isinstance(got, list) else got}")


A, B, TAU, PRE, POST = Fr(3), Fr(1), Fr(2), Fr(-1), Fr(2)

# Prices, no fee
zero = kink(Fr(0))
d0 = d_sells(PRE, zero, Fr(0))
flow = unit(A, 0, 0) + unit(B, 0, 0)
show("D sells with no fee", d0, 0)
show("no-fee flow without D, with D", [flow, flow - d0], [4, 4])
show("price without D, with D", [100 + HALF * flow, 100 + HALF * (flow - d0)], [102, 102])

# Billed alone
show("D marginal gain, alone, rate 2", d_margin(POST, kink(TAU), Fr(0)), 0)
show("D sells, alone, rate 2", d_sells(POST, kink(TAU), Fr(0)), 0)
for k in range(31):
    rate = Fr(k, 6)
    assert (d_sells(POST, kink(rate), Fr(0)) == 0) == (POST <= rate)
print("ok  alone: D stays out exactly when 2 <= rate (31 rates in [0,5])")

rates = [Fr(i) for i in range(5)]
show("sweep, alone", [unit(A, t, TAU) + unit(B, t, TAU) for t in rates], [4, 2, 1, 0, 0])
show("sweep, alone, D included (sell rate 2)",
     [unit(A, t, TAU) + unit(B, t, TAU) + unit(-POST, t, TAU) for t in rates], [4, 2, 1, 0, 0])

# Netted
net = unit(A + B, TAU, TAU)
show("A and B netted, rate 2", net, 2)
show("D marginal gain, netted, rate 2", d_margin(POST, kink(TAU), net), 4)
w = d_sells(POST, kink(TAU), net)
show("D sells, netted", w, 2)
show("net order after D enters", net - w, 0)
show("firm bill before, after", [TAU * abs(net), TAU * abs(net - w)], [4, 0])
back = best(lambda x: (A + B) * x - HALF * x * x - TAU * abs(x - w))
show("A and B still choose 2 once D sells 2", back, 2)
for k in range(37):
    rate = Fr(k, 6)
    enters = d_sells(POST, kink(rate), unit(A + B, rate, rate)) > 0
    assert enters == (rate < 4), rate
print("ok  netted: D enters exactly at rates below 4 (37 rates in [0,6])")
show("sweep, netted, without D", [unit(A + B, t, TAU) for t in rates], [4, 3, 2, 1, 0])
show("sweep, one strategy of 4 alone", [unit(Fr(4), t, TAU) for t in rates], [4, 3, 2, 1, 0])

# Bends of the two curves, from slopes on a fine rate grid
def bends(curve):
    ts = [Fr(i, 6) for i in range(31)]
    slope = [(curve(b) - curve(a)) * 6 for a, b in pairwise(ts)]
    return [(ts[i + 1], slope[i + 1] - slope[i])
            for i in range(len(slope) - 1) if slope[i + 1] != slope[i]]


b1 = bends(lambda t: unit(A, t, TAU) + unit(B, t, TAU))
b2 = bends(lambda t: unit(A + B, t, TAU))
assert b1 == [(1, 1), (3, 1)] and b2 == [(4, 1)]
print("ok  bends (size, units): alone (1,1),(3,1); netted (4,1)")

# Smooth fee x^2/2, D billed alone
show("D sells under the smooth fee x^2/2", d_sells(POST, lambda x: HALF * x * x, Fr(0)), 1)
print("all checks passed")
