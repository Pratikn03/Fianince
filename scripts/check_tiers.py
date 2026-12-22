"""Numerical checks for the Supplement section "Beyond entry at the margin": prop:wid_tiers (volume tiers). No data files."""
import itertools
import math
import random
import sys

random.seed(2)
BAD = []


def ok(name, cond, info=""):
    print(("ok   " if cond else "FAIL ") + name, info)
    if not cond:
        BAD.append(name)


def bill(x, thresholds, rates, all_units=False):
    edges = [0.0, *thresholds]
    if all_units:
        return rates[max(k for k, e in enumerate(edges) if x >= e)] * x
    ends = [*thresholds, math.inf]
    return sum(r * max(0.0, min(x, b) - a) for r, a, b in zip(rates, edges, ends, strict=True))


def patient_rate(beta, thresholds, rates, periods):
    return (1 - beta) * sum(beta**k * (bill(k + 1, thresholds, rates) - bill(k, thresholds, rates)) for k in range(periods))


# ---------- (i) own volume: average rate and lowest rate
xs = [0.01 * k for k in range(1, 2001)]
for all_units in (False, True):
    average = [bill(x, [2.0, 5.0], [3.0, 2.0, 1.0], all_units) / x for x in xs]
    ok(f"own volume: average rate falls, all units {all_units}", all(b <= a + 1e-12 for a, b in itertools.pairwise(average)) and min(average) >= 1 - 1e-12)

# ---------- (ii) patience: printed values, and no plan beats r_beta
for beta, want in ((0.1, 2.99), (0.5, 2.72), (0.9, 1.60), (0.99, 1.07)):
    got = patient_rate(beta, [2.0, 5.0], [3.0, 2.0, 1.0], 6000)
    ok(f"patience: r_beta at {beta}", abs(got - want) < 0.0051, f"{got:.4f}")
beaten = 0
for _ in range(40):
    th = sorted(random.uniform(0.3, 4) for _ in range(2))
    rates = sorted((random.uniform(0.1, 2) for _ in range(3)), reverse=True)
    beta = random.uniform(0.2, 0.9)
    ceiling = patient_rate(beta, th, rates, 400)
    for plan in itertools.product((0.0, 0.5, 1.0), repeat=7):
        volume = value = 0.0
        for t, y in enumerate(plan):
            value += beta**t * (ceiling * y - bill(volume + y, th, rates) + bill(volume, th, rates))
            volume += y
        beaten += value > 1e-9
ok("patience: no plan pays at a ceiling of r_beta", beaten == 0)

# ---------- (iii) shared status: the firm's added bill against the strategy's own bill
TH, RATES, MU, SD, N = [100.0], [3.0, 2.0], 100.0, 10.0, 200_000
grid = [MU + SD * (-8 + 16 * (i + 0.5) / N) for i in range(N)]
mass = [math.exp(-0.5 * ((v - MU) / SD) ** 2) for v in grid]
total = sum(mass)
formula = 2.5 - 100 / (SD * math.sqrt(2 * math.pi))
Y = 0.1
firm = sum(p * (bill(v + Y, TH, RATES, True) - bill(v, TH, RATES, True)) for v, p in zip(grid, mass, strict=True)) / total / Y
own = sum(p * (2.0 if v + Y >= 100 else 3.0) for v, p in zip(grid, mass, strict=True)) / total
ok("status: printed marginal charge -1.49", round(formula, 2) == -1.49, f"{formula:.4f}")
ok("status: firm's added bill per unit", abs(firm - formula) < 0.03, f"{firm:.4f}")
ok("status: own bill per unit stays above the lowest rate", 2.0 <= own <= 3.0 and abs(own - 2.5) < 0.01, f"{own:.4f}")

if BAD:
    sys.exit("failed: " + ", ".join(BAD))
print("all checks passed")
