#!/usr/bin/env python3
"""Checks the unit profits of the entry example in the Online Supplement section on bounds for pricing errors:
about 0.145 with feedback exempt (e=0), about 0.136 with feedback paying (e=1/8), and a negative value without a fee.

Each number is computed twice: by simulation (with standard error) and from a grid (Ulam) stationary law.
"""

import numpy as np

SHOCKS = (1.0, -1.0)


def soft(z, a):
    """Soft threshold sgn(z)(|z|-a)_+."""
    return np.sign(z) * np.maximum(np.abs(z) - a, 0)


def drift(x, d, e):
    """Expected change of the pricing error: feedback (weight 1/4, dead zone e) minus arbitrage (weight 1/2, d)."""
    return soft(x, e) / 4 - soft(x, d) / 2


def gain(x, d, e):
    """Expected price change that a unit bought at pricing error x earns."""
    f = x + drift(x, d, e)
    return (drift(f + 1, d, e) + drift(f - 1, d, e)) / 2


def band(x):
    return (np.abs(x) >= 0.125) & (np.abs(x) <= 0.8)


def simulate(d, e, batches=20, paths=4000, burn=300, dates=3000):
    vals = []
    for b in range(batches):
        rng = np.random.default_rng(1000 + b)
        x = rng.uniform(-8, 8, paths)
        num = den = 0.0
        for t in range(burn + dates):
            if t >= burn:
                inside = band(x)
                num += (np.sign(x) * gain(x, d, e))[inside].sum()
                den += inside.sum()
            x = x + drift(x, d, e) + rng.choice(SHOCKS, paths)
        vals.append(num / den)
    return np.mean(vals), np.std(vals, ddof=1) / batches**0.5


def stationary(d, e, half_width, n, steps=1500):
    h = 2 * half_width / n
    c = -half_width + h * (np.arange(n) + 0.5)
    p = np.full(n, 1 / n)
    moves = []
    for s in SHOCKS:
        z = (c + drift(c, d, e) + s + half_width) / h - 0.5
        i = np.clip(np.floor(z).astype(int), 0, n - 2)
        moves.append((i, np.clip(z - i, 0, 1)))
    q = p
    for _ in range(steps):
        p, q = q, np.zeros(n)
        for i, w in moves:
            q += np.bincount(i, p * (1 - w) / 2, n) + np.bincount(i + 1, p * w / 2, n)
    inside = band(c)
    mass = q[inside].sum()
    return (q * np.sign(c) * gain(c, d, e))[inside].sum() / mass, mass, np.abs(p - q).sum()


def main():
    # label, arbitrage dead zone, feedback dead zone, half-width of the invariant interval, printed value
    cases = (("fee, feedback exempt (e=0)", 2.0, 0.0, 8.0, 0.145),
             ("fee, feedback pays (e=1/8)", 2.0, 0.125, 7.875, 0.136),
             ("no fee", 0.0, 0.0, 4.0, None))
    for label, d, e, half_width, printed in cases:
        mean, se = simulate(d, e)
        print(f"{label}: simulation {mean:.5f} (s.e. {se:.5f})")
        values = [mean]
        for n in (200_000, 800_000):
            value, mass, change = stationary(d, e, half_width, n)
            values.append(value)
            print(f"   grid N={n}: unit profit {value:.5f}, band mass {mass:.5f}, change in last step {change:.1e}")
        for v in values:
            assert v < 0 if printed is None else abs(v - printed) < 0.001, (label, v, printed)
    print("all checks passed")


if __name__ == "__main__":
    main()
