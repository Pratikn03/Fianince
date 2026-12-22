"""Amendment (after the full run). In A6, sim.py's 'alone_separated' looked only at the buy sweep plus total sales, so moving flow between two SELLERS was
not seen (191 of 2,000). thm:rule (3) asks for a sweep on each side. Same populations and transfers, with both sweeps compared; reports how the 191 split."""
import sys, os, json
import numpy as np
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sim
from sim import pos, LAT
rng = sim.rng_for(11); r = Counter()
for _ in range(2000):                           # draws in the same order as sim.A_rule
    f = sim.pop_A(rng, 'exponential'); f = f[f != 0]
    if len(f) < 2: f = np.array([LAT, 2 * LAT])
    rng.uniform(-1, 1, 100); i, j = rng.choice(len(f), 2, replace=False); c = int(rng.integers(1, LAT)); h = f.copy(); h[i] += c; h[j] -= c
    t = np.unique(np.r_[0, np.abs(f), np.abs(h)]); B = lambda v: pos(v[:, None] - t).sum(0); same = Counter(f[f != 0].tolist()) == Counter(h[h != 0].tolist())
    buy = not np.array_equal(B(f), B(h)); sell = not np.array_equal(B(-f), B(-h)); r['pop'] += 1; r['multiset_unchanged'] += same
    r['separated_by_two_sweeps_or_same_multiset'] += (buy or sell) != same; r['buy_sweep_blind'] += not buy and not same; r['buy_blind_and_both_sellers'] += not buy and not same and max(f[i], f[j], h[i], h[j]) <= 0
r = {k: int(v) for k, v in r.items()}; json.dump(r, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_extra_a6.json'), 'w'), indent=1); print(r)
