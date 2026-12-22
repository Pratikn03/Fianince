"""Dry run of run.py main on one simulated panel (true log effect 0.8 in BTC and SOL, awakened SOL owners stop with prob. 0.5)."""
import sys, os, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run, simulate
from estim import *
ids = [BTC, SOL] + sorted(set(run.J('controls.json')['controls']) | set(run.J('controls.json')['controls_p2']) | {BONK})
rng = np.random.default_rng(5); p = simulate.sim(rng, .8, .5, nm=len(ids), n=2500, k0=-896, k1=1053)
H, C = Packed(p.k1 - p.k0), Packed(p.k1 - p.k0)
for i, m in enumerate(ids): H[m] = p.H[i]; C[m] = p.C[i]
p.H, p.C, p.markets = H, C, ids; p.multi = np.zeros((p.n, p.k1 - p.k0), bool); p.multi[:200, ::50] = True
o, k = np.nonzero(p.A); p.tr = np.column_stack([k + p.k0, o, rng.exponential(1e4, len(o)), rng.exponential(1e4, len(o))])
real = os.path.exists; os.path.exists = lambda f: True if f.endswith('FREEZE.txt') else real(f)
R = run.main_run(p, {str(m): float(rng.normal()) for m in ids})
for k in ('primary_removal', 'primary_reversal', 'long_baseline'): print(k, {x: R[k].get(x) for x in ('theta', 'ci95', 'p_two', 'floor', 'n_controls')})
print('holm', R['holm']); print({k: (round(v.get('theta', np.nan), 2), round(v.get('p_two', np.nan), 3)) for k, v in R['secondary'].items()})
