"""Amendment (after the full run). (1) SPEC C3 promised a direct closed-loop simulation without a kink at d_eta=.05 with 300 experiments; sim.py skipped it
because its cost guard tripped (N was 3.3 times the idealised value). This runs it, with sim.py's own functions and streams. (2) A check without simulation of
why the closed loop needs more records: information in the innovations against information in independent noise around the impulse response."""
import sys, os, json, time, importlib.util
import numpy as np
from multiprocessing import get_context
from scipy.stats import norm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sim
def innov_info(K, de, L=30):
    """E sum_t (Delta m_t)^2/sigma^2 when M1 is true: pulse part plus news part, exact for the linear economy."""
    out = []
    P = sim.pair(K, de); dk = sum(s * (p[1][:, None] * p[0][:, None] ** np.arange(L)).sum(0) for s, p in zip((1, -1), P)) * sim.kW
    for p in P:
        h = np.r_[1., sim.imp(p, L)]; g = np.convolve(dk, h)[:L]        # response of Delta m to a unit pulse, 1..L periods later
        out.append((g @ g) / sim.sg ** 2 + sum((g[:j] @ g[:j]) for j in range(1, L)))
    return float(np.mean(out)), float((g @ g) / sim.sg ** 2)
if __name__ == '__main__':
    t0 = time.time(); r = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json')))
    o = [x for x in r['C_closed'] if x['K'] == 2 and x['d_eta'] == .05 and x['mode'] == 'none'][0]; N = o['N_quarter_info']; res = {'exact_information': []}
    for K, de in [(2, .3), (2, .2), (2, .1), (2, .05), (3, .3)]:
        J, J0 = innov_info(K, de); res['exact_information'].append(dict(K=K, d_eta=de, J=J, pulse_only=J0, N_quarter=4 * norm.ppf(.75) ** 2 / J, N_5pct=4 * norm.ppf(.95) ** 2 / J))
    with get_context('spawn').Pool(10) as pool: L = pool.map(sim.C_closed, [(2, .05, 'none', .5, N, 10, tr, b) for tr in (0, 1) for b in range(30)], chunksize=1)
    e = {0: [], 1: []}
    for k, nb, v in L: e[k[3]] += v
    er = [np.mean(np.array(e[t]) <= 0, 0) for t in (0, 1)]; n = np.sqrt(np.array(nb, float)); z = norm.isf(np.array(er)); b = (z * n).sum() / (2 * (n * n).sum())
    res['direct_d_eta_.05'] = dict(N=nb, err_M1=er[0].tolist(), err_M2=er[1].tolist(), reps=len(e[0]), N_quarter_direct=float((norm.ppf(.75) / b) ** 2)); res['runtime_s'] = time.time() - t0
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_extra.json'), 'w'), indent=1); print(json.dumps(res, indent=1))
