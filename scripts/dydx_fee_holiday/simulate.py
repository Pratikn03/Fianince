"""Simulated panels with a known effect and with none, run through the same estimators."""
import sys, os, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from estim import *
def sim(rng, eff=0., rev_eff=0., nm=24, n=4000, k0=-568, k1=452 + 1, sd=.15):
    K = k1 - k0; A = rng.random((n, K)) < .02; A |= (rng.random(n) < .5)[:, None] & (rng.random((n, K)) < .05); X = np.ones((n, K), bool); H, C = {}, {}
    base = rng.uniform(.002, .02, nm) / W * 1.0; ks = np.arange(k0, k1)
    for m in range(nm):
        tr = m in (0, 1); lam = np.full(K, base[m] * (4 if tr else 1)); lam[ks > 0] *= np.exp(rng.normal(0, sd)); lam[(ks > 0) & (ks <= 340)] *= np.exp(eff if tr else 0)
        h = np.zeros((n, K), bool); c = np.zeros((n, K), bool)
        inc = rng.random(n) < .1; long = rng.random(n) < .6
        for i in range(n):
            t = 0 if inc[i] else rng.exponential(1 / 1.0)
            u = rng.random(K); w = np.flatnonzero(u < (np.full(K, .02) if inc[i] else lam)); stopf = 1.
            for s in w:
                aw = not inc[i]
                L = rng.geometric(.01 if long[i] else .3); e = min(K, s + L); 
                h[i, s:e] = True; c[i, s] = True
                if e < K: c[i, e] = True
                if long[i]:
                    x = s + np.flatnonzero(rng.random(e - s) < .05); 
                    c[i, x] = True
            if m == 1 and rev_eff and not h[i, -k0 - LB:-k0 + 1].any() and rng.random() < rev_eff:
                r = 340 - k0 + W; h[i, r:] = False; c[i, r:] = False
        H[m], C[m] = h, c
    return Panel(k0, k1, n, list(range(nm)), H, C, A, X)
if __name__ == '__main__':
    out = {}
    for name, e, r in (('null', 0, 0), ('effect', .8, .5)):
        R = []
        for z in range(int(sys.argv[1])):
            p = sim(np.random.default_rng([11, z, int(e * 10)]), e, r); con = list(range(2, 24))
            a = removal(p, [0, 1], con); b = reversal(p, [1], con, 0, 340)
            R.append((a['theta'], a['p_two'], a['ci95'][0] <= e <= a['ci95'][1], b.get('theta', np.nan), b.get('p_two', np.nan)))
        R = np.array(R, float); out[name] = dict(true_removal=e, mean_theta=R[:, 0].mean(), reject=(R[:, 1] <= .05).mean(), cover=R[:, 2].mean(), size_n=len(R), mean_theta_rev=np.nanmean(R[:, 3]), reject_rev=np.nanmean(R[:, 4] <= .05), rev_na=float(np.isnan(R[:, 3]).mean()), true_rev_share=r)
        print(name, {k: round(float(v), 3) for k, v in out[name].items()}, flush=True)
