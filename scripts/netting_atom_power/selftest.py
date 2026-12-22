"""Synthetic data where the theorem holds: i.i.d. mean-zero lattice flows. Checks the slopes and shows the precision to expect."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from core import *
def synth(N, T, rng, hom):
    I, L, Tt, Q = [], [], [], []
    for i in range(N):
        base = np.exp(rng.normal(np.log(10), .8)); d = 1000 if hom else int(rng.choice([100, 1000, 5000])); k = 3 if hom else int(rng.integers(1, 11))
        n = np.clip(np.rint(base * np.exp(rng.normal(0, .35, T))), 1, 80).astype(int); t = np.repeat(np.arange(T), n)
        l = np.concatenate([rng.permutation(100)[:x] for x in n]); q = rng.integers(1, k + 1, len(t)) * rng.choice([-1, 1], len(t)) * d
        I.append(np.full(len(t), i)); L.append(l); Tt.append(t); Q.append(q)
    return [np.concatenate(a) for a in (I, L, Tt, Q)]
if __name__ == "__main__":
    for hom in (True, False):
        for N in (30, 80):
            rng = np.random.default_rng(1); i, l, t, q = synth(N, 1500, rng, hom); a = atoms(i, t, q); k = (a["n"] >= 3) & (a["npos"] > 0)
            y = a["nzero"][k] / a["npos"][k]; o = [slope(a["i"][k], a["n"][k] - 1, y, fe, 199, 1) for fe in (False, True)]
            print("identical units" if hom else "lots and sizes differ", N, *[f"slope {r['est'][0]:.3f} [{r['lo'][0]:.3f},{r['hi'][0]:.3f}]" for r in o], flush=True)
    assert lot(np.array([5000, 10000, -15000] * 40 + [1300])) == 5000
    # brute-force check of the atoms on a small book
    i, l, t, q = synth(3, 40, np.random.default_rng(2), True); a = atoms(i, t, q)
    for r in range(len(a["i"])):
        m = (i == a["i"][r]) & (t == a["p"][r]); z = sum(sum(q[m][np.arange(m.sum()) != j]) == 0 for j in range(m.sum())); assert z == a["nzero"][r]
    print("ok")
