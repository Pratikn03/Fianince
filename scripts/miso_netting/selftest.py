"""Known-effect synthetic check. Usage: python selftest.py"""
import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import jack, did, clogit, permute, event, dhs
rng = np.random.default_rng(1)
def sim(beta, n=80):
    b = np.where(rng.random(n) < .4, 0, rng.beta(1, 1.5, n)); t = (rng.random(n) < .3).astype(int); a = rng.normal(5, 1.3, n)
    e = rng.normal(0, .5, (n, 12)); Y = np.exp(a[:, None] + e + rng.normal(0, .2, 12) + beta * b[:, None] * (np.arange(12) >= 6) + .3 * t[:, None] * (np.arange(12) >= 6))
    return b, t, Y
for beta in (0., .6):
    R = []
    for _ in range(300):
        b, t, Y = sim(beta); r = did(Y[:, :6].sum(1), Y[:, 6:].sum(1), b, t); R.append((r["beta"], r["lo"] <= beta <= r["hi"], r["p"] < .05))
    R = np.array(R); print(f"true {beta}: mean {R[:,0].mean():.3f}, coverage {R[:,1].mean():.3f}, reject0 {R[:,2].mean():.3f}")
    assert abs(R[:, 0].mean() - beta) < .06
J = []; Q = []
for _ in range(200):
    b, t, Y = sim(0.); B, P = Y[:, :6].sum(1), Y[:, 6:].sum(1); r = did(B, P, b, t)
    J.append(abs(r["beta"]) < 1.99 * jack(B, P, b, t)[0]); Q.append(permute(B, P, b, t, r["beta"], 199) < .05)
print("true 0: jackknife coverage", np.mean(J), "permutation rejection at 5%", np.mean(Q)); assert np.mean(Q) < .10
b, t, Y = sim(.6); B, P = Y[:, :6].sum(1), Y[:, 6:].sum(1); r = did(B, P, b, t); s = (B + P).mean()
c = clogit(B / s, P / s, np.column_stack([b, t == 0, t == 1]).astype(float)); print("poisson vs conditional", r["beta"], c[0]); assert abs(r["beta"] - c[0]) < 1e-5
P[:5] = 0; print("with exits", did(B, P, b, t)); print("perm p", permute(B, P, b, t, r["beta"], 499)); print("lead p", event(Y, b, t, 5, range(5))[1], "dhs", dhs(B, P, b, t)); print("SELFTEST OK")
