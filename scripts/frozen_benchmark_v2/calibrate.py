"""Fast-desk size w1 (SPEC section 3): zero expected marginal profit of the fast desk with no fee,
on seeds 1,000,000+ that the benchmark never uses. Only the no-fee economy is simulated."""
import json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np, core as C

SEEDS = range(1_000_000, 1_002_000)

def margins(w1, data):
    e, u0 = data
    n = len(e); x = np.zeros(n); m1 = np.zeros(n); m2 = np.zeros(n); p1 = p2 = None
    s1 = np.zeros(n); s2 = np.zeros(n); a2 = np.zeros(n); v2 = np.zeros(n); c = 0
    for t in range(C.T):
        xn = C.A * x + C.impact(u0[:, t] - w1 * m1) + e[:, t]
        if t > 250:
            s1 += p1 * (xn - x); s2 += p2 * (xn - x); a2 += abs(p2); v2 += p2 ** 2; c += 1
        p1, p2 = -m1, -m2
        m1 = C.R1 * m1 + (1 - C.R1) * xn; m2 = C.R2 * m2 + (1 - C.R2) * xn; x = xn
    f = lambda z: (float(z.mean() / c), float(z.std(ddof=1) / c / n ** .5))
    return {"fast": f(s1), "slow": f(s2), "slow_per_unit": float(s2.sum() / a2.sum()), "slow_second_moment": float(v2.sum() / c / n)}

if __name__ == "__main__":
    out = {}
    for nu in (4, 5):
        d = C.shocks(SEEDS, nu)
        lo, hi = 0.0, 40.0
        for _ in range(14):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if margins(mid, d)["fast"][0] > 0 else (lo, mid)
        w1 = round((lo + hi) / 2, 2)
        out[f"t{nu}"] = {"w1": w1, "seeds": "1000000..1001999", "at_w1": margins(w1, d)}
        print(nu, out[f"t{nu}"], flush=True)
    (Path(__file__).parent / "calibration.json").write_text(json.dumps(out, indent=1) + "\n")
