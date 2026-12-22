"""Mechanics tests; no benchmark result is printed. Run: python -I selftest.py"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np, core as C

def learner_at_zero(margin, kind, tau, u0, s):
    """Gradient rule started at w=0 with known pre-fee profit margin*s*sign(s) per period; 100 batches."""
    w = 0.0
    for _ in range(100):
        g = margin * np.abs(s) - C.C2 * w * s * s - C.fee_slope(w, s, u0, kind, tau)
        w = float(np.clip(w + C.LR * g.mean(), 0, C.WMAX))
    return w

def main():
    g = np.random.default_rng(7)
    s = g.normal(size=4000); u = g.normal(size=4000)
    # 1. gross kink: stays at zero iff kink >= marginal profit
    for tau in (0.05, 0.1, 0.2, 0.3, 0.4):
        for m in (0.04, 0.11, 0.21, 0.29, 0.41):
            assert (learner_at_zero(m, "gross", tau, u, s) == 0.0) == (tau >= m), (tau, m)
    # 2. smooth fee of any size charges nothing at the margin at zero, so a positive margin moves w off zero
    #    (test signals are 40x more variable than the benchmark's; large c then needs a smaller step, so
    #    the statement tested for large c is the entry slope)
    for c in (1.5, 8.0, 50.0):
        assert C.fee_slope(0.0, s, u, "smooth", c).max() == 0
    assert learner_at_zero(0.05, "smooth", 1.5, u, s) > 0
    # 3. netted fee: entry charge equals tau * share of |s| on u0 = 0, plus tau*E[sgn(u0) s]
    for p in (0.0, 0.3, 1.0):
        b = np.where(g.random(4000) >= p, u, 0.0)
        lhs = C.fee_slope(0.0, s, b, "net", 0.5).mean()
        rhs = 0.5 * ((np.abs(s) * (b == 0)).mean() + (np.sign(b) * s).mean())
        assert abs(lhs - rhs) < 1e-12
    # 4. slopes agree with finite differences of the fee
    for kind, par in (("smooth", 1.5), ("gross", 0.5), ("net", 0.5), ("otr", 1.5)):
        for w in (0.3, 1.7):
            h = 1e-6
            fd = (C.fee(w + h, s, u, kind, par) - C.fee(w - h, s, u, kind, par)).mean() / (2 * h)
            assert abs(fd - C.fee_slope(w, s, u, kind, par).mean()) < 2e-3, (kind, w)
    # 5. prescribed fast-desk rules
    assert np.allclose(C.fast_flow(np.array([2.0]), "smooth", 1.5), 2 / 2.65)
    assert np.allclose(C.fast_flow(np.array([2.0, -0.5]), "gross", 0.5), [1.225, 0.0])
    # 6. population A equals population B while the sleeve is off; determinism
    seeds = [900_001, 900_002]
    a = C.simulate(seeds, 9.0); b = C.simulate(seeds, 9.0, "net_0.50", "gradient", p_atom=1.0, conditioning=True)
    a2 = C.simulate(seeds, 9.0, "net_0.50", p_atom=1.0)
    assert np.array_equal(b["var"], a2["var"]) and b["w_eval"].max() == 0
    assert np.array_equal(a["var"], C.simulate(seeds, 9.0)["var"])
    # 7. shocks have the stated scale; p_atom gives the stated atom
    e, z = C.shocks(range(900_000, 900_100), 5, 0.25)
    assert abs(e.var() - 1) < 0.05 and abs((z == 0).mean() - 0.25) < 0.01
    # 8. every rule and learner runs and stays finite
    for r in C.RULES:
        for l in (None, "gradient", "mwu", "eps"):
            o = C.simulate(seeds, 9.0, r, l)
            assert all(np.isfinite(v).all() for v in o.values()), (r, l)
            if l in ("mwu", "eps"):
                assert o["w_pre_max"].max() == 0
    print("selftest: all passed")

if __name__ == "__main__":
    main()
