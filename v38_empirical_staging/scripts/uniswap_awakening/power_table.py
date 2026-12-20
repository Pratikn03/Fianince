"""Assumption-only power table for PLAN_UNISWAP.md. Uses no data.
(a) cluster-level DiD MDE in SD units of the pair-level change score;
(b) Poisson rate-ratio MDE for weekly entrant counts, inflated by overdispersion phi,
    ignoring between-pair heterogeneity (so it is a lower bound on the true MDE)."""
from math import sqrt, exp
from statistics import NormalDist
N = NormalDist()
def z(p): return N.inv_cdf(p)
power = 0.80
alphas = {"0.05 (unadjusted)": 0.05, "0.0125 (Holm, 1st of 4)": 0.0125}
print("(a) MDE in SD units of pair-level change, G_C = 2 G_T")
print("G_T  " + "  ".join(alphas))
for gt in (5, 10, 20, 40, 80):
    gc = 2 * gt
    row = [f"{(z(1-a/2)+z(power))*sqrt(1/gt+1/gc):.2f}" for a in alphas.values()]
    print(f"{gt:<4} " + "   ".join(row))
print()
print("(b) MDE rate ratio, weekly count, 8 pre + 8 post weeks, G_C = 2 G_T, alpha = 0.0125 two-sided")
print("lambda/pair-week  G_T  phi=1  phi=5")
for lam in (0.25, 1, 5):
    for gt in (5, 10, 20):
        gc = 2 * gt
        out = []
        for phi in (1, 5):
            v = phi * (2/(lam*8*gt) + 2/(lam*8*gc))
            out.append(f"{exp((z(1-0.0125/2)+z(power))*sqrt(v)):.2f}")
        print(f"{lam:<17} {gt:<4} {out[0]:>5}  {out[1]:>5}")
