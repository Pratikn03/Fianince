#!/usr/bin/env python3
"""Figure fig:open_resolved of the Online Supplement (four panels). Every plotted value is computed here.

(a) thm:s12_partial_kink: the upper bound (lambda/(lambda+c_min))^2 (gbar-k)^2, in units of gbar^2.
(b) thm:discrete_pos(i): p_atom = erf(d/(2 sqrt 2)), d = lot/sigma0; small-lot line d/sqrt(2 pi); Monte Carlo.
(c) thm:s12_dealer_entry: free entry pi_d(N) = F. The theorem leaves Pi_agg general, so the panel is an EXAMPLE with
    Pi_agg(A) = c A/(A*-A), which satisfies the theorem's hypotheses. Then pi_d(N) = c Nmin/(N (N-Nmin)) and
    N* = (Nmin + sqrt(Nmin^2 + 4 c Nmin/F))/2. The parameters are illustrative, not calibrated.
(d) thm:supervisory_protocol: RMSE of p_hat_atom, formula sqrt(p(1-p)/T) for i.i.d. records, and power of the
    two-sided 5% HAC (Bartlett) Wald test, formula of part (iii) with Delta = beta sqrt(T); both against simulation
    on artificial records. The design values below are illustrative.

Run: v38_empirical_staging/.venv/bin/python -I scripts/make_fig_open_resolved.py [--values FILE.json]
"""
import json, math, pathlib, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.stats import norm

OUT = pathlib.Path(__file__).resolve().parents[1] / "elevated_adaptive_ai/tex/fig_open_problems_solved_v2.pdf"
SEED = 20261221
C_OVER_LAM = 0.5                                     # (a) c_min / lambda
LOTS, DRAWS = (0.1, 0.5, 1.0, 1.5, 2.0, 2.5), 200_000  # (b)
A1, ASTAR, FENTRY, CPROF = 10.0, 0.5, 0.25, 1.0      # (c)
TS, REPS, PATOM, BETA, PHI = (200, 500, 1000, 2000, 4000), 5000, 0.2, 0.15, 0.3   # (d); long-run variance is 1

rng = np.random.default_rng(SEED)
bound = lambda k, r: (1 / (1 + r)) ** 2 * (1 - k) ** 2
patom = lambda d: math.erf(d / (2 * math.sqrt(2)))
NMIN = A1 / ASTAR
pi_d = lambda N: CPROF * (A1 / N) / (ASTAR - A1 / N) / N
z975 = norm.ppf(0.975)
power = lambda T: 1 - norm.cdf(z975 - BETA * math.sqrt(T)) + norm.cdf(-z975 - BETA * math.sqrt(T))
rmse = lambda T: math.sqrt(PATOM * (1 - PATOM) / T)


def entry_root():
    lo, hi = NMIN * (1 + 1e-12), 1e6
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if pi_d(mid) > FENTRY else (lo, mid)
    return lo


def hac_reject(x):
    """Two-sided 5% Wald test of mean zero for each row; Bartlett weights, bandwidth floor(T^(1/4)) = o(T^(1/3))."""
    T = x.shape[1]; L = int(T ** 0.25); e = x - x.mean(1, keepdims=True)
    v = (e * e).mean(1)
    for h in range(1, L + 1):
        v += 2 * (1 - h / (L + 1)) * (e[:, h:] * e[:, :-h]).sum(1) / T
    return np.abs(x.mean(1)) * math.sqrt(T) / np.sqrt(v) > z975


def ar1(T):
    """Stationary AR(1) rows with long-run variance 1."""
    e = np.empty((REPS, T)); s = 1 - PHI
    e[:, 0] = rng.standard_normal(REPS) * s / math.sqrt(1 - PHI ** 2)
    for t in range(1, T):
        e[:, t] = PHI * e[:, t - 1] + s * rng.standard_normal(REPS)
    return e


def compute():
    v = {"seed": SEED, "a": {"friction_at_k0": bound(0, C_OVER_LAM)}}
    mc = {d: float(np.mean(np.round(rng.standard_normal(DRAWS) / d) == 0)) for d in LOTS}
    v["b"] = [{"lot": d, "exact": patom(d), "small_lot": d / math.sqrt(2 * math.pi), "mc": mc[d], "abs_error": abs(mc[d] - patom(d))}
              for d in LOTS]
    N = entry_root(); closed = (NMIN + math.sqrt(NMIN ** 2 + 4 * CPROF * NMIN / FENTRY)) / 2
    assert abs(N - closed) < 1e-8
    v["c"] = {"Nmin": NMIN, "Nstar": N, "A_eq": A1 / N, "A_star": ASTAR, "F": FENTRY}
    v["d"] = []
    for T in TS:
        ph = (rng.random((REPS, T)) < PATOM).mean(1); e = ar1(T)
        v["d"].append({"T": T, "rmse_formula": rmse(T), "rmse_mc": float(np.sqrt(np.mean((ph - PATOM) ** 2))),
                       "power_formula": float(power(T)), "power_mc": float(hac_reject(BETA + e).mean()), "size_mc": float(hac_reject(e).mean())})
    return v


def draw(v):
    blue, red, green, grey = "#1b4f72", "#b03a2e", "#196f3d", "#6c7577"
    plt.rcParams.update({"font.family": "serif", "font.size": 8.5, "axes.titlesize": 9, "axes.labelsize": 9, "legend.fontsize": 8,
                         "xtick.labelsize": 8, "ytick.labelsize": 8, "axes.linewidth": 1, "xtick.major.width": 1,
                         "ytick.major.width": 1, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False})
    fig, ((a, b), (c, d)) = plt.subplots(2, 2, figsize=(6.5, 4.9))
    k = np.linspace(0, 1, 201)
    a.plot(k, bound(k, 0), color=blue, lw=1.8, label=r"No friction ($c_{\min}=0$)")
    a.plot(k, bound(k, C_OVER_LAM), color=red, lw=1.8, ls="--", label=r"$c_{\min}=0.5\,\lambda$")
    a.axvline(1, color=green, lw=1.2, ls=":", label=r"Full lock ($k=\bar{g}$)")
    a.set(title="(a) Partial kink: bound on extra loss", xlabel=r"Partial kink ratio $k/\bar{g}$", ylabel=r"Bound on $\Delta\mathcal{W}_x\,/\,\bar{g}^2$", ylim=(-.03, 1.05))
    a.legend(frameon=False, loc="upper right", bbox_to_anchor=(.98, 1))
    x = np.linspace(0, 2.5, 251)
    b.plot(x, [patom(t) for t in x], color=blue, lw=1.8, label=r"Exact $p_{\mathrm{atom}}$")
    b.plot(x, x / math.sqrt(2 * math.pi), color=grey, lw=1.4, ls="--", label=r"Small-lot line")
    b.plot([r["lot"] for r in v["b"]], [r["mc"] for r in v["b"]], "o", color=red, ms=4.5, label="Monte Carlo")
    b.set(title="(b) Netting atom from discrete lots", xlabel=r"Lot-to-flow ratio $\delta_{\mathrm{lot}}/\sigma_0$", ylabel=r"$p_{\mathrm{atom}}$", ylim=(-.03, 1.05))
    b.legend(frameon=False, loc="lower right", bbox_to_anchor=(1.03, 0))
    n = np.linspace(NMIN + .3, 75, 2000); Ns = v["c"]["Nstar"]
    c.plot(n, pi_d(n), color=blue, lw=1.8, label=r"Dealer profit $\pi_d(N)$")
    c.axhline(FENTRY, color=red, lw=1.4, ls="--", label=r"Entry cost $F_{\mathrm{entry}}$")
    c.axvline(NMIN, color=grey, lw=1.2, ls=":", label=r"$N_{\min}=A_1/A^\ast$")
    c.plot([Ns], [FENTRY], "o", color=green, ms=6, zorder=5)
    c.annotate(rf"$N^\ast={Ns:.1f}$", (Ns, FENTRY), (33, .5), color=green, arrowprops=dict(arrowstyle="->", color=green, lw=1))
    c.set(title="(c) Free entry of dealers (example)", xlabel=r"Active dealers $N$", ylabel=r"Profit per dealer $\pi_d(N)$", xlim=(15, 75), ylim=(0, 1.4))
    c.legend(frameon=False, loc="upper right")
    t = np.linspace(150, 4000, 400); r = d.twinx(); r.spines["right"].set_visible(True)
    h = d.plot(t, [power(s) for s in t], color=blue, lw=1.8, label="Power, formula")
    h += d.plot(TS, [q["power_mc"] for q in v["d"]], "o", color=blue, ms=4.5, label="Power, simulated")
    h += r.plot(t, [rmse(s) for s in t], color=red, lw=1.5, ls="--", label="RMSE, formula")
    h += r.plot(TS, [q["rmse_mc"] for q in v["d"]], "s", color=red, ms=4, label="RMSE, simulated")
    d.set(title="(d) Supervisory test: power and error", xlabel=r"Billing bins $T$", ylim=(0, 1.08)); d.set_ylabel("Power of the DiD test", color=blue)
    r.set_ylabel(r"RMSE of $\hat{p}_{\mathrm{atom}}$", color=red); r.set_ylim(0, .036)
    d.legend(handles=h, frameon=False, loc="center right", bbox_to_anchor=(1, .55))
    for q in (a, b, c, d):
        q.grid(True, ls=":", lw=1, color="#b0b0b0", alpha=.25)
    fig.tight_layout()
    fig.savefig(OUT, metadata={"CreationDate": None, "Creator": None, "Producer": None})


if __name__ == "__main__":
    vals = compute(); draw(vals); txt = json.dumps(vals, indent=1); print(txt)
    if "--values" in sys.argv:
        pathlib.Path(sys.argv[sys.argv.index("--values") + 1]).write_text(txt + "\n")
