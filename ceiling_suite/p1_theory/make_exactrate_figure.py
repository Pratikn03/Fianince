"""Figure for Main Theorem 7.4 (n:exactrate): the harmonic-measure exponent h against the truncation exponent gamma.

Panel A: h(z) from the elliptic-integral formula of Supplement S18 (the formula Lean defines as hSlit and proves equal
to the harmonic measure of the unit circle in the slit disk) and gamma(z) = log(z/rbar)/log(1/rbar), for rbar = 0.5
and 0.7, with the walk-on-spheres Monte Carlo estimates of exact_rate_check.py as an independent check.
Panel B: the modulus omega(delta) of the discretized convex program and the worst case of truncation, both from
exact_rate_check_results.json (rbar = 0.7, z = 0.75 and 0.85), on log-log axes with reference slopes h and gamma.

Nothing here is fitted to the theory: Panel A evaluates the formula, Panel B replots stored outputs. The script checks
that the formula reproduces the stored series values of h to 1e-6 before drawing.
"""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
RES = json.loads((HERE / "exact_rate_check_results.json").read_text())
OUT = HERE.parent / "papers/paper1_jedc_short/fig_exactrate.pdf"

plt.rcParams.update({
    "font.family": "serif", "font.size": 8, "axes.titlesize": 8.5, "axes.labelsize": 8,
    "xtick.labelsize": 8, "ytick.labelsize": 8, "legend.fontsize": 8,
    "axes.spines.top": False, "axes.spines.right": False, "figure.dpi": 300,
})


def h_elliptic(b, z):
    """hSlit b z of Revision 35: a = b/(1+sqrt(1-b^2)), w = (z-a)/(1-az), A = a+1/a, x = w+1/w."""
    a = b / (1 + np.sqrt(1 - b * b))
    w = (z - a) / (1 - a * z)
    A = a + 1 / a
    x = w + 1 / w
    # density ((t^2-4)(A^2-t^2))^(-1/2) with the endpoint singularities handled by quad's algebraic weights
    den = quad(lambda t: 1 / np.sqrt((t + 2) * (A + t)), 2, A, weight="alg", wvar=(-0.5, -0.5))[0]
    num = quad(lambda t: 1 / np.sqrt((t - 2) * (t + 2) * (A + t)), x, A, weight="alg", wvar=(0, -0.5))[0]
    return num / den


def gamma(b, z):
    return np.log(z / b) / np.log(1 / b)


# check the formula against the stored series values before drawing anything
worst = max(abs(h_elliptic(r["rbar"], r["z"]) - r["h"]) for r in RES["h_vs_gamma"])
assert worst < 1e-6, worst

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 3.6), constrained_layout=True)

cols = {0.5: "#1f4e78", 0.7: "#c0392b"}
for b in (0.5, 0.7):
    z = np.linspace(b + 1e-4, 1 - 1e-4, 400)
    ax1.plot(z, [h_elliptic(b, v) for v in z], color=cols[b], lw=1.8,
             label=rf"$h(z)$, $\bar r = {b}$")
    ax1.plot(z, gamma(b, z), color=cols[b], lw=1.2, ls="--", label=rf"$\gamma(z)$, $\bar r = {b}$")
wos = RES["walk_on_spheres"]
ax1.scatter([w["z"] for w in wos], [w["h_walk_on_spheres"] for w in wos], s=22, facecolors="none",
            edgecolors="black", lw=0.9, zorder=5, label="walk on spheres ($2\\times10^5$ paths)")
ax1.set_xlabel(r"post-cut root $z$")
ax1.set_ylabel("exponent")
ax1.set_xlim(0.48, 1.0)
ax1.set_ylim(0, 1.02)
ax1.set_title(r"A. Exponents $h$ and $\gamma$", loc="left")
from matplotlib.lines import Line2D
hA = [Line2D([], [], color="black", lw=1.8, label=r"$h(z)$"), Line2D([], [], color="black", lw=1.2, ls="--", label=r"$\gamma(z)$"),
      Line2D([], [], color=cols[0.5], lw=3, label=r"$\bar r = 0.5$"), Line2D([], [], color=cols[0.7], lw=3, label=r"$\bar r = 0.7$"),
      Line2D([], [], ls="none", marker="o", mfc="none", mec="black", label=r"walk on spheres ($2\times10^5$ paths)")]
ax1.legend(handles=hA, frameon=False, loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2, fontsize=8)

mk = {"0.75": "o", "0.85": "s"}
for zs, m in RES["modulus"].items():
    d = np.array(m["deltas"])
    om = np.array(m["modulus"])
    tr = np.array(m["truncation"])
    ax2.loglog(d, om, marker=mk[zs], ms=3.6, color="#1f4e78", lw=1.4,
               label=rf"optimal, $z={zs}$ (slope {np.mean(m['modulus_local_slopes']):.2f}; $h={m['h']:.2f}$)")
    ax2.loglog(d, tr, marker=mk[zs], ms=3.6, color="#888888", lw=1.2, ls="--",
               label=rf"truncation, $z={zs}$ (slope {np.mean(m['truncation_local_slopes']):.2f}; $\gamma={m['gamma']:.2f}$)")
ax2.set_xlabel(r"record noise level $\delta$ (of order $T^{-1/2}$)")
ax2.set_ylabel("worst-case error")
ax2.set_title(r"B. Worst-case error, $\bar r = 0.7$", loc="left")
ax2.legend(frameon=False, loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=1, fontsize=8)

fig.savefig(OUT, bbox_inches="tight")
print(f"wrote {OUT}; formula vs stored series: max abs difference {worst:.1e}")
