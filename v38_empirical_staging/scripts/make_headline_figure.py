#!/usr/bin/env python3
"""Headline figure: netting law (thm:mf_netting_atom) and fee-design corollary (thm:mf_trilemma).

Headline figure: panels ordered so the netting law is panel (a).
Data sources and every plotted number are unchanged; only panel order, panel letters,
panel titles and one cell's wording ("trilemma proof") differ.

Every number drawn is read at run time from the repository's existing benchmark output
    scripts/frontier_benchmark_results.json
(produced by scripts/run_frontier_benchmark.py; reported in Table tab:mf_frontier_bench).
Nothing is simulated or recomputed here, except two ratios formed from those stored values
(Panel a: netted half-width divided by the stored gross half-width at p_atom = 1).

Panel (a): netting law (thm:mf_netting_atom) -- share of the gross L1 kink that survives
    firm-level netting, as a function of p_atom = P(u0 = 0): Monte Carlo vs closed form.
Panel (b): the corollary (thm:mf_trilemma) as a 2x2 fee-design grid.
    rows    = property (A) holds (smooth, tau'(0)=0) / fails (linear kink)
    columns = property (B) holds (firm-level netted) / fails (gross sleeve-level)
    cells   = benchmark outcome for the dormant twin P_B (40 paired seeds).
    The smooth-and-netted cell was not run in the benchmark and is shown as such.
    Theorem numbers are deliberately not printed in the figure (they would go stale);
    the caption carries the \ref{}s.

Usage: python3 make_headline_figure.py [path/to/frontier_benchmark_results.json] [out.pdf]
    (a PNG is written next to the PDF)
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

# Same input as the original script (which reads it from its own scripts/ folder).
HERE = Path(__file__).resolve().parent
REPO_SCRIPTS = HERE
DEFAULT_JSON = REPO_SCRIPTS / "frontier_benchmark_results.json"
OUT_PDF = HERE.parent / "figures" / "fig_headline.pdf"

# Okabe-Ito colorblind-safe palette; fills also differ in lightness and hatching,
# so the figure reads in grayscale.
FAIL_FILL = "#F4C9A8"   # light vermillion tint (twin awakens)
FAIL_EDGE = "#D55E00"   # vermillion
PASS_FILL = "#0072B2"   # blue (twin locked) -- dark, solid
NA_FILL = "#FFFFFF"
INK = "#1A1A1A"
MUTED = "#666666"


def load(path: Path) -> dict:
    with path.open() as fh:
        return json.load(fh)


def pct(x: float) -> str:
    return f"{100.0 * x:.0f}%"


def gap_label(gap: float) -> str:
    """Format the stored certifiability gap as m x 10^e in mathtext."""
    if gap == 0.0:
        return "cert. gap $0$"
    m, e = f"{gap:.1e}".split("e")
    return f"cert. gap ${m}\\times10^{{{int(e)}}}$"


def main() -> None:
    src = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_JSON
    out_pdf = Path(sys.argv[2]) if len(sys.argv) > 2 else OUT_PDF
    d = load(src)
    R = d["regimes"]
    smooth, net, gross, none = R["smooth_quad"], R["net_l1"], R["gross_l1"], R["none"]
    atom = d["clarke_atom_law"]

    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["Times New Roman", "Times", "DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 8.5,
        "axes.linewidth": 0.6,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig = plt.figure(figsize=(7.2, 3.1))
    # Netting-law panel on the left as (a); fee-design grid on the right as (b).
    # Variable names keep the original roles: axa = grid, axb = netting law.
    gs = fig.add_gridspec(1, 2, width_ratios=[1.0, 1.32], wspace=0.42,
                          left=0.07, right=0.995, top=0.86, bottom=0.15)
    axb = fig.add_subplot(gs[0, 0])
    axa = fig.add_subplot(gs[0, 1])

    # ---------------- Panel (b): 2x2 fee-design grid (corollary) ----------------
    axa.set_xlim(0, 2)
    axa.set_ylim(0, 2)
    axa.set_aspect("auto")
    axa.set_xticks([0.5, 1.5])
    axa.set_xticklabels(["(B) holds:\nfirm-level netted flow",
                         "(B) dropped:\ngross sleeve-level flow"], fontsize=7.8)
    axa.set_yticks([1.5, 0.5])
    # \\prime rather than ' so that STIX mathtext keeps the prime attached (CHECK F12)
    axa.set_yticklabels(["(A) holds:\nsmooth, $\\tau\\prime(0)=0$",
                         "(A) dropped:\nkink $\\tau_{\\mathrm{lin}}>0$"], fontsize=7.8)
    axa.tick_params(length=0)
    for s in axa.spines.values():
        s.set_visible(False)

    def cell(x0, y0, kind, title, lines):
        if kind == "fail":
            rect = Rectangle((x0 + 0.03, y0 + 0.03), 0.94, 0.94, facecolor=FAIL_FILL,
                             edgecolor=FAIL_EDGE, hatch="////", linewidth=0.9)
            tc = INK
        elif kind == "pass":
            rect = Rectangle((x0 + 0.03, y0 + 0.03), 0.94, 0.94, facecolor=PASS_FILL,
                             edgecolor=INK, linewidth=0.9)
            tc = "white"
        else:
            rect = Rectangle((x0 + 0.03, y0 + 0.03), 0.94, 0.94, facecolor=NA_FILL,
                             edgecolor=MUTED, linestyle=(0, (3, 2)), linewidth=0.8)
            tc = MUTED
        axa.add_patch(rect)
        if kind == "fail":
            # white box behind text so hatching does not hurt legibility
            bbox = dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor="none", alpha=0.92)
        else:
            bbox = None
        axa.text(x0 + 0.5, y0 + 0.78, title, ha="center", va="center", fontsize=8.6,
                 fontweight="bold", color=tc, bbox=bbox)
        axa.text(x0 + 0.5, y0 + 0.38, "\n".join(lines), ha="center", va="center",
                 fontsize=7.3, color=tc, linespacing=1.25, bbox=bbox)

    # top-left: smooth + netted -- not run in the benchmark
    cell(0, 1, "na", "not simulated",
         ["(A) alone already", "excludes (C)", "(Corollary,", "under (H1)-(H2))"])
    # top-right: smooth quadratic fee on gross sleeve flow
    cell(1, 1, "fail", "twin awakens",
         [r"quadratic, $\tau_{\mathrm{quad}}=0.28$",
          f"wake rate {pct(smooth['wake_rate_PB'])}",
          f"Var$(x_t)$ vs. $\\mathcal{{P}}_A$: {smooth['overshoot_pct']:+.1f}%",
          f"post $\\bar w_2={smooth['post_w2_PB']:.2f}$"])
    # bottom-left: netted L1, p_atom = 0
    cell(0, 0, "fail", "twin awakens",
         [r"$L_1$, $\tau_{\mathrm{lin}}=0.45$, $p_{\mathrm{atom}}=0$",
          f"wake rate {pct(net['wake_rate_PB'])}",
          f"Var$(x_t)$ vs. $\\mathcal{{P}}_A$: {net['overshoot_pct']:+.1f}%",
          f"post $\\bar w_2={net['post_w2_PB']:.2f}$"])
    # bottom-right: gross sleeve L1 -- the only cell where (C) holds
    gap = gross["mean_post_cert_gap"]
    cell(1, 0, "pass", "twin stays dormant",
         [r"$L_1$, $\tau_{\mathrm{lin}}=0.45$",
          f"wake rate {pct(gross['wake_rate_PB'])}",
          f"Var$(x_t)$ vs. $\\mathcal{{P}}_A$: {gross['overshoot_pct']:.1f}%",
          gap_label(gap)])

    axa.set_title("(b) Certification limits vs. dormant twin $\\mathcal{P}_B$ (40 paired seeds)",
                  fontsize=8.6, loc="left", pad=6)

    # ---------------- Panel (a): netting/atom law ----------------
    gross_hw = next(r for r in atom if r["p0"] == 1.0)["theo_halfwidth"]
    p = [r["p0"] for r in atom]
    emp = [r["emp_halfwidth"] / gross_hw for r in atom]
    theo = [r["theo_halfwidth"] / gross_hw for r in atom]

    axb.plot([0, 1], [0, 1], color=INK, lw=1.1, ls="-",
             label=r"closed form: $p_{\mathrm{atom}}$ (netting law, (iii))")
    axb.plot(p, emp, ls="none", marker="o", ms=5.0, mfc="white", mec=FAIL_EDGE, mew=1.3,
             label=r"Monte Carlo, $N=2\times10^5$")
    axb.axhline(1.0, color=PASS_FILL, lw=1.0, ls=(0, (4, 2)))
    axb.text(0.02, 1.035, "gross sleeve-level kink (full deadband)", color=PASS_FILL,
             fontsize=7.2, va="bottom")
    axb.annotate("continuous background\nflow: kink vanishes\n(netting law, (ii))",
                 xy=(0.0, emp[0]), xytext=(0.36, 0.02), va="bottom", fontsize=7.2, color=INK,
                 arrowprops=dict(arrowstyle="->", lw=0.7, color=INK))
    axb.set_xlim(-0.04, 1.04)
    axb.set_ylim(-0.04, 1.18)
    axb.set_xlabel(r"zero-atom mass $p_{\mathrm{atom}}=\Pr(u_0=0)$")
    axb.set_ylabel("netted kink half-width / gross half-width")
    axb.set_xticks([0, 0.25, 0.5, 0.75, 1.0])
    axb.legend(loc="upper left", bbox_to_anchor=(0.0, 0.80), fontsize=7.0, frameon=False, handlelength=1.8)
    for s in ("top", "right"):
        axb.spines[s].set_visible(False)
    axb.set_title("(a) Netting shrinks the kink to a $p_{\\mathrm{atom}}$ share",
                  fontsize=8.6, loc="left", pad=6)

    fig.savefig(out_pdf)
    fig.savefig(out_pdf.with_suffix(".png"), dpi=220)
    print(f"wrote {out_pdf} and {out_pdf.with_suffix('.png')}")
    print("no-fee reference: wake", none["wake_rate_PB"], "overshoot", none["overshoot_pct"])
    # caption numbers (not drawn): no-fee post Var(x_t) of P_A vs the three fees
    print("post Var(x_t) P_A: none %.4f | fees %.4f-%.4f" % (
        none["post_var_x_PA"],
        min(r["post_var_x_PA"] for r in (smooth, net, gross)),
        max(r["post_var_x_PA"] for r in (smooth, net, gross))))


if __name__ == "__main__":
    main()
