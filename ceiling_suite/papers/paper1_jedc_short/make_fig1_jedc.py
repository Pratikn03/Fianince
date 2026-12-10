"""Generate publication-quality Figure 1 (fig_intervention_revision.pdf) for Paper 1 JEDC Main.

Exact mathematical construction from intervention_figure.py (a = 0.3, kappa = 0.5, W = 0.2, r_c = 0.5),
with improved visual typography and unambiguously separated per-panel legends for JEDC layout.
"""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm

HERE = Path(__file__).resolve().parent


def populations(d: float):
    return (
        (0.5 + d * np.array([-1.0 / np.sqrt(3.0), 1.0 / np.sqrt(3.0)]), np.array([0.1, 0.1])),
        (0.5 + d * np.array([-1.0, 1.0 / 3.0]), np.array([0.05, 0.15])),
    )


def response(r: np.ndarray, w: np.ndarray, T: int = 30) -> np.ndarray:
    k = np.array([np.dot(w, r ** j) for j in range(T)])
    h = np.zeros(T)
    h[0] = 0.5
    for t in range(1, T):
        h[t] = 0.3 * h[t - 1] + 0.5 * np.dot(k[:t], h[t - 1::-1])
    return h


def main():
    ds = np.linspace(0.001, 0.1, 200)
    halt, common = [[], []], [[], []]
    for d in ds:
        for i, (r, w) in enumerate(populations(float(d))):
            q = w / (1.0 - r)
            halt[i].append(0.3 + 0.5 * (q.sum() - q.max()))
            common[i].append(0.3 + 0.5 * q.sum() / 3.0)

    (r0, w0), (r1, w1) = populations(0.05)
    distance = float(np.linalg.norm(response(r0, w0) - response(r1, w1)) / 0.01)
    tag_distance = float(0.5 * abs(w0[0] - w1[0]) / 0.01)
    ns = np.logspace(0.0, 8.0, 250)

    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 9.0,
        "axes.titlesize": 9.4,
        "axes.labelsize": 9.0,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
    })

    fig, (ax0, ax1) = plt.subplots(
        1, 2, figsize=(6.35, 2.75), gridspec_kw={"wspace": 0.34, "width_ratios": [1.05, 1.0]}
    )

    c0, c1 = "#16698a", "#b8561e"
    me = max(1, len(ds) // 8)
    ax0.plot(ds, halt[0], color=c0, lw=1.45, marker="o", ms=3.5, markevery=me, label="Halt largest (Econ. 0)")
    ax0.plot(ds, halt[1], color=c1, lw=1.45, marker="s", ms=3.5, markevery=me, label="Halt largest (Econ. 1)")
    ax0.plot(ds, common[0], color=c0, lw=1.25, ls="--", marker="o", ms=3.4, mfc="white", markevery=me, label="Uniform cut (Econ. 0)")
    ax0.plot(ds, common[1], color=c1, lw=1.25, ls="--", marker="s", ms=3.4, mfc="white", markevery=me, label="Uniform cut (Econ. 1)")
    ax0.axhline(0.375, color="#333333", ls=":", lw=1.15, label="Ceiling ($\\bar{s}=0.375$)")
    ax0.set_xlim(ds[0], ds[-1])
    ax0.set_ylim(0.338, 0.405)
    ax0.set_xticks([0.02, 0.04, 0.06, 0.08, 0.10])
    ax0.set_xlabel("Memory half-width $\\Delta\\eta$", labelpad=4)
    ax0.set_ylabel("Post-action budget", labelpad=4)
    ax0.set_title("A. Same halt, different effects", loc="left", fontweight="bold", pad=6)
    ax0.grid(True, axis="y", alpha=0.22, lw=0.6)

    leg0 = ax0.legend(
        fontsize=7.6,
        loc="upper center",
        bbox_to_anchor=(0.48, -0.24),
        ncol=2,
        columnspacing=0.9,
        handletextpad=0.45,
        handlelength=1.8,
        frameon=True,
        facecolor="#f8f9fb",
        edgecolor="#d0d5dd",
        title="Panel A",
        title_fontsize=7.8,
    )
    leg0.get_frame().set_linewidth(0.6)

    ax1.semilogx(ns, norm.cdf(-np.sqrt(ns) * distance / 2.0), color=c0, lw=1.55, label="Noisy public response (30 lags)")
    ax1.semilogx(ns, norm.cdf(-np.sqrt(ns) * tag_distance / 2.0), color=c1, lw=1.55, label="One verified class report")
    ax1.axhline(0.05, color="#333333", ls=":", lw=1.05, label="5% likelihood-ratio error")
    ax1.set_ylim(-0.015, 0.515)
    ax1.set_xticks([1e0, 1e2, 1e4, 1e6, 1e8])
    ax1.set_xlabel("Independent repetitions $N$", labelpad=4)
    ax1.set_ylabel("Error probability", labelpad=4)
    ax1.set_title("B. Responses vs. class report", loc="left", fontweight="bold", pad=6)
    ax1.grid(True, axis="y", alpha=0.22, lw=0.6)

    leg1 = ax1.legend(
        fontsize=7.6,
        loc="upper center",
        bbox_to_anchor=(0.50, -0.24),
        ncol=1,
        handletextpad=0.5,
        handlelength=1.8,
        frameon=True,
        facecolor="#f8f9fb",
        edgecolor="#d0d5dd",
        title="Panel B",
        title_fontsize=7.8,
    )
    leg1.get_frame().set_linewidth(0.6)

    out_pdf = HERE / "fig_intervention_revision.pdf"
    out_png = Path("/tmp/pdf_vis_check/fig1_v2.png")
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, bbox_inches="tight", pad_inches=0.04)
    fig.savefig(out_png, dpi=180, bbox_inches="tight", pad_inches=0.04)
    meta = {
        "public_N_for_5pct_error": float((2.0 * norm.ppf(0.95) / distance) ** 2),
        "tag_N_for_5pct_error": float((2.0 * norm.ppf(0.95) / tag_distance) ** 2),
    }
    print("Generated", out_pdf, json.dumps(meta))


if __name__ == "__main__":
    main()
