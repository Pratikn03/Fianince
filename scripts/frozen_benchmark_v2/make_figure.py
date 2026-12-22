"""Main-text figure fig:headline (fig_benchmark_v2.pdf), drawn from results.json. Run: python -I make_figure.py OUTPUT.pdf"""
import json, sys
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt, numpy as np
R = Path(__file__).resolve().parent / "results.json"
D = json.loads(R.read_text()); M = D["main_t4"]; E = D["endogenous_t5"]
C = ["#257de0", "#f47230", "#00b894"]; INK, SUB = "#191919", "#666666"
plt.rcParams.update({"font.size": 8, "axes.spines.top": False, "axes.spines.right": False, "axes.edgecolor": SUB, "text.color": INK,
                     "axes.labelcolor": INK, "xtick.color": SUB, "ytick.color": INK, "pdf.fonttype": 42, "axes.titlesize": 9, "axes.titlelocation": "left"})
fig, ax = plt.subplots(2, 2, figsize=(10, 7.2), constrained_layout=True)
N = {"none": "No fee", "smooth_1.50": "Smooth 1.50", "smooth_2.75": "Smooth 2.75", "smooth_8.00": "Smooth 8.00", "net_0.50": "Firm-netted 0.50",
     "otr_1.50": "Order-to-trade 1.50", "maker_taker": "Maker-taker", "batch_5": "Batch, B = 5", "gross_0.10": "Gross 0.10", "gross_0.25": "Gross 0.25", "gross_0.50": "Gross 0.50", "gross_0.75": "Gross 0.75"}
a = ax[0, 0]; y = np.arange(len(N))[::-1]
for j, (h, l) in enumerate((("0.01", "mean exposure > 0.01"), ("0.05", "mean exposure > 0.05 (the wake rule)"))):
    v = [M[r]["gradient"]["wakes"][h] for r in N]; yy = y + (.19 if j == 0 else -.19)
    a.barh(yy, v, .34, color=C[j], label=l)
    for p, q in zip(yy, v): a.text(q + 3, p, str(q), va="center", fontsize=6.5, color=SUB)
a.set_yticks(y, N.values()); a.set_xlim(0, 225); a.set_xlabel("Seeds out of 200"); a.set_title("(a) Gradient sleeve, prescribed fast desk, $t_4$"); a.legend(frameon=False, fontsize=7, loc="lower right", bbox_to_anchor=(1, .02))
a = ax[0, 1]; rs = ["none", "smooth_1.50", "smooth_8.00", "net_0.50", "gross_0.25", "gross_0.50", "gross_0.75"]; x = np.arange(len(rs))
for j, (l, n) in enumerate((("gradient", "Gradient"), ("mwu", "Multiplicative weights"), ("eps", "Epsilon-greedy"))):
    v = np.array([M[r][l]["wakes"]["0.05"] / 2 for r in rs]); c = np.array([M[r][l]["wake_cp95"] for r in rs]) * 100
    xx = x + (j - 1) * .27; a.bar(xx, v, .24, color=C[j], label=n)
    a.errorbar(xx, v, [v - c[:, 0], c[:, 1] - v], fmt="none", ecolor=INK, lw=.7, capsize=1.5)
a.set_xticks(x, [N[r].replace(" ", "\n", 1) for r in rs], fontsize=7); a.set_ylim(0, 118); a.set_ylabel("Wake rate, % (95% interval)"); a.set_title("(b) Three learners, same economy"); a.legend(frameon=False, fontsize=7, ncols=3, loc="upper left")
a = ax[1, 0]; P = [0, 25, 50, 75, 100]; S = D["p_atom_sweep_t4"]; k = [f"{p/100:.2f}" for p in P]
a.plot([0, 100], [0, 100], color="#bbbbbb", lw=1, ls="--", zorder=0)
for v, c, m, n in (([100 * S[q]["spread"]["deadband_share"] for q in k], C[0], "o", "Surviving deadband share, spread twin"),
                   ([S[q]["conditioning"]["wakes"]["0.01"] / 2 for q in k], C[1], "s", "Conditioning twin above 0.01"), ([S[q]["spread"]["wakes"]["0.01"] / 2 for q in k], C[2], "^", "Spread twin above 0.01")):
    a.plot(P, v, color=c, marker=m, ms=5, lw=1.6, label=n)
a.set_xlabel("$p_{atom}$, %"); a.set_ylabel("% of $|s_2|$, or % of seeds"); a.set_ylim(-4, 128); a.set_yticks(range(0, 101, 25)); a.set_title("(c) Netting atom, firm-netted 0.50, gradient"); a.legend(frameon=False, fontsize=7, loc="upper left", ncols=1)
a = ax[1, 1]; Ns = [1, 2, 5, 10, 20, 50]; g = np.linspace(1, 50, 200)
for (r, th, n), c in zip((("smooth_1.5", 1.5, "Smooth 1.5"), ("smooth_10.0", 10., "Smooth 10"), ("kink_1.0", None, "Gross kink 1.0")), C):
    e = [D["copycat"]["variance_cap_expected_return"][f"{r}_N{q}"] for q in Ns]; z = [D["copycat"]["variance_cap_realised_return"][f"{r}_N{q}"]["median_var"] for q in Ns]
    a.plot(g, 1 + (g / (th + g / 2)) ** 2 / 4 if th else np.ones_like(g), color=c, lw=1, ls="--")
    a.plot(Ns, [o["median_var"] for o in e], "o", color=c, ms=5, label=n); a.plot(Ns, z, "x", color=c, ms=5)
a.axhline(1.5, color=SUB, lw=.8); a.text(1, 1.52, "ceiling 1.50", fontsize=7, color=SUB)
a.plot([], [], "x", color=SUB, label="same, learning from\nrealised returns"); a.set_xscale("log"); a.set_xticks(Ns, Ns); a.minorticks_off(); a.set_ylim(.9, 2.9); a.set_xlabel("Copycats N"); a.set_ylabel("Median Var(x)")
a.text(50, 2.85, "kink, realised:\n5.0 (N=20), 24.9 (N=50)\noff scale", fontsize=6.5, ha="right", va="top", color=SUB)
a.set_title("(d) Copycat-N: points simulated, dashed closed form"); a.legend(frameon=False, fontsize=7, loc="upper left")
fig.savefig(sys.argv[1])
