"""Write the LaTeX rows of the record-length table from finite_sample_table.json (no numbers typed by hand)."""
import json, math, sys

d = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "finite_sample_table.json"))
PER_YEAR = {"A": 390 * 252, "B": 252}


def sci(x):
    if x < 100:
        return f"${x:.1f}$"
    if x < 1000:
        return f"${round(x)}$"
    e = int(math.floor(math.log10(x)))
    m = x / 10 ** e
    if round(m, 1) >= 10:
        m, e = m / 10, e + 1
    return f"${m:.1f}\\times10^{{{e}}}$"


def yrs(x):
    if x < 10:
        return f"${x:.1f}$"
    if x < 1e5:
        return f"${round(x):,}$".replace(",", "{,}")
    return sci(x)


lines = []
for panel in ("A", "B"):
    for r in (x for x in d["rows"] if x["panel"] == panel):
        lines.append(" & ".join([
            panel, str(r["K"]), f"${r['dEta']:g}$",
            sci(r["T_nec"]), yrs(r["T_nec"] / PER_YEAR[panel]), sci(r["T_nec_closed_form"]),
            sci(r["T_suff_dec"]), sci(r["N_nec_over_sigma2"]), sci(r["N_suff_over_sigma2_dec"])]) + r"\\")
    if panel == "A":
        lines.append(r"\addlinespace")
out = "\n".join(lines)
open(sys.argv[2] if len(sys.argv) > 2 else "table_rows.tex", "w").write(out + "\n")
print(out)
