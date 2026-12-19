#!/usr/bin/env python3
"""Flip \\empiricalreadyfalse -> \\empiricalreadytrue in Main TeX files once Runs 1-3 outputs exist, and recompile PDFs."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REQUIRED = [
    ROOT / "tables/tab_run1_french_ftt.tex",
    ROOT / "tables/tab_run2_italian_ftt.tex",
    ROOT / "tables/tab_run3_placebos.tex",
    ROOT / "figures/fig_ftt_event_study.pdf",
    ROOT / "figures/fig_ftt_placebo_battery.pdf",
]


def main() -> None:
    missing = [str(p.relative_to(ROOT)) for p in REQUIRED if not p.exists()]
    if missing:
        print("ERROR: Missing empirical outputs. Run scripts/empirical_ftt/run_all_empirical.py first:", missing, file=sys.stderr)
        sys.exit(1)

    for tex_name in ["Paper1_Elevated_Adaptive_AI_Main.tex", "Main_v39_BLIND.tex"]:
        tex_path = ROOT / tex_name
        if not tex_path.exists():
            continue
        txt = tex_path.read_text()
        if r"\empiricalreadyfalse" in txt:
            tex_path.write_text(txt.replace(r"\empiricalreadyfalse", r"\empiricalreadytrue", 1))
            print(f"Enabled \\empiricalreadytrue in {tex_name}")
        for _ in range(3):
            subprocess.run(["pdflatex", "-interaction=nonstopmode", tex_name], cwd=str(ROOT), check=True)
        print(f"Recompiled {tex_name.replace('.tex', '.pdf')}")


if __name__ == "__main__":
    main()
