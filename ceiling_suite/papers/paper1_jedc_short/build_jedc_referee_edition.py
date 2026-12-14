"""Build the trimmed JEDC Referee Edition (~62% shorter than the 268-page bundle)
with 1-to-1 preserved original section numbers (S7, S8, S9, S10, S14, S16, S17, S24, S25)
so every cross-reference from the Main Paper matches identically, and archive raw
historical audits, Lean declaration dumps, and verbose empirical logs into
archive/paper1_legacy_appendices/.

Run after build_short.py:
    python ceiling_suite/papers/paper1_jedc_short/build_jedc_referee_edition.py
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

import pypdf

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DELIVERED = ROOT / "pdf_delivered"
ARCHIVE = ROOT / "archive" / "paper1_legacy_appendices"

# Core proof & companion sections retained in the JEDC Referee Supplement,
# paired with their exact original section numbers from the full Online Supplement.
KEEP_SECTIONS = {
    "app:proofs": 7,            # S7: Core proofs of Main Theorems 4.1-7.5
    "app:eqinv": 8,             # S8: Dealer equilibrium proofs
    "app:strategic": 9,         # S9: Minimax & strategic proofs
    "app:questions": 10,        # S10: Parametric vs nonparametric linear questions
    "app:revisiondecision": 14, # S14: Intervention loss & two-class fee construction
    "sec:eqcut": 16,            # S16: Uniform cut & pilot in equilibrium
    "sec:exactrate": 17,        # S17: Exact harmonic-measure rate & Lemma A / Lemma B
    "sec:t1_t3_companion": 24,  # S24: T1 witnesses, T2 6-regime global frontier, T3 relaxations
}

ARCHIVE_GROUPS = {
    "narrative_restatements_S1_S6.tex": ("sec:model", "sec:suff", "sec:equilibrium", "sec:cost", "sec:supervision", "sec:scope"),
    "empirical_logs_and_dumps_S12_S15_S18_S23.tex": ("sec:injection", "app:barrier", "sec:p1t", "sec:evidence"),
    "secondary_extensions_S11_S13_S20_S22.tex": ("app:dynamic", "app:univirr", "app:instruments", "app:passiveincidence", "sec:responses"),
    "lean_declaration_tables_S19.tex": ("app:verification",),
}

CONCISE_ROADMAP_BODY = r"""
\noindent\textbf{Guide to this Concise Referee Online Supplement.}
To keep the referee package focused on verifying the main results, this supplement retains the core proofs and companion theory sections under their exact original section numbers so that every cross-reference from the main paper matches 1-to-1:
\begin{itemize}
  \item \textbf{Sections~S7--S10, S14, S16--S17:} Proofs of Main Theorems~4.1--7.5 and Proposition~7.6, dealer-equilibrium derivations, minimax and strategic-trader bounds, linear-question classification, and the harmonic-measure exact rate (Lemmas~A and~B).
  \item \textbf{Section~S24:} Self-contained statements, explicit rational witnesses, and proofs for the analytic non-vacuity of Main Theorems~7.3(iii) and~7.5(iv) (Results~S24.1--S24.2), the six-regime global minimax frontier and fold-impossibility boundary (Result~S24.3), and five priority economic relaxations (Result~S24.4).
  \item \textbf{Section~S25:} Concise empirical calibration note and replication-archive index.
\end{itemize}
Extended narrative restatements (Sections~S1--S6), verbose empirical and post hoc logs (Sections~S12, S15, S18, S23), secondary extensions (Sections~S11, S13, S20--S22), raw Lean~4 declaration tables (Section~S19), and the full Technical Appendix (Sections~T1--T21) are preserved verbatim in the replication archive (\texttt{archive/paper1\_legacy\_appendices/} and the full working-paper bundle).
"""

CONCISE_EMPIRICAL_AND_ARCHIVE_SECTION = r"""
\setcounter{section}{24}
\section{Concise empirical illustration note and replication archive index}\label{sec:referee_archive_index}

To keep the referee supplement focused on the proofs of the main results, raw historical empirical logs, post hoc sensitivity tables, and full Lean~4 declaration tables have been moved to the replication archive (\texttt{archive/paper1\_legacy\_appendices/} and the full working-paper bundle). In brief:
\begin{itemize}
  \item \emph{Illustrative market-data calibration (Main Section~8.3):} Taiwan Stock Exchange daily institutional flows (2013--2016) use a trailing-60-day-demeaned price proxy and reject common price impact; the registered 2019--2023 holdout has approximately $10\%$ power and does not establish causal feedback direction; the on-chain GMX~v2 leverage-cap description is unregistered, nonrandom, address-level (not beneficial owners), and fails pre-trend checks. All market-data exercises are diagnostic illustrations rather than causal tests of the theorems.
  \item \emph{Archived technical and verification material:} Extended narrative restatements (S1--S6), full empirical logs and tables (S12, S15, S18, S23, T6, T13, T18, T20), secondary extensions (S11, S13, S20--S22, T1--T4, T7--T9, T14--T17, T19, T21), and the 43-page raw Lean~4 declaration and audit tables (S19, T5, T10--T12) are preserved verbatim in the replication archive.
\end{itemize}
"""


def split_sections(tex: str):
    bib_pos = tex.index(r"\pdfbookmark[1]{References}{supprefs}\begin{thebibliography}")
    body_all = tex[:bib_pos]
    bib_and_end = tex[bib_pos:]
    matches = list(re.finditer(r"\\section\*?\{[^}]+\}", body_all))
    assert matches, "No sections found"
    front = body_all[: matches[0].start()]
    sections = []
    for i, m in enumerate(matches):
        chunk = body_all[m.start() : (matches[i + 1].start() if i + 1 < len(matches) else len(body_all))]
        lm = re.search(r"\\label\{([^}]+)\}", chunk[:300])
        lab = lm.group(1) if lm else f"unlabeled_{i}"
        sections.append((lab, chunk))
    return front, sections, bib_and_end


def build_referee_tex(anon: bool) -> tuple[str, dict[str, str]]:
    src_stem = "Paper1_JEDC_online_supplement_anon" if anon else "Paper1_JEDC_online_supplement"
    tex = (HERE / f"{src_stem}.tex").read_text()
    front, sections, bib_and_end = split_sections(tex)

    kept_chunks = []
    archived_by_label = {}
    for lab, chunk in sections:
        if lab in KEEP_SECTIONS:
            orig_num = KEEP_SECTIONS[lab]
            kept_chunks.append(f"\\setcounter{{section}}{{{orig_num - 1}}}\n" + chunk)
        else:
            archived_by_label[lab] = chunk

    # Replace stale front-matter roadmap (everything after \end{center} up to first \section)
    end_center = front.index(r"\end{center}") + len(r"\end{center}")
    front_header = front[:end_center].replace(
        "Online Supplement",
        "Concise Referee Online Supplement",
        2,
    )
    front_out = front_header + "\n\n" + CONCISE_ROADMAP_BODY + "\n\\newpage\n"

    archived_labels = set(re.findall(r"\\label\{([^}]+)\}", front[end_center:]))
    for chunk in archived_by_label.values():
        archived_labels.update(re.findall(r"\\label\{([^}]+)\}", chunk))
    kept_body = "\n".join(kept_chunks) + "\n" + CONCISE_EMPIRICAL_AND_ARCHIVE_SECTION
    defined_kept = set(re.findall(r"\\label\{([^}]+)\}", kept_body))
    archived_only = archived_labels - defined_kept

    full_supp_aux_stem = "Paper1_JEDC_online_supplement_anon" if anon else "Paper1_JEDC_online_supplement"
    front_out = front_out.replace(
        r"\begin{document}",
        f"\\externaldocument[ARCH-]{{{full_supp_aux_stem}}}\n\\begin{{document}}",
        1,
    )
    for lab in sorted(archived_only, key=len, reverse=True):
        for cmd in ("ref", "eqref"):
            front_out = front_out.replace(f"\\{cmd}{{{lab}}}", f"\\{cmd}{{ARCH-{lab}}}")
            kept_body = kept_body.replace(f"\\{cmd}{{{lab}}}", f"\\{cmd}{{ARCH-{lab}}}")

    out_tex = front_out + kept_body + "\n" + bib_and_end
    return out_tex, archived_by_label


def build_referee_main_tex(anon: bool) -> str:
    src_stem = "Paper1_JEDC_main_anon" if anon else "Paper1_JEDC_main"
    tex = (HERE / f"{src_stem}.tex").read_text()
    old_note = (
        r"\noindent\textbf{Online Supplement:} Items numbered S are in the Online Supplement (proofs and companion theory); items numbered T are in the Technical Appendix, which follows the supplement here. Lean~4 formalizations check formal versions of most parts of the main theorems for finite populations, probability bounds included (Table~\ref{S-tab:claims}). Replication files are available to the editor and referees on request."
        if anon
        else r"\noindent\textbf{Online Supplement:} Items numbered S are in the Online Supplement (proofs and companion theory); items numbered T are in the Technical Appendix (bound after the supplement in the working-paper PDF). Lean~4 formalizations check formal versions of most parts of the main theorems for finite populations, probability bounds included (Table~\ref{S-tab:claims}). Replication files are in the authors' public repository (Data availability)."
    )
    new_note = (
        r"\noindent\textbf{Concise Referee Package:} Core proof sections S7--S10, S14, S16--S17, and companion sections S24--S25 follow immediately in the Concise Referee Online Supplement under exact 1-to-1 numbering; archived S-sections and Technical Appendix items numbered T are preserved in the replication archive"
        + (" (available to the editor and referees on request)." if anon else r" (\texttt{archive/paper1\_legacy\_appendices/} and the full working-paper bundle).")
        + r" Lean~4 checks finite-population formal versions of the main theorems (Table~\ref{S-tab:claims})."
    )
    if tex.count(old_note) != 1:
        raise SystemExit(f"build_referee_main_tex(anon={anon}): Online Supplement note mismatch")
    return tex.replace(old_note, new_note, 1)


def compile_pdflatex(stem: str) -> None:
    pdflatex = shutil.which("pdflatex")
    assert pdflatex, "pdflatex not found on PATH"
    for _ in range(3):
        res = subprocess.run(
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
            cwd=HERE,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print((res.stdout + "\n" + res.stderr)[-4000:])
            raise SystemExit(f"pdflatex failed on {stem}.tex")
    log = (HERE / f"{stem}.log").read_text(errors="replace")
    undef = re.findall(r"(Reference|Citation) .* undefined", log)
    if undef:
        print(f"WARNING undefined in {stem}.log:", undef[:10])
        raise SystemExit(f"Undefined references/citations in {stem}.log")


def export_archive(archived_by_label: dict[str, str]) -> None:
    ARCHIVE.mkdir(parents=True, exist_ok=True)
    for fname, labs in ARCHIVE_GROUPS.items():
        parts = [f"% Archived from Paper1_JEDC_online_supplement.tex ({', '.join(labs)})\n"]
        for lab in labs:
            if lab in archived_by_label:
                parts.append(archived_by_label[lab])
        (ARCHIVE / fname).write_text("\n".join(parts))
    shutil.copy2(HERE / "Paper1_Technical_Appendix.tex", ARCHIVE / "Paper1_Technical_Appendix_full_archive.tex")
    (ARCHIVE / "README.md").write_text(
        "# Archived Legacy Appendices, Raw Audit Tables, and Empirical Logs\n\n"
        "To reduce the JEDC referee submission from 268 pages to a focused ~100-page package\n"
        "while preserving 1-to-1 section numbering (S7–S10, S14, S16–S17, S24–S25) with the Main Paper,\n"
        "the following non-essential sections are archived here:\n\n"
        "| Archive File | Contents |\n"
        "|---|---|\n"
        "| `narrative_restatements_S1_S6.tex` | Extended narrative restatements of main-text sections (S1–S6) |\n"
        "| `empirical_logs_and_dumps_S12_S15_S18_S23.tex` | Verbose Taiwan, holdout, and market-evidence logs (S12, S15, S18, S23) |\n"
        "| `secondary_extensions_S11_S13_S20_S22.tex` | Secondary extensions outside the core theorem chain (S11, S13, S20–S22) |\n"
        "| `lean_declaration_tables_S19.tex` | Raw Lean 4 declaration tables (S19) |\n"
        "| `Paper1_Technical_Appendix_full_archive.tex` | Full Technical Appendix T1–T21 (including 43p Lean audit tables T5/T10–T12 and 17p empirical/GMX dumps T6/T13/T18/T20) |\n\n"
        "All archived sections remain fully reproducible in the full working-paper bundle (`pdf_delivered/Paper1_SSRN.pdf`).\n"
    )


def main() -> None:
    sys.path.insert(0, str(HERE))
    import build_short  # noqa: E402
    import decision_revision  # noqa: E402
    import authors_1211  # noqa: E402

    named_main_tex = build_referee_main_tex(anon=False)
    anon_main_tex = build_referee_main_tex(anon=True)
    named_main_stem = "Paper1_JEDC_main_referee"
    anon_main_stem = "Paper1_JEDC_main_referee_anon"
    (HERE / f"{named_main_stem}.tex").write_text(named_main_tex)
    (HERE / f"{anon_main_stem}.tex").write_text(anon_main_tex)

    named_tex, archived_named = build_referee_tex(anon=False)
    anon_tex, _ = build_referee_tex(anon=True)
    export_archive(archived_named)

    named_stem = "Paper1_JEDC_referee_supplement"
    anon_stem = "Paper1_JEDC_referee_supplement_anon"
    (HERE / f"{named_stem}.tex").write_text(named_tex)
    (HERE / f"{anon_stem}.tex").write_text(anon_tex)

    compile_pdflatex(named_main_stem)
    compile_pdflatex(anon_main_stem)
    compile_pdflatex(named_stem)
    compile_pdflatex(anon_stem)

    # Verify exact 1-to-1 section numbering in .aux matches Main Paper references!
    for stem in (named_stem, anon_stem):
        aux = (HERE / f"{stem}.aux").read_text()
        for lab, expected_num in KEEP_SECTIONS.items():
            m = re.search(rf"\\newlabel\{{{re.escape(lab)}\}}\{{\{{([^}}]*)\}}", aux)
            assert m and m.group(1) == f"S{expected_num}", f"{stem}: {lab} got {m.group(1) if m else None}, expected S{expected_num}"

    shutil.copy2(HERE / f"{named_stem}.pdf", DELIVERED / f"{named_stem}.pdf")
    build_short.strip_external_links(DELIVERED / f"{named_stem}.pdf")

    anon_bundle = HERE / "Paper1_JEDC_anonymous_referee_submission.pdf"
    build_short.join_review_pdfs(
        f"{anon_main_stem}.pdf",
        f"{anon_stem}.pdf",
        anon_bundle,
        {"/Title": decision_revision.TITLE, "/Author": ""},
        lenient=True,
    )
    shutil.copy2(anon_bundle, DELIVERED / anon_bundle.name)

    named_bundle = HERE / "Paper1_JEDC_main_and_referee_supplement.pdf"
    build_short.join_review_pdfs(
        f"{named_main_stem}.pdf",
        f"{named_stem}.pdf",
        named_bundle,
        {
            "/Title": decision_revision.TITLE,
            "/Author": authors_1211.PDF_AUTHOR,
            "/Subject": "Main text and Concise Referee Online Supplement",
        },
        lenient=True,
    )
    shutil.copy2(named_bundle, DELIVERED / named_bundle.name)

    r_main = pypdf.PdfReader(str(HERE / f"{named_main_stem}.pdf"))
    r_ref = pypdf.PdfReader(str(DELIVERED / f"{named_stem}.pdf"))
    r_anon = pypdf.PdfReader(str(DELIVERED / anon_bundle.name))
    r_full = pypdf.PdfReader(str(DELIVERED / "Paper1_SSRN.pdf"))

    anon_text = "\n".join((p.extract_text() or "") for p in r_anon.pages)
    assert "??" not in anon_text, "Found '??' in anonymous referee bundle!"
    assert "two interior atoms" not in anon_text, "Stale 'two interior atoms' typo still present!"
    leaks = re.findall(r"niroula|pratik|prashant|khatiwada|sujan|mnsu|fianince|minnesota|tribhuvan|github\.com", anon_text, re.I)
    assert not leaks, f"Anonymity leak in referee bundle: {set(leaks)}"
    assert (r_anon.metadata or {}).get("/Author", "") == "", "Non-empty Author metadata in anonymous referee bundle!"

    pct_cut = 100.0 * (1.0 - len(r_anon.pages) / len(r_full.pages))
    print(f"Full working-paper bundle (Paper1_SSRN.pdf): {len(r_full.pages)} pages")
    print(f"Concise Referee Supplement:                  {len(r_ref.pages)} pages (1-to-1 S7-S10, S14, S16-S17, S24-S25)")
    print(f"Anonymous JEDC Referee Submission:           {len(r_anon.pages)} pages ({len(r_main.pages)} main + {len(r_anon.pages)-len(r_main.pages)} supp) -> {pct_cut:.1f}% reduction!")
    print("Section numbering 1-to-1: VERIFIED | Anonymity scan: 0 leaks | Undefined '??': 0")


if __name__ == "__main__":
    main()
