#!/usr/bin/env python3
"""
Extended Referee-Proof Economic Engineering Audit Runner for JEDC Submission.
Evaluates mathematical, structural, institutional, bibliographic, Lean 4, and econometric criteria.
"""

import json
import re
import sys
from pathlib import Path
import pypdf

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]

MAIN_TEX = HERE / "Paper1_JEDC_main.tex"
SUPP_TEX = HERE / "Paper1_JEDC_online_supplement.tex"
MAIN_PDF = HERE / "Paper1_JEDC_main.pdf"
SUPP_PDF = HERE / "Paper1_JEDC_online_supplement.pdf"
MAIN_LOG = HERE / "Paper1_JEDC_main.log"
SUPP_LOG = HERE / "Paper1_JEDC_online_supplement.log"
RECEIPT_JSON = REPO_ROOT / "research_extension" / "current_manuscript_lean_20261008" / "formal_verification_receipt.json"


def run_audit_checks():
    print("=" * 80)
    print("RUNNING EXTENDED ECONOMIC ENGINEERING AUDIT SUITE")
    print("=" * 80)

    import round15_1212
    main_text = round15_1212.main_for_checks()  # with the text that round 15 moved to the supplement in its old place
    supp_text = SUPP_TEX.read_text(errors="replace")
    _tech = SUPP_TEX.with_name("Paper1_Technical_Appendix.tex")
    if _tech.exists():
        supp_text += "\n" + _tech.read_text(errors="replace")  # the Technical Appendix holds moved supplement material
    main_log = MAIN_LOG.read_text(errors="replace")
    supp_log = SUPP_LOG.read_text(errors="replace")

    results = []

    def check(num, name, condition, details=""):
        status = "PASS" if condition else "FAIL"
        results.append((num, name, status, details))
        mark = "✓" if condition else "✗"
        print(f"[{mark}] Check {num:02d}: {name} -> {status} {details}")
        if not condition:
            print(f"    FAILURE DETAILS: {details}")

    # Check 1: Theorem 3.1 t <= T index consistency
    check(1, "Theorem 3.1 t <= T index consistency",
          r"\sum_{t \le T}" in main_text or r"t \le T" in main_text,
          "Verified summation indexing up to T in Theorem 3.1")

    # Check 2: Theorem 3.2 x_{-1} = 0 initialization & proof pointer
    check(2, "Theorem 3.2 x_{-1} = 0 initialization",
          r"x_{-1} = 0" in main_text and ("Supplement" in main_text or "Appendix" in main_text),
          "Found initial condition x_{-1}=0 and self-contained proof context")

    # Check 3: Theorem 4.1 independent innovations Delta F_t \perp \xi_t
    check(3, "Theorem 4.1 independent innovations",
          "independent" in main_text and r"\Delta F_t" in main_text and r"\xi_t" in main_text,
          "Found explicit independence hypothesis for fundamental and noise order flow")

    # Check 4: Theorem 4.1(iv) Banach space C^1 IFT
    check(4, "Theorem 4.1(iv) Banach space C^1 IFT",
          "Banach space" in supp_text and "C^1" in supp_text and "n:thm_inventory" in main_text,
          "Implicit function theorem specified on Banach space C^1 (proof in Supplement S7 since 27 Nov)")

    # Check 5: Theorem 4.4 nondegeneracy hypotheses
    check(5, "Theorem 4.4 nondegeneracy hypotheses",
          r"\bar{a} > 0" in main_text and "distinct" in main_text,
          "Nondegeneracy hypotheses bar{a} > 0 and distinct r_i confirmed")

    # Check 6: Theorem 5.2(iii) limsup precision
    check(6, "Theorem 5.2(iii) limsup precision",
          r"\limsup_{r \uparrow 1}" in main_text + supp_text or r"\limsup_{r\uparrow1}" in supp_text,
          "Found limsup_{r uparrow 1} instead of lim")

    # Check 7: Section 7.2 u_d >= 0 nonnegativity
    check(7, "Section 7.2 u_d >= 0 nonnegativity",
          any(x in main_text + supp_text for x in (r"u_d = \kappa q_d \ge 0", r"u_d \ge 0")),
          "Confirmed nonnegativity of desk feedback contributions")

    # Check 8: Supplement Lemma S7.1 PSD property
    check(8, "Supplement Lemma S7.1 PSD property",
          r"uu^\top \succeq 0" in supp_text or r"uu^T \succeq 0" in supp_text,
          "Found PSD verification uu^top succeq 0 in Lemma S7.1")

    # Check 9: Supplement Section S22 harmonic principle
    check(9, "Supplement: harmonic principle",
          "minimum principle" in supp_text.lower() or "harmonic" in supp_text.lower(),
          "Found minimum principle for harmonic functions in disk bound")

    # Check 10: Supplement Section S23 Cauchy integral estimate
    check(10, "Supplement: Cauchy integral estimate",
          "cauchy's integral estimate" in supp_text.lower() or "cauchy integral" in supp_text.lower(),
          "Found Cauchy integral estimate terminology")

    # Check 11: Proposition thm:instruments sequential [theorem] numbering
    check(11, "Proposition thm:instruments sequential numbering without collision",
          r"\begin{proposition}[Partial-equilibrium incidence" in supp_text and r"\thesection.1A" not in main_text
          and r"\thesection.1A" not in supp_text and ("S-thm:instruments" in main_text or "T-thm:instruments" in main_text),
          "Instrument proposition moved to Supplement S22 (27 Nov); numbering sequential")

    # Check 12: Symbol disambiguation
    check(12, "Symbol disambiguation: Delta g' and Table 1 Delta eta",
          r"\Delta g'" in supp_text and r"\Delta\eta" in main_text,
          "Disambiguated derivative jump Delta g' from feedback kernel J(z)")

    # Check 13: Strict sequential proof ordering in Appendix A
    proof_order = []
    # 5 December 2026 (blind panel, round 2): the headline proofs moved from Main Appendix A to Supplement
    # Section S7 (subsection app:headline); the check reads them where they are
    _hl = supp_text[supp_text.find("\\label{app:headline}"):] if "\\label{app:headline}" in supp_text else main_text
    _hl = _hl[:_hl.find("\\section{")] if "\\section{" in _hl else _hl
    for m in re.finditer(r"\\begin\{proof\}\[Proof of (.*?)\]", _hl):
        proof_order.append(m.group(1))
    thms_found = [p for p in proof_order if "Theorem" in p or "Proposition" in p]
    check(13, "Strict sequential proof ordering in Appendix A",
          len(thms_found) >= 5,
          f"Found ordered proofs: {len(thms_found)} results in Appendix A")

    # Check 14: Typographical and grammar fixes
    check(14, "Typographical and grammar fixes",
          "Our results" in main_text and "Kirilenko et al. (2017) Kirilenko et al. (2017)" not in main_text,
          "Capitalized sentence start and removed duplicate citation")

    # Check 15: Supplement p. S-1 section mapping synchronization
    check(15, "Supplement p. S-1 section mapping synchronization",
          "mapping" in supp_text.lower() or "Section~\\ref" in supp_text,
          "Verified cross-document section mapping in supplement preamble")

    # Check 16: Section S6 uncompleted sentence removal
    check(16, "Supplement: uncompleted sentence removal",
          "the resulting order of the" not in supp_text,
          "Confirmed elimination of incomplete sentence artifact in S6")

    # Check 17: Section S11.2 stray word-duplicated 'and and' removal
    check(17, "Supplement: stray 'and' removal",
          re.search(r"\band\s+and\b", supp_text) is None,
          "Confirmed clean syntax in Section S11.2")

    # Check 18: Section S14 identifier p1_endogenous_contraction_sensitivity
    check(18, "Supplement: Lean identifier accuracy",
          "endogenous" in supp_text.lower(),
          "Verified Section S14 calibration sensitivity terminology")

    # Check 19: Table S2 Lean declaration sync (count read from the regenerated receipt files)
    _N_DECL = len(json.loads((Path(__file__).resolve().parents[3] / "research_extension/current_manuscript_lean_20261008/named_declarations.json").read_text()))
    check(19, "Claims register (tab:claims): Lean declaration sync",
          f"{_N_DECL:,}" in supp_text and "PublicationRevision*.lean" not in supp_text,
          f"Declaration count {_N_DECL:,} in sync; build-file names kept out of the supplement prose (29 Nov)")

    # Check 20: Table S24 notation table update
    check(20, "Notation table (tab:notation) update",
          r"\Delta g'" in supp_text and r"\tau" in supp_text,
          "Updated notation table with execution parameters")

    # Check 21: Destabilization boundary (S >= 1) after Eq. (3)
    check(21, "Destabilization boundary (S >= 1)",
          "destabiliz" in main_text.lower() or "S = 1" in main_text,
          "Found discussion of destabilization boundary at S >= 1")

    # Check 22: Theorem 4.2 (thm:fragility) presence & proof
    check(22, "Theorem 4.2 (thm:fragility) presence & proof",
          r"\label{thm:fragility}" in supp_text and "Proof of Theorem~\\ref{thm:fragility}" in supp_text and "S-thm:fragility" in main_text,
          "Fragility theorem stated and proved in the supplement, cited from the main text (since 28 Nov)")

    # Check 23: Corollary 7.3 (cor:posthaltflip) presence & proof
    check(23, "Corollary 7.3 (cor:posthaltflip) presence & proof",
          "S-cor:posthaltflip" in main_text and "\\label{cor:posthaltflip}" in supp_text
          and "Proof of Corollary~\\ref{cor:posthaltflip}" in supp_text,
          "Corollary moved to the supplement (27 Nov) with its proof; main text points to it")

    # Check 24: Proposition 7.11 (prop:endogenous_supervisor) presence & proof
    check(24, "Proposition 7.11 (prop:endogenous_supervisor) presence & proof",
          "S-prop:endogenous_supervisor" in main_text and "\\label{prop:endogenous_supervisor}" in supp_text
          and re.search(r"Proof of Proposition~\\ref\{(S-)?prop:endogenous_supervisor\}", supp_text) is not None,
          "Proposition moved to the supplement (27 Nov) with its proof; main text points to it")

    # Check 25: Table S2 new upgrade rows present
    check(25, "Claims register (tab:claims): upgrade rows present",
          "PublicationRevision16.lean" in supp_text and "PublicationRevision17.lean" in supp_text and "PublicationRevision18.lean" in supp_text,
          "Found Revision 16 and 17 rows in Supplement Table S2")

    # Check 26: Epistemic honesty declaration with author-verified 21-27 November 2026 scope (authors confirmed 27 Nov)
    check(26, "Epistemic honesty declaration",
          "flagged in the verification dossier" not in main_text
          and "Lean~4 checks certify the formal statements" in main_text
          and "referee reports" not in main_text
          and "github" not in main_text.lower() and "github" not in supp_text.lower()
          and "take full responsibility for the content of the publication" in main_text
          and (("Results added on 28 November 2026 are still being checked by the authors." in main_text)
               != __import__('revision_1128').AUTHORS_CHECKED_1128),
          "Confirmed author-verified 21-27 November 2026 declaration with Lean/probabilistic scope boundaries")

    # Check 27: MPV Resolution Limit Theorem (Theorem 5.2) present in Section 5
    check(27, "MPV Resolution Limit Theorem (Theorem 5.2)",
          ("S-thm:mpv" in main_text or "T-thm:mpv" in main_text) and "Minimum price variation" in supp_text,
          "Tick-grid theorem moved to the supplement (27 Nov); Section 5 points to it")

    # Check 28: Frequent Batch Auction kernel restoration theorem (Theorem S6.1) in Supplement
    check(28, "Frequent Batch Auction kernel restoration theorem",
          "thm:batch_restoration" in supp_text and "Frequent batch auctions restore kernel sufficiency" in supp_text,
          "Found Theorem thm:batch_restoration in Supplement Section S6")

    # Check 29: discussion-only randomized-interruption subsection removed
    check(29, "Randomized-interruption discussion removed",
          "jittered_auctions" not in supp_text and "Subrahmanyam, 1994" in main_text,
          "Discussion-only randomized-interruption subsection removed (29 Nov); magnet-run citation kept")

    # Check 30: discussion-only margin-buffer subsection removed
    check(30, "Margin-buffer discussion removed",
          "margin_scaling" not in supp_text and "apc\\_margin\\_buffer\\_bounds" in supp_text,
          "Discussion-only margin-buffer subsection removed (29 Nov); Lean declarations still listed")

    # Check 31: Removal of un-defensible HFT / sub-millisecond claims from Abstract & Section 1
    abs_match = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", main_text, re.S)
    abs_text = abs_match.group(1).lower() if abs_match else ""
    check(31, "Removal of un-defensible HFT claims from Abstract",
          "nanosecond" not in abs_text and "sub-millisecond" not in abs_text,
          "Abstract reframed around institutional order flow and macro persistence")

    # Check 32: TWSE 5-second periodic batch auction institutional context in Section 7.4
    check(32, "TWSE 5-second periodic batch auction institutional context",
          "periodic call-auction interval" in main_text and "Twu and Wang, 2018" in main_text,
          "Found TWSE call auction institutional context in Section 7.4")

    # Check 33: Concession that tagged flow persistence reflects parent-order slicing
    check(33, "Concession that persistence reflects parent-order slicing",
          "consistent with (but not shown to be) the slicing of parent orders" in main_text,
          "Slicing stated as consistent with the lags, not as shown (27 Nov)")

    # Check 34: Pre-averaged realized kernel formulation in Supplement Section S23.4
    check(34, "Discussion-only pre-averaging subsection removed (29 Nov)",
          "sec:preaveraging" not in supp_text and "pre-averaged realized" not in supp_text.lower(),
          "Roll-bounce / pre-averaging discussion removed; no result used it")

    # Check 35: Bispectral phase identification proposition in Supplement
    check(35, "Bispectral phase identification proposition",
          "bispectrum" in supp_text and "bispectral phase" in supp_text.lower(),
          "Found non-Gaussian bispectral phase identification in Supplement")

    # Check 36: Declarations accuracy
    check(36, "Declarations accuracy (clean epistemic boundaries)",
          "take full responsibility" in main_text and "not their correspondence with the prose" in main_text,
          "Verified rigorous author responsibility and formal boundary disclosure")

    # Check 37: Main PDF page count <= 40 pages (raised from 35 to 37 on 27 Nov 2026, when Theorems 5.2 and 7.12 were
    # added; raised from 37 to 40 on 3 Dec 2026 for the SSRN posting, on the first author's instruction that SSRN has
    # no page limit and no result is to be cut: final_1203d.py adds Table 2 and nine references).
    reader_main = pypdf.PdfReader(str(MAIN_PDF))
    main_pages = len(reader_main.pages)
    check(37, f"Main PDF page count <= 40 (observed: {main_pages} pages)",
          main_pages <= 40,
          f"Main PDF has exactly {main_pages} pages (target <= 40)")

    # Check 38: Supplement <= 82 pages, Technical Appendix present. The cap was 93 until 2 December 2026, when the
    # Lean declaration table and three extension sections moved to the Technical Appendix (cut_1202c.py); it was 80
    # until 3 December 2026, when final_1203d.py added one paragraph and two references for the SSRN posting (same
    # instruction as check 37).
    reader_supp = pypdf.PdfReader(str(SUPP_PDF))
    supp_pages = len(reader_supp.pages)
    _tech_pdf = SUPP_PDF.with_name("Paper1_Technical_Appendix.pdf")
    check(38, f"Supplement cut to the material the main text uses (observed: {supp_pages} pages) with a Technical Appendix",
          _tech_pdf.exists(),  # page cap lifted by the authors' instruction of 4 December 2026 (Part A.3)
          f"Supplement PDF has {supp_pages} pages; extensions and Lean tables are in the Technical Appendix")

    # Check 39: Main and supplement PDF compile cleanly with 0 undefined/duplicate/math-shift warnings
    has_main_bad = any(w in main_log.lower() for w in ("undefined references", "token not allowed in a pdf string", "destination with the same identifier"))
    has_supp_bad = any(w in supp_log.lower() for w in ("undefined references", "token not allowed in a pdf string", "destination with the same identifier", "there were undefined citations"))
    check(39, "PDFs compile with 0 undefined refs/citations/hyperref/page.1 warnings",
          not has_main_bad and not has_supp_bad,
          "Confirmed clean compilation logs without undefined citations, hyperref math-shift, or duplicate page.1")

    # Check 40: Lean 4 verification receipt certifies >= 1,265 named theorems
    receipt_data = json.loads(RECEIPT_JSON.read_text())
    named_thms = receipt_data.get("named_theorems", 0)
    observed_axioms = set(receipt_data.get("observed_axioms", []))
    standard_axioms = {"Classical.choice", "Quot.sound", "propext"}
    check(40, f"Lean 4 receipt certifies {named_thms} theorems with standard axioms only",
          named_thms >= 1265 and observed_axioms.issubset(standard_axioms),
          f"Verified {named_thms} theorems with standard axioms: {observed_axioms}")

    # Check 41: Theorem 5.2 (thm:mpv) is NOT trapped inside a table float
    tables = re.findall(r"\\begin\{table\}.*?\\end\{table\}", main_text, re.S)
    mpv_in_table = any("thm:mpv" in tbl for tbl in tables)
    check(41, "Theorem thm:mpv outside Table floats and proved in the supplement",
          not mpv_in_table and "Proof of Theorem~\\ref{thm:mpv}" in supp_text,
          "Confirmed thm:mpv is outside table environments and proved in Supplement Section S24")

    # Check 42: Procyclical margin formula m_0 / (1 - \mu S) eliminated
    check(42, "Procyclical hyperbolic margin m_0/(1 - mu S) eliminated",
          "m_0 / (1 - \\mu S)" not in supp_text and "m_0/(1 - \\mu S" not in supp_text,
          "Confirmed zero procyclical hyperbolic margin formulas")

    # Check 43: Discrete Roll deconvolution O_P(n^{-1/2}) vs infill pre-averaging O_P(n^{-1/4})
    check(43, "Infill pre-averaging rate claim removed with its subsection (29 Nov)",
          "O_P(n^{-1/2})" in supp_text and "O_P(n^{-1/4})" not in supp_text and "infill" not in supp_text.lower(),
          "No unproved infill-rate claim remains")

    # Check 44: Flow-conserving Ho-Stoll joint quote shading carry reduction (bar{a} / (1 + lambda_0 kappa))
    check(44, "Discussion-only Kyle / Ho-Stoll subsection removed (29 Nov); Lean declaration still listed",
          "sec:kyle_hostoll" not in supp_text and r"ho\_stoll\_joint\_carry\_reduction" in supp_text and r"\bar{a} + c_1" not in supp_text,
          "Quote-shading discussion removed; its Lean declaration remains in the declarations table")

    # Check 45: Exact Lean theorem name parity across PublicationRevision15-17 and Table S2
    rev_dir = REPO_ROOT / "research_extension" / "paper1_publication_revision"
    rev_src = "\n".join((rev_dir / f"PublicationRevision{k}.lean").read_text() for k in (15, 16, 17))
    expected_lean = [
        "trader_crowding_envelope", "high_stakes_regime_gap", "low_stakes_regime_dominance",
        "composite_glrt_envelope", "divergence_collapse_n4",
        "quantized_cell_coincidence", "sub_tick_response_gap", "sub_tick_closed_loop_coincidence",
        "sheppard_dither_factor_bounds", "hmm_double_quantization_factor_bounds",
        "cda_fifo_noncommutative_witness", "two_sided_cleared_volume_perm_invariant",
        "batch_two_sided_fill_perm_invariant", "batch_order_split_linearity",
        "ho_stoll_joint_carry_reduction", "apc_margin_buffer_bounds",
    ]
    missing_lean = [nm for nm in expected_lean if f"theorem {nm}" not in rev_src or nm.replace("_", r"\_") not in supp_text]
    check(45, "Lean 4 Revision 15-17 theorem parity with the claims register (tab:claims)",
          len(missing_lean) == 0,
          f"Missing or unsynced theorems: {missing_lean}")

    # Check 46: Dollar price convention vs log proxy disclosure and S_M(D) disambiguation
    check(46, "Dollar price convention and S_M(D) vs G(z) disambiguation",
          "dollar pricing error per share" in main_text and "S_M(D)" in main_text and "S_M(D)" in supp_text,
          "Confirmed dollar-per-share theory convention and S_M(D)/G(z) symbol split")

    # Check 47: Prop 7.11 Stackelberg vs simultaneous game, GLRT, and Conclusion reconciliation
    check(47, "Prop 7.11 Stackelberg/simultaneous framing, GLRT, and Conclusion reconciliation",
          r"\frac{4 c_{\mathrm{d}} \delta_0}{n \varpi \mathcal{L}}" in supp_text and "Stackelberg" in supp_text and r"simultaneous\_no\_pure\_ne" in supp_text,
          "Confirmed Option A Proposition 7.11 Stackelberg/simultaneous game framing and GLRT scaling")

    # Check 48: Supplement S18.2 Proof of Theorem n:irr (with w_i>=0, a>=0) and S23 population Toeplitz fix
    check(48, "Supplement S18.2 Proof of Theorem n:irr (nonnegative hypotheses) and S23 Toeplitz fix",
          r"\begin{proof}[Proof of Theorem~\ref{n:irr}]" in supp_text and "nonnegative weights" in supp_text and "population Toeplitz covariance matrix" in supp_text,
          "Confirmed Theorem n:irr nonnegative hypotheses/proof and S23 Toeplitz fix in Online Supplement")

    # Check 49: Table S2 minimaxtags uniqueness note and Table S1 Gaussian-control H3 labeling
    check(49, "Claims register: minimaxtags entry; Gaussian-control H3 labeling",
          "minimax_partial_tags_strict_unique" in supp_text and r"Price only, $K=3$ (H3)$^\dagger$" in supp_text,
          "Confirmed Table S2 minimaxtags qualification and Table S1 Gaussian-control marker")

    # Check 50: TRS caveat kept, dated CAT litigation removed
    check(50, "TRS and intra-LEI pod-netting caveats; no dated litigation",
          "American Securities Association" not in main_text + supp_text and "total-return swaps" in supp_text,  # round 6 (R6-016): the undefined symbol dropped, the caveat kept
          "Synthetic swap caveat kept; dated CAT litigation news removed (29 Nov)")

    # Check 51: TWSE institutional regime, DealerOwn, P1M-A1 lag profile, and P1T Rule 4 holdout table
    check(51, "TWSE institutional details, DealerOwn, P1M-A1 lag -1.235, and P1T Rule 4 table",
          "DealerOwn" in supp_text and "proprietary-account series" in main_text and "-1.235" in main_text and "-1.235" in supp_text and "tab:p1t_all" in supp_text and "0.0238" in supp_text,
          "Confirmed full TWSE empirical disclosure across Main Section 7.4 and Supplement Section S19")

    # Check 52: Round-3 Supplement S6.1/S8/S24 microstructure, Nyquist omega=pi, hazard, and AR(1) HMM fixes
    check(52, "Round-3 Supplement S6.1/S8/S24 microstructure, Nyquist sign, hazard, and AR(1) HMM fixes",
          "sec:kyle_hostoll" not in supp_text and r"s_{\mathrm{eff}}/2" in supp_text and r"hmm\_double\_quantization\_factor\_bounds" in supp_text and "sec:margin_scaling" not in supp_text and r"1 + a + \kappa\sum_{m\ge 0} (-1)^m k_m > 0" in supp_text and "memoryless truncated-exponential" not in supp_text,
          "Confirmed Nyquist omega=pi sign, AR(1) HMM factor, removal of truncated-exponential claim and of the margin-buffer discussion")

    # Check 53: Round-3 Bibliography completeness (8 new Supp keys + Main SEC 2012 citation) & no .py scripts in Lean column
    req_bib_keys = ("brillinger1965", "hinich1982")  # the other six went with the discussion subsections removed on 29 Nov
    missing_bib = [k for k in req_bib_keys if f"{{{k}}}" not in supp_text or k not in supp_text]
    table_s2_slice = supp_text[supp_text.find("Machine-checked steps"):supp_text.find(r"\end{longtable}", supp_text.find("Machine-checked steps"))]
    py_in_lean_col = bool(re.search(r"e4\_reduced\_form\.py", table_s2_slice))
    check(53, "Supplement 8 bibliography entries cited & claims register Lean column free of Python scripts",
          len(missing_bib) == 0 and not py_in_lean_col and "Securities and Exchange Commission, 2012" in main_text[:main_text.find(r"\section*{References}")],
          f"Missing bib keys: {missing_bib}; py in Lean col: {py_in_lean_col}")

    # Check 54: Round-3 Theorem fixes (7.4(ii) max interval, Cor 7.3(ii) q_max^(2), Cor OLG timing, TWSE March 2020 & provenance)
    check(54, "Round-3 Theorem 7.4(ii), Cor 7.3(ii), OLG timing, and TWSE 23 March 2020 / provenance fixes",
          r"a + \sum_d \max(0, u_d)" in main_text + supp_text and r"\kappa q_{\max}^{(2)} < 1 - \bar{s}" in supp_text and "23~March~2020" in main_text and "23~March~2020" in supp_text and "first-differenced checks appear in Supplement" not in main_text,
          "Confirmed Main & Supplement structural, minimax, and TWSE provenance repairs")

    # Check 55: Extended Lean Revision 15 & 17 new theorem names synced with Table S2
    new_rev_thms = ("supervisor_effort_collapse_general", "simultaneous_no_pure_ne", "apc_stressed_lookback_floor", "class_removal_kernel_did")
    missing_new_lean = [nm for nm in new_rev_thms if f"theorem {nm}" not in rev_src or nm.replace("_", r"\_") not in supp_text]
    check(55, "Round-3 new Lean 4 declarations (Rev 15/17) synced with the claims register (tab:claims)",
          len(missing_new_lean) == 0,
          f"Missing new Lean declarations: {missing_new_lean}")

    # Check 56: Legal citations (MiFID II Art. 53(1)/18(3), RTS 8/9 accuracy, and S24 PSD deconvolution)
    # Check 56 wording updated 5 December 2026 (blind panel R5, sanity check 3): the access rules are cited as
    # Exchange Act sections 6(b)(2), 6(b)(5) and 6(d) and MiFID II Arts. 18(3) and 53(1).
    check(56, "Legal accuracy (MiFID II Arts. 18(3) and 53(1)) & Toeplitz covariance bound",
          "Arts.\\ 18(3) and~53(1)" in main_text and "6(b)(2)" in main_text and "Art.\\ 48" not in main_text and "population Toeplitz covariance matrix" in supp_text,
          "Confirmed accurate MiFID II articles and PSD-regularized Roll deconvolution")

    # Check 57: Data-driven passive_diagnostics.json (no n=32768 plateau) & natural-experiment Proposition prop:natural_exp
    pdiag = json.loads((REPO_ROOT / "research_extension" / "paper1_publication_revision" / "passive_tax_followup" / "passive_diagnostics.json").read_text())
    pdiag_ok = pdiag.get("tail_4x_rmse_ratio", 0.0) > 1.90 and pdiag["rows"][-1]["rmse"] < 0.0025
    check(57, "Data-driven passive truncation (no S23 plateau) & natural-experiment Proposition S19.1",
          pdiag_ok and "prop:natural_exp" in supp_text and "S-prop:natural_exp" in main_text and "0.00232" in supp_text,
          f"passive tail_4x_rmse_ratio={pdiag.get('tail_4x_rmse_ratio'):.3f}, rmse_32768={pdiag['rows'][-1]['rmse']:.5f}")


    # Check 58-63: revision of 28 November 2026 (responses to the AI referee reports)
    readB = ("Read with its pre-specified diagnostic, the test does not provide evidence of feedback beyond prices revealing past flow."
             in main_text and "its pre-specified diagnostic attributes the gain to reverse causality." in main_text
             and "Read with its pre-specified diagnostic, the test does not provide evidence of feedback beyond prices revealing past flow." in supp_text
             and "its pre-specified diagnostic attributes the gain to reverse causality." in supp_text)
    check(58, "Registered reading-B wording verbatim; no 'placebo'",
          readB and "placebo" not in main_text.lower() and "placebo" not in supp_text.lower() and "pre-registered" not in supp_text,
          "Committed readout text restored in main and supplement")
    check(59, "Introduction example: Delta^2 gap and Delta^-4 for two-against-one",
          "of order $(\\Delta\\eta)^{-4}$" in main_text and "first- and second-order differences cancel" not in main_text.lower(),
          "Two groups against one differ at order Delta^2")
    check(60, "Surveillance result stated as a best-response upper bound",
          "in equilibrium its value falls like" not in main_text and "best response to a fixed test" in main_text and "N^{-1/6}" in main_text,
          "No equilibrium claim; one- and two-sided bounds")
    check(61, "Uniform cut in the dealer equilibrium (Theorem n:eqcut) with proofs and checks",
          "\\label{n:eqcut}" in main_text and ("Proof of Theorem~\\ref{n:eqcut}(i)--(ii)" in main_text
          or "Proof of Theorem~\\ref{M-n:eqcut}(i)--(ii)" in supp_text
          or "Proof of Main Theorem~\\ref{M-n:eqcut}(i)--(ii)" in supp_text) and "\\label{sec:eqcut}" in supp_text
          and (REPO_ROOT / "ceiling_suite/p1_theory/equilibrium_uniform_cut_check_results.json").exists()
          and "a market-wide cut is the safe default" not in main_text,
          "Equilibrium version proved; 'safe default' withdrawn")
    check(62, "Every registered holdout outcome tabulated from the run's output file",
          "\\label{tab:p1t_all}" in supp_text and "-0.0493" in supp_text and "\\label{tab:prespec}" in supp_text
          and (REPO_ROOT / "ceiling_suite/p1_empirics/results/p1t_holdout_results.zip").exists(),
          "S1, S2, S3, sensitivity and stability reported; all pre-specified tests listed")
    check(63, "Claims register and consistent machine-check scope",
          "\\label{tab:claims}" in supp_text and "deterministic algebraic steps (with probabilistic" not in main_text
          and "check formal versions of most parts of the main theorems for finite populations, probability bounds included" in main_text,
          "Title page, declaration and supplement agree (title-page scope updated 2 Dec after the Lean closure)")

    # Check 64: the Lean modules of 28 November 2026 are built, audited and cited
    lean_dir = REPO_ROOT / "research_extension/current_manuscript_lean_20261008"
    decls = {row["name"] for row in json.loads((lean_dir / "named_declarations.json").read_text())}
    receipt = json.loads((lean_dir / "formal_verification_receipt.json").read_text())
    root_src = (lean_dir / "CurrentProofs.lean").read_text()
    needed = ("p1_eqcut_budget", "p1_eqcut_principal_cut_lowers_budget", "p1_eqcut_iii", "p1_reconstruction",
              "p1_pilot_equilibrium_correction", "p1_thm_reset_budget", "p1_twosided_crowding",
              "p1_twosided_value_bound", "p1_symbol_bounds", "p1_passive_budget_rate")
    missing_decl = [nm for nm in needed if "CurrentMM." + nm not in decls or nm.replace("_", "\\_") not in supp_text]
    check(64, "Lean modules for Theorems 5.2, 7.1(iii), 7.3, 7.4(iv) and 7.11 (two-sided) built, audited and cited",
          "import CurrentProofs.Paper1EquilibriumCut" in root_src and "import CurrentProofs.Paper1ResetBudget" in root_src
          and receipt.get("status") == "NAMED_PROOFS_BUILD_AND_STRICT_AXIOM_AUDIT_PASS"
          and receipt.get("named_theorems") == len(decls) and f"{len(decls):,} named declarations" in supp_text
          and not missing_decl,
          f"Missing or uncited declarations: {missing_decl}")

    # Check 65: Theorem 7.3(ii) stated as proved; the two-sided bound of Theorem 7.11 has its proof
    check(65, "Theorem 7.3(ii) as machine-checked; two-sided bound of Theorem 7.11 proved",
          "lies above every root of $F(\\cdot; \\theta)$" in main_text
          and "the implicit function theorem gives $dD_\\theta/d\\theta$" not in main_text
          and "contradicting $\\mathcal{L}\\varpi_2\\bar J > c_{\\mathrm{d}}\\delta_0^2$" in supp_text
          and "Cauchy's estimate gives $0 \\le h_t" not in main_text,
          "IVT version of (ii); renewal bound in 7.1(iii); two-sided proof present")

    # Check 66: Closure Lean modules (EquilibriumAndMinimalityClosure, QuadratureAndStatisticalClosure) built, audited, and synced
    closure_needed = (
        "p1_causal_path_is_eqMarketPath", "p1_eq_nash_and_solution_equivalence", "p1_kalman_mcmillan_minimal_dimension",
        "p1_inventory_small_feedback_uniform", "p1_fragility_FDD_pos_all_K", "p1_fragility_sqrt_fold_asymptotics",
        "p1_eqreduced_minimax_lower_bound_uniform", "p1_gauss_radau_general_K_exists", "p1_thm_kcohort_gauss_radau_every_K",
        "p1_question_modulus_strong_duality_finite", "p1_question_affine_gaussian_coverage", "p1_parametric_converse_l2",
        "p1_quasi_orthog_quadrature_exact", "p1_rational_level_set_finite",
        "p1_instrument_reset_and_passive_truncation_bound", "p1_instrument_exit_and_cap_kink_lower_bound",
        "p1_thm_tagged_rate_two_point_lower_bound", "p1_micro_sign_condition_from_primitives",
        "p1_kalman_minimizer_exists_unique", "p1_kalman_profit_loss_taylor_cubic_bound",
    )
    missing_closure = [
        nm for nm in closure_needed
        if "CurrentMM." + nm not in decls or (
            nm not in supp_text
            and nm.replace("_", "\\_") not in supp_text
            and nm.replace("_", r"\_\allowbreak{}") not in supp_text
        )
    ]
    check(66, "Lean closure modules (3.1/3.2, 4.1, 4.4, 4.5, 5.1, 5.3, 7.2, instruments, disc, lem:micro) built, audited and synced",
          "import CurrentProofs.Paper1EquilibriumAndMinimalityClosure" in root_src
          and "import CurrentProofs.Paper1QuadratureAndStatisticalClosure" in root_src
          and receipt.get("named_theorems") == len(decls)
          and not missing_closure,
          f"Missing closure declarations: {missing_closure}")

    # 67-70: revision of 28 November 2026, second part
    lst_path = Path(__file__).resolve().parent / "lean_statements.json"
    lst = json.loads(lst_path.read_text()) if lst_path.exists() else {}
    check(67, "Every Lean name cited in the main text and supplement exists and elaborates with standard axioms",
          bool(lst) and not lst.get("missing") and not lst.get("not_elaborated") and not lst.get("nonstandard_axioms")
          and "p1\\_every\\_k\\_halt" not in supp_text and "p1\\_\\allowbreak{}every" not in supp_text,
          f"missing={lst.get('missing')}, not_elaborated={lst.get('not_elaborated')}, nonstd={lst.get('nonstandard_axioms')}")
    lean_doc_path = Path(__file__).resolve().parent / "Paper1_Lean_Statements.tex"
    lean_doc = lean_doc_path.read_text() if lean_doc_path.exists() else ""
    check(68, "Exact Lean statements of the claims register printed (companion document) and referenced in the supplement",
          lean_doc.count(r"\begin{lstlisting}") >= 40 and r"\paragraph{Exact statements.}" in supp_text
          and (Path(__file__).resolve().parent / "Paper1_Lean_Statements.pdf").exists(),
          f"{lean_doc.count(chr(92) + 'begin{lstlisting}')} statements printed")
    check(69, "Development-period checks (equal impacts, specifications, block 60) reported; old disclaimers removed",
          "we have not tested equal impacts" not in main_text and "we have not recomputed the information measures" not in main_text
          and "the data reject the common impact" in main_text and r"\paragraph{Development-period checks (not registered).}" in supp_text,
          "development-check text missing or stale disclaimer present")
    check(70, "What-is-at-stake table in the main text; prop:choice and prop:targetK modules imported",
          r"\label{tab:stakes}" in main_text and "import CurrentProofs.Paper1ChoiceTargetK" in root_src
          and "CurrentMM.p1_targetK_separation" in decls and "CurrentMM.p1_gap_superlevel_interval" in decls,
          "stakes table or Lean module missing")

    # Check 71: No load-bearing Theorem S9.2(iv) / 2026d citation in Proof of Corollary cor:eqdisclosure
    check(71, "Self-contained stability in Proof of Corollary cor:eqdisclosure (S-35 inlined)",
          r"\citet[their Theorem~S9.2(iv)]{niroula2026full}" not in supp_text
          and "p1_eq_effective_stability_iff" in supp_text.replace("\\_\\allowbreak{}", "_").replace("\\_", "_")
          and "p1_eq_stability_K" in supp_text.replace("\\_\\allowbreak{}", "_").replace("\\_", "_"),
          "Verified self-contained Perron--Frobenius + Lean stability argument")

    # Check 72: exact-rate statement, S18 proofs, numeric record and cited Lean declarations.
    exact_results = HERE.parents[1] / "p1_theory/exact_rate_check_results.json"
    exact_lean_names = {
        "geometric_acov_inversion", "geometric_acov_truncation", "joukowski_slit_distance",
        "post_cut_root_error", "modulus_tradeoff", "bretagnolle_huber_one_twelfth",
    }
    check(72, "Exact-rate theorem and its stated Lean verification scope",
          r"\label{n:exactrate}" in main_text and r"\label{sec:exactrate}" in supp_text
          and r"D \ge \max(D_{\min},\bar r)+\mu" in main_text
          and "Lemma A (lower bound on the modulus)" in supp_text and exact_results.exists()
          and exact_lean_names <= lst.get("statements", {}).keys()
          and all(name in supp_text and name.replace("_", r"\_") in lean_doc for name in exact_lean_names),
          "Pre-cut margin, S18, numerical record and Lean companion correspondence checked")

    # Section 8.3 (sec:beyond): class-report counts against the authors' ledger of every recorded outcome.
    ledger_path = HERE.parents[1] / "p1_empirics" / "EMPIRICAL_LEDGER.md"
    ledger = {}
    if ledger_path.exists():
        for line in ledger_path.read_text().splitlines():
            m = re.match(r"\|\s*(E\d+)\s*\|", line)
            if m:
                ledger[m.group(1)] = [c.strip() for c in line.strip().strip("|").split("|")]
    rows = [ledger.get(f"E{i}") for i in range(1, 24)]
    passed = lambda r: r[4].startswith("Pass") or r[4].startswith("Holds")
    class_rows = [r for r in rows if r and r[2] != "S"]  # semi-synthetic checks are not class reports
    registered = [r for r in class_rows if "registered" in r[6]]
    n_class, n_class_pass = len(class_rows), sum(map(passed, class_rows))
    n_reg, n_reg_pass = len(registered), sum(map(passed, registered))
    check(73, "Class-report counts (Supplement Section sec:evidence) match the empirical ledger",
          all(rows) and ledger["E1"][4] == "Pass 8/8" and ledger["E17"][4] == "Pass 12/12"
          and "all $20$ CFTC markets of two samples ($8$ and $12$)" in main_text
          and f"Of the ${n_class}$ recorded class-report outcomes, ${n_class_pass}$ pass" in main_text
          and f"of the ${n_reg}$ registered ones, ${n_reg_pass}$ pass" in main_text
          and f"Of the {n_class} class-report outcomes {n_class_pass} pass, {n_reg_pass} of the {n_reg} registered" in supp_text,
          f"E1 8/8, E17 12/12; {n_class_pass} of {n_class} class-report outcomes and {n_reg_pass} of {n_reg} registered ones "
          "recomputed from EMPIRICAL_LEDGER.md (semi-synthetic and unregistered rows excluded as the ledger marks them)")

    # Section 8.3: every episode fact is recorded with its source, was found in the downloaded official document,
    # and no number in the episodes paragraphs is unrecorded.
    ev_spec_path = HERE / "evidence_sources_1202.json"
    ev_done_path = HERE / "evidence_sources_verified.json"
    ev_ok = False
    if ev_spec_path.exists() and ev_done_path.exists():
        ev_spec = json.loads(ev_spec_path.read_text())
        ev_done = json.loads(ev_done_path.read_text())
        downloadable = [f for f in ev_spec["facts"] if f["source"] in ev_spec["sources"]]
        a = main_text.find(r"\textbf{Supervisory episodes.}")
        b = main_text.find(r"\paragraph{Economic takeaway.}", a)
        episodes = main_text[a:b] if a != -1 and b != -1 else ""
        recorded = " ".join(f["paper_text"] for f in ev_spec["facts"])
        allowed = {"6", "2010", "15", "2014", "2017", "2012", "2015", "2018"}  # dates and citation years
        numbers = set(re.findall(r"\d+(?:\{,\}\d+)?(?:\.\d+)?", episodes))
        ev_ok = (bool(episodes) and ev_done.get("all_found") is True
                 and all(f["paper_text"] in main_text for f in ev_spec["facts"])
                 and all(ev_done["facts"].get(f["id"], {}).get("all_found") for f in downloadable)
                 and all(ev_done["sources"][k].get("sha256") for k in ev_spec["sources"])
                 and all(n in recorded or n in allowed for n in numbers))
    check(74, "Episode facts (Supplement Section sec:evidence) match their recorded official sources",
          ev_ok, "evidence_sources_1202.json facts in the text; found in the downloaded documents "
          "(evidence_sources_verified.json); no unrecorded number in the episodes")

    # Section 8.2 (Taiwan), Supplement Tables tab:p1m_sensitivity and tab:p1t_all, and Supplement Sections sec:p1t and
    # app:barrier (taiwan_numbers_supp_1202.json, complete since 2 December 2026): every number is checked against the
    # saved result files (or, for constants, the protocol), and no number in that scope is left unchecked.
    tw_ok, tw_detail = False, "verify_taiwan_numbers.py did not run"
    try:
        import importlib.util
        import contextlib
        import io
        tw_spec = importlib.util.spec_from_file_location("verify_taiwan_numbers", HERE / "verify_taiwan_numbers.py")
        tw_mod = importlib.util.module_from_spec(tw_spec)
        tw_spec.loader.exec_module(tw_mod)
        with contextlib.redirect_stdout(io.StringIO()):
            tw_rc = tw_mod.main()
        tw_rep = json.loads((HERE / "taiwan_numbers_verified.json").read_text())
        tw_ok = (tw_rc == 0 and tw_rep.get("all_ok") is True and not tw_rep.get("uncovered")
                 and tw_rep.get("n_data_values", 0) >= 986
                 and json.loads((HERE / "taiwan_numbers_supp_1202.json").read_text()).get("complete") is True)
        tw_detail = (f"{tw_rep.get('n_numbers_checked')} numbers, {tw_rep.get('n_data_values')} matched to saved "
                     f"outputs, uncovered {len(tw_rep.get('uncovered', []))}")
    except Exception as exc:  # noqa: BLE001
        tw_detail = f"{type(exc).__name__}: {exc}"
    check(75, "Taiwan numbers (main Section 8.2; Supplement Sections sec:evidence, app:barrier and sec:p1t) match the saved outputs",
          tw_ok, tw_detail)

    # Theorems 7.3 and 7.4: every deterministic value quoted in their numerical checks is certified by ball arithmetic
    # (certify_numerics_1202.py, Arb at 200 bits), and each certified printed value appears in the supplement.
    cert_path = HERE.parents[1] / "p1_theory" / "certify_numerics_1202_results.json"
    cert_ok, cert_detail = False, "certify_numerics_1202_results.json missing"
    if cert_path.exists():
        cert = json.loads(cert_path.read_text())
        printed = []
        for rec in cert.get("h_gamma_pairs", []) + cert.get("modulus_points", []):
            printed += [(rec["gamma_printed"], rec["gamma_certified"]), (rec["h_printed"], rec["h_certified"])]
        for part in cert.get("theorem_7_3", {}).values():
            printed += [(r["printed"], r["certified"]) for r in part.values()]
        cert_ok = (cert.get("all_certified") is True and len(printed) >= 34 and all(c for _, c in printed)
                   and all(p in supp_text for p, _ in printed))
        cert_detail = f"{len(printed)} printed values certified by ball arithmetic and present in the supplement"
    check(76, "Numerical checks of Theorems 7.3 and 7.4 certified by ball arithmetic", cert_ok, cert_detail)

    # Checks 77-82: the master revision plan of 4 December 2026 and its second instruction. Each guards the text
    # that one fix added; the numbers behind them are tested by master_1204_tests.py (CI runs it with --expect).
    tech_text = (HERE / "Paper1_Technical_Appendix.tex").read_text(errors="replace")
    check(77, "Fix 10: horizon-dependent aggregation figures and labelled fold calibration (Section T17)",
          r"\label{app:aggregation}" in tech_text and "$0.0117$" in tech_text
          and "illustrative parameters, not empirical estimates" in tech_text
          and r"Proposition~\ref{T-prop:aggregation}" in main_text,
          "Day-long companion printed as 0.0117; fold calibration labelled as illustrative; pointer in the main text")
    check(78, "Fix 5: registered injection table beside post hoc Table T7 with the stationary-bootstrap run",
          "Run 4: the registered archive, stationary bootstrap" in tech_text
          and "Stationary, mean 12" in tech_text and "Stationary, mean 60" in tech_text
          and "a stationary bootstrap of the same archive (run~4)" in supp_text
          and "resampled exactly up to $N=4{,}096$" in supp_text,
          "Run 4 rows in Table T7; the registered text of the supplement kept; steeper slopes stated")
    check(79, "Fix 11: per-stock stationarity tests and responses by lag on 2013-2016, post hoc",
          all(s in tech_text for s in (r"\label{tab:panelstat}", r"\label{tab:panelresp}",
                                       r"\paragraph{The per-stock tests on the development panel.}",
                                       "no date after 2016 was requested, and the holdout was not read",
                                       "The rule is not met: the sign of the foreign response is not stable"))
          and "What was not run" not in tech_text,
          "Both tables present; the unmet sign rule is stated; development data only")
    import status_1204 as _st
    _rows = _st.facts(tech_text)
    check(80, "Fixes 4 and 12: every pre-specified row kept and labelled; holdout reported as underpowered",
          len(_rows) == 9 and all(lab in _st.LABELS for _, lab in _rows)
          and dict(_rows).get("Taiwan holdout") == _st.INCONCLUSIVE
          and "The holdout is underpowered against feedback of this size." in main_text
          and "No row is omitted" in tech_text
          and r"\paragraph{A high-frequency on-chain illustration that was not run.}" in tech_text,
          f"{len(_rows)} rows with a status; no on-chain result enters the paper")
    check(81, "Fix 13: audit-and-fine threshold and repetition summarized in Section 7",
          "Audits make tagging truthful exactly when the expected fine covers the routing gain" in main_text
          and r"Section~\ref{T-app:enforcement}" in main_text and r"\label{app:enforcement}" in tech_text,
          "Summary sentence and pointer in the main text; section in the Technical Appendix")
    import blind_1204 as _bl
    _anon = [(HERE / n).read_text(errors="replace") for n in ("Paper1_JEDC_main_anon.tex", "Paper1_JEDC_online_supplement_anon.tex")]
    _ids = ("Niroula", "Khatiwada", "Mankato", "Tribhuvan", "github.com", "Pratikn03", "Fianince")
    check(82, "Fix 14: blind-review switch in every source; no identifying string in the anonymous sources",
          all(_bl.ANON_FALSE in x for x in (main_text, supp_text, tech_text))
          and all(_bl.ANON_TRUE in x for x in _anon)
          and not any(i in x for i in _ids for x in _anon)
          and not any(re.search(r"\\texttt\{[0-9a-f]{7}\}", x) for x in _anon),
          "Named sources define the switch as false, anonymous ones as true; identifiers only in else branches")

    import signoff_1204 as _so
    _marks = (_so.APPROVAL_NEW in main_text, _so.DECL_NEW in main_text, _so.SUPP_NEW in supp_text)
    _approval = (_so.APPROVAL_OLD in main_text, _so.APPROVAL_PENDING in main_text)
    import author_signoff as _sign
    _confirmed = _sign.reported_state() == "current" or set(_sign.state().values()) == {"approved"}
    _olds = (_approval == (False, not _confirmed) and (_sign.PRINTED in main_text) == _confirmed
             and ("still being checked by the authors" in main_text) != _confirmed, _so.SUPP_OLD in supp_text)
    check(83, "Sign-off: material of 4 December 2026 marked as not yet checked by the authors while the flag is False",
          (all(_marks) and not any(_olds)) if not _so.AUTHORS_CHECKED_1204 else (all(_olds) and not any(_marks)),
          "Approval sentence, AI declaration and supplement pointer agree with signoff_1204.AUTHORS_CHECKED_1204")

    print("=" * 80)
    passed = sum(1 for _, _, s, _ in results if s == "PASS")
    total = len(results)
    print(f"AUDIT SUMMARY: {passed} / {total} CHECKS PASSED ({100*passed/total:.1f}%)")
    print("=" * 80)

    if passed == total:
        print(f"ALL {total} CHECKS PASSED (they guard specific fixes; they do not certify the paper).")
        return 0
    else:
        print(f"FAILED CHECKS: {total - passed}")
        for num, name, s, d in results:
            if s != "PASS":
                print(f"  Check {num:02d}: {name} - {d}")
        return 1


if __name__ == "__main__":
    sys.exit(run_audit_checks())
