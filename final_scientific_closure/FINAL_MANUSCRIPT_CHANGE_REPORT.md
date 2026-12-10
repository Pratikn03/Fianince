# Final Manuscript Change Report (Phase 6)

**Project:** Paper 1 — *Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision*  
**Comparison:** Original Baseline (`Master_Release`, commit `dd6ce54a`) vs. Final Closure Build (`Worktree`, branch `paper1-jedc-revision-v2`)  
**Phase 6 Verdict:** `VERIFIED_PASS` (`0` LaTeX errors/warnings across all 4 named + 3 anonymous documents; `83/83` audit checks PASS).

---

## 1. Document Size & Structural Transformation Summary

| Document | Baseline (`dd6ce54a`) | Final Closure Build | Key Changes |
|:--|--:|--:|:--|
| [`Paper1_JEDC_main.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_JEDC_main.pdf) | `40 pp.` (`996` lines, abstract `259` words) | **`33 pp.` (`32` numbered pages, `977` lines, abstract `221` words)** | Concise 10-section JEDC theoretical economics presentation; Section 9 dedicated to Lean 4 verification (`Table 6`); abstract trimmed below 250-word JEDC ceiling; all 14 main theorems/propositions preserved (`FINAL_THEOREM_PRESERVATION.csv`). |
| [`Paper1_JEDC_online_supplement.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_JEDC_online_supplement.pdf) | `99 pp.` | **`100 pp.`** | Repaired two-moment construction + `S-sec:exactrate` Borel vs. finite TV scope + compact margin `1 - \eta_{\max}` + Constructive Stage 2 benchmark (`S-81`) + BTC fourth-moment diagnostic; every main theorem has an accessible full proof. |
| [`Paper1_Technical_Appendix.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_Technical_Appendix.pdf) | `88 pp.` | **`88 pp.`** | Updated `Table T4` (`tab:claims_full`) & `Table T5` (`tab:thm74audit` Row 16) with all `36` audited Theorem 7.4 declarations and real `n > 2` theorems from `PublicationRevision80.lean`; cleaned stale Rev 50 lines in `Table T6` (`tab:newlean`); added AR(2) weak-identification sensitivity diagnostic. |
| [`Paper1_SSRN.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_SSRN.pdf) | `227 pp.` | **`221 pp.`** | Bundled working paper (`33 + 100 + 88`) with full bookmark hierarchy. |
| [`Paper1_Lean_Statements.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_Lean_Statements.pdf) | `147 pp.` | **`154 pp.`** | Expanded to `321` printed elaborated Lean 4 statements including `PublicationRevision80` band/real-`n` declarations. |
| [`Paper1_JEDC_anonymous_submission.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_JEDC_anonymous_submission.pdf) | `227 pp.` | **`221 pp.`** | Double-blind build with `/Author` metadata removed and `T14.1 PASS` (`0` leaks across all 221 pages). |

---

## 2. Targeted Scientific, Mathematical, and Editorial Improvements (`jedc_revision_v2.py` & `thm74_audit_1204.py`)

1. **Theorem 7.4(ii) Population Scope & Common-Class Compatibility (`Paper1_JEDC_main.tex`, `S-sec:exactrate`, `Table T5` Row 16):**
   - Explicitly restricted `M_0` to positive weights supported on `(0, \bar r]` with primitive mass in `[W_{\min}, \bar W]`.
   - Resolved the finite-atomic vs. general-Borel total-variation contradiction (Task 1.1): when `M_0` is finitely supported, finite admissible alternatives on `(0, \bar r]` approach `M_0` within `C(\log T)^{-4}` in TV (`PublicationRevision80.main_theorem_7_4_ii_harmonic_band`); when `M_0` has a nonzero nonatomic component, finite atomic measures cannot approach `M_0` within TV `< ||M_{0,\mathrm{nonatom}}||`, so total-variation proximity holds via Borel-measure alternatives (Section `S-sec:exactrate`, `Table 6`, `Table T5`).
2. **Audit-Driven Proof Refinements in `S-sec:exactrate` (`supp_pair`, `S-78`):**
   - Replaced the naive single-moment perturbation in Supplement Section `S-sec:exactrate` with the verified two-moment (`k_0, k_1` preserving) construction: zero-atom shift bound via the **triangle inequality**, refined coefficient bound `|c_-| + |c_+| <= 5\delta/(r_+ - r_-)`, MVT simple-root preservation `F_\pm(y; 1) >= (\kappa_p/2)(y - D)` across `[D, 1]`, and explicit `4 - 7h/2 <= 4 < 5` logarithmic exponent check.
   - Added explicit compact upper margin `1 - D_\theta >= \theta A \sigma_F^2 W_{\min} =: \eta_{\max} > 0` in the proof of Theorem 7.4(iii), ensuring uniform Lemma B constants across `\mathcal{C}_{\mathrm{common}`.
3. **Constructive Stage 2 Performance Nuance & Theoretical vs. Empirical Distinction (`Sec. 7.5`, `Table 3`, `Supp S-81`):**
   - Added the reproducible Stage 2 polynomial-approximator benchmark summary under pre-specified conservative `\bar r = 0.75` (`-h/2 = -0.446` vs. Stage 1 `-0.300`), highlighting that while Stage 2 reduces worst-case Lemma-B modulus `1.67x–2.16x` and restores theoretical error slopes, **Stage 1 truncation exhibits lower typical finite-sample median error and RMSE on baseline interior economies** (`0.0019` median and `0.0028` RMSE vs. `0.0056` and `0.0083` at `T=32,000`), and fitted log-log slopes are finite-sample diagnostics rather than proofs of asymptotic optimality.
   - Explicitly recorded the 2 Lemma-B SLSQP non-convergent return nodes (`conservative_rbar`, `T = 500,000`) and pre-asymptotic returns behavior through `2e6` observations.
4. **Theorem Quantification & Theoretical Precision (`Prop. 7.6(i)`, `Sec. 2`, `Table 6`):**
   - Clarified Proposition 7.6(i) quantifier (`"At the supervisor's optimal policy (\theta^*_{\mathcal{H}}, \theta^*_{\mathcal{B}}) of part (ii), z^* \in (0, 1)"`).
   - Added `Sec. 9` (`Machine-checked verification`) summarizing Lean `v4.34.1` scope (`2,021` ClosureAudit declarations; `36` Theorem 7.4 declarations; `Table 6`) and moved minor auxiliary/historical subsections cleanly into Supplement/Technical Appendix without dropping proofs.
5. **Empirical Epistemic Framing, Negative Findings & Disclosure (`Abstract`, `Sec. 8.3`, `Declarations`):**
   - Reframed the paper as **theoretical financial economics with computational validation and empirical calibration**, removing unsupported HFT/causal phrasing from the Abstract (`221` words; `T4.2 PASS`) while explicitly preserving all negative/inconclusive empirical outcomes (`T5.1 FAIL`, `T5.2`, `T11.1` RW caveat, `T11.3 FAIL` proxy sign reversal, `T12.1 NOT RUN`, `T12.2` ~10%/~4% power, bimodal AR(2) fits, March 2020 TWSE split, `"unregistered Korea short-sale design study"`, sealed `H1/P1H` `opens=0`).
   - Standardized bibliography spacing (`pp.~`), restored in-text `Maschler, 1966` citation in `Sec. 2`, synchronized 2-author roster and MSU Mankato / Tribhuvan Univ. affiliations across `README.md`, `CITATION.cff`, and `docs/submission_package/author_contributions_credit.md` per explicit author instructions, clarified AI disclosure naming **Claude, ChatGPT, and Gemini**, and recorded author review/approval of the December 2026 revision-v2 closure edits (`L651`).
   - Visually inspected Figure 1 (`p. 1`), Table 3 (`p. 16`), Theorem 7.4 (`pp. 14–15`), Table 6 (`p. 27`), References (`pp. 31–32`), Supplement `S-78`/`S-81`, and Tech Appendix `T-18`/`T-54`/`T-80`: zero clipped tables or overflowing text.
