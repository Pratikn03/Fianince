# Final Lean 4 Verification Report (Phase 2)

**Project:** Paper 1 — *Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision*  
**Toolchain:** Lean `v4.34.1` (`leanprover/lean4:v4.34.1`), Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612`), `-DwarningAsError=true`  
**Phase 2 Verdict:** `VERIFIED_PASS` (zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`/`native_decide`/`implemented_by`; all audited declarations reduce solely to `[propext, Classical.choice, Quot.sound]`; all remaining correspondence differences classified into Categories `A`–`D` with zero Category `E` unresolved obligations).

---

## 1. Clean Compilation & Axiom Audit Summary

| Verification Target | Scope & Modules | Theorem / Decl. Count | Axiom Check (`#print axioms`) | Build & Warnings Status |
|:--|:--|--:|:--|:--|
| **Baseline `lean_proofs/` (`MachineMarkets`)** | `lake build && lake env lean AxiomAudit.lean` | `439` | `[propext, Classical.choice, Quot.sound]` (`0` nonstandard) | `VERIFIED_PASS` (`exit 0`) |
| **Current Manuscript Proofs (`CurrentProofs/`)** | `VERIFY_TIMEOUT=900 python3 verify_formalization.py` -> [`formal_verification_receipt.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json) | `1,454` | `[propext, Classical.choice, Quot.sound]` (`0` nonstandard) | `VERIFIED_PASS` (`exit 0`, `NAMED_PROOFS_BUILD_AND_STRICT_AXIOM_AUDIT_PASS`) |
| **Acyclic Publication Revision DAG (Revs `01`–`80` + Submodules)** | `145` DAG modules (`/tmp/proof_build_final_p2`) | All module declarations | Standard only across all audit targets | `VERIFIED_PASS` (`-DwarningAsError=true` on all except 9 historical Revs) |
| **Revision 80 Targeted Two-Moment & Real-`n` Audit** | `PublicationRevision80Axioms.lean` (`PublicationRevision80.lean`) | `13` receipts | `[propext, Classical.choice, Quot.sound]` (`0` nonstandard) | `VERIFIED_PASS` (`-DwarningAsError=true`, `exit 0`) |
| **Revisions `27`–`34` Audit** | `Revision27..34` + axiom files | Full rev modules | `[propext, Classical.choice, Quot.sound]` (`0` nonstandard) | `VERIFIED_PASS` (`-DwarningAsError=true`, `exit 0`) |
| **Theorem 7.4 Dedicated Audit** | [`PublicationRevisionTheorem74Audit.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/research_extension/paper1_publication_revision/PublicationRevisionTheorem74Audit.lean) | `36` | `[propext, Classical.choice, Quot.sound]` (`nonstandard axioms: #[]`) | `VERIFIED_PASS` (`-DwarningAsError=true`, `exit 0`) |
| **Full Closure Audit** | [`PublicationRevisionClosureAudit.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/research_extension/paper1_publication_revision/PublicationRevisionClosureAudit.lean) | `2,021` | `[propext, Classical.choice, Quot.sound]` (`nonstandard axioms: #[]`) | `VERIFIED_PASS` (`exit 0`) |
| **Comment-Stripped Forbidden-Token Scan** | All `290` `PublicationRevision*.lean` files (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`) | `0` hits | `—` | `VERIFIED_PASS` (`[]`, confirmed independently in `T3.1` and `test_jedc_audit_runner.py` Check 67) |
| **Lean Statements Companion (`Paper1_Lean_Statements.pdf`)** | [`lean_statements.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/lean_statements.py) & `lean_statements.json` | `321` printed declarations | Standard axioms only | `VERIFIED_PASS` (`exit 0`, Check 68 PASS) |

---

## 2. Priority Revision 80 Obligations Verified

1. **Theorem 7.4(ii) Common-Class & Two-Moment Repair (`PublicationRevision80.lean`):**
   - `main_theorem_7_4_ii_harmonic_band`, `main_theorem_7_4_ii_band`, `main_theorem_7_4_ii_band_unconditional`, `main_theorem_7_4_ii_band_example` all elaborate cleanly against standard axioms only (`PublicationRevisionTheorem74Audit.lean`).
   - `shift_and_balance_measure` and `effective_pair_two_moment` preserve both `k0` and `k1` identically, yielding **exact primitive-mass preservation** within `[W_min, W_max]` (`hM`, `hU`).
   - **Joint-Support Total Variation & Positivity:** `band_pair_alternatives` constructs finite subsets `TP`, `TM` inside `Uset` containing `s0.image r0`, with strictly positive weights supported in `(0, b]`, bounded genuine TV difference `<= C_tv / (log T)^4`, and halved stability margins (`InCutClassBand`).
2. **Theorem 7.4(iii) Estimator Correspondence (`PublicationRevision50.lean`, `PublicationRevision79.lean`):**
   - `error_record_exact_rate_harmonic`, `price_record_exact_rate_harmonic`, and `price_record_exact_rate_equilibrium_variance` prove attainment of `h(D_theta)/2` via non-constructive minimax-grid existence (`adaptiveCutFromErrors`, `adaptivePriceCutFromReturns`).
   - Both the Technical Appendix (`Table T5` Row 18) and `Paper1_JEDC_main.tex` explicitly state that the constructive Stage 2 polynomial estimator of Supplement `S-sec:exactrate` has a complete conventional proof and empirical reproduction (`stage2_independent_repro_audit.py`) rather than Lean formalization.
3. **Theorem S9.5 / Theorem 7.7 Real-`n > 2` Exponent Domain (`PublicationRevision80.lean`):**
   - Generalized from integer `n >= 3` (`PublicationRevision50`) to all real `n > 2` via `exists_optimal_real`, `crowding_of_optimal_real`, `recordvalue_ii_real`, `recordvalue_iii_real_strict`, and `recordvalue_iii_real_choice`, audited in `PublicationRevision80Axioms.lean` and cited in `S-tab:claims` and `T-tab:claims_full`.

---

## 3. Classification of Every Theorem 7.4 Row & Correspondence Difference (`A`–`E`)

Using the classification rubric:
- **A.** Exact correspondence.
- **B.** Lean proves a stronger statement.
- **C.** Lean proves a restricted statement.
- **D.** Conventional proof remains necessary.
- **E.** Unresolved mathematical obligation.

### 3.1 Full 21-Row Audit (`Table T5` / [`PublicationRevisionTheorem74Audit_CORRESPONDENCE.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/research_extension/paper1_publication_revision/PublicationRevisionTheorem74Audit_CORRESPONDENCE.md))

| Row | Subject | Table Verdict | Rubric Class | Justification & Residual Conventional Step |
|--:|:--|:--|:--|:--|
| `1, 4, 5, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21` (`13` rows) | Dealer primitives, budgets, weight band, return law (`sigma` band via `price_rate_equilibrium_variance`), return estimator, `InCutClassBand`, non-degenerate memories, simple root `kappa_p`, `Q'(D_theta) != 0`, **repaired Row 16 `band_pair_alternatives`**, `h > gamma`, slit harmonic uniqueness, constants dependence | **Same** (`13` rows) | **A** (with **D** on quoted classical citations inside Row 20 Kakutani & numerical FFT solver inside Row 10) | Exact hypothesis-for-hypothesis correspondence after Phase 6 update of Row 16 separating finite vs. Borel reference scope (`T3.2 PASS`). |
| `6, 7, 11, 17` (`4` rows) | Pre-cut root `a + t < f` (`6`), slope on open `(R - delta_1, 1)` (`7`), floor exponent `gamma(f)` (`11`), measurable function of `(x, Z_indep)` for any `sigma > 0` (`17`) | **Lean wider** (`4` rows) | **B** | Lean assumes slightly weaker hypotheses or proves the bound for a broader measurable/exponent class than stated in the manuscript text. |
| `2` | **Finitely supported population vs. general Borel measure on `(0, r_bar]`** *(1 of the 4 remaining differences)* | **Lean narrower** | **C** *(finitely supported `M_0`)* + **D** *(general Borel `M_0` with nonatomic mass)* | `InCutClassBand` restricts `M_0` to finite `Finset` indices. When `M_0` is finitely supported (with growing `K(T)` in lower bound `(ii)`), correspondence is exact (`A`). For general Borel `M_0` with nonatomic mass, finite TV approximation is mathematically impossible (Task 1.1); Supplement `S-sec:exactrate` supplies a full conventional Borel proof. |
| `3` | **Pathwise reduced form vs. stationary Gaussian record law** *(2 of the 4 remaining differences)* | **Lean narrower** | **C** *(starts from Gaussian Toeplitz covariance)* + **D** *(recursion-to-stationary-limit step)* | Lean proves the pathwise reduced form (Theorem 5.3(i)) and starts `7.4` from `innovationCovariance` / `observedReturnCovariance`; deriving the stationary Gaussian limit law from the open-loop/closed-loop state recursion remains a standard conventional step on paper. |
| `8` | **`theta = 0` full-cut target `a_bar`** *(3 of the 4 remaining differences)* | **Lean narrower** | **C** *(formalizes `theta > 0` & trivial `full_cut_budget` = `a`)* + **D** *(paper verification of `S^*_0 = a_bar`)* | At `theta = 0`, `D_0 = 1` and `S^*_0 = a_bar` is degenerately known; Lean checks `theta > 0` for estimation/lower bound and `full_cut_budget` by construction, with the target identity `a_bar` at `theta = 0` proved on paper. |
| `18` | **Attainment estimator in `(iii)`: grid lookup vs. constructive Stage 2** *(4 of the 4 remaining differences)* | **Other estimator** | **C** *(Lean proves existence via non-constructive grid `adaptiveCutFromErrors`/`adaptivePriceCutFromReturns`)* + **D** *(constructive Stage 2 polynomial proof + numerical reproduction)* | Both establish Theorem 7.4(iii)'s minimax exponent `h(D_theta)/2`; Lean uses non-constructive grid lookup from Lemma B existence, while Supplement `S-sec:exactrate` and `stage2_sharp_rate_benchmark.py` prove and benchmark the constructive polynomial Stage 2 algorithm. |

### 3.2 Additional Paper-Only Exclusions Audited (Supplement / Technical Appendix Section 4)
1. **Duality equality `(S15)` and non-real Lemma B (`S-sec:exactrate`):** Avoided in Lean's minimax route, proved cleanly on paper in Supplement `S-sec:exactrate` -> **Category D**.
2. **Kakutani (1944) Brownian-motion representation of `h(z)`:** Quoted heuristically only; no theorem proof uses Brownian representation (`slitHarmonicMeasure` uses deterministic conformal/Dirichlet characterization) -> **Category D** (non-essential background remark).
3. **Prose-to-Lean correspondence mapping itself (`Table T5`):** Machine-checked Lean proves formal Lean types only; prose-to-Lean match is human/AI side-by-side audited -> **Category D** (external human check tracked as `BLOCKED_EXTERNAL` in Phase 8).
4. **Unresolved mathematical obligations:** **`0` items (`Category E = empty`)**.
