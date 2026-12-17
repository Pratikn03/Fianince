---
title: "Paper 1 | Scientific closure and JEDC restructuring"
subtitle: "Repository-grounded revision blueprint · Version 2 · December 2026"
author: "Research planning and limited separate validation"
geometry: margin=0.85in
fontsize: 11pt
colorlinks: true
---

# Executive decision

Reuse the existing research infrastructure. The audited baseline is `Pratikn03/Fianince`, main, commit `dd6ce54a347fef6eb273f4e891352928515e1f7b` (December 7, 2026). The original 117-page uploaded PDF included here is historical, not the latest GitHub PDF. The revision log reports 40 main, 99 supplement and 88 technical appendix pages. Verify the current PDF lineage before editing.

The complete tree contains 9,653 tracked files, including archives and other papers. The audit structurally inspected all 22 active `p1_theory` Python scripts, selected empirical code, results, correspondence and build records; it is not a line-by-line audit or full clean rerun. The primary CI run 47750559835 passed eight jobs, while the master plan records 21 PASS, two FAIL, one NOT RUN and three other outcomes. No completion percentage is a scientific certificate.

![Recorded master revision statuses; not a measure of scientific validity.](figures/recorded_tests.pdf){width=85%}

**Goal:** a focused theory-first JEDC manuscript with complete reviewer-accessible proofs, clear economic implications, defensible empirical interpretation and exact formal scope. Work by gates only. No neural network training, no arbitrary schedule, no new code without a demonstrated gap. A negative scientific result is not a software bug.

# Phase 0 — Freeze and trace

- Record branch, SHA, working-tree status, PDF hashes, build inputs, toolchain and data manifests. Identify current named and anonymous copies; do not equate the historical PDF to current commit.
- Use `registers/CODE_INVENTORY.csv`, `GAP_REGISTER.csv`, `RESULT_REGISTER.csv` and `THEOREM_AUDIT.csv`. Expand to all theorem parts, assumptions, dependencies, figures and numerical claims. Distinguish active sources from archived duplicates.
- Read revision log, expected statuses, theorem correspondence and actual CI job outputs. Establish permissions before editing in an isolated worktree.

Gate: immutable baseline and claim register, no lost results. Unknown lineage is explicitly blocked.

# Phase 1 — Mathematical and novelty audit

## Priority 1: Theorem 7.4(ii), common parameter class

The claimed matching polynomial exponent is $T^{-h(D_\theta)/2}$ up to logarithms. The conventional lower bound fixes the effective mass and pre-cut equilibrium root. It does not explicitly preserve the primitive-weight band when the base population lies on its boundary. This is flagged in the existing correspondence audit. It is a proof obligation, not a counterexample to the theorem.

The proposed repair is described in full in `validation/THEOREM_74_REPAIR.md`. Enforce both $k_0(\nu)=k_1(\nu)=0$ using corrections at two fixed separated memories; the corrections cost $O(T^{-1/2})$ and are negligible against the desired separation for fixed $h<1$. Choose a common positive two-atom measure and rescale the original population so both alternatives match the original effective moments. The inverse measure map gives

$$M([0,\bar r])=\frac{D k_0(\widetilde M)-k_1(\widetilde M)}{D-\bar a}.$$

Exact preservation of those moments preserves primitive mass and the pre-cut root equation. Complete proof of positivity, finite support, TV, stability and all class margins is necessary. If margins are halved, state a single common comparison class explicitly; do not claim unchanged boundary membership. A finite-support lower bound cannot be extended to a general nonatomic reference measure in TV without changing the statement. Re-derive KL, separation, logarithmic factors, constants, and the local $1/12$ probability. Preserve growing group count versus fixed-$K$ distinctions.

## Priority 2: Theorem 7.4(iii), actual estimator

Audit the two-stage construction in S17 and the different grid-based Lean existence proof. Validate uniform pilot and search-window bounds, positive mass and separation from 1 for fixed nonzero cut, covariance inversion, Yule–Walker error, coefficient approximation, interpolation, root margins, and error propagation. Keep part (i)'s truncation exponent distinct from the sharp exponent. Do not equate a numerical modulus program to an executable sharp-rate estimator.

## Other audit obligations

Audit all headline theorems, S9.5 real/integer scope, stationary Gaussian law bridge, finite support and positivity, duality and nonreal Lemma B where used, and quoted Brownian equivalence. Not every conventional proof must be formalized, but every necessary proof must be valid. Verify exact novelty relative to finite-mixture minimax rates, analytic continuation, sufficient statistics and microstructure. Do not claim invention of the known $4K-2$ exponent. Independently check the original source references flagged in the revision log.

![Conceptual flagship proof roadmap.](figures/flagship.pdf){width=90%}

Gate: resolve proof objections or explicitly narrow claims with author approval; separate independent human review remains required.

# Phase 2 — Integrate existing economics

Do not build a new economic model merely to add material. Integrate existing CARA inventory equilibrium, `lucas_critique_check.py` (policy-responsive traders), heterogeneous impact, temporal aggregation, stakes, record value, fines and repeated surveillance. Retain the economic narrative and explain why the assumptions are appropriate for a particular setting. Separate observed returns from latent pricing errors, aggregate measure from individual identity, common impact from signed impact, and principal branch selection from price stability. Branch selection is assumed, not empirically established. Retain reversal on another branch. Explain which charges/taxes/caps correspond to idealized uniform or targeted cuts (current Theorem 7.8) and when that mapping fails. Existing welfare/stakes results should precede any new stylized loss proposal; no unmeasured social welfare claim.

Gate: model and information assumptions table, economic interpretation and existing extensions mapped, no unsupported behavioral assertions.

# Phase 3 — Targeted computational validation

All 22 theoretical scripts are listed in the code inventory. Existing methods include Prony, Yule–Walker, Whittle, interval certification, harmonic measure/modulus, pilots, root fallback, heavy-tail/bootstrap tests, economic stakes and enforcement. Reuse. Run current pinned validation commands; preserve original saved results. Investigate T5.1 and T5.2 rather than rewriting pass criteria.

Only if absent, implement the operational sharp-rate estimator and benchmark it against truncation and Whittle on identical observations and assumptions. Freeze the new protocol before any confirmatory run. Distinguish oracle parameters from realistic information sets; include fallback frequency, error conditional on no fallback, unconditional error, intervals where justified, uncertainty and runtime. Do not infer asymptotic validity from slopes alone. Avoid redundant simulations. The supplied separate checks are deliberately small and cannot validate all theorem conditions.

![Three harmonic-measure evaluations; separate quadrature and stored values overlap.](figures/independent_harmonic.pdf){width=90%}

Selected separate checks actually run in this package: harmonic measure at three roots, two equilibrium budget calculations with printed rounded parameters, covariance telescoping, and one finite two-moment construction. Receipt in `validation/independent_results.json`. All selected checks passed; the largest harmonic-measure difference was approximately $4.44\times10^{-16}$. In the finite mass example, original and both alternatives have primitive mass 1.04. These are not proof of minimax optimality or independent human validation.

Gate: actual results and provenance, fair comparisons, no omitted failures, no false claim of operational implementation.

# Phase 4 — Empirical closure

Keep the Taiwan primary predictive gain and inconclusive reverse-causality diagnostic. Common impact is rejected, foreign response changes sign across specifications, and causal identification is not established. Trace the reported March 2020 split discrepancy and resample counts against authorized saved artifacts. Explore AR(2) sensitivity honestly, including weak identification and multiple minima. Do not replace original registered numbers.

![Reported Taiwan holdout estimates and intervals, historical baseline.](figures/taiwan_holdout.pdf){width=90%}

The existing Korea P1KS power screen failed: full-effect power 5.25% (target 80%); half-effect 4.5% (target 50%). Do not open its abandoned test window. H1/P1H was locked at the audited commit, with earliest opening Dec 10, 2026 plus sample and integrity gates. Check the actual current conditions before any access; no early opening, rerun, or amended outcome criteria. New intervention evidence requires credible assignment, tags, data access and pre-specified power. If not feasible, present the manuscript as theoretical economics with empirical calibration, not a validated causal policy tool.

Gate: transparent, correctly scoped interpretation; no mandatory positive result.

# Phase 5 — Lean correspondence and reproducibility

Reuse the existing development through Revision 79. The audit names 32 declarations for 7.4 with only standard axioms in the recorded receipt. Revision 79 derives the innovation-variance band from dealer primitives; do not repeat that work. Check exact signatures, hypotheses, scopes and dependencies. Focus on the weight-band repair, common class, estimator differences, stationary-law bridge, finite support and S9.5. Retain complete conventional proofs and explicitly identify quoted classical results. Do not claim 100% formal coverage from declaration counts. Build pinned toolchain and verify transitive axioms and no placeholders. Save receipts and claim register. Human review is separate.

Gate: exact formal scope and clean build or documented blockers; all mathematical corrections recorded.

# Phase 6 — Rewrite the main manuscript

A flexible 28–32 page target is editorial, not a verified JEDC limit. Do not simply add sections to 40 pages. Keep four contributions: observational equivalence, information cost, equilibrium interventions, and strategic information acquisition. Each theorem uses economic question, exact assumptions, complete statement, proof roadmap, economic interpretation and scope. Preserve full proofs and supporting material in the submitted supplement/appendix. Archive nonessential extensions separately if helpful. The historical proof and data results must remain available even if corrected.

| New location | Existing material and instruction |
|---|---|
| 1 Introduction | Preserve 0.49/0.51 example; state theory-first claim and caveats |
| 2 Literature and novelty | Distinguish established rates from economic extensions; verify closest theorems |
| 3 Model and equilibrium | Sections 3–5; Theorem 5.1; assumptions/observability table |
| 4 Identification and information limits | 4.1, 4.2, 5.4, 6.1, 6.2; keep observation distinctions |
| 5 Supervisory interventions | 7.1, 7.2, 7.3, 7.4 and 7.8; flagship exact theorem after validation |
| 6 Strategic disclosure and monitoring | 7.5–7.7, relabeling, fines and repeated surveillance |
| 7 Computational and economic validation | Existing modulus, estimator, robustness and stakes results; no invented metrics |
| 8 Empirical calibration | Taiwan results, other tests, power limits, negative outcomes |
| 9 Formal verification | Dedicated Lean scope table and receipts, conventional proof exclusions |
| 10 Discussion and conclusion | Contributions, limitations, no deployment or unsupported causal claims |

## Figures and tables

Reuse the existing main motivating figure after checking its provenance and legend. Show aggregate vs composition difficulty, the harmonic exponent, equal-activity policy stakes, matched estimator errors if established, and the empirical calibration. Use plots generated from actual validated results. Planning figures included in this package are not new empirical evidence. Recommended tables: novelty matrix, economic assumptions and observables, main theorem map, estimator performance, empirical findings, and formal correspondence.

![Illustrative architecture from the earlier plan, flexible rather than mandatory.](figures/architecture.pdf){width=90%}

## Dedicated Lean section — model wording

"Formal versions of principal results are checked in Lean 4 under explicitly recorded assumptions. The supplement maps printed statements to exact formal declarations and distinguishes complete correspondence, restricted correspondence, and conventional proofs. Verification of formal statements does not establish empirical validity, novelty, or equivalence to every printed claim." Update with actual latest build and audited scope; do not use as a certificate. Preserve transparent AI-use disclosures.

Gate: complete claim migration, all proofs accessible, consistent references, figures and PDF/source lineage. No unapproved change in authorship.

# Phase 7 — Scientific release and human review

The repository records external replication as blocked. AI review rounds are not independent peer review. Obtain documented review by an unaffiliated mathematical economist/statistician; provide exact commit, proof and result bundle, separate checks, scope limitations and explicit questions about the common class and sharp estimator. Record objections and responses. Reconcile author list, CRediT, corresponding author, metadata and permissions. The README and revision log differ; do not silently choose authors. Confirm actual JEDC author guide, limits, charges and metadata; no claimed official page limit. Rebuild and check named/blind copies, complete submitted proofs and research archive. Do not push, submit or deposit without authorization.

Gate: authors approve release; remaining limits declared, no false certification. If external review cannot be obtained, report that status rather than simulating signoff.

# Agent execution and evidence

Use `AGENT_PROMPT.md` as the master prompt. The gap register is the controlling list, not the original broad plan. At each gate record exact commands, exit statuses, artifact hashes, changes, proof scope, all negative outcomes and blockers. Distinguish proposed/implemented/executed/verified/external-review states. No schedule or deadlines. No repository changes have been made by this package.

## Pinned evidence paths

All paths below are under the inspected commit. Inspect the actual sources before making changes.

- [Current main, supplement and revision log](https://github.com/Pratikn03/Fianince/tree/dd6ce54a/ceiling_suite/papers/paper1_jedc_short)
- [Existing theoretical computation](https://github.com/Pratikn03/Fianince/tree/dd6ce54a/ceiling_suite/p1_theory)
- [Theorem 7.4 correspondence](https://github.com/Pratikn03/Fianince/blob/dd6ce54a/research_extension/paper1_publication_revision/PublicationRevisionTheorem74Audit_CORRESPONDENCE.md)
- [Master revision expected statuses](https://github.com/Pratikn03/Fianince/blob/dd6ce54a/ceiling_suite/papers/paper1_jedc_short/master_1204_expected.json)
- [Korean power check](https://github.com/Pratikn03/Fianince/blob/dd6ce54a/ceiling_suite/p1_empirics/p1ks/p1ks_power_results.json)
- [P1H specification](https://github.com/Pratikn03/Fianince/blob/dd6ce54a/ceiling_suite/p1_empirics/P1H_spec.md)
- [Primary CI run](https://github.com/Pratikn03/Fianince/actions/runs/47750559835)

The full repository, latest PDF bytes, raw market data and Lean toolchain are not bundled. The scientific validation is limited to the described separate checks and source inspection; no full proof certification, external review or guarantee of publication.
