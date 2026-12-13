# External review packet for Paper 1

**Status:** prepared; no external review has been received. Internal AI-assisted audits must not be described as independent mathematical, novelty, or empirical review.

## Materials to supply

1. Named main text, Online Supplement, and Technical Appendix built by `build_submission_revision.py`.
2. `THEOREM_DEPENDENCY_MAP.md`, `CURRENT_STATUS.md`, and `EMPIRICAL_BOUNDARIES.md` from this directory.
3. `validation/paper1/lean_full/` for the statement ledger and release checks.
4. `final_scientific_closure/REPRODUCTION.md` plus the current build instructions in this directory.
5. `FINAL_BUILD_RECEIPT.json`, including the scientific-source commit and delivered-file hashes, so the review applies to one exact text.

Reviewers should be told which claims are open or conditional before they begin. They should not be sent a narrative that presupposes novelty, correctness, empirical causality, or publicationworthiness.

## Track A: independent mathematical review

Requested questions:

- Are Theorems 4.1–7.5 correctly stated, and are the proofs complete under the printed assumptions?
- Are the positive-weight, common-impact, stationarity, principal-branch, fixed-dealer-horizon, and known-primitive assumptions used consistently?
- Does Theorem 7.3(iii) have a nontrivial analytic non-vacuity witness? If not, should it remain as a conditional bound, be specialized, or be removed from the headline sequence?
- Does Theorem 7.5(iv) have a nontrivial before/after equilibrium example satisfying every hypothesis of its moment-correction display?
- Does the two-stage estimator in Theorem 7.4(iii) match the proof and the formal declaration, including the pilot, local approximation, root selection, and logarithmic factors?
- Are the local shrinking-neighborhood, unrestricted-group-count, finite-population, and nonatomic-population boundaries represented accurately?
- Which claims, if any, require new assumptions or a counterexample?

Requested output: a signed or attributable written report tied to the version hash, listing fatal errors, repairable gaps, optional improvements, and any claims the reviewer declines to certify.

## Track B: independent novelty and literature review

Requested questions:

- What is the closest prior work on aggregation of distributed-lag feedback rules, observational equivalence under interventions, close-mixture lower bounds, analytic continuation, and supervisory information design?
- Is the paper's claimed increment—the closed-loop single-record application, dealer-equilibrium extension, and instrument-specific information separation—accurately differentiated?
- Are any central economic conclusions already established in a sufficiently similar market-microstructure, macroprudential, or information-design result?
- Are citations complete, current, and used for the proposition actually proved rather than for a merely related exponent?

Requested output: nearest-paper table with precise overlap and difference, attribution corrections, and a novelty assessment. A literature search by the authors or an AI tool is not this review.

## Track C: independent empirical/design review

Requested questions:

- Does the Taiwan proxy measure the theoretical pricing error? How should mechanical trailing-demeaning persistence and reverse causality change the presentation?
- Are the common-impact rejection, first-difference sign changes, information-ratio comparisons, and no-feedback simulations interpreted within their actual designs?
- Are the holdout power calculations and registered wording reported accurately?
- Does GMX support anything beyond exploratory address-level description given nonrandom treatment, concurrent changes, spillovers, and pre-trends?
- Which participant-level dataset and exogenous design could support a causal bridge, and what outcomes and power would be required?
- Are H1/P1H locks, coverage monitoring, and outcome access technically enforced?

Requested output: design-by-design verdicts separating observational findings, simulations, counterfactual backtests, natural-experiment candidates, and prospective tests.

## Receipt rule

A review becomes external only when an identifiable reviewer independently supplies the report. Record reviewer, date, version hash, conflicts, exact recommendations, and unresolved items. Until then every track remains `BLOCKED_EXTERNAL`.
