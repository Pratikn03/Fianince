# Historical status of the research and revision plan (Paper 1), 12 December 2026

For the revision plan of 12 December 2026 see [its change register](revision_plan_1212/README.md). For the decision-cost revision see [the updated findings](decision_revision/README.md). Counts below refer to the earlier snapshot. Statuses are those of the plan. `VERIFIED_PASS` means run or checked in this repository; `PARTIAL` means that a part
named in the row is missing. Work was done with AI tools; none of it is independent human review.

| Phase | Status | Done, with evidence | Missing |
|---|---|---|---|
| 0 Baseline | PARTIAL | Clean Linux rebuild in CI; `BASELINE_LOCK.json`; `REPRODUCTION.md` without local paths | Offline run with the network denied; second platform |
| 1 Literature | PARTIAL | 188 references checked against databases, no confirmed error; 21 closest papers compared; prior work credited (`ceiling_suite/papers/paper1_jedc_short/literature_1212/`) | Full reading of the closest papers and their proofs; 200-work screening; EconLit, Google Scholar; the plan's two CSV files were not found |
| 2 Model and claims | PARTIAL | `CLAIM_REGISTER.csv`, `TEST_REGISTRY.csv`; observation contracts and timing in the supplement; checks in `proof_falsification_1212.py` | Author review of the framing |
| 3 Mathematics | PARTIAL | 50 falsification checks: 49 pass, 1 found a wrong printed range (corrected); no counterexample to a theorem | Line-by-line reading by a person (MATH-30); constants of Lemma B; the starting length of Theorem 7.4 is not quantified |
| 4 Lean | PARTIAL | Full build, closure audit of 2,168 theorems, 21-row audit of Theorem 7.4; the two-stage estimator and the step from the recursion to the law of the record were added later on 12 December (Revisions 82-85) | Superseded on 13 December 2026 by Revisions 86 to 96, which cover every numbered result: see [lean_full](lean_full/README.md) and `lean_full/LEDGER.csv` for what is proved, what needs a correction of the text and what stays open |
| 5 Numerics | PARTIAL | Certified intervals; Table 3 from archived runs; slope over five lag depths | The plan's new simulation design; new runs of the 8 and 32 million record cells |
| 6 Data | PARTIAL | Taiwan development data rebuilt from hashed raw files; ratio under common alternatives; AR(2) range reproduced; GMX checks by market | Causal study: NOT_RUN (needs a design the authors approve and register). H1, P1H: BLOCKED_EXTERNAL, not opened. Holdout not rerun |
| 7 Robustness | PARTIAL | `research_extension/paper1_uplift_1212/EXTENSIONS.md`, questions A and B | Rates with estimated primitives |
| 8 Welfare, records | PARTIAL | Questions C and D of the same file | Calibrated welfare comparison |
| 9 Adaptive, common signals | PARTIAL | Questions E and F of the same file | Estimation under drift; left to separate work |
| 10 Tests | PARTIAL | 112 existing tests and the new checks run; recorded scientific failures kept (T5.1, T11.3) | Property-test folder and CI tiers of the plan |
| 11 Human review | BLOCKED_EXTERNAL | A co-author's review of the 226-page version was worked through | Any review by a person outside the author list |
| 12 Manuscript | PARTIAL | Section-by-section fixes; main text 34 pages, with the market evidence in the supplement | The plan's five-figure set |
| 13 Authorship, journal | PARTIAL | `docs/submission_package/JEDC/` (register, highlights, letter draft); the first author reported on 12 December 2026 that all three authors read, reviewed and approved the text | Individual approval records (optional); the journal's guide (the page refuses automated access); AI tool versions |
| 14 Release | NOT_STARTED | | Waits for phase 13 |
| 15 Referees | NOT_APPLICABLE | | Only after an editorial decision |

## Results that are unfavorable and are in the paper

- The ratio of tag to price information, 4.7e5, needs a separate alternative for each record. Against one alternative
  without feedback it is 216 [157, 296].
- With AR(2) rule errors the ratio is 2.2e3 [1.1e3, 2.7e6]; with class-specific impacts it is 9.5e4 [4.2e4, 6.2e5]
  (999 resamples). The data reject the AR(2) form in every class. With unrestricted three-lag rules only the ratio
  against no feedback is defined: 506 [335, 746], or 388 [280, 533] with class-specific impacts.
- Panels in which flows move prices and never respond to them return about 40% of the estimated foreign response.
- With class-specific impacts the sign of the effect of halting dealers is not determined.
- GMX v2: with inference by market, the Wave 2 volume and basis coefficients are not significant (p = 0.105, 0.125), and the
  pre-trend statistic rejects at every leverage threshold that was feasible before the change.
- T5.1 and T11.3 fail; T12.1 was not run; the Taiwan holdout diagnostic is inconclusive.
