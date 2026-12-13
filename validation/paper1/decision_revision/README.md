> Record of the first revision of 12 December 2026 (commits 4e9de32d to b6138238). Since the second pass of that day the fee
> result is Proposition 7.6 of the main text, the Taiwan intervals use 999 resamples, and `fee_curve.py` gives the fee by
> length of the price record; see `ceiling_suite/papers/paper1_jedc_short/REVISION_LOG.md`.

# Paper 1 revision and referee assessment

**When Can Prices Guide Trading Restrictions?**  
Base revision [c80d10a](https://github.com/Pratikn03/Fianince/commit/c80d10a9fc234a0be8c51c200568e5eabb1943d3)

**Verdict — Major revision before journal submission.** The strongest contribution is a comparison of two supervisory decisions using the same dependent record. A fixed-impact scalar budget answers the question about a uniform cut. A targeted halt requires the composition of that budget and a credible link between classes and accounts. The price of that information matters only when the exchange can act on it. The paper now makes that last point testable under an explicit loss. The application remains illustrative. This assessment is an AI-assisted internal review.

## What changed in each area

| Work | Result in this revision | Remaining question |
|---|---|---|
| 1. Mathematics | Theorem 7.1 now requires positive cutoff and budget margins. The supplement corrects the non-Gaussian transfer, the direction of its constant, symmetrization and the dual penalty. | A new end-to-end proof audit by a specialist is still warranted. |
| 2. Contribution | The introduction separates learning a kernel, assigning names and deciding an intervention. | Check priority for the combined decision result against the remaining full papers. |
| 3. Economic value | Theorem 8.1 on printed pages 23–24 gives an exact fee test, a sufficient bound and a zero-value benchmark. | The fee is in model loss units. Trading to generate observations would require a separate execution and capital budget. |
| 4. Equilibrium | The technical appendix states a bracket, tail exclusion, derivative margin and numerical residual certificate for the principal root. | Derive uniform input bands for the intended deployment. The certificate can fail near a fold. |
| 5. Statistics | An observable determinant screen turns the latent tagged-flow inequality into a release rule. A joint budget and persistence rectangle covers all uniform cuts at fixed impact. | A valid joint rectangle is an input. A known-persistence theorem alone cannot justify substitution of a fitted persistence. |
| 6. Lean | Five additional scalar inequalities appear in namespace Paper1Decision. | Check the current kernel build. The density integral, numerical solver and joint confidence inputs are outside these lemmas. |
| 7. Simulation | 800 paired records, three estimators, two ceilings, 36 exact finite-history comparisons, cutoff and initialization counterexamples. | The symmetric deferral screen has no coverage guarantee. It needs an explicit cost of delay for welfare analysis. |
| 8. Empirics | Recomputed Taiwan ratios from saved rates and reran the GMX baseline and robustness analysis with exact ties. | No new Taiwan raw-data run, new holdout or causal identification. |
| 9. Literature | Added a theorem-level comparison to the main text and separated the two parts of Supplement Table S2. | The prior comparison file covers 18 partial reads and three abstracts. Priority is unresolved. |
| 10. Writing | Revised title, abstract, introduction, decision section, qualifications, conclusion, highlights and draft letter. | The authors should decide whether the breadth of extensions warrants a shorter paper. |
| 11. Reproduction | Rebuilt all seven PDFs locally from the tracked source snapshot and the new final pass. Regenerated the claim register, checksums and build receipt. | A clean full upstream generation and CI run remain separate checks. |
| 12. Referee review | The leading objections and residual risks are listed below. | The first author reported on 12 December 2026 that all three authors read, reviewed and approved the text (`docs/submission_package/JEDC/`); there are no individual records. No external review or submission is implied. |

## What the new theorem establishes

With equal priors and statewise wrong-action losses b and c, integrate the smaller of the two loss-weighted densities and divide by two. This gives the best achievable excess loss for each supplied record. Buying the verified record is beneficial if its incremental fee is below the difference between the two risks. If the purchaser keeps the price record, use the joint experiment for the alternative. An optimal common action in both states gives zero information value.

In the two-class example the ceiling is 0.375 and the penalty is 0.10. The exchange chooses between retaining one third of all feedback and removing the high-memory class. With unit costs 1 and 0.40, two Gaussian price-response observations give regret 0.00480669. Two verified class reports give 0.00078966. The difference is 0.00401703. Both fee examples are synthetic. With equal unit costs the uniform action wins in both states. A comparison under a uniform cut calibrated separately to each state uses additional information. This distinction prevents an oracle advantage from entering the fixed-action comparison.

## Referee checks and evidence

- **R01–R03** The price record and the verified experiment have different information sets. The high-memory class must be identifiable to the exchange before the halt can be implemented. A price-only assignment to a named desk is unsupported.
- **R04–R06** Moving a memory by a fourth power of the cluster width across a cutoff violates the required lower margin. A common nonzero filter can create a first-period signal even when the kernel moments agree. The extension now uses zero initialization for the hard-pair order. The divergence multiplier divides the necessary sample-size coefficient.
- **R07–R10** A limiting information rate provides an asymptotic scale. The finite-history check uses the same direction in numerator and denominator. Forecast performance alone does not identify the optimal action. The scalar common intensity still has to be optimized after averaging over assignments. The determinant rule bounds the joint event of a wrong release, with no assumption about conditional coverage after selecting releases.
- **R11–R15** Theorem 7.4 distinguishes finite base populations from growing support. The supplement restores the coefficient penalty and explains uniform collar constants in Lemma B. The matched exercise isolates the cost of estimating persistence. The principal-root bound requires exclusion of larger roots on the entire admissible tail. The new theorem uses fixed impact throughout.
- **R16–R18** The same no-feedback comparison gives Taiwan ratios of 216 with common impact and 87 with class-specific impact. Twenty-day block intervals are [161, 300] and [65, 119]. Sixty-day intervals are [154, 288] and [63, 113]. The much larger ratio for separately optimized alternatives concerns different comparison markets. Common impact is rejected. Forecasting results leave the causal direction open.
- **R19–R20** Reused the 18 GMX inputs after checking the archive hashes. Predictions for duplicate design rows in each fold now use the same computed score. Baseline comparison against 2,074 archived fields gave 2,044 identical values and 30 within tolerance. The robustness comparison matched 14,826 fields exactly. Only the NumPy and pandas version strings differed. Within-market AUROC for a market-only score is 0.5 where both outcomes occur. The pooled score can exploit market composition. Pre-trend failures and mechanical leverage constraints still limit interpretation.
- **R21–R23** The recorded PF-15 failure is retained. The corrected 36-cell comparison gives 99.2078% to 99.9679% of the direction-matched limiting total. The full register now has 84 numbered environments, with 33 coverage rows, 35 cited in additional checks and 16 lacking entries. A reference to a Lean declaration does not establish equivalence. Supplement Table S2 now spans S-3 and S-4, with the last text block above the footer in both editions.
- **R24–R27** The author register remains unsigned. The receipt generator records current dimensions and hashes. Solver-dependent discrepancies in the previous A–F extensions remain visible in extensions_differences.csv. Four A3 bound ratios and four A6 weight errors exceeded the comparison tolerance. The discrepant A3 values remain below one. The precise platform dependency is unresolved. Earlier output has been retained.

## The closest mathematical comparisons

| Source and result | What transfers | What needs a market argument |
|---|---|---|
| [Batenkov, Goldman and Yomdin, Theorem 2.10](https://arxiv.org/pdf/1904.09186) | Amplitude recovery can become ill-conditioned for clustered point sources under band-limited observation. | Derive divergence from the stochastic feedback record and exhibit a pair crossing the same prudential ceiling. |
| [Polyanskiy and Wu, Theorem 1](https://arxiv.org/pdf/1902.05616) | Modulus reasoning for affine functionals over convex mixture experiments. | Handle dependence, a nonlinear equilibrium target and the change in evaluation point after the policy. |
| [Grabovsky and Hovsepyan, Theorem 2.1](https://arxiv.org/pdf/1907.13325) | Conditional continuation can obey a power law in the annulus. | Preserve economic admissibility of the approximants and translate separation to a decision. |
| [Beraja, Theorem 1](https://economics.mit.edu/sites/default/files/publications/JMP_2nd_resubmission.pdf) | A policy counterfactual can be identified without identifying every structural parameter. | Quantify uncertainty from one finite price record and state when the equilibrium branch is recoverable. |

The Bayes decision identity is standard. The defensible claim is its application to the paper's observationally close populations, given implementable actions and asymmetric losses. No exhaustive priority claim is made.

## How to check the revision

Run the following from the repository root with its Python dependencies installed. The receipt uses the committed PDFs. Regenerating PDFs locally can change binary hashes through PDF metadata. Compare the text stream after a clean rebuild using the existing CI job.

~~~sh
python validation/paper1/decision_revision/check_revision.py
python validation/paper1/decision_revision/build_receipt.py --check
python validation/paper1/build_registers.py --check
cd validation/paper1/decision_revision
OPENBLAS_NUM_THREADS=1 python paired.py > paired_local.txt
python independent_checks.py > independent_local.txt
python finite_grid.py
~~~

The register check needs the TeX auxiliary files from compilation. The paired experiment has 200 draws per width, a burn-in of 2,000 and 20,000 retained observations per draw. Fit bounds, starting points, solver tolerances and seeds are in paired.py. The other diagnostic uses a joint finite-history predictor recursion. The archived comparison tolerance for numbers is relative 1e-7 or absolute 1e-9. The regression script uses the stored counts and recomputes the break-even example independently. It does not rerun the paired solver.

Six repository checks passed locally (T1.1, T1.2, T2.1, T4.2, T6.2, T14.1). All 39 technical appendix numbers cited in the combined paper were found. No links point to external PDFs. The existing test register still records T5.1 on tail preservation and T11.3 on sign stability as failed. The prior falsification replay matched all 50 saved statuses and 66,516 assertions, including the historical PF-15 discrepancy. Green CI would mean the expected outcomes were reproduced. It would not reverse a failed scientific test.
