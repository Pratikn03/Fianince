# Paper 1 Lean verification and open obligations

This pass audits the five-phase SSRN revision of *Prices Reveal How Much, Not Who* (retitled *When Can Prices Guide Trading Restrictions?* on 12 December 2026). The table records where each formal proof begins and ends.

| Phase | Result | Checked coverage and work in this pass | Remaining proof obligation |
| --- | --- | --- | --- |
| 1. Statement correspondence | 4.1, kernel sufficiency | The theorem is about paths indexed by discrete dates and equilibrium invariance in finite games. The register covers path equality and finite-horizon invariance. The manuscript now describes this scope. | The stated theorem has no continuous-filtration uniqueness claim. A continuous-time extension would require its own model and theorem. |
| 1. Statement correspondence | 4.2, what prices identify | The register covers noiseless probe equivalence and deconvolution with known primitives and zero initial states. | Rates under noisy or passive observation are covered by later results. |
| 1. Statement correspondence | 5.1, inventory equilibrium | First-order conditions, innovation formulas, invariance, and the uniform small-feedback expansion are in the register. | Retain the assumptions and equilibrium branch of the stated result. |
| 2. Stationary likelihood | 5.4, equilibrium identification | Reduced form, realization, measure correspondence, and minimax ingredients are checked. | Formalize the stationary KL limit inherited from 6.1 and instantiate it on the equilibrium law. |
| 2. Stationary likelihood | 6.1, composition | General-K quadrature, finite-sample lower bounds, and the Whittle integrand comparison are in the register. | Derive the normalized covariance trace and log-determinant limits for the stationary laws and identify the Whittle integral. |
| 3. Finite-record inference | 6.2, passive record | The new Lean module bounds entrywise covariance variance, sums squared entry errors, controls the Gram event at the paper's threshold, and derives the joint probability and OLS radius from the stated moment and norm controls. | Establish the stationary Gaussian process, spectral floor and squared covariance summability, Wick identity, score orthogonality and tail moment. Instantiate the bounds on the concrete estimator and join them to the existing rate calculations. |
| 3. Finite-record inference | 7.1–7.2, targeted action | Reset-budget, targeted separation and finite-sample lower-bound components are in the register. | Prove the passive comparator for the exact record and policy using the relevant coefficient and separation bounds. |
| 3. Finite-record inference | 7.3, uniform equilibrium cut | Existing finite-population checks cover parts (i)–(iii). The new module proves a division bound at a positive denominator margin for part (iv). | Verify coefficient estimation and all remaining operations in the reconstruction on the stated equilibrium branch. |
| 4. Exact price-only rate | 7.4 | Existing checks cover covariance inversion, a slit-distance inequality and root error. The new module proves the log-eigenvalue remainder inequality and the nearest-parameter decision on the success event. | Complete the conformal approximation, covariance concentration, actual Gaussian-law KL identity and norm bound. Connect the constructed separation to the minimax probability bound. |
| 4. Pilot inference | 7.5 | Existing checks cover tap subtraction, recovery and equilibrium correction. The new module combines the baseline and pilot failure bounds under a common joint law, allowing dependence. | Establish each marginal bound for the observed records and prove that the concrete policy succeeds whenever both bounds hold. |
| 5. Strategic response | 7.6–7.7, relabeling and crowding | Existing checks cover best response, welfare and payoff comparisons. The new module checks both unilateral deviations from explicit payoff inequalities. The manuscript limits the simultaneous-game conclusion to the absence of pure equilibria. | Prove uniform crowding and monitoring payoff asymptotics in the Gaussian experiment and instantiate the finite-game contradiction for large records. Mixed-strategy existence and support require additional hypotheses and proof. |

The OLS probability step requires distributional inputs from the observed record. The deterministic part needs the Gram floor, perturbation, score and tail bounds, and the normal equation. In 7.4 the log-eigenvalue bound applies once the finite-record divergence is expressed through the relative covariance eigenvalues. In 7.7 the simultaneous-game contradiction takes strict payoff inequalities, including against every trader best response to positive monitoring.

## Reproduction

Run from `research_extension/current_manuscript_lean_20261008` with the pinned toolchain and dependency manifest.

```sh
lake exe cache get
lake build
lake env lean ../paper1_publication_revision/PublicationRevision23.lean
```

The CI workflow runs the new module after the main Lean build. A passing build verifies the Lean declarations under their stated assumptions. The open obligations in the table describe the remaining correspondence with the paper.
