# Revision 96C: correspondence note

A checker for reported results (12 December 2026): decision, dealer root, linear solve, and their composition. Namespace
`Paper1Revision96C`; files `PublicationRevision96c1` to `96c5`. Every declaration compiles with `-DwarningAsError=true` and
depends at most on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision96cAxioms.lean`, 111 theorems). The
files were written with an AI tool; this note compares them with the printed text and is not independent review.

The checker works on integers and rationals, is total, and runs in the Lean kernel (`decide +kernel`, no native code). Its
theorems have the form "if the checker accepts, the enclosure or the action is right for these inputs".

## What is not covered

- **The Python programs are not verified.** Only results that are handed to the checker as rational numbers are covered. The
  comparison rule in `programRule`, the loss in `programBreach` and the tests in `appendix_certificate` were transcribed from
  `deferral.py` and `targets_and_roots.py` by eye.
- **Decoding is outside.** The checker starts from a list of rationals and a stated length. It does not read files, dates or
  units, and does not connect a file digest with the list. A list of the wrong length is rejected; a reordered or altered list
  of the right length is simply another record.
- The nonlinear two-group fit of `deferral.py` (`fit`) has no certificate. In the chain at fixed impact an interval for the
  persistence `a` is an input.
- The two-stage estimator of Theorem 7.4(iii) (`twoStageCut`), the numerical approximation of Lemma B and the mean losses over
  saved draws (fixture N08) have no checker.
- An accepted run says what the estimator returns on one record. It says nothing about its distance from the true budget; that
  is the subject of Theorems 7.3(iv) and 7.4. Termination of the checker is proved by its definition; its running time on
  long records was not measured. The examples have at most six observations and two lags. No certificate for an archived run
  was produced.
- `fl64` models rounding to 53 bits with ties to even and no limits on the exponent. Overflow and underflow are outside.

## Decision stage (`96c1`)

| Printed clause | Lean name | Remarks |
|---|---|---|
| 8.2: one half if the estimate is more than the band below the ceiling, one third if more than the band above, otherwise, at the edges included, wait | `printedRule`, `decisionCheck_iff` | equivalence: for a nonempty enclosure and band `≥ 0` the checker accepts exactly the action that the rule gives at every real number of `[lo, hi]` |
| an enclosure that straddles an edge | `straddling_rejected` | rejected with every action |
| withhold if nothing is certified | `screened`, `screened_release` | total function |
| the loss: feedback removed, penalty for a strict breach, fee for waiting | `printedLoss`, `lossCheck_iff`, `loss_tie` | `pen ≥ 0`; ceiling, penalty, fee and `a` are exact rationals, `S` an enclosure |
| 7.2: comply if `a + θ(Ŝ+ε-a) ≤ s`, breach if `a + θ(Ŝ-ε-a) > s`, otherwise unresolved | `printedVerdict`, `verdict_eq`, `verdict_correct` | `θ ≥ 0`; equality complies |
| Supplement `app:revisiondecision`, two economies at the ceiling `0.375` | `supplement_example` | exact budgets `0.3 + 60/299` and `0.3 + 1/22 + 9/58` |
| Technical Appendix, "Edges and failures": eight machine epsilons | `programRule`, `program_sound`, `program_defer_window`, `program_within_certificate` | any rounding with relative error at most `2⁻⁵³`; finite inputs, band `≥ 0` |
| fixture N06 | `fixture_N06`, `fl64_values`, `program_not_finite` | binary64 values of the decimals, checked against the fractions that Python reports |

`release_correct` is elementary: if the estimate misses the true budget by at most the band, a released action is on the right
side. That premise is not proved for any estimator here; the paper says that the screen has no coverage guarantee.

## Root stage (`96c2`, and `appendix_certificate` in `96c4`)

| Printed clause | Lean name | Remarks |
|---|---|---|
| the principal equilibrium is the largest root on `(max(D_min, max r_i), 1]` | `rootCheck_sound`, `popCheck_sound` | existence of the root, its place in the bracket and the absence of a larger admissible root are conclusions |
| 7.3(i), the budget after the cut | `popCheck_sound` | `priceCutBudget`; all of `ā`, `t = 2Aσ_Fσ_ξ`, `c = 2Aσ_F²`, `θ`, `w_i`, `r_i` range over rational intervals |
| `κ₋(D)` as printed | `printed_impact` | equal to `dealerImpact` for `D ≥ ā + 2Aσ_Fσ_ξ` |
| the estimator of 7.3(iv) | `fitCheck_sound` | about the function `priceCutFromFit` of Revision 32, which the rate theorem uses; `θ > 0` |
| an enclosure of a smaller root (M14) | `smaller_root_rejected`, `popCheck_rejects`, `fitCheck_rejects`, `smaller_root_example` | rejected for every left end, every list of cells and every budget; at `0.8` the residual is exactly zero (`smaller_root_residual`) |
| interval end, missing cell, reversed inequality (M15) | `root_damaged`, `gap_rejected`, `reversed_inequality` | `reversed_inequality` shows a damaged checker that passes a bracket without a root |
| Technical Appendix, certificate for a computed principal root | `appendix_certificate` | the tests of `certify` imply its conclusion over the real numbers; the error band, the Lipschitz constant and the slope bound are hypotheses, as printed; continuity of `F` is a hypothesis, as printed. The printed second inequality (budget) is not restated |

The checker does not use the appendix certificate: it derives the sign of the function on each cell from its own interval
arithmetic, so no Lipschitz or slope bound is supplied.

## Statistics and linear solve (`96c3`)

| Item | Lean name | Remarks |
|---|---|---|
| window sums with rows `l, …, n-1` and divisor `n - l` | `window_cast` | equal to `Paper1Revision40b.windowProduct` |
| `d̂_i = (T-i)^{-1} Σ_{t=i+1}^T Δp_t Δp_{t-i}` | `retLag_cast`, `retLag_printed` | equal to `recordLag`, and with the printed dates for prices `p_0, …, p_T` |
| `ĉ_u = -Σ_{i=u+1}^{L'} (i-u) d̂_i` | `retCov_cast` | equal to `recordCovariance n u (L'-u)` |
| positive lower bound of the matrix and error of the solution | `linCheck_sound` | certificate: `G ≈ M I + Σ d_k v_k v_kᵀ`, `d_k ≥ 0`, absolute remainder at most `M - m`, residual at most `m e` |
| least squares, Yule–Walker | `olsCheck_sound`, `ywCheck_sound` | about `olsFit` and `recordYuleWalker`; positive definiteness is a conclusion |
| `olsFit` is least squares | `ols_minimizes` | unique minimizer of the sum of squares at full rank |
| M13 | `moments_damaged`, `wrong_order_rejected`, `wrong_fit_rejected`, `singular_rejected`, `linear_damaged` | shifted lags, divisor `n`, centered record, missing row, wrong order, singular record |

## Composition (`96c4`) and examples (`96c5`)

- `passiveCheck_sound`: record, least squares, `a + θ(Ŝ - a)`, action. With `θ = 1/2` and `l = 12` this is the estimate
  `(S₁₂ + a)/2` of `deferral.py`, in exact arithmetic.
- `equilibriumCheck_sound`: record, least squares, estimator of 7.3(iv) (`errorCutFromRecord`), action.
- `returnCheck_sound`: prices, Yule–Walker, the same estimator (`priceCutFromReturns`, Theorem 7.4(i)), action.
- `certifiedAction_sound`: defined for every input; deferral when a link fails.
- Accepted: `decision_accepted`, `loss_accepted`, `root_accepted`, `linear_accepted`, `moments_accepted`, `passive_accepted`,
  `equilibrium_accepted`. Rejected: `decision_rejected`, `loss_rejected`, `root_damaged`, `linear_damaged`, `moments_damaged`,
  `chain_damaged`.

## Where a program and the printed rule differ

1. **Edge tolerance.** The main text states the rule without a tolerance. `deferral.py` defers also when the estimate is
   outside an edge by no more than about eight machine epsilons. The Technical Appendix states this convention.
   `program_defer_window` bounds the region by two tolerances (`1.8 · 10⁻¹⁵` each at unit scale); there the program defers and
   never releases another action. `program_differs` is an example.
2. **Ties in the breach.** The loss in `deferral.py` compares without a tolerance. For `a = 0.2`, `S = 0.78`, `θ = 1/2` and the
   ceiling `0.49` the budget is exactly at the ceiling in decimals, so the printed loss has no penalty; on the stored binary
   numbers the comparison reports a breach (`program_breach_tie`). The simulated budgets are not of this form, and no saved
   result is claimed to change.
3. **A supplied slope bound that does not hold.** The printed certificate asks for a certified lower bound of `F'` on the whole
   bracket. The first case of `certificate_cases` (`ρ = 1.1`, bracket `[0.85, 0.89]`) supplies `0.5`. The function rises by less
   than `0.0044` from `0.85` to `0.86` (`script_slope_bound_fails`), so the bound fails there; numerically the smallest slope is
   about `0.394`, at `0.85`. The stored radius `0.002` should be about `0.00254` with that slope. The located root is right: the
   checker places the largest root in `(0.865, 0.87)` without a slope bound (`root_example`).
4. **Rank.** `numpy.linalg.lstsq` declares a record singular with a relative cutoff, and `deferral.py` then defers. The Lean
   rule requires a positive definite matrix. Nearly singular records can be deferred by the program and accepted here.
