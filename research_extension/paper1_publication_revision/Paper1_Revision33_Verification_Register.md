# Paper 1 Revision 33 verification register

Revision 33 extends Revision 32. It uses the manuscript and the technical appendix in the repository as the theorem specification.

| Claim | Lean coverage | Remaining formal work |
| --- | --- | --- |
| Price-only restriction estimator, finite-sample confidence | `finite_population_gaussian_price_cut` starts from the stationary Gaussian return law for the finite population. It derives the lag and AR tap bounds, checks the population Yule–Walker equations, and uses the fitted positive-definite Gram matrix, extrapolation, and principal-root selection to certify the budget radius. `finite_cut_branch_margins` derives the right-hand clearance from the positive mass lower bound and the left-hand clearance from the assumed branch interval. Revision 32's `price_policy_failure_bound` converts the same budget confidence bound into the ceiling-decision guarantee. | Discharge the explicit sample-size inequalities simultaneously at the manuscript's logarithmic choices of inversion depth and fit order, and state the resulting uniform asymptotic theorem. Floating-point FFT, linear solve and root search are covered by regression tests. |
| Price-only AR model and constant uniformity | `finite_population_uniform_taps` and `finite_population_ar_budget` derive a common geometric majorant and identify the effective budget with the absolute tap sum. `uniform_weighted_ar_budget` and `causal_inverse_geometric_envelope` give a common inverse-filter radius. `innovation_covariance_ar_equation` derives the positive-lag covariance equations from the causal recurrence. `causal_record_spectral_margins` derives the pricing-error Gram lower bound and observed-return covariance upper bound from that recurrence. | The finite-sample theorem takes the inverse-filter envelope as a numerical input, with the common radius supplied by the separate stability result. |
| Theorem 7.4(ii)–(iii), annulus and Hardy upper bound | `joukowski_radial_domain` identifies the exterior preimage by its explicit radial boundary. `joukowski_inner_collar` gives uniform disk clearance near the inner circle. `cauchy_power_contour_length_bound` bounds the integral in terms of contour length, minimum distance, and maximum modulus. Revision 32 checks the normalized quotient and the harmonic-measure power calculation from their stated bounds. | Formalize the conformal map onto a round annulus and its analytic extensions across the boundaries. Derive the contour identities and Hardy approximation estimates for those collars, then connect them to the adaptive estimator at the claimed exponent. |
| Theorem 7.4(ii), matching lower bound | The finite-grid dual certificate constructs signed atomic weights from a finite polynomial-approximation lower bound. The geometric squared-tail bound controls the omitted moments. The centering lemma preserves total-variation and moment control with an explicit loss in the Stieltjes transform. `alternative_budget_gap_of_transform` propagates residual separation into a budget gap with an explicit unit-point error term. Revision 32 checks Gaussian KL and testing from the required numerical bounds. | Formalize the harmonic-measure lower bound on the approximation error and its transfer to suitable finite grids. Prove that the resulting centered alternatives satisfy all branch and budget separation margins at the requested minimax scale. |

For the finite-sample price-only theorem, the main quantities are as follows.

- A common tap majorant is `A = 1 + (c/t)(U/μ)`, where `c, t` are the rationalized dealer impact constants and `U, μ` bound population mass and the gap to the memory support.
- With common inverse-filter radius `ρ` and pricing-innovation variance `σ`, the pricing-error covariance envelope is `Cρ^h`, where `C = σ/(1-ρ²)`. The population Gram lower bound is `σ/4`.
- If the recovered pricing-error lags are uniformly within `e` and `le < σ/4`, the order-`l` tap radius is
  `[√l e + le √(A²/(1-b²)) + √l AC b^l/(1-b)] / (σ/4-le)`.
- For an inversion depth `d > 0`, setting `x = log(2d/β)` makes the union bound equal to `β`. The budget radius and root-bracket conditions are explicit in the theorem statement.

## From the finite-sample radius to the price-only rate

The following calculation is a written derivation from the certified finite-sample inequalities. For fixed confidence, write `T` for the number of returns, `b` for the memory bound with `0 < b < 1`, and `f` for the search floor with `b < f < 1`. Choose
`l = ceil(log(T)/(-2 log b))` and
`d = max(l+1, ceil(log(T)/(-2 log ρ)))`. Then `l,d = O(log T)`,
`b^l,ρ^d ≤ T^(-1/2)`, and `x = log(2d/β) = O(log log T)`.
The lag confidence radius is
`e = O((log T)^2 sqrt(log log T/T))`, so `le` tends to zero and the Gram denominator is eventually bounded below by `σ/8`. The tap radius is
`O((log T)^3 sqrt(log log T/T))`.

Put `γ_f = log(f/b)/log(1/b)`. The transform's noise term multiplies the tap radius by `sqrt(l) f^(-l)`, while its tail is proportional to `(b/f)^l`. The ceiling inequalities for `l` give a total transform error
`O((log T)^(7/2) sqrt(log log T) T^(-γ_f/2))`.
All branch and denominator margins in the finite-sample theorem are positive constants. Its explicit radius therefore gives budget error
`O((log T)^4 T^(-γ_f/2))` at confidence `1-β`. Since `f ≥ b+μ`, this implies the manuscript's stated exponent using `b+μ`. The uniform asymptotic statement itself remains to be assembled in Lean.

The exact harmonic-measure minimax result remains open in Lean.
