# Revision 94: correspondence note

Main Theorem 7.4(i) and (iii) for a general population (12 December 2026). File `PublicationRevision94.lean`, namespace
`Paper1Revision94`. Every declaration compiles with `-DwarningAsError=true` and depends only on `propext`,
`Classical.choice` and `Quot.sound` (`PublicationRevision94Axioms.lean`, 12 theorems). Written with an AI tool; not
independent review.

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| 7.4(i), rate `C (log T)⁴ T^{-γ(r̄+μ)/2}` from the prices `p_0, …, p_T` | `main_7_4_i_measure` | none that narrows. `M` is any finite positive Borel measure in the class of 7.3(iv) (`PrintedClass`); `ā ≥ 0`, `A, σ_F, σ_ξ > 0` explicit; `θ ≥ 0` instead of `θ ∈ [0, 1)` |
| 7.4(iii), rate `C (log T)⁵ T^{-h(D_θ)/2}`, pricing errors `x_0, …, x_T` | `main_7_4_iii_measure_errors` | as above; printed range `0 < θ < 1`, here `θ ≥ 0` |
| 7.4(iii), prices `p_0, …, p_T` | `main_7_4_iii_measure_prices` | as above |
| "At `θ = 0` the known budget is `ā`" | `full_cut_budget_measure` | none |
| the estimator uses only the prices | `priceRecord`, `priceIncrements`, `priceIncrements_eq` | the estimators are functions of `p_1 - p_0, …, p_T - p_{T-1}` |
| constants depend on `θ`, `β`, the bounds and primitives only | quantifier order | `ρ` (lag depth), `coef` (Lemma B coefficients), `Cτ` (window), `C` and `T₀` are chosen before the probability space, the population and the process |
| 7.4(ii), lower bound | not here | keeps a finitely supported base population as printed (`Paper1Revision84.lower_bound_on_equilibrium`) |

`price_rate_on_equilibrium_measure`, `error_record_two_stage_measure` and `price_record_two_stage_measure` are the same results
with the parameters of Revisions 84 (`a, t, c`, search floor `f`, free shock variances); part (i) there has the better exponent of
the search floor, `γ(f)`. The two-stage theorems there also state that the grid mesh is at most `1/n`.

`theorem_7_4_witness`: a population without atoms, a fundamental with independent Gaussian changes and a stationary equilibrium
process for which all hypotheses hold together, for all primitives with `D_min < 1`, every `r̄ ∈ (0, 1)` and `θ ≥ 0`.

What stays as in the finite theorems: failure probabilities are outer measures; a record on which the estimator is undefined
counts as a failure; `h` is the harmonic measure of Revision 46, and Kakutani's identification with Brownian motion stays a
citation. The general bound uses the finite theorem with slope margin `ν/2`.
