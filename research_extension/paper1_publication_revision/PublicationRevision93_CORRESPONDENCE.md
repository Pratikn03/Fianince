# Revision 93: correspondence note

Main Theorem 6.2 (displayed bounds and part (i)) and Main Theorem 7.3(iv) for a general population (12 December 2026). Files
`PublicationRevision93.lean` and `PublicationRevision93b.lean` (witnesses); namespace `Paper1Revision93`. Every declaration compiles
with `-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound`
(`PublicationRevision93Axioms.lean`, 16 theorems). Written with an AI tool; not independent review.

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| Theorem 6.2, both displayed bounds | `main_6_2_measure`, first conjunct | none that narrows. `M` is any finite positive Borel measure on `[0, r̄]`; `𝔪 < 1` and `r̄ > 0` are not needed; `L ≥ 1` is explicit; `σ` is the variance |
| Theorem 6.2(i), the budget | `main_6_2_measure`, second conjunct | as printed, with `r̄ > 0` (needed for `log(1/r̄)`) and the threshold `T ≥ 128 L²/(𝔪⁴β)` already assumed |
| Theorem 6.2(ii), composition | not here | asks for a vector of `K` groups; finite as printed (Revisions 40d, 85) |
| "The news variance does not enter" | `main_6_2_measure` | `σ` is arbitrary and occurs in no bound |
| Theorem 7.3(i), the formula for `S*_θ` | `post_cut_budget_measure` | the budget of the reduced form of `θ M` at any root `R > b` of `F(·; θ)` |
| Theorem 7.3(iv), `φ_0 = 1 + ā - D` | `main_7_3_iv_measure`, first conjunct | none |
| Theorem 7.3(iv), the rate | `main_7_3_iv_measure`, second conjunct | `ā ≥ 0`, `A, σ_F, σ_ξ > 0` are explicit. `Λ_0 > 0` is not assumed (it follows when the class is not empty). `D` may be any root of `F(·; 1)` in the range, not only the largest; `θ ≥ 0` instead of `θ ∈ [0, 1]`; the slope bound is used on the open interval only |
| `D_θ` is the principal root | `post_cut_root_largest` | derived from the slope bound |
| `κ_-(D)` and `F(D; θ)` as printed | `lowImpact`, `lowImpact_eq_dealerImpact`, `printedClass_iff` | `PrintedClass` is `MeasureCutClass` with `t = 2Aσ_Fσ_ξ`, `c = 2Aσ_F²`; `printedClass_iff` writes it out |
| constants depend on the bounds only | quantifier order | `C` and `T₀` are chosen before the probability space, the population, the roots and the process |

`error_rate_gaussian_measure` and `error_rate_on_equilibrium_measure` give 7.3(iv) with failure probability `β` for every
`β ∈ (0, 1)`.

Witnesses. `cut_class_witness`: for all primitives with `D_min < 1`, every `r̄ ∈ (0, 1)` and every `θ ≥ 0` there are positive
margins for which a multiple of the uniform population on `[0, r̄]`, which has no atoms, is in the class and drives a stationary
equilibrium. `passive_class_witness`: the same for Theorem 6.2. `small_population_in_class`: every population on `[0, r̄]`
is in the class after multiplication by any small enough number.

What stays as in the finite theorems
- Probabilities of failure are outer measures of the failure event; measurability of the event is not claimed.
- A record on which the estimator of 7.3(iv) is undefined counts as a failure, so the statement holds for any fallback.
- The estimator is `Paper1Revision40.errorCutFromRecord` (least squares, projected pre-cut root, largest root of the plug-in equation).
- The bound for a general population uses the finite theorem with slope margin `ν/2`. The constants are therefore those of the
  finite theorem for `ν/2`.

Still on paper: nothing of these clauses. Part (ii) of Theorem 6.2 is outside the scope of this revision.
