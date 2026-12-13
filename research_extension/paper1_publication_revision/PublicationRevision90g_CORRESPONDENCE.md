# Revision 90g: correspondence note

Additions to Revisions 88 and 90 (13 December 2026). File `PublicationRevision90g.lean`, namespace `Paper1Revision90`. It compiles with
`-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision90gAxioms.lean`, 13 theorems). The file was
written with an AI tool; this note compares it with the printed text and is not independent review.

| Printed clause | Lean name | Reading and hypotheses |
|---|---|---|
| 5.3(iii), last sentence ("`M` remains the minimal identifying functional of equilibrium prices"); S3.2(iii), last sentence | `main_5_3_iii_sentence` | A statement about the population. Positive weights, rates in `[0,1)`, given dealer primitives. `IsEquilibriumLaw … κ D L`: `L` is the family of laws of the pricing-error records of a low-impact stationary equilibrium with impact `κ` and `D` above `ā` and every rate. Equal merged measures: the same laws, with the same `κ` and `D`. One common law: equal merged measures. If the population has a low-impact equilibrium, the two sets of laws are equal if and only if the merged measures agree |
| the same, choice of the probability space | `equilibriumLaw_of_process` | the space in the definition is no restriction |
| 7.3(iii), "the hard pairs of Theorem 5.3(iv) are of this form" | `hardPair_form_window`, `hardPair_parameters` | `g(r) = (D₀-r)/(D₀(1-a*))`, `D₀ = 1-κ*W̃/(1-a*)`: positive on the whole window under the stability condition of 5.3(iv). `D`, `ā`, `κ`, `A` and `g` do not depend on `Δη` or on the center |
| 7.3(iii) along these pairs | `hardPairs_end_close` | one `Δ₀` and one `C` for all spacings; the slope and gap hypotheses of 7.3(iii) remain |
| 5.3(iv), S3.2(iv), sample size, randomized tests | `main_5_3_iv_randomized`, `main_5_3_iv_uniform_randomized` | any measurable `φ : record → [0,1]` with `∫ φ ≤ 1/4` and `∫ (1-φ) ≤ 1/4`; the pairs and the constant of `main_5_3_iv_uniform`, here written out; finite and complete records |
| S16.1, sample size, randomized tests | `supp_S16_1_randomized`, `supp_S16_1_finite_randomized` | as `supp_S16_1` and `supp_S16_1_finite`, with the constants of `principal_barrier_gap` |

`M` does not single out one law: one population can have several low-impact equilibria (`Paper1Revision88.same_population_two_laws`). It determines the
set of them.

Randomized tests are reduced to rejection regions by `threshold_set`: some level set `{φ > t}` has a sum of errors no larger than that of `φ`.
