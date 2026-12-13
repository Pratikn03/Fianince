# Revision 88: correspondence note

Main Theorem 5.3 (`n:thm_eqreduced`), Online Supplement Theorem S3.2 (`thm:eqreduced`) and Theorem S4.3 (`thm:minphase`), 12 December 2026.
Namespace `Paper1Revision88`; files `PublicationRevision88a.lean`, `88b`, `88`, `88c`, `88d`. Every declaration compiles with `-DwarningAsError=true` and
depends only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision88Axioms.lean`, 85 theorems). The files were written with an
AI tool; this note compares them with the printed text and is not independent review.

Definitions. `InventoryEq a A sF sX κ D V w r`: the three equations of Main Theorem 5.1(i), `D ≠ 0`, `D ≠ r_i`, and Schur stability
(`SchurStable`: every eigenvalue of the state transition of Revision 59 has modulus below one). `Primitives`: `0 ≤ ā < 1`, `A, σ_F, σ_ξ > 0`.
`kappaLow`, `kappaHigh`: the two roots of the dealers' quadratic. `populationTap`: the autoregressive coefficients of the reduced form.
`mergedWeight univ r w ρ`: the mass of the merged measure at `ρ`. Populations are finite.

| Printed clause | Lean name | Hypotheses that differ from the printed ones | Stays on paper |
|---|---|---|---|
| 5.3(i) | `main_5_3_i` | none (`η_i ≠ 0`; weights of any sign; any path, any initial state) | - |
| 5.3(ii) | `main_5_3_ii` | none | - |
| 5.3(iii), `M ↔ M̃` one-to-one and `Υ_D > 0` | `effective_measure_iff` | none | - |
| 5.3(iii), autoregressive form with a convergent series | `autoregressive_form`, `InventoryEq.phi_zero` (`φ_0 = 1 + ā - D`) | memory rates in `[0,1)`; identity in `L²` | - |
| 5.3(iii), the record identifies `D`, `a*`, `κ*`, `M` | `main_5_3_iii` | "the record identifies" is read as: if two equilibria give records with the same law at every length, the objects agree. The process is `StationaryPath` (Revision 82) with independent Gaussian flow shocks. Weights may have any sign | - |
| 5.3(iii), "`M` remains the minimal identifying functional" | `main_5_3_iii` part 2 (laws agree iff `(D, M)` agree); `main_5_3_iii_principal` (laws agree iff `M` agrees) | the second form assumes positive weights and the principal root in both economies; without a root the sentence fails (`same_population_two_laws`), see below | the choice of the root in the printed sentence |
| 5.3(iv) | `main_5_3_iv` (each experiment records `T` prices, `c` free of `T`), `main_5_3_iv_full` (each experiment records the whole response); with an explicit stability level, `main_5_3_iv_uniform`, `main_5_3_iv_full_uniform` | "small `Δη`" is `Δη ≤ Δ₀`, with `Δ₀` and `c` fixed before `Δη`, the variances, `N` and the test | - |
| S3.2(i) | `supp_S3_2_i_all` | none (`κ ≠ 0` is derived in `InventoryEq.kappa_ne`; rates below one). The transfer function is given as an identity of formal power series in `1/z` | - |
| S3.2(ii) | `supp_S3_2_ii_all` | none | - |
| S3.2(iii) | `supp_S3_2_iii`, `main_5_3_iii` | none | - |
| S3.2(iv), realization and branch | `supp_S3_2_iv_realization`, `supp_S3_2_iv_branch`, `main_5_3_iv_uniform` | none | - |
| S3.2(iv), upper bound for an observer who knows `D` | `supp_S3_2_iv_upper`, `supp_S3_2_iv_sample` (with `reset_recovery`, the bound of Theorem S4.2 for rates and weights) | the estimate is any ordered representation of the estimated moments with nonzero weights; it exists on the event. Sub-Gaussian noise with variance proxy `σ²` | - |
| S4.3(i) | `supp_S4_3_i`; degenerate cases `supp_S4_3_i_anchor`, `supp_S4_3_i_zero_rate` | stability stated for the recursion, poles derived | - |
| S4.3(ii) | `supp_S4_3_ii` | none; knowledge of `a` is not needed | - |

How 5.3(iii) is proved. `taps_identified` (Revision 88a): two absolutely summable autoregressions (any signs, no bound on the sum of the
coefficients) with the same covariance sequence and positive innovation variance have the same innovation variance, coefficients and impulse
response. `causalPair_of_schur` (Revision 88b) derives the summability from Schur stability. `InventoryEq.record_law` is the law of a record.
A zero innovation variance is excluded by `σ_ξ > 0` and `κ > 0`, and no observation noise is added to the record.

Which root. `low_impact_iff`: a positive solution of the dealers' condition with `D > ā` is the strictly smaller root if and only if
`(κ/D) σ_ξ < σ_F`. `high_impact_iff`: it is the strictly larger root if and only if the inequality is reversed. `dealer_fold_iff`: equality is
the double root. So solving the quadratic alone does not give the low-impact root.

The hypotheses can be met: `equilibrium_of_root` (every admissible root of a positive population is an equilibrium in this sense),
`stationary_equilibrium_exists` (the process exists) and `main_5_3_iv` (the pairs exist).

Remarks on the printed text.

1. 5.3(iii), last sentence, and S3.2(iii), last sentence. With a common `D` the laws of the records agree exactly when the merged measures agree.
   Without a common `D`, `M` does not determine the law: `same_population_two_laws` gives one group (weight `33/215`, rate `728/1075`) and one set of
   dealer primitives with low-impact equilibria at `D = 4/5` and `D = 91/100` whose records have different laws. The sentence needs "at a given root" or
   "on the principal equilibrium"; both versions are proved.
2. In 5.3(iv) "`c > 0` free of `Δη`" needs the stability inequality to hold with a margin that does not depend on `Δη`. `main_5_3_iv` gets the
   margin from `a* + κ* W̃/(1-r_c) < 1` and small `Δη`.
