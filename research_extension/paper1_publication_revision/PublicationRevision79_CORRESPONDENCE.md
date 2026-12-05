# Revision 79: correspondence note

Blind panel of 5 December 2026, round 2 (AI review passes, not independent review), defect R1-011 of the mathematics
reviewer. Every declaration below compiles with `-DwarningAsError=true` and depends only on `propext`,
`Classical.choice` and `Quot.sound` (`PublicationRevision79Axioms.lean`).

| Paper statement | Lean declaration | Same claim? | Difference |
|---|---|---|---|
| Main Theorem 7.4(i): from prices alone the estimator attains `(log T)^4 T^{-γ/2}` with probability at least `1 - β` | `Paper1Revision79.price_rate_equilibrium_variance` | yes, for finite populations | composes `Paper1Revision34.uniform_finite_population_price_rate` with `population_innovation_variance_band`: the innovation variance of the price record is its equilibrium value `(κ(D)/D)² σ_ξ²`, and the band hypothesis `σ ∈ [σLo, σHi]` of the cited declaration is derived, not assumed |
| Main Theorem 7.4(iii), price record (exponent `h(D_θ)`) | `Paper1Revision79.price_record_exact_rate_equilibrium_variance` | yes, for finite populations, for the grid-search estimator of the cited declaration | composes `Paper1Revision50.price_record_exact_rate_harmonic` with the same band lemma |
| (helper) the band `[(c/2)² σ_ξ², (c/t)² σ_ξ²]` is nonempty | `Paper1Revision79.equilibrium_band_ordered` | n/a | `t < 1` follows from `a + t < f < 1` |

The earlier declarations stay cited; the paper's Table T6 and Table S8 rows for Theorem 7.4 now name these two.
