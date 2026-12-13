# Revision 86f: correspondence note

The confidence level in Theorem 7.5(ii), and randomized tests in the lower bounds of Theorems 7.1 and 7.5 and
Proposition 7.2 (12 December 2026). File `PublicationRevision86f.lean`, namespace `Paper1Revision86`. Every declaration
compiles with `-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound`
(`PublicationRevision86fAxioms.lean`, 9 theorems). Written with an AI tool; not independent review.

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| 7.5(ii), "from one passive record in each regime at rate `O(e^-2 beta^-1 log^2(1/e))` with probability `1 - 4 beta`" | `main_7_5_ii_passive_rate` | `e <= 1`, `beta <= 1`; the logarithm is written `1 + log(1/e)`; `T_0`, `T_1` count the usable rows, the records have `T + L` observations, and the depth `L` depends on `e` only. `C` is fixed before `e` and `beta` and depends on `(kappa, m, rbar, Wbar)`. The two records may depend on each other |
| 7.1(ii), 7.1(iii), 7.2(ii), 7.5(i), halting the largest group, both errors at most `1/4` | `main_7_2_ii_randomized` | none beyond those of `main_7_2_ii`; same constants |
| 7.1(ii), 7.1(iii), 7.2(iii), 7.5(i), memories below a cutoff, both errors at most `1/4` | `main_7_2_iii_randomized` | none beyond those of `main_7_2_iii`; same constants |
| the same for any two rules with equal moments below `2K - 1` | `matched_pair_randomized` | not printed |

A randomized test is a measurable `phi : record -> [0, 1]`, the probability of deciding for the second economy; its errors are
`E_1 phi` and `E_2 (1 - phi)`. A rejection region `A` is the case `phi = 1_A`. The text says "with both errors at most 1/4" and
does not say whether tests may be randomized; `main_7_2_ii` and `main_7_2_iii` (Revision 86b) cover rejection regions only.

How it is proved: `Paper1Revision53b.kl_lower_bound_randomized_test` gives divergence at least `1/2` for such a test
(`kl_of_randomized`). `stationary_matched_length_of_kl`, `reset_matched_count_of_kl` and `tap_record_lower_of_kl` repeat the
proofs of `Paper1Revision41.stationary_matched_length`, `Paper1Revision41.reset_matched_count` and `tap_record_lower` from that
bound instead of from a rejection region.

`main_7_5_ii_passive` (Revision 86b) is unchanged. There the constants are chosen after `beta`, so it does not state the
printed dependence on `beta`.
