# Revision 78: correspondence note

Blind panel of 5 December 2026 (AI review passes, not independent review), defects R1-019, R1-020 and R1-021 of the
mathematics reviewer. Every declaration below compiles with `-DwarningAsError=true` and depends only on `propext`,
`Classical.choice` and `Quot.sound` (`PublicationRevision78Axioms.lean`).

| Paper statement | Lean declaration | Same claim? | Difference |
|---|---|---|---|
| Main Theorem 7.7(iv), Supplement Theorem S9.5(iii): the gain of any price-based policy is strictly below `V*` at every `N`, at every exponent `n > 2` | `Paper1Revision78.recordvalue_iii_strict_general` | yes, for integer `n ≥ 3` | the paper's benchmark `n = 4` was already checked (`recordvalue_iii`); non-integer `n` is not covered |
| Main Theorem 7.7(iv): an owner-linked record costing `F_A < V*` is strictly better once `N` is large, at every exponent | `Paper1Revision78.recordvalue_iii_choice_general` (with `bound_tendsto_zero`) | yes, for integer `n ≥ 3` | the threshold `N₀` is shown to exist; for `n = 4` the explicit threshold of `recordvalue_iii` remains |
| Main Theorem 6.1(i): two `K`-group economies with rates in `r_c + Δη[-1, 1]` whose merged measures match moments `0, …, 2K-2`, passive lower bound | `Paper1Revision78.thm61_passive_window` | yes | the conclusion now states the nodes in `[-1, 1]` and the matched moments, which the cited declaration `p1_thm_passive_cost_gauss_radau_every_K` proved but did not state |
| Main Theorem 6.1(ii): the same pair, reset lower bound and response gap | `Paper1Revision78.thm61_reset_window` | yes | as above, for `p1_thm_kcohort_gauss_radau_every_K` |
| Main Theorem 7.3(iv): the hypotheses can all hold | `Paper1Revision78.thm73iv_nonvacuous` (with `convSeq`, `convSeq_succ`) | yes | a one-group population (the example of Revision 38g) meets every hypothesis of `uniform_finite_population_error_rate`, including an innovation sequence defined by recursion |

Not covered here: a population meeting the hypotheses of the declarations cited for Main Theorem 7.3(iii)
(`p1_eqcut_iii`) and 7.5(iv) (`thm_7_5_iv_power_rate`) with a nonempty removed class; the supplement's claims register (Table S10) states that no non-vacuity witness is given for these two rows.
