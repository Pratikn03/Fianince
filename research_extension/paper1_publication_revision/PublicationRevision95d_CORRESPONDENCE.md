# Revision 95D: correspondence note

Online Supplement S1.1, S10.1, S10.2, S10.3, S15.1, S20.1 and S22.3; Technical Appendix T1.1, T1.3, T1.4, T7.1, T7.2, T8.1, T8.2, T8.3,
T9.1, T15.1, T16.1, T17.1 and T21.1(i),(ii); and the sniping remark after T7.2. 13 December 2026. Namespace `Paper1Revision95D`, files
`PublicationRevision95d1.lean` to `95d17` and `95d19` (`95d18`, on Main Theorem 7.3(iv), is a separate addition and is not described
here). Every file compiles with `-DwarningAsError=true`, and the theorems listed below depend only on `propext`, `Classical.choice` and
`Quot.sound` (`PublicationRevision95dAxioms.lean`). The files were written with an AI tool. This note compares them with the printed text
and is not independent review. The same clauses, row by row, are in `validation/paper1/lean_full/obligations/rev95d.json`.

Compile order: 1, 2, 3, 4, 5, 6, 10, 8, 7, 11, 12, 13, 9, 14, 15, 16, 17, 19.

Standing objects. `StationaryLoop` (Revision 85) is a solution of the pricing error and the signals on the whole time line with bounded second
moments. `WhiteShocks P e v` are centered uncorrelated shocks of variance `v`; `GaussianShocks` are independent Gaussian ones.
`PositiveLoop`: `a ≥ 0`, `κ q_i ≥ 0`, `r_i ∈ [0,1)`, budget below one. `ShocksAreNews`: each shock is uncorrelated with earlier prices and
signals.

## Online Supplement

| Printed clause | Lean | Differences and what stays on paper |
|---|---|---|
| S1.1(i) | `supp_S1_1_i`, `supp_S1_1_i_gain` | Stated in a space of square-integrable variables: the filter is the orthogonal projection on what the desk has seen. That this is the conditional mean for Gaussian variables is not stated in Lean. The desk starts in the steady state. |
| S1.1(ii) | `supp_S1_1_ii`, `supp_S1_1_ii_need_not` | `H ≥ 0`. The last clause is shown by one policy (the sign of the learned value) that is not affine in the state. |
| S10.1(i) | `supp_S10_1_i`, `truncated_certifies` | `T_g(ε)` is assumed to exist (the tail bound reaches `ε/2` at some depth). |
| S10.1(ii) | `supp_S10_1_ii` | None. |
| S10.1(iii) | `supp_S10_1_iii` | Populations are those for which the answer is defined (`g` integrable). Any depth is allowed. |
| S10.1(iv) | `supp_S10_1_iv_duality`, `_iv_cost`, `modulus_of_certifies`, `affine_certifies`, `supp_S10_1_iv_sandwich`, `modulusAtMost_iff` | `N = 0` is allowed; the modulus condition is then read as a bound for every `δ`. The counts take values in the natural numbers with infinity. |
| S10.2 | `supp_S10_2_iff`, `supp_S10_2_cost`, `supp_S10_2_taylor` | `W̄ > 0` is needed: for `W̄ = 0` the left side of the equivalence holds for every `g`. The cost is stated for `ε ≤ 1/2`, so that `log(1/ε)` is bounded below. |
| S10.3 | `supp_S10_3`; Revision 62 `sep_minimal_counts_unbounded`; Revision 52 `pair_taps_gap_l1` | The tap experiment is at any large enough depth. The constant is positive when `a` is not zero. |
| S15.1 | `supp_S15_1`, `_separates`, `_normalized`, `_reinstated`, `_equal_share_example` | The linear response of impact is part of the hypothesis, as printed. Turnover shares do not enter the change. The example has two securities at which the flow of the banned class has the same variance, so the same share of turnover for Gaussian prices, and different sums; the step from equal variance to equal shares is in words. |
| S20.1(i), S22.3(i), series | `supp_S20_1_desk`, `signal_moments`, `supp_S20_1_i_series` | "Stationary reference prices" is the structure `ReferenceLaw`: covariances that decay geometrically and a spectrum bounded away from zero. The rates are not in this revision (Revision 95H). |
| S20.1(i), tax | `supp_S20_1_i_tax` | White-noise reference prices, as printed. |
| S20.1(ii), split | `supp_S20_1_ii` | Same reference law. The rate, and the remark on a negative net reduction, are not in this revision (Revision 95H). |
| S20.1(iii), S22.3(ii) | `supp_S20_1_iii`, `exit_incidence`, `reference_smooth`, `supp_S20_1_iii_reference` | The first takes `V` and `T` as twice differentiable functions near the threshold; the last proves this for the moments of a reference law, with `T = √(2D/π)`. The reset model is the one of Main Theorem 7.2's hard pair, with any record length. The constants are fixed before the spacing. |
| S20.1(iv), S22.3(iii) | `supp_S20_1_iv`, `cap_incidence`, `supp_S20_1_iv_reference` | As for the exit. Deciding whether the cap binds is the test between the two populations: in the first it binds for no group, in the second for exactly one. |

## Technical Appendix

| Printed clause | Lean | Differences and what stays on paper |
|---|---|---|
| T1.1 | `appendix_T1_1_i`, `_ii`, `_iii` | Identification of the safe set means that it is one function of the observation law. Rules may be randomized. |
| T1.3 | `appendix_T1_3_i`, `_ii` | None. |
| T1.4 | `appendix_T1_4_dominates`, `_value`, `_unique` | The cost is continuous, convex and invariant on `[0,1]^K` only. |
| T7.1 | `appendix_T7_1_fill`, `_i`, `_i_split`, `_ii`, `batchMarket_exists` | The cap may be any function of the two totals. |
| T7.2, conjecture | no row is marked proved | `batch_per_unit_rule`: the claim holds under every clock when each unit of weight follows any causal rule of its memory rate, the past prices and the closing times. `batch_size_rule_counterexample`: it fails for a rule that cancels small orders. The conjecture does not say which rule maps a population to the orders standing at the close, so neither theorem is the printed statement. |
| Sniping remark | `sniping_exponential`, `_jitter`, `_window`, `_share` | "Rises as the window runs" is proved as: the conditional probability is nondecreasing in the time spent in the window. |
| T8.1 | `appendix_T8_1`, `appendix_T8_1_mixture` | Quantities take values in `[0, ∞]`, so no finiteness is assumed. The regret bound is at every path at which the mixture density is finite, which is almost every path. |
| T8.2(i) | `appendix_T8_2_i` | None. The news need not be Gaussian. |
| T8.2(ii), oracle and projection | `appendix_T8_2_ii_oracle`, `appendix_T8_2_ii_projection` | Uncorrelated shocks suffice. |
| T8.2(ii), fitted predictor | none | The rate is Proposition 2 of Ing and Wei (2005), which is cited and not formalized. Open. |
| T8.3 | `appendix_T8_3`, `appendix_T8_3_rate` | Integrability of the log-loss is proved, not assumed. |
| T9.1(i) | `appendix_T9_1_i`, `_i_example`, `_i_gaussian`, `_i_walk` | The random walk has independent innovations with a common law without atoms, and the pricing error at each date is independent of the walk up to that date. |
| T9.1(ii) | `appendix_T9_1_ii_fisher`, `appendix_T9_1_ii_divergence` | The bound on the unrounded record is a hypothesis, as printed. |
| T15.1(i) | `appendix_T15_1_i_exists`, `moments_of_law`, `appendix_T15_1_i` | Existence is proved by monotonicity and the Knaster-Tarski theorem; the paper uses Brouwer's theorem. |
| T15.1(ii) | `appendix_T15_1_ii_prepolicy`, `_any`, `_budgets`, `deskScale_optimal` | "The law depends only on the ratios" is proved as: the chosen scales depend only on the ratios, and the loop contains the parameters only through the scales. |
| T15.1(iii) to (v) | `appendix_T15_1_iii`, `_iv`, `_iv_limit`, `_v`; Revision 86 `main_7_2_i` | (v) uses the fitted budget, the length and the conditions of Main Theorem 7.1(i). |
| T16.1(i) | `appendix_T16_1_i_recursion`, `_i_identify`, `_i_rescale`, `_i_law`, `impactAR_of_measure` | Equality is path by path from zero states, for every probe and news path. The law of a stationary record is given for Gaussian news. |
| T16.1(ii), (iii), (iv) | `appendix_T16_1_ii`, `_iii`, `_iii_rate`, `_iv` | (ii) is the identity of the two models; results of the main text are then applied to it one at a time, as in `_iii_rate`. |
| T16.1(v) | `appendix_T16_1_v`, `_v_common`, `_v_distinct` | Equal prices and signals path by path, and equal stationary solutions, instead of equal joint laws. This is stronger. |
| T16.1(vi) | `appendix_T16_1_vi_necessary`, `_vi_iff`, `_vi_insufficient`, `_vi_insufficient_law`, `_vi_smallGain` | A stationary law is a stationary solution whose shocks are uncorrelated with earlier prices and signals. Without that condition an explosive root can also have a (two-sided) stationary solution, so the printed clause needs this reading. |
| T17.1(i), (ii) | `appendix_T17_1_gain`, `_i`, `_i_equality`, `_ii` | None. |
| T17.1(iii) | `appendix_T17_1_iii`, `_iii_nonlinear`, `_iii_best`, `_iii_regression`, `minute_process_exists` | "Linear function of the record" is the closed linear span of prices and signals. A variable of zero variance has no correlation and is excluded. The regression result covers every choice of coefficients, so also the population coefficients. |
| T17.1(iv) | `appendix_T17_1_iv` | Impact one, so that the scale is the budget. |
| T21.1(i) | `appendix_T21_1_i_compatible`, `_bound`, `_interval`, `_law` | Compatibility is stated for the autoregressive coefficients; `_law` proves that equal laws of all stationary Gaussian records mean equal coefficients and equal news variance. Impact is absorbed in the weights. |
| T21.1(ii) | `appendix_T21_1_ii_bound`, `appendix_T21_1_ii_unbounded` | None. |
| T21.1(iii) | not covered here (Revision 95G) | `appendix_T21_1_iii_closed` (file 17) proves only that the inequality of the paper survives a larger `ā` and a larger `ϱ`. |

## Corrections after a check of the statements (13 December 2026)

- S20.1(ii): `supp_S20_1_ii` takes the scale without a charge as the old scale. The print changes the cycle at a small charge, so the old scale
  carries the charge too. The printed form is in Revision 95H.
- S20.1(i), (ii) and S22.3(i): the rates have their own rows in `rev95h.json`.
- S15.1: `supp_S15_1_equal_share_example` is an algebraic example, not an economy of the setting; the row no longer cites it.
- S20.1(iv), "applies to estimating the reduction": an estimator within half the gap in both populations gives a test, so the bound
  covers it; see Revision 95H for the statement.
