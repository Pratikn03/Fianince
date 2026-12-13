# Revision 95e: correspondence note

Strategic relabeling, evasion and the choice of an audit trail (12 December 2026). Covers Supplement Propositions S9.3
(`n:relabel`) and S22.1 (`n:relabelmain`) and Technical Appendix T3.1 (`prop:endogenous_kappa`), T3.2 (`prop:strategic`), T4.1
(`cor:relabelstatics`), T4.2 (`prop:relabelK`), T4.3 (`cor:relabelspacing`), T4.4 (`thm:relabelgeneral`) and T4.5 (`prop:choice`).
Namespace `Paper1Revision95E`; files `PublicationRevision95e1.lean` to `95e7.lean`, in this order. Every declaration compiles with
`-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision95eAxioms.lean`,
129 theorems). The files were written with an AI tool; this note compares them with the printed text and is not independent
review.

## What was there before

Revision 60 solves the two-class game with the best response and the optimal policy inside the definitions. Revisions 3, 4 and 5
hold the inequalities for one class of the many-class games and the comparisons of the closed forms. `Paper1ClaimRepairs` holds
the scalar inequalities of T3.1 and T3.2, `Paper1ChoiceTargetK` the steps of T4.5 for given spacings, Revision 73 the
finite-sample bound of the tagged estimator. The many-class games, their values and the limits were not stated in Lean.

## The games, and which strategies are covered

- Two classes (`95e1`). The supervisor posts `0 <= theta_H <= theta_B <= 1`. A harmful trader picks a share in `[0, 1]`; `IsRoute`
  says that the share maximizes its payoff. `tagLevels`, `uniformLevels`, `auditLevels` are the welfare levels that can be reached;
  `V_C` (`gainTags`) and `V_A` (`gainAudit`) are differences of their suprema. `IsTagOptimum` compares a policy with all policies.
- Many classes (`95e3`, `95e4`). The supervisor posts any `x` in `[0, 1]^K`. A class picks one label of its channel set and a share;
  `IsReply` says that the pair is at least as good as every other pair. `IsSelection` is a fixed choice of one best response for
  every class and every policy. `W_C` is the supremum over policies for such a selection, and every result holds for every
  selection. Best responses and selections exist (`exists_reply`, `exists_selection`).
- Policies and routing are deterministic, and a class uses one label, as in the printed text. In the two-class game the best
  response is unique. In the many-class games it need not be, which is why a selection is fixed. No attainment of `W_C` is
  claimed; it is a supremum, as printed. `W_N`, `W_A` and the coarse value are attained (`appendix_T4_4_maxima`).

## Printed clauses

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| S9.3(i) | `supp_S9_3_i` | none; also that no other share is a best response |
| S9.3(ii), welfare without disclosure and under the trail | `supp_S9_3_ii_levels` | none; under the trail also without `theta_H <= theta_B` |
| S9.3(ii), `n-bar >= 0` | `supp_S9_3_ii_nonneg` | none; also: every optimum has the printed gap, and `theta_B = 1` is forced if `n-bar > 0` |
| S9.3(ii), `n-bar < 0` | `supp_S9_3_ii_neg` | none; the printed policy is the only optimum |
| S9.3(ii), hiding share | `supp_S9_3_ii_share`, `supp_S9_3_optimum_exists` | none; at every optimal policy, not only the printed one |
| S9.3(iii), shape of `V_C` | `supp_S9_3_iii_shape` | none; `V_A` is also shown to be the gain of the trail |
| S9.3(iii), fixed costs | `supp_S9_3_iii_costs` | `F_C <= F_A` is not needed; "if" is "if and only if"; the cutoff is the one `c*` with dominance exactly for `c_R < c*` |
| S22.1(i), (ii), (iii) | `supp_S22_1_i`, `supp_S22_1_ii`, `supp_S22_1_iii` | none; `F_C <= F_A` is not needed |
| T3.1(i) | `appendix_T3_1_i` | none. `appendix_T3_1_i_model`, `modelCovariance_merged`: in the closed loop, equal merged measures do give the same autocovariances at every impact. `selection_matters`: one map with two impacts |
| T3.1(ii), the bound | `appendix_T3_1_ii` | the rule is Lipschitz on any set that contains the values of both maps; only one map needs to be Lipschitz |
| T3.1(ii), the order | `appendix_T3_1_ii_order` | one constant for all spacings, intervals, rules and maps |
| T3.1(ii), threshold rule | `appendix_T3_1_ii_threshold` | example with positive variances that do not depend on impact, discrepancy exactly `D^(2K-1)`, unique impacts `1` and `2` |
| T3.2(i), instrument matrix | `appendix_T3_2_i_matrix` | square-integrable prices and flows; reporting errors centered and independent of the price at each date (weaker than of the whole path). The sub-account errors need not be independent of each other |
| T3.2(i), the sum | `appendix_T3_2_i_identity`, `_consistent`, `_sum_error`, `_sum_not_exact` | consistency of each estimate is the printed hypothesis. "Has sampling error" is read as: the sum of independent estimates, one of them not constant, is not almost surely equal to `w`; and the error is bounded at every sample size with probability `1 - M eta` |
| T3.2(i), shares, vanishing accounts, ownership | `appendix_T3_2_i_share`, `_vanishing`, `_ownership` | none; ownership: one owner who splits and `M` owners with one rate give the same flows, so no rule tells them apart |
| T3.2(ii), unprofitable camouflage | `appendix_T3_2_ii_unprofitable` | gross profit and cost are integrable, so that both expectations exist. Also: with a variance of at least `v D^-(4K-2)` camouflage is unprofitable at all small spacings |
| T3.2(ii), variance requirement | `appendix_T3_2_ii_variance`, `_endogenous` | the "additional model" is: noise uncorrelated across dates, a fixed price path, and instruments with `Q <= mT`, `abs D >= D0 T^2`, `abs A11 + abs A21 <= A T`. Without exogeneity a bounded report error misleads the estimator at every sample size |
| T3.2(iii) | `appendix_T3_2_iii_bound`, `_aggregate`, `_needs_bound` | none; the memory may change with `gamma` |
| T4.1(i), (ii), (iii) | `appendix_T4_1_i`, `_ii`, `_iii` | interior means `alpha g <= 1` (`n-bar >= 0`) or `s_B g <= chi` (`n-bar < 0`), at both values compared. A change in the harm moves `n-bar`; `n-bar >= 0` is asked at both values. In (iii) the monotonicity in `c_R` and `b` is shown everywhere |
| T4.2(i) | `appendix_T4_2_i`, `psi_isGreatest` | none; "exactly when" |
| T4.2(ii), (iii), (iv) | `appendix_T4_2_ii`, `_iii`, `_iv` | shares are nonnegative; that they sum to one is not used. The limits hold for every family of selections |
| T4.3 | `appendix_T4_3_bound`, `_two`, `_audit` | at least two classes, distinct `s_j` and `c_0 > 0`, which the text implies. Neighbors: no class strictly between |
| T4.4 (i) to (iv) | `appendix_T4_4_i` to `appendix_T4_4_iv` | `GeneralPrimitives` lists the printed assumptions and nothing else; `L_j >= 0` is derived |
| T4.4, the example before the theorem | `stability_externality` | `chi, w, lambda >= 0`, as the example means |
| T4.5(i) | `appendix_T4_5_i` | none |
| T4.5(ii), shape | `appendix_T4_5_ii_shape` | none. "Returns toward zero from below" is read as: negative, with limit zero |
| T4.5(ii), the interval | `appendix_T4_5_ii_interval` | `F >= 0`, `c >= 0` |
| T4.5(iii) | `appendix_T4_5_iii`, `appendix_T4_5_example` | `F >= 0`, `c >= 0`. The interval never shrinks as `M` grows; it grows strictly if `F > 0` and it is nonempty at the larger `M` |

## What is not here

- Statements of scope are rows of kind MODEL in the ledger, not theorems: that the dealer rule is not a general equilibrium, and that
  neither the variance requirement nor the execution bound is established for arbitrary strategic orders.
- That the sub-account estimates are consistent, and their order `T^(-1/2)` (named in the proof of T3.2, not in the statement), rest
  on the limit theorems of Proposition S5.2(a). Here consistency is a hypothesis, as printed, next to a finite-sample bound.
- T3.1 claims no existence of a fixed point, and neither does Lean.
- The sentence of T4.3 that the limit is the one of main Theorem 6.1 (`n:cost`) is a cross-reference.
- T4.5: if `F = 0` the interval does not depend on `M`, so "it widens as `M` grows" is then true only in the weak sense.
