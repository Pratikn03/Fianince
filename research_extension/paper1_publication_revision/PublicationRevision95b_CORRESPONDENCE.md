# Revision 95B: correspondence note

Online Supplement S5.1 to S5.6 and S8.2, and Main Theorem 7.1(iv) (12 December 2026). Files `PublicationRevision95b1` to
`PublicationRevision95b19`; namespace `Paper1Revision95B`. Every declaration compiles with `-DwarningAsError=true`; the axioms are listed by
`PublicationRevision95bAxioms.lean`. The files were written with an AI tool; this note compares them with the printed text and is
not independent review.

Notation in Lean: `Δ` is the printed spacing, `σ2` and `σf2` are the variances, `T` and `T'` the numbers of dates at which
prices and flows are recorded. `Recovers N T T' σ2 σf2 tol α P` says that some measurable estimate from `N` records is within
`tol` in every coordinate with probability at least `1 - α`, for every member of the class `P`; `leastCount` is the least such
`N`. A Gauss or Gauss-Radau rule is any pair of increasing nodes and positive weights with the printed exactness
(`IsGaussRule`, `IsRadauRule`); both exist for every `K >= 2` (`rules_exist`).

| Printed clause | Lean declaration | Differences |
|---|---|---|
| S5.1(i), ceiling and scale | `supp_S5_1_i_cut` | the maximum is over `[0, 1]`; `a < S` |
| S5.1(i), identity | `supp_S5_1_i_identity` | none |
| S5.1(i), no unconditional rate | `supp_S5_1_i_no_rate` | read as: for one slow group no number of records at a fixed depth recovers the budget |
| S5.1(ii), limits, budgets, ceilings | `two_rules`, `supp_S5_1_ii_budgets` | centre `r_c < 1`; `O` terms with explicit constants |
| S5.1(ii), records | `supp_S5_1_ii_records`, `quartile_exists` | first bound written `(2 z sigma)^2 <= N d^2`; the norm is positive for `T >= 5` |
| S5.1(iii) | `supp_S5_1_iii` | the halted class is the one with the largest contribution; noise variance of prices positive |
| S5.1(iii), label | `supp_S5_4_ii_tie` | a remark on the model; the theorem gives two classes with one largest contribution |
| S5.2, regression | `supp_S5_2_model` | almost surely at every date |
| S5.2, autocovariances, `det Sigma`, (a) | `supp_S5_2_a`, `supp_S5_2_gammas` | none; finite second moments only; no limit theorem is assumed |
| S5.2, own parameters | `supp_S5_2_a` | `limitCov` is a function of `(sigma_f^2, w, r, gamma)` |
| S5.2(b) | `supp_S5_2_b` | stable family: impact, total weight and memories bounded, budget at most `1 - m` |
| S5.2(c) | `supp_S5_2_c`, `supp_S5_2_c_path` | conditional statement: on every measurable set of paths that meet the conditions, failure has probability at most `eta` times that of the set |
| S5.2, last sentence | `supp_S5_2_large_T` | almost surely; proved from the strong law, not from the ergodic theorem |
| S5.2, hypotheses | `supp_S5_2_witness` | existence for every stable economy |
| S5.3(i) | `supp_S5_3_i` | `T >= 2K+1`, `T' >= 2`; confidence above one half; constants also free of `T, T'` |
| S5.3(ii) | `supp_S5_3_ii` | the same; Euclidean ball, which is contained in the sup-norm ball of the same radius |
| S5.3, hypotheses | `supp_S5_3_witness`, `pair_gaps` | for every `K >= 2` and every centre |
| Main 7.1(iv) | `main_7_1_iv` | flows at two dates, prices at `T >= 2K+1` dates; confidence above one half |
| S5.4(i) | `supp_S5_4_i_lipschitz`, `_estimate`, `_budget` | `K >= 2`; `C` free of `K` |
| S5.4(ii) | `supp_S5_4_ii_names`, `_tie`, `_near` | "name" means: the estimated contribution of that class is the only largest one |
| S5.4(iii) | `supp_S5_4_iii_margin`, `_limits`, `_records` | spacings below a threshold; limiting economies stable |
| S5.5(i) | `supp_S5_5_i` | both error probabilities at most 1/4; tagged weights nonnegative |
| S5.5(ii) | `supp_S5_5_ii` | the printed procedure; also for `K' = 1` |
| S5.5(iii) | `supp_S5_5_iii_one`, `supp_S5_5_iii_none` | none |
| S5.5, order of `N*` | `supp_S5_5_count`, `supp_S5_5_witness` | confidence at least 3/4 |
| S5.6(i) | `supp_S5_6_i`, `_i_law`, `_i_adaptive` | probes given in advance or reacting to past prices; the decision may use a private seed |
| S5.6(ii), (iii) | `supp_S5_6_ii`, `supp_S5_6_iii`, `supp_S5_6` | the printed `P` is called `L` |
| S8.2(i), flows and closed loop | `eqProcess_of_stationary`, `eqProcess_loop`, `Paper1Revision55c.cor_eqdisclosure_i` | none |
| S8.2(i), Proposition S5.2 applies | `supp_S8_2_i_clt`, `_bound`, `_finite`, `_large_T`, `_witness` | the family in `_bound` is stated with the effective parameters |
| S8.2(ii) | `supp_S8_2_ii_weights`, `supp_S8_2_ii_rates`, `supp_S8_2_ii_witness` | the pair is the one of Theorem S3.2(iv); the observer knows the dealer primitives, not `D` or the impact; confidence above one half |

Interpretations that a reader of the printed text should check:

* "Fixed confidence" is read as a confidence above one half. With a lower confidence the two-point lower bounds do not hold in this form.
* The number of dates in a reset record is finite. `T = infinity`, allowed in Theorem S4.1, is not covered.
* The upper bounds in S5.3 and S8.2(ii) use the prices at the first `2K + 1` dates and the flows at the first two.

What stays on paper: no printed clause of these statements. The supplement's paragraph "Machine check" after Proposition S5.2 says that
statement (a) and the order of the bounds along a stationary path are not machine-checked; with these files they are.
