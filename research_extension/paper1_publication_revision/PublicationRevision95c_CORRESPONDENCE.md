# Revision 95c: equilibrium fragility, rents, halts, minimax policy, surveillance games, audits

Files `PublicationRevision95c1.lean` to `PublicationRevision95c10.lean`, namespace `Paper1Revision95C`. The axiom list is in
`PublicationRevision95cAxioms.lean`. The statements were compared with the TeX by the author of these files only; nobody else has
checked them. Names without a prefix are in `Paper1Revision95C`.

## Table

| Printed clause | Lean | Differences from the print |
|---|---|---|
| S8.1, hypotheses | `FragilityData` | Adds the standing range `0 <= r_i < 1` of the memory rates and at least one group |
| S8.1(i) threshold, existence below, none above, at most two roots, one local maximum, principal branch | `supp_S8_1_i`, `principal_hasDerivAt` | The equilibrium is `InventoryEq` of Revision 88 (the system and Schur stability). The branch is the largest root; it is continuous on `[0, lambda_crit]` and differentiable inside |
| S8.1(i) strict convexity of `F_-` | `supp_S8_1_i` for `lambda > 0`; `supp_S8_1_i_zero_not_convex` | **False at `lambda = 0`**, which the theorem allows: `F_-(D; 0) = D - 1` |
| S8.1(ii) | `supp_S8_1_ii` | Along the largest root, as `lambda` rises to `lambda_crit` |
| S8.1(iii) finite values | `supp_S8_1_iii`, `supp_S8_1_iii_variance`, `inventory_variance_eq`, `root_inventory_variance` | `Var(H_t)` is the variance in the stationary process with i.i.d. Gaussian noise trades; `inventory_variance_eq` needs only centered uncorrelated ones |
| S8.1(iii) sensitivities | `supp_S8_1_iii`, `supp_S8_1_iii_variance`, `sensitivity_along_branch` | None. The last clause keeps its printed condition |
| S8.3(i) | `supp_S8_3_i` | Assumes that the expected profits exist and that the noise is measurable. Earlier the noise had to be integrable |
| S8.3(ii), (iii) expansion, (iv) first sentence | `Paper1Revision56b.rents_part_ii`, `rents_part_iii`, `rents_part_iv` | None. As the proof says, the rate of the dealer's estimator is an assumption |
| S8.3(iii) exact order and sign | `supp_S8_3_iii_exact_order` | Constants depend on `(T, Sigma_0, lambda)` only |
| S8.3(iv) second sentence | `Paper1Revision86.main_7_2_ii`, `Paper1Revision41.reset_matched_count` | A lower bound on the hard pair |
| S8.4(i) | `supp_S8_4_i` | None |
| S8.4(ii) price paths | `supp_S8_4_ii_counterexample`; `supp_S8_4_ii_prices_euclid`, `Paper1Revision55b.eqhalt_ii_prices` | **False as printed** when the dealer's kernel is far off. True with `lambda * ||k - k^||_1 < 1` in both economies. Kernel norms run over the lags `m <= T-2` the market uses |
| S8.4(ii) `O(|d|^3)` | `supp_S8_4_ii_prices_cubic` | Uses `lambda * ||k0 - k^||_1 < 1`, `k0_m = W c^m` |
| S8.4(ii) values | `supp_S8_4_ii_values` | `Sigma_0 > 0` |
| S8.4(iii) | `supp_S8_4_iii` | The response statement is the one to a unit order at date 0, read at date 1 |
| S8.5(i) | `supp_S8_5_i_halt`, `supp_S8_5_i_capacity`, `supp_S8_5_i_numbers` | `A*` is defined as the supremum of the `A` with an equilibrium on the admissible interval. The example uses `sigma_F^2 = 1`, `sigma_xi^2 = 0.25`, `a-bar = 0.6`, which the corollary does not print (they are in the numerical checks of the section) |
| S8.5(ii) | `supp_S8_5_ii`, `Paper1Revision86.main_7_2_ii` | Only the halves of the window that are used are assumed. The order `W/K^2` of the gap of the largest weights is not proved here (Proposition `prop:maxweight`) |
| S9.1(i) | `supp_S9_1_i`, `supp_S9_1_i_no_selection` | None; the cost is constrained on `[0,1]^K` only |
| S9.1(ii) | `supp_S9_1_ii`, `budgetRange_nonneg`, `supp_S9_1_exit_example` | None; contributions of any sign. The last clause is shown by an example with two groups |
| Text after S9.1 | `price_contingent`, `extended_loss` | Price-contingent rules; a loss that is infinite outside a convex set, through the finite part |
| S9.2(i) | `supp_S9_2_i` | `n_j` is a definition of the supervisor's criterion |
| S9.2(ii) | `forecast_error`, `profit_loss`, `supp_S9_2_ii` | The second moment converges to `P(r)` from every square-integrable start, and equals `P(r)` if it is constant in time |
| S9.4 envelope, (i), (ii), (iii) | `supp_S9_4_envelope`, `supp_S9_4_i`, `supp_S9_4_ii`, `supp_S9_4_iii` | Every real `n > 2`. `PowerCurve` lists the printed properties of the power |
| S9.4(iv) | `supp_S9_4_iv` | "Estimable from tagged flow" cites Theorem S5.3 and has only the Lean results for a known impact |
| S9.5 | `supp_S9_5_i`, `supp_S9_5_ii_oneSided`, `supp_S9_5_ii_twoSided`, `supp_S9_5_iii` | `KL <= J` is enough in place of equality. Every real `n > 2` |
| S11.1 | `supp_S11_1_i`, `supp_S11_1_ii`, `supp_S9_4_iv`, `supp_S11_1_iv` | `P_d` takes nonnegative values (it is a probability). Positions are real numbers. The printed `LP_d` is read as `\mathcal{L} P_d` |
| S11.2(i) | `supp_S11_2_i_high`, `supp_S11_2_i_orders`, `supp_S11_2_i_low`, `twoSided_expansion` | The order of `J*` at a fixed `alpha` |
| S11.2(ii) | `supp_S11_2_ii_commitment`, `Paper1Revision54.S11_2_ii_commitment`, `supp_S11_2_ii_simultaneous`, `supp_S11_2_ii_jump` | "Crowded" and "separated" are read as: monitoring loses at the smaller distance and pays at the larger one |
| S22.2 | `supp_S9_4_i`, `supp_S22_2_ii`, `supp_S22_2_ii_twoSided`, `supp_S22_2_iv`, `gaussian_tests_qualify`, the S11.2 and S9.5 theorems | None |
| T19.1 | `appendix_T19_1_i`, `_ii`, `_iii`, `_iv`, `VC_attained` | `V_C` is the supremum of the welfare over all policies at the traders' best response, less the uniform cut; it is attained |
| T19.2 | `appendix_T19_2_i`, `_ii`, `_iii`, `_iv_bound`, `_iv_limit`, `stationary_optimal_iff`, `optimal_at_effStake`, `exists_stationary_optimal` | A plan maps the list of past test results to a distance. Its value is the limit of the expected discounted payoffs over the first `m` normal periods, defined by conditioning on the next test; the process of periods is not built on a probability space |
| T19.3 | `appendix_T19_3` | The value of detection is any nonnegative number |

## What stays on paper

* The order `W/K^2` in S8.5(ii); the full content of Theorem S5.3 behind the last words of S9.4(iv).
* Two printed statements are false as they stand and need a condition in the text: strict convexity in S8.1(i) needs `lambda > 0`; the
  bound on the price paths in S8.4(ii) needs `lambda * ||k - k^||_1 < 1` in both economies.
* Modeling choices (payoffs, the reduced form `J = c N d^n`, the supervisor's criterion) are assumptions and are not proved.
