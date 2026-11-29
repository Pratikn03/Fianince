# Paper 1 Revision 27 verification register

**Release status.** This checkpoint adds Lean proofs toward all four proof chains. Full theorem correspondence and end-to-end verification remain open.

The specification is the Revision 26 SSRN manuscript and Technical Appendix, at manuscript source commit `f9b8778d9c72fbc1ec10488cac2bacb27e13cdfa`. The public Lean baseline is `e79c54831425a3a5fe29872ca54fca2087544c9c`. The pinned toolchain is Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| Frozen Revision 26 artifact | SHA-256 |
| --- | --- |
| SSRN manuscript | `4babd2e898b8a0f69c5b874260a8533c59c92ebf0e898845d874d0d78f704912` |
| Technical Appendix | `fad3788bbf01e83a51061702b1cb0cd20f113c6464c909d9b2611dd76fe7e72d` |

The Technical Appendix's claims register gives the full prior declaration lists and includes supporting supplement results. The entries here identify the main statements and representative formal declarations. Revision 27 declarations below are in namespace `Paper1Revision27`.

| Manuscript result | Model and conclusion to preserve | Lean evidence | Remaining correspondence |
| --- | --- | --- | --- |
| 4.1 `n:suff` | Discrete-date causal path and finite-horizon equilibrium invariance for equal kernels. | `p1_eqAggFlow_kernel`, `p1_causal_path_is_eqMarketPath`, `p1_eq_nash_and_solution_equivalence`. | Prior register records the claimed discrete-time scope. Audit the exact theorem quantifiers. |
| 4.2 `n:ident` | Noiseless probes, known primitives and zero initial states. Identify the kernel, and show the stated minimal realization dimension. | `p1_tfBottomRev_tfTopRev_isCoprime`, `p1_kalman_mcmillan_minimal_dimension`. | Audit statement and declaration composition. |
| 5.1 `n:thm_inventory` | Inventory equilibrium on the stated branch. Derive innovation and invariance, and the uniform small-feedback expansion. | `p1_inventory_foc`, `p1_inventory_stieltjes_invariance`, `p1_inventory_small_feedback_uniform`. | Audit branch and quantifier correspondence. |
| 5.4 `n:thm_eqreduced` | Observationally equivalent equilibrium reduced forms, realization and measure bijection, and the uniform lower bound. | `p1_eq_realize_D`, `p1_eqreduced_measure_bijection`, `p1_eqreduced_minimax_lower_bound_uniform`. | Instantiate the stationary limit inherited from 6.1. |
| 6.1 `n:cost` | Stable general-(K) construction and independent sub-Gaussian noise for finite-sample lower bounds. Stationary Gaussian likelihood and the spectral rate in its stated submodel. | `p1_thm_passive_cost_gauss_radau_every_K`, `p1_whittle_kl_integrand_sandwich`, `Paper1Revision26.gaussian_record_trace_logdet_kl`, `finite_shift_expansion_normalized_trace_limit`. | Identify the limit with the spectral integral for actual finite-band symbols and prove the Fourier operator bounds, pass to inverse and log determinant, and prove the almost-sure ergodic likelihood statement. |
| 6.2 `n:passiveupper` | Stable pricing law and passive samples. Derive the stated budget and tap recovery lengths. | `p1_passive_budget_rate`, `p1_passive_taps_rate`, `Paper1Revision26.finite_yule_walker_from_entry_errors`, `truncated_return_inversion_error`. | Derive the estimator's probability event on the concrete law and the remaining Prony stability. |
| 7.1 `n:separation` | Reset and passive sample comparison for the budget in the specified experiments. | `p1_thm_reset_budget`, `p1_thm_passive_cost_gauss_radau_every_K`. | Connect the stationary limit and passive upper-rate estimator. |
| 7.2 `n:target` | Targeted halts on the stated quadrature alternatives and gap at the paper's margin. | `target_uniform_iff`, `p1_targetK_budget_gap`, `p1_targetK_margin_eventually_pos`. | Instantiate the passive comparison on the stated alternatives. |
| 7.3 `n:eqcut` | Uniform equilibrium cut, finite-population identification and perturbation at the designated branch and margin. | `p1_eqcut_budget`, `p1_eqcut_iii`, `p1_eqcut_perturbation`. | Derive part (iv) coefficient accuracy from observed records and prove the complete reconstruction Lipschitz bound. |
| 7.4 `n:exactrate` | Price-only Gaussian records over the stated two-class parameter domain. Both sides of the rate include their logarithmic factors. | `observed_covariance_inversion`, `truncated_return_inversion_error`, `distance_to_centered_slit`, `Paper1Revision26.cauchy_quotient_error`, `Paper1Revision26.gaussian_record_trace_logdet_kl`. | Construct the annulus map of the slit disk and the Hardy approximants. Derive the actual covariance concentration and admissibility, construct the two model laws, and prove the minimax bounds with their quantifiers. |
| 7.5 `n:pilot` | Joint baseline and pilot records with the stated dependence assumptions. Recover the targeted budget or selection bound. | `pilot_difference`, `one_atom_recovery`, `p1_pilot_equilibrium_correction`, `guarded_estimator_failure_le`. | Establish each record's bound and verify admissibility and success of the actual pilot rule on their intersection. |
| 7.6 `n:relabelmain` | Trader incentives and welfare comparisons under the stated tagging primitives. | `hide_best_response`, `tag_welfare_identity`. | Audit the main statement against the underlying payoff declarations. |
| 7.7 `n:crowding` | High-stakes monitoring with the stated uniform margin. Optimizer and payoff asymptotics and the pure-equilibrium conclusion. | `monitoring_best_response_exists`, `monitoring_uniform_high_stakes_localization`, `monitoring_power_premium_bound`, `Paper1Revision26.monitoring_interior_first_order`, `Paper1Revision26.scaled_optimizer_limit`. | Prove the uniform saturation input and factor convergence for all responses in the Gaussian experiment, the uniform payoff estimates, and their use in the strategic comparison. |

## Phase acceptance status

| Phase | Checked at this checkpoint | Open acceptance criterion |
| --- | --- | --- |
| 0. Theorem scope | Frozen baseline, theorem identifiers and representative declaration map. | Transcribe and audit exact statement correspondences and transitive obligations. |
| 1. Stationary observation model | `observed_return_covariance` and `observed_return_section` derive exact actual observed-return covariance from stationary pricing errors and orthogonal fundamental increments. `filter_covariance_decay` bounds the geometrically dominated convolution. | Construct the stationary Gaussian process from innovations and prove that its covariance is the convolution, with the common spectral interval for the price observations. |
| 2. Stationary Whittle limit | `shift_product_entry`, `closed_shift_trace_eq_width`, and `finite_shift_expansion_normalized_trace_limit` derive the exact trace and normalized limit for finite weighted path expansions. Prior KL formula applies to positive-definite matrices. | The main limit still takes normalized Toeplitz limits as inputs. Remove them and connect the two stationary observation laws. |
| 3. Estimator and policy | `observed_covariance_inversion` connects the infinite inversion to return covariances. `truncated_return_inversion_error` bounds inversion on a lag event, and `guarded_estimator_failure_le` checks event-to-decision composition for an estimator with fallback. | Prove concentration at the actual lag depths and instantiate estimator admissibility, reconstruction, and the passive and pilot policy guarantees. |
| 4. Slit-domain rate | `centered_slit_joukowski_preimage` and `distance_to_centered_slit` establish the bound against every point of the centered slit. | Uniformize the slit disk, prove actual contour and Hardy estimates and close both sides of the minimax bound. |
| 5. Monitoring and crowding | Existence and both endpoint exclusions, plus uniform localization and a power-premium bound under the saturation and strict margin assumptions. | Discharge power and response conditions in the Gaussian model, obtain uniform stakes asymptotics and instantiate the pure-equilibrium result. |
| 6. Audit and release | The consolidated CI recipe builds Revision 27 after its dependencies. | End-to-end acceptance remains gated on the proof obligations above and the full statement audit. |

For reproduction, run the consolidated Paper 1 revision block in `.github/workflows/ci.yml` with the pinned project toolchain. Run numerical regressions with `python ceiling_suite/p1_theory/test_four_proof_gaps.py -v`. The manuscript build entry point is `python ceiling_suite/papers/paper1_jedc_short/build_short.py` and the manuscript audit entry point is `python ceiling_suite/papers/paper1_jedc_short/test_jedc_audit_runner.py`.

## Revision 27 build receipt

- The consolidated Lean revision build passed with fresh proof-module outputs and the pinned, cached Mathlib dependencies.
- All 19 public Revision 27 theorems passed the transitive axiom audit. The only dependencies reported were `propext`, `Classical.choice`, and `Quot.sound`.
- All six four-proof-gap numerical regressions and all 73 manuscript checks passed.
- The SSRN manuscript and Technical Appendix built at 127 and 22 pages. The Revision 27 scope appears on SSRN PDF page 112 and Technical Appendix PDF page 22.
