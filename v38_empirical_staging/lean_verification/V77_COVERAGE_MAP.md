# Lean coverage of the paper's main results (Main, Online Supplement and Technical Appendix of 22 Dec 2026)

FULL = the printed mathematical statement is proved; every difference is in the row. PARTIAL = a printed part is missing. CORE = only deterministic or algebraic steps. NONE = nothing.
`MF_*`, `V77_*`: `v38_empirical_staging/lean_verification/Proofs/Formal` (built and audited by `V77_Audit.lean`). "RE": `research_extension/current_manuscript_lean_20261008/CurrentProofs`; signatures read, not rebuilt for this map, and not in the V77 axiom audit.
The header comment of each `V77_*` file lists every difference between its statements and the printed ones.

## Main text: the ten numbered results that carry Theorems A, B and C

Theorems A, B and C are each one Lean statement, a conjunction with one theorem for each printed clause:

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| Theorem A | V77_ThreeTheorems: theorem_A (A_i, A_ii, A_iii) | FULL | the market is the recursion V77Invisibility.path; the one-date signal and the flow rule are separate data; "almost surely" holds for every state; the incumbents' flow rule is the same function of the history in every population; dormant strategies already in P_A enter (iii) as a number in [0,∞] |
| Theorem B | V77_ThreeTheorems: theorem_B (B_i, B_i_desk, B_ii, B_iii, B_iv) | FULL | "locks" and "enters" are the sign of the right derivative of net profit at zero; in (ii) lattice steps with any maximal span d, d in {1,2} is not needed |
| Theorem C | V77_ThreeTheorems: theorem_C (C_i, C_ii, C_iii) | FULL | in (i) "locked" means that no small positive exposure pays, and the conditions of the footnote are hypotheses; (ii) as thm:unit_rate; in (iii) the conditioning strategy has unit profit at most ḡ |

The ten results:

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| thm:mf_netting_atom | MF_NettingAtom: netting_atom_part_i, netting_subdifferential, netting_atomless_hasDerivAt, netting_atomless_awakens, netted_halfWidth, netting_linear_shrinkage | FULL | same |
| thm:mf_smooth_imposs | MF_SmoothClarke.thm_2_5_smooth_imposs | FULL | same |
| thm:mf_clarke_char | MF_SmoothClarke: thm_2_6_sufficiency, thm_2_6_necessity, thm_2_6_L1_kink; V77_LeastKink: least_locking_fee, add_on_form | FULL | same; last sentence is new |
| prop:mf_attribution | V77_BillingUnits: split_sandwich, split_marginal_fee, split_pure_kink, merge_marginal_fee, sign_pair_awakens, expost_*; V77_BorelFee: borel_marginal_fee, borel_pair_awakens | FULL | an absolutely continuous density is stated as f(b)-f(a)=∫f' |
| thm:bang_bang_mechanism | V77_BangBang: bang_bang_i, _ii_threshold, _ii_growth, _iii, partial_audit_violates | FULL | the remark in (ii) on other losses is S-prop:audit_exact (iii), checked in V77_AuditExact; the remark on flow that reacts to the rate is V77_NetVsAudit: audit_i, row_net (growth with √M), row_own (limit zero) |
| thm:unified_netting_scaling | V77_Scaling: scaling_i, scaling_ii, scaling_ii_uniform, scaling_iv; V77_LocalLimit.llt_uniform; V77_Crowding: crowd_variance, crowding, crowding_regimes | FULL | local CLT with rate is proved for (i),(ii). (iii) takes the bounds S-eq:crowd_llt as hypotheses, as the paper does; the corrected rate max{M⁻¹B^-½, M^-½B⁻¹} is what is proved |
| thm:kink_reveals | V77_KinkCurve: B_convex, unit_response, buy_curve_identifies, _truncated, curve_iff, tape_law_eq, two_sided_iff, two_sided_cancel, count_estimate, count_exact, zero_flow_unseen; V77_KinkReveals | FULL | (i)–(v); "unit point mass" is stated as jumps of the right derivative -N_h |
| prop:audit_floor | V77_AuditFloor: audit_floor_printed, audit_floor_sup_value | FULL | [0,∞]-valued, as printed; the supremum claim is stated for any family that approaches the ceiling or is unbounded |
| thm:rule | V77_Rule.the_rule | FULL | the printed non-degeneracy conditions are explicit hypotheses |
| thm:unit_rate | V77_UnitRateFull: Nstar, unit_rate, design_reaches; V77_UnitRate: upper_rate, lower_rate | FULL | N*(ε) is one object with both bounds; records of exactly T dates; the success event is required to be measurable and the estimates to be finite measures |

Totals: 10 FULL.

Also in the main text:

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| prop:mf_invisibility (remark) | MF_SmoothClarke: tape_eq_of_dormant, tape_law_eq_of_dormant; V77_Invisibility.netting_invisible | FULL | same |
| prop:reacting_atom | V77_ReactingAtom: atom_eq, F_mono, F_tendsto_one, reacting_lock, tauN_le_exog, tauN_tendsto, own_friction_limit, conditioning_deriv, conditioning_enters, full_stop_iff, joint_deriv, joint_expected, joint_enters; V77_ReactRate: rate_sqrt, rate_own, netted_unit, fixed_least, fixed_rate_sq | FULL | the rate in (ii) is proved with a window bound in place of Berry–Esseen; for flow that does not react, along the M for which 0 is attainable |

## Results that moved from the main text to the Online Supplement (Section S9)

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| prop:mf_audit_eq | V77_BillingUnits: audit_iff, audit_min_probability, expost_deterred, expost_margin | FULL | same |
| thm:mf_trilemma | MF_Trilemma.thm_2_8_trilemma | FULL | one extra hypothesis for netted rules, E\|u0\|<∞ |
| prop:mf_joint_sat | V77_JointSat.joint_sat | FULL | one period of the i.i.d. economy; conditions on z only, not on the independent past |
| lem:h1_potential | V77_ClassL: isEq_iff_isMin, m_unique, exists_eq_of_quadratic | FULL | existence is for the printed linear-plus-quadratic costs |
| prop:h1_identity | V77_ClassL: breach_identity, identity_i, identity_ii, identity_at_equilibrium | FULL | same |
| prop:h1_floor | V77_ClassL.breach_floor | FULL | same |
| cor:h1_trilemma_derived | V77_Copycat: copycat_engine, cor_derived_sup, cor_h1_trilemma_derived; V77_TrilemmaNumbers: sign_threshold, peak_rise, change_at_one, kappa_act, activation_cost, ordering | FULL | the closing numbers have exact rational bounds |
| thm:natural_uncond_witness | V77_NaturalWitness: natural_i, natural_ii, natural_ii_locked, natural_iii_gross, _smooth, _netted, natural_iii_forces_kink | FULL | matches the current sign (μ0-\|τ'±(0)\|)₊²; the earlier sign is refuted by printed_minus_floor_false |
| thm:duality_bahadur | (i) V77_Oscillation: locks_iff, locks_with_spread_iff; V77_Intrinsic: spread_locks_iff, spread_least_fee, crossing_margin, crossing_spread. (ii) V77_Bahadur.bahadur_savage; V77_SelfCert: no_self_certifying, gaussian_no_self_certifying | FULL | integrability of R and measurability of U are explicit; self-certification uses (N2) as now printed |
| thm:conservation_law | V77_BangBang: conservation_law, conservation_all_q, conservation_regimes; V77_AuditExact.conservation_equiv; V77_ConservationSample.conservation_sample_barrier | FULL | the inequality, the equivalence over all q in [0,1], both regimes and the sample-size display are proved, the last with an explicit constant and KL ≥ log(4/3) in place of Pinsker |
| n:suff | RE Paper1EquilibriumInvariance.p1_eq_market_invariance | FULL | path by path, laws follow |
| n:ident | V77_PriceLaws: ident_stationary, ident_rest, perturbation_low, perturbation_high, perturbation_order; RE p1_thm_merged_model_identification, _converse | FULL | for the stationary price law and for the law from rest |
| prop:stress_invisible | V77_StressInvisible: calm_invisible, visible_only_after_binding, calm_law, gap_at_first_binding, stress_reveals_caps, stress_reveals_caps_law; RE p1_sat_stress_invariance | FULL | caps are identified up to groups with equal memory rate and equal cap/weight ratio |
| n:cost | V77_CostSeparation: cost_of_composition, W1_pop_ge; RE p1_thm_kcohort_gauss_radau_every_K, p1_thm_passive_cost_gauss_radau_every_K | FULL | all clauses for one pair; tests are nonrandomized events. The remark that the largest-group weights differ by order W/K² is not part of the theorem and is not proved |
| n:pilot (remark), S-thm:pilot_full | V77_PilotFull: before_pilot, taps_split, effect_eq, effect_resets, effect_passive, composition_resets, composition_passive, one_group_resets; V77_PilotRepricingFull: kLow_solves, phi_zero, new_budget, removed_moments, plain_difference, momHat_err, moments_rate; V77_LagCoefGeneral: coef_len, coef_rate; RE p1_pilot_equilibrium_correction, p1_thm_tagged_recovery_all_classes | FULL | the order printed in (iii) is proved for resets, and for passive records with the further factor log²(1/Δη) that the paper states. (i) is for spacing below some Δ₀ and a pair that includes the Gauss rule. In (iv) the reduced form T-thm:eqreduced (i) is the definition of the record, not a conclusion |
| prop:sweep_extrapolate | V77_Sweep: sweep_extrapolate, no_fee_invariant, rate_range, quad_range, curve_determines_*, quad_determined, tied_not_quad | FULL | needs at least one unit, as printed |
| cor:kink_groups | V77_BaseOrder: groups_first_response, groups_truncated, groups_pooled, halt_budget; V77_KinkGroups: groups_hard_pair, halt_rate, second_response, first_silent, probes_identify, probes_identify_common | FULL | the converse in (ii) has constant 4σ² where the paper prints 2σ²; the share 0.68 of kept records (Supplement) is not proved |
| thm:base_order | V77_BaseOrder: alone_mono, alone_finest, alone_locked, mixed_not_locked, separate_determines_coarse, fibre_subset, range_subset, strict_example, common_to_coarsest, common_rate_fails, verdict_sound, verdict_maximal; V77_KinkCurve.curve_iff; V77_AuditFloor.abstention_bound_record | FULL | stated at a fixed history, applied history by history |
| thm:kinked_level2_bridge | V77_Bridge: bridge_i, bridge_ii, bridge_iii | FULL | "(Δη)^-(4K-2) bound unchanged" follows from the KL equality and is not a separate theorem |
| prop:internal_netting | V77_GaussianNetting.internal_netting | FULL | same |

## Results that moved from the main text to the Technical Appendix (Section T6)

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| prop:general_memory_rate | RE p1_thm_general_memory_rate, p1_thm_general_memory_lower | FULL | two finite-sample bounds, for the supremum over 1-Lipschitz functionals |
| n:passiveupper | V77_PassiveUpper: passive_rate, budgetHat_error, quad_avg, gram_lower | FULL | O_P((log T)T^-½) written out, uniform over the class; stationary record with i.i.d. Gaussian news |
| n:separation | V77_HaltSample.halt_sample_size; V77Passive.uniform_cut_decision (V77_PassiveUpper); RE p1_thm_reset_budget, p1_targetK_separation | FULL | for spacing below some Δ₀ and for a matched pair that includes the Gauss rule; not proved that the Gauss/Gauss–Radau pair of n:cost has different largest weights for every K |
| n:target | MF_Gaps: uniform_cut_decision, two_market_example, targeted_halt, ex_halt_closed, panelB_arith; V77_TargetNumbers: tests_iff, quantile95, quantile975, gap_bounds, count_95, count_975, printed_formula, halt_other; V77_TargetReportsFull: reports_iff, reports_975, report_means | FULL | budgets, halts and both test counts (2.03e6, 2.88e6) for every test. The paper does not define a class report; Lean takes one noisy first response of the first class with gap/noise 2.5, as in the script of the figure. Then 2 reports are needed at 5% errors and 3 at 2.5% |

Totals for the 34 numbered results that the main text had before results were moved (nine of the ten above, prop:mf_invisibility, and the two tables of moved results): FULL 34, PARTIAL 0, CORE 0, NONE 0.

## Other results in the Online Supplement and the Technical Appendix

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| S-prop:net_nonconvex | V77_NetNonconvex: grid_locks, grid_no_lock_density, spacing, part_ii, coordinated, coordinated_strict, coordinated_random, quota_attains, ban_example | FULL | the density of u₀ in the last sentence of (i) is a hypothesis; (ii) needs a charge that is finite somewhere |
| T-thm:constructive_frontier | V77_Frontier: frontier_i, frontier_i_pod_threshold, frontier_i_gain_theta, frontier_ii, frontier_ii_junction_unique, frontier_iii_bound, frontier_iii_statics | FULL | pod-count statements take M·p²→c_p as input |
| T-thm:kyle_nash_endogenous | V77_KyleNash: kyle_i_desk, kyle_slope, kyle_bayes, kyle_i_equation, kyle_i_equilibrium, kyle_ii_desk, kyle_ii_market, kyle_iii | FULL | same |
| T-thm:s12_pooling_DK | – | NONE | the corrected order K-1+ceil(K/D) is not in any V77 file |
| S-thm:gab_jump | V77_JumpFormula: gab_jump (all parts); right_deriv, left_deriv, subdiff, halfWidth_eq, deadband_zero_iff | FULL | any measure is allowed in place of a probability |
| S-cor:gab_cases | V77_JumpFormula: netting_subdiff, netting_halfWidth, merging, merging_indep, sign_pair, indep_deadband, indep_share, effective_kink_suff, effective_kink_nec | FULL | same |
| S-thm:gab_react | V77_ReactingAtom: resp_isMax, resp_unique, choke_isLeast, atom_eq, deadband, reacting_lock, quad_resp, fixed_flow_never_locks, conditioning_enters, full_stop_iff, joint_expected, joint_enters | FULL | E\|f\|<∞ is not used; that the class contains a balanced strategy at the ceiling is a hypothesis, as printed |
| S-thm:gab_global | V77_GlobalLock: global_iff, concave_line, global_iff_marginal, cubic_marginal, cubic_not_global | FULL | in (ii) the marginal lock means that C'₊(0) is finite and at least g, as now printed |
| S-thm:gab_nonconvex | V77_GlobalLock: marginal_suff, marginal_nec_const, marginal_nec_limit, global_suff, global_nec, least_global, capped_marginal, capped_global_iff | FULL | the integrable bound in (ii) is a function G with τ(ws)/w ≤ G |
| S-prop:audit_exact | V77_AuditExact: lock_iff, least_distortion, quad_lock_iff, corners, corner_compare, window_iff, ratio_tendsto_zero, unaudited_little_o, audit_never_better, stair_marginal, stair_charge_ge, stair_alone, stair_sign_twin | FULL | (ii) needs less smoothness than printed; (iv) has the condition E s² < ∞ for the exact marginal fee, as now printed in the proof |
| S-prop:atom_activity | V77_AtomActivity: activity_bounds, activity_bounds_print, activity_limit, activity_union | FULL | proved with 0.627 in place of 0.905, by characteristic functions instead of the printed Bernoulli decomposition |
| S-thm:gab_rate | V77_ReactRate: rate_general, rate_sqrt, root_unique, rate_bounded, rate_small, rate_own, least_friction, netted_unit, fixed_least, fixed_rate_sq, reacting_iff, reacting_fails, fixed_atom; V77_WindowBound: Pods.window, gauss_window | FULL | the Berry–Esseen display S-eq:gab_be is not formalised; Pods.window, with error C(1/√M + x/M) and C depending on the law, replaces it. Lattice flows are δX with X integer-valued; (iii) is along the M for which 0 is attainable, and reacting_iff takes the least nonzero size a_M as given |
| S-cor:gab_nonquad | V77_ReactRate.nonquad | FULL | with the section's standing assumption that V_M is strictly concave with maximizer f_M |
| S-thm:gab_audit | V77_NetVsAudit: commingling_deterred, audit_i, audit_i_fixed, row_fixed, row_net, row_own, sep_lower, ell_pos, sep_cost, sep_upper, net_cost_order, net_cost_own, net_cost_exact, net_wins, sep_wins, sep_exists, net_exists | FULL | losses are expectations at any state-by-state choice of minimizers; row_fixed is along the M for which 0 is attainable; in (iii) the competing policies are written r ≥ ḡ, q ≥ 1/m and τ ≥ τ_M, which by audit_i are the locking ones |
| Remark "Any convex fee" (S-app:reacting_atom) | V77_ReactRate: convex_opt, convex_atom, convex_deadband, atomless_becomes_atom; V77_JumpFormula.gab_jump | FULL | convex_deadband is for a signal independent of the response; the last sentence is proved by an example |
| S-rem:gab_pods | V77_Pods: pods_equilibrium, pods_no_lock | FULL | the equilibrium is the minimizer of one joint objective, not a Schauder–Tychonoff fixed point; the density need not be symmetric; oddness of the map is not asserted |
| Remark "Drift" (S-app:reacting_atom) | V77_NetVsAudit.drift | FULL | by a truncated second-moment limit; the printed O(M^-3/2) step is not formalised |
| S-prop:wid_feedback | V77_FeedbackCoord: var_eq, stationary_law, profit_eq, net_eq, marginal_iff, no_size_iff, second_larger_iff, reverse_never_pays, gamma_at_star, number_margin, number_all_sizes, universal_kink | FULL | the pricing error is assumed centred Gaussian and stationary under the entrant's trades; its variance is derived and existence shown, uniqueness of the stationary law is not proved |
| S-prop:wid_surcharge and its example | V77_FeedbackCoord: surcharge_iff, surcharge_suff, no_active_flow, price_taking_iff; ex_mean, ex_alone, ex_unit_profit, ex_joint, ex_second_loses, ex_right_side, ex_threshold | FULL | finitely many strategies; the condition is multiplied by E\|s_k\|; the equivalence holds in any inner-product space |
| S-rem:wid_compete | V77_FeedbackCoord: nash_unique, nash_no_entry_iff, nash_kink_locks | PARTIAL | at most one equilibrium is proved; existence is not |
| S-prop:wid_level | V77_EntryCost: level_iff, level_iSup, least_fee, least_fee_flat, least_fee_no_kink, level_zero_convex | FULL | expected fees may be infinite |
| S-prop:wid_netF | V77_EntryCost: netF_iff, netLock_iff, netF_fails, unique_median_iff | FULL | E\|u₀\| < ∞ is not used |
| S-prop:wid_ratchet | V77_Ratchet: ratchet_entries, ratchet_peak, ratchet_mono, ratchet_exact, peak_lower, peak_lower_count, peak_lower_random, no_uniform_bound, no_uniform_bound_random, N_geometric | FULL | the lower bound and the last sentence of (ii) cover randomized rules |
| S-prop:wid_cert | V77_Ratchet.never_certified | FULL | a randomizing seed is allowed |
| S-thm:wid_search | V77_Ratchet: ladder_unit, ladder_bound, ladder_sharp, step_constant, no_better_constant, geometric_order | PARTIAL | (i) is proved, also for steps c√(h/α) with constant c+1/c; the log log T bounds (ii) and (iii) are not |
| S-prop:wid_ident | V77_EntryCost: entry_iff, ident_sizes, ident_entry, ident_interval, ident_concave, ident_convex, ident_quadratic, power_friction | FULL | with sizes, the finite record is assumed to come from some strategy; the remark on power friction is for 0 ≤ p ≤ 1 and p ≥ 1 |
| S-prop:wid_tiers | V77_Tiers: rate_eq, Ta_eq, Tm_integral, own_volume, own_marginal, own_allunits, own_unbounded, small_trade; patience, patience_tiers, rβ_antitone, rβ_zero, rβ_one, rβ_example; status_marginal, status_allunits, status_own_bill, all_sizes_iff, all_sizes_marginal, all_sizes_allunits, own_bill_locks, normal_example | FULL | (ii) by a different proof; (iii) needs a density only just below each threshold; the normal example uses an exactly normal V₀, which can be negative |
| T-thm:marginal_kl_exact | V77_MarginalKL: marginal_kl_exact; cond_kl_equiv, marginal_kl_sharp, marginal_kl_crit, marginal_kl_exponent, sharp_std, crit_std, crit_constants, om_le_three, cexp_eq_one_iff | FULL | klDiv of the actual laws, θ→∞; H² is taken between the laws of Y/σ (scale invariance not formalised). Of the proof's extra constants, the closed form of the H² constant for s≥2√2 is left as an integral; the one-sided map is not covered |
| T-sec:kyle_local | V77_KyleLocal: linear_pricing, linear_equilibrium_iff, foc_linear, potential_linear, domination, bayes_kernel, Lop_He, dn_lower, dn_gap, linearized_kernel, linearized_bijective, apriori_absorb, isolation_of_apriori, cov2_eq, cov_truncation_le, pair_bound, psi_bound, psi_slope, cells_short, no_blowup_of_claim | PARTIAL | steps only. Proved: the linear equilibrium at z=0, unique among symmetric linear strategies; domination for x≥0; 𝓛 on Hermite polynomials and the bound on d_n; trivial kernel for L²(γ) coefficient sequences; bijectivity on polynomials; covariance inequalities; "The claim suffices" with the Claim, Σβ_i≤C and the energy bound as hypotheses; the last step of thm:kyle_iso (i) with the a priori estimate as a hypothesis. Not proved: thm:kyle_iso, thm:kyle_small, thm:kyle_bound, cor:kyle_compact, and the lemmas ky_lin, ky_nonlin, ky_apriori, ky_wedge, ky_energy |

## Sections written after commit ff6f47ec

Labels are those of the drafts of 22 Dec 2026 (S: Online Supplement, T: Technical Appendix). Compare the rows again if the printed statements change.

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| S-prop:char_exact | V77_CharacterizationGeneral.lock_iff_step; V77_Characterization: lock_iff_step, step_iff_decomp, lock_exists_iff, proportional_iff | PARTIAL | (i) for general cones; (ii) and (iii) only for scalar flows that can be bought and sold, not for general cones or vector actions |
| S-thm:char_record | V77_CharacterizationGeneral: char_record, char_record_reversible, char_record_additive, total_locks; V77_Characterization: two_gains | FULL | a payoff -∞ is a set of possible positions; in (i) the row condition is stated as a linear map of the record on span C |
| S-prop:char_signed | V77_Characterization: joint_gain, small_trades, unit_fees_lock_iff | PARTIAL | in (i) the case kᵀQk = 0 (gain +∞) is not covered; (ii) proves that the marginal charge is linear in the direction of trade, and the sentence on the two price-taking strategies is left as its consequence |
| S-cor:char_units | V77_Characterization: partition_tfae, unit_fees_iff | FULL | the restatement for convex fees, [-ḡ,ḡ] ⊆ ∂τ_j(0), is not a separate theorem here |
| S-prop:char_audit | V77_Characterization: same_sign_iff, audit_full, audit_partial, audit_none, audit_one_rate, audit_rate_exists_iff | FULL | (i) starts from the bill as a function F of total buys and sells |
| S-thm:rate_notice | V77_RateNotice: notice_lower, announced_lower; hard_kinks, order_react, order_announced, menu_enough, menu_needed | PARTIAL | machine-checked: (ii) and the lower bounds in (iii) and (iv), probes included, counted in dates. By hand: the upper bound (i) and with it the upper bounds in (iii) and (iv); the arithmetic lemmas take (i) and (ii) as hypotheses |
| S-thm:rate_standing | V77_RateNotice: standing_lower, standing_zero, announced_lower, standing_menu | PARTIAL | machine-checked: (i), (iv) and the lower bound in (iii). By hand: (ii) and the upper bound in (iii) |
| S-prop:rate_notice_more | V77_RateNotice: few_units, few_units_three | PARTIAL | only (iv) |
| S-lem:rn_curve | V77_RateNotice: curve_separates, curve_sharp, curve_match, curve_match_desc | FULL | same |
| S-lem:rn_low | V77_RateNotice.kinks_low | FULL | condition (4) is "some moment differs"; n_own ≥ n_pair ≥ 1 is not needed |
| S-lem:rn_jac | V77_RateNotice: jac_moment, jac_atoms | FULL | the measure is given with at most K' atoms, not exactly K' |
| S-thm:base_deficiency | – | NONE | paper proof; one numerical illustration in `scripts/check_rate_notice.py` |
| T-thm:kyle_unique | V77_KyleUniqueFinal: kyle_unique_C, kyle_unique_P, linear_maximizes_potential; V77_KyleUnique: linear_isEquilibrium, exists_market; V77_KyleCertificate: box_pos, certificate_nat, certificate_deriv; V77_KyleVerification; V77_KyleHalfLine; V77_KyleBayes | FULL | N <= 18 FULL in Lean, both (C) and (P), with standard normal value and noise, no fee, pure Borel strategies; the former computer step is evaluated by the kernel (`decide +kernel`). 19 <= N <= 350 computer-assisted (interval arithmetic, scripts/check_kyle_uniqueness_350.py), not in Lean; results for every N (bounds, asymptotic linearity) by hand, not in Lean. The Lean proof differs from print: slopes of the verification function in place of a chain rule for functions of bounded variation, a right-continuous version of Q in (P), and a pointwise alternative for the boundary term. The corollary on small fees (T-cor:kyle_unique_fee) and the side claim E[a] ≤ 1 are not in Lean |
| T-thm:kyle_350, T-thm:kyle_bounds, T-thm:kyle_asym, T-prop:kyle_zero, T-prop:kyle_shape | – | NONE | thm:kyle_350 for 19 ≤ N ≤ 350 rests on `scripts/check_kyle_uniqueness_350.py`; the others are paper proofs |
| T-thm:kn_band, T-thm:kn_close, T-lem:kn_cert, T-lem:kn_int (every N: uniqueness in a band, explicit distance) | – | NONE | paper proofs; the sign of explicit rational functions in T-lem:kn_cert rests on `scripts/check_kyle_every_n.py` (outward-rounded interval arithmetic) and two identities on `scripts/check_kyle_every_n_algebra.py`. Uniqueness for N ≥ 351 is not proved |
| T-lem:kj_pre, T-lem:kj_jump, T-lem:kj_prof, T-thm:kj_bounds, T-thm:kj_asym, T-thm:kj_nojump, T-prop:kj_cond, T-prop:kj_zero, T-prop:kj_atoms (nondecreasing aggregate orders with jumps) | – | NONE | paper proofs; T-prop:kj_cond inherits the computer step of T-thm:kyle_350. `scripts/check_kyle_jumps.py` checks the inequalities at sample points and is not part of any proof |
| T-prop:cts_lock | V77_ContinuousLock: lock_iff_martingale, lock_duality, unit_profit_isLUB, beliefs, band_all_times, grid_band, one_belief_example | PARTIAL | strategies are bounded trades at finitely many deterministic dates, not all càdlàg strategies of finite variation, so "if" and one inequality of the formula are weaker than printed; the band holds for each t almost surely. Any probability space and any ordered set of dates with a last one. The example with one belief is proved as printed; that the supremum need not be attained is not proved |
| T-prop:cts_sing | V77_ContinuousNetting: lebesgue_decomp, netted_bill, surviving_kink, one_sided_charge, share_halfwidth, share_mem, singular_saves_nothing, share_self | FULL | for signed measures; that a càdlàg path of finite variation is one is not restated; measurability of the bill increment is an explicit hypothesis. The consequences for classes of strategies (class_singular, class_all) are for one deterministic path |
| T-thm:cts_ratio | V77_ContinuousNetting: play_comp, play_nested, idleVol_eq, lattice_ratio, lattice_to_printed, optimal_band_ratio | PARTIAL | (ii) on a random-walk lattice billed at every step: the limit is (1-(2k₁+1)/(2k₂+1))₊, which tends to the printed (1-k₁/k₂)₊ as the lattice is refined; the passage to Brownian motion is not proved. (i) is not done |
| T-thm:cts_window | V77_IdleCount: Theta_expansion, netting_atom_product, identical_books, tauN_exists_unique, all_locked_iff, tauN_expansion | PARTIAL | proved: the expansion of Θ, the product rule in (ii) for books with no atom off zero, and the root, threshold and expansion in (iii) with the lock condition as the definition of "locked". Not proved: (i), that is, the exit probability of Brownian motion and the absence of other atoms |
| T-thm:cts_reveal | V77_IdleCount: volumeCurve_eq, volume_does_not_count, product_determines, idle_expansion, idle_determines, classes_determine | PARTIAL | (i) with the volume rate σ²/(2h) as definition; (iii) for the function ∏Θ(y_i² r), whose equality with the idle fraction of the record is not proved. (ii) is not done |
| T-lem:cts_corner, T-thm:cts_joint | – | NONE | paper proofs |

## Section on a bound on pricing errors (S-bridge_sec) and its main-text proposition

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| prop:kink_bound | V77_KinkBound: noFee_sup, exact_i, repair_i, repair_ii | PARTIAL | the no-fee supremum, the bound under the fee and the case of equality, for units that each follow one exponential average; the last claim (no finite bound from data before the fee) is S-bridge_thm_repair (iii), by hand |
| S-bridge_eq_soft (σ_d) | V77_KinkBound: soft, soft_odd, soft_mono, soft_lipschitz, abs_soft_le, soft_of_nonneg | FULL | as a function; that σ_d is the optimal trade under the fee is not proved |
| S-bridge_eq_D0 | V77_KinkBound: D0, noFee_sup | PARTIAL | the supremum from rest is D₀; the impulse-response identity is not proved |
| S-bridge_lem_box | V77_KinkBound: bridge_lem_box, bridge_lem_box_pooled | FULL | pooled signals included |
| S-bridge_thm_exact | V77_KinkBound: (i) exact_i, exact_i_upper; (ii) exact_ii, exact_ii_limit, exact_ii_upper; (iii) exact_iii_sup, exact_iii, survive_iff | PARTIAL | each feedback unit has one exponential average, pooled signals are not covered; the suprema are for rates fixed over time, the upper bounds also for varying rates; the algebra of (iii) is full. Closing sentences: no dependence on κ or the rates is proved (exact_i, exact_ii), "need not be attained" is not |
| S-bridge_ex_one | V77_KinkBound: ex_one | FULL | includes D₀ = 2 and D̄ = 4 |
| S-bridge_rem (a)–(d) | – | NONE | by hand |
| S-bridge_thm_repair | V77_KinkBound: (i) repair_i, repair_i_noPay; (ii) repair_ii | PARTIAL | (i) and (ii) are full: conviction at least β is stated as d_j ≤ τ/β, and (ii) also gives D_τ = B. (iii), a probability statement, is not done |
| S-bridge_cor_count | V77_KinkBound: (i) count_i, count_i_equal, count_i_no_bound; (ii) count_ii; (iii) count_iii | FULL | in (i) "no bound valid for every n" is shown with no feedback units; (ii) allows any arbitrage dead zones |
| S-bridge_prop_test | – | NONE | paper proof |
| S-bridge_thm_lock | – | NONE | paper proof |
| S-bridge_thm_wake | V77_KinkBound: F_is_step, wake_dynamics; wake_band, wake_band_abs; wake_reach; (i) wake_noFee | PARTIAL | deterministic steps only. No stationary laws; H is defined by the two-point average, not as a conditional expectation; the band is reached by at most ten shocks ±1 from any abs(x) ≤ 8, the probability bound is not proved; (i) algebra only; (ii)–(v) are not done, only the bounds on G and H that (ii) and (iv) use |
| S-bridge_prop_empty | – | NONE | paper proof |
| S-bridge_prop_trade | V77_KinkBound: (ii) trade_forms, trade_D, trade_case_one, trade_case_two | PARTIAL | (ii) is full: it is about D_τ as an infimum, exact_ii links it to the supremum after a reset, and Φ > 0 is not needed. (i) and (iii) are not done |

## Build and audit

71 modules + V77_Audit; 2,548 theorem/lemma declarations; 2,498 use exactly propext, Classical.choice, Quot.sound; 3 use a proper subset of the three and 47 use none.
Whole bundle: 122 modules, 3,190 public theorems (`lean_counts.json`, written by `scripts/count_mathlib_bundle.py`).

## Printed statements corrected after the Lean work

These were listed here as errors and are corrected in the tex: condition (N2) of S-prop:selfcert_L; the non-degeneracy conditions and the interval (0,∞) in thm:rule; "τ>0" in thm:bang_bang_mechanism (i); the minus-sign floor of thm:natural_uncond_witness; the conservation inequality for qm>1; the crowding rate; junction feasibility.

## Not formalised

Nothing in Lean: T-thm:s12_pooling_DK; S-thm:base_deficiency; T-lem:cts_corner; T-thm:cts_joint; T-thm:kyle_350, T-thm:kyle_bounds, T-thm:kyle_asym, T-prop:kyle_zero, T-prop:kyle_shape; the results of T-sec:kyle_every and T-sec:kyle_jumps; T-cor:kyle_unique_fee (small fees); S-bridge_rem, S-bridge_prop_test, S-bridge_thm_lock, S-bridge_prop_empty.

Parts missing from the PARTIAL rows:

- S-thm:wid_search (ii) and (iii), the log log T bounds; existence of an equilibrium in S-rem:wid_compete.
- S-prop:char_exact (ii) and (iii) for general cones; S-prop:char_signed (i) when kᵀQk = 0.
- S-thm:rate_notice (i) and the upper bounds in (iii) and (iv); S-thm:rate_standing (ii) and the upper bound in (iii); S-prop:rate_notice_more (i)–(iii).
- T-prop:cts_lock for strategies other than finitely many trades; T-thm:cts_ratio (i), and (ii) for Brownian motion; T-thm:cts_window (i); T-thm:cts_reveal (ii) and the link of (i) and (iii) to the path of the books.
- T-thm:kyle_iso, T-thm:kyle_small, T-thm:kyle_bound and T-cor:kyle_compact in T-sec:kyle_local: only steps are in Lean.
- S-bridge_thm_exact for pooled signals; S-bridge_thm_repair (iii), and with it the last claim of prop:kink_bound; S-bridge_thm_wake (ii)–(v) and every statement in it on stationary laws, probabilities or entry; S-bridge_prop_trade (i) and (iii).

Statements replaced by another route: the display S-eq:gab_be (Berry–Esseen) is not formalised; V77_WindowBound.Pods.window takes its place.
