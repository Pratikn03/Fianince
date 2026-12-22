# Lean coverage of the paper's main results (Main, Online Supplement and Technical Appendix of 22 Dec 2026)

FULL = the printed mathematical statement is proved; every difference is in the row. PARTIAL = a printed part is missing. CORE = only deterministic or algebraic steps. NONE = nothing.
`MF_*`, `V77_*`: `v38_empirical_staging/lean_verification/Proofs/Formal` (built and audited by `V77_Audit.lean`). "RE": `research_extension/current_manuscript_lean_20261008/CurrentProofs`; signatures read, not rebuilt for this map, and not in the V77 axiom audit.
The header comment of each `V77_*` file lists every difference between its statements and the printed ones.

## Main text: the ten numbered results that carry Theorems A, B and C

No Lean statement is Theorem A, B or C itself. Each clause is a case of these ten results; how they combine is argued on paper.

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| thm:mf_netting_atom | MF_NettingAtom: netting_atom_part_i, netting_subdifferential, netting_atomless_hasDerivAt, netting_atomless_awakens, netted_halfWidth, netting_linear_shrinkage | FULL | same |
| thm:mf_smooth_imposs | MF_SmoothClarke.thm_2_5_smooth_imposs | FULL | same |
| thm:mf_clarke_char | MF_SmoothClarke: thm_2_6_sufficiency, thm_2_6_necessity, thm_2_6_L1_kink; V77_LeastKink: least_locking_fee, add_on_form | FULL | same; last sentence is new |
| prop:mf_attribution | V77_BillingUnits: split_sandwich, split_marginal_fee, split_pure_kink, merge_marginal_fee, sign_pair_awakens, expost_*; V77_BorelFee: borel_marginal_fee, borel_pair_awakens | FULL | an absolutely continuous density is stated as f(b)-f(a)=∫f' |
| thm:bang_bang_mechanism | V77_BangBang: bang_bang_i, _ii_threshold, _ii_growth, _iii, partial_audit_violates | FULL | the remark in (ii) on other losses is S-prop:audit_exact (iii), checked in V77_AuditExact; in the remark on flow that reacts to the rate the growth with √M is not checked |
| thm:unified_netting_scaling | V77_Scaling: scaling_i, scaling_ii, scaling_ii_uniform, scaling_iv; V77_LocalLimit.llt_uniform; V77_Crowding: crowd_variance, crowding, crowding_regimes | FULL | local CLT with rate is proved for (i),(ii). (iii) takes the bounds S-eq:crowd_llt as hypotheses, as the paper does; the corrected rate max{M⁻¹B^-½, M^-½B⁻¹} is what is proved |
| thm:kink_reveals | V77_KinkCurve: B_convex, unit_response, buy_curve_identifies, _truncated, curve_iff, tape_law_eq, two_sided_iff, two_sided_cancel, count_estimate, count_exact, zero_flow_unseen; V77_KinkReveals | FULL | (i)–(v); "unit point mass" is stated as jumps of the right derivative -N_h |
| prop:audit_floor | V77_AuditFloor: audit_floor_printed, audit_floor_sup_value | FULL | [0,∞]-valued, as printed; the supremum claim is stated for any family that approaches the ceiling or is unbounded |
| thm:rule | V77_Rule.the_rule | FULL | the printed non-degeneracy conditions are explicit hypotheses |
| thm:unit_rate | V77_UnitRate: upper_rate, lower_rate; upper_finite, sizes_to_loss, moments_to_measure, kl_bound, price_is_market | BOTH BOUNDS | the two rate bounds are separate theorems with the same exponent 4K'-2 and different constants; N*(ε) is not defined as one object |

Totals: 9 FULL; for the tenth, thm:unit_rate, both rate bounds are proved as separate statements.

Also in the main text:

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| prop:mf_invisibility (remark) | MF_SmoothClarke: tape_eq_of_dormant, tape_law_eq_of_dormant; V77_Invisibility.netting_invisible | FULL | same |
| prop:reacting_atom | V77_ReactingAtom: atom_eq, F_mono, F_tendsto_one, reacting_lock, tauN_le_exog, tauN_tendsto, own_friction_limit, conditioning_deriv, conditioning_enters, full_stop_iff, joint_deriv, joint_expected, joint_enters | PARTIAL | (i) and (iii) as printed; of (ii) only the limit τ_N → ḡ when each pod has its own friction. Not proved: the rate τ_N² = ḡ b √(πvM/2)(1+O(M^-¼)) |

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
| n:pilot (remark) | RE p1_pilot_equilibrium_correction, p1_thm_tagged_recovery_all_classes | CORE | identity and tagged recovery; S-thm:pilot_full not formalized end to end |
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
| n:target | MF_Gaps: uniform_cut_decision, two_market_example, targeted_halt, ex_halt_closed, panelB_arith; V77_TargetNumbers: tests_iff, quantile95, quantile975, gap_bounds, count_95, count_975, printed_formula, halt_other | PARTIAL | budgets, halts and both test counts (2.03e6, 2.88e6) proved for every test; the count of 2 class reports is not formalised |

Totals for the 34 numbered results that the main text had before results were moved (nine of the ten above, prop:mf_invisibility, and the two tables of moved results): FULL 32, PARTIAL 1, CORE 1, NONE 0.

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
| S-thm:gab_rate, S-cor:gab_nonquad, S-thm:gab_audit, remarks "Any convex fee", "Pods that respond separately" and "Drift" of S-app:reacting_atom | – | NONE | paper proofs; numerical check in `scripts/check_reacting_atom.py` |
| S-sec:widen (S-prop:wid_*, S-thm:wid_search, S-rem:wid_compete) | – | NONE | paper proofs; numerical checks in `scripts/check_ratchet_ladder.py`, `scripts/check_feedback_coordination.py` and `scripts/check_tiers.py` |
| T-thm:marginal_kl_exact | – | NONE | paper proof; numerical check in `scripts/check_marginal_kl.py` |
| T-sec:kyle_local | – | NONE | paper proofs; numerical check in `scripts/check_kyle_local.py` |

## Build and audit

42 modules + V77_Audit; 1218 theorem/lemma declarations; 1216 use exactly propext, Classical.choice, Quot.sound and 2 use none.
Whole bundle: 93 modules, 1,860 public theorems (`lean_counts.json`, written by `scripts/count_mathlib_bundle.py`).

## Printed statements corrected after the Lean work

These were listed here as errors and are corrected in the tex: condition (N2) of S-prop:selfcert_L; the non-degeneracy conditions and the interval (0,∞) in thm:rule; "τ>0" in thm:bang_bang_mechanism (i); the minus-sign floor of thm:natural_uncond_witness; the conservation inequality for qm>1; the crowding rate; junction feasibility.

## Not formalised

S-thm:pilot_full (only the identity and tagged recovery are in Lean).
