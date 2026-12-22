# Lean coverage of the main-text results (tex at commit 6f1550cb, 21 Dec 2026)

FULL = the printed mathematical statement is proved; every difference is in the row. PARTIAL = a printed part is missing. CORE = only deterministic or algebraic steps. NONE = nothing.
`MF_*`, `V77_*`: `v38_empirical_staging/lean_verification/Proofs/Formal` (built and checked for this map). "RE": `research_extension/current_manuscript_lean_20261008/CurrentProofs`; signatures read, **not rebuilt here**, and not in the V77 axiom audit.

| Result | Lean names | Status | What Lean proves versus the paper |
|---|---|---|---|
| prop:mf_invisibility (remark) | MF_SmoothClarke: tape_eq_of_dormant, tape_law_eq_of_dormant; V77_Invisibility.netting_invisible | FULL | same |
| thm:mf_netting_atom | MF_NettingAtom: netting_atom_part_i, netting_subdifferential, netting_atomless_hasDerivAt, netting_atomless_awakens, netted_halfWidth, netting_linear_shrinkage | FULL | same |
| thm:mf_smooth_imposs | MF_SmoothClarke.thm_2_5_smooth_imposs | FULL | same |
| thm:mf_clarke_char | MF_SmoothClarke: thm_2_6_sufficiency, thm_2_6_necessity, thm_2_6_L1_kink; V77_LeastKink: least_locking_fee, add_on_form | FULL | same; last sentence is new |
| prop:mf_attribution | V77_BillingUnits: split_sandwich, split_marginal_fee, split_pure_kink, merge_marginal_fee, sign_pair_awakens, expost_*; V77_BorelFee: borel_marginal_fee, borel_pair_awakens | FULL | an absolutely continuous density is stated as f(b)-f(a)=∫f' |
| prop:mf_audit_eq | V77_BillingUnits: audit_iff, audit_min_probability, expost_deterred, expost_margin | FULL | same |
| thm:mf_trilemma | MF_Trilemma.thm_2_8_trilemma | FULL | one extra hypothesis for netted rules, E\|u0\|<∞ |
| prop:mf_joint_sat | V77_JointSat.joint_sat | FULL | one period of the i.i.d. economy; conditions on z only, not on the independent past |
| lem:h1_potential | V77_ClassL: isEq_iff_isMin, m_unique, exists_eq_of_quadratic | FULL | existence is for the printed linear-plus-quadratic costs |
| prop:h1_identity | V77_ClassL: breach_identity, identity_i, identity_ii, identity_at_equilibrium | FULL | same |
| prop:h1_floor | V77_ClassL.breach_floor | FULL | same |
| cor:h1_trilemma_derived | V77_Copycat: copycat_engine, cor_derived_sup, cor_h1_trilemma_derived | PARTIAL | main claim proved; closing numerical claims (0.3163, 0.1226, +0.66%, -5.2%, 1.1320/1.4053/1.6366) are not |
| thm:natural_uncond_witness | V77_NaturalWitness: natural_i, natural_ii, natural_ii_locked, natural_iii_gross, _smooth, _netted, natural_iii_forces_kink | FULL | matches the current sign (μ0-\|τ'±(0)\|)₊²; the earlier sign is refuted by printed_minus_floor_false |
| thm:duality_bahadur | (i) V77_Oscillation: locks_iff, locks_with_spread_iff; V77_Intrinsic: spread_locks_iff, spread_least_fee, crossing_margin, crossing_spread. (ii) V77_Bahadur.bahadur_savage; V77_SelfCert: no_self_certifying, gaussian_no_self_certifying | FULL | integrability of R and measurability of U are explicit; self-certification uses the corrected (N2), see error 1 |
| thm:bang_bang_mechanism | V77_BangBang: bang_bang_i, _ii_threshold, _ii_growth, _iii, partial_audit_violates | FULL | strict violation for 0<q<1/m needs τ>0 (at τ=0 there is nothing to evade) |
| thm:unified_netting_scaling | V77_Scaling: scaling_i, scaling_ii, scaling_ii_uniform, scaling_iv; V77_LocalLimit.llt_uniform; V77_Crowding: crowd_variance, crowding, crowding_regimes | FULL | local CLT with rate is proved for (i),(ii). (iii) takes the bounds S-eq:crowd_llt as hypotheses, as the paper does; the corrected rate max{M⁻¹B^-½, M^-½B⁻¹} is what is proved |
| thm:conservation_law | V77_BangBang: conservation_law, conservation_all_q, conservation_regimes | PARTIAL | inequality and both regimes proved; the passive sample-size display (eq:conservation_sample_barrier) is not in Lean as stated |
| n:suff | RE Paper1EquilibriumInvariance.p1_eq_market_invariance | FULL | path by path, laws follow |
| n:ident | RE p1_thm_merged_model_identification, _converse; p1_thm_merged_measure_identified | PARTIAL | iff for impulse responses; not stated for price laws; last sentence (order 2K-1 perturbation) missing |
| prop:stress_invisible | RE p1_sat_stress_invariance, p1_sat_sufficiency | PARTIAL | invisibility proved; "observable only after" is covered only by examples |
| n:cost | RE p1_thm_kcohort_gauss_radau_every_K, p1_thm_passive_cost_gauss_radau_every_K | PARTIAL | sample-size bound for every K proved; W1 separation clause missing |
| prop:general_memory_rate | RE p1_thm_general_memory_rate, p1_thm_general_memory_lower | FULL | two finite-sample bounds, for the supremum over 1-Lipschitz functionals |
| n:passiveupper | RE p1_passive_budget_step, p1_passive_budget_rate | CORE | the estimation-error bound is a hypothesis |
| n:separation | RE p1_thm_reset_budget; p1_targetK_separation, p1_targetK_margin_eventually_pos | PARTIAL | uniform cut proved for reset records; halt side has margins and ceilings but no single sample-size theorem |
| n:target | MF_Gaps: uniform_cut_decision, two_market_example, targeted_halt, ex_halt_closed, panelB_arith | PARTIAL | budgets proved; 2.03e6 is arithmetic from the rounded gap 2.31e-3 taken as input; 2.88e6 not checked |
| n:pilot (remark) | RE p1_pilot_equilibrium_correction, p1_thm_tagged_recovery_all_classes | CORE | identity and tagged recovery; S-thm:pilot_full not formalized end to end |
| thm:kink_reveals | V77_KinkCurve: B_convex, unit_response, buy_curve_identifies, _truncated, curve_iff, tape_law_eq, two_sided_iff, two_sided_cancel, count_estimate, count_exact, zero_flow_unseen; V77_KinkReveals | FULL | (i)–(v); "unit point mass" is stated as jumps of the right derivative -N_h |
| prop:sweep_extrapolate | – | NONE | new since the work began |
| cor:kink_groups | V77_BaseOrder: groups_first_response, groups_truncated, groups_pooled, halt_budget | PARTIAL | (i) and the halt budget bound of (iii). NONE for (ii), the sampling rate in (iii), (iv), and the new (v) |
| thm:base_order | V77_BaseOrder: alone_mono, alone_finest, alone_locked, mixed_not_locked, separate_determines_coarse, fibre_subset, range_subset, strict_example, common_to_coarsest, common_rate_fails, verdict_sound, verdict_maximal; V77_KinkCurve.curve_iff; V77_AuditFloor.abstention_bound_record | FULL | stated at a fixed history, applied history by history |
| prop:audit_floor | V77_AuditFloor: audit_floor_printed, audit_floor_sup_value | FULL | [0,∞]-valued, as printed; the supremum claim is stated for any family that approaches the ceiling or is unbounded |
| thm:rule | V77_Rule.the_rule | FULL with differences | two explicit non-degeneracy hypotheses; (3) reads "each interval contains (0,∞)"; see errors 2 and 3 |
| thm:kinked_level2_bridge | V77_Bridge: bridge_i, bridge_ii, bridge_iii | FULL | "(Δη)^-(4K-2) bound unchanged" follows from the KL equality and is not a separate theorem |
| prop:internal_netting | V77_GaussianNetting.internal_netting | FULL | same |

Main-text totals: 34 results; FULL 23, PARTIAL 8, CORE 2, NONE 1. thm:rule counts as FULL with the differences shown.

Build: 25 modules + V77_Audit; 388 theorem/lemma declarations; 386 use exactly propext, Classical.choice, Quot.sound and 2 use none.

Now in the Online Supplement:
| S-thm:constructive_frontier | V77_Frontier: frontier_i, frontier_i_pod_threshold, frontier_i_gain_theta, frontier_ii, frontier_ii_junction_unique, frontier_iii_bound, frontier_iii_statics | FULL | pod-count statements take M·p²→c_p as input |
|---|---|---|---|
| S-thm:kyle_nash_endogenous | V77_KyleNash: kyle_i_desk, kyle_slope, kyle_bayes, kyle_i_equation, kyle_i_equilibrium, kyle_ii_desk, kyle_ii_market, kyle_iii | FULL | wording unchanged by the move |
| S-thm:s12_pooling_DK | – | NONE | the corrected order K-1+ceil(K/D) is not in any V77 file |

## Errors and gaps still in the printed statements
1. Supplement prop:selfcert_L (N2): "s1 takes two distinct values of the same sign, each with positive probability" fails for Gaussian signals, to which the paper applies it. Correct: s1 is not a.s. constant on {s1>0}, or not on {s1<0}.
2. thm:rule "only if": needs the class to contain a population with a dormant strategy (else (2) is not necessary) and one with at least two active strategies. With one active strategy a two-sided sweep already identifies it (V77Rule.single_two_sided), so (3) is not necessary.
3. thm:rule (3): [0,∞) is necessary only among closed intervals; (0,∞) also works.
4. thm:bang_bang_mechanism (i): "strictly violates" needs τ>0.
Already corrected in the tex: the minus-sign floor, the conservation inequality for qm>1, the crowding rate, junction feasibility.

## Not reasonable now
n:passiveupper (concentration for least squares on a dependent record is not in Mathlib); S-thm:pilot_full; cor:kink_groups (ii),(iv) for general K.
