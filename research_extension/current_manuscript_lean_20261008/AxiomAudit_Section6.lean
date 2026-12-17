import CurrentProofs.Paper1AdaptiveAI_Core
import CurrentProofs.Paper1AdaptiveAI_Dynamics
import CurrentProofs.Paper1AdaptiveAI_Lyapunov

-- Axiom audit for all 39 Section 6 Adaptive-AI Lean 4 theorems (must use only propext, Classical.choice, Quot.sound)
#print axioms CurrentMM.lem_adapt_schur_charpoly
#print axioms CurrentMM.lem_adapt_schur_jury
#print axioms CurrentMM.lem_adapt_schur_neimark_sacker
#print axioms CurrentMM.lem_adapt_ign_iff
#print axioms CurrentMM.lem_adapt_ign_random_walk
#print axioms CurrentMM.thm_adapt_phase_denom_pos
#print axioms CurrentMM.thm_adapt_phase_trig_identity
#print axioms CurrentMM.thm_adapt_phase_acrit_root
#print axioms CurrentMM.thm_adapt_phase_acrit_zero
#print axioms CurrentMM.thm_adapt_phase_acrit_bounds
#print axioms CurrentMM.thm_adapt_phase_acrit_strictAnti
#print axioms CurrentMM.thm_adapt_phase_sign_iff
#print axioms CurrentMM.thm_adapt_phase_residue_pos
#print axioms CurrentMM.thm_adapt_phase_regime1_eq
#print axioms CurrentMM.thm_adapt_phase_regime2_escape_rate
#print axioms CurrentMM.prop_adapt_cournot_leading_coeff
#print axioms CurrentMM.prop_adapt_cournot_doubles_threshold
#print axioms CurrentMM.thm_adapt_crowding_monotone
#print axioms CurrentMM.thm_adapt_crowding_cliff
#print axioms CurrentMM.thm_adapt_crowding_rent_dissipation
#print axioms CurrentMM.thm_adapt_nonid_dormancy
#print axioms CurrentMM.thm_adapt_nonid_strip_contraction
#print axioms CurrentMM.thm_adapt_nonid_two_branch_exit
#print axioms CurrentMM.thm_adapt_nonid_rational_certificate
#print axioms CurrentMM.lyapunov_eps_eq
#print axioms CurrentMM.lyapunov_F_eq
#print axioms CurrentMM.lyapunov_full_eq
#print axioms CurrentMM.C_r_eq_from_lyapunov
#print axioms CurrentMM.lyapunov_C0_eq_covZero
#print axioms CurrentMM.lyapunov_V_pole_residue
#print axioms CurrentMM.lyapunov_R_upper_limit
#print axioms CurrentMM.lyapunov_R_lower_limit
#print axioms CurrentMM.lyapunov_regime1_interior_eq
#print axioms CurrentMM.jury_implies_schur_complex
#print axioms CurrentMM.adapt_ode_escape_bound
#print axioms CurrentMM.adapt_ode_sqrt_enclosure
#print axioms CurrentMM.adapt_rent_dissipation_tendsto
#print axioms CurrentMM.adapt_cartel_strict_interior
#print axioms CurrentMM.adapt_4d_charpoly_factor
