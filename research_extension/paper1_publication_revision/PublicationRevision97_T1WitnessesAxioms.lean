import PublicationRevision97_T1Witnesses

/-!
# Axioms Audit for Paper 1, Revision 97 (Workstream T1 Witnesses)

Verifies that every lemma and witness theorem in `PublicationRevision97_T1Witnesses`
depends solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms.
-/

#print axioms Paper1Revision97.kappaMinus_eq_div
#print axioms Paper1Revision97.kappaMinus_hasDerivAt
#print axioms Paper1Revision97.p1SM_hasDerivAt
#print axioms Paper1Revision97.p1Fcut_hasDerivAt
#print axioms Paper1Revision97.kappaMinus_antitone_on
#print axioms Paper1Revision97.deriv_lb_shared
#print axioms Paper1Revision97.strictMonoOn_of_hasDerivAt_pos

#print axioms Paper1Revision97.t1_moments_match
#print axioms Paper1Revision97.t1_resolvent_iteratedDerivWithin
#print axioms Paper1Revision97.t1_fz_regularity
#print axioms Paper1Revision97.t1_kappa_at_DA
#print axioms Paper1Revision97.t1_FA_root
#print axioms Paper1Revision97.t1_deriv_ge_nu
#print axioms Paper1Revision97.t1_F_neg_below
#print axioms Paper1Revision97.t1_DB_exists
#print axioms Paper1Revision97.t1_pre_roots_exist
#print axioms Paper1Revision97.t1_stability_of_root
#print axioms Paper1Revision97.t1_1_theorem_7_3_iii_witness

#print axioms Paper1Revision97.t2_retained_filter
#print axioms Paper1Revision97.t2_removed_filter
#print axioms Paper1Revision97.t2_kappa_pre
#print axioms Paper1Revision97.t2_kappa_post
#print axioms Paper1Revision97.t2_pre_post_roots
#print axioms Paper1Revision97.t2_regularity_and_isolation
#print axioms Paper1Revision97.t2_pilot_correction_all_m
#print axioms Paper1Revision97.t1_2_theorem_7_5_iv_witness
