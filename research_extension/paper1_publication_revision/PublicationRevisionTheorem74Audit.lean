import PublicationRevision22
import PublicationRevision34
import PublicationRevision36a
import PublicationRevision36f
import PublicationRevision36
import PublicationRevision37k
import PublicationRevision38a
import PublicationRevision38i
import PublicationRevision46a
import PublicationRevision46b
import PublicationRevision46
import PublicationRevision50
import PublicationRevision79
import PublicationRevision80
import PublicationRevision84

/-!
# Paper 1: audit of the Lean declarations cited for main Theorem 7.4 (`n:exactrate`)

The claims register of the paper (Technical Appendix, Table `tab:claims_full`, row of Theorem 7.4) cites 46 Lean
declarations. This file prints the foundations each one depends on and fails to compile if any of them depends on
anything other than `propext`, `Classical.choice` and `Quot.sound`. A name in the list that does not resolve to a
declaration is a compile error, so the list cannot drift from the files.

`#print axioms` is transitive: each line covers every declaration the theorem depends on.

No theorem is stated or proved here. The correspondence between these statements and the printed theorem is in
`PublicationRevisionTheorem74Audit_CORRESPONDENCE.md`.
-/

#print axioms Paper1Revision34.uniform_finite_population_price_rate
#print axioms Paper1Revision38.main_theorem_7_4_ii_unconditional
#print axioms Paper1Revision38.main_theorem_7_4_ii_example_unconditional
#print axioms Paper1Revision37.error_record_exact_rate_unconditional
#print axioms Paper1Revision37.price_record_exact_rate_unconditional
#print axioms Paper1Revision38.lemmaA_signed_measure
#print axioms Paper1Revision37.lemmaB_upper_modulus_unconditional
#print axioms Paper1Revision50.main_theorem_7_4_ii_harmonic
#print axioms Paper1Revision50.price_record_exact_rate_harmonic
#print axioms Paper1Revision50.error_record_exact_rate_harmonic
#print axioms Paper1Revision50.lemmaB_upper_modulus_harmonic
#print axioms Paper1Revision36.hSlit_continuousOn
#print axioms Paper1Revision36.hSlit_strictMonoOn
#print axioms Paper1Revision36.hSlit_mem_Ioo
#print axioms Paper1Revision36.hSlit_gt_gamma
#print axioms Paper1Revision36.hSlit_Fr
#print axioms Paper1Revision46.slit_map_surjective
#print axioms Paper1Revision46.slitHarmonicMeasure_existsUnique
#print axioms Paper1Revision46.slitHarmonicMeasure_eq_log_conformal
#print axioms Paper1Revision46.slitHarmonicMeasure_eq_hSlit
#print axioms Paper1Revision46.harmonic_eqOn_of_tendsto
#print axioms Paper1Revision46.slitHarmonicMeasure_gt_gamma
#print axioms Paper1Revision46.slitHarmonicMeasure_one_sub_le
#print axioms Paper1RawPrice.geometric_acov_inversion
#print axioms Paper1RawPrice.geometric_acov_truncation
#print axioms Paper1RawPrice.modulus_tradeoff
#print axioms Paper1RawPrice.joukowski_slit_distance
#print axioms Paper1RawPrice.bretagnolle_huber_one_twelfth
#print axioms Paper1RawPrice.post_cut_root_error
#print axioms Paper1Revision79.price_rate_equilibrium_variance
#print axioms Paper1Revision79.price_record_exact_rate_equilibrium_variance
#print axioms Paper1Revision36.slitAnnulusCert_exists
#print axioms Paper1Revision80.main_theorem_7_4_ii_band
#print axioms Paper1Revision80.main_theorem_7_4_ii_band_unconditional
#print axioms Paper1Revision80.main_theorem_7_4_ii_harmonic_band
#print axioms Paper1Revision80.main_theorem_7_4_ii_band_example
#print axioms Paper1Revision83.full_cut_target
#print axioms Paper1Revision83.error_record_two_stage_rate
#print axioms Paper1Revision83.price_record_two_stage_rate
#print axioms Paper1Revision84.dealer_condition
#print axioms Paper1Revision84.errorRecord_law
#print axioms Paper1Revision84.equilibrium_process_exists
#print axioms Paper1Revision84.price_rate_on_equilibrium
#print axioms Paper1Revision84.lower_bound_on_equilibrium
#print axioms Paper1Revision84.error_record_two_stage_on_equilibrium
#print axioms Paper1Revision84.price_record_two_stage_on_equilibrium

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let targets : List Name := [
    ``Paper1Revision34.uniform_finite_population_price_rate,
    ``Paper1Revision38.main_theorem_7_4_ii_unconditional,
    ``Paper1Revision38.main_theorem_7_4_ii_example_unconditional,
    ``Paper1Revision37.error_record_exact_rate_unconditional,
    ``Paper1Revision37.price_record_exact_rate_unconditional,
    ``Paper1Revision38.lemmaA_signed_measure,
    ``Paper1Revision37.lemmaB_upper_modulus_unconditional,
    ``Paper1Revision50.main_theorem_7_4_ii_harmonic,
    ``Paper1Revision50.price_record_exact_rate_harmonic,
    ``Paper1Revision50.error_record_exact_rate_harmonic,
    ``Paper1Revision50.lemmaB_upper_modulus_harmonic,
    ``Paper1Revision36.hSlit_continuousOn,
    ``Paper1Revision36.hSlit_strictMonoOn,
    ``Paper1Revision36.hSlit_mem_Ioo,
    ``Paper1Revision36.hSlit_gt_gamma,
    ``Paper1Revision36.hSlit_Fr,
    ``Paper1Revision46.slit_map_surjective,
    ``Paper1Revision46.slitHarmonicMeasure_existsUnique,
    ``Paper1Revision46.slitHarmonicMeasure_eq_log_conformal,
    ``Paper1Revision46.slitHarmonicMeasure_eq_hSlit,
    ``Paper1Revision46.harmonic_eqOn_of_tendsto,
    ``Paper1Revision46.slitHarmonicMeasure_gt_gamma,
    ``Paper1Revision46.slitHarmonicMeasure_one_sub_le,
    ``Paper1RawPrice.geometric_acov_inversion,
    ``Paper1RawPrice.geometric_acov_truncation,
    ``Paper1RawPrice.modulus_tradeoff,
    ``Paper1RawPrice.joukowski_slit_distance,
    ``Paper1RawPrice.bretagnolle_huber_one_twelfth,
    ``Paper1RawPrice.post_cut_root_error,
    ``Paper1Revision79.price_rate_equilibrium_variance,
    ``Paper1Revision79.price_record_exact_rate_equilibrium_variance,
    ``Paper1Revision36.slitAnnulusCert_exists,
    ``Paper1Revision80.main_theorem_7_4_ii_band,
    ``Paper1Revision80.main_theorem_7_4_ii_band_unconditional,
    ``Paper1Revision80.main_theorem_7_4_ii_harmonic_band,
    ``Paper1Revision80.main_theorem_7_4_ii_band_example,
    ``Paper1Revision83.full_cut_target,
    ``Paper1Revision83.error_record_two_stage_rate,
    ``Paper1Revision83.price_record_two_stage_rate,
    ``Paper1Revision84.dealer_condition,
    ``Paper1Revision84.errorRecord_law,
    ``Paper1Revision84.equilibrium_process_exists,
    ``Paper1Revision84.price_rate_on_equilibrium,
    ``Paper1Revision84.lower_bound_on_equilibrium,
    ``Paper1Revision84.error_record_two_stage_on_equilibrium,
    ``Paper1Revision84.price_record_two_stage_on_equilibrium]
  let mut bad : Array String := #[]
  for c in targets do
    let axs ← liftCoreM (Lean.collectAxioms c)
    for a in axs do
      if !([`propext, `Classical.choice, `Quot.sound].contains a) then
        bad := bad.push s!"{c}: {a}"
  if !bad.isEmpty || targets.length != 46 then
    throwError s!"Theorem 7.4 audit failed: {targets.length} declarations, nonstandard {bad}"
  logInfo s!"Theorem 7.4 declarations audited: {targets.length}; nonstandard axioms: {bad}"
