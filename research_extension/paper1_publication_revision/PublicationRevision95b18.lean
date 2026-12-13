import PublicationRevision88
import PublicationRevision95b16

/-!
# Paper 1, Revision 95b18: the processes of Proposition S5.2 and Corollary S8.2(i) exist

* `supp_S5_2_witness`: for every economy with nonnegative weights, memories in `[0, 1)` and budget below one there are
  a probability space, shocks, reporting errors independent of the shocks, and a stationary closed loop driven by the
  shocks.
* `supp_S8_2_i_witness`: the same for every positive-impact equilibrium, with the equilibrium process of Revision 82.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open Paper1Revision33 Paper1Revision55c Paper1Revision82 Paper1Revision84 Paper1Revision85 Paper1Revision86
    Paper1Revision88

/-- Gaussian shocks of Revision 84 are shocks in the sense of Revision 95b10. -/
theorem shocks_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ}
    {q : ℝ≥0}
    (h : GaussianShocks P ξ q) (hm : ∀ t, Measurable (ξ t)) : Shocks P ξ q where
  meas := hm
  mem := shock_memLp h.law 0
  indep := h.indep
  ident t := ⟨(hm t).aemeasurable, (hm 0).aemeasurable, by rw [(h.law t).map_eq, (h.law 0).map_eq]⟩
  mean := by rw [(h.law 0).integral_eq, integral_id_gaussianReal]
  var := by
    have h1 : ∫ ω, (ξ 0 ω)^2 ∂P = ∫ y, y^2 ∂(gaussianReal 0 q) := by
      rw [← (h.law 0).map_eq, integral_map (hm 0).aemeasurable (by fun_prop)]
    have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 q) (X := fun y => y) aemeasurable_id
      (by simp)
    rw [h1, ← h2]
    exact variance_fun_id_gaussianReal

/-- Two independent sequences of Gaussian shocks on one probability space. -/
theorem two_shocks (q q' : ℝ≥0) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ξ ε : ℤ → Ω → ℝ), GaussianShocks P ξ q ∧ GaussianShocks P ε q' ∧ (∀ t, Measurable (ξ t)) ∧
    (∀ t, Measurable (ε t)) ∧
      IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P := by
  let P₁ (q : ℝ≥0) : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 q)
  have l1 (q : ℝ≥0) (t : ℤ) : (P₁ q).map (fun ω : ℤ → ℝ => ω t) = gaussianReal 0 q := Measure.infinitePi_map_eval _ t
  have hfst : ((P₁ q).prod (P₁ q')).map Prod.fst = P₁ q := by simp [Measure.map_fst_prod]
  have hsnd : ((P₁ q).prod (P₁ q')).map Prod.snd = P₁ q' := by simp [Measure.map_snd_prod]
  have m1 (t : ℤ) : Measurable fun ω : (ℤ → ℝ) × (ℤ → ℝ) => ω.1 t := (measurable_pi_apply t).comp measurable_fst
  have m2 (t : ℤ) : Measurable fun ω : (ℤ → ℝ) × (ℤ → ℝ) => ω.2 t := (measurable_pi_apply t).comp measurable_snd
  have k1 (t : ℤ) : ((P₁ q).prod (P₁ q')).map (fun ω => ω.1 t) = gaussianReal 0 q := by
    have h := Measure.map_map (μ := (P₁ q).prod (P₁ q')) (measurable_pi_apply t) measurable_fst
    rw [hfst, l1] at h
    exact h.symm
  have k2 (t : ℤ) : ((P₁ q).prod (P₁ q')).map (fun ω => ω.2 t) = gaussianReal 0 q' := by
    have h := Measure.map_map (μ := (P₁ q).prod (P₁ q')) (measurable_pi_apply t) measurable_snd
    rw [hsnd, l1] at h
    exact h.symm
  refine ⟨_, _, (P₁ q).prod (P₁ q'), inferInstance, fun t ω => ω.1 t, fun t ω => ω.2 t,
    ⟨fun t => ⟨(m1 t).aemeasurable, k1 t⟩, ?_⟩, ⟨fun t => ⟨(m2 t).aemeasurable, k2 t⟩, ?_⟩, m1, m2, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map m1]
    simp only [k1]; exact hfst
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map m2]
    simp only [k2]; exact hsnd
  · exact indepFun_prod (μ := P₁ q) (ν := P₁ q') (X := fun ω => ω) (Y := fun ω => ω) measurable_id measurable_id

/-- **The hypotheses of Proposition S5.2 can be met** for every economy and all variances. -/
theorem supp_S5_2_witness {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hS : a+κ*∑ i, w i/(1-r i) < 1) (v σ2 : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ ε x : ℤ → Ω → ℝ)
      (y : Fin K → ℤ → Ω → ℝ), Shocks P ξ v ∧ Shocks P ε σ2 ∧ IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P ∧
      StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y := by
  obtain ⟨Ω, _, P, _, ξ, ε, h1, h2, m1, m2, h3⟩ := two_shocks v σ2
  obtain ⟨b, hb1, hr⟩ := rates_bound r hr0 hr1
  obtain ⟨x, y, hy⟩ := passiveProcess_exists (s := Finset.univ) (m := 1-(a+κ*∑ i, w i/(1-r i))) h1 ha hκ.le
      (by linarith) hb1
    (fun i _ => hw i) hr (by linarith)
  exact ⟨Ω, _, P, inferInstance, ξ, ε, x, y, shocks_of_gaussian h1 m1, shocks_of_gaussian h2 m2, h3, hy⟩

/-- **The hypotheses of Corollary S8.2(i) can be met** at every positive-impact equilibrium. -/
theorem supp_S8_2_i_witness {K : ℕ} (E : PosEq K) (σ2 : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ ε H x : ℤ → Ω → ℝ)
      (u : Fin K → ℤ → Ω → ℝ), Shocks P ξ E.sX2 ∧ Shocks P ε σ2 ∧ IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P ∧
      StationaryPath P Finset.univ E.w E.r E.ab E.κ E.D ξ H x u := by
  obtain ⟨Ω, _, P, _, ξ, ε, h1, h2, m1, m2, h3⟩ := two_shocks ⟨E.sX2, E.hsX2.le⟩ σ2
  obtain ⟨b, hb1, hr⟩ := rates_bound E.r E.hr0 E.hr1
  have hcoh : E.D = 1-E.κ*finiteStieltjes Finset.univ E.w E.r E.D := E.hcoh
  have hE : InventoryEq E.ab E.A (Real.sqrt E.sF2) (Real.sqrt E.sX2) E.κ E.D E.V E.w E.r :=
    { D_ne := E.D_pos.ne'
      pole := fun i => (E.hDr i).ne'
      cohort := hcoh
      dealer := E.hdeal
      variance := by rw [Real.sq_sqrt E.hsF2.le, Real.sq_sqrt E.hsX2.le]; exact E.hV
      stable := Paper1Revision59.inventory_equilibrium_schur_stable _ E.D E.ab E.w E.r E.hκ E.hab0 E.D_gt_ab E.hr0
          E.hDr E.hw
        hcoh }
  obtain ⟨H, x, u, h⟩ := stationaryPath_exists_of_causalPair P Finset.univ E.w E.r E.ab E.κ E.D b ξ
      (shock_memLp h1.law) _
    (shock_norm h1.law) hE.root E.hκ.ne' hE.D_ne (fun i _ => sub_ne_zero.mpr (hE.pole i)) hb1 hr
    (hE.causalPair E.hκ.ne' E.hr0 E.hr1)
  exact ⟨Ω, _, P, inferInstance, ξ, ε, H, x, u, shocks_of_gaussian h1 m1, shocks_of_gaussian h2 m2, h3, h⟩

end Paper1Revision95B
