import Mathlib

/-!
# thm:duality_bahadur (ii), first half — no finite upper confidence bound for the class bound

`Q` ranges over a class of laws of `(X, R)` closed under point-mass contamination.  The target is
`θ(Q) = ess sup |E_Q[R | X]| ∈ [0, ∞]`.  Any statistic `U` of `n` i.i.d. pairs with
`Qⁿ(U ≥ θ(Q)) ≥ 1 - α` for all `Q` in the class satisfies `Qⁿ(U = ∞) ≥ 1 - α` for all `Q` in it.

The laws of the class have integrable `R`, so that `E_Q[R | X]` is defined.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace V77Bahadur

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `θ(Q) = ess sup |E_Q[R | X]|`. -/
noncomputable def θ (Q : Measure (𝒳 × ℝ)) : ℝ≥0∞ :=
  eLpNorm (Q[(fun p : 𝒳 × ℝ => p.2) | MeasurableSpace.comap Prod.fst inferInstance]) ∞ Q

/-- `(1-δ) Q + δ Dirac_{(x₀, M)}`. -/
noncomputable def contam (Q : Measure (𝒳 × ℝ)) (δ : ℝ≥0∞) (x0 : 𝒳) (M : ℝ) : Measure (𝒳 × ℝ) :=
  (1 - δ) • Q + δ • Measure.dirac (x0, M)

/-- On an atom `{X = x₀}` of positive mass the conditional expectation is the elementary one;
hence `θ ≥ M` for the contaminated law. -/
theorem θ_contam [MeasurableSingletonClass 𝒳] {Q : Measure (𝒳 × ℝ)} [IsProbabilityMeasure Q]
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ1 : δ < 1) {x0 : 𝒳} (hx0 : Q {p | p.1 = x0} = 0) {M : ℝ}
    (hM : 0 < M) (hint : Integrable (fun p : 𝒳 × ℝ => p.2) (contam Q δ x0 M))
    [IsProbabilityMeasure (contam Q δ x0 M)] :
    ENNReal.ofReal M ≤ θ (contam Q δ x0 M) := by
  set Q' := contam Q δ x0 M
  have hle : MeasurableSpace.comap (Prod.fst : 𝒳 × ℝ → 𝒳) inferInstance ≤
      (inferInstance : MeasurableSpace (𝒳 × ℝ)) := measurable_fst.comap_le
  set A : Set (𝒳 × ℝ) := {p | p.1 = x0}
  have hA : MeasurableSet[MeasurableSpace.comap (Prod.fst : 𝒳 × ℝ → 𝒳) inferInstance] A :=
    ⟨{x0}, measurableSet_singleton x0, rfl⟩
  have hA' : MeasurableSet A := hle _ hA
  have hQA : Q'.restrict A = δ • Measure.dirac (x0, M) := by
    have h1 : Q.restrict A = 0 := Measure.restrict_eq_zero.2 hx0
    have h2 : (Measure.dirac (x0, M)).restrict A = Measure.dirac (x0, M) := by
      exact Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff hA').2 (rfl : (x0, M).1 = x0))
    simp only [Q', contam]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, h1, h2]; simp
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' (hδ1.trans ENNReal.one_lt_top).ne
  set f := Q'[(fun p : 𝒳 × ℝ => p.2) | MeasurableSpace.comap Prod.fst inferInstance]
  have hfint : Integrable f Q' := integrable_condExp
  have hfm : StronglyMeasurable f := stronglyMeasurable_condExp.mono hle
  have h3 : ∫ p in A, f p ∂Q' = ∫ p in A, p.2 ∂Q' := setIntegral_condExp hle hint hA
  rw [hQA, integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hfm,
    integral_dirac' _ _ measurable_snd.stronglyMeasurable] at h3
  have hfx : f (x0, M) = M := by simpa [hδr.ne'] using h3
  by_contra hlt
  push Not at hlt
  have hae : ∀ᵐ p ∂Q', ‖f p‖ₑ ≤ θ Q' := by
    have h := enorm_ae_le_eLpNormEssSup f Q'
    rw [← eLpNorm_exponent_top] at h
    · exact h
    · exact hfm.aestronglyMeasurable
  have hatom : Q' {(x0, M)} ≠ 0 := by
    have : δ ≤ Q' {(x0, M)} := by
      simp only [Q', contam, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply_of_mem (mem_singleton _), mul_one]; exact le_add_self
    exact (hδ.trans_le this).ne'
  have h5 : ‖f (x0, M)‖ₑ ≤ θ Q' := by
    by_contra h6
    apply hatom
    rw [← nonpos_iff_eq_zero, ← ae_iff.1 hae]
    exact measure_mono (singleton_subset_iff.2 h6)
  rw [hfx, Real.enorm_eq_ofReal hM.le] at h5
  exact absurd (h5.trans_lt hlt) (lt_irrefl _)

/-- `(1-δ)ⁿ Qⁿ ≤ Q'ⁿ` setwise. -/
theorem pow_pi_le {Q : Measure (𝒳 × ℝ)} [IsProbabilityMeasure Q] {δ : ℝ≥0∞} {x0 : 𝒳} {M : ℝ}
    [IsProbabilityMeasure (contam Q δ x0 M)] (n : ℕ) {S : Set (Fin n → 𝒳 × ℝ)}
    (hS : MeasurableSet S) :
    (1 - δ) ^ n * Measure.pi (fun _ : Fin n => Q) S ≤
      Measure.pi (fun _ : Fin n => contam Q δ x0 M) S := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    set Q' := contam Q δ x0 M
    have hQ' : ∀ T, (1 - δ) * Q T ≤ Q' T := fun T => by
      simp only [Q', contam, Measure.add_apply, Measure.smul_apply, smul_eq_mul]; exact le_self_add
    have e := fun (ν : Measure (𝒳 × ℝ)) [IsProbabilityMeasure ν] =>
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0)
    set φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳 × ℝ) 0
    have hT : MeasurableSet (φ.symm ⁻¹' S) := φ.symm.measurable hS
    have hb : ∀ (ν : Measure (𝒳 × ℝ)) [IsProbabilityMeasure ν],
        Measure.pi (fun _ : Fin (n + 1) => ν) S =
          ∫⁻ x, Measure.pi (fun _ : Fin n => ν) (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂ν := by
      intro ν _
      have h1 := (e ν).measure_preimage hT.nullMeasurableSet
      have h2 : φ ⁻¹' (φ.symm ⁻¹' S) = S := by rw [← preimage_comp]; simp
      rw [h2] at h1
      rw [h1, Measure.prod_apply hT]
    rw [hb Q, hb Q']
    calc (1 - δ) ^ (n + 1) * ∫⁻ x, Measure.pi (fun _ : Fin n => Q) (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂Q
        = (1 - δ) * ∫⁻ x, (1 - δ) ^ n *
            Measure.pi (fun _ : Fin n => Q) (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂Q := by
          rw [lintegral_const_mul _ (measurable_measure_prodMk_left hT)]; ring
      _ ≤ (1 - δ) * ∫⁻ x, Measure.pi (fun _ : Fin n => Q') (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂Q := by
          gcongr with x; exact ih (measurable_prodMk_left hT)
      _ = ∫⁻ x, Measure.pi (fun _ : Fin n => Q') (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂((1 - δ) • Q) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ _ := lintegral_mono' (Measure.le_iff'.2 fun T => by
          rw [Measure.smul_apply, smul_eq_mul]; exact hQ' T) le_rfl

/-- **Bahadur–Savage impossibility (thm:duality_bahadur (ii), first sentence).** -/
theorem bahadur_savage [MeasurableSingletonClass 𝒳] (𝒬 : Set (Measure (𝒳 × ℝ)))
    (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hint : ∀ Q ∈ 𝒬, Integrable (fun p : 𝒳 × ℝ => p.2) Q)
    (hclosed : ∀ Q ∈ 𝒬, ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 → ∀ M : ℝ, 0 < M →
      ∃ x0, Q {p | p.1 = x0} = 0 ∧ contam Q δ x0 M ∈ 𝒬)
    {n : ℕ} {U : (Fin n → 𝒳 × ℝ) → ℝ≥0∞} (hU : Measurable U) {α : ℝ≥0∞} (hα : α ≤ 1)
    (hcov : ∀ Q ∈ 𝒬, 1 - α ≤ Measure.pi (fun _ : Fin n => Q) {x | θ Q ≤ U x}) :
    ∀ Q ∈ 𝒬, 1 - α ≤ Measure.pi (fun _ : Fin n => Q) {x | U x = ∞} := by
  intro Q hQ
  haveI := hprob Q hQ
  -- noncoverage is at most `α`
  have hnon : ∀ Q ∈ 𝒬, Measure.pi (fun _ : Fin n => Q) {x | U x < θ Q} ≤ α := by
    intro Q hQ
    haveI := hprob Q hQ
    have hm : MeasurableSet {x | θ Q ≤ U x} := measurableSet_le measurable_const hU
    have hc : {x | U x < θ Q} = {x | θ Q ≤ U x}ᶜ := by ext x; simp
    rw [hc, prob_compl_eq_one_sub hm]
    calc _ ≤ 1 - (1 - α) := tsub_le_tsub_left (hcov Q hQ) 1
      _ = α := ENNReal.sub_sub_cancel ENNReal.one_ne_top hα
  -- fixed `M`
  have hM : ∀ M : ℕ, Measure.pi (fun _ : Fin n => Q) {x | U x < M} ≤ α := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM0
    · simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    have hset : MeasurableSet {x | U x < M} := measurableSet_lt hU measurable_const
    have hstep : ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 →
        (1 - δ) ^ n * Measure.pi (fun _ : Fin n => Q) {x | U x < M} ≤ α := by
      intro δ h0 h1
      obtain ⟨x0, hx0, hmem⟩ := hclosed Q hQ δ h0 h1 M hMr
      haveI := hprob _ hmem
      refine (pow_pi_le n hset).trans ((measure_mono fun x hx => ?_).trans (hnon _ hmem))
      have := θ_contam h0 h1 hx0 hMr (hint _ hmem)
      rw [ENNReal.ofReal_natCast] at this
      exact lt_of_lt_of_le hx this
    have hlim : Tendsto (fun δ : ℝ≥0∞ => (1 - δ) ^ n *
        Measure.pi (fun _ : Fin n => Q) {x | U x < M}) (𝓝[>] 0)
        (𝓝 ((1 - 0) ^ n * Measure.pi (fun _ : Fin n => Q) {x | U x < M})) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr (measure_ne_top _ _))
      have h1 : Tendsto (fun δ : ℝ≥0∞ => 1 - δ) (𝓝 0) (𝓝 (1 - 0)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds tendsto_id (Or.inl ENNReal.one_ne_top)
      exact ENNReal.Tendsto.pow h1
    have := le_of_tendsto hlim (by
      have h1 : ∀ᶠ δ : ℝ≥0∞ in 𝓝[>] 0, δ < 1 :=
        nhdsWithin_le_nhds (gt_mem_nhds one_pos)
      filter_upwards [h1, self_mem_nhdsWithin] with δ h2 h3
      exact hstep δ h3 h2)
    simpa using this
  -- `M ↑ ∞`
  have hfin : Measure.pi (fun _ : Fin n => Q) {x | U x < ∞} ≤ α := by
    have hun : {x | U x < ∞} = ⋃ M : ℕ, {x | U x < M} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion]
      exact ⟨fun h => ENNReal.exists_nat_gt h.ne, fun ⟨M, h⟩ => h.trans (ENNReal.natCast_lt_top M)⟩
    have hmono : Monotone fun M : ℕ => {x | U x < M} := fun a b hab x hx =>
      (lt_of_lt_of_le (show U x < a from hx) (by exact_mod_cast hab) : U x < b)
    rw [hun, hmono.measure_iUnion]
    exact iSup_le hM
  have hm : MeasurableSet {x | U x < ∞} := measurableSet_lt hU measurable_const
  have hc : {x | U x = ∞} = {x | U x < ∞}ᶜ := by ext x; simp
  rw [hc, prob_compl_eq_one_sub hm]
  exact tsub_le_tsub_left hfin 1

end V77Bahadur
