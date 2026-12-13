import Mathlib

/-!
# Paper 1, Revision 94d5: one Gaussian step in the plane

The law `planeGauss v` of `X + iY` with independent `N(0, v)` coordinates is invariant under rotations and has Gaussian
tails. `gaussian_step`: a step from a point where the circle averages of `φ` are exact changes the mean of `φ` by at
most `2 M P(|ξ| ≥ r)`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (h : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff h).2 inferInstance

/-! ## The centred isotropic Gaussian law on the plane -/

/-- The law of `X + iY` with `X, Y` independent `N(0, v)`. -/
noncomputable def planeGauss (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I

theorem measurable_planeMap : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by fun_prop

instance (v : ℝ≥0) : IsProbabilityMeasure (planeGauss v) :=
  isProb_map measurable_planeMap.aemeasurable

theorem charFun_planeGauss (v : ℝ≥0) (t : ℂ) :
    charFun (planeGauss v) t = Complex.exp (-(v * ‖t‖ ^ 2 / 2 : ℝ)) := by
  rw [charFun_apply, planeGauss, integral_map measurable_planeMap.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h : ∀ p : ℝ × ℝ, Complex.exp (((inner ℝ ((p.1 : ℂ) + p.2 * Complex.I) t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t.re * p.1 * Complex.I) * Complex.exp (t.im * p.2 * Complex.I) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.inner]
    simp
    ring
  simp_rw [h]
  rw [integral_prod_mul (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)
    (fun x : ℝ => Complex.exp (t.re * x * Complex.I)) (fun y : ℝ => Complex.exp (t.im * y * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring

/-- The law is invariant under rotations. -/
theorem map_rotation_planeGauss (v : ℝ≥0) (a : ℂ) (ha : ‖a‖ = 1) :
    (planeGauss v).map (fun x => a * x) = planeGauss v := by
  have : IsProbabilityMeasure ((planeGauss v).map fun x => a * x) :=
    isProb_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext t
  have h : charFun ((planeGauss v).map fun x => a * x) t = charFun (planeGauss v) ((starRingEnd ℂ) a * t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    congr 1
    funext x
    congr 3
    rw [Complex.inner, Complex.inner, map_mul]
    congr 1
    ring
  rw [h, charFun_planeGauss, charFun_planeGauss, norm_mul, RCLike.norm_conj, ha, one_mul]

/-- Gaussian tail of one coordinate. -/
theorem gaussianReal_tail (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 v).real {x | r ≤ |x|} ≤ 2 * Real.exp (-r ^ 2 / (2 * v)) := by
  have hid : HasSubgaussianMGF (fun x : ℝ => x) v (gaussianReal 0 v) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by rw [mgf_fun_id_gaussianReal]; simp⟩
  have h1 := hid.measure_ge_le hr
  have h2 := hid.neg.measure_ge_le hr
  have hsub : {x : ℝ | r ≤ |x|} ⊆ {x | r ≤ x} ∪ {x | r ≤ (-fun x : ℝ => x) x} := fun x hx => by
    rcases le_abs.1 (show r ≤ |x| from hx) with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem planeGauss_tail (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    (planeGauss v).real {x | r ≤ ‖x‖} ≤ 4 * Real.exp (-r ^ 2 / (8 * v)) := by
  rw [planeGauss, map_measureReal_apply measurable_planeMap (measurableSet_le measurable_const measurable_norm)]
  have hsub : (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ⁻¹' {x | r ≤ ‖x‖} ⊆
      {x : ℝ | r / 2 ≤ |x|} ×ˢ univ ∪ univ ×ˢ {x : ℝ | r / 2 ≤ |x|} := by
    rintro ⟨x, y⟩ h
    simp only [mem_preimage, mem_ofPred_eq] at h
    by_contra hc
    simp only [mem_union, mem_prod, mem_ofPred_eq, mem_univ, and_true, true_and, not_or, not_le] at hc
    have h1 := norm_add_le (x : ℂ) (y * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
    linarith [hc.1, hc.2]
  have ht := gaussianReal_tail v (by positivity : 0 ≤ r / 2)
  have he : -(r / 2) ^ 2 / (2 * v) = -r ^ 2 / (8 * v) := by
    rcases eq_or_ne (v : ℝ) 0 with h | h
    · simp [h]
    · field_simp; ring
  rw [he] at ht
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
      rw [measureReal_prod_prod, measureReal_prod_prod]
      simp only [probReal_univ, mul_one, one_mul]
      linarith

/-! ## One Gaussian step from a point where the circle averages are exact -/

theorem integral_rotation (v : ℝ≥0) (a : ℂ) (ha : ‖a‖ = 1) (ψ : ℂ → ℝ) (hψ : Measurable ψ) :
    ∫ x, ψ (a * x) ∂(planeGauss v) = ∫ x, ψ x ∂(planeGauss v) := by
  conv_rhs => rw [← map_rotation_planeGauss v a ha]
  rw [integral_map (by fun_prop) hψ.aestronglyMeasurable]

/-- If all circle averages of `φ` at `x` of radius below `r` equal `φ x`, and `|φ| ≤ M`, then a Gaussian step from `x`
changes the mean of `φ` by at most `2 M P(|ξ| ≥ r)`. -/
theorem gaussian_step (v : ℝ≥0) {φ : ℂ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ w, |φ w| ≤ M) {x : ℂ} {r : ℝ}
    (hmean : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Real.circleAverage φ x ρ = φ x) :
    |∫ ξ, φ (x + ξ) ∂(planeGauss v) - φ x| ≤ 2 * M * (planeGauss v).real {ξ | r ≤ ‖ξ‖} := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set ν := planeGauss v with hν
  set A : Set ℂ := {ξ | ‖ξ‖ < r} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_norm measurable_const
  set ψ : ℂ → ℝ := A.indicator fun ξ => φ (x + ξ) - φ x with hψ
  have hψm : Measurable ψ := Measurable.indicator (by fun_prop) hAm
  have hψb : ∀ ξ, |ψ ξ| ≤ 2 * M := fun ξ => by
    by_cases h : ξ ∈ A
    · rw [hψ, indicator_of_mem h]
      exact (abs_sub _ _).trans (by linarith [hM (x + ξ), hM x])
    · rw [hψ, indicator_of_notMem h, abs_zero]; positivity
  have hzero : ∫ ξ, ψ ξ ∂ν = 0 := by
    have hrot : ∀ θ : ℝ, ∫ ξ, ψ (Complex.exp (θ * Complex.I) * ξ) ∂ν = ∫ ξ, ψ ξ ∂ν := fun θ =>
      integral_rotation v _ (Complex.norm_exp_ofReal_mul_I θ) ψ hψm
    have hswap : ∫ θ in Ioc (0:ℝ) (2 * Real.pi), ∫ ξ, ψ (Complex.exp ((θ : ℝ) * Complex.I) * ξ) ∂ν =
        ∫ ξ, (∫ θ in Ioc (0:ℝ) (2 * Real.pi), ψ (Complex.exp ((θ : ℝ) * Complex.I) * ξ)) ∂ν := by
      apply integral_integral_swap
      refine Integrable.of_bound (C := 2 * M) ?_ (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hψb _)
      exact (hψm.comp (by fun_prop : Measurable fun p : ℝ × ℂ =>
        Complex.exp ((p.1 : ℝ) * Complex.I) * p.2)).aestronglyMeasurable
    have hin : ∀ ξ, ∫ θ in Ioc (0:ℝ) (2 * Real.pi), ψ (Complex.exp ((θ : ℝ) * Complex.I) * ξ) = 0 := by
      intro ξ
      by_cases h : ξ ∈ A
      · have e : ∀ θ : ℝ, ψ (Complex.exp ((θ : ℝ) * Complex.I) * ξ) =
            φ (circleMap x ‖ξ‖ (θ + Complex.arg ξ)) - φ x := by
          intro θ
          have hm : Complex.exp ((θ : ℝ) * Complex.I) * ξ ∈ A := by
            simpa [hA, norm_mul, Complex.norm_exp_ofReal_mul_I] using h
          rw [hψ, indicator_of_mem hm]
          congr 2
          rw [circleMap]
          congr 1
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ξ]
          push_cast
          rw [add_mul, Complex.exp_add]
          ring
        simp_rw [e]
        have hcm : Measurable fun θ : ℝ => φ (circleMap x ‖ξ‖ (θ + Complex.arg ξ)) := by
          refine hφ.comp (Continuous.measurable ?_)
          exact (continuous_circleMap x ‖ξ‖).comp (by fun_prop)
        rw [integral_sub (Integrable.of_bound hcm.aestronglyMeasurable M
          (Eventually.of_forall fun θ => hM _)) (integrable_const _),
          ← intervalIntegral.integral_of_le (by positivity)]
        have hper : Function.Periodic (fun θ : ℝ => φ (circleMap x ‖ξ‖ θ)) (2 * Real.pi) :=
          (periodic_circleMap x ‖ξ‖).comp φ
        have hs : ∫ θ in (0:ℝ)..2 * Real.pi, φ (circleMap x ‖ξ‖ (θ + Complex.arg ξ)) =
            ∫ θ in (0:ℝ)..2 * Real.pi, φ (circleMap x ‖ξ‖ θ) := by
          rw [intervalIntegral.integral_comp_add_right fun θ => φ (circleMap x ‖ξ‖ θ)]
          have := hper.intervalIntegral_add_eq (Complex.arg ξ) 0
          simpa [add_comm] using this
        have hav := hmean ‖ξ‖ (norm_nonneg _) h
        rw [Real.circleAverage_def, inv_smul_eq_iff₀ (by positivity)] at hav
        rw [hs, hav]
        simp [Real.pi_pos.le]
      · have e : ∀ θ : ℝ, ψ (Complex.exp ((θ : ℝ) * Complex.I) * ξ) = 0 := fun θ => by
          have hm : Complex.exp ((θ : ℝ) * Complex.I) * ξ ∉ A := by
            simpa [hA, norm_mul, Complex.norm_exp_ofReal_mul_I] using h
          rw [hψ, indicator_of_notMem hm]
        simp [e]
    simp_rw [hrot, hin] at hswap
    simp only [integral_zero, integral_const, smul_eq_mul, mul_eq_zero] at hswap
    rcases hswap with h | h
    · simp [Real.pi_pos.le, Real.pi_ne_zero] at h
    · exact h
  have hint : Integrable (fun ξ => φ (x + ξ)) ν :=
    Integrable.of_bound (hφ.comp (measurable_const_add x)).aestronglyMeasurable M (Eventually.of_forall fun ξ => hM _)
  have hψi : Integrable ψ ν := Integrable.of_bound hψm.aestronglyMeasurable (2 * M) (Eventually.of_forall hψb)
  have e1 : ∫ ξ, φ (x + ξ) ∂ν - φ x = ∫ ξ, (φ (x + ξ) - φ x - ψ ξ) ∂ν := by
    have hi2 : Integrable (fun ξ => φ (x + ξ) - φ x) ν := hint.sub (integrable_const _)
    rw [integral_sub hi2 hψi, hzero, sub_zero, integral_sub hint (integrable_const _)]
    simp
  have hb : ∀ ξ, ‖φ (x + ξ) - φ x - ψ ξ‖ ≤ {ξ : ℂ | r ≤ ‖ξ‖}.indicator (fun _ => 2 * M) ξ := by
    intro ξ
    by_cases h : ξ ∈ A
    · rw [hψ, indicator_of_mem h, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    · have h' : ξ ∈ {ξ : ℂ | r ≤ ‖ξ‖} := not_lt.1 (show ¬ ‖ξ‖ < r from h)
      rw [hψ, indicator_of_notMem h, sub_zero, indicator_of_mem h']
      exact (abs_sub _ _).trans (by linarith [hM (x + ξ), hM x])
  have hmeas : MeasurableSet {ξ : ℂ | r ≤ ‖ξ‖} := measurableSet_le measurable_const measurable_norm
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 * M)).indicator hmeas) (Eventually.of_forall hb)).trans ?_
  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]

end Paper1Revision94D
