import PublicationRevision94d7

/-!
# Paper 1, Revision 94d8: Kakutani's theorem for the slit disk

`kakutani`: for a planar Brownian motion started at `z` in the slit disk, the probability of reaching the unit circle
before the segment `[0, b]` is `h(z)`. The proof is elementary: the mean value property of `h` on circles, a discrete
chain on dyadic grids, and dominated convergence. `ae_exits`: the path leaves the slit disk almost surely.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

open Paper1Revision35 (slitSet)
open Paper1Revision46 (slitDisk slitHarmonicMeasure)

theorem measurable_hExt {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : Measurable (hExt b) := by
  have hm := (Paper1Revision46.isOpen_slitDisk b).measurableSet
  have hc := (Paper1Revision46.slitHarmonicMeasure_spec hb hb1).harmonic.continuousOn
  classical
  unfold hExt
  rw [← Set.piecewise_eq_indicator]
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · rw [Set.domRestrict_piecewise]; exact (continuousOn_iff_continuous_domRestrict.1 hc).measurable
  · rw [Set.domRestrict_piecewise_compl]; exact measurable_const

theorem abs_hExt_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (w : ℂ) : |hExt b w| ≤ 1 := by
  by_cases h : w ∈ slitDisk b
  · have := Paper1Revision46.slitHarmonicMeasure_mem_Ioo hb hb1 h
    rw [hExt, indicator_of_mem h, abs_of_pos this.1]; exact this.2.le
  · rw [hExt, indicator_of_notMem h]; simp

/-- The mean value property of the harmonic measure on circles inside the slit disk. -/
theorem circleAverage_hExt {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {m : ℕ} {p : ℂ} (hp : p ∈ inner b m) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / ((m : ℝ) + 1)) : Real.circleAverage (hExt b) p ρ = hExt b p := by
  have hsub := ball_subset_of_inner hp hρ
  have hh := (Paper1Revision46.slitHarmonicMeasure_spec hb hb1).harmonic
  have h := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := slitHarmonicMeasure b) (c := p) (R := ρ)
    (by rw [abs_of_nonneg hρ0]; exact fun q hq => hh q (hsub hq))
  have hps : p ∈ slitDisk b := hsub (Metric.mem_closedBall_self hρ0)
  have e : Real.circleAverage (hExt b) p ρ = Real.circleAverage (slitHarmonicMeasure b) p ρ := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact indicator_of_mem (hsub (circleMap_mem_closedBall p hρ0 θ)) _
  rw [e, h, hExt, indicator_of_mem hps]

/-- The error of the discretization goes to zero: `2^n` steps, each with a Gaussian tail of variance `2^-n`. -/
theorem tendsto_mesh_error (T : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((T * 2 ^ n : ℕ) : ℝ) * (2 * 1 * (planeGauss (1 / 2 ^ n)).real {ξ | r ≤ ‖ξ‖}))
      atTop (𝓝 0) := by
  have hc : 0 < r ^ 2 / 8 := by positivity
  have h1 : Tendsto (fun n : ℕ => ((2:ℝ) ^ n) ^ (1:ℝ) * Real.exp (-(r ^ 2 / 8) * (2:ℝ) ^ n)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (r ^ 2 / 8) hc).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 := h1.const_mul ((T : ℝ) * 8)
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
  have ht := planeGauss_tail (1 / 2 ^ n) hr.le
  have he : -r ^ 2 / (8 * ((1 / 2 ^ n : ℝ≥0) : ℝ)) = -(r ^ 2 / 8) * (2:ℝ) ^ n := by
    push_cast; field_simp
  rw [he] at ht
  push_cast
  rw [Real.rpow_one]
  have hp : (0:ℝ) ≤ T * 2 ^ n := by positivity
  calc (T : ℝ) * 2 ^ n * (2 * 1 * (planeGauss (1 / 2 ^ n)).real {ξ | r ≤ ‖ξ‖})
      ≤ T * 2 ^ n * (2 * 1 * (4 * Real.exp (-(r ^ 2 / 8) * (2:ℝ) ^ n))) := by gcongr
    _ = T * 8 * (2 ^ n * Real.exp (-(r ^ 2 / 8) * (2:ℝ) ^ n)) := by ring

section main

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℂ} {z : ℂ} {P : Measure Ω} {b : ℝ}

/-- The mean of the limit of the stopped values up to time `T` is `h(z)`. -/
theorem integral_stoppedLimit (hb : 0 < b) (hb1 : b < 1) (hz : z ∈ slitDisk b) (hW : IsPlanarBrownian W z P) (T : ℕ) :
    AEStronglyMeasurable (fun ω => stoppedLimit b (fun t => W t ω) T) P ∧
      ∫ ω, stoppedLimit b (fun t => W t ω) T ∂P = slitHarmonicMeasure b z := by
  classical
  have hP := hW.isProbabilityMeasure
  have hφm := measurable_hExt hb hb1
  have hφb := abs_hExt_le hb hb1
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) ∧ W 0 ω = z := hW.ae_continuous.and hW.ae_zero
  -- the limiting stopped values for each `m`
  have hex : ∀ ω m, ∃ σ : ℝ≥0, Continuous (fun t => W t ω) →
      σ ≤ T ∧ Tendsto (fun n => stopAt (inner b m) (dyad (fun t => W t ω) n) (T * 2 ^ n)) atTop (𝓝 (W σ ω)) ∧
      (∀ t < σ, W t ω ∈ closure (inner b m)) ∧ (σ < T → W σ ω ∉ inner b m) := by
    intro ω m
    by_cases h : Continuous fun t => W t ω
    · obtain ⟨σ, hσ⟩ := exists_exit (fun t => W t ω) h (isOpen_inner b m) T
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hex
  have hmeas : ∀ m n, AEStronglyMeasurable
      (fun ω => hExt b (stopAt (inner b m) (dyad (fun t => W t ω) n) (T * 2 ^ n))) P := fun m n =>
    ((hφm.comp (measurable_stopAt (isOpen_inner b m).measurableSet _)).comp_aemeasurable
      (AEMeasurable.of_eval (f := fun ω k => dyad (fun t => W t ω) n k)
        fun k => hW.aemeasurable _)).aestronglyMeasurable
  have hzin : ∀ᶠ m : ℕ in atTop, z ∈ inner b m := by
    have := eventually_inner (b := b) (w := fun _ => z) continuous_const (a := 0) (fun _ _ => hz)
    exact this.mono fun m hm => hm 0 le_rfl
  -- for fixed `m` the mean is `h z`
  have hcore : ∀ m, z ∈ inner b m → AEStronglyMeasurable (fun ω => hExt b (W (σ ω m) ω)) P ∧
      ∫ ω, hExt b (W (σ ω m) ω) ∂P = slitHarmonicMeasure b z := by
    intro m hm
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => hExt b (stopAt (inner b m) (dyad (fun t => W t ω) n) (T * 2 ^ n)))
        atTop (𝓝 (hExt b (W (σ ω m) ω))) := by
      filter_upwards [hgood] with ω hω
      obtain ⟨-, h2, h3, -⟩ := hσ ω m hω.1
      have hmem : W (σ ω m) ω ∈ slitDisk b := by
        rcases eq_or_lt_of_le (zero_le (a := σ ω m)) with h0 | h0
        · rw [← h0, hω.2]; exact hz
        · have hcl : IsClosed {t | W t ω ∈ closure (inner b m)} := isClosed_closure.preimage hω.1
          have hmem : σ ω m ∈ closure (Iio (σ ω m)) := by
            rw [closure_Iio' (a := σ ω m) ⟨0, h0⟩]; exact mem_Iic.2 le_rfl
          exact closure_inner_subset b m (closure_minimal (fun t ht => h3 t ht) hcl hmem)
      have hcont : ContinuousAt (hExt b) (W (σ ω m) ω) := by
        have hU := (Paper1Revision46.isOpen_slitDisk b).mem_nhds hmem
        have h1 := (Paper1Revision46.slitHarmonicMeasure_spec hb hb1).harmonic.continuousOn.continuousAt hU
        exact h1.congr (Filter.eventually_of_mem hU fun q hq => (indicator_of_mem hq _).symm)
      exact hcont.tendsto.comp h2
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (hmeas m) hlim, ?_⟩
    have hconv := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (hmeas m) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => hφb _) hlim
    refine tendsto_nhds_unique hconv ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_mesh_error T (r := 1 / ((m : ℝ) + 1)) (by positivity))
    have hcb := chain_bound (P := P) (x := fun k ω => dyad (fun t => W t ω) n k) (v := 1 / 2 ^ n) (z := z)
      (fun k => hW.aemeasurable _) (fun k => (hW.increment (1 / 2 ^ n) k).1)
      (fun k => (hW.increment (1 / 2 ^ n) k).2)
      (hW.ae_zero.mono fun ω h => by simpa [dyad] using h) (isOpen_inner b m).measurableSet hφm hφb
      (fun w hw ρ h0 h1 => circleAverage_hExt hb hb1 hw h0 h1) (T * 2 ^ n)
    have hhz : hExt b z = slitHarmonicMeasure b z := indicator_of_mem hz _
    rw [hhz] at hcb
    exact hcb
  have hlim2 : ∀ᵐ ω ∂P, Tendsto (fun m => hExt b (W (σ ω m) ω)) atTop
      (𝓝 (stoppedLimit b (fun t => W t ω) T)) := by
    filter_upwards [hgood] with ω hω
    exact tendsto_stopped hb hb1 hω.1 (by rw [hω.2]; exact hz) T (fun m => (hσ ω m hω.1).1)
      (fun m => (hσ ω m hω.1).2.2.1) (fun m => (hσ ω m hω.1).2.2.2)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hzin
  have hlim3 : ∀ᵐ ω ∂P, Tendsto (fun m => hExt b (W (σ ω (m + m₀)) ω)) atTop
      (𝓝 (stoppedLimit b (fun t => W t ω) T)) := hlim2.mono fun ω h => h.comp (tendsto_add_atTop_nat m₀)
  have hm3 : ∀ m, AEStronglyMeasurable (fun ω => hExt b (W (σ ω (m + m₀)) ω)) P := fun m =>
    (hcore _ (hm₀ _ (by omega))).1
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm3 hlim3, ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm3 (integrable_const _)
    (fun n => Eventually.of_forall fun ω => hφb _) hlim3
  refine tendsto_nhds_unique hconv (tendsto_const_nhds.congr fun m => ?_)
  exact (hcore _ (hm₀ _ (by omega))).2.symm

/-- A planar Brownian motion almost surely leaves the unit disk, hence the slit disk. -/
theorem ae_exits (hW : IsPlanarBrownian W z P) (hz : z ∈ slitDisk b) : ∀ᵐ ω ∂P, ∃ t, W t ω ∉ slitDisk b := by
  have hP := hW.isProbabilityMeasure
  have hbound : ∀ T : ℕ, 0 < T → P.real {ω | ∀ t, W t ω ∈ slitDisk b} ≤ 4 * (Real.sqrt (2 * Real.pi * T))⁻¹ := by
    intro T hT
    have hlaw := hW.re.hasLaw_eval (T : ℝ≥0)
    have hT0 : (T : ℝ≥0) ≠ 0 := by exact_mod_cast hT.ne'
    have hsub : {ω | ∀ t, W t ω ∈ slitDisk b} ⊆ (fun ω => (W T ω - z).re) ⁻¹' Ioo (-2) 2 := by
      intro ω hω
      have h1 : ‖W T ω‖ < 1 := (hω T).1
      have h2 : ‖z‖ < 1 := hz.1
      have h3 := (Complex.abs_re_le_norm (W T ω - z)).trans (norm_sub_le _ _)
      exact abs_lt.1 (by linarith)
    have hmap : P.real ((fun ω => (W T ω - z).re) ⁻¹' Ioo (-2) 2) = (gaussianReal 0 T).real (Ioo (-2) 2) := by
      rw [← hlaw.map_eq, measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioo]
    refine (measureReal_mono hsub).trans ?_
    rw [hmap, measureReal_def, gaussianReal_apply_eq_integral 0 hT0,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 T x)]
    have hpdf : ∀ x, gaussianPDFReal 0 T x ≤ (Real.sqrt (2 * Real.pi * T))⁻¹ := fun x => by
      rw [gaussianPDFReal]
      push_cast
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    calc ∫ x in Ioo (-2:ℝ) 2, gaussianPDFReal 0 T x ≤ ∫ _ in Ioo (-2:ℝ) 2, (Real.sqrt (2 * Real.pi * T))⁻¹ :=
          integral_mono (integrable_gaussianPDFReal 0 T).integrableOn (integrable_const _) hpdf
      _ = 4 * (Real.sqrt (2 * Real.pi * T))⁻¹ := by simp; norm_num
  have hlim : Tendsto (fun T : ℕ => 4 * (Real.sqrt (2 * Real.pi * T))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => Real.sqrt (2 * Real.pi * T)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
    simpa using h1.inv_tendsto_atTop.const_mul 4
  have h0 : P.real {ω | ∀ t, W t ω ∈ slitDisk b} ≤ 0 :=
    ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun T hT => hbound T hT)
  have h1 : P {ω | ∀ t, W t ω ∈ slitDisk b} = 0 := by
    have := le_antisymm h0 measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at this
  rw [ae_iff]
  convert h1 using 2
  ext ω
  simp

/-- **Kakutani's theorem for the slit disk.** Let `W` be a planar Brownian motion started at a point `z` of the slit
disk `{|w| < 1} \ [0, b]`, `0 < b < 1`. The probability that `W` reaches the unit circle before it reaches the segment
`[0, b]` is `h(z)`, the solution at `z` of the Dirichlet problem. The event is measurable for the completed measure. -/
theorem kakutani (hb : 0 < b) (hb1 : b < 1) (hz : z ∈ slitDisk b) (hW : IsPlanarBrownian W z P) :
    NullMeasurableSet {ω | HitsCircleFirst b fun t => W t ω} P ∧
      P.real {ω | HitsCircleFirst b fun t => W t ω} = slitHarmonicMeasure b z := by
  classical
  have hP := hW.isProbabilityMeasure
  set E : Set Ω := {ω | HitsCircleFirst b fun t => W t ω} with hE
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun T : ℕ => stoppedLimit b (fun t => W t ω) T) atTop
      (𝓝 (E.indicator (fun _ => (1:ℝ)) ω)) := by
    filter_upwards [ae_exits hW hz] with ω hω
    have e : E.indicator (fun _ => (1:ℝ)) ω = if HitsCircleFirst b (fun t => W t ω) then 1 else 0 := by
      by_cases hh : HitsCircleFirst b fun t => W t ω
      · rw [ite_eq_left hh, indicator_of_mem (show ω ∈ E from hh)]
      · rw [ite_eq_right hh, indicator_of_notMem (show ω ∉ E from hh)]
    rw [e]
    exact stoppedLimit_tendsto hω
  have hmeas := fun T => (integral_stoppedLimit hb hb1 hz hW T).1
  have hm : AEStronglyMeasurable (E.indicator fun _ => (1:ℝ)) P := aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hnull : NullMeasurableSet E P := by
    have h := hm.aemeasurable.nullMeasurable (measurableSet_singleton (1:ℝ))
    convert h using 1
    ext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  refine ⟨hnull, ?_⟩
  have hbd : ∀ T : ℕ, ∀ᵐ ω ∂P, ‖stoppedLimit b (fun t => W t ω) T‖ ≤ (1:ℝ) := fun T =>
    Eventually.of_forall fun ω => by
      rw [stoppedLimit]
      split_ifs
      · simp
      · simp
      · exact abs_hExt_le hb hb1 _
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hmeas (integrable_const _) hbd hlim
  simp_rw [fun T => (integral_stoppedLimit hb hb1 hz hW T).2] at hconv
  have h := tendsto_nhds_unique hconv tendsto_const_nhds
  rw [← h, integral_indicator₀ hnull]
  simp [measureReal_def]

end main

end Paper1Revision94D
