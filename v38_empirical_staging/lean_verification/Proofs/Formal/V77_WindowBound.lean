import Proofs.Formal.V77_LocalLimit

/-!
# A window bound for sums of independent real variables

`Pods.window`: for independent, identically distributed real `Y_m` with mean zero, variance `v > 0`
and a finite third absolute moment, the law of `f_M = Y_0 + ... + Y_{M-1}` and the normal law with
variance `vM` give `[-x, x]` masses that differ by at most `C (1/√M + x/M)`, for every `M ≥ 1` and
`x ≥ 0`.  For `x ≤ √M` this is the Berry-Esseen order `M^{-1/2}`; no lattice or density assumption
is made.  It replaces the Berry-Esseen theorem (not in Mathlib) in thm:gab_rate.

Method: smooth the indicator of `[-x, x]` with the kernel `(2 sin z / z)⁴`, the characteristic
function of a measure on `[-4, 4]`, so that only the characteristic functions on `[-4, 4]` enter.
`gauss_window`: `2x/√(2πw) (1 - x²/(2w)) ≤ N(0,w)[-x,x] ≤ 2x/√(2πw)`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped Real NNReal

namespace V77Window
open V77LocalLimit (taylor_unit exp_taylor norm_pow_sub_le integrable_cube integral_cube A3 A3_nonneg)

noncomputable def m1 : Measure ℝ := volume.restrict (Icc (-1) 1)
noncomputable def m2 : Measure ℝ := m1 ∗ m1
noncomputable def m4 : Measure ℝ := m2 ∗ m2

instance : IsFiniteMeasure m1 := by unfold m1; infer_instance
instance : IsFiniteMeasure m2 := by unfold m2; infer_instance
instance : IsFiniteMeasure m4 := by unfold m4; infer_instance

lemma conv_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ} {c : ENNReal}
    (hμ : μ (Icc (-a) a)ᶜ = 0) (hν : ν ≤ c • volume.restrict (Icc (-b) b)) :
    μ ∗ ν ≤ (c * μ univ) • volume.restrict (Icc (-(a + b)) (a + b)) := by
  refine Measure.le_iff.2 fun s hs => ?_
  have h1 : (μ ∗ ν) s = ∫⁻ x, ν ((fun y => x + y) ⁻¹' s) ∂μ := by
    rw [Measure.conv, Measure.map_apply (by fun_prop) hs, Measure.prod_apply (by measurability)]
    rfl
  rw [h1]
  have h2 : ∀ᵐ x ∂μ, ν ((fun y => x + y) ⁻¹' s) ≤
      c * volume.restrict (Icc (-(a + b)) (a + b)) s := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Icc (-a) a from hμ] with x hx
    have hs' : MeasurableSet ((fun y => x + y) ⁻¹' s) := (measurable_const_add x) hs
    refine (hν _).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs', Measure.restrict_apply hs]
    gcongr c * ?_
    rw [← measure_preimage_add volume x (s ∩ _)]
    refine measure_mono fun y hy => ⟨hy.1, ?_⟩
    have := hy.2
    simp only [mem_Icc] at this hx ⊢
    constructor <;> linarith
  refine (lintegral_mono_ae h2).trans ?_
  rw [lintegral_const, Measure.smul_apply, smul_eq_mul]
  exact le_of_eq (by ring)

lemma supp_of_le {μ : Measure ℝ} {a : ℝ} {c : ENNReal}
    (h : μ ≤ c • volume.restrict (Icc (-a) a)) : μ (Icc (-a) a)ᶜ = 0 := by
  refine le_antisymm ((h _).trans ?_) zero_le
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl]; simp

lemma m1_univ : m1 univ = 2 := by
  unfold m1; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
lemma m2_univ : m2 univ = 4 := by
  unfold m2
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, m1_univ]; norm_num
lemma m1_le : m1 ≤ (1 : ENNReal) • volume.restrict (Icc (-1) 1) := by rw [one_smul]; exact le_rfl
lemma m2_le : m2 ≤ (2 : ENNReal) • volume.restrict (Icc (-2) 2) := by
  have := conv_le (supp_of_le m1_le) m1_le
  rw [m1_univ, one_mul] at this
  norm_num at this ⊢; exact this
lemma m4_le : m4 ≤ (8 : ENNReal) • volume.restrict (Icc (-4) 4) := by
  have := conv_le (supp_of_le m2_le) m2_le
  rw [m2_univ] at this
  norm_num at this ⊢; exact this

lemma cf_m1 (x : ℝ) : charFun m1 x = ((2 * Real.sinc x : ℝ) : ℂ) := by
  rw [charFun_apply_real]
  unfold m1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp; norm_num
  · have h := integral_exp_mul_complex (a := -1) (b := 1) (c := (x : ℂ) * I) (by simp [hx])
    have e : ∀ t : ℝ, cexp (x * t * I) = cexp ((x : ℂ) * I * t) := fun t => by congr 1; ring
    simp only [e]
    rw [h, Real.sinc_of_ne_zero hx]
    push_cast
    rw [Complex.sin]
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    field_simp
    rw [I_sq]; ring_nf
lemma cf_m2 (x : ℝ) : charFun m2 x = (((2 * Real.sinc x) ^ 2 : ℝ) : ℂ) := by
  unfold m2; rw [charFun_conv, cf_m1]; push_cast; ring
lemma cf_m4 (x : ℝ) : charFun m4 x = (((2 * Real.sinc x) ^ 4 : ℝ) : ℂ) := by
  unfold m4; rw [charFun_conv, cf_m2]; push_cast; ring

/-- Parseval without inversion. -/
lemma parseval (p m : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure m] (y : ℝ) :
    ∫ s, charFun m (s - y) ∂p = ∫ t, cexp (-(y * t * I)) * charFun p t ∂m := by
  simp only [charFun_apply_real, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  · refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
    have : (((q.1 - y : ℝ) : ℂ) * q.2 * I) = (((q.1 - y) * q.2 : ℝ) : ℂ) * I := by push_cast; ring
    simp only [Function.uncurry]
    rw [this, norm_exp_ofReal_mul_I]

lemma int_le_window {m : Measure ℝ} {c : NNReal} {a : ℝ} (ha : 0 ≤ a)
    (h : m ≤ (c : ENNReal) • volume.restrict (Icc (-a) a)) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hi : IntervalIntegrable f volume (-a) a) : ∫ t, f t ∂m ≤ c * ∫ t in (-a)..a, f t := by
  have hi' : IntegrableOn f (Icc (-a) a) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have := integral_mono_measure h (Eventually.of_forall hf) (hi'.smul_measure ENNReal.coe_ne_top)
  rwa [integral_smul_measure] at this

lemma conc (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    ∫ s, (2 * Real.sinc (s - y)) ^ 2 ∂p ≤ 2 * ∫ t in (-4)..4, ‖charFun p t‖ := by
  have h := parseval p m2 y
  simp only [cf_m2] at h
  rw [integral_complex_ofReal] at h
  have h0 : 0 ≤ ∫ s, (2 * Real.sinc (s - y)) ^ 2 ∂p := integral_nonneg fun _ => sq_nonneg _
  have h1 := congrArg norm h
  rw [norm_real, Real.norm_of_nonneg h0] at h1
  rw [h1]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : ∀ t : ℝ, ‖cexp (-(y * t * I)) * charFun p t‖ = ‖charFun p t‖ := fun t => by
    rw [norm_mul, show (-(y * t * I) : ℂ) = ((-(y * t) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  simp only [e]
  have hii : ∀ a b, IntervalIntegrable (fun t => ‖charFun p t‖) volume a b := fun a b =>
    intervalIntegrable_charFun.norm
  refine (int_le_window (a := 2) (c := 2) (by norm_num) m2_le (fun _ => norm_nonneg _) (hii _ _)).trans ?_
  push_cast
  gcongr
  refine intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => norm_nonneg _) (hii _ _)

lemma smooth_diff (p q : Measure ℝ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] (y : ℝ) :
    |∫ s, (2 * Real.sinc (s - y)) ^ 4 ∂p - ∫ s, (2 * Real.sinc (s - y)) ^ 4 ∂q| ≤
      8 * ∫ t in (-4)..4, ‖charFun p t - charFun q t‖ := by
  have h := parseval p m4 y
  have h' := parseval q m4 y
  simp only [cf_m4] at h h'
  rw [integral_complex_ofReal] at h h'
  have hi : ∀ (p : Measure ℝ) [IsProbabilityMeasure p],
      Integrable (fun t : ℝ => cexp (-(y * t * I)) * charFun p t) m4 := fun p _ => by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun t => ?_)
    · exact (by fun_prop : Measurable fun t : ℝ => cexp (-(y * t * I))).aestronglyMeasurable.mul
        stronglyMeasurable_charFun.aestronglyMeasurable
    · rw [norm_mul, show (-(y * t * I) : ℂ) = ((-(y * t) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      exact norm_charFun_le_one t
  have h1 := congrArg norm (congrArg₂ (· - ·) h h')
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, ← integral_sub (hi p) (hi q)] at h1
  rw [h1]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : ∀ t : ℝ, ‖cexp (-(y * t * I)) * charFun p t - cexp (-(y * t * I)) * charFun q t‖ =
      ‖charFun p t - charFun q t‖ := fun t => by
    rw [← mul_sub, norm_mul, show (-(y * t * I) : ℂ) = ((-(y * t) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  simp only [e]
  exact int_le_window (c := 8) (by norm_num) m4_le (fun _ => norm_nonneg _)
    (intervalIntegrable_charFun.sub intervalIntegrable_charFun).norm


/-! ## The kernel -/

noncomputable def K (z : ℝ) : ℝ := (2 * Real.sinc z) ^ 4
lemma K_nonneg (z : ℝ) : 0 ≤ K z := by unfold K; positivity
lemma K_cont : Continuous K := by unfold K; exact (continuous_const.mul Real.continuous_sinc).pow 4
lemma K_neg (z : ℝ) : K (-z) = K z := by unfold K; rw [Real.sinc_neg]
lemma sinc_mul (z : ℝ) : z * Real.sinc z = Real.sin z := by
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · rw [Real.sinc_of_ne_zero h]; field_simp
lemma K_le {z : ℝ} (hz : 0 ≤ z) : K z ≤ 128 / (1 + z) ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  have h1 := Real.abs_sinc_le_one z
  have e : K z = 16 * |Real.sinc z| ^ 4 := by unfold K; rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc z ^ 4)]; norm_num
  have h0 := abs_nonneg (Real.sinc z)
  have h2 : z * |Real.sinc z| ≤ 1 := by
    have : |z * Real.sinc z| ≤ 1 := by rw [sinc_mul]; exact Real.abs_sin_le_one z
    rwa [abs_mul, abs_of_nonneg hz] at this
  have h3 : (1 + z) * |Real.sinc z| ≤ 2 := by linarith
  have h4 : ((1 + z) * |Real.sinc z|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
  rw [e]
  calc _ = 16 * |Real.sinc z| * ((1 + z) * |Real.sinc z|) ^ 3 := by ring
    _ ≤ 16 * 1 * 2 ^ 3 := by gcongr
    _ = _ := by norm_num

lemma tail_aux {a : ℝ} (ha : 0 ≤ a) : IntegrableOn (fun z : ℝ => 128 / (1 + z) ^ 3) (Ioi a) ∧
    ∫ z in Ioi a, 128 / (1 + z) ^ 3 = 64 / (1 + a) ^ 2 := by
  have hd : ∀ z ∈ Ici a, HasDerivAt (fun z : ℝ => -(64 / (1 + z) ^ 2)) (128 / (1 + z) ^ 3) z := by
    intro z hz
    have hz' : 0 < 1 + z := by have : a ≤ z := hz; linarith
    have h1 : HasDerivAt (fun z : ℝ => (1 + z) ^ 2) (2 * (1 + z)) z := by
      have := ((hasDerivAt_id z).const_add 1).fun_pow 2
      simpa using this
    have h2 := ((hasDerivAt_const z (64 : ℝ)).div h1 (by positivity)).neg
    refine h2.congr_deriv ?_
    field_simp; ring
  have ht : Tendsto (fun z : ℝ => -(64 / (1 + z) ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun z : ℝ => (1 + z) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using (this.const_div_atTop 64).neg
  have hp : ∀ z ∈ Ioi a, 0 ≤ 128 / (1 + z) ^ 3 := fun z hz => by
    have : a < z := hz
    have : 0 < 1 + z := by linarith
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]; ring

lemma K_int_Ioi : IntegrableOn K (Ioi 0) :=
  (tail_aux le_rfl).1.mono' K_cont.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => by
      rw [Real.norm_of_nonneg (K_nonneg z)]; exact K_le (le_of_lt hz)))

lemma K_int : Integrable K := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ K_int_Ioi
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := K) (s := Ioi 0)
  have e : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext z; simp
  rw [e, show (K ∘ Neg.neg) = K from funext K_neg] at h3
  exact h3.2 K_int_Ioi

noncomputable def kap : ℝ := ∫ z, K z
lemma kap_pos : 0 < kap := by
  refine (integral_pos_iff_support_of_nonneg K_nonneg K_int).2 ?_
  exact K_cont.isOpen_support.measure_pos volume ⟨0, by simp [K]⟩

noncomputable def tl (a : ℝ) : ℝ := ∫ z in Ioi a, K z
lemma tl_nonneg (a : ℝ) : 0 ≤ tl a := integral_nonneg fun z => K_nonneg z
lemma tl_le {a : ℝ} (ha : 0 ≤ a) : tl a ≤ 64 / (1 + a) ^ 2 := by
  rw [← (tail_aux ha).2]
  exact setIntegral_mono_on K_int.integrableOn (tail_aux ha).1 measurableSet_Ioi
    fun z hz => K_le (ha.trans (le_of_lt hz))
lemma tl_neg (a : ℝ) : tl (-a) = kap - tl a := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := -a) K_int.integrableOn K_int.integrableOn
  have h2 := integral_comp_neg_Ioi a K
  simp only [K_neg] at h2
  unfold tl kap; rw [h2]; linarith
lemma int_eq (a b : ℝ) : ∫ z in a..b, K z = tl a - tl b := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := a) K_int.integrableOn K_int.integrableOn
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := b) K_int.integrableOn K_int.integrableOn
  have h3 := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := b) K_int.integrableOn K_int.integrableOn
  unfold tl; linarith

noncomputable def R (d : ℝ) : ℝ := (2 * Real.sinc d) ^ 2 + (2 * Real.sinc (d + π / 2)) ^ 2
lemma R_ge (d : ℝ) : 1 / (1 + |d|) ^ 2 ≤ R d := by
  have h1 := sinc_mul d
  have h2 := sinc_mul (d + π / 2)
  rw [Real.sin_add_pi_div_two] at h2
  have h3 := Real.sin_sq_add_cos_sq d
  rw [← h1, ← h2] at h3
  have a1 : d ^ 2 ≤ (2 * (1 + |d|)) ^ 2 := by rw [← sq_abs d]; gcongr; linarith [abs_nonneg d]
  have a2 : (d + π / 2) ^ 2 ≤ (2 * (1 + |d|)) ^ 2 := by
    rw [← sq_abs (d + π / 2)]
    gcongr
    have := abs_add_le d (π / 2)
    rw [abs_of_pos (by positivity : 0 < π / 2)] at this
    linarith [Real.pi_lt_four, abs_nonneg d]
  have hp : 0 < (1 + |d|) ^ 2 := by positivity
  rw [div_le_iff₀ hp]
  unfold R
  have b1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (Real.sinc d))
  have b2 := mul_le_mul_of_nonneg_right a2 (sq_nonneg (Real.sinc (d + π / 2)))
  nlinarith
lemma R_nonneg (d : ℝ) : 0 ≤ R d := by unfold R; positivity
lemma R_cont : Continuous R := by
  unfold R
  exact ((continuous_const.mul Real.continuous_sinc).pow 2).add
    ((continuous_const.mul (Real.continuous_sinc.comp (continuous_add_const _))).pow 2)
lemma R_le (d : ℝ) : R d ≤ 8 := by
  have a := abs_le.1 (Real.abs_sinc_le_one d)
  have b := abs_le.1 (Real.abs_sinc_le_one (d + π / 2))
  unfold R; nlinarith
lemma tl_R (a : ℝ) : tl |a| ≤ 64 * R a := by
  have := tl_le (abs_nonneg a)
  have h := R_ge a
  calc _ ≤ 64 * (1 / (1 + |a|) ^ 2) := by rw [mul_one_div]; exact this
    _ ≤ _ := by gcongr

/-- Smoothed indicator of `[-x, x]`. -/
lemma smooth_ind {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    |kap * (Icc (-x) x).indicator (fun _ => (1 : ℝ)) s - ∫ y in (-x)..x, K (s - y)| ≤
      64 * (R (s - x) + R (s + x)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun z => K z), sub_neg_eq_add, int_eq]
  have r1 := tl_R (s - x)
  have r2 := tl_R (s + x)
  have hm : ∀ {a b : ℝ}, a ≤ b → tl b ≤ tl a := fun {a b} hab =>
    setIntegral_mono_set K_int.integrableOn (Eventually.of_forall K_nonneg)
      (Ioi_subset_Ioi hab).eventuallySubset
  by_cases h : s ∈ Icc (-x) x
  · rw [indicator_of_mem h, mul_one]
    rw [abs_of_nonpos (by linarith [h.2] : s - x ≤ 0)] at r1
    rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ s + x)] at r2
    have := tl_neg (-(s - x)); rw [neg_neg] at this
    rw [this, abs_le]
    constructor <;> linarith [tl_nonneg (-(s - x)), tl_nonneg (s + x)]
  · rw [indicator_of_notMem h, mul_zero, zero_sub, abs_neg]
    rcases lt_or_ge x s with hs | hs
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - x)] at r1
      rw [abs_of_nonneg (by linarith [hm (show s - x ≤ s + x by linarith)])]
      linarith [tl_nonneg (s + x), mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (R_nonneg (s + x))]
    · have hs2 : s < -x := by by_contra hn; exact h ⟨not_lt.1 hn, hs⟩
      rw [abs_of_nonpos (by linarith : s + x ≤ 0)] at r2
      rw [abs_of_nonneg (by linarith [hm (show s - x ≤ s + x by linarith)])]
      have a1 := tl_neg (-(s - x)); have a2 := tl_neg (-(s + x))
      rw [neg_neg] at a1 a2
      linarith [tl_nonneg (-(s - x)), mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (R_nonneg (s - x))]

/-- `∫_{-4}^{4} |φ_p|`. -/
noncomputable def cfm (p : Measure ℝ) : ℝ := ∫ t in (-4)..4, ‖charFun p t‖

lemma R_mean (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    Integrable (fun s => R (s - y)) p ∧ ∫ s, R (s - y) ∂p ≤ 4 * cfm p := by
  have hi : ∀ y, Integrable (fun s => (2 * Real.sinc (s - y)) ^ 2) p := fun y => by
    refine Integrable.of_bound (C := 4) (Continuous.aestronglyMeasurable
      ((continuous_const.mul (Real.continuous_sinc.comp (continuous_id.sub continuous_const))).pow 2)) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have a := abs_le.1 (Real.abs_sinc_le_one (s - y)); nlinarith
  have e : ∀ s, R (s - y) = (2 * Real.sinc (s - y)) ^ 2 + (2 * Real.sinc (s - (y - π / 2))) ^ 2 := fun s => by
    unfold R; rw [show s - y + π / 2 = s - (y - π / 2) by ring]
  simp only [e]
  refine ⟨(hi _).add (hi _), ?_⟩
  rw [integral_add (hi _) (hi _)]
  have := conc p y; have h2 := conc p (y - π / 2)
  unfold cfm; linarith

lemma smooth_mean (p : Measure ℝ) [IsProbabilityMeasure p] {x : ℝ} (hx : 0 ≤ x) :
    |kap * p.real (Icc (-x) x) - ∫ y in (-x)..x, ∫ s, K (s - y) ∂p| ≤ 512 * cfm p := by
  have hsw : (∫ y in (-x)..x, ∫ s, K (s - y) ∂p) = ∫ s, (∫ y in (-x)..x, K (s - y)) ∂p := by
    simp only [intervalIntegral.integral_of_le (by linarith : -x ≤ x)]
    refine integral_integral_swap ?_
    refine Integrable.of_bound (C := 16) (Continuous.aestronglyMeasurable
      (K_cont.comp (continuous_snd.sub continuous_fst))) (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (K_nonneg _)]
    unfold K
    have a := Real.abs_sinc_le_one (q.2 - q.1)
    have : Real.sinc (q.2 - q.1) ^ 4 ≤ 1 := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sinc (q.2 - q.1) ^ 4), abs_pow]
      exact pow_le_one₀ (abs_nonneg _) a
    rw [mul_pow]; linarith
  have hind : Integrable ((Icc (-x) x).indicator fun _ => (1 : ℝ)) p :=
    (integrable_const _).indicator measurableSet_Icc
  have hg : Integrable (fun s => ∫ y in (-x)..x, K (s - y)) p := by
    have hc : Continuous fun s => ∫ y in (-x)..x, K (s - y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s y => K (s - y)) (K_cont.comp (continuous_fst.sub continuous_snd)) _ _
    refine Integrable.of_bound (C := kap) hc.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => K_nonneg _),
      intervalIntegral.integral_comp_sub_left (fun z => K z), intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral K_int (Eventually.of_forall K_nonneg)
  have e1 : kap * p.real (Icc (-x) x) = ∫ s, kap * (Icc (-x) x).indicator (fun _ => (1 : ℝ)) s ∂p := by
    rw [integral_const_mul, integral_indicator measurableSet_Icc]; simp
  rw [hsw, e1, ← integral_sub (hind.const_mul _) hg]
  have r1 := R_mean p x
  have r2 := R_mean p (-x)
  simp only [sub_neg_eq_add] at r2
  have h : |∫ s, (kap * (Icc (-x) x).indicator (fun _ => (1 : ℝ)) s - ∫ y in (-x)..x, K (s - y)) ∂p| ≤
      ∫ s, 64 * (R (s - x) + R (s + x)) ∂p := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (g := fun s => 64 * (R (s - x) + R (s + x)))
      ((r1.1.add r2.1).const_mul 64) (Eventually.of_forall fun s => smooth_ind hx s)
  refine h.trans ?_
  rw [integral_const_mul, integral_add r1.1 r2.1]; linarith [r1.2, r2.2]

/-- **Smoothing inequality for windows.** -/
theorem window (p q : Measure ℝ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {x : ℝ} (hx : 0 ≤ x) :
    kap * |p.real (Icc (-x) x) - q.real (Icc (-x) x)| ≤
      512 * (cfm p + cfm q) + 16 * x * ∫ t in (-4)..4, ‖charFun p t - charFun q t‖ := by
  set D := ∫ t in (-4)..4, ‖charFun p t - charFun q t‖
  have hc : ∀ (p : Measure ℝ) [IsProbabilityMeasure p], Continuous fun y => ∫ s, K (s - y) ∂p := fun p _ => by
    refine continuous_of_dominated (bound := fun _ => 16) (fun y => (K_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun s => ?_) (integrable_const _)
      (Eventually.of_forall fun s => K_cont.comp (continuous_const.sub continuous_id))
    rw [Real.norm_of_nonneg (K_nonneg _)]
    unfold K
    have : Real.sinc (s - y) ^ 4 ≤ 1 := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sinc (s - y) ^ 4), abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    rw [mul_pow]; linarith
  have h1 := smooth_mean p hx
  have h2 := smooth_mean q hx
  have h3 : |(∫ y in (-x)..x, ∫ s, K (s - y) ∂p) - ∫ y in (-x)..x, ∫ s, K (s - y) ∂q| ≤ 16 * x * D := by
    rw [← intervalIntegral.integral_sub ((hc p).intervalIntegrable _ _) ((hc q).intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -x) (b := x) (C := 8 * D)
      (f := fun y => (∫ s, K (s - y) ∂p) - ∫ s, K (s - y) ∂q) fun y _ => smooth_diff p q y
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  rw [show ∀ a, kap * |a| = |kap * a| from fun a => by rw [abs_mul, abs_of_pos kap_pos], mul_sub]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## Characteristic functions of real sums -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma moments {X : Ω → ℝ} (hX : Measurable X) (h3 : Integrable (fun ω => |X ω| ^ 3) P) :
    Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P := by
  have hb : Integrable (fun ω => 1 + |X ω| ^ 3) P := (integrable_const _).add h3
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 + a ^ 3 ∧ a ^ 2 ≤ 1 + a ^ 3 := fun a ha => by
    rcases le_total a 1 with h | h
    · have := pow_nonneg ha 3; constructor <;> nlinarith
    · have h2 : 0 ≤ a ^ 2 * (a - 1) := by have := sub_nonneg.2 h; positivity
      constructor <;> nlinarith
  refine ⟨hb.mono' hX.aestronglyMeasurable (Eventually.of_forall fun ω => (key _ (abs_nonneg _)).1),
    hb.mono' (hX.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact (key _ (abs_nonneg _)).2

lemma cf_taylor {X : Ω → ℝ} (hX : Measurable X)
    (h3 : Integrable (fun ω => |X ω| ^ 3) P) (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    ‖charFun (P.map X) t - ((1 - (∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      4 * (∫ ω, |X ω| ^ 3 ∂P) * |t| ^ 3 := by
  obtain ⟨i1, i2⟩ := moments hX h3
  have j1 : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) * I) P := ((i1.const_mul t).ofReal).mul_const I
  have j2 : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) ^ 2 / 2) P := by
    refine ((i2.const_mul (t ^ 2 / 2)).ofReal (𝕜 := ℂ)).congr (Eventually.of_forall fun ω => ?_)
    simp; ring
  have j0 : Integrable (fun ω => (1 : ℂ) + ((t * X ω : ℝ) : ℂ) * I) P := (integrable_const _).add j1
  have hpoly : ∫ ω, (1 + ((t * X ω : ℝ) : ℂ) * I - ((t * X ω : ℝ) : ℂ) ^ 2 / 2) ∂P =
      ((1 - (∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2 : ℝ) : ℂ) := by
    rw [integral_sub j0 j2, integral_add (integrable_const _) j1, integral_mul_const]
    have k1 : ∫ ω, ((t * X ω : ℝ) : ℂ) ∂P = 0 := by
      rw [integral_complex_ofReal, integral_const_mul, h0]; simp
    have k2 : ∫ ω, ((t * X ω : ℝ) : ℂ) ^ 2 / 2 ∂P = (((∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2 : ℝ) : ℂ) := by
      rw [show (∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2 = ∫ ω, t ^ 2 / 2 * X ω ^ 2 ∂P by
        rw [integral_const_mul]; ring, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp; ring
    rw [k1, k2]; simp
  have hcf : charFun (P.map X) t = ∫ ω, cexp ((t * X ω : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    push_cast; rfl
  have hci : Integrable (fun ω => cexp ((t * X ω : ℝ) * I)) P := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [norm_exp_ofReal_mul_I]
  rw [← hpoly, hcf, ← integral_sub hci (show Integrable (fun ω => 1 + ((t * X ω : ℝ) : ℂ) * I - ((t * X ω : ℝ) : ℂ) ^ 2 / 2) P from j0.sub j2), ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h3.const_mul 4).mul_const _) (Eventually.of_forall fun ω => ?_)
  have := taylor_unit (t * X ω)
  rw [abs_mul, mul_pow] at this
  refine this.trans (le_of_eq (by ring))

lemma cf_gauss {X : Ω → ℝ} (hX : Measurable X)
    (h3 : Integrable (fun ω => |X ω| ^ 3) P) (h0 : ∫ ω, X ω ∂P = 0) {v : ℝ}
    (hv : ∫ ω, X ω ^ 2 ∂P = v) (t : ℝ) :
    ‖charFun (P.map X) t - (Real.exp (-(v * t ^ 2 / 2)) : ℂ)‖ ≤
      (4 * (∫ ω, |X ω| ^ 3 ∂P) + v * √v) * |t| ^ 3 := by
  have hσ : 0 ≤ v := by rw [← hv]; exact integral_nonneg fun _ => sq_nonneg _
  have h1 := cf_taylor hX h3 h0 t
  rw [hv] at h1
  have h2 := exp_taylor (x := v * t ^ 2 / 2) (by positivity)
  have hs : √(v * t ^ 2 / 2) ≤ √v * |t| := by
    rw [← Real.sqrt_sq (abs_nonneg t), ← Real.sqrt_mul hσ, sq_abs]
    apply Real.sqrt_le_sqrt; nlinarith [mul_nonneg hσ (sq_nonneg t)]
  have h4 : v * t ^ 2 / 2 * √(v * t ^ 2 / 2) ≤ v * √v * |t| ^ 3 := by
    calc _ ≤ (v * t ^ 2) * (√v * |t|) := by
          gcongr
          nlinarith [mul_nonneg hσ (sq_nonneg t)]
      _ = v * √v * |t| ^ 3 := by rw [← sq_abs t]; ring
  have h5 : ‖(Real.exp (-(v * t ^ 2 / 2)) : ℂ) - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      v * √v * |t| ^ 3 := by
    rw [← ofReal_sub, norm_real]; exact h2.trans h4
  calc _ = ‖(charFun (P.map X) t - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)) -
        ((Real.exp (-(v * t ^ 2 / 2)) : ℂ) - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ))‖ := by congr 1; ring
    _ ≤ 4 * (∫ ω, |X ω| ^ 3 ∂P) * |t| ^ 3 + v * √v * |t| ^ 3 :=
        (norm_sub_le _ _).trans (add_le_add h1 h5)
    _ = _ := by ring

lemma cf_near {X : Ω → ℝ} (hX : Measurable X)
    (h3 : Integrable (fun ω => |X ω| ^ 3) P) (h0 : ∫ ω, X ω ∂P = 0) {v : ℝ}
    (hv0 : 0 < v) (hv : ∫ ω, X ω ^ 2 ∂P = v) :
    ∃ r > 0, ∀ t, |t| ≤ r → ‖charFun (P.map X) t‖ ≤ Real.exp (-(v / 4) * t ^ 2) := by
  set β := ∫ ω, |X ω| ^ 3 ∂P
  have hβ : 0 ≤ β := integral_nonneg fun _ => by positivity
  refine ⟨min 1 (min (1 / (v + 1)) (v / (16 * β + 1))), by positivity, fun t ht => ?_⟩
  have ht2 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have a2 : |t| ≤ 1 / (v + 1) := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : |t| ≤ v / (16 * β + 1) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at a2 a3
  have habs := abs_nonneg t
  have ht1 : v * |t| ≤ 1 := by nlinarith
  have ht3 : 16 * β * |t| ≤ v := by nlinarith
  have h1 := cf_taylor hX h3 h0 t
  rw [hv] at h1
  have ht' : t ^ 2 = |t| * |t| := by rw [← sq_abs]; ring
  have hs1 : v * t ^ 2 ≤ 1 := by rw [ht']; nlinarith
  have hn : ‖((1 - v * t ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - v * t ^ 2 / 2 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hcube : 4 * β * |t| ^ 3 ≤ v / 4 * t ^ 2 := by
    calc _ = (16 * β * |t|) * t ^ 2 / 4 := by rw [ht']; ring
      _ ≤ v * t ^ 2 / 4 := by gcongr
      _ = _ := by ring
  have h2 : ‖charFun (P.map X) t‖ ≤ 1 - v * t ^ 2 / 2 + v / 4 * t ^ 2 := by
    calc _ = ‖((1 - v * t ^ 2 / 2 : ℝ) : ℂ) + (charFun (P.map X) t - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ))‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [hn]; linarith)
  have h4 := Real.add_one_le_exp (-(v / 4) * t ^ 2)
  nlinarith

/-- Independent, identically distributed pod flows with mean zero, variance `v > 0` and a finite
third absolute moment. -/
structure Pods (P : Measure Ω) (Y : ℕ → Ω → ℝ) (v : ℝ) : Prop where
  meas : ∀ m, Measurable (Y m)
  indep : iIndepFun Y P
  ident : ∀ m, IdentDistrib (Y m) (Y 0) P P
  third : Integrable (fun ω => |Y 0 ω| ^ 3) P
  mean : ∫ ω, Y 0 ω ∂P = 0
  var : ∫ ω, Y 0 ω ^ 2 ∂P = v
  pos : 0 < v

/-- The unit's no-fee flow `f_M = Σ_{m<M} Y_m`. -/
def flow (Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : ℝ := ∑ m ∈ Finset.range M, Y m ω

variable {Y : ℕ → Ω → ℝ} {v : ℝ}

omit [IsProbabilityMeasure P] in
lemma Pods.flow_meas (h : Pods P Y v) (M : ℕ) : Measurable (flow Y M) :=
  Finset.measurable_sum _ fun m _ => h.meas m

omit [IsProbabilityMeasure P] in
lemma Pods.cf_flow (h : Pods P Y v) (M : ℕ) (t : ℝ) :
    charFun (P.map (flow Y M)) t = charFun (P.map (Y 0)) t ^ M := by
  have h2 := iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := Finset.range M) (X := Y)
    (P := P) (fun i _ => (h.meas i).aemeasurable) (h.indep.restrict _)
  rw [show flow Y M = fun ω => ∑ m ∈ Finset.range M, Y m ω from rfl, h2, Finset.prod_apply]
  refine (Finset.prod_eq_pow_card (b := charFun (P.map (Y 0)) t) fun i _ => ?_).trans (by simp)
  rw [(h.ident i).map_eq]

lemma gauss_cf (w : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 w) t = ((Real.exp (-(w * t ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal]; push_cast; congr 1; ring

/-- **Window bound.** The law of `f_M` and the Gaussian law with the same variance give `[-x, x]`
masses that differ by at most `C (1/√M + x/M)`. -/
theorem Pods.window (h : Pods P Y v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ x : ℝ, 0 ≤ x →
    |P.real {ω | |flow Y M ω| ≤ x} -
      (gaussianReal 0 (v * M).toNNReal).real (Icc (-x) x)| ≤ C * (1 / √M + x / M) := by
  obtain ⟨r, hr, hnear⟩ := cf_near (h.meas 0) h.third h.mean h.pos h.var
  have hv := h.pos
  set B := 4 * (∫ ω, |Y 0 ω| ^ 3 ∂P) + v * √v with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∫ ω, |Y 0 ω| ^ 3 ∂P := integral_nonneg fun _ => by positivity
    positivity
  set ρ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set c := v / 4 * ρ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set E := B * ρ ^ 3 * Real.exp (16 * c) * A3 / c ^ 2
  have hE : 0 ≤ E := by have := A3_nonneg; positivity
  have hk := kap_pos
  refine ⟨(1024 * √(π / c) + 16 * ρ * E) / kap, by positivity, fun M hM x hx => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set w : ℝ≥0 := (v * M).toNNReal
  have hw : (w : ℝ) = v * M := Real.coe_toNNReal _ (by positivity)
  set p := (P.map (flow Y M)).map (ρ * ·)
  set q := (gaussianReal 0 w).map (ρ * ·)
  have : IsProbabilityMeasure (P.map (flow Y M)) := inferInstance
  have : IsProbabilityMeasure p := inferInstance
  have : IsProbabilityMeasure q := inferInstance
  have hpre : (ρ * ·) ⁻¹' Icc (-(ρ * x)) (ρ * x) = Icc (-x) x := by
    ext z; simp only [mem_preimage, mem_Icc]
    rw [← mul_neg]
    constructor
    · rintro ⟨a, b⟩; exact ⟨le_of_mul_le_mul_left a hρ0, le_of_mul_le_mul_left b hρ0⟩
    · rintro ⟨a, b⟩; exact ⟨mul_le_mul_of_nonneg_left a hρ0.le, mul_le_mul_of_nonneg_left b hρ0.le⟩
  have hp : p.real (Icc (-(ρ * x)) (ρ * x)) = P.real {ω | |flow Y M ω| ≤ x} := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Icc, hpre,
      map_measureReal_apply (h.flow_meas M) measurableSet_Icc]
    congr 1; ext ω; simp [abs_le]
  have hq : q.real (Icc (-(ρ * x)) (ρ * x)) = (gaussianReal 0 w).real (Icc (-x) x) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Icc, hpre]
  have cp : ∀ t, charFun p t = charFun (P.map (Y 0)) (ρ * t) ^ M := fun t => by
    rw [charFun_map_mul, h.cf_flow]
  have cq : ∀ t, charFun q t = ((Real.exp (-(v * (ρ * t) ^ 2 / 2)) : ℝ) : ℂ) ^ M := fun t => by
    rw [charFun_map_mul, gauss_cf, hw, ← ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
  have d1 : ∀ t ∈ Icc (-4 : ℝ) 4, ‖charFun (P.map (Y 0)) (ρ * t)‖ ≤ Real.exp (-c * t ^ 2) := by
    intro t ht
    have : |ρ * t| ≤ r := by
      rw [abs_mul, abs_of_pos hρ0]
      have : |t| ≤ 4 := abs_le.2 ht
      calc _ ≤ ρ * 4 := by gcongr
        _ = r := by rw [hρ]; ring
    refine (hnear _ this).trans (le_of_eq ?_)
    rw [hc]; congr 1; ring
  have d2 : ∀ t : ℝ, ‖((Real.exp (-(v * (ρ * t) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ Real.exp (-c * t ^ 2) := by
    intro t
    rw [norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), hc]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hv.le (sq_nonneg (ρ * t))]
  have hcM : 0 < c * M := by positivity
  have hpw : ∀ t : ℝ, Real.exp (-c * t ^ 2) ^ M = Real.exp (-(c * M) * t ^ 2) := fun t => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have gi := integrable_exp_neg_mul_sq hcM
  have gm : ∀ (g : ℝ → ℝ), (∀ t ∈ Icc (-4 : ℝ) 4, g t ≤ Real.exp (-(c * M) * t ^ 2)) →
      IntervalIntegrable g volume (-4) 4 → ∫ t in (-4)..4, g t ≤ √(π / c) / √M := by
    intro g hg hgi
    refine (intervalIntegral.integral_mono_on (by norm_num) hgi gi.intervalIntegrable hg).trans ?_
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_le_integral gi (Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans ?_
    rw [integral_gaussian, ← Real.sqrt_div (by positivity), div_div]
  have c1 : cfm p ≤ √(π / c) / √M := gm _ (fun t ht => by
    rw [cp, norm_pow, ← hpw]; exact pow_le_pow_left₀ (norm_nonneg _) (d1 t ht) _)
    intervalIntegrable_charFun.norm
  have c2 : cfm q ≤ √(π / c) / √M := gm _ (fun t ht => by
    rw [cq, norm_pow, ← hpw]; exact pow_le_pow_left₀ (norm_nonneg _) (d2 t) _)
    intervalIntegrable_charFun.norm
  have hci := (integrable_cube hcM).const_mul (M * (B * ρ ^ 3 * Real.exp (16 * c)))
  have c3 : ∫ t in (-4)..4, ‖charFun p t - charFun q t‖ ≤ E / M := by
    refine (intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_charFun.sub intervalIntegrable_charFun).norm hci.intervalIntegrable
      fun t ht => ?_).trans ?_
    · rw [cp, cq]
      obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
      refine (norm_pow_sub_le _ _ (d1 t ht) (d2 t) n).trans ?_
      have g1 := cf_gauss (h.meas 0) h.third h.mean h.var (ρ * t)
      rw [← hB, abs_mul, abs_of_pos hρ0, mul_pow ρ |t| 3] at g1
      have g2 : Real.exp (-c * t ^ 2) ^ n ≤
          Real.exp (16 * c) * Real.exp (-(c * ((n + 1 : ℕ) : ℝ)) * t ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
        push_cast; nlinarith
      calc _ ≤ ((n : ℝ) + 1) * (B * (ρ ^ 3 * |t| ^ 3)) *
            (Real.exp (16 * c) * Real.exp (-(c * ((n + 1 : ℕ) : ℝ)) * t ^ 2)) := by gcongr
        _ = _ := by push_cast; ring
    · rw [intervalIntegral.integral_of_le (by norm_num)]
      refine (setIntegral_le_integral hci (Eventually.of_forall fun t => by positivity)).trans ?_
      rw [integral_const_mul, integral_cube hcM]
      refine le_of_eq ?_
      simp only [E]; field_simp
  have key := V77Window.window p q (x := ρ * x) (by positivity)
  rw [hp, hq] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm _ kap]
  refine key.trans ?_
  have hs : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  calc _ ≤ 512 * (√(π / c) / √M + √(π / c) / √M) + 16 * (ρ * x) * (E / M) := by gcongr
    _ ≤ 1024 * √(π / c) * (1 / √M) + 16 * ρ * E * (x / M) := le_of_eq (by ring)
    _ ≤ _ := by
      have a1 : 0 ≤ 1024 * √(π / c) * (x / M) := by positivity
      have a2 : 0 ≤ 16 * ρ * E * (1 / √M) := by positivity
      nlinarith

/-! ## Gaussian window -/

lemma gauss_window {w : ℝ≥0} (hw : w ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 w).real (Icc (-x) x) ≤ 2 * x / √(2 * π * w) ∧
    2 * x / √(2 * π * w) * (1 - x ^ 2 / (2 * w)) ≤ (gaussianReal 0 w).real (Icc (-x) x) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast pos_iff_ne_zero.2 hw
  have hs : 0 < √(2 * π * w) := Real.sqrt_pos.2 (by positivity)
  have e : (gaussianReal 0 w).real (Icc (-x) x) = ∫ z in Icc (-x) x, gaussianPDFReal 0 w z := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hw,
      ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _)]
  have hi := (integrable_gaussianPDFReal 0 w).integrableOn (s := Icc (-x) x)
  have hc : ∀ a : ℝ, ∫ _ in Icc (-x) x, a = 2 * x * a := fun a => by
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  have hci : ∀ a : ℝ, IntegrableOn (fun _ => a) (Icc (-x) x) := fun a =>
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [e]
  constructor
  · calc _ ≤ ∫ _ in Icc (-x) x, 1 / √(2 * π * w) := by
          refine setIntegral_mono_on hi (hci _) measurableSet_Icc fun z _ => ?_
          rw [gaussianPDFReal, one_div]
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
          rw [neg_div]; exact neg_nonpos.2 (by positivity)
      _ = _ := by rw [hc]; ring
  · calc _ = ∫ _ in Icc (-x) x, 1 / √(2 * π * w) * (1 - x ^ 2 / (2 * w)) := by rw [hc]; ring
      _ ≤ _ := by
          refine setIntegral_mono_on (hci _) hi measurableSet_Icc fun z hz => ?_
          rw [gaussianPDFReal, one_div]
          gcongr
          have h1 : z ^ 2 ≤ x ^ 2 := by nlinarith [hz.1, hz.2]
          have h2 := Real.add_one_le_exp (-(z - 0) ^ 2 / (2 * w))
          have h3 : z ^ 2 / (2 * w) ≤ x ^ 2 / (2 * w) := by gcongr
          rw [sub_zero, neg_div] at h2 ⊢
          linarith

end V77Window

#print axioms V77Window.window
#print axioms V77Window.Pods.window
#print axioms V77Window.gauss_window
