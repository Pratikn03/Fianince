import Mathlib
import PublicationRevision35

/-!
# Paper 1, Revision 36a: elementary properties of the elliptic exponent `hSlit`

For `0 < b < 1` this file proves, directly from the elliptic-integral formula `Paper1Revision35.hSlit`:

* the integrand `ellipticDensity A` is interval integrable on `[2, A]` (integrable endpoint singularities);
* `hSlit b` is continuous on `(b, 1)`;
* `hSlit b` is strictly increasing on `(b, 1)`;
* `0 < hSlit b z < 1` for `z ∈ (b, 1)`.

No certificate is used here.
-/

namespace Paper1Revision36

open Real Set MeasureTheory intervalIntegral Paper1Revision35

/-- The centre parameter `a = b / (1 + √(1 - b²))` of the slit after the disk automorphism. -/
noncomputable def slitA (b : ℝ) : ℝ := b / (1 + Real.sqrt (1 - b ^ 2))

/-- The right end `A = a + a⁻¹` of the elliptic integration interval. -/
noncomputable def bigA (b : ℝ) : ℝ := slitA b + (slitA b)⁻¹

/-- The disk automorphism `w(z) = (z - a)/(1 - a z)`. -/
noncomputable def wOf (b z : ℝ) : ℝ := (z - slitA b) / (1 - slitA b * z)

/-- The Joukowski coordinate `x(z) = w + w⁻¹`. -/
noncomputable def xOf (b z : ℝ) : ℝ := wOf b z + (wOf b z)⁻¹

/-- The function `F(x) = ∫_x^A ellipticDensity A`. -/
noncomputable def ellF (A x : ℝ) : ℝ := ∫ t in x..A, ellipticDensity A t

theorem hSlit_eq (b z : ℝ) :
    hSlit b z = ellF (bigA b) (xOf b z) / ellF (bigA b) 2 := rfl

section algebra

variable {b : ℝ}

theorem slitA_pos (hb : 0 < b) : 0 < slitA b := by
  unfold slitA; positivity

theorem slitA_lt (hb : 0 < b) (hb1 : b < 1) : slitA b < b := by
  unfold slitA
  rw [div_lt_iff₀ (by positivity)]
  have hs : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  nlinarith [mul_pos hb hs]

theorem slitA_lt_one (hb : 0 < b) (hb1 : b < 1) : slitA b < 1 := (slitA_lt hb hb1).trans hb1

/-- `2a/(1+a²) = b`, in the form `2 a = b (1 + a²)`. -/
theorem two_slitA (hb : 0 < b) (hb1 : b < 1) : 2 * slitA b = b * (1 + slitA b ^ 2) := by
  unfold slitA
  set s := Real.sqrt (1 - b ^ 2) with hs
  have hs2 : s ^ 2 = 1 - b ^ 2 := by
    rw [hs, Real.sq_sqrt]; nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : (1 + s) ≠ 0 := by positivity
  field_simp
  nlinarith [hs2]

theorem two_lt_bigA (hb : 0 < b) (hb1 : b < 1) : 2 < bigA b := by
  unfold bigA
  have ha := slitA_pos hb
  have ha1 := slitA_lt_one hb hb1
  have : slitA b + (slitA b)⁻¹ - 2 = (1 - slitA b) ^ 2 / slitA b := by
    field_simp; ring
  have : 0 < (1 - slitA b) ^ 2 / slitA b := by
    apply div_pos _ ha; nlinarith
  linarith

theorem one_sub_slitA_mul_pos (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z < 1) :
    0 < 1 - slitA b * z := by
  have ha := slitA_pos hb
  have ha1 := slitA_lt_one hb hb1
  nlinarith

theorem wOf_mem (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    slitA b < wOf b z ∧ wOf b z < 1 := by
  have ha := slitA_pos hb
  have ha1 := slitA_lt_one hb hb1
  have hab := slitA_lt hb hb1
  have hd := one_sub_slitA_mul_pos hb hb1 hz.2
  have h2 := two_slitA hb hb1
  unfold wOf
  constructor
  · rw [lt_div_iff₀ hd]
    -- a (1 - a z) < z - a  ⟺  2a < z (1 + a²)
    have : b * (1 + slitA b ^ 2) < z * (1 + slitA b ^ 2) := by
      apply mul_lt_mul_of_pos_right hz.1; positivity
    nlinarith
  · rw [div_lt_one hd]; nlinarith [hz.2]

theorem wOf_strictMonoOn (hb : 0 < b) (hb1 : b < 1) : StrictMonoOn (wOf b) (Ioo b 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  have ha := slitA_pos hb
  have ha1 := slitA_lt_one hb hb1
  have hd1 := one_sub_slitA_mul_pos hb hb1 hz₁.2
  have hd2 := one_sub_slitA_mul_pos hb hb1 hz₂.2
  unfold wOf
  rw [div_lt_div_iff₀ hd1 hd2]
  -- (z₁ - a)(1 - a z₂) < (z₂ - a)(1 - a z₁)  ⟺  (z₂ - z₁)(1 - a²) > 0
  have : 0 < (z₂ - z₁) * (1 - slitA b ^ 2) := by
    apply mul_pos (by linarith); nlinarith
  nlinarith

theorem xOf_mem (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    2 < xOf b z ∧ xOf b z < bigA b := by
  obtain ⟨hw1, hw2⟩ := wOf_mem hb hb1 hz
  have ha := slitA_pos hb
  have ha1 := slitA_lt_one hb hb1
  set w := wOf b z
  set a := slitA b
  have hw0 : 0 < w := ha.trans hw1
  unfold xOf bigA
  constructor
  · have : w + w⁻¹ - 2 = (1 - w) ^ 2 / w := by field_simp; ring
    have : 0 < (1 - w) ^ 2 / w := div_pos (by nlinarith) hw0
    linarith
  · have : a + a⁻¹ - (w + w⁻¹) = (w - a) * (1 - a * w) / (a * w) := by field_simp; ring
    have : 0 < (w - a) * (1 - a * w) / (a * w) := by
      apply div_pos _ (by positivity)
      apply mul_pos (by linarith); nlinarith
    linarith

theorem xOf_strictAntiOn (hb : 0 < b) (hb1 : b < 1) : StrictAntiOn (xOf b) (Ioo b 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  have hw := wOf_strictMonoOn hb hb1 hz₁ hz₂ h
  obtain ⟨h11, h12⟩ := wOf_mem hb hb1 hz₁
  obtain ⟨h21, h22⟩ := wOf_mem hb hb1 hz₂
  have ha := slitA_pos hb
  unfold xOf
  set w₁ := wOf b z₁
  set w₂ := wOf b z₂
  have hw₁ : 0 < w₁ := ha.trans h11
  have hw₂ : 0 < w₂ := ha.trans h21
  have : w₁ + w₁⁻¹ - (w₂ + w₂⁻¹) = (w₂ - w₁) * (1 - w₁ * w₂) / (w₁ * w₂) := by
    field_simp; ring
  have : 0 < (w₂ - w₁) * (1 - w₁ * w₂) / (w₁ * w₂) := by
    apply div_pos _ (by positivity)
    apply mul_pos (by linarith); nlinarith
  linarith

theorem continuousOn_xOf (hb : 0 < b) (hb1 : b < 1) : ContinuousOn (xOf b) (Ioo b 1) := by
  have hw : ContinuousOn (wOf b) (Ioo b 1) := by
    unfold wOf
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact (one_sub_slitA_mul_pos hb hb1 hz.2).ne'
  unfold xOf
  apply hw.add
  apply hw.inv₀
  intro z hz
  exact ((slitA_pos hb).trans (wOf_mem hb hb1 hz).1).ne'

end algebra

section density

variable {A : ℝ}

theorem ellipticDensity_pos (hA : 2 < A) {t : ℝ} (ht : t ∈ Ioo 2 A) : 0 < ellipticDensity A t := by
  unfold ellipticDensity
  apply Real.rpow_pos_of_pos
  apply mul_pos <;> nlinarith [ht.1, ht.2]

theorem measurable_ellipticDensity (A : ℝ) : Measurable (ellipticDensity A) := by
  unfold ellipticDensity
  fun_prop

/-- Interval integrability of the elliptic integrand on `[2, A]`. -/
theorem ellipticDensity_intervalIntegrable (hA : 2 < A) :
    IntervalIntegrable (ellipticDensity A) volume 2 A := by
  set m := (2 + A) / 2 with hm
  have hm2 : 2 < m := by rw [hm]; linarith
  have hmA : m < A := by rw [hm]; linarith
  have hc : 0 < 8 * (A - 2) := by linarith
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hnp : -(1 / 2 : ℝ) ≤ 0 := by norm_num
  -- left half: bounded by `C (t - 2)^(-1/2)`
  have hL : IntervalIntegrable (ellipticDensity A) volume 2 m := by
    have hg : IntervalIntegrable (fun t => (8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (t - 2) ^ (-(1 / 2 : ℝ)))
        volume 2 m := by
      have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (m - 2) :=
        intervalIntegral.intervalIntegrable_rpow' hr
      have h1 := h0.comp_sub_right 2
      simp only [zero_add, sub_add_cancel] at h1
      exact h1.const_mul _
    refine hg.mono_fun ((measurable_ellipticDensity A).aestronglyMeasurable) ?_
    rw [uIoc_of_le hm2.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have ht2 : 2 < t := ht.1
    have htm : t ≤ m := ht.2
    have htA : t < A := lt_of_le_of_lt htm hmA
    have hP : 8 * (A - 2) * (t - 2) ≤ (t ^ 2 - 4) * (A ^ 2 - t ^ 2) := by
      have e : (t ^ 2 - 4) * (A ^ 2 - t ^ 2) = (t - 2) * ((t + 2) * (A - t) * (A + t)) := by ring
      rw [e]
      have : 8 * (A - 2) ≤ (t + 2) * (A - t) * (A + t) := by
        have h1 : (A - 2) / 2 ≤ A - t := by rw [hm] at htm; linarith
        have h2 : (4 : ℝ) ≤ t + 2 := by linarith
        have h3 : (4 : ℝ) ≤ A + t := by linarith
        have h4 : 0 ≤ (A - 2) / 2 := by linarith
        calc 8 * (A - 2) = 4 * ((A - 2) / 2) * 4 := by ring
          _ ≤ (t + 2) * (A - t) * (A + t) := by
            apply mul_le_mul _ h3 (by norm_num) (by nlinarith)
            exact mul_le_mul h2 h1 h4 (by linarith)
      nlinarith
    have hpos : 0 < 8 * (A - 2) * (t - 2) := by apply mul_pos hc; linarith
    have hden : 0 ≤ ellipticDensity A t := by
      unfold ellipticDensity; exact Real.rpow_nonneg (by linarith) _
    show ‖ellipticDensity A t‖ ≤ ‖(8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (t - 2) ^ (-(1 / 2 : ℝ))‖
    have hrp : 0 ≤ (8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (t - 2) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg hden, Real.norm_of_nonneg hrp]
    unfold ellipticDensity
    calc ((t ^ 2 - 4) * (A ^ 2 - t ^ 2)) ^ (-(1 / 2 : ℝ))
        ≤ (8 * (A - 2) * (t - 2)) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hpos hP hnp
      _ = (8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (t - 2) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow hc.le (by linarith)
  -- right half: bounded by `C (A - t)^(-1/2)`
  have hR : IntervalIntegrable (ellipticDensity A) volume m A := by
    have hg : IntervalIntegrable (fun t => (8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (A - t) ^ (-(1 / 2 : ℝ)))
        volume m A := by
      have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume (A - m) 0 :=
        intervalIntegral.intervalIntegrable_rpow' hr
      have h1 := h0.comp_sub_left A
      simp only [sub_sub_cancel, sub_zero] at h1
      exact h1.const_mul _
    refine hg.mono_fun ((measurable_ellipticDensity A).aestronglyMeasurable) ?_
    rw [uIoc_of_le hmA.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have htm : m < t := ht.1
    have htA : t ≤ A := ht.2
    have ht2 : 2 < t := hm2.trans htm
    rcases eq_or_lt_of_le htA with hEq | hlt
    · subst hEq
      unfold ellipticDensity
      simp
    have hP : 8 * (A - 2) * (A - t) ≤ (t ^ 2 - 4) * (A ^ 2 - t ^ 2) := by
      have e : (t ^ 2 - 4) * (A ^ 2 - t ^ 2) = (A - t) * ((t - 2) * (t + 2) * (A + t)) := by ring
      rw [e]
      have : 8 * (A - 2) ≤ (t - 2) * (t + 2) * (A + t) := by
        have h1 : (A - 2) / 2 ≤ t - 2 := by rw [hm] at htm; linarith
        have h2 : (4 : ℝ) ≤ t + 2 := by linarith
        have h3 : (4 : ℝ) ≤ A + t := by linarith
        have h4 : 0 ≤ (A - 2) / 2 := by linarith
        calc 8 * (A - 2) = ((A - 2) / 2) * 4 * 4 := by ring
          _ ≤ (t - 2) * (t + 2) * (A + t) := by
            apply mul_le_mul _ h3 (by norm_num) (by nlinarith)
            exact mul_le_mul h1 h2 (by norm_num) (by linarith)
      nlinarith
    have hpos : 0 < 8 * (A - 2) * (A - t) := by apply mul_pos hc; linarith
    have hden : 0 ≤ ellipticDensity A t := by
      unfold ellipticDensity; exact Real.rpow_nonneg (by linarith) _
    show ‖ellipticDensity A t‖ ≤ ‖(8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (A - t) ^ (-(1 / 2 : ℝ))‖
    have hrp : 0 ≤ (8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (A - t) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg hden, Real.norm_of_nonneg hrp]
    unfold ellipticDensity
    calc ((t ^ 2 - 4) * (A ^ 2 - t ^ 2)) ^ (-(1 / 2 : ℝ))
        ≤ (8 * (A - 2) * (A - t)) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hpos hP hnp
      _ = (8 * (A - 2)) ^ (-(1 / 2 : ℝ)) * (A - t) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow hc.le (by linarith)
  exact hL.trans hR

theorem ellipticDensity_intervalIntegrable_sub (hA : 2 < A) {x y : ℝ} (hx : x ∈ Icc 2 A)
    (hy : y ∈ Icc 2 A) : IntervalIntegrable (ellipticDensity A) volume x y :=
  (ellipticDensity_intervalIntegrable hA).mono_set (by
    rw [uIcc_of_le (by linarith : (2 : ℝ) ≤ A)]
    exact uIcc_subset_Icc hx hy)

/-- `F` is strictly decreasing on `[2, A]`. -/
theorem ellF_strictAntiOn (hA : 2 < A) : StrictAntiOn (ellF A) (Icc 2 A) := by
  intro x hx y hy hxy
  unfold ellF
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (ellipticDensity_intervalIntegrable_sub hA hx hy)
    (ellipticDensity_intervalIntegrable_sub hA hy ⟨by linarith [hA], le_refl A⟩)
  have hpos : 0 < ∫ t in x..y, ellipticDensity A t := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (ellipticDensity_intervalIntegrable_sub hA hx hy) _ hxy
    intro t ht
    exact ellipticDensity_pos hA ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
  linarith

theorem ellF_self (A : ℝ) : ellF A A = 0 := by simp [ellF]

theorem ellF_two_pos (hA : 2 < A) : 0 < ellF A 2 := by
  have := ellF_strictAntiOn hA ⟨le_refl 2, hA.le⟩ ⟨hA.le, le_refl A⟩ hA
  rwa [ellF_self] at this

theorem continuousOn_ellF (hA : 2 < A) : ContinuousOn (ellF A) (Icc 2 A) := by
  have hI : IntegrableOn (ellipticDensity A) (uIcc 2 A) volume := by
    rw [uIcc_of_le hA.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).1
      (ellipticDensity_intervalIntegrable hA)
  have h := intervalIntegral.continuousOn_primitive_interval_left hI
  rw [uIcc_of_le hA.le] at h
  exact h

end density

section hSlit

variable {b : ℝ}

/-- **`hSlit` is continuous on `(b, 1)`.** -/
theorem hSlit_continuousOn (hb : 0 < b) (hb1 : b < 1) : ContinuousOn (hSlit b) (Ioo b 1) := by
  have hA := two_lt_bigA hb hb1
  have : hSlit b = fun z => ellF (bigA b) (xOf b z) / ellF (bigA b) 2 := rfl
  rw [this]
  apply ContinuousOn.div_const
  apply (continuousOn_ellF hA).comp (continuousOn_xOf hb hb1)
  intro z hz
  obtain ⟨h1, h2⟩ := xOf_mem hb hb1 hz
  exact ⟨h1.le, h2.le⟩

/-- **`hSlit` is strictly increasing on `(b, 1)`.** -/
theorem hSlit_strictMonoOn (hb : 0 < b) (hb1 : b < 1) : StrictMonoOn (hSlit b) (Ioo b 1) := by
  have hA := two_lt_bigA hb hb1
  intro z₁ hz₁ z₂ hz₂ h
  rw [hSlit_eq, hSlit_eq]
  apply div_lt_div_of_pos_right _ (ellF_two_pos hA)
  obtain ⟨h11, h12⟩ := xOf_mem hb hb1 hz₁
  obtain ⟨h21, h22⟩ := xOf_mem hb hb1 hz₂
  exact ellF_strictAntiOn hA ⟨h21.le, h22.le⟩ ⟨h11.le, h12.le⟩ (xOf_strictAntiOn hb hb1 hz₁ hz₂ h)

/-- **`0 < hSlit b z < 1` on `(b, 1)`.** -/
theorem hSlit_mem_Ioo (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    hSlit b z ∈ Ioo 0 1 := by
  have hA := two_lt_bigA hb hb1
  have hK := ellF_two_pos hA
  obtain ⟨h1, h2⟩ := xOf_mem hb hb1 hz
  rw [hSlit_eq]
  constructor
  · apply div_pos _ hK
    have := ellF_strictAntiOn hA ⟨h1.le, h2.le⟩ ⟨hA.le, le_refl _⟩ h2
    rwa [ellF_self] at this
  · rw [div_lt_one hK]
    exact ellF_strictAntiOn hA ⟨le_refl 2, hA.le⟩ ⟨h1.le, h2.le⟩ h1

end hSlit

end Paper1Revision36
