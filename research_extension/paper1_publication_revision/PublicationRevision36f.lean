import Mathlib
import PublicationRevision36a
import PublicationRevision36b
import PublicationRevision36e

/-!
# Paper 1, Revision 36f: injectivity, range and the elliptic exponent for `Ψ_ℓ`

For the explicit map `Ψ = Ψ_ℓ` of Revision 36e (slit length `b = b_ℓ`):

* `F` takes every value at most twice, and the two preimages are related by `u ↦ 2(ℓ + πi) - u`;
* along the real segment `[-ℓ, 0]` (`ζ ∈ [R, 1]`) the map is real and runs from `b` to `1`;
* `Ψ` is injective on the open annulus, avoids the slit there, and has nonzero derivative;
* **identification with `hSlit`:** `hSlit b (Ψ(e^s)) = 1 + s/ℓ` for `-ℓ < s < 0`, i.e. the preimage of a real
  point `z ∈ (b, 1)` has modulus `R^(1 - hSlit b z)`.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair MeasureTheory Paper1Revision35

section realline

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem kap_ne : (kap hℓ : ℂ) ≠ 0 := by exact_mod_cast (kap_neg hℓ).ne

/-- `F` has degree two: equal values force `u₁ ≡ u₂` or `u₁ + u₂ ≡ 2(ℓ + πi)`. -/
theorem Fmap_eq_imp {u₁ u₂ : ℂ} (h₁ : u₁ - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice)
    (h₂ : u₂ - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice) (h : Fmap hℓ u₁ = Fmap hℓ u₂) :
    u₁ - u₂ ∈ (rectPair ℓ hℓ).lattice ∨ u₁ + u₂ - 2 * shiftC ℓ ∈ (rectPair ℓ hℓ).lattice := by
  have hp : (rectPair ℓ hℓ).weierstrassP (u₁ - shiftC ℓ) =
      (rectPair ℓ hℓ).weierstrassP (u₂ - shiftC ℓ) := by
    unfold Fmap at h
    have := mul_left_cancel₀ (kap_ne hℓ) h
    linear_combination this
  rcases eq_or_neg_of_weierstrassP_eq _ h₁ h₂ hp with h | h
  · left; convert h using 1; ring
  · right; convert h using 1; ring

theorem real_notMem (s : ℝ) : (s : ℂ) - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice := by
  apply notMem_rect_of_im hℓ (k := -1) <;> simp [shiftC] <;> linarith [Real.pi_pos]

/-- `F` on the real axis. -/
noncomputable def Fr (s : ℝ) : ℝ := (Fmap hℓ (s : ℂ)).re

theorem Fmap_real (s : ℝ) : Fmap hℓ (s : ℂ) = (Fr hℓ s : ℂ) := by
  apply Complex.ext; · simp [Fr]
  simp only [Complex.ofReal_im]
  unfold Fmap
  rw [e₁_eq hℓ]
  have him : ((rectPair ℓ hℓ).weierstrassP ((s : ℂ) - shiftC ℓ)).im = 0 := by
    apply im_weierstrassP_eq_zero hℓ; left
    have : (starRingEnd ℂ) ((s : ℂ) - shiftC ℓ) - ((s : ℂ) - shiftC ℓ) = (rectPair ℓ hℓ).ω₂ := by
      rw [rectPair_ω₂]; apply Complex.ext <;> simp [shiftC]; ring
    rw [this]; exact (rectPair ℓ hℓ).ω₂_mem_lattice
  simp [Complex.mul_im, him]

theorem hasDerivAt_Fr (s : ℝ) :
    HasDerivAt (Fr hℓ)
      ((kap hℓ : ℂ) * (rectPair ℓ hℓ).derivWeierstrassP ((s : ℂ) - shiftC ℓ)).re s :=
  (hasDerivAt_Fmap hℓ (real_notMem hℓ s)).real_of_complex

theorem continuous_Fr : Continuous (Fr hℓ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_Fr hℓ s).continuousAt

theorem Fr_neg_ell : Fr hℓ (-ℓ) = bOf hℓ := by
  have : Fmap hℓ ((-ℓ : ℝ) : ℂ) = (bOf hℓ : ℂ) := by
    unfold Fmap bOf
    have h1 : ((-ℓ : ℝ) : ℂ) - shiftC ℓ = -hp₃ (rectPair ℓ hℓ) := by
      rw [hp₃_rect hℓ]; simp [shiftC]; ring
    rw [h1, (rectPair ℓ hℓ).weierstrassP_neg]
    change (kap hℓ : ℂ) * (e₃ (rectPair ℓ hℓ) - e₁ (rectPair ℓ hℓ)) = _
    rw [e₁_eq hℓ, e₃_eq hℓ]; push_cast; ring
  rw [Fmap_real] at this
  exact_mod_cast this

theorem Fr_ell : Fr hℓ ℓ = kap hℓ * (E₂ hℓ - E₁ hℓ) := by
  have : Fmap hℓ (ℓ : ℂ) = ((kap hℓ * (E₂ hℓ - E₁ hℓ) : ℝ) : ℂ) := by
    unfold Fmap
    have h1 : (ℓ : ℂ) - shiftC ℓ = -hp₂ (rectPair ℓ hℓ) := by
      rw [hp₂_rect hℓ]; simp [shiftC]
    rw [h1, (rectPair ℓ hℓ).weierstrassP_neg]
    change (kap hℓ : ℂ) * (e₂ (rectPair ℓ hℓ) - e₁ (rectPair ℓ hℓ)) = _
    rw [e₁_eq hℓ, e₂_eq hℓ]; push_cast; ring
  rw [Fmap_real] at this
  exact_mod_cast this

/-- `b < F(s) < 1/b` for `-ℓ < s < ℓ`. -/
theorem Fr_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-ℓ) ℓ) :
    bOf hℓ < Fr hℓ s ∧ Fr hℓ s < kap hℓ * (E₂ hℓ - E₁ hℓ) := by
  have hlt : Fr hℓ (-ℓ) < Fr hℓ ℓ := by
    rw [Fr_neg_ell, Fr_ell]
    have hb := bOf_lt_one hℓ
    have hm := bOf_mul hℓ
    have hp := bOf_pos hℓ
    nlinarith
  have h := between_of_avoid (continuous_Fr hℓ) (by linarith) hlt ?_ s hs
  · rw [Fr_neg_ell, Fr_ell] at h; exact h
  intro y hy
  constructor
  · intro heq
    have heq' : Fmap hℓ (y : ℂ) = Fmap hℓ ((-ℓ : ℝ) : ℂ) := by
      rw [Fmap_real, Fmap_real, heq]
    rcases Fmap_eq_imp hℓ (real_notMem hℓ y) (real_notMem hℓ _) heq' with h | h
    · exact notMem_rect_of_re hℓ (k := 0) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) h
    · exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith [hy.1])
        (by simp [shiftC]; linarith [hy.2]) h
  · intro heq
    have heq' : Fmap hℓ (y : ℂ) = Fmap hℓ ((ℓ : ℝ) : ℂ) := by
      rw [Fmap_real, Fmap_real, heq]
    rcases Fmap_eq_imp hℓ (real_notMem hℓ y) (real_notMem hℓ _) heq' with h | h
    · exact notMem_rect_of_re hℓ (k := -1) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) h
    · exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith [hy.1])
        (by simp [shiftC]; linarith [hy.2]) h

/-- `F(0) = Ψ(1) = 1`. -/
theorem Fr_zero : Fr hℓ 0 = 1 := by
  have h1 := norm_Fmap_of_re_zero hℓ (u := ((0 : ℝ) : ℂ)) (by simp)
  rw [Fmap_real, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := (Fr_mem_Ioo hℓ (s := 0) ⟨by linarith, hℓ⟩).1
  have hb := bOf_pos hℓ
  rcases abs_eq (zero_le_one) |>.1 h1 with h | h
  · exact h
  · linarith

/-- `b < F(s) < 1` for `-ℓ < s < 0`. -/
theorem Fr_mem_Ioo' {s : ℝ} (hs : s ∈ Ioo (-ℓ) 0) : bOf hℓ < Fr hℓ s ∧ Fr hℓ s < 1 := by
  have hlt : Fr hℓ (-ℓ) < Fr hℓ 0 := by rw [Fr_neg_ell, Fr_zero]; exact bOf_lt_one hℓ
  have h := between_of_avoid (continuous_Fr hℓ) (by linarith) hlt ?_ s hs
  · rw [Fr_neg_ell, Fr_zero] at h; exact h
  intro y hy
  constructor
  · intro heq
    have heq' : Fmap hℓ (y : ℂ) = Fmap hℓ ((-ℓ : ℝ) : ℂ) := by
      rw [Fmap_real, Fmap_real, heq]
    rcases Fmap_eq_imp hℓ (real_notMem hℓ y) (real_notMem hℓ _) heq' with h | h
    · exact notMem_rect_of_re hℓ (k := 0) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) h
    · exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith [hy.1])
        (by simp [shiftC]; linarith [hy.2]) h
  · intro heq
    have heq' : Fmap hℓ (y : ℂ) = Fmap hℓ ((0 : ℝ) : ℂ) := by
      rw [Fmap_real, Fmap_real, heq]
    rcases Fmap_eq_imp hℓ (real_notMem hℓ y) (real_notMem hℓ _) heq' with h | h
    · exact notMem_rect_of_re hℓ (k := -1) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) h
    · exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith [hy.1])
        (by simp [shiftC]; linarith [hy.2]) h

end realline

/-- Pure algebra behind `xOfDeriv_sq_div` (with `b = 2a/(1+a²)`). -/
theorem alg_core (a z : ℝ) (hz0 : z ≠ 0) (hd : 1 - a * z ≠ 0) (hza : z - a ≠ 0) (ha0 : a ≠ 0)
    (h1 : 1 + a ^ 2 ≠ 0) :
    ((1 - ((z - a) / (1 - a * z))⁻¹ ^ 2) * ((1 - a ^ 2) / (1 - a * z) ^ 2)) ^ 2 *
        (4 * z * (z - 2 * a / (1 + a ^ 2)) * (1 / (2 * a / (1 + a ^ 2)) - z))
      = (2 * a / (1 + a ^ 2)) * ((((z - a) / (1 - a * z)) + ((z - a) / (1 - a * z))⁻¹) ^ 2 - 4) *
        ((a + a⁻¹) ^ 2 - (((z - a) / (1 - a * z)) + ((z - a) / (1 - a * z))⁻¹) ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (z - a) / (1 - a * z) := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : w ≠ 0 := by rw [hw]; exact div_ne_zero hza hd
  have hwD : w * (1 - a * z) = z - a := by rw [hw, div_mul_cancel₀ _ hd]
  have e1 : (w + w⁻¹) ^ 2 - 4 = (w ^ 2 - 1) ^ 2 / w ^ 2 := by field_simp; ring
  have e2 : (a + a⁻¹) ^ 2 - (w + w⁻¹) ^ 2 =
      (w ^ 2 - a ^ 2) * (1 - a ^ 2 * w ^ 2) / (a ^ 2 * w ^ 2) := by
    field_simp; ring
  have e3 : (1 - w⁻¹ ^ 2) = (w ^ 2 - 1) / w ^ 2 := by field_simp
  have hA : (w ^ 2 - a ^ 2) * (1 - a ^ 2 * w ^ 2) =
      z * (1 - a ^ 2) ^ 2 * (z * (1 + a ^ 2) - 2 * a) * (1 + a ^ 2 - 2 * a * z) / (1 - a * z) ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hd)]
    calc (w ^ 2 - a ^ 2) * (1 - a ^ 2 * w ^ 2) * (1 - a * z) ^ 4
        = ((w * (1 - a * z)) ^ 2 - a ^ 2 * (1 - a * z) ^ 2) *
          ((1 - a * z) ^ 2 - a ^ 2 * (w * (1 - a * z)) ^ 2) := by ring
      _ = ((z - a) ^ 2 - a ^ 2 * (1 - a * z) ^ 2) * ((1 - a * z) ^ 2 - a ^ 2 * (z - a) ^ 2) := by
          rw [hwD]
      _ = _ := by ring
  rw [e1, e2, e3, hA]
  field_simp
  ring

section joukowski

variable {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
include hb hb1

theorem wOf_b : wOf b b = slitA b := by
  have hd := one_sub_slitA_mul_pos hb hb1 hb1
  unfold wOf
  rw [div_eq_iff hd.ne']
  have := two_slitA hb hb1
  linear_combination -this

theorem wOf_one : wOf b 1 = 1 := by
  have := slitA_lt_one hb hb1
  unfold wOf
  rw [mul_one, div_self (by linarith)]

theorem xOf_b : xOf b b = bigA b := by
  unfold xOf bigA; rw [wOf_b hb hb1]

theorem xOf_one : xOf b 1 = 2 := by
  unfold xOf; rw [wOf_one hb hb1]; norm_num

theorem wOf_pos_Icc {z : ℝ} (hz : z ∈ Icc b 1) : 0 < wOf b z := by
  have ha := slitA_pos hb
  have hab := slitA_lt hb hb1
  have ha1 := slitA_lt_one hb hb1
  unfold wOf
  apply div_pos (by linarith [hz.1])
  nlinarith [hz.2]

theorem continuousOn_xOf_Icc : ContinuousOn (xOf b) (Icc b 1) := by
  have ha1 := slitA_lt_one hb hb1
  have ha := slitA_pos hb
  have hw : ContinuousOn (wOf b) (Icc b 1) := by
    unfold wOf
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz; nlinarith [hz.2]
  unfold xOf
  exact hw.add (hw.inv₀ fun z hz => (wOf_pos_Icc hb hb1 hz).ne')

theorem xOf_mem_Icc {z : ℝ} (hz : z ∈ Icc b 1) : xOf b z ∈ Icc 2 (bigA b) := by
  have hA := two_lt_bigA hb hb1
  rcases eq_or_lt_of_le hz.1 with h | h
  · rw [← h, xOf_b hb hb1]; exact ⟨hA.le, le_refl _⟩
  rcases eq_or_lt_of_le hz.2 with h' | h'
  · rw [h', xOf_one hb hb1]; exact ⟨le_refl _, hA.le⟩
  have := xOf_mem hb hb1 ⟨h, h'⟩
  exact ⟨this.1.le, this.2.le⟩

/-- The derivative of the Joukowski coordinate. -/
noncomputable def xOfDeriv (b z : ℝ) : ℝ :=
  (1 - ((wOf b z)⁻¹) ^ 2) * ((1 - slitA b ^ 2) / (1 - slitA b * z) ^ 2)

theorem hasDerivAt_xOf {z : ℝ} (hz : z ∈ Ioo b 1) : HasDerivAt (xOf b) (xOfDeriv b z) z := by
  have ha1 := slitA_lt_one hb hb1
  have ha := slitA_pos hb
  have hd : 1 - slitA b * z ≠ 0 := (one_sub_slitA_mul_pos hb hb1 hz.2).ne'
  have hw : HasDerivAt (wOf b) ((1 - slitA b ^ 2) / (1 - slitA b * z) ^ 2) z := by
    have h1 : HasDerivAt (fun z => z - slitA b) 1 z := (hasDerivAt_id z).sub_const _
    have h2 : HasDerivAt (fun z => 1 - slitA b * z) (-slitA b) z := by
      simpa using ((hasDerivAt_id z).const_mul (slitA b)).const_sub 1
    have := h1.fun_div h2 hd
    have e : wOf b = fun y => (y - slitA b) / (1 - slitA b * y) := rfl
    rw [e]
    convert this using 1
    field_simp; ring
  have hw0 : wOf b z ≠ 0 := (wOf_pos_Icc hb hb1 ⟨hz.1.le, hz.2.le⟩).ne'
  have := hw.add (hw.inv hw0)
  have e2 : xOf b = wOf b + (wOf b)⁻¹ := by funext y; rfl
  rw [e2]
  unfold xOfDeriv
  convert this using 1
  field_simp
  ring

/-- The key algebraic identity `x'(z)² / ((x²-4)(A²-x²)) = b / (4 z (z - b)(1/b - z))`. -/
theorem xOfDeriv_sq_div {z : ℝ} (hz : z ∈ Ioo b 1) :
    xOfDeriv b z ^ 2 / ((xOf b z ^ 2 - 4) * (bigA b ^ 2 - xOf b z ^ 2)) =
      b / (4 * z * (z - b) * (1 / b - z)) := by
  have ha1 := slitA_lt_one hb hb1
  have ha := slitA_pos hb
  have hab := slitA_lt hb hb1
  have h2 := two_slitA hb hb1
  have hz0 : 0 < z := hb.trans hz.1
  have hd : 0 < 1 - slitA b * z := one_sub_slitA_mul_pos hb hb1 hz.2
  have hzb : 0 < z - b := by linarith [hz.1]
  have hbz : 0 < 1 / b - z := by
    rw [sub_pos, lt_div_iff₀ hb]; nlinarith [hz.2]
  obtain ⟨hx1, hx2⟩ := xOf_mem hb hb1 hz
  have hP1 : 0 < xOf b z ^ 2 - 4 := by nlinarith
  have hP2 : 0 < bigA b ^ 2 - xOf b z ^ 2 := by nlinarith
  rw [div_eq_div_iff (by positivity) (by positivity)]
  obtain ⟨a, ha_def⟩ : ∃ a, a = slitA b := ⟨_, rfl⟩
  have hbA : b = 2 * a / (1 + a ^ 2) := by
    rw [eq_div_iff (by positivity), ha_def]; linarith
  unfold xOfDeriv xOf bigA wOf
  rw [← ha_def] at hd ⊢
  rw [← ha_def] at ha hab
  have hza : z - a ≠ 0 := by linarith [hz.1]
  have key := alg_core a z hz0.ne' hd.ne' hza ha.ne' (by positivity)
  rw [← hbA] at key
  linear_combination key

end joukowski

theorem ellipticDensity_sq {A x : ℝ} (hx : 0 < (x ^ 2 - 4) * (A ^ 2 - x ^ 2)) :
    ellipticDensity A x ^ 2 = 1 / ((x ^ 2 - 4) * (A ^ 2 - x ^ 2)) := by
  unfold ellipticDensity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]


theorem hasDerivAt_ellF {A x : ℝ} (hA : 2 < A) (hx : x ∈ Ioo 2 A) :
    HasDerivAt (ellF A) (-ellipticDensity A x) x := by
  have hint := ellipticDensity_intervalIntegrable_sub hA ⟨hx.1.le, hx.2.le⟩ ⟨hA.le, le_refl A⟩
  have hpos : 0 < (x ^ 2 - 4) * (A ^ 2 - x ^ 2) := by
    apply mul_pos <;> nlinarith [hx.1, hx.2]
  have hcont : ContinuousAt (ellipticDensity A) x := by
    unfold ellipticDensity
    exact (by fun_prop : ContinuousAt (fun t : ℝ => (t ^ 2 - 4) * (A ^ 2 - t ^ 2)) x).rpow_const
      (Or.inl hpos.ne')
  have hmeas : StronglyMeasurableAtFilter (ellipticDensity A) (𝓝 x) :=
    (measurable_ellipticDensity A).stronglyMeasurable.stronglyMeasurableAtFilter
  exact intervalIntegral.integral_hasDerivAt_left hint hmeas hcont


theorem sq_aux (ρ2 xd2 frd2 P z b B' k : ℝ) (hP : 0 < P) (e1 : ρ2 = 1 / P)
    (e2 : xd2 / P = b / (4 * z * (z - b) * (B' - z))) (e3 : frd2 = 4 / k * z * (z - B') * (z - b))
    (hz0 : z ≠ 0) (hzb : z - b ≠ 0) (hzB : B' - z ≠ 0) (hk : k ≠ 0) :
    ρ2 * xd2 * frd2 = -b / k := by
  rw [div_eq_iff hP.ne'] at e2
  rw [e1, e2, e3]
  field_simp
  ring

section ftc

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

/-- The real derivative of `s ↦ F(s)`. -/
noncomputable def Frd (s : ℝ) : ℝ :=
  kap hℓ * ((rectPair ℓ hℓ).derivWeierstrassP ((s : ℂ) - shiftC ℓ)).re

theorem hasDerivAt_Fr' (s : ℝ) : HasDerivAt (Fr hℓ) (Frd hℓ s) s := by
  have := hasDerivAt_Fr hℓ s
  convert this using 1
  unfold Frd
  simp [Complex.mul_re]

/-- **Cubic differential equation on the real axis:** `F'² = (4/κ) F (F - 1/b)(F - b)`. -/
theorem Frd_sq (s : ℝ) :
    Frd hℓ s ^ 2 = 4 / kap hℓ * Fr hℓ s * (Fr hℓ s - kap hℓ * (E₂ hℓ - E₁ hℓ)) * (Fr hℓ s - bOf hℓ) := by
  set L := rectPair ℓ hℓ
  set v := (s : ℂ) - shiftC ℓ with hvdef
  have hv := real_notMem hℓ s
  have hdim : (L.derivWeierstrassP v).im = 0 := by
    apply im_derivWeierstrassP_eq_zero_of_conj hℓ
    have : (starRingEnd ℂ) v - v = L.ω₂ := by
      rw [hvdef, rectPair_ω₂]; apply Complex.ext <;> simp [shiftC]; ring
    rw [this]; exact L.ω₂_mem_lattice
  have hk := kap_neg hℓ
  have hk0 : kap hℓ ≠ 0 := hk.ne
  -- `℘ v = F/κ + e₁`
  have hp : L.weierstrassP v = ((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) := by
    have h := Fmap_real hℓ s
    unfold Fmap at h
    rw [e₁_eq hℓ] at h
    have hk' : (kap hℓ : ℂ) ≠ 0 := kap_ne hℓ
    push_cast
    field_simp
    linear_combination h
  have hfac := derivWeierstrassP_sq_factor L hv
  rw [hp, e₁_eq hℓ, e₂_eq hℓ, e₃_eq hℓ] at hfac
  have hre := congrArg Complex.re hfac
  have hlhs : (L.derivWeierstrassP v ^ 2).re = (L.derivWeierstrassP v).re ^ 2 := by
    simp [pow_two, Complex.mul_re, hdim]
  have hrhs : (4 * (((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) - (E₁ hℓ : ℂ)) *
      (((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) - (E₂ hℓ : ℂ)) *
      (((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) - (E₃ hℓ : ℂ))).re =
      4 * ((Fr hℓ s / kap hℓ) * (Fr hℓ s / kap hℓ + E₁ hℓ - E₂ hℓ) *
        (Fr hℓ s / kap hℓ + E₁ hℓ - E₃ hℓ)) := by
    rw [show (4 * (((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) - (E₁ hℓ : ℂ)) *
      (((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) - (E₂ hℓ : ℂ)) *
      (((Fr hℓ s / kap hℓ + E₁ hℓ : ℝ) : ℂ) - (E₃ hℓ : ℂ))) =
      ((4 * ((Fr hℓ s / kap hℓ) * (Fr hℓ s / kap hℓ + E₁ hℓ - E₂ hℓ) *
        (Fr hℓ s / kap hℓ + E₁ hℓ - E₃ hℓ)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  unfold Frd bOf
  rw [mul_pow, hre]
  field_simp
  ring

/-- **Identification of the annular coordinate with `hSlit`:** `hSlit b (F(s)) = 1 + s/ℓ` for `-ℓ < s < 0`. -/
theorem hSlit_Fr {s : ℝ} (hs : s ∈ Ioo (-ℓ) 0) : hSlit (bOf hℓ) (Fr hℓ s) = 1 + s / ℓ := by
  have hb : 0 < bOf hℓ := bOf_pos hℓ
  have hb1 : bOf hℓ < 1 := bOf_lt_one hℓ
  have hA : 2 < bigA (bOf hℓ) := two_lt_bigA hb hb1
  set B' := kap hℓ * (E₂ hℓ - E₁ hℓ) with hB'
  have hbB : (bOf hℓ) * B' = 1 := bOf_mul hℓ
  have hk := kap_neg hℓ
  set H : ℝ → ℝ := fun s => ellF (bigA (bOf hℓ)) (xOf (bOf hℓ) (Fr hℓ s)) with hH
  have hFrIcc : ∀ t ∈ Icc (-ℓ) 0, Fr hℓ t ∈ Icc (bOf hℓ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, Fr_neg_ell]; exact ⟨le_refl _, hb1.le⟩
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', Fr_zero]; exact ⟨hb1.le, le_refl _⟩
    have := Fr_mem_Ioo' hℓ ⟨h, h'⟩
    exact ⟨this.1.le, this.2.le⟩
  have hHc : ContinuousOn H (Icc (-ℓ) 0) := by
    apply (continuousOn_ellF hA).comp ((continuousOn_xOf_Icc hb hb1).comp
      (continuous_Fr hℓ).continuousOn hFrIcc)
    intro t ht; exact xOf_mem_Icc hb hb1 (hFrIcc t ht)
  set H' : ℝ → ℝ := fun s => -ellipticDensity (bigA (bOf hℓ)) (xOf (bOf hℓ) (Fr hℓ s)) * xOfDeriv (bOf hℓ) (Fr hℓ s) * Frd hℓ s
    with hH'def
  have hH' : ∀ t ∈ Ioo (-ℓ) 0, HasDerivAt H (H' t) t := by
    intro t ht
    have hz := Fr_mem_Ioo' hℓ ht
    have hx := xOf_mem hb hb1 hz
    have h1 := hasDerivAt_ellF hA hx
    have h2 := hasDerivAt_xOf hb hb1 hz
    have h3 := hasDerivAt_Fr' hℓ t
    have := h1.comp t (h2.comp t h3)
    refine this.congr_deriv ?_
    simp only [hH'def]
    ring
  have hsq : ∀ t ∈ Ioo (-ℓ) 0, H' t ^ 2 = -(bOf hℓ) / kap hℓ := by
    intro t ht
    have hz := Fr_mem_Ioo' hℓ ht
    obtain ⟨hx1, hx2⟩ := xOf_mem hb hb1 hz
    have hP : 0 < (xOf (bOf hℓ) (Fr hℓ t) ^ 2 - 4) * (bigA (bOf hℓ) ^ 2 - xOf (bOf hℓ) (Fr hℓ t) ^ 2) := by
      apply mul_pos <;> nlinarith
    have e1 := ellipticDensity_sq hP
    have e2 := xOfDeriv_sq_div hb hb1 hz
    have e3 := Frd_sq hℓ t
    have hz0 : 0 < Fr hℓ t := hb.trans hz.1
    have h1b : 1 / (bOf hℓ) = B' := by field_simp; linarith
    have hzB : B' - Fr hℓ t ≠ 0 := by
      have : Fr hℓ t < B' := by rw [← h1b, lt_div_iff₀ hb]; nlinarith [hz.2]
      linarith
    rw [h1b] at e2
    have : H' t ^ 2 = ellipticDensity (bigA (bOf hℓ)) (xOf (bOf hℓ) (Fr hℓ t)) ^ 2 * xOfDeriv (bOf hℓ) (Fr hℓ t) ^ 2 *
        Frd hℓ t ^ 2 := by
      simp only [hH'def]; ring
    rw [this]
    exact sq_aux _ _ _ _ _ _ _ _ hP e1 e2 e3 hz0.ne' (by linarith [hz.1]) hzB hk.ne
  have hne : ∀ t ∈ Ioo (-ℓ) 0, H' t ≠ 0 := by
    intro t ht h0
    have := hsq t ht
    rw [h0] at this
    have : (0 : ℝ) < -(bOf hℓ) / kap hℓ := by
      apply div_pos_of_neg_of_neg (by linarith) hk
    linarith [sq_nonneg (0 : ℝ)]
  -- endpoint values
  have hHm : H (-ℓ) = 0 := by
    simp only [hH, Fr_neg_ell, xOf_b hb hb1, ellF_self]
  have hH0 : H 0 = ellF (bigA (bOf hℓ)) 2 := by
    simp only [hH, Fr_zero, xOf_one hb hb1]
  have hK := ellF_two_pos hA
  -- the derivative has constant sign, and it is positive
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (-ℓ) 0)
    (fun t ht => (hH' t ht).hasDerivWithinAt) hne with hneg | hpos
  · exfalso
    obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope H H' (by linarith) hHc hH'
    rw [hHm, hH0] at hcval
    have := hneg c hc
    rw [hcval] at this
    have : 0 < (ellF (bigA (bOf hℓ)) 2 - 0) / (0 - -ℓ) := div_pos (by linarith) (by linarith)
    linarith
  -- all values of `H'` coincide
  obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope H H' (by linarith) hHc hH'
  rw [hHm, hH0] at hcval
  have hconst : ∀ t ∈ Ioo (-ℓ) 0, H' t = H' c := by
    intro t ht
    have h1 := hsq t ht
    have h2 := hsq c hc
    have := hpos t ht
    have := hpos c hc
    nlinarith [sq_nonneg (H' t - H' c), sq_nonneg (H' t + H' c)]
  -- mean value theorem on `[-ℓ, s]`
  obtain ⟨c', hc', hc'val⟩ := exists_hasDerivAt_eq_slope H H' hs.1
    (hHc.mono (Icc_subset_Icc_right hs.2.le))
    (fun t ht => hH' t ⟨ht.1, ht.2.trans hs.2⟩)
  rw [hHm, hconst c' ⟨hc'.1, hc'.2.trans hs.2⟩, hcval] at hc'val
  have hsℓ : 0 < s - -ℓ := by linarith [hs.1]
  have hHs : H s = ellF (bigA (bOf hℓ)) 2 * (s + ℓ) / ℓ := by
    rw [div_eq_div_iff (by linarith) (by linarith)] at hc'val
    rw [eq_div_iff hℓ.ne']
    linarith
  rw [hSlit_eq]
  change H s / ellF (bigA (bOf hℓ)) 2 = 1 + s / ℓ
  rw [hHs]
  field_simp
  ring

end ftc

end Paper1Revision36
