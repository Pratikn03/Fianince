import Mathlib

/-!
# Last sentence of thm:mf_clarke_char: `ḡ|u|` is the pointwise least locking fee

* `least_locking_fee` — a convex fee with `τ 0 = 0` whose kink contains `[-ḡ, ḡ]` satisfies
  `ḡ|u| ≤ τ u` for every `u`.
* `add_on_form` — if its one-sided slopes at zero are exactly `±ḡ`, then `τ = ḡ|·| + τ_add` with
  `τ_add ≥ 0` convex and `τ_add'(0) = 0`.
-/

open Set Filter Topology

namespace V77LeastKink

variable {τ : ℝ → ℝ} {g : ℝ}

lemma right_line (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {u : ℝ} (hu : 0 < u) :
    derivWithin τ (Ioi 0) 0 * u ≤ τ u := by
  have h := hτ.rightDeriv_le_slope_of_mem_interior (x := 0) (y := u) (by simp) (mem_univ _) hu
  rw [slope_def_field, h0, sub_zero, sub_zero, le_div_iff₀ hu] at h
  exact h

lemma left_line (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {u : ℝ} (hu : u < 0) :
    derivWithin τ (Iio 0) 0 * u ≤ τ u := by
  have h := hτ.slope_le_leftDeriv_of_mem_interior (x := u) (y := 0) (mem_univ _) (by simp) hu
  rw [slope_def_field, h0, zero_sub, zero_sub, neg_div_neg_eq, div_le_iff_of_neg hu] at h
  exact h

/-- Every convex fee that satisfies the locking condition lies above `ḡ|u|`. -/
theorem least_locking_fee (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hg : 0 ≤ g)
    (hkink : Icc (-g) g ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0)) (u : ℝ) :
    g * |u| ≤ τ u := by
  have h1 := (hkink (right_mem_Icc.2 (by linarith))).2
  have h2 := (hkink (left_mem_Icc.2 (by linarith))).1
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [abs_of_neg hu]; nlinarith [left_line hτ h0 hu]
  · simp [h0]
  · rw [abs_of_pos hu]; nlinarith [right_line hτ h0 hu]

/-- A locking fee with slopes exactly `±ḡ` at zero is `ḡ|u|` plus a nonnegative convex add-on with
zero derivative at zero. -/
theorem add_on_form (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hg : 0 ≤ g)
    (hr : derivWithin τ (Ioi 0) 0 = g) (hl : derivWithin τ (Iio 0) 0 = -g) :
    ∃ σ : ℝ → ℝ, (∀ u, τ u = g * |u| + σ u) ∧ (∀ u, 0 ≤ σ u) ∧ ConvexOn ℝ univ σ ∧
      HasDerivAt σ 0 0 := by
  have hnn : ∀ u, 0 ≤ τ u - g * |u| := fun u =>
    sub_nonneg.2 (least_locking_fee hτ h0 hg (by rw [hr, hl]) u)
  have hs0 : τ 0 - g * |0| = 0 := by simp [h0]
  -- convex along any segment on one side of zero, and on segments through zero
  have ray : ∀ (y t : ℝ), 0 ≤ t → t ≤ 1 → τ (t * y) - g * |t * y| ≤ t * (τ y - g * |y|) := by
    intro y t ht0 ht1
    have := hτ.2 (mem_univ y) (mem_univ 0) ht0 (sub_nonneg.2 ht1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, h0] at this
    rw [abs_mul, abs_of_nonneg ht0]; linarith
  refine ⟨fun u => τ u - g * |u|, fun u => by ring, hnn, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hc := hτ.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hc
    -- crossing case: reduce to one endpoint
    have cross : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → x < 0 → 0 < y →
        τ (a * x + b * y) - g * |a * x + b * y| ≤
          a * (τ x - g * |x|) + b * (τ y - g * |y|) := by
      intro x y a b ha hb hab hx hy
      rcases le_total 0 (a * x + b * y) with hz | hz
      · have ht0 : 0 ≤ (a * x + b * y) / y := div_nonneg hz hy.le
        have htb : (a * x + b * y) / y ≤ b := by
          rw [div_le_iff₀ hy]; nlinarith
        have h := ray y _ ht0 (htb.trans (by linarith))
        rw [div_mul_cancel₀ _ hy.ne'] at h
        have := mul_le_mul_of_nonneg_right htb (hnn y)
        have := mul_nonneg ha (hnn x)
        linarith
      · have ht0 : 0 ≤ (a * x + b * y) / x := div_nonneg_of_nonpos hz hx.le
        have htb : (a * x + b * y) / x ≤ a := by
          rw [div_le_iff_of_neg hx]; nlinarith
        have h := ray x _ ht0 (htb.trans (by linarith))
        rw [div_mul_cancel₀ _ hx.ne] at h
        have := mul_le_mul_of_nonneg_right htb (hnn x)
        have := mul_nonneg hb (hnn y)
        linarith
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by positivity)]; linarith
    · rcases hx.eq_or_lt with rfl | hx
      · have h := ray y b hb (by linarith)
        rw [mul_zero, zero_add, hs0]; linarith
      · have h := cross y x b a hb ha (by linarith) hy hx
        rw [add_comm (a * x)]; linarith
    · rcases hy.eq_or_lt with rfl | hy
      · have h := ray x a ha (by linarith)
        rw [mul_zero, add_zero, hs0]; linarith
      · exact cross x y a b ha hb hab hx hy
    · have hz : a * x + b * y ≤ 0 := by
        nlinarith [mul_nonneg ha (neg_nonneg.2 hx.le), mul_nonneg hb (neg_nonneg.2 hy.le)]
      rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonpos hz]; linarith
  · have h1 : HasDerivWithinAt τ g (Ioi 0) 0 := by
      rw [← hr]; exact hτ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    have h2 : HasDerivWithinAt τ (-g) (Iio 0) 0 := by
      rw [← hl]; exact hτ.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
    have r : HasDerivWithinAt (fun u => τ u - g * |u|) 0 (Ioi 0) 0 := by
      have := h1.sub ((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_mul g)
      rw [mul_one, sub_self] at this
      exact this.congr (fun u hu => by rw [Pi.sub_apply, abs_of_pos hu]; rfl) (by simp)
    have l : HasDerivWithinAt (fun u => τ u - g * |u|) 0 (Iio 0) 0 := by
      have := h2.sub ((hasDerivWithinAt_id (0 : ℝ) (Iio 0)).const_mul (-g))
      rw [mul_one, sub_self] at this
      exact this.congr (fun u hu => by
        rw [Pi.sub_apply, abs_of_neg hu]; simp) (by simp)
    have := (hasDerivWithinAt_Iio_iff_Iic.1 l).union (hasDerivWithinAt_Ioi_iff_Ici.1 r)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

end V77LeastKink
