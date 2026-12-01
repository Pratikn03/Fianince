import Mathlib
import PublicationRevision36c

/-!
# Paper 1, Revision 36d: the rectangular lattice `4ℓℤ + 2πiℤ`

For `ℓ > 0` let `L = rectPair ℓ` be the period pair `(4ℓ, 2πi)`. This file proves:

* the description of lattice points (`re = 4ℓm`, `im = 2πn`);
* conjugation symmetry `℘(z̄) = conj ℘(z)` and `℘'(z̄) = conj ℘'(z)`;
* `℘` is real on the lines `Im = kπ` and `Re = 2kℓ`;
* the half-period values are real and ordered: `e₂ < e₃ < e₁`.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair

/-- The rectangular period pair `(4ℓ, 2πi)`. -/
noncomputable def rectPair (ℓ : ℝ) (hℓ : 0 < ℓ) : PeriodPair where
  ω₁ := (4 * ℓ : ℝ)
  ω₂ := (2 * Real.pi : ℝ) * I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im] at hre him
    have hp := Real.pi_pos
    constructor
    · nlinarith
    · nlinarith

section rect

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem rectPair_ω₁ : (rectPair ℓ hℓ).ω₁ = ((4 * ℓ : ℝ) : ℂ) := rfl
theorem rectPair_ω₂ : (rectPair ℓ hℓ).ω₂ = ((2 * Real.pi : ℝ) : ℂ) * I := rfl

theorem mem_rect_iff {x : ℂ} :
    x ∈ (rectPair ℓ hℓ).lattice ↔ ∃ m n : ℤ, x.re = 4 * ℓ * m ∧ x.im = 2 * Real.pi * n := by
  rw [PeriodPair.mem_lattice, rectPair_ω₁, rectPair_ω₂]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp; ring, by simp; ring⟩
  · rintro ⟨m, n, h1, h2⟩
    refine ⟨m, n, ?_⟩
    apply Complex.ext <;> simp [h1, h2] <;> ring

theorem re_mem_rect {x : ℂ} (hx : x ∈ (rectPair ℓ hℓ).lattice) : ∃ m : ℤ, x.re = 4 * ℓ * m := by
  obtain ⟨m, n, h1, _⟩ := (mem_rect_iff hℓ).1 hx
  exact ⟨m, h1⟩

/-- A point whose real part lies strictly between two consecutive multiples of `4ℓ` is not a lattice point. -/
theorem notMem_rect_of_re {x : ℂ} {k : ℤ} (h1 : 4 * ℓ * k < x.re) (h2 : x.re < 4 * ℓ * (k + 1)) :
    x ∉ (rectPair ℓ hℓ).lattice := by
  intro hx
  obtain ⟨m, hm⟩ := re_mem_rect hℓ hx
  rw [hm] at h1 h2
  have a : (k : ℝ) < m := by nlinarith
  have b : (m : ℝ) < k + 1 := by nlinarith
  have a' : k < m := by exact_mod_cast a
  have b' : m < k + 1 := by exact_mod_cast b
  omega

theorem conj_mem_rect {x : ℂ} (hx : x ∈ (rectPair ℓ hℓ).lattice) :
    (starRingEnd ℂ) x ∈ (rectPair ℓ hℓ).lattice := by
  obtain ⟨m, n, h1, h2⟩ := (mem_rect_iff hℓ).1 hx
  exact (mem_rect_iff hℓ).2 ⟨m, -n, by simp [h1], by simp [h2]⟩

/-- Complex conjugation as a permutation of the lattice. -/
noncomputable def conjEquiv : (rectPair ℓ hℓ).lattice ≃ (rectPair ℓ hℓ).lattice where
  toFun l := ⟨(starRingEnd ℂ) l, conj_mem_rect hℓ l.2⟩
  invFun l := ⟨(starRingEnd ℂ) l, conj_mem_rect hℓ l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

theorem weierstrassP_conj (z : ℂ) :
    (rectPair ℓ hℓ).weierstrassP ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((rectPair ℓ hℓ).weierstrassP z) := by
  simp only [PeriodPair.weierstrassP]
  rw [Complex.conj_tsum, ← (conjEquiv hℓ).tsum_eq]
  congr with l
  simp [conjEquiv, map_sub, map_pow]

theorem derivWeierstrassP_conj (z : ℂ) :
    (rectPair ℓ hℓ).derivWeierstrassP ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((rectPair ℓ hℓ).derivWeierstrassP z) := by
  simp only [PeriodPair.derivWeierstrassP]
  rw [map_neg, Complex.conj_tsum, ← (conjEquiv hℓ).tsum_eq]
  congr with l
  simp [conjEquiv, map_sub, map_div₀, map_pow, map_ofNat]

/-- `℘` is real at every point whose conjugate is congruent to it or to its negative. -/
theorem im_weierstrassP_eq_zero {z : ℂ}
    (h : (starRingEnd ℂ) z - z ∈ (rectPair ℓ hℓ).lattice ∨
      (starRingEnd ℂ) z + z ∈ (rectPair ℓ hℓ).lattice) :
    ((rectPair ℓ hℓ).weierstrassP z).im = 0 := by
  set L := rectPair ℓ hℓ
  have key : (starRingEnd ℂ) (L.weierstrassP z) = L.weierstrassP z := by
    rw [← weierstrassP_conj hℓ]
    rcases h with h | h
    · have := L.weierstrassP_add_coe z ⟨_, h⟩
      simp only at this
      rw [← this]; congr 1; ring
    · have := L.weierstrassP_add_coe (-z) ⟨_, h⟩
      simp only [L.weierstrassP_neg] at this
      rw [← this]; congr 1; ring
  have := congrArg Complex.im key
  simp at this
  linarith

theorem im_derivWeierstrassP_eq_zero_of_conj {z : ℂ}
    (h : (starRingEnd ℂ) z - z ∈ (rectPair ℓ hℓ).lattice) :
    ((rectPair ℓ hℓ).derivWeierstrassP z).im = 0 := by
  set L := rectPair ℓ hℓ
  have key : (starRingEnd ℂ) (L.derivWeierstrassP z) = L.derivWeierstrassP z := by
    rw [← derivWeierstrassP_conj hℓ]
    have := L.derivWeierstrassP_add_coe z ⟨_, h⟩
    simp only at this
    rw [← this]; congr 1; ring
  have := congrArg Complex.im key
  simp at this
  linarith

end rect

section order

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem notMem_rect_of_im {x : ℂ} {k : ℤ} (h1 : 2 * Real.pi * k < x.im)
    (h2 : x.im < 2 * Real.pi * (k + 1)) : x ∉ (rectPair ℓ hℓ).lattice := by
  intro hx
  obtain ⟨m, n, _, hn⟩ := (mem_rect_iff hℓ).1 hx
  rw [hn] at h1 h2
  have hp := Real.pi_pos
  have a : (k : ℝ) < n := by nlinarith
  have b : (n : ℝ) < k + 1 := by nlinarith
  have a' : k < n := by exact_mod_cast a
  have b' : n < k + 1 := by exact_mod_cast b
  omega

theorem hp₁_rect : hp₁ (rectPair ℓ hℓ) = ((2 * ℓ : ℝ) : ℂ) := by
  simp [hp₁, rectPair_ω₁]; ring
theorem hp₂_rect : hp₂ (rectPair ℓ hℓ) = (Real.pi : ℂ) * I := by
  simp [hp₂, rectPair_ω₂]; ring
theorem hp₃_rect : hp₃ (rectPair ℓ hℓ) = ((2 * ℓ : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
  simp [hp₃, rectPair_ω₁, rectPair_ω₂]; ring

theorem e₁_im : (e₁ (rectPair ℓ hℓ)).im = 0 := by
  apply im_weierstrassP_eq_zero hℓ; left
  rw [hp₁_rect hℓ, Complex.conj_ofReal, sub_self]; exact zero_mem _
theorem e₂_im : (e₂ (rectPair ℓ hℓ)).im = 0 := by
  apply im_weierstrassP_eq_zero hℓ; right
  rw [hp₂_rect hℓ]; simp
theorem e₃_im : (e₃ (rectPair ℓ hℓ)).im = 0 := by
  apply im_weierstrassP_eq_zero hℓ; left
  rw [hp₃_rect hℓ]
  have : (starRingEnd ℂ) (((2 * ℓ : ℝ) : ℂ) + (Real.pi : ℂ) * I) - (((2 * ℓ : ℝ) : ℂ) + (Real.pi : ℂ) * I)
      = -(rectPair ℓ hℓ).ω₂ := by
    rw [rectPair_ω₂, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [this]; exact neg_mem (rectPair ℓ hℓ).ω₂_mem_lattice

/-- The decomposition `℘ z = E(z) + 1/z²` with `E` continuous at `0` and `E 0 = 0`. -/
theorem weierstrassP_eq_except_add (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero] at this
  rw [← this]

theorem small_except (L : PeriodPair) : ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ‖L.weierstrassPExcept 0 z‖ < 1 := by
  have hc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc 1 one_pos
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have := h (x := z) (by simpa using hz)
  simpa [L.weierstrassPExcept_zero] using this

/-- Values of `℘` on a real interval avoiding the lattice are real. -/
theorem weierstrassP_real_axis (x : ℝ) :
    (rectPair ℓ hℓ).weierstrassP (x : ℂ) = (((rectPair ℓ hℓ).weierstrassP (x : ℂ)).re : ℂ) := by
  apply Complex.ext; · simp
  simp only [Complex.ofReal_im]
  apply im_weierstrassP_eq_zero hℓ; left
  rw [Complex.conj_ofReal, sub_self]; exact zero_mem _

theorem weierstrassP_imag_axis (y : ℝ) :
    (rectPair ℓ hℓ).weierstrassP ((y : ℂ) * I) =
      (((rectPair ℓ hℓ).weierstrassP ((y : ℂ) * I)).re : ℂ) := by
  apply Complex.ext; · simp
  simp only [Complex.ofReal_im]
  apply im_weierstrassP_eq_zero hℓ; right
  simp

/-- Critical points of `℘` are half periods. -/
theorem half_of_deriv_eq_zero (L : PeriodPair) {v : ℂ} (hv : v ∉ L.lattice)
    (h : L.derivWeierstrassP v = 0) :
    (v - hp₁ L ∈ L.lattice ∨ v + hp₁ L ∈ L.lattice) ∨ (v - hp₂ L ∈ L.lattice ∨ v + hp₂ L ∈ L.lattice) ∨
      (v - hp₃ L ∈ L.lattice ∨ v + hp₃ L ∈ L.lattice) := by
  have := derivWeierstrassP_sq_factor L hv
  rw [h] at this
  have h0 : (L.weierstrassP v - e₁ L) * (L.weierstrassP v - e₂ L) * (L.weierstrassP v - e₃ L) = 0 := by
    linear_combination -this / 4
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl (eq_or_neg_of_weierstrassP_eq L hv (hp₁_notMem L) (sub_eq_zero.1 h0))
    · exact Or.inr (Or.inl (eq_or_neg_of_weierstrassP_eq L hv (hp₂_notMem L) (sub_eq_zero.1 h0)))
  · exact Or.inr (Or.inr (eq_or_neg_of_weierstrassP_eq L hv (hp₃_notMem L) (sub_eq_zero.1 h0)))

/-- Real-axis product inequality: for `t > e₁` the cubic is positive. -/
theorem cubic_pos_above (t : ℝ) (ht : (e₁ (rectPair ℓ hℓ)).re < t) :
    0 < (t - (e₁ (rectPair ℓ hℓ)).re) * (t - (e₂ (rectPair ℓ hℓ)).re) * (t - (e₃ (rectPair ℓ hℓ)).re) := by
  set L := rectPair ℓ hℓ
  -- a small real point where `℘ > t`
  obtain ⟨δ, hδ, hE⟩ := small_except L
  set x₀ : ℝ := min (min (δ / 2) ℓ) (1 / Real.sqrt (|t| + 2)) with hx₀
  have hsq : 0 < Real.sqrt (|t| + 2) := Real.sqrt_pos.2 (by positivity)
  have hx₀pos : 0 < x₀ := lt_min (lt_min (by linarith) hℓ) (by positivity)
  have hx₀ℓ : x₀ ≤ ℓ := (min_le_left _ _).trans (min_le_right _ _)
  have hx₀δ : x₀ < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hx₀s : x₀ ≤ 1 / Real.sqrt (|t| + 2) := min_le_right _ _
  have hnot : ∀ x : ℝ, 0 < x → x < 4 * ℓ → (x : ℂ) ∉ L.lattice := fun x h1 h2 =>
    notMem_rect_of_re hℓ (k := 0) (by simpa using h1) (by simpa using h2)
  have hcont : ContinuousOn (fun x : ℝ => (L.weierstrassP (x : ℂ)).re) (Icc x₀ (2 * ℓ)) := by
    intro x hx
    have hx0 : (x : ℂ) ∉ L.lattice := hnot x (by linarith [hx.1]) (by linarith [hx.2])
    exact (Complex.continuous_re.continuousAt.comp ((analyticAt_weierstrassP L hx0).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hbig : t < (L.weierstrassP (x₀ : ℂ)).re := by
    rw [weierstrassP_eq_except_add L]
    have h1 : ‖L.weierstrassPExcept 0 (x₀ : ℂ)‖ < 1 := hE _ (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀pos]; exact hx₀δ)
    have h2 : -1 < (L.weierstrassPExcept 0 (x₀ : ℂ)).re := by
      have := Complex.abs_re_le_norm (L.weierstrassPExcept 0 (x₀ : ℂ))
      have := neg_abs_le (L.weierstrassPExcept 0 (x₀ : ℂ)).re
      linarith
    have h3 : (1 / (x₀ : ℂ) ^ 2).re = 1 / x₀ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have h4 : |t| + 2 ≤ 1 / x₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : x₀ ^ 2 ≤ (1 / Real.sqrt (|t| + 2)) ^ 2 := pow_le_pow_left₀ hx₀pos.le hx₀s 2
      rw [div_pow, Real.sq_sqrt (by positivity), one_pow] at this
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [Complex.add_re, h3]
    linarith [le_abs_self t]
  have hend : (L.weierstrassP ((2 * ℓ : ℝ) : ℂ)).re = (e₁ L).re := by
    rw [← hp₁_rect hℓ]; rfl
  have hivt := intermediate_value_Icc' (show x₀ ≤ 2 * ℓ by linarith) hcont
  obtain ⟨x, hx, hxt⟩ := hivt ⟨by rw [hend]; exact ht.le, hbig.le⟩
  have hx2 : x < 2 * ℓ := by
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h] at hxt; simp only at hxt; rw [hend] at hxt; linarith
    · exact h
  have hxpos : 0 < x := by linarith [hx.1]
  have hxL : (x : ℂ) ∉ L.lattice := hnot x hxpos (by linarith)
  have hval : L.weierstrassP (x : ℂ) = (t : ℂ) := by
    rw [weierstrassP_real_axis hℓ x]; simp only at hxt; rw [hxt]
  -- the derivative is real and nonzero
  have hdre : (L.derivWeierstrassP (x : ℂ)).im = 0 := by
    apply im_derivWeierstrassP_eq_zero_of_conj hℓ
    rw [Complex.conj_ofReal, sub_self]; exact zero_mem _
  have hdne : L.derivWeierstrassP (x : ℂ) ≠ 0 := by
    intro h0
    rcases half_of_deriv_eq_zero L hxL h0 with (h | h) | (h | h) | (h | h)
    all_goals first
      | (rw [hp₁_rect hℓ] at h
         first
          | exact notMem_rect_of_re hℓ (k := -1) (by simp; linarith) (by simp; linarith) h
          | exact notMem_rect_of_re hℓ (k := 0) (by simp; linarith) (by simp; linarith) h)
      | (rw [hp₂_rect hℓ] at h
         first
          | exact notMem_rect_of_im hℓ (k := -1) (by simp; linarith [Real.pi_pos])
              (by simp; linarith [Real.pi_pos]) h
          | exact notMem_rect_of_im hℓ (k := 0) (by simp; linarith [Real.pi_pos])
              (by simp; linarith [Real.pi_pos]) h)
      | (rw [hp₃_rect hℓ] at h
         first
          | exact notMem_rect_of_im hℓ (k := -1) (by simp; linarith [Real.pi_pos])
              (by simp; linarith [Real.pi_pos]) h
          | exact notMem_rect_of_im hℓ (k := 0) (by simp; linarith [Real.pi_pos])
              (by simp; linarith [Real.pi_pos]) h)
  have hsqpos : 0 < (L.derivWeierstrassP (x : ℂ)).re ^ 2 := by
    have hne : (L.derivWeierstrassP (x : ℂ)).re ≠ 0 := by
      intro h0; apply hdne; apply Complex.ext <;> simp [h0, hdre]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hfac := derivWeierstrassP_sq_factor L hxL
  rw [hval] at hfac
  have hre := congrArg Complex.re hfac
  have him1 := e₁_im hℓ; have him2 := e₂_im hℓ; have him3 := e₃_im hℓ
  have hlhs : (L.derivWeierstrassP (x : ℂ) ^ 2).re = (L.derivWeierstrassP (x : ℂ)).re ^ 2 := by
    simp [pow_two, Complex.mul_re, hdre]
  set E1 := (e₁ L).re with hE1
  set E2 := (e₂ L).re with hE2
  set E3 := (e₃ L).re with hE3
  have he1 : e₁ L = (E1 : ℂ) := Complex.ext (by simp [hE1]) (by simp only [Complex.ofReal_im]; exact him1)
  have he2 : e₂ L = (E2 : ℂ) := Complex.ext (by simp [hE2]) (by simp only [Complex.ofReal_im]; exact him2)
  have he3 : e₃ L = (E3 : ℂ) := Complex.ext (by simp [hE3]) (by simp only [Complex.ofReal_im]; exact him3)
  have hrhs : (4 * ((t : ℂ) - e₁ L) * ((t : ℂ) - e₂ L) * ((t : ℂ) - e₃ L)).re =
      4 * ((t - E1) * (t - E2) * (t - E3)) := by
    rw [he1, he2, he3]
    rw [show (4 * ((t : ℂ) - (E1 : ℂ)) * ((t : ℂ) - (E2 : ℂ)) * ((t : ℂ) - (E3 : ℂ))) =
      ((4 * ((t - E1) * (t - E2) * (t - E3)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  linarith

/-- Imaginary-axis product inequality: for `t < e₂` the cubic is negative. -/
theorem cubic_neg_below (t : ℝ) (ht : t < (e₂ (rectPair ℓ hℓ)).re) :
    (t - (e₁ (rectPair ℓ hℓ)).re) * (t - (e₂ (rectPair ℓ hℓ)).re) * (t - (e₃ (rectPair ℓ hℓ)).re) < 0 := by
  set L := rectPair ℓ hℓ
  have hp := Real.pi_pos
  obtain ⟨δ, hδ, hE⟩ := small_except L
  set y₀ : ℝ := min (min (δ / 2) (Real.pi / 2)) (1 / Real.sqrt (|t| + 2)) with hy₀
  have hsq : 0 < Real.sqrt (|t| + 2) := Real.sqrt_pos.2 (by positivity)
  have hy₀pos : 0 < y₀ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hy₀π : y₀ ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hy₀δ : y₀ < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hy₀s : y₀ ≤ 1 / Real.sqrt (|t| + 2) := min_le_right _ _
  have hnot : ∀ y : ℝ, 0 < y → y < 2 * Real.pi → ((y : ℂ) * I) ∉ L.lattice := fun y h1 h2 =>
    notMem_rect_of_im hℓ (k := 0) (by simpa using h1) (by simpa using h2)
  have hcont : ContinuousOn (fun y : ℝ => (L.weierstrassP ((y : ℂ) * I)).re) (Icc y₀ Real.pi) := by
    intro y hy
    have hy0 : ((y : ℂ) * I) ∉ L.lattice := hnot y (by linarith [hy.1]) (by linarith [hy.2])
    have hc : ContinuousAt (fun y : ℝ => (y : ℂ) * I) y := by fun_prop
    exact (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := L.weierstrassP)
      (f := fun y : ℝ => (y : ℂ) * I) (analyticAt_weierstrassP L hy0).continuousAt hc)).continuousWithinAt
  have hsmall : (L.weierstrassP ((y₀ : ℂ) * I)).re < t := by
    rw [weierstrassP_eq_except_add L]
    have h1 : ‖L.weierstrassPExcept 0 ((y₀ : ℂ) * I)‖ < 1 := hE _ (by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy₀pos]; exact hy₀δ)
    have h2 : (L.weierstrassPExcept 0 ((y₀ : ℂ) * I)).re < 1 := by
      have := Complex.re_le_norm (L.weierstrassPExcept 0 ((y₀ : ℂ) * I))
      linarith
    have h3 : (1 / ((y₀ : ℂ) * I) ^ 2).re = -(1 / y₀ ^ 2) := by
      rw [mul_pow, Complex.I_sq, mul_neg_one, one_div, inv_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_inv, Complex.neg_re, Complex.ofReal_re, one_div]
    have h4 : |t| + 2 ≤ 1 / y₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : y₀ ^ 2 ≤ (1 / Real.sqrt (|t| + 2)) ^ 2 := pow_le_pow_left₀ hy₀pos.le hy₀s 2
      rw [div_pow, Real.sq_sqrt (by positivity), one_pow] at this
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [Complex.add_re, h3]
    linarith [neg_abs_le t]
  have hend : (L.weierstrassP ((Real.pi : ℝ) * I)).re = (e₂ L).re := by
    rw [← hp₂_rect hℓ]; rfl
  have hivt := intermediate_value_Icc (show y₀ ≤ Real.pi by linarith) hcont
  obtain ⟨y, hy, hyt⟩ := hivt ⟨hsmall.le, by rw [hend]; exact ht.le⟩
  simp only at hyt
  have hyπ : y < Real.pi := by
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h, hend] at hyt; linarith
    · exact h
  have hypos : 0 < y := by linarith [hy.1]
  have hyL : ((y : ℂ) * I) ∉ L.lattice := hnot y hypos (by linarith)
  have hval : L.weierstrassP ((y : ℂ) * I) = (t : ℂ) := by
    rw [weierstrassP_imag_axis hℓ y, hyt]
  -- the derivative is purely imaginary and nonzero
  have hdre : (L.derivWeierstrassP ((y : ℂ) * I)).re = 0 := by
    have h1 := derivWeierstrassP_conj hℓ ((y : ℂ) * I)
    have h2 : (starRingEnd ℂ) ((y : ℂ) * I) = -((y : ℂ) * I) := by simp
    rw [h2, L.derivWeierstrassP_neg] at h1
    have := congrArg Complex.re h1
    simp at this
    linarith
  have hdne : L.derivWeierstrassP ((y : ℂ) * I) ≠ 0 := by
    intro h0
    rcases half_of_deriv_eq_zero L hyL h0 with (h | h) | (h | h) | (h | h)
    all_goals first
      | (rw [hp₁_rect hℓ] at h
         first
          | exact notMem_rect_of_re hℓ (k := -1) (by simp; linarith) (by simp; linarith) h
          | exact notMem_rect_of_re hℓ (k := 0) (by simp; linarith) (by simp; linarith) h)
      | (rw [hp₂_rect hℓ] at h
         first
          | exact notMem_rect_of_im hℓ (k := -1) (by simp; linarith) (by simp; linarith) h
          | exact notMem_rect_of_im hℓ (k := 0) (by simp; linarith) (by simp; linarith) h)
      | (rw [hp₃_rect hℓ] at h
         first
          | exact notMem_rect_of_re hℓ (k := -1) (by simp; linarith) (by simp; linarith) h
          | exact notMem_rect_of_re hℓ (k := 0) (by simp; linarith) (by simp; linarith) h)
  have hsqpos : 0 < (L.derivWeierstrassP ((y : ℂ) * I)).im ^ 2 := by
    have hne : (L.derivWeierstrassP ((y : ℂ) * I)).im ≠ 0 := by
      intro h0; apply hdne; apply Complex.ext <;> simp [h0, hdre]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hfac := derivWeierstrassP_sq_factor L hyL
  rw [hval] at hfac
  have hre := congrArg Complex.re hfac
  have him1 := e₁_im hℓ; have him2 := e₂_im hℓ; have him3 := e₃_im hℓ
  have hlhs : (L.derivWeierstrassP ((y : ℂ) * I) ^ 2).re =
      -(L.derivWeierstrassP ((y : ℂ) * I)).im ^ 2 := by
    simp [pow_two, Complex.mul_re, hdre]
  set E1 := (e₁ L).re with hE1
  set E2 := (e₂ L).re with hE2
  set E3 := (e₃ L).re with hE3
  have he1 : e₁ L = (E1 : ℂ) := Complex.ext (by simp [hE1]) (by simp only [Complex.ofReal_im]; exact him1)
  have he2 : e₂ L = (E2 : ℂ) := Complex.ext (by simp [hE2]) (by simp only [Complex.ofReal_im]; exact him2)
  have he3 : e₃ L = (E3 : ℂ) := Complex.ext (by simp [hE3]) (by simp only [Complex.ofReal_im]; exact him3)
  have hrhs : (4 * ((t : ℂ) - e₁ L) * ((t : ℂ) - e₂ L) * ((t : ℂ) - e₃ L)).re =
      4 * ((t - E1) * (t - E2) * (t - E3)) := by
    rw [he1, he2, he3]
    rw [show (4 * ((t : ℂ) - (E1 : ℂ)) * ((t : ℂ) - (E2 : ℂ)) * ((t : ℂ) - (E3 : ℂ))) =
      ((4 * ((t - E1) * (t - E2) * (t - E3)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  linarith

/-- **Ordering of the half-period values:** `e₂ < e₃ < e₁` (all real). -/
theorem e_order : (e₂ (rectPair ℓ hℓ)).re < (e₃ (rectPair ℓ hℓ)).re ∧
    (e₃ (rectPair ℓ hℓ)).re < (e₁ (rectPair ℓ hℓ)).re := by
  set L := rectPair ℓ hℓ
  set E1 := (e₁ L).re
  set E2 := (e₂ L).re
  set E3 := (e₃ L).re
  have hre_ne : ∀ {a b : ℂ}, a.im = 0 → b.im = 0 → a ≠ b → a.re ≠ b.re := by
    intro a b ha hb hab h; exact hab (Complex.ext h (by rw [ha, hb]))
  have d12 : E1 ≠ E2 := hre_ne (e₁_im hℓ) (e₂_im hℓ) (e₁_ne_e₂ L)
  have d13 : E1 ≠ E3 := hre_ne (e₁_im hℓ) (e₃_im hℓ) (e₁_ne_e₃ L)
  have d23 : E2 ≠ E3 := hre_ne (e₂_im hℓ) (e₃_im hℓ) (e₂_ne_e₃ L)
  have up : ∀ t : ℝ, E1 < t → 0 < (t - E1) * (t - E2) * (t - E3) := cubic_pos_above hℓ
  have dn : ∀ t : ℝ, t < E2 → (t - E1) * (t - E2) * (t - E3) < 0 := cubic_neg_below hℓ
  -- sign bookkeeping
  have neg3 : ∀ a b c : ℝ, 0 < a → 0 < b → c < 0 → a * b * c < 0 := fun a b c ha hb hc =>
    mul_neg_of_pos_of_neg (mul_pos ha hb) hc
  have neg3' : ∀ a b c : ℝ, 0 < a → b < 0 → 0 < c → a * b * c < 0 := fun a b c ha hb hc =>
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hb) hc
  have pos3 : ∀ a b c : ℝ, 0 < a → b < 0 → c < 0 → 0 < a * b * c := fun a b c ha hb hc =>
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) hc
  -- `E2 < E1` and `E3 < E1`
  have h21 : E2 < E1 ∧ E3 < E1 := by
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    rcases hc with h | h
    · have h' : E1 < E2 := lt_of_le_of_ne h d12
      rcases lt_or_gt_of_ne d23 with h23 | h23
      · have := up ((E2 + E3) / 2) (by linarith)
        have := neg3 _ _ _ (by linarith : 0 < (E2 + E3) / 2 - E1) (by linarith : 0 < (E2 + E3) / 2 - E2)
          (by linarith : (E2 + E3) / 2 - E3 < 0)
        linarith
      · rcases lt_or_ge E1 E3 with h13 | h13
        · have := up ((E2 + E3) / 2) (by linarith)
          have := neg3' _ _ _ (by linarith : 0 < (E2 + E3) / 2 - E1) (by linarith : (E2 + E3) / 2 - E2 < 0)
            (by linarith : 0 < (E2 + E3) / 2 - E3)
          linarith
        · have h13' : E3 < E1 := lt_of_le_of_ne h13 (Ne.symm d13)
          have := up ((E1 + E2) / 2) (by linarith)
          have := neg3' _ _ _ (by linarith : 0 < (E1 + E2) / 2 - E1) (by linarith : (E1 + E2) / 2 - E2 < 0)
            (by linarith : 0 < (E1 + E2) / 2 - E3)
          linarith
    · have h' : E1 < E3 := lt_of_le_of_ne h d13
      rcases lt_or_gt_of_ne d23 with h23 | h23
      · rcases lt_or_ge E1 E2 with h12 | h12
        · have := up ((E2 + E3) / 2) (by linarith)
          have := neg3 _ _ _ (by linarith : 0 < (E2 + E3) / 2 - E1) (by linarith : 0 < (E2 + E3) / 2 - E2)
            (by linarith : (E2 + E3) / 2 - E3 < 0)
          linarith
        · have h12' : E2 < E1 := lt_of_le_of_ne h12 d12.symm
          have := up ((E1 + E3) / 2) (by linarith)
          have := neg3 _ _ _ (by linarith : 0 < (E1 + E3) / 2 - E1) (by linarith : 0 < (E1 + E3) / 2 - E2)
            (by linarith : (E1 + E3) / 2 - E3 < 0)
          linarith
      · have := up ((E2 + E3) / 2) (by linarith)
        have := neg3' _ _ _ (by linarith : 0 < (E2 + E3) / 2 - E1) (by linarith : (E2 + E3) / 2 - E2 < 0)
          (by linarith : 0 < (E2 + E3) / 2 - E3)
        linarith
  have h23 : E2 < E3 := by
    rcases lt_or_gt_of_ne d23 with h | h
    · exact h
    · have := dn ((E3 + E2) / 2) (by linarith)
      have := pos3 _ _ _ (by linarith [h21.1] : 0 < -((E3 + E2) / 2 - E1))
        (by linarith : (E3 + E2) / 2 - E2 < 0) (by linarith : -((E3 + E2) / 2 - E3) < 0)
      nlinarith
  exact ⟨h23, h21.2⟩

end order

end Paper1Revision36
