import PublicationRevision20
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr

/-! Deterministic estimates used in the exact-rate proof for the uniform cut (Section S18). -/

namespace Paper1RawPrice

open Filter Topology Finset

/-- The finite return-autocovariance inversion has an explicit geometric remainder. -/
theorem geometric_acov_truncation (c : ℕ → ℝ) (C rho : ℝ)
    (hc : ∀ i, |c i| ≤ C * rho ^ i) (h n : ℕ) :
    |c h + ∑ j ∈ range n, ((j : ℝ) + 1) *
      (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))| ≤
        C * (((n : ℝ) + 1) * rho ^ (h + n) + (n : ℝ) * rho ^ (h + n + 1)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [second_difference_sum, show c h +
    (-c h + ((n : ℝ) + 1) * c (h + n) - (n : ℝ) * c (h + n + 1)) =
      ((n : ℝ) + 1) * c (h + n) - (n : ℝ) * c (h + n + 1) by ring]
  calc
    _ ≤ |((n : ℝ) + 1) * c (h + n)| + |(n : ℝ) * c (h + n + 1)| := abs_sub _ _
    _ ≤ ((n : ℝ) + 1) * (C * rho ^ (h + n)) +
        (n : ℝ) * (C * rho ^ (h + n + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hn1]
      exact add_le_add (mul_le_mul_of_nonneg_left (hc _) hn1) (mul_le_mul_of_nonneg_left (hc _) hn)
    _ = _ := by ring

/-- The infinite return-autocovariance inversion under geometric decay. -/
theorem geometric_acov_inversion (c : ℕ → ℝ) (C rho : ℝ) (hrho : 0 ≤ rho)
    (hstable : rho < 1) (hc : ∀ i, |c i| ≤ C * rho ^ i) (h : ℕ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))) (-c h) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hrho hstable
  have hnpow := tendsto_self_mul_const_pow_of_lt_one hrho hstable
  have hb₀ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * rho ^ (h + n)) atTop (𝓝 0) := by
    convert ((hnpow.add hpow).const_mul (rho ^ h)) using 1
    · ext n
      rw [pow_add]
      ring
    · simp
  have hb₁ : Tendsto (fun n : ℕ => (n : ℝ) * rho ^ (h + n + 1)) atTop (𝓝 0) := by
    convert (hnpow.const_mul (rho ^ (h + 1))) using 1
    · ext n
      rw [show h + n + 1 = h + 1 + n by omega, pow_add]
      ring
    · simp
  have hb := (hb₀.add hb₁).const_mul C
  rw [add_zero, mul_zero] at hb
  have herr := squeeze_zero (fun n => abs_nonneg _) (fun n =>
    geometric_acov_truncation c C rho hc h n) hb
  have hrnorm : ‖rho‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hrho] using hstable
  have hweighted : Summable (fun j : ℕ => ((j : ℝ) + 1) * rho ^ j) := by
    simpa [pow_one, add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm).add
        (summable_geometric_of_lt_one hrho hstable)
  have hterm (k : ℕ) : Summable (fun j : ℕ => ((j : ℝ) + 1) * c (k + j)) := by
    refine (hweighted.mul_left (C * rho ^ k)).of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
    calc
      _ ≤ ((j : ℝ) + 1) * (C * rho ^ (k + j)) :=
        mul_le_mul_of_nonneg_left (hc _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) *
      (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))) := by
    refine ((((hterm (h + 1)).mul_left 2).sub (hterm h)).sub (hterm (h + 2))).congr ?_
    intro j
    rw [show h + j + 2 = h + 2 + j by omega]
    ring
  rw [hsum.hasSum_iff_tendsto_nat]
  have hzero : Tendsto (fun n : ℕ => c h + ∑ j ∈ range n, ((j : ℝ) + 1) *
      (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using herr
  simpa only [zero_sub, add_sub_cancel_left] using hzero.sub (tendsto_const_nhds (x := c h))

/-- The Joukowski map separates an exterior point from the image of every unit-circle point
by a quadratic function of its radial distance from the unit circle. -/
theorem joukowski_slit_distance (a : ℝ) (ha : 0 ≤ a) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : 1 ≤ ‖v‖) :
    a / (2 * ‖v‖) * (‖v‖ - 1) ^ 2 ≤
      ‖(a : ℂ) / 2 * (v + v⁻¹) - (a : ℂ) / 2 * (u + u⁻¹)‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hv)
  have hfactor : (a : ℂ) / 2 * (v + v⁻¹) - (a : ℂ) / 2 * (u + u⁻¹) =
      (a : ℂ) / (2 * v) * (v - u) * (v - u⁻¹) := by
    field_simp; ring
  rw [hfactor, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, show ‖(2 : ℂ)‖ = 2 by norm_num, pow_two, ← mul_assoc]
  gcongr
  · simpa only [hu] using norm_sub_norm_le v u
  · simpa only [norm_inv, hu, inv_one] using norm_sub_norm_le v u⁻¹

/-- Root error from a uniform residual bound on an interval with a positive slope margin. -/
theorem post_cut_root_error {F Fhat : ℝ → ℝ} {lo hi D Dhat m e : ℝ}
    (hD : D ∈ Set.Icc lo hi) (hDhat : Dhat ∈ Set.Icc lo hi) (hm : 0 < m)
    (hdiff : DifferentiableOn ℝ F (Set.Icc lo hi))
    (hslope : ∀ z ∈ Set.Ioo lo hi, m ≤ deriv F z)
    (hF : F D = 0) (hFhat : Fhat Dhat = 0) (herr : |Fhat Dhat - F Dhat| ≤ e) :
    |Dhat - D| ≤ e / m := by
  have hs (x y : ℝ) (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi) (hxy : x ≤ y) :
      m * (y - x) ≤ F y - F x := by
    refine (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv
      hdiff.continuousOn (hdiff.mono interior_subset) ?_ x hx y hy hxy
    simpa only [interior_Icc] using hslope
  rw [le_div_iff₀ hm]
  have habs : |F Dhat| ≤ e := by simpa [hFhat, abs_neg] using herr
  rcases le_total D Dhat with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hgain := hs D Dhat hD hDhat h
    rw [hF, sub_zero] at hgain
    calc
      (Dhat - D) * m = m * (Dhat - D) := mul_comm _ _
      _ ≤ F Dhat := hgain
      _ ≤ e := (le_abs_self _).trans habs
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hgain := hs Dhat D hDhat hD h
    rw [hF, zero_sub] at hgain
    calc
      -(Dhat - D) * m = m * (D - Dhat) := by ring
      _ ≤ -F Dhat := hgain
      _ ≤ e := (neg_le_abs _).trans habs

#print axioms geometric_acov_truncation
#print axioms geometric_acov_inversion
#print axioms joukowski_slit_distance
#print axioms post_cut_root_error

end Paper1RawPrice
