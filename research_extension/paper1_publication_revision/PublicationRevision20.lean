import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Paper 1, 29 November 2026: pricing-error autocovariances from return autocovariances (Paper 1, raw-price calibration)

With `p_t = F_t + x_t`, `F` a random walk with white increments independent of the stationary pricing error `x`,
the return autocovariance at lag `i ≥ 1` is `d_i = 2 c_i - c_{i-1} - c_{i+1}`, where `c` is the autocovariance of `x`.
This file proves the algebraic inversion used by the raw-price estimator:
`c_h = - ∑_{i = h+1}^{N} (i - h) d_i` whenever `c` vanishes from lag `N` on (finite support).
Only lags `i ≥ 1` enter, so the fundamental variance is not needed.
-/

namespace Paper1RawPrice

open Finset

/-- Summation-by-parts identity behind the inversion, with no support assumption. -/
theorem second_difference_sum (c : ℕ → ℝ) (h n : ℕ) :
    ∑ j ∈ range n, ((j : ℝ) + 1) * (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))
      = - c h + ((n : ℝ) + 1) * c (h + n) - (n : ℝ) * c (h + n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have e1 : h + 1 + n = h + (n + 1) := by ring
    have e2 : h + n + 2 = h + (n + 1) + 1 := by ring
    rw [e1, e2]
    push_cast
    have e3 : h + (n + 1) = h + n + 1 := by ring
    rw [e3]
    ring

/-- The inversion: if the pricing-error autocovariance vanishes from lag `h + n` on, it is recovered at lag `h`
from the second differences (return autocovariances at lags `h + 1, …, h + n`). -/
theorem acov_from_return_acov (c : ℕ → ℝ) (h n : ℕ) (hc : ∀ i, h + n ≤ i → c i = 0) :
    c h = - ∑ j ∈ range n, ((j : ℝ) + 1) * (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2)) := by
  rw [second_difference_sum, hc (h + n) le_rfl, hc (h + n + 1) (by omega)]
  ring

/-- The numerical testing constant when the Kullback--Leibler divergence is at most one. -/
theorem bretagnolle_huber_one_twelfth (kl : ℝ) (hkl : kl ≤ 1) :
    1 / 12 ≤ Real.exp (-kl) / 4 := by
  have hexp : Real.exp kl < 3 := (Real.exp_le_exp.mpr hkl).trans_lt Real.exp_one_lt_three
  have hpos : 0 < Real.exp kl := Real.exp_pos _
  rw [Real.exp_neg]
  have hfrac : (1 : ℝ) / 3 ≤ (Real.exp kl)⁻¹ := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hexp.le
  linarith

/-- The scalar optimization in the lower bound for the analytic continuation modulus. -/
theorem modulus_tradeoff (eta B s h q : ℝ)
    (heta : 0 < eta) (hmass : eta ≤ B) (hs : 1 ≤ s)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hq : 0 ≤ q) (hbalance : q * (1 - h) = h) :
    min (1 / 2) ((2 : ℝ) ^ (-q)) * (eta ^ h * B ^ (1 - h)) ≤
      eta * (s - 1) + B * s ^ (-q) := by
  have hB : 0 < B := heta.trans_le hmass
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hc : 0 ≤ eta ^ h * B ^ (1 - h) :=
    mul_nonneg (Real.rpow_nonneg heta.le _) (Real.rpow_nonneg hB.le _)
  by_cases hs2 : 2 ≤ s
  · have hX : 0 ≤ eta * s := mul_nonneg heta.le hs0.le
    have hY : 0 ≤ B * s ^ (-q) := mul_nonneg hB.le (Real.rpow_nonneg hs0.le _)
    have hgm := Real.geom_mean_le_arith_mean2_weighted hh0 (sub_nonneg.mpr hh1)
      hX hY (by ring : h + (1 - h) = 1)
    have hexp : h + (-q) * (1 - h) = 0 := by linarith
    have hcancel : s ^ h * (s ^ (-q)) ^ (1 - h) = 1 := by
      rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0, hexp, Real.rpow_zero]
    have hprod : (eta * s) ^ h * (B * s ^ (-q)) ^ (1 - h) =
        eta ^ h * B ^ (1 - h) := by
      rw [Real.mul_rpow heta.le hs0.le, Real.mul_rpow hB.le (Real.rpow_nonneg hs0.le _)]
      rw [show eta ^ h * s ^ h * (B ^ (1 - h) * (s ^ (-q)) ^ (1 - h)) =
        (eta ^ h * B ^ (1 - h)) * (s ^ h * (s ^ (-q)) ^ (1 - h)) by ring, hcancel, mul_one]
    rw [hprod] at hgm
    have hwX := mul_le_mul_of_nonneg_right hh1 hX
    have hwY := mul_le_mul_of_nonneg_right (show 1 - h ≤ 1 by linarith) hY
    have hhalfX := mul_le_mul_of_nonneg_left (show s / 2 ≤ s - 1 by linarith) heta.le
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hc).trans (by nlinarith)
  · have hmasspow := Real.rpow_le_rpow heta.le hmass hh0
    have hprod : eta ^ h * B ^ (1 - h) ≤ B := by
      calc
        eta ^ h * B ^ (1 - h) ≤ B ^ h * B ^ (1 - h) :=
          mul_le_mul_of_nonneg_right hmasspow (Real.rpow_nonneg hB.le _)
        _ = B := by rw [← Real.rpow_add hB, show h + (1 - h) = 1 by ring, Real.rpow_one]
    have hpow := Real.rpow_le_rpow_of_nonpos hs0 (le_of_not_ge hs2) (neg_nonpos.mpr hq)
    calc
      min (1 / 2) ((2 : ℝ) ^ (-q)) * (eta ^ h * B ^ (1 - h)) ≤
          (2 : ℝ) ^ (-q) * (eta ^ h * B ^ (1 - h)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hc
      _ ≤ (2 : ℝ) ^ (-q) * B :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (by norm_num) _)
      _ ≤ B * s ^ (-q) := by rw [mul_comm _ B]; exact mul_le_mul_of_nonneg_left hpow hB.le
      _ ≤ eta * (s - 1) + B * s ^ (-q) := le_add_of_nonneg_left (mul_nonneg heta.le (sub_nonneg.mpr hs))

end Paper1RawPrice
