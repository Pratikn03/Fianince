import Mathlib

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

end Paper1RawPrice
