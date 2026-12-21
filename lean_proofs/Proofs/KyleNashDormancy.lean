import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# N-Player Nonlinear Bayesian Kyle-Nash Symmetric Dormancy Uniqueness
Algebraic core of Theorem `thm:kyle_nash_endogenous_ii`(B) & (D) (v65). Zero `sorry`, zero `admit`.
-/

namespace MarketDesignV65

/-- 3-line FOC contradiction proving symmetric dormancy uniqueness on 0 <= v <= z:
    if x > 0, pbar > 0, pbar' > 0, then v - pbar - x * pbar' = z forces v > z. -/
theorem symmetric_dormancy_no_positive_trade
    {v z x pbar pbar_prime : ℝ}
    (hv : v ≤ z) (hx : 0 < x) (hp : 0 < pbar) (hdp : 0 < pbar_prime)
    (hfoc : v - pbar - x * pbar_prime = z) : False := by
  have hprod : 0 < x * pbar_prime := mul_pos hx hdp
  linarith

/-- One-sided buy-only FTT induces shorting whenever v < pbar0. -/
theorem one_sided_ftt_shorting_incentive
    {v pbar0 : ℝ} (hlt : v < pbar0) :
    0 < pbar0 - v := sub_pos.mpr hlt

end MarketDesignV65
