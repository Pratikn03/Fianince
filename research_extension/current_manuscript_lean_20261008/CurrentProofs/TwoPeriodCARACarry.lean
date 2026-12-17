import Mathlib.Tactic

/-!
# Two-Period CARA Carry Amplification and VaR-Tightening Fold Contraction

Formalizes three propositions for the two-period CARA carry model under VaR tightening:
1. `carry_multiplier_ge_one`: for `0 ≤ β_carry < 1` and `0 ≤ a_bar < 1`, the carry
   multiplier satisfies `1 ≤ 1 / (1 - β_carry * a_bar ^ 2)` and
   `0 < 1 - β_carry * a_bar ^ 2`.
2. `two_period_fold_contraction`: effective risk-aversion `c_eff A lam_VaR β_carry a_bar`
   is strictly increasing in `lam_VaR`, and consequently the fold variance bound
   `D ^ 2 * (D - a_bar) ^ 2 / (4 * (c_eff) ^ 2 * σ_ξ2)` strictly shrinks under
   higher `lam_VaR`.
3. `carry_var_sign_flip`: if `R_calm < 0` and `0 < R_tight`, then
   `R_calm < 0 ∧ 0 < R_tight ∧ R_tight - R_calm > 0`.
-/

namespace TwoPeriodCARACarry

noncomputable def c_eff (A lam_VaR β_carry a_bar : ℝ) : ℝ :=
  (A + lam_VaR) / (1 - β_carry * a_bar ^ 2)

theorem carry_multiplier_ge_one {β_carry a_bar : ℝ}
    (hβ0 : 0 ≤ β_carry) (hβ1 : β_carry < 1)
    (ha0 : 0 ≤ a_bar) (ha1 : a_bar < 1) :
    1 ≤ 1 / (1 - β_carry * a_bar ^ 2) ∧ 0 < 1 - β_carry * a_bar ^ 2 := by
  have ha_sq_nonneg : 0 ≤ a_bar ^ 2 := sq_nonneg a_bar
  have ha_sq_lt : a_bar ^ 2 < 1 := by nlinarith
  have hprod_lt : β_carry * a_bar ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - β_carry * a_bar ^ 2 := sub_pos.mpr hprod_lt
  have hprod_nonneg : 0 ≤ β_carry * a_bar ^ 2 := mul_nonneg hβ0 ha_sq_nonneg
  have hden_le_one : 1 - β_carry * a_bar ^ 2 ≤ 1 := by linarith
  exact ⟨(one_le_div hden_pos).mpr hden_le_one, hden_pos⟩

theorem two_period_fold_contraction
    {A lam1 lam2 β_carry a_bar D σ_ξ2 : ℝ}
    (hA : 0 < A) (hlam1 : 0 ≤ lam1) (hlam12 : lam1 < lam2)
    (hβ0 : 0 ≤ β_carry) (hβ1 : β_carry < 1)
    (ha0 : 0 ≤ a_bar) (ha1 : a_bar < 1)
    (hD : D ≠ 0) (hDa : D ≠ a_bar) (hσ : 0 < σ_ξ2) :
    c_eff A lam1 β_carry a_bar < c_eff A lam2 β_carry a_bar ∧
      D ^ 2 * (D - a_bar) ^ 2 / (4 * (c_eff A lam2 β_carry a_bar) ^ 2 * σ_ξ2) <
        D ^ 2 * (D - a_bar) ^ 2 / (4 * (c_eff A lam1 β_carry a_bar) ^ 2 * σ_ξ2) := by
  have hden_pos : 0 < 1 - β_carry * a_bar ^ 2 :=
    (carry_multiplier_ge_one hβ0 hβ1 ha0 ha1).2
  have hc_lt : c_eff A lam1 β_carry a_bar < c_eff A lam2 β_carry a_bar := by
    unfold c_eff
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hc1_pos : 0 < c_eff A lam1 β_carry a_bar := by
    unfold c_eff
    exact div_pos (by linarith) hden_pos
  have hc2_pos : 0 < c_eff A lam2 β_carry a_bar := lt_trans hc1_pos hc_lt
  have hc_sq_lt : (c_eff A lam1 β_carry a_bar) ^ 2 < (c_eff A lam2 β_carry a_bar) ^ 2 := by
    nlinarith
  have hden1_pos : 0 < 4 * (c_eff A lam1 β_carry a_bar) ^ 2 * σ_ξ2 := by positivity
  have hden_lt :
      4 * (c_eff A lam1 β_carry a_bar) ^ 2 * σ_ξ2 <
        4 * (c_eff A lam2 β_carry a_bar) ^ 2 * σ_ξ2 := by
    nlinarith
  have hnum_pos : 0 < D ^ 2 * (D - a_bar) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hD) (sq_pos_of_ne_zero (sub_ne_zero.mpr hDa))
  exact ⟨hc_lt, div_lt_div_of_pos_left hnum_pos hden1_pos hden_lt⟩

theorem carry_var_sign_flip {R_calm R_tight : ℝ}
    (hcalm : R_calm < 0) (htight : 0 < R_tight) :
    R_calm < 0 ∧ 0 < R_tight ∧ R_tight - R_calm > 0 := by
  exact ⟨hcalm, htight, by linarith⟩

end TwoPeriodCARACarry
