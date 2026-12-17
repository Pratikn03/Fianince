import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CurrentProofs.MasterEquationFlashCrash

/-!
# Funding-Constraint Liquidity-Fold Monotonicity

Machine-checked Lean 4.34.1 theorems for the effective VaR-adjusted risk-aversion
model `A_eff(V) = A0 + lambda_V * V` under funding stress `V ≥ 0`:

1. `aeff_strict_mono_in_funding`
2. `lambda_ret_strict_anti_in_funding`
3. `kappa_minus_strict_mono_in_funding`
4. `fold_budget_contracts_with_funding`
5. `zero_funding_sensitivity_iff_unconstrained`
6. `early_warning_margin_shrinks`
7. `funding_stress_preserves_fold_pos_iff`
8. `dealer_spread_widening_under_funding`
-/

namespace FundingFoldMonotonicity

open MasterEquationFlashCrash

noncomputable def A_eff (A0 lambda_V V : ℝ) : ℝ :=
  A0 + lambda_V * V

noncomputable def S_fold (a_bar A_e sxi2 V_news : ℝ) : ℝ :=
  (1 - a_bar) / (4 * A_e * V_news) - A_e * sxi2 / (1 - a_bar)

noncomputable def V_dealer (V_news kappa sxi2 B_M : ℝ) : ℝ :=
  (V_news + kappa ^ 2 * sxi2) / (1 - B_M) ^ 2

/-- 1. Effective risk aversion `A_eff(V)` is strictly increasing in funding stress `V`
when `lambda_V > 0`. -/
theorem aeff_strict_mono_in_funding
    (A0 lambda_V V1 V2 : ℝ) (hlam : 0 < lambda_V) (hV : V1 < V2) :
    A_eff A0 lambda_V V1 < A_eff A0 lambda_V V2 := by
  unfold A_eff
  nlinarith

/-- Exact difference identity for `caraLambda` across two effective risk-aversion levels. -/
theorem caraLambda_diff_in_A
    (a_bar A1 A2 sxi2 V_news S : ℝ) :
    caraLambda a_bar A1 sxi2 V_news S - caraLambda a_bar A2 sxi2 V_news S =
      4 * V_news * (A2 - A1) * (sxi2 * (A1 + A2) + (1 - a_bar) * S) := by
  unfold caraLambda caraC2
  ring

/-- 2. The CARA liquidity-fold discriminant `Lambda_ret` is strictly decreasing in
funding stress `V` when `lambda_V > 0`. -/
theorem lambda_ret_strict_anti_in_funding
    (a_bar A0 lambda_V sxi2 V_news S V1 V2 : ℝ)
    (ha : a_bar < 1) (hA0 : 0 ≤ A0) (hlam : 0 < lambda_V)
    (hsxi : 0 ≤ sxi2) (hVn : 0 < V_news) (hS : 0 ≤ S)
    (hpos : 0 < sxi2 ∨ 0 < S)
    (hV1 : 0 ≤ V1) (hV : V1 < V2) :
    caraLambda a_bar (A_eff A0 lambda_V V2) sxi2 V_news S <
      caraLambda a_bar (A_eff A0 lambda_V V1) sxi2 V_news S := by
  set A1 := A_eff A0 lambda_V V1
  set A2 := A_eff A0 lambda_V V2
  have hA12 : A1 < A2 := aeff_strict_mono_in_funding A0 lambda_V V1 V2 hlam hV
  have hA1_nn : 0 ≤ A1 := add_nonneg hA0 (mul_nonneg hlam.le hV1)
  have hA2_pos : 0 < A2 := by linarith
  have hsum_pos : 0 < A1 + A2 := by linarith
  have h1ma : 0 < 1 - a_bar := by linarith
  have hfac_pos : 0 < sxi2 * (A1 + A2) + (1 - a_bar) * S := by
    rcases hpos with hs | hS_pos
    · have : 0 < sxi2 * (A1 + A2) := mul_pos hs hsum_pos
      have : 0 ≤ (1 - a_bar) * S := mul_nonneg h1ma.le hS
      linarith
    · have : 0 ≤ sxi2 * (A1 + A2) := mul_nonneg hsxi hsum_pos.le
      have : 0 < (1 - a_bar) * S := mul_pos h1ma hS_pos
      linarith
  have hdiff : caraLambda a_bar A1 sxi2 V_news S - caraLambda a_bar A2 sxi2 V_news S =
      4 * V_news * (A2 - A1) * (sxi2 * (A1 + A2) + (1 - a_bar) * S) :=
    caraLambda_diff_in_A a_bar A1 A2 sxi2 V_news S
  have hpos_diff : 0 < 4 * V_news * (A2 - A1) * (sxi2 * (A1 + A2) + (1 - a_bar) * S) := by
    have h1 : 0 < A2 - A1 := by linarith
    positivity
  linarith

/-- 3. On the calm domain `caraLambda ≥ 0`, the lower equilibrium price-impact root
`kappaMinus` is strictly increasing in funding stress `V`. -/
theorem kappa_minus_strict_mono_in_funding
    (a_bar A0 lambda_V sxi2 V_news S V1 V2 : ℝ)
    (ha : a_bar < 1) (hA0 : 0 ≤ A0) (hlam : 0 < lambda_V)
    (hsxi : 0 ≤ sxi2) (hVn : 0 < V_news) (hS : 0 ≤ S)
    (hpos : 0 < sxi2 ∨ 0 < S)
    (hV1 : 0 ≤ V1) (hV : V1 < V2)
    (hc2_1 : 0 < caraC2 a_bar (A_eff A0 lambda_V V1) sxi2 S)
    (hc2_2 : 0 < caraC2 a_bar (A_eff A0 lambda_V V2) sxi2 S)
    (hLam2 : 0 ≤ caraLambda a_bar (A_eff A0 lambda_V V2) sxi2 V_news S) :
    kappaMinus a_bar (A_eff A0 lambda_V V1) sxi2 V_news S <
      kappaMinus a_bar (A_eff A0 lambda_V V2) sxi2 V_news S := by
  set A1 := A_eff A0 lambda_V V1
  set A2 := A_eff A0 lambda_V V2
  have hLam_lt : caraLambda a_bar A2 sxi2 V_news S < caraLambda a_bar A1 sxi2 V_news S :=
    lambda_ret_strict_anti_in_funding a_bar A0 lambda_V sxi2 V_news S V1 V2
      ha hA0 hlam hsxi hVn hS hpos hV1 hV
  have hLam1 : 0 ≤ caraLambda a_bar A1 sxi2 V_news S := le_trans hLam2 hLam_lt.le
  rw [kappaMinus_rationalized a_bar A1 sxi2 V_news S ha hc2_1 hLam1]
  rw [kappaMinus_rationalized a_bar A2 sxi2 V_news S ha hc2_2 hLam2]
  have hA12 : A1 < A2 := aeff_strict_mono_in_funding A0 lambda_V V1 V2 hlam hV
  have hA1_nn : 0 ≤ A1 := add_nonneg hA0 (mul_nonneg hlam.le hV1)
  have hsqrt_lt : Real.sqrt (caraLambda a_bar A2 sxi2 V_news S) <
      Real.sqrt (caraLambda a_bar A1 sxi2 V_news S) :=
    Real.sqrt_lt_sqrt hLam2 hLam_lt
  have h1ma : 0 < 1 - a_bar := by linarith
  have hden2_pos : 0 < (1 - a_bar) + Real.sqrt (caraLambda a_bar A2 sxi2 V_news S) := by
    have : 0 ≤ Real.sqrt (caraLambda a_bar A2 sxi2 V_news S) := Real.sqrt_nonneg _
    linarith
  have hden1_pos : 0 < (1 - a_bar) + Real.sqrt (caraLambda a_bar A1 sxi2 V_news S) := by
    linarith
  have hnum_lt : 2 * (A1 * V_news) < 2 * (A2 * V_news) := by nlinarith
  have hden_lt : (1 - a_bar) + Real.sqrt (caraLambda a_bar A2 sxi2 V_news S) <
      (1 - a_bar) + Real.sqrt (caraLambda a_bar A1 sxi2 V_news S) := by linarith
  rw [div_lt_div_iff₀ hden1_pos hden2_pos]
  have h1 : 2 * (A1 * V_news) * ((1 - a_bar) + Real.sqrt (caraLambda a_bar A2 sxi2 V_news S)) <
      2 * (A2 * V_news) * ((1 - a_bar) + Real.sqrt (caraLambda a_bar A2 sxi2 V_news S)) :=
    mul_lt_mul_of_pos_right hnum_lt hden2_pos
  have hA2_pos : 0 < A2 := by linarith
  have h2 : 2 * (A2 * V_news) * ((1 - a_bar) + Real.sqrt (caraLambda a_bar A2 sxi2 V_news S)) <
      2 * (A2 * V_news) * ((1 - a_bar) + Real.sqrt (caraLambda a_bar A1 sxi2 V_news S)) :=
    mul_lt_mul_of_pos_left hden_lt (by positivity)
  exact lt_trans h1 h2

/-- 4. The critical fold budget `S_fold` contracts strictly under higher funding stress `V`. -/
theorem fold_budget_contracts_with_funding
    (a_bar A0 lambda_V sxi2 V_news V1 V2 : ℝ)
    (ha : a_bar < 1) (hlam : 0 < lambda_V)
    (hsxi : 0 ≤ sxi2) (hVn : 0 < V_news) (hV : V1 < V2)
    (hA1 : 0 < A_eff A0 lambda_V V1) :
    S_fold a_bar (A_eff A0 lambda_V V2) sxi2 V_news <
      S_fold a_bar (A_eff A0 lambda_V V1) sxi2 V_news := by
  unfold S_fold
  set A1 := A_eff A0 lambda_V V1
  set A2 := A_eff A0 lambda_V V2
  have hA12 : A1 < A2 := aeff_strict_mono_in_funding A0 lambda_V V1 V2 hlam hV
  have hA2 : 0 < A2 := lt_trans hA1 hA12
  have h1ma : 0 < 1 - a_bar := by linarith
  have hterm1 : (1 - a_bar) / (4 * A2 * V_news) < (1 - a_bar) / (4 * A1 * V_news) := by
    apply div_lt_div_of_pos_left h1ma (by positivity)
    nlinarith
  have hterm2 : A1 * sxi2 / (1 - a_bar) ≤ A2 * sxi2 / (1 - a_bar) := by
    apply div_le_div_of_nonneg_right _ h1ma.le
    nlinarith
  linarith

/-- 5. Zero funding sensitivity holds if and only if the pool is unconstrained (`lambda_V = 0`). -/
theorem zero_funding_sensitivity_iff_unconstrained
    (a_bar A0 lambda_V sxi2 V_news S V1 V2 : ℝ)
    (ha : a_bar < 1) (hA0 : 0 ≤ A0) (hlam_nn : 0 ≤ lambda_V)
    (hsxi : 0 ≤ sxi2) (hVn : 0 < V_news) (hS : 0 ≤ S)
    (hpos : 0 < sxi2 ∨ 0 < S)
    (hV1 : 0 ≤ V1) (hV : V1 < V2) :
    lambda_V = 0 ↔
      caraLambda a_bar (A_eff A0 lambda_V V1) sxi2 V_news S =
        caraLambda a_bar (A_eff A0 lambda_V V2) sxi2 V_news S := by
  constructor
  · intro h0
    simp [A_eff, h0]
  · intro heq
    by_contra hne
    have hlam : 0 < lambda_V := lt_of_le_of_ne hlam_nn (Ne.symm hne)
    have hlt := lambda_ret_strict_anti_in_funding a_bar A0 lambda_V sxi2 V_news S V1 V2
      ha hA0 hlam hsxi hVn hS hpos hV1 hV
    linarith

/-- 6. The early-warning margin `caraLambda - delta` shrinks strictly as funding stress `V` rises. -/
theorem early_warning_margin_shrinks
    (a_bar A0 lambda_V sxi2 V_news S delta V1 V2 : ℝ)
    (ha : a_bar < 1) (hA0 : 0 ≤ A0) (hlam : 0 < lambda_V)
    (hsxi : 0 ≤ sxi2) (hVn : 0 < V_news) (hS : 0 ≤ S)
    (hpos : 0 < sxi2 ∨ 0 < S)
    (hV1 : 0 ≤ V1) (hV : V1 < V2) :
    caraLambda a_bar (A_eff A0 lambda_V V2) sxi2 V_news S - delta <
      caraLambda a_bar (A_eff A0 lambda_V V1) sxi2 V_news S - delta := by
  have hlt := lambda_ret_strict_anti_in_funding a_bar A0 lambda_V sxi2 V_news S V1 V2
    ha hA0 hlam hsxi hVn hS hpos hV1 hV
  linarith

/-- 7. Characterization of the maximum tolerable funding stress `V < (A_max - A0) / lambda_V`
preserving `caraLambda > 0`. -/
theorem funding_stress_preserves_fold_pos_iff
    (a_bar A0 lambda_V sxi2 V_news S A_max V : ℝ)
    (ha : a_bar < 1) (hA0 : 0 ≤ A0) (hlam : 0 < lambda_V)
    (hsxi : 0 ≤ sxi2) (hVn : 0 < V_news) (hS : 0 ≤ S)
    (hpos : 0 < sxi2 ∨ 0 < S)
    (hAmax_pos : 0 < A_max)
    (hAmax_root : caraLambda a_bar A_max sxi2 V_news S = 0)
    (hV : 0 ≤ V) :
    0 < caraLambda a_bar (A_eff A0 lambda_V V) sxi2 V_news S ↔
      V < (A_max - A0) / lambda_V := by
  set A := A_eff A0 lambda_V V
  have hA_nn : 0 ≤ A := add_nonneg hA0 (mul_nonneg hlam.le hV)
  have h1ma : 0 < 1 - a_bar := by linarith
  have hsum_pos : 0 < A + A_max := by linarith
  have hfac_pos : 0 < sxi2 * (A + A_max) + (1 - a_bar) * S := by
    rcases hpos with hs | hS_pos
    · have : 0 < sxi2 * (A + A_max) := mul_pos hs hsum_pos
      have : 0 ≤ (1 - a_bar) * S := mul_nonneg h1ma.le hS
      linarith
    · have : 0 ≤ sxi2 * (A + A_max) := mul_nonneg hsxi hsum_pos.le
      have : 0 < (1 - a_bar) * S := mul_pos h1ma hS_pos
      linarith
  have hdiff : caraLambda a_bar A sxi2 V_news S =
      4 * V_news * (A_max - A) * (sxi2 * (A + A_max) + (1 - a_bar) * S) := by
    have h1 := caraLambda_diff_in_A a_bar A A_max sxi2 V_news S
    linarith
  have hcoeff_pos : 0 < 4 * V_news * (sxi2 * (A + A_max) + (1 - a_bar) * S) := by
    positivity
  have hA_lt_iff : A < A_max ↔ V < (A_max - A0) / lambda_V := by
    rw [lt_div_iff₀ hlam]
    change A0 + lambda_V * V < A_max ↔ V * lambda_V < A_max - A0
    constructor <;> intro h <;> linarith
  rw [← hA_lt_iff, hdiff]
  constructor
  · intro hpos_lam
    have hmul : 0 < (A_max - A) * (4 * V_news * (sxi2 * (A + A_max) + (1 - a_bar) * S)) := by
      linarith
    have hsub : 0 < A_max - A := (mul_pos_iff_of_pos_right hcoeff_pos).mp hmul
    linarith
  · intro hlt
    have hsub : 0 < A_max - A := by linarith
    have hmul : 0 < (A_max - A) * (4 * V_news * (sxi2 * (A + A_max) + (1 - a_bar) * S)) :=
      mul_pos hsub hcoeff_pos
    linarith

/-- 8. Dealer spread / return variance `V_dealer` increases strictly when price impact `kappa`
and feedback `B_M` rise under funding stress. -/
theorem dealer_spread_widening_under_funding
    (V_news kappa1 kappa2 sxi2 B_M1 B_M2 : ℝ)
    (hVn : 0 ≤ V_news) (hsxi : 0 < sxi2)
    (hk1 : 0 ≤ kappa1) (hk : kappa1 < kappa2)
    (hB12 : B_M1 ≤ B_M2) (hB2 : B_M2 < 1) :
    V_dealer V_news kappa1 sxi2 B_M1 < V_dealer V_news kappa2 sxi2 B_M2 := by
  unfold V_dealer
  have h1mB2_pos : 0 < 1 - B_M2 := by linarith
  have h1mB1_pos : 0 < 1 - B_M1 := by linarith
  have hden2_pos : 0 < (1 - B_M2) ^ 2 := sq_pos_of_pos h1mB2_pos
  have hden1_pos : 0 < (1 - B_M1) ^ 2 := sq_pos_of_pos h1mB1_pos
  have hden_le : (1 - B_M2) ^ 2 ≤ (1 - B_M1) ^ 2 := by nlinarith
  have hnum_lt : V_news + kappa1 ^ 2 * sxi2 < V_news + kappa2 ^ 2 * sxi2 := by
    have hk_sq : kappa1 ^ 2 < kappa2 ^ 2 := by nlinarith
    nlinarith
  have hnum1_nn : 0 ≤ V_news + kappa1 ^ 2 * sxi2 := by positivity
  rw [div_lt_div_iff₀ hden1_pos hden2_pos]
  nlinarith

end FundingFoldMonotonicity
