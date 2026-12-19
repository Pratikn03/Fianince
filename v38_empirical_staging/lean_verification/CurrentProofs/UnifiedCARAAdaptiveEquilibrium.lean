import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unified One-Model Equilibrium: Coupled Endogenous CARA / LQG-DREE + Adaptive Co-Evolution

Machine-checked algebraic foundations for Section 6.6 (Unified One-Model Equilibrium):
  1. Calm-branch root `kappa_minus` solves the exact endogenous CARA quadratic.
  2. Positivity of `kappa_minus` and strict `B_M < 1` on the calm branch.
  3. Strict monotonicity of endogenous dealer impact `kappa_minus(S)` and feedback
     multiplier `B_M(S) = kappa_minus(S) * S` as adaptive desks expand `S`.
  4. Exact vanishing of `Lambda_ret` at the VaR-constrained fold `S_fold(A_eff)` and
     strict contraction of `S_fold` under VaR tightening (`A_1 < A_2`).
  5. Exact K=2 observational equivalence at `w_2 = 0` and slow-horizon budget leverage
     `(1 - r_2)⁻¹ > (1 - r_1)⁻¹` when dormant slow desks awaken (`w_2 > 0`).
-/

namespace UnifiedCARAAdaptive

noncomputable def caraC2 (a_bar A_eff sxi2 S : ℝ) : ℝ :=
  A_eff * sxi2 + (1 - a_bar) * S

noncomputable def caraLambda (a_bar A_eff sxi2 V_news S : ℝ) : ℝ :=
  (1 - a_bar) ^ 2 - 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news)

noncomputable def kappaMinus (a_bar A_eff sxi2 V_news S : ℝ) : ℝ :=
  ((1 - a_bar) - Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)) /
    (2 * caraC2 a_bar A_eff sxi2 S)

noncomputable def feedbackBM (a_bar A_eff sxi2 V_news S : ℝ) : ℝ :=
  kappaMinus a_bar A_eff sxi2 V_news S * S

noncomputable def sFold (a_bar A_eff sxi2 V_news : ℝ) : ℝ :=
  (1 - a_bar) / (4 * A_eff * V_news) - A_eff * sxi2 / (1 - a_bar)

noncomputable def mergedBudgetK2 (w1 w2 r1 r2 : ℝ) : ℝ :=
  w1 / (1 - r1) + w2 / (1 - r2)

/-- 1. Calm-branch root `kappaMinus` satisfies the exact CARA equilibrium quadratic. -/
theorem unified_cara_quadratic_root
    (a_bar A_eff sxi2 V_news S : ℝ)
    (hc2 : caraC2 a_bar A_eff sxi2 S ≠ 0)
    (hLam : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S) :
    caraC2 a_bar A_eff sxi2 S * (kappaMinus a_bar A_eff sxi2 V_news S) ^ 2
      - (1 - a_bar) * kappaMinus a_bar A_eff sxi2 V_news S
      + A_eff * V_news = 0 := by
  unfold kappaMinus
  have hsq : Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) ^ 2 =
      caraLambda a_bar A_eff sxi2 V_news S := Real.sq_sqrt hLam
  have h2c2 : 2 * caraC2 a_bar A_eff sxi2 S ≠ 0 := mul_ne_zero two_ne_zero hc2
  field_simp [hc2, h2c2]
  have hL : caraLambda a_bar A_eff sxi2 V_news S =
      (1 - a_bar) ^ 2 - 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news) := rfl
  nlinarith [hsq, hL]

/-- 2. Calm-branch price impact `kappaMinus` is strictly positive on the calm branch. -/
theorem unified_cara_calm_branch_pos
    (a_bar A_eff sxi2 V_news S : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news)
    (hc2 : 0 < caraC2 a_bar A_eff sxi2 S)
    (hLam : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S) :
    0 < kappaMinus a_bar A_eff sxi2 V_news S := by
  unfold kappaMinus
  apply div_pos _ (by linarith)
  have h1ma : 0 < 1 - a_bar := by linarith
  have hlt : caraLambda a_bar A_eff sxi2 V_news S < (1 - a_bar) ^ 2 := by
    unfold caraLambda
    have hprod : 0 < 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news) := by positivity
    linarith
  have hsqrt : Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) < 1 - a_bar := by
    rw [← Real.sqrt_sq (le_of_lt h1ma)]
    exact Real.sqrt_lt_sqrt hLam hlt
  linarith

/-- 3. On the calm branch with `S > 0`, the equilibrium multiplier `B_M = kappaMinus * S < 1`. -/
theorem unified_cara_BM_lt_one
    (a_bar A_eff sxi2 V_news S : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hsxi : 0 < sxi2) (hS : 0 < S)
    (_hLam : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S) :
    feedbackBM a_bar A_eff sxi2 V_news S < 1 := by
  unfold feedbackBM kappaMinus
  have h1ma : 0 < 1 - a_bar := by linarith
  have hc2 : 0 < caraC2 a_bar A_eff sxi2 S := by
    unfold caraC2; positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) := Real.sqrt_nonneg _
  rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
  unfold caraC2
  nlinarith [mul_pos hA hsxi, mul_pos h1ma hS]

/-- 4. Exact monotonicity of endogenous dealer impact `kappaMinus` in feedback budget `S`:
    as adaptive desks expand `S1 < S2` on the calm branch, `kappaMinus S1 < kappaMinus S2`. -/
theorem unified_cara_kappa_strict_mono
    (a_bar A_eff sxi2 V_news S1 S2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news)
    (hc2_1 : 0 < caraC2 a_bar A_eff sxi2 S1)
    (hS : S1 < S2)
    (hLam2 : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S2) :
    kappaMinus a_bar A_eff sxi2 V_news S1 < kappaMinus a_bar A_eff sxi2 V_news S2 := by
  have h1ma : 0 < 1 - a_bar := by linarith
  have hc2_lt : caraC2 a_bar A_eff sxi2 S1 < caraC2 a_bar A_eff sxi2 S2 := by
    unfold caraC2; nlinarith
  have hc2_2 : 0 < caraC2 a_bar A_eff sxi2 S2 := by linarith
  have hLam_gt : caraLambda a_bar A_eff sxi2 V_news S2 < caraLambda a_bar A_eff sxi2 V_news S1 := by
    unfold caraLambda
    have hAV : 0 < A_eff * V_news := mul_pos hA hV
    nlinarith
  have hLam1 : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S1 := by linarith
  -- Rationalize: kappaMinus(S) = 2 * A_eff * V_news / ((1 - a_bar) + sqrt(Lambda(S)))
  have hrat : ∀ S, 0 < caraC2 a_bar A_eff sxi2 S → 0 ≤ caraLambda a_bar A_eff sxi2 V_news S →
      kappaMinus a_bar A_eff sxi2 V_news S =
        (2 * (A_eff * V_news)) / ((1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)) := by
    intro S hc2 hL
    unfold kappaMinus
    have hden_pos : 0 < (1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) := by
      have := Real.sqrt_nonneg (caraLambda a_bar A_eff sxi2 V_news S); linarith
    rw [div_eq_div_iff (by linarith) (ne_of_gt hden_pos)]
    have hsq : Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) ^ 2 =
        caraLambda a_bar A_eff sxi2 V_news S := Real.sq_sqrt hL
    have hLdef : caraLambda a_bar A_eff sxi2 V_news S =
        (1 - a_bar) ^ 2 - 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news) := rfl
    nlinarith [hsq, hLdef]
  rw [hrat S1 hc2_1 hLam1, hrat S2 hc2_2 hLam2]
  have hnum : 0 < 2 * (A_eff * V_news) := by positivity
  have hsqrt_lt : Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S2) <
      Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S1) :=
    Real.sqrt_lt_sqrt hLam2 hLam_gt
  have hd2 : 0 < (1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S2) := by
    have := Real.sqrt_nonneg (caraLambda a_bar A_eff sxi2 V_news S2); linarith
  exact div_lt_div_of_pos_left hnum hd2 (by linarith)

/-- 5. Feedback multiplier `B_M(S) = kappaMinus(S) * S` is strictly increasing on `0 ≤ S1 < S2`. -/
theorem unified_cara_BM_strict_mono
    (a_bar A_eff sxi2 V_news S1 S2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news)
    (hc2_1 : 0 < caraC2 a_bar A_eff sxi2 S1)
    (hS1 : 0 ≤ S1) (hS : S1 < S2)
    (hLam2 : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S2) :
    feedbackBM a_bar A_eff sxi2 V_news S1 < feedbackBM a_bar A_eff sxi2 V_news S2 := by
  unfold feedbackBM
  have hk_lt := unified_cara_kappa_strict_mono a_bar A_eff sxi2 V_news S1 S2 ha hA hV hc2_1 hS hLam2
  have hLam1 : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S1 := by
    unfold caraLambda caraC2 at *
    have h1ma : 0 < 1 - a_bar := by linarith
    have hAV : 0 < A_eff * V_news := mul_pos hA hV
    have hdiff : 0 < (1 - a_bar) * (S2 - S1) * (A_eff * V_news) := by positivity
    nlinarith
  have hk1_pos := unified_cara_calm_branch_pos a_bar A_eff sxi2 V_news S1 ha hA hV hc2_1 hLam1
  have hk2_pos : 0 < kappaMinus a_bar A_eff sxi2 V_news S2 := by linarith
  nlinarith

/-- 6. Exact vanishing of `caraLambda` at the VaR-constrained fold budget `sFold`. -/
theorem unified_cara_fold_exact_zero
    (a_bar A_eff sxi2 V_news : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news) :
    caraLambda a_bar A_eff sxi2 V_news (sFold a_bar A_eff sxi2 V_news) = 0 := by
  unfold caraLambda caraC2 sFold
  have h1ma : 1 - a_bar ≠ 0 := by linarith
  have hAV : A_eff * V_news ≠ 0 := ne_of_gt (mul_pos hA hV)
  field_simp [h1ma, hAV]
  ring

/-- 7. Tightening VaR shadow price (`A1 < A2`) strictly shrinks the liquidity-fold budget `sFold`. -/
theorem unified_cara_var_fold_shrinks
    (a_bar A1 A2 sxi2 V_news : ℝ)
    (ha : a_bar < 1) (hA1 : 0 < A1) (hA12 : A1 < A2) (hsxi : 0 < sxi2) (hV : 0 < V_news) :
    sFold a_bar A2 sxi2 V_news < sFold a_bar A1 sxi2 V_news := by
  unfold sFold
  have h1ma : 0 < 1 - a_bar := by linarith
  have hA2 : 0 < A2 := by linarith
  have hterm1 : (1 - a_bar) / (4 * A2 * V_news) < (1 - a_bar) / (4 * A1 * V_news) :=
    div_lt_div_of_pos_left h1ma (by positivity) (by nlinarith)
  have hterm2 : A1 * sxi2 / (1 - a_bar) < A2 * sxi2 / (1 - a_bar) :=
    div_lt_div_of_pos_right (by nlinarith) h1ma
  linarith

/-- 8. Exact K=2 observational equivalence at `w2 = 0`: dormant slow desks leave the merged
    budget, endogenous dealer impact `kappaMinus`, and `caraLambda` completely invariant. -/
theorem unified_k2_dormant_observational_eq
    (a_bar A_eff sxi2 V_news w1 r1 r2 : ℝ) :
    mergedBudgetK2 w1 0 r1 r2 = w1 / (1 - r1) ∧
    kappaMinus a_bar A_eff sxi2 V_news (mergedBudgetK2 w1 0 r1 r2) =
      kappaMinus a_bar A_eff sxi2 V_news (w1 / (1 - r1)) := by
  unfold mergedBudgetK2
  simp

/-- 9. Slow-horizon budget leverage: for `r1 < r2 < 1`, waking slow desks (`w2 > 0`)
    strictly expands the CARA feedback budget with higher leverage `(1 - r2)⁻¹ > (1 - r1)⁻¹`. -/
theorem unified_k2_slow_horizon_leverage
    (w1 w2 r1 r2 : ℝ)
    (hr12 : r1 < r2) (hr2 : r2 < 1) (hw2 : 0 < w2) :
    1 / (1 - r1) < 1 / (1 - r2) ∧
    mergedBudgetK2 w1 0 r1 r2 < mergedBudgetK2 w1 w2 r1 r2 := by
  have h1mr2 : 0 < 1 - r2 := by linarith
  have h1mr1 : 0 < 1 - r1 := by linarith
  constructor
  · exact div_lt_div_of_pos_left one_pos h1mr2 (by linarith)
  · unfold mergedBudgetK2
    simp only [zero_div, add_zero]
    linarith [div_pos hw2 h1mr2]

end UnifiedCARAAdaptive
