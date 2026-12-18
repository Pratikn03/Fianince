import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CurrentProofs.MasterEquationFlashCrash

/-!
# Structural Identifiability of the Two-Stage Whittle-GMM / Kalman Estimator

Machine-checked Lean 4.34.1 theorems for:
1. `ar1_whittle_spectrum_injective`: AR(1) lag-0 and lag-1 autocovariance injectivity.
2. `impact_kappa_identified_from_flow_cov`: Stage-2 flow-covariance identification of `kappa`.
3. `merged_budget_identified_from_k`: Non-vacuous identification of class decay rates `r_k`,
   class weights `w_k`, and merged budget `S_M = ∑ w_k / (1 - r_k)` from observable
   class-tagged state-persistence and flow-signal covariance moments.
4. `calm_branch_kappa_injective_in_S`: Strict injectivity of equilibrium impact `kappaMinus`
   with respect to aggregate feedback budget `S` on the calm principal branch.
5. `untagged_budget_nonidentifiability_fiber`: Without class tags (`K = 2`, `r_0 ≠ r_1`),
   an infinite linear fiber of distinct class weights `(w_0', w_1') ≠ (w_0, w_1)` preserves
   `mergedBudget`, `caraLambda`, and `kappaMinus` identically.
6. `calm_kappa_lipschitz_in_S_and_A`: Calm-domain Lipschitz bound for `kappaMinus`.
7. `lambda_ret_lipschitz_in_theta` & `plugin_estimator_error_transfer`: Explicit Lipschitz
   plug-in error bounds on `caraLambda`.
8. `safe_certifiable_margin_preservation` & `cat_aggregation_preserves_identified_S`:
   Finite-sample certifiable fold safety and CCID/CAT cluster aggregation invariance.
-/

namespace TwoStageIdentifiability

open MasterEquationFlashCrash
open scoped BigOperators

noncomputable def ar1Gamma0 (a sigma2 : ℝ) : ℝ :=
  sigma2 / (1 - a ^ 2)

noncomputable def ar1Gamma1 (a sigma2 : ℝ) : ℝ :=
  a * ar1Gamma0 a sigma2

noncomputable def mergedBudget {K : ℕ} (w r : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k / (1 - r k)

noncomputable def lipConstS (a_bar A_bar V_news : ℝ) : ℝ :=
  4 * (1 - a_bar) * A_bar * V_news

noncomputable def lipConstA (a_bar A_bar sxi2 V_news S_bar : ℝ) : ℝ :=
  4 * V_news * (2 * sxi2 * A_bar + (1 - a_bar) * S_bar)

noncomputable def catClusterWeight {N K : ℕ} (cluster : Fin N → Fin K)
    (w_ind : Fin N → ℝ) (k : Fin K) : ℝ :=
  ∑ i : Fin N, if cluster i = k then w_ind i else 0

/-- 1. Exact AR(1) lag-0 and lag-1 autocovariance matching uniquely identifies
persistence `a` and innovation variance `sigma^2`. -/
theorem ar1_whittle_spectrum_injective
    (a1 a2 sigma1_sq sigma2_sq : ℝ)
    (ha2 : a2 ^ 2 < 1)
    (hg0_pos : 0 < ar1Gamma0 a1 sigma1_sq)
    (hg0_eq : ar1Gamma0 a1 sigma1_sq = ar1Gamma0 a2 sigma2_sq)
    (hg1_eq : ar1Gamma1 a1 sigma1_sq = ar1Gamma1 a2 sigma2_sq) :
    a1 = a2 ∧ sigma1_sq = sigma2_sq := by
  have ha_eq : a1 = a2 := by
    unfold ar1Gamma1 at hg1_eq
    rw [← hg0_eq] at hg1_eq
    exact mul_right_cancel₀ (ne_of_gt hg0_pos) hg1_eq
  refine ⟨ha_eq, ?_⟩
  unfold ar1Gamma0 at hg0_eq
  rw [ha_eq] at hg0_eq
  have hden : 1 - a2 ^ 2 ≠ 0 := by linarith
  rw [div_eq_div_iff hden hden] at hg0_eq
  exact mul_right_cancel₀ hden hg0_eq

/-- 2. Stage-2 flow-covariance ratio uniquely identifies price impact `kappa`
whenever `Var(u_t) > 0` and `Cov(eps_t, u_t) = 0`. -/
theorem impact_kappa_identified_from_flow_cov
    (cov_xu cov_eu var_u kappa : ℝ)
    (hvar : 0 < var_u)
    (hcov : cov_xu = kappa * var_u + cov_eu)
    (horth : cov_eu = 0) :
    cov_xu / var_u = kappa := by
  rw [hcov, horth, add_zero]
  exact mul_div_cancel_right₀ kappa (ne_of_gt hvar)

/-- 3. Non-vacuous Stage-2 moment identifiability of class tuples `(w_k, r_k)` and
merged feedback budget `S_M = ∑ w_k / (1 - r_k)`:
given observable class-level state variance `var_m k > 0`, non-degenerate lag-1
persistence denominator `denom_r k ≠ 0`, observable lag-1 state moment
`mom_r k = r_k * denom_r k`, and orthogonal flow-signal covariance
`cov_um k = w_k * var_m k`, any two parameter tuples `(w1, r1)` and `(w2, r2)`
matching the observable moments `(mom_r, cov_um)` satisfy `r1 = r2`, `w1 = w2`,
and `mergedBudget w1 r1 = mergedBudget w2 r2 = ∑ (cov_um k / var_m k) / (1 - mom_r k / denom_r k)`. -/
theorem merged_budget_identified_from_k
    {K : ℕ} (w1 w2 r1 r2 mom_r denom_r cov_um var_m : Fin K → ℝ)
    (hden : ∀ k, denom_r k ≠ 0)
    (hvar : ∀ k, 0 < var_m k)
    (hr1_mom : ∀ k, mom_r k = r1 k * denom_r k)
    (hr2_mom : ∀ k, mom_r k = r2 k * denom_r k)
    (hw1_cov : ∀ k, cov_um k = w1 k * var_m k)
    (hw2_cov : ∀ k, cov_um k = w2 k * var_m k) :
    (∀ k, r1 k = r2 k) ∧
      (∀ k, w1 k = w2 k) ∧
      mergedBudget w1 r1 = mergedBudget w2 r2 ∧
      mergedBudget w1 r1 =
        ∑ k : Fin K, (cov_um k / var_m k) / (1 - mom_r k / denom_r k) := by
  have hr_eq : ∀ k, r1 k = r2 k := by
    intro k
    have heq : r1 k * denom_r k = r2 k * denom_r k := by
      rw [← hr1_mom k, ← hr2_mom k]
    exact mul_right_cancel₀ (hden k) heq
  have hw_eq : ∀ k, w1 k = w2 k := by
    intro k
    have heq : w1 k * var_m k = w2 k * var_m k := by
      rw [← hw1_cov k, ← hw2_cov k]
    exact mul_right_cancel₀ (ne_of_gt (hvar k)) heq
  refine ⟨hr_eq, hw_eq, ?_, ?_⟩
  · unfold mergedBudget
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hw_eq k, hr_eq k]
  · unfold mergedBudget
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrk : mom_r k / denom_r k = r1 k := by
      rw [hr1_mom k]
      exact mul_div_cancel_right₀ (r1 k) (hden k)
    have hwk : cov_um k / var_m k = w1 k := by
      rw [hw1_cov k]
      exact mul_div_cancel_right₀ (w1 k) (ne_of_gt (hvar k))
    rw [hrk, hwk]

/-- 4. Calm-branch injectivity of equilibrium dealer impact `kappaMinus` in `S`:
on the calm principal branch (`caraLambda >= 0`, `caraC2 > 0`, `a_bar < 1`, `A_eff > 0`,
`V_news > 0`), equal equilibrium price impact `kappaMinus(S1) = kappaMinus(S2)` uniquely
identifies the aggregate feedback budget `S1 = S2`. -/
theorem calm_branch_kappa_injective_in_S
    (a_bar A_eff sxi2 V_news S1 S2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news)
    (hc2_1 : 0 < caraC2 a_bar A_eff sxi2 S1)
    (hc2_2 : 0 < caraC2 a_bar A_eff sxi2 S2)
    (hLam1 : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S1)
    (hLam2 : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S2)
    (hkap : kappaMinus a_bar A_eff sxi2 V_news S1 = kappaMinus a_bar A_eff sxi2 V_news S2) :
    S1 = S2 := by
  have h1ma : 0 < 1 - a_bar := by linarith
  have hnum_pos : 0 < 2 * (A_eff * V_news) := by positivity
  rw [kappaMinus_rationalized a_bar A_eff sxi2 V_news S1 ha hc2_1 hLam1,
      kappaMinus_rationalized a_bar A_eff sxi2 V_news S2 ha hc2_2 hLam2] at hkap
  set s1 := Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S1)
  set s2 := Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S2)
  have hd1 : 0 < (1 - a_bar) + s1 := by linarith [Real.sqrt_nonneg (caraLambda a_bar A_eff sxi2 V_news S1)]
  have hd2 : 0 < (1 - a_bar) + s2 := by linarith [Real.sqrt_nonneg (caraLambda a_bar A_eff sxi2 V_news S2)]
  rw [div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)] at hkap
  have hden_eq : (1 - a_bar) + s2 = (1 - a_bar) + s1 :=
    mul_left_cancel₀ (ne_of_gt hnum_pos) hkap
  have hs_eq : s1 = s2 := by linarith
  have hLam_eq : caraLambda a_bar A_eff sxi2 V_news S1 = caraLambda a_bar A_eff sxi2 V_news S2 := by
    calc
      caraLambda a_bar A_eff sxi2 V_news S1 = s1 ^ 2 := (Real.sq_sqrt hLam1).symm
      _ = s2 ^ 2 := by rw [hs_eq]
      _ = caraLambda a_bar A_eff sxi2 V_news S2 := Real.sq_sqrt hLam2
  have hdiff := caraLambda_diff_formula a_bar A_eff sxi2 V_news S1 S2
  rw [hLam_eq, sub_self] at hdiff
  have hcoef : 0 < 4 * (1 - a_bar) * (A_eff * V_news) := by positivity
  have hsub_zero : S2 - S1 = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with hc | hs
    · exfalso; exact (ne_of_gt hcoef) hc
    · exact hs
  linarith

/-- 5. Untagged compositional non-identifiability fiber (`K = 2`):
without class-tagged flow moments, shifting weights along `(w_0 + δ(1 - r_0), w_1 - δ(1 - r_1))`
for any `δ ≠ 0` (`r_0 < 1, r_1 < 1`) yields a distinct weight vector while leaving
`mergedBudget`, `caraLambda`, and `kappaMinus` identically unchanged. -/
theorem untagged_budget_nonidentifiability_fiber
    (w r : Fin 2 → ℝ) (delta a_bar A_eff sxi2 V_news : ℝ)
    (hr0 : r 0 < 1) (hr1 : r 1 < 1) (hdel : delta ≠ 0) :
    let w' : Fin 2 → ℝ := fun k =>
      if k = 0 then w 0 + delta * (1 - r 0) else w 1 - delta * (1 - r 1)
    w' 0 ≠ w 0 ∧
      mergedBudget w' r = mergedBudget w r ∧
      caraLambda a_bar A_eff sxi2 V_news (mergedBudget w' r) =
        caraLambda a_bar A_eff sxi2 V_news (mergedBudget w r) ∧
      kappaMinus a_bar A_eff sxi2 V_news (mergedBudget w' r) =
        kappaMinus a_bar A_eff sxi2 V_news (mergedBudget w r) := by
  intro w'
  have h1mr0 : 1 - r 0 ≠ 0 := by linarith
  have h1mr1 : 1 - r 1 ≠ 0 := by linarith
  have hw0_ne : w' 0 ≠ w 0 := by
    dsimp [w']
    intro heq
    have hmul : delta * (1 - r 0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hd | hr
    · exact hdel hd
    · exact h1mr0 hr
  have hS_eq : mergedBudget w' r = mergedBudget w r := by
    have hw'0 : w' 0 = w 0 + delta * (1 - r 0) := if_pos rfl
    have hw'1 : w' 1 = w 1 - delta * (1 - r 1) := if_neg (by decide)
    unfold mergedBudget
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hw'0, hw'1]
    field_simp [h1mr0, h1mr1]
    ring
  refine ⟨hw0_ne, hS_eq, ?_, ?_⟩ <;> rw [hS_eq]

/-- 6. Calm-domain Lipschitz bound for `kappaMinus` in `S` when `caraLambda ≥ delta > 0`. -/
theorem calm_kappa_lipschitz_in_S_and_A
    (a_bar A_eff sxi2 V_news delta S1 S2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news) (hdel : 0 < delta)
    (hc2_1 : 0 < caraC2 a_bar A_eff sxi2 S1)
    (hc2_2 : 0 < caraC2 a_bar A_eff sxi2 S2)
    (hLam1 : delta ≤ caraLambda a_bar A_eff sxi2 V_news S1)
    (hLam2 : delta ≤ caraLambda a_bar A_eff sxi2 V_news S2) :
    |kappaMinus a_bar A_eff sxi2 V_news S1 - kappaMinus a_bar A_eff sxi2 V_news S2| ≤
      kappaLipConst a_bar A_eff V_news delta * |S1 - S2| := by
  have h := kappaMinus_lipschitz_calm a_bar A_eff sxi2 V_news delta S1 S2
    ha hA hV hdel hc2_1 hc2_2 hLam1 hLam2
  rw [abs_sub_comm (kappaMinus a_bar A_eff sxi2 V_news S1), abs_sub_comm S1 S2]
  exact h

/-- 7. Explicit Lipschitz bound on `caraLambda(S, A)` over a bounded parameter box. -/
theorem lambda_ret_lipschitz_in_theta
    (a_bar A_bar sxi2 V_news S_bar A1 A2 S1 S2 : ℝ)
    (ha : a_bar < 1) (hsxi : 0 ≤ sxi2) (hVn : 0 ≤ V_news)
    (hA1_lo : 0 ≤ A1) (hA1_hi : A1 ≤ A_bar)
    (hA2_lo : 0 ≤ A2) (hA2_hi : A2 ≤ A_bar)
    (hS2_lo : 0 ≤ S2) (hS2_hi : S2 ≤ S_bar) :
    |caraLambda a_bar A1 sxi2 V_news S1 - caraLambda a_bar A2 sxi2 V_news S2| ≤
      lipConstS a_bar A_bar V_news * |S1 - S2| +
        lipConstA a_bar A_bar sxi2 V_news S_bar * |A1 - A2| := by
  have h1ma : 0 ≤ 1 - a_bar := by linarith
  have hsplit : caraLambda a_bar A1 sxi2 V_news S1 - caraLambda a_bar A2 sxi2 V_news S2 =
      (caraLambda a_bar A1 sxi2 V_news S1 - caraLambda a_bar A1 sxi2 V_news S2) +
        (caraLambda a_bar A1 sxi2 V_news S2 - caraLambda a_bar A2 sxi2 V_news S2) := by
    ring
  rw [hsplit]
  have htri := abs_add_le
    (caraLambda a_bar A1 sxi2 V_news S1 - caraLambda a_bar A1 sxi2 V_news S2)
    (caraLambda a_bar A1 sxi2 V_news S2 - caraLambda a_bar A2 sxi2 V_news S2)
  have hS_id : caraLambda a_bar A1 sxi2 V_news S1 - caraLambda a_bar A1 sxi2 V_news S2 =
      4 * (1 - a_bar) * A1 * V_news * (S2 - S1) := by
    unfold caraLambda caraC2
    ring
  have hS_bd : |caraLambda a_bar A1 sxi2 V_news S1 - caraLambda a_bar A1 sxi2 V_news S2| ≤
      lipConstS a_bar A_bar V_news * |S1 - S2| := by
    rw [hS_id, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm S2 S1]
    unfold lipConstS
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h4 : 0 ≤ 4 * (1 - a_bar) := by linarith
    have hle1 : 4 * (1 - a_bar) * A1 ≤ 4 * (1 - a_bar) * A_bar :=
      mul_le_mul_of_nonneg_left hA1_hi h4
    exact mul_le_mul_of_nonneg_right hle1 hVn
  have hA_id : caraLambda a_bar A1 sxi2 V_news S2 - caraLambda a_bar A2 sxi2 V_news S2 =
      4 * V_news * (sxi2 * (A1 + A2) + (1 - a_bar) * S2) * (A2 - A1) := by
    unfold caraLambda caraC2
    ring
  have hA_bd : |caraLambda a_bar A1 sxi2 V_news S2 - caraLambda a_bar A2 sxi2 V_news S2| ≤
      lipConstA a_bar A_bar sxi2 V_news S_bar * |A1 - A2| := by
    have hfac_nn : 0 ≤ 4 * V_news * (sxi2 * (A1 + A2) + (1 - a_bar) * S2) := by
      have : 0 ≤ A1 + A2 := by linarith
      positivity
    rw [hA_id, abs_mul, abs_of_nonneg hfac_nn, abs_sub_comm A2 A1]
    unfold lipConstA
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsum : A1 + A2 ≤ 2 * A_bar := by linarith
    have h1 : sxi2 * (A1 + A2) ≤ 2 * sxi2 * A_bar := by nlinarith
    have h2 : (1 - a_bar) * S2 ≤ (1 - a_bar) * S_bar :=
      mul_le_mul_of_nonneg_left hS2_hi h1ma
    linarith
  linarith

/-- 8. Plug-in estimator error transfer: estimation errors `eps_S, eps_A` propagate
linearly into `caraLambda` via `lipConstS` and `lipConstA`. -/
theorem plugin_estimator_error_transfer
    (a_bar A_bar sxi2 V_news S_bar A_hat A S_hat S eps_S eps_A : ℝ)
    (ha : a_bar < 1) (hsxi : 0 ≤ sxi2) (hVn : 0 ≤ V_news)
    (hA_bar : 0 ≤ A_bar) (hS_bar : 0 ≤ S_bar)
    (hAh_lo : 0 ≤ A_hat) (hAh_hi : A_hat ≤ A_bar)
    (hA_lo : 0 ≤ A) (hA_hi : A ≤ A_bar)
    (hS_lo : 0 ≤ S) (hS_hi : S ≤ S_bar)
    (herr_S : |S_hat - S| ≤ eps_S)
    (herr_A : |A_hat - A| ≤ eps_A) :
    |caraLambda a_bar A_hat sxi2 V_news S_hat - caraLambda a_bar A sxi2 V_news S| ≤
      lipConstS a_bar A_bar V_news * eps_S +
        lipConstA a_bar A_bar sxi2 V_news S_bar * eps_A := by
  have hlip := lambda_ret_lipschitz_in_theta a_bar A_bar sxi2 V_news S_bar A_hat A S_hat S
    ha hsxi hVn hAh_lo hAh_hi hA_lo hA_hi hS_lo hS_hi
  have h1ma : 0 ≤ 1 - a_bar := by linarith
  have hCS_nn : 0 ≤ lipConstS a_bar A_bar V_news := by
    unfold lipConstS
    positivity
  have hCA_nn : 0 ≤ lipConstA a_bar A_bar sxi2 V_news S_bar := by
    unfold lipConstA
    positivity
  have hS_mul : lipConstS a_bar A_bar V_news * |S_hat - S| ≤
      lipConstS a_bar A_bar V_news * eps_S :=
    mul_le_mul_of_nonneg_left herr_S hCS_nn
  have hA_mul : lipConstA a_bar A_bar sxi2 V_news S_bar * |A_hat - A| ≤
      lipConstA a_bar A_bar sxi2 V_news S_bar * eps_A :=
    mul_le_mul_of_nonneg_left herr_A hCA_nn
  linarith

/-- 9. Safe certifiable margin preservation: if the plug-in estimate clears
`delta + C_S * eps_S + C_A * eps_A`, then the true discriminant is at least `delta > 0`. -/
theorem safe_certifiable_margin_preservation
    (Lambda_hat Lambda_true delta C_S C_A eps_S eps_A : ℝ)
    (hdel : 0 < delta)
    (hcert : delta + C_S * eps_S + C_A * eps_A ≤ Lambda_hat)
    (herr : |Lambda_hat - Lambda_true| ≤ C_S * eps_S + C_A * eps_A) :
    delta ≤ Lambda_true ∧ 0 < Lambda_true := by
  have hdiff : Lambda_hat - Lambda_true ≤ C_S * eps_S + C_A * eps_A :=
    (abs_le.mp herr).2
  have h1 : delta ≤ Lambda_true := by linarith
  exact ⟨h1, lt_of_lt_of_le hdel h1⟩

/-- 10. CAT beneficial-owner aggregation into `K` memory clusters leaves `S_M`
and `caraLambda` exactly invariant. -/
theorem cat_aggregation_preserves_identified_S
    {N K : ℕ} (cluster : Fin N → Fin K)
    (w_ind : Fin N → ℝ) (r_cluster : Fin K → ℝ)
    (a_bar A_eff sxi2 V_news : ℝ) :
    (∑ i : Fin N, w_ind i / (1 - r_cluster (cluster i)) =
      mergedBudget (catClusterWeight cluster w_ind) r_cluster) ∧
    (caraLambda a_bar A_eff sxi2 V_news
        (∑ i : Fin N, w_ind i / (1 - r_cluster (cluster i))) =
      caraLambda a_bar A_eff sxi2 V_news
        (mergedBudget (catClusterWeight cluster w_ind) r_cluster)) := by
  have hS : ∑ i : Fin N, w_ind i / (1 - r_cluster (cluster i)) =
      mergedBudget (catClusterWeight cluster w_ind) r_cluster := by
    unfold mergedBudget catClusterWeight
    symm
    calc
      ∑ k : Fin K, (∑ i : Fin N, if cluster i = k then w_ind i else 0) / (1 - r_cluster k)
          = ∑ k : Fin K, ∑ i : Fin N,
              (if cluster i = k then w_ind i else 0) / (1 - r_cluster k) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            exact Finset.sum_div _ _ _
      _ = ∑ k : Fin K, ∑ i : Fin N,
              (if cluster i = k then w_ind i / (1 - r_cluster k) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            refine Finset.sum_congr rfl ?_
            intro i _
            split_ifs <;> simp
      _ = ∑ i : Fin N, ∑ k : Fin K,
              (if cluster i = k then w_ind i / (1 - r_cluster k) else 0) := by
            exact Finset.sum_comm
      _ = ∑ i : Fin N, w_ind i / (1 - r_cluster (cluster i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp
  refine ⟨hS, ?_⟩
  rw [hS]

end TwoStageIdentifiability
