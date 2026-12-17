import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import CurrentProofs.UnifiedCARAAdaptiveEquilibrium

/-!
# Optimal Dynamic Mechanism Design for Algorithmic Supervision (Frontier 2)

Machine-checked foundations for Theorems 2A, 2B, and 2C:
  1. `smooth_c2_zero_deriv_marginal_profit_unchanged`: Any C² fee `tau` with
     `tau'(0) = 0` leaves the slow-desk marginal profit at `w = 0` equal to `C2`.
  2. `smooth_c2_zero_deriv_wakes_dormant_desk`: Whenever `C2 > 0` and `tau'(0) = 0`,
     there exists `w > 0` strictly improving over dormancy `w = 0`.
  3. `huber_L1_deadband_dormancy_immunity`: Under the Huber-L1 fee
     `tau*(u) = tau_lin * |u| + (1/2) * tau_quad * u^2`, the threshold
     `tau_lin >= |C2| / E_abs_y` locks all slow-horizon desks at `w = 0`.
  4. `huber_L1_preserves_cara_liquidity_fold`: Deadbanding slow desks (`W2 = 0`)
     strictly preserves `caraLambda > 0` on `[0, W1_star]` and strictly dominates
     any awakened slow-desk state `W2 > 0` in liquidity-fold margin.
  5. `falsification_proof_audit_ic`: Randomized audit probability
     `pi >= g_route / (F + c_R)` is necessary and sufficient for truthful reporting
     to dominate relabeling (Perez-Richet & Skreta 2022).
  6. `zero_pii_information_privacy_equivalence`: Class-aggregated CCID sufficient
     statistics preserve the exact merged kernel, feedback budget `S_M`, dealer
     price impact `kappaMinus`, and fold discriminant `caraLambda`.
  7. `pareto_trilemma_impossibility`: No zero-kink (`tau'(0) = 0`), zero-audit
     (`pi = 0`) mechanism can simultaneously deter relabeling (`g_route > 0`) and
     prevent dormant slow-desk awakening (`C2 > 0`).
-/

namespace OptimalSupervisoryMechanism

open UnifiedCARAAdaptive

/-- Expected slow-desk profit under a general fee `tau_exp : ℝ → ℝ` of weight `w`. -/
noncomputable def slowProfitGeneral (C2 c2 V2 : ℝ) (tau_exp : ℝ → ℝ) (w : ℝ) : ℝ :=
  w * C2 - (1 / 2 : ℝ) * c2 * w ^ 2 * V2 - tau_exp w

/-- Expected slow-desk profit on `w >= 0` under the Huber-L1 fee
    `tau*(u) = tau_lin * |u| + (1/2) * tau_quad * u^2`. -/
noncomputable def slowProfitHuber (C2 c2 V2 E_abs_y tau_lin tau_quad w : ℝ) : ℝ :=
  w * C2 - (1 / 2 : ℝ) * c2 * w ^ 2 * V2 - tau_lin * w * E_abs_y -
    (1 / 2 : ℝ) * tau_quad * w ^ 2 * V2

/-- 1. Smooth C^2 zero-derivative vulnerability: any fee with `tau'(0) = 0`
    leaves the marginal profit of a dormant desk at `w = 0` equal to `C2`. -/
theorem smooth_c2_zero_deriv_marginal_profit_unchanged
    (C2 c2 V2 : ℝ) (tau_exp : ℝ → ℝ)
    (htau : HasDerivAt tau_exp 0 0) :
    HasDerivAt (slowProfitGeneral C2 c2 V2 tau_exp) C2 0 := by
  have h1 : HasDerivAt (fun w : ℝ => w * C2) C2 0 := by
    simpa using HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) C2
  have h2 : HasDerivAt (fun w : ℝ => (1 / 2 : ℝ) * c2 * w ^ 2 * V2) 0 0 := by
    have hpow : HasDerivAt (fun w : ℝ => w ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
    have hmul : HasDerivAt (fun w : ℝ => (1 / 2 : ℝ) * c2 * w ^ 2 * V2)
        (((1 / 2 : ℝ) * c2 * (2 * (0 : ℝ) ^ 1)) * V2) 0 :=
      HasDerivAt.mul_const (HasDerivAt.const_mul ((1 / 2 : ℝ) * c2) hpow) V2
    simpa using hmul
  have h12 : HasDerivAt (fun w : ℝ => w * C2 - (1 / 2 : ℝ) * c2 * w ^ 2 * V2) (C2 - 0) 0 :=
    HasDerivAt.sub h1 h2
  have h123 : HasDerivAt (slowProfitGeneral C2 c2 V2 tau_exp) ((C2 - 0) - 0) 0 :=
    HasDerivAt.sub h12 htau
  simpa using h123

/-- 2. Whenever post-tax marginal covariance `C2 > 0`, any smooth fee with
    `tau'(0) = 0` fails to keep dormant desks at `w = 0`: there exists `w > 0`
    yielding strictly higher expected profit than `w = 0`. -/
theorem smooth_c2_zero_deriv_wakes_dormant_desk
    (C2 c2 V2 : ℝ) (tau_exp : ℝ → ℝ)
    (hC2 : 0 < C2) (htau : HasDerivAt tau_exp 0 0) :
    ∃ w : ℝ, 0 < w ∧ slowProfitGeneral C2 c2 V2 tau_exp 0 <
      slowProfitGeneral C2 c2 V2 tau_exp w := by
  have hd := smooth_c2_zero_deriv_marginal_profit_unchanged C2 c2 V2 tau_exp htau
  have htend := HasDerivAt.tendsto_slope_zero_right hd
  rw [Metric.tendsto_nhds] at htend
  have hball := htend (C2 / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  rcases hball with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ / 2, by linarith, ?_⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith
  have hslope := hδ hmem (by linarith : (0 : ℝ) < δ / 2)
  rw [Real.dist_eq, abs_lt] at hslope
  have hpos_slope : 0 < (δ / 2)⁻¹ * (slowProfitGeneral C2 c2 V2 tau_exp (δ / 2) -
      slowProfitGeneral C2 c2 V2 tau_exp 0) := by
    have : C2 / 2 < (δ / 2)⁻¹ • (slowProfitGeneral C2 c2 V2 tau_exp (0 + δ / 2) -
        slowProfitGeneral C2 c2 V2 tau_exp 0) := by linarith [hslope.1]
    simpa [smul_eq_mul] using lt_trans (by linarith : 0 < C2 / 2) this
  have hdiff_pos : 0 < slowProfitGeneral C2 c2 V2 tau_exp (δ / 2) -
      slowProfitGeneral C2 c2 V2 tau_exp 0 := by
    nlinarith [inv_pos.mpr (by linarith : (0 : ℝ) < δ / 2)]
  linarith

/-- 3. Optimal Huber-L1 kinked-fee dormancy-immunity threshold:
    if `tau_lin >= |C2| / E_abs_y` (with `E_abs_y > 0`), then `w = 0` is a global
    maximizer of `slowProfitHuber` over all `w >= 0`. -/
theorem huber_L1_deadband_dormancy_immunity
    (C2 c2 V2 E_abs_y tau_lin tau_quad w : ℝ)
    (hc2 : 0 ≤ c2) (hV2 : 0 ≤ V2) (hEy : 0 < E_abs_y)
    (hquad : 0 ≤ tau_quad) (hw : 0 ≤ w)
    (hkink : |C2| / E_abs_y ≤ tau_lin) :
    slowProfitHuber C2 c2 V2 E_abs_y tau_lin tau_quad w ≤
      slowProfitHuber C2 c2 V2 E_abs_y tau_lin tau_quad 0 := by
  unfold slowProfitHuber
  have hlin_bound : |C2| ≤ tau_lin * E_abs_y := (div_le_iff₀ hEy).mp hkink
  have hC2_le : C2 ≤ tau_lin * E_abs_y := le_trans (le_abs_self C2) hlin_bound
  have hlin_term : w * C2 - tau_lin * w * E_abs_y ≤ 0 := by
    have : w * (C2 - tau_lin * E_abs_y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
    linarith
  have hquad1 : 0 ≤ (1 / 2 : ℝ) * c2 * w ^ 2 * V2 := by positivity
  have hquad2 : 0 ≤ (1 / 2 : ℝ) * tau_quad * w ^ 2 * V2 := by positivity
  linarith

/-- 4. Simultaneous CARA liquidity-fold preservation:
    deadbanding slow desks (`W2 = 0`) strictly preserves `caraLambda > 0` for any
    fast-desk weight `W1 <= W1_star` and strictly improves liquidity-fold margin
    over any awakened slow-desk state `W2 > 0`. -/
theorem huber_L1_preserves_cara_liquidity_fold
    (a_bar A_eff sxi2 V_news r1 r2 W1 W1_star W2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news)
    (hr1 : r1 < 1) (hr2 : r2 < 1)
    (hW1_le : W1 ≤ W1_star) (hW2_pos : 0 < W2)
    (hLam_star : 0 < caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1_star 0 r1 r2)) :
    0 < caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1 0 r1 r2) ∧
      caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1 W2 r1 r2) <
        caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1 0 r1 r2) := by
  have h1ma : 0 < 1 - a_bar := by linarith
  have hAV : 0 < A_eff * V_news := mul_pos hA hV
  have hS_le : mergedBudgetK2 W1 0 r1 r2 ≤ mergedBudgetK2 W1_star 0 r1 r2 := by
    unfold mergedBudgetK2
    have h1mr1 : 0 < 1 - r1 := by linarith
    simp only [zero_div, add_zero]
    exact div_le_div_of_nonneg_right hW1_le h1mr1.le
  have hS_lt : mergedBudgetK2 W1 0 r1 r2 < mergedBudgetK2 W1 W2 r1 r2 := by
    unfold mergedBudgetK2
    have h1mr2 : 0 < 1 - r2 := by linarith
    have hpos : 0 < W2 / (1 - r2) := div_pos hW2_pos h1mr2
    simp only [zero_div, add_zero]
    linarith
  constructor
  · unfold caraLambda caraC2 at hLam_star ⊢
    have hprod : 0 ≤ 4 * ((1 - a_bar) * (mergedBudgetK2 W1_star 0 r1 r2 -
        mergedBudgetK2 W1 0 r1 r2)) * (A_eff * V_news) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg h1ma.le (sub_nonneg.mpr hS_le))) hAV.le
    linarith
  · unfold caraLambda caraC2
    have hprod : 0 < 4 * ((1 - a_bar) * (mergedBudgetK2 W1 W2 r1 r2 -
        mergedBudgetK2 W1 0 r1 r2)) * (A_eff * V_news) :=
      mul_pos (mul_pos (by positivity) (mul_pos h1ma (sub_pos.mpr hS_lt))) hAV
    linarith

/-- 5. Falsification-proof randomized audit IC constraint (Perez-Richet & Skreta 2022):
    `pi >= g_route / (F + c_R)` is necessary and sufficient for truthful reporting
    to weakly dominate relabeling. -/
theorem falsification_proof_audit_ic
    (U_truth g_route F_pen c_R pi_aud : ℝ)
    (hFc : 0 < F_pen + c_R) :
    (U_truth + g_route - pi_aud * (F_pen + c_R) ≤ U_truth) ↔
      g_route / (F_pen + c_R) ≤ pi_aud := by
  constructor
  · intro h
    have h1 : g_route ≤ pi_aud * (F_pen + c_R) := by linarith
    exact (div_le_iff₀ hFc).mpr h1
  · intro h
    have h1 : g_route ≤ pi_aud * (F_pen + c_R) := (div_le_iff₀ hFc).mp h
    linarith

/-- Class-aggregated merged feedback kernel at lag `t`: depends only on class sums. -/
noncomputable def mergedKernelK2 (W1 W2 r1 r2 : ℝ) (t : ℕ) : ℝ :=
  W1 * r1 ^ t + W2 * r2 ^ t

/-- 6. Zero-PII Information-Privacy Equivalence:
    two desk-level allocations with identical class-aggregated CCID sums produce
    the exact same merged kernel, feedback budget `S_M`, dealer impact `kappaMinus`,
    and liquidity-fold discriminant `caraLambda`. -/
theorem zero_pii_information_privacy_equivalence
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (w1 w1' : ι₁ → ℝ) (w2 w2' : ι₂ → ℝ)
    (hsum1 : ∑ i ∈ s₁, w1 i = ∑ i ∈ s₁, w1' i)
    (hsum2 : ∑ j ∈ s₂, w2 j = ∑ j ∈ s₂, w2' j)
    (a_bar A_eff sxi2 V_news r1 r2 : ℝ) (t : ℕ) :
    let W1 := ∑ i ∈ s₁, w1 i
    let W2 := ∑ j ∈ s₂, w2 j
    let W1' := ∑ i ∈ s₁, w1' i
    let W2' := ∑ j ∈ s₂, w2' j
    mergedKernelK2 W1 W2 r1 r2 t = mergedKernelK2 W1' W2' r1 r2 t ∧
      mergedBudgetK2 W1 W2 r1 r2 = mergedBudgetK2 W1' W2' r1 r2 ∧
      caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1 W2 r1 r2) =
        caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1' W2' r1 r2) ∧
      kappaMinus a_bar A_eff sxi2 V_news (mergedBudgetK2 W1 W2 r1 r2) =
        kappaMinus a_bar A_eff sxi2 V_news (mergedBudgetK2 W1' W2' r1 r2) := by
  intro W1 W2 W1' W2'
  have h1 : W1 = W1' := hsum1
  have h2 : W2 = W2' := hsum2
  simp [h1, h2]

/-- 7. Supervisory Pareto Trilemma impossibility:
    no mechanism with zero kink (`tau'(0) = 0`) and zero audit (`pi = 0`) can
    simultaneously deter relabeling (`g_route > 0`) and keep dormant slow desks
    at `w = 0` when `C2 > 0`. -/
theorem pareto_trilemma_impossibility
    (C2 c2 V2 U_truth g_route F_pen c_R : ℝ)
    (tau_exp : ℝ → ℝ)
    (hC2 : 0 < C2) (_hg : 0 < g_route) (_hFc : 0 < F_pen + c_R)
    (htau : HasDerivAt tau_exp 0 0) :
    ¬ ((∀ w : ℝ, 0 ≤ w → slowProfitGeneral C2 c2 V2 tau_exp w ≤
          slowProfitGeneral C2 c2 V2 tau_exp 0) ∧
        (U_truth + g_route - (0 : ℝ) * (F_pen + c_R) ≤ U_truth)) := by
  rintro ⟨h_dormant, _h_audit⟩
  rcases smooth_c2_zero_deriv_wakes_dormant_desk C2 c2 V2 tau_exp hC2 htau with ⟨w, hw_pos, hw_gt⟩
  have hw_le := h_dormant w hw_pos.le
  linarith

end OptimalSupervisoryMechanism
