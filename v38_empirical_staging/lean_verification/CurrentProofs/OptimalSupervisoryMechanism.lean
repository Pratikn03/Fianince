import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import CurrentProofs.UnifiedCARAAdaptiveEquilibrium

/-!
# Optimal Dynamic Mechanism Design for Algorithmic Supervision (Frontier 2 & Section 6.7)

Machine-checked foundations for Theorems 6.13, 6.14, Section 6.7 Minimax Robust `r_2`-Interval
Deadband Design, and Online Supplement Section S32 (zero placeholders, standard classical axioms):
  1. `smooth_c2_zero_deriv_marginal_profit_unchanged` & `smooth_c2_zero_deriv_wakes_dormant_desk`:
     General differentiable (`tau'(0) = 0`) vulnerability at `w = 0`.
  2. `smooth_fee_zero_margin_vulnerability` & `kinked_fee_dormancy_immunity`:
     Explicit quadratic smooth-fee entry gradient & exact two-sided (`w ∈ ℝ`) Huber-L1
     dormancy-immunity characterization `|V2 * R2| / mu2 ≤ tau_lin`.
  3. `huber_L1_deadband_dormancy_immunity`, `huber_L1_unique_zero_maximizer`, &
     `huber_L1_preserves_cara_liquidity_fold`:
     Strict uniqueness of `w = 0` under positive curvature and simultaneous CARA fold safety.
  4. `falsification_proof_audit_ic`, `audit_deterrence_upfront_cost_ic`,
     `audit_ic_upfront_cost`, & `audit_ic_min_prob`:
     Falsification-proof randomized audit thresholds under both upfront and audit-contingent
     relabeling costs (Perez-Richet & Skreta 2022; Main Theorem 6.14(i)).
  5. `zero_pii_information_privacy_equivalence`, `anonymized_class_flow_sufficiency`, &
     `zero_pii_fisher_information_equality`:
     Pseudonymized CCID class-sum kernel invariance, orthogonal residual sum-of-squares
     factorization, and spacing-free Fisher information equality.
  6. `pareto_frontier_derived_from_ic`, `supervisory_trilemma_impossibility`,
     `pareto_trilemma_impossibility`, & `safe_budget_strictly_decreasing_in_margin`:
     First-principles derivation of `1 ≤ D / D_min + pi_aud / pi_star` from joint evasion-and-trading
     incentive compatibility (`jointEvasionGain ≤ 0`), impossibility below the frontier without
     assuming the Pareto inequality as a hypothesis, and strict margin monotonicity of `S_safe(δ)`.
  7. `minimax_r2_interval_deadband_immunity`, `minimax_r2_interval_tightness`, &
     `minimax_r2_interval_fold_safety`:
     Section 6.7 minimax robust deadband lock across an entire unobserved slow-horizon band
     `r2 ∈ [r2_min, r2_max]`, converse wakeup tightness when `tau_lin < tau_rob`, and
     uniform CARA liquidity-fold preservation derived from slow-desk optimality.
-/

namespace OptimalSupervisoryMechanism

open UnifiedCARAAdaptive
open scoped BigOperators

/-! ### 1. General Differentiable & Quadratic Smooth-Fee Vulnerability vs. Huber-L1 Deadband -/

/-- Expected slow-desk profit under a general fee `tau_exp : ℝ → ℝ` of weight `w`. -/
noncomputable def slowProfitGeneral (C2 c2 V2 : ℝ) (tau_exp : ℝ → ℝ) (w : ℝ) : ℝ :=
  w * C2 - (1 / 2 : ℝ) * c2 * w ^ 2 * V2 - tau_exp w

/-- Expected slow-desk profit on `w ≥ 0` under the Huber-L1 fee
    `tau*(u) = tau_lin * |u| + (1/2) * tau_quad * u^2`. -/
noncomputable def slowProfitHuber (C2 c2 V2 E_abs_y tau_lin tau_quad w : ℝ) : ℝ :=
  w * C2 - (1 / 2 : ℝ) * c2 * w ^ 2 * V2 - tau_lin * w * E_abs_y -
    (1 / 2 : ℝ) * tau_quad * w ^ 2 * V2

/-- Expected per-desk profit under a smooth quadratic fee `τ_sm(u) = (1/2) τ_quad u^2`. -/
noncomputable def smoothProfit (V2 R2 c2 tau_quad w : ℝ) : ℝ :=
  w * V2 * R2 - (1 / 2 : ℝ) * (c2 + tau_quad) * w ^ 2 * V2

/-- Expected per-desk profit on all `w ∈ ℝ` under a kinked Huber-L1 fee
    `τ*(u) = τ_lin |u| + (1/2) τ_quad u^2`, where `mu2 = E[|y2|] > 0`. -/
noncomputable def kinkedProfit (V2 R2 c2 tau_quad tau_lin mu2 w : ℝ) : ℝ :=
  w * V2 * R2 - (1 / 2 : ℝ) * (c2 + tau_quad) * w ^ 2 * V2 - tau_lin * |w| * mu2

/-- Marginal entry gradient of the smooth quadratic fee at `w = 0` is `V2 * R2`,
    independent of `tau_quad`. -/
def smoothEntryGrad (V2 R2 : ℝ) : ℝ :=
  V2 * R2

/-- Net expected evasion gain of a capacity-`w_cap` slow-horizon desk that evades
    a targeted restriction by misreporting as an exempt account under uniform kink
    `tau_lin` and randomized audit `(pi_aud, F_tot)`. -/
noncomputable def jointEvasionGain (w_cap C2 E_abs_y tau_lin pi_aud F_tot : ℝ) : ℝ :=
  w_cap * (C2 - tau_lin * E_abs_y) - pi_aud * F_tot

/-- 1. Smooth zero-derivative vulnerability: any fee with `tau'(0) = 0`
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

/-- 3. Smooth-Fee Zero-Margin Vulnerability (Theorem 2A, Part 1):
    For any smooth quadratic tax `tau_quad` and friction `c2` with `0 < c2 + tau_quad`,
    whenever `0 < V2` and `0 < R2`, the marginal entry gradient at `W2 = 0` is strictly
    positive and there exists `w > 0` achieving `0 < smoothProfit V2 R2 c2 tau_quad w`. -/
theorem smooth_fee_zero_margin_vulnerability
    (V2 R2 c2 tau_quad : ℝ)
    (hV2 : 0 < V2) (hR2 : 0 < R2) (hfric : 0 < c2 + tau_quad) :
    0 < smoothEntryGrad V2 R2 ∧
    ∃ w : ℝ, 0 < w ∧ 0 < smoothProfit V2 R2 c2 tau_quad w := by
  refine ⟨mul_pos hV2 hR2, ?_⟩
  refine ⟨R2 / (c2 + tau_quad), div_pos hR2 hfric, ?_⟩
  unfold smoothProfit
  have hne : c2 + tau_quad ≠ 0 := ne_of_gt hfric
  have hEq :
      (R2 / (c2 + tau_quad)) * V2 * R2 -
        (1 / 2 : ℝ) * (c2 + tau_quad) * (R2 / (c2 + tau_quad)) ^ 2 * V2 =
      (1 / 2 : ℝ) * (R2 ^ 2 * V2 / (c2 + tau_quad)) := by
    field_simp [hne]
    ring
  rw [hEq]
  have hnum : 0 < R2 ^ 2 * V2 := mul_pos (sq_pos_of_pos hR2) hV2
  have hdiv : 0 < R2 ^ 2 * V2 / (c2 + tau_quad) := div_pos hnum hfric
  linarith

/-- 4. Kinked Huber-L1 Dormancy Immunity (Theorem 2A, Part 2):
    With `0 < V2`, `0 < mu2`, and `0 < c2 + tau_quad`, the origin `w = 0` is a global
    maximizer of `kinkedProfit` over all `w ∈ ℝ` if and only if `|V2 * R2| / mu2 ≤ tau_lin`. -/
theorem kinked_fee_dormancy_immunity
    (V2 R2 c2 tau_quad tau_lin mu2 : ℝ)
    (hV2 : 0 < V2) (hmu2 : 0 < mu2) (hfric : 0 < c2 + tau_quad) :
    (∀ w : ℝ, kinkedProfit V2 R2 c2 tau_quad tau_lin mu2 w ≤
      kinkedProfit V2 R2 c2 tau_quad tau_lin mu2 0) ↔
    |V2 * R2| / mu2 ≤ tau_lin := by
  have h0 : kinkedProfit V2 R2 c2 tau_quad tau_lin mu2 0 = 0 := by
    unfold kinkedProfit
    simp
  rw [h0]
  constructor
  · intro hmax
    rw [div_le_iff₀ hmu2]
    by_contra hlt
    push_neg at hlt
    let s : ℝ := if 0 ≤ V2 * R2 then 1 else -1
    have hs_abs : |s| = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hs_mul : s * (V2 * R2) = |V2 * R2| := by
      dsimp only [s]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push_neg at h
        rw [abs_of_neg h]
        ring
    let gap : ℝ := |V2 * R2| - tau_lin * mu2
    have hgap : 0 < gap := sub_pos.mpr hlt
    let denom : ℝ := (c2 + tau_quad) * V2
    have hdenom : 0 < denom := mul_pos hfric hV2
    let eps : ℝ := gap / denom
    have heps : 0 < eps := div_pos hgap hdenom
    let w0 : ℝ := s * eps
    have hw0_abs : |w0| = eps := by
      dsimp only [w0]
      rw [abs_mul, hs_abs, one_mul, abs_of_pos heps]
    have hw0_sq : w0 ^ 2 = eps ^ 2 := by
      dsimp only [w0]
      have hs_sq : s ^ 2 = 1 := by
        dsimp only [s]
        split_ifs <;> norm_num
      calc
        (s * eps) ^ 2 = s ^ 2 * eps ^ 2 := by ring
        _ = 1 * eps ^ 2 := by rw [hs_sq]
        _ = eps ^ 2 := one_mul _
    have hprof : kinkedProfit V2 R2 c2 tau_quad tau_lin mu2 w0 =
        (1 / 2 : ℝ) * (gap ^ 2 / denom) := by
      unfold kinkedProfit
      rw [hw0_abs, hw0_sq]
      have hlin : w0 * V2 * R2 = eps * |V2 * R2| := by
        dsimp only [w0]
        calc
          s * eps * V2 * R2 = eps * (s * (V2 * R2)) := by ring
          _ = eps * |V2 * R2| := by rw [hs_mul]
      rw [hlin]
      have hne : denom ≠ 0 := ne_of_gt hdenom
      dsimp only [eps, gap, denom]
      field_simp [hne]
      ring
    have hpos : 0 < kinkedProfit V2 R2 c2 tau_quad tau_lin mu2 w0 := by
      rw [hprof]
      have hq : 0 < gap ^ 2 / denom := div_pos (sq_pos_of_pos hgap) hdenom
      linarith
    have hle := hmax w0
    linarith
  · intro htau w
    have hbound : |V2 * R2| ≤ tau_lin * mu2 := (div_le_iff₀ hmu2).mp htau
    unfold kinkedProfit
    have h1 : w * V2 * R2 ≤ |w| * |V2 * R2| := by
      calc
        w * V2 * R2 = w * (V2 * R2) := by ring
        _ ≤ |w * (V2 * R2)| := le_abs_self _
        _ = |w| * |V2 * R2| := abs_mul w (V2 * R2)
    have h2 : |w| * |V2 * R2| ≤ |w| * (tau_lin * mu2) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg w)
    have hquad : 0 ≤ (1 / 2 : ℝ) * (c2 + tau_quad) * w ^ 2 * V2 := by
      positivity
    linarith

/-- 5. Huber-L1 kinked-fee dormancy-immunity threshold on `w ≥ 0`:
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

/-- 6. Strict uniqueness of the zero maximizer `w = 0` under positive quadratic curvature
    `0 < c2 + tau_quad` and `0 < V2`: any optimal `w >= 0` must equal `0`. -/
theorem huber_L1_unique_zero_maximizer
    (C2 c2 V2 E_abs_y tau_lin tau_quad w : ℝ)
    (hcurv : 0 < c2 + tau_quad) (hV2 : 0 < V2) (hEy : 0 < E_abs_y)
    (hw : 0 ≤ w) (hkink : |C2| / E_abs_y ≤ tau_lin)
    (hopt : slowProfitHuber C2 c2 V2 E_abs_y tau_lin tau_quad 0 ≤
      slowProfitHuber C2 c2 V2 E_abs_y tau_lin tau_quad w) :
    w = 0 := by
  unfold slowProfitHuber at hopt
  have hlin_bound : |C2| ≤ tau_lin * E_abs_y := (div_le_iff₀ hEy).mp hkink
  have hC2_le : C2 ≤ tau_lin * E_abs_y := le_trans (le_abs_self C2) hlin_bound
  have hlin_nonpos : w * (C2 - tau_lin * E_abs_y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  have hquad_nonpos : (1 / 2 : ℝ) * (c2 + tau_quad) * V2 * w ^ 2 ≤ 0 := by
    linarith
  have hcoef_pos : 0 < (1 / 2 : ℝ) * (c2 + tau_quad) * V2 := by positivity
  have hw2_nonpos : w ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hquad_nonpos hcoef_pos
  have hw2_zero : w ^ 2 = 0 := le_antisymm hw2_nonpos (sq_nonneg w)
  exact sq_eq_zero_iff.mp hw2_zero

/-- 7. Simultaneous CARA liquidity-fold preservation:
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

/-! ### 2. Falsification-Proof Audit Deterrence & Zero-PII Sufficiency -/

/-- Minimum-cost randomized audit probability under an upfront falsification cost `c_R ≥ 0`:
    `π*_upfront(c_R, F) = max(0, (g_route - c_R) / F)`. -/
noncomputable def piStarUpfront (g_route c_R F : ℝ) : ℝ :=
  max 0 ((g_route - c_R) / F)

/-- Net expected payoff from misreporting under an upfront falsification cost `c_R ≥ 0`
    and randomized audit probability `π ≥ 0` with fine `F > 0`. -/
def misreportPayoffUpfront (g_route c_R F pi_aud : ℝ) : ℝ :=
  g_route - c_R - pi_aud * F

/-- Minimum-cost randomized audit probability `π*(c_R, F) = g_route / (c_R + F)`
    when `c_R` is audit-contingent. -/
noncomputable def piStar (g_route c_R F : ℝ) : ℝ :=
  g_route / (c_R + F)

/-- Net expected payoff from misreporting under audit-contingent penalty `c_R + F`. -/
def misreportPayoff (g_route c_R F pi_aud : ℝ) : ℝ :=
  g_route - pi_aud * (c_R + F)

/-- 8a. Falsification-proof randomized audit IC constraint under audit-contingent
    falsification penalty `F_pen + c_R` (Perez-Richet & Skreta 2022):
    `pi >= g_route / (F_pen + c_R)` is necessary and sufficient for truthful reporting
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

/-- 8b. Falsification-proof randomized audit IC constraint under upfront relabeling
    cost `c_R` and audit fine `F_pen > 0` (Main Theorem 6.14(i), Eq. 29):
    `U_truth + g_route - c_R - pi_aud * F_pen <= U_truth` iff `(g_route - c_R) / F_pen <= pi_aud`. -/
theorem audit_deterrence_upfront_cost_ic
    (U_truth g_route F_pen c_R pi_aud : ℝ)
    (hF : 0 < F_pen) :
    (U_truth + g_route - c_R - pi_aud * F_pen ≤ U_truth) ↔
      (g_route - c_R) / F_pen ≤ pi_aud := by
  constructor
  · intro h
    have h1 : g_route - c_R ≤ pi_aud * F_pen := by linarith
    exact (div_le_iff₀ hF).mpr h1
  · intro h
    have h1 : g_route - c_R ≤ pi_aud * F_pen := (div_le_iff₀ hF).mp h
    linarith

/-- 8c. Falsification-Proof Audit IC Bound — Clipped Upfront Cost (Supplement p. S-141):
    With fine `F > 0` and audit probability `pi_aud ≥ 0`, truthful reporting weakly dominates
    relabeling (`g_route - c_R - pi_aud * F ≤ 0`) iff `max(0, (g_route - c_R) / F) ≤ pi_aud`. -/
theorem audit_ic_upfront_cost
    (g_route c_R F pi_aud : ℝ)
    (hF : 0 < F) (hpi : 0 ≤ pi_aud) :
    misreportPayoffUpfront g_route c_R F pi_aud ≤ 0 ↔
      piStarUpfront g_route c_R F ≤ pi_aud := by
  unfold misreportPayoffUpfront piStarUpfront
  rw [max_le_iff, div_le_iff₀ hF]
  constructor
  · intro h
    exact ⟨hpi, by linarith⟩
  · rintro ⟨_, h⟩
    linarith

/-- 8d. Falsification-Proof Minimum Audit Probability & Cost Optimality (Supplement p. S-141):
    With `0 < g_route ≤ c_R + F` and linear audit cost `kappa_aud > 0`, `piStar ∈ (0, 1]`
    characterizes IC and minimizes `kappa_aud * pi_aud`. -/
theorem audit_ic_min_prob
    (g_route c_R F pi_aud kappa_aud : ℝ)
    (hg : 0 < g_route) (hS : 0 < c_R + F) (hfeas : g_route ≤ c_R + F) (hk : 0 < kappa_aud) :
    (misreportPayoff g_route c_R F pi_aud ≤ 0 ↔ piStar g_route c_R F ≤ pi_aud) ∧
    (0 < piStar g_route c_R F ∧ piStar g_route c_R F ≤ 1) ∧
    (misreportPayoff g_route c_R F pi_aud ≤ 0 →
      kappa_aud * piStar g_route c_R F ≤ kappa_aud * pi_aud) := by
  have hic : misreportPayoff g_route c_R F pi_aud ≤ 0 ↔ piStar g_route c_R F ≤ pi_aud := by
    unfold misreportPayoff piStar
    rw [sub_nonpos, div_le_iff₀ hS]
  refine ⟨hic, ⟨div_pos hg hS, (div_le_one hS).mpr hfeas⟩, ?_⟩
  intro h
  exact mul_le_mul_of_nonneg_left (hic.mp h) (le_of_lt hk)

/-- Class-aggregated merged feedback kernel at lag `t`: depends only on class sums. -/
noncomputable def mergedKernelK2 (W1 W2 r1 r2 : ℝ) (t : ℕ) : ℝ :=
  W1 * r1 ^ t + W2 * r2 ^ t

/-- 9a. Pseudonymized CCID Information-Privacy Equivalence:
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

/-- 9b. Anonymized Class-Flow Orthogonal Sufficiency (Supplement p. S-141):
    For any non-empty finite account class `S`, the full-PII sum of squared residuals
    decomposes orthogonally into a parameter-free within-class dispersion term plus
    an aggregate-only term depending solely on the anonymized class total `U = ∑ i ∈ S, u i`. -/
theorem anonymized_class_flow_sufficiency
    {ι : Type*} (S : Finset ι) (u : ι → ℝ) (mu : ℝ) (hS : S.Nonempty) :
    let n : ℝ := (S.card : ℝ)
    let U : ℝ := ∑ i ∈ S, u i
    let u_bar : ℝ := U / n
    (∑ i ∈ S, (u i - mu) ^ 2) =
      (∑ i ∈ S, (u i - u_bar) ^ 2) + n * (u_bar - mu) ^ 2 := by
  intro n U u_bar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hS.card_pos
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hcross : (∑ i ∈ S, (u i - u_bar)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [u_bar, U, n]
    field_simp [hn_ne]
    ring
  calc
    (∑ i ∈ S, (u i - mu) ^ 2)
        = ∑ i ∈ S, ((u i - u_bar) ^ 2 + 2 * (u_bar - mu) * (u i - u_bar) + (u_bar - mu) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
    _ = (∑ i ∈ S, (u i - u_bar) ^ 2)
        + (∑ i ∈ S, 2 * (u_bar - mu) * (u i - u_bar))
        + (∑ i ∈ S, (u_bar - mu) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i ∈ S, (u i - u_bar) ^ 2)
        + 2 * (u_bar - mu) * (∑ i ∈ S, (u i - u_bar))
        + n * (u_bar - mu) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ i ∈ S, (u i - u_bar) ^ 2) + n * (u_bar - mu) ^ 2 := by
          rw [hcross]
          ring

/-- 9c. Zero-PII Fisher Information Equality & Spacing Invariance:
    Full-PII Fisher information equals anonymized aggregate class-flow Fisher information
    `Vk / (n * sig_k^2)`, independent of horizon spacing `delta_r`. -/
theorem zero_pii_fisher_information_equality
    (Vk n sig_k : ℝ) (hn : 0 < n) (hsig : 0 < sig_k) :
    let I_PII := (n * (Vk / (n ^ 2 * sig_k ^ 2)))
    let I_agg := Vk / (n * sig_k ^ 2)
    I_PII = I_agg ∧ (∀ _delta_r' : ℝ, I_agg = Vk / (n * sig_k ^ 2)) := by
  intro I_PII I_agg
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hsig_ne : sig_k ≠ 0 := ne_of_gt hsig
  refine ⟨?_, fun _ => rfl⟩
  dsimp only [I_PII, I_agg]
  field_simp [hn_ne, hsig_ne]

/-! ### 3. First-Principles Supervisory Pareto Frontier & Trilemma Impossibility -/

/-- Safe merged feedback budget `S_safe(δ)` guaranteeing `Λ_ret(M_t) ≥ δ` in CARA equilibrium. -/
noncomputable def safeFeedbackBudget (a_bar A_eff V_news sxi2 delta : ℝ) : ℝ :=
  ((1 - a_bar) ^ 2 - delta) / (4 * (1 - a_bar) * A_eff * V_news) -
    A_eff * sxi2 / (1 - a_bar)

/-- 10a. First-principles derivation of the linear supervisory trade-off frontier:
    for a capacity-`w_cap` slow-horizon desk (`w_cap > 0`, `C2 > 0`, `E_abs_y > 0`)
    facing uniform linear kink `tau_lin` (inducing liquidity distortion `D = kappa_D * tau_lin`
    relative to the pure-fee benchmark `D_min = kappa_D * (C2 / E_abs_y)`) and targeted
    audit probability `pi_aud` (with penalty `F_tot > 0` and pure-audit benchmark
    `pi_star = (w_cap * C2) / F_tot`), joint incentive compatibility against evading
    the targeted restriction (`jointEvasionGain <= 0`) holds if and only if
    `1 <= D / D_min + pi_aud / pi_star`. -/
theorem pareto_frontier_derived_from_ic
    (w_cap C2 E_abs_y kappa_D tau_lin pi_aud F_tot : ℝ)
    (hw : 0 < w_cap) (hC2 : 0 < C2) (hEy : 0 < E_abs_y)
    (hkD : 0 < kappa_D) (hF : 0 < F_tot) :
    let D := kappa_D * tau_lin
    let D_min := kappa_D * (C2 / E_abs_y)
    let pi_star := (w_cap * C2) / F_tot
    jointEvasionGain w_cap C2 E_abs_y tau_lin pi_aud F_tot ≤ 0 ↔
      1 ≤ D / D_min + pi_aud / pi_star := by
  intro D D_min pi_star
  have hwC : 0 < w_cap * C2 := mul_pos hw hC2
  have hsum_eq : D / D_min + pi_aud / pi_star =
      (w_cap * tau_lin * E_abs_y + pi_aud * F_tot) / (w_cap * C2) := by
    dsimp [D, D_min, pi_star]
    field_simp [ne_of_gt hw, ne_of_gt hC2, ne_of_gt hEy, ne_of_gt hkD, ne_of_gt hF]
  rw [hsum_eq, le_div_iff₀ hwC]
  unfold jointEvasionGain
  constructor <;> intro h <;> linarith

/-- 10b. Quantitative supervisory trilemma impossibility (derived without assuming
    `1 <= D / D_min + pi / pi_star`): no mechanism can satisfy joint evasion-and-dormancy
    incentive compatibility (`jointEvasionGain <= 0`) while keeping distortion strictly
    below `alpha * D_min` and audit probability strictly below `(1 - alpha) * pi_star`. -/
theorem supervisory_trilemma_impossibility
    (w_cap C2 E_abs_y kappa_D tau_lin pi_aud F_tot alpha : ℝ)
    (hw : 0 < w_cap) (hC2 : 0 < C2) (hEy : 0 < E_abs_y)
    (hkD : 0 < kappa_D) (hF : 0 < F_tot)
    (h_ic : jointEvasionGain w_cap C2 E_abs_y tau_lin pi_aud F_tot ≤ 0)
    (h_dist : kappa_D * tau_lin < alpha * (kappa_D * (C2 / E_abs_y)))
    (h_aud : pi_aud < (1 - alpha) * ((w_cap * C2) / F_tot)) :
    False := by
  have hfrontier :=
    (pareto_frontier_derived_from_ic w_cap C2 E_abs_y kappa_D tau_lin pi_aud F_tot
      hw hC2 hEy hkD hF).mp h_ic
  have hDmin_pos : 0 < kappa_D * (C2 / E_abs_y) := mul_pos hkD (div_pos hC2 hEy)
  have hpistar_pos : 0 < (w_cap * C2) / F_tot := div_pos (mul_pos hw hC2) hF
  have h1 : (kappa_D * tau_lin) / (kappa_D * (C2 / E_abs_y)) < alpha :=
    (div_lt_iff₀ hDmin_pos).mpr h_dist
  have h2 : pi_aud / ((w_cap * C2) / F_tot) < 1 - alpha :=
    (div_lt_iff₀ hpistar_pos).mpr h_aud
  linarith

/-- 10c. Smooth zero-audit supervisory impossibility:
    when `C2 > 0` and `g_route > 0` (`F_pen + c_R > 0`), any mechanism with zero kink
    at the origin (`tau'(0) = 0`) and zero audit (`pi = 0`) simultaneously fails
    both slow-desk dormancy at `w = 0` and relabeling deterrence. -/
theorem pareto_trilemma_impossibility
    (C2 c2 V2 U_truth g_route F_pen c_R : ℝ)
    (tau_exp : ℝ → ℝ)
    (hC2 : 0 < C2) (hg : 0 < g_route) (hFc : 0 < F_pen + c_R)
    (htau : HasDerivAt tau_exp 0 0) :
    (¬ ∀ w : ℝ, 0 ≤ w → slowProfitGeneral C2 c2 V2 tau_exp w ≤
          slowProfitGeneral C2 c2 V2 tau_exp 0) ∧
    (¬ (U_truth + g_route - (0 : ℝ) * (F_pen + c_R) ≤ U_truth)) := by
  constructor
  · intro h_dormant
    rcases smooth_c2_zero_deriv_wakes_dormant_desk C2 c2 V2 tau_exp hC2 htau with
      ⟨w, hw_pos, hw_gt⟩
    linarith [h_dormant w hw_pos.le]
  · intro h_aud
    have hpi := (falsification_proof_audit_ic U_truth g_route F_pen c_R 0 hFc).mp h_aud
    have hpos : 0 < g_route / (F_pen + c_R) := div_pos hg hFc
    linarith

/-- 10d. Strict monotonicity of the safe merged feedback budget `S_safe(δ)` in safety margin `δ`. -/
theorem safe_budget_strictly_decreasing_in_margin
    (a_bar A_eff V_news sxi2 delta1 delta2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news) (hdel : delta1 < delta2) :
    safeFeedbackBudget a_bar A_eff V_news sxi2 delta2 <
      safeFeedbackBudget a_bar A_eff V_news sxi2 delta1 := by
  unfold safeFeedbackBudget
  have h1ma : 0 < 1 - a_bar := sub_pos.mpr ha
  have hden : 0 < 4 * (1 - a_bar) * A_eff * V_news := by positivity
  have hnum : (1 - a_bar) ^ 2 - delta2 < (1 - a_bar) ^ 2 - delta1 := by linarith
  have hdiv : ((1 - a_bar) ^ 2 - delta2) / (4 * (1 - a_bar) * A_eff * V_news) <
      ((1 - a_bar) ^ 2 - delta1) / (4 * (1 - a_bar) * A_eff * V_news) :=
    div_lt_div_of_pos_right hnum hden
  linarith

/-! ### 4. Section 6.7 Minimax Robust `r_2`-Interval Deadband Theorems -/

/-- 11a. Minimax Robust `r_2`-Interval Deadband Immunity (Section 6.7):
    Given a non-empty unobserved dormant slow-horizon interval `[r2_min, r2_max]`
    (`r2_min ≤ r2_max`), horizon-indexed signal variance `V2 : ℝ → ℝ`, return predictability
    `R2 : ℝ → ℝ`, expected absolute signal `mu2 : ℝ → ℝ`, positive effective curvature
    `0 < c2 + tau_quad`, and minimax bound `tau_rob` dominating `|V2 r2 * R2 r2| / mu2 r2`
    across `[r2_min, r2_max]`, any linear kink `tau_lin ≥ tau_rob` locks `w = 0` as the
    strict unique global maximizer of `kinkedProfit` uniformly across EVERY `r2 ∈ [r2_min, r2_max]`. -/
theorem minimax_r2_interval_deadband_immunity
    (r2_min r2_max c2 tau_quad tau_rob tau_lin : ℝ)
    (V2 R2 mu2 : ℝ → ℝ)
    (hr2_int : r2_min ≤ r2_max)
    (hfric : 0 < c2 + tau_quad)
    (hV2 : ∀ r2 ∈ Set.Icc r2_min r2_max, 0 < V2 r2)
    (hmu2 : ∀ r2 ∈ Set.Icc r2_min r2_max, 0 < mu2 r2)
    (hrob : ∀ r2 ∈ Set.Icc r2_min r2_max, |V2 r2 * R2 r2| / mu2 r2 ≤ tau_rob)
    (htau : tau_rob ≤ tau_lin) :
    (Set.Icc r2_min r2_max).Nonempty ∧
    ∀ r2 ∈ Set.Icc r2_min r2_max,
      kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) 0 = 0 ∧
      (∀ w : ℝ, kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) w ≤ 0) ∧
      (∀ w : ℝ, w ≠ 0 → kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) w < 0) := by
  refine ⟨Set.nonempty_Icc.mpr hr2_int, ?_⟩
  intro r2 hr2
  have hV2_r : 0 < V2 r2 := hV2 r2 hr2
  have hmu2_r : 0 < mu2 r2 := hmu2 r2 hr2
  have hkink_r : |V2 r2 * R2 r2| / mu2 r2 ≤ tau_lin := le_trans (hrob r2 hr2) htau
  have h0 : kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) 0 = 0 := by
    unfold kinkedProfit
    simp
  refine ⟨h0, ?_, ?_⟩
  · intro w
    have hle := (kinked_fee_dormancy_immunity (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2)
      hV2_r hmu2_r hfric).mpr hkink_r w
    rwa [h0] at hle
  · intro w hw_ne
    have hbound : |V2 r2 * R2 r2| ≤ tau_lin * mu2 r2 := (div_le_iff₀ hmu2_r).mp hkink_r
    unfold kinkedProfit
    have h1 : w * V2 r2 * R2 r2 ≤ |w| * |V2 r2 * R2 r2| := by
      calc
        w * V2 r2 * R2 r2 = w * (V2 r2 * R2 r2) := by ring
        _ ≤ |w * (V2 r2 * R2 r2)| := le_abs_self _
        _ = |w| * |V2 r2 * R2 r2| := abs_mul w (V2 r2 * R2 r2)
    have h2 : |w| * |V2 r2 * R2 r2| ≤ |w| * (tau_lin * mu2 r2) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg w)
    have hw_sq_pos : 0 < w ^ 2 := sq_pos_of_ne_zero hw_ne
    have hquad_pos : 0 < (1 / 2 : ℝ) * (c2 + tau_quad) * w ^ 2 * V2 r2 := by positivity
    linarith

/-- 11b. Minimax Robust `r_2`-Interval Tightness / Converse Wakeup (Section 6.7):
    Conversely, if `tau_lin < tau_rob` and the minimax threshold `tau_rob` is attained
    (or exceeded) at some `r2_star ∈ [r2_min, r2_max]` (`tau_rob ≤ |V2 r2_star * R2 r2_star| / mu2 r2_star`),
    then dormant slow desks strictly wake up: there exist `r2 ∈ [r2_min, r2_max]` and `w ≠ 0`
    yielding strictly positive expected profit `0 < kinkedProfit (V2 r2) (R2 r2) ... w`. -/
theorem minimax_r2_interval_tightness
    (r2_min r2_max r2_star c2 tau_quad tau_rob tau_lin : ℝ)
    (V2 R2 mu2 : ℝ → ℝ)
    (hr2_mem : r2_star ∈ Set.Icc r2_min r2_max)
    (hfric : 0 < c2 + tau_quad)
    (hV2_star : 0 < V2 r2_star)
    (hmu2_star : 0 < mu2 r2_star)
    (htau_lt : tau_lin < tau_rob)
    (hattain : tau_rob ≤ |V2 r2_star * R2 r2_star| / mu2 r2_star) :
    ∃ r2 ∈ Set.Icc r2_min r2_max, ∃ w : ℝ,
      w ≠ 0 ∧ 0 < kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) w := by
  have hstrict : tau_lin < |V2 r2_star * R2 r2_star| / mu2 r2_star :=
    lt_of_lt_of_le htau_lt hattain
  have hnot_max : ¬ (∀ w : ℝ, kinkedProfit (V2 r2_star) (R2 r2_star) c2 tau_quad tau_lin
      (mu2 r2_star) w ≤ kinkedProfit (V2 r2_star) (R2 r2_star) c2 tau_quad tau_lin (mu2 r2_star) 0) := by
    intro hmax
    have hle := (kinked_fee_dormancy_immunity (V2 r2_star) (R2 r2_star) c2 tau_quad tau_lin
      (mu2 r2_star) hV2_star hmu2_star hfric).mp hmax
    linarith
  push_neg at hnot_max
  rcases hnot_max with ⟨w, hw_gt⟩
  have h0 : kinkedProfit (V2 r2_star) (R2 r2_star) c2 tau_quad tau_lin (mu2 r2_star) 0 = 0 := by
    unfold kinkedProfit
    simp
  rw [h0] at hw_gt
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, h0] at hw_gt
    exact lt_irrefl 0 hw_gt
  exact ⟨r2_star, hr2_mem, w, hw_ne, hw_gt⟩

/-- 11c. Minimax Robust `r_2`-Interval CARA Liquidity-Fold Safety (Section 6.7):
    When `tau_lin ≥ tau_rob` and `W2 : ℝ → ℝ` is ANY equilibrium slow-desk weight profile
    maximizing `kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2)` at each
    `r2 ∈ [r2_min, r2_max]`, optimality uniquely forces `W2 r2 = 0` (never assumed!) across
    the entire unobserved band, and under weak fast-desk contraction `W1_post ≤ W1_pre`
    (`r1 < 1`, `a_bar < 1`, `0 ≤ A_eff`, `0 ≤ V_news`), the CARA liquidity-fold discriminant
    weakly improves uniformly across all `r2 ∈ [r2_min, r2_max]`. -/
theorem minimax_r2_interval_fold_safety
    (r2_min r2_max a_bar A_eff sxi2 V_news r1 W1_pre W1_post : ℝ)
    (c2 tau_quad tau_rob tau_lin : ℝ)
    (V2 R2 mu2 W2 : ℝ → ℝ)
    (hr2_int : r2_min ≤ r2_max)
    (ha : a_bar < 1) (hA : 0 ≤ A_eff) (hV : 0 ≤ V_news) (hr1 : r1 < 1)
    (hW1_le : W1_post ≤ W1_pre)
    (hfric : 0 < c2 + tau_quad)
    (hV2 : ∀ r2 ∈ Set.Icc r2_min r2_max, 0 < V2 r2)
    (hmu2 : ∀ r2 ∈ Set.Icc r2_min r2_max, 0 < mu2 r2)
    (hrob : ∀ r2 ∈ Set.Icc r2_min r2_max, |V2 r2 * R2 r2| / mu2 r2 ≤ tau_rob)
    (htau : tau_rob ≤ tau_lin)
    (hW2_opt : ∀ r2 ∈ Set.Icc r2_min r2_max, ∀ w : ℝ,
      kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) w ≤
        kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) (W2 r2)) :
    ∀ r2 ∈ Set.Icc r2_min r2_max,
      W2 r2 = 0 ∧
      caraLambda a_bar A_eff sxi2 V_news (W1_pre / (1 - r1)) ≤
        caraLambda a_bar A_eff sxi2 V_news (W1_post / (1 - r1) + W2 r2) ∧
      caraLambda a_bar A_eff sxi2 V_news (W1_pre / (1 - r1)) ≤
        caraLambda a_bar A_eff sxi2 V_news (mergedBudgetK2 W1_post (W2 r2) r1 r2) := by
  have hdead := (minimax_r2_interval_deadband_immunity r2_min r2_max c2 tau_quad tau_rob tau_lin
    V2 R2 mu2 hr2_int hfric hV2 hmu2 hrob htau).2
  intro r2 hr2
  rcases hdead r2 hr2 with ⟨h0, _, hneg⟩
  have hW2_zero : W2 r2 = 0 := by
    by_contra hne
    have hlt : kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) (W2 r2) < 0 :=
      hneg (W2 r2) hne
    have hge : 0 ≤ kinkedProfit (V2 r2) (R2 r2) c2 tau_quad tau_lin (mu2 r2) (W2 r2) := by
      have := hW2_opt r2 hr2 0
      linarith
    linarith
  have h1mr1 : 0 < 1 - r1 := by linarith
  have hS_le : W1_post / (1 - r1) ≤ W1_pre / (1 - r1) :=
    div_le_div_of_nonneg_right hW1_le h1mr1.le
  have h1ma : 0 ≤ 1 - a_bar := sub_nonneg.mpr ha.le
  have hAV : 0 ≤ A_eff * V_news := mul_nonneg hA hV
  have hLam_mono : caraLambda a_bar A_eff sxi2 V_news (W1_pre / (1 - r1)) ≤
      caraLambda a_bar A_eff sxi2 V_news (W1_post / (1 - r1)) := by
    unfold caraLambda caraC2
    have hdiff : 0 ≤ W1_pre / (1 - r1) - W1_post / (1 - r1) := sub_nonneg.mpr hS_le
    have hprod : 0 ≤ 4 * ((1 - a_bar) * (W1_pre / (1 - r1) - W1_post / (1 - r1))) *
        (A_eff * V_news) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg h1ma hdiff)) hAV
    linarith
  refine ⟨hW2_zero, ?_, ?_⟩
  · rw [hW2_zero, add_zero]
    exact hLam_mono
  · unfold mergedBudgetK2
    rw [hW2_zero, zero_div, add_zero]
    exact hLam_mono

/-! ### 5. Same-Sign Order-Splitting Invariance of the `L_1` Kink vs. `1/N` Quadratic Attenuation -/

/-- 12a. Same-sign order-splitting invariance on nonnegative child orders (Remark 6.9 & Table S37):
    Splitting a parent order into any finite family of nonnegative child orders `u i ≥ 0`
    leaves the total `L_1` kinked fee `∑ i ∈ s, tau_lin * |u i|` identically equal to
    `tau_lin * |∑ i ∈ s, u i|`. -/
theorem l1_kink_split_invariant_nonneg
    {ι : Type*} (s : Finset ι) (u : ι → ℝ) (tau_lin : ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, tau_lin * |u i|) = tau_lin * |∑ i ∈ s, u i| := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hu
  rw [abs_of_nonneg hsum_nonneg, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [abs_of_nonneg (hu i hi)]

/-- 12b. Same-sign order-splitting invariance on nonpositive child orders (Remark 6.9 & Table S37):
    Splitting a parent sell order into any finite family of nonpositive child orders `u i ≤ 0`
    leaves the total `L_1` kinked fee `∑ i ∈ s, tau_lin * |u i|` identically equal to
    `tau_lin * |∑ i ∈ s, u i|`. -/
theorem l1_kink_split_invariant_nonpos
    {ι : Type*} (s : Finset ι) (u : ι → ℝ) (tau_lin : ℝ)
    (hu : ∀ i ∈ s, u i ≤ 0) :
    (∑ i ∈ s, tau_lin * |u i|) = tau_lin * |∑ i ∈ s, u i| := by
  have hsum_nonpos : (∑ i ∈ s, u i) ≤ 0 := Finset.sum_nonpos hu
  rw [abs_of_nonpos hsum_nonpos]
  calc
    (∑ i ∈ s, tau_lin * |u i|) = ∑ i ∈ s, tau_lin * (-u i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [abs_of_nonpos (hu i hi)]
    _ = ∑ i ∈ s, -(tau_lin * u i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    _ = -(∑ i ∈ s, tau_lin * u i) := by simp only [Finset.sum_neg_distrib]
    _ = -(tau_lin * ∑ i ∈ s, u i) := by rw [← Finset.mul_sum]
    _ = tau_lin * -(∑ i ∈ s, u i) := by ring

/-- 12c. Equal `N`-way child-order splitting attenuates the quadratic `L_2` fee as `1 / N`:
    For `N > 0` equal child orders `u / N`, `N * ((1/2) * tau_quad * (u / N)^2) = (1/2) * (tau_quad / N) * u^2`. -/
theorem l2_quad_split_attenuation
    (tau_quad u : ℝ) (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * ((1 / 2 : ℝ) * tau_quad * (u / (N : ℝ)) ^ 2) =
      (1 / 2 : ℝ) * (tau_quad / (N : ℝ)) * u ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN_ne]

end OptimalSupervisoryMechanism
