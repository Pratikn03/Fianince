import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Frontier 1: Measure-Valued Master Equation for Endogenous Flash-Crash Shocks

Machine-checked calculus, singular ODE, 1D continuity/transport PDE, and spectral
foundations for the continuum measure-valued master equation:
  1. Exact algebraic & Lipschitz bounds for `kappaMinus(S)` on the calm domain `Lambda(S) ≥ δ > 0`.
  2. Budget Lipschitz bound in L1 / Wasserstein-1 on a bounded horizon grid `[0, r_bar]`.
  3. Exact fold-gap scaling `kappaFold - kappaMinus(S) ≍ sqrt(Lambda(S))` with explicit two-sided bounds.
  4. Constant-rate MVT comparison lemma (`finite_time_blowup_mvt`) and algebraic power relation (`blowup_scaling_relation`).
  5. Rank-1 Volterra Schur stability vs. bandwidth-spread spectral escape (`P(1) < 0` => eigenvalue `z > 1` via IVT).
  6. `hasDerivAt_kappaMinus_S`: Exact Fréchet/real derivative
     `d(kappa_-)/dS = (1 - a_bar) * kappa_-(S)^2 / sqrt(Lambda(S))` blowing up as `Lambda(S) ↓ 0`.
  7. `singular_fold_ode_blowup_time`: Nonlinear singular ODE differential-inequality
     integration (`Lam'(t) ≤ -c / sqrt(Lam(t))` => `(2/3) Lam(t)^(3/2) ≤ (2/3) Lam(0)^(3/2) - c * t`
     and strict finite blow-up bound `t < (2 / (3 * c)) * Lam(0)^(3/2)`).
  8. `exact_fold_ode_solution_hasDerivAt`: Exact differentiable solution
     `Lam(t) = ((3/2) * c * (T* - t))^(2/3)` solving `Lam'(t) = -c / sqrt(Lam(t))` on `(-∞, T*)`.
  9. `transport_pde_mass_conservation` & `transport_pde_budget_evolution`:
     1D measure-density continuity PDE `dt_rho(t, r) + dr(v(t, r) * rho(t, r)) = 0` on `[0, r_bar]`
     with zero-flux boundary conditions preserves total mass (`∫ dt_ρ = 0`) and drives the
     continuum feedback budget via `∫ (1 - r)⁻¹ dt_ρ(r) dr = ∫ v(r) ρ(r) / (1 - r)^2 dr`.
-/

namespace MasterEquationFlashCrash

noncomputable def caraC2 (a_bar A_eff sxi2 S : ℝ) : ℝ :=
  A_eff * sxi2 + (1 - a_bar) * S

noncomputable def caraLambda (a_bar A_eff sxi2 V_news S : ℝ) : ℝ :=
  (1 - a_bar) ^ 2 - 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news)

noncomputable def kappaMinus (a_bar A_eff sxi2 V_news S : ℝ) : ℝ :=
  ((1 - a_bar) - Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)) /
    (2 * caraC2 a_bar A_eff sxi2 S)

noncomputable def kappaFold (a_bar A_eff V_news : ℝ) : ℝ :=
  2 * (A_eff * V_news) / (1 - a_bar)

noncomputable def kappaLipConst (a_bar A_eff V_news delta : ℝ) : ℝ :=
  4 * (1 - a_bar) * (A_eff * V_news) ^ 2 /
    (Real.sqrt delta * ((1 - a_bar) + Real.sqrt delta) ^ 2)

/-- Exact closed-form `(T* - t)^(2/3)` singular fold trajectory. -/
noncomputable def exactFoldTrajectory (c T_star t : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * c * (T_star - t)) ^ ((2 : ℝ) / 3)

/-- 1. Rationalized representation of `kappaMinus` on the calm domain. -/
theorem kappaMinus_rationalized
    (a_bar A_eff sxi2 V_news S : ℝ)
    (ha : a_bar < 1)
    (hc2 : 0 < caraC2 a_bar A_eff sxi2 S)
    (hLam : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S) :
    kappaMinus a_bar A_eff sxi2 V_news S =
      (2 * (A_eff * V_news)) /
        ((1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)) := by
  unfold kappaMinus
  have h1ma : 0 < 1 - a_bar := by linarith
  have hden : 0 < (1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) := by
    have hs : 0 ≤ Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) := Real.sqrt_nonneg _
    linarith
  rw [div_eq_div_iff (by linarith) (ne_of_gt hden)]
  have hsq : Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S) ^ 2 =
      caraLambda a_bar A_eff sxi2 V_news S := Real.sq_sqrt hLam
  have hLdef : caraLambda a_bar A_eff sxi2 V_news S =
      (1 - a_bar) ^ 2 - 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news) := rfl
  nlinarith [hsq, hLdef]

/-- 2. Exact difference identity for `caraLambda(S1) - caraLambda(S2)`. -/
theorem caraLambda_diff_formula
    (a_bar A_eff sxi2 V_news S1 S2 : ℝ) :
    caraLambda a_bar A_eff sxi2 V_news S1 - caraLambda a_bar A_eff sxi2 V_news S2 =
      4 * (1 - a_bar) * (A_eff * V_news) * (S2 - S1) := by
  unfold caraLambda caraC2
  ring

/-- 3. Calm-domain Lipschitz bound on `kappaMinus(S)` when `caraLambda ≥ δ > 0`. -/
theorem kappaMinus_lipschitz_calm
    (a_bar A_eff sxi2 V_news delta S1 S2 : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news) (hdel : 0 < delta)
    (hc2_1 : 0 < caraC2 a_bar A_eff sxi2 S1)
    (hc2_2 : 0 < caraC2 a_bar A_eff sxi2 S2)
    (hLam1 : delta ≤ caraLambda a_bar A_eff sxi2 V_news S1)
    (hLam2 : delta ≤ caraLambda a_bar A_eff sxi2 V_news S2) :
    |kappaMinus a_bar A_eff sxi2 V_news S2 - kappaMinus a_bar A_eff sxi2 V_news S1| ≤
      kappaLipConst a_bar A_eff V_news delta * |S2 - S1| := by
  have h1ma : 0 < 1 - a_bar := by linarith
  have hAV : 0 < A_eff * V_news := mul_pos hA hV
  have hL1_nn : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S1 := le_trans (le_of_lt hdel) hLam1
  have hL2_nn : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S2 := le_trans (le_of_lt hdel) hLam2
  rw [kappaMinus_rationalized a_bar A_eff sxi2 V_news S1 ha hc2_1 hL1_nn]
  rw [kappaMinus_rationalized a_bar A_eff sxi2 V_news S2 ha hc2_2 hL2_nn]
  set s1 := Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S1)
  set s2 := Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S2)
  set sd := Real.sqrt delta
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdel
  have hs1_ge : sd ≤ s1 := Real.sqrt_le_sqrt hLam1
  have hs2_ge : sd ≤ s2 := Real.sqrt_le_sqrt hLam2
  have hd1_pos : 0 < (1 - a_bar) + s1 := by linarith
  have hd2_pos : 0 < (1 - a_bar) + s2 := by linarith
  have hdd_pos : 0 < (1 - a_bar) + sd := by linarith
  have hs12_pos : 0 < s1 + s2 := by linarith
  have hdiff : (2 * (A_eff * V_news)) / ((1 - a_bar) + s2) -
      (2 * (A_eff * V_news)) / ((1 - a_bar) + s1) =
      (2 * (A_eff * V_news)) * (s1 - s2) / (((1 - a_bar) + s1) * ((1 - a_bar) + s2)) := by
    field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by linarith),
    abs_of_pos (mul_pos hd1_pos hd2_pos)]
  have hs_id : (s1 - s2) * (s1 + s2) =
      caraLambda a_bar A_eff sxi2 V_news S1 - caraLambda a_bar A_eff sxi2 V_news S2 := by
    have hsq1 : s1 ^ 2 = caraLambda a_bar A_eff sxi2 V_news S1 := Real.sq_sqrt hL1_nn
    have hsq2 : s2 ^ 2 = caraLambda a_bar A_eff sxi2 V_news S2 := Real.sq_sqrt hL2_nn
    nlinarith
  have hs_abs : |s1 - s2| =
      4 * (1 - a_bar) * (A_eff * V_news) * |S2 - S1| / (s1 + s2) := by
    have h1 : |s1 - s2| * (s1 + s2) =
        4 * (1 - a_bar) * (A_eff * V_news) * |S2 - S1| := by
      rw [← abs_of_pos hs12_pos, ← abs_mul, hs_id, caraLambda_diff_formula, abs_mul,
        abs_of_pos (mul_pos (mul_pos (by norm_num) h1ma) hAV)]
    exact eq_div_of_mul_eq (ne_of_gt hs12_pos) h1
  rw [hs_abs]
  have hden1 : ((1 - a_bar) + sd) ^ 2 ≤ ((1 - a_bar) + s1) * ((1 - a_bar) + s2) := by
    nlinarith
  have hden2 : 2 * sd ≤ s1 + s2 := by linarith
  have hnum_nn : 0 ≤ 2 * (A_eff * V_news) * (4 * (1 - a_bar) * (A_eff * V_news) * |S2 - S1|) := by
    positivity
  unfold kappaLipConst
  calc
    2 * (A_eff * V_news) * (4 * (1 - a_bar) * (A_eff * V_news) * |S2 - S1| / (s1 + s2)) /
        (((1 - a_bar) + s1) * ((1 - a_bar) + s2))
        = (2 * (A_eff * V_news) * (4 * (1 - a_bar) * (A_eff * V_news) * |S2 - S1|)) /
            ((s1 + s2) * (((1 - a_bar) + s1) * ((1 - a_bar) + s2))) := by
          field_simp [ne_of_gt hs12_pos, ne_of_gt hd1_pos, ne_of_gt hd2_pos]
    _ ≤ (2 * (A_eff * V_news) * (4 * (1 - a_bar) * (A_eff * V_news) * |S2 - S1|)) /
            ((2 * sd) * ((1 - a_bar) + sd) ^ 2) := by
          apply div_le_div_of_nonneg_left hnum_nn (by positivity)
          exact mul_le_mul hden2 hden1 (by positivity) (by positivity)
    _ = 4 * (1 - a_bar) * (A_eff * V_news) ^ 2 / (sd * ((1 - a_bar) + sd) ^ 2) * |S2 - S1| := by
          field_simp [ne_of_gt hsd_pos, ne_of_gt hdd_pos]

/-- 4. Budget Lipschitz bound on a bounded horizon grid `r_j ≤ r_bar < 1`. -/
theorem budget_l1_lipschitz
    {n : ℕ} (r w1 w2 : Fin n → ℝ) (r_bar : ℝ)
    (hr_bar : r_bar < 1)
    (hr : ∀ j, r j ≤ r_bar) :
    |∑ j : Fin n, w1 j / (1 - r j) - ∑ j : Fin n, w2 j / (1 - r j)| ≤
      (1 / (1 - r_bar)) * ∑ j : Fin n, |w1 j - w2 j| := by
  have h1mr : 0 < 1 - r_bar := by linarith
  have hsum : ∑ j : Fin n, w1 j / (1 - r j) - ∑ j : Fin n, w2 j / (1 - r j) =
      ∑ j : Fin n, (w1 j - w2 j) / (1 - r j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  calc
    |∑ j : Fin n, (w1 j - w2 j) / (1 - r j)|
        ≤ ∑ j : Fin n, |(w1 j - w2 j) / (1 - r j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (1 / (1 - r_bar)) * |w1 j - w2 j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : 0 < 1 - r j := by linarith [hr j]
          rw [abs_div, abs_of_pos hj, div_eq_mul_inv, mul_comm]
          gcongr
          rw [one_div]
          exact inv_anti₀ h1mr (by linarith [hr j])
    _ = (1 / (1 - r_bar)) * ∑ j : Fin n, |w1 j - w2 j| := by
          rw [← Finset.mul_sum]

/-- 5. Exact fold-gap identity and two-sided `sqrt(Lambda)` scaling bounds. -/
theorem kappaFold_gap_bounds
    (a_bar A_eff sxi2 V_news S : ℝ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news)
    (hc2 : 0 < caraC2 a_bar A_eff sxi2 S)
    (hLam : 0 ≤ caraLambda a_bar A_eff sxi2 V_news S) :
    let gap := kappaFold a_bar A_eff V_news - kappaMinus a_bar A_eff sxi2 V_news S
    let sL := Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)
    (A_eff * V_news / (1 - a_bar) ^ 2) * sL ≤ gap ∧
      gap ≤ (2 * (A_eff * V_news) / (1 - a_bar) ^ 2) * sL := by
  intro gap sL
  have h1ma : 0 < 1 - a_bar := by linarith
  have hAV : 0 < A_eff * V_news := mul_pos hA hV
  have hsL_nn : 0 ≤ sL := Real.sqrt_nonneg _
  have hsL_le : sL ≤ 1 - a_bar := by
    have hL_le : caraLambda a_bar A_eff sxi2 V_news S ≤ (1 - a_bar) ^ 2 := by
      unfold caraLambda
      have : 0 < 4 * caraC2 a_bar A_eff sxi2 S * (A_eff * V_news) := by positivity
      linarith
    rw [← Real.sqrt_sq (le_of_lt h1ma)]
    exact Real.sqrt_le_sqrt hL_le
  have hgap_eq : gap = 2 * (A_eff * V_news) * sL / ((1 - a_bar) * ((1 - a_bar) + sL)) := by
    change kappaFold a_bar A_eff V_news - kappaMinus a_bar A_eff sxi2 V_news S = _
    rw [kappaMinus_rationalized a_bar A_eff sxi2 V_news S ha hc2 hLam]
    unfold kappaFold
    have hden : 0 < (1 - a_bar) + sL := by linarith
    field_simp [ne_of_gt h1ma, ne_of_gt hden]
    ring
  rw [hgap_eq]
  constructor
  · have hden_le : (1 - a_bar) * ((1 - a_bar) + sL) ≤ 2 * (1 - a_bar) ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ 2 * (A_eff * V_news) * sL := by positivity
    calc
      (A_eff * V_news / (1 - a_bar) ^ 2) * sL
          = (2 * (A_eff * V_news) * sL) / (2 * (1 - a_bar) ^ 2) := by
            field_simp [ne_of_gt h1ma]
      _ ≤ (2 * (A_eff * V_news) * sL) / ((1 - a_bar) * ((1 - a_bar) + sL)) := by
            exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
  · have hden_ge : (1 - a_bar) ^ 2 ≤ (1 - a_bar) * ((1 - a_bar) + sL) := by nlinarith
    have hnum_nn : 0 ≤ 2 * (A_eff * V_news) * sL := by positivity
    calc
      (2 * (A_eff * V_news) * sL) / ((1 - a_bar) * ((1 - a_bar) + sL))
          ≤ (2 * (A_eff * V_news) * sL) / ((1 - a_bar) ^ 2) := by
            exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
      _ = (2 * (A_eff * V_news) / (1 - a_bar) ^ 2) * sL := by ring

/-- 6. Constant-rate finite-time comparison theorem via Mean Value Theorem:
    if `f'(t) ≤ -c_0 < 0` on `[0, t]`, then `f(t) ≤ f(0) - c_0 * t`, so `f(t) ≤ 0` for `t ≥ f(0)/c_0`. -/
theorem finite_time_blowup_mvt
    (f f' : ℝ → ℝ) (c0 t : ℝ)
    (hc0 : 0 < c0) (ht : 0 < t)
    (hcont : ContinuousOn f (Set.Icc 0 t))
    (hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo 0 t, f' x ≤ -c0)
    (ht_hit : f 0 / c0 ≤ t) :
    f t ≤ 0 := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' ht hcont hderiv
  have hfc : f' c ≤ -c0 := hbound c hc_mem
  have hslope : (f t - f 0) / (t - 0) ≤ -c0 := by rw [← hc_eq]; exact hfc
  have hft : f t ≤ f 0 - c0 * t := by
    have ht0 : 0 < t - 0 := by linarith
    have := (div_le_iff₀ ht0).mp hslope
    linarith
  have hhit : f 0 ≤ t * c0 := (div_le_iff₀ hc0).mp ht_hit
  linarith

/-- 7. Exact `(T* - t)^(2/3)` and `(T* - t)^(1/3)` blow-up scaling relation. -/
theorem blowup_scaling_relation
    (c T_star t Lam sL : ℝ)
    (hc : 0 < c) (ht : t < T_star)
    (_hLam_nn : 0 ≤ Lam) (hsL_nn : 0 ≤ sL)
    (hsL_sq : sL ^ 2 = Lam)
    (hLam_ode : Lam ^ 3 = ((3 / 2 : ℝ) * c * (T_star - t)) ^ 2) :
    sL ^ 3 = (3 / 2 : ℝ) * c * (T_star - t) := by
  have h_eq : (sL ^ 3) ^ 2 = ((3 / 2 : ℝ) * c * (T_star - t)) ^ 2 := by
    calc
      (sL ^ 3) ^ 2 = (sL ^ 2) ^ 3 := by ring
      _ = Lam ^ 3 := by rw [hsL_sq]
      _ = ((3 / 2 : ℝ) * c * (T_star - t)) ^ 2 := hLam_ode
  have h_rhs_nn : 0 ≤ (3 / 2 : ℝ) * c * (T_star - t) := by
    have : 0 < T_star - t := by linarith
    positivity
  have h_lhs_nn : 0 ≤ sL ^ 3 := pow_nonneg hsL_nn 3
  have hsub : (sL ^ 3 - (3 / 2 : ℝ) * c * (T_star - t)) *
      (sL ^ 3 + (3 / 2 : ℝ) * c * (T_star - t)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hsub with h_zero | h_sum
  · linarith
  · have h_rhs_pos : 0 < (3 / 2 : ℝ) * c * (T_star - t) := by
      have : 0 < T_star - t := by linarith
      positivity
    linarith

/-- 8. Rank-1 Volterra Schur stability vs. 2-mode bandwidth-spread spectral escape (via IVT). -/
theorem rank1_schur_stable
    (r0 gamma_ad kappa w : ℝ)
    (hr0 : 0 ≤ r0) (hg : 0 ≤ gamma_ad) (hk : 0 ≤ kappa) (hw : 0 ≤ w)
    (hlt : r0 + gamma_ad * kappa * w < 1) :
    |r0 + gamma_ad * kappa * w| < 1 := by
  have hnn : 0 ≤ r0 + gamma_ad * kappa * w := by positivity
  rw [abs_of_nonneg hnn]
  exact hlt

noncomputable def twoModeCharPoly (r1 r2 w1 w2 g z : ℝ) : ℝ :=
  (z - r1) * (z - r2) - g * (w1 * (z - r2) + w2 * (z - r1))

theorem bandwidth_spread_spectral_escape
    (r1 r2 w1 w2 g : ℝ)
    (hr1 : r1 < 1) (hr2 : r2 < 1)
    (h_escape : 1 < g * (w1 / (1 - r1) + w2 / (1 - r2))) :
    ∃ z : ℝ, 1 < z ∧ twoModeCharPoly r1 r2 w1 w2 g z = 0 := by
  have h1mr1 : 0 < 1 - r1 := by linarith
  have h1mr2 : 0 < 1 - r2 := by linarith
  have hP1 : twoModeCharPoly r1 r2 w1 w2 g 1 < 0 := by
    unfold twoModeCharPoly
    have hmul : (1 - r1) * (1 - r2) <
        g * (w1 / (1 - r1) + w2 / (1 - r2)) * ((1 - r1) * (1 - r2)) := by
      exact lt_mul_of_one_lt_left (mul_pos h1mr1 h1mr2) h_escape
    have heq : g * (w1 / (1 - r1) + w2 / (1 - r2)) * ((1 - r1) * (1 - r2)) =
        g * (w1 * (1 - r2) + w2 * (1 - r1)) := by
      field_simp [ne_of_gt h1mr1, ne_of_gt h1mr2]
    linarith
  set B := |r1| + |r2| + |g * (w1 + w2)| + |g * (w1 * r2 + w2 * r1)| + 2
  have hB1 : 1 < B := by
    have : 0 ≤ |r1| + |r2| + |g * (w1 + w2)| + |g * (w1 * r2 + w2 * r1)| := by positivity
    linarith
  have hPB : 0 < twoModeCharPoly r1 r2 w1 w2 g B := by
    unfold twoModeCharPoly
    have h1 : B - r1 ≥ B - |r1| := by linarith [le_abs_self r1]
    have h2 : B - r2 ≥ B - |r2| := by linarith [le_abs_self r2]
    have h3 : g * (w1 * (B - r2) + w2 * (B - r1)) =
        g * (w1 + w2) * B - g * (w1 * r2 + w2 * r1) := by ring
    have h4 : g * (w1 + w2) * B ≤ |g * (w1 + w2)| * B := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h5 : -g * (w1 * r2 + w2 * r1) ≤ |g * (w1 * r2 + w2 * r1)| := by
      linarith [neg_le_abs (g * (w1 * r2 + w2 * r1))]
    nlinarith [abs_nonneg r1, abs_nonneg r2, abs_nonneg (g * (w1 + w2)),
      abs_nonneg (g * (w1 * r2 + w2 * r1))]
  have hcont : ContinuousOn (twoModeCharPoly r1 r2 w1 w2 g) (Set.Icc 1 B) := by
    unfold twoModeCharPoly
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (twoModeCharPoly r1 r2 w1 w2 g 1)
      (twoModeCharPoly r1 r2 w1 w2 g B) := ⟨le_of_lt hP1, le_of_lt hPB⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (le_of_lt hB1) hcont h0_mem
  have hz_gt : 1 < z := by
    rcases eq_or_lt_of_le hz_mem.1 with h_eq | h_lt
    · exfalso; rw [← h_eq] at hz_eq; linarith
    · exact h_lt
  exact ⟨z, hz_gt, hz_eq⟩

/-- 10. Exact real derivative of equilibrium dealer impact `kappaMinus` with respect to
    aggregate feedback budget `S` on the calm domain `caraLambda > 0`:
    `d(kappa_-)/dS = (1 - a_bar) * kappa_-(S)^2 / sqrt(caraLambda(S))`, demonstrating characteristic
    speed blow-up as `caraLambda(S) ↓ 0`. -/
theorem hasDerivAt_kappaMinus_S
    (a_bar A_eff sxi2 V_news S : ℝ)
    (ha : a_bar < 1)
    (hc2 : 0 < caraC2 a_bar A_eff sxi2 S)
    (hLam : 0 < caraLambda a_bar A_eff sxi2 V_news S) :
    HasDerivAt (kappaMinus a_bar A_eff sxi2 V_news)
      ((1 - a_bar) * (kappaMinus a_bar A_eff sxi2 V_news S) ^ 2 /
        Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)) S := by
  have h1ma : 0 < 1 - a_bar := by linarith
  set g : ℝ → ℝ := fun x =>
    (2 * (A_eff * V_news)) /
      ((1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news x))
  have hc2_cont : Continuous (caraC2 a_bar A_eff sxi2) := by
    unfold caraC2; fun_prop
  have hLam_cont : Continuous (caraLambda a_bar A_eff sxi2 V_news) := by
    unfold caraLambda caraC2; fun_prop
  have hev_c2 : ∀ᶠ x in nhds S, 0 < caraC2 a_bar A_eff sxi2 x :=
    hc2_cont.tendsto S (Ioi_mem_nhds hc2)
  have hev_Lam : ∀ᶠ x in nhds S, 0 < caraLambda a_bar A_eff sxi2 V_news x :=
    hLam_cont.tendsto S (Ioi_mem_nhds hLam)
  have hev_eq : kappaMinus a_bar A_eff sxi2 V_news =ᶠ[nhds S] g := by
    filter_upwards [hev_c2, hev_Lam] with x hx_c2 hx_Lam
    exact kappaMinus_rationalized a_bar A_eff sxi2 V_news x ha hx_c2 hx_Lam.le
  have hd_c2 : HasDerivAt (caraC2 a_bar A_eff sxi2) (1 - a_bar) S := by
    unfold caraC2
    simpa using (HasDerivAt.const_mul (1 - a_bar) (hasDerivAt_id S)).const_add (A_eff * sxi2)
  have hd_Lam : HasDerivAt (caraLambda a_bar A_eff sxi2 V_news)
      (-4 * (1 - a_bar) * (A_eff * V_news)) S := by
    unfold caraLambda
    have hmul : HasDerivAt (fun x => 4 * caraC2 a_bar A_eff sxi2 x * (A_eff * V_news))
        (4 * (1 - a_bar) * (A_eff * V_news)) S := by
      simpa [mul_assoc] using (hd_c2.const_mul 4).mul_const (A_eff * V_news)
    have hsub := HasDerivAt.sub (hasDerivAt_const S ((1 - a_bar) ^ 2)) hmul
    convert hsub using 1
    ring
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (caraLambda a_bar A_eff sxi2 V_news x))
      ((-4 * (1 - a_bar) * (A_eff * V_news)) /
        (2 * Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S))) S :=
    hd_Lam.sqrt (ne_of_gt hLam)
  have hd_den : HasDerivAt
      (fun x => (1 - a_bar) + Real.sqrt (caraLambda a_bar A_eff sxi2 V_news x))
      ((-4 * (1 - a_bar) * (A_eff * V_news)) /
        (2 * Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S))) S := by
    simpa using hd_sqrt.const_add (1 - a_bar)
  set sL := Real.sqrt (caraLambda a_bar A_eff sxi2 V_news S)
  have hsL_pos : 0 < sL := Real.sqrt_pos.mpr hLam
  have hden_pos : 0 < (1 - a_bar) + sL := by linarith
  have hd_g_raw : HasDerivAt g
      ((0 * ((1 - a_bar) + sL) -
        (2 * (A_eff * V_news)) *
          ((-4 * (1 - a_bar) * (A_eff * V_news)) / (2 * sL))) /
        ((1 - a_bar) + sL) ^ 2) S :=
    (hasDerivAt_const S (2 * (A_eff * V_news))).div hd_den (ne_of_gt hden_pos)
  have hval :
      (0 * ((1 - a_bar) + sL) -
        (2 * (A_eff * V_news)) *
          ((-4 * (1 - a_bar) * (A_eff * V_news)) / (2 * sL))) /
        ((1 - a_bar) + sL) ^ 2 =
      (1 - a_bar) * (kappaMinus a_bar A_eff sxi2 V_news S) ^ 2 / sL := by
    rw [kappaMinus_rationalized a_bar A_eff sxi2 V_news S ha hc2 hLam.le]
    field_simp [ne_of_gt hsL_pos, ne_of_gt hden_pos]
    ring
  rw [hval] at hd_g_raw
  exact hev_eq.hasDerivAt_iff.mpr hd_g_raw

/-- 11. Nonlinear singular blow-up ODE integration (`Lam'(x) ≤ -c / sqrt(Lam(x))`):
    any positive differentiable trajectory `Lam` on `[0, t]` (`t > 0`, `c > 0`) obeying the
    singular fold differential inequality satisfies
    `(2/3) * (sqrt(Lam t))^3 ≤ (2/3) * (sqrt(Lam 0))^3 - c * t`
    and cannot remain strictly positive up to or beyond `T* = (2 / (3 * c)) * (sqrt(Lam 0))^3`. -/
theorem singular_fold_ode_blowup_time
    (Lam Lam' : ℝ → ℝ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t)
    (hcont : ContinuousOn Lam (Set.Icc 0 t))
    (hpos : ∀ x ∈ Set.Icc 0 t, 0 < Lam x)
    (hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt Lam (Lam' x) x)
    (hode : ∀ x ∈ Set.Ioo 0 t, Lam' x ≤ -c / Real.sqrt (Lam x)) :
    (2 / 3 : ℝ) * (Real.sqrt (Lam t)) ^ 3 ≤
        (2 / 3 : ℝ) * (Real.sqrt (Lam 0)) ^ 3 - c * t ∧
      t < (2 / (3 * c)) * (Real.sqrt (Lam 0)) ^ 3 := by
  set Phi : ℝ → ℝ := fun x => (2 / 3 : ℝ) * (Real.sqrt (Lam x)) ^ 3
  set Phi' : ℝ → ℝ := fun x => Real.sqrt (Lam x) * Lam' x
  have hPhi_cont : ContinuousOn Phi (Set.Icc 0 t) := by
    have hsqrt_cont : ContinuousOn (fun x => Real.sqrt (Lam x)) (Set.Icc 0 t) :=
      Real.continuous_sqrt.comp_continuousOn hcont
    exact continuousOn_const.mul (hsqrt_cont.pow 3)
  have hPhi_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt Phi (Phi' x) x := by
    intro x hx
    have hx_pos : 0 < Lam x := hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hsx_pos : 0 < Real.sqrt (Lam x) := Real.sqrt_pos.mpr hx_pos
    have hd_s : HasDerivAt (fun y => Real.sqrt (Lam y))
        (Lam' x / (2 * Real.sqrt (Lam x))) x :=
      (hderiv x hx).sqrt (ne_of_gt hx_pos)
    have hd_pow : HasDerivAt (fun y => (Real.sqrt (Lam y)) ^ 3)
        (3 * (Real.sqrt (Lam x)) ^ 2 * (Lam' x / (2 * Real.sqrt (Lam x)))) x := by
      have hp := hd_s.pow 3
      convert hp using 1
    have hd_mul := hd_pow.const_mul (2 / 3 : ℝ)
    have hsimp : (2 / 3 : ℝ) *
        (3 * (Real.sqrt (Lam x)) ^ 2 * (Lam' x / (2 * Real.sqrt (Lam x)))) =
        Real.sqrt (Lam x) * Lam' x := by
      field_simp [ne_of_gt hsx_pos]
    rw [hsimp] at hd_mul
    exact hd_mul
  obtain ⟨xi, hxi_mem, hxi_eq⟩ := exists_hasDerivAt_eq_slope Phi Phi' ht hPhi_cont hPhi_deriv
  have hxi_pos : 0 < Real.sqrt (Lam xi) :=
    Real.sqrt_pos.mpr (hpos xi ⟨le_of_lt hxi_mem.1, le_of_lt hxi_mem.2⟩)
  have hPhi'_le : Phi' xi ≤ -c := by
    dsimp [Phi']
    have h1 := mul_le_mul_of_nonneg_left (hode xi hxi_mem) hxi_pos.le
    have h2 : Real.sqrt (Lam xi) * (-c / Real.sqrt (Lam xi)) = -c := by
      field_simp [ne_of_gt hxi_pos]
    linarith
  have hslope : (Phi t - Phi 0) / (t - 0) ≤ -c := by
    rw [← hxi_eq]; exact hPhi'_le
  have hPhi_bound : Phi t ≤ Phi 0 - c * t := by
    have ht0 : 0 < t - 0 := by linarith
    have := (div_le_iff₀ ht0).mp hslope
    linarith
  refine ⟨hPhi_bound, ?_⟩
  have hPhit_pos : 0 < Phi t := by
    dsimp [Phi]
    have hst : 0 < Real.sqrt (Lam t) :=
      Real.sqrt_pos.mpr (hpos t ⟨le_of_lt ht, le_rfl⟩)
    positivity
  have hct_lt : c * t < (2 / 3 : ℝ) * (Real.sqrt (Lam 0)) ^ 3 := by
    dsimp [Phi] at hPhi_bound hPhit_pos
    linarith
  have hdiv : t < ((2 / 3 : ℝ) * (Real.sqrt (Lam 0)) ^ 3) / c :=
    (lt_div_iff₀ hc).mpr (by linarith)
  have hrhs_eq : ((2 / 3 : ℝ) * (Real.sqrt (Lam 0)) ^ 3) / c =
      (2 / (3 * c)) * (Real.sqrt (Lam 0)) ^ 3 := by
    field_simp [ne_of_gt hc]
  linarith

/-- 12. Exact closed-form solution of the singular fold blow-up ODE:
    `exactFoldTrajectory c T_star t = ((3/2) * c * (T_star - t))^(2/3)` is strictly positive
    for `t < T_star` (`c > 0`) and satisfies `Lam'(t) = -c / sqrt(Lam(t))`. -/
theorem exact_fold_ode_solution_hasDerivAt
    (c T_star t : ℝ)
    (hc : 0 < c) (ht : t < T_star) :
    0 < exactFoldTrajectory c T_star t ∧
      HasDerivAt (exactFoldTrajectory c T_star)
        (-c / Real.sqrt (exactFoldTrajectory c T_star t)) t := by
  set u : ℝ → ℝ := fun x => (3 / 2 : ℝ) * c * (T_star - x)
  have hu_pos : 0 < u t := by
    dsimp [u]
    have : 0 < T_star - t := by linarith
    positivity
  have hLam_pos : 0 < exactFoldTrajectory c T_star t := by
    unfold exactFoldTrajectory
    exact Real.rpow_pos_of_pos hu_pos ((2 : ℝ) / 3)
  refine ⟨hLam_pos, ?_⟩
  have hd_u : HasDerivAt u (-(3 / 2 : ℝ) * c) t := by
    have hd_sub : HasDerivAt (fun x => T_star - x) (-1) t := by
      have hs := (hasDerivAt_const t T_star).sub (hasDerivAt_id t)
      have hfun : (fun x => T_star - x) = (fun _ => T_star) - id := by ext z; rfl
      have hval2 : (-1 : ℝ) = 0 - 1 := by ring
      rw [hfun, hval2]
      exact hs
    have hd_mul := hd_sub.const_mul ((3 / 2 : ℝ) * c)
    convert hd_mul using 1
    ring
  have hd_rpow : HasDerivAt (exactFoldTrajectory c T_star)
      (u t ^ ((2 : ℝ) / 3 - 1) * ((2 : ℝ) / 3) * (-(3 / 2 : ℝ) * c)) t := by
    unfold exactFoldTrajectory
    have hrp := HasDerivAt.rpow_const hd_u (p := (2 : ℝ) / 3) (Or.inl (ne_of_gt hu_pos))
    convert hrp using 1
    ring
  have hsqrt_eq : Real.sqrt (exactFoldTrajectory c T_star t) = u t ^ ((1 : ℝ) / 3) := by
    unfold exactFoldTrajectory
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hval :
      u t ^ ((2 : ℝ) / 3 - 1) * ((2 : ℝ) / 3) * (-(3 / 2 : ℝ) * c) =
        -c / Real.sqrt (exactFoldTrajectory c T_star t) := by
    rw [hsqrt_eq]
    have hpow_neg : u t ^ ((2 : ℝ) / 3 - 1) = (u t ^ ((1 : ℝ) / 3))⁻¹ := by
      have h1 : (2 : ℝ) / 3 - 1 = -((1 : ℝ) / 3) := by norm_num
      rw [h1, Real.rpow_neg hu_pos.le]
    rw [hpow_neg]
    ring
  rw [hval] at hd_rpow
  exact hd_rpow

/-- 13. 1D Measure-Transport Continuity PDE Mass Conservation:
    if density `rho` and velocity field `v` on `[0, r_bar]` obey the continuity PDE
    `dt_rho(r) + dr(v(r) * rho(r)) = 0` with zero-flux boundary conditions
    `v(0) * rho(0) = 0` and `v(r_bar) * rho(r_bar) = 0`, total trading mass is conserved:
    `∫ r in 0..r_bar, dt_rho r = 0`. -/
theorem transport_pde_mass_conservation
    (dt_rho dx_flux v rho : ℝ → ℝ) (r_bar : ℝ)
    (hpde : ∀ r ∈ Set.uIcc 0 r_bar, dt_rho r + dx_flux r = 0)
    (hflux : ∀ r ∈ Set.uIcc 0 r_bar, HasDerivAt (fun x => v x * rho x) (dx_flux r) r)
    (hint_dt : IntervalIntegrable dt_rho MeasureTheory.volume 0 r_bar)
    (hint_dx : IntervalIntegrable dx_flux MeasureTheory.volume 0 r_bar)
    (hbc0 : v 0 * rho 0 = 0)
    (hbcr : v r_bar * rho r_bar = 0) :
    ∫ r in (0 : ℝ)..r_bar, dt_rho r = 0 := by
  have hsum_zero : ∫ r in (0 : ℝ)..r_bar, (dt_rho r + dx_flux r) = 0 := by
    have heq : Set.EqOn (fun r => dt_rho r + dx_flux r) (fun _ => (0 : ℝ)) (Set.uIcc 0 r_bar) :=
      fun r hr => hpde r hr
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hsplit := intervalIntegral.integral_add hint_dt hint_dx
  have hftc : ∫ r in (0 : ℝ)..r_bar, dx_flux r = v r_bar * rho r_bar - v 0 * rho 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hflux hint_dx
  linarith

/-- Helper version with explicit `0 ≤ r_bar` hypothesis and weak-form integration by parts
    for the continuum feedback budget `S(t) = ∫_0^{r_bar} (1 - r)⁻¹ ρ(t, r) dr`:
    under the 1D continuity PDE `dt_rho r + dx_flux r = 0` on `[0, r_bar]` (`0 ≤ r_bar < 1`)
    with zero-flux boundaries, the time derivative of aggregate feedback budget satisfies
    `∫ r in 0..r_bar, (1 / (1 - r)) * dt_rho r = ∫ r in 0..r_bar, (v r * rho r) / (1 - r)^2`. -/
theorem transport_pde_budget_evolution
    (dt_rho dx_flux v rho : ℝ → ℝ) (r_bar : ℝ)
    (hr0 : 0 ≤ r_bar) (hr1 : r_bar < 1)
    (hpde : ∀ r ∈ Set.uIcc 0 r_bar, dt_rho r + dx_flux r = 0)
    (hflux : ∀ r ∈ Set.uIcc 0 r_bar, HasDerivAt (fun x => v x * rho x) (dx_flux r) r)
    (hint_wdt : IntervalIntegrable (fun r => (1 / (1 - r)) * dt_rho r)
      MeasureTheory.volume 0 r_bar)
    (hint_wdx : IntervalIntegrable (fun r => (1 / (1 - r)) * dx_flux r)
      MeasureTheory.volume 0 r_bar)
    (hint_rhs : IntervalIntegrable (fun r => (v r * rho r) / (1 - r) ^ 2)
      MeasureTheory.volume 0 r_bar)
    (hbc0 : v 0 * rho 0 = 0)
    (hbcr : v r_bar * rho r_bar = 0) :
    ∫ r in (0 : ℝ)..r_bar, (1 / (1 - r)) * dt_rho r =
      ∫ r in (0 : ℝ)..r_bar, (v r * rho r) / (1 - r) ^ 2 := by
  have huIcc : Set.uIcc 0 r_bar = Set.Icc 0 r_bar := Set.uIcc_of_le hr0
  set Psi : ℝ → ℝ := fun x => (1 / (1 - x)) * (v x * rho x)
  set Psi' : ℝ → ℝ := fun x => (v x * rho x) / (1 - x) ^ 2 + (1 / (1 - x)) * dx_flux x
  have hPsi_deriv : ∀ x ∈ Set.Icc 0 r_bar, HasDerivAt Psi (Psi' x) x := by
    intro x hx
    have hx_u : x ∈ Set.uIcc 0 r_bar := by rw [huIcc]; exact hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun y => 1 - y) (-1) x := by
      have hs := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hfun : (fun y : ℝ => 1 - y) = (fun _ => (1 : ℝ)) - id := by ext z; rfl
      have hval2 : (-1 : ℝ) = 0 - 1 := by ring
      rw [hfun, hval2]
      exact hs
    have hd_weight : HasDerivAt (fun y => (1 : ℝ) / (1 - y)) (1 / (1 - x) ^ 2) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).div hd_sub (ne_of_gt h1mx)
      convert hd using 1
      ring
    have hd_prod := hd_weight.mul (hflux x hx_u)
    convert hd_prod using 1
    dsimp [Psi']
    ring
  have hPsi_cont : ContinuousOn Psi (Set.Icc 0 r_bar) := fun x hx =>
    (hPsi_deriv x hx).continuousAt.continuousWithinAt
  have hint_Psi' : IntervalIntegrable Psi' MeasureTheory.volume 0 r_bar :=
    hint_rhs.add hint_wdx
  have hPsi_deriv_u : ∀ x ∈ Set.uIcc 0 r_bar, HasDerivAt Psi (Psi' x) x := by
    intro x hx
    rw [huIcc] at hx
    exact hPsi_deriv x hx
  have hftc : ∫ r in (0 : ℝ)..r_bar, Psi' r = Psi r_bar - Psi 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hPsi_deriv_u hint_Psi'
  have hPsi_bc : Psi r_bar - Psi 0 = 0 := by
    dsimp [Psi]
    rw [hbc0, hbcr]
    ring
  have hsplit := intervalIntegral.integral_add hint_rhs hint_wdx
  have hwsum : ∫ r in (0 : ℝ)..r_bar,
      ((1 / (1 - r)) * dt_rho r + (1 / (1 - r)) * dx_flux r) = 0 := by
    have heq : Set.EqOn
        (fun r => (1 / (1 - r)) * dt_rho r + (1 / (1 - r)) * dx_flux r)
        (fun _ => (0 : ℝ)) (Set.uIcc 0 r_bar) := by
      intro r hr
      have h0 := hpde r hr
      calc
        (1 / (1 - r)) * dt_rho r + (1 / (1 - r)) * dx_flux r
            = (1 / (1 - r)) * (dt_rho r + dx_flux r) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hwsplit := intervalIntegral.integral_add hint_wdt hint_wdx
  change ∫ r in (0 : ℝ)..r_bar, (v r * rho r) / (1 - r) ^ 2 + (1 / (1 - r)) * dx_flux r = _ at hftc
  linarith

end MasterEquationFlashCrash
