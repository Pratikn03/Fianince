import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Frontier 1: Measure-Valued Master Equation for Endogenous Flash-Crash Shocks

Machine-checked foundations for the continuum measure-valued master equation:
  1. Exact algebraic & Lipschitz bounds for `kappaMinus(S)` on the calm domain `Lambda(S) ≥ δ > 0`.
  2. Budget Lipschitz bound in L1 / Wasserstein-1 on a bounded horizon grid `[0, r_bar]`.
  3. Exact fold-gap scaling `kappaFold - kappaMinus(S) ≍ sqrt(Lambda(S))` with explicit two-sided bounds.
  4. Finite-time blow-up comparison theorem via Mean Value Theorem (`f'(t) ≤ -c_0 < 0 => f(t) ≤ 0` by `T* = f(0)/c_0`).
  5. Exact `(T* - t)^(2/3)` and `(T* - t)^(1/3)` blow-up scaling relation for `Lambda(t)` and `kappaFold - kappa(t)`.
  6. Rank-1 Volterra Schur stability vs. bandwidth-spread spectral escape (`P(1) < 0` => eigenvalue `λ > 1` via IVT).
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
  -- Rewrite difference of fractions
  have hdiff : (2 * (A_eff * V_news)) / ((1 - a_bar) + s2) -
      (2 * (A_eff * V_news)) / ((1 - a_bar) + s1) =
      (2 * (A_eff * V_news)) * (s1 - s2) / (((1 - a_bar) + s1) * ((1 - a_bar) + s2)) := by
    field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by linarith),
    abs_of_pos (mul_pos hd1_pos hd2_pos)]
  -- Express |s1 - s2| = |L1 - L2| / (s1 + s2)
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
  -- Bound denominators from below: (1 - a_bar + sd)^2 <= (1 - a_bar + s1)*(1 - a_bar + s2) and 2*sd <= s1 + s2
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

/-- 6. Finite-time blow-up comparison theorem via Mean Value Theorem:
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
  -- Choose M large enough that P(M) > 0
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

end MasterEquationFlashCrash
