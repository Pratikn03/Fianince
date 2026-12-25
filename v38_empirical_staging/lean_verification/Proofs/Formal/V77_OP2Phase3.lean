import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.IntermediateValue
import Proofs.Formal.V77_OpenProblem2

/-!
# V77_OP2Phase3: Phase 3 Large-z Uniqueness Core Theorems (Open Problem 2)

Machine-checked in Lean 4.34.1 + Mathlib with standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

Formalizes the proved core theorems of `phase3_large_z_uniqueness.tex`
(for `N >= 2`, `z > 0`), reusing `V77OpenProblem2.betaVal`:

1. **Proposition 1.1 & Lemma 1.2 (Exact Asymptotic Maxwell Root `alpha*(N)`):**
   - `maxwellAsymp α = (α - 1) * sqrt(α^2 + 2α) = (α - 1) * (betaVal α - 1)`.
   - `strictMonoOn_maxwellAsymp`: strictly increasing on `[1, ∞)`, with `maxwellAsymp 1 = 0`.
   - `hasDerivAt_maxwellAsymp` and `maxwellAsymp_deriv_gt_sqrt3`: derivative `> sqrt 3` on `(1, ∞)`.
   - `existsUnique_maxwell_root`: unique `α* > 1` with `maxwellAsymp α* = 1 / N` for all `N ≥ 2`.
   - `maxwell_root_enclosure`: sharp enclosure `1 + 1/(2.02*N) < α* < 1 + 1/(sqrt 3 * N)` for all `N ≥ 2`.
   - `maxwellAsymp_window_correction`: on `[1 + 1/(6N), 1 + 1/(4N)]`, `maxwellAsymp α ≤ 15/(32N) < 1/N`.
   - `maxwell_root_extended_window`: `1 + 1/(4N) < α* < 1 + 1/N` (and hence inside `[1 + 1/(6N), 1 + 1/N]`).
   - `maxwell_leading_coeff_identity`: exact algebraic simplification of the leading `z^2` coefficient.

2. **Lemma 2.2 (No-Second-Jump Sign Inequality):**
   - `no_second_jump_core_lb` and `no_second_jump_core_pos`: exact algebraic lower bound on `A_2(v_{j,2})`
     when `v_{j,2} ∈ (c_α, c_α + z]`, proving `A_2(v_{j,2}) > 0` whenever the error term is dominated by
     `q2_lo * (α * z) / N`.
   - `no_second_jump_integral_pos`: integral version using `intervalIntegral` for a monotone `pbar`.

3. **Lemma 3.4 (Exact Gaussian Log-Curvature Identity):**
   - For any measurable `p' : ℝ → ℝ` with `∀ y, 0 < p' y` and exponential growth bound
     `∃ C c, 0 ≤ C ∧ 0 ≤ c ∧ ∀ y, p' y ≤ C * exp (c * |y|)`:
     - Defines `gaussConv p' q = ∫ y, gaussPhi (y - q) * p' y` (i.e. `pbar'(q)`).
     - Proves `gaussConv_pos`, `hasDerivAt_gaussConv`, `hasDerivAt_gaussMoment1`,
       `hasDerivAt_log_gaussConv`, `hasDerivAt_gaussMean`.
     - Proves `gaussian_log_curvature_identity`:
       `deriv (deriv (log ∘ gaussConv p')) q = gaussVar p' q - 1` and `-1 ≤ deriv (deriv (log ∘ gaussConv p')) q`.
     - Proves `lower_bound_of_deriv2_ge_neg_one` and `gaussian_lower_bound_of_crit`:
       if `deriv (log ∘ gaussConv p') q_max = 0`, then
       `gaussConv p' q_max * exp (-h^2 / 2) ≤ gaussConv p' (q_max + h)` for all `h : ℝ`.

4. **Tier 1 / Tier 2 Bracket Separation (Theorem 2.3):**
   - `bracket_separation_from_deriv`: if `A_ref' ≤ -z` on `[a, b]` and `|A_i v_i - A_ref v_i| ≤ ε` with
     `A_i v_i = 0`, then `|v_1 - v_2| ≤ 2 * ε / z`.
   - `single_root_bracket`: if `A_ref v_ref = 0`, `A_ref' ≤ -z`, `|A v - A_ref v| ≤ ε`, and `A v = 0`,
     then `|v - v_ref| ≤ ε / z`.
   - `strict_separation_of_gap`: if `v_1 < v_2` and `2 * ε / z < v_2 - v_1`, then `A_2 v_2 < A_1 v_1`.
   - `tier2_gaussian_exponent`: for `v_cut = (1 + α) * z + z / 2` with `α ≥ 1 + 1 / (6 * N)` and `z ≥ 0`,
     `(9 / 8 + 1 / (12 * N)) * z^2 ≤ (v_cut^2 - ((1 + α) * z)^2) / 2`, yielding the `exp (-9/8 * z^2)` bound.
-/

namespace V77OP2Phase3

open Real MeasureTheory Filter Topology Set
open V77OpenProblem2 (betaVal lemma42_beta_bounds)

/-! ## Section 1: Proposition 1.1 & Lemma 1.2 — Exact Asymptotic Maxwell Root `alpha*(N)` -/

/-- Exact leading-order Maxwell functional coefficient `f(α) = (α - 1) * sqrt(α^2 + 2α)`. -/
noncomputable def maxwellAsymp (α : ℝ) : ℝ :=
  (α - 1) * Real.sqrt (α ^ 2 + 2 * α)

theorem maxwellAsymp_eq_betaVal (α : ℝ) :
    maxwellAsymp α = (α - 1) * (betaVal α - 1) := by
  unfold maxwellAsymp betaVal
  ring

@[simp]
theorem maxwellAsymp_one : maxwellAsymp 1 = 0 := by
  unfold maxwellAsymp
  ring

theorem continuous_maxwellAsymp : Continuous maxwellAsymp := by
  unfold maxwellAsymp
  fun_prop

theorem strictMonoOn_maxwellAsymp : StrictMonoOn maxwellAsymp (Ici 1) := by
  intro a ha b hb hab
  unfold maxwellAsymp
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have hsub_nn : 0 ≤ a - 1 := by linarith
  have hsub_lt : a - 1 < b - 1 := by linarith
  have hrad_a_pos : 0 < a ^ 2 + 2 * a := by nlinarith
  have hrad_lt : a ^ 2 + 2 * a < b ^ 2 + 2 * b := by nlinarith
  have hsqrt_lt : Real.sqrt (a ^ 2 + 2 * a) < Real.sqrt (b ^ 2 + 2 * b) :=
    Real.sqrt_lt_sqrt hrad_a_pos.le hrad_lt
  have hsqrt_b_pos : 0 < Real.sqrt (b ^ 2 + 2 * b) := Real.sqrt_pos.2 (by linarith)
  calc (a - 1) * Real.sqrt (a ^ 2 + 2 * a)
      ≤ (a - 1) * Real.sqrt (b ^ 2 + 2 * b) :=
        mul_le_mul_of_nonneg_left hsqrt_lt.le hsub_nn
    _ < (b - 1) * Real.sqrt (b ^ 2 + 2 * b) :=
        mul_lt_mul_of_pos_right hsub_lt hsqrt_b_pos

theorem hasDerivAt_maxwellAsymp {α : ℝ} (hα : 0 < α) :
    HasDerivAt maxwellAsymp
      (Real.sqrt (α ^ 2 + 2 * α) + (α - 1) * (α + 1) / Real.sqrt (α ^ 2 + 2 * α)) α := by
  unfold maxwellAsymp
  have hrad_pos : 0 < α ^ 2 + 2 * α := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 α := (hasDerivAt_id α).sub_const 1
  have hrad : HasDerivAt (fun x : ℝ => x ^ 2 + 2 * x) (2 * α + 2) α := by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * α) α := by
      simpa using (hasDerivAt_pow 2 α)
    have hb : HasDerivAt (fun x : ℝ => 2 * x) 2 α := by
      simpa using (hasDerivAt_id α).const_mul 2
    exact ha.add hb
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + 2 * x))
      ((2 * α + 2) / (2 * Real.sqrt (α ^ 2 + 2 * α))) α := by
    have hcomp := (Real.hasDerivAt_sqrt hrad_pos.ne').comp α hrad
    exact hcomp.congr_deriv (by ring)
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  have hsq_ne : Real.sqrt (α ^ 2 + 2 * α) ≠ 0 := (Real.sqrt_pos.2 hrad_pos).ne'
  field_simp [hsq_ne]

theorem maxwellAsymp_deriv_gt_sqrt3 {α : ℝ} (hα : 1 < α) :
    Real.sqrt 3 < deriv maxwellAsymp α := by
  have hα0 : 0 < α := by linarith
  rw [(hasDerivAt_maxwellAsymp hα0).deriv]
  have hrad_gt3 : (3 : ℝ) < α ^ 2 + 2 * α := by nlinarith
  have hsqrt_gt : Real.sqrt 3 < Real.sqrt (α ^ 2 + 2 * α) :=
    Real.sqrt_lt_sqrt (by norm_num) hrad_gt3
  have hterm_pos : 0 < (α - 1) * (α + 1) / Real.sqrt (α ^ 2 + 2 * α) := by
    have h1 : 0 < α - 1 := by linarith
    have h2 : 0 < α + 1 := by linarith
    have h3 : 0 < Real.sqrt (α ^ 2 + 2 * α) := Real.sqrt_pos.2 (by linarith)
    positivity
  linarith

/-- Lower bound at `α_3(N) = 1 + 1/N`: `sqrt 3 / N < maxwellAsymp (1 + 1/N)`. -/
theorem maxwellAsymp_alpha3_gt {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt 3 / (N : ℝ) < maxwellAsymp (1 + 1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  unfold maxwellAsymp
  have hrad : (3 : ℝ) < (1 + 1 / (N : ℝ)) ^ 2 + 2 * (1 + 1 / (N : ℝ)) := by
    have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    nlinarith
  have hsqrt : Real.sqrt 3 < Real.sqrt ((1 + 1 / (N : ℝ)) ^ 2 + 2 * (1 + 1 / (N : ℝ))) :=
    Real.sqrt_lt_sqrt (by norm_num) hrad
  have hsub : 1 + 1 / (N : ℝ) - 1 = 1 / (N : ℝ) := by ring
  rw [hsub]
  calc Real.sqrt 3 / (N : ℝ)
      = (1 / (N : ℝ)) * Real.sqrt 3 := by ring
    _ < (1 / (N : ℝ)) * Real.sqrt ((1 + 1 / (N : ℝ)) ^ 2 + 2 * (1 + 1 / (N : ℝ))) :=
        mul_lt_mul_of_pos_left hsqrt (by positivity)

/-- Upper bound at `α_1(N) = 1 + 1/(6N)`: `maxwellAsymp (1 + 1/(6N)) < 1/(3N)`. -/
theorem maxwellAsymp_alpha1_lt {N : ℕ} (hN : 2 ≤ N) :
    maxwellAsymp (1 + 1 / (6 * (N : ℝ))) < 1 / (3 * (N : ℝ)) := by
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hα_le : 1 + 1 / (6 * (N : ℝ)) ≤ 1 + 1 / (4 * (N : ℝ)) := by
    have : 1 / (6 * (N : ℝ)) ≤ 1 / (4 * (N : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hβ_le : betaVal (1 + 1 / (6 * (N : ℝ))) ≤ 23 / 8 :=
    (lemma42_beta_bounds hN le_rfl hα_le).2
  rw [maxwellAsymp_eq_betaVal]
  have hsub : 1 + 1 / (6 * (N : ℝ)) - 1 = 1 / (6 * (N : ℝ)) := by ring
  rw [hsub]
  have h1 : betaVal (1 + 1 / (6 * (N : ℝ))) - 1 < 2 := by linarith
  calc (1 / (6 * (N : ℝ))) * (betaVal (1 + 1 / (6 * (N : ℝ))) - 1)
      < (1 / (6 * (N : ℝ))) * 2 := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 1 / (3 * (N : ℝ)) := by field_simp [hNpos.ne']; ring

/-- Proposition 1.1(1): For every `N ≥ 2`, there exists a unique `α* > 1` with
    `maxwellAsymp α* = 1 / N`. -/
theorem existsUnique_maxwell_root {N : ℕ} (hN : 2 ≤ N) :
    ∃! α : ℝ, 1 < α ∧ maxwellAsymp α = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle : (1 : ℝ) ≤ 1 + 1 / (N : ℝ) := by
    have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    linarith
  have hlo : maxwellAsymp 1 ≤ 1 / (N : ℝ) := by
    rw [maxwellAsymp_one]; positivity
  have hhi : 1 / (N : ℝ) ≤ maxwellAsymp (1 + 1 / (N : ℝ)) := by
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : 1 / (N : ℝ) < Real.sqrt 3 / (N : ℝ) :=
      div_lt_div_of_pos_right hsqrt3 hNpos
    exact (h1.trans (maxwellAsymp_alpha3_gt (by omega))).le
  have hmem : 1 / (N : ℝ) ∈ Icc (maxwellAsymp 1) (maxwellAsymp (1 + 1 / (N : ℝ))) :=
    ⟨hlo, hhi⟩
  obtain ⟨α, hα_mem, hα_eq⟩ :=
    intermediate_value_Icc hle continuous_maxwellAsymp.continuousOn hmem
  have hα_gt1 : 1 < α := by
    by_contra h
    have heq1 : α = 1 := le_antisymm (not_lt.1 h) hα_mem.1
    rw [heq1, maxwellAsymp_one] at hα_eq
    linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  refine ⟨α, ⟨hα_gt1, hα_eq⟩, ?_⟩
  intro β ⟨hβ_gt1, hβ_eq⟩
  exact strictMonoOn_maxwellAsymp.injOn hβ_gt1.le hα_gt1.le (hβ_eq.trans hα_eq.symm)

/-- Proposition 1.1(1) sharp enclosure: every root `α* > 1` of `maxwellAsymp α* = 1 / N`
    satisfies `1 + 1 / (2.02 * N) < α* < 1 + 1 / (sqrt 3 * N)` for all `N ≥ 2`. -/
theorem maxwell_root_enclosure {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα1 : 1 < α) (hroot : maxwellAsymp α = 1 / (N : ℝ)) :
    1 + 1 / ((202 / 100 : ℝ) * (N : ℝ)) < α ∧
      α < 1 + 1 / (Real.sqrt 3 * (N : ℝ)) := by
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  constructor
  · -- Lower bound: show `maxwellAsymp (1 + 1 / (2.02 * N)) < 1 / N = maxwellAsymp α`.
    set a : ℝ := 1 + 1 / ((202 / 100 : ℝ) * (N : ℝ))
    have ha_gt1 : 1 < a := by
      simp only [a]
      linarith [show (0 : ℝ) < 1 / ((202 / 100 : ℝ) * (N : ℝ)) by positivity]
    have ha_lt : a < 5 / 4 := by
      have h1 : 1 / ((202 / 100 : ℝ) * (N : ℝ)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      simp only [a]; linarith
    have hrad_lt : a ^ 2 + 2 * a < (202 / 100 : ℝ) ^ 2 := by nlinarith
    have hsqrt_lt : Real.sqrt (a ^ 2 + 2 * a) < 202 / 100 := by
      calc Real.sqrt (a ^ 2 + 2 * a)
          < Real.sqrt ((202 / 100 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) hrad_lt
        _ = 202 / 100 := Real.sqrt_sq (by norm_num)
    have hfa_lt : maxwellAsymp a < 1 / (N : ℝ) := by
      unfold maxwellAsymp
      have hsub : a - 1 = 1 / ((202 / 100 : ℝ) * (N : ℝ)) := by simp [a]
      rw [hsub]
      calc (1 / ((202 / 100 : ℝ) * (N : ℝ))) * Real.sqrt (a ^ 2 + 2 * a)
          < (1 / ((202 / 100 : ℝ) * (N : ℝ))) * (202 / 100) :=
            mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
        _ = 1 / (N : ℝ) := by field_simp [hNpos.ne']
    rw [← hroot] at hfa_lt
    by_contra h
    have hle : α ≤ a := not_lt.1 h
    have : maxwellAsymp α ≤ maxwellAsymp a :=
      strictMonoOn_maxwellAsymp.monotoneOn hα1.le ha_gt1.le hle
    linarith
  · -- Upper bound: show `maxwellAsymp α = 1 / N < maxwellAsymp (1 + 1 / (sqrt 3 * N))`.
    set b : ℝ := 1 + 1 / (Real.sqrt 3 * (N : ℝ))
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hb_gt1 : 1 < b := by
      have : (0 : ℝ) < 1 / (Real.sqrt 3 * (N : ℝ)) := by positivity
      linarith
    have hrad_gt : (3 : ℝ) < b ^ 2 + 2 * b := by nlinarith
    have hsqrt_gt : Real.sqrt 3 < Real.sqrt (b ^ 2 + 2 * b) :=
      Real.sqrt_lt_sqrt (by norm_num) hrad_gt
    have hfb_gt : 1 / (N : ℝ) < maxwellAsymp b := by
      unfold maxwellAsymp
      have hsub : b - 1 = 1 / (Real.sqrt 3 * (N : ℝ)) := by simp [b]
      rw [hsub]
      calc 1 / (N : ℝ)
          = (1 / (Real.sqrt 3 * (N : ℝ))) * Real.sqrt 3 := by field_simp [hs3_pos.ne', hNpos.ne']
        _ < (1 / (Real.sqrt 3 * (N : ℝ))) * Real.sqrt (b ^ 2 + 2 * b) :=
            mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
    rw [← hroot] at hfb_gt
    by_contra h
    have hle : b ≤ α := not_lt.1 h
    have : maxwellAsymp b ≤ maxwellAsymp α :=
      strictMonoOn_maxwellAsymp.monotoneOn hb_gt1.le hα1.le hle
    linarith

/-- Proposition 1.1(2) window correction: on `[1 + 1/(6N), 1 + 1/(4N)]`,
    `maxwellAsymp α ≤ 15 / (32 * N) < 1 / N`. -/
theorem maxwellAsymp_window_correction {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hlo : 1 + 1 / (6 * (N : ℝ)) ≤ α) (hhi : α ≤ 1 + 1 / (4 * (N : ℝ))) :
    maxwellAsymp α ≤ 15 / (32 * (N : ℝ)) ∧ 15 / (32 * (N : ℝ)) < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβhi : betaVal α ≤ 23 / 8 := (lemma42_beta_bounds hN hlo hhi).2
  have hsub_nn : 0 ≤ α - 1 := by
    have : (0 : ℝ) < 1 / (6 * (N : ℝ)) := by positivity
    linarith
  have hsub_le : α - 1 ≤ 1 / (4 * (N : ℝ)) := by linarith
  have hbm1_le : betaVal α - 1 ≤ 15 / 8 := by linarith
  constructor
  · rw [maxwellAsymp_eq_betaVal]
    calc (α - 1) * (betaVal α - 1)
        ≤ (α - 1) * (15 / 8) := mul_le_mul_of_nonneg_left hbm1_le hsub_nn
      _ ≤ (1 / (4 * (N : ℝ))) * (15 / 8) := mul_le_mul_of_nonneg_right hsub_le (by norm_num)
      _ = 15 / (32 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
  · rw [div_lt_div_iff₀ (by positivity) hNpos]
    linarith

/-- Proposition 1.1(2) corollary: the true asymptotic Maxwell root lies strictly above
    `α_2(N) = 1 + 1/(4N)` and strictly below `α_3(N) = 1 + 1/N`, hence inside the
    extended window `[α_1(N), α_3(N)] = [1 + 1/(6N), 1 + 1/N]`. -/
theorem maxwell_root_extended_window {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα1 : 1 < α) (hroot : maxwellAsymp α = 1 / (N : ℝ)) :
    1 + 1 / (4 * (N : ℝ)) < α ∧ α < 1 + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlo : 1 + 1 / (6 * (N : ℝ)) ≤ 1 + 1 / (4 * (N : ℝ)) := by
    have : 1 / (6 * (N : ℝ)) ≤ 1 / (4 * (N : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hα2_lt : maxwellAsymp (1 + 1 / (4 * (N : ℝ))) < 1 / (N : ℝ) := by
    obtain ⟨h1, h2⟩ := maxwellAsymp_window_correction hN hlo le_rfl
    exact lt_of_le_of_lt h1 h2
  have hα3_gt : 1 / (N : ℝ) < maxwellAsymp (1 + 1 / (N : ℝ)) := by
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : 1 / (N : ℝ) < Real.sqrt 3 / (N : ℝ) :=
      div_lt_div_of_pos_right hsqrt3 hNpos
    exact h1.trans (maxwellAsymp_alpha3_gt (by omega))
  constructor
  · by_contra h
    have hle : α ≤ 1 + 1 / (4 * (N : ℝ)) := not_lt.1 h
    have h1_le : (1 : ℝ) ≤ 1 + 1 / (4 * (N : ℝ)) := by
      linarith [show (0 : ℝ) < 1 / (4 * (N : ℝ)) by positivity]
    have : maxwellAsymp α ≤ maxwellAsymp (1 + 1 / (4 * (N : ℝ))) :=
      strictMonoOn_maxwellAsymp.monotoneOn hα1.le h1_le hle
    linarith
  · by_contra h
    have hle : 1 + 1 / (N : ℝ) ≤ α := not_lt.1 h
    have h1_le : (1 : ℝ) ≤ 1 + 1 / (N : ℝ) := by
      linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
    have : maxwellAsymp (1 + 1 / (N : ℝ)) ≤ maxwellAsymp α :=
      strictMonoOn_maxwellAsymp.monotoneOn h1_le hα1.le hle
    linarith

/-- Proposition 1.1(2) exact algebraic coefficient identity:
    `β(α)/N + ((N-1)/N)(β(α)-1) - α(β(α)-1) = 1/N - (α-1)(β(α)-1)`. -/
theorem maxwell_leading_coeff_identity {N : ℝ} (hN : N ≠ 0) (α : ℝ) :
    betaVal α / N + ((N - 1) / N) * (betaVal α - 1) - α * (betaVal α - 1) =
      1 / N - maxwellAsymp α := by
  rw [maxwellAsymp_eq_betaVal]
  field_simp [hN]
  ring

/-! ## Section 2: Lemma 2.2 — No-Second-Jump Sign Inequality -/

/-- Algebraic core of Lemma 2.2:
    Given the exact Maxwell equal-area expression `A_2` for a putative secondary jump at
    `v_j2 ≤ c_α + z` with `c_α = (1 + α) * z`, if `p_lo ≤ z + err_lo`, `p_hi ≥ c_α - err_hi`,
    and the integral `I = ∫_{q2_lo}^{q2_hi} pbar` satisfies `I ≥ c_α * (q2_hi - q2_lo) - E_int`,
    then `A_2 ≥ q2_lo * (α * z) / N + (c_α + z - v_j2) * (q2_hi - q2_lo) - err_tot`. -/
theorem no_second_jump_core_lb {N z α v_j2 q2_lo q2_hi p_lo p_hi I err_lo err_hi E_int : ℝ}
    (hN : 1 < N) (hq_lo : 0 ≤ q2_lo) (hq_hi : 0 ≤ q2_hi)
    (hp_lo : p_lo ≤ z + err_lo)
    (hp_hi : (1 + α) * z - err_hi ≤ p_hi)
    (hI : (1 + α) * z * (q2_hi - q2_lo) - E_int ≤ I) :
    let c_α := (1 + α) * z
    q2_lo * (α * z) / N + (c_α + z - v_j2) * (q2_hi - q2_lo) -
      ((q2_hi * err_hi + q2_lo * err_lo) / N + ((N - 1) / N) * E_int) ≤
    (q2_hi * p_hi - q2_lo * p_lo) / N + ((N - 1) / N) * I - (v_j2 - z) * (q2_hi - q2_lo) := by
  have hNpos : 0 < N := by linarith
  have hNne : N ≠ 0 := hNpos.ne'
  have hNm1_nn : 0 ≤ (N - 1) / N := div_nonneg (by linarith) hNpos.le
  have hterm1 : (q2_hi * ((1 + α) * z - err_hi) - q2_lo * (z + err_lo)) / N ≤
      (q2_hi * p_hi - q2_lo * p_lo) / N := by
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    nlinarith
  have hterm2 : ((N - 1) / N) * ((1 + α) * z * (q2_hi - q2_lo) - E_int) ≤ ((N - 1) / N) * I :=
    mul_le_mul_of_nonneg_left hI hNm1_nn
  have hid :
      q2_lo * (α * z) / N + ((1 + α) * z + z - v_j2) * (q2_hi - q2_lo) -
        ((q2_hi * err_hi + q2_lo * err_lo) / N + ((N - 1) / N) * E_int) =
      (q2_hi * ((1 + α) * z - err_hi) - q2_lo * (z + err_lo)) / N +
        ((N - 1) / N) * ((1 + α) * z * (q2_hi - q2_lo) - E_int) -
        (v_j2 - z) * (q2_hi - q2_lo) := by
    field_simp [hNne]
    ring
  dsimp only
  linarith

/-- Sign corollary of Lemma 2.2: whenever `v_j2 ≤ c_α + z` and the total error is strictly
    smaller than `q2_lo * (α * z) / N`, we have `A_2(v_{j,2}) > 0` (contradicting `A_2 = 0`). -/
theorem no_second_jump_core_pos {N z α v_j2 q2_lo q2_hi p_lo p_hi I err_lo err_hi E_int : ℝ}
    (hN : 1 < N) (hq_lo : 0 ≤ q2_lo) (hq_le : q2_lo ≤ q2_hi)
    (hv_hi : v_j2 ≤ (1 + α) * z + z)
    (hp_lo : p_lo ≤ z + err_lo)
    (hp_hi : (1 + α) * z - err_hi ≤ p_hi)
    (hI : (1 + α) * z * (q2_hi - q2_lo) - E_int ≤ I)
    (herr : (q2_hi * err_hi + q2_lo * err_lo) / N + ((N - 1) / N) * E_int <
      q2_lo * (α * z) / N) :
    0 < (q2_hi * p_hi - q2_lo * p_lo) / N + ((N - 1) / N) * I - (v_j2 - z) * (q2_hi - q2_lo) := by
  have hlb := no_second_jump_core_lb (v_j2 := v_j2) hN hq_lo (hq_lo.trans hq_le) hp_lo hp_hi hI
  dsimp only at hlb
  have hmid : 0 ≤ ((1 + α) * z + z - v_j2) * (q2_hi - q2_lo) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Integral form of Lemma 2.2: if `pbar` satisfies `pbar q2_lo ≤ z + err_lo`,
    `pbar q2_hi ≥ c_α - err_hi`, and `pbar q ≥ c_α - err_tail` on `[q_mid, q2_hi]`
    with `pbar q ≥ 0` on `[q2_lo, q_mid]` (where `q2_lo ≤ q_mid ≤ q2_hi`), then
    `A_2(v_{j,2}) > 0` whenever the combined error is dominated by `q2_lo * (α * z) / N`. -/
theorem no_second_jump_integral_pos {N z α v_j2 q2_lo q_mid q2_hi err_lo err_hi err_tail : ℝ}
    {pbar : ℝ → ℝ}
    (hN : 1 < N) (hq_lo : 0 ≤ q2_lo) (h1 : q2_lo ≤ q_mid) (h2 : q_mid ≤ q2_hi)
    (hv_hi : v_j2 ≤ (1 + α) * z + z)
    (hmono : Monotone pbar)
    (hp_nn : ∀ q ∈ Icc q2_lo q_mid, 0 ≤ pbar q)
    (hp_lo : pbar q2_lo ≤ z + err_lo)
    (hp_hi : (1 + α) * z - err_hi ≤ pbar q2_hi)
    (hp_mid : ∀ q ∈ Icc q_mid q2_hi, (1 + α) * z - err_tail ≤ pbar q)
    (herr : (q2_hi * err_hi + q2_lo * err_lo) / N +
      ((N - 1) / N) * ((1 + α) * z * (q_mid - q2_lo) + err_tail * (q2_hi - q_mid)) <
      q2_lo * (α * z) / N) :
    0 < (q2_hi * pbar q2_hi - q2_lo * pbar q2_lo) / N +
      ((N - 1) / N) * (∫ q in q2_lo..q2_hi, pbar q) - (v_j2 - z) * (q2_hi - q2_lo) := by
  have hint_left : 0 ≤ ∫ q in q2_lo..q_mid, pbar q :=
    intervalIntegral.integral_nonneg h1 hp_nn
  have hint_right : ((1 + α) * z - err_tail) * (q2_hi - q_mid) ≤
      ∫ q in q_mid..q2_hi, pbar q := by
    have hc : ((1 + α) * z - err_tail) * (q2_hi - q_mid) =
        ∫ _ in q_mid..q2_hi, ((1 + α) * z - err_tail) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hc]
    exact intervalIntegral.integral_mono_on h2 intervalIntegrable_const hmono.intervalIntegrable hp_mid
  have hsplit : ∫ q in q2_lo..q2_hi, pbar q =
      (∫ q in q2_lo..q_mid, pbar q) + ∫ q in q_mid..q2_hi, pbar q :=
    (intervalIntegral.integral_add_adjacent_intervals hmono.intervalIntegrable hmono.intervalIntegrable).symm
  have hI : (1 + α) * z * (q2_hi - q2_lo) -
      ((1 + α) * z * (q_mid - q2_lo) + err_tail * (q2_hi - q_mid)) ≤
      ∫ q in q2_lo..q2_hi, pbar q := by
    rw [hsplit]; linarith
  exact no_second_jump_core_pos hN hq_lo (h1.trans h2) hv_hi hp_lo hp_hi hI herr

/-! ## Section 3: Lemma 3.4 — Exact Gaussian Log-Curvature Identity -/

/-- Standard Gaussian density `φ(t) = (2π)^{-1/2} exp(-t^2 / 2)`. -/
noncomputable def gaussPhi (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)

lemma gaussPhi_pos (t : ℝ) : 0 < gaussPhi t := by
  unfold gaussPhi; positivity

lemma hasDerivAt_gaussPhi (t : ℝ) :
    HasDerivAt gaussPhi (-t * gaussPhi t) t := by
  unfold gaussPhi
  have h0 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (h1.neg.div_const 2).congr_deriv (by ring)
  exact (h0.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

/-- Polynomial-times-Gaussian exponential decay helper:
    for any `c ≥ 0`, `|u|^k * exp(c * |u| - u^2 / 2)` is integrable on `ℝ`. -/
private lemma exp_neg_sq_div_four_integrable :
    Integrable (fun y : ℝ => Real.exp (-y ^ 2 / 4)) volume := by
  have hb : (0 : ℝ) < 1 / 4 := by norm_num
  have h := integrable_exp_neg_mul_sq hb
  refine h.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  congr 1; ring

private lemma growth_dom_integrable {C c R : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    Integrable (fun y : ℝ =>
      C * (1 + |y| + y ^ 2) * Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2)) volume := by
  set a : ℝ := c + R
  have ha : 0 ≤ a := by positivity
  -- Bound `(1 + |y| + y^2) * exp(a*|y| - y^2/2) ≤ K * exp(-y^2/4)` using elementary inequalities.
  have hquad : ∀ y : ℝ, a * |y| - y ^ 2 / 8 ≤ 2 * a ^ 2 := fun y => by
    nlinarith [sq_nonneg (|y| - 4 * a), sq_abs y]
  have hpoly : ∀ y : ℝ, 1 + |y| + y ^ 2 ≤ 10 * Real.exp (y ^ 2 / 8) := fun y => by
    have h1 : |y| ≤ 1 + y ^ 2 / 4 := by
      have : 0 ≤ (|y| - 2) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at this; linarith
    have h2 : y ^ 2 / 8 ≤ Real.exp (y ^ 2 / 8) - 1 := by
      linarith [add_one_le_exp (y ^ 2 / 8)]
    have h3 : (1 : ℝ) ≤ Real.exp (y ^ 2 / 8) := by
      exact Real.one_le_exp (by positivity)
    linarith
  set K : ℝ := C * 10 * Real.exp (2 * a ^ 2 + R ^ 2 / 2)
  refine (exp_neg_sq_div_four_integrable.const_mul K).mono' (by fun_prop)
    (Eventually.of_forall fun y => ?_)
  have hnn : 0 ≤ C * (1 + |y| + y ^ 2) *
      Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hsplit : c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2 =
      (a * |y| - y ^ 2 / 8) + R ^ 2 / 2 - y ^ 2 / 8 - y ^ 2 / 4 := by
    simp [a]; ring
  rw [hsplit]
  calc C * (1 + |y| + y ^ 2) *
        Real.exp ((a * |y| - y ^ 2 / 8) + R ^ 2 / 2 - y ^ 2 / 8 - y ^ 2 / 4)
      ≤ C * (10 * Real.exp (y ^ 2 / 8)) *
        Real.exp (2 * a ^ 2 + R ^ 2 / 2 - y ^ 2 / 8 - y ^ 2 / 4) := by
          gcongr
          · exact hpoly y
          · linarith [hquad y]
    _ = C * 10 * (Real.exp (y ^ 2 / 8) *
        Real.exp (2 * a ^ 2 + R ^ 2 / 2 - y ^ 2 / 8 - y ^ 2 / 4)) := by ring
    _ = C * 10 * Real.exp (2 * a ^ 2 + R ^ 2 / 2 - y ^ 2 / 4) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = K * Real.exp (-y ^ 2 / 4) := by
          simp only [K]
          rw [mul_assoc (C * 10), ← Real.exp_add]
          congr 2; ring

private lemma phi_shift_le {q s y : ℝ} (hs : |s - q| ≤ 1) :
    gaussPhi (y - s) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) := by
  unfold gaussPhi
  have hs_abs : |s| ≤ |q| + 1 := by
    calc |s| = |q + (s - q)| := by ring_nf
      _ ≤ |q| + |s - q| := abs_add_le _ _
      _ ≤ |q| + 1 := by linarith
  have hexp : -(y - s) ^ 2 / 2 ≤ (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2 := by
    have hys : y * s ≤ |y| * |s| := by
      calc y * s ≤ |y * s| := le_abs_self _
        _ = |y| * |s| := abs_mul _ _
    have h1 : |y| * |s| ≤ (|q| + 1) * |y| := by
      nlinarith [abs_nonneg y]
    have h2 : s ^ 2 ≥ 0 := sq_nonneg s
    have h3 : (|q| + 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  gcongr

/-- Gaussian convolution `pbar'(q) = ∫ φ(y - q) p'(y) dy`. -/
noncomputable def gaussConv (p' : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ y, gaussPhi (y - q) * p' y

/-- First moment under the tilted measure `μ_q(dy) ∝ φ(y - q) p'(y) dy`. -/
noncomputable def gaussMean (p' : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ y, y * gaussPhi (y - q) * p' y) / gaussConv p' q

/-- Variance under the tilted measure `μ_q(dy) ∝ φ(y - q) p'(y) dy`. -/
noncomputable def gaussVar (p' : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ y, (y - gaussMean p' q) ^ 2 * gaussPhi (y - q) * p' y) / gaussConv p' q

/-- Regularity hypothesis for `p'` in Lemma 3.4: measurable, strictly positive everywhere,
    and exponentially bounded (automatically holds for all Kyle-Nash equilibria where `p'(y) = O(|y|)`). -/
def GaussLogCurvHyp (p' : ℝ → ℝ) : Prop :=
  Measurable p' ∧ (∀ y, 0 < p' y) ∧
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ y, p' y ≤ C * Real.exp (c * |y|)

lemma gaussConv_integrable {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    Integrable (fun y => gaussPhi (y - q) * p' y) volume := by
  obtain ⟨hm, hpos, C, c, hC, hc, hbd⟩ := hp
  have hdom := (growth_dom_integrable hC hc (by positivity : 0 ≤ |q| + 1)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine hdom.mono' (by unfold gaussPhi; fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussPhi_pos _).le (hpos y).le)]
  have h1 := phi_shift_le (q := q) (s := q) (y := y) (by simp)
  have h2 := hbd y
  calc gaussPhi (y - q) * p' y
      ≤ ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) *
          (C * Real.exp (c * |y|)) := by
            exact mul_le_mul h1 h2 (hpos y).le (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (C * 1 *
          Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) := by
          rw [mul_assoc (Real.sqrt (2 * Real.pi))⁻¹]
          congr 1
          calc Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) * (C * Real.exp (c * |y|))
              = C * (Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) *
                  Real.exp (c * |y|)) := by ring
            _ = C * 1 * Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) := by
                  rw [← Real.exp_add]; simp only [mul_one]; congr 2; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (C * (1 + |y| + y ^ 2) *
          Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) := by
          gcongr; nlinarith [abs_nonneg y, sq_nonneg y]

lemma gaussMoment1_integrable {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    Integrable (fun y => y * gaussPhi (y - q) * p' y) volume := by
  obtain ⟨hm, hpos, C, c, hC, hc, hbd⟩ := hp
  have hdom := (growth_dom_integrable hC hc (by positivity : 0 ≤ |q| + 1)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine hdom.mono' (by unfold gaussPhi; fun_prop) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (gaussPhi_pos _).le, Real.norm_of_nonneg (hpos y).le]
  have h1 := phi_shift_le (q := q) (s := q) (y := y) (by simp)
  have h2 := hbd y
  calc |y| * gaussPhi (y - q) * p' y
      ≤ |y| * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) *
          (C * Real.exp (c * |y|)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg y)) h2 (hpos y).le (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (C * |y| *
          Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) := by
          have hexp : Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) *
              Real.exp (c * |y|) =
              Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * C * |y| * hexp
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (C * (1 + |y| + y ^ 2) *
          Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) := by
          gcongr; nlinarith [sq_nonneg y]

lemma gaussMoment2_integrable {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    Integrable (fun y => y ^ 2 * gaussPhi (y - q) * p' y) volume := by
  obtain ⟨hm, hpos, C, c, hC, hc, hbd⟩ := hp
  have hdom := (growth_dom_integrable hC hc (by positivity : 0 ≤ |q| + 1)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine hdom.mono' (by unfold gaussPhi; fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (gaussPhi_pos _).le) (hpos y).le)]
  have h1 := phi_shift_le (q := q) (s := q) (y := y) (by simp)
  have h2 := hbd y
  calc y ^ 2 * gaussPhi (y - q) * p' y
      ≤ y ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) *
          (C * Real.exp (c * |y|)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg y)) h2 (hpos y).le (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (C * y ^ 2 *
          Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) := by
          have hexp : Real.exp ((|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) *
              Real.exp (c * |y|) =
              Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * C * y ^ 2 * hexp
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (C * (1 + |y| + y ^ 2) *
          Real.exp (c * |y| + (|q| + 1) * |y| + (|q| + 1) ^ 2 / 2 - y ^ 2 / 2)) := by
          gcongr; nlinarith [abs_nonneg y]

theorem gaussConv_pos {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    0 < gaussConv p' q := by
  have hint := gaussConv_integrable hp q
  have hnn : 0 ≤ᵐ[volume] fun y => gaussPhi (y - q) * p' y :=
    Eventually.of_forall fun y => mul_nonneg (gaussPhi_pos _).le (hp.2.1 y).le
  rw [gaussConv, integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsup : Function.support (fun y => gaussPhi (y - q) * p' y) = univ := by
    ext y; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (gaussPhi_pos _) (hp.2.1 y)).ne'
  rw [hsup]
  simp

theorem gaussVar_nonneg {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    0 ≤ gaussVar p' q := by
  unfold gaussVar
  refine div_nonneg ?_ (gaussConv_pos hp q).le
  exact integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (gaussPhi_pos _).le) (hp.2.1 y).le

theorem hasDerivAt_gaussConv {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    HasDerivAt (gaussConv p') (∫ y, (y - q) * gaussPhi (y - q) * p' y) q := by
  obtain ⟨hm, hpos, C, c, hC, hc, hbd⟩ := hp
  set R : ℝ := |q| + 1
  have hR : 0 ≤ R := by positivity
  set bound : ℝ → ℝ := fun y =>
    R * (Real.sqrt (2 * Real.pi))⁻¹ * (C * (1 + |y| + y ^ 2) *
      Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2))
  have hbound_int : Integrable bound volume := by
    refine ((growth_dom_integrable hC hc hR).const_mul (R * (Real.sqrt (2 * Real.pi))⁻¹)).congr
      (Eventually.of_forall fun y => by simp only [bound])
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := Metric.ball q 1)
    (F := fun s y => gaussPhi (y - s) * p' y)
    (F' := fun s y => (y - s) * gaussPhi (y - s) * p' y)
    (bound := bound)
    (Metric.ball_mem_nhds q one_pos) ?_ (gaussConv_integrable ⟨hm, hpos, C, c, hC, hc, hbd⟩ q)
    ?_ ?_ hbound_int ?_).2
  · exact Eventually.of_forall fun s => (by unfold gaussPhi; fun_prop : Measurable _).aestronglyMeasurable
  · exact (by unfold gaussPhi; fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun y s hs => ?_
    have hdist : |s - q| ≤ 1 := by
      have := Metric.mem_ball.1 hs
      rw [Real.dist_eq] at this; exact this.le
    have hs_abs : |s| ≤ R := by
      calc |s| = |q + (s - q)| := by ring_nf
        _ ≤ |q| + |s - q| := abs_add_le _ _
        _ ≤ |q| + 1 := by linarith
    have hys_abs : |y - s| ≤ R * (1 + |y|) := by
      have hR1 : 1 ≤ R := by simp [R]
      calc |y - s| ≤ |y| + |s| := abs_sub _ _
        _ ≤ |y| + R := by linarith
        _ ≤ R * |y| + R := by nlinarith [abs_nonneg y]
        _ = R * (1 + |y|) := by ring
    rw [norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (gaussPhi_pos _).le, Real.norm_of_nonneg (hpos y).le]
    have h1 := phi_shift_le (q := q) (s := s) (y := y) hdist
    have h2 := hbd y
    calc |y - s| * gaussPhi (y - s) * p' y
        ≤ (R * (1 + |y|)) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (R * |y| + R ^ 2 / 2 - y ^ 2 / 2)) * (C * Real.exp (c * |y|)) := by
              exact mul_le_mul (mul_le_mul hys_abs h1 (gaussPhi_pos _).le (by positivity)) h2 (hpos y).le (by positivity)
      _ = R * (Real.sqrt (2 * Real.pi))⁻¹ * (C * (1 + |y|) *
            Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2)) := by
            have hexp : Real.exp (R * |y| + R ^ 2 / 2 - y ^ 2 / 2) * Real.exp (c * |y|) =
                Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination R * (Real.sqrt (2 * Real.pi))⁻¹ * C * (1 + |y|) * hexp
      _ ≤ bound y := by
            simp only [bound]
            have hle : 1 + |y| ≤ 1 + |y| + y ^ 2 := by nlinarith [sq_nonneg y]
            gcongr
  · refine Eventually.of_forall fun y s _ => ?_
    have h0 : HasDerivAt (fun t : ℝ => y - t) (-1) s := (hasDerivAt_id s).const_sub y
    have h1 := (hasDerivAt_gaussPhi (y - s)).comp s h0
    exact (h1.mul_const (p' y)).congr_deriv (by ring)

theorem hasDerivAt_gaussMoment1 {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    HasDerivAt (fun s => ∫ y, y * gaussPhi (y - s) * p' y)
      (∫ y, y * (y - q) * gaussPhi (y - q) * p' y) q := by
  obtain ⟨hm, hpos, C, c, hC, hc, hbd⟩ := hp
  set R : ℝ := |q| + 1
  have hR : 0 ≤ R := by positivity
  set bound : ℝ → ℝ := fun y =>
    (2 * R) * (Real.sqrt (2 * Real.pi))⁻¹ * (C * (1 + |y| + y ^ 2) *
      Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2))
  have hbound_int : Integrable bound volume := by
    refine ((growth_dom_integrable hC hc hR).const_mul (2 * R * (Real.sqrt (2 * Real.pi))⁻¹)).congr
      (Eventually.of_forall fun y => by simp only [bound])
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := Metric.ball q 1)
    (F := fun s y => y * gaussPhi (y - s) * p' y)
    (F' := fun s y => y * (y - s) * gaussPhi (y - s) * p' y)
    (bound := bound)
    (Metric.ball_mem_nhds q one_pos) ?_ (gaussMoment1_integrable ⟨hm, hpos, C, c, hC, hc, hbd⟩ q)
    ?_ ?_ hbound_int ?_).2
  · exact Eventually.of_forall fun s => (by unfold gaussPhi; fun_prop : Measurable _).aestronglyMeasurable
  · exact (by unfold gaussPhi; fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun y s hs => ?_
    have hdist : |s - q| ≤ 1 := by
      have := Metric.mem_ball.1 hs
      rw [Real.dist_eq] at this; exact this.le
    have hs_abs : |s| ≤ R := by
      calc |s| = |q + (s - q)| := by ring_nf
        _ ≤ |q| + |s - q| := abs_add_le _ _
        _ ≤ |q| + 1 := by linarith
    have hR1 : 1 ≤ R := by simp [R]
    have hprod_le : |y| * |y - s| ≤ 2 * R * (1 + |y| + y ^ 2) := by
      have h1 : |y - s| ≤ |y| + R := (abs_sub _ _).trans (by linarith)
      calc |y| * |y - s| ≤ |y| * (|y| + R) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = y ^ 2 + R * |y| := by rw [mul_add, ← sq, sq_abs]; ring
        _ ≤ 2 * R * (1 + |y| + y ^ 2) := by nlinarith [abs_nonneg y, sq_nonneg y]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (gaussPhi_pos _).le, Real.norm_of_nonneg (hpos y).le]
    have h1 := phi_shift_le (q := q) (s := s) (y := y) hdist
    have h2 := hbd y
    calc |y| * |y - s| * gaussPhi (y - s) * p' y
        ≤ (2 * R * (1 + |y| + y ^ 2)) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (R * |y| + R ^ 2 / 2 - y ^ 2 / 2)) * (C * Real.exp (c * |y|)) := by
              exact mul_le_mul (mul_le_mul hprod_le h1 (gaussPhi_pos _).le (by positivity)) h2 (hpos y).le (by positivity)
      _ = bound y := by
            simp only [bound]
            have hexp : Real.exp (R * |y| + R ^ 2 / 2 - y ^ 2 / 2) * Real.exp (c * |y|) =
                Real.exp (c * |y| + R * |y| + R ^ 2 / 2 - y ^ 2 / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (2 * R) * (Real.sqrt (2 * Real.pi))⁻¹ * C * (1 + |y| + y ^ 2) * hexp
  · refine Eventually.of_forall fun y s _ => ?_
    have h0 : HasDerivAt (fun t : ℝ => y - t) (-1) s := (hasDerivAt_id s).const_sub y
    have h1 := ((hasDerivAt_gaussPhi (y - s)).comp s h0).const_mul y
    exact (h1.mul_const (p' y)).congr_deriv (by ring)

theorem hasDerivAt_log_gaussConv {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    HasDerivAt (fun s => Real.log (gaussConv p' s)) (gaussMean p' q - q) q := by
  have hZpos : 0 < gaussConv p' q := gaussConv_pos hp q
  have hlog := (hasDerivAt_gaussConv hp q).log hZpos.ne'
  refine hlog.congr_deriv ?_
  have heq : (fun y => (y - q) * gaussPhi (y - q) * p' y) =
      fun y => y * gaussPhi (y - q) * p' y - q * (gaussPhi (y - q) * p' y) := by ext y; ring
  have hZne : gaussConv p' q ≠ 0 := hZpos.ne'
  rw [heq, integral_sub (gaussMoment1_integrable hp q) ((gaussConv_integrable hp q).const_mul q),
    integral_const_mul]
  change ((∫ y, y * gaussPhi (y - q) * p' y) - q * gaussConv p' q) / gaussConv p' q =
    gaussMean p' q - q
  unfold gaussMean
  field_simp [hZne]

theorem hasDerivAt_gaussMean {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    HasDerivAt (gaussMean p') (gaussVar p' q) q := by
  have hZpos : 0 < gaussConv p' q := gaussConv_pos hp q
  have hZne : gaussConv p' q ≠ 0 := hZpos.ne'
  have hdiv := (hasDerivAt_gaussMoment1 hp q).div (hasDerivAt_gaussConv hp q) hZne
  refine hdiv.congr_deriv ?_
  set Z := gaussConv p' q
  set m1 := ∫ y, y * gaussPhi (y - q) * p' y
  set m2 := ∫ y, y ^ 2 * gaussPhi (y - q) * p' y
  set μ := m1 / Z
  have h_dZ : ∫ y, (y - q) * gaussPhi (y - q) * p' y = m1 - q * Z := by
    have heq : (fun y => (y - q) * gaussPhi (y - q) * p' y) =
        fun y => y * gaussPhi (y - q) * p' y - q * (gaussPhi (y - q) * p' y) := by ext y; ring
    rw [heq, integral_sub (gaussMoment1_integrable hp q) ((gaussConv_integrable hp q).const_mul q),
      integral_const_mul]
    rfl
  have h_dm1 : ∫ y, y * (y - q) * gaussPhi (y - q) * p' y = m2 - q * m1 := by
    have heq : (fun y => y * (y - q) * gaussPhi (y - q) * p' y) =
        fun y => y ^ 2 * gaussPhi (y - q) * p' y - q * (y * gaussPhi (y - q) * p' y) := by ext y; ring
    rw [heq, integral_sub (gaussMoment2_integrable hp q) ((gaussMoment1_integrable hp q).const_mul q),
      integral_const_mul]
  have h_var : ∫ y, (y - μ) ^ 2 * gaussPhi (y - q) * p' y = m2 - 2 * μ * m1 + μ ^ 2 * Z := by
    have hi2 := gaussMoment2_integrable hp q
    have hi1 := (gaussMoment1_integrable hp q).const_mul (2 * μ)
    have hi0 := (gaussConv_integrable hp q).const_mul (μ ^ 2)
    have heq : (fun y => (y - μ) ^ 2 * gaussPhi (y - q) * p' y) =
        fun y => (y ^ 2 * gaussPhi (y - q) * p' y - 2 * μ * (y * gaussPhi (y - q) * p' y)) +
          μ ^ 2 * (gaussPhi (y - q) * p' y) := by ext y; ring
    have hi21 : Integrable (fun y =>
        y ^ 2 * gaussPhi (y - q) * p' y - 2 * μ * (y * gaussPhi (y - q) * p' y)) volume :=
      hi2.sub hi1
    rw [heq, integral_add hi21 hi0, integral_sub hi2 hi1,
      integral_const_mul, integral_const_mul]
    rfl
  have hcalc : ((∫ y, y * (y - q) * gaussPhi (y - q) * p' y) * Z -
      m1 * (∫ y, (y - q) * gaussPhi (y - q) * p' y)) / Z ^ 2 =
    (∫ y, (y - μ) ^ 2 * gaussPhi (y - q) * p' y) / Z := by
    rw [h_dZ, h_dm1, h_var]
    simp only [μ]
    field_simp [hZne]
    ring
  exact hcalc

/-- Lemma 3.4(1): Exact Gaussian Log-Curvature Identity:
    `(log pbar')''(q) = Var_{μ_q}(Y) - 1 ≥ -1` for all `q ∈ ℝ`. -/
theorem gaussian_log_curvature_identity {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p') (q : ℝ) :
    deriv (deriv (fun s => Real.log (gaussConv p' s))) q = gaussVar p' q - 1 ∧
      -1 ≤ deriv (deriv (fun s => Real.log (gaussConv p' s))) q := by
  have hd1 : deriv (fun s => Real.log (gaussConv p' s)) = fun s => gaussMean p' s - s :=
    funext fun s => (hasDerivAt_log_gaussConv hp s).deriv
  have hd2 : HasDerivAt (fun s => gaussMean p' s - s) (gaussVar p' q - 1) q :=
    (hasDerivAt_gaussMean hp q).sub (hasDerivAt_id q)
  have heq : deriv (deriv (fun s => Real.log (gaussConv p' s))) q = gaussVar p' q - 1 := by
    rw [hd1, hd2.deriv]
  exact ⟨heq, by linarith [gaussVar_nonneg hp q]⟩

/-- General Gaussian lower bound from `f'' ≥ -1` and `f'(q_max) = 0`:
    `f(q_max) - h^2 / 2 ≤ f(q_max + h)` for all `h : ℝ`. -/
theorem lower_bound_of_deriv2_ge_neg_one {f : ℝ → ℝ}
    (hd1 : Differentiable ℝ f) (hd2 : Differentiable ℝ (deriv f))
    (hcurv : ∀ q, -1 ≤ deriv (deriv f) q)
    {q_max : ℝ} (hcrit : deriv f q_max = 0) (h : ℝ) :
    f q_max - h ^ 2 / 2 ≤ f (q_max + h) := by
  set g : ℝ → ℝ := fun q => f q + q ^ 2 / 2
  have hg_d1 : ∀ q, HasDerivAt g (deriv f q + q) q := fun q => by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) q q := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
      exact (hsq.div_const 2).congr_deriv (by ring)
    exact (hd1 q).hasDerivAt.add hq
  have hg_deriv : deriv g = fun q => deriv f q + q := funext fun q => (hg_d1 q).deriv
  have hg_d2 : ∀ q, HasDerivAt (deriv g) (deriv (deriv f) q + 1) q := fun q => by
    rw [hg_deriv]
    exact (hd2 q).hasDerivAt.add (hasDerivAt_id q)
  have hg_crit : deriv g q_max = q_max := by rw [hg_deriv]; simp [hcrit]
  have hg_mono : Monotone (deriv g) :=
    monotone_of_deriv_nonneg (fun q => (hg_d2 q).differentiableAt)
      (fun q => by rw [(hg_d2 q).deriv]; linarith [hcurv q])
  -- Define `k(x) = g(x) - q_max * x`, so `k'(q_max) = 0` and `k'` is monotone.
  set k : ℝ → ℝ := fun q => g q - q_max * q
  have hk_d1 : ∀ q, HasDerivAt k (deriv g q - q_max) q := fun q => by
    have hlin : HasDerivAt (fun x : ℝ => q_max * x) q_max q := by
      simpa using (hasDerivAt_id q).const_mul q_max
    exact (hg_d1 q).differentiableAt.hasDerivAt.sub hlin
  have hk_deriv : deriv k = fun q => deriv g q - q_max := funext fun q => (hk_d1 q).deriv
  have hk_crit : deriv k q_max = 0 := by rw [hk_deriv]; simp [hg_crit]
  have hk_mono : Monotone (deriv k) := fun a b hab => by
    simp only [hk_deriv]
    linarith [hg_mono hab]
  have hk_cont : Continuous k := continuous_iff_continuousAt.2 fun q => (hk_d1 q).continuousAt
  have hk_min : k q_max ≤ k (q_max + h) := by
    rcases le_total 0 h with hh | hh
    · have hkm : MonotoneOn k (Icc q_max (q_max + h)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          hk_cont.continuousOn
          (fun q _ => (hk_d1 q).differentiableAt.differentiableWithinAt)
          (fun q hq => by
            rw [interior_Icc] at hq
            rw [← hk_crit]; exact hk_mono hq.1.le)
      exact hkm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    · have hka : AntitoneOn k (Icc (q_max + h) q_max) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          hk_cont.continuousOn
          (fun q _ => (hk_d1 q).differentiableAt.differentiableWithinAt)
          (fun q hq => by
            rw [interior_Icc] at hq
            rw [← hk_crit]; exact hk_mono hq.2.le)
      exact hka ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [k, g] at hk_min
  linarith

/-- Lemma 3.4(1) Gaussian lower bound: at any critical point `q_max` of `log ∘ gaussConv p'`,
    `gaussConv p' q_max * exp (-h^2 / 2) ≤ gaussConv p' (q_max + h)` for all `h : ℝ`. -/
theorem gaussian_lower_bound_of_crit {p' : ℝ → ℝ} (hp : GaussLogCurvHyp p')
    {q_max : ℝ} (hcrit : deriv (fun s => Real.log (gaussConv p' s)) q_max = 0) (h : ℝ) :
    gaussConv p' q_max * Real.exp (-h ^ 2 / 2) ≤ gaussConv p' (q_max + h) := by
  have hd1 : Differentiable ℝ (fun s => Real.log (gaussConv p' s)) := fun q =>
    (hasDerivAt_log_gaussConv hp q).differentiableAt
  have hd2 : Differentiable ℝ (deriv (fun s => Real.log (gaussConv p' s))) := by
    have heq : deriv (fun s => Real.log (gaussConv p' s)) = fun s => gaussMean p' s - s :=
      funext fun s => (hasDerivAt_log_gaussConv hp s).deriv
    rw [heq]
    exact fun q => ((hasDerivAt_gaussMean hp q).sub (hasDerivAt_id q)).differentiableAt
  have hcurv : ∀ q, -1 ≤ deriv (deriv (fun s => Real.log (gaussConv p' s))) q :=
    fun q => (gaussian_log_curvature_identity hp q).2
  have hlog_lb := lower_bound_of_deriv2_ge_neg_one hd1 hd2 hcurv hcrit h
  have h1 := Real.exp_le_exp.2 hlog_lb
  rw [Real.exp_log (gaussConv_pos hp (q_max + h))] at h1
  have h2 : Real.exp (Real.log (gaussConv p' q_max) - h ^ 2 / 2) =
      gaussConv p' q_max * Real.exp (-h ^ 2 / 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (gaussConv_pos hp q_max),
      show -(h ^ 2 / 2) = -h ^ 2 / 2 by ring]
  rwa [h2] at h1

/-! ## Section 4: Theorem 2.3 — Tier 1 / Tier 2 Bracket Separation -/

/-- If `A_ref' ≤ -z` on `[a, b]`, then `z * |v_1 - v_2| ≤ |A_ref v_1 - A_ref v_2|`
    for all `v_1, v_2 ∈ [a, b]`. -/
theorem ref_lipschitz_lower {A_ref A_ref' : ℝ → ℝ} {a b z : ℝ}
    (_hz : 0 < z)
    (hd : ∀ v ∈ Icc a b, HasDerivAt A_ref (A_ref' v) v)
    (hslope : ∀ v ∈ Icc a b, A_ref' v ≤ -z)
    {v1 v2 : ℝ} (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b) :
    z * |v1 - v2| ≤ |A_ref v1 - A_ref v2| := by
  have hstep : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      z * (y - x) ≤ A_ref x - A_ref y := by
    intro x y hx hy hxy
    have hanti : AntitoneOn (fun v => A_ref v + z * v) (Icc x y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
      · intro v hv
        have hvm : v ∈ Icc a b := ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
        have hdv : HasDerivAt (fun t => A_ref t + z * t) (A_ref' v + z) v :=
          (hd v hvm).add (by simpa using (hasDerivAt_id v).const_mul z)
        exact hdv.continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hvm : v ∈ Icc a b := ⟨hx.1.trans hv.1.le, hv.2.le.trans hy.2⟩
        have hdv : HasDerivAt (fun t => A_ref t + z * t) (A_ref' v + z) v :=
          (hd v hvm).add (by simpa using (hasDerivAt_id v).const_mul z)
        exact hdv.differentiableAt.differentiableWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hvm : v ∈ Icc a b := ⟨hx.1.trans hv.1.le, hv.2.le.trans hy.2⟩
        have hdv : HasDerivAt (fun t => A_ref t + z * t) (A_ref' v + z) v :=
          (hd v hvm).add (by simpa using (hasDerivAt_id v).const_mul z)
        rw [hdv.deriv]
        linarith [hslope v hvm]
    have hle := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    linarith
  rcases le_total v1 v2 with hle | hle
  · have h := hstep v1 v2 hv1 hv2 hle
    have habs1 : |v1 - v2| = v2 - v1 := by rw [abs_of_nonpos (by linarith)]; ring
    have habs2 : A_ref v1 - A_ref v2 ≤ |A_ref v1 - A_ref v2| := le_abs_self _
    rw [habs1]; linarith
  · have h := hstep v2 v1 hv2 hv1 hle
    have habs1 : |v1 - v2| = v1 - v2 := abs_of_nonneg (by linarith)
    have habs2 : A_ref v2 - A_ref v1 ≤ |A_ref v1 - A_ref v2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    rw [habs1]; linarith

/-- Theorem 2.3 bracket separation: if `A_ref' ≤ -z` on `[a, b]`,
    `|A_i v_i - A_ref v_i| ≤ ε`, and `A_i v_i = 0`, then `|v_1 - v_2| ≤ 2 * ε / z`. -/
theorem bracket_separation_from_deriv {A_ref A_ref' A1 A2 : ℝ → ℝ} {a b z ε v1 v2 : ℝ}
    (hz : 0 < z)
    (hd : ∀ v ∈ Icc a b, HasDerivAt A_ref (A_ref' v) v)
    (hslope : ∀ v ∈ Icc a b, A_ref' v ≤ -z)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b)
    (hpert1 : |A1 v1 - A_ref v1| ≤ ε)
    (hpert2 : |A2 v2 - A_ref v2| ≤ ε)
    (hroot1 : A1 v1 = 0) (hroot2 : A2 v2 = 0) :
    |v1 - v2| ≤ 2 * ε / z := by
  have hlip := ref_lipschitz_lower hz hd hslope hv1 hv2
  rw [hroot1, zero_sub, abs_neg] at hpert1
  rw [hroot2, zero_sub, abs_neg] at hpert2
  have htri : |A_ref v1 - A_ref v2| ≤ 2 * ε := by
    calc |A_ref v1 - A_ref v2|
        ≤ |A_ref v1| + |A_ref v2| := abs_sub _ _
      _ ≤ ε + ε := add_le_add hpert1 hpert2
      _ = 2 * ε := by ring
  rw [le_div_iff₀ hz]
  linarith

/-- Single-root bracket relative to the unique frozen-tail root `v_ref` with `A_ref v_ref = 0`:
    `|v - v_ref| ≤ ε / z`. -/
theorem single_root_bracket {A_ref A_ref' A : ℝ → ℝ} {a b z ε v v_ref : ℝ}
    (hz : 0 < z)
    (hd : ∀ x ∈ Icc a b, HasDerivAt A_ref (A_ref' x) x)
    (hslope : ∀ x ∈ Icc a b, A_ref' x ≤ -z)
    (hv : v ∈ Icc a b) (hv_ref : v_ref ∈ Icc a b)
    (hpert : |A v - A_ref v| ≤ ε)
    (hroot : A v = 0) (hroot_ref : A_ref v_ref = 0) :
    |v - v_ref| ≤ ε / z := by
  have hlip := ref_lipschitz_lower hz hd hslope hv hv_ref
  rw [hroot, zero_sub, abs_neg] at hpert
  rw [hroot_ref, sub_zero] at hlip
  rw [le_div_iff₀ hz]
  linarith

/-- Strict separation contrapositive (Theorem 2.3(2), eq. 163):
    if `v1 < v2` and `2 * ε / z < v2 - v1`, then `A2 v2 < A1 v1` (so they cannot both be zero). -/
theorem strict_separation_of_gap {A_ref A_ref' A1 A2 : ℝ → ℝ} {a b z ε v1 v2 : ℝ}
    (hz : 0 < z)
    (hd : ∀ v ∈ Icc a b, HasDerivAt A_ref (A_ref' v) v)
    (hslope : ∀ v ∈ Icc a b, A_ref' v ≤ -z)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b)
    (hlt : v1 < v2)
    (hpert1 : |A1 v1 - A_ref v1| ≤ ε)
    (hpert2 : |A2 v2 - A_ref v2| ≤ ε)
    (hgap : 2 * ε / z < v2 - v1) :
    A2 v2 < A1 v1 := by
  have hstep : z * (v2 - v1) ≤ A_ref v1 - A_ref v2 := by
    have hanti : AntitoneOn (fun v => A_ref v + z * v) (Icc v1 v2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc v1 v2) ?_ ?_ ?_
      · intro v hv
        have hvm : v ∈ Icc a b := ⟨hv1.1.trans hv.1, hv.2.trans hv2.2⟩
        have hdv : HasDerivAt (fun t => A_ref t + z * t) (A_ref' v + z) v :=
          (hd v hvm).add (by simpa using (hasDerivAt_id v).const_mul z)
        exact hdv.continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hvm : v ∈ Icc a b := ⟨hv1.1.trans hv.1.le, hv.2.le.trans hv2.2⟩
        have hdv : HasDerivAt (fun t => A_ref t + z * t) (A_ref' v + z) v :=
          (hd v hvm).add (by simpa using (hasDerivAt_id v).const_mul z)
        exact hdv.differentiableAt.differentiableWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hvm : v ∈ Icc a b := ⟨hv1.1.trans hv.1.le, hv.2.le.trans hv2.2⟩
        have hdv : HasDerivAt (fun t => A_ref t + z * t) (A_ref' v + z) v :=
          (hd v hvm).add (by simpa using (hasDerivAt_id v).const_mul z)
        rw [hdv.deriv]
        linarith [hslope v hvm]
    have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    linarith
  have h2eps : 2 * ε < z * (v2 - v1) := by
    have := (div_lt_iff₀ hz).1 hgap
    linarith
  have h1 : A_ref v1 - ε ≤ A1 v1 := by linarith [(abs_le.1 hpert1).1]
  have h2 : A2 v2 ≤ A_ref v2 + ε := by linarith [(abs_le.1 hpert2).2]
  linarith

/-- Tier 2 Gaussian tail exponent from Theorem 2.3(2):
    cutting at `v_cut = (1 + α) * z + z / 2` with `α ≥ 1 + 1 / (6 * N)` yields
    `(v_cut^2 - c_α^2) / 2 ≥ (9 / 8 + 1 / (12 * N)) * z^2`, so `η ≤ exp (-(9/8) * z^2)`. -/
theorem tier2_gaussian_exponent {N : ℕ} (hN : 1 ≤ N) {α z : ℝ}
    (hα : 1 + 1 / (6 * (N : ℝ)) ≤ α) :
    let c_α := (1 + α) * z
    let v_cut := c_α + z / 2
    (9 / 8 + 1 / (12 * (N : ℝ))) * z ^ 2 ≤ (v_cut ^ 2 - c_α ^ 2) / 2 ∧
      Real.exp (-(v_cut ^ 2 - c_α ^ 2) / 2) ≤ Real.exp (-(9 / 8) * z ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  dsimp only
  have hexp_eq : (((1 + α) * z + z / 2) ^ 2 - ((1 + α) * z) ^ 2) / 2 =
      ((1 + α) / 2 + 1 / 8) * z ^ 2 := by ring
  rw [hexp_eq]
  have hcoeff : 9 / 8 + 1 / (12 * (N : ℝ)) ≤ (1 + α) / 2 + 1 / 8 := by
    have : 1 / (12 * (N : ℝ)) = (1 / (6 * (N : ℝ))) / 2 := by field_simp [hNpos.ne']; ring
    linarith
  have h1 : (9 / 8 + 1 / (12 * (N : ℝ))) * z ^ 2 ≤ ((1 + α) / 2 + 1 / 8) * z ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg z)
  refine ⟨h1, Real.exp_le_exp.2 ?_⟩
  have hpos : (0 : ℝ) ≤ (1 / (12 * (N : ℝ))) * z ^ 2 := by positivity
  have hneg : -(((1 + α) * z + z / 2) ^ 2 - ((1 + α) * z) ^ 2) / 2 =
      -(((1 + α) / 2 + 1 / 8) * z ^ 2) := by ring
  linarith

end V77OP2Phase3
