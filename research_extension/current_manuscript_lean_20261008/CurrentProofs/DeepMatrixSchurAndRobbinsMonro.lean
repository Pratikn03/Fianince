import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Matrix Schur Exponential Decay and Robbins–Monro Stochastic-Approximation Contraction

First-principles Mathlib formalization of:
1. `matrix_diagonal_power_decay`: entrywise exponential decay of diagonal matrix powers
   acting on vectors in `n → ℝ` when all diagonal entries satisfy `|d i| ≤ r`.
2. `similar_matrix_power_eq` & `similar_matrix_power_decay`: similarity invariance of
   powers `M ^ t = P * D ^ t * Pinv` in any normed ring and the coupled exponential decay
   bound `‖M ^ t‖ ≤ ‖P‖ * ‖Pinv‖ * ‖D‖ ^ t`.
3. `robbins_monro_l2_recursion` & `robbins_monro_quadratic_l2_recursion`: finite-horizon
   `L²` contraction bounds for stochastic approximation recursions.
4. `robbins_monro_inv_t_decay`: explicit `O(1/t)` convergence rate for Robbins–Monro
   under decreasing step sizes `α t = c / (t + t0 + 1)` with `1 < c * μ ≤ t0 + 1`.
-/

namespace DeepMatrixSchurAndRobbinsMonro

/-! ## 1. Matrix Schur Exponential Decay -/

theorem matrix_diagonal_power_decay {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} {r : ℝ} (_hr : 0 ≤ r) (hd : ∀ i, |d i| ≤ r)
    (t : ℕ) (v : n → ℝ) (i : n) :
    |((Matrix.diagonal d) ^ t).mulVec v i| ≤ r ^ t * |v i| := by
  rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg (d i)) (hd i) t) (abs_nonneg (v i))

theorem similar_matrix_power_eq {A : Type*} [Ring A]
    {P Pinv D M : A} (hP1 : P * Pinv = 1) (hP2 : Pinv * P = 1)
    (hM : M = P * D * Pinv) (t : ℕ) :
    M ^ t = P * D ^ t * Pinv := by
  induction t with
  | zero =>
    simp [hP1]
  | succ t ih =>
    rw [pow_succ, ih, hM]
    calc
      (P * D ^ t * Pinv) * (P * D * Pinv)
          = P * D ^ t * (Pinv * P) * D * Pinv := by simp only [mul_assoc]
      _ = P * D ^ t * 1 * D * Pinv := by rw [hP2]
      _ = P * (D ^ t * D) * Pinv := by simp only [mul_one, mul_assoc]
      _ = P * D ^ (t + 1) * Pinv := by rw [← pow_succ]

theorem similar_matrix_power_decay {A : Type*} [NormedRing A] [NormOneClass A]
    {P Pinv D M : A} (hP1 : P * Pinv = 1) (hP2 : Pinv * P = 1)
    (hM : M = P * D * Pinv) (t : ℕ) :
    ‖M ^ t‖ ≤ ‖P‖ * ‖Pinv‖ * ‖D‖ ^ t := by
  rw [similar_matrix_power_eq hP1 hP2 hM t]
  calc
    ‖P * D ^ t * Pinv‖ ≤ ‖P * D ^ t‖ * ‖Pinv‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖D ^ t‖) * ‖Pinv‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖P‖ * ‖D‖ ^ t) * ‖Pinv‖ := by
      gcongr
      exact norm_pow_le D t
    _ = ‖P‖ * ‖Pinv‖ * ‖D‖ ^ t := by ring

theorem similar_matrix_exponential_decay_bound {A : Type*} [NormedRing A] [NormOneClass A]
    {P Pinv D M : A} {r : ℝ} (hP1 : P * Pinv = 1) (hP2 : Pinv * P = 1)
    (hM : M = P * D * Pinv) (hD : ‖D‖ ≤ r) (t : ℕ) :
    ‖M ^ t‖ ≤ ‖P‖ * ‖Pinv‖ * r ^ t := by
  have h1 := similar_matrix_power_decay hP1 hP2 hM t
  have hpow : ‖D‖ ^ t ≤ r ^ t := pow_le_pow_left₀ (norm_nonneg D) hD t
  have hPP : 0 ≤ ‖P‖ * ‖Pinv‖ := mul_nonneg (norm_nonneg P) (norm_nonneg Pinv)
  exact h1.trans (mul_le_mul_of_nonneg_left hpow hPP)

/-! ## 2. Robbins–Monro Stochastic-Approximation L² Contraction -/

theorem robbins_monro_l2_recursion {v : ℕ → ℝ} {ρ B : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B)
    (hstep : ∀ t, v (t + 1) ≤ (1 - ρ) * v t + B) (t : ℕ) :
    v t ≤ (1 - ρ) ^ t * v 0 + B / ρ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hBρ : 0 ≤ B / ρ := div_nonneg hB hρ0.le
  induction t with
  | zero =>
    simp [hBρ]
  | succ t ih =>
    have hmul : (1 - ρ) * v t ≤ (1 - ρ) * ((1 - ρ) ^ t * v 0 + B / ρ) :=
      mul_le_mul_of_nonneg_left ih h1ρ
    have hrec := hstep t
    have hid : (1 - ρ) * ((1 - ρ) ^ t * v 0 + B / ρ) + B =
        (1 - ρ) ^ (t + 1) * v 0 + B / ρ := by
      have hρ_ne : ρ ≠ 0 := hρ0.ne'
      rw [pow_succ']
      field_simp [hρ_ne]
      ring
    linarith

theorem robbins_monro_quadratic_l2_recursion
    {v α : ℕ → ℝ} {μ σ2 α_min α0 : ℝ}
    (hμ : 0 < μ) (hσ : 0 ≤ σ2)
    (hv0 : ∀ t, 0 ≤ v t)
    (hα_lo : ∀ t, α_min ≤ α t) (hα_hi : ∀ t, α t ≤ α0)
    (hα_min : 0 < α_min) (hα0 : α0 * μ ≤ 1)
    (hstep : ∀ t, v (t + 1) ≤ (1 - α t * μ) ^ 2 * v t + (α t) ^ 2 * σ2)
    (t : ℕ) :
    v t ≤ (1 - α_min * μ) ^ t * v 0 + (α0 ^ 2 * σ2) / (α_min * μ) := by
  have hρ0 : 0 < α_min * μ := mul_pos hα_min hμ
  have hρ1 : α_min * μ ≤ 1 := by
    have hle : α_min ≤ α0 := (hα_lo 0).trans (hα_hi 0)
    exact (mul_le_mul_of_nonneg_right hle hμ.le).trans hα0
  have hB : 0 ≤ α0 ^ 2 * σ2 := mul_nonneg (sq_nonneg α0) hσ
  apply robbins_monro_l2_recursion hρ0 hρ1 hB _ t
  intro k
  have hαk_nn : 0 ≤ α k := hα_min.le.trans (hα_lo k)
  have hαk_hi : α k * μ ≤ 1 := (mul_le_mul_of_nonneg_right (hα_hi k) hμ.le).trans hα0
  have h1k_nn : 0 ≤ 1 - α k * μ := sub_nonneg.mpr hαk_hi
  have h1k_le1 : 1 - α k * μ ≤ 1 := sub_le_self 1 (mul_nonneg hαk_nn hμ.le)
  have hsq_le : (1 - α k * μ) ^ 2 ≤ 1 - α k * μ := by nlinarith
  have hlin_le : 1 - α k * μ ≤ 1 - α_min * μ := by
    have hmul : α_min * μ ≤ α k * μ := mul_le_mul_of_nonneg_right (hα_lo k) hμ.le
    linarith
  have hquad_le : (1 - α k * μ) ^ 2 * v k ≤ (1 - α_min * μ) * v k :=
    mul_le_mul_of_nonneg_right (hsq_le.trans hlin_le) (hv0 k)
  have hnoise_le : (α k) ^ 2 * σ2 ≤ α0 ^ 2 * σ2 := by
    have hα0_nn : 0 ≤ α0 := hαk_nn.trans (hα_hi k)
    have hsqα : (α k) ^ 2 ≤ α0 ^ 2 := by nlinarith [hα_hi k]
    exact mul_le_mul_of_nonneg_right hsqα hσ
  exact (hstep k).trans (add_le_add hquad_le hnoise_le)

theorem robbins_monro_inv_t_decay
    {v α : ℕ → ℝ} {μ σ2 c t0 C : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) (_hσ : 0 ≤ σ2)
    (hcμ1 : 1 < c * μ) (ht0 : c * μ ≤ t0 + 1) (ht0_nn : 0 ≤ t0)
    (hv_nn : ∀ t, 0 ≤ v t)
    (hα : ∀ t, α t = c / ((t : ℝ) + t0 + 1))
    (hstep : ∀ t, v (t + 1) ≤ (1 - α t * μ) ^ 2 * v t + (α t) ^ 2 * σ2)
    (hC0 : (t0 + 1) * v 0 ≤ C)
    (hC1 : c ^ 2 * σ2 / (c * μ - 1) ≤ C)
    (t : ℕ) :
    v t ≤ C / ((t : ℝ) + t0 + 1) := by
  have hC_nn : 0 ≤ C := (mul_nonneg (by linarith) (hv_nn 0)).trans hC0
  have hcμ_sub : 0 < c * μ - 1 := sub_pos.mpr hcμ1
  have hC_ineq : c ^ 2 * σ2 ≤ (c * μ - 1) * C := by
    linarith [(div_le_iff₀ hcμ_sub).mp hC1]
  induction t with
  | zero =>
    have ht0_pos : 0 < t0 + 1 := by linarith
    simpa [le_div_iff₀ ht0_pos, mul_comm] using hC0
  | succ t ih =>
    set n : ℝ := (t : ℝ) + t0 + 1
    have hn_ge1 : 1 ≤ n := by
      dsimp [n]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    have hn_pos : 0 < n := by linarith
    have hn1_pos : 0 < n + 1 := by linarith
    have hαt : α t = c / n := hα t
    have hαμ_nn : 0 ≤ α t * μ := by
      rw [hαt]
      positivity
    have hαμ_le1 : α t * μ ≤ 1 := by
      rw [hαt, div_mul_eq_mul_div, div_le_one hn_pos]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      dsimp [n]
      linarith
    have h1_nn : 0 ≤ 1 - α t * μ := sub_nonneg.mpr hαμ_le1
    have h1_le1 : 1 - α t * μ ≤ 1 := sub_le_self 1 hαμ_nn
    have hsq_le : (1 - α t * μ) ^ 2 ≤ 1 - α t * μ := by nlinarith
    have hv_step : v (t + 1) ≤ (1 - α t * μ) * (C / n) + (α t) ^ 2 * σ2 := by
      have h1 : (1 - α t * μ) ^ 2 * v t ≤ (1 - α t * μ) * (C / n) := by
        calc
          (1 - α t * μ) ^ 2 * v t ≤ (1 - α t * μ) * v t :=
            mul_le_mul_of_nonneg_right hsq_le (hv_nn t)
          _ ≤ (1 - α t * μ) * (C / n) :=
            mul_le_mul_of_nonneg_left ih h1_nn
      exact (hstep t).trans (add_le_add h1 le_rfl)
    have hcast : ((t + 1 : ℕ) : ℝ) + t0 + 1 = n + 1 := by
      push_cast
      dsimp [n]
      ring
    rw [hcast]
    have hgoal_diff :
        0 ≤ C / (n + 1) - ((1 - α t * μ) * (C / n) + (α t) ^ 2 * σ2) := by
      rw [hαt]
      have hnum : 0 ≤ ((c * μ - 1) * C - c ^ 2 * σ2) * n + (c * μ * C - c ^ 2 * σ2) := by
        have h1 : 0 ≤ (c * μ - 1) * C - c ^ 2 * σ2 := sub_nonneg.mpr hC_ineq
        have h2 : 0 ≤ c * μ * C - c ^ 2 * σ2 := by linarith
        nlinarith
      have hden : 0 < n ^ 2 * (n + 1) := by positivity
      have hdiv : 0 ≤ (((c * μ - 1) * C - c ^ 2 * σ2) * n + (c * μ * C - c ^ 2 * σ2)) /
          (n ^ 2 * (n + 1)) := div_nonneg hnum hden.le
      have heq : C / (n + 1) - ((1 - c / n * μ) * (C / n) + (c / n) ^ 2 * σ2) =
          (((c * μ - 1) * C - c ^ 2 * σ2) * n + (c * μ * C - c ^ 2 * σ2)) /
            (n ^ 2 * (n + 1)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      rw [heq]
      exact hdiv
    linarith

end DeepMatrixSchurAndRobbinsMonro
