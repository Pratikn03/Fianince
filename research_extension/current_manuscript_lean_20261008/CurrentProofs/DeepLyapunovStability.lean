import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Deep Lyapunov Stability for Discrete-Time Contractive Systems

Formalizes three first-principles Lyapunov stability theorems in discrete time:
1. `quadratic_lyapunov_decay`: exponential decay `V (M^[t] x0) ≤ ρ ^ t * V x0`
   for any non-negative Lyapunov functional `V` satisfying `V (M x) ≤ ρ * V x` with `0 ≤ ρ < 1`.
2. `discrete_lyapunov_perturbation_bound`: input-to-state stability bound
   `V (M^[t] x0) ≤ ρ ^ t * V x0 + ε / (1 - ρ)` under bounded perturbation
   `V (M x) ≤ ρ * V x + ε` with `0 ≤ ρ < 1` and `0 ≤ ε`.
3. `lyapunov_matrix_bilinear_posdef`: discrete-time quadratic Lyapunov decay for
   linear operators `A : Matrix n n ℝ` with respect to a positive-definite bilinear
   form `v ↦ dotProduct v (P.mulVec v)`.
-/

namespace DeepLyapunovStability

/-- Exponential decay of a non-negative Lyapunov functional along iterates of a
contractive map `M : E → E`. -/
theorem quadratic_lyapunov_decay {E : Type*} (M : E → E) (V : E → ℝ)
    (_hV : ∀ x, 0 ≤ V x) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hcontract : ∀ x, V (M x) ≤ ρ * V x) :
    ∀ (t : ℕ) (x0 : E), V (M^[t] x0) ≤ ρ ^ t * V x0 := by
  intro t x0
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    calc
      V (M (M^[t] x0)) ≤ ρ * V (M^[t] x0) := hcontract (M^[t] x0)
      _ ≤ ρ * (ρ ^ t * V x0) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (t + 1) * V x0 := by ring

/-- Discrete-time Lyapunov perturbation bound (input-to-state stability) under
uniformly bounded additive perturbation `ε ≥ 0`. -/
theorem discrete_lyapunov_perturbation_bound {E : Type*} (M : E → E) (V : E → ℝ)
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    (hstep : ∀ x, V (M x) ≤ ρ * V x + ε) :
    ∀ (t : ℕ) (x0 : E), V (M^[t] x0) ≤ ρ ^ t * V x0 + ε / (1 - ρ) := by
  intro t x0
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have hnonneg : 0 ≤ ε / (1 - ρ) := div_nonneg hε h1ρ.le
    linarith
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hmul : ρ * V (M^[t] x0) ≤ ρ * (ρ ^ t * V x0 + ε / (1 - ρ)) :=
      mul_le_mul_of_nonneg_left ih hρ0
    have hstep_t : V (M (M^[t] x0)) ≤ ρ * V (M^[t] x0) + ε := hstep (M^[t] x0)
    have hEq : ρ * (ρ ^ t * V x0 + ε / (1 - ρ)) + ε = ρ ^ (t + 1) * V x0 + ε / (1 - ρ) := by
      field_simp [h1ρ_ne]
      ring
    linarith

/-- Quadratic Lyapunov decay for a matrix operator `A : Matrix n n ℝ` with respect to
a positive-definite matrix `P : Matrix n n ℝ`. -/
theorem lyapunov_matrix_bilinear_posdef {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℝ)
    (_hP_symm : P.IsSymm)
    (_hP_pos : ∀ v : n → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hcontract : ∀ v : n → ℝ,
      dotProduct (A.mulVec v) (P.mulVec (A.mulVec v)) ≤ ρ * dotProduct v (P.mulVec v)) :
    ∀ (t : ℕ) (v : n → ℝ),
      dotProduct ((A ^ t).mulVec v) (P.mulVec ((A ^ t).mulVec v)) ≤
        ρ ^ t * dotProduct v (P.mulVec v) := by
  intro t v
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hstep : (A ^ (t + 1)).mulVec v = A.mulVec ((A ^ t).mulVec v) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep]
    calc
      dotProduct (A.mulVec ((A ^ t).mulVec v)) (P.mulVec (A.mulVec ((A ^ t).mulVec v)))
        ≤ ρ * dotProduct ((A ^ t).mulVec v) (P.mulVec ((A ^ t).mulVec v)) :=
          hcontract ((A ^ t).mulVec v)
      _ ≤ ρ * (ρ ^ t * dotProduct v (P.mulVec v)) :=
          mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (t + 1) * dotProduct v (P.mulVec v) := by ring

end DeepLyapunovStability
