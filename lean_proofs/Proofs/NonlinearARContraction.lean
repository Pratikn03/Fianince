import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.NonlinearARContraction

/-!
# Nonlinear-AR Stability, M-Matrix Positivity, Schur Contraction & Layer-Cake Algebra (v77)

Standalone core Lean 4.34.1 formalization of the algebraic core of
Theorem `thm:nonlinear_ar_kinked_rigorous`:
1. Odd 1-Lipschitz deadband class `DeadbandMap` over `Rat`.
2. `L⁻¹ A₊ ≥ 0` entrywise nonnegativity for 2×2 lower-triangular M-matrix `L`.
3. Schur-complement contraction algebra (`S = d - b² / a > 0 ↔ a * d - b² > 0`).
4. Layer-cake splitting algebra (`x_small + x_large = |x|`, squared bound `(a+b)² ≤ 2a² + 2b²`).
5. `σ²` cancellation in the non-asymptotic KL prefactor and `min(1, x) ≤ 1`.

Uses only Lean 4.34.1 core (`Init.GrindInstances.Ring.Rat`).
Pure Lean 4.34.1 core library; fully proved with no placeholders or extra postulates.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 0. Elementary Core Helpers over `Rat`
-- ─────────────────────────────────────────────────────────────────────────────

/-- Absolute value on `Rat`. -/
def absRat (x : Rat) : Rat :=
  if x ≥ 0 then x else -x

private theorem rat_mul_nonneg {a b : Rat} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : a > 0 := by grind
      have hb' : b > 0 := by grind
      have hp : a * b > 0 := Rat.mul_pos ha' hb'
      grind

private theorem rat_sq_nonneg (x : Rat) : x * x ≥ 0 := by
  by_cases hx : x ≥ 0
  · exact rat_mul_nonneg hx hx
  · have h := rat_mul_nonneg (by grind : -x ≥ 0) (by grind : -x ≥ 0)
    grind

private theorem rat_inv_pos {a : Rat} (ha : a > 0) : a⁻¹ > 0 := by
  by_cases h : a⁻¹ > 0
  · exact h
  · have ha0 : a ≠ 0 := by grind
    have hmul : a * (-a⁻¹) ≥ 0 := rat_mul_nonneg (by grind) (by grind)
    have hcancel : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha0
    grind

private theorem rat_div_nonneg {a b : Rat} (ha : a ≥ 0) (hb : b > 0) : a / b ≥ 0 := by
  rw [Rat.div_def]
  exact rat_mul_nonneg ha (by have := rat_inv_pos hb; grind)

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Odd 1-Lipschitz Deadband Class `D_theta`
-- ─────────────────────────────────────────────────────────────────────────────

/-- Odd 1-Lipschitz deadband class `D_theta` over `Rat`. -/
structure DeadbandMap (theta : Rat) where
  fn : Rat → Rat
  odd : ∀ u, fn (-u) = -fn u
  lipschitz1 : ∀ u v, absRat (fn u - fn v) ≤ absRat (u - v)
  deadband : ∀ u, absRat u ≤ theta → fn u = 0

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. `L⁻¹ A₊ ≥ 0` Entrywise Nonnegativity (2×2 Lower-Triangular M-Matrix)
-- ─────────────────────────────────────────────────────────────────────────────

/-- 2×2 matrix over `Rat`. -/
structure Mat2 where
  a11 : Rat
  a12 : Rat
  a21 : Rat
  a22 : Rat

/-- 2×2 matrix multiplication. -/
def Mat2.mul (A B : Mat2) : Mat2 :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a11 * B.a12 + A.a12 * B.a22
    a21 := A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a21 * B.a12 + A.a22 * B.a22 }

/-- Entrywise nonnegativity predicate for 2×2 matrices. -/
def Mat2.nonneg (A : Mat2) : Prop :=
  A.a11 ≥ 0 ∧ A.a12 ≥ 0 ∧ A.a21 ≥ 0 ∧ A.a22 ≥ 0

/-- Exact inverse of a lower-triangular 2×2 matrix `L = [[l11, 0], [l21, l22]]`. -/
def lowerTriInv (l11 l21 l22 : Rat) : Mat2 :=
  let det := l11 * l22
  { a11 := l22 / det
    a12 := 0
    a21 := (-l21) / det
    a22 := l11 / det }

/-- Entrywise nonnegativity of `L⁻¹` when `L` is a lower-triangular M-matrix
    (`l11 > 0`, `l22 > 0`, `l21 ≤ 0`). -/
theorem lowerTriInv_nonneg {l11 l21 l22 : Rat}
    (h11 : l11 > 0) (h22 : l22 > 0) (h21 : l21 ≤ 0) :
    (lowerTriInv l11 l21 l22).nonneg := by
  unfold lowerTriInv Mat2.nonneg
  have hdet : l11 * l22 > 0 := Rat.mul_pos h11 h22
  refine ⟨rat_div_nonneg (by grind) hdet, by grind,
          rat_div_nonneg (by grind) hdet, rat_div_nonneg (by grind) hdet⟩

/-- Product of two entrywise nonnegative 2×2 matrices is entrywise nonnegative. -/
theorem mat2_mul_nonneg {A B : Mat2} (hA : A.nonneg) (hB : B.nonneg) :
    (A.mul B).nonneg := by
  rcases hA with ⟨a11, a12, a21, a22⟩
  rcases hB with ⟨b11, b12, b21, b22⟩
  unfold Mat2.mul Mat2.nonneg
  refine ⟨by have := rat_mul_nonneg a11 b11; have := rat_mul_nonneg a12 b21; grind,
          by have := rat_mul_nonneg a11 b12; have := rat_mul_nonneg a12 b22; grind,
          by have := rat_mul_nonneg a21 b11; have := rat_mul_nonneg a22 b21; grind,
          by have := rat_mul_nonneg a21 b12; have := rat_mul_nonneg a22 b22; grind⟩

/-- Main `L⁻¹ A₊ ≥ 0` theorem for a 2×2 lower-triangular M-matrix `L` and
    any entrywise nonnegative matrix `A_plus`. -/
theorem L_inv_A_plus_nonneg {l11 l21 l22 : Rat} {A_plus : Mat2}
    (h11 : l11 > 0) (h22 : l22 > 0) (h21 : l21 ≤ 0) (hA : A_plus.nonneg) :
    ((lowerTriInv l11 l21 l22).mul A_plus).nonneg :=
  mat2_mul_nonneg (lowerTriInv_nonneg h11 h22 h21) hA

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Schur-Complement Contraction Algebra
-- ─────────────────────────────────────────────────────────────────────────────

/-- Schur complement of `a` in symmetric 2×2 block matrix `[[a, b], [b, d]]`. -/
def schurComp (a b d : Rat) : Rat :=
  d - (b * b) / a

/-- Cleared-denominator Schur-complement identity:
    `a * (d - b² / a) = a * d - b²` for `a ≠ 0`. -/
theorem schur_cleared_identity {a b d : Rat} (ha : a ≠ 0) :
    a * schurComp a b d = a * d - b * b := by
  unfold schurComp
  have hcancel : a * ((b * b) / a) = b * b := by
    rw [Rat.div_def, Rat.mul_comm (b * b) a⁻¹, ← Rat.mul_assoc,
        Rat.mul_inv_cancel a ha, Rat.one_mul]
  grind

/-- For `a > 0`, `schurComp a b d > 0 ↔ a * d - b² > 0`. -/
theorem schur_pos_iff_det_pos {a b d : Rat} (ha : a > 0) :
    schurComp a b d > 0 ↔ a * d - b * b > 0 := by
  have ha0 : a ≠ 0 := by grind
  have hid := schur_cleared_identity (a := a) (b := b) (d := d) ha0
  constructor
  · intro hs
    have hm : a * schurComp a b d > 0 := Rat.mul_pos ha hs
    grind
  · intro hd
    by_cases hs : schurComp a b d > 0
    · exact hs
    · have hneg : -schurComp a b d ≥ 0 := by grind
      have hm : a * (-schurComp a b d) ≥ 0 := rat_mul_nonneg (by grind) hneg
      grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 4. Layer-Cake Splitting Algebra
-- ─────────────────────────────────────────────────────────────────────────────

/-- Bounded core component `min(|x|, θ)`. -/
def layerSmall (x theta : Rat) : Rat :=
  if absRat x ≤ theta then absRat x else theta

/-- Tail excess component `max(|x| - θ, 0)`. -/
def layerLarge (x theta : Rat) : Rat :=
  if absRat x ≤ theta then 0 else absRat x - theta

/-- Exact layer-cake decomposition: `layerSmall + layerLarge = |x|`,
    with `0 ≤ layerSmall ≤ θ` and `0 ≤ layerLarge` for `θ ≥ 0`. -/
theorem layer_cake_decomp (x theta : Rat) (hth : theta ≥ 0) :
    layerSmall x theta + layerLarge x theta = absRat x ∧
    layerSmall x theta ≥ 0 ∧
    layerSmall x theta ≤ theta ∧
    layerLarge x theta ≥ 0 := by
  unfold layerSmall layerLarge absRat
  by_cases h1 : x ≥ 0 <;> by_cases h2 : x ≤ theta <;>
    by_cases h3 : -x ≤ theta <;> simp_all <;> grind

/-- Quadratic splitting bound: `(a + b)² ≤ 2 a² + 2 b²`. -/
theorem sq_add_le_two_sq (a b : Rat) :
    (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have hsq : (a - b) * (a - b) ≥ 0 := rat_sq_nonneg (a - b)
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 5. KL `σ²` Cancellation & Cap Monotonicity (Standalone core Core)
-- ─────────────────────────────────────────────────────────────────────────────

/-- `σ²` cancellation in the non-asymptotic KL bound:
    `(κ² / (2σ²)) * (2σ² * dk² * hx² * factor) = κ² * dk² * hx² * factor`. -/
theorem kl_sigma_cancellation
    {kappa sigma dk hx factor : Rat} (hsigma : sigma ≠ 0) :
    ((kappa * kappa) / (2 * (sigma * sigma))) *
      (2 * (sigma * sigma) * (dk * dk) * (hx * hx) * factor) =
    (kappa * kappa) * (dk * dk) * (hx * hx) * factor := by
  have hs2 : sigma * sigma ≠ 0 := by
    intro h0
    have : sigma = 0 := by
      by_cases hp : sigma > 0
      · have := Rat.mul_pos hp hp; grind
      · have hn : -sigma > 0 := by grind
        have := Rat.mul_pos hn hn; grind
    exact hsigma this
  have h2s2 : 2 * (sigma * sigma) ≠ 0 := by grind
  rw [Rat.div_def]
  have hcancel : (2 * (sigma * sigma))⁻¹ * (2 * (sigma * sigma)) = 1 :=
    Rat.inv_mul_cancel (2 * (sigma * sigma)) h2s2
  grind

/-- Cap monotonicity: `min(1, x) ≤ 1`. -/
theorem pi_bar_le_one (x : Rat) :
    (if (1 : Rat) ≤ x then (1 : Rat) else x) ≤ 1 := by
  by_cases h : (1 : Rat) ≤ x <;> simp [h] <;> grind

end MachineMarkets.NonlinearARContraction
