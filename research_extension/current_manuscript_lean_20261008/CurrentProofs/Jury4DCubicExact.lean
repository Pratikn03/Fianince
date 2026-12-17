import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact 4D Jury–Inners Stability Conditions and Cauchy Residue Sign-Flip

Formalizes the exact 4D Jury–Inners stability identities and Cauchy residue
sign-flip for the monic quartic characteristic polynomial
`P_4(z) = z^4 + c3*z^3 + c2*z^2 + c1*z + c0`:

1. `jury4_poly`, `jury4_dc_eval`, `jury4_nyquist_eval`: DC (`z = 1`) and
   Nyquist (`z = -1`) evaluations.
2. `delta3_plus`, `delta3_minus`, `jury4_inner_determinants`: exact 3×3
   Jury–Inners determinants `Δ₃⁺ = det(X₃ + Y₃)` and `Δ₃⁻ = det(X₃ - Y₃)`
   and their exact algebraic factorization against Jury table row 5 (`c0 ± c2`).
3. `jury4_inner_equiv_of_abs_lt_one`: equivalence of Jury table row-5
   positivity and inner-determinant positivity when `|c0| < 1`.
4. `cauchy_residue_sign_flip`: exact pole-crossing residue sign flip.
5. `schur_necessary_dc_nyquist`: necessity of `P(1) > 0` and `P(-1) > 0` when
   all four real roots lie strictly inside the unit disk (`|λi| < 1`).
-/

namespace Jury4DCubicExact

/-- Monic quartic characteristic polynomial `P_4(z) = z^4 + c3*z^3 + c2*z^2 + c1*z + c0`. -/
def jury4_poly (c3 c2 c1 c0 z : ℝ) : ℝ :=
  z ^ 4 + c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0

/-- Exact DC evaluation `P_4(1) = 1 + c3 + c2 + c1 + c0`. -/
theorem jury4_dc_eval (c3 c2 c1 c0 : ℝ) :
    jury4_poly c3 c2 c1 c0 1 = 1 + c3 + c2 + c1 + c0 := by
  unfold jury4_poly
  ring

/-- Exact Nyquist evaluation `P_4(-1) = 1 - c3 + c2 - c1 + c0`. -/
theorem jury4_nyquist_eval (c3 c2 c1 c0 : ℝ) :
    jury4_poly c3 c2 c1 c0 (-1) = 1 - c3 + c2 - c1 + c0 := by
  unfold jury4_poly
  ring

/-- First Jury table reduction coefficient `b0 = c0^2 - 1`. -/
def jury_b0 (c0 : ℝ) : ℝ :=
  c0 ^ 2 - 1

/-- First Jury table reduction coefficient `b1 = c0 * c1 - c3`. -/
def jury_b1 (c3 c1 c0 : ℝ) : ℝ :=
  c0 * c1 - c3

/-- First Jury table reduction coefficient `b2 = c2 * (c0 - 1)`. -/
def jury_b2 (c2 c0 : ℝ) : ℝ :=
  c2 * (c0 - 1)

/-- First Jury table reduction coefficient `b3 = c0 * c3 - c1`. -/
def jury_b3 (c3 c1 c0 : ℝ) : ℝ :=
  c0 * c3 - c1

/-- Second Jury table reduction coefficient `j_c0 = b0^2 - b3^2`. -/
def jury_c0 (c3 c1 c0 : ℝ) : ℝ :=
  (jury_b0 c0) ^ 2 - (jury_b3 c3 c1 c0) ^ 2

/-- Second Jury table reduction coefficient `j_c2 = b0 * b2 - b3 * b1`. -/
def jury_c2 (c3 c2 c1 c0 : ℝ) : ℝ :=
  jury_b0 c0 * jury_b2 c2 c0 - jury_b3 c3 c1 c0 * jury_b1 c3 c1 c0

/-- Exact 3×3 Jury–Inners determinant `Δ₃⁺ = det(X₃ + Y₃)` for `P_4(z)`. -/
def delta3_plus (c3 c2 c1 c0 : ℝ) : ℝ :=
  (1 + c0) * (1 + c2) - c1 * (c3 + c1) + c0 * c3 * (c3 + c1) -
    c0 * (1 + c0) * (c2 + c0)

/-- Exact 3×3 Jury–Inners determinant `Δ₃⁻ = det(X₃ - Y₃)` for `P_4(z)`. -/
def delta3_minus (c3 c2 c1 c0 : ℝ) : ℝ :=
  (1 - c0) * (1 - c2) + c1 * (c3 - c1) - c0 * c3 * (c3 - c1) +
    c0 * (1 - c0) * (c2 - c0)

/-- **Exact 4D Jury–Inners Determinant Identities:**
    Jury table row-5 combinations `j_c0 ∓ j_c2` factor exactly as
    `(1 ± c0) * Δ₃∓`. -/
theorem jury4_inner_determinants (c3 c2 c1 c0 : ℝ) :
    (jury_c0 c3 c1 c0 - jury_c2 c3 c2 c1 c0 = (1 + c0) * delta3_minus c3 c2 c1 c0) ∧
    (jury_c0 c3 c1 c0 + jury_c2 c3 c2 c1 c0 = (1 - c0) * delta3_plus c3 c2 c1 c0) := by
  unfold jury_c0 jury_c2 jury_b0 jury_b1 jury_b2 jury_b3 delta3_minus delta3_plus
  constructor <;> ring

/-- When `|c0| < 1`, Jury row-5 positivity `j_c0 ∓ j_c2 > 0` is equivalent to
    positivity of the 3×3 Jury–Inners determinants `Δ₃⁻ > 0` and `Δ₃⁺ > 0`. -/
theorem jury4_inner_equiv_of_abs_lt_one {c3 c2 c1 c0 : ℝ} (hc0 : |c0| < 1) :
    (0 < jury_c0 c3 c1 c0 - jury_c2 c3 c2 c1 c0 ↔ 0 < delta3_minus c3 c2 c1 c0) ∧
    (0 < jury_c0 c3 c1 c0 + jury_c2 c3 c2 c1 c0 ↔ 0 < delta3_plus c3 c2 c1 c0) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hc0
  have hp : 0 < 1 + c0 := by linarith
  have hm : 0 < 1 - c0 := by linarith
  obtain ⟨hminus, hplus⟩ := jury4_inner_determinants c3 c2 c1 c0
  constructor
  · rw [hminus]
    exact mul_pos_iff_of_pos_left hp
  · rw [hplus]
    exact mul_pos_iff_of_pos_left hm

/-- **Cauchy Residue Sign-Flip:** Crossing a simple pole where the numerator
    `num_p > 0` and the denominator flips from `den_1 > 0` to `den_2 < 0`
    flips the residue sign from positive to negative with strictly positive jump. -/
theorem cauchy_residue_sign_flip {num_p den_1 den_2 : ℝ}
    (hnum : 0 < num_p) (hden1 : 0 < den_1) (hden2 : den_2 < 0) :
    num_p / den_2 < 0 ∧ 0 < num_p / den_1 ∧ 0 < num_p / den_1 - num_p / den_2 := by
  have hneg : num_p / den_2 < 0 := div_neg_of_pos_of_neg hnum hden2
  have hpos : 0 < num_p / den_1 := div_pos hnum hden1
  exact ⟨hneg, hpos, sub_pos.mpr (lt_trans hneg hpos)⟩

/-- **Necessary Schur DC & Nyquist Conditions:** If a monic real quartic
    splits as `P(z) = (z - λ1)(z - λ2)(z - λ3)(z - λ4)` with all roots
    strictly inside the unit disk (`|λi| < 1`), then `P(1) > 0` and `P(-1) > 0`. -/
theorem schur_necessary_dc_nyquist (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : |lam1| < 1) (h2 : |lam2| < 1) (h3 : |lam3| < 1) (h4 : |lam4| < 1) :
    let P : ℝ → ℝ := fun z => (z - lam1) * (z - lam2) * (z - lam3) * (z - lam4)
    0 < P 1 ∧ 0 < P (-1) := by
  intro P
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
  obtain ⟨h4a, h4b⟩ := abs_lt.mp h4
  have hP1 : 0 < (1 - lam1) * (1 - lam2) * (1 - lam3) * (1 - lam4) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hPm1 : 0 < (-1 - lam1) * (-1 - lam2) * (-1 - lam3) * (-1 - lam4) := by
    have heq :
        (-1 - lam1) * (-1 - lam2) * (-1 - lam3) * (-1 - lam4) =
          (1 + lam1) * (1 + lam2) * (1 + lam3) * (1 + lam4) := by ring
    rw [heq]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  exact ⟨hP1, hPm1⟩

end Jury4DCubicExact
