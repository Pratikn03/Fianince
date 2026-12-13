import PublicationRevision95f6

/-!
# Paper 1, Revision 95f7: the fee example of Main Section 7.7 (Table tab:fee and the paragraph before it)

* Part 1: the risk of a Gaussian record with independent errors, and its enclosure.
* Part 2: the losses of the two markets.
* Part 3: the records: `N` price responses of 30 dates, two verified reports, and both together.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped Nat

/-! ## Part 1: the risk and its enclosure -/

namespace Iv

/-- The formula of `gaussRisk`, given an interval `L` of `log (b₀ / b₁)`. -/
def risk (n : ℕ) (B0 B1 L D : Iv) : Iv :=
  let t := add (div D (frac 2 1)) (div L D)
  mul (div (frac 1 1) (frac 2 1)) (add (mul B0 (phi n (neg t))) (mul B1 (phi n (sub t D))))

end Iv

theorem In.risk {b0 b1 d : ℝ} {B0 B1 L D : Iv} (h0 : In b0 B0) (h1 : In b1 B1) (hL : In (Real.log (b0 / b1)) L)
    (hD : In d D) (hd : d ≠ 0) (n : ℕ) : In (gaussRisk b0 b1 d) (Iv.risk n B0 B1 L D) := by
  have ht : In (haltThreshold b0 b1 d) (Iv.add (Iv.div D (Iv.frac 2 1)) (Iv.div L D)) :=
    (hD.div (In.ofNat 2)).add (hL.div hD)
  rw [gaussRisk, ite_eq_right hd]
  exact (In.one.div (In.ofNat 2)).mul ((h0.mul (In.phi ht.neg n)).add (h1.mul (In.phi (ht.sub hD) n)))

/-- Two records with the same independent errors of standard deviation `τ`: the separation is the distance of the means
over `τ`. -/
theorem iso_risk {n : ℕ} (m : Fin 2 → EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) {b0 b1 : ℝ} (h0 : 0 < b0)
    (h1 : 0 < b1) : lawRisk b0 b1 (fun i => multivariateGaussian (m i) (τ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      gaussRisk b0 b1 (‖m 1 - m 0‖ / τ) := by
  have hp : (0 : ℝ) < τ ^ 2 := by positivity
  rw [gaussian_record_risk m (Matrix.PosDef.one.smul hp) h0 h1]
  congr 1
  have hinv : (τ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (τ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have e : mahaSq (τ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (m 1 - m 0) = (‖m 1 - m 0‖ / τ) ^ 2 := by
    rw [mahaSq, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, div_pow, EuclideanSpace.real_norm_sq_eq,
      smul_eq_mul, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [e, Real.sqrt_sq (by positivity)]

/-! ## Part 2: losses -/

/-- Losses of the fee example. Classes 1 and 2 are in order of memory, with feedback `g1`, `g2` and unit costs `1` and
`0.40`. The throttle keeps one third of all feedback; the halt stops class 2. A budget above `0.375` costs `0.10`. -/
noncomputable def classLoss (g1 g2 : ℝ) : Action → ℝ
  | .throttle => actionLoss ((1 - 1 / 3) * (1 * g1 + 0.4 * g2)) 0.1 (0.3 + 1 / 3 * (g1 + g2)) 0.375
  | .halt => actionLoss (0.4 * g2) 0.1 (0.3 + g1) 0.375

/-- Feedback `κ w / (1 - r)` of the classes of the pair of `pairRecord`. -/
noncomputable def fb (w r : ℝ) : ℝ := 0.5 * w / (1 - r)

noncomputable def feeLoss : Fin 2 → Action → ℝ := ![
  classLoss (fb (0.2 / 2) (0.5 - 0.05 / √3)) (fb (0.2 / 2) (0.5 + 0.05 / √3)),
  classLoss (fb (0.2 / 4) (0.5 - 0.05)) (fb (3 * 0.2 / 4) (0.5 + 0.05 / 3))]

theorem feeLoss_values :
    feeLoss 0 .throttle = (1 - 1 / 3) * (1 * fb (0.2 / 2) (0.5 - 0.05 / √3) + 0.4 * fb (0.2 / 2) (0.5 + 0.05 / √3)) ∧
    feeLoss 0 .halt = 0.4 * fb (0.2 / 2) (0.5 + 0.05 / √3) + 0.1 ∧
    feeLoss 1 .throttle = (1 - 1 / 3) * (1 * fb (0.2 / 4) (0.5 - 0.05) + 0.4 * fb (3 * 0.2 / 4) (0.5 + 0.05 / 3)) ∧
    feeLoss 1 .halt = 0.4 * fb (3 * 0.2 / 4) (0.5 + 0.05 / 3) := by
  have a1 : ¬ (0.375 : ℝ) < 0.3 + 1 / 3 * (fb (0.2 / 2) (0.5 - 0.05 / √3) + fb (0.2 / 2) (0.5 + 0.05 / √3)) := by
    rw [not_lt]
    unfold fb
    cert
  have a2 : (0.375 : ℝ) < 0.3 + fb (0.2 / 2) (0.5 - 0.05 / √3) := by
    unfold fb
    cert
  have a3 : ¬ (0.375 : ℝ) < 0.3 + 1 / 3 * (fb (0.2 / 4) (0.5 - 0.05) + fb (3 * 0.2 / 4) (0.5 + 0.05 / 3)) := by
    unfold fb
    norm_num
  have a4 : ¬ (0.375 : ℝ) < 0.3 + fb (0.2 / 4) (0.5 - 0.05) := by
    unfold fb
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · show actionLoss _ _ _ _ = _
    rw [actionLoss, ite_eq_right a1, add_zero]
  · show actionLoss _ _ _ _ = _
    rw [actionLoss, ite_eq_left a2]
  · show actionLoss _ _ _ _ = _
    rw [actionLoss, ite_eq_right a3, add_zero]
  · show actionLoss _ _ _ _ = _
    rw [actionLoss, ite_eq_right a4, add_zero]

/-- The printed losses `(0.0913, 0.1425)` and `(0.0717, 0.0621)`. -/
theorem feeLoss_printed : |feeLoss 0 .throttle - 0.0913| ≤ 0.00005 ∧ |feeLoss 0 .halt - 0.1425| ≤ 0.00005 ∧
    |feeLoss 1 .throttle - 0.0717| ≤ 0.00005 ∧ |feeLoss 1 .halt - 0.0621| ≤ 0.00005 := by
  obtain ⟨e1, e2, e3, e4⟩ := feeLoss_values
  rw [e1, e2, e3, e4]
  unfold fb
  exact ⟨by cert, by cert, by cert, by cert⟩

/-- Budgets of Main Figure 1 and of the introduction: after the cut to one third `0.3669` (`0.367`) in both economies;
after the
halt `0.395` and `0.345`. -/
theorem cut_budgets : |0.3 + 1 / 3 * (fb (0.2 / 2) (0.5 - 0.05 / √3) + fb (0.2 / 2) (0.5 + 0.05 /
    √3)) - 0.3669| ≤ 0.00005 ∧
    |0.3 + 1 / 3 * (fb (0.2 / 4) (0.5 - 0.05) + fb (3 * 0.2 / 4) (0.5 + 0.05 / 3)) - 0.3669| ≤ 0.00005 ∧
    |0.3 + fb (0.2 / 2) (0.5 - 0.05 / √3) - 0.395| ≤ 0.0005 ∧ |0.3 + fb (0.2 / 4) (0.5 - 0.05) - 0.345| ≤ 0.0005 := by
  unfold fb
  exact ⟨by cert, by cert, by cert, by cert⟩

/-- The gaps `b₀`, `b₁` of the fee example. -/
noncomputable def b0 : ℝ := gap0 feeLoss
noncomputable def b1 : ℝ := gap1 feeLoss

theorem b0_eq : b0 = 0.4 * (0.5 * (0.2 / 2) / (1 - (0.5 + 0.05 / √3))) + 0.1 -
    (1 - 1 / 3) * (1 * (0.5 * (0.2 / 2) / (1 - (0.5 - 0.05 / √3))) + 0.4 * (0.5 * (0.2 / 2) / (1 - (0.5 + 0.05 /
        √3)))) := by
  obtain ⟨e1, e2, -, -⟩ := feeLoss_values
  rw [b0, gap0, e1, e2]
  rfl

theorem b1_eq : b1 = (1 - 1 / 3) * (1 * (0.5 * (0.2 / 4) / (1 - (0.5 - 0.05))) +
    0.4 * (0.5 * (3 * 0.2 / 4) / (1 - (0.5 + 0.05 / 3)))) - 0.4 * (0.5 * (3 * 0.2 / 4) / (1 - (0.5 + 0.05 / 3))) := by
  obtain ⟨-, -, e3, e4⟩ := feeLoss_values
  rw [b1, gap1, e3, e4]
  rfl

end Paper1Revision95F
