import Mathlib
import Proofs.Formal.MF_NettingAtom

/-!
# `prop:internal_netting`: the joint-Gaussian netted fee

`u0 ~ N(0, σ0²)`, `s ~ N(0, σs²)` independent (hence jointly Gaussian), `σ0 > 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom
open scoped NNReal

namespace V77Gaussian

/-- Folded normal mean: `E|X| = √(2v/π)` for `X ~ N(0, v)`. -/
theorem integral_abs_gaussianReal (v : ℝ≥0) : ∫ x, |x| ∂(gaussianReal 0 v) = √(2 * v / Real.pi) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  rw [integral_gaussianReal_eq_integral_smul hv]
  have e : (fun x : ℝ => gaussianPDFReal 0 v x • |x|)
      = fun x => (fun y => (√(2 * Real.pi * v))⁻¹ * (y ^ (1 : ℝ) * Real.exp (-(1 / (2 * v)) * y ^ (2 : ℝ)))) |x| := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, Real.rpow_one, Real.rpow_two, sq_abs]
    rw [show -x ^ 2 / (2 * (v : ℝ)) = -(1 / (2 * v)) * x ^ 2 by ring]; ring
  rw [e, integral_comp_abs (f := fun y => (√(2 * Real.pi * v))⁻¹ * (y ^ (1 : ℝ)
      * Real.exp (-(1 / (2 * v)) * y ^ (2 : ℝ)))), integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by positivity)]
  have h1 : √(2 * Real.pi * v) * √(2 * Real.pi * v) = 2 * Real.pi * v :=
    Real.mul_self_sqrt (by positivity)
  have h2 : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  have hG : (1 / (2 * (v : ℝ))) ^ (-((1 : ℝ) + 1) / 2) = 2 * v := by
    rw [show (-((1 : ℝ) + 1) / 2) = -1 by norm_num, Real.rpow_neg_one]; field_simp
  rw [hG, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  have h3 : ∀ a : ℝ, 0 < a → a * a = 2 * Real.pi * v →
      2 * (a⁻¹ * (2 * v * (1 / 2) * 1)) * (2 * (a⁻¹ * (2 * v * (1 / 2) * 1))) = 2 * v / Real.pi := by
    intro a ha h
    have : 2 * (a⁻¹ * (2 * v * (1 / 2) * 1)) * (2 * (a⁻¹ * (2 * v * (1 / 2) * 1)))
        = 4 * v ^ 2 / (a * a) := by field_simp; norm_num
    rw [this, h]; field_simp; ring
  exact h3 _ h2 h1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **`prop:internal_netting`.** (1) `u0 + w s ~ N(0, σ0² + w² σs²)`; (2) the expected netted fee is
`τ_lin √(2(σ0² + w² σs²)/π)`; (3) it is `C^∞` in `w`; (4) its derivative at `0` is `0`; (5) the entry
deadband half-width is `0`; (6) `p_atom = 0`. -/
theorem internal_netting {u0 s : Ω → ℝ} {σ0 σs : ℝ} (hσ : 0 < σ0)
    (hu : HasLaw u0 (gaussianReal 0 (σ0 ^ 2).toNNReal) μ)
    (hs : HasLaw s (gaussianReal 0 (σs ^ 2).toNNReal) μ) (hind : IndepFun u0 s μ) (τlin : ℝ) :
    (∀ w, μ.map (fun ω => u0 ω + w * s ω) = gaussianReal 0 (σ0 ^ 2 + w ^ 2 * σs ^ 2).toNNReal) ∧
    (∀ w, ∫ ω, τlin * |u0 ω + w * s ω| ∂μ = τlin * √(2 * (σ0 ^ 2 + w ^ 2 * σs ^ 2) / Real.pi)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun w => ∫ ω, τlin * |u0 ω + w * s ω| ∂μ) ∧
    HasDerivAt (fun w => ∫ ω, τlin * |u0 ω + w * s ω| ∂μ) 0 0 ∧
    halfWidth (fun w => ∫ ω, τlin * |u0 ω + w * s ω| ∂μ) = 0 ∧
    pAtom μ u0 = 0 := by
  have h1 : ∀ w, μ.map (fun ω => u0 ω + w * s ω)
      = gaussianReal 0 (σ0 ^ 2 + w ^ 2 * σs ^ 2).toNNReal := by
    intro w
    have hws := gaussianReal_const_mul hs w
    have hI : IndepFun u0 (fun ω => w * s ω) μ := hind.comp measurable_id (measurable_const_mul w)
    have := gaussianReal_add_gaussianReal_of_indepFun hI hu hws
    rw [show (fun ω => u0 ω + w * s ω) = u0 + fun ω => w * s ω from rfl, this]
    congr 1
    · ring
    · rw [Real.toNNReal_add (by positivity) (by positivity)]
      congr 1
      rw [Real.toNNReal_mul (by positivity)]
      congr 1
      ext; simp [Real.coe_toNNReal _ (sq_nonneg w)]
  have h2 : ∀ w, ∫ ω, τlin * |u0 ω + w * s ω| ∂μ
      = τlin * √(2 * (σ0 ^ 2 + w ^ 2 * σs ^ 2) / Real.pi) := by
    intro w
    rw [integral_const_mul]
    have hm : AEMeasurable (fun ω => u0 ω + w * s ω) μ :=
      hu.aemeasurable.add (hs.aemeasurable.const_mul w)
    have := integral_map hm (f := fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
    rw [← this, h1, integral_abs_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  have e : (fun w => ∫ ω, τlin * |u0 ω + w * s ω| ∂μ)
      = fun w => τlin * √(2 * (σ0 ^ 2 + w ^ 2 * σs ^ 2) / Real.pi) := funext h2
  have hpos : ∀ w : ℝ, 2 * (σ0 ^ 2 + w ^ 2 * σs ^ 2) / Real.pi ≠ 0 := fun w => by positivity
  have h4 : HasDerivAt (fun w => ∫ ω, τlin * |u0 ω + w * s ω| ∂μ) 0 0 := by
    rw [e]
    have h5 : HasDerivAt (fun w : ℝ => 2 * (σ0 ^ 2 + w ^ 2 * σs ^ 2) / Real.pi) 0 0 := by
      have := ((((hasDerivAt_pow 2 (0 : ℝ)).mul_const (σs ^ 2)).const_add (σ0 ^ 2)).const_mul
        2).div_const Real.pi
      simpa using this
    simpa using (h5.sqrt (hpos 0)).const_mul τlin
  refine ⟨h1, h2, ?_, h4, ?_, ?_⟩
  · rw [e]
    refine contDiff_const.mul (ContDiff.sqrt ?_ hpos)
    fun_prop
  · rw [halfWidth_of _ 0 0 h4.hasDerivWithinAt h4.hasDerivWithinAt]; simp
  · have hne : (σ0 ^ 2).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
    haveI := noAtoms_gaussianReal (μ := 0) hne
    have h6 : μ.map u0 {0} = 0 := by rw [hu.map_eq]; exact measure_singleton 0
    rw [Measure.map_apply_of_aemeasurable hu.aemeasurable (measurableSet_singleton 0)] at h6
    unfold pAtom
    rw [show {ω | u0 ω = 0} = u0 ⁻¹' {0} from rfl, h6]; simp

end V77Gaussian
