import Mathlib
import PublicationRevision46

/-!
# Paper 1, Revision 94d1: the modulus over signed measures and its dual criterion (definitions and first facts)

Supplement Section S17 (`sec:exactrate`). `b` is the memory bound `r̄`.

* `moment χ t = ∫ r^t dχ`, `cauchyT χ z = ∫ (z - r)⁻¹ dχ` for a finite signed measure `χ` on `[0, b]` (Mathlib's
  `SignedMeasure` and vector-measure integral; `|χ|` is `χ.variation univ`).
* `Admissible δ B χ`: `|χ| ≤ B` and `‖k(χ)‖₂ ≤ δ`. `modulus b z δ B` is the printed `ω_z(δ, B)`.
* `L2R`, `L2C`: real and complex `ℓ²`. `pser c w = ∑ c_t w^t`; `gapR`, `gapC` are `sup_{[0,b]} |1/(z - r) - p_c(r)|`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Paper1Revision94D

variable {b : ℝ}

/-- The moments `k_t(χ) = ∫ r^t dχ` of a finite signed measure on `[0, b]`. -/
noncomputable def moment (χ : SignedMeasure (Icc (0:ℝ) b)) (t : ℕ) : ℝ := ∫ᵛ r, (r : ℝ) ^ t ∂<•χ

/-- The Cauchy transform `G_χ(z) = ∫ (z - r)⁻¹ dχ` of a finite signed measure on `[0, b]`. -/
noncomputable def cauchyT (χ : SignedMeasure (Icc (0:ℝ) b)) (z : ℂ) : ℂ :=
  ∫ᵛ r, (z - ((r : ℝ) : ℂ))⁻¹ ∂<•χ

/-- The signed measures over which the modulus is taken: `|χ| ≤ B` and `‖k(χ)‖₂ ≤ δ`. -/
def Admissible (δ B : ℝ) (χ : SignedMeasure (Icc (0:ℝ) b)) : Prop :=
  χ.variation univ ≤ ENNReal.ofReal B ∧ Summable (fun t => moment χ t ^ 2) ∧
    Real.sqrt (∑' t, moment χ t ^ 2) ≤ δ

/-- The modulus `ω_z(δ, B) = sup {|G_χ(z)| : |χ| ≤ B, ‖k(χ)‖₂ ≤ δ}` over finite signed measures on `[0, b]`. -/
noncomputable def modulus (b : ℝ) (z : ℂ) (δ B : ℝ) : ℝ :=
  sSup {x | ∃ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ ∧ x = ‖cauchyT χ z‖}

instance (χ : SignedMeasure (Icc (0:ℝ) b)) : IsFiniteMeasure χ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance

theorem vint_eq {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : SignedMeasure X) {f : X → E} (hf : Integrable f χ.variation) :
    Integrable f χ.toJordanDecomposition.posPart ∧ Integrable f χ.toJordanDecomposition.negPart ∧
    ∫ᵛ x, f x ∂<•χ = (∫ x, f x ∂χ.toJordanDecomposition.posPart) -
      ∫ x, f x ∂χ.toJordanDecomposition.negPart := by
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation] at hf
  have h1 := hf.left_of_add_measure
  have h2 := hf.right_of_add_measure
  refine ⟨h1, h2, ?_⟩
  conv_lhs => rw [← χ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]; exact h1
  · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]; exact h2

theorem norm_vint_le {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : SignedMeasure X) [IsFiniteMeasure χ.variation] {f : X → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C) : ‖∫ᵛ x, f x ∂<•χ‖ ≤ C * χ.variation.real univ := by
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := χ)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (Eventually.of_forall h)).trans ?_
  have : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.opNorm_lsmul_le
  have h0 : 0 ≤ χ.variation.real univ := measureReal_nonneg
  have h1 : C * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip‖ ≤ C * 1 := by gcongr
  nlinarith

theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (Icc (0:ℝ) b)) [IsFiniteMeasure μ] {f : Icc (0:ℝ) b → E} (hf : Continuous f) :
    Integrable f μ := by
  rw [← integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

theorem variation_real_le {χ : SignedMeasure (Icc (0:ℝ) b)} {B : ℝ} (hB : 0 ≤ B)
    (h : χ.variation univ ≤ ENNReal.ofReal B) : χ.variation.real univ ≤ B :=
  ENNReal.toReal_le_of_le_ofReal hB h

theorem abs_moment_le (χ : SignedMeasure (Icc (0:ℝ) b)) (t : ℕ) (hb : 0 ≤ b) :
    |moment χ t| ≤ b ^ t * χ.variation.real univ :=
  norm_vint_le χ (C := b ^ t) (by positivity) fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg r.2.1 t)]
    exact pow_le_pow_left₀ r.2.1 r.2.2 t

/-- Since `b < 1`, the moment sequence is always square summable. -/
theorem summable_moment_sq (hb : 0 ≤ b) (hb1 : b < 1) (χ : SignedMeasure (Icc (0:ℝ) b)) :
    Summable fun t => moment χ t ^ 2 := by
  have hs : Summable fun t : ℕ => (b ^ 2) ^ t * (χ.variation.real univ) ^ 2 :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_right _
  refine hs.of_nonneg_of_le (fun t => sq_nonneg _) fun t => ?_
  rw [← pow_mul, mul_comm 2 t, pow_mul, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_moment_le χ t hb) 2

/-! ## The points of the slit disk -/

theorem sub_ne_zero_of_slit {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) (r : Icc (0:ℝ) b) :
    z - ((r : ℝ) : ℂ) ≠ 0 := by
  intro h
  apply hz
  rw [sub_eq_zero.1 h]
  exact ⟨Complex.ofReal_im _, r.2.1, r.2.2⟩

theorem continuous_cauchyKernel {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) :
    Continuous fun r : Icc (0:ℝ) b => (z - ((r : ℝ) : ℂ))⁻¹ :=
  Continuous.inv₀ (by fun_prop) (sub_ne_zero_of_slit hz)

theorem exists_kernel_bound {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Icc (0:ℝ) b, ‖(z - ((r : ℝ) : ℂ))⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_cauchyKernel hz).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun r => (hC r (mem_univ _)).trans (le_max_left _ _)⟩

theorem bddAbove_modulus {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) (δ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    BddAbove {x | ∃ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ ∧ x = ‖cauchyT χ z‖} := by
  obtain ⟨C, hC, h⟩ := exists_kernel_bound hz
  refine ⟨C * B, ?_⟩
  rintro _ ⟨χ, hχ, rfl⟩
  exact (norm_vint_le χ hC h).trans (by gcongr; exact variation_real_le hB hχ.1)

theorem le_modulus {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) {δ B : ℝ} (hB : 0 ≤ B)
    {χ : SignedMeasure (Icc (0:ℝ) b)} (hχ : Admissible δ B χ) : ‖cauchyT χ z‖ ≤ modulus b z δ B :=
  le_csSup (bddAbove_modulus hz δ hB) ⟨χ, hχ, rfl⟩

theorem moment_zero_measure (t : ℕ) : moment (0 : SignedMeasure (Icc (0:ℝ) b)) t = 0 := by simp [moment]

theorem admissible_zero {δ : ℝ} (hδ : 0 ≤ δ) (B : ℝ) : Admissible δ B (0 : SignedMeasure (Icc (0:ℝ) b)) := by
  refine ⟨by simp, ?_, ?_⟩ <;> simp [moment_zero_measure, hδ]

theorem modulus_le {z : ℂ} {δ B M : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ → ‖cauchyT χ z‖ ≤ M) : modulus b z δ B ≤ M := by
  refine csSup_le ⟨_, 0, admissible_zero hδ B, rfl⟩ ?_
  rintro _ ⟨χ, hχ, rfl⟩
  exact h χ hχ

/-! ## The criterion -/

/-- `ℓ²` sequences of real numbers. -/
noncomputable abbrev L2R := lp (fun _ : ℕ => ℝ) 2

/-- `ℓ²` sequences of complex numbers. -/
noncomputable abbrev L2C := lp (fun _ : ℕ => ℂ) 2

/-- The power series `p_c(w) = ∑ c_t w^t`. -/
noncomputable def pser (c : ℕ → ℂ) (w : ℂ) : ℂ := ∑' t, c t * w ^ t

/-- `sup_{r ∈ [0, b]} |1/(z - r) - p_c(r)|` for complex coefficients. -/
noncomputable def gapC (b : ℝ) (z : ℂ) (c : ℕ → ℂ) : ℝ :=
  ⨆ r : Icc (0:ℝ) b, ‖1 / (z - ((r : ℝ) : ℂ)) - pser c ((r : ℝ) : ℂ)‖

/-- `sup_{r ∈ [0, b]} |1/(z - r) - ∑ c_t r^t|` for real `z` and real coefficients. -/
noncomputable def gapR (b z : ℝ) (c : ℕ → ℝ) : ℝ :=
  ⨆ r : Icc (0:ℝ) b, |1 / (z - r) - ∑' t, c t * (r : ℝ) ^ t|

theorem summable_coef (hb : 0 ≤ b) (hb1 : b < 1) (c : L2C) : Summable fun t : ℕ => ‖c‖ * b ^ t :=
  (summable_geometric_of_lt_one hb hb1).mul_left _

theorem norm_coef_le (c : L2C) (r : Icc (0:ℝ) b) (t : ℕ) : ‖c t * (((r : ℝ) : ℂ)) ^ t‖ ≤ ‖c‖ * b ^ t := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.2.1]
  exact mul_le_mul (lp.norm_apply_le_norm two_ne_zero c t) (pow_le_pow_left₀ r.2.1 r.2.2 t)
    (pow_nonneg r.2.1 t) (norm_nonneg _)

theorem hasSum_pser (hb : 0 ≤ b) (hb1 : b < 1) (c : L2C) (r : Icc (0:ℝ) b) :
    HasSum (fun t => c t * (((r : ℝ) : ℂ)) ^ t) (pser c ((r : ℝ) : ℂ)) :=
  (Summable.of_norm_bounded (summable_coef hb hb1 c) (norm_coef_le c r)).hasSum

theorem continuous_pser (hb : 0 ≤ b) (hb1 : b < 1) (c : L2C) :
    Continuous fun r : Icc (0:ℝ) b => pser c ((r : ℝ) : ℂ) :=
  continuous_tsum (fun t => by fun_prop) (summable_coef hb hb1 c) fun t r => norm_coef_le c r t

theorem bddAbove_gapC (hb : 0 ≤ b) (hb1 : b < 1) {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) (c : L2C) :
    BddAbove (range fun r : Icc (0:ℝ) b => ‖1 / (z - ((r : ℝ) : ℂ)) - pser c ((r : ℝ) : ℂ)‖) := by
  simp_rw [one_div]
  exact (isCompact_range ((continuous_cauchyKernel hz).sub (continuous_pser hb hb1 c)).norm).bddAbove

theorem gapC_nonneg (b : ℝ) (z : ℂ) (c : ℕ → ℂ) : 0 ≤ gapC b z c := Real.iSup_nonneg fun _ => norm_nonneg _

/-- The pairing of `χ` with a power series: `∫ p_c dχ = ∑ c_t k_t(χ)`. -/
theorem hasSum_pairing (hb : 0 ≤ b) (hb1 : b < 1) (c : L2C) (χ : SignedMeasure (Icc (0:ℝ) b)) :
    HasSum (fun t => c t * (moment χ t : ℂ)) (∫ᵛ r, pser c (((r : Icc (0:ℝ) b) : ℝ) : ℂ) ∂<•χ) := by
  have hmeas : ∀ t : ℕ, AEStronglyMeasurable
      (fun r : Icc (0:ℝ) b => (c t : ℂ) * (((r : ℝ) : ℂ)) ^ t) χ.variation :=
    fun t => Continuous.aestronglyMeasurable (by fun_prop)
  have h : HasSum (fun t => ∫ᵛ r, (c t : ℂ) * (((r : Icc (0:ℝ) b) : ℝ) : ℂ) ^ t ∂<•χ)
      (∫ᵛ r, pser c (((r : Icc (0:ℝ) b) : ℝ) : ℂ) ∂<•χ) :=
    VectorMeasure.hasSum_integral_of_dominated_convergence (fun t _ => ‖c‖ * b ^ t) hmeas
      (fun t => Eventually.of_forall fun r => norm_coef_le c r t)
      (Eventually.of_forall fun _ => summable_coef hb hb1 c) (integrable_const _)
      (Eventually.of_forall fun r => hasSum_pser hb hb1 c r)
  convert h using 2 with t
  have hc : Continuous fun r : Icc (0:ℝ) b => c t * (((r : ℝ) : ℂ)) ^ t := by fun_prop
  have hr : Continuous fun r : Icc (0:ℝ) b => (r : ℝ) ^ t := by fun_prop
  rw [(vint_eq χ (integrable_of_continuous _ hc)).2.2, moment,
    (vint_eq χ (integrable_of_continuous _ hr)).2.2, integral_const_mul, integral_const_mul]
  push_cast
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal]
  ring

end Paper1Revision94D
