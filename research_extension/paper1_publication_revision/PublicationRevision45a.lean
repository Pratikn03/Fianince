import PublicationRevision39g

/-!
# Revision 45a: the Chernoff bound for the likelihood-ratio test

This is the Chernoff file of the W4 plan (drafted as `PublicationRevision39h.lean`, which does not compile
against the current Mathlib pin); the statements are unchanged, the proofs are repaired, and everything lives in
the namespace `Paper1Revision45`.

For the stationary Gaussian records `P₀⁽ⁿ⁾ = N(0, S_n)`, `P₁⁽ⁿ⁾ = N(0, T_n)`
and the likelihood-ratio test with threshold zero (accept `P₁` when the
log-likelihood ratio is nonnegative):

* (finite `n`, exact) for every `λ ∈ (0,1)` both error probabilities are at
  most `exp(B_n(λ))`, with
  `B_n(λ) = ½[λ log det S_n + (1-λ) log det T_n - log det(λ S_n + (1-λ) T_n)]`;
* (rate) for continuous even symbols in a positive band,
  `B_n(λ)/n → -c(λ)`, `c(λ) = ½ ∫ [log(λ a₀ + (1-λ) a₁) - λ log a₀ - (1-λ) log a₁]`,
  so both errors are eventually at most `exp(-n(c(λ) - ε))`, and hence at
  most `exp(-n(C - ε))` for the Chernoff rate `C = sup_λ c(λ)`;
* (order) `I / (2 B (B+1)²) ≤ c(½) ≤ C ≤ I` with `B = M/m`, so the Chernoff
  rate has the same order as the Whittle divergence rate `I`.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision45

open Paper1Revision39

section FiniteChernoff

/-- The finite-record Chernoff exponent bound `B_n(λ)`. -/
noncomputable def chernoffLog {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : ℝ :=
  (l * Real.log S.det + (1 - l) * Real.log T.det - Real.log (l • S + (1 - l) • T).det) / 2

/-- The tilted statistic is the likelihood ratio of an intermediate Gaussian. -/
private theorem llr_tilt {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hT : T.PosDef)
    (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.PosDef ∧
      ∀ y, llrStat S R y = l * llrStat S T y - chernoffLog S T l := by
  have hdS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hdT : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  let Q : Matrix (Fin n) (Fin n) ℝ := (1 - l) • S⁻¹ + l • T⁻¹
  let W : Matrix (Fin n) (Fin n) ℝ := l • S + (1 - l) • T
  have hQ : Q.PosDef := (hS.inv.smul (sub_pos.mpr hl1)).add (hT.inv.smul hl0)
  have hW : W.PosDef := (hS.smul hl0).add (hT.smul (sub_pos.mpr hl1))
  have hdQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hfac : Q = S⁻¹ * W * T⁻¹ := by
    simp only [Q, W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.nonsing_inv_mul _ hdS, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdT, Matrix.mul_one, add_comm]
  have hdetQ : Q.det = W.det / (S.det * T.det) := by
    have h1 := Matrix.det_nonsing_inv_mul_det S hdS
    have h2 := Matrix.det_nonsing_inv_mul_det T hdT
    rw [hfac, Matrix.det_mul, Matrix.det_mul, eq_div_iff (mul_pos hS.det_pos hT.det_pos).ne']
    calc S⁻¹.det * W.det * T⁻¹.det * (S.det * T.det)
        = (S⁻¹.det * S.det) * (T⁻¹.det * T.det) * W.det := by ring
      _ = W.det := by rw [h1, h2, one_mul, one_mul]
  have hdetR : Q⁻¹.det = Q.det⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det Q hdQ)
  have hRinv : Q⁻¹⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q hdQ
  refine ⟨Q⁻¹, hQ.inv, fun y => ?_⟩
  have hlogR : Real.log Q⁻¹.det = Real.log S.det + Real.log T.det - Real.log W.det := by
    rw [hdetR, Real.log_inv, hdetQ, Real.log_div hW.det_pos.ne'
      (mul_pos hS.det_pos hT.det_pos).ne', Real.log_mul hS.det_pos.ne' hT.det_pos.ne']
    ring
  have hdiff : (1 / 2 : ℝ) • (S⁻¹ - Q) = l • ((1 / 2 : ℝ) • (S⁻¹ - T⁻¹)) := by
    simp only [Q]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  simp only [llrStat, chernoffLog]
  rw [hRinv, hdiff, hlogR, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **Chernoff bound, finite records.** For every `λ ∈ (0,1)` both error
probabilities of the zero-threshold likelihood-ratio test are at most
`exp(B_n(λ))`. -/
theorem gaussian_chernoff_bound (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real {y | 0 ≤ llrStat S T y} ≤
        Real.exp (chernoffLog S T l) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real {y | llrStat S T y < 0} ≤
        Real.exp (chernoffLog S T l) := by
  obtain ⟨R, hR, htilt⟩ := llr_tilt S T hS hT l hl0 hl1
  set B := chernoffLog S T l
  set P0 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hc := llrStat_continuous S T
  have hcR := llrStat_continuous S R
  have hE0 : MeasurableSet {y | 0 ≤ llrStat S T y} := measurableSet_le measurable_const hc.measurable
  have hE1 : MeasurableSet {y | llrStat S T y < 0} := measurableSet_lt hc.measurable measurable_const
  have hmR : Measurable fun y => ENNReal.ofReal (Real.exp (llrStat S R y)) := by fun_prop
  have hRd := gaussian_record_density n S R hS hR
  have hmass (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E) :
      ∫⁻ y in E, ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (llrStat S R y)) ∂P0 ≤
        ENNReal.ofReal (Real.exp B) := by
    rw [lintegral_const_mul _ hmR, ← withDensity_apply _ hE, ← hRd]
    exact mul_le_of_le_one_right' prob_le_one
  have hfin : ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
      (E : Set (EuclideanSpace ℝ (Fin n))), μ E ≤ ENNReal.ofReal (Real.exp B) →
      μ.real E ≤ Real.exp B := by
    intro μ _ E h
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  constructor
  · apply hfin
    calc P0 {y | 0 ≤ llrStat S T y} = ∫⁻ _ in {y | 0 ≤ llrStat S T y}, 1 ∂P0 := by simp
      _ ≤ ∫⁻ y in {y | 0 ≤ llrStat S T y},
            ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (llrStat S R y)) ∂P0 := by
          apply setLIntegral_mono (by fun_prop)
          intro y hy
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.one_le_exp_iff, htilt y]
          have h2 : 0 ≤ llrStat S T y := hy
          nlinarith
      _ ≤ _ := hmass _ hE0
  · apply hfin
    rw [gaussian_record_density n S T hS hT, withDensity_apply _ hE1]
    calc ∫⁻ y in {y | llrStat S T y < 0}, ENNReal.ofReal (Real.exp (llrStat S T y)) ∂P0
        ≤ ∫⁻ y in {y | llrStat S T y < 0},
            ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (llrStat S R y)) ∂P0 := by
          apply setLIntegral_mono (by fun_prop)
          intro y hy
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.exp_le_exp, htilt y]
          have h2 : llrStat S T y < 0 := hy
          nlinarith
      _ ≤ _ := hmass _ hE1

end FiniteChernoff

section ChernoffRate

variable {T : ℝ} [Fact (0 < T)]

/-- The asymptotic Chernoff exponent at tilt `λ`. -/
noncomputable def chernoffExponent (a₀ a₁ : C(AddCircle T, ℝ)) (l : ℝ) : ℝ :=
  (1 / 2) * ∫ x, (Real.log (l * a₀ x + (1 - l) * a₁ x) - l * Real.log (a₀ x) -
    (1 - l) * Real.log (a₁ x)) ∂AddCircle.haarAddCircle

private theorem cont_int' {f : AddCircle T → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem symbolCoeff_lincomb (a b : C(AddCircle T, ℝ)) (r t : ℝ) (k : ℤ) :
    symbolCoeff (r • a + t • b) k = r * symbolCoeff a k + t * symbolCoeff b k := by
  have hia : Integrable (fun x => fourier (-k) x * toComplexMap a x) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun x => fourier (-k) x * toComplexMap a x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hib : Integrable (fun x => fourier (-k) x * toComplexMap b x) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun x => fourier (-k) x * toComplexMap b x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : cCoeff (toComplexMap (r • a + t • b)) k =
      (r : ℂ) * cCoeff (toComplexMap a) k + (t : ℂ) * cCoeff (toComplexMap b) k := by
    unfold cCoeff
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hia.const_mul _) (hib.const_mul _)]
    congr 1
    funext x
    simp only [toComplexMap_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  simp only [symbolCoeff, h, Complex.add_re, Complex.re_ofReal_mul]

theorem toeplitzSection_lincomb (n : ℕ) (a b : C(AddCircle T, ℝ)) (r t : ℝ) :
    toeplitzSection n (r • a + t • b) = r • toeplitzSection n a + t • toeplitzSection n b := by
  ext i j
  simp [toeplitzSection, Paper1Revision27.covarianceSection, symbolCoeff_lincomb]

/-- The normalized finite Chernoff bound converges to minus the Chernoff exponent. -/
theorem chernoffLog_limit (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M)
    (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    Tendsto (fun n : ℕ => chernoffLog (toeplitzSection n a₀) (toeplitzSection n a₁) l / (n : ℝ))
      atTop (𝓝 (-chernoffExponent a₀ a₁ l)) := by
  let al : C(AddCircle T, ℝ) := l • a₀ + (1 - l) • a₁
  have hl1' : 0 < 1 - l := sub_pos.mpr hl1
  have hbl : ∀ x, al x ∈ Icc m M := by
    intro x
    simp only [al, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [(hb₀ x).1, (hb₁ x).1]
    · nlinarith [(hb₀ x).2, (hb₁ x).2]
  have hel : ∀ x, al (-x) = al x := by
    intro x
    simp [al, h₀ x, h₁ x]
  have hL0 := continuous_logdet_limit a₀ h₀ hm hb₀
  have hL1 := continuous_logdet_limit a₁ h₁ hm hb₁
  have hLl := continuous_logdet_limit al hel hm hbl
  have hlim := (((hL0.const_mul l).add (hL1.const_mul (1 - l))).sub hLl).div_const 2
  have hp₀ : ∀ x, 0 < a₀ x := fun x => hm.trans_le (hb₀ x).1
  have hp₁ : ∀ x, 0 < a₁ x := fun x => hm.trans_le (hb₁ x).1
  have hpl : ∀ x, 0 < al x := fun x => hm.trans_le (hbl x).1
  have hc0 : Continuous fun x => Real.log (a₀ x) := a₀.continuous.log (fun x => (hp₀ x).ne')
  have hc1 : Continuous fun x => Real.log (a₁ x) := a₁.continuous.log (fun x => (hp₁ x).ne')
  have hcl : Continuous fun x => Real.log (al x) := al.continuous.log (fun x => (hpl x).ne')
  have hval : -chernoffExponent a₀ a₁ l =
      (l * (∫ x, Real.log (a₀ x) ∂AddCircle.haarAddCircle) +
        (1 - l) * (∫ x, Real.log (a₁ x) ∂AddCircle.haarAddCircle) -
        ∫ x, Real.log (al x) ∂AddCircle.haarAddCircle) / 2 := by
    have i1 : Integrable (fun x => Real.log (al x) - l * Real.log (a₀ x)) AddCircle.haarAddCircle :=
      cont_int' (hcl.sub (continuous_const.mul hc0))
    have i2 : Integrable (fun x => (1 - l) * Real.log (a₁ x)) AddCircle.haarAddCircle :=
      cont_int' (continuous_const.mul hc1)
    have i3 : Integrable (fun x => l * Real.log (a₀ x)) AddCircle.haarAddCircle :=
      cont_int' (continuous_const.mul hc0)
    have e : (fun x => Real.log (l * a₀ x + (1 - l) * a₁ x) - l * Real.log (a₀ x) -
        (1 - l) * Real.log (a₁ x)) =
        fun x => (Real.log (al x) - l * Real.log (a₀ x)) - (1 - l) * Real.log (a₁ x) := rfl
    rw [chernoffExponent, e, integral_sub i1 i2, integral_sub (cont_int' hcl) i3,
      integral_const_mul, integral_const_mul]
    ring
  rw [hval]
  refine hlim.congr (fun n => ?_)
  simp only [chernoffLog, ← toeplitzSection_lincomb n a₀ a₁ l (1 - l)]
  ring

/-- Pointwise comparison of the Bhattacharyya integrand with the Whittle integrand. -/
theorem bhattacharyya_integrand_lower (v B : ℝ) (hB : 1 ≤ B) (hv : B⁻¹ ≤ v) (hvB : v ≤ B) :
    (v - 1 - Real.log v) / (2 * B * (B + 1)^2) ≤ Real.log ((1 + v) / 2) - Real.log v / 2 := by
  have hB0 : 0 < B := by linarith
  have hv0 : 0 < v := (inv_pos.mpr hB0).trans_le hv
  have h1 : v - 1 - Real.log v ≤ (v - 1)^2 / B⁻¹ :=
    Paper1Revision30.gaussian_log_contrast_quadratic v B⁻¹ (inv_pos.mpr hB0) hv
  rw [div_inv_eq_mul] at h1
  have hy : 0 < 4 * v / (1 + v)^2 := by positivity
  have h2 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hv0.ne',
    Real.log_pow, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at h2
  have h3 : Real.log ((1 + v) / 2) = Real.log (1 + v) - Real.log 2 :=
    Real.log_div (by positivity) (by norm_num)
  have h4 : 1 - 2 ^ 2 * v / (1 + v)^2 = (v - 1)^2 / (1 + v)^2 := by
    field_simp
    ring
  have h5 : (v - 1)^2 / (B + 1)^2 ≤ (v - 1)^2 / (1 + v)^2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have h6 : (v - 1 - Real.log v) / (2 * B * (B + 1)^2) ≤ (v - 1)^2 / (2 * (B + 1)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : 0 ≤ 2 * (B + 1)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hp]
  have h7 : (v - 1)^2 / (2 * (B + 1)^2) = (v - 1)^2 / (B + 1)^2 / 2 := by
    field_simp
  rw [h3]
  push_cast at h2
  linarith

/-- The Chernoff exponent is dominated by the Whittle rate. -/
theorem chernoffExponent_le (a₀ a₁ : C(AddCircle T, ℝ))
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M)
    (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    chernoffExponent a₀ a₁ l ≤ (1 - l) * ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 -
      Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle) := by
  have hp₀ : ∀ x, 0 < a₀ x := fun x => hm.trans_le (hb₀ x).1
  have hp₁ : ∀ x, 0 < a₁ x := fun x => hm.trans_le (hb₁ x).1
  have hl1' : 0 < 1 - l := sub_pos.mpr hl1
  have hpl : ∀ x, 0 < l * a₀ x + (1 - l) * a₁ x := fun x =>
    add_pos (mul_pos hl0 (hp₀ x)) (mul_pos hl1' (hp₁ x))
  have hc0 : Continuous fun x => Real.log (a₀ x) := a₀.continuous.log (fun x => (hp₀ x).ne')
  have hc1 : Continuous fun x => Real.log (a₁ x) := a₁.continuous.log (fun x => (hp₁ x).ne')
  have hcl : Continuous fun x => Real.log (l * a₀ x + (1 - l) * a₁ x) :=
    ((continuous_const.mul a₀.continuous).add (continuous_const.mul a₁.continuous)).log
      (fun x => (hpl x).ne')
  have hdiv : Continuous fun x => a₁ x / a₀ x :=
    a₁.continuous.div a₀.continuous (fun x => (hp₀ x).ne')
  have hlogdiv : Continuous fun x => Real.log (a₁ x / a₀ x) :=
    hdiv.log (fun x => (div_pos (hp₁ x) (hp₀ x)).ne')
  have pw : ∀ x, Real.log (l * a₀ x + (1 - l) * a₁ x) - l * Real.log (a₀ x) -
      (1 - l) * Real.log (a₁ x) ≤ (1 - l) * (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) := by
    intro x
    have hρ : 0 < a₁ x / a₀ x := div_pos (hp₁ x) (hp₀ x)
    have hcanc : a₀ x * (a₁ x / a₀ x) = a₁ x := by
      have := (hp₀ x).ne'
      field_simp
    have hfac : l * a₀ x + (1 - l) * a₁ x = a₀ x * (l + (1 - l) * (a₁ x / a₀ x)) := by
      linear_combination (-(1 - l)) * hcanc
    have hpos : 0 < l + (1 - l) * (a₁ x / a₀ x) := add_pos hl0 (mul_pos hl1' hρ)
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : Real.log (a₁ x) = Real.log (a₀ x) + Real.log (a₁ x / a₀ x) := by
      rw [Real.log_div (hp₁ x).ne' (hp₀ x).ne']
      ring
    rw [hfac, Real.log_mul (hp₀ x).ne' hpos.ne', h2]
    nlinarith [h1]
  have key : ∫ x, (Real.log (l * a₀ x + (1 - l) * a₁ x) - l * Real.log (a₀ x) -
      (1 - l) * Real.log (a₁ x)) ∂AddCircle.haarAddCircle ≤
      ∫ x, (1 - l) * (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle :=
    integral_mono (cont_int' ((hcl.sub (continuous_const.mul hc0)).sub
      (continuous_const.mul hc1)))
      (cont_int' (continuous_const.mul ((hdiv.sub continuous_const).sub hlogdiv))) pw
  rw [integral_const_mul] at key
  rw [chernoffExponent]
  linarith

/-- The Bhattacharyya exponent `c(½)` is at least a fixed fraction of the Whittle rate. -/
theorem chernoffExponent_half_ge (a₀ a₁ : C(AddCircle T, ℝ))
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle) /
      (2 * (M / m) * (M / m + 1)^2) ≤ chernoffExponent a₀ a₁ (1 / 2) := by
  have hp₀ : ∀ x, 0 < a₀ x := fun x => hm.trans_le (hb₀ x).1
  have hp₁ : ∀ x, 0 < a₁ x := fun x => hm.trans_le (hb₁ x).1
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  have hB : 1 ≤ M / m := by rw [le_div_iff₀ hm]; linarith [(hb₀ 0).1, (hb₀ 0).2]
  have hc0 : Continuous fun x => Real.log (a₀ x) := a₀.continuous.log (fun x => (hp₀ x).ne')
  have hc1 : Continuous fun x => Real.log (a₁ x) := a₁.continuous.log (fun x => (hp₁ x).ne')
  have hcl : Continuous fun x => Real.log (1 / 2 * a₀ x + (1 - 1 / 2) * a₁ x) :=
    ((continuous_const.mul a₀.continuous).add (continuous_const.mul a₁.continuous)).log
      (fun x => (by linarith [hp₀ x, hp₁ x] : (0 : ℝ) < 1 / 2 * a₀ x + (1 - 1 / 2) * a₁ x).ne')
  have hdiv : Continuous fun x => a₁ x / a₀ x :=
    a₁.continuous.div a₀.continuous (fun x => (hp₀ x).ne')
  have hlogdiv : Continuous fun x => Real.log (a₁ x / a₀ x) :=
    hdiv.log (fun x => (div_pos (hp₁ x) (hp₀ x)).ne')
  have pw : ∀ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) / (2 * (M / m) * (M / m + 1)^2) ≤
      Real.log (1 / 2 * a₀ x + (1 - 1 / 2) * a₁ x) - 1 / 2 * Real.log (a₀ x) -
        (1 - 1 / 2) * Real.log (a₁ x) := by
    intro x
    have hρ : 0 < a₁ x / a₀ x := div_pos (hp₁ x) (hp₀ x)
    have hlo : (M / m)⁻¹ ≤ a₁ x / a₀ x := by
      rw [inv_div, div_le_div_iff₀ hM (hp₀ x)]
      nlinarith [(hb₁ x).1, (hb₀ x).2]
    have hhi : a₁ x / a₀ x ≤ M / m := by
      rw [div_le_div_iff₀ (hp₀ x) hm]
      nlinarith [(hb₁ x).2, (hb₀ x).1]
    have h := bhattacharyya_integrand_lower (a₁ x / a₀ x) (M / m) hB hlo hhi
    have hcanc : a₀ x * (a₁ x / a₀ x) = a₁ x := by
      have := (hp₀ x).ne'
      field_simp
    have hfac : 1 / 2 * a₀ x + (1 - 1 / 2) * a₁ x = a₀ x * ((1 + a₁ x / a₀ x) / 2) := by
      linear_combination (-(1 / 2 : ℝ)) * hcanc
    have h2 : Real.log (a₁ x) = Real.log (a₀ x) + Real.log (a₁ x / a₀ x) := by
      rw [Real.log_div (hp₁ x).ne' (hp₀ x).ne']
      ring
    rw [hfac, Real.log_mul (hp₀ x).ne' (by linarith : (0 : ℝ) < (1 + a₁ x / a₀ x) / 2).ne', h2]
    linarith
  have key : ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) / (2 * (M / m) * (M / m + 1)^2)
      ∂AddCircle.haarAddCircle ≤ ∫ x, (Real.log (1 / 2 * a₀ x + (1 - 1 / 2) * a₁ x) -
        1 / 2 * Real.log (a₀ x) - (1 - 1 / 2) * Real.log (a₁ x)) ∂AddCircle.haarAddCircle :=
    integral_mono (cont_int' (((hdiv.sub continuous_const).sub hlogdiv).div_const
    (2 * (M / m) * (M / m + 1)^2)))
    (cont_int' ((hcl.sub (continuous_const.mul hc0)).sub (continuous_const.mul hc1))) pw
  rw [integral_div] at key
  rw [chernoffExponent]
  have e : (1 / 2 * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle) /
      (2 * (M / m) * (M / m + 1)^2) = 1 / 2 * ((∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x))
        ∂AddCircle.haarAddCircle) / (2 * (M / m) * (M / m + 1)^2)) := by ring
  rw [e]
  linarith

/-- **Chernoff bound for continuous symbols** (the setting of Theorem 6.1 and
`prop:passive`). For every tilt `λ ∈ (0,1)` and `ε > 0`, eventually both error
probabilities of the zero-threshold likelihood-ratio test are at most
`exp(-n (c(λ) - ε))`; and `I/(2B(B+1)²) ≤ c(½)`, `c(λ) ≤ (1-λ) I ≤ I`, so the
Chernoff rate `sup_λ c(λ)` is of the same order as the divergence rate `I`. -/
theorem continuous_symbol_chernoff (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let I := (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle
    (∀ l, 0 < l → l < 1 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
          {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ≤
        Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε))) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real
          {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} ≤
        Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε)))) ∧
    (∀ l, 0 < l → l < 1 → chernoffExponent a₀ a₁ l ≤ (1 - l) * I) ∧
    I / (2 * (M / m) * (M / m + 1)^2) ≤ chernoffExponent a₀ a₁ (1 / 2) := by
  intro I
  refine ⟨fun l hl0 hl1 ε hε => ?_, fun l hl0 hl1 => chernoffExponent_le a₀ a₁ hm hb₀ hb₁ l hl0 hl1,
    chernoffExponent_half_ge a₀ a₁ hm hb₀ hb₁⟩
  have hlim := chernoffLog_limit a₀ a₁ h₀ h₁ hm hb₀ hb₁ l hl0 hl1
  have hev := (tendsto_order.1 hlim).2 (-chernoffExponent a₀ a₁ l + ε) (by linarith)
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hB : chernoffLog (toeplitzSection n a₀) (toeplitzSection n a₁) l ≤
      -(n * (chernoffExponent a₀ a₁ l - ε)) := by
    rw [div_lt_iff₀ hn'] at hn
    nlinarith
  have h := gaussian_chernoff_bound n (toeplitzSection n a₀) (toeplitzSection n a₁)
    (toeplitzSection_posDef n a₀ hm hb₀) (toeplitzSection_posDef n a₁ hm hb₁) l hl0 hl1
  exact ⟨h.1.trans (Real.exp_le_exp.mpr hB), h.2.trans (Real.exp_le_exp.mpr hB)⟩

end ChernoffRate

end Paper1Revision45
