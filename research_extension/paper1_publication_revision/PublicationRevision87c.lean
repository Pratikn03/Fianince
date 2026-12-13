import PublicationRevision87b
import PublicationRevision26
import CurrentProofs.Paper1GaussianTriangular

/-!
# Paper 1, Revision 87c: Gaussian records

For the derivations of Online Supplement Section `app:revisiondecision` that concern main Section 7.7.

* Part 1: the risk through an optimal event; tails of a normal law.
* Part 2: the Lebesgue density of Mathlib's `multivariateGaussian m S` for positive definite `S`.
* Part 3: `gaussian_record_risk`, the risk `(1/2) (b₀ Φ(-t) + b₁ Φ(t - d))` of two Gaussian records with a common
  covariance.
* Part 4: `two_scores_risk`, a price score and a report score with correlation `c`.
* Part 5: centered records with two covariances: the affinity and its logarithm, the upper bound on the joint risk,
  and the lower bound on the price-only risk through the divergence.
-/

namespace Paper1Revision87

open MeasureTheory ProbabilityTheory Set Paper1Revision81 Paper1Revision52
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

/-! ## Part 1: the risk through an optimal event -/

/-- Standard normal distribution function. -/
noncomputable def stdCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem stdCdf_eq (x : ℝ) : stdCdf x = (gaussianReal 0 1).real (Iic x) := cdf_eq_real _ _

/-- If `b₀ f₀ ≤ b₁ f₁` on the event `A` and the reverse off it, halting on `A` is optimal and the risk is
`(b₀ P₀(A) + b₁ P₁(Aᶜ)) / 2`. -/
theorem lawRisk_of_event {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} {f : Fin 2 → Ω → ℝ} {P : Fin 2 → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) {A : Set Ω}
    (hA : MeasurableSet A) (hin : ∀ x ∈ A, b0 * f 0 x ≤ b1 * f 1 x) (hout : ∀ x ∉ A, b1 * f 1 x ≤ b0 * f 0 x) :
    lawRisk b0 b1 P = 1 / 2 * (b0 * (P 0).real A + b1 * (P 1).real Aᶜ) := by
  have hr : ∀ (i : Fin 2) (B : Set Ω), MeasurableSet B → (P i).real B = ∫ x, B.indicator (f i) x ∂lam := by
    intro i B hB
    rw [← integral_indicator_one hB, h.integral_eq i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B <;> simp [hx]
  rw [lawRisk_eq h h0 h1, hr 0 A hA, hr 1 _ hA.compl, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((h.integrable 0).indicator hA).const_mul _) (((h.integrable 1).indicator hA.compl).const_mul _)]
  unfold recordRisk
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A
  · simp [hx, hin x hx]
  · simp [hx, hout x hx]

/-- Upper and lower tails of a normal law through the standard normal distribution function. -/
theorem gaussianReal_tails (m : ℝ) {v : ℝ≥0} {s : ℝ} (hs : 0 < s) (hv : (v : ℝ) = s ^ 2) (c : ℝ) :
    (gaussianReal m v).real (Ioi c) = stdCdf ((m - c) / s) ∧
      (gaussianReal m v).real (Iic c) = stdCdf ((c - m) / s) := by
  have e1 : (gaussianReal 0 1).map (fun x => m + s * x) = gaussianReal m v := by
    have a := gaussianReal_map_const_mul (μ := 0) (v := 1) s
    have b := gaussianReal_map_const_add (μ := s * 0) (v := NNReal.mk (s ^ 2) (sq_nonneg s) * 1) m
    rw [← a, Measure.map_map (by fun_prop) (by fun_prop)] at b
    have e : NNReal.mk (s ^ 2) (sq_nonneg s) * 1 = v := by
      ext
      simp [hv]
    rw [e] at b
    simpa [Function.comp_def] using b
  have e2 : (gaussianReal 0 1).map (fun x => m - s * x) = gaussianReal m v := by
    have a := gaussianReal_map_const_mul (μ := 0) (v := 1) (-s)
    have b := gaussianReal_map_const_add (μ := (-s) * 0) (v := NNReal.mk ((-s) ^ 2) (sq_nonneg (-s)) * 1) m
    rw [← a, Measure.map_map (by fun_prop) (by fun_prop)] at b
    have e : NNReal.mk ((-s) ^ 2) (sq_nonneg (-s)) * 1 = v := by
      ext
      simp [hv]
    rw [e] at b
    simpa [Function.comp_def, sub_eq_add_neg] using b
  constructor
  · have : (gaussianReal 0 1).real (Iio ((m - c) / s)) = (gaussianReal 0 1).real (Iic ((m - c) / s)) := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measureReal_congr Iio_ae_eq_Iic
    rw [stdCdf_eq, ← this, ← e2, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio, lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  · rw [stdCdf_eq, ← e1, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hs]
    constructor <;> intro h <;> linarith

/-! ## Part 2: the density of a multivariate Gaussian law -/

section Density

variable {n : ℕ}

/-- Density of the normal law with mean `m` and covariance `S` on `ℝⁿ`. -/
noncomputable def gaussDens (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (√(2 * Real.pi))⁻¹ ^ n * (√S.det)⁻¹ * Real.exp (-((x - m).ofLp ⬝ᵥ S⁻¹ *ᵥ (x - m).ofLp) / 2)

theorem gaussDens_nonneg (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ gaussDens m S x := by
  unfold gaussDens
  positivity

theorem measurable_gaussDens (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (gaussDens m S) := by
  unfold gaussDens
  have h : Continuous fun x : EuclideanSpace ℝ (Fin n) => (x - m).ofLp ⬝ᵥ S⁻¹ *ᵥ (x - m).ofLp := by
    have e : Continuous fun x : EuclideanSpace ℝ (Fin n) => (x - m).ofLp := by fun_prop
    exact Continuous.dotProduct e (Continuous.matrix_mulVec continuous_const e)
  have := h.measurable
  fun_prop

/-- **Gaussian density.** For a positive definite covariance `S`, Mathlib's `multivariateGaussian m S` has the density
`(2π)^(-n/2) (det S)^(-1/2) exp (-(x - m)ᵀ S⁻¹ (x - m) / 2)` with respect to Lebesgue measure. -/
theorem multivariateGaussian_eq_withDensity (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    multivariateGaussian m S = volume.withDensity fun x => ENNReal.ofReal (gaussDens m S x) := by
  set R := CFC.sqrt S with hR
  have hdet : R.det = √S.det := by simpa using hS.posSemidef.det_sqrt
  have hpos : 0 < R.det := by rw [hdet]; exact Real.sqrt_pos.2 hS.det_pos
  have hunit : IsUnit R.det := hpos.ne'.isUnit
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRh : Rᵀ = R := by
    have h : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSinv : S⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  -- the law as an image of independent standard normal coordinates
  set Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z => WithLp.toLp 2 (m.ofLp + R *ᵥ z) with hΦ
  have mΦ : Measurable Φ := by
    have : Continuous Φ := by
      have h1 : Continuous fun z : Fin n → ℝ => m.ofLp + R *ᵥ z :=
        continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)
      exact (PiLp.continuous_toLp 2 _).comp h1
    exact this.measurable
  have e1 : multivariateGaussian m S = (CurrentMM.iidGauss n 1).map Φ := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  -- image of Lebesgue measure
  have e2 : (volume : Measure (Fin n → ℝ)).map Φ = ENNReal.ofReal (R.det)⁻¹ • volume := by
    have k := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin n → ℝ)))
      (f := Matrix.toLin' R) (by rw [LinearMap.det_toLin']; exact hpos.ne')
    rw [LinearMap.det_toLin', abs_of_pos (inv_pos.2 hpos)] at k
    have mA : Measurable (fun z : Fin n → ℝ => m.ofLp + z) := measurable_const_add _
    have mL : Measurable (Matrix.toLin' R) := (Matrix.toLin' R).continuous_of_finiteDimensional.measurable
    have mT : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
    have c : Φ = (WithLp.toLp 2) ∘ (fun z : Fin n → ℝ => m.ofLp + z) ∘ (Matrix.toLin' R) := by
      funext z
      simp [hΦ, Matrix.toLin'_apply]
    rw [c, ← Measure.map_map mT (mA.comp mL), ← Measure.map_map mA mL, k, Measure.map_smul, map_add_left_eq_self,
      Measure.map_smul, (PiLp.volume_preserving_toLp (Fin n)).map_eq]
    · exact mT.aemeasurable
    · exact mA.aemeasurable
  rw [e1, CurrentMM.p1_iidGauss_eq_withDensity n 1 one_ne_zero]
  ext s hs
  have md := (measurable_gaussDens m S).ennreal_ofReal
  have md' : Measurable fun z => ENNReal.ofReal (gaussDens m S (Φ z)) := md.comp mΦ
  rw [Measure.map_apply mΦ hs, withDensity_apply _ (mΦ hs), withDensity_apply _ hs]
  have e3 : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal R.det • (volume : Measure (Fin n → ℝ)).map Φ := by
    rw [e2, smul_smul, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  rw [e3, Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map hs md mΦ, smul_eq_mul,
    ← lintegral_const_mul _ md']
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul hpos.le]
  congr 1
  rw [CurrentMM.p1_iidDens_eq]
  unfold gaussDens
  have q : (Φ z - m).ofLp = R *ᵥ z := by
    simp [hΦ]
  have q2 : (R *ᵥ z) ⬝ᵥ S⁻¹ *ᵥ (R *ᵥ z) = ∑ i, z i ^ 2 := by
    have hinv : R⁻¹ *ᵥ (R *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    have hRi : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRh]
    rw [hSinv, ← Matrix.mulVec_mulVec, hinv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRi, hinv]
    simp [dotProduct, sq]
  rw [q, q2, ← hdet]
  simp only [NNReal.coe_one, mul_one]
  field_simp

/-- The density integrates to one. -/
theorem integral_gaussDens (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (gaussDens m S) ∧ ∫ x, gaussDens m S x = 1 := by
  have h : HasDensities (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun _ => gaussDens m S)
      (fun _ => multivariateGaussian m S) := fun _ =>
    ⟨measurable_gaussDens m S, gaussDens_nonneg m S, multivariateGaussian_eq_withDensity m hS⟩
  exact ⟨h.integrable 0, h.integral_one 0⟩

end Density

/-! ## Part 3: two Gaussian records with a common covariance -/

section CommonCovariance

variable {n : ℕ}

/-- `uᵀ S⁻¹ u`, the squared Mahalanobis length. -/
noncomputable def mahaSq (S : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u.ofLp ⬝ᵥ S⁻¹ *ᵥ u.ofLp

/-- Linear score `(m₁ - m₀)ᵀ S⁻¹ x`. -/
noncomputable def linScore (S : Matrix (Fin n) (Fin n) ℝ) (u x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp

theorem hasDensities_gaussian (m : Fin 2 → EuclideanSpace ℝ (Fin n)) {S : Fin 2 → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i, (S i).PosDef) :
    HasDensities (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun i => gaussDens (m i) (S i))
      (fun i => multivariateGaussian (m i) (S i)) := fun i =>
  ⟨measurable_gaussDens _ _, gaussDens_nonneg _ _, multivariateGaussian_eq_withDensity _ (hS i)⟩

theorem inv_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x y : Fin n → ℝ) :
    x ⬝ᵥ S⁻¹ *ᵥ y = y ⬝ᵥ S⁻¹ *ᵥ x := by
  have h : (S⁻¹)ᵀ = S⁻¹ := by
    have := hS.inv.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

/-- The score is normal, with mean the score of the mean and variance the squared Mahalanobis length. -/
theorem map_linScore (m u : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (multivariateGaussian m S).map (linScore S u) =
      gaussianReal (linScore S u m) (mahaSq S u).toNNReal := by
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (S⁻¹ *ᵥ u.ofLp) with hw
  have e : linScore S u = innerSL ℝ w := by
    funext x
    show u.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = ⟪w, x⟫
    rw [inv_symm hS, EuclideanSpace.inner_eq_star_dotProduct]
    simp [hw]
  have hSS : S *ᵥ (S⁻¹ *ᵥ u.ofLp) = u.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hvar : Var[innerSL ℝ w; multivariateGaussian m S] = mahaSq S u := by
    have k := covarianceBilin_self (μ := multivariateGaussian m S) IsGaussian.memLp_two_id w
    rw [covarianceBilin_multivariateGaussian hS.posSemidef] at k
    have k2 : (fun x => ⟪w, x⟫) = ⇑(innerSL ℝ w) := rfl
    rw [k2] at k
    rw [← k]
    show (S⁻¹ *ᵥ u.ofLp) ⬝ᵥ S *ᵥ (S⁻¹ *ᵥ u.ofLp) = _
    rw [hSS, dotProduct_comm]
    rfl
  rw [e, IsGaussian.map_eq_gaussianReal, hvar]
  congr 1
  have k := (innerSL ℝ w).integral_comp_comm (μ := multivariateGaussian m S) (φ := id) IsGaussian.integrable_id
  simp only [id] at k
  rw [k, integral_id_multivariateGaussian]

theorem mahaSq_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < mahaSq S u := by
  have h := hS.inv.dotProduct_mulVec_pos (x := u.ofLp) (by simpa using hu)
  simpa [mahaSq] using h

/-- Likelihood ratio of two normal laws with the same covariance. -/
theorem gaussDens_ratio (m0 m1 : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussDens m1 S x = Real.exp (linScore S (m1 - m0) x - (linScore S (m1 - m0) m0 + linScore S (m1 - m0) m1) / 2) *
      gaussDens m0 S x := by
  unfold gaussDens
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  unfold linScore
  simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [inv_symm hS x.ofLp m1.ofLp, inv_symm hS x.ofLp m0.ofLp, inv_symm hS m0.ofLp m1.ofLp]
  ring

/-- `t = d / 2 + log (b₀ / b₁) / d`, the halting threshold for the normalized score. -/
noncomputable def haltThreshold (b0 b1 d : ℝ) : ℝ := d / 2 + Real.log (b0 / b1) / d

/-- `(1/2) (b₀ Φ(-t) + b₁ Φ(t - d))`, and `min (b₀, b₁) / 2` at `d = 0`. -/
noncomputable def gaussRisk (b0 b1 d : ℝ) : ℝ :=
  open Classical in
  if d = 0 then min b0 b1 / 2 else
    1 / 2 * (b0 * stdCdf (-haltThreshold b0 b1 d) + b1 * stdCdf (haltThreshold b0 b1 d - d))

/-- **Risk of a Gaussian record.** For normal records with means `m₀, m₁` and a common positive definite covariance `S`,
the risk of (i) is `(1/2) (b₀ Φ(-t) + b₁ Φ(t - d))` with `d = √((m₁ - m₀)ᵀ S⁻¹ (m₁ - m₀))` and
`t = d / 2 + log (b₀ / b₁) / d`; at equal means it is `min (b₀, b₁) / 2`. -/
theorem gaussian_record_risk (m : Fin 2 → EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {b0 b1 : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) :
    lawRisk b0 b1 (fun i => multivariateGaussian (m i) S) = gaussRisk b0 b1 (√(mahaSq S (m 1 - m 0))) := by
  set u := m 1 - m 0 with hu
  by_cases hz : u = 0
  · have e : m 0 = m 1 := (sub_eq_zero.1 hz).symm
    have : mahaSq S u = 0 := by rw [hz]; simp [mahaSq]
    rw [this, Real.sqrt_zero, gaussRisk, ite_eq_left rfl]
    exact lawRisk_same h0.le h1.le _ (by rw [e])
  have hD := mahaSq_pos hS hz
  set d := √(mahaSq S u) with hd
  have hdpos : 0 < d := Real.sqrt_pos.2 hD
  have hd2 : d ^ 2 = mahaSq S u := Real.sq_sqrt hD.le
  have hdiff : linScore S u (m 1) - linScore S u (m 0) = d ^ 2 := by
    rw [hd2]
    unfold linScore mahaSq
    rw [← dotProduct_sub, ← Matrix.mulVec_sub, ← WithLp.ofLp_sub]
  set c := (linScore S u (m 0) + linScore S u (m 1)) / 2 + Real.log (b0 / b1) with hc
  have hmeas : Measurable (linScore S u) := by
    have : Continuous (linScore S u) := by
      have e : Continuous fun x : EuclideanSpace ℝ (Fin n) => x.ofLp := by fun_prop
      exact Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_const e)
    exact this.measurable
  have hcmp : ∀ x, (c < linScore S u x → b0 * gaussDens (m 0) S x ≤ b1 * gaussDens (m 1) S x) ∧
      (linScore S u x ≤ c → b1 * gaussDens (m 1) S x ≤ b0 * gaussDens (m 0) S x) := by
    intro x
    have g0 := gaussDens_nonneg (m 0) S x
    have elog : b1 * Real.exp (Real.log (b0 / b1)) = b0 := by
      rw [Real.exp_log (div_pos h0 h1)]
      field_simp
    rw [gaussDens_ratio (m 0) (m 1) hS x, ← mul_assoc]
    constructor
    · intro hx
      refine mul_le_mul_of_nonneg_right ?_ g0
      calc b0 = b1 * Real.exp (Real.log (b0 / b1)) := elog.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [hc] at hx; linarith)) h1.le
    · intro hx
      refine mul_le_mul_of_nonneg_right ?_ g0
      calc _ ≤ b1 * Real.exp (Real.log (b0 / b1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [hc] at hx; linarith)) h1.le
        _ = b0 := elog
  have hA : MeasurableSet {x | c < linScore S u x} := measurableSet_lt measurable_const hmeas
  rw [lawRisk_of_event (hasDensities_gaussian m fun _ => hS) h0.le h1.le hA (fun x hx => (hcmp x).1 hx)
    fun x hx => (hcmp x).2 (not_lt.1 hx)]
  have hv : ((mahaSq S u).toNNReal : ℝ) = d ^ 2 := by rw [Real.coe_toNNReal _ hD.le, hd2]
  have p0 : (multivariateGaussian (m 0) S).real {x | c < linScore S u x} = stdCdf (-haltThreshold b0 b1 d) := by
    have e := map_measureReal_apply (μ := multivariateGaussian (m 0) S) hmeas (measurableSet_Ioi (a := c))
    rw [map_linScore _ _ hS, (gaussianReal_tails _ hdpos hv c).1] at e
    rw [show {x | c < linScore S u x} = linScore S u ⁻¹' Ioi c from rfl, ← e]
    congr 1
    rw [haltThreshold, div_eq_iff hdpos.ne', hc]
    field_simp
    linarith
  have p1 : (multivariateGaussian (m 1) S).real {x | c < linScore S u x}ᶜ = stdCdf (haltThreshold b0 b1 d - d) := by
    have e := map_measureReal_apply (μ := multivariateGaussian (m 1) S) hmeas (measurableSet_Iic (a := c))
    rw [map_linScore _ _ hS, (gaussianReal_tails _ hdpos hv c).2] at e
    have es : {x | c < linScore S u x}ᶜ = linScore S u ⁻¹' Iic c := by
      ext x
      simp
    rw [es, ← e]
    congr 1
    rw [haltThreshold, div_eq_iff hdpos.ne', hc]
    field_simp
    linarith
  rw [p0, p1, gaussRisk, ite_eq_right hdpos.ne']

end CommonCovariance

/-! ## Part 4: a price score and a report score -/

section Scores

/-- A record and its image under an injective change of coordinates (with a measurable left inverse) have the same
risk. -/
theorem lawRisk_map_leftInverse {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {T : Ω → E} {G : E → Ω}
    (hT : Measurable T) (hG : Measurable G) (hGT : ∀ x, G (T x) = x) {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1)
    (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    lawRisk b0 b1 (fun i => (P i).map T) = lawRisk b0 b1 P := by
  have : ∀ i, IsProbabilityMeasure ((P i).map T) := fun i => prob_map hT
  refine le_antisymm ?_ (lawRisk_map_ge hT h0 h1 P)
  have k := lawRisk_map_ge hG h0 h1 fun i => (P i).map T
  have e : (fun i => ((P i).map T).map G) = P := by
    funext i
    rw [Measure.map_map hG hT, show G ∘ T = id from funext hGT, Measure.map_id]
  rwa [e] at k

/-- **One normal score with unit variance.** The risk is the formula of `gaussian_record_risk` at the distance of the
two means. -/
theorem gaussianReal_risk (a : Fin 2 → ℝ) {b0 b1 : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) :
    lawRisk b0 b1 (fun i => gaussianReal (a i) 1) = gaussRisk b0 b1 |a 1 - a 0| := by
  set m : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i => WithLp.toLp 2 fun _ => a i with hm
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have k := gaussian_record_risk m hS h0 h1
  have e : (fun i => (multivariateGaussian (m i) (1 : Matrix (Fin 1) (Fin 1) ℝ)).map fun x => x 0) =
      fun i => gaussianReal (a i) 1 := by
    funext i
    rw [(measurePreserving_eval_multivariateGaussian (μ := m i) hS.posSemidef (i := 0)).map_eq]
    simp [hm]
  have t := lawRisk_map_leftInverse (T := fun x : EuclideanSpace ℝ (Fin 1) => x 0)
    (G := fun y => WithLp.toLp 2 fun _ => y) (by fun_prop) (by fun_prop)
    (fun x => by ext i; fin_cases i; rfl) h0.le h1.le fun i => multivariateGaussian (m i) 1
  rw [e] at t
  rw [t, k]
  congr 1
  have : mahaSq (1 : Matrix (Fin 1) (Fin 1) ℝ) (m 1 - m 0) = (a 1 - a 0) ^ 2 := by
    simp [mahaSq, hm, dotProduct, sq]
  rw [this, Real.sqrt_sq_eq_abs]

/-- Covariance of two unit-variance scores with correlation `c`. -/
def corrMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, c; c, 1]

theorem corrMatrix_posDef {c : ℝ} (hc : |c| < 1) : (corrMatrix c).PosDef := by
  have h2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [corrMatrix, Matrix.conjTranspose]
  · have e : star x ⬝ᵥ corrMatrix c *ᵥ x = (x 0 + c * x 1) ^ 2 + (1 - c ^ 2) * x 1 ^ 2 := by
      simp [corrMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [e]
    by_cases h : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        · exact h0
        · exact h
      have h2 : 0 < x 0 ^ 2 := by positivity
      rw [h]
      simpa using h2
    · have : 0 < 1 - c ^ 2 := by linarith
      positivity

/-- Squared separation of two correlated unit-variance scores, `d_P² + (d_V - c d_P)² / (1 - c²)`. -/
theorem mahaSq_corrMatrix {c : ℝ} (hc : |c| < 1) (u : EuclideanSpace ℝ (Fin 2)) :
    mahaSq (corrMatrix c) u = u 0 ^ 2 + (u 1 - c * u 0) ^ 2 / (1 - c ^ 2) := by
  have h2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc
  have hne : 1 - c ^ 2 ≠ 0 := by linarith
  have hinv : (corrMatrix c)⁻¹ = !![1 / (1 - c ^ 2), -c / (1 - c ^ 2); -c / (1 - c ^ 2), 1 / (1 - c ^ 2)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corrMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  unfold mahaSq
  rw [hinv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- Joint law of the two normalized scores: means `0` in market 0 and `(dP, dV)` in market 1, unit variances and
correlation `c` given the market. -/
noncomputable def scoreLaw (dP dV c : ℝ) (i : Fin 2) : Measure (ℝ × ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 (if i = 1 then ![dP, dV] else ![0, 0])) (corrMatrix c)).map
    fun x => (x 0, x 1)

instance (dP dV c : ℝ) (i : Fin 2) : IsProbabilityMeasure (scoreLaw dP dV c i) := prob_map (by fun_prop)

/-- **Two Gaussian scores with correlation `c`.** With the prices alone the risk is the Gaussian formula at `|d_P|`,
with the report alone at `|d_V|`, and with both at `√(d_P² + (d_V - c d_P)² / (1 - c²))`. At `c = 0` the scores add in
squares. A report with `d_V = c d_P` adds nothing to the prices. -/
theorem two_scores_risk (dP dV : ℝ) {c : ℝ} (hc : |c| < 1) {b0 b1 : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) :
    lawRisk b0 b1 (priceLaw (scoreLaw dP dV c)) = gaussRisk b0 b1 |dP| ∧
    lawRisk b0 b1 (reportLaw (scoreLaw dP dV c)) = gaussRisk b0 b1 |dV| ∧
    lawRisk b0 b1 (scoreLaw dP dV c) = gaussRisk b0 b1 (√(dP ^ 2 + (dV - c * dP) ^ 2 / (1 - c ^ 2))) ∧
    (c = 0 → lawRisk b0 b1 (scoreLaw dP dV c) = gaussRisk b0 b1 (√(dP ^ 2 + dV ^ 2))) ∧
    (dV = c * dP → lawRisk b0 b1 (priceLaw (scoreLaw dP dV c)) - lawRisk b0 b1 (scoreLaw dP dV c) = 0) := by
  have hS := corrMatrix_posDef hc
  set m : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => WithLp.toLp 2 (if i = 1 then ![dP, dV] else ![0, 0]) with hm
  have hT : Measurable fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1) := by fun_prop
  have hlaw : scoreLaw dP dV c = fun i => (multivariateGaussian (m i) (corrMatrix c)).map fun x => (x 0, x 1) := rfl
  have joint : lawRisk b0 b1 (scoreLaw dP dV c) =
      gaussRisk b0 b1 (√(dP ^ 2 + (dV - c * dP) ^ 2 / (1 - c ^ 2))) := by
    have mG : Measurable fun y : ℝ × ℝ => (WithLp.toLp 2 ![y.1, y.2] : EuclideanSpace ℝ (Fin 2)) := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd
    rw [hlaw, lawRisk_map_leftInverse hT mG (fun x => by ext i; fin_cases i <;> rfl) h0.le h1.le,
      gaussian_record_risk m hS h0 h1, mahaSq_corrMatrix hc]
    simp [hm]
  have price : lawRisk b0 b1 (priceLaw (scoreLaw dP dV c)) = gaussRisk b0 b1 |dP| := by
    have e : priceLaw (scoreLaw dP dV c) = fun i => gaussianReal (if i = 1 then dP else 0) 1 := by
      funext i
      rw [priceLaw, hlaw, Measure.map_map measurable_fst hT]
      have := (measurePreserving_eval_multivariateGaussian (μ := m i) hS.posSemidef (i := 0)).map_eq
      rw [show (Prod.fst ∘ fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) = fun x => x 0 from rfl, this]
      fin_cases i <;> simp [hm, corrMatrix]
    rw [e, gaussianReal_risk _ h0 h1]
    simp
  have report : lawRisk b0 b1 (reportLaw (scoreLaw dP dV c)) = gaussRisk b0 b1 |dV| := by
    have e : reportLaw (scoreLaw dP dV c) = fun i => gaussianReal (if i = 1 then dV else 0) 1 := by
      funext i
      rw [reportLaw, hlaw, Measure.map_map measurable_snd hT]
      have := (measurePreserving_eval_multivariateGaussian (μ := m i) hS.posSemidef (i := 1)).map_eq
      rw [show (Prod.snd ∘ fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) = fun x => x 1 from rfl, this]
      fin_cases i <;> simp [hm, corrMatrix]
    rw [e, gaussianReal_risk _ h0 h1]
    simp
  refine ⟨price, report, joint, fun h => ?_, fun h => ?_⟩
  · rw [joint, h]
    simp
  · rw [price, joint, h, sub_self, zero_pow two_ne_zero, zero_div, add_zero, Real.sqrt_sq_eq_abs, sub_self]

end Scores

/-! ## Part 5: centered Gaussian records with two covariances -/

section TwoCovariances

variable {n : ℕ}

/-- Determinant of the average of two inverse covariances. -/
theorem det_mean_inv {C0 C1 : Matrix (Fin n) (Fin n) ℝ} (h0 : C0.PosDef) (h1 : C1.PosDef) :
    ((1 / 2 : ℝ) • (C0⁻¹ + C1⁻¹)).det = ((1 / 2 : ℝ) • (C0 + C1)).det / (C0.det * C1.det) := by
  have u0 := h0.det_pos.ne'.isUnit
  have u1 := h1.det_pos.ne'.isUnit
  have e : (1 / 2 : ℝ) • (C0⁻¹ + C1⁻¹) = C0⁻¹ * ((1 / 2 : ℝ) • (C0 + C1)) * C1⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.nonsing_inv_mul _ u0, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u1, Matrix.mul_one, add_comm]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
  simp only [Ring.inverse_eq_inv']
  have := h0.det_pos.ne'
  have := h1.det_pos.ne'
  field_simp

/-- **Affinity of two Gaussian records with the same mean.**
`∫ √(f₀ f₁) = (det C₀ det C₁)^(1/4) / (det ((C₀ + C₁) / 2))^(1/2)`. -/
theorem gaussian_affinity (m : EuclideanSpace ℝ (Fin n)) {C0 C1 : Matrix (Fin n) (Fin n) ℝ} (h0 : C0.PosDef)
    (h1 : C1.PosDef) :
    ∫ x, √(gaussDens m C0 x * gaussDens m C1 x) = √(√(C0.det * C1.det)) / √((1 / 2 : ℝ) • (C0 + C1)).det := by
  set M := (1 / 2 : ℝ) • (C0⁻¹ + C1⁻¹) with hM
  have hMpos : M.PosDef := (h0.inv.add h1.inv).smul (by norm_num)
  have hMi : M⁻¹.PosDef := hMpos.inv
  have hMM : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv _ hMpos.det_pos.ne'.isUnit
  set D := C0.det * C1.det with hD
  have hDpos : 0 < D := mul_pos h0.det_pos h1.det_pos
  set A := ((1 / 2 : ℝ) • (C0 + C1)).det with hA
  have hApos : 0 < A := ((h0.add h1).smul (by norm_num : (0 : ℝ) < 1 / 2)).det_pos
  have hdet : (M⁻¹).det = D / A := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hM, det_mean_inv h0 h1, inv_div]
  have hdpos : 0 < (M⁻¹).det := hMi.det_pos
  have key : ∀ x, √(gaussDens m C0 x * gaussDens m C1 x) =
      (√(√D))⁻¹ * √(M⁻¹).det * gaussDens m M⁻¹ x := by
    intro x
    set y := (x - m).ofLp with hy
    have q : y ⬝ᵥ M *ᵥ y = (y ⬝ᵥ C0⁻¹ *ᵥ y + y ⬝ᵥ C1⁻¹ *ᵥ y) / 2 := by
      rw [hM, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
      ring
    refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (gaussDens_nonneg _ _ _) (gaussDens_nonneg _ _ _)) ?_).2 ?_
    · have := gaussDens_nonneg m M⁻¹ x
      positivity
    · unfold gaussDens
      rw [hMM, ← hy, q]
      have s1 : √(M⁻¹).det * (√(M⁻¹).det)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hdpos).ne'
      have s2 : (√(√D))⁻¹ * (√(√D))⁻¹ = (√C0.det)⁻¹ * (√C1.det)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _), hD, Real.sqrt_mul h0.det_pos.le, mul_inv]
      have s3 : Real.exp (-((y ⬝ᵥ C0⁻¹ *ᵥ y + y ⬝ᵥ C1⁻¹ *ᵥ y) / 2) / 2) *
          Real.exp (-((y ⬝ᵥ C0⁻¹ *ᵥ y + y ⬝ᵥ C1⁻¹ *ᵥ y) / 2) / 2) =
          Real.exp (-(y ⬝ᵥ C0⁻¹ *ᵥ y) / 2) * Real.exp (-(y ⬝ᵥ C1⁻¹ *ᵥ y) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      set k := (√(2 * Real.pi))⁻¹ ^ n
      set E := Real.exp (-((y ⬝ᵥ C0⁻¹ *ᵥ y + y ⬝ᵥ C1⁻¹ *ᵥ y) / 2) / 2)
      refine Eq.symm ?_
      calc (√(√D))⁻¹ * √(M⁻¹).det * (k * (√(M⁻¹).det)⁻¹ * E) * ((√(√D))⁻¹ * √(M⁻¹).det * (k * (√(M⁻¹).det)⁻¹ * E))
          = k * k * ((√(√D))⁻¹ * (√(√D))⁻¹) * (√(M⁻¹).det * (√(M⁻¹).det)⁻¹) * (√(M⁻¹).det * (√(M⁻¹).det)⁻¹) *
              (E * E) := by ring
        _ = _ := by rw [s1, s2, s3]; ring
  simp_rw [key]
  rw [integral_const_mul, (integral_gaussDens m hMi).2, mul_one, hdet, Real.sqrt_div hDpos.le]
  have a1 : √(√D) * √(√D) = √D := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have a2 : √(√D) ≠ 0 := (Real.sqrt_pos.2 (Real.sqrt_pos.2 hDpos)).ne'
  have a3 : √A ≠ 0 := (Real.sqrt_pos.2 hApos).ne'
  calc (√(√D))⁻¹ * (√D / √A) = (√(√D))⁻¹ * (√(√D) * √(√D) / √A) := by rw [a1]
    _ = _ := by field_simp

/-- The same in logarithms: `log B = (log det C₀ + log det C₁) / 4 - log det ((C₀ + C₁) / 2) / 2`. -/
theorem log_gaussian_affinity (m : EuclideanSpace ℝ (Fin n)) {C0 C1 : Matrix (Fin n) (Fin n) ℝ} (h0 : C0.PosDef)
    (h1 : C1.PosDef) :
    Real.log (∫ x, √(gaussDens m C0 x * gaussDens m C1 x)) =
      1 / 4 * (Real.log C0.det + Real.log C1.det) - 1 / 2 * Real.log ((1 / 2 : ℝ) • (C0 + C1)).det := by
  have hD : 0 < C0.det * C1.det := mul_pos h0.det_pos h1.det_pos
  have hA : 0 < ((1 / 2 : ℝ) • (C0 + C1)).det := ((h0.add h1).smul (by norm_num : (0 : ℝ) < 1 / 2)).det_pos
  rw [gaussian_affinity m h0 h1, Real.log_div (Real.sqrt_pos.2 (Real.sqrt_pos.2 hD)).ne' (Real.sqrt_pos.2 hA).ne',
    Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hD.le, Real.log_sqrt hA.le,
    Real.log_mul h0.det_pos.ne' h1.det_pos.ne']
  ring

/-- **Upper bound on the joint risk from a few Gaussian variables.** If `n` functions `T` of the record are centered and
jointly normal with covariance `C i` in market `i`, the risk of the whole record is at most `(1/2) √(b₀ b₁) B`. -/
theorem risk_le_gaussian_affinity {Ω : Type*} [MeasurableSpace Ω] (P : Fin 2 → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] {T : Ω → EuclideanSpace ℝ (Fin n)} (hT : Measurable T)
    {C : Fin 2 → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i, (C i).PosDef)
    (hlaw : ∀ i, (P i).map T = multivariateGaussian 0 (C i)) {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) :
    lawRisk b0 b1 P ≤ 1 / 2 * (√(b0 * b1) * ∫ x, √(gaussDens 0 (C 0) x * gaussDens 0 (C 1) x)) := by
  refine (lawRisk_map_ge hT h0 h1 P).trans ?_
  rw [show (fun i => (P i).map T) = fun i => multivariateGaussian 0 (C i) from funext hlaw]
  have h := hasDensities_gaussian (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin n))) hC
  rw [lawRisk_eq h h0 h1]
  exact record_risk_le_affinity h0 h1 (ae_of_all _ (h 0).2.1) (ae_of_all _ (h 1).2.1) (h.integrable 0) (h.integrable 1)

/-- **Lower bound on the price-only risk from the divergence of two centered Gaussian records.** There are numbers
`lam j > -1`, the eigenvalues of the difference `C 0 - C 1` after whitening by `C 1`, with
`KL(P₀ ‖ P₁) = (1/2) ∑ (lam j - log (1 + lam j))`, and the risk is at least
`(1/2) min (b₀, b₁) (1 - √(KL / 2))`. -/
theorem gaussian_price_risk_ge {C : Fin 2 → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i, (C i).PosDef) {b0 b1 : ℝ}
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsUnit A ∧ A * C 1 * star A = 1 ∧
      A * (C 0 - C 1) * star A = Matrix.diagonal lam ∧ (∀ j, -1 < lam j) ∧
      (InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (C 0))
        (multivariateGaussian 0 (C 1))) = ENNReal.ofReal (1 / 2 * ∑ j, (lam j - Real.log (1 + lam j))) ∧
      1 / 2 * min b0 b1 * (1 - √((1 / 2 * ∑ j, (lam j - Real.log (1 + lam j))) / 2)) ≤
        lawRisk b0 b1 (fun i => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (C i)) := by
  obtain ⟨v, hv, ⟨A, hA, hbase, hdiag⟩, hkl⟩ :=
    Paper1Revision25.positive_definite_gaussian_record_kl n (C 1) (C 0) (hC 1) (hC 0)
  have hv' : ∀ i, 0 < (v i : ℝ) := fun i => by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
  have nn : ∀ i, 0 ≤ ((v i : ℝ) - 1 - Real.log (v i)) / 2 := fun i =>
    div_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hv' i))) (by norm_num)
  have hkl' : (InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (C 0))
      (multivariateGaussian 0 (C 1))) =
      ENNReal.ofReal (1 / 2 * ∑ j, (((v j : ℝ) - 1) - Real.log (1 + ((v j : ℝ) - 1)))) := by
    rw [hkl, ← ENNReal.ofReal_sum_of_nonneg fun i _ => nn i]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel]
    ring
  refine ⟨A, fun j => (v j : ℝ) - 1, hA, hbase, ?_, fun j => by linarith [hv' j], hkl', ?_⟩
  · rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, hbase, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  · refine le_trans ?_ (lawRisk_ge_tv h0 h1 _)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (le_min h0 h1))
    have := tvDist_le_sqrt_of_klDiv_le _ _ hkl'.le
    linarith

end TwoCovariances

end Paper1Revision87
