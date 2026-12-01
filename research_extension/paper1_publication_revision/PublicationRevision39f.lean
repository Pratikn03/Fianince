import PublicationRevision39e

/-!
# Revision 39f: the Gaussian likelihood ratio and Stein's lemma

1. For positive-definite covariances `S, T`, the law `N(0,T)` has density
   `exp L` with respect to `N(0,S)`, where
   `L(y) = ½ yᵀ(S⁻¹ - T⁻¹)y + ½(log det S - log det T)` is the quadratic
   statistic of Revision 31. Hence change of measure on events of `L`.
2. Stein's lemma for sequences of record laws whose normalized divergence
   converges and whose spectra lie in a common positive band (in particular
   continuous even symbols): the likelihood-ratio test with threshold
   `n(I - ε)` has type-I error tending to zero and type-II error at most
   `exp(-n(I - ε))`; and every test with type-I error at most `α < 1` has
   type-II error at least `(1-α)/2 · exp(-n(I + ε))` for large `n`.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision39

section Densities

/-- Pushing a density forward by a measurable equivalence. -/
theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → ℝ≥0∞) (e : α ≃ᵐ β) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs, lintegral_map_equiv]
  simp

/-- Product of measures with densities on finitely many real coordinates. -/
theorem pi_withDensity_fin : ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (r : Fin n → ℝ → ℝ≥0∞) (_ : ∀ i, Measurable (r i))
    [∀ i, SigmaFinite ((μ i).withDensity (r i))],
    Measure.pi (fun i => (μ i).withDensity (r i)) =
      (Measure.pi μ).withDensity (fun z => ∏ i, r i (z i))
  | 0, μ, _, r, _, _ => by
      rw [Measure.pi_of_empty (fun i => (μ i).withDensity (r i)) (fun i => Fin.elim0 i),
        Measure.pi_of_empty μ (fun i => Fin.elim0 i)]
      simp
  | n + 1, μ, _, r, hr, _ => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hIH := pi_withDensity_fin n (fun j => μ (Fin.succ j)) (fun j => r (Fin.succ j))
        (fun j => hr _)
      have hL := (measurePreserving_piFinSuccAbove
        (fun i => (μ i).withDensity (r i)) 0).symm
      have hR := (measurePreserving_piFinSuccAbove μ 0).symm
      simp only [Fin.succAbove_zero] at hL hR
      have hm : Measurable (fun z : Fin n → ℝ => ∏ i, r i.succ (z i)) :=
        Finset.measurable_prod _ (fun j _ => (hr _).comp (measurable_pi_apply _))
      rw [← hL.map_eq, ← hR.map_eq, hIH, prod_withDensity (hr 0) hm, map_withDensity_equiv]
      congr 1
      funext z
      simp only [Function.comp_apply, MeasurableEquiv.symm_symm]
      rw [Fin.prod_univ_succ]
      rfl

/-- The scalar Gaussian density ratio. -/
theorem gaussian_density_ratio (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) :
    gaussianPDFReal 0 v z / gaussianPDFReal 0 1 z =
      Real.exp (z^2 / 2 - z^2 / (2 * v) - Real.log v / 2) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  have hs : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v := by
    rw [Real.sqrt_mul (by positivity)]
  have hsv : Real.exp (Real.log v / 2) = Real.sqrt v := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv0]
    ring_nf
  have e1 : Real.exp (z^2 / 2 - z^2 / (2 * v) - Real.log v / 2) =
      Real.exp (-z^2 / (2 * v)) * (Real.exp (-z^2 / 2))⁻¹ * (Real.sqrt v)⁻¹ := by
    rw [← hsv, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e1, hs]
  have hp : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hq : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have he : 0 < Real.exp (-z^2 / 2) := Real.exp_pos _
  field_simp

/-- `N(0,v) = N(0,1)` with density `exp(z²/2 - z²/(2v) - log v/2)`. -/
theorem gaussianReal_eq_withDensity (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianReal 0 v = (gaussianReal 0 1).withDensity
      (fun z => ENNReal.ofReal (Real.exp (z^2 / 2 - z^2 / (2 * v) - Real.log v / 2))) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext z
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← gaussian_density_ratio v hv z]
  rw [mul_div_cancel₀ _ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne']

end Densities

section LikelihoodRatio

/-- The Gaussian log-likelihood ratio statistic of `N(0,T)` against `N(0,S)`. -/
noncomputable def llrStat {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (y ⬝ᵥ ((1/2 : ℝ) • (S⁻¹ - T⁻¹)) *ᵥ y) + (Real.log S.det - Real.log T.det) / 2

theorem llrStat_continuous {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (llrStat S T) := by
  unfold llrStat
  have h : Continuous fun y : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp y : Fin n → ℝ) :=
    PiLp.continuous_ofLp 2 _
  fun_prop

/-- Whitened form of the statistic. -/
private theorem llr_whitened {n : ℕ} (S T A : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (hA : IsUnit A) (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    (hbase : A * S * star A = 1) (hdiag : A * T * star A = Matrix.diagonal (fun i => (v i : ℝ)))
    (y : Fin n → ℝ) :
    ∑ i, ((A *ᵥ y) i ^ 2 / 2 - (A *ᵥ y) i ^ 2 / (2 * v i) - Real.log (v i) / 2) =
      (y ⬝ᵥ ((1/2 : ℝ) • (S⁻¹ - T⁻¹)) *ᵥ y) + (Real.log S.det - Real.log T.det) / 2 := by
  have hv0 (i : Fin n) : (0 : ℝ) < v i := by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
  have hsA : star A = Aᵀ := by ext i j; simp
  have hUs : IsUnit (star A) := hA.star
  -- S⁻¹ = Aᵀ A
  have hright : star A * (star A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUs)
  have hAS : A * S = (star A)⁻¹ := by
    calc A * S = (A * S * star A) * (star A)⁻¹ := by rw [Matrix.mul_assoc, hright, mul_one]
      _ = _ := by rw [hbase, one_mul]
  have hSinv : S⁻¹ = star A * A := Matrix.inv_eq_left_inv (by
    rw [Matrix.mul_assoc, hAS, hright])
  -- T⁻¹ = Aᵀ D⁻¹ A
  let Dinv := Matrix.diagonal (fun i => ((v i : ℝ))⁻¹)
  have hTinv : T⁻¹ = star A * Dinv * A := by
    apply Matrix.inv_eq_left_inv
    have h1 : (star A * Dinv * A) * T * star A = star A := by
      calc (star A * Dinv * A) * T * star A = star A * Dinv * (A * T * star A) := by
            simp only [Matrix.mul_assoc]
        _ = star A := by
          rw [hdiag, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
          have : (fun i => ((v i : ℝ))⁻¹ * (v i : ℝ)) = fun _ => (1 : ℝ) := by
            funext i; exact inv_mul_cancel₀ (hv0 i).ne'
          rw [this, Matrix.diagonal_one, mul_one]
    have hinvs : (star A)⁻¹ * star A = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUs)
    calc (star A * Dinv * A) * T = (star A * Dinv * A) * T * (star A * (star A)⁻¹) := by
          rw [hright, mul_one]
      _ = ((star A * Dinv * A) * T * star A) * (star A)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, hright]
  -- log det
  have hdet := Paper1Revision26.determinant_of_simultaneous_whitening S T A v hbase hdiag hS.det_pos
  have hlog : ∑ i, Real.log (v i) = Real.log T.det - Real.log S.det := by
    rw [← Real.log_prod (fun i _ => (hv0 i).ne'), hdet,
      Real.log_div hT.det_pos.ne' hS.det_pos.ne']
  -- quadratic forms
  have hq1 : y ⬝ᵥ (S⁻¹ *ᵥ y) = ∑ i, (A *ᵥ y) i ^ 2 := by
    rw [hSinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hsA, Matrix.vecMul_transpose]
    simp [dotProduct, pow_two]
  have hq2 : y ⬝ᵥ (T⁻¹ *ᵥ y) = ∑ i, (A *ᵥ y) i ^ 2 / v i := by
    rw [hTinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hsA,
      Matrix.vecMul_transpose]
    simp only [Dinv, Matrix.mulVec_diagonal, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    try ring
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, hq1, hq2, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, Real.log (v i : ℝ) / 2 = (Real.log T.det - Real.log S.det) / 2 := by
    rw [← Finset.sum_div, hlog]
  have e2 : ∑ i, (A *ᵥ y) i ^ 2 / (2 * v i) = (∑ i, (A *ᵥ y) i ^ 2 / v i) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have e3 : ∑ i, (A *ᵥ y) i ^ 2 / 2 = (∑ i, (A *ᵥ y) i ^ 2) / 2 := (Finset.sum_div _ _ _).symm
  rw [e1, e2, e3]
  ring

/-- **The Gaussian likelihood ratio.** `N(0,T)` has density `exp ∘ llrStat S T`
with respect to `N(0,S)` for positive-definite `S, T`. -/
theorem gaussian_record_density (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T =
      (multivariateGaussian 0 S).withDensity
        (fun y => ENNReal.ofReal (Real.exp (llrStat S T y))) := by
  obtain ⟨A, v, hA, hv, hbase, hdiag⟩ :=
    Paper1Revision25.simultaneous_covariance_whitening S T hS hT
  have hp := hT.posSemidef.conjTranspose_mul_mul_same (star A)
  rw [← Matrix.star_eq_conjTranspose, star_star, hdiag] at hp
  have hOne : Matrix.diagonal (fun _ : Fin n => ((1 : ℝ≥0) : ℝ)) = 1 := by simp
  have hLS := Paper1Revision25.centered_gaussian_linear_covariance_law S A hS.posSemidef (fun _ => 1)
    (hbase.trans hOne.symm) (by rw [hOne]; exact Matrix.PosSemidef.one)
  have hLT := Paper1Revision25.centered_gaussian_linear_covariance_law T A hT.posSemidef v hdiag hp
  let e := Paper1Revision25.matrixUnitEquiv hA.unit
  have he : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hA.unit : Matrix (Fin n) (Fin n) ℝ) : _ → _) = _
    rw [hA.unit_spec]
  rw [← he] at hLS hLT
  let h : Fin n → ℝ → ℝ := fun i z => z^2 / 2 - z^2 / (2 * v i) - Real.log (v i) / 2
  have hpi : Measure.pi (fun i => gaussianReal 0 (v i)) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).withDensity
        (fun z => ∏ i, ENNReal.ofReal (Real.exp (h i (z i)))) := by
    rw [← pi_withDensity_fin n (fun _ => gaussianReal 0 1)
      (fun i z => ENNReal.ofReal (Real.exp (h i z))) (fun i => by fun_prop)]
    congr 1
    funext i
    exact gaussianReal_eq_withDensity (v i) (hv i)
  let L := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmapL : (Measure.pi fun i => gaussianReal 0 (v i)).map (WithLp.toLp 2) =
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).map L).withDensity
        (fun w => ∏ i, ENNReal.ofReal (Real.exp (h i ((L.symm w) i)))) := by
    rw [hpi]
    exact map_withDensity_equiv _ _ L
  have hstep : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).map e =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map e).withDensity
        (fun w => ∏ i, ENNReal.ofReal (Real.exp (h i ((L.symm w) i)))) := by
    rw [hLT, hmapL, hLS]
    rfl
  have hback : ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), (μ.map e).map e.symm = μ := by
    intro μ
    rw [Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
      Measure.map_id]
  rw [← hback (multivariateGaussian 0 T), hstep, map_withDensity_equiv, hback]
  congr 1
  funext y
  simp only [Function.comp_apply, MeasurableEquiv.symm_symm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [he]
  change ∑ i, h i ((Matrix.toEuclideanCLM (𝕜 := ℝ) A y).ofLp i) = _
  simp only [Matrix.ofLp_toEuclideanCLM, h]
  exact llr_whitened S T A hS hT hA v hv hbase hdiag y.ofLp

/-- Change of measure on events where the statistic is large or small. -/
theorem gaussian_change_of_measure (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) (E ∩ {y | t ≤ llrStat S T y}) ≤
        ENNReal.ofReal (Real.exp (-t)) *
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) (E ∩ {y | t ≤ llrStat S T y}) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) (E ∩ {y | llrStat S T y ≤ t}) ≤
        ENNReal.ofReal (Real.exp t) *
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) (E ∩ {y | llrStat S T y ≤ t}) := by
  have hc := llrStat_continuous S T
  have hm1 : MeasurableSet (E ∩ {y | t ≤ llrStat S T y}) :=
    hE.inter (measurableSet_le measurable_const hc.measurable)
  have hm2 : MeasurableSet (E ∩ {y | llrStat S T y ≤ t}) :=
    hE.inter (measurableSet_le hc.measurable measurable_const)
  rw [gaussian_record_density n S T hS hT, withDensity_apply _ hm1, withDensity_apply _ hm2]
  constructor
  · calc (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) (E ∩ {y | t ≤ llrStat S T y})
          = ∫⁻ _ in E ∩ {y | t ≤ llrStat S T y}, 1 ∂(multivariateGaussian 0 S) := by simp
      _ ≤ ∫⁻ y in E ∩ {y | t ≤ llrStat S T y}, ENNReal.ofReal (Real.exp (-t)) *
            ENNReal.ofReal (Real.exp (llrStat S T y)) ∂(multivariateGaussian 0 S) := by
          apply setLIntegral_mono (by fun_prop)
          intro y hy
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.one_le_exp_iff]
          have h2 : t ≤ llrStat S T y := hy.2
          linarith
      _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]
  · calc ∫⁻ y in E ∩ {y | llrStat S T y ≤ t}, ENNReal.ofReal (Real.exp (llrStat S T y))
            ∂(multivariateGaussian 0 S)
          ≤ ∫⁻ _ in E ∩ {y | llrStat S T y ≤ t}, ENNReal.ofReal (Real.exp t)
            ∂(multivariateGaussian 0 S) := by
          apply setLIntegral_mono measurable_const
          intro y hy
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy.2)
      _ = _ := by simp

end LikelihoodRatio

end Paper1Revision39
