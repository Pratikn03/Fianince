import PublicationRevision30
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix InnerProductSpace ComplexOrder
open Paper1Revision27 Paper1Revision28 Paper1Revision29 Paper1Revision30

namespace Paper1Revision31

section Toeplitz

variable {T : ℝ} [Fact (0 < T)]

private noncomputable def modeCoefficient (k : ℤ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (fourierLp (T := T) 2 k)).comp
    (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)

private theorem mode_coefficient_integral (k : ℤ) (a : C(AddCircle T, ℂ)) :
    modeCoefficient k a = ∫ x, (fourier (-k) x) * a x ∂AddCircle.haarAddCircle := by
  change ⟪fourierLp (T := T) 2 k, ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ a⟫_ℂ = _
  rw [ContinuousMap.inner_toLp]
  simp [mul_comm]

private theorem mode_coefficient_fourier (k j : ℤ) :
    modeCoefficient (T := T) k (fourier j) = if j = k then 1 else 0 := by
  change ⟪fourierLp (T := T) 2 k, fourierLp (T := T) 2 j⟫_ℂ = _
  simpa [eq_comm] using (orthonormal_iff_ite.mp (orthonormal_fourier (T := T))) k j

/-- Fourier coefficients recover the exact entries of the full covariance sections. -/
theorem covariance_fourier_coefficient (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (k : ℤ) :
    (∫ x, (fourier (-k) x) * covarianceFourier T γ x ∂AddCircle.haarAddCircle) =
      (γ k : ℂ) := by
  rw [← mode_coefficient_integral]
  let f : ℤ → C(AddCircle T, ℂ) := fun j => (γ j : ℂ) • fourier j
  have hf : Summable f := .of_norm (by simpa [f, norm_smul, fourier_norm] using hγ)
  change modeCoefficient k (∑' j, f j) = _
  rw [← (hf.hasSum.mapL (modeCoefficient k)).tsum_eq]
  simp [f, mode_coefficient_fourier]

private noncomputable def recordPolynomial {n : ℕ} (v : Fin n → ℝ) : C(AddCircle T, ℂ) :=
  ∑ i, (v i : ℂ) • fourier (i.val : ℤ)

private theorem weighted_record_polynomial {n : ℕ} (v : Fin n → ℝ)
    (a : C(AddCircle T, ℂ)) :
    (∫ x, (star (recordPolynomial v x) * recordPolynomial v x) * a x ∂AddCircle.haarAddCircle) =
      ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * modeCoefficient ((i.val : ℤ)-j.val) a := by
  let f := fun (i j : Fin n) (x : AddCircle T) =>
    ((v i * v j : ℝ) : ℂ) * (fourier (-((i.val : ℤ)-j.val)) x * a x)
  have hf (i j : Fin n) : Integrable (f i j) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by dsimp [f]; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hrow (i : Fin n) :
      (∑ j, ∫ x, f i j x ∂AddCircle.haarAddCircle) =
        ∫ x, ∑ j, f i j x ∂AddCircle.haarAddCircle :=
    (integral_finsetSum _ (fun j _ => hf i j)).symm
  simp_rw [mode_coefficient_integral, ← integral_const_mul, ← show
    ∀ i j x, f i j x = ((v i * v j : ℝ) : ℂ) *
      (fourier (-((i.val : ℤ)-j.val)) x * a x) from fun _ _ _ => rfl, hrow]
  rw [← integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [recordPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← fourier_neg, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((v j * v i : ℝ) : ℂ) * (fourier (-((j.val : ℤ)-i.val)) x * a x)
  rw [Complex.ofReal_mul,
    show -((j.val : ℤ) - i.val) = -(j.val : ℤ) + i.val by omega, fourier_add]
  ring

private theorem record_energy {n : ℕ} (v : Fin n → ℝ) :
    (∫ x, ‖recordPolynomial (T := T) v x‖^2 ∂AddCircle.haarAddCircle) = ∑ i, (v i)^2 := by
  have h := weighted_record_polynomial (T := T) v 1
  have hm (k : ℤ) : modeCoefficient (T := T) k 1 = if k = 0 then 1 else 0 := by
    have hz : (fourier 0 : C(AddCircle T, ℂ)) = 1 := by ext x; simp
    rw [← hz, mode_coefficient_fourier]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Ne.symm hk]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  have he (x : AddCircle T) : ((‖recordPolynomial v x‖^2 : ℝ) : ℂ) =
      star (recordPolynomial v x) * recordPolynomial v x * (1 : C(AddCircle T, ℂ)) x := by
    rw [Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]
    simp
  simp_rw [he]
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [hm, pow_two]
  · intro j _ hij
    have hn : (i.val : ℤ) - j.val ≠ 0 := by
      intro h0
      exact hij (Fin.ext (by omega)).symm
    simp [hm, hn]
  · simp

private theorem record_quadratic_integral {n : ℕ} (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (a : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ)) (v : Fin n → ℝ) :
    v ⬝ᵥ (covarianceSection n γ *ᵥ v) =
      ∫ x, ‖recordPolynomial (T := T) v x‖^2 * a x ∂AddCircle.haarAddCircle := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := weighted_record_polynomial (T := T) v (covarianceFourier T γ)
  have he (x : AddCircle T) : ((‖recordPolynomial v x‖^2 * a x : ℝ) : ℂ) =
      star (recordPolynomial v x) * recordPolynomial v x * covarianceFourier T γ x := by
    rw [ha, Complex.ofReal_mul, Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]
    rfl
  simp_rw [he]
  rw [h]
  simp only [dotProduct, Matrix.mulVec, covarianceSection, Finset.mul_sum, Complex.ofReal_sum,
    Complex.ofReal_mul]
  simp_rw [mode_coefficient_integral, covariance_fourier_coefficient γ hγ]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Pointwise spectral bounds give exact bounds for every finite covariance
quadratic form, with no Toeplitz boundary correction. -/
theorem covariance_quadratic_spectral_bounds {n : ℕ} (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (a : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ)) (m M : ℝ)
    (hband : ∀ x, a x ∈ Icc m M) (v : Fin n → ℝ) :
    v ⬝ᵥ (covarianceSection n γ *ᵥ v) ∈
      Icc (m * ∑ i, (v i)^2) (M * ∑ i, (v i)^2) := by
  rw [record_quadratic_integral γ hγ a ha v, ← record_energy (T := T) v,
    ← integral_const_mul, ← integral_const_mul]
  have hint (g : C(AddCircle T, ℝ)) :
      Integrable (fun x => g x * ‖recordPolynomial (T := T) v x‖^2)
        AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  rw [mem_Icc]
  constructor
  · apply integral_mono (hint (ContinuousMap.const _ m))
    · simpa only [mul_comm] using hint a
    · intro x
      change m * ‖recordPolynomial (T := T) v x‖ ^ 2 ≤ ‖recordPolynomial v x‖ ^ 2 * a x
      exact (mul_le_mul_of_nonneg_right (hband x).1 (sq_nonneg _)).trans_eq (mul_comm _ _)
  · have hi : Integrable (fun x => ‖recordPolynomial (T := T) v x‖^2 * a x)
        AddCircle.haarAddCircle := by simpa only [mul_comm] using hint a
    apply integral_mono hi
    · exact hint (ContinuousMap.const _ M)
    · intro x
      change ‖recordPolynomial (T := T) v x‖ ^ 2 * a x ≤
        M * ‖recordPolynomial v x‖ ^ 2
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (hband x).2 (sq_nonneg _))

/-- In particular, the symbol band contains all finite-section eigenvalues. -/
theorem covariance_eigenvalues_in_symbol_band {n : ℕ} (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (a : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ)) (m M : ℝ)
    (hband : ∀ x, a x ∈ Icc m M) (hA : (covarianceSection n γ).IsHermitian)
    (i : Fin n) : hA.eigenvalues i ∈ Icc m M := by
  let v := hA.eigenvectorBasis i
  have hv : ∑ i, (v i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  have h := covariance_quadratic_spectral_bounds γ hγ a ha m M hband (fun j => v j)
  have he : hA.eigenvalues i = (fun j => v j) ⬝ᵥ
      (covarianceSection n γ *ᵥ fun j => v j) := by
    simpa [v] using hA.eigenvalues_eq i
  simpa [← he, hv] using h

/-- Every finite section inherits the nonzero fundamental-variance lower
bound and the stability upper bound of the observed-return symbol. -/
theorem observed_return_section_spectral_band {n : ℕ} (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (a : C(AddCircle T, ℝ))
    (P : AddCircle T → ℂ) (m σe σF : ℝ)
    (hm : 0 < m) (he : 0 ≤ σe) (hF : 0 < σF) (hP : ∀ x, ‖P x‖ ≤ 1-m)
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ))
    (hformula : ∀ x, a x = σF + ‖(1 : ℂ)-fourier 1 x‖^2 * (σe / ‖(1 : ℂ)-P x‖^2))
    (hA : (covarianceSection n γ).IsHermitian) :
    (covarianceSection n γ).PosDef ∧
      ∀ i, hA.eigenvalues i ∈ Icc σF (σF + 4 * σe / m^2) := by
  have hband (x : AddCircle T) : a x ∈ Icc σF (σF + 4 * σe / m^2) := by
    rw [hformula x]
    exact observed_return_symbol_interval (fourier 1 x) (P x) m σe σF
      (by rw [fourier_apply, Circle.norm_coe]) hm (hP x) he
  have heig i := covariance_eigenvalues_in_symbol_band γ hγ a ha σF _ hband hA i
  exact ⟨hA.posDef_iff_eigenvalues_pos.mpr (fun i => hF.trans_le (heig i).1), heig⟩

private theorem section_weight_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    let v := hA.eigenvectorBasis i
    (star U * B * U) i i = (fun j => v j) ⬝ᵥ (B *ᵥ fun j => v j) := by
  intro U v
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, dotProduct, Matrix.mulVec]
  rfl

/-- The mixed spectral weights are bounded by the second symbol's band. -/
theorem covariance_mixed_weights_in_symbol_band {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (γ : ℤ → ℝ) (hγ : Summable (fun k => ‖γ k‖))
    (a : C(AddCircle T, ℝ)) (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ))
    (m M : ℝ) (hband : ∀ x, a x ∈ Icc m M) (i : Fin n) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    (star U * covarianceSection n γ * U) i i ∈ Icc m M := by
  intro U
  rw [section_weight_eq hA]
  let v := hA.eigenvectorBasis i
  have hv : ∑ i, (v i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  have h := covariance_quadratic_spectral_bounds γ hγ a ha m M hband (fun j => v j)
  simpa only [hv, mul_one] using h

private theorem covariance_section_symmetric (γ : ℤ → ℝ) (heven : ∀ k, γ (-k) = γ k)
    (n : ℕ) : (covarianceSection n γ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, covarianceSection]
  rw [← heven ((i.val : ℤ)-j.val)]
  congr 1
  omega

/-- Actual stationary Gaussian Toeplitz KL rate from the two pointwise
symbol bands. The finite spectral bands and eigenbasis weights are derived. -/
theorem whittle_kl_of_symbols (γ η : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (hη : Summable (fun k => ‖η k‖))
    (hγeven : ∀ k, γ (-k) = γ k) (hηeven : ∀ k, η (-k) = η k)
    (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ))
    (hb : ∀ x, covarianceFourier T η x = (b x : ℂ))
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (haBand : ∀ x, a x ∈ Icc m M) (hbBand : ∀ x, b x ∈ Icc m M) :
    Tendsto (fun n => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n η))
      (multivariateGaussian 0 (covarianceSection n γ))).toReal / (n : ℝ)) atTop
      (𝓝 (((∫ x, b x * (a x)⁻¹ ∂AddCircle.haarAddCircle) - 1 -
        (∫ x, Real.log (b x) ∂AddCircle.haarAddCircle) +
        (∫ x, Real.log (a x) ∂AddCircle.haarAddCircle))/2)) := by
  let A := fun n => covarianceSection n γ
  let B := fun n => covarianceSection n η
  have hAA n := covariance_section_symmetric γ hγeven n
  have hBB n := covariance_section_symmetric η hηeven n
  have hAband n i := covariance_eigenvalues_in_symbol_band γ hγ a ha m M haBand (hAA n) i
  have hBband n i := covariance_eigenvalues_in_symbol_band η hη b hb m M hbBand (hBB n) i
  have hA n : (A n).PosDef := (hAA n).posDef_iff_eigenvalues_pos.mpr
    (fun i => hm.trans_le (hAband n i).1)
  have hB n : (B n).PosDef := (hBB n).posDef_iff_eigenvalues_pos.mpr
    (fun i => hm.trans_le (hBband n i).1)
  have hAs n : A n = covarianceSection n (fun k => γ (-k)) := by
    simp [A, hγeven]
  have hBs n : B n = covarianceSection n (fun k => η (-k)) := by
    simp [B, hηeven]
  let ac : C(AddCircle T, Icc m M) :=
    ⟨fun x => ⟨a x, haBand x⟩, a.continuous.subtype_mk _⟩
  let bc : C(AddCircle T, Icc m M) :=
    ⟨fun x => ⟨b x, hbBand x⟩, b.continuous.subtype_mk _⟩
  have hw {n : ℕ} (h : (A n).IsHermitian) (i : Fin n) :
      let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
      |(star U * B n * U) i i| ≤ M := by
    intro U
    have hh := covariance_mixed_weights_in_symbol_band h η hη b hb m M hbBand i
    exact (abs_of_nonneg (hm.le.trans hh.1)).trans_le hh.2
  have hw' {n : ℕ} (h : (B n).IsHermitian) (i : Fin n) :
      let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
      |(star U * A n * U) i i| ≤ M := by
    intro U
    have hh := covariance_mixed_weights_in_symbol_band h γ hγ a ha m M haBand i
    exact (abs_of_nonneg (hm.le.trans hh.1)).trans_le hh.2
  have hfirst := covariance_inverse_trace_logdet_limits T γ η hγ hη hm hM ac b ha hb
    (fun x => by simpa [Real.norm_of_nonneg (hm.le.trans (hbBand x).1)] using (hbBand x).2)
    A B hA hAband hAs hBs (fun n i => hw (hA n).isHermitian i)
  have hsecond := covariance_inverse_trace_logdet_limits T η γ hη hγ hm hM bc a hb ha
    (fun x => by simpa [Real.norm_of_nonneg (hm.le.trans (haBand x).1)] using (haBand x).2)
    B A hB hBband hBs hAs (fun n i => hw' (hB n).isHermitian i)
  exact gaussian_record_kl_rate A B hA hB _ _ _ hfirst.1 hfirst.2 hsecond.2

/-- Covariance convolution of the causal innovation filter, using the same
lag convention as the Gaussian law in Revision 29. -/
noncomputable def innovationCovariance (ψ : ℕ → ℝ) (σ : ℝ) (h : ℤ) : ℝ :=
  ∑' j : ℕ, ∑' k : ℕ, if (j : ℤ) - k = h then ψ j * (ψ k * σ) else 0

private def lagDifference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private theorem innovation_covariance_fiber (ψ : ℕ → ℝ) (σ : ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (h : ℤ) :
    innovationCovariance ψ σ h =
      ∑' p : lagDifference ⁻¹' {h}, ψ p.val.1 * (ψ p.val.2 * σ) := by
  classical
  have hprod := hψ.mul_of_nonneg (hψ.mul_right ‖σ‖) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs : Summable (fun p : ℕ × ℕ =>
      if lagDifference p = h then ψ p.1 * (ψ p.2 * σ) else 0) :=
    hprod.of_norm_bounded (fun p => by
      split <;> simp [norm_mul, mul_nonneg])
  change (∑' j : ℕ, ∑' k : ℕ, if lagDifference (j,k) = h then ψ j * (ψ k * σ) else 0) = _
  rw [← hs.tsum_prod, tsum_subtype (lagDifference ⁻¹' {h}) (fun p : ℕ × ℕ => ψ p.1 * (ψ p.2 * σ))]
  apply tsum_congr
  intro p
  rw [Set.indicator_apply]
  simp only [mem_preimage, mem_singleton_iff]

/-- Absolute summability of the taps implies absolute summability of the
actual stationary innovation covariance. -/
theorem innovation_covariance_summable (ψ : ℕ → ℝ) (σ : ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) :
    Summable (fun h => ‖innovationCovariance ψ σ h‖) := by
  have hprod := hψ.mul_of_nonneg (hψ.mul_right ‖σ‖) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun h => ∑' p : lagDifference ⁻¹' {h}, ‖ψ p.val.1‖ * (‖ψ p.val.2‖ * ‖σ‖))
  · intro h
    rw [innovation_covariance_fiber ψ σ hψ]
    simpa only [norm_mul] using norm_tsum_le_tsum_norm
      (f := fun p : lagDifference ⁻¹' {h} => ψ p.val.1 * (ψ p.val.2 * σ))
      (by simp only [norm_mul]; exact hprod.subtype (lagDifference ⁻¹' {h}))
  · exact (hprod.hasSum.tsum_fiberwise lagDifference).summable

/-- Fourier transform of the actual covariance convolution is the variance
times squared transfer magnitude, with the full infinite filter. -/
theorem innovation_covariance_fourier (ψ : ℕ → ℝ) (σ : ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (x : AddCircle T) :
    covarianceFourier T (innovationCovariance ψ σ) x =
      (σ : ℂ) * (‖∑' j : ℕ, (ψ j : ℂ) * fourier (j : ℤ) x‖ : ℂ)^2 := by
  let u : ℕ → ℂ := fun j => (ψ j : ℂ) * fourier (j : ℤ) x
  have hu : ∀ j, ‖u j‖ = ‖ψ j‖ := by
    intro j
    change ‖(ψ j : ℂ) * fourier (j : ℤ) x‖ = _
    rw [norm_mul, Complex.norm_real, fourier_apply, Circle.norm_coe, mul_one]
  have huSum : Summable u := .of_norm (by simpa only [hu] using hψ)
  have hpair := hψ.mul_of_nonneg (hψ.mul_right ‖σ‖) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let f : ℕ × ℕ → ℂ := fun p => (σ : ℂ) * (u p.1 * star (u p.2))
  have hf : Summable f := hpair.of_norm_bounded (fun p => by
    simp [f, hu, mul_comm, mul_left_comm])
  have hy (h : ℤ) : (∑' p : lagDifference ⁻¹' {h}, f p.val) =
      (innovationCovariance ψ σ h : ℂ) * fourier h x := by
    rw [innovation_covariance_fiber ψ σ hψ, Complex.ofReal_tsum, ← tsum_mul_right]
    apply tsum_congr
    intro p
    have hp : lagDifference p.val = h := p.property
    have hmode := congrArg (fun k : ℤ => fourier k x) hp.symm
    rw [hmode]
    simp only [lagDifference, sub_eq_add_neg, f, u, star_mul, Complex.star_def,
      Complex.conj_ofReal, ← fourier_neg, Complex.ofReal_mul, fourier_add]
    ring
  have hz : (∑' p, f p) = (σ : ℂ) * ((∑' j, u j) * star (∑' j, u j)) := by
    have hconj : (∑' j, star (u j)) = star (∑' j, u j) :=
      ((huSum.hasSum.mapL Complex.conjCLE.toContinuousLinearMap).tsum_eq)
    rw [hf.tsum_prod]
    calc
      _ = ∑' j, ((σ : ℂ) * u j) * (∑' k, star (u k)) := by
        apply tsum_congr
        intro j
        change (∑' k, (σ : ℂ) * (u j * star (u k))) = _
        simp_rw [← mul_assoc, tsum_mul_left]
      _ = _ := by
        rw [tsum_mul_right, tsum_mul_left, hconj, mul_assoc]
  have hfiber := (hf.hasSum.tsum_fiberwise lagDifference).tsum_eq
  simp_rw [hy] at hfiber
  have hs : Summable (fun h : ℤ =>
      (innovationCovariance ψ σ h : ℂ) • (fourier h : C(AddCircle T, ℂ))) :=
    .of_norm (by simpa [norm_smul, fourier_norm] using innovation_covariance_summable ψ σ hψ)
  change ContinuousMap.evalCLM ℂ x
    (∑' h : ℤ, (innovationCovariance ψ σ h : ℂ) • (fourier h : C(AddCircle T, ℂ))) = _
  rw [← (hs.hasSum.mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq]
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [hfiber, hz, Complex.star_def, RCLike.mul_conj]
  rfl

/-- The lag sequence of observed returns, including the fundamental variance
at lag zero. -/
def observedReturnCovariance (γ : ℤ → ℝ) (σF : ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then σF else 0) + (2*γ k - γ (k+1) - γ (k-1))

private theorem pointwise_fourier_series (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (x : AddCircle T) :
    covarianceFourier T γ x = ∑' k, (γ k : ℂ)*fourier k x := by
  have hs : Summable (fun k : ℤ => (γ k : ℂ) • (fourier k : C(AddCircle T, ℂ))) :=
    .of_norm (by simpa [norm_smul, fourier_norm] using hγ)
  exact ((hs.hasSum.mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq).symm

private theorem summable_translate (γ : ℤ → ℝ) (hγ : Summable (fun k => ‖γ k‖))
    (l : ℤ) : Summable (fun k => ‖γ (k+l)‖) :=
  (Equiv.addRight l).summable_iff.mpr hγ

omit [Fact (0 < T)] in
private theorem shifted_fourier_sum (γ : ℤ → ℝ) (l : ℤ) (x : AddCircle T) :
    (∑' k : ℤ, (γ (k+l) : ℂ)*fourier k x) =
      fourier (-l) x * ∑' k : ℤ, (γ k : ℂ)*fourier k x := by
  rw [← tsum_mul_left]
  have h := (Equiv.addRight l).tsum_eq
    (fun k : ℤ => fourier (-l) x * ((γ k : ℂ) * fourier k x))
  refine Eq.trans (tsum_congr fun k => ?_) h
  change (γ (k+l) : ℂ) * fourier k x =
    fourier (-l) x * ((γ (k+l) : ℂ)*fourier (k+l) x)
  rw [show fourier (-l) x * ((γ (k+l) : ℂ)*fourier (k+l) x) =
      (γ (k+l) : ℂ) * (fourier (-l) x * fourier (k+l) x) by ring, ← fourier_add]
  rw [show -l+(k+l)=k by omega]

/-- Absolute summability survives differencing and the additional white noise. -/
theorem observed_return_covariance_summable (γ : ℤ → ℝ) (σF : ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) :
    Summable (fun k => ‖observedReturnCovariance γ σF k‖) := by
  have hd : Summable (fun k : ℤ => ‖if k = 0 then σF else 0‖) := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro k hk
    by_contra hn
    exact hk (by simp [show k ≠ 0 from hn])
  have hu := (hγ.mul_left 2).add (summable_translate γ hγ 1)
  have hv := hd.add (hu.add (summable_translate γ hγ (-1)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hv
  change ‖observedReturnCovariance γ σF k‖ ≤ ‖if k = 0 then σF else 0‖ +
    (2*‖γ k‖ + ‖γ (k+1)‖ + ‖γ (k + -1)‖)
  unfold observedReturnCovariance
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← sub_eq_add_neg]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_sub_le _ _).trans (by simp [norm_mul])

/-- The observed-return spectrum equals the fundamental spectrum plus
the pricing-error spectrum multiplied by the exact differencing gain. -/
theorem observed_return_fourier_symbol (γ : ℤ → ℝ) (σF : ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (x : AddCircle T) :
    covarianceFourier T (observedReturnCovariance γ σF) x =
      (σF : ℂ) + (‖(1 : ℂ)-fourier 1 x‖ : ℂ)^2 * covarianceFourier T γ x := by
  let f := fun k : ℤ => (γ k : ℂ)*fourier k x
  let g := fun k : ℤ => (γ (k+1) : ℂ)*fourier k x
  let h := fun k : ℤ => (γ (k-1) : ℂ)*fourier k x
  let δ := fun k : ℤ => if k = 0 then (σF : ℂ) else 0
  have hf : Summable f := hγ.of_norm_bounded (fun k => by simp [f, fourier_apply])
  have hg : Summable g := (summable_translate γ hγ 1).of_norm_bounded
    (fun k => by simp [g, fourier_apply])
  have hh : Summable h := (summable_translate γ hγ (-1)).of_norm_bounded
    (fun k => by simp [h, fourier_apply, sub_eq_add_neg])
  have hd : Summable δ := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro k hk
    by_contra hn
    exact hk (by simp [δ, show k ≠ 0 from hn])
  have hexp (k : ℤ) : (observedReturnCovariance γ σF k : ℂ)*fourier k x =
      δ k + ((2 : ℂ)*f k-g k-h k) := by
    by_cases hk : k = 0
    · subst k
      simp [observedReturnCovariance, δ, f, g, h]
    · simp [observedReturnCovariance, hk, δ, f, g, h]
      ring
  rw [pointwise_fourier_series _ (observed_return_covariance_summable γ σF hγ), pointwise_fourier_series γ hγ]
  simp_rw [hexp]
  rw [hd.tsum_add (((hf.mul_left 2).sub hg).sub hh), ((hf.mul_left 2).sub hg).tsum_sub hh,
    (hf.mul_left 2).tsum_sub hg, tsum_mul_left]
  have hdSum : (∑' k, δ k) = (σF : ℂ) := by simp [δ]
  have hgSum := shifted_fourier_sum γ 1 x
  have hhSum := shifted_fourier_sum γ (-1) x
  change (∑' k, g k) = _ at hgSum
  change (∑' k, h k) = _ at hhSum
  rw [hdSum, hgSum, hhSum, neg_neg]
  let w := fourier (1 : ℤ) x
  have hw : ‖w‖ = 1 := by rw [show w = fourier 1 x from rfl, fourier_apply, Circle.norm_coe]
  have h1 : fourier (-1) x = star w := fourier_neg
  have h2 : w * star w = 1 := by
    rw [Complex.star_def, RCLike.mul_conj, hw]
    norm_num
  have hg' : (‖(1 : ℂ)-w‖ : ℂ)^2 = (1-w)*(1-star w) := by
    exact_mod_cast (show ((‖(1 : ℂ)-w‖ : ℂ)^2) = (1-w)*(1-star w) from
      (RCLike.mul_conj (1-w)).symm.trans (by simp only [map_sub, map_one]; rfl))
  rw [h1, ← show w = fourier 1 x from rfl, hg']
  linear_combination -(∑' k : ℤ, f k) * h2

/-- Stationary covariance of the infinite causal filter is symmetric. -/
theorem innovation_covariance_even (ψ : ℕ → ℝ) (σ : ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (h : ℤ) :
    innovationCovariance ψ σ (-h) = innovationCovariance ψ σ h := by
  classical
  have hprod := hψ.mul_of_nonneg (hψ.mul_right ‖σ‖) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs : Summable (Function.uncurry
      (fun j k : ℕ => if (j : ℤ)-k = h then ψ j*(ψ k*σ) else 0)) :=
    hprod.of_norm_bounded (fun p => by
      dsimp [Function.uncurry]
      split <;> simp [mul_nonneg])
  unfold innovationCovariance
  rw [← hs.tsum_comm]
  apply tsum_congr
  intro j
  apply tsum_congr
  intro k
  have hiff : ((j : ℤ)-k = -h) ↔ ((k : ℤ)-j = h) := by omega
  simp only [hiff]
  split
  · ring
  · rfl

/-- The exact symbol and its band for the stationary observed-return law.
The input transfer equation is the stable model identity (1-P)H=1. -/
theorem observed_innovation_filter_symbol (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖))
    (P : AddCircle T → ℂ) (m σe σF : ℝ) (hm : 0 < m) (he : 0 ≤ σe)
    (hP : ∀ x, ‖P x‖ ≤ 1-m)
    (htransfer : ∀ x,
      (1-P x) * (∑' j : ℕ, (ψ j : ℂ) * fourier (j : ℤ) x) = 1) :
    let γ := observedReturnCovariance (innovationCovariance ψ σe) σF
    let a : C(AddCircle T, ℝ) := ⟨fun x => (covarianceFourier T γ x).re,
      Complex.continuous_re.comp (covarianceFourier T γ).continuous⟩
    (∀ x, covarianceFourier T γ x = (a x : ℂ)) ∧
    (∀ x, a x = σF + ‖(1 : ℂ)-fourier 1 x‖^2*(σe/‖(1 : ℂ)-P x‖^2)) ∧
    (∀ x, a x ∈ Icc σF (σF + 4*σe/m^2)) := by
  intro γ a
  have hformula (x : AddCircle T) :
      covarianceFourier T γ x =
        ((σF + ‖(1 : ℂ)-fourier 1 x‖^2*(σe/‖(1 : ℂ)-P x‖^2) : ℝ) : ℂ) := by
    dsimp only [γ]
    rw [observed_return_fourier_symbol _ _ (innovation_covariance_summable ψ σe hψ),
      innovation_covariance_fourier ψ σe hψ]
    have hn := congrArg norm (htransfer x)
    rw [norm_mul, norm_one] at hn
    have hd : ‖(1 : ℂ)-P x‖ ≠ 0 := by
      intro h
      rw [h, zero_mul] at hn
      norm_num at hn
    have hi : ‖∑' j : ℕ, (ψ j : ℂ) * fourier (j : ℤ) x‖ = ‖(1 : ℂ)-P x‖⁻¹ := by
      rw [← one_div, eq_div_iff hd, mul_comm, hn]
    rw [hi]
    push_cast
    ring
  have hra (x : AddCircle T) : a x = σF + ‖(1 : ℂ)-fourier 1 x‖^2*(σe/‖(1 : ℂ)-P x‖^2) := by
    change (covarianceFourier T γ x).re = _
    rw [hformula, Complex.ofReal_re]
  refine ⟨fun x => (hformula x).trans (by rw [hra]), hra, fun x => ?_⟩
  rw [hra]
  exact observed_return_symbol_interval (fourier 1 x) (P x) m σe σF
    (by rw [fourier_apply, Circle.norm_coe]) hm (hP x) he

/-- The lag formula has the evenness required by the Toeplitz likelihood. -/
theorem observed_return_covariance_even (γ : ℤ → ℝ) (σF : ℝ)
    (hγ : ∀ k, γ (-k) = γ k) (k : ℤ) :
    observedReturnCovariance γ σF (-k) = observedReturnCovariance γ σF k := by
  simp only [observedReturnCovariance, neg_eq_zero, hγ]
  rw [show -k+1 = -(k-1) by omega, show -k-1 = -(k+1) by omega, hγ, hγ]
  ring

/-- Apply the derived return lag formula to the Gaussian filter on its
original innovation probability space. -/
theorem actual_observed_return_section {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σe : NNReal)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σe) μ)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖))
    (F : ℤ → Ω → ℝ) (σF : ℝ) (hF : ∀ t, MemLp (F t) 2 μ)
    (hnews : ∀ s t, cov[F s, F t; μ] = if s=t then σF else 0)
    (hcross : ∀ i j, cov[F i, ((∑' k : ℕ, ψ k • innov (j-(k : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ); μ] = 0)
    (n : ℕ) (offset : ℤ) :
    let X := fun t : ℤ => ((∑' j : ℕ, ψ j • innov (t-(j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    let Y := observedReturn X F
    (fun i j : Fin n => cov[Y (offset+i.val), Y (offset+j.val); μ]) =
      covarianceSection n (observedReturnCovariance (innovationCovariance ψ σe) σF) := by
  intro X Y
  apply covariance_section_eq_of_stationary μ Y _
  intro i j
  have hX (t : ℤ) : MemLp (X t) 2 μ := Lp.memLp _
  have hC := (centered_gaussian_filter_law μ innov σe hind hLaw ψ hψ).2.2
  change cov[observedReturn X F i, observedReturn X F j; μ] = _
  rw [observed_return_covariance μ X F (innovationCovariance ψ σe) σF hX hF hC hcross hnews]
  simp [observedReturnCovariance, sub_eq_zero]

end Toeplitz

section Pilot

/-- Exact finite truncation of the geometric correction kernel. -/
theorem pilot_kernel_truncation (r d : ℝ) (hd : d ≠ 0) (hsep : d-r ≠ 0) (j N : ℕ) :
    r^j/(d-r) = (∑ k ∈ Finset.range N, r^(j+k)/d^(k+1)) +
      (r/d)^N * (r^j/(d-r)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ (r/d)]
    calc
      _ = (∑ k ∈ Finset.range N, r^(j+k)/d^(k+1)) +
          (r/d)^N * (r^j/(d-r)) := ih
      _ = _ := by
        rw [pow_add r j N, pow_succ d N, div_pow]
        field_simp [hd, hsep]
        ring

/-- The implemented correction uses available fitted post-restriction moments. -/
noncomputable def fittedPilotCorrection (moments : ℕ → ℝ) (j N : ℕ) (d : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, moments (j+k)/d^(k+1)

/-- Separate the fitted tap error and omitted geometric tail. -/
theorem fitted_pilot_correction_error (est truth : ℕ → ℝ) (j N : ℕ)
    (d target e tail : ℝ) (hd : 0 < d)
    (htaps : ∀ k < N, |est (j+k)-truth (j+k)| ≤ e)
    (htail : |fittedPilotCorrection truth j N d-target| ≤ tail) :
    |fittedPilotCorrection est j N d-target| ≤
      (∑ k ∈ Finset.range N, (d^(k+1))⁻¹)*e + tail := by
  have hf := Paper1Revision24.weighted_record_error (Finset.range N)
    (fun k => (d^(k+1))⁻¹) (fun k => truth (j+k)) (fun k => est (j+k))
    (fittedPilotCorrection truth j N d-target) e tail
    (fun _ _ => by positivity) (fun k hk => htaps k (Finset.mem_range.mp hk)) htail
  simp_rw [fittedPilotCorrection, div_eq_inv_mul, mul_sub] at hf ⊢
  rw [Finset.sum_sub_distrib] at hf
  convert hf using 2
  ring

/-- The omitted correction terms have a geometric tail, uniformly over
moment order, for the actual population moments. -/
theorem pilot_population_tail (ν : Measure ℝ) [IsFiniteMeasure ν]
    (j N : ℕ) (b μ d : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hμ : 0 < μ) (hd : b+μ ≤ d) (hν : ∀ᵐ r ∂ν, r ∈ Icc 0 b) :
    let moment := fun k : ℕ => ∫ r : ℝ, r^k ∂ν
    |fittedPilotCorrection moment j N d - ∫ r, r^j/(d-r) ∂ν| ≤
      ν.real univ * ((b/d)^N/μ) := by
  intro moment
  have hd₀ : 0 < d := by linarith
  have hm (k : ℕ) : Integrable (fun r : ℝ => r^k) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hν] with r hr
    rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]
    exact pow_le_one₀ hr.1 (hr.2.trans hb₁)
  have hc : Integrable (fun r : ℝ => r^j/(d-r)) ν := by
    have hmeas : Measurable (fun r : ℝ => r^j/(d-r)) := by fun_prop
    apply Integrable.of_bound hmeas.aestronglyMeasurable (1/μ)
    filter_upwards [hν] with r hr
    have hsep : μ ≤ d-r := by linarith only [hd, hr.2]
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hr.1 _) (hμ.le.trans hsep))]
    exact div_le_div₀ zero_le_one (pow_le_one₀ hr.1 (hr.2.trans hb₁)) hμ hsep
  have hf (k : ℕ) : Integrable (fun r : ℝ => r^(j+k)/d^(k+1)) ν := (hm (j+k)).div_const _
  unfold fittedPilotCorrection
  simp_rw [moment, ← integral_div]
  rw [← integral_finsetSum _ (fun k _ => hf k),
    ← integral_sub (integrable_finsetSum _ (fun k _ => hf k)) hc, ← Real.norm_eq_abs]
  rw [mul_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hν] with r hr
  have hsep : μ ≤ d-r := by linarith only [hd, hr.2]
  have hsep₀ := hμ.trans_le hsep
  have hgeom := pilot_kernel_truncation r d hd₀.ne' hsep₀.ne' j N
  have he : (∑ k ∈ Finset.range N, r^(j+k)/d^(k+1)) - r^j/(d-r) =
      -((r/d)^N * (r^j/(d-r))) := by linarith only [hgeom]
  rw [he, norm_neg, Real.norm_of_nonneg (mul_nonneg
    (pow_nonneg (div_nonneg hr.1 hd₀.le) _) (div_nonneg (pow_nonneg hr.1 _) hsep₀.le))]
  have hrpow := pow_le_pow_left₀ (div_nonneg hr.1 hd₀.le)
    (div_le_div_of_nonneg_right hr.2 hd₀.le) N
  have hfrac := div_le_div₀ zero_le_one (pow_le_one₀ (n := j) hr.1 (hr.2.trans hb₁)) hμ hsep
  rw [show (b/d)^N/μ = (b/d)^N*(1/μ) by ring]
  exact mul_le_mul hrpow hfrac (div_nonneg (pow_nonneg hr.1 _) hsep₀.le) (by positivity)

/-- The finite correction computed from either record's fitted taps is
substituted into the equilibrium removal identity. -/
noncomputable def removedPilotMoment (pre post : ℕ → ℝ) (j N : ℕ) (a d d' : ℝ) : ℝ :=
  pre j - ((d-a)/(d'-a)) *
    (post j + (d'-d) * fittedPilotCorrection post j N d)

/-- Lipschitz estimate for the actual ratio in the on-event
post-restriction budget formula. -/
theorem fitted_budget_ratio_error (v V w W m u ev ew : ℝ) (hm : 0 < m)
    (hw : m ≤ w) (hW : m ≤ W) (hV : |V| ≤ u)
    (hv : |v-V| ≤ ev) (he : |w-W| ≤ ew) :
    |v/w-V/W| ≤ ev/m + u*ew/m^2 := by
  have hw' := hm.trans_le hw
  have hW' := hm.trans_le hW
  rw [show v/w-V/W = (v-V)/w + V*(W-w)/(w*W) by
    field_simp [hw'.ne', hW'.ne']; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hw']
    exact div_le_div₀ ((abs_nonneg _).trans hv) hv hm hw
  · rw [abs_div, abs_mul, abs_sub_comm W w, abs_of_pos (mul_pos hw' hW')]
    apply div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hV) ((abs_nonneg _).trans he))
      (mul_le_mul hV he (abs_nonneg _) ((abs_nonneg _).trans hV)) (by positivity)
    simpa only [pow_two] using mul_le_mul hw hW hm.le hw'.le

private theorem mul_error (x X y Y bx byy ex ey : ℝ)
    (hx : |x-X| ≤ ex) (hy : |y-Y| ≤ ey) (hbX : |X| ≤ bx) (hby : |y| ≤ byy) :
    |x*y-X*Y| ≤ ex*byy + bx*ey := by
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul hx hby (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul hbX hy (abs_nonneg _) ((abs_nonneg _).trans hbX)))

/-- The corrected moment is certified from the two tap and root events.
The errors eC and eRatio are the finite correction and dealer-ratio radii. -/
theorem removed_pilot_moment_error (fittedPre fittedPost : ℕ → ℝ) (j N : ℕ)
    (a d d' D D' pre post C ePre ePost ed ed' eC eRatio bC bSlope bRatio bRetained : ℝ)
    (hPre : |fittedPre j - pre| ≤ ePre) (hPost : |fittedPost j - post| ≤ ePost)
    (hd : |d-D| ≤ ed) (hd' : |d'-D'| ≤ ed')
    (hC : |fittedPilotCorrection fittedPost j N d - C| ≤ eC)
    (hbC : |fittedPilotCorrection fittedPost j N d| ≤ bC)
    (hbSlope : |D'-D| ≤ bSlope)
    (hRatio : |(d-a)/(d'-a)-(D-a)/(D'-a)| ≤ eRatio)
    (hbRatio : |(D-a)/(D'-a)| ≤ bRatio)
    (hbRetained : |fittedPost j + (d'-d) * fittedPilotCorrection fittedPost j N d| ≤ bRetained) :
    |removedPilotMoment fittedPre fittedPost j N a d d' -
      (pre - ((D-a)/(D'-a))*(post+(D'-D)*C))| ≤
      ePre + (eRatio*bRetained + bRatio*(ePost + ((ed+ed')*bC + bSlope*eC))) := by
  have hs : |(d'-d)-(D'-D)| ≤ ed+ed' := by
    rw [show (d'-d)-(D'-D) = (d'-D')-(d-D) by ring]
    exact (abs_sub _ _).trans (add_le_add hd' hd |>.trans_eq (add_comm _ _))
  have ht := mul_error (d'-d) (D'-D) _ C _ _ _ _ hs hC hbSlope hbC
  have hretained : |(fittedPost j + (d'-d)*fittedPilotCorrection fittedPost j N d) -
      (post+(D'-D)*C)| ≤ ePost + ((ed+ed')*bC + bSlope*eC) := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hPost ht)
  have hremoved := mul_error _ _ _ _ _ _ _ _ hRatio hretained hbRatio hbRetained
  unfold removedPilotMoment
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hPre hremoved)

/-- Combine the correction error and the error from using the fitted
pre-restriction root in the actual population transform. -/
theorem fitted_pilot_correction_at_fitted_root (ν : Measure ℝ) [IsFiniteMeasure ν]
    (est truth : ℕ → ℝ) (j N : ℕ) (b μ D d e tail ed : ℝ)
    (hb : b ≤ 1) (hμ : 0 < μ) (hD : b+μ ≤ D) (hd : b+μ ≤ d) (hd0 : 0 < d)
    (hν : ∀ᵐ r ∂ν, r ∈ Icc 0 b)
    (hroot : |d-D| ≤ ed)
    (htaps : ∀ k < N, |est (j+k)-truth (j+k)| ≤ e)
    (htail : |fittedPilotCorrection truth j N d - ∫ r, r^j/(d-r) ∂ν| ≤ tail) :
    |fittedPilotCorrection est j N d - ∫ r, r^j/(D-r) ∂ν| ≤
      ((∑ k ∈ Finset.range N, (d^(k+1))⁻¹)*e + tail) + ν.real univ/μ^2*ed := by
  apply (abs_sub_le _ (∫ r, r^j/(d-r) ∂ν) _).trans
  apply add_le_add (fitted_pilot_correction_error est truth j N d _ e tail hd0 htaps htail)
  exact (pilot_correction_root_lipschitz ν j b μ d D hb hμ hd hD hν).trans
    (mul_le_mul_of_nonneg_left hroot (by positivity))

/-- The manuscript budget functional evaluated at the reconstructed
transform total and fitted principal root. -/
noncomputable def uniformCutBudget (θ total : ℝ) (Q : ℝ → ℝ) (root : ℝ) : ℝ :=
  1 - θ*total*Q root

/-- Budget and ceiling guarantees on the joint transform and root event. -/
theorem uniform_cut_decision_on_event (θ total fittedTotal D d Etotal Eroot Btotal Bfit ceiling : ℝ)
    (Q : ℝ → ℝ) (htotal : |fittedTotal-total| ≤ Etotal)
    (hroot : |Q d-Q D| ≤ Eroot) (hBtotal : |total| ≤ Btotal) (hBfit : |Q d| ≤ Bfit) :
    let budget := uniformCutBudget θ total Q D
    let fittedBudget := uniformCutBudget θ fittedTotal Q d
    let radius := |θ| *(Etotal*Bfit + Btotal*Eroot)
    |fittedBudget-budget| ≤ radius ∧
      (ceilingDecision fittedBudget radius ceiling = some true → budget < ceiling) ∧
      (ceilingDecision fittedBudget radius ceiling = some false → ceiling < budget) := by
  intro budget fittedBudget radius
  have he : |fittedBudget-budget| ≤ radius := by
    change |(1-θ*fittedTotal*Q d)-(1-θ*total*Q D)| ≤ _
    rw [show (1-θ*fittedTotal*Q d)-(1-θ*total*Q D) =
      -θ*(fittedTotal*Q d-total*Q D) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (mul_error _ _ _ _ _ _ _ _ htotal hroot hBtotal hBfit)
      (abs_nonneg _)
  exact ⟨he, ceiling_decision_sound _ _ _ _ he⟩

/-- The pilot uses the first autoregressive tap to recover the dealer root,
projected to the manuscript's admissible interval. -/
def fittedDealerRoot (a lo hi firstTap : ℝ) : ℝ :=
  max lo (min hi (1 + a - firstTap))

theorem fitted_dealer_root_error (a lo hi fit truth D e : ℝ)
    (hD : D = 1+a-truth) (hlo : lo ≤ D) (hhi : D ≤ hi)
    (hfit : |fit-truth| ≤ e) : |fittedDealerRoot a lo hi fit - D| ≤ e := by
  have hinterval := abs_le.mp hfit
  have hl : D-e ≤ 1+a-fit := by linarith [hinterval.2]
  have hh : 1+a-fit ≤ D+e := by linarith [hinterval.1]
  have he : 0 ≤ e := (abs_nonneg _).trans hfit
  unfold fittedDealerRoot
  apply abs_le.mpr
  constructor
  · have he' := le_max_right lo (min hi (1+a-fit))
    have hb : D-e ≤ min hi (1+a-fit) := le_min (by linarith) hl
    linarith [hb.trans he']
  · have hb : max lo (min hi (1+a-fit)) ≤ D+e :=
      max_le (by linarith) ((min_le_right _ _).trans hh)
    linarith

/-- Effective population taps reconstructed from the fitted autoregression. -/
noncomputable def fittedDealerMoment (a : ℝ) (κ : ℝ → ℝ)
    (root tap : ℝ) (j : ℕ) : ℝ :=
  (tap - if j = 0 then a/root else 0) / κ root

/-- Finite-tap extraction from the actual fitted Yule–Walker vector gives
the projected dealer-root confidence bound. -/
theorem record_dealer_root_error {n depth l : ℕ} (hl : 0 < l)
    (y : EuclideanSpace ℝ (Fin n)) (truth : EuclideanSpace ℝ (Fin l))
    (a lo hi D e : ℝ) (hD : D = 1+a-truth ⟨0,hl⟩)
    (hlo : lo ≤ D) (hhi : D ≤ hi)
    (hfit : ‖recordYuleWalker n depth l y-truth‖ ≤ e) :
    |fittedDealerRoot a lo hi (recordYuleWalker n depth l y ⟨0,hl⟩)-D| ≤ e := by
  apply fitted_dealer_root_error a lo hi _ _ D e hD hlo hhi
  have hc := PiLp.norm_apply_le (recordYuleWalker n depth l y-truth) (⟨0,hl⟩ : Fin l)
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hc.trans hfit

/-- Convert the fitted autoregression and root into effective moments.
The two denominators are controlled by the branch margins for the root
and the equilibrium impact. -/
theorem fitted_dealer_moment_error (a d D tap truth er et m v ek U : ℝ) (κ : ℝ → ℝ)
    (j : ℕ) (hm : 0 < m) (hv : 0 < v) (hd : m ≤ d) (hD : m ≤ D)
    (hkd : v ≤ κ d) (hkD : v ≤ κ D) (hroot : |d-D| ≤ er)
    (hfit : |tap-truth| ≤ et) (hκ : |κ d-κ D| ≤ ek)
    (hU : |truth - if j = 0 then a/D else 0| ≤ U) :
    |fittedDealerMoment a κ d tap j - fittedDealerMoment a κ D truth j| ≤
      (et + |a| * er/m^2)/v + U*ek/v^2 := by
  have hshift : |(if j = 0 then a/d else 0) - (if j = 0 then a/D else 0)| ≤
      |a| * er/m^2 := by
    by_cases hj : j = 0
    · simpa only [hj, ite_true, sub_self, abs_zero, zero_div, zero_add] using
        fitted_budget_ratio_error a a d D m |a| 0 er hm hd hD le_rfl
          (by simp) hroot
    · simp only [hj, ite_false, sub_self, abs_zero]
      have he : 0 ≤ er := (abs_nonneg _).trans hroot
      positivity
  have hn : |(tap - if j = 0 then a/d else 0) -
      (truth - if j = 0 then a/D else 0)| ≤ et + |a| * er/m^2 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hfit hshift)
  exact fitted_budget_ratio_error _ _ _ _ v U _ ek hv hkd hkD hU hn hκ

end Pilot

section Slit

/-- The Möbius factor that sends the original slit to a centered slit. -/
noncomputable def centerSlit (a : ℝ) (z : ℂ) : ℂ := (z-a)/(1-(a : ℂ)*z)

private theorem center_slit_denominator (a : ℝ) (ha : |a| < 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1-(a : ℂ)*z ≠ 0 := by
  intro h
  have he : (a : ℂ)*z = 1 := sub_eq_zero.mp h |>.symm
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at hn
  have hl := mul_le_of_le_one_right (abs_nonneg a) hz
  linarith

/-- The exact disk-preservation identity for the slit-centering map. -/
theorem center_slit_disk_identity (a : ℝ) (z : ℂ) :
    ‖(1 : ℂ)-(a : ℂ)*z‖^2 - ‖z-(a : ℂ)‖^2 = (1-a^2)*(1-‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im]
  ring

theorem center_slit_maps_disk (a : ℝ) (ha : |a| < 1) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖centerSlit a z‖ < 1 := by
  have hf : 0 < 1-a^2 := by nlinarith only [(sq_lt_sq (a := a) (b := (1 : ℝ))).mpr (by simpa using ha)]
  have hg : 0 < 1-‖z‖^2 := by nlinarith only [(sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz]
  have he := center_slit_disk_identity a z
  have hlt : ‖z-(a : ℂ)‖ < ‖(1 : ℂ)-(a : ℂ)*z‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    linarith only [he, mul_pos hf hg]
  rw [centerSlit, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (center_slit_denominator a ha z hz.le))).mpr hlt

theorem center_slit_inverse (a : ℝ) (ha : |a| < 1) (z : ℂ) (hz : ‖z‖ < 1) :
    centerSlit (-a) (centerSlit a z) = z := by
  have hden := center_slit_denominator a ha z hz.le
  have ha' : |-a| < 1 := by simpa using ha
  have hden' := center_slit_denominator (-a) ha' (centerSlit a z)
    (center_slit_maps_disk a ha z hz).le
  rw [centerSlit, div_eq_iff hden']
  simp only [centerSlit, Complex.ofReal_neg]
  have hdenComm : (1 : ℂ)-z*(a : ℂ) ≠ 0 := by simpa [mul_comm] using hden
  field_simp [hden, hdenComm]
  ring

/-- The manuscript's centering parameter maps the two original endpoints
to the two endpoints of the symmetric slit. -/
theorem center_slit_endpoints (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    let a := b / (1+Real.sqrt (1-b^2))
    0 < a ∧ a < 1 ∧ centerSlit a 0 = -(a : ℂ) ∧ centerSlit a (b : ℂ) = (a : ℂ) := by
  intro a
  let s := Real.sqrt (1-b^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have hd : 0 < 1+s := by linarith
  have ha : 0 < a := div_pos hb hd
  have ha1 : a < 1 := (div_lt_one hd).2 (by linarith)
  have hrel : b-a = a*(1-a*b) := by
    change b-b/(1+s) = (b/(1+s))*(1-(b/(1+s))*b)
    field_simp [hd.ne']
    linear_combination hs2
  have hnorm : ‖(b : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, abs_of_pos hb] using hb1.le
  have hden := center_slit_denominator a (by rwa [abs_of_pos ha]) (b : ℂ) hnorm
  refine ⟨ha, ha1, by simp [centerSlit], ?_⟩
  rw [centerSlit, div_eq_iff hden]
  exact_mod_cast hrel

/-- Holomorphy of the first map in the annulus construction on the open disk. -/
theorem center_slit_differentiable (a : ℝ) (ha : |a| < 1) :
    DifferentiableOn ℂ (centerSlit a) {z : ℂ | ‖z‖ < 1} := by
  intro z hz
  have hn := center_slit_denominator a ha z (le_of_lt (show ‖z‖ < 1 from hz))
  have hnum : DifferentiableAt ℂ (fun w : ℂ => w-(a : ℂ)) z := by fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ => 1-(a : ℂ)*w) z := by fun_prop
  exact (hnum.div hden hn).differentiableWithinAt

/-- The slit excluded from the domain of the exterior Joukowski inverse. -/
def centeredRealSlit (a : ℝ) : Set ℂ := {w | ∃ x : ℝ, |x| ≤ a ∧ (x : ℂ) = w}

noncomputable def exteriorJoukowski (a : ℝ) (v : ℂ) : ℂ :=
  (a : ℂ)/2 * (v+v⁻¹)

/-- The single-valued exterior branch obtained by selecting the unique
solution with modulus greater than one. -/
noncomputable def exteriorJoukowskiInverse (a : ℝ) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ v, 1 < ‖v‖ ∧ exteriorJoukowski a v = w then h.choose else 0

private theorem exterior_inverse_spec (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hw : w ∉ centeredRealSlit a) :
    1 < ‖exteriorJoukowskiInverse a w‖ ∧
      exteriorJoukowski a (exteriorJoukowskiInverse a w) = w := by
  have h : ∃ v, 1 < ‖v‖ ∧ exteriorJoukowski a v = w :=
    (joukowski_exterior_unique a ha w hw).exists
  simp only [exteriorJoukowskiInverse, dite_eq_left h]
  exact h.choose_spec

private theorem exterior_avoids_slit (a : ℝ) (ha : 0 < a) (v : ℂ) (hv : 1 < ‖v‖) :
    exteriorJoukowski a v ∉ centeredRealSlit a := by
  rintro ⟨x, hx, he⟩
  have hh := distance_to_centered_slit a x ha hx v hv.le
  change _ ≤ ‖exteriorJoukowski a v - (x : ℂ)‖ at hh
  rw [he, sub_self, norm_zero] at hh
  have hp : 0 < a/(2*‖v‖)*(‖v‖-1)^2 :=
    mul_pos (div_pos ha (by positivity)) (pow_pos (sub_pos.mpr hv) 2)
  exact (not_le_of_gt hp) hh

/-- The exterior branch is holomorphic on the whole complement of the
centered slit. This constructs the second map in the annulus proof. -/
theorem exterior_joukowski_inverse_holomorphic (a : ℝ) (ha : 0 < a) :
    DifferentiableOn ℂ (exteriorJoukowskiInverse a) (centeredRealSlit a)ᶜ := by
  intro w hw
  let v := exteriorJoukowskiInverse a w
  have hv : 1 < ‖v‖ := (exterior_inverse_spec a ha w hw).1
  have he : exteriorJoukowski a v = w := (exterior_inverse_spec a ha w hw).2
  have hv0 : v ≠ 0 := by
    intro h
    have heq : ‖v‖ = 0 := h ▸ norm_zero
    rw [heq] at hv
    norm_num at hv
  have hp : HasStrictDerivAt (exteriorJoukowski a) ((a : ℂ)/2*(1-(v^2)⁻¹)) v := by
    have hs : HasStrictDerivAt (fun u : ℂ => u+u⁻¹) (1-(v^2)⁻¹) v := by
      rw [sub_eq_add_neg]
      exact (hasStrictDerivAt_id v).add (hasStrictDerivAt_inv hv0)
    change HasStrictDerivAt (fun u : ℂ => (a : ℂ)/2*(u+u⁻¹)) _ v
    exact hs.const_mul ((a : ℂ)/2)
  have hp0 : ((a : ℂ)/2*(1-(v^2)⁻¹)) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (by norm_num)) ?_
    intro h
    have hEq := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_inv, norm_pow] at hEq
    have hv2 : 1 < ‖v‖^2 := one_lt_pow₀ hv (by decide)
    exact (ne_of_gt (inv_lt_one_of_one_lt₀ hv2)) hEq
  have hnear : ∀ᶠ u in 𝓝 v, 1 < ‖u‖ := (continuous_norm.continuousAt.tendsto.eventually
    (lt_mem_nhds hv))
  have hinv : ∀ᶠ u in 𝓝 v, exteriorJoukowskiInverse a (exteriorJoukowski a u) = u := by
    filter_upwards [hnear] with u hu
    have hslit := exterior_avoids_slit a ha u hu
    obtain ⟨q, _, huniq⟩ := joukowski_exterior_unique a ha (exteriorJoukowski a u) hslit
    exact (huniq _ (exterior_inverse_spec a ha _ hslit)).trans (huniq u ⟨hu, rfl⟩).symm
  have hderiv := hp.to_local_left_inverse hp0 hinv
  rw [he] at hderiv
  exact hderiv.hasDerivAt.differentiableAt.differentiableWithinAt

/-- The finite polynomial estimator used in the Hardy upper bound has
error at most the coefficient `ℓ²` error times the Hardy coefficient norm
plus the uniform approximation bias times mass. -/
theorem hardy_polynomial_record_error (ν : Measure ℝ) [IsFiniteMeasure ν] (N : ℕ)
    (w err : Fin N → ℝ) (d b bias : ℝ)
    (hν : ∀ᵐ r ∂ν, r ∈ Icc 0 b) (hb : b ≤ 1) (hd : b < d)
    (happrox : ∀ r ∈ Icc 0 b, |(∑ k : Fin N, w k*r^k.val) - (d-r)⁻¹| ≤ bias) :
    |(∑ k : Fin N, w k*((∫ r : ℝ, r^k.val ∂ν)+err k)) -
      ∫ r : ℝ, (d-r)⁻¹ ∂ν| ≤
      Real.sqrt (∑ k, (w k)^2)*Real.sqrt (∑ k, (err k)^2) + bias*ν.real univ := by
  have hm (k : Fin N) : Integrable (fun r : ℝ => r^k.val) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hν] with r hr
    rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]
    exact pow_le_one₀ hr.1 (hr.2.trans hb)
  have hi : Integrable (fun r : ℝ => (d-r)⁻¹) ν := by
    have hm' : Measurable (fun r : ℝ => (d-r)⁻¹) := by fun_prop
    apply Integrable.of_bound hm'.aestronglyMeasurable (d-b)⁻¹
    filter_upwards [hν] with r hr
    have hs := sub_pos.mpr hd
    have hk := sub_le_sub_left hr.2 d
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hs.le.trans hk))]
    exact (inv_le_inv₀ (hs.trans_le hk) hs).mpr hk
  have he : |∑ k, w k*err k| ≤
      Real.sqrt (∑ k, (w k)^2)*Real.sqrt (∑ k, (err k)^2) := by
    have hw : 0 ≤ ∑ k, (w k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE : 0 ≤ ∑ k, (err k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two, ← pow_two, sq_abs, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hE]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ w err
  have hnoise : (∑ k, w k*((∫ r : ℝ, r^k.val ∂ν)+err k)) =
      (∑ k, w k*err k) + ∫ r : ℝ, ∑ k, w k*r^k.val ∂ν := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← integral_const_mul]
    rw [add_comm, integral_finsetSum _ (fun k _ => (hm k).const_mul (w k))]
  rw [hnoise, add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [← integral_sub (integrable_finsetSum _ (fun k _ => (hm k).const_mul (w k))) hi,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (hν.mono happrox)

end Slit

section Whitening

open scoped Matrix.Norms.L2Operator MatrixOrder

private theorem hermitian_operator_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ‖A‖ = ‖fun i => hA.eigenvalues i‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rfl

private theorem positive_inverse_operator_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (m : ℝ) (hm : 0 < m)
    (hband : ∀ i, m ≤ hA.isHermitian.eigenvalues i) : ‖A⁻¹‖ ≤ m⁻¹ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal hA.isHermitian.eigenvalues
  let E := Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : A = U * D * star U := by
    simpa [D, U, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hED : E * D = 1 := by
    simp only [E, D, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun i =>
      inv_mul_cancel₀ (hA.eigenvalues_pos i).ne')).trans Matrix.diagonal_one
  have hinv : A⁻¹ = U * E * star U := by
    apply Matrix.inv_eq_left_inv
    rw [hdiag]
    calc
      _ = U * E * (star U * U) * D * star U := by noncomm_ring
      _ = U * (E * D) * star U := by rw [hU]; noncomm_ring
      _ = _ := by rw [hED, mul_one, hU']
  rw [hinv]
  change ‖((hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * E) *
    (↑(star hA.isHermitian.eigenvectorUnitary) : Matrix (Fin n) (Fin n) ℝ)‖ ≤ _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  change ‖Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹)‖ ≤ _
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm.le)).2
  intro i
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hA.eigenvalues_pos i).le)]
  exact (inv_le_inv₀ (hA.eigenvalues_pos i) hm).mpr (hband i)

 /-- Uniform absolute spectral bound for the whitened Gaussian likelihood
quadratic form, derived from the two finite covariance bounds. -/
theorem gaussian_likelihood_whitened_bound {n : ℕ} (S A B : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hA : A.PosDef) (hB : B.PosDef) (m M : ℝ) (hm : 0 < m)
    (hSn : ‖S‖ ≤ M)
    (hAl : ∀ i, m ≤ hA.isHermitian.eigenvalues i)
    (hBl : ∀ i, m ≤ hB.isHermitian.eigenvalues i)
    (H : (CFC.sqrt S * ((1/2 : ℝ) • (A⁻¹-B⁻¹)) * CFC.sqrt S).IsHermitian) (i : Fin n) :
    |H.eigenvalues i| ≤ M/m := by
  let C := CFC.sqrt S
  let D := (1/2 : ℝ) • (A⁻¹-B⁻¹)
  have hC : C.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hCS : ‖C‖ * ‖C‖ = ‖S‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hC.eq, CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have hD : ‖D‖ ≤ m⁻¹ := by
    have hbound := (norm_sub_le A⁻¹ B⁻¹).trans
      (add_le_add (positive_inverse_operator_norm_le A hA m hm hAl)
        (positive_inverse_operator_norm_le B hB m hm hBl))
    change ‖(1/2 : ℝ) • (A⁻¹-B⁻¹)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    linarith
  have hEig : |H.eigenvalues i| ≤ ‖C*D*C‖ := by
    rw [← Real.norm_eq_abs, hermitian_operator_norm H]
    exact norm_le_pi_norm _ i
  calc
    _ ≤ ‖C*D*C‖ := hEig
    _ ≤ (‖C‖*‖D‖)*‖C‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖C‖*m⁻¹)*‖C‖ := by gcongr
    _ = ‖S‖*m⁻¹ := by rw [← hCS]; ring
    _ ≤ M/m := by rw [div_eq_mul_inv]; gcongr

/-- Almost-sure normalized Gaussian log likelihood ratio on actual dependent
prefixes, with the uniform concentration constant obtained from covariance bands. -/
theorem gaussian_prefix_log_likelihood_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (hY : ∀ n, Measurable (Y n))
    (A B : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n, (A n).PosDef) (hB : ∀ n, (B n).PosDef)
    (hLaw : ∀ n, μ.map (Y n) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (B n))
    (m M rate : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hAband : ∀ n i, m ≤ (hA n).isHermitian.eigenvalues i)
    (hBband : ∀ n i, (hB n).isHermitian.eigenvalues i ∈ Icc m M)
    (hKL : Tendsto (fun n => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (B n))
      (multivariateGaussian 0 (A n))).toReal / (n : ℝ)) atTop (𝓝 rate)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((Y n ω ⬝ᵥ ((1/2 : ℝ) • ((A n)⁻¹-(B n)⁻¹)) *ᵥ Y n ω) +
        (Real.log (A n).det - Real.log (B n).det) / 2) / (n : ℝ))
        atTop (𝓝 rate) := by
  let D := fun n => (1/2 : ℝ) • ((A n)⁻¹-(B n)⁻¹)
  let bias := fun n => (Real.log (A n).det - Real.log (B n).det) / 2
  have hD n : (D n).IsHermitian :=
    ((hA n).isHermitian.inv.sub (hB n).isHermitian.inv).smul (by simp)
  have hBn n : ‖B n‖ ≤ M := by
    rw [hermitian_operator_norm (hB n).isHermitian]
    apply (pi_norm_le_iff_of_nonneg hM.le).2
    intro i
    have hb := hBband n i
    rw [Real.norm_of_nonneg (hm.le.trans hb.1)]
    exact hb.2
  have hEig n (H : (CFC.sqrt (B n) * D n * CFC.sqrt (B n)).IsHermitian) i :
      |H.eigenvalues i| ≤ M/m :=
    gaussian_likelihood_whitened_bound (B n) (A n) (B n) (hB n).posSemidef
      (hA n) (hB n) m M hm (hBn n) (hAband n) (fun j => (hBband n j).1) H i
  have hmean : Tendsto (fun n => ((B n * D n).trace + bias n) / (n : ℝ)) atTop (𝓝 rate) := by
    refine hKL.congr (fun n => ?_)
    rw [Paper1Revision26.gaussian_record_trace_logdet_kl (A n) (B n) (hA n) (hB n)]
    have hInv : B n * (B n)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB n).det_pos.ne')
    simp only [D, bias, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm (B n) (A n)⁻¹, hInv, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  exact gaussian_prefix_likelihood_limit μ Y hY B D (fun n => (hB n).posSemidef) hD hLaw
    bias (M/m) rate (div_pos hM hm) hEig hmean

/-- Almost-sure Whittle limit with no additional finite-section spectral
assumptions. The nested prefixes have the indicated stationary Gaussian law. -/
theorem gaussian_prefix_whittle_of_symbols {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) [Fact (0 < T)]
    (γ η : ℤ → ℝ) (hγ : Summable (fun k => ‖γ k‖)) (hη : Summable (fun k => ‖η k‖))
    (hγeven : ∀ k, γ (-k) = γ k) (hηeven : ∀ k, η (-k) = η k)
    (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ))
    (hb : ∀ x, covarianceFourier T η x = (b x : ℂ))
    (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (haBand : ∀ x, a x ∈ Icc m M) (hbBand : ∀ x, b x ∈ Icc m M)
    (Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (hY : ∀ n, Measurable (Y n))
    (hLaw : ∀ n, μ.map (Y n) = multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n η)) :
    let A := fun n => covarianceSection n γ
    let B := fun n => covarianceSection n η
    let rate := (((∫ x, b x * (a x)⁻¹ ∂AddCircle.haarAddCircle) - 1 -
      (∫ x, Real.log (b x) ∂AddCircle.haarAddCircle) +
      (∫ x, Real.log (a x) ∂AddCircle.haarAddCircle))/2)
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((Y n ω ⬝ᵥ ((1/2 : ℝ) • ((A n)⁻¹-(B n)⁻¹)) *ᵥ Y n ω) +
        (Real.log (A n).det - Real.log (B n).det) / 2) / (n : ℝ))
        atTop (𝓝 rate) := by
  intro A B rate
  have hAA n := covariance_section_symmetric γ hγeven n
  have hBB n := covariance_section_symmetric η hηeven n
  have hAband n i := covariance_eigenvalues_in_symbol_band γ hγ a ha m M haBand (hAA n) i
  have hBband n i := covariance_eigenvalues_in_symbol_band η hη b hb m M hbBand (hBB n) i
  have hA n : (A n).PosDef := (hAA n).posDef_iff_eigenvalues_pos.mpr
    (fun i => hm.trans_le (hAband n i).1)
  have hB n : (B n).PosDef := (hBB n).posDef_iff_eigenvalues_pos.mpr
    (fun i => hm.trans_le (hBband n i).1)
  exact gaussian_prefix_log_likelihood_ratio μ Y hY A B hA hB hLaw m M rate hm hM
    (fun n i => (hAband n i).1) hBband
    (whittle_kl_of_symbols γ η hγ hη hγeven hηeven a b ha hb m M hm hM.le haBand hbBand)

/-- The paper's observed-return Whittle limit, using the exact differenced
innovation covariance and the common fundamental variance. -/
theorem observed_filter_whittle_likelihood {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) [Fact (0 < T)]
    (ψ₀ ψ₁ : ℕ → ℝ) (hψ₀ : Summable (fun k => ‖ψ₀ k‖)) (hψ₁ : Summable (fun k => ‖ψ₁ k‖))
    (P₀ P₁ : AddCircle T → ℂ) (m σ₀ σ₁ σF : ℝ)
    (hm : 0 < m) (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) (hσF : 0 < σF)
    (hP₀ : ∀ x, ‖P₀ x‖ ≤ 1-m) (hP₁ : ∀ x, ‖P₁ x‖ ≤ 1-m)
    (hT₀ : ∀ x, (1-P₀ x) * (∑' j : ℕ, (ψ₀ j : ℂ)*fourier (j : ℤ) x) = 1)
    (hT₁ : ∀ x, (1-P₁ x) * (∑' j : ℕ, (ψ₁ j : ℂ)*fourier (j : ℤ) x) = 1)
    (Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (hY : ∀ n, Measurable (Y n))
    (hLaw : ∀ n, μ.map (Y n) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (observedReturnCovariance (innovationCovariance ψ₁ σ₁) σF))) :
    let γ₀ := observedReturnCovariance (innovationCovariance ψ₀ σ₀) σF
    let γ₁ := observedReturnCovariance (innovationCovariance ψ₁ σ₁) σF
    let A := fun n => covarianceSection n γ₀
    let B := fun n => covarianceSection n γ₁
    let a := fun (P : AddCircle T → ℂ) σ x =>
      σF + ‖(1 : ℂ)-fourier 1 x‖^2*(σ/‖(1 : ℂ)-P x‖^2)
    let rate := (((∫ x, a P₁ σ₁ x * (a P₀ σ₀ x)⁻¹ ∂AddCircle.haarAddCircle) - 1 -
      (∫ x, Real.log (a P₁ σ₁ x) ∂AddCircle.haarAddCircle) +
      (∫ x, Real.log (a P₀ σ₀ x) ∂AddCircle.haarAddCircle))/2)
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((Y n ω ⬝ᵥ ((1/2 : ℝ) • ((A n)⁻¹-(B n)⁻¹)) *ᵥ Y n ω) +
        (Real.log (A n).det - Real.log (B n).det) / 2) / (n : ℝ))
        atTop (𝓝 rate) := by
  intro γ₀ γ₁ A B a rate
  let a₀ : C(AddCircle T, ℝ) := ⟨fun x => (covarianceFourier T γ₀ x).re,
    Complex.continuous_re.comp (covarianceFourier T γ₀).continuous⟩
  let a₁ : C(AddCircle T, ℝ) := ⟨fun x => (covarianceFourier T γ₁ x).re,
    Complex.continuous_re.comp (covarianceFourier T γ₁).continuous⟩
  have hs₀ := observed_innovation_filter_symbol ψ₀ hψ₀ P₀ m σ₀ σF hm hσ₀ hP₀ hT₀
  have hs₁ := observed_innovation_filter_symbol ψ₁ hψ₁ P₁ m σ₁ σF hm hσ₁ hP₁ hT₁
  let M := σF + 4 * max σ₀ σ₁ / m^2
  have hM : 0 < M := add_pos_of_pos_of_nonneg hσF
    (div_nonneg (mul_nonneg (by norm_num) (hσ₀.trans (le_max_left ..))) (sq_nonneg m))
  have hband₀ (x : AddCircle T) : a₀ x ∈ Icc σF M :=
    ⟨(hs₀.2.2 x).1, (hs₀.2.2 x).2.trans (by dsimp [M]; gcongr; exact le_max_left ..)⟩
  have hband₁ (x : AddCircle T) : a₁ x ∈ Icc σF M :=
    ⟨(hs₁.2.2 x).1, (hs₁.2.2 x).2.trans (by dsimp [M]; gcongr; exact le_max_right ..)⟩
  have h := gaussian_prefix_whittle_of_symbols μ T γ₀ γ₁
    (observed_return_covariance_summable _ _ (innovation_covariance_summable ψ₀ σ₀ hψ₀))
    (observed_return_covariance_summable _ _ (innovation_covariance_summable ψ₁ σ₁ hψ₁))
    (observed_return_covariance_even _ _ (innovation_covariance_even ψ₀ σ₀ hψ₀))
    (observed_return_covariance_even _ _ (innovation_covariance_even ψ₁ σ₁ hψ₁))
    a₀ a₁ hs₀.1 hs₁.1 σF M hσF hM hband₀ hband₁ Y hY hLaw
  have he₀ (x : AddCircle T) : a₀ x = a P₀ σ₀ x := hs₀.2.1 x
  have he₁ (x : AddCircle T) : a₁ x = a P₁ σ₁ x := hs₁.2.1 x
  simpa only [he₀, he₁] using h

/-- Identify the law of a centered Gaussian record from its covariance
entries, so the finite-law input to the likelihood theorem can be verified
on the same sample space as the original return process. -/
theorem centered_gaussian_record_law_of_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (Y : Fin n → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hgauss : HasGaussianLaw (fun ω => WithLp.toLp 2 (fun i => Y i ω)) μ)
    (hmean : (∫ ω, WithLp.toLp 2 (fun i => Y i ω) ∂μ : EuclideanSpace ℝ (Fin n)) = 0)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (hc : ∀ i j, cov[Y i, Y j; μ] = S i j) :
    μ.map (fun ω => WithLp.toLp 2 (fun i => Y i ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S := by
  let := hgauss.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    exact (integral_map hgauss.aemeasurable aestronglyMeasurable_id).trans hmean
  · ext x y
    rw [covarianceBilin_apply_pi hY, covarianceBilin_multivariateGaussian hS]
    simp only [hc, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The centered finite observed-return law under independent fundamental
increments and the infinite stationary innovation filter. -/
theorem actual_observed_return_gaussian_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σe σF : NNReal)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σe) μ)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖))
    (F : ℤ → Ω → ℝ) (hFund : iIndepFun F μ)
    (hFundLaw : ∀ t, HasLaw (F t) (gaussianReal 0 σF) μ)
    (n : ℕ) (offset : ℤ)
    (hS : (covarianceSection n
      (observedReturnCovariance (innovationCovariance ψ σe) σF)).PosSemidef) :
    let X := fun t : ℤ => ((∑' j : ℕ, ψ j • innov (t-(j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    (IndepFun (fun ω t => F t ω) (fun ω t => X t ω) μ) →
    μ.map (fun ω => WithLp.toLp 2 (fun i : Fin n => observedReturn X F (offset+i.val) ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (observedReturnCovariance (innovationCovariance ψ σe) σF)) := by
  intro X hIndependent
  let Y := fun i : Fin n => observedReturn X F (offset+i.val)
  have hXm (t : ℤ) : MemLp (X t) 2 μ := Lp.memLp _
  have hFm (t : ℤ) : MemLp (F t) 2 μ := by
    apply (hFundLaw t).memLp
    exact IsGaussian.memLp_two_id
  have hFzero (t : ℤ) : (∫ ω, F t ω ∂μ) = 0 := by
    rw [(hFundLaw t).integral_eq, integral_id_gaussianReal]
  have hFnews (s t : ℤ) : cov[F s, F t; μ] = if s=t then (σF : ℝ) else 0 := by
    by_cases h : s=t
    · subst t
      rw [ite_eq_left rfl, covariance_self, (hFundLaw s).variance_eq]
      · exact variance_fun_id_gaussianReal
      · exact (hFundLaw s).aemeasurable
    · rw [ite_eq_right h]
      exact (hFund.indepFun h).covariance_eq_zero (hFm s) (hFm t)
  have hcross (i j : ℤ) : cov[F i, X j; μ] = 0 := by
    apply (hIndependent.comp (φ := fun f : ℤ → ℝ => f i) (ψ := fun x : ℤ → ℝ => x j)
      (by fun_prop) (by fun_prop)).covariance_eq_zero (hFm i) (hXm j)
  have hX := centered_gaussian_filter_law μ innov σe hind hLaw ψ hψ
  let times := fun i : Fin (n+1) => offset-1+(i.val : ℤ)
  have hxDiff : HasGaussianLaw (fun ω (i : Fin n) =>
      X (offset+i.val) ω-X (offset+i.val-1) ω) μ := by
    have h := hX.1.hasGaussianLaw_increments (t := times)
    have he (i : Fin n) : times i.succ = offset+i.val := by dsimp [times]; omega
    have hf (i : Fin n) : times i.castSucc = offset+i.val-1 := by dsimp [times]; omega
    simpa only [he,hf] using h
  have hfVec : HasGaussianLaw (fun ω (i : Fin n) => F (offset+i.val) ω) μ := by
    have hi : Function.Injective (fun i : Fin n => offset+(i.val : ℤ)) := by
      intro i j h
      apply Fin.ext
      change offset + (i.val : ℤ) = offset + (j.val : ℤ) at h
      exact_mod_cast add_left_cancel h
    exact (hFund.precomp hi).hasGaussianLaw (fun i => ⟨(hFundLaw (offset+i.val)).aemeasurable,
      by rw [(hFundLaw (offset+i.val)).map_eq]; infer_instance⟩)
  have hIn : IndepFun (fun ω (i : Fin n) => F (offset+i.val) ω)
      (fun ω (i : Fin n) => X (offset+i.val) ω-X (offset+i.val-1) ω) μ :=
    by
      simpa only [Function.comp_def] using hIndependent.comp
        (φ := fun (f : ℤ → ℝ) (i : Fin n) => f (offset+i.val))
        (ψ := fun (x : ℤ → ℝ) (i : Fin n) => x (offset+i.val)-x (offset+i.val-1))
        (by fun_prop) (by fun_prop)
  have hg : HasGaussianLaw (fun ω => WithLp.toLp 2 (fun i : Fin n => Y i ω)) μ := by
    let toEuclidean := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
    exact (iIndepFun.hasGaussianLaw_fun_add hfVec hxDiff hIn).map toEuclidean
  have hy (i : Fin n) : MemLp (Y i) 2 μ :=
    (hFm _).add ((hXm _).sub (hXm _))
  have hy0 (i : Fin n) : (∫ ω, Y i ω ∂μ) = 0 := by
    let t := offset+(i.val : ℤ)
    change (∫ ω, (F t + (X t-X (t-1))) ω ∂μ) = _
    have h1 : (1 : ENNReal) ≤ 2 := by norm_num
    have hz (s : ℤ) : (∫ ω, X s ω ∂μ) = 0 := hX.2.1 s
    have hDiff : (∫ ω, (X t-X (t-1)) ω ∂μ) =
        (∫ ω, X t ω ∂μ) - ∫ ω, X (t-1) ω ∂μ :=
      integral_sub ((hXm t).integrable h1) ((hXm (t-1)).integrable h1)
    calc
      _ = (∫ ω, F t ω ∂μ) + ∫ ω, (X t-X (t-1)) ω ∂μ :=
        integral_add ((hFm t).integrable h1) (((hXm t).sub (hXm (t-1))).integrable h1)
      _ = _ := by rw [hDiff, hFzero, hz, hz, sub_zero, add_zero]
  have hMean : (∫ ω, WithLp.toLp 2 (fun i : Fin n => Y i ω) ∂μ : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i
    let ev : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    change ev (∫ ω, WithLp.toLp 2 (fun i => Y i ω) ∂μ) = 0
    rw [← ev.integral_comp_comm hg.integrable]
    exact hy0 i
  have hc := actual_observed_return_section μ innov σe hind hLaw ψ hψ F σF hFm hFnews hcross n offset
  exact centered_gaussian_record_law_of_covariance μ Y hy hg hMean _ hS
    (fun i j => congrFun (congrFun hc i) j)

/-- The normalized likelihood ratio on the nested observed-return record
constructed from the independent Gaussian fundamental and pricing innovations. -/
theorem actual_observed_return_whittle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) [Fact (0 < T)]
    (innov : ℤ → Lp ℝ 2 μ) (σ₀ σ₁ σF : NNReal) (hFpos : 0 < (σF : ℝ))
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ₁) μ)
    (ψ₀ ψ₁ : ℕ → ℝ) (hψ₀ : Summable (fun k => ‖ψ₀ k‖)) (hψ₁ : Summable (fun k => ‖ψ₁ k‖))
    (P₀ P₁ : AddCircle T → ℂ) (m : ℝ) (hm : 0 < m)
    (hP₀ : ∀ x, ‖P₀ x‖ ≤ 1-m) (hP₁ : ∀ x, ‖P₁ x‖ ≤ 1-m)
    (hT₀ : ∀ x, (1-P₀ x) * (∑' j : ℕ, (ψ₀ j : ℂ)*fourier (j : ℤ) x) = 1)
    (hT₁ : ∀ x, (1-P₁ x) * (∑' j : ℕ, (ψ₁ j : ℂ)*fourier (j : ℤ) x) = 1)
    (F : ℤ → Ω → ℝ) (hFund : iIndepFun F μ)
    (hFundLaw : ∀ t, HasLaw (F t) (gaussianReal 0 σF) μ)
    (hFm : ∀ t, Measurable (F t)) (offset : ℤ) :
    let X := fun t : ℤ => ((∑' j : ℕ, ψ₁ j • innov (t-(j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    let Y := fun n ω => WithLp.toLp 2 (fun i : Fin n => observedReturn X F (offset+i.val) ω)
    let A := fun n => covarianceSection n (observedReturnCovariance (innovationCovariance ψ₀ σ₀) σF)
    let B := fun n => covarianceSection n (observedReturnCovariance (innovationCovariance ψ₁ σ₁) σF)
    let a := fun (P : AddCircle T → ℂ) (σ : ℝ) x =>
      (σF : ℝ) + ‖(1 : ℂ)-fourier 1 x‖^2*(σ/‖(1 : ℂ)-P x‖^2)
    let rate := (((∫ x, a P₁ σ₁ x * (a P₀ σ₀ x)⁻¹ ∂AddCircle.haarAddCircle) - 1 -
      (∫ x, Real.log (a P₁ σ₁ x) ∂AddCircle.haarAddCircle) +
      (∫ x, Real.log (a P₀ σ₀ x) ∂AddCircle.haarAddCircle))/2)
    IndepFun (fun ω t => F t ω) (fun ω t => X t ω) μ →
      ∀ᵐ ω ∂μ, Tendsto (fun n =>
        ((Y n ω ⬝ᵥ ((1/2 : ℝ) • ((A n)⁻¹-(B n)⁻¹)) *ᵥ Y n ω) +
          (Real.log (A n).det - Real.log (B n).det) / 2) / (n : ℝ))
          atTop (𝓝 rate) := by
  intro X Y A B a rate hIndependent
  have hXm (t : ℤ) : Measurable (X t) := (Lp.stronglyMeasurable
    (∑' j : ℕ, ψ₁ j • innov (t-(j : ℤ)) : Lp ℝ 2 μ)).measurable
  have hY n : Measurable (Y n) := by
    dsimp [Y, observedReturn]
    fun_prop
  let γ := observedReturnCovariance (innovationCovariance ψ₁ σ₁) σF
  let sym : C(AddCircle T, ℝ) := ⟨fun x => (covarianceFourier T γ x).re,
    Complex.continuous_re.comp (covarianceFourier T γ).continuous⟩
  have hsym := observed_innovation_filter_symbol ψ₁ hψ₁ P₁ m σ₁ σF hm σ₁.coe_nonneg hP₁ hT₁
  have hB n : (B n).PosSemidef :=
    (observed_return_section_spectral_band γ
      (observed_return_covariance_summable _ _ (innovation_covariance_summable ψ₁ σ₁ hψ₁))
      sym P₁ m σ₁ σF hm σ₁.coe_nonneg hFpos hP₁ hsym.1 hsym.2.1
      (covariance_section_symmetric γ (observed_return_covariance_even _ _
        (innovation_covariance_even ψ₁ σ₁ hψ₁)) n)).1.posSemidef
  exact observed_filter_whittle_likelihood μ T ψ₀ ψ₁ hψ₀ hψ₁ P₀ P₁ m σ₀ σ₁ σF
    hm σ₀.coe_nonneg σ₁.coe_nonneg hFpos hP₀ hP₁ hT₀ hT₁ Y hY
    (fun n => actual_observed_return_gaussian_law μ innov σ₁ σF hind hLaw ψ₁ hψ₁ F hFund
      hFundLaw n offset (hB n) hIndependent)

end Whitening

end Paper1Revision31
