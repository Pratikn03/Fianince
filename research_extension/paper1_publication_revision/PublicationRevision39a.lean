import PublicationRevision31

/-!
# Revision 39a: Toeplitz sections of continuous symbols

For a continuous real symbol `a` on the circle (Haar probability measure),
the Toeplitz section `T_n(a)` has entries given by the Fourier coefficients
of `a`. No summability of the coefficients is assumed. This file proves the
quadratic-form representation, the spectral band, the operator-norm bound
`‖T_n(a)‖ ≤ ‖a‖∞`, uniform approximation by even real trigonometric
polynomials, and the normalized mixed trace limit
`n⁻¹ tr (T_n(b) T_n(a)^k) → ∫ b a^k` for even continuous symbols.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix InnerProductSpace ComplexConjugate

namespace Paper1Revision39

open Paper1Revision27 Paper1Revision29 Paper1Revision30

section Coefficients

variable {T : ℝ} [Fact (0 < T)]

/-- The complex Fourier coefficient of a continuous complex function on the circle. -/
noncomputable def cCoeff (a : C(AddCircle T, ℂ)) (k : ℤ) : ℂ :=
  ∫ x, fourier (-k) x * a x ∂AddCircle.haarAddCircle

/-- The complexification of a real continuous function on the circle. -/
noncomputable def toComplexMap (a : C(AddCircle T, ℝ)) : C(AddCircle T, ℂ) :=
  ⟨fun x => (a x : ℂ), Complex.continuous_ofReal.comp a.continuous⟩

omit [Fact (0 < T)] in
@[simp] theorem toComplexMap_apply (a : C(AddCircle T, ℝ)) (x : AddCircle T) :
    toComplexMap a x = (a x : ℂ) := rfl

/-- Real lag coefficients of a real continuous symbol. -/
noncomputable def symbolCoeff (a : C(AddCircle T, ℝ)) (k : ℤ) : ℝ :=
  (cCoeff (toComplexMap a) k).re

/-- The finite Toeplitz section of a continuous real symbol. -/
noncomputable def toeplitzSection (n : ℕ) (a : C(AddCircle T, ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  covarianceSection n (symbolCoeff a)

private theorem integrable_cont (f : C(AddCircle T, ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mode (k : ℤ) (f : C(AddCircle T, ℂ)) :
    Integrable (fun x => fourier (-k) x * f x) AddCircle.haarAddCircle :=
  (by fun_prop : Continuous fun x => fourier (-k) x * f x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem cCoeff_sub (a b : C(AddCircle T, ℂ)) (k : ℤ) :
    cCoeff (a - b) k = cCoeff a k - cCoeff b k := by
  unfold cCoeff
  rw [← integral_sub (integrable_mode k a) (integrable_mode k b)]
  congr 1
  funext x
  simp [mul_sub]

theorem symbolCoeff_sub (a b : C(AddCircle T, ℝ)) (k : ℤ) :
    symbolCoeff (a - b) k = symbolCoeff a k - symbolCoeff b k := by
  have h : toComplexMap (a - b) = toComplexMap a - toComplexMap b := by
    ext x
    simp
  simp only [symbolCoeff, h, cCoeff_sub, Complex.sub_re]

/-- Conjugating a coefficient of a real symbol reverses its lag. -/
theorem cCoeff_neg_real (a : C(AddCircle T, ℝ)) (k : ℤ) :
    cCoeff (toComplexMap a) (-k) = conj (cCoeff (toComplexMap a) k) := by
  unfold cCoeff
  rw [← integral_conj]
  congr 1
  funext x
  simp [Complex.conj_ofReal]

theorem symbolCoeff_neg (a : C(AddCircle T, ℝ)) (k : ℤ) :
    symbolCoeff a (-k) = symbolCoeff a k := by
  simp only [symbolCoeff, cCoeff_neg_real, Complex.conj_re]

theorem toeplitzSection_sub (n : ℕ) (a b : C(AddCircle T, ℝ)) :
    toeplitzSection n (a - b) = toeplitzSection n a - toeplitzSection n b := by
  ext i j
  simp [toeplitzSection, covarianceSection, symbolCoeff_sub]

theorem toeplitzSection_isHermitian (n : ℕ) (a : C(AddCircle T, ℝ)) :
    (toeplitzSection n a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, toeplitzSection, covarianceSection]
  rw [← symbolCoeff_neg a ((i.val : ℤ) - j.val)]
  congr 1
  omega

/-! ### Mode coefficients (re-proved; the Revision 31 versions are private). -/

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

theorem cCoeff_fourier (j k : ℤ) :
    cCoeff (fourier (T := T) j) k = if j = k then 1 else 0 := by
  rw [cCoeff, ← mode_coefficient_integral, mode_coefficient_fourier]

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

/-- The quadratic form of a continuous-symbol Toeplitz section is the
symbol integrated against the squared record polynomial. -/
private theorem toeplitz_quadratic_integral {n : ℕ} (a : C(AddCircle T, ℝ)) (v : Fin n → ℝ) :
    v ⬝ᵥ (toeplitzSection n a *ᵥ v) =
      ∫ x, ‖recordPolynomial (T := T) v x‖^2 * a x ∂AddCircle.haarAddCircle := by
  have h := weighted_record_polynomial (T := T) v (toComplexMap a)
  have hre : (∫ x, ‖recordPolynomial (T := T) v x‖^2 * a x ∂AddCircle.haarAddCircle) =
      (∫ x, (star (recordPolynomial v x) * recordPolynomial v x) * toComplexMap a x
        ∂AddCircle.haarAddCircle).re := by
    have hi : Integrable (fun x => star (recordPolynomial (T := T) v x) *
        recordPolynomial v x * toComplexMap a x) AddCircle.haarAddCircle :=
      (by fun_prop : Continuous fun x => star (recordPolynomial (T := T) v x) *
        recordPolynomial v x * toComplexMap a x).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [← RCLike.re_eq_complex_re, ← integral_re hi]
    congr 1
    funext x
    simp only [toComplexMap_apply, RCLike.re_eq_complex_re]
    have hz : star (recordPolynomial (T := T) v x) * recordPolynomial v x =
        ((‖recordPolynomial (T := T) v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hz, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, h]
  simp only [dotProduct, Matrix.mulVec, toeplitzSection, covarianceSection, Finset.mul_sum,
    Complex.re_sum]
  simp_rw [mode_coefficient_integral]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_ofReal_mul]
  simp only [symbolCoeff, cCoeff]
  ring

/-- Pointwise symbol bounds give exact bounds for every finite quadratic form. -/
theorem toeplitz_quadratic_bounds {n : ℕ} (a : C(AddCircle T, ℝ)) (m M : ℝ)
    (hband : ∀ x, a x ∈ Icc m M) (v : Fin n → ℝ) :
    v ⬝ᵥ (toeplitzSection n a *ᵥ v) ∈ Icc (m * ∑ i, (v i)^2) (M * ∑ i, (v i)^2) := by
  rw [toeplitz_quadratic_integral a v, ← record_energy (T := T) v,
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

/-- The symbol band contains every eigenvalue of every finite section. -/
theorem toeplitz_eigenvalues_in_band {n : ℕ} (a : C(AddCircle T, ℝ)) (m M : ℝ)
    (hband : ∀ x, a x ∈ Icc m M) (i : Fin n) :
    (toeplitzSection_isHermitian n a).eigenvalues i ∈ Icc m M := by
  let hA := toeplitzSection_isHermitian n a
  let v := hA.eigenvectorBasis i
  have hv : ∑ i, (v i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  have h := toeplitz_quadratic_bounds a m M hband (fun j => v j)
  have he : hA.eigenvalues i = (fun j => v j) ⬝ᵥ (toeplitzSection n a *ᵥ fun j => v j) := by
    simpa [v] using hA.eigenvalues_eq i
  simpa [← he, hv] using h

/-- The eigenbasis weights of a second section lie in its symbol band. -/
theorem toeplitz_weights_in_band {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (b : C(AddCircle T, ℝ)) (m M : ℝ)
    (hband : ∀ x, b x ∈ Icc m M) (i : Fin n) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    (star U * toeplitzSection n b * U) i i ∈ Icc m M := by
  intro U
  let v := hA.eigenvectorBasis i
  have hv : ∑ i, (v i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hw : (star U * toeplitzSection n b * U) i i =
      (fun j => v j) ⬝ᵥ (toeplitzSection n b *ᵥ fun j => v j) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, dotProduct, Matrix.mulVec]
    rfl
  rw [hw]
  simpa only [hv, mul_one] using toeplitz_quadratic_bounds b m M hband (fun j => v j)

end Coefficients

section Norms

open scoped Matrix.Norms.L2Operator

variable {T : ℝ} [Fact (0 < T)]

private theorem hermitian_norm_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ‖A‖ = ‖fun i => hA.eigenvalues i‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rfl

/-- The operator norm of a finite section is at most the sup norm of its symbol. -/
theorem toeplitz_opNorm_le (n : ℕ) (a : C(AddCircle T, ℝ)) :
    ‖toeplitzSection n a‖ ≤ ‖a‖ := by
  rw [hermitian_norm_eq (toeplitzSection_isHermitian n a)]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
  have hb : ∀ x, a x ∈ Icc (-‖a‖) ‖a‖ := fun x =>
    abs_le.mp (by simpa only [Real.norm_eq_abs] using a.norm_coe_le_norm x)
  have h := toeplitz_eigenvalues_in_band a _ _ hb i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr h

/-- Normalized traces are bounded by the operator norm, for every record length. -/
theorem normalized_trace_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace / (n : ℝ)| ≤ ‖A‖ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · exact (Paper1Revision25.normalized_matrix_trace_bound n hn A).trans_eq
      (Matrix.cstar_norm_def A).symm

end Norms

/-- Telescoping bound for mixed powers in any normed ring. -/
theorem mixed_power_norm_le {R : Type*} [NormedRing R] (x y x' y' : R) (C : ℝ)
    (hy : ‖y‖ ≤ C) (hx' : ‖x'‖ ≤ C) (hy' : ‖y'‖ ≤ C) :
    ∀ k : ℕ, ‖x' * y' ^ k‖ ≤ C ^ (k + 1) ∧
      ‖x * y ^ k - x' * y' ^ k‖ ≤ ((k : ℝ) + 1) * C ^ k * max ‖x - x'‖ ‖y - y'‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hy
  set δ := max ‖x - x'‖ ‖y - y'‖
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (le_max_left _ _)
  intro k
  induction k with
  | zero => simpa using ⟨hx', le_max_left _ _⟩
  | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have e1 : x' * y' ^ (k + 1) = (x' * y' ^ k) * y' := by rw [pow_succ, mul_assoc]
      have e2 : x * y ^ (k + 1) - x' * y' ^ (k + 1) =
          (x * y ^ k - x' * y' ^ k) * y + (x' * y' ^ k) * (y - y') := by
        rw [pow_succ, pow_succ]; noncomm_ring
      constructor
      · rw [e1]
        calc _ ≤ ‖x' * y' ^ k‖ * ‖y'‖ := norm_mul_le _ _
          _ ≤ C ^ (k + 1) * C := mul_le_mul h1 hy' (norm_nonneg _) (by positivity)
          _ = C ^ (k + 1 + 1) := by ring
      · rw [e2]
        calc _ ≤ ‖(x * y ^ k - x' * y' ^ k) * y‖ + ‖(x' * y' ^ k) * (y - y')‖ := norm_add_le _ _
          _ ≤ ‖x * y ^ k - x' * y' ^ k‖ * ‖y‖ + ‖x' * y' ^ k‖ * ‖y - y'‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ (((k : ℝ) + 1) * C ^ k * δ) * C + C ^ (k + 1) * δ :=
              add_le_add (mul_le_mul h2 hy (norm_nonneg _) (by positivity))
                (mul_le_mul h1 (le_max_right _ _) (norm_nonneg _) (by positivity))
          _ = (((k + 1 : ℕ) : ℝ) + 1) * C ^ (k + 1) * δ := by push_cast; ring

section Approximation

variable {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
private theorem covarianceFourier_eq (γ : ℤ → ℝ) :
    covarianceFourier T γ = ∑' k, (γ k : ℂ) • fourier k := rfl

private theorem summable_of_finite (d : ℤ → ℝ) (hd : (Function.support d).Finite) :
    Summable (fun k => (d k : ℂ) • (fourier k : C(AddCircle T, ℂ))) :=
  summable_of_hasFiniteSupport (hd.subset (fun k hk => by
    intro h0
    apply hk
    simp [show d k = 0 from h0]))

private theorem covarianceFourier_add (d e : ℤ → ℝ) (hd : (Function.support d).Finite)
    (he : (Function.support e).Finite) :
    covarianceFourier T (d + e) = covarianceFourier T d + covarianceFourier T e := by
  rw [covarianceFourier_eq, covarianceFourier_eq, covarianceFourier_eq,
    ← (summable_of_finite d hd).tsum_add (summable_of_finite e he)]
  congr 1
  funext k
  simp [add_smul]

private theorem covarianceFourier_single (k : ℤ) (r : ℝ) :
    covarianceFourier T (fun j => if j = k then r else 0) = (r : ℂ) • fourier k := by
  rw [covarianceFourier_eq, tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

private theorem support_single_finite (k : ℤ) (r : ℝ) :
    (Function.support (fun j : ℤ => if j = k then r else 0)).Finite :=
  (Set.finite_singleton k).subset (fun j hj => by
    by_contra h
    exact hj (by simp [show j ≠ k from h]))

omit [Fact (0 < T)] in
private theorem fourier_neg_point (k : ℤ) (x : AddCircle T) :
    fourier k (-x) = conj (fourier k x) := by
  rw [← fourier_neg, fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- Every complex trigonometric polynomial has an even real trigonometric
polynomial, with finitely many real coefficients, equal to the even real
part of any complex multiple of it. -/
private theorem even_real_part_trig (p : C(AddCircle T, ℂ))
    (hp : p ∈ Submodule.span ℂ (Set.range (@fourier T))) (c : ℂ) :
    ∃ d : ℤ → ℝ, (Function.support d).Finite ∧
      ∀ x, covarianceFourier T d x = ((((c * p x).re + (c * p (-x)).re) / 2 : ℝ) : ℂ) := by
  induction hp using Submodule.span_induction generalizing c with
  | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      let d₁ : ℤ → ℝ := fun j => if j = k then c.re / 2 else 0
      let d₂ : ℤ → ℝ := fun j => if j = -k then c.re / 2 else 0
      refine ⟨d₁ + d₂, (support_single_finite k _).union (support_single_finite (-k) _)
        |>.subset (Function.support_add _ _), fun x => ?_⟩
      rw [covarianceFourier_add d₁ d₂ (support_single_finite k _) (support_single_finite (-k) _),
        covarianceFourier_single, covarianceFourier_single]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        fourier_neg_point, fourier_neg]
      refine Complex.ext ?_ ?_ <;>
        (simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; try ring)
  | zero =>
      refine ⟨0, by simp, fun x => ?_⟩
      rw [covarianceFourier_eq]
      simp
  | add f g _ _ hf hg =>
      obtain ⟨d, hd, hdx⟩ := hf c
      obtain ⟨e, he, hex⟩ := hg c
      refine ⟨d + e, (hd.union he).subset (Function.support_add _ _), fun x => ?_⟩
      rw [covarianceFourier_add d e hd he, ContinuousMap.add_apply, hdx, hex]
      simp only [ContinuousMap.add_apply, mul_add, Complex.add_re]
      push_cast
      ring
  | smul b f _ hf =>
      obtain ⟨d, hd, hdx⟩ := hf (c * b)
      refine ⟨d, hd, fun x => ?_⟩
      rw [hdx]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]

/-- Uniform approximation of an even continuous real symbol by the symbol of
a finitely supported real lag sequence. -/
theorem even_symbol_trig_approx (a : C(AddCircle T, ℝ)) (heven : ∀ x, a (-x) = a x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℤ → ℝ, Summable (fun k => ‖d k‖) ∧ (∀ k, d (-k) = d k) ∧
      ∃ q : C(AddCircle T, ℝ), (∀ x, covarianceFourier T d x = (q x : ℂ)) ∧
        ‖a - q‖ ≤ ε ∧ ∀ n, toeplitzSection n q = covarianceSection n d := by
  let modes := Submodule.span ℂ (Set.range (@fourier T))
  have hdense : toComplexMap a ∈ closure (modes : Set C(AddCircle T, ℂ)) := by
    change toComplexMap a ∈ (modes.topologicalClosure : Set C(AddCircle T, ℂ))
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨p, hp, hdist⟩ := (Metric.mem_closure_iff.1 hdense) ε hε
  obtain ⟨d, hd, hdx⟩ := even_real_part_trig p hp 1
  let q : C(AddCircle T, ℝ) := ⟨fun x => ((p x).re + (p (-x)).re) / 2, by fun_prop⟩
  have hq (x : AddCircle T) : covarianceFourier T d x = (q x : ℂ) := by
    rw [hdx]
    simp [q]
  have hsum : Summable (fun k => ‖d k‖) :=
    summable_of_hasFiniteSupport (hd.subset (fun k hk => by
      intro h0
      apply hk
      simp [show d k = 0 from h0]))
  have hcoef (k : ℤ) : symbolCoeff q k = d k := by
    have hc : toComplexMap q = covarianceFourier T d := by
      ext x
      rw [hq]
      rfl
    have h := Paper1Revision31.covariance_fourier_coefficient (T := T) d hsum k
    simp only [symbolCoeff, cCoeff, hc, h, Complex.ofReal_re]
  refine ⟨d, hsum, fun k => by rw [← hcoef, ← hcoef, symbolCoeff_neg], q, hq, ?_, fun n => ?_⟩
  · have hpt (y : AddCircle T) : |a y - (p y).re| ≤ ε := by
      have h1 : |a y - (p y).re| = |(toComplexMap a y - p y).re| := by simp
      rw [h1]
      refine (Complex.abs_re_le_norm _).trans ?_
      have h2 := ContinuousMap.norm_coe_le_norm (toComplexMap a - p) y
      have h3 : ‖toComplexMap a - p‖ < ε := by rw [← dist_eq_norm]; exact hdist
      exact (h2.trans h3.le)
    refine (ContinuousMap.norm_le _ hε.le).2 fun x => ?_
    rw [Real.norm_eq_abs]
    change |a x - ((p x).re + (p (-x)).re) / 2| ≤ ε
    have e : a x - ((p x).re + (p (-x)).re) / 2 =
        ((a x - (p x).re) + (a (-x) - (p (-x)).re)) / 2 := by rw [heven]; ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (a x - (p x).re) (a (-x) - (p (-x)).re)
    linarith [hpt x, hpt (-x)]
  · ext i j
    simp [toeplitzSection, covarianceSection, hcoef]

end Approximation

section MixedMoments

open scoped Matrix.Norms.L2Operator

variable {T : ℝ} [Fact (0 < T)]

/-- Mixed moments for summable even lag sequences with real symbols. -/
private theorem summable_mixed_moment (d e : ℤ → ℝ) (hd : Summable (fun k => ‖d k‖))
    (he : Summable (fun k => ‖e k‖)) (hde : ∀ k, d (-k) = d k) (hee : ∀ k, e (-k) = e k)
    (q r : C(AddCircle T, ℝ)) (hq : ∀ x, covarianceFourier T d x = (q x : ℂ))
    (hr : ∀ x, covarianceFourier T e x = (r x : ℂ)) (k : ℕ) :
    Tendsto (fun n : ℕ => (covarianceSection n e * covarianceSection n d ^ k).trace / (n : ℝ))
      atTop (𝓝 (∫ x, r x * q x ^ k ∂AddCircle.haarAddCircle)) := by
  have h := full_band_covariance_fourier_trace T (k+1) (Fin.cons e (fun _ : Fin k => d))
    (fun i => Fin.cases he (fun _ => hd) i)
  have hd' : (fun j => d (-j)) = d := funext hde
  have he' : (fun j => e (-j)) = e := funext hee
  convert h using 1
  · funext n
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.prod_cons, List.ofFn_const, List.prod_replicate,
      hd', he']
  · congr 1
    rw [← Complex.ofReal_re (∫ x, r x * q x ^ k ∂AddCircle.haarAddCircle),
      ← integral_complex_ofReal]
    congr 2
    ext x
    simp [Fin.prod_univ_succ, hq, hr]

private theorem integral_abs_le_norm (f : C(AddCircle T, ℝ)) :
    |∫ x, f x ∂AddCircle.haarAddCircle| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Filter.Eventually.of_forall (fun x => f.norm_coe_le_norm x))

/-- The normalized mixed trace limit for continuous even real symbols:
`n⁻¹ tr (T_n(b) T_n(a)^k) → ∫ b a^k` against normalized Haar measure. -/
theorem continuous_mixed_moment_limit (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, a (-x) = a x) (hb : ∀ x, b (-x) = b x) (k : ℕ) :
    Tendsto (fun n : ℕ => (toeplitzSection n b * toeplitzSection n a ^ k).trace / (n : ℝ))
      atTop (𝓝 (∫ x, b x * a x ^ k ∂AddCircle.haarAddCircle)) := by
  apply Paper1Revision25.normalized_trace_limit_of_uniform_approximation
  intro ε hε
  set R : ℝ := ‖a‖ + ‖b‖ + 1 with hR
  have hR1 : 1 ≤ R := by have := norm_nonneg a; have := norm_nonneg b; linarith
  have hRk : 0 < ((k : ℝ) + 1) * R ^ k := by positivity
  set δ : ℝ := min 1 (ε / (((k : ℝ) + 1) * R ^ k)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε hRk)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : ((k : ℝ) + 1) * R ^ k * δ ≤ ε := by
    have := min_le_right 1 (ε / (((k : ℝ) + 1) * R ^ k))
    calc _ ≤ ((k : ℝ) + 1) * R ^ k * (ε / (((k : ℝ) + 1) * R ^ k)) :=
          mul_le_mul_of_nonneg_left this hRk.le
      _ = ε := by field_simp
  obtain ⟨d, hd, hde, q, hq, hqa, hqs⟩ := even_symbol_trig_approx a ha δ hδpos
  obtain ⟨e, he, hee, r, hr, hrb, hrs⟩ := even_symbol_trig_approx b hb δ hδpos
  have hqn : ‖q‖ ≤ R := by
    have := norm_sub_norm_le q a
    rw [norm_sub_rev] at this
    have := norm_nonneg b
    linarith
  have hrn : ‖r‖ ≤ R := by
    have := norm_sub_norm_le r b
    rw [norm_sub_rev] at this
    have := norm_nonneg a
    linarith
  have han : ‖a‖ ≤ R := by have := norm_nonneg b; linarith
  refine ⟨fun n => (toeplitzSection n r * toeplitzSection n q ^ k).trace / (n : ℝ),
    ∫ x, r x * q x ^ k ∂AddCircle.haarAddCircle, ?_, fun n => ?_, ?_⟩
  · simpa only [hqs, hrs] using summable_mixed_moment d e hd he hde hee q r hq hr k
  · rw [← sub_div, ← Matrix.trace_sub]
    refine (normalized_trace_abs_le _).trans ?_
    have h := (mixed_power_norm_le (toeplitzSection n b) (toeplitzSection n a)
      (toeplitzSection n r) (toeplitzSection n q) R
      ((toeplitz_opNorm_le n a).trans han) ((toeplitz_opNorm_le n r).trans hrn)
      ((toeplitz_opNorm_le n q).trans hqn) k).2
    refine h.trans (le_trans ?_ hδε)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← toeplitzSection_sub, ← toeplitzSection_sub]
    exact max_le ((toeplitz_opNorm_le n _).trans hrb) ((toeplitz_opNorm_le n _).trans hqa)
  · have hbn : ‖b‖ ≤ R := by have := norm_nonneg a; linarith
    have h := (mixed_power_norm_le r q b a R hqn hbn han k).2
    have hmax : max ‖r - b‖ ‖q - a‖ ≤ δ :=
      max_le (by rw [norm_sub_rev]; exact hrb) (by rw [norm_sub_rev]; exact hqa)
    have hint : (∫ x, r x * q x ^ k ∂AddCircle.haarAddCircle) -
        (∫ x, b x * a x ^ k ∂AddCircle.haarAddCircle) =
        ∫ x, (r * q ^ k - b * a ^ k) x ∂AddCircle.haarAddCircle := by
      rw [← integral_sub]
      · rfl
      · exact (by fun_prop : Continuous fun x => r x * q x ^ k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (by fun_prop : Continuous fun x => b x * a x ^ k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hint]
    refine (integral_abs_le_norm _).trans (h.trans ?_)
    exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans hδε

end MixedMoments

section SpectralLimits

variable {T : ℝ} [Fact (0 < T)]

private noncomputable def weightedIntegral {m M : ℝ} (a : C(AddCircle T, Icc m M))
    (b : C(AddCircle T, ℝ)) (K : ℝ) (hb : ∀ x, ‖b x‖ ≤ K) : C(Icc m M, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, b x * f (a x) ∂AddCircle.haarAddCircle
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        rw [integral_add]
        · exact (b.continuous.mul (f.continuous.comp a.continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · exact (b.continuous.mul (g.continuous.comp a.continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      map_smul' := by
        intro r f
        change (∫ x, b x * (r * f (a x)) ∂AddCircle.haarAddCircle) =
          r * ∫ x, b x * f (a x) ∂AddCircle.haarAddCircle
        simp_rw [mul_left_comm _ r, ← smul_eq_mul r, integral_smul] }
    K (fun f => by
      change ‖∫ x, b x * f (a x) ∂AddCircle.haarAddCircle‖ ≤ K * ‖f‖
      have hpoint : ∀ x, ‖b x * f (a x)‖ ≤ K * ‖f‖ := fun x => by
        rw [norm_mul]
        exact mul_le_mul (hb x) (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hb x))
      simpa using norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
        (Filter.Eventually.of_forall hpoint))

/-- Weighted reciprocal and logarithmic spectral limits for continuous even
symbols: the first symbol fixes the eigenvalues, the second the weights. -/
theorem continuous_weighted_spectral_limit (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, a (-x) = a x) (hb : ∀ x, b (-x) = b x)
    {m M K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (haBand : ∀ x, a x ∈ Icc m M) (hbK : ∀ x, |b x| ≤ K) :
    let traces := fun n =>
      let U : Matrix (Fin n) (Fin n) ℝ := (toeplitzSection_isHermitian n a).eigenvectorUnitary
      normalizedWeightedTrace (toeplitzSection_isHermitian n a)
        (fun i => toeplitz_eigenvalues_in_band a m M haBand i)
        (fun i => (star U * toeplitzSection n b * U) i i)
    let invFun : C(Icc m M, ℝ) := ⟨fun x => (x : ℝ)⁻¹,
      continuous_subtype_val.inv₀ (fun x => (hm.trans_le x.2.1).ne')⟩
    let logFun : C(Icc m M, ℝ) := ⟨fun x => Real.log x,
      continuous_subtype_val.log (fun x => (hm.trans_le x.2.1).ne')⟩
    Tendsto (fun n => traces n invFun) atTop
        (𝓝 (∫ x, b x * (a x)⁻¹ ∂AddCircle.haarAddCircle)) ∧
      Tendsto (fun n => traces n logFun) atTop
        (𝓝 (∫ x, b x * Real.log (a x) ∂AddCircle.haarAddCircle)) := by
  intro traces invFun logFun
  let ac : C(AddCircle T, Icc m M) := ⟨fun x => ⟨a x, haBand x⟩, a.continuous.subtype_mk _⟩
  let mean := weightedIntegral ac b K (fun x => by rw [Real.norm_eq_abs]; exact hbK x)
  have hbBand : ∀ x, b x ∈ Icc (-K) K := fun x => abs_le.mp (hbK x)
  have htrace n : ‖traces n‖ ≤ K :=
    normalized_weighted_trace_norm_le _ _ _ hK (fun i => abs_le.mpr
      (toeplitz_weights_in_band (toeplitzSection_isHermitian n a) b (-K) K hbBand i))
  have hmean : ‖mean‖ ≤ K := LinearMap.mkContinuous_norm_le _ hK _
  apply inverse_log_limits_of_monomials m M K hm hK traces mean htrace hmean
  intro k
  have hmixed := continuous_mixed_moment_limit a b ha hb k
  convert hmixed using 1
  · funext n
    rw [← Matrix.trace_mul_comm (toeplitzSection n a ^ k)]
    exact (normalized_weighted_monomial_eq (toeplitzSection n a) (toeplitzSection n b)
      (toeplitzSection_isHermitian n a) (fun i => toeplitz_eigenvalues_in_band a m M haBand i)
      k).symm
  · congr 1
    change (∫ x, b x * (((Polynomial.X : Polynomial ℝ)^k).eval (a x : ℝ))
      ∂AddCircle.haarAddCircle) = _
    simp

theorem toeplitzSection_one (n : ℕ) :
    toeplitzSection n (1 : C(AddCircle T, ℝ)) = 1 := by
  have h1 : toComplexMap (1 : C(AddCircle T, ℝ)) = fourier 0 := by
    ext x
    simp
  ext i j
  simp only [toeplitzSection, covarianceSection, symbolCoeff, h1, cCoeff_fourier,
    Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hij : (0 : ℤ) ≠ (i.val : ℤ) - j.val := by
      intro h0
      exact h (Fin.ext (by omega))
    simp [h, hij]

/-- Sections of a continuous symbol with a positive band are positive definite. -/
theorem toeplitzSection_posDef (n : ℕ) (a : C(AddCircle T, ℝ)) {m M : ℝ} (hm : 0 < m)
    (haBand : ∀ x, a x ∈ Icc m M) : (toeplitzSection n a).PosDef :=
  (toeplitzSection_isHermitian n a).posDef_iff_eigenvalues_pos.mpr
    (fun i => hm.trans_le (toeplitz_eigenvalues_in_band a m M haBand i).1)

/-- **Inverse trace limit.** For continuous even real symbols in a common
positive band, `n⁻¹ tr (T_n(a)⁻¹ T_n(b)) → ∫ b / a`. -/
theorem continuous_inverse_trace_limit (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, a (-x) = a x) (hb : ∀ x, b (-x) = b x)
    {m M : ℝ} (hm : 0 < m) (haBand : ∀ x, a x ∈ Icc m M) (hbBand : ∀ x, b x ∈ Icc m M) :
    Tendsto (fun n : ℕ => ((toeplitzSection n a)⁻¹ * toeplitzSection n b).trace / (n : ℝ))
      atTop (𝓝 (∫ x, b x / a x ∂AddCircle.haarAddCircle)) := by
  have hM : 0 ≤ M := hm.le.trans (haBand 0).1 |>.trans (haBand 0).2
  have hbK : ∀ x, |b x| ≤ M := fun x =>
    (abs_of_nonneg (hm.le.trans (hbBand x).1)).trans_le (hbBand x).2
  have h := (continuous_weighted_spectral_limit a b ha hb hm hM haBand hbK).1
  simp only [div_eq_mul_inv]
  refine h.congr (fun n => ?_)
  exact (normalized_inverse_trace_eq (toeplitzSection n a) (toeplitzSection n b)
    (toeplitzSection_posDef n a hm haBand) hm
    (fun i => toeplitz_eigenvalues_in_band a m M haBand i)).symm

/-- **Log-determinant limit (Szegő).** For a continuous even real symbol in a
positive band, `n⁻¹ log det T_n(a) → ∫ log a`. -/
theorem continuous_logdet_limit (a : C(AddCircle T, ℝ)) (ha : ∀ x, a (-x) = a x)
    {m M : ℝ} (hm : 0 < m) (haBand : ∀ x, a x ∈ Icc m M) :
    Tendsto (fun n : ℕ => Real.log (toeplitzSection n a).det / (n : ℝ))
      atTop (𝓝 (∫ x, Real.log (a x) ∂AddCircle.haarAddCircle)) := by
  have h := (continuous_weighted_spectral_limit a 1 ha (fun _ => rfl) hm zero_le_one haBand
    (fun _ => by simp)).2
  simp only [ContinuousMap.one_apply, one_mul] at h
  refine h.congr (fun n => ?_)
  rw [normalized_logdet_eq_eigen_trace (toeplitzSection_posDef n a hm haBand) hm
    (fun i => toeplitz_eigenvalues_in_band a m M haBand i)]
  have hU : ∀ i, (star ((toeplitzSection_isHermitian n a).eigenvectorUnitary :
      Matrix (Fin n) (Fin n) ℝ) * toeplitzSection n (1 : C(AddCircle T, ℝ)) *
      ((toeplitzSection_isHermitian n a).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i i = 1 := by
    intro i
    rw [toeplitzSection_one (T := T), mul_one, Unitary.coe_star_mul_self]
    simp
  simp [normalizedWeightedTrace, normalizedEigenTrace, hU]

end SpectralLimits

section WhittleKL

variable {T : ℝ} [Fact (0 < T)]

private theorem cont_integrable {f : AddCircle T → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Whittle integrand integrated against normalized Haar measure splits
into the trace and the two log-determinant integrals. -/
theorem whittle_integral_split (a₀ a₁ : C(AddCircle T, ℝ)) (h₀ : ∀ x, 0 < a₀ x)
    (h₁ : ∀ x, 0 < a₁ x) :
    (∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle) =
      (∫ x, a₁ x / a₀ x ∂AddCircle.haarAddCircle) - 1 -
        (∫ x, Real.log (a₁ x) ∂AddCircle.haarAddCircle) +
        (∫ x, Real.log (a₀ x) ∂AddCircle.haarAddCircle) := by
  have hdiv : Continuous fun x => a₁ x / a₀ x :=
    a₁.continuous.div a₀.continuous (fun x => (h₀ x).ne')
  have hl₀ : Continuous fun x => Real.log (a₀ x) := a₀.continuous.log (fun x => (h₀ x).ne')
  have hl₁ : Continuous fun x => Real.log (a₁ x) := a₁.continuous.log (fun x => (h₁ x).ne')
  have hsplit : (fun x => a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) =
      fun x => (a₁ x / a₀ x - 1 - Real.log (a₁ x)) + Real.log (a₀ x) := by
    funext x
    rw [Real.log_div (h₁ x).ne' (h₀ x).ne']
    ring
  have i1 : Integrable (fun x => a₁ x / a₀ x - 1 - Real.log (a₁ x)) AddCircle.haarAddCircle :=
    cont_integrable ((hdiv.sub continuous_const).sub hl₁)
  have i2 : Integrable (fun x => a₁ x / a₀ x - 1) AddCircle.haarAddCircle :=
    cont_integrable (hdiv.sub continuous_const)
  have i3 : Integrable (fun x => a₁ x / a₀ x) AddCircle.haarAddCircle := cont_integrable hdiv
  have i4 : Integrable (fun _ : AddCircle T => (1 : ℝ)) AddCircle.haarAddCircle :=
    cont_integrable continuous_const
  rw [hsplit, integral_add i1 (cont_integrable hl₀), integral_sub i2 (cont_integrable hl₁),
    integral_sub i3 i4]
  simp

/-- **Whittle KL limit for continuous symbols.** For continuous even real
symbols `a₀, a₁` (the covariance symbols `2π f_i`) with `0 < m ≤ a_i ≤ M`,
the normalized Gaussian divergence of the two stationary record laws
converges to half the Haar integral of `a₁/a₀ - 1 - log(a₁/a₀)`. -/
theorem continuous_whittle_kl_limit (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁))
      (multivariateGaussian 0 (toeplitzSection n a₀))).toReal / (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x))
        ∂AddCircle.haarAddCircle)) := by
  have h := gaussian_record_kl_rate (fun n => toeplitzSection n a₀) (fun n => toeplitzSection n a₁)
    (fun n => toeplitzSection_posDef n a₀ hm hb₀) (fun n => toeplitzSection_posDef n a₁ hm hb₁)
    _ _ _ (continuous_inverse_trace_limit a₀ a₁ h₀ h₁ hm hb₀ hb₁)
    (continuous_logdet_limit a₀ h₀ hm hb₀) (continuous_logdet_limit a₁ h₁ hm hb₁)
  rw [whittle_integral_split a₀ a₁ (fun x => hm.trans_le (hb₀ x).1)
    (fun x => hm.trans_le (hb₁ x).1)]
  convert h using 2
  ring

end WhittleKL

section PaperNormalization

instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Haar integration on the circle of length `2π` as the paper's
`(2π)⁻¹ ∫_{-π}^{π} dω`. -/
theorem haar_integral_eq_interval (g : AddCircle (2 * Real.pi) → ℝ) :
    (∫ x, g x ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, g (ω : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) g]
  congr 2
  ring

/-- **The paper's Whittle formula.** With covariance symbols `a_i = 2π f_i`
(so the lag-`k` covariance is the `k`-th Fourier coefficient of `a_i` against
`dω/2π`), continuous, even, and in `[m, M]` with `m > 0`,
`n⁻¹ KL(P₁⁽ⁿ⁾ ‖ P₀⁽ⁿ⁾) → (4π)⁻¹ ∫_{-π}^{π} [f₁/f₀ - 1 - log(f₁/f₀)] dω`. -/
theorem paper_whittle_kl_limit (f₀ f₁ : C(AddCircle (2 * Real.pi), ℝ))
    (h₀ : ∀ x, f₀ (-x) = f₀ x) (h₁ : ∀ x, f₁ (-x) = f₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, f₀ x ∈ Icc m M) (hb₁ : ∀ x, f₁ x ∈ Icc m M) :
    let a₀ := (2 * Real.pi) • f₀
    let a₁ := (2 * Real.pi) • f₁
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁))
      (multivariateGaussian 0 (toeplitzSection n a₀))).toReal / (n : ℝ)) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        (f₁ ω / f₀ ω - 1 - Real.log (f₁ ω / f₀ ω)))) := by
  intro a₀ a₁
  have hpi := Real.two_pi_pos
  have hband (f : C(AddCircle (2 * Real.pi), ℝ)) (hf : ∀ x, f x ∈ Icc m M) (x) :
      ((2 * Real.pi) • f) x ∈ Icc (2 * Real.pi * m) (2 * Real.pi * M) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hf x).1 hpi.le, mul_le_mul_of_nonneg_left (hf x).2 hpi.le⟩
  have heven (f : C(AddCircle (2 * Real.pi), ℝ)) (hf : ∀ x, f (-x) = f x) (x) :
      ((2 * Real.pi) • f) (-x) = ((2 * Real.pi) • f) x := by
    simp [hf]
  have h := continuous_whittle_kl_limit a₀ a₁ (heven f₀ h₀) (heven f₁ h₁)
    (mul_pos hpi hm) (hband f₀ hb₀) (hband f₁ hb₁)
  convert h using 2
  have hratio (x : AddCircle (2 * Real.pi)) : a₁ x / a₀ x = f₁ x / f₀ x := by
    simp only [a₀, a₁, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hpi.ne'
  simp_rw [hratio]
  rw [haar_integral_eq_interval (fun x => f₁ x / f₀ x - 1 - Real.log (f₁ x / f₀ x))]
  have : (4 * Real.pi)⁻¹ = 1 / 2 * (2 * Real.pi)⁻¹ := by
    field_simp
    ring
  rw [this, mul_assoc]

end PaperNormalization

end Paper1Revision39
