import PublicationRevision34

/-!
# Revision 40a: second moments of Gaussian quadratic forms

The Gaussian fourth-moment (Wick/Isserlis) identity in the matrix form used by
the least-squares argument of Theorem 6.2: for `y ~ N(0,S)` and a symmetric
`A`, the quadratic form `yᵀAy` is centred at `tr(SA)` and its variance is
`2 ∑ λᵢ²`, where `λ` are the eigenvalues of `S^{1/2} A S^{1/2}`. Hence the
variance is at most `2 ‖S‖² ‖A‖_F²`. The scalar input is `E Z⁴ = 3`, derived
here from the moment generating function.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision40a

private theorem exp_poly_deriv (p p' : ℝ → ℝ) (t : ℝ) (hp : HasDerivAt p (p' t) t) :
    HasDerivAt (fun s => p s * Real.exp (s^2/2)) ((p' t + p t * t) * Real.exp (t^2/2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    simpa using ((hasDerivAt_pow 2 t).div_const 2)
  convert hp.mul h1.exp using 1
  ring

private theorem iter_step (f p p' : ℝ → ℝ) (n : ℕ)
    (hf : iteratedDeriv n f = fun t => p t * Real.exp (t^2/2))
    (hp : ∀ t, HasDerivAt p (p' t) t) :
    iteratedDeriv (n+1) f = fun t => (p' t + p t * t) * Real.exp (t^2/2) := by
  rw [iteratedDeriv_succ, hf]
  funext t
  exact (exp_poly_deriv p p' t (hp t)).deriv

/-- Second and fourth moments of the standard normal law, from the
derivatives of its moment generating function at zero. -/
theorem standard_normal_moments :
    (∫ x, x^2 ∂(gaussianReal 0 1)) = 1 ∧ (∫ x, x^4 ∂(gaussianReal 0 1)) = 3 := by
  have hmgf : mgf id (gaussianReal 0 1) = fun t => 1 * Real.exp (t^2/2) := by
    rw [mgf_id_gaussianReal]; funext t; simp
  have h0 : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  have d1 := iter_step (mgf id (gaussianReal 0 1)) (fun _ => 1) (fun _ => 0) 0
    (by simpa using hmgf) (fun t => hasDerivAt_const t 1)
  have d2 := iter_step _ _ (fun _ => 1) 1 d1 (fun t => by
    simpa using (hasDerivAt_id t).const_add 0)
  have d3 := iter_step _ _ (fun t => 2*t) 2 d2 (fun t => by
    have := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_add 1
    convert this using 1
    · funext s; simp
    · simp; ring)
  have d4 := iter_step _ _ (fun t => 3+3*t^2) 3 d3 (fun t => by
    have := (((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_pow 3 t)))
    convert this using 1
    · funext s; simp; ring
    · simp)
  have m2 := iteratedDeriv_mgf_zero h0 2
  have m4 := iteratedDeriv_mgf_zero h0 4
  rw [d2] at m2
  rw [d4] at m4
  simp only [Pi.pow_apply, id] at m2 m4
  constructor
  · rw [← m2]; simp
  · rw [← m4]; norm_num

private theorem integrable_pow_two :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (2:ℕ) (by simp)).integrable_norm_pow
    (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

private theorem integrable_pow_four :
    Integrable (fun x : ℝ => x^4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (4:ℕ) (by simp)).integrable_norm_pow
    (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]

/-- The centred square `Z² - 1` of a standard normal variable is square integrable. -/
theorem centred_square_memLp : MemLp (fun x : ℝ => x^2-1) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have : (fun x : ℝ => (x^2-1)^2) = fun x => x^4 - 2*x^2 + 1 := by funext x; ring
  rw [this]
  exact ((integrable_pow_four.sub (integrable_pow_two.const_mul 2)).add (integrable_const 1))

/-- `E(Z²-1) = 0` and `E(Z²-1)² = 2` for a standard normal `Z`. -/
theorem centred_square_moments :
    (∫ x, (x^2-1) ∂(gaussianReal 0 1)) = 0 ∧ (∫ x, (x^2-1)^2 ∂(gaussianReal 0 1)) = 2 := by
  obtain ⟨m2, m4⟩ := standard_normal_moments
  constructor
  · rw [integral_sub integrable_pow_two (integrable_const 1), m2]
    simp
  · have : (fun x : ℝ => (x^2-1)^2) = fun x => x^4 - 2*x^2 + 1 := by funext x; ring
    have hA : Integrable (fun x : ℝ => x^4 - 2*x^2) (gaussianReal 0 1) :=
      integrable_pow_four.sub (integrable_pow_two.const_mul 2)
    rw [this, integral_add hA (integrable_const 1),
      integral_sub integrable_pow_four (integrable_pow_two.const_mul 2),
      integral_const_mul, m2, m4]
    simp
    norm_num

/-- For independent standard normal coordinates, the weighted centred chi-square
sum `∑ λᵢ (Zᵢ² - 1)` is square integrable with second moment `2 ∑ λᵢ²`. -/
theorem weighted_chi_square_second_moment {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    let ν := Measure.pi (fun _ : ι => gaussianReal 0 1)
    Integrable (fun z : ι → ℝ => (∑ i, lam i * ((z i)^2-1))^2) ν ∧
    (∫ z, (∑ i, lam i * ((z i)^2-1))^2 ∂ν) = 2 * ∑ i, (lam i)^2 := by
  intro ν
  let u : ℝ → ℝ := fun x => x^2-1
  have hpres (i : ι) : MeasurePreserving (fun z : ι → ℝ => z i) ν (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have hmem (i : ι) : MemLp (fun z : ι → ℝ => u (z i)) 2 ν :=
    centred_square_memLp.comp_measurePreserving (hpres i)
  have hsum : MemLp (fun z : ι → ℝ => ∑ i, lam i * u (z i)) 2 ν :=
    memLp_finsetSum _ (fun i _ => (hmem i).const_mul (lam i))
  refine ⟨hsum.integrable_sq, ?_⟩
  have hind : iIndepFun (fun i (z : ι → ℝ) => z i) ν :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hcomp (i : ι) (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ z, g (z i) ∂ν) = ∫ x, g x ∂(gaussianReal 0 1) := by
    rw [← (hpres i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
      hg.aestronglyMeasurable]
  have hmean (i : ι) : (∫ z, u (z i) ∂ν) = 0 := by
    rw [hcomp i u (by fun_prop)]
    exact centred_square_moments.1
  have hsq (i : ι) : (∫ z, u (z i) * u (z i) ∂ν) = 2 := by
    rw [hcomp i (fun x => u x * u x) (by fun_prop)]
    simpa [u, pow_two] using centred_square_moments.2
  have hcross (i j : ι) (hij : i ≠ j) : (∫ z, u (z i) * u (z j) ∂ν) = 0 := by
    have hu : Measurable u := by fun_prop
    have h := (hind.indepFun hij).comp hu hu
    have h' := h.integral_fun_mul_eq_mul_integral
      (hu.comp (measurable_pi_apply i)).aestronglyMeasurable
      (hu.comp (measurable_pi_apply j)).aestronglyMeasurable
    simp only [Function.comp_def] at h'
    rw [h', hmean i]
    simp
  have hint (i j : ι) : Integrable (fun z : ι → ℝ => u (z i) * u (z j)) ν :=
    (hmem i).integrable_mul (hmem j)
  have hexp : (fun z : ι → ℝ => (∑ i, lam i * ((z i)^2-1))^2) =
      fun z => ∑ i, ∑ j, (lam i * lam j) * (u (z i) * u (z j)) := by
    funext z
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [u]; ring
  rw [hexp, integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hint i j).const_mul _))]
  have hrow (i : ι) : (∫ z, ∑ j, (lam i * lam j) * (u (z i) * u (z j)) ∂ν) =
      2 * (lam i)^2 := by
    rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single i]
    · rw [hsq i]; ring
    · intro j _ hji
      rw [hcross i j (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  rw [Finset.mul_sum]

/-- **Wick identity, matrix form.** For `y ~ N(0,S)` and symmetric `A`, the
quadratic form `yᵀAy` minus its centre `tr(SA)` is square integrable with second
moment `2 ∑ λᵢ²`, where `λ` are the eigenvalues of `S^{1/2} A S^{1/2}`. -/
theorem gaussian_quadratic_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian) :
    ∃ hW : (CFC.sqrt S * A * CFC.sqrt S).IsHermitian,
      Integrable (fun y : EuclideanSpace ℝ ι => (y ⬝ᵥ A *ᵥ y - (S * A).trace)^2)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) ∧
      (∫ y, (y ⬝ᵥ A *ᵥ y - (S * A).trace)^2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) =
        2 * ∑ i, (hW.eigenvalues i)^2 := by
  obtain ⟨hW, hlaw⟩ := Paper1Revision25.gaussian_quadratic_diagonal_law S A hS hA
  refine ⟨hW, ?_⟩
  let C := CFC.sqrt S
  have hC : C * C = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hcenter : (S * A).trace = ∑ i, hW.eigenvalues i := by
    calc
      (S * A).trace = (C * A * C).trace := by
        rw [Matrix.trace_mul_comm (C * A) C, ← Matrix.mul_assoc, hC]
      _ = _ := hW.trace_eq_sum_eigenvalues
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let ν := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let q (y : EuclideanSpace ℝ ι) : ℝ := y ⬝ᵥ A *ᵥ y
  let r (z : ι → ℝ) := ∑ i, hW.eigenvalues i * (z i) ^ 2
  let c := (S * A).trace
  let g : ℝ → ℝ := fun v => (v - c)^2
  have hq : Measurable q := by unfold q dotProduct Matrix.mulVec; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hg : Continuous g := by fun_prop
  have hlaw' : μ.map q = ν.map r := hlaw
  have hrc (z : ι → ℝ) : g (r z) = (∑ i, hW.eigenvalues i * ((z i)^2-1))^2 := by
    simp only [g, r, c, hcenter]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hint, hval⟩ := weighted_chi_square_second_moment hW.eigenvalues
  have hintν : Integrable (g ∘ r) ν := by
    have : g ∘ r = fun z => (∑ i, hW.eigenvalues i * ((z i)^2-1))^2 := funext hrc
    rw [this]; exact hint
  have hintMap : Integrable g (μ.map q) := by
    rw [hlaw']
    exact (integrable_map_measure hg.aestronglyMeasurable hr.aemeasurable).2 hintν
  constructor
  · exact (integrable_map_measure hg.aestronglyMeasurable hq.aemeasurable).1 hintMap
  · change (∫ y, g (q y) ∂μ) = _
    rw [← integral_map hq.aemeasurable hg.aestronglyMeasurable, hlaw',
      integral_map hr.aemeasurable hg.aestronglyMeasurable]
    simp_rw [hrc]
    exact hval

section Frobenius

open scoped Matrix.Norms.L2Operator

/-- Squared Frobenius norm. -/
def frobSq {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

theorem frobSq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobSq_transpose {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobSq Aᵀ = frobSq A := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobSq_left_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    frobSq (A*B) ≤ ‖A‖^2*frobSq B := by
  have hc (j : n) : ∑ i, ((A*B) i j)^2 ≤ ‖A‖^2 * ∑ i, (B i j)^2 := by
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i => B i j)
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
    simpa only [x, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp,
      Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  unfold frobSq
  rw [Finset.sum_comm (f := fun i j => ((A*B) i j)^2),
    Finset.sum_comm (f := fun i j => (B i j)^2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hc j

private theorem frobSq_right_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    frobSq (A*B) ≤ ‖B‖^2*frobSq A := by
  have h := frobSq_left_mul Bᵀ Aᵀ
  rw [← Matrix.transpose_mul, frobSq_transpose, frobSq_transpose] at h
  have he : Bᵀ = Bᴴ := by ext i j; simp
  simpa only [he, Matrix.l2_opNorm_conjTranspose] using h

private theorem frobSq_hermitian_eigen {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) : frobSq A = ∑ i, (hA.eigenvalues i)^2 := by
  have hh : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  calc
    _ = (A^2).trace := by
      unfold frobSq Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two, Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [show A j i = A i j from congrFun (congrFun hh i) j, pow_two]
    _ = _ := by
      let U := hA.eigenvectorUnitary
      let D := Matrix.diagonal hA.eigenvalues
      have hdiag : A = Unitary.conjStarAlgAut ℝ _ U D := by
        simpa [U,D,Function.comp_def] using hA.spectral_theorem
      conv_lhs => rw [hdiag]
      rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
      rfl

/-- The whitened eigenvalue energy is at most `‖S‖² ‖A‖_F²`. -/
theorem whitened_energy_le {n : Type*} [Fintype n] [DecidableEq n]
    (S A : Matrix n n ℝ) (hS : S.PosSemidef) (K : ℝ) (hK : ‖S‖ ≤ K)
    (H : (CFC.sqrt S*A*CFC.sqrt S).IsHermitian) :
    ∑ i, (H.eigenvalues i)^2 ≤ K^2 * frobSq A := by
  let C := CFC.sqrt S
  have hC : C.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hCS : ‖C‖^2 = ‖S‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hC.eq,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  rw [← frobSq_hermitian_eigen _ H]
  change frobSq (C*A*C) ≤ K^2*frobSq A
  calc
    _ ≤ ‖C‖^2*frobSq (C*A) := frobSq_right_mul _ _
    _ ≤ ‖C‖^2*(‖C‖^2*frobSq A) :=
      mul_le_mul_of_nonneg_left (frobSq_left_mul _ _) (sq_nonneg _)
    _ = ‖S‖^2*frobSq A := by rw [hCS]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hK 2) (frobSq_nonneg _)

/-- Second moment of a centred Gaussian quadratic form, bounded by the
covariance operator norm and the Frobenius norm of the form. -/
theorem gaussian_quadratic_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian) (K : ℝ) (hK : ‖S‖ ≤ K) :
    Integrable (fun y : EuclideanSpace ℝ ι => (y ⬝ᵥ A *ᵥ y - (S * A).trace)^2)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) ∧
      (∫ y, (y ⬝ᵥ A *ᵥ y - (S * A).trace)^2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) ≤ 2 * K^2 * frobSq A := by
  obtain ⟨hW, hint, hval⟩ := gaussian_quadratic_second_moment S A hS hA
  refine ⟨hint, ?_⟩
  rw [hval]
  have h := whitened_energy_le S A hS K hK hW
  linarith

end Frobenius

end Paper1Revision40a
