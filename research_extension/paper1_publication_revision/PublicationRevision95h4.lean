import PublicationRevision40c

/-!
# Paper 1, Revision 95H, part 4: linear functionals of least-squares coefficients, and sample covariances

The record is a stationary Gaussian vector `y_0, …, y_{n-1}`; `T = n - l` rows are used (Revision 40b).

* `sampleCov`: the sample covariance at lags `0, …, l` from these rows; `sampleCov_error`: its mean square error is at
  most `2 K²/T`.
* `score_second_moment`: for a fixed vector `v` the centred score `v · (X'y - X'X φ)/T` has second moment at most
  `8 K² ‖v‖²/T`. There is no factor `l`: this is what removes the logarithm from the rate.
* `functional_error`: the error of `c · φ̂` in terms of one score, the tail, and a product of two errors.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision95H

open Paper1Revision40a Paper1Revision40b Paper1Revision30

/-- Sample covariance at lag `k` from the rows of the regression; zero beyond lag `l`. -/
noncomputable def sampleCov (n l : ℕ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < l+1 then windowProduct n l 0 ⟨k, hk⟩ y else 0

/-- The form of the score in the direction `v`. -/
noncomputable def scoreMatrix (n l : ℕ) (φ v : EuclideanSpace ℝ (Fin l)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, v i • residualMatrix n l φ i

theorem scoreMatrix_hermitian (n l : ℕ) (φ v : EuclideanSpace ℝ (Fin l)) : (scoreMatrix n l φ v).IsHermitian := by
  unfold scoreMatrix Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, star_trivial, (residual_matrix_hermitian n l φ _).eq]

/-- One lag of the response, all lags of the regressors. -/
theorem column_frobSq_le (n l : ℕ) (hln : l < n) (v : EuclideanSpace ℝ (Fin l)) (s : Fin (l+1)) :
    frobSq (∑ i : Fin l, v i • windowMatrix n l i.succ s) ≤ ‖v‖^2/((n-l : ℕ) : ℝ) := by
  classical
  let T : ℝ := ((n-l : ℕ) : ℝ)
  have hT : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  let w : Bool × Fin (n-l) × Fin l → ℝ := fun p => v p.2.2*(1/(2*T))
  let e : Bool × Fin (n-l) × Fin l → Fin n × Fin n := fun p =>
    if p.1 then (rowIdx p.2.1 p.2.2.succ, rowIdx p.2.1 s) else (rowIdx p.2.1 s, rowIdx p.2.1 p.2.2.succ)
  have hrep : (∑ i : Fin l, v i • windowMatrix n l i.succ s) = ∑ p, Matrix.single (e p).1 (e p).2 (w p) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, w, ite_true, Bool.false_eq_true, ite_false]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold windowMatrix
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_add, Matrix.smul_single, Matrix.smul_single, smul_eq_mul]
  have hinj (k k' : Fin (n-l)) (i i' : Fin l) (h1 : rowIdx k s = rowIdx k' s)
      (h2 : rowIdx k i.succ = rowIdx k' i'.succ) : (k, i) = (k', i') := by
    have hk := rowIdx_injective s h1
    subst hk
    have h3 := congrArg Fin.val h2
    simp only [rowIdx, Fin.val_succ] at h3
    have := i.isLt; have := i'.isLt
    exact Prod.ext rfl (Fin.ext (by simp only; omega))
  have hfib (p : Fin n × Fin n) : (Finset.univ.filter (fun q => e q = p)).card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (fun q : Bool × Fin (n-l) × Fin l => q.1)
      (s := Finset.univ.filter (fun q => e q = p)) (t := (Finset.univ : Finset Bool))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        rintro ⟨b, k, i⟩ hk ⟨b', k', i'⟩ hk' hbb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
        simp only at hbb
        subst hbb
        have h0 := hk.trans hk'.symm
        cases b
        · simp only [e, Bool.false_eq_true, ite_false] at h0
          rw [hinj k k' i i' (congrArg Prod.fst h0) (congrArg Prod.snd h0)]
        · simp only [e, ite_true] at h0
          rw [hinj k k' i i' (congrArg Prod.snd h0) (congrArg Prod.fst h0)])
    simpa using h
  rw [hrep]
  refine (frobSq_sum_single_le e w 2 hfib).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
  show _ = _/T
  change _*(_*(T*_)) = _
  field_simp
  ring

theorem scoreMatrix_frobSq_le (n l : ℕ) (hln : l < n) (φ v : EuclideanSpace ℝ (Fin l)) (hφ : ∑ j, |φ j| ≤ 1) :
    frobSq (scoreMatrix n l φ v) ≤ 4*‖v‖^2/((n-l : ℕ) : ℝ) := by
  have hT : 0 < ((n-l : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  let N := fun s : Fin (l+1) => ∑ i : Fin l, v i • windowMatrix n l i.succ s
  have hN (s : Fin (l+1)) : ‖frobVec (N s)‖ ≤ Real.sqrt (‖v‖^2/((n-l : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← frobSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (column_frobSq_le n l hln v s)
  have hvec : frobVec (scoreMatrix n l φ v) = frobVec (N 0)-∑ j : Fin l, φ j • frobVec (N j.succ) := by
    ext p
    simp only [frobVec, scoreMatrix, N, residualMatrix, smul_sub, Finset.sum_sub_distrib, Matrix.sub_apply,
        Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
          Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  set B := Real.sqrt (‖v‖^2/((n-l : ℕ) : ℝ))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hnorm : ‖frobVec (scoreMatrix n l φ v)‖ ≤ 2*B := by
    rw [hvec]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖∑ j : Fin l, φ j • frobVec (N j.succ)‖ ≤ B := by
      calc _ ≤ ∑ j, |φ j| * B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hN _) (abs_nonneg _))
        _ = (∑ j, |φ j|)*B := by rw [Finset.sum_mul]
        _ ≤ 1*B := mul_le_mul_of_nonneg_right hφ hB
        _ = B := one_mul B
    linarith [hN 0]
  rw [frobSq_eq_norm_sq]
  calc _ ≤ (2*B)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

section Moments

open scoped Matrix.Norms.L2Operator

variable {n l : ℕ} {γ : ℤ → ℝ} {K : ℝ}

/-- **The centred score in one direction.** -/
theorem score_second_moment (hln : l < n) (heven : ∀ k, γ (-k) = γ k)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef) (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K)
    (φ v tail : EuclideanSpace ℝ (Fin l)) (hφ : ∑ j, |φ j| ≤ 1) (htrue : lagVector l (fun k : ℕ => γ k) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) φ+tail) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (⟪v, olsTarget n l y-Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y) φ-tail⟫_ℝ)^2)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ∧
    ∫ y, (⟪v, olsTarget n l y-Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y) φ-tail⟫_ℝ)^2
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ≤
        8*K^2*‖v‖^2/((n-l : ℕ) : ℝ) := by
  have h := gaussian_quadratic_second_moment_le _ (scoreMatrix n l φ v) hS (scoreMatrix_hermitian n l φ v) K hK
  have e (y : EuclideanSpace ℝ (Fin n)) :
      ⟪v, olsTarget n l y-Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y) φ-tail⟫_ℝ =
        y ⬝ᵥ scoreMatrix n l φ v *ᵥ y-(Paper1Revision27.covarianceSection n γ*scoreMatrix n l φ v).trace := by
    have e1 : y ⬝ᵥ scoreMatrix n l φ v *ᵥ y =
        ∑ i, v i*(olsTarget n l y i-(Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y) φ) i) := by
      unfold scoreMatrix
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, residual_matrix_evaluation n l hln, smul_eq_mul]
    have e2 : (Paper1Revision27.covarianceSection n γ*scoreMatrix n l φ v).trace = ∑ i, v i*tail i := by
      unfold scoreMatrix
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, residual_matrix_trace n l hln γ heven, htrue, smul_eq_mul]
      congr 1
      rw [PiLp.add_apply]; ring
    rw [e1, e2, ← Finset.sum_sub_distrib, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
  simp only [e]
  refine ⟨h.1, h.2.trans ?_⟩
  calc _ ≤ 2*K^2*(4*‖v‖^2/((n-l : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (scoreMatrix_frobSq_le n l hln φ v hφ) (by positivity)
    _ = _ := by ring

/-- **The sample covariances.** -/
theorem sampleCov_error (hln : l < n) (heven : ∀ k, γ (-k) = γ k)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef) (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K)
    (k : ℕ)
    (hk : k ≤ l) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => (sampleCov n l y k-γ k)^2)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ∧
    ∫ y, (sampleCov n l y k-γ k)^2
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ≤
        2*K^2/((n-l : ℕ) : ℝ) := by
  have hk' : k < l+1 := Nat.lt_succ_of_le hk
  have h := gaussian_quadratic_second_moment_le _ (windowMatrix n l 0 ⟨k, hk'⟩) hS (window_matrix_hermitian n l _ _) K
      hK
  have e (y : EuclideanSpace ℝ (Fin n)) : sampleCov n l y k-γ k =
      y ⬝ᵥ windowMatrix n l 0 ⟨k, hk'⟩ *ᵥ y-(Paper1Revision27.covarianceSection n γ*windowMatrix n l 0
          ⟨k, hk'⟩).trace := by
    rw [window_matrix_evaluation n l hln, window_matrix_trace n l hln γ heven]
    unfold sampleCov
    rw [dite_eq_left hk']
    simp
  simp only [e]
  refine ⟨h.1, h.2.trans ?_⟩
  calc _ ≤ 2*K^2*(1/((n-l : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (window_matrix_frobSq_le n l hln _ _) (by positivity)
    _ = _ := by ring

/-- **The sample Gram matrix.** -/
theorem gram_error (hln : l < n) (heven : ∀ k, γ (-k) = γ k)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef) (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => frobSq (olsGram n l y-lagGram l (fun k : ℕ => γ k)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ∧
    ∫ y, frobSq (olsGram n l y-lagGram l (fun k : ℕ => γ k))
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ≤
        (l:ℝ)^2*(2*K^2/((n-l : ℕ) : ℝ)) := by
  have hT : 0 < ((n-l : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have h (i j : Fin l) := gaussian_quadratic_second_moment_le _ (windowMatrix n l i.succ j.succ) hS
    (window_matrix_hermitian n l _ _) K hK
  have e (i j : Fin l) (y : EuclideanSpace ℝ (Fin n)) : (olsGram n l y-lagGram l (fun k : ℕ => γ k)) i j =
      y ⬝ᵥ windowMatrix n l i.succ j.succ *ᵥ y-
        (Paper1Revision27.covarianceSection n γ*windowMatrix n l i.succ j.succ).trace := by
    rw [window_matrix_evaluation n l hln, window_matrix_trace n l hln γ heven, Matrix.sub_apply]
    simp only [olsGram, lagGram, Fin.val_succ]
    congr 1
    rw [← even_lag γ heven i.val j.val]
    congr 1; push_cast; ring
  unfold frobSq
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).1]
  have hb (i j : Fin l) := (h i j).2.trans (mul_le_mul_of_nonneg_left (window_matrix_frobSq_le n l hln i.succ j.succ)
    (by positivity : 0 ≤ 2*K^2))
  calc _ ≤ ∑ _i : Fin l, ∑ _j : Fin l, 2*K^2*(1/((n-l : ℕ) : ℝ)) := Finset.sum_le_sum fun i _ => by
        rw [integral_finsetSum _ fun j _ => (h i j).1]
        exact Finset.sum_le_sum fun j _ => hb i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Moments

section Deterministic

variable {l : ℕ}

/-- The vector `G⁻¹ c`, when the form of `G` is at least `g`. -/
theorem dual_vector (G : Matrix (Fin l) (Fin l) ℝ) (hsym : G.IsHermitian) {g : ℝ} (hg : 0 < g)
    (hG : ∀ x, g*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G x, x⟫_ℝ) (c : EuclideanSpace ℝ (Fin l)) :
    ∃ v, Matrix.toEuclideanCLM (𝕜 := ℝ) G v = c ∧ ‖v‖ ≤ ‖c‖/g := by
  have hpd := (ols_error_of_events G G 0 0 0 (4*g) 0 (by positivity) hsym (by simpa using hG) (by
    rw [sub_self]; unfold frobSq; simp; positivity) (by simp)).1
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹ c, ?_, ?_⟩
  · have hone : Matrix.toEuclideanCLM (𝕜 := ℝ) G*Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) G*Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹) c = c
    rw [hone]; rfl
  · set v := Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹ c with hv
    have hGv : Matrix.toEuclideanCLM (𝕜 := ℝ) G v = c := by
      have hone : Matrix.toEuclideanCLM (𝕜 := ℝ) G*Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹ = 1 := by
        rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) G*Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹) c = c
      rw [hone]; rfl
    have h1 := hG v
    rw [hGv] at h1
    have h2 := (le_abs_self _).trans (abs_real_inner_le_norm c v)
    rw [le_div_iff₀ hg]
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact norm_nonneg _
    · have : (g*‖v‖)*‖v‖ ≤ ‖c‖*‖v‖ := by nlinarith
      have := le_of_mul_le_mul_right this h0
      linarith

/-- The symmetric form. -/
theorem form_symm (G : Matrix (Fin l) (Fin l) ℝ) (hsym : G.IsHermitian) (x y : EuclideanSpace ℝ (Fin l)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G x, y⟫_ℝ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) G y⟫_ℝ := by
  have h1 : Gᵀ = G := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym.eq
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1, dotProduct_comm]

/-- **The error of `c · φ̂`.** -/
theorem functional_error (Gh G : Matrix (Fin l) (Fin l) ℝ) (hsym : G.IsHermitian) (hpd : Gh.PosDef)
    (t φ tail c v : EuclideanSpace ℝ (Fin l)) (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) G v = c) :
    |⟪c, Matrix.toEuclideanCLM (𝕜 := ℝ) Gh⁻¹ t-φ⟫_ℝ| ≤ |⟪v, t-Matrix.toEuclideanCLM (𝕜 := ℝ) Gh φ-tail⟫_ℝ|+‖v‖*‖tail‖+
      ‖v‖*(Real.sqrt (frobSq (Gh-G))*‖Matrix.toEuclideanCLM (𝕜 := ℝ) Gh⁻¹ t-φ‖) := by
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  set e := M Gh⁻¹ t-φ with he
  have hunit : IsUnit Gh.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv : M Gh (M Gh⁻¹ t) = t := by
    have hone : M Gh*M Gh⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
    change (M Gh*M Gh⁻¹) t = t
    rw [hone]; rfl
  have hGe : M Gh e = t-M Gh φ := by rw [he, map_sub, hinv]
  have hD : M (Gh-G) e = M Gh e-M G e := by rw [map_sub M Gh G]; rfl
  have h1 : ⟪c, e⟫_ℝ = ⟪v, t-M Gh φ-tail⟫_ℝ+⟪v, tail⟫_ℝ-⟪v, M (Gh-G) e⟫_ℝ := by
    rw [← hv]
    change ⟪M G v, e⟫_ℝ = _
    rw [form_symm G hsym, hD, ← hGe, ← inner_add_right, ← inner_sub_right]
    congr 1; abel
  have h2 : ‖M (Gh-G) e‖ ≤ Real.sqrt (frobSq (Gh-G))*‖e‖ := by
    have := mulVec_norm_sq_le_frobSq (Gh-G) e
    have h3 := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (frobSq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3
  have h3 := abs_real_inner_le_norm v tail
  have h4 := (abs_real_inner_le_norm v (M (Gh-G) e)).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v))
  change |⟪c, e⟫_ℝ| ≤ _
  rw [h1]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h3)) h4)

end Deterministic

end Paper1Revision95H
