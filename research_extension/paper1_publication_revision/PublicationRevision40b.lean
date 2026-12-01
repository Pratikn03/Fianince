import PublicationRevision40a
import Mathlib.Algebra.Order.Chebyshev

/-!
# Revision 40b: the least-squares autoregression on a finite pricing-error record

The record is `y₀, …, y_{n-1}`. With `l` lags the regression rows are the dates
`t = l, …, n-1`; row `k` (`t = k + l`) regresses `y_t` on `y_{t-1}, …, y_{t-l}`.
Every entry of the sample Gram matrix and of the sample cross-moment vector is a
quadratic form of the record, so Revision 40a's second-moment identity controls
each one. Chebyshev's inequality then gives the two bad events of Theorem 6.2
(Gram perturbation, centred score-plus-tail), and Revision 23's normal-equation
step gives the coefficient radius.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision40b

open Paper1Revision40a Paper1Revision30

/-- Position of lag `s` in regression row `k` (`s = 0` is the response,
`s = i+1` the `i`-th regressor). -/
def rowIdx {n l : ℕ} (k : Fin (n-l)) (s : Fin (l+1)) : Fin n :=
  ⟨k.val + l - s.val, by have := k.isLt; have := s.isLt; omega⟩

/-- Row average of the lag-`s` by lag-`s'` products. -/
noncomputable def windowProduct (n l : ℕ) (s s' : Fin (l+1)) (y : Fin n → ℝ) : ℝ :=
  (∑ k : Fin (n-l), y (rowIdx k s) * y (rowIdx k s')) / ((n-l : ℕ) : ℝ)

/-- Symmetric matrix of the row-average product as a quadratic form. -/
noncomputable def windowMatrix (n l : ℕ) (s s' : Fin (l+1)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin (n-l), (Matrix.single (rowIdx k s) (rowIdx k s') (1/(2*((n-l : ℕ) : ℝ))) +
    Matrix.single (rowIdx k s') (rowIdx k s) (1/(2*((n-l : ℕ) : ℝ))))

/-- Sample Gram matrix of the least-squares regression on `l` own lags. -/
noncomputable def olsGram (n l : ℕ) (y : Fin n → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j => windowProduct n l i.succ j.succ y

/-- Sample cross moments of the regressors with the response. -/
noncomputable def olsTarget (n l : ℕ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun i => windowProduct n l i.succ 0 y)

/-- The least-squares coefficients `(XᵀX)⁻¹ Xᵀ y` of the response on its `l` lags. -/
noncomputable def olsFit (n l : ℕ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y)⁻¹ (olsTarget n l y)

theorem window_matrix_hermitian (n l : ℕ) (s s' : Fin (l+1)) :
    (windowMatrix n l s s').IsHermitian := by
  change star (windowMatrix n l s s') = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold windowMatrix
  simp only [Matrix.transpose_sum, Matrix.transpose_add, Matrix.transpose_single]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

theorem window_matrix_evaluation (n l : ℕ) (hln : l < n) (s s' : Fin (l+1)) (y : Fin n → ℝ) :
    y ⬝ᵥ windowMatrix n l s s' *ᵥ y = windowProduct n l s s' y := by
  unfold windowMatrix windowProduct
  rw [Matrix.sum_mulVec, dotProduct_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.single_mulVec_eq, dotProduct_smul,
    dotProduct_single_one, smul_eq_mul]
  have hn : 0 < ((n - l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hln
  field_simp
  ring

/-- The centre of a row-average product under a stationary covariance is the
covariance at the lag difference. -/
theorem window_matrix_trace (n l : ℕ) (hln : l < n) (γ : ℤ → ℝ)
    (heven : ∀ k, γ (-k) = γ k) (s s' : Fin (l+1)) :
    (Paper1Revision27.covarianceSection n γ * windowMatrix n l s s').trace =
      γ ((s'.val : ℤ) - s.val) := by
  unfold windowMatrix
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp_rw [mul_add, Matrix.trace_add, Matrix.trace_mul_single]
  have hn : 0 < ((n - l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hln
  have hk (k : Fin (n-l)) :
      Paper1Revision27.covarianceSection n γ (rowIdx k s') (rowIdx k s) =
        γ ((s.val : ℤ) - s'.val) ∧
      Paper1Revision27.covarianceSection n γ (rowIdx k s) (rowIdx k s') =
        γ ((s.val : ℤ) - s'.val) := by
    have hs := s.isLt; have hs' := s'.isLt; have hkk := k.isLt
    simp only [Paper1Revision27.covarianceSection, rowIdx]
    constructor
    · congr 1; push_cast [show s.val ≤ k.val + l by omega, show s'.val ≤ k.val + l by omega]
      ring
    · rw [← heven]; congr 1
      push_cast [show s.val ≤ k.val + l by omega, show s'.val ≤ k.val + l by omega]
      ring
  simp only [(hk _).1, (hk _).2, op_smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show γ ((s.val : ℤ) - s'.val) = γ ((s'.val : ℤ) - s.val) by rw [← heven]; congr 1; ring]
  field_simp
  ring

/-- Fibres of size at most `c` bound the Frobenius energy of a sum of matrix units. -/
theorem frobSq_sum_single_le {m K : Type*} [Fintype m] [DecidableEq m] [Fintype K]
    (e : K → m × m) (w : K → ℝ) (c : ℕ)
    (hfib : ∀ p, (Finset.univ.filter (fun k => e k = p)).card ≤ c) :
    frobSq (∑ k, Matrix.single (e k).1 (e k).2 (w k)) ≤ c * ∑ k, (w k)^2 := by
  classical
  have hentry (p : m × m) : (∑ k, Matrix.single (e k).1 (e k).2 (w k)) p.1 p.2 =
      ∑ k ∈ Finset.univ.filter (fun k => e k = p), w k := by
    rw [Matrix.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rcases p with ⟨i, j⟩
    by_cases h : e k = (i, j)
    · simp [h, Matrix.single_apply_same]
    · have hne : ¬((e k).1 = i ∧ (e k).2 = j) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
      simp [hne, h]
  unfold frobSq
  rw [← Fintype.sum_prod_type' (f := fun i j => ((∑ k, Matrix.single (e k).1 (e k).2 (w k)) i j)^2)]
  simp_rw [hentry]
  calc
    _ ≤ ∑ p : m × m, (c:ℝ) * ∑ k ∈ Finset.univ.filter (fun k => e k = p), (w k)^2 := by
      apply Finset.sum_le_sum
      intro p _
      refine (sq_sum_le_card_mul_sum_sq).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib p)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise]

theorem rowIdx_injective {n l : ℕ} (s : Fin (l+1)) :
    Function.Injective (fun k : Fin (n-l) => rowIdx k s) := by
  intro k k' h
  have h' := congrArg Fin.val h
  simp only [rowIdx] at h'
  have := s.isLt
  exact Fin.ext (by omega)

/-- Each row-average product matrix has Frobenius energy at most `1/(n-l)`. -/
theorem window_matrix_frobSq_le (n l : ℕ) (hln : l < n) (s s' : Fin (l+1)) :
    frobSq (windowMatrix n l s s') ≤ 1/((n-l : ℕ) : ℝ) := by
  classical
  let T : ℝ := ((n-l : ℕ) : ℝ)
  have hT : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  let w : ℝ := 1/(2*T)
  let e : Bool × Fin (n-l) → Fin n × Fin n := fun p =>
    if p.1 then (rowIdx p.2 s, rowIdx p.2 s') else (rowIdx p.2 s', rowIdx p.2 s)
  have hrep : windowMatrix n l s s' =
      ∑ p : Bool × Fin (n-l), Matrix.single (e p).1 (e p).2 w := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, ite_true, Bool.false_eq_true, ite_false]
    rw [← Finset.sum_add_distrib]
    rfl
  have hfib (p : Fin n × Fin n) :
      (Finset.univ.filter (fun q => e q = p)).card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (fun q : Bool × Fin (n-l) => q.1)
      (s := Finset.univ.filter (fun q => e q = p)) (t := (Finset.univ : Finset Bool))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        rintro ⟨b, k⟩ hk ⟨b', k'⟩ hk' hbb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
        simp only at hbb
        subst hbb
        cases b
        · have h1 := congrArg Prod.fst (hk.trans hk'.symm)
          simp only [e, Bool.false_eq_true, ite_false] at h1
          rw [rowIdx_injective s' h1]
        · have h1 := congrArg Prod.fst (hk.trans hk'.symm)
          simp only [e, ite_true] at h1
          rw [rowIdx_injective s h1])
    simpa using h
  rw [hrep]
  refine (frobSq_sum_single_le e (fun _ => w) 2 hfib).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp only [w, T]
  push_cast
  field_simp

/-- Frobenius coordinates of a square matrix. -/
noncomputable def frobVec {m : Type*} [Fintype m] (A : Matrix m m ℝ) : EuclideanSpace ℝ (m × m) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

theorem frobSq_eq_norm_sq {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    frobSq A = ‖frobVec A‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, frobSq]
  simp only [frobVec, WithLp.ofLp_toLp]
  exact (Fintype.sum_prod_type' (f := fun i j => A i j ^ 2)).symm

/-- Row-wise Cauchy–Schwarz: the operator action is bounded by the Frobenius norm. -/
theorem mulVec_norm_sq_le_frobSq {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖^2 ≤ frobSq M * ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, frobSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The deterministic least-squares step of Theorem 6.2: a Gram perturbation of
Frobenius size at most `σ/8` and a centred score of size `u` give the coefficient
radius `8(u + ‖tail‖)/σ`, and the sample Gram matrix is positive definite. -/
theorem ols_error_of_events {l : ℕ} (Gh G : Matrix (Fin l) (Fin l) ℝ)
    (v φ tail : EuclideanSpace ℝ (Fin l)) (σ u : ℝ) (hσ : 0 < σ)
    (hsymm : Gh.IsHermitian)
    (hG : ∀ x, (σ/4)*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G x, x⟫_ℝ)
    (hD : frobSq (Gh - G) ≤ (σ/8)^2)
    (hw : ‖v - Matrix.toEuclideanCLM (𝕜 := ℝ) Gh φ - tail‖ ≤ u) :
    Gh.PosDef ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Gh⁻¹ v - φ‖ ≤ 8*(u+‖tail‖)/σ := by
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  have hop (x : EuclideanSpace ℝ (Fin l)) : ‖M (Gh - G) x‖ ≤ (σ/8)*‖x‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have h1 := mulVec_norm_sq_le_frobSq (Gh - G) x
    have h2 := mul_le_mul_of_nonneg_right hD (sq_nonneg ‖x‖)
    nlinarith
  have hquad (x : EuclideanSpace ℝ (Fin l)) : (σ/8)*‖x‖^2 ≤ ⟪M Gh x, x⟫_ℝ := by
    have h1 := hG x
    have h2 : |⟪M (Gh - G) x, x⟫_ℝ| ≤ (σ/8)*‖x‖^2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hop x) (norm_nonneg _)
    have h3 : ⟪M Gh x, x⟫_ℝ = ⟪M G x, x⟫_ℝ + ⟪M (Gh - G) x, x⟫_ℝ := by
      have hs : M (Gh - G) x = M Gh x - M G x := by
        rw [map_sub M Gh G]; rfl
      rw [hs, inner_sub_left]
      ring
    have h4 := (abs_le.mp h2).1
    change (σ/4)*‖x‖^2 ≤ ⟪M G x, x⟫_ℝ at h1
    linarith
  have hpd : Gh.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hsymm
    intro v hv
    let x : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 v
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr (by
      intro hz
      apply hv
      exact congrArg WithLp.ofLp hz)
    have hp : 0 < ⟪M Gh x, x⟫_ℝ := lt_of_lt_of_le (by positivity) (hquad x)
    rw [real_inner_comm x (M Gh x)] at hp
    change 0 < ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) Gh x⟫_ℝ at hp
    rw [Matrix.inner_toEuclideanCLM] at hp
    simpa only [x, WithLp.ofLp_toLp, star_trivial] using hp
  refine ⟨hpd, ?_⟩
  have hunit : IsUnit Gh.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hone : M Gh * M Gh⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
  have hinv : M Gh (M Gh⁻¹ v) = v := by
    change (M Gh * M Gh⁻¹) v = v
    rw [hone]
    rfl
  let e := M Gh⁻¹ v - φ
  have hGh : M G e + M (Gh - G) e = M Gh e := by
    have hs : M (Gh - G) e = M Gh e - M G e := by
      rw [map_sub M Gh G]; rfl
    rw [hs]
    abel
  have hGe : M Gh e = v - M Gh φ := by
    simp only [e, map_sub, hinv]
  have heq : M G e + M (Gh - G) e = (v - M Gh φ - tail) + tail := by
    rw [hGh, hGe]
    abel
  have hm : (σ/4)*‖e‖^2 ≤ ⟪M G e, e⟫_ℝ := hG e
  have herr := Paper1Revision23.normal_equation_error_le e (M G e) (M (Gh - G) e)
    (v - M Gh φ - tail) tail (σ/4) (σ/8) (by linarith) hm (hop e) heq
  refine herr.trans ?_
  rw [show σ/4 - σ/8 = σ/8 by ring, div_div_eq_mul_div, mul_comm]
  have := norm_nonneg tail
  exact div_le_div_of_nonneg_right (by nlinarith [hw]) hσ.le

/-- Lag symmetry of an even covariance, in the `lagGram` indexing. -/
theorem even_lag (γ : ℤ → ℝ) (heven : ∀ k, γ (-k) = γ k) (i j : ℕ) :
    γ ((j : ℤ) - i) = γ (((max i j - min i j : ℕ) : ℕ) : ℤ) := by
  by_cases h : i ≤ j
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]
  · have hh := (lt_of_not_ge h).le
    rw [max_eq_left hh, min_eq_right hh, Nat.cast_sub hh, ← heven]
    congr 1; ring

theorem ols_gram_symm (n l : ℕ) (y : Fin n → ℝ) : (olsGram n l y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, olsGram, windowProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Matrix of the `i`-th centred score `v̂ᵢ - (Ĝφ)ᵢ` as a quadratic form. -/
noncomputable def residualMatrix (n l : ℕ) (φ : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    Matrix (Fin n) (Fin n) ℝ :=
  windowMatrix n l i.succ 0 - ∑ j : Fin l, φ j • windowMatrix n l i.succ j.succ

theorem residual_matrix_hermitian (n l : ℕ) (φ : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    (residualMatrix n l φ i).IsHermitian := by
  unfold residualMatrix Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, star_trivial, (window_matrix_hermitian n l _ _).eq]

theorem residual_matrix_evaluation (n l : ℕ) (hln : l < n) (φ : EuclideanSpace ℝ (Fin l))
    (i : Fin l) (y : Fin n → ℝ) :
    y ⬝ᵥ residualMatrix n l φ i *ᵥ y =
      olsTarget n l y i - (Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y) φ) i := by
  unfold residualMatrix
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
    window_matrix_evaluation n l hln]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, window_matrix_evaluation n l hln, smul_eq_mul]
  simp only [olsTarget, WithLp.ofLp_toLp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    olsGram]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem residual_matrix_trace (n l : ℕ) (hln : l < n) (γ : ℤ → ℝ)
    (heven : ∀ k, γ (-k) = γ k) (φ : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    (Paper1Revision27.covarianceSection n γ * residualMatrix n l φ i).trace =
      lagVector l (fun k : ℕ => γ k) i -
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) φ) i := by
  unfold residualMatrix
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sum, Matrix.trace_sum,
    window_matrix_trace n l hln γ heven]
  simp only [Matrix.mul_smul, Matrix.trace_smul, window_matrix_trace n l hln γ heven,
    smul_eq_mul, lagVector, WithLp.ofLp_toLp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, lagGram, Fin.val_succ, Fin.val_zero]
  congr 1
  · rw [← heven]; congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 1
    rw [← even_lag γ heven i.val j.val]
    congr 1; push_cast; ring

theorem residual_matrix_frobSq_le (n l : ℕ) (hln : l < n) (φ : EuclideanSpace ℝ (Fin l))
    (i : Fin l) :
    frobSq (residualMatrix n l φ i) ≤ (1 + ∑ j, |φ j|)^2/((n-l : ℕ) : ℝ) := by
  have hT : 0 < ((n-l : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have hW (s s' : Fin (l+1)) : ‖frobVec (windowMatrix n l s s')‖ ≤
      Real.sqrt (1/((n-l : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← frobSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (window_matrix_frobSq_le n l hln s s')
  have hvec : frobVec (residualMatrix n l φ i) = frobVec (windowMatrix n l i.succ 0) -
      ∑ j : Fin l, φ j • frobVec (windowMatrix n l i.succ j.succ) := by
    ext p
    simp [frobVec, residualMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hnorm : ‖frobVec (residualMatrix n l φ i)‖ ≤
      (1 + ∑ j, |φ j|) * Real.sqrt (1/((n-l : ℕ) : ℝ)) := by
    rw [hvec]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add (hW _ _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hW _ _) (abs_nonneg _)
  rw [frobSq_eq_norm_sq]
  calc
    _ ≤ ((1 + ∑ j, |φ j|) * Real.sqrt (1/((n-l : ℕ) : ℝ)))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

section Confidence

open scoped Matrix.Norms.L2Operator

/-- **Finite-sample least-squares confidence (Theorem 6.2, probability step).**
On the stationary Gaussian law of a record of length `n`, with `T = n - l`
regression rows, the least-squares coefficients on `l` own lags are defined
(positive-definite sample Gram matrix) and lie within `8(u + ‖tail‖)/σ` of the
first `l` autoregressive coefficients, except on an event of probability at
most `128 l² K²/(σ² T) + 8 l K²/(T u²)`. Here `σ/4` is the population Gram floor,
`K` bounds the record covariance, and `tail` is the population Yule–Walker
remainder. The two terms are the Chebyshev bounds for the Gram perturbation and
for the centred score. -/
theorem ols_tap_confidence (n l : ℕ) (hln : l < n) (γ : ℤ → ℝ)
    (heven : ∀ k, γ (-k) = γ k) (φ tail : EuclideanSpace ℝ (Fin l)) (σ K u : ℝ)
    (hσ : 0 < σ) (hu : 0 < u)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef)
    (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K)
    (hG : ∀ x, (σ/4)*‖x‖^2 ≤
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) x, x⟫_ℝ)
    (htrue : lagVector l (fun k : ℕ => γ k) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) φ + tail)
    (hφ : ∑ j, |φ j| ≤ 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n γ)).real
      {y | ¬ ((olsGram n l y).PosDef ∧ ‖olsFit n l y - φ‖ ≤ 8*(u+‖tail‖)/σ)} ≤
      128*(l:ℝ)^2*K^2/(σ^2*((n-l : ℕ) : ℝ)) + 8*(l:ℝ)*K^2/(((n-l : ℕ) : ℝ)*u^2) := by
  classical
  let S := Paper1Revision27.covarianceSection n γ
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  let T : ℝ := ((n-l : ℕ) : ℝ)
  have hT : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  let Gp := lagGram l (fun k : ℕ => γ k)
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  -- Gram entries as centred quadratic forms
  let W := fun (i j : Fin l) => windowMatrix n l i.succ j.succ
  let gE := fun (i j : Fin l) (y : EuclideanSpace ℝ (Fin n)) => olsGram n l y i j - Gp i j
  have hgE (i j : Fin l) (y : EuclideanSpace ℝ (Fin n)) :
      gE i j y = y ⬝ᵥ W i j *ᵥ y - (S * W i j).trace := by
    simp only [gE, W, S, Gp]
    rw [window_matrix_evaluation n l hln, window_matrix_trace n l hln γ heven]
    simp only [olsGram, lagGram, Fin.val_succ]
    congr 1
    rw [← even_lag γ heven i.val j.val]
    congr 1; push_cast; ring
  have hgMom (i j : Fin l) := Paper1Revision40a.gaussian_quadratic_second_moment_le S (W i j) hS
    (window_matrix_hermitian n l _ _) K hK
  have hgInt (i j : Fin l) : Integrable (fun y => (gE i j y)^2) P := by
    simp_rw [hgE]; exact (hgMom i j).1
  have hgVar (i j : Fin l) : (∫ y, (gE i j y)^2 ∂P) ≤ 2*K^2*(1/T) := by
    simp_rw [hgE]
    refine (hgMom i j).2.trans ?_
    exact mul_le_mul_of_nonneg_left (window_matrix_frobSq_le n l hln _ _) (by positivity)
  let Z := fun y => ∑ i, ∑ j, (gE i j y)^2
  have hZint : Integrable Z P := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hgInt i j
  have hZmean : (∫ y, Z y ∂P) ≤ (l:ℝ)^2*(2*K^2*(1/T)) := by
    simpa [Fintype.card_fin] using
      Paper1Revision23.frobenius_error_mean_le P gE _ hgInt hgVar
  have hZn (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ Z y := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- centred scores
  let R := fun i : Fin l => residualMatrix n l φ i
  let rE := fun (i : Fin l) (y : EuclideanSpace ℝ (Fin n)) =>
    olsTarget n l y i - (M (olsGram n l y) φ) i - tail i
  have hrE (i : Fin l) (y : EuclideanSpace ℝ (Fin n)) :
      rE i y = y ⬝ᵥ R i *ᵥ y - (S * R i).trace := by
    simp only [rE, R, S]
    rw [residual_matrix_evaluation n l hln, residual_matrix_trace n l hln γ heven, htrue]
    simp only [PiLp.add_apply]
    ring
  have hrMom (i : Fin l) := Paper1Revision40a.gaussian_quadratic_second_moment_le S (R i) hS
    (residual_matrix_hermitian n l φ i) K hK
  have hrInt (i : Fin l) : Integrable (fun y => (rE i y)^2) P := by
    simp_rw [hrE]; exact (hrMom i).1
  have hrVar (i : Fin l) : (∫ y, (rE i y)^2 ∂P) ≤ 2*K^2*(4/T) := by
    simp_rw [hrE]
    refine (hrMom i).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (residual_matrix_frobSq_le n l hln φ i).trans ?_
    apply div_le_div_of_nonneg_right _ hT.le
    have h0 : 0 ≤ ∑ j, |φ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  let Z₂ := fun y => ∑ i, (rE i y)^2
  have hZ₂int : Integrable Z₂ P := integrable_finsetSum _ fun i _ => hrInt i
  have hZ₂mean : (∫ y, Z₂ y ∂P) ≤ (l:ℝ)*(2*K^2*(4/T)) := by
    rw [integral_finsetSum _ (fun i _ => hrInt i)]
    calc
      _ ≤ ∑ _ : Fin l, 2*K^2*(4/T) := Finset.sum_le_sum fun i _ => hrVar i
      _ = _ := by simp
  have hZ₂n (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ Z₂ y :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the bad event lies in the union of the two Chebyshev events
  have hsub : {y : EuclideanSpace ℝ (Fin n) |
      ¬ ((olsGram n l y).PosDef ∧ ‖olsFit n l y - φ‖ ≤ 8*(u+‖tail‖)/σ)} ⊆
      {y | (σ/8)^2 ≤ Z y} ∪ {y | u^2 ≤ Z₂ y} := by
    intro y hy
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hgood
    apply hy
    have hD : frobSq (olsGram n l y - Gp) ≤ (σ/8)^2 := by
      refine le_of_eq_of_le ?_ hgood.1.le
      rfl
    have hw : ‖olsTarget n l y - M (olsGram n l y) φ - tail‖ ≤ u := by
      apply nonneg_le_nonneg_of_sq_le_sq hu.le
      rw [← pow_two, EuclideanSpace.real_norm_sq_eq]
      have : (∑ i, ((olsTarget n l y - M (olsGram n l y) φ - tail) i)^2) = Z₂ y := rfl
      rw [this]
      nlinarith [hgood.2]
    exact ols_error_of_events (olsGram n l y) Gp (olsTarget n l y) φ tail σ u hσ
      (ols_gram_symm n l y) hG hD hw
  have hA := Paper1Revision23.bad_event_le_mean_div P Z hZint hZn (c := (σ/8)^2) (by positivity)
  have hB := Paper1Revision23.bad_event_le_mean_div P Z₂ hZ₂int hZ₂n (c := u^2) (by positivity)
  have hA' : P.real {y | (σ/8)^2 ≤ Z y} ≤ 128*(l:ℝ)^2*K^2/(σ^2*T) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hA.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hZmean (by positivity : (0:ℝ) ≤ σ^2*T)
    calc
      _ ≤ (l:ℝ)^2*(2*K^2*(1/T))*(σ^2*T) := h
      _ = _ := by field_simp; ring
  have hB' : P.real {y | u^2 ≤ Z₂ y} ≤ 8*(l:ℝ)*K^2/(T*u^2) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hB.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hZ₂mean (by positivity : (0:ℝ) ≤ T*u^2)
    calc
      _ ≤ (l:ℝ)*(2*K^2*(4/T))*(T*u^2) := h
      _ = _ := by field_simp; ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hA' hB'))

end Confidence

end Paper1Revision40b
