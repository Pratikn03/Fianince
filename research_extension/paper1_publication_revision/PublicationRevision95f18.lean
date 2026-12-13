import PublicationRevision95f15
import PublicationRevision95f17

/-!
# Paper 1, Revision 95f18: two verified reports on one history of `1,000` prices

* Part 1: the joint state of economy 0 and of the filters of economy 1 along its prices.
* Part 2: the total variation distance of the two laws of `1,000` consecutive stationary pricing errors is at most
  `0.00042`.
* Part 3: the full record (`1,000` prices and the reports, with the covariances of the stationary path), and the printed
  lower bounds for it, with no hypothesis left.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Matrix Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped ENNReal MatrixOrder

/-! ## Part 1: the joint state -/

/-- Transition of `(x_t, u_{1,t+1}, u_{2,t+1}, y_{1,t+1}, y_{2,t+1})`: the flows `u` of economy 0 and the filters `y`
with the
weights and memories of economy 1. -/
noncomputable def jF : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.3, 0.5, 0.5, 0, 0;
    0.2 / 2 * 0.3, (0.5 - 0.05 / √3) + 0.2 / 2 * 0.5, 0.2 / 2 * 0.5, 0, 0;
    0.2 / 2 * 0.3, 0.2 / 2 * 0.5, (0.5 + 0.05 / √3) + 0.2 / 2 * 0.5, 0, 0;
    0.2 / 4 * 0.3, 0.2 / 4 * 0.5, 0.2 / 4 * 0.5, 0.5 - 0.05, 0;
    3 * 0.2 / 4 * 0.3, 3 * 0.2 / 4 * 0.5, 3 * 0.2 / 4 * 0.5, 0, 0.5 + 0.05 / 3]

noncomputable def jG : Fin 5 → ℝ := ![1, 0.2 / 2, 0.2 / 2, 0.2 / 4, 3 * 0.2 / 4]

/-- Difference of the two predictors of the next price. -/
noncomputable def jc : Fin 5 → ℝ := ![0, 0.5, 0.5, -0.5, -0.5]

/-- Selection of the state of economy 0, and of the state seen by the filters of economy 1. -/
noncomputable def sel0 : Matrix (Fin 3) (Fin 5) ℝ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0]
noncomputable def sel1 : Matrix (Fin 3) (Fin 5) ℝ := !![1, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

theorem sel0_F : sel0 * jF = ecoF 0 * sel0 := by
  show sel0 * jF = transition 0.3 0.5 (0.2 / 2) (0.2 / 2) (0.5 - 0.05 / √3) (0.5 + 0.05 / √3) * sel0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sel0, jF, transition, Matrix.mul_apply, Fin.sum_univ_succ]

theorem sel0_G : sel0 *ᵥ jG = ecoG 0 := by
  show sel0 *ᵥ jG = loading (0.2 / 2) (0.2 / 2)
  ext i
  fin_cases i <;> simp [sel0, jG, loading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem sel1_F : sel1 * jF = ecoF 1 * sel1 + vecMulVec (ecoG 1) jc := by
  show sel1 * jF = transition 0.3 0.5 (0.2 / 4) (3 * 0.2 / 4) (0.5 - 0.05) (0.5 + 0.05 / 3) * sel1 +
    vecMulVec (loading (0.2 / 4) (3 * 0.2 / 4)) jc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sel1, jF, jc, loading, transition, Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec]

theorem sel1_G : sel1 *ᵥ jG = ecoG 1 := by
  show sel1 *ᵥ jG = loading (0.2 / 4) (3 * 0.2 / 4)
  ext i
  fin_cases i <;> simp [sel1, jG, loading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

namespace Iv

def jFI : Fin 5 → Fin 5 → Iv :=
  let a := frac (3 : ℕ) (10 ^ 1)
  let k := frac (5 : ℕ) (10 ^ 1)
  let z := frac 0 1
  let w := (wI 0).1
  let w1 := (wI 1).1
  let w2 := (wI 1).2
  ![![a, k, k, z, z], ![mul w a, add (rI 0).1 (mul w k), mul w k, z, z], ![mul w a, mul w k, add (rI 0).2 (mul w k),
    z, z],
    ![mul w1 a, mul w1 k, mul w1 k, (rI 1).1, z], ![mul w2 a, mul w2 k, mul w2 k, z, (rI 1).2]]

def jGI : Fin 5 → Iv := ![frac 1 1, (wI 0).1, (wI 0).1, (wI 1).1, (wI 1).2]

def jcI : Fin 5 → Iv := ![frac 0 1, frac (5 : ℕ) (10 ^ 1), frac (5 : ℕ) (10 ^ 1), neg (frac (5 : ℕ) (10 ^ 1)),
  neg (frac (5 : ℕ) (10 ^ 1))]

end Iv

theorem jF_enc (i j : Fin 5) : In (jF i j) (Iv.jFI i j) := by
  have a := In.sci 3 1
  have k := In.sci 5 1
  have w : In (0.2 / 2 : ℝ) (Iv.wI 0).1 := (In.sci 2 1).div (In.ofNat 2)
  have w1 : In (0.2 / 4 : ℝ) (Iv.wI 1).1 := (In.sci 2 1).div (In.ofNat 4)
  have w2 : In (3 * 0.2 / 4 : ℝ) (Iv.wI 1).2 := ((In.ofNat 3).mul (In.sci 2 1)).div (In.ofNat 4)
  have r1 : In (0.5 - 0.05 / √3 : ℝ) (Iv.rI 0).1 := (In.sci 5 1).sub ((In.sci 5 2).div (In.ofNat 3).sqrt)
  have r2 : In (0.5 + 0.05 / √3 : ℝ) (Iv.rI 0).2 := (In.sci 5 1).add ((In.sci 5 2).div (In.ofNat 3).sqrt)
  have r3 : In (0.5 - 0.05 : ℝ) (Iv.rI 1).1 := (In.sci 5 1).sub (In.sci 5 2)
  have r4 : In (0.5 + 0.05 / 3 : ℝ) (Iv.rI 1).2 := (In.sci 5 1).add ((In.sci 5 2).div (In.ofNat 3))
  fin_cases i <;> fin_cases j
  exacts [a, k, k, In.zero, In.zero, w.mul a, r1.add (w.mul k), w.mul k, In.zero, In.zero,
    w.mul a, w.mul k, r2.add (w.mul k), In.zero, In.zero, w1.mul a, w1.mul k, w1.mul k, r3, In.zero,
    w2.mul a, w2.mul k, w2.mul k, In.zero, r4]

theorem jG_enc (i : Fin 5) : In (jG i) (Iv.jGI i) := by
  have w : In (0.2 / 2 : ℝ) (Iv.wI 0).1 := (In.sci 2 1).div (In.ofNat 2)
  have w1 : In (0.2 / 4 : ℝ) (Iv.wI 1).1 := (In.sci 2 1).div (In.ofNat 4)
  have w2 : In (3 * 0.2 / 4 : ℝ) (Iv.wI 1).2 := ((In.ofNat 3).mul (In.sci 2 1)).div (In.ofNat 4)
  fin_cases i
  exacts [In.one, w, w, w1, w2]

theorem jc_enc (i : Fin 5) : In (jc i) (Iv.jcI i) := by
  fin_cases i
  exacts [In.zero, In.sci 5 1, In.sci 5 1, (In.sci 5 1).neg, (In.sci 5 1).neg]

def ly5 : Iv.Lyap 5 := ⟨![![1234009334601014716613718133981, 157727743269225786474027510190,
    163886991351020320685401222550, 77812334759651646773516863262, 243797303352905944016172644705],
    ![157727743269225786474027510190, 24684590726748148122669816785, 26399174405346677313836659624,
      12052905967816856092724617632, 39029172546556191365950868612],
    ![163886991351020320685401222550, 26399174405346677313836659624, 28373356865956737132276392372,
      12867995530173982255747293582, 41902393168488899737048478531],
    ![77812334759651646773516863262, 12052905967816856092724617632, 12867995530173982255747293582,
      5888664751677276345852527889, 19031459768189490348186678462],
    ![243797303352905944016172644705, 39029172546556191365950868612, 41902393168488899737048478531,
      19031459768189490348186678462, 61897056278308536374291507173]], 10 ^ 30,
    ![1000000000, 189083272, 212254520, 90909091, 310344828], 10 ^ 9, 764750, 10 ^ 6, 1, 10 ^ 26⟩

theorem jS_cert : (∃! S : Matrix (Fin 5) (Fin 5) ℝ, S = jF * S * jFᵀ + vecMulVec jG jG) ∧
    ∀ S : Matrix (Fin 5) (Fin 5) ℝ, S = jF * S * jFᵀ + vecMulVec jG jG → ∀ i j, In (S i j)
        (ly5.sol i j) := lyap_cert jF_enc jG_enc ly5 (by decide +kernel)

/-- Stationary covariance of the joint state. -/
noncomputable def jS : Matrix (Fin 5) (Fin 5) ℝ := jS_cert.1.choose

theorem jS_eq : jS = jF * jS * jFᵀ + vecMulVec jG jG := jS_cert.1.choose_spec.1

theorem jS_enc (i j : Fin 5) : In (jS i j) (ly5.sol i j) := jS_cert.2 jS jS_eq i j

theorem jS_symm : jSᵀ = jS := by
  refine jS_cert.1.choose_spec.2 _ ?_
  show jSᵀ = jF * jSᵀ * jFᵀ + vecMulVec jG jG
  conv_lhs => rw [jS_eq]
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  congr 1
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem jS_posDef : jS.PosDef := posDef_of_quad jS_symm (posDef_cert 5 jS_symm jS_enc (by decide +kernel)).1

/-- The first three components have the stationary covariance of economy 0. -/
theorem jS_sel0 : sel0 * jS * sel0ᵀ = statCov 0 := by
  refine statCov_of_eq 0 ?_
  conv_lhs => rw [jS_eq]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, sel0_G]
  congr 1
  have e : jFᵀ * sel0ᵀ = sel0ᵀ * (ecoF 0)ᵀ := by rw [← Matrix.transpose_mul, sel0_F, Matrix.transpose_mul]
  calc sel0 * (jF * jS * jFᵀ) * sel0ᵀ = (sel0 * jF) * jS * (jFᵀ * sel0ᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [sel0_F, e]; simp only [Matrix.mul_assoc]

theorem sel0_pow (h : ℕ) : sel0 * jF ^ h = ecoF 0 ^ h * sel0 := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, sel0_F, ← Matrix.mul_assoc, ← pow_succ]

/-- Price covariances computed from the joint state are those of economy 0. -/
theorem jS_lag (h : ℕ) : (jF ^ h * jS) 0 0 = (ecoF 0 ^ h * statCov 0) 0 0 := by
  have e : ecoF 0 ^ h * statCov 0 = sel0 * (jF ^ h * jS) * sel0ᵀ := by
    rw [← jS_sel0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← sel0_pow]
    simp only [Matrix.mul_assoc]
  have k : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, (sel0 * A * sel0ᵀ) 0 0 = A 0 0 := by
    intro A
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp [sel0, Fin.sum_univ_succ]
  rw [e, k]

/-! ## Part 2: the distance of the two price laws -/

/-- A square root of a positive semidefinite matrix. -/
theorem exists_root {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) : ∃ L : Matrix (Fin n) (Fin n) ℝ,
    L * Lᵀ = C := by
  have hh : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    have h : (CFC.sqrt C).IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact ⟨CFC.sqrt C, by rw [hh]; exact CFC.sqrt_mul_sqrt_self C hC.nonneg⟩

theorem gramSemidef {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) : (R * Rᵀ).PosSemidef := by
  have := Matrix.posSemidef_self_mul_conjTranspose R
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- Law of `n` consecutive stationary prices of economy `e`. -/
noncomputable def pathLaw (n : ℕ) (e : Fin 2) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Matrix.of fun i j : Fin n => lagCov e (i.val, 0) (j.val, 0))

instance (n : ℕ) (e : Fin 2) : IsProbabilityMeasure (pathLaw n e) := by unfold pathLaw; infer_instance

/-- `diag (C, I_T)`. -/
noncomputable def blk (T : ℕ) (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin (3 + T)) (Fin (3 + T)) ℝ :=
  (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin T) (Fin T) ℝ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem blk_det (T : ℕ) (C : Matrix (Fin 3) (Fin 3) ℝ) : (blk T C).det = C.det := by
  unfold blk
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem blk_apply (T : ℕ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ i j, blk T C (Fin.castAdd T i) (Fin.castAdd T j) = C i j) ∧
    (∀ i j, blk T C (Fin.castAdd T i) (Fin.natAdd 3 j) = 0) ∧ (∀ i j, blk T C (Fin.natAdd 3 i) (Fin.castAdd T j) = 0) ∧
    ∀ i j, blk T C (Fin.natAdd 3 i) (Fin.natAdd 3 j) = if i = j then 1 else 0 := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> simp [blk, Matrix.one_apply]

theorem blk_posDef (T : ℕ) {C : Matrix (Fin 3) (Fin 3) ℝ} (hs : Cᵀ = C) (hC : ∀ x, x ≠ 0 → 0 < quad C x) :
    (blk T C).PosDef := by
  obtain ⟨b1, b2, b3, b4⟩ := blk_apply T C
  refine posDef_of_quad ?_ fun x hx => ?_
  · unfold blk
    rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, hs]
    simp
  · have e : quad (blk T C) x = quad C (fun i => x (Fin.castAdd T i)) + ∑ r : Fin T, x (Fin.natAdd 3 r) ^ 2 := by
      unfold quad
      rw [Fin.sum_univ_add]
      simp only [Fin.sum_univ_add, b1, b2, b3, b4]
      simp [sq]
    rw [e]
    by_cases h : (fun i => x (Fin.castAdd T i)) = 0
    · have q0 : quad C (fun i => x (Fin.castAdd T i)) = 0 := by rw [h]; simp [quad]
      rw [q0, zero_add]
      have : ∃ r : Fin T, x (Fin.natAdd 3 r) ≠ 0 := by
        by_contra hn
        push Not at hn
        refine hx (funext fun i => ?_)
        refine Fin.addCases (fun i => ?_) (fun r => ?_) i
        · exact congrFun h i
        · exact hn r
      obtain ⟨r, hr⟩ := this
      exact Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r, Finset.mem_univ _, by positivity⟩
    · have := hC _ h
      have k : 0 ≤ ∑ r : Fin T, x (Fin.natAdd 3 r) ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
      linarith

theorem rows_blk {n T : ℕ} (F : Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → ℝ) {m : ℕ} (L : Matrix (Fin 3) (Fin m) ℝ)
    (it : Fin n → ℕ × Fin 3) :
    rows F G L T it * (rows F G L T it)ᵀ = rows F G (1 : Matrix (Fin 3) (Fin 3) ℝ) T it * blk T (L * Lᵀ) *
      (rows F G (1 : Matrix (Fin 3) (Fin 3) ℝ) T it)ᵀ := by
  obtain ⟨b1, b2, b3, b4⟩ := blk_apply T (L * Lᵀ)
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Matrix.transpose_apply, Matrix.mul_apply (M := rows F G (1 : Matrix (Fin 3) (Fin 3) ℝ) T it),
      Fin.sum_univ_add, b1, b2, b3, b4, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  simp only [rows, Matrix.of_apply, Fin.append_left, Fin.append_right, Matrix.mul_one]
  congr 1
  · have e : ∀ a b : Matrix (Fin 3) (Fin 3) ℝ, ∀ i j, ∑ z, (a * L) i z * (b * L) j z = (a * (L * Lᵀ) * bᵀ) i j := by
      intro a b i j
      have : a * (L * Lᵀ) * bᵀ = (a * L) * (b * L)ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, Matrix.mul_apply]
      rfl
    rw [e, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  · simp

theorem jS1_symm : (sel1 * jS * sel1ᵀ)ᵀ = sel1 * jS * sel1ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, jS_symm, Matrix.mul_assoc]

/-- Covariance of the state that the filters of economy 1 reach on the prices of economy 0. -/
theorem jS1_entries (i j : Fin 3) : (sel1 * jS * sel1ᵀ) i j = jS (![0, 3, 4] i) (![0, 3, 4] j) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [sel1, Fin.sum_univ_succ]

def Iv.S1a : Fin 3 → Fin 3 → Iv := fun i j => ly5.sol (![0, 3, 4] i) (![0, 3, 4] j)

theorem S1a_enc (i j : Fin 3) : In ((sel1 * jS * sel1ᵀ) i j) (Iv.S1a i j) := by
  rw [jS1_entries]
  exact jS_enc _ _

theorem statCov_enc (e : Fin 2) (i j : Fin 3) : In (statCov e i j) (Iv.lagTab e 0 i j) := by
  have := lag_enc e 0 (by norm_num) i j
  rwa [pow_zero, Matrix.one_mul] at this

def Iv.vI5 : Iv := sumI 5 fun i => mul (jcI i) (sumI 5 fun j => mul (ly5.sol i j) (jcI j))

/-- The mean square of the difference of the two predictors, `6.4 × 10⁻¹⁰`. -/
theorem pred_gap : In (jc ⬝ᵥ jS *ᵥ jc) Iv.vI5 :=
  In.sumI 5 fun i => (jc_enc i).mul (In.sumI 5 fun j => (jS_enc i j).mul (jc_enc j))

/-- **Distance of the two price laws.** For at most `1,000` consecutive stationary prices the total variation distance
between
the two economies is at most `0.00042`. -/
theorem path_tv {T : ℕ} (hT : T ≤ 999) : tvDist (pathLaw (T + 1) 0) (pathLaw (T + 1) 1) ≤ 0.00042 := by
  obtain ⟨L, hL⟩ := exists_root jS_posDef.posSemidef
  set R0 := rows jF jG L T (dates (T + 1)) with hR0
  set R1 := rows (ecoF 1) (ecoG 1) (sel1 * L) T (dates (T + 1)) with hR1
  set N := shiftN jF jG jc L T with hN
  have hR : R0 = R1 * (1 + N) := rows_shift sel1_F sel1_G (by
    intro j
    fin_cases j <;> simp [sel1]) (T + 1) le_rfl
  have ids : ∀ i : Fin (T + 1), (dates (d := 5) (T + 1) i).1 ≤ T := fun i => Nat.lt_succ_iff.1 i.isLt
  have ids3 : ∀ i : Fin (T + 1), (dates (d := 3) (T + 1) i).1 ≤ T := fun i => Nat.lt_succ_iff.1 i.isLt
  -- economy 0
  have law0 : pathLaw (T + 1) 0 = (multivariateGaussian 0 ((1 + N) * 1 * (1 + N)ᵀ)).map (act R1) := by
    have psd : ((1 + N) * 1 * (1 + N)ᵀ).PosSemidef := by
      rw [Matrix.mul_one]
      exact gramSemidef (1 + N)
    rw [gaussian_map R1 psd]
    unfold pathLaw
    congr 1
    have e : R1 * ((1 + N) * 1 * (1 + N)ᵀ) * R1ᵀ = R0 * R0ᵀ := by
      rw [hR, Matrix.transpose_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e]
    ext i j
    rw [rows_gram hL jS_eq ids]
    simp only [Matrix.of_apply, lagCov, sysCov, dates]
    by_cases h : j.val ≤ i.val
    · rw [ite_eq_left h]
      refine Eq.trans ?_ (ite_eq_left h).symm
      exact (jS_lag _).symm
    · rw [ite_eq_right h]
      refine Eq.trans ?_ (ite_eq_right h).symm
      exact (jS_lag _).symm
  -- the shifted news
  have low : (1 + N).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij'.ne, zero_add, hN, shiftN, Matrix.of_apply]
    revert hij'
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · intro _
      simp
    · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
      · intro h
        exfalso
        have : 5 + a.val < b.val := h
        have := b.isLt
        omega
      · intro h
        have h' : 5 + a.val < 5 + b.val := h
        simp only [Fin.addCases_right]
        rw [ite_eq_right (by omega)]
  have diag : ∀ i, (1 + N) i i = 1 := by
    intro i
    rw [Matrix.add_apply, Matrix.one_apply_eq, hN, shiftN, Matrix.of_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  set v := jc ⬝ᵥ jS *ᵥ jc with hv
  have kl := CurrentMM.p1_kl_triangular_gaussian 1 one_ne_zero (1 + N) low diag
  rw [add_sub_cancel_left, shiftN_size hL jS_eq, ← hv] at kl
  have step1 : tvDist (multivariateGaussian 0 ((1 + N) * 1 * (1 + N)ᵀ)) (multivariateGaussian 0 1) ≤
      √(1 / 2 * ((T : ℝ) * v) / 2) := by
    have id1 : multivariateGaussian 0 (1 : Matrix (Fin (5 + T)) (Fin (5 + T)) ℝ) =
        (CurrentMM.iidGauss (5 + T) 1).map (WithLp.toLp 2) := by
      rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
      rfl
    have mt : Measurable (WithLp.toLp 2 : (Fin (5 + T) → ℝ) → EuclideanSpace ℝ (Fin (5 + T))) := by fun_prop
    have mb : Measurable (1 + N).mulVec := CurrentMM.p1_measurable_mulVec _
    have id2 : multivariateGaussian 0 ((1 + N) * 1 * (1 + N)ᵀ) =
        ((CurrentMM.iidGauss (5 + T) 1).map (1 + N).mulVec).map (WithLp.toLp 2) := by
      rw [← gaussian_map (1 + N) Matrix.PosSemidef.one, id1, Measure.map_map (measurable_act _) mt,
        Measure.map_map mt mb]
      rfl
    have pb : IsProbabilityMeasure ((CurrentMM.iidGauss (5 + T) 1).map (1 + N).mulVec) := prob_map mb
    rw [id1, id2]
    exact (tvDist_map_le _ _ mt).trans (tvDist_le_sqrt_of_klDiv_le _ _ kl.le)
  -- the intermediate record and economy 1
  set C' := sel1 * jS * sel1ᵀ with hC'
  have eC' : (sel1 * L) * (sel1 * L)ᵀ = C' := by
    rw [hC', ← hL, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  set A := rows (ecoF 1) (ecoG 1) (1 : Matrix (Fin 3) (Fin 3) ℝ) T (dates (T + 1)) with hA
  obtain ⟨a1, a2⟩ := posDef_cert 3 jS1_symm S1a_enc (by decide +kernel)
  obtain ⟨b1, b2⟩ := posDef_cert 3 (statCov_symm 1) (statCov_enc 1) (by decide +kernel)
  have mI : ∀ i j, In (((1 / 2 : ℝ) • (C' + statCov 1)) i j) (Iv.avg Iv.S1a (Iv.lagTab 1 0) i j) := fun i j =>
    (In.one.div (In.ofNat 2)).mul ((S1a_enc i j).add (statCov_enc 1 i j))
  obtain ⟨-, c2⟩ := posDef_cert 3 (M := (1 / 2 : ℝ) • (C' + statCov 1))
    (by rw [Matrix.transpose_smul, Matrix.transpose_add, jS1_symm, statCov_symm]) mI (by decide +kernel)
  have p0 := blk_posDef T jS1_symm a1
  have p1 := blk_posDef T (statCov_symm 1) b1
  have mid : (multivariateGaussian 0 (1 : Matrix (Fin (5 + T)) (Fin (5 + T)) ℝ)).map (act R1) =
      (multivariateGaussian 0 (blk T C')).map (act A) := by
    rw [gaussian_map R1 Matrix.PosSemidef.one, gaussian_map A p0.posSemidef, Matrix.mul_one, hR1, rows_blk, eC']
  obtain ⟨L1, hL1⟩ := exists_root (posDef_of_quad (statCov_symm 1) b1).posSemidef
  have law1 : pathLaw (T + 1) 1 = (multivariateGaussian 0 (blk T (statCov 1))).map (act A) := by
    rw [gaussian_map A p1.posSemidef, ← hL1, ← rows_blk]
    unfold pathLaw
    congr 1
    ext i j
    rw [rows_gram hL1 (statCov_eq 1) ids3]
    rfl
  have step2 : tvDist (multivariateGaussian 0 (blk T C')) (multivariateGaussian 0 (blk T (statCov 1))) ≤
      √(1 - (√(√(C'.det * (statCov 1).det)) / √((1 / 2 : ℝ) • (C' + statCov 1)).det) ^ 2) := by
    have hd := hasDensities_gaussian (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin (3 + T))))
      (S := ![blk T C', blk T (statCov 1)]) (fun i => by fin_cases i <;> assumption)
    have k := tvDist_sq_le_affinity hd
    have aff : ∫ x, √(gaussDens 0 (blk T C') x * gaussDens 0 (blk T (statCov 1)) x) =
        √(√(C'.det * (statCov 1).det)) / √((1 / 2 : ℝ) • (C' + statCov 1)).det := by
      rw [gaussian_affinity 0 p0 p1, blk_det, blk_det]
      congr 2
      have : (1 / 2 : ℝ) • (blk T C' + blk T (statCov 1)) = blk T ((1 / 2 : ℝ) • (C' + statCov 1)) := by
        obtain ⟨x1, x2, x3, x4⟩ := blk_apply T C'
        obtain ⟨y1, y2, y3, y4⟩ := blk_apply T (statCov 1)
        obtain ⟨z1, z2, z3, z4⟩ := blk_apply T ((1 / 2 : ℝ) • (C' + statCov 1))
        ext i j
        rw [Matrix.smul_apply, Matrix.add_apply]
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) j
        · rw [x1, y1, z1, Matrix.smul_apply, Matrix.add_apply]
        · rw [x2, y2, z2]; simp
        · rw [x3, y3, z3]; simp
        · rw [x4, y4, z4]
          split_ifs <;> norm_num
      rw [this, blk_det]
    change tvDist (multivariateGaussian 0 (blk T C')) (multivariateGaussian 0 (blk T (statCov 1))) ^ 2 ≤
      1 - (∫ x, √(gaussDens 0 (blk T C') x * gaussDens 0 (blk T (statCov 1)) x)) ^ 2 at k
    rw [aff] at k
    exact Real.le_sqrt_of_sq_le k
  -- assembly
  have t1 : tvDist (pathLaw (T + 1) 0) ((multivariateGaussian 0 (1 : Matrix (Fin (5 + T)) (Fin (5 + T)) ℝ)).map
      (act R1)) ≤
      √(1 / 2 * ((T : ℝ) * v) / 2) := by
    rw [law0]
    exact (tvDist_map_le _ _ (measurable_act R1)).trans step1
  have t2 : tvDist ((multivariateGaussian 0 (1 : Matrix (Fin (5 + T)) (Fin (5 + T)) ℝ)).map (act R1)) (pathLaw
      (T + 1) 1) ≤
      √(1 - (√(√(C'.det * (statCov 1).det)) / √((1 / 2 : ℝ) • (C' + statCov 1)).det) ^ 2) := by
    rw [mid, law1]
    exact (tvDist_map_le _ _ (measurable_act A)).trans step2
  have pm : IsProbabilityMeasure ((multivariateGaussian 0 (1 : Matrix (Fin (5 + T)) (Fin (5 + T)) ℝ)).map (act R1)) :=
    prob_map (measurable_act R1)
  refine (tvDist_triangle _ _ _).trans ((add_le_add t1 t2).trans ?_)
  have vI : In v Iv.vI5 := pred_gap
  have dI := ((a2.mul b2).sqrt.sqrt.div c2.sqrt).pow 2
  have v0 : 0 ≤ v := In.zero.le vI (by decide +kernel)
  have hT' : (T : ℝ) ≤ (999 : ℕ) := by exact_mod_cast hT
  have mono : √(1 / 2 * ((T : ℝ) * v) / 2) ≤ √(1 / 2 * (((999 : ℕ) : ℝ) * v) / 2) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hT' v0) (by norm_num)) (by norm_num))
  refine (add_le_add mono le_rfl).trans ?_
  exact ((((In.one.div (In.ofNat 2)).mul ((In.natCast 999).mul vI)).div (In.ofNat 2)).sqrt.add
    (In.one.sub dI).sqrt).le (In.sci 42 5) (by decide +kernel)

/-! ## Part 3: the full record -/

/-- `M + 5` prices (dates `0, …, M + 4`) followed by the listed reports. The exhibit has `M = 995`. -/
def full (M : ℕ) {k : ℕ} (rp : Fin k → ℕ × Fin 3) : Fin (M + 5 + k) → ℕ × Fin 3 := Fin.append (dates (M + 5)) rp

/-- Any list of prices and reports has a positive semidefinite covariance. -/
theorem histCov_posSemidef {n : ℕ} (it : Fin n → ℕ × Fin 3) (e : Fin 2) (τ : ℝ) : (histCov it e τ).PosSemidef := by
  have hS : (statCov e).PosSemidef := by
    fin_cases e
    · exact (posDef_of_quad (statCov_symm 0) (posDef_cert 3 (statCov_symm 0) (statCov_enc 0)
        (by decide +kernel)).1).posSemidef
    · exact (posDef_of_quad (statCov_symm 1) (posDef_cert 3 (statCov_symm 1) (statCov_enc 1)
        (by decide +kernel)).1).posSemidef
  obtain ⟨L, hL⟩ := exists_root hS
  set T := Finset.univ.sup fun i => (it i).1
  have e1 : histCov it e τ = rows (ecoF e) (ecoG e) L T it * (rows (ecoF e) (ecoG e) L T it)ᵀ +
      Matrix.diagonal fun i => if (it i).2 ≠ 0 then τ ^ 2 else 0 := by
    ext i j
    rw [Matrix.add_apply, rows_gram hL (statCov_eq e) (fun i => Finset.le_sup (f := fun i => (it i).1)
        (Finset.mem_univ i)),
      Matrix.diagonal_apply]
    show lagCov e (it i) (it j) + _ = sysCov (ecoF e) (statCov e) (it i) (it j) + _
    congr 1
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [e1]
  refine (gramSemidef _).add (Matrix.PosSemidef.diagonal fun i => ?_)
  show 0 ≤ ite _ _ _
  split_ifs
  · positivity
  · exact le_rfl

/-- Selection of coordinates. -/
def pick {m n : ℕ} (σ : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ
    (Fin m) := WithLp.toLp 2 fun i => x (σ i)

theorem measurable_pick {m n : ℕ} (σ : Fin m → Fin n) : Measurable (pick σ) := by unfold pick; fun_prop

theorem gaussian_pick {m n : ℕ} (σ : Fin m → Fin n) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    (multivariateGaussian 0 C).map (pick σ) = multivariateGaussian 0 (C.submatrix σ σ) := by
  set M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if σ i = j then 1 else 0 with hM
  have e1 : pick σ = act M := by
    funext x
    ext i
    simp [pick, act, hM, Matrix.mulVec, dotProduct]
  have e2 : M * C * Mᵀ = C.submatrix σ σ := by
    ext i j
    simp [hM, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [e1, gaussian_map M hC, e2]

/-- Covariances depend on the distance of the dates only, so a block of a record is a record. -/
theorem histLaw_pick {m n : ℕ} {it : Fin n → ℕ × Fin 3} {it' : Fin m → ℕ × Fin 3} {σ : Fin m → Fin n} {c : ℕ}
    (hσ : Function.Injective σ) (h : ∀ i, it (σ i) = (c + (it' i).1, (it' i).2)) (τ : ℝ) (e : Fin 2) :
    (histLaw it τ e).map (pick σ) = histLaw it' τ e := by
  unfold histLaw
  rw [gaussian_pick σ (histCov_posSemidef it e τ)]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, histCov, Matrix.of_apply, h, hσ.eq_iff]
  congr 1
  unfold lagCov
  simp only [Nat.add_sub_add_left, Nat.add_le_add_iff_left]

/-- The record of the exhibit: `M + 5` prices, kept by the supervisor, and the reports. -/
noncomputable def historyRec (M : ℕ) {k : ℕ} (rp : Fin k → ℕ × Fin 3) (τ : ℝ) (e : Fin 2) :
    Measure (EuclideanSpace ℝ (Fin (M + 5)) × EuclideanSpace ℝ (Fin k)) :=
  (histLaw (full M rp) τ e).map fun x => (pick (Fin.castAdd k) x, pick (Fin.natAdd (M + 5)) x)

instance {n : ℕ} (it : Fin n → ℕ × Fin 3) (τ : ℝ) (e : Fin 2) : IsProbabilityMeasure (histLaw it τ e) := by
  unfold histLaw; infer_instance

theorem measurable_split (M k : ℕ) : Measurable fun x : EuclideanSpace ℝ (Fin (M + 5 + k)) =>
    (pick (Fin.castAdd k) x, pick (Fin.natAdd (M + 5)) x) := (measurable_pick _).prodMk (measurable_pick _)

instance (M : ℕ) {k : ℕ} (rp : Fin k → ℕ × Fin 3) (τ : ℝ) (e : Fin 2) : IsProbabilityMeasure (historyRec M rp τ e) :=
  prob_map (measurable_split M k)

/-- The prices of the record are the stationary path of the economy. -/
theorem historyRec_prices (M : ℕ) {k : ℕ} (rp : Fin k → ℕ × Fin 3) (τ : ℝ) (e : Fin 2) :
    priceLaw (historyRec M rp τ) e = pathLaw (M + 5) e := by
  unfold priceLaw historyRec
  rw [Measure.map_map measurable_fst (measurable_split M k)]
  show (histLaw (full M rp) τ e).map (pick (Fin.castAdd k)) = _
  rw [histLaw_pick (it' := dates (M + 5)) (c := 0) (Fin.castAdd_injective (M + 5) k) (fun i => by simp [full,
      dates]) τ e]
  unfold histLaw pathLaw
  congr 1
  ext i j
  simp [histCov, dates]

theorem historyRec_tv {M : ℕ} (hM : M ≤ 995) {k : ℕ} (rp : Fin k → ℕ × Fin 3) (τ : ℝ) :
    tvDist (priceLaw (historyRec M rp τ) 0) (priceLaw (historyRec M rp τ) 1) ≤ 0.00042 := by
  rw [historyRec_prices, historyRec_prices]
  exact path_tv (T := M + 4) (by omega)

/-- Four prices `x_{T-4}, …, x_{T-1}` and the reports, as functions of the record. -/
noncomputable def lastVars (M k : ℕ) (y : EuclideanSpace ℝ (Fin (M + 5)) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (4 + k)) :=
  WithLp.toLp 2 (Fin.append (fun i : Fin 4 => y.1 ⟨M + i.val, by have := i.isLt; omega⟩) fun j => y.2 j)

theorem measurable_lastVars (M k : ℕ) : Measurable (lastVars M k) := by
  unfold lastVars
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    fun_prop
  · simp only [Fin.append_right]
    fun_prop

theorem lastVars_law (M : ℕ) {k : ℕ} {rp : Fin k → ℕ × Fin 3} {it' : Fin (4 + k) → ℕ × Fin 3}
    (h1 : ∀ i : Fin 4, it' (Fin.castAdd k i) = (i.val, 0)) (h2 : ∀ j, rp j = (M + (it' (Fin.natAdd 4 j)).1,
        (it' (Fin.natAdd 4 j)).2))
    (τ : ℝ) (e : Fin 2) : (historyRec M rp τ e).map (lastVars M k) = histLaw it' τ e := by
  set σ : Fin (4 + k) → Fin (M + 5 + k) := Fin.append
    (fun i : Fin 4 => Fin.castAdd k ⟨M + i.val, by have := i.isLt; omega⟩) (Fin.natAdd (M + 5)) with hσ
  have inj : Function.Injective σ := by
    intro a b
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> refine Fin.addCases (fun b => ?_)
        (fun b => ?_) b <;> intro h <;>
      simp only [hσ, Fin.append_left, Fin.append_right] at h <;> have h' := congrArg Fin.val h <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    · congr 1
      exact Fin.ext (by omega)
    · have := a.isLt; omega
    · have := b.isLt; omega
    · congr 1
      exact Fin.ext (by omega)
  unfold historyRec
  rw [Measure.map_map (measurable_lastVars M k) (measurable_split M k)]
  have e1 : lastVars M k ∘ (fun x : EuclideanSpace ℝ (Fin (M + 5 + k)) => (pick (Fin.castAdd k) x,
      pick (Fin.natAdd (M + 5)) x)) =
      pick σ := by
    funext x
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [lastVars, pick, hσ]
    · simp [lastVars, pick, hσ]
  rw [e1]
  refine histLaw_pick (c := M) inj (fun i => ?_) τ e
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [h1]
    simp only [hσ, Fin.append_left, full]
    rfl
  · simp only [hσ, Fin.append_right, full]
    exact h2 j

/-- The reports: orders of class 1 (of class 2) at the last two dates, or one of them. The last
price has date `M + 4`; the order of date `s` is a component of the state at date `s - 1`. -/
def rp1 (M : ℕ) : Fin 2 → ℕ × Fin 3 := ![(M + 2, 1), (M + 3, 1)]
def rp2 (M : ℕ) : Fin 2 → ℕ × Fin 3 := ![(M + 2, 2), (M + 3, 2)]
def rpLast (M : ℕ) : Fin 1 → ℕ × Fin 3 := ![(M + 3, 1)]
def rpEarly (M : ℕ) : Fin 1 → ℕ × Fin 3 := ![(M + 2, 1)]

/-- `lastVars` with the number of variables written as `m`. -/
noncomputable def lastV (M : ℕ) {k m : ℕ} (h : m = 4 + k)
    (y : EuclideanSpace ℝ (Fin (M + 5)) × EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => lastVars M k y (Fin.cast h i)

theorem measurable_lastV (M : ℕ) {k m : ℕ} (h : m = 4 + k) : Measurable (lastV M h) := by
  subst h
  exact measurable_lastVars M k

theorem lastV_law (M : ℕ) {k m : ℕ} (h : m = 4 + k) {rp : Fin k → ℕ × Fin 3} {it' : Fin m → ℕ × Fin 3}
    (h1 : ∀ i : Fin 4, it' (Fin.cast h.symm (Fin.castAdd k i)) = (i.val, 0))
    (h2 : ∀ j, rp j = (M + (it' (Fin.cast h.symm (Fin.natAdd 4 j))).1, (it' (Fin.cast h.symm (Fin.natAdd 4 j))).2))
    (τ : ℝ) (e : Fin 2) : (historyRec M rp τ e).map (lastV M h) = histLaw it' τ e := by
  subst h
  exact lastVars_law M h1 h2 τ e

/-- The six variables of the exhibit, and the five with one report. -/
noncomputable def last6 (M : ℕ) : EuclideanSpace ℝ (Fin (M + 5)) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ
    (Fin 6) :=
  lastV M (k := 2) (m := 6) rfl
noncomputable def last5 (M : ℕ) : EuclideanSpace ℝ (Fin (M + 5)) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ
    (Fin 5) :=
  lastV M (k := 1) (m := 5) rfl

theorem measurable_last6 (M : ℕ) : Measurable (last6 M) := measurable_lastV M rfl
theorem measurable_last5 (M : ℕ) : Measurable (last5 M) := measurable_lastV M rfl

theorem law_six (M : ℕ) (τ : ℝ) (e : Fin 2) : (historyRec M (rp1 M) τ e).map (last6 M) = histLaw six τ e := by
  unfold last6
  refine lastV_law M (k := 2) (m := 6) rfl (fun i => ?_) (fun j => ?_) τ e
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
theorem law_other (M : ℕ) (τ : ℝ) (e : Fin 2) : (historyRec M (rp2 M) τ e).map (last6 M) = histLaw sixOther τ e := by
  unfold last6
  refine lastV_law M (k := 2) (m := 6) rfl (fun i => ?_) (fun j => ?_) τ e
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
theorem law_last (M : ℕ) (τ : ℝ) (e : Fin 2) : (historyRec M (rpLast M) τ e).map (last5 M) = histLaw oneLast τ e := by
  unfold last5
  refine lastV_law M (k := 1) (m := 5) rfl (fun i => ?_) (fun j => ?_) τ e
  · fin_cases i <;> rfl
  · fin_cases j
    rfl
theorem law_early (M : ℕ) (τ : ℝ) (e : Fin 2) : (historyRec M (rpEarly M) τ e).map
    (last5 M) = histLaw oneEarly τ e := by
  unfold last5
  refine lastV_law M (k := 1) (m := 5) rfl (fun i => ?_) (fun j => ?_) τ e
  · fin_cases i <;> rfl
  · fin_cases j
    rfl

/-- Value of the reports beside the prices in the exhibit. -/
noncomputable def historyValue (M : ℕ) {k : ℕ} (rp : Fin k → ℕ × Fin 3) (τ : ℝ) : ℝ :=
  lawRisk b0 b1 (priceLaw (historyRec M rp τ)) - lawRisk b0 b1 (historyRec M rp τ)

/-- **Main Table tab:history and the paragraph before it, for the record of `1,000` stationary prices (`M = 995`; also
for fewer) and two reports.** The risk
with prices alone is at least `0.004804`; the joint risk is at most `0.000612, 0.001400, 0.003200, 0.004807`; the value
is at
least `0.004193, 0.003405, 0.001604` at `τ = 0.005, 0.01, 0.02`; and at `τ = 0.01` and the fee `0.003` buying lowers
the least
expected loss by at least `0.000405`. -/
theorem history_table {M : ℕ} (hM : M ≤ 995) :
    (∀ τ, (0.004804 : ℝ) ≤ lawRisk b0 b1 (priceLaw (historyRec M (rp1 M) τ))) ∧
    (lawRisk b0 b1 (historyRec M (rp1 M) 0.005) ≤ 0.000612 ∧ lawRisk b0 b1 (historyRec M (rp1 M) 0.01) ≤ 0.001400 ∧
      lawRisk b0 b1 (historyRec M (rp1 M) 0.02) ≤ 0.003200 ∧ lawRisk b0 b1 (historyRec M (rp1 M) 0.04) ≤ 0.004807) ∧
    (0.004193 ≤ historyValue M (rp1 M) 0.005 ∧ 0.003405 ≤ historyValue M (rp1 M) 0.01 ∧ 0.001604 ≤ historyValue M
        (rp1 M) 0.02 ∧
      0 ≤ historyValue M (rp1 M) 0.04) ∧
    bestLoss (1 / 2) feeLoss (historyRec M (rp1 M) 0.01) + 0.003 + 0.000405 ≤
      bestLoss (1 / 2) feeLoss (priceLaw (historyRec M (rp1 M) 0.01)) := by
  have m := measurable_last6 M
  have j := fun τ => joint_risk (historyRec M (rp1 M) τ) m
  have v := fun τ => history_values (historyRec M (rp1 M) τ) (historyRec_tv hM (rp1 M) τ) m
  have v1 : 0.003405 ≤ historyValue M (rp1 M) 0.01 := (v 0.01).2.1 (law_six M 0.01)
  refine ⟨fun τ => ?_, ⟨(j _).1 (law_six M _), (j _).2.1 (law_six M _), (j _).2.2.1 (law_six M _),
      (j _).2.2.2 (law_six M _)⟩,
    ⟨(v _).1 (law_six M _), v1, (v _).2.2 (law_six M _), ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := price_risk_floor (historyRec M (rp1 M) τ) (historyRec_tv hM (rp1 M) τ)
    exact b.trans a
  · exact (main_7_6_ii feeLoss b0_pos b1_pos (historyRec M (rp1 M) 0.04)).2.1.1
  · have k := (main_7_6_ii feeLoss b0_pos b1_pos (historyRec M (rp1 M) 0.01)).1
    change bestLoss (1 / 2) feeLoss (priceLaw (historyRec M (rp1 M) 0.01)) - bestLoss (1 / 2) feeLoss (historyRec M
        (rp1 M) 0.01) =
      historyValue M (rp1 M) 0.01 at k
    linarith

/-- **Supplement Table tab:historyfees**: the printed net gains are lower bounds of `value - fee` for this record. -/
theorem history_fees {M : ℕ} (hM : M ≤ 995) :
    (0.00319 ≤ historyValue M (rp1 M) 0.005 - 0.001 ∧ 0.00240 ≤ historyValue M (rp1 M) 0.01 - 0.001 ∧
      0.00060 ≤ historyValue M (rp1 M) 0.02 - 0.001) ∧
    (0.00219 ≤ historyValue M (rp1 M) 0.005 - 0.002 ∧ 0.00140 ≤ historyValue M (rp1 M) 0.01 - 0.002) ∧
    (0.00119 ≤ historyValue M (rp1 M) 0.005 - 0.003 ∧ 0.001193 ≤ historyValue M (rp1 M) 0.005 - 0.003 ∧
      0.00040 ≤ historyValue M (rp1 M) 0.01 - 0.003 ∧ 0.000405 ≤ historyValue M (rp1 M) 0.01 - 0.003) ∧
    0.00019 ≤ historyValue M (rp1 M) 0.005 - 0.004 :=
  history_net (history_table hM).2.2.1.1 (history_table hM).2.2.1.2.1 (history_table hM).2.2.1.2.2.1

/-- **Sensitivity at `τ = 0.01`** for the same prices: the last report only `0.00181`, the last report missing
`0.00103`, two
reports of the other class `0.00232`. -/
theorem history_sensitivity {M : ℕ} (hM : M ≤ 995) : 0.00181 ≤ historyValue M
    (rpLast M) 0.01 ∧ 0.00103 ≤ historyValue M (rpEarly M) 0.01 ∧
    0.00232 ≤ historyValue M (rp2 M) 0.01 :=
  ⟨(history_variants _ (historyRec_tv hM (rpLast M) 0.01)).1 _ (measurable_last5 M) (law_last M 0.01),
    (history_variants _ (historyRec_tv hM (rpEarly M) 0.01)).2.1 _ (measurable_last5 M) (law_early M 0.01),
    (history_variants _ (historyRec_tv hM (rp2 M) 0.01)).2.2 _ (measurable_last6 M) (law_other M 0.01)⟩

/-- The record when the reports are the other class's with probability `e`, whatever the market. -/
noncomputable def labelRec (M : ℕ) (e : ℝ) (i : Fin 2) : Measure (EuclideanSpace ℝ (Fin (M + 5)) × EuclideanSpace ℝ
    (Fin 2)) :=
  ENNReal.ofReal (1 - e) • historyRec M (rp1 M) 0.01 i + ENNReal.ofReal e • historyRec M (rp2 M) 0.01 i

/-- **Wrong labels**: values of at least `0.00306, 0.00291, 0.00262, 0.00229` at the probabilities
`0.01, 0.02, 0.05, 0.1`. -/
theorem history_wrong_labels {M : ℕ} (hM : M ≤ 995) : ∀ e v : ℝ, (e, v) ∈ ({(0.01, 0.00306), (0.02, 0.00291), (0.05,
    0.00262), (0.1, 0.00229)} :
    Set (ℝ × ℝ)) → v ≤ lawRisk b0 b1 (priceLaw (labelRec M e)) - lawRisk b0 b1 (labelRec M e) := by
  intro e v hev
  have he : e ∈ Icc (0 : ℝ) 1 := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> norm_num
  have he' : 0 ≤ 1 - e := sub_nonneg.2 he.2
  have one : ENNReal.ofReal (1 - e) + ENNReal.ofReal e = 1 := by
    rw [← ENNReal.ofReal_add he' he.1]
    simp
  have hp : ∀ i, IsProbabilityMeasure (labelRec M e i) := by
    refine fun i => ⟨?_⟩
    simp only [labelRec, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul,
        mul_one]
    exact one
  have hprice : ∀ i, priceLaw (labelRec M e) i = pathLaw (M + 5) i := by
    intro i
    unfold priceLaw labelRec
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
    have a := historyRec_prices M (rp1 M) 0.01 i
    have b := historyRec_prices M (rp2 M) 0.01 i
    unfold priceLaw at a b
    · rw [a, b, ← add_smul, one, one_smul]
    · exact measurable_fst.aemeasurable
    · exact measurable_fst.aemeasurable
  have htv : tvDist (priceLaw (labelRec M e) 0) (priceLaw (labelRec M e) 1) ≤ 0.00042 := by
    rw [hprice, hprice]
    exact path_tv (T := M + 4) (by omega)
  have hlaw : ∀ i, (labelRec M e i).map (last6 M) =
      ENNReal.ofReal (1 - e) • histLaw six 0.01 i + ENNReal.ofReal e • histLaw sixOther 0.01 i := by
    intro i
    unfold labelRec
    rw [Measure.map_add _ _ (measurable_last6 M), Measure.map_smul, Measure.map_smul, law_six, law_other]
    · exact (measurable_last6 M).aemeasurable
    · exact (measurable_last6 M).aemeasurable
  obtain ⟨k1, k2, k3, k4⟩ := history_labels (labelRec M e) htv (measurable_last6 M) hlaw
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hev
  rcases hev with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact k1 h
  · exact k2 h
  · exact k3 h
  · exact k4 h

/-- **Other priors**: with probability `q` of market 1 the two reports lower the least expected excess loss by at least
`0.00080, 0.00202, 0.00340, 0.00491, 0.00656` at `q = 0.2, 0.35, 0.5, 0.65, 0.8`. -/
theorem history_other_priors {M : ℕ} (hM : M ≤ 995) {q : ℝ} :
    let v := bestLoss q (excess feeLoss) (priceLaw (historyRec M (rp1 M) 0.01)) - bestLoss q (excess feeLoss)
        (historyRec M (rp1 M) 0.01)
    (q = 0.2 → 0.00080 ≤ v) ∧ (q = 0.35 → 0.00202 ≤ v) ∧ (q = 0.5 → 0.00340 ≤ v) ∧ (q = 0.65 → 0.00491 ≤ v) ∧
      (q = 0.8 → 0.00656 ≤ v) :=
  history_priors _ (historyRec_tv hM (rp1 M) 0.01) (measurable_last6 M) (law_six M 0.01)

end Paper1Revision95F
