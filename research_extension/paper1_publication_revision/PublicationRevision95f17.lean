import PublicationRevision95f9
import CurrentProofs.Paper1GaussianTriangular

/-!
# Paper 1, Revision 95f17: total variation of two long stationary price records, general part

* Part 1: linear images of normal laws; total variation under a map, the triangle inequality, and the bound through the
  affinity.
* Part 2: a linear recursion `s_{t+1} = F s_t + ε_{t+1} G` from a stationary start, written as a matrix acting on
  independent
  normal coordinates; its covariances are `F^h S`.
* Part 3: the price record of economy 0 compared with that of economy 1: an intermediate record started at the state
  that
  the filters of economy 1 reach on the prices of economy 0.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Matrix Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped ENNReal RealInnerProductSpace

/-! ## Part 1: normal laws and total variation -/

/-- The linear map of a matrix between Euclidean spaces. -/
noncomputable def act {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ
    (Fin m) :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

theorem measurable_act {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Measurable (act M) := by
  have e : Continuous fun x : EuclideanSpace ℝ (Fin n) => M *ᵥ x.ofLp :=
    Continuous.matrix_mulVec continuous_const (by fun_prop)
  exact ((PiLp.continuous_toLp 2 _).comp e).measurable

theorem act_act {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ) (x : EuclideanSpace ℝ
    (Fin k)) :
    act M (act N x) = act (M * N) x := by
  simp [act, Matrix.mulVec_mulVec]

/-- **Linear images of centered normal laws.** -/
theorem gaussian_map {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    (multivariateGaussian 0 C).map (act M) = multivariateGaussian 0 (M * C * Mᵀ) := by
  have hC' : (M * C * Mᵀ).PosSemidef := by
    have := hC.mul_mul_conjTranspose_same M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hp : IsProbabilityMeasure ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) C).map (act M)) :=
    prob_map (measurable_act M)
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_multivariateGaussian hC', charFun_apply, integral_map (measurable_act M).aemeasurable (by fun_prop)]
  have k := charFun_multivariateGaussian (μ := 0) hC (WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp))
  rw [charFun_apply] at k
  have e1 : ∀ x : EuclideanSpace ℝ (Fin n), ⟪act M x, t⟫ = ⟪x, WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp)⟫ := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [act, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp_rw [e1]
  rw [k]
  have e2 : (Mᵀ *ᵥ t.ofLp) ⬝ᵥ C *ᵥ (Mᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (M * C * Mᵀ) *ᵥ t.ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp, Matrix.mulVec_transpose]
  simp only [inner_zero_right]
  rw [e2]

theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : α → β} (hf : Measurable f) : tvDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  refine tvDist_le_of_forall _ _ fun A hA => ?_
  rw [map_measureReal_apply hf hA, map_measureReal_apply hf hA]
  exact abs_sub_le_tvDist P Q (hf hA)

theorem tvDist_triangle {α : Type*} [MeasurableSpace α] (P Q R : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] : tvDist P R ≤ tvDist P Q + tvDist Q R :=
  tvDist_le_of_forall _ _ fun _ hA => (abs_sub_le _ _ _).trans
    (add_le_add (abs_sub_le_tvDist P Q hA) (abs_sub_le_tvDist Q R hA))

/-- `TV² ≤ 1 - B²` with `B` the affinity. -/
theorem tvDist_sq_le_affinity {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} {f : Fin 2 → Ω → ℝ} {P : Fin 2 →
    Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) :
    tvDist (P 0) (P 1) ^ 2 ≤ 1 - (∫ x, √(f 0 x * f 1 x) ∂lam) ^ 2 := by
  have n0 := (h 0).2.1
  have n1 := (h 1).2.1
  have i0 := h.integrable 0
  have i1 := h.integrable 1
  have im : Integrable (fun x => min (f 0 x) (f 1 x)) lam := i0.inf i1
  have ia : Integrable (fun x => √(f 0 x * f 1 x)) lam :=
    integrable_sqrt_density (ae_of_all _ n0) (ae_of_all _ n1) i0 i1
  set B := ∫ x, √(f 0 x * f 1 x) ∂lam with hB
  set m := ∫ x, min (f 0 x) (f 1 x) ∂lam with hm
  have em : m = 1 - tvDist (P 0) (P 1) := (overlap_eq h).1
  have B0 : 0 ≤ B := integral_nonneg fun x => Real.sqrt_nonneg _
  have m0 : 0 ≤ m := integral_nonneg fun x => le_min (n0 x) (n1 x)
  have key : ∀ c : ℝ, 0 < c → 2 * c * B ≤ c ^ 2 * m + (2 - m) := by
    intro c hc
    have h1 : Integrable (fun x => c ^ 2 * min (f 0 x) (f 1 x)) lam := im.const_mul _
    have h3 : Integrable (fun x => f 0 x + f 1 x) lam := i0.add i1
    have h2 : Integrable (fun x => f 0 x + f 1 x - min (f 0 x) (f 1 x)) lam := h3.sub im
    have hi : Integrable (fun x => c ^ 2 * min (f 0 x) (f 1 x) + (f 0 x + f 1 x - min (f 0 x) (f 1 x))) lam := h1.add h2
    have k := integral_mono (ia.const_mul (2 * c)) hi fun x => by
      have e : f 0 x * f 1 x = min (f 0 x) (f 1 x) * (f 0 x + f 1 x - min (f 0 x) (f 1 x)) := by
        rcases le_total (f 0 x) (f 1 x) with h | h
        · rw [min_eq_left h]; ring
        · rw [min_eq_right h]; ring
      have a0 : 0 ≤ min (f 0 x) (f 1 x) := le_min (n0 x) (n1 x)
      have a1 : 0 ≤ f 0 x + f 1 x - min (f 0 x) (f 1 x) := by
        have := min_le_left (f 0 x) (f 1 x)
        linarith [n1 x]
      show 2 * c * √(f 0 x * f 1 x) ≤ _
      rw [e, Real.sqrt_mul a0]
      nlinarith [sq_nonneg (c * √(min (f 0 x) (f 1 x)) - √(f 0 x + f 1 x - min (f 0 x) (f 1 x))), Real.sq_sqrt a0,
        Real.sq_sqrt a1]
    rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_sub h3 im, integral_add i0 i1,
      h.integral_one 0, h.integral_one 1, ← hm, ← hB] at k
    linarith
  have main : B ^ 2 ≤ m * (2 - m) := by
    rcases B0.eq_or_lt with hb | hb
    · rw [← hb]
      have : m ≤ 1 := by rw [em]; linarith [tvDist_nonneg (P 0) (P 1)]
      nlinarith
    · rcases m0.eq_or_lt with h0 | h0
      · exfalso
        have := key (2 / B) (by positivity)
        rw [← h0] at this
        have e : 2 * (2 / B) * B = 4 := by field_simp; norm_num
        rw [e] at this
        linarith
      · have := key (B / m) (by positivity)
        have e : 2 * (B / m) * B = 2 * (B ^ 2 / m) := by ring
        have e' : (B / m) ^ 2 * m = B ^ 2 / m := by field_simp
        rw [e, e'] at this
        have h2 : B ^ 2 / m ≤ 2 - m := by linarith
        rwa [div_le_iff₀ h0, mul_comm] at h2
  rw [em] at main
  nlinarith

/-! ## Part 2: the recursion as a matrix -/

section System

variable {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (G : Fin d → ℝ)

/-- Coefficient of component `p.2` of the state at date `p.1` on the news of date `r + 1`. -/
noncomputable def newsCoef (p : ℕ × Fin d) (r : ℕ) : ℝ := if r < p.1 then (F ^ (p.1 - 1 - r) *ᵥ G) p.2 else 0

variable {F G}

theorem lyap_iter {S : Matrix (Fin d) (Fin d) ℝ} (hS : S = F * S * Fᵀ + vecMulVec G G) (s : ℕ) :
    S = F ^ s * S * (F ^ s)ᵀ + ∑ j ∈ Finset.range s, vecMulVec (F ^ j *ᵥ G) (F ^ j *ᵥ G) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have e : F ^ s * S * (F ^ s)ᵀ = F ^ (s + 1) * S * (F ^ (s + 1))ᵀ + vecMulVec (F ^ s *ᵥ G) (F ^ s *ᵥ G) := by
      conv_lhs => rw [hS]
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · rw [pow_succ, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    calc S = F ^ s * S * (F ^ s)ᵀ + ∑ j ∈ Finset.range s, vecMulVec (F ^ j *ᵥ G) (F ^ j *ᵥ G) := ih
      _ = _ := by rw [e]; abel

/-- **Covariances of the recursion.** With a start of covariance `S = F S Fᵀ + G Gᵀ`, two components at dates `q ≤ p`
have
covariance `(F^(p-q) S)`. -/
theorem gram {S : Matrix (Fin d) (Fin d) ℝ} (hS : S = F * S * Fᵀ + vecMulVec G G) (p q : ℕ × Fin d)
    (h : q.1 ≤ p.1) {T : ℕ}
    (hT : p.1 ≤ T) : (F ^ p.1 * S * (F ^ q.1)ᵀ) p.2 q.2 + ∑ r ∈ Finset.range T, newsCoef F G p r * newsCoef F G q r =
      (F ^ (p.1 - q.1) * S) p.2 q.2 := by
  have e1 : ∑ r ∈ Finset.range T, newsCoef F G p r * newsCoef F G q r =
      ∑ j ∈ Finset.range q.1, (F ^ (p.1 - q.1) * vecMulVec (F ^ j *ᵥ G) (F ^ j *ᵥ G)) p.2 q.2 := by
    rw [← Finset.sum_range_reflect (fun j => (F ^ (p.1 - q.1) * vecMulVec (F ^ j *ᵥ G) (F ^ j *ᵥ G)) p.2 q.2) q.1]
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (h.trans hT)) fun r _ hr => by
      have : ¬ r < q.1 := fun k => hr (Finset.mem_range.2 k)
      rw [newsCoef, newsCoef, ite_eq_right this, mul_zero]]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [newsCoef, newsCoef, ite_eq_left hr', ite_eq_left (hr'.trans_le h), Matrix.mul_vecMulVec, vecMulVec_apply,
      Matrix.mulVec_mulVec, ← pow_add, show p.1 - q.1 + (q.1 - 1 - r) = p.1 - 1 - r by omega]
  have e2 : F ^ p.1 * S * (F ^ q.1)ᵀ = F ^ (p.1 - q.1) * (F ^ q.1 * S * (F ^ q.1)ᵀ) := by
    conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, ← Matrix.sum_apply, ← Finset.mul_sum, ← Matrix.add_apply, ← Matrix.mul_add, ← lyap_iter hS q.1]

variable (F G)

/-- Rows: the listed components as linear functions of `m` starting coordinates (loading `L`) and `T` news. -/
noncomputable def rows {k m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) (T : ℕ) (it : Fin k → ℕ × Fin d) :
    Matrix (Fin k) (Fin (m + T)) ℝ :=
  Matrix.of fun i => Fin.append (fun z => (F ^ (it i).1 * L) (it i).2 z) fun r : Fin T => newsCoef F G (it i) r

/-- Covariance of the listed components. -/
noncomputable def sysCov (S : Matrix (Fin d) (Fin d) ℝ) (p q : ℕ × Fin d) : ℝ :=
  if q.1 ≤ p.1 then (F ^ (p.1 - q.1) * S) p.2 q.2 else (F ^ (q.1 - p.1) * S) q.2 p.2

variable {F G}

theorem rows_gram {k m T : ℕ} {L : Matrix (Fin d) (Fin m) ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hL : L * Lᵀ = S)
    (hS : S = F * S * Fᵀ + vecMulVec G G) {it : Fin k → ℕ × Fin d} (hT : ∀ i, (it i).1 ≤ T) (i j : Fin k) :
    (rows F G L T it * (rows F G L T it)ᵀ) i j = sysCov F S (it i) (it j) := by
  have key : ∀ i j : Fin k, (it j).1 ≤ (it i).1 →
      ∑ c, rows F G L T it i c * rows F G L T it j c = (F ^ ((it i).1 - (it j).1) * S) (it i).2 (it j).2 := by
    intro i j h
    rw [← gram hS (it i) (it j) h (hT i), Fin.sum_univ_add]
    simp only [rows, Matrix.of_apply, Fin.append_left, Fin.append_right]
    congr 1
    · rw [← hL]
      have : F ^ (it i).1 * (L * Lᵀ) * (F ^ (it j).1)ᵀ = F ^ (it i).1 * L * (F ^ (it j).1 * L)ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, Matrix.mul_apply]
      rfl
    · exact Fin.sum_univ_eq_sum_range (fun r => newsCoef F G (it i) r * newsCoef F G (it j) r) T
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  unfold sysCov
  split_ifs with h
  · exact key i j h
  · rw [← key j i (by omega)]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end System

/-! ## Part 3: two economies -/

section Compare

variable {T : ℕ} {F5 : Matrix (Fin 5) (Fin 5) ℝ} {G5 c : Fin 5 → ℝ} {F1 : Matrix (Fin 3) (Fin 3) ℝ} {G1 : Fin 3 → ℝ}
  {J : Matrix (Fin 3) (Fin 5) ℝ} {S5 L : Matrix (Fin 5) (Fin 5) ℝ}

/-- Duhamel's formula for the filters of economy 1 along the prices of economy 0. -/
theorem duhamel (h : J * F5 = F1 * J + vecMulVec G1 c) (t : ℕ) :
    J * F5 ^ t = F1 ^ t * J + ∑ s ∈ Finset.range t, vecMulVec (F1 ^ (t - 1 - s) *ᵥ G1) (c ᵥ* F5 ^ s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mul_assoc, h, Matrix.add_mul, Matrix.mul_assoc, ih, Matrix.mul_add, ← Matrix.mul_assoc,
      ← pow_succ', Finset.sum_range_succ, Matrix.mul_sum, Matrix.vecMulVec_mul]
    rw [show t + 1 - 1 - t = 0 by omega, pow_zero, Matrix.one_mulVec, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.1 hs
    rw [Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, ← pow_succ', show t - 1 - s + 1 = t + 1 - 1 - s by omega]

/-- The shift of the news that turns the prices of economy 1 into those of economy 0: news `s + 1` is raised by the
difference of the two predictors at date `s`. -/
noncomputable def shiftN (F5 : Matrix (Fin 5) (Fin 5) ℝ) (G5 c : Fin 5 → ℝ) (L : Matrix (Fin 5) (Fin 5) ℝ) (T : ℕ) :
    Matrix (Fin (5 + T)) (Fin (5 + T)) ℝ :=
  Matrix.of fun i j => Fin.addCases (fun _ => 0) (fun s : Fin T =>
    Fin.addCases (fun z => (c ᵥ* (F5 ^ s.val * L)) z)
      (fun r : Fin T => if r.val < s.val then c ⬝ᵥ (F5 ^ (s.val - 1 - r.val) *ᵥ G5) else 0) j) i

/-- The shift has squared size `T cᵀ S c`. -/
theorem shiftN_size (hL : L * Lᵀ = S5) (hS : S5 = F5 * S5 * F5ᵀ + vecMulVec G5 G5) :
    ∑ i, ∑ j, shiftN F5 G5 c L T i j ^ 2 = T * (c ⬝ᵥ S5 *ᵥ c) := by
  rw [Fin.sum_univ_add]
  have z : ∑ i : Fin 5, ∑ j, shiftN F5 G5 c L T (Fin.castAdd T i) j ^ 2 = 0 := by
    simp [shiftN]
  rw [z, zero_add]
  have row : ∀ s : Fin T, ∑ j, shiftN F5 G5 c L T (Fin.natAdd 5 s) j ^ 2 = c ⬝ᵥ S5 *ᵥ c := by
    intro s
    rw [Fin.sum_univ_add]
    simp only [shiftN, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    have a1 : ∑ z, (c ᵥ* (F5 ^ s.val * L)) z ^ 2 = c ⬝ᵥ (F5 ^ s.val * S5 * (F5 ^ s.val)ᵀ) *ᵥ c := by
      have : F5 ^ s.val * S5 * (F5 ^ s.val)ᵀ = F5 ^ s.val * L * (F5 ^ s.val * L)ᵀ := by
        rw [← hL, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    have a2 : ∑ r : Fin T, (if r.val < s.val then c ⬝ᵥ (F5 ^ (s.val - 1 - r.val) *ᵥ G5) else 0) ^ 2 =
        c ⬝ᵥ (∑ j ∈ Finset.range s.val, vecMulVec (F5 ^ j *ᵥ G5) (F5 ^ j *ᵥ G5)) *ᵥ c := by
      rw [Fin.sum_univ_eq_sum_range (fun r => (if r < s.val then c ⬝ᵥ (F5 ^ (s.val - 1 - r) *ᵥ G5) else 0) ^ 2) T,
        ← Finset.sum_subset (Finset.range_subset_range.2 s.isLt.le) fun r _ hr => by
          rw [ite_eq_right fun k => hr (Finset.mem_range.2 k), zero_pow two_ne_zero]]
      rw [Matrix.sum_mulVec, dotProduct_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.1 hr
      rw [ite_eq_left (by omega), Matrix.vecMulVec_mulVec, show s.val - 1 - (s.val - 1 - r) = r by omega]
      simp only [dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [dotProduct_comm c, sq]
    rw [a1, a2, ← dotProduct_add, ← Matrix.add_mulVec, ← lyap_iter hS s.val]
  rw [Finset.sum_congr rfl fun s _ => row s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Dates `0, …, n - 1` of component `0`. -/
def dates {d : ℕ} [NeZero d] (n : ℕ) : Fin n → ℕ × Fin d := fun t => (t, 0)

/-- **Paths.** The prices of economy 0 from the start `L z` are the prices of economy 1 from the start `J L z` after
the news
have been shifted. -/
theorem rows_shift (h : J * F5 = F1 * J + vecMulVec G1 c) (hG : J *ᵥ G5 = G1) (hJ : ∀ j, J 0 j = if j = 0 then 1 else 0)
    (n : ℕ) (hn : n ≤ T + 1) :
    rows F5 G5 L T (dates n) = rows F1 G1 (J * L) T (dates n) * (1 + shiftN F5 G5 c L T) := by
  have first : ∀ (m : ℕ) (A : Matrix (Fin 5) (Fin m) ℝ) (z : Fin m), A 0 z = (J * A) 0 z := by
    intro m A z
    rw [Matrix.mul_apply]
    simp [hJ]
  have firstv : ∀ v : Fin 5 → ℝ, v 0 = (J *ᵥ v) 0 := by
    intro v
    simp [Matrix.mulVec, dotProduct, hJ]
  ext i j
  have ti : i.val ≤ T := by have := i.isLt; omega
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have z1 : ∑ x : Fin 5, rows F1 G1 (J * L) T (dates n) i (Fin.castAdd T x) * shiftN F5 G5 c L T
      (Fin.castAdd T x) j = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [shiftN]
  rw [z1, zero_add]
  -- restrict the sum over the news to dates before `i`
  have restr : ∀ g : ℕ → ℝ, ∑ s : Fin T, newsCoef F1 G1 ((i.val, 0) : ℕ × Fin 3) s * g s =
      ∑ s ∈ Finset.range i.val, (F1 ^ (i.val - 1 - s) *ᵥ G1) 0 * g s := by
    intro g
    rw [Fin.sum_univ_eq_sum_range (fun s => newsCoef F1 G1 ((i.val, 0) : ℕ × Fin 3) s * g s) T,
      ← Finset.sum_subset (Finset.range_subset_range.2 ti) fun r _ hr => by
        rw [newsCoef, ite_eq_right fun k => hr (Finset.mem_range.2 k), zero_mul]]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [newsCoef, ite_eq_left (Finset.mem_range.1 hs)]
  refine Fin.addCases (fun z => ?_) (fun r => ?_) j
  · simp only [rows, Matrix.of_apply, Fin.append_left, Fin.append_right, shiftN, Fin.addCases_left,
      Fin.addCases_right, dates]
    rw [restr fun s => (c ᵥ* (F5 ^ s * L)) z, first _ (F5 ^ i.val * L) z, ← Matrix.mul_assoc, duhamel h,
        Matrix.add_mul, Matrix.add_apply,
      Matrix.mul_assoc, Matrix.sum_mul, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.vecMulVec_mul, vecMulVec_apply, Matrix.vecMul_vecMul]
  · simp only [rows, Matrix.of_apply, Fin.append_right, shiftN, Fin.addCases_right, dates]
    rw [restr fun s => if r.val < s then c ⬝ᵥ (F5 ^ (s - 1 - r.val) *ᵥ G5) else 0]
    by_cases hr : r.val < i.val
    · rw [newsCoef, newsCoef, ite_eq_left hr, ite_eq_left hr, firstv (F5 ^ (i.val - 1 - r.val) *ᵥ G5),
        Matrix.mulVec_mulVec, duhamel h, Matrix.add_mulVec,
        Pi.add_apply, ← Matrix.mulVec_mulVec, hG, Matrix.sum_mulVec, Finset.sum_apply]
      congr 1
      -- shift the summation index by `r + 1`
      have split : ∑ s ∈ Finset.range i.val, (F1 ^ (i.val - 1 - s) *ᵥ G1) 0 *
          (if r.val < s then c ⬝ᵥ (F5 ^ (s - 1 - r.val) *ᵥ G5) else 0) =
          ∑ s ∈ Finset.range (i.val - 1 - r.val), (F1 ^ (i.val - 1 - r.val - 1 - s) *ᵥ G1) 0 *
            (c ⬝ᵥ (F5 ^ s *ᵥ G5)) := by
        conv_lhs => rw [show i.val = (r.val + 1) + (i.val - 1 - r.val) by omega, Finset.sum_range_add]
        have z0 : ∑ s ∈ Finset.range (r.val + 1), (F1 ^ (r.val + 1 + (i.val - 1 - r.val) - 1 - s) *ᵥ G1) 0 *
            (if r.val < s then c ⬝ᵥ (F5 ^ (s - 1 - r.val) *ᵥ G5) else 0) = 0 :=
          Finset.sum_eq_zero fun s hs => by
            have := Finset.mem_range.1 hs
            rw [ite_eq_right (by omega), mul_zero]
        rw [z0, zero_add]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [ite_eq_left (by omega), show r.val + 1 + s - 1 - r.val = s by omega,
          show r.val + 1 + (i.val - 1 - r.val) - 1 - (r.val + 1 + s) = i.val - 1 - r.val - 1 - s by omega]
      rw [split]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.vecMulVec_mulVec]
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [← Matrix.dotProduct_mulVec]
    · rw [newsCoef, newsCoef, ite_eq_right hr, ite_eq_right hr, zero_add]
      refine (Finset.sum_eq_zero fun s hs => ?_).symm
      have := Finset.mem_range.1 hs
      rw [ite_eq_right (by omega), mul_zero]

end Compare

end Paper1Revision95F
