import PublicationRevision40b
import PublicationRevision96c2

/-!
# Paper 1, Revision 96C, part 3: the statistics and the linear solve

* `window`, `retLag`, `retCov`: executable rational versions of the window sums of Revision 40b and of the lag and
  covariance statistics of the price record of Revision 29, with the theorems that they are those statistics
  (`window_cast`, `retLag_cast`, `retCov_cast`). `retLag_printed` writes the return statistic with the dates of the
  paper.
* `linCheck`: for rational `G`, `b` a claimed solution, a positive floor `m` for `G` proved by a sum of squares with
  an absolute remainder, and an error `e` with `‖b - G φ‖ ≤ m e`. `linCheck_sound`: `G` is positive definite and the
  exact solution is within `e` of the claimed one.
* `olsCheck`, `ywCheck`: the two instances, least squares on a pricing-error record and Yule–Walker on a price record.
* `ols_minimizes`: the coefficients `olsFit` are the unique minimizer of the sum of squares over the rows `l, …, n-1`.
-/

open Set
open scoped BigOperators Matrix InnerProductSpace

namespace Paper1Revision96C

open Paper1Revision25 Paper1Revision29 Paper1Revision30 Paper1Revision40b

section Sums

/-- `f 0 + … + f (n-1)` by recursion. -/
def sumN (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumN f n+f n

theorem sumN_cast (f : ℕ → ℚ) (n : ℕ) : (sumN f n : ℝ) = ∑ k ∈ Finset.range n, (f k:ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [sumN]

/-- A sum over `Fin l` by recursion. -/
def sumF : (l : ℕ) → (Fin l → ℚ) → ℚ
  | 0, _ => 0
  | l+1, f => f 0+sumF l fun i => f i.succ

theorem sumF_cast : ∀ (l : ℕ) (f : Fin l → ℚ), (sumF l f : ℝ) = ∑ i, (f i:ℝ)
  | 0, f => by simp [sumF]
  | l+1, f => by rw [Fin.sum_univ_succ, ← sumF_cast l]; simp [sumF]

end Sums

section Statistics

/-- Entry `i` of a finite list, zero past its end. -/
def entry (L : List ℚ) (i : ℕ) : ℚ := L.getD i 0

/-- The first `n` entries of the list as a record of real numbers. -/
noncomputable def record (L : List ℚ) (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (entry L i.val : ℝ)

/-- The average over the rows `t = l, …, n-1` of `y_{t-s} y_{t-s'}`, with divisor `n - l`. -/
def window (n l : ℕ) (y : ℕ → ℚ) (s s' : ℕ) : ℚ :=
  sumN (fun k => y (k+l-s)*y (k+l-s')) (n-l)/((n-l : ℕ) : ℚ)

/-- The executable window sum is the window sum of Revision 40b: same rows, same lags, same divisor. -/
theorem window_cast (L : List ℚ) (n l : ℕ) (s s' : Fin (l+1)) :
    (window n l (entry L) s s' : ℝ) = windowProduct n l s s' (record L n) := by
  unfold window windowProduct
  push_cast
  rw [sumN_cast, ← Fin.sum_univ_eq_sum_range (fun k => ((entry L (k+l-s.val)*entry L (k+l-s'.val) : ℚ) : ℝ)) (n-l)]
  simp [record, rowIdx]

/-- The average of the `n - h` products `y_i y_{i+h}`. -/
def retLag (n : ℕ) (y : ℕ → ℚ) (h : ℕ) : ℚ := sumN (fun i => y i*y (i+h)) (n-h)/((n-h : ℕ) : ℚ)

theorem retLag_cast (L : List ℚ) (n h : ℕ) : (retLag n (entry L) h : ℝ) = recordLag n h (record L n) := by
  unfold retLag recordLag
  push_cast
  rw [sumN_cast, ← Fin.sum_univ_eq_sum_range (fun i => ((entry L i*entry L (i+h) : ℚ) : ℝ)) (n-h)]
  simp [record, lagStart, lagEnd]

/-- The truncated inversion `ĉ_h = -Σ_{j<m} (j+1) d̂_{h+1+j}`. -/
def retCov (n : ℕ) (y : ℕ → ℚ) (h m : ℕ) : ℚ := -sumN (fun j => ((j:ℚ)+1)*retLag n y (h+1+j)) m

theorem retCov_cast (L : List ℚ) (n h m : ℕ) : (retCov n (entry L) h m : ℝ) = recordCovariance n h m (record L n) := by
  unfold retCov recordCovariance
  push_cast
  rw [sumN_cast]
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, retLag_cast]

/-- Price changes of a list of prices. -/
def changes : List ℚ → List ℚ
  | p :: q :: L => (q-p) :: changes (q :: L)
  | _ => []

theorem changes_length : ∀ P : List ℚ, (changes P).length = P.length-1
  | [] => rfl
  | [_] => rfl
  | p :: q :: L => by simp [changes, changes_length (q :: L)]

theorem changes_entry : ∀ (P : List ℚ) (i : ℕ), i+1 < P.length → entry (changes P) i = entry P (i+1)-entry P i
  | [], i, h => by simp at h
  | [_], i, h => by simp at h
  | p :: q :: L, 0, _ => by simp [changes, entry]
  | p :: q :: L, i+1, h => by
    have := changes_entry (q :: L) i (by simpa using h)
    simpa [changes, entry] using this

/-- **The return statistic with the paper's dates.** For prices `p_0, …, p_T` and `1 ≤ i ≤ T` the executable lag is
`(T - i)^{-1} Σ_{t=i+1}^{T} (p_t - p_{t-1}) (p_{t-i} - p_{t-i-1})`, the statistic `d̂_i` of Main Section 7.4. -/
theorem retLag_printed (P : List ℚ) (T i : ℕ) (hP : P.length = T+1) :
    retLag T (entry (changes P)) i =
      (∑ t ∈ Finset.Icc (i+1) T, (entry P t-entry P (t-1))*(entry P (t-i)-entry P (t-i-1)))/((T-i : ℕ) : ℚ) := by
  have e : ∀ f n, sumN f n = ∑ k ∈ Finset.range n, f k := by
    intro f n; have := sumN_cast f n; exact_mod_cast this
  unfold retLag
  rw [e]
  congr 1
  refine Finset.sum_bij (fun k _ => k+i+1) ?_ ?_ ?_ ?_
  · intro k hk; have := Finset.mem_range.1 hk; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro a _ b _ h; omega
  · intro t ht; have := Finset.mem_Icc.1 ht
    exact ⟨t-i-1, Finset.mem_range.2 (by omega), by omega⟩
  · intro k hk
    have := Finset.mem_range.1 hk
    rw [changes_entry P k (by omega), changes_entry P (k+i) (by omega),
      show k+i+1-1 = k+i by omega, show k+i+1-i = k+1 by omega, show k+1-1 = k by omega]
    ring

end Statistics

section Linear

/-- A certificate for `G φ = b`: the claimed solution, a floor `m` for `G`, the level `M ≥ m` and the weighted squares
with `G ≈ M I + Σ d_k v_k v_kᵀ`, and the claimed error. -/
structure LinCert (l : ℕ) where
  phi : Fin l → ℚ
  m : ℚ
  M : ℚ
  squares : List (ℚ × (Fin l → ℚ))
  e : ℚ

/-- Entry `(i, j)` of `Σ d_k v_k v_kᵀ`. -/
def squareSum {l : ℕ} (sq : List (ℚ × (Fin l → ℚ))) (i j : Fin l) : ℚ :=
  (sq.map fun s => s.1*s.2 i*s.2 j).sum

/-- **The linear-solve checker.** The floor is positive, the weights are nonnegative, `G` is symmetric, the absolute
remainder of the decomposition is at most `M - m`, and the squared residual is at most `(m e)²`. -/
def linCheck {l : ℕ} (G : Fin l → Fin l → ℚ) (b : Fin l → ℚ) (C : LinCert l) : Bool :=
  decide (0 < C.m) && decide (0 ≤ C.e) && C.squares.all (fun s => decide (0 ≤ s.1)) && decide (∀ i j, G i j = G j i) &&
    decide (sumF l (fun i => sumF l fun j => |G i j-(if i = j then C.M else 0)-squareSum C.squares i j|) ≤ C.M-C.m) &&
    decide (sumF l (fun i => (b i-sumF l fun j => G i j*C.phi j)^2) ≤ (C.m*C.e)^2)

/-- A rational matrix as a real one. -/
def realMatrix {l : ℕ} (G : Fin l → Fin l → ℚ) : Matrix (Fin l) (Fin l) ℝ := fun i j => (G i j:ℝ)

/-- A rational vector as a point of the Euclidean space. -/
noncomputable def realVector {l : ℕ} (b : Fin l → ℚ) : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i => (b i:ℝ)

theorem inner_clm {l : ℕ} (G : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G x, x⟫_ℝ = ∑ i, ∑ j, G i j*(x i*x j) := by
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem squares_nonneg {l : ℕ} (x : Fin l → ℝ) : ∀ sq : List (ℚ × (Fin l → ℚ)), (∀ s ∈ sq, 0 ≤ s.1) →
    0 ≤ ∑ i, ∑ j, (squareSum sq i j:ℝ)*(x i*x j)
  | [], _ => by simp [squareSum]
  | s :: sq, h => by
    have ih := squares_nonneg x sq fun t ht => h t (List.mem_cons_of_mem _ ht)
    have h0 : (0:ℝ) ≤ s.1 := by exact_mod_cast h s List.mem_cons_self
    have e : ∑ i, ∑ j, (squareSum (s :: sq) i j:ℝ)*(x i*x j) =
        s.1*(∑ i, (s.2 i:ℝ)*x i)^2 + ∑ i, ∑ j, (squareSum sq i j:ℝ)*(x i*x j) := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [squareSum, List.map_cons, List.sum_cons]
      push_cast; ring
    rw [e]
    exact add_nonneg (mul_nonneg h0 (sq_nonneg _)) ih

/-- The floor is a lower bound of the quadratic form. -/
theorem linCheck_floor {l : ℕ} {G : Fin l → Fin l → ℚ} {b : Fin l → ℚ} {C : LinCert l} (h : linCheck G b C = true)
    (x : EuclideanSpace ℝ (Fin l)) :
    (C.m:ℝ)*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (realMatrix G) x, x⟫_ℝ := by
  unfold linCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, hd⟩, _⟩, hE⟩, _⟩ := h
  have hE' : (∑ i, ∑ j, |(G i j:ℝ)-(if i = j then (C.M:ℝ) else 0)-squareSum C.squares i j|) ≤ C.M-C.m := by
    have := (Rat.cast_le (K := ℝ)).2 hE
    simp only [sumF_cast] at this
    rw [Rat.cast_sub] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)) this
    split_ifs <;> push_cast <;> rfl
  have hx : ‖x‖^2 = ∑ i, x i*x i := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => pow_two _
  have hb : ∀ i j, |x i*x j| ≤ ‖x‖^2 := by
    intro i j
    rw [abs_mul, pow_two]
    have h1 := PiLp.norm_apply_le x i
    have h2 := PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs] at h1 h2
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hs := squares_nonneg (fun i => x i) C.squares hd
  have hdiag : ∑ i, ∑ j, (if i = j then (C.M:ℝ) else 0)*(x i*x j) = C.M*‖x‖^2 := by
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq]
  have hrem : -((C.M-C.m)*‖x‖^2) ≤
      ∑ i, ∑ j, ((G i j:ℝ)-(if i = j then (C.M:ℝ) else 0)-squareSum C.squares i j)*(x i*x j) := by
    refine neg_le_of_abs_le ?_
    calc |∑ i, ∑ j, ((G i j:ℝ)-(if i = j then (C.M:ℝ) else 0)-squareSum C.squares i j)*(x i*x j)|
        ≤ ∑ i, ∑ j, |(G i j:ℝ)-(if i = j then (C.M:ℝ) else 0)-squareSum C.squares i j| * ‖x‖^2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i j) (abs_nonneg _)
      _ = (∑ i, ∑ j, |(G i j:ℝ)-(if i = j then (C.M:ℝ) else 0)-squareSum C.squares i j|) * ‖x‖^2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      _ ≤ (C.M-C.m)*‖x‖^2 := mul_le_mul_of_nonneg_right hE' (sq_nonneg _)
  rw [inner_clm]
  have e : ∑ i, ∑ j, realMatrix G i j*(x i*x j) = ∑ i, ∑ j, (if i = j then (C.M:ℝ) else 0)*(x i*x j) +
      ∑ i, ∑ j, (squareSum C.squares i j:ℝ)*(x i*x j) +
      ∑ i, ∑ j, ((G i j:ℝ)-(if i = j then (C.M:ℝ) else 0)-squareSum C.squares i j)*(x i*x j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold realMatrix; ring
  rw [e, hdiag]
  linarith

/-- **Linear-solve stage.** If the checker accepts, `G` is positive definite with every eigenvalue at least `m`, and the
exact solution of `G φ = b` is within `e` of the claimed one in the Euclidean norm. -/
theorem linCheck_sound {l : ℕ} {G : Fin l → Fin l → ℚ} {b : Fin l → ℚ} {C : LinCert l} (h : linCheck G b C = true) :
    (realMatrix G).PosDef ∧
    (∀ x, (C.m:ℝ)*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (realMatrix G) x, x⟫_ℝ) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (realMatrix G)⁻¹ (realVector b)-realVector C.phi‖ ≤ C.e := by
  have hfl := linCheck_floor h
  unfold linCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, he⟩, _⟩, hsym⟩, _⟩, hres⟩ := h
  have hm' : (0:ℝ) < C.m := by exact_mod_cast hm
  have he' : (0:ℝ) ≤ C.e := by exact_mod_cast he
  have hpd : (realMatrix G).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, realMatrix]; rw [hsym j i]
    · intro x hx
      have hx' : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin l)) ≠ 0 := by
        intro h0; apply hx; simpa using congrArg WithLp.ofLp h0
      have h1 := hfl (WithLp.toLp 2 x)
      have h2 : 0 < (C.m:ℝ)*‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin l))‖^2 :=
        mul_pos hm' (pow_pos (norm_pos_iff.2 hx') 2)
      rw [inner_clm] at h1
      have e : star x ⬝ᵥ realMatrix G *ᵥ x = ∑ i, ∑ j, realMatrix G i j*(x i*x j) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e]; exact h2.trans_le h1
  refine ⟨hpd, hfl, ?_⟩
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  set z := M (realMatrix G)⁻¹ (realVector b)-realVector C.phi with hz
  have hunit : IsUnit (realMatrix G).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv : M (realMatrix G) (M (realMatrix G)⁻¹ (realVector b)) = realVector b := by
    have h1 : M (realMatrix G)*M (realMatrix G)⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
    change (M (realMatrix G)*M (realMatrix G)⁻¹) _ = _
    rw [h1]; rfl
  have hMz : M (realMatrix G) z = realVector b-M (realMatrix G) (realVector C.phi) := by rw [hz, map_sub, hinv]
  have hρ : ‖M (realMatrix G) z‖ ≤ C.m*C.e := by
    rw [hMz]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq]
    have := (Rat.cast_le (K := ℝ)).2 hres
    rw [sumF_cast] at this
    push_cast at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    congr 1
    simp only [M, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, realVector, realMatrix,
      sumF_cast, Rat.cast_mul]
  have h1 := hfl z
  have h2 : ⟪M (realMatrix G) z, z⟫_ℝ ≤ C.m*C.e*‖z‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]; exact he'
  · have h3 : (C.m:ℝ)*‖z‖*‖z‖ ≤ C.m*C.e*‖z‖ := by
      have : (C.m:ℝ)*‖z‖*‖z‖ = C.m*‖z‖^2 := by ring
      rw [this]; exact h1.trans h2
    have h4 := le_of_mul_le_mul_right h3 h0
    exact le_of_mul_le_mul_left h4 hm'

/-- If the matrix is not positive definite, every certificate is rejected. -/
theorem linCheck_singular {l : ℕ} {G : Fin l → Fin l → ℚ} (h : ¬ (realMatrix G).PosDef) (b : Fin l → ℚ)
    (C : LinCert l) : linCheck G b C = false := by
  rw [Bool.eq_false_iff]; exact fun hC => h (linCheck_sound hC).1

end Linear

section Fits

/-- The exact normal equations of least squares on `l` own lags, from a list of `n` pricing errors. -/
def olsMatrix (L : List ℚ) (n l : ℕ) (i j : Fin l) : ℚ := window n l (entry L) (i.val+1) (j.val+1)

def olsVector (L : List ℚ) (n l : ℕ) (i : Fin l) : ℚ := window n l (entry L) (i.val+1) 0

theorem olsMatrix_cast (L : List ℚ) (n l : ℕ) : realMatrix (olsMatrix L n l) = olsGram n l (record L n) := by
  ext i j
  exact window_cast L n l i.succ j.succ

theorem olsVector_cast (L : List ℚ) (n l : ℕ) : realVector (olsVector L n l) = olsTarget n l (record L n) := by
  ext i
  exact window_cast L n l i.succ 0

/-- A claimed pair of Gram matrix and cross moments is compared, entry by entry, with the exact window sums. -/
def momentCheck (L : List ℚ) (n l : ℕ) (G : Fin l → Fin l → ℚ) (b : Fin l → ℚ) : Bool :=
  decide (L.length = n) && decide (l < n) && decide (∀ i j, G i j = olsMatrix L n l i j) &&
    decide (∀ i, b i = olsVector L n l i)

/-- **Statistics stage.** Acceptance means that the claimed arrays are the sample moments of Revision 40b. -/
theorem momentCheck_sound {L : List ℚ} {n l : ℕ} {G : Fin l → Fin l → ℚ} {b : Fin l → ℚ}
    (h : momentCheck L n l G b = true) : L.length = n ∧ l < n ∧ realMatrix G = olsGram n l (record L n) ∧
      realVector b = olsTarget n l (record L n) := by
  unfold momentCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← olsMatrix_cast]; congr 1; funext i j; exact h3 i j
  · rw [← olsVector_cast]; congr 1; funext i; exact h4 i

/-- The checker of a least-squares fit on a record that has exactly `n` entries. -/
def olsCheck (L : List ℚ) (n l : ℕ) (C : LinCert l) : Bool :=
  decide (L.length = n) && decide (l < n) && linCheck (olsMatrix L n l) (olsVector L n l) C

/-- **Least squares.** If the checker accepts, the record has `n` entries and more rows than zero, the sample Gram
matrix is positive definite, and the coefficients `olsFit` are within `e` of the claimed ones. -/
theorem olsCheck_sound {L : List ℚ} {n l : ℕ} {C : LinCert l} (h : olsCheck L n l C = true) :
    L.length = n ∧ l < n ∧ (olsGram n l (record L n)).PosDef ∧
      ‖olsFit n l (record L n)-realVector C.phi‖ ≤ C.e ∧
      ∀ j, |olsFit n l (record L n) j-C.phi j| ≤ C.e := by
  unfold olsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hp, _, he⟩ := linCheck_sound h3
  rw [olsMatrix_cast] at hp he
  rw [olsVector_cast] at he
  refine ⟨h1, h2, hp, he, fun j => ?_⟩
  have := PiLp.norm_apply_le (olsFit n l (record L n)-realVector C.phi) j
  rw [Real.norm_eq_abs] at this
  exact this.trans he

/-- A claimed coefficient that misses the least-squares coefficient by more than `e` is rejected, whatever the rest of
the certificate says. -/
theorem wrong_fit_rejected {L : List ℚ} {n l : ℕ} {C : LinCert l} (j : Fin l)
    (h : (C.e:ℝ) < |olsFit n l (record L n) j-C.phi j|) : olsCheck L n l C = false := by
  rw [Bool.eq_false_iff]; exact fun hC => absurd ((olsCheck_sound hC).2.2.2.2 j) (not_le.2 h)

/-- The Yule–Walker equations of order `l` from the inverted return covariances. -/
def ywMatrix (L : List ℚ) (n depth l : ℕ) (i j : Fin l) : ℚ :=
  retCov n (entry L) (max i.val j.val-min i.val j.val) (depth-(max i.val j.val-min i.val j.val))

def ywVector (L : List ℚ) (n depth l : ℕ) (i : Fin l) : ℚ := retCov n (entry L) (i.val+1) (depth-(i.val+1))

theorem ywMatrix_cast (L : List ℚ) (n depth l : ℕ) :
    realMatrix (ywMatrix L n depth l) = lagGram l fun h => recordCovariance n h (depth-h) (record L n) := by
  ext i j; exact retCov_cast L n _ _

theorem ywVector_cast (L : List ℚ) (n depth l : ℕ) :
    realVector (ywVector L n depth l) = lagVector l fun h => recordCovariance n h (depth-h) (record L n) := by
  ext i; exact retCov_cast L n _ _

/-- The checker of the Yule–Walker fit on a list of prices `p_0, …, p_n`. -/
def ywCheck (P : List ℚ) (n depth l : ℕ) (C : LinCert l) : Bool :=
  decide (P.length = n+1) && decide (depth < n) &&
    linCheck (ywMatrix (changes P) n depth l) (ywVector (changes P) n depth l) C

/-- **Yule–Walker.** If the checker accepts, the matrix of the inverted return covariances is positive definite and
`recordYuleWalker` is within `e` of the claimed coefficients. -/
theorem ywCheck_sound {P : List ℚ} {n depth l : ℕ} {C : LinCert l} (h : ywCheck P n depth l C = true) :
    P.length = n+1 ∧ depth < n ∧
      (lagGram l fun h => recordCovariance n h (depth-h) (record (changes P) n)).PosDef ∧
      ‖recordYuleWalker n depth l (record (changes P) n)-realVector C.phi‖ ≤ C.e ∧
      ∀ j, |recordYuleWalker n depth l (record (changes P) n) j-C.phi j| ≤ C.e := by
  unfold ywCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hp, _, he⟩ := linCheck_sound h3
  rw [ywMatrix_cast] at hp he
  rw [ywVector_cast] at he
  refine ⟨h1, h2, hp, he, fun j => ?_⟩
  have := PiLp.norm_apply_le (recordYuleWalker n depth l (record (changes P) n)-realVector C.phi) j
  rw [Real.norm_eq_abs] at this
  exact this.trans he

/-- The sum of squares of the regression of `y_t` on `y_{t-1}, …, y_{t-l}` over the rows `t = l, …, n-1`. -/
noncomputable def rss (n l : ℕ) (y : Fin n → ℝ) (φ : Fin l → ℝ) : ℝ :=
  ∑ k : Fin (n-l), (y (rowIdx k 0)-∑ j : Fin l, φ j*y (rowIdx k j.succ))^2

/-- **`olsFit` is least squares**: with a positive definite Gram matrix it is the unique minimizer of the sum of
squares, which is what a least-squares routine such as `numpy.linalg.lstsq` is specified to return at full rank. -/
theorem ols_minimizes {n l : ℕ} (hln : l < n) (y : Fin n → ℝ) (hp : (olsGram n l y).PosDef)
    (ψ : EuclideanSpace ℝ (Fin l)) (hψ : ψ ≠ olsFit n l y) : rss n l y (olsFit n l y) < rss n l y ψ := by
  set φ := olsFit n l y with hφ
  have hN : 0 < ((n-l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hln
  set N := ((n-l : ℕ) : ℝ)
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  have hunit : IsUnit (olsGram n l y).det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hinv : M (olsGram n l y) φ = olsTarget n l y := by
    have h1 : M (olsGram n l y)*M (olsGram n l y)⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
    change (M (olsGram n l y)*M (olsGram n l y)⁻¹) _ = _
    rw [h1]; rfl
  let X : Fin (n-l) → Fin l → ℝ := fun k j => y (rowIdx k j.succ)
  let r : Fin (n-l) → ℝ := fun k => y (rowIdx k 0)-∑ j, φ j*X k j
  let δ : Fin l → ℝ := fun j => ψ j-φ j
  have hG : ∀ i j, olsGram n l y i j*N = ∑ k, X k i*X k j := by
    intro i j; simp only [olsGram, windowProduct]; exact div_mul_cancel₀ _ hN.ne'
  have hT : ∀ i, olsTarget n l y i*N = ∑ k, X k i*y (rowIdx k 0) := by
    intro i; simp only [olsTarget, windowProduct]; exact div_mul_cancel₀ _ hN.ne'
  have hnormal : ∀ i, ∑ k, X k i*r k = 0 := by
    intro i
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin l) => v i*N) hinv
    simp only [M, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] at h1
    rw [hT, Finset.sum_mul] at h1
    have h2 : ∑ k, X k i*r k = ∑ k, X k i*y (rowIdx k 0)-∑ j, olsGram n l y i j*φ j*N := by
      simp only [r, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_right_comm, hG, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h1]; ring
  have hδ : δ ≠ 0 := by
    intro h0; apply hψ; ext j; have := congrFun h0 j; simp only [δ, Pi.zero_apply] at this; linarith
  have hquad : 0 < ∑ k, (∑ j, δ j*X k j)^2 := by
    have h1 := hp.dotProduct_mulVec_pos hδ
    have h2 : (star δ ⬝ᵥ olsGram n l y *ᵥ δ)*N = ∑ k, (∑ j, δ j*X k j)^2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Finset.sum_mul, pow_two]
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n-l))))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show δ j*(olsGram n l y j i*δ i)*N = δ j*δ i*(olsGram n l y j i*N) by ring, hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← h2]; exact mul_pos h1 hN
  have hsplit : rss n l y ψ = rss n l y φ-2*(∑ j, δ j*∑ k, X k j*r k)+∑ k, (∑ j, δ j*X k j)^2 := by
    have hcross : ∑ j, δ j*∑ k, X k j*r k = ∑ k, r k*∑ j, δ j*X k j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcross, Finset.mul_sum]
    unfold rss
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∑ j, ψ j*y (rowIdx k j.succ) = ∑ j, φ j*X k j+∑ j, δ j*X k j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [δ, X]; ring
    rw [e]
    change _ = (r k)^2-_+_
    simp only [r]; ring
  rw [hsplit]
  simp only [hnormal, mul_zero, Finset.sum_const_zero]
  linarith

end Fits

end Paper1Revision96C
