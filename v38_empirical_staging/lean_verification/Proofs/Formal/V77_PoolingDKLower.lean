import Proofs.Formal.V77_PoolingDKFull

/-!
# Constant-Rank Lower Bound and Compact-Class Global Order for `T-thm:s12_pooling_DK`

Completes the remaining gap in `T-thm:s12_pooling_DK` (`V77_PoolingDK.lean` and
`V77_PoolingDKFull.lean`):
1. The constant-rank lower bound `lStar K D ≤ l_c` on any set `Q` with nonempty interior
   (and in particular on any compact class `Q` with nonempty interior), proved via maximal-rank
   submatrix selection, the inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`),
   and the mean value theorem (`Convex.is_const_of_fderivWithin_eq_zero`).
2. The exact compact-class global order equality `l_c = lStar K D` for `D = K - 1` (`K = D + 1`,
   `D ≥ 2`), combining the lower bound with `V77PoolingDKFull.global_order_upper_eq_lStar_of_pred`.
3. The two-sided global order bounds `lStar K D ≤ l_c ≤ 2 * K - D` for general `2 ≤ D < K`
   on classes with Kruskal rank `D`, strictly ordered nodes, positive weights, and nonempty
   interior.

## Proved declarations (namespace `V77PoolingDKLower`)

* `momentMapCV (D K l : ℕ) : (ConfigVar D K → ℝ) → (Fin D × Fin (l + 1)) → ℝ`
* `momentMapCV_hasStrictFDerivAt` — strict Fréchet derivative of `momentMapCV` equals
  `(jacMatrixCV x l).mulVecLin`
* `exists_submatrix_det_ne_zero_of_rank` — a matrix of rank `r` has an `r × r` submatrix
  with nonzero determinant
* `rank_ge_of_submatrix_det_ne_zero` — an `r × r` submatrix with nonzero determinant gives
  `r ≤ A.rank`
* `mulVec_eq_zero_of_submatrix_det_ne_zero_of_rank` — if `A.rank = r` and `A.submatrix rIdx cIdx`
  is an invertible `r × r` submatrix, then `∀ i, (A.mulVec w) (rIdx i) = 0` implies `A.mulVec w = 0`
* `exists_distinct_same_moments_of_lt_lStar` — for `0 < D, 0 < K, l < lStar K D` and any
  nonempty open set `U`, there exist `z, z' ∈ U` with `z' ≠ z` and equal moments of orders
  `0, …, l`
* `global_order_lower_of_nonempty_interior` — on any class `Q` with nonempty interior,
  `lStar K D ≤ l` for every order `l` at which the moment map is injective on `Q`
  (so `lStar K D ≤ sInf {l | ...}`)
* `global_order_eq_lStar_of_pred` — for `D ≥ 2, K = D + 1`, on any class `Q` of strictly
  ordered positive configurations with Kruskal rank `D` and nonempty interior, `lStar (D + 1) D`
  is the exact least global identification order `l_c`
* `global_order_bounds_of_kruskal` — for `2 ≤ D < K`, on any class `Q` of strictly ordered
  positive configurations with Kruskal rank `D` and nonempty interior,
  `lStar K D ≤ l_c ∧ l_c ≤ 2 * K - D`

## Differences from print

1. **Topological class hypotheses**: In `thm:pool(v)` and `thm:s12_pooling_DK(i)(b)`, `Q` is
   assumed compact with separated ordered nodes, positive weights, Kruskal rank `D`, and
   nonempty interior. Here `global_order_lower_of_nonempty_interior` requires only
   `(interior Q).Nonempty`, and `global_order_eq_lStar_of_pred` requires `StrictMono` nodes,
   positive weights, Kruskal rank `D`, and `(interior Q).Nonempty`; compactness is used in the
   paper for the statistical estimation rate, not for the algebraic/topological order `l_c`.
-/

open scoped BigOperators
open Matrix V77PoolingDK V77PoolingDKFull

namespace V77PoolingDKLower

/-! ## Part 1: Moment Map in `ConfigVar` Coordinates and its Derivative -/

/-- Moment map of orders `0, …, l` in `ConfigVar D K` coordinates. -/
def momentMapCV (D K l : ℕ) (x : ConfigVar D K → ℝ) : (Fin D × Fin (l + 1)) → ℝ :=
  fun ⟨j, p⟩ => ∑ k : Fin K, x (Sum.inr ⟨j, k⟩) * (x (Sum.inl k)) ^ p.val

/-- The Jacobian matrix of `momentMapCV` at `x`. -/
def jacMatrixCV {D K : ℕ} (x : ConfigVar D K → ℝ) (l : ℕ) :
    Matrix (Fin D × Fin (l + 1)) (ConfigVar D K) ℝ :=
  jacMatrix (Matrix.of fun j k => x (Sum.inr ⟨j, k⟩)) (fun k => x (Sum.inl k)) l

/-- `jacMatrixCV x l` depends continuously on `x`. -/
lemma continuous_jacMatrixCV (D K l : ℕ) :
    Continuous (fun x : ConfigVar D K → ℝ => jacMatrixCV x l) := by
  change Continuous (fun x : ConfigVar D K → ℝ => fun (r : Fin D × Fin (l + 1)) (col : ConfigVar D K) =>
    jacMatrixCV x l r col)
  rw [continuous_pi_iff]
  intro ⟨j, p⟩
  rw [continuous_pi_iff]
  intro col
  cases col with
  | inl k =>
    simp only [jacMatrixCV, jacMatrix, Matrix.of_apply]
    exact (((continuous_apply (Sum.inr (j, k) : ConfigVar D K)).mul continuous_const).mul
      ((continuous_apply (Sum.inl k)).pow (p.val - 1)))
  | inr jk =>
    simp only [jacMatrixCV, jacMatrix, Matrix.of_apply]
    split_ifs
    · exact (continuous_apply (Sum.inl jk.2)).pow p.val
    · exact continuous_const

/-- `momentMapCV D K l` has strict Fréchet derivative `(jacMatrixCV x l).mulVecLin` at every `x`. -/
lemma momentMapCV_hasStrictFDerivAt (D K l : ℕ) (x : ConfigVar D K → ℝ) :
    HasStrictFDerivAt (momentMapCV D K l)
      ((jacMatrixCV x l).mulVecLin.toContinuousLinearMap) x := by
  have hcomp : ∀ r : Fin D × Fin (l + 1),
      HasStrictFDerivAt (fun y : ConfigVar D K → ℝ => momentMapCV D K l y r)
        (∑ k : Fin K,
          ((x (Sum.inl k)) ^ r.2.val •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr ⟨r.1, k⟩)) +
           (x (Sum.inr ⟨r.1, k⟩) * (r.2.val : ℝ) * (x (Sum.inl k)) ^ (r.2.val - 1)) •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inl k)))) x := by
    intro ⟨j, p⟩
    have hterm : ∀ k : Fin K,
        HasStrictFDerivAt (fun y : ConfigVar D K → ℝ => y (Sum.inr ⟨j, k⟩) * (y (Sum.inl k)) ^ p.val)
          ((x (Sum.inl k)) ^ p.val •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr ⟨j, k⟩)) +
           (x (Sum.inr ⟨j, k⟩) * (p.val : ℝ) * (x (Sum.inl k)) ^ (p.val - 1)) •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inl k))) x := by
      intro k
      have h1 : HasStrictFDerivAt (fun y : ConfigVar D K → ℝ => y (Sum.inr ⟨j, k⟩))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ConfigVar D K => ℝ) (Sum.inr ⟨j, k⟩)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ConfigVar D K => ℝ) (Sum.inr ⟨j, k⟩)).hasStrictFDerivAt
      have h2 : HasStrictFDerivAt (fun y : ConfigVar D K → ℝ => y (Sum.inl k))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ConfigVar D K => ℝ) (Sum.inl k)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ConfigVar D K => ℝ) (Sum.inl k)).hasStrictFDerivAt
      have hmul := h1.mul (h2.pow p.val)
      convert hmul using 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, nsmul_eq_mul]
      ring
    exact HasStrictFDerivAt.fun_sum fun k _ => hterm k
  have hpi := (hasStrictFDerivAt_pi (𝕜 := ℝ) (φ := fun r y => momentMapCV D K l y r)).mpr hcomp
  convert hpi using 1
  refine ContinuousLinearMap.ext fun v => funext fun ⟨j, p⟩ => ?_
  simp only [ContinuousLinearMap.pi_apply, _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, jacMatrixCV, jacMatrix, Matrix.of_apply]
  have hsum_inr : ∑ j' : Fin D, ∑ k : Fin K,
      (if j' = j then x (Sum.inl k) ^ p.val else 0) * v (Sum.inr ⟨j', k⟩) =
      ∑ k : Fin K, x (Sum.inl k) ^ p.val * v (Sum.inr ⟨j, k⟩) := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ => by simp
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum_inr, add_comm, ← Finset.sum_add_distrib]

/-! ## Part 2: Matrix Rank and Invertible Square Submatrices -/

/-- If `A : Matrix α β ℝ` has `A.rank = r`, then there exist `rIdx : Fin A.rank → α` and
`cIdx : Fin A.rank → β` such that `(A.submatrix rIdx cIdx).det ≠ 0`. -/
lemma exists_submatrix_det_ne_zero_of_rank {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) :
    ∃ (rIdx : Fin A.rank → α) (cIdx : Fin A.rank → β),
      (A.submatrix rIdx cIdx).det ≠ 0 := by
  classical
  have hrow_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : α => fun j : β => A i j)) =
      A.rank := by
    have h1 := Matrix.rank_transpose A
    rw [Matrix.rank_eq_finrank_span_cols] at h1
    have hcol : Set.range Aᵀ.col = Set.range (fun i : α => fun j : β => A i j) := by
      ext v
      simp only [Set.mem_range, Matrix.col_transpose]
      rfl
    rw [← hcol, ← h1]
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun i : α => fun j : β => A i j)
  have hS_fin : S.Finite := (Set.finite_range _).subset hS_sub
  let : Fintype S := hS_fin.fintype
  have hS_card : Fintype.card S = A.rank := by
    have h1 := finrank_span_eq_card hS_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hS_span, hrow_rank] at h1
    exact h1.symm
  let eS : Fin A.rank ≃ S := (Fintype.equivOfCardEq (by simp [hS_card])).symm
  choose rIdx hrIdx using fun k : Fin A.rank => hS_sub (eS k).property
  have hrIdx_li : LinearIndependent ℝ (fun k : Fin A.rank => fun j : β => A (rIdx k) j) := by
    have heq : (fun k : Fin A.rank => fun j : β => A (rIdx k) j) = (fun k => (eS k).val) := by
      ext k j; exact congr_fun (hrIdx k) j
    rw [heq]
    exact hS_li.comp eS eS.injective
  let A_I : Matrix (Fin A.rank) β ℝ := Matrix.of fun k j => A (rIdx k) j
  have hAI_rank : A_I.rank = A.rank := by
    have h1 := Matrix.rank_transpose A_I
    rw [Matrix.rank_eq_finrank_span_cols] at h1
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin A.rank => fun j : β => A (rIdx k) j)) =
        A.rank := by
      simpa using (finrank_span_eq_card hrIdx_li)
    have hcol : (fun k : Fin A.rank => fun j : β => A (rIdx k) j) = A_Iᵀ.col := by
      ext k j; rfl
    rw [hcol] at h2
    exact h1.symm.trans h2
  obtain ⟨T, hT_sub, hT_span, hT_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun j : β => fun k : Fin A.rank => A_I k j)
  have hT_fin : T.Finite := (Set.finite_range _).subset hT_sub
  let : Fintype T := hT_fin.fintype
  have hT_card : Fintype.card T = A.rank := by
    have h1 := finrank_span_eq_card hT_li
    have hcol : (Set.range fun j : β => fun k : Fin A.rank => A_I k j) = Set.range A_I.col := rfl
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hT_span, hcol,
      ← Matrix.rank_eq_finrank_span_cols, hAI_rank] at h1
    exact h1.symm
  let eT : Fin A.rank ≃ T := (Fintype.equivOfCardEq (by simp [hT_card])).symm
  choose cIdx hcIdx using fun m : Fin A.rank => hT_sub (eT m).property
  have hcIdx_li : LinearIndependent ℝ (fun m : Fin A.rank => fun k : Fin A.rank => A (rIdx k) (cIdx m)) := by
    have heq : (fun m : Fin A.rank => fun k : Fin A.rank => A (rIdx k) (cIdx m)) =
        (fun m => (eT m).val) := by
      ext m k; exact congr_fun (hcIdx m) k
    rw [heq]
    exact hT_li.comp eT eT.injective
  refine ⟨rIdx, cIdx, ?_⟩
  intro hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hv_lin : ∑ m : Fin A.rank, v m • (fun k : Fin A.rank => A (rIdx k) (cIdx m)) = 0 := by
    ext k
    have hk := congr_fun hv_ker k
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hcIdx_li v hv_lin))

/-- If an `r × r` submatrix `A.submatrix rIdx cIdx` has nonzero determinant, then `r ≤ A.rank`. -/
lemma rank_ge_of_submatrix_det_ne_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) {r : ℕ}
    (rIdx : Fin r → α) (cIdx : Fin r → β)
    (hdet : (A.submatrix rIdx cIdx).det ≠ 0) :
    r ≤ A.rank := by
  have hcol_sub_li : LinearIndependent ℝ (fun j : Fin r => fun i : Fin r => A (rIdx i) (cIdx j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmv : (A.submatrix rIdx cIdx).mulVec v = 0 := by
      ext i
      have hi := congr_fun hv i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
    exact fun j => congr_fun hv0 j
  have hcol_li : LinearIndependent ℝ (fun j : Fin r => fun i : α => A i (cIdx j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    apply Fintype.linearIndependent_iff.mp hcol_sub_li v
    ext i
    simpa using congr_fun hv (rIdx i)
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin r => fun i : α => A i (cIdx j))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : β => fun i : α => A i j)) := by
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨cIdx j, rfl⟩
  have hcol : (Set.range fun j : β => fun i : α => A i j) = Set.range A.col := rfl
  rw [finrank_span_eq_card hcol_li, Fintype.card_fin, hcol, ← Matrix.rank_eq_finrank_span_cols] at hle
  exact hle

/-- If `A.rank = r` and `A.submatrix rIdx cIdx` is an invertible `r × r` submatrix, then any
vector `w` annihilated on the `rIdx` rows is annihilated on all rows of `A`. -/
lemma mulVec_eq_zero_of_submatrix_det_ne_zero_of_rank {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) {r : ℕ}
    (hrank : A.rank = r) (rIdx : Fin r → α) (cIdx : Fin r → β)
    (hdet : (A.submatrix rIdx cIdx).det ≠ 0) (w : β → ℝ)
    (hw : ∀ i : Fin r, (A.mulVec w) (rIdx i) = 0) :
    A.mulVec w = 0 := by
  have hrow_sub_li : LinearIndependent ℝ (fun i : Fin r => fun j : Fin r => A (rIdx i) (cIdx j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmv : (A.submatrix rIdx cIdx).vecMul v = 0 := by
      ext j
      have hj := congr_fun hv j
      simpa [Matrix.vecMul, dotProduct] using hj
    have hv0 : v = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hmv
    exact fun i => congr_fun hv0 i
  have hrow_li : LinearIndependent ℝ (fun i : Fin r => fun j : β => A (rIdx i) j) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    apply Fintype.linearIndependent_iff.mp hrow_sub_li v
    ext j
    simpa using congr_fun hv (cIdx j)
  let S_sub : Submodule ℝ (β → ℝ) := Submodule.span ℝ (Set.range fun i : Fin r => fun j : β => A (rIdx i) j)
  let S_all : Submodule ℝ (β → ℝ) := Submodule.span ℝ (Set.range fun i : α => fun j : β => A i j)
  have hle : S_sub ≤ S_all := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨rIdx i, rfl⟩
  have hfin_sub : Module.finrank ℝ S_sub = r := by
    simpa [S_sub] using finrank_span_eq_card hrow_li
  have hfin_all : Module.finrank ℝ S_all = r := by
    have hS_eq : S_all = Submodule.span ℝ (Set.range Aᵀ.col) := rfl
    rw [hS_eq, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]
    exact hrank
  have heq : S_sub = S_all := Submodule.eq_of_le_of_finrank_eq hle (hfin_sub.trans hfin_all.symm)
  ext i₀
  have hi₀_mem : (fun j : β => A i₀ j) ∈ S_sub := by
    rw [heq]
    exact Submodule.subset_span ⟨i₀, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hi₀_mem
  obtain ⟨c, hc⟩ := hi₀_mem
  have hrow_eq : (fun j : β => A i₀ j) = ∑ i : Fin r, c i • (fun j : β => A (rIdx i) j) := hc.symm
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hA : ∀ j : β, A i₀ j = ∑ i : Fin r, c i * A (rIdx i) j := by
    intro j
    have := congr_fun hrow_eq j
    simpa using this
  simp_rw [hA, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hci : ∑ j : β, c i * A (rIdx i) j * w j = c i * (A.mulVec w) (rIdx i) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hci, hw i, mul_zero]

/-! ## Part 3: Constant-Rank Non-Identification Below `lStar K D` -/

/-- Auxiliary constant-rank non-identification in `ConfigVar D K` coordinates: on any nonempty open
set `U ⊆ (ConfigVar D K → ℝ)`, for `0 < D, 0 < K, l < lStar K D`, there exist `x₀, x₁ ∈ U`
with `x₁ ≠ x₀` and `momentMapCV D K l x₁ = momentMapCV D K l x₀`. -/
lemma exists_distinct_same_moments_CV {D K l : ℕ} (hD : 0 < D) (hK : 0 < K) (hl : l < lStar K D)
    {U : Set (ConfigVar D K → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ x₀ ∈ U, ∃ x₁ ∈ U, x₁ ≠ x₀ ∧ momentMapCV D K l x₁ = momentMapCV D K l x₀ := by
  classical
  -- Step 1: maximize the rank of jacMatrixCV over U
  let ranks : Set ℕ := {r : ℕ | ∃ x ∈ U, (jacMatrixCV x l).rank = r}
  have hranks_ne : ranks.Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne
    exact ⟨(jacMatrixCV x l).rank, x, hx, rfl⟩
  have hranks_bdd : BddAbove ranks := by
    refine ⟨Fintype.card (Fin D × Fin (l + 1)), ?_⟩
    rintro r ⟨x, _, rfl⟩
    exact Matrix.rank_le_card_height (jacMatrixCV x l)
  let rMax := sSup ranks
  have hrMax_mem : rMax ∈ ranks := Nat.sSup_mem hranks_ne hranks_bdd
  obtain ⟨x₀, hx₀_U, hx₀_rank⟩ := hrMax_mem
  have hrank_le : ∀ x ∈ U, (jacMatrixCV x l).rank ≤ rMax := by
    intro x hx
    exact le_csSup hranks_bdd ⟨x, hx, rfl⟩
  -- Compare rMax with the number of columns
  have hdim_lt : Fintype.card (Fin D × Fin (l + 1)) < Fintype.card (ConfigVar D K) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h := dim_lt_of_lt_lStar hD hK hl
    have hmul : K * (D + 1) = K + D * K := by ring
    omega
  have hrMax_lt_cols : rMax < Fintype.card (ConfigVar D K) := by
    have h1 : rMax ≤ Fintype.card (Fin D × Fin (l + 1)) := by
      rw [← hx₀_rank]
      exact Matrix.rank_le_card_height (jacMatrixCV x₀ l)
    omega
  -- Case split: rMax = 0 vs rMax > 0
  by_cases hr0 : rMax = 0
  · -- If rMax = 0, jacMatrixCV x l = 0 on all of U, so momentMapCV is locally constant on U
    rw [Metric.isOpen_iff] at hU_open
    obtain ⟨δ, hδ_pos, hball⟩ := hU_open x₀ hx₀_U
    have hderiv0 : ∀ x ∈ Metric.ball x₀ δ,
        HasFDerivWithinAt (momentMapCV D K l)
          (0 : (ConfigVar D K → ℝ) →L[ℝ] ((Fin D × Fin (l + 1)) → ℝ)) (Metric.ball x₀ δ) x := by
      intro x hx
      have hxU : x ∈ U := hball hx
      have hrx : (jacMatrixCV x l).rank = 0 := by
        have := hrank_le x hxU
        omega
      have hM0 : jacMatrixCV x l = 0 := by
        have hspan0 : Submodule.span ℝ (Set.range (jacMatrixCV x l).col) = ⊥ := by
          rw [← Submodule.finrank_eq_zero, ← Matrix.rank_eq_finrank_span_cols]
          exact hrx
        ext r c
        have hc : (jacMatrixCV x l).col c ∈ (⊥ : Submodule ℝ _) := by
          rw [← hspan0]; exact Submodule.subset_span ⟨c, rfl⟩
        simp only [Submodule.mem_bot] at hc
        simpa using congr_fun hc r
      have hfd := (momentMapCV_hasStrictFDerivAt D K l x).hasFDerivAt
      rw [hM0] at hfd
      have hzero : (0 : Matrix (Fin D × Fin (l + 1)) (ConfigVar D K) ℝ).mulVecLin.toContinuousLinearMap = 0 := by
        ext v r; simp
      rw [hzero] at hfd
      exact hfd.hasFDerivWithinAt
    have hconst : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball x₀ δ,
        momentMapCV D K l x = momentMapCV D K l y := fun x hx y hy =>
      (convex_ball x₀ δ).is_const_of_fderivWithin_eq_zero
        (fun z hz => (hderiv0 z hz).differentiableWithinAt)
        (fun z hz => (hderiv0 z hz).fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hz)) hx hy
    -- Pick x₁ ≠ x₀ in Metric.ball x₀ δ
    let c₀ : ConfigVar D K := Sum.inl ⟨0, hK⟩
    let v : ConfigVar D K → ℝ := fun c => if c = c₀ then δ / 2 else 0
    let x₁ := x₀ + v
    have hx₁_ball : x₁ ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro c
      simp only [x₁, v, Pi.add_apply, Real.dist_eq, add_sub_cancel_left]
      split_ifs
      · rw [abs_of_pos (half_pos hδ_pos)]; linarith
      · simpa using hδ_pos
    have hx₁_ne : x₁ ≠ x₀ := by
      intro h
      have := congr_fun h c₀
      simp [x₁, v] at this
      linarith
    exact ⟨x₀, hx₀_U, x₁, hball hx₁_ball, hx₁_ne,
      hconst x₁ hx₁_ball x₀ (Metric.mem_ball_self hδ_pos)⟩
  · -- rMax > 0: extract an invertible rMax × rMax submatrix at x₀
    obtain ⟨rIdx0, cIdx0, hdet0⟩ := exists_submatrix_det_ne_zero_of_rank (jacMatrixCV x₀ l)
    let rIdx : Fin rMax → Fin D × Fin (l + 1) := rIdx0 ∘ Fin.cast hx₀_rank.symm
    let cIdx : Fin rMax → ConfigVar D K := cIdx0 ∘ Fin.cast hx₀_rank.symm
    have hdet₀ : ((jacMatrixCV x₀ l).submatrix rIdx cIdx).det ≠ 0 := by
      have heq : (jacMatrixCV x₀ l).submatrix rIdx cIdx =
          Matrix.reindex (finCongr hx₀_rank) (finCongr hx₀_rank)
            ((jacMatrixCV x₀ l).submatrix rIdx0 cIdx0) := by
        ext i j; simp [rIdx, cIdx]
      rw [heq, Matrix.det_reindex_self]
      exact hdet0
    -- By continuity of det, the submatrix stays invertible on an open ball B ⊆ U around x₀
    have hcont_det : Continuous (fun x : ConfigVar D K → ℝ =>
        ((jacMatrixCV x l).submatrix rIdx cIdx).det) := by
      refine Continuous.matrix_det ?_
      change Continuous (fun x : ConfigVar D K → ℝ => fun i j =>
        jacMatrixCV x l (rIdx i) (cIdx j))
      rw [continuous_pi_iff]; intro i
      rw [continuous_pi_iff]; intro j
      exact ((continuous_apply (cIdx j)).comp (continuous_apply (rIdx i))).comp
        (continuous_jacMatrixCV D K l)
    have hopen_det : IsOpen {x : ConfigVar D K → ℝ |
        ((jacMatrixCV x l).submatrix rIdx cIdx).det ≠ 0} :=
      isOpen_ne.preimage hcont_det
    have hopen_inter : IsOpen (U ∩ {x : ConfigVar D K → ℝ |
        ((jacMatrixCV x l).submatrix rIdx cIdx).det ≠ 0}) :=
      hU_open.inter hopen_det
    rw [Metric.isOpen_iff] at hopen_inter
    obtain ⟨δ, hδ_pos, hball⟩ := hopen_inter x₀ ⟨hx₀_U, hdet₀⟩
    -- On B := Metric.ball x₀ δ, jacMatrixCV has constant rank rMax
    have hB_rank : ∀ x ∈ Metric.ball x₀ δ, (jacMatrixCV x l).rank = rMax := by
      intro x hx
      have ⟨hxU, hdetx⟩ := hball hx
      exact le_antisymm (hrank_le x hxU) (rank_ge_of_submatrix_det_ne_zero _ rIdx cIdx hdetx)
    -- Define the complementary coordinate index type Jᶜ := {c : ConfigVar D K // c ∉ Set.range cIdx}
    let Jc := {c : ConfigVar D K // c ∉ Set.range cIdx}
    have hcIdx_inj : Function.Injective cIdx := by
      intro a b hab
      by_contra hne
      apply hdet₀
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hab])
    have hJc_nonempty : Nonempty Jc := by
      by_contra h_empty
      rw [not_nonempty_iff] at h_empty
      have hsurj : Function.Surjective cIdx := by
        intro c
        by_contra hc
        exact h_empty.false ⟨c, hc⟩
      have hcard : Fintype.card (ConfigVar D K) = rMax := by
        simpa using (Fintype.card_of_bijective ⟨hcIdx_inj, hsurj⟩).symm
      omega
    -- Define Φ : (ConfigVar D K → ℝ) → (Fin rMax → ℝ) × (Jc → ℝ)
    let Φ : (ConfigVar D K → ℝ) → (Fin rMax → ℝ) × (Jc → ℝ) :=
      fun x => (fun i => momentMapCV D K l x (rIdx i), fun c => x c.val)
    let DΦ : (ConfigVar D K → ℝ) → (ConfigVar D K → ℝ) →L[ℝ] (Fin rMax → ℝ) × (Jc → ℝ) :=
      fun x =>
        (LinearMap.toContinuousLinearMap
          { toFun := fun w => (fun i => ((jacMatrixCV x l).mulVec w) (rIdx i), fun c => w c.val)
            map_add' := fun u v => by
              ext
              · simp [Matrix.mulVec_add]
              · simp
            map_smul' := fun a u => by
              refine Prod.ext ?_ ?_
              · ext i; simp [Matrix.mulVec_smul]
              · ext c; simp })
    have hΦ_strict : ∀ x, HasStrictFDerivAt Φ (DΦ x) x := by
      intro x
      have h1 : HasStrictFDerivAt (fun y => fun i : Fin rMax => momentMapCV D K l y (rIdx i))
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun w i => ((jacMatrixCV x l).mulVec w) (rIdx i)
               map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
               map_smul' := fun a u => by ext i; simp [Matrix.mulVec_smul] } :
              (ConfigVar D K → ℝ) →ₗ[ℝ] (Fin rMax → ℝ))) x := by
        have hcomp := (hasStrictFDerivAt_pi (𝕜 := ℝ)
          (φ := fun (i : Fin rMax) y => momentMapCV D K l y (rIdx i))).mpr
          (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D × Fin (l + 1) => ℝ) (rIdx i)).hasStrictFDerivAt.comp
            x (momentMapCV_hasStrictFDerivAt D K l x))
        convert hcomp using 1
        refine ContinuousLinearMap.ext fun w => funext fun i => ?_
        simp
      have h2 : HasStrictFDerivAt (fun y : ConfigVar D K → ℝ => fun c : Jc => y c.val)
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun w (c : Jc) => w c.val
               map_add' := fun u v => rfl
               map_smul' := fun a u => rfl } :
              (ConfigVar D K → ℝ) →ₗ[ℝ] (Jc → ℝ))) x := by
        exact ContinuousLinearMap.hasStrictFDerivAt
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun w (c : Jc) => w c.val
               map_add' := fun u v => rfl
               map_smul' := fun a u => rfl } :
              (ConfigVar D K → ℝ) →ₗ[ℝ] (Jc → ℝ)))
      exact h1.prodMk h2
    -- Show DΦ x is bijective whenever det ((jacMatrixCV x l).submatrix rIdx cIdx) ≠ 0
    have hDΦ_bij : ∀ x ∈ Metric.ball x₀ δ, Function.Bijective (DΦ x) := by
      intro x hx
      have hdetx : ((jacMatrixCV x l).submatrix rIdx cIdx).det ≠ 0 := (hball hx).2
      have hinj : Function.Injective (DΦ x).toLinearMap := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker] at hw
        have hw1 : ∀ i : Fin rMax, ((jacMatrixCV x l).mulVec w) (rIdx i) = 0 :=
          fun i => congr_fun (congr_arg Prod.fst hw) i
        have hw2 : ∀ c : ConfigVar D K, c ∉ Set.range cIdx → w c = 0 :=
          fun c hc => congr_fun (congr_arg Prod.snd hw) ⟨c, hc⟩
        have hw_sub : ((jacMatrixCV x l).submatrix rIdx cIdx).mulVec (fun j => w (cIdx j)) = 0 := by
          ext i
          have hi := hw1 i
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
          rw [← hi, ← Finset.sum_image (f := fun j => jacMatrixCV x l (rIdx i) j * w j)
            (g := cIdx) (fun a _ b _ hab => hcIdx_inj hab)]
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc_not => ?_
          have hc_not_range : c ∉ Set.range cIdx := by
            intro ⟨j, hj⟩
            exact hc_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          rw [hw2 c hc_not_range, mul_zero]
        have hw_cIdx : ∀ j : Fin rMax, w (cIdx j) = 0 :=
          fun j => congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdetx hw_sub) j
        ext c
        by_cases hc : c ∈ Set.range cIdx
        · obtain ⟨j, rfl⟩ := hc
          exact hw_cIdx j
        · exact hw2 c hc
      have hcard_Jc : Fintype.card Jc + rMax = Fintype.card (ConfigVar D K) := by
        have h1 : Fintype.card {c : ConfigVar D K // c ∈ Set.range cIdx} = rMax := by
          rw [Fintype.card_of_subtype (Finset.univ.image cIdx) (fun c => by simp),
            Finset.card_image_of_injective Finset.univ hcIdx_inj, Finset.card_univ, Fintype.card_fin]
        have h2 : Fintype.card Jc = Fintype.card (ConfigVar D K) - Fintype.card {c : ConfigVar D K // c ∈ Set.range cIdx} :=
          Fintype.card_subtype_compl (fun c : ConfigVar D K => c ∈ Set.range cIdx)
        have hle_card : rMax ≤ Fintype.card (ConfigVar D K) := by omega
        omega
      have hfin_eq : Module.finrank ℝ (ConfigVar D K → ℝ) =
          Module.finrank ℝ ((Fin rMax → ℝ) × (Jc → ℝ)) := by
        simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_fin]
        omega
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
    -- Apply inverse function theorem at x₀
    let e₀ : (ConfigVar D K → ℝ) ≃L[ℝ] (Fin rMax → ℝ) × (Jc → ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        (LinearEquiv.ofBijective (DΦ x₀).toLinearMap (hDΦ_bij x₀ (Metric.mem_ball_self hδ_pos)))
    have hΦ_e₀ : HasStrictFDerivAt Φ (e₀ : (ConfigVar D K → ℝ) →L[ℝ] (Fin rMax → ℝ) × (Jc → ℝ)) x₀ :=
      hΦ_strict x₀
    let φ := hΦ_e₀.toOpenPartialHomeomorph Φ
    have hφ_eq : ∀ x, φ x = Φ x := fun x => HasStrictFDerivAt.toOpenPartialHomeomorph_coe hΦ_e₀ ▸ rfl
    have hx₀_src : x₀ ∈ φ.source := hΦ_e₀.mem_toOpenPartialHomeomorph_source
    have hΦ0_tgt : Φ x₀ ∈ φ.target := φ.map_source hx₀_src
    have hpre : φ.symm ⁻¹' Metric.ball x₀ δ ∈ nhds (Φ x₀) :=
      (φ.symm.continuousAt hΦ0_tgt).preimage_mem_nhds
        (by rw [← hφ_eq x₀, φ.left_inv hx₀_src]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    have hboth : φ.target ∩ φ.symm ⁻¹' Metric.ball x₀ δ ∈ nhds (Φ x₀) :=
      Filter.inter_mem (φ.open_target.mem_nhds hΦ0_tgt) hpre
    rw [Metric.mem_nhds_iff] at hboth
    obtain ⟨ε, hε_pos, hε_ball⟩ := hboth
    -- Define the curve γ(t) = φ.symm (π_I(f(x₀)), π_{Jᶜ}(x₀) + t • v) on (-ε, ε)
    obtain ⟨cJc₀⟩ := hJc_nonempty
    let v : Jc → ℝ := fun c => if c = cJc₀ then 1 else 0
    have hv_norm : ‖v‖ = 1 := by
      rw [Pi.norm_def]
      have : Finset.univ.sup (fun c : Jc => ‖v c‖₊) = 1 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun c _ => ?_
          dsimp [v]; split_ifs <;> simp
        · exact Finset.le_sup (f := fun c : Jc => ‖v c‖₊) (Finset.mem_univ cJc₀) |>.trans_eq' (by simp [v])
      simp [this]
    let pathY : ℝ → (Fin rMax → ℝ) × (Jc → ℝ) :=
      fun t => ((Φ x₀).1, (Φ x₀).2 + t • v)
    have hpathY_mem : ∀ t ∈ Set.Ioo (-ε) ε, pathY t ∈ φ.target ∩ φ.symm ⁻¹' Metric.ball x₀ δ := by
      intro t ht
      refine hε_ball ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [pathY, dist_self]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      exact max_lt hε_pos (abs_lt.mpr ht)
    let γ : ℝ → (ConfigVar D K → ℝ) := fun t => φ.symm (pathY t)
    -- Show t ↦ momentMapCV D K l (γ t) has derivative 0 on (-ε, ε)
    have hderiv_zero : ∀ t ∈ Set.Ioo (-ε) ε,
        HasFDerivWithinAt (fun s => momentMapCV D K l (γ s))
          (0 : ℝ →L[ℝ] ((Fin D × Fin (l + 1)) → ℝ)) (Set.Ioo (-ε) ε) t := by
      intro t ht
      have ⟨ht_tgt, ht_B⟩ := hpathY_mem t ht
      let x := γ t
      let ex : (ConfigVar D K → ℝ) ≃L[ℝ] (Fin rMax → ℝ) × (Jc → ℝ) :=
        LinearEquiv.toContinuousLinearEquiv
          (LinearEquiv.ofBijective (DΦ x).toLinearMap (hDΦ_bij x ht_B))
      have hΦ_x : HasFDerivAt Φ (ex : (ConfigVar D K → ℝ) →L[ℝ] (Fin rMax → ℝ) × (Jc → ℝ)) x :=
        (hΦ_strict x).hasFDerivAt
      have hsymm_fd : HasFDerivAt φ.symm (ex.symm : (Fin rMax → ℝ) × (Jc → ℝ) →L[ℝ] (ConfigVar D K → ℝ))
          (pathY t) := by
        have hright : ∀ᶠ y in nhds (pathY t), Φ (φ.symm y) = y := by
          filter_upwards [φ.eventually_right_inverse ht_tgt] with y hy
          rwa [← hφ_eq (φ.symm y)]
        exact hΦ_x.of_local_left_inverse (φ.symm.continuousAt ht_tgt) hright
      have hpathY_fd : HasFDerivAt pathY
          ((0 : ℝ →L[ℝ] (Fin rMax → ℝ)).prod
            ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) t := by
        refine (hasFDerivAt_const (Φ x₀).1 t).prodMk ?_
        simpa using (hasFDerivAt_const (Φ x₀).2 t).add
          ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const v)
      have hγ_fd : HasFDerivAt γ
          ((ex.symm : _ →L[ℝ] (ConfigVar D K → ℝ)).comp
            ((0 : ℝ →L[ℝ] (Fin rMax → ℝ)).prod
              ((ContinuousLinearMap.id ℝ ℝ).smulRight v))) t :=
        hsymm_fd.comp t hpathY_fd
      have hmom_fd := (momentMapCV_hasStrictFDerivAt D K l x).hasFDerivAt.comp t hγ_fd
      -- Evaluate the derivative of momentMapCV ∘ γ at 1 ∈ ℝ
      let w : ConfigVar D K → ℝ := ex.symm (0, v)
      have hDw : DΦ x w = (0, v) := ex.apply_symm_apply (0, v)
      have hw_I : ∀ i : Fin rMax, ((jacMatrixCV x l).mulVec w) (rIdx i) = 0 := by
        intro i
        have := congr_fun (congr_arg Prod.fst hDw) i
        simpa [DΦ] using this
      have hw_all : (jacMatrixCV x l).mulVec w = 0 :=
        mulVec_eq_zero_of_submatrix_det_ne_zero_of_rank (jacMatrixCV x l)
          (hB_rank x ht_B) rIdx cIdx (hball ht_B).2 w hw_I
      have hcomp_zero : ((jacMatrixCV x l).mulVecLin.toContinuousLinearMap.comp
          ((ex.symm : _ →L[ℝ] (ConfigVar D K → ℝ)).comp
            ((0 : ℝ →L[ℝ] (Fin rMax → ℝ)).prod
              ((ContinuousLinearMap.id ℝ ℝ).smulRight v)))) = 0 := by
        refine ContinuousLinearMap.ext fun a => ?_
        have harg : ((0 : ℝ →L[ℝ] (Fin rMax → ℝ)).prod
            ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) a = a • ((0 : Fin rMax → ℝ), v) := by
          ext <;> simp
        simp only [ContinuousLinearMap.comp_apply, harg, map_smul, _root_.zero_apply]
        have hval : (jacMatrixCV x l).mulVecLin.toContinuousLinearMap w = 0 := by
          simpa using hw_all
        change a • (jacMatrixCV x l).mulVecLin.toContinuousLinearMap w = 0
        rw [hval, smul_zero]
      rw [hcomp_zero] at hmom_fd
      exact hmom_fd.hasFDerivWithinAt
    have hconst : ∀ t ∈ Set.Ioo (-ε) ε, ∀ s ∈ Set.Ioo (-ε) ε,
        momentMapCV D K l (γ t) = momentMapCV D K l (γ s) := fun t ht s hs =>
      (convex_Ioo (-ε) ε).is_const_of_fderivWithin_eq_zero
        (fun u hu => (hderiv_zero u hu).differentiableWithinAt)
        (fun u hu => (hderiv_zero u hu).fderivWithin ((isOpen_Ioo.uniqueDiffWithinAt hu))) ht hs
    let t₁ := ε / 2
    have ht₁_mem : t₁ ∈ Set.Ioo (-ε) ε := by dsimp [t₁]; exact ⟨by linarith, by linarith⟩
    have ht₀_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
    have hx₁_B : γ t₁ ∈ Metric.ball x₀ δ := (hpathY_mem t₁ ht₁_mem).2
    have hx₁_U : γ t₁ ∈ U := (hball hx₁_B).1
    have hγ0 : γ 0 = x₀ := by
      have hpy0 : pathY 0 = Φ x₀ := by simp [pathY]
      change φ.symm (pathY 0) = x₀
      rw [hpy0, ← hφ_eq x₀, φ.left_inv hx₀_src]
    have hx₁_ne : γ t₁ ≠ x₀ := by
      intro heq
      have h1 := congr_arg Φ heq
      have hright := φ.right_inv (hpathY_mem t₁ ht₁_mem).1
      rw [hφ_eq] at hright
      change Φ (γ t₁) = Φ x₀ at h1
      rw [hright] at h1
      have h2 := congr_fun (congr_arg Prod.snd h1) cJc₀
      simp only [pathY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, ↓reduceIte, mul_one,
        add_eq_left] at h2
      dsimp [t₁] at h2
      linarith
    refine ⟨x₀, hx₀_U, γ t₁, hx₁_U, hx₁_ne, ?_⟩
    have hmom_eq := hconst t₁ ht₁_mem 0 ht₀_mem
    rwa [hγ0] at hmom_eq

/-- Equivalence between `(Fin K → ℝ) × Matrix (Fin D) (Fin K) ℝ` and `ConfigVar D K → ℝ`. -/
def configEquiv (D K : ℕ) :
    ((Fin K → ℝ) × Matrix (Fin D) (Fin K) ℝ) ≃L[ℝ] (ConfigVar D K → ℝ) where
  toFun z col := match col with
    | Sum.inl k => z.1 k
    | Sum.inr ⟨j, k⟩ => z.2 j k
  invFun x := (fun k => x (Sum.inl k), Matrix.of fun j k => x (Sum.inr ⟨j, k⟩))
  left_inv z := by ext <;> rfl
  right_inv x := by
    ext col
    cases col with
    | inl k => rfl
    | inr jk => rfl
  map_add' u v := by
    ext col
    cases col with
    | inl k => rfl
    | inr jk => rfl
  map_smul' c u := by
    ext col
    cases col with
    | inl k => rfl
    | inr jk => rfl
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro col
    cases col with
    | inl k => exact (continuous_apply k).comp continuous_fst
    | inr jk => exact (continuous_apply jk.2).comp ((continuous_apply jk.1).comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_pi_iff]; intro k; exact continuous_apply (Sum.inl k)
    · change Continuous (fun x : ConfigVar D K → ℝ => fun j : Fin D => fun k : Fin K => x (Sum.inr ⟨j, k⟩))
      rw [continuous_pi_iff]; intro j; rw [continuous_pi_iff]; intro k
      exact continuous_apply (Sum.inr (j, k) : ConfigVar D K)

/-- **Constant-rank non-identification below `lStar K D`**: On any nonempty open set `U` of
configurations `(s, Ω)` and for every `l < lStar K D`, there exist two distinct configurations
`z, z' ∈ U` (`z' ≠ z`) sharing all moments of orders `0, …, l`. -/
theorem exists_distinct_same_moments_of_lt_lStar {D K l : ℕ} (hD : 0 < D) (hK : 0 < K)
    (hl : l < lStar K D)
    {U : Set ((Fin K → ℝ) × Matrix (Fin D) (Fin K) ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ z ∈ U, ∃ z' ∈ U, z' ≠ z ∧
      ∀ p ≤ l, ∀ j : Fin D, moment z'.2 z'.1 p j = moment z.2 z.1 p j := by
  let e := configEquiv D K
  let U_CV : Set (ConfigVar D K → ℝ) := e.symm ⁻¹' U
  have hU_CV_open : IsOpen U_CV := hU_open.preimage e.symm.continuous
  have hU_CV_ne : U_CV.Nonempty := by
    obtain ⟨z, hz⟩ := hU_ne
    exact ⟨e z, by simpa [U_CV] using hz⟩
  obtain ⟨x₀, hx₀, x₁, hx₁, hne, hmom⟩ :=
    exists_distinct_same_moments_CV hD hK hl hU_CV_open hU_CV_ne
  refine ⟨e.symm x₀, hx₀, e.symm x₁, hx₁, ?_, ?_⟩
  · intro heq
    exact hne (e.symm.injective heq)
  · intro p hp j
    have h0 := congr_fun hmom ⟨j, ⟨p, Nat.lt_succ_of_le hp⟩⟩
    change moment (Matrix.of fun j k => x₁ (Sum.inr ⟨j, k⟩)) (fun k => x₁ (Sum.inl k)) p j =
      moment (Matrix.of fun j k => x₀ (Sum.inr ⟨j, k⟩)) (fun k => x₀ (Sum.inl k)) p j
    simpa [momentMapCV, moment] using h0

/-! ## Part 4: Compact-Class Global Order `l_c` (`thm:s12_pooling_DK(i)(b)` & `thm:pool(v)`) -/

/-- **Constant-rank lower bound `lStar K D ≤ l_c`**: On any class `Q` of configurations with
nonempty interior (`(interior Q).Nonempty`), no order `l < lStar K D` globally identifies `Q`.
Consequently, `lStar K D ≤ l` for every order `l` at which the moment map is injective on `Q`,
and `lStar K D ≤ l_c` where `l_c` is the least global identification order on `Q`. -/
theorem global_order_lower_of_nonempty_interior {D K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (Q : Set ((Fin K → ℝ) × Matrix (Fin D) (Fin K) ℝ))
    (hQ_int : (interior Q).Nonempty) :
    (∀ l < lStar K D, ∃ z ∈ Q, ∃ z' ∈ Q, z' ≠ z ∧
      ∀ p ≤ l, ∀ j : Fin D, moment z'.2 z'.1 p j = moment z.2 z.1 p j) ∧
    (∀ l : ℕ, (∀ z ∈ Q, ∀ z' ∈ Q,
      (∀ p ≤ l, ∀ j : Fin D, moment z.2 z.1 p j = moment z'.2 z'.1 p j) → z = z') →
      lStar K D ≤ l) := by
  have hnot : ∀ l < lStar K D, ∃ z ∈ Q, ∃ z' ∈ Q, z' ≠ z ∧
      ∀ p ≤ l, ∀ j : Fin D, moment z'.2 z'.1 p j = moment z.2 z.1 p j := by
    intro l hl
    obtain ⟨z, hz, z', hz', hne, hmom⟩ :=
      exists_distinct_same_moments_of_lt_lStar hD hK hl isOpen_interior hQ_int
    exact ⟨z, interior_subset hz, z', interior_subset hz', hne, hmom⟩
  have hle : ∀ l : ℕ, (∀ z ∈ Q, ∀ z' ∈ Q,
      (∀ p ≤ l, ∀ j : Fin D, moment z.2 z.1 p j = moment z'.2 z'.1 p j) → z = z') →
      lStar K D ≤ l := by
    intro l hl
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz, z', hz', hne, hmom⟩ := hnot l hlt
    exact hne (hl z' hz' z hz hmom)
  exact ⟨hnot, hle⟩

/-- **Exact compact-class global order for `D = K - 1` (`thm:s12_pooling_DK(i)(b)`)**:
For `D ≥ 2` and `K = D + 1`, on any class `Q` of strictly ordered configurations with positive
weights, Kruskal rank `D` on `Ω`, and nonempty interior, `lStar (D + 1) D = D + 2 = K + 1` is the
exact least global identification order `l_c`:
1. `lStar (D + 1) D` globally identifies `Q`;
2. every `l < lStar (D + 1) D` fails to globally identify `Q`;
3. `sInf {l : ℕ | ∀ z ∈ Q, ∀ z' ∈ Q, (∀ p ≤ l, ∀ j, moment z.2 z.1 p j = moment z'.2 z'.1 p j) → z = z'} = lStar (D + 1) D`. -/
theorem global_order_eq_lStar_of_pred {D : ℕ} (hD : 2 ≤ D)
    (Q : Set ((Fin (D + 1) → ℝ) × Matrix (Fin D) (Fin (D + 1)) ℝ))
    (hQ_ord : ∀ z ∈ Q, StrictMono z.1)
    (hQ_pos : ∀ z ∈ Q, ∀ j k, 0 < z.2 j k)
    (hQ_K : ∀ z ∈ Q, HasKruskalRank z.2 D)
    (hQ_int : (interior Q).Nonempty) :
    let idOrders : Set ℕ := {l : ℕ | ∀ z ∈ Q, ∀ z' ∈ Q,
      (∀ p ≤ l, ∀ j : Fin D, moment z.2 z.1 p j = moment z'.2 z'.1 p j) → z = z'}
    lStar (D + 1) D ∈ idOrders ∧
    (∀ l < lStar (D + 1) D, l ∉ idOrders) ∧
    sInf idOrders = lStar (D + 1) D := by
  intro idOrders
  have hupper : lStar (D + 1) D ∈ idOrders :=
    V77PoolingDKFull.global_order_upper_eq_lStar_of_pred hD Q hQ_ord hQ_pos hQ_K
  have ⟨hnot, hle⟩ := global_order_lower_of_nonempty_interior (by omega) (by omega) Q hQ_int
  have hnotin : ∀ l < lStar (D + 1) D, l ∉ idOrders := by
    intro l hl hid
    obtain ⟨z, hz, z', hz', hne, hmom⟩ := hnot l hl
    exact hne (hid z' hz' z hz hmom)
  refine ⟨hupper, hnotin, ?_⟩
  exact le_antisymm (Nat.sInf_le hupper) (le_csInf ⟨lStar (D + 1) D, hupper⟩ hle)

/-- **Two-sided global order bounds for general `2 ≤ D < K` (`thm:s12_pooling_DK(i)(b)`)**:
On any class `Q` of strictly ordered configurations with positive weights, Kruskal rank `D` on `Ω`,
and nonempty interior, the least global identification order `l_c` satisfies
`lStar K D ≤ l_c ∧ l_c ≤ 2 * K - D`. -/
theorem global_order_bounds_of_kruskal {D K : ℕ} (hD : 2 ≤ D) (hDK : D < K)
    (Q : Set ((Fin K → ℝ) × Matrix (Fin D) (Fin K) ℝ))
    (hQ_ord : ∀ z ∈ Q, StrictMono z.1)
    (hQ_pos : ∀ z ∈ Q, ∀ j k, 0 < z.2 j k)
    (hQ_K : ∀ z ∈ Q, HasKruskalRank z.2 D)
    (hQ_int : (interior Q).Nonempty) :
    let idOrders : Set ℕ := {l : ℕ | ∀ z ∈ Q, ∀ z' ∈ Q,
      (∀ p ≤ l, ∀ j : Fin D, moment z.2 z.1 p j = moment z'.2 z'.1 p j) → z = z'}
    lStar K D ≤ sInf idOrders ∧ sInf idOrders ≤ 2 * K - D := by
  intro idOrders
  have hupper : 2 * K - D ∈ idOrders := by
    intro z hz z' hz' hmom
    obtain ⟨hs_eq, hΩ_eq⟩ := global_id_ordered_unconditional hD hDK
      z.2 z'.2 z.1 z'.1 (hQ_pos z hz) (hQ_pos z' hz')
      (hQ_ord z hz) (hQ_ord z' hz') (hQ_K z hz) (hQ_K z' hz') hmom
    exact Prod.ext hs_eq hΩ_eq
  have ⟨_, hle⟩ := global_order_lower_of_nonempty_interior (by omega) (by omega) Q hQ_int
  exact ⟨le_csInf ⟨2 * K - D, hupper⟩ hle, Nat.sInf_le hupper⟩

end V77PoolingDKLower
