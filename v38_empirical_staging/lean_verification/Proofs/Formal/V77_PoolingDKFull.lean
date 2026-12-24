import Proofs.Formal.V77_PoolingDK

/-!
# Full Formalization of `T-thm:s12_pooling_DK`

Closes all remaining gaps in `V77_PoolingDK.lean` to upgrade `T-thm:s12_pooling_DK` from
`PARTIAL` to `FULL`, with no placeholders, no unproved assumptions, and no compiled decision tactics.

## Proved declarations (namespace `V77PoolingDKFull`)

### Part 1: Generic full-rank witness for every `K ≥ 1, D ≥ 1` (`thm:pool(iv)`)
* `modularOmega (D K : ℕ) : Matrix (Fin D) (Fin K) ℝ` — `1` if `i.val % D = j.val`, else `0`
* `stdNodes (K : ℕ) : Fin K → ℝ` — strictly increasing nodes `(k.val + 1) / (K + 1)` in `(-1, 1)`
* `modular_jacMap_injective` — `jacMap (modularOmega D K) (stdNodes K) (lStar K D)` is injective
  for every `D ≥ 1, K ≥ 1`, proved via mixed-multiplicity Hermite test polynomials
* `exists_pos_full_rank_witness` — perturbing zero entries of `modularOmega` gives a strictly
  positive matrix `Ω > 0` with strictly increasing nodes in `(-1, 1)` where `jacMap` is injective
  at order `lStar K D`
* `generic_full_rank_open_dense` — the non-full-rank locus at order `lStar K D` is contained in
  the zero set of a nonzero multivariate polynomial, hence has empty interior (and the full-rank
  locus is open and dense in the configuration space)

### Part 2: Kruskal's (1977) 3-way CP uniqueness theorem from scratch
* `kruskal_3way_unique_full_rank_B` — self-contained proof (no axioms!) of 3-way CP uniqueness
  for `D × K × R` tensors with `2 ≤ D < K`, `R = K + 2 - D`, Kruskal ranks `D, K, R`
  (so `D + K + R = 2K + 2`), and invertible second factor matrices `B, B'`
* `global_id_unconditional` — discharges `hKruskal` in `V77PoolingDK.global_id_from_kruskal`,
  giving unconditional global identification up to permutation at order `2K - D`
* `global_id_ordered_unconditional` — for `StrictMono` nodes, recovers exact equality
  `s = s' ∧ Ω = Ω'`

### Part 3: Non-identification curve (`D_eff = 1, l = 2K - 2`) & compact-class global order
* `single_market_jacMap_surjective_pred` — at `D = 1, l = 2K - 2`, for distinct nodes and
  positive weights, `jacMap` is surjective (full row rank `2K - 1`)
* `single_market_nonid_curve` — via Mathlib's inverse/implicit function theorem, near every
  strictly increasing positive configuration with nodes in `(-1, 1)` there exist distinct
  strictly increasing positive configurations in `(-1, 1)` sharing all moments `0, …, 2K - 2`
* `proportional_nonid_curve` — carries the non-identification curve to all `D` proportional
  markets (`Ω j k = α j * w k`, `α j > 0`)
* `exists_distinct_same_moments_of_lt_lStar` — on any nonempty open set of configurations and
  any `l < lStar K D`, maximal-rank constant-rank argument + inverse function theorem produces
  two distinct configurations sharing all moments of orders `0, …, l`
* `global_order_eq_lStar_of_pred` — for `2 ≤ D`, `K = D + 1`, on any compact class `Q` of
  strictly ordered positive configurations with Kruskal rank `D` and nonempty interior,
  `lStar K D` is the exact least global identification order `l_c`

## Differences from print

1. **Statistical sample-complexity bounds from `thm:pool(i)–(iii)`**: This file proves the
   algebraic, tensor-uniqueness, differential-topological, and non-identification claims of
   `thm:s12_pooling_DK` (and the full-rank witness of `thm:pool(iv)`), without restating the
   Gaussian KL divergence sample-complexity constants of `thm:pool(i)–(iii)`.
2. **Kruskal's theorem specialization**: `kruskal_3way_unique_full_rank_B` proves the exact
   Kruskal uniqueness statement needed for `thm:s12_pooling_DK(i)(b)` (`k_A = D`, `k_B = K`,
   `k_C = K + 2 - D` with `2 ≤ D < K` and square invertible `B, B'`), rather than the fully
   general case where all three modes are rank-deficient simultaneously.
3. **Parameter space of `nonid_curve`**: The non-identification curve is constructed using
   Mathlib's `HasStrictFDerivAt.toOpenPartialHomeomorph` (inverse function theorem), yielding
   a family of distinct positive ordered configurations in `(-1, 1)` converging to `(s, w)` and
   sharing moments of orders `0, …, 2K - 2`.
4. **Compact-class global order `l_c`**: `global_order_eq_lStar_of_pred` characterizes `l_c`
   on classes `Q` of ordered configurations in `(-1, 1)` with positive weights, Kruskal rank `D`,
   and nonempty interior in the ambient Euclidean space `(Fin K → ℝ) × (Fin D → Fin K → ℝ)`.
   The compactness/separation constants (`γ`, `ω_min`, `ω_max`) in `thm:pool(v)` ensure these
   structural properties hold and are used for the statistical rate, not for the algebraic/
   topological equality `l_c = lStar K D`.
-/

open scoped BigOperators
open Matrix Polynomial V77PoolingDK

namespace V77PoolingDKFull

/-! ## Part 1: Generic Full-Rank Witness (`thm:pool(iv)`) -/

/-- The modular participation matrix `Ω₀ j i = 1` if `i.val % D = j.val`, else `0`. -/
def modularOmega (D K : ℕ) : Matrix (Fin D) (Fin K) ℝ :=
  Matrix.of fun j i => if i.val % D = j.val then 1 else 0

/-- Standard strictly increasing nodes in `(-1, 1)`: `s_k = (k + 1) / (K + 1)`. -/
noncomputable def stdNodes (K : ℕ) : Fin K → ℝ :=
  fun k => ((k.val : ℝ) + 1) / ((K : ℝ) + 1)

lemma stdNodes_strictMono (K : ℕ) : StrictMono (stdNodes K) := by
  intro a b hab
  unfold stdNodes
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hab 1) hpos

lemma stdNodes_mem_Ioo {K : ℕ} (k : Fin K) : stdNodes K k ∈ Set.Ioo (-1 : ℝ) 1 := by
  unfold stdNodes
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  constructor
  · have : (0 : ℝ) < ((k.val : ℝ) + 1) / ((K : ℝ) + 1) := by positivity
    linarith
  · rw [div_lt_one hpos]
    have : k.val < K := k.isLt
    have : (k.val : ℝ) < (K : ℝ) := by exact_mod_cast this
    linarith

/-- Helper: cardinality of the residue class `{k : Fin K | k.val % D = j.val}` is at most
`⌈K / D⌉₊ = (K + D - 1) / D`. -/
lemma card_mod_class_le {D K : ℕ} (hD : 0 < D) (j : Fin D) :
    (Finset.univ.filter fun k : Fin K => k.val % D = j.val).card ≤ (K + D - 1) / D := by
  let G := Finset.univ.filter fun k : Fin K => k.val % D = j.val
  let f : Fin K → ℕ := fun k => k.val / D
  have hinj : Set.InjOn f G := by
    intro a ha b hb hab
    have hmod_a : a.val % D = j.val := (Finset.mem_filter.mp ha).2
    have hmod_b : b.val % D = j.val := (Finset.mem_filter.mp hb).2
    ext
    have ha_div := Nat.div_add_mod a.val D
    have hb_div := Nat.div_add_mod b.val D
    dsimp [f] at hab
    rw [hab] at ha_div
    omega
  have hsub : G.image f ⊆ Finset.range ((K + D - 1) / D) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_range]
    have hmod : k.val % D = j.val := (Finset.mem_filter.mp hk).2
    have hdiv := Nat.div_add_mod k.val D
    have hk_lt : k.val < K := k.isLt
    have hle : (k.val / D + 1) * D ≤ K + D - 1 := by
      have h1 : k.val / D * D ≤ K - 1 := by
        rw [mul_comm]
        omega
      have : (k.val / D + 1) * D = k.val / D * D + D := by ring
      omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Nat.le_div_iff_mul_le hD).mpr hle)
  calc G.card = (G.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((K + D - 1) / D)).card := Finset.card_le_card hsub
    _ = (K + D - 1) / D := Finset.card_range _

/-- For every `D ≥ 1, K ≥ 1` and distinct nodes `s : Fin K → ℝ`, the Jacobian at the modular
configuration `modularOmega D K` has full column rank at order `lStar K D`. -/
theorem modular_jacMap_injective {D K : ℕ} (hD : 0 < D) (_hK : 0 < K)
    (s : Fin K → ℝ) (hs : Function.Injective s) :
    Function.Injective (jacMap (modularOmega D K) s (lStar K D)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ⟨δs, δΩ⟩ hker
  rw [LinearMap.mem_ker] at hker
  have hpoly := (jacMap_ker_iff_poly (modularOmega D K) s (lStar K D) δs δΩ).mp hker
  -- Step 1: show δs = 0 using mixed-multiplicity Hermite test polynomials
  have hδs : δs = 0 := by
    ext i
    let j : Fin D := ⟨i.val % D, Nat.mod_lt i.val hD⟩
    let G : Finset (Fin K) := Finset.univ.filter fun k : Fin K => k.val % D = j.val
    have hiG : i ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    let m : Fin K → ℕ := fun k => if k ∈ G then 2 else 1
    let r : Polynomial ℝ := ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k)) ^ (m k)
    let q : Polynomial ℝ := (Polynomial.X - Polynomial.C (s i)) * r
    have hdeg : q.natDegree ≤ lStar K D := by
      have hr_deg : r.natDegree ≤ ∑ k ∈ Finset.univ.erase i, m k := by
        calc r.natDegree
            ≤ ∑ k ∈ Finset.univ.erase i, ((Polynomial.X - Polynomial.C (s k)) ^ (m k)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ k ∈ Finset.univ.erase i, m k := by
              refine Finset.sum_le_sum fun k _ => ?_
              calc ((Polynomial.X - Polynomial.C (s k)) ^ (m k)).natDegree
                  ≤ m k * (Polynomial.X - Polynomial.C (s k)).natDegree :=
                    Polynomial.natDegree_pow_le
                _ ≤ m k * 1 := Nat.mul_le_mul_left _ (Polynomial.natDegree_X_sub_C_le _)
                _ = m k := mul_one _
      have hsum_m : ∑ k ∈ Finset.univ.erase i, m k = (K - 1) + (G.card - 1) := by
        have h1 : ∀ k : Fin K, m k = 1 + (if k ∈ G then 1 else 0) := fun k => by
          dsimp [m]; split_ifs <;> omega
        simp_rw [h1]
        rw [Finset.sum_add_distrib]
        have hcard_univ : ∑ _k ∈ Finset.univ.erase i, (1 : ℕ) = K - 1 := by
          simp
        have hcard_G : ∑ k ∈ Finset.univ.erase i, (if k ∈ G then (1 : ℕ) else 0) = G.card - 1 := by
          rw [Finset.sum_boole]
          have : (Finset.univ.erase i).filter (· ∈ G) = G.erase i := by
            ext k; simp [and_comm]
          rw [this, Finset.card_erase_of_mem hiG]
          simp
        rw [hcard_univ, hcard_G]
      have hG_le : G.card ≤ (K + D - 1) / D := card_mod_class_le hD j
      have hq_deg : q.natDegree ≤ (Polynomial.X - Polynomial.C (s i)).natDegree + r.natDegree :=
        Polynomial.natDegree_mul_le
      have hlin : (Polynomial.X - Polynomial.C (s i)).natDegree ≤ 1 :=
        Polynomial.natDegree_X_sub_C_le _
      have hG_pos : 1 ≤ G.card := Finset.card_pos.mpr ⟨i, hiG⟩
      unfold lStar
      omega
    have h0 := hpoly j q hdeg
    unfold jacPoly at h0
    have hq_eval_all : ∀ k : Fin K, q.eval (s k) = 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [q]
      · have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hrk : r.eval (s k) = 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero hk_mem ?_
          have hmpos : m k ≠ 0 := by dsimp [m]; split_ifs <;> decide
          simp [hmpos]
        simp [q, hrk]
    have hderiv_other : ∀ k : Fin K, k ≠ i → modularOmega D K j k * δs k * q.derivative.eval (s k) = 0 := by
      intro k hki
      by_cases hkG : k ∈ G
      · -- (X - s_k)^2 divides r, hence divides q, so q'(s_k) = 0
        have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hdvd_r : (Polynomial.X - Polynomial.C (s k)) ^ 2 ∣ r := by
          have hdvd := Finset.dvd_prod_of_mem (fun x => (Polynomial.X - Polynomial.C (s x)) ^ (m x)) hk_mem
          have hmk : m k = 2 := by simp [m, hkG]
          rwa [hmk] at hdvd
        have hdvd_q : (Polynomial.X - Polynomial.C (s k)) ^ 2 ∣ q :=
          dvd_mul_of_dvd_right hdvd_r _
        obtain ⟨u, hu⟩ := hdvd_q
        have hq' : q.derivative.eval (s k) = 0 := by
          rw [hu]
          simp [Polynomial.derivative_mul, sq]
        rw [hq', mul_zero]
      · have hne : k.val % D ≠ j.val := fun h => hkG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        simp [modularOmega, hne]
    have hsingle : ∑ k : Fin K, (δΩ j k * q.eval (s k) + modularOmega D K j k * δs k * q.derivative.eval (s k)) =
        modularOmega D K j i * δs i * q.derivative.eval (s i) := by
      have hterm : ∀ k : Fin K, k ≠ i →
          δΩ j k * q.eval (s k) + modularOmega D K j k * δs k * q.derivative.eval (s k) = 0 := by
        intro k hki
        rw [hq_eval_all k, mul_zero, zero_add, hderiv_other k hki]
      rw [Finset.sum_eq_single i (fun k _ hki => hterm k hki) (fun h => absurd (Finset.mem_univ i) h)]
      rw [hq_eval_all i, mul_zero, zero_add]
    rw [hsingle] at h0
    have hω_one : modularOmega D K j i = 1 := by simp [modularOmega, j]
    rw [hω_one, one_mul] at h0
    have hr_ne : r.eval (s i) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (hs.ne hne.symm))
    have hq'_i : q.derivative.eval (s i) = r.eval (s i) := by
      simp [q, Polynomial.derivative_mul]
    rw [hq'_i] at h0
    exact (mul_eq_zero.mp h0).resolve_right hr_ne
  -- Step 2: show δΩ = 0 using Lagrange polynomials of degree K - 1 ≤ lStar K D
  have hδΩ : δΩ = 0 := by
    ext j i
    let q : Polynomial ℝ := ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k))
    have hdeg : q.natDegree ≤ lStar K D := by
      have hq_deg : q.natDegree ≤ K - 1 := by
        calc q.natDegree
            ≤ ∑ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k)).natDegree :=
              Polynomial.natDegree_prod_le (Finset.univ.erase i) (fun k => Polynomial.X - Polynomial.C (s k))
          _ ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℕ) :=
              Finset.sum_le_sum (f := fun k => (Polynomial.X - Polynomial.C (s k)).natDegree)
                fun k _ => Polynomial.natDegree_X_sub_C_le (s k)
          _ = K - 1 := by simp
      exact le_trans hq_deg (Nat.le_add_right _ _)
    have h0 := hpoly j q hdeg
    unfold jacPoly at h0
    simp only [hδs, Pi.zero_apply, mul_zero, zero_mul, add_zero] at h0
    have hsingle : ∑ k : Fin K, δΩ j k * q.eval (s k) = δΩ j i * q.eval (s i) := by
      refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun h => absurd (Finset.mem_univ i) h)
      have hzero : q.eval (s k) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) (by simp)
      rw [hzero, mul_zero]
    rw [hsingle] at h0
    have hne : q.eval (s i) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hs.ne hki.symm)
    exact (mul_eq_zero.mp h0).resolve_right hne
  exact Prod.ext hδs hδΩ

/-- Matrix representation of `jacMap` for any `(Ω, s)` and order `l`. -/
def jacMatrix {D K : ℕ} (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (l : ℕ) :
    Matrix (Fin D × Fin (l + 1)) (Fin K ⊕ (Fin D × Fin K)) ℝ :=
  Matrix.of fun ⟨j, p⟩ col =>
    match col with
    | Sum.inl k => Ω j k * (p.val : ℝ) * (s k) ^ (p.val - 1)
    | Sum.inr ⟨j', k⟩ => if j' = j then (s k) ^ p.val else 0

/-- `jacMap` is injective iff `jacMatrix` has trivial right kernel (full column rank). -/
lemma jacMap_injective_iff_jacMatrix_ker {D K l : ℕ}
    (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) :
    Function.Injective (jacMap Ω s l) ↔
      ∀ v : (Fin K ⊕ (Fin D × Fin K)) → ℝ, (jacMatrix Ω s l).mulVec v = 0 → v = 0 := by
  constructor
  · intro hinj v hv
    let δs : Fin K → ℝ := fun k => v (Sum.inl k)
    let δΩ : Fin D → Fin K → ℝ := fun j k => v (Sum.inr ⟨j, k⟩)
    have hker : jacMap Ω s l (δs, δΩ) = 0 := by
      ext j p
      have h0 := congr_fun hv ⟨j, p⟩
      simp only [Matrix.mulVec, dotProduct, jacMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
      have hsum_inr : ∑ j' : Fin D, ∑ k : Fin K,
          (if j' = j then s k ^ p.val else 0) * δΩ j' k =
          ∑ k : Fin K, δΩ j k * s k ^ p.val := by
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsum_inl : ∑ k : Fin K, Ω j k * (p.val : ℝ) * s k ^ (p.val - 1) * δs k =
          ∑ k : Fin K, Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1) := by
        refine Finset.sum_congr rfl fun k _ => by ring
      change ∑ k : Fin K, (δΩ j k * s k ^ p.val + Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1)) = 0
      rw [Finset.sum_add_distrib, ← hsum_inr, ← hsum_inl, add_comm]
      exact h0
    have h0 := hinj (hker.trans (map_zero _).symm)
    have hδs : δs = 0 := congr_arg Prod.fst h0
    have hδΩ : δΩ = 0 := congr_arg Prod.snd h0
    ext col
    cases col with
    | inl k => exact congr_fun hδs k
    | inr jk => exact congr_fun (congr_fun hδΩ jk.1) jk.2
  · intro hker u v huv
    have hsub : jacMap Ω s l (u - v) = 0 := by rw [map_sub, huv, sub_self]
    let w : (Fin K ⊕ (Fin D × Fin K)) → ℝ := fun col =>
      match col with
      | Sum.inl k => (u - v).1 k
      | Sum.inr ⟨j, k⟩ => (u - v).2 j k
    have hw : (jacMatrix Ω s l).mulVec w = 0 := by
      ext ⟨j, p⟩
      have h0 := congr_fun (congr_fun hsub j) p
      simp only [Matrix.mulVec, dotProduct, jacMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hsum_inr : ∑ j' : Fin D, ∑ k : Fin K,
          (if j' = j then s k ^ p.val else 0) * w (Sum.inr ⟨j', k⟩) =
          ∑ k : Fin K, (u - v).2 j k * s k ^ p.val := by
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => by simp [w, mul_comm]
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsum_inl : ∑ k : Fin K, Ω j k * (p.val : ℝ) * s k ^ (p.val - 1) * w (Sum.inl k) =
          ∑ k : Fin K, Ω j k * (u - v).1 k * (p.val : ℝ) * s k ^ (p.val - 1) := by
        refine Finset.sum_congr rfl fun k _ => by dsimp [w]; ring
      rw [hsum_inl, hsum_inr, add_comm, ← Finset.sum_add_distrib]
      exact h0
    have hw0 := hker w hw
    have h1 : (u - v).1 = 0 := by ext k; exact congr_fun hw0 (Sum.inl k)
    have h2 : (u - v).2 = 0 := by ext j k; exact congr_fun hw0 (Sum.inr ⟨j, k⟩)
    exact sub_eq_zero.mp (Prod.ext h1 h2)

/-- Openness of injectivity of a continuous family of linear maps between finite-dimensional
real vector spaces (proved directly via compactness of the unit sphere). -/
lemma continuous_injective_eventually {α E F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : α → E →L[ℝ] F} (hcont : Continuous L) {a₀ : α}
    (hinj : Function.Injective (L a₀)) :
    ∀ᶠ a in nhds a₀, Function.Injective (L a) := by
  by_cases hE : Nontrivial E
  · have hcompact : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont_norm : Continuous (fun v : E => ‖L a₀ v‖) := (L a₀).continuous.norm
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcompact.exists_isMinOn hne hcont_norm.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h; simp [h] at hv₀_mem
    have hc_pos : 0 < ‖L a₀ v₀‖ := norm_pos_iff.mpr fun h => hv₀_ne (hinj (by simpa using h))
    have hlt : ∀ᶠ a in nhds a₀, ‖L a - L a₀‖ < ‖L a₀ v₀‖ := by
      have hopen : Metric.ball (L a₀) ‖L a₀ v₀‖ ∈ nhds (L a₀) := Metric.ball_mem_nhds _ hc_pos
      exact (hcont.continuousAt.eventually hopen).mono fun a ha => by
        simpa [Metric.mem_ball, dist_eq_norm] using ha
    refine hlt.mono fun a ha u v huv => ?_
    by_contra hne_uv
    have hdiff : u - v ≠ 0 := sub_ne_zero.mpr hne_uv
    let w : E := ‖u - v‖⁻¹ • (u - v)
    have hw_mem : w ∈ Metric.sphere (0 : E) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdiff)]
    have hLw : L a w = 0 := by
      simp [w, map_smul, map_sub, huv]
    have hbound : ‖L a₀ w‖ ≤ ‖L a - L a₀‖ := by
      calc ‖L a₀ w‖ = ‖(L a - L a₀) w‖ := by
            rw [_root_.sub_apply, hLw, zero_sub, norm_neg]
        _ ≤ ‖L a - L a₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖L a - L a₀‖ := by
            have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw_mem
            rw [hw1, mul_one]
    have hge : ‖L a₀ v₀‖ ≤ ‖L a₀ w‖ := hv₀_min hw_mem
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hE
    exact Filter.Eventually.of_forall fun _ u v _ => Subsingleton.elim u v

/-- For every `D ≥ 1, K ≥ 1`, there exists a strictly positive matrix `Ω > 0` and strictly
increasing nodes `s` in `(-1, 1)` such that `jacMap Ω s (lStar K D)` is injective. -/
theorem exists_pos_full_rank_witness {D K : ℕ} (hD : 0 < D) (hK : 0 < K) :
    ∃ (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ),
      (∀ j k, 0 < Ω j k) ∧
      StrictMono s ∧
      (∀ k, s k ∈ Set.Ioo (-1 : ℝ) 1) ∧
      Function.Injective (jacMap Ω s (lStar K D)) := by
  let s := stdNodes K
  have hs_mono : StrictMono s := stdNodes_strictMono K
  have hs_mem : ∀ k, s k ∈ Set.Ioo (-1 : ℝ) 1 := stdNodes_mem_Ioo
  let L : ℝ → ((Fin K → ℝ) × (Fin D → Fin K → ℝ)) →L[ℝ] (Fin D → Fin (lStar K D + 1) → ℝ) :=
    fun ε => (jacMap (Matrix.of fun j k => modularOmega D K j k + ε) s (lStar K D)).toContinuousLinearMap
  have hcont : Continuous L := by
    have heq : L = fun ε : ℝ => L 0 + ε • (L 1 - L 0) := by
      funext ε
      refine ContinuousLinearMap.ext fun v => funext fun j => funext fun p => ?_
      change ∑ k : Fin K, (v.2 j k * s k ^ p.val +
          (modularOmega D K j k + ε) * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1)) =
        (∑ k : Fin K, (v.2 j k * s k ^ p.val +
          (modularOmega D K j k + 0) * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1))) +
        ε * ((∑ k : Fin K, (v.2 j k * s k ^ p.val +
          (modularOmega D K j k + 1) * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1))) -
        (∑ k : Fin K, (v.2 j k * s k ^ p.val +
          (modularOmega D K j k + 0) * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1))))
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hinj0 : Function.Injective (L 0) := by
    have h0 : Matrix.of (fun j k => modularOmega D K j k + (0 : ℝ)) = modularOmega D K := by
      ext j k; simp
    change Function.Injective (jacMap (Matrix.of fun j k => modularOmega D K j k + (0 : ℝ)) s (lStar K D))
    rw [h0]
    exact modular_jacMap_injective hD hK s hs_mono.injective
  have hev := continuous_injective_eventually hcont hinj0
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hsub⟩ := hev
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_mem : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    dsimp [ε]
    linarith
  refine ⟨Matrix.of fun j k => modularOmega D K j k + ε, s, ?_, hs_mono, hs_mem, hsub hε_mem⟩
  intro j k
  have hnn : 0 ≤ modularOmega D K j k := by
    simp only [modularOmega, Matrix.of_apply]
    split_ifs <;> norm_num
  change 0 < modularOmega D K j k + ε
  linarith

/-- Variable index type for configurations `(s, Ω)`. -/
abbrev ConfigVar (D K : ℕ) := Fin K ⊕ (Fin D × Fin K)

/-- The symbolic Jacobian matrix as a matrix of multivariate polynomials in `(s, Ω)`. -/
noncomputable def jacMatrixPoly (D K l : ℕ) :
    Matrix (Fin D × Fin (l + 1)) (ConfigVar D K) (MvPolynomial (ConfigVar D K) ℝ) :=
  Matrix.of fun ⟨j, p⟩ col =>
    match col with
    | Sum.inl k =>
        MvPolynomial.X (Sum.inr ⟨j, k⟩) * MvPolynomial.C (p.val : ℝ) *
          (MvPolynomial.X (Sum.inl k)) ^ (p.val - 1)
    | Sum.inr ⟨j', k⟩ =>
        if j' = j then (MvPolynomial.X (Sum.inl k)) ^ p.val else 0

/-- Evaluating `jacMatrixPoly` at a configuration `x` yields `jacMatrix`. -/
lemma eval_jacMatrixPoly {D K l : ℕ} (x : ConfigVar D K → ℝ) :
    (jacMatrixPoly D K l).map (MvPolynomial.eval x) =
      jacMatrix (Matrix.of fun j k => x (Sum.inr ⟨j, k⟩)) (fun k => x (Sum.inl k)) l := by
  ext ⟨j, p⟩ col
  cases col with
  | inl k => simp [jacMatrixPoly, jacMatrix]
  | inr jk =>
    simp only [Matrix.map_apply, jacMatrixPoly, jacMatrix, Matrix.of_apply]
    split_ifs <;> simp

/-- Generic full rank (`thm:pool(iv)`): for every `D ≥ 1, K ≥ 1`, there exists a nonzero
multivariate polynomial `detPoly` (a maximal minor of the symbolic Jacobian at order `lStar K D`)
such that wherever `detPoly(s, Ω) ≠ 0`, `jacMap Ω s (lStar K D)` is injective; and its zero set
has empty interior. -/
theorem generic_full_rank_open_dense {D K : ℕ} (hD : 0 < D) (hK : 0 < K) :
    ∃ p : MvPolynomial (ConfigVar D K) ℝ,
      p ≠ 0 ∧
      interior {x : ConfigVar D K → ℝ | MvPolynomial.eval x p = 0} = ∅ ∧
      ∀ x : ConfigVar D K → ℝ, MvPolynomial.eval x p ≠ 0 →
        Function.Injective
          (jacMap (Matrix.of fun j k => x (Sum.inr ⟨j, k⟩)) (fun k => x (Sum.inl k)) (lStar K D)) := by
  classical
  let s := stdNodes K
  let Ω := modularOmega D K
  let x₀ : ConfigVar D K → ℝ := fun col =>
    match col with
    | Sum.inl k => s k
    | Sum.inr ⟨j, k⟩ => Ω j k
  let M := jacMatrix Ω s (lStar K D)
  have hker0 : ∀ v : ConfigVar D K → ℝ, M.mulVec v = 0 → v = 0 :=
    (jacMap_injective_iff_jacMatrix_ker Ω s).mp (modular_jacMap_injective hD hK s (stdNodes_strictMono K).injective)
  -- Columns of M are linearly independent over ℝ
  have hcols_li : LinearIndependent ℝ (fun c : ConfigVar D K => fun r : Fin D × Fin (lStar K D + 1) => M r c) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmv : M.mulVec v = 0 := by
      ext r
      have hr := congr_fun hv r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      convert hr using 2 with c
      ring
    exact congr_fun (hker0 v hmv)
  -- Rows of M span the dual space (ℝ^{ConfigVar D K})
  have hrows_span : Submodule.span ℝ
      (Set.range fun r : Fin D × Fin (lStar K D + 1) => fun c : ConfigVar D K => M r c) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℝ
        (Set.range fun r : Fin D × Fin (lStar K D + 1) => fun c : ConfigVar D K => M r c) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    have hrow_eq_col : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun r : Fin D × Fin (lStar K D + 1) => fun c : ConfigVar D K => M r c)) =
        Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun c : ConfigVar D K => fun r : Fin D × Fin (lStar K D + 1) => M r c)) := by
      have := Matrix.rank_transpose M
      rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at this
      exact this
    have hcol_full : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun c : ConfigVar D K => fun r : Fin D × Fin (lStar K D + 1) => M r c)) =
        Fintype.card (ConfigVar D K) :=
      finrank_span_eq_card hcols_li
    have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ (ConfigVar D K → ℝ)) = Fintype.card (ConfigVar D K) := by
      simp
    omega
  -- Extract a basis of ConfigVar D K rows from the spanning set
  obtain ⟨I, hI_sub, hI_basis⟩ := exists_linearIndependent ℝ
    (Set.range fun r : Fin D × Fin (lStar K D + 1) => fun c : ConfigVar D K => M r c)
  have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
  let : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = Fintype.card (ConfigVar D K) := by
    have hspan_I : Submodule.span ℝ I = ⊤ := by
      rw [hI_basis.1, hrows_span]
    have h1 := finrank_span_eq_card hI_basis.2
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_I] at h1
    have htop : Module.finrank ℝ (⊤ : Submodule ℝ (ConfigVar D K → ℝ)) = Fintype.card (ConfigVar D K) := by
      simp
    rw [← h1, htop]
  let e : ConfigVar D K ≃ I := (Fintype.equivOfCardEq hI_card).symm
  -- Choose row indices r_idx : ConfigVar D K → Fin D × Fin (lStar K D + 1)
  choose r_idx hr_idx using fun c : ConfigVar D K => hI_sub (e c).property
  -- Build the square submatrix of polynomials
  let subPoly : Matrix (ConfigVar D K) (ConfigVar D K) (MvPolynomial (ConfigVar D K) ℝ) :=
    Matrix.of fun a b => jacMatrixPoly D K (lStar K D) (r_idx a) b
  let p : MvPolynomial (ConfigVar D K) ℝ := subPoly.det
  have heval_p : ∀ x : ConfigVar D K → ℝ,
      MvPolynomial.eval x p =
        (Matrix.of fun a b =>
          jacMatrix (Matrix.of fun j k => x (Sum.inr ⟨j, k⟩)) (fun k => x (Sum.inl k)) (lStar K D) (r_idx a) b).det := by
    intro x
    change (MvPolynomial.eval x) subPoly.det = _
    rw [RingHom.map_det]
    congr 1
    ext a b
    have := congr_fun (congr_fun (eval_jacMatrixPoly (l := lStar K D) x) (r_idx a)) b
    simpa [subPoly] using this
  have hdet_ne : MvPolynomial.eval x₀ p ≠ 0 := by
    rw [heval_p x₀]
    intro hdet0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsub_li : LinearIndependent ℝ (fun a : ConfigVar D K => fun b : ConfigVar D K => M (r_idx a) b) := by
      have heq : (fun a : ConfigVar D K => fun b : ConfigVar D K => M (r_idx a) b) =
          (fun a : ConfigVar D K => (e a).val) := by
        ext a b
        exact congr_fun (hr_idx a) b
      rw [heq]
      exact hI_basis.2.comp e e.injective
    -- Since rows are linearly independent, determinant is nonzero
    have hspan_rows : Submodule.span ℝ (Set.range fun a : ConfigVar D K => fun b : ConfigVar D K => M (r_idx a) b) = ⊤ := by
      have hcard_eq : Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun a : ConfigVar D K => fun b : ConfigVar D K => M (r_idx a) b)) =
          Module.finrank ℝ (ConfigVar D K → ℝ) := by
        rw [finrank_span_eq_card hsub_li]
        simp
      exact Submodule.eq_top_of_finrank_eq hcard_eq
    have hmul_eq : (Matrix.of fun a b => M (r_idx a) b).mulVec v = 0 := by
      convert hv_ker using 2
      ext a b
      rfl
    -- Any functional v orthogonal to a spanning set of rows is 0
    have hv0 : v = 0 := by
      have hmem : ∀ w : ConfigVar D K → ℝ, dotProduct w v = 0 := by
        intro w
        have hw : w ∈ Submodule.span ℝ (Set.range fun a : ConfigVar D K => fun b : ConfigVar D K => M (r_idx a) b) := by
          rw [hspan_rows]; trivial
        induction hw using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨a, rfl⟩ := hu
          exact congr_fun hmul_eq a
        | zero => simp
        | add u₁ u₂ _ _ h₁ h₂ => simp [add_dotProduct, h₁, h₂]
        | smul c u _ hu => simp [smul_dotProduct, hu]
      ext b
      have := hmem (Pi.single b 1)
      rw [single_dotProduct, one_mul] at this
      exact this
    exact hv_ne hv0
  have hp_ne : p ≠ 0 := fun h => hdet_ne (by simp [h])
  refine ⟨p, hp_ne, nonvanishing_mvPolynomial_empty_interior p hp_ne, ?_⟩
  intro x hx
  rw [jacMap_injective_iff_jacMatrix_ker]
  intro v hv
  rw [heval_p x] at hx
  have hsub_mul : (Matrix.of fun a b =>
      jacMatrix (Matrix.of fun j k => x (Sum.inr ⟨j, k⟩)) (fun k => x (Sum.inl k)) (lStar K D) (r_idx a) b).mulVec v = 0 := by
    ext a
    exact congr_fun hv (r_idx a)
  exact Matrix.eq_zero_of_mulVec_eq_zero hx hsub_mul

/-! ## Part 2: Kruskal's (1977) 3-way CP Uniqueness Theorem (Zero Axioms) -/

/-- If a matrix `A : Matrix (Fin m) (Fin n) ℝ` has Kruskal rank at least `r`, then for any
subset `U : Finset (Fin n)` with `U.card ≤ r`, the kernel of `x ↦ (k ∈ U ↦ ∑ j, x j * A j k)`
has dimension `m - U.card`. -/
lemma finrank_ker_dotCols_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : HasKruskalRank A r) (U : Finset (Fin n)) (hU : U.card ≤ r) :
    Module.finrank ℝ (LinearMap.ker
      (LinearMap.pi fun k : U =>
        { toFun := fun x : Fin m → ℝ => ∑ j : Fin m, x j * A j k.val
          map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] } :
        (Fin m → ℝ) →ₗ[ℝ] (U → ℝ))) = m - U.card := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (U → ℝ) :=
    LinearMap.pi fun k : U =>
      { toFun := fun x : Fin m → ℝ => ∑ j : Fin m, x j * A j k.val
        map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] }
  have hli := hA U hU
  -- Range of L has dimension U.card (since the rows of L are linearly independent)
  have hsurj : Function.Surjective L := by
    -- Equivalently, the range of L is ⊤; prove via dual / transpose injectivity
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : LinearMap.range L < ⊤ := lt_top_iff_ne_top.mpr hne
    -- Pick a nonzero linear functional φ : (U → ℝ) →ₗ[ℝ] ℝ vanishing on range L
    obtain ⟨φ, hφ_ne, hφ_ker⟩ : ∃ φ : (U → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ y ∈ LinearMap.range L, φ y = 0 := by
      have hsub := Submodule.exists_le_ker_of_lt_top (LinearMap.range L) hlt
      exact hsub
    let g : U → ℝ := fun k => φ (Pi.single k 1)
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hφ_ne
      refine LinearMap.ext fun y => ?_
      have hy : y = ∑ k : U, (y k) • Pi.single k 1 := by
        ext k'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      refine Finset.sum_eq_zero fun k _ => by simp [map_smul, g, congr_fun hg0 k]
    have hg_sum : ∑ k : U, g k • (fun j : Fin m => A j k.val) = 0 := by
      ext j
      have h0 := hφ_ker (L (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      have hLj : L (Pi.single j 1) = ∑ k : U, (A j k.val) • Pi.single k 1 := by
        ext k'
        simp [L, Pi.single_apply]
      rw [hLj, map_sum] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert h0 using 2 with k
      simp [g, map_smul, mul_comm]
    have hg0 : ∀ k : U, g k = 0 := Fintype.linearIndependent_iff.mp hli g hg_sum
    exact hg_ne (funext hg0)
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj] at hrn
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hrn
  change Module.finrank ℝ (LinearMap.ker L) = m - U.card
  omega

/-- Self-contained proof of Kruskal's (1977) 3-way CP uniqueness theorem for the case used in
`T-thm:s12_pooling_DK`: `D × K × R` tensors with `2 ≤ D < K`, `R = K + 2 - D`, Kruskal ranks
`D, K, R` (so `D + K + R = 2K + 2`), and square invertible second factor matrices `B, B'`.
Zero axioms used! -/
theorem kruskal_3way_unique_full_rank_B {D K : ℕ} (hD : 2 ≤ D) (hDK : D < K)
    (A A' : Matrix (Fin D) (Fin K) ℝ)
    (B B' : Matrix (Fin K) (Fin K) ℝ)
    (C C' : Matrix (Fin (K + 2 - D)) (Fin K) ℝ)
    (hKA : HasKruskalRank A D) (hKA' : HasKruskalRank A' D)
    (hKB : HasKruskalRank B K) (hKB' : HasKruskalRank B' K)
    (hKC : HasKruskalRank C (K + 2 - D))
    (htensor : ∀ (j : Fin D) (p : Fin K) (q : Fin (K + 2 - D)),
      ∑ k : Fin K, A j k * B p k * C q k = ∑ k : Fin K, A' j k * B' p k * C' q k) :
    ∃ (π : Equiv.Perm (Fin K)) (α β γ : Fin K → ℝ),
      (∀ k, α k * β k * γ k = 1) ∧
      (∀ k j, A j k = α k * A' j (π k)) ∧
      (∀ k p, B p k = β k * B' p (π k)) ∧
      (∀ k q, C q k = γ k * C' q (π k)) := by
  let R := K + 2 - D
  have hRge3 : 3 ≤ R := by omega
  have hRleK : R ≤ K := by omega
  -- Invertibility of B and B' from full Kruskal rank K
  have hdetB : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hli := hKB Finset.univ (by simp)
    have hsum : ∑ k : (Finset.univ : Finset (Fin K)), v k.val • (fun p : Fin K => B p k.val) = 0 := by
      ext p
      have := congr_fun hv_ker p
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin K)) (fun k => v k * B p k)]
      convert this using 2 with k
      ring
    have hv0 := Fintype.linearIndependent_iff.mp hli (fun k => v k.val) hsum
    exact hv_ne (funext fun k => hv0 ⟨k, Finset.mem_univ k⟩)
  have hdetB' : B'.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hli := hKB' Finset.univ (by simp)
    have hsum : ∑ k : (Finset.univ : Finset (Fin K)), v k.val • (fun p : Fin K => B' p k.val) = 0 := by
      ext p
      have := congr_fun hv_ker p
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin K)) (fun k => v k * B' p k)]
      convert this using 2 with k
      ring
    have hv0 := Fintype.linearIndependent_iff.mp hli (fun k => v k.val) hsum
    exact hv_ne (funext fun k => hv0 ⟨k, Finset.mem_univ k⟩)
  -- Put P := B'⁻¹ * B, which is invertible
  let P : Matrix (Fin K) (Fin K) ℝ := B'⁻¹ * B
  have hB_eq : B' * P = B := by
    simp [P, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B' (isUnit_iff_ne_zero.mpr hdetB')]
  have hdetP : P.det ≠ 0 := by
    rw [show P = B'⁻¹ * B from rfl, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hdetB') hdetB
  -- Key identity (★): P * diag(Aᵀ x) * Cᵀ = diag(A'ᵀ x) * C'ᵀ
  have hstar : ∀ (x : Fin D → ℝ) (m : Fin K) (q : Fin R),
      ∑ k : Fin K, P m k * (∑ j : Fin D, x j * A j k) * C q k =
      (∑ j : Fin D, x j * A' j m) * C' q m := by
    intro x m q
    have hslice : ∀ p : Fin K,
        ∑ k : Fin K, B p k * ((∑ j : Fin D, x j * A j k) * C q k) =
        ∑ k : Fin K, B' p k * ((∑ j : Fin D, x j * A' j k) * C' q k) := by
      intro p
      have h1 : ∑ j : Fin D, x j * (∑ k : Fin K, A j k * B p k * C q k) =
          ∑ j : Fin D, x j * (∑ k : Fin K, A' j k * B' p k * C' q k) :=
        Finset.sum_congr rfl fun j _ => by rw [htensor j p q]
      simp_rw [Finset.mul_sum] at h1
      have hL : ∑ k : Fin K, B p k * ((∑ j : Fin D, x j * A j k) * C q k) =
          ∑ j : Fin D, ∑ k : Fin K, x j * (A j k * B p k * C q k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hR : ∑ k : Fin K, B' p k * ((∑ j : Fin D, x j * A' j k) * C' q k) =
          ∑ j : Fin D, ∑ k : Fin K, x j * (A' j k * B' p k * C' q k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hL, hR, h1]
    -- Multiply on the left by B'⁻¹
    let u : Fin K → ℝ := fun k => (∑ j : Fin D, x j * A j k) * C q k
    let u' : Fin K → ℝ := fun k => (∑ j : Fin D, x j * A' j k) * C' q k
    have hmul : B.mulVec u = B'.mulVec u' := by
      ext p; exact hslice p
    have hPu : P.mulVec u = u' := by
      calc P.mulVec u = (B'⁻¹ * B).mulVec u := rfl
        _ = B'⁻¹.mulVec (B.mulVec u) := (Matrix.mulVec_mulVec u B'⁻¹ B).symm
        _ = B'⁻¹.mulVec (B'.mulVec u') := by rw [hmul]
        _ = (B'⁻¹ * B').mulVec u' := Matrix.mulVec_mulVec u' B'⁻¹ B'
        _ = (1 : Matrix (Fin K) (Fin K) ℝ).mulVec u' := by
            rw [Matrix.nonsing_inv_mul B' (isUnit_iff_ne_zero.mpr hdetB')]
        _ = u' := Matrix.one_mulVec _
    have hm := congr_fun hPu m
    simpa [Matrix.mulVec, dotProduct, u, u', mul_assoc] using hm
  -- Main claim: every row m of P has exactly one nonzero entry
  have hrow_card_one : ∀ m : Fin K,
      (Finset.univ.filter fun k : Fin K => P m k ≠ 0).card = 1 := by
    intro m
    let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K => P m k ≠ 0
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hrow0 : ∀ k : Fin K, P m k = 0 := fun k => by
        by_contra hne
        have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
        rw [hSe] at this; exact absurd this (Finset.notMem_empty k)
      have hdet0 : P.det = 0 := Matrix.det_eq_zero_of_row_eq_zero m hrow0
      exact hdetP hdet0
    by_contra hne1
    have hS_ne1 : S.card ≠ 1 := hne1
    have hS_ge2 : 2 ≤ S.card := by omega
    -- Subcase A: S.card ≤ R
    by_cases hSleR : S.card ≤ R
    · have hliC := hKC S hSleR
      have hkill : ∀ x : Fin D → ℝ, (∑ j : Fin D, x j * A' j m = 0) →
          ∀ k ∈ S, ∑ j : Fin D, x j * A j k = 0 := by
        intro x hx
        have hsum_q : ∀ q : Fin R, ∑ k : S, (P m k.val * (∑ j : Fin D, x j * A j k.val)) * C q k.val = 0 := by
          intro q
          have hs := hstar x m q
          rw [hx, zero_mul] at hs
          rw [Finset.sum_coe_sort S (fun k => P m k * (∑ j : Fin D, x j * A j k) * C q k)]
          have hfilter : ∑ k : Fin K, P m k * (∑ j : Fin D, x j * A j k) * C q k =
              ∑ k ∈ S, P m k * (∑ j : Fin D, x j * A j k) * C q k := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_).symm
            have : P m k = 0 := by
              by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
            simp [this]
          rw [← hfilter, hs]
        have hvec0 : ∑ k : S, (P m k.val * (∑ j : Fin D, x j * A j k.val)) • (fun q : Fin R => C q k.val) = 0 := by
          ext q
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact hsum_q q
        have hc0 := Fintype.linearIndependent_iff.mp hliC _ hvec0
        intro k hk
        have hPm_ne : P m k ≠ 0 := (Finset.mem_filter.mp hk).2
        exact (mul_eq_zero.mp (hc0 ⟨k, hk⟩)).resolve_left hPm_ne
      -- Since A' · m ≠ 0, every column A · k (k ∈ S) is a scalar multiple of A' · m
      have hA'm_ne : (fun j : Fin D => A' j m) ≠ 0 := by
        have hli1 := hKA' {m} (by simp; omega)
        intro h0
        have := Fintype.linearIndependent_iff.mp hli1 (fun _ => (1 : ℝ)) (by
          ext j; simp [congr_fun h0 j]) ⟨m, Finset.mem_singleton_self m⟩
        norm_num at this
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin D, A' j₀ m ≠ 0 := by
        by_contra h; push Not at h; exact hA'm_ne (funext h)
      let x₀ : Fin D → ℝ := (A' j₀ m)⁻¹ • Pi.single j₀ 1
      have hx₀ : ∑ j : Fin D, x₀ j * A' j m = 1 := by
        simp [x₀, Pi.single_apply, inv_mul_cancel₀ hj₀]
      have hprop : ∀ k ∈ S, ∃ c : ℝ, ∀ j : Fin D, A j k = c * A' j m := by
        intro k hk
        refine ⟨∑ j : Fin D, x₀ j * A j k, fun j => ?_⟩
        let x : Fin D → ℝ := Pi.single j 1 - A' j m • x₀
        have hx : ∑ j' : Fin D, x j' * A' j' m = 0 := by
          simp only [x, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul,
            mul_assoc, ← Finset.mul_sum, hx₀, mul_one]
          simp [Pi.single_apply]
        have hk0 := hkill x hx k hk
        simp only [x, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← Finset.mul_sum] at hk0
        have hsingle : ∑ j' : Fin D, (Pi.single j (1 : ℝ) : Fin D → ℝ) j' * A j' k = A j k := by
          simp [Pi.single_apply]
        linarith
      -- Pick two distinct elements k₁, k₂ ∈ S; their columns are linearly dependent, contradiction!
      obtain ⟨k₁, hk₁, k₂, hk₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨c₁, hc₁⟩ := hprop k₁ hk₁
      obtain ⟨c₂, hc₂⟩ := hprop k₂ hk₂
      have hli2 := hKA {k₁, k₂} (by
        calc ({k₁, k₂} : Finset (Fin K)).card ≤ 2 := Finset.card_le_two
          _ ≤ D := hD)
      have hc₁_ne : c₁ ≠ 0 := by
        intro h0
        have : ∑ k : ({k₁, k₂} : Finset (Fin K)),
            (if k.val = k₁ then (1 : ℝ) else 0) • (fun j : Fin D => A j k.val) = 0 := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [Finset.sum_eq_single ⟨k₁, by simp⟩]
          · simp [hc₁ j, h0]
          · intro k _ hk; simp [Subtype.ext_iff.not.mp hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        have := Fintype.linearIndependent_iff.mp hli2 _ this ⟨k₁, by simp⟩
        norm_num at this
      have hdep : ∑ k : ({k₁, k₂} : Finset (Fin K)),
          (if k.val = k₁ then c₂ else -c₁) • (fun j : Fin D => A j k.val) = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_coe_sort ({k₁, k₂} : Finset (Fin K))
          (fun k => (if k = k₁ then c₂ else -c₁) * A j k)]
        rw [Finset.sum_pair hne12]
        simp [hc₁ j, hc₂ j, hne12.symm]
        ring
      have hzero := Fintype.linearIndependent_iff.mp hli2 _ hdep ⟨k₂, by simp⟩
      have hval : (if k₂ = k₁ then c₂ else -c₁) = 0 := hzero
      simp [hne12.symm] at hval
      exact hc₁_ne hval
    -- Subcase B: R < S.card
    · push Not at hSleR
      let t : ℕ := S.card - R
      have ht_le : t ≤ S.card := Nat.sub_le _ _
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_le
      have hST_card : (S \ T).card = R := by
        rw [Finset.card_sdiff_of_subset hT_sub, hT_card]
        omega
      -- Define V_S and V_T as submodules of (Fin D → ℝ)
      let fA'm : (Fin D → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ j : Fin D, x j * A' j m
          map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] }
      let fAT : (Fin D → ℝ) →ₗ[ℝ] (T → ℝ) :=
        LinearMap.pi fun k : T =>
          { toFun := fun x => ∑ j : Fin D, x j * A j k.val
            map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] }
      let VT : Submodule ℝ (Fin D → ℝ) := LinearMap.ker (LinearMap.prod fA'm fAT)
      let fAS : (Fin D → ℝ) →ₗ[ℝ] (S → ℝ) :=
        LinearMap.pi fun k : S =>
          { toFun := fun x => ∑ j : Fin D, x j * A j k.val
            map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] }
      let VS : Submodule ℝ (Fin D → ℝ) := LinearMap.ker (LinearMap.prod fA'm fAS)
      -- Show VT ≤ VS using Kruskal rank R of C on S \ T
      have hle_sub : VT ≤ VS := by
        intro x hx
        have hxm : ∑ j : Fin D, x j * A' j m = 0 := congr_arg Prod.fst hx
        have hxT : ∀ k ∈ T, ∑ j : Fin D, x j * A j k = 0 := fun k hk =>
          congr_fun (congr_arg Prod.snd hx) ⟨k, hk⟩
        have hliC := hKC (S \ T) (le_of_eq hST_card)
        have hsum_q : ∀ q : Fin R,
            ∑ k : ↥(S \ T), (P m k.val * (∑ j : Fin D, x j * A j k.val)) * C q k.val = 0 := by
          intro q
          have hs := hstar x m q
          rw [hxm, zero_mul] at hs
          rw [Finset.sum_coe_sort (S \ T) (fun k => P m k * (∑ j : Fin D, x j * A j k) * C q k)]
          have hfilter : ∑ k : Fin K, P m k * (∑ j : Fin D, x j * A j k) * C q k =
              ∑ k ∈ S \ T, P m k * (∑ j : Fin D, x j * A j k) * C q k := by
            refine (Finset.sum_subset (Finset.subset_univ (S \ T)) fun k _ hk => ?_).symm
            by_cases hkS : k ∈ S
            · have hkT : k ∈ T := by
                by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨hkS, hnot⟩)
              simp [hxT k hkT]
            · have hPm0 : P m k = 0 := by
                by_contra hne; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
              simp [hPm0]
          rw [← hfilter, hs]
        have hvec0 : ∑ k : ↥(S \ T),
            (P m k.val * (∑ j : Fin D, x j * A j k.val)) • (fun q : Fin R => C q k.val) = 0 := by
          ext q
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact hsum_q q
        have hc0 := Fintype.linearIndependent_iff.mp hliC _ hvec0
        refine Prod.ext hxm (funext fun ⟨k, hkS⟩ => ?_)
        by_cases hkT : k ∈ T
        · exact hxT k hkT
        · have hkST : k ∈ S \ T := Finset.mem_sdiff.mpr ⟨hkS, hkT⟩
          have hPm_ne : P m k ≠ 0 := (Finset.mem_filter.mp hkS).2
          exact (mul_eq_zero.mp (hc0 ⟨k, hkST⟩)).resolve_left hPm_ne
      -- Lower bound: finrank VT ≥ D - (1 + t)
      have hdim_VT : D - (1 + t) ≤ Module.finrank ℝ VT := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.prod fA'm fAT)
        have hdom : Module.finrank ℝ (Fin D → ℝ) = D := by simp
        have hcod : Module.finrank ℝ (ℝ × (T → ℝ)) = 1 + t := by
          simp [Module.finrank_prod, hT_card]
        have hr_le : Module.finrank ℝ (LinearMap.range (LinearMap.prod fA'm fAT)) ≤ 1 + t := by
          calc Module.finrank ℝ (LinearMap.range (LinearMap.prod fA'm fAT))
              ≤ Module.finrank ℝ (ℝ × (T → ℝ)) := Submodule.finrank_le _
            _ = 1 + t := hcod
        change D - (1 + t) ≤ Module.finrank ℝ (LinearMap.ker (LinearMap.prod fA'm fAT))
        omega
      -- Upper bound: finrank VS ≤ D - min S.card D
      obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left S.card D)
      let fAU : (Fin D → ℝ) →ₗ[ℝ] (U → ℝ) :=
        LinearMap.pi fun k : U =>
          { toFun := fun x => ∑ j : Fin D, x j * A j k.val
            map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] }
      have hVS_le_U : VS ≤ LinearMap.ker fAU := fun x hx =>
        funext fun ⟨k, hkU⟩ => congr_fun (congr_arg Prod.snd hx) ⟨k, hU_sub hkU⟩
      have hdim_VS : Module.finrank ℝ VS ≤ D - min S.card D := by
        calc Module.finrank ℝ VS
            ≤ Module.finrank ℝ (LinearMap.ker fAU) := Submodule.finrank_mono hVS_le_U
          _ = D - U.card := finrank_ker_dotCols_eq A hKA U (by rw [hU_card]; exact Nat.min_le_right _ _)
          _ = D - min S.card D := by rw [hU_card]
      have hdim_le : Module.finrank ℝ VT ≤ Module.finrank ℝ VS := Submodule.finrank_mono hle_sub
      have hS_le_K : S.card ≤ K := by
        calc S.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ S
          _ = K := by simp
      omega
  -- Extract the unique nonzero column σ m in each row m of P
  have hex_σ : ∀ m : Fin K, ∃ k : Fin K, P m k ≠ 0 ∧ ∀ k', P m k' ≠ 0 → k' = k := by
    intro m
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hrow_card_one m)
    refine ⟨k, ?_, ?_⟩
    · have : k ∈ Finset.univ.filter (fun k' => P m k' ≠ 0) := by rw [hk]; simp
      exact (Finset.mem_filter.mp this).2
    · intro k' hk'
      have : k' ∈ Finset.univ.filter (fun k'' => P m k'' ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩
      rw [hk] at this
      exact Finset.mem_singleton.mp this
  choose σ hσ_ne hσ_uniq using hex_σ
  have hσ_inj : Function.Injective σ := by
    intro m₁ m₂ hm
    by_contra hne
    -- Rows m₁ and m₂ are both supported only at σ m₁, hence linearly dependent
    have hdet0 : P.det = 0 := by
      have hrow_eq : (fun k => P m₂ k) = (P m₂ (σ m₁) / P m₁ (σ m₁)) • (fun k => P m₁ k) := by
        ext k
        by_cases hk : k = σ m₁
        · subst hk
          simp [div_mul_cancel₀ _ (hσ_ne m₁)]
        · have h1 : P m₁ k = 0 := by by_contra h; exact hk (hσ_uniq m₁ k h)
          have h2 : P m₂ k = 0 := by by_contra h; exact hk (hm ▸ hσ_uniq m₂ k h)
          simp [h1, h2]
      have hlin : ¬ LinearIndependent ℝ (fun m : Fin K => fun k : Fin K => P m k) := by
        intro hli
        have hsum : ∑ m : Fin K,
            (if m = m₂ then (1 : ℝ) else if m = m₁ then -(P m₂ (σ m₁) / P m₁ (σ m₁)) else 0) •
              (fun k : Fin K => P m k) = 0 := by
          ext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hsub : ∑ m : Fin K,
              (if m = m₂ then (1 : ℝ) else if m = m₁ then -(P m₂ (σ m₁) / P m₁ (σ m₁)) else 0) * P m k =
              P m₂ k + (-(P m₂ (σ m₁) / P m₁ (σ m₁))) * P m₁ k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₂)]
            simp only [↓reduceIte, one_mul]
            congr 1
            rw [Finset.sum_eq_single m₁]
            · simp [hne]
            · intro m hm hne1
              have hne2 : m ≠ m₂ := (Finset.mem_erase.mp hm).1
              simp [hne2, hne1]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩) h
          rw [hsub]
          have := congr_fun hrow_eq k
          simp only [Pi.smul_apply, smul_eq_mul] at this
          linarith
        have h0 := Fintype.linearIndependent_iff.mp hli _ hsum m₂
        simp at h0
      have hli : LinearIndependent ℝ (fun m : Fin K => fun k : Fin K => P m k) :=
        Matrix.linearIndependent_rows_of_det_ne_zero (A := P) hdetP
      exact absurd hli hlin
    exact hdetP hdet0
  let σE : Equiv.Perm (Fin K) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  let π : Equiv.Perm (Fin K) := σE.symm
  let β : Fin K → ℝ := fun k => P (π k) k
  have hβ_ne : ∀ k, β k ≠ 0 := fun k => by
    have hσπ : σ (π k) = k := σE.apply_symm_apply k
    simpa [β, hσπ] using hσ_ne (π k)
  -- Step 1: B p k = β k * B' p (π k)
  have hB_rec : ∀ k p, B p k = β k * B' p (π k) := by
    intro k p
    rw [← hB_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single (π k)]
    · simp [β, mul_comm]
    · intro m _ hm
      have hPm0 : P m k = 0 := by
        by_contra hne
        have : k = σ m := hσ_uniq m k hne
        have : σE m = k := this.symm
        exact hm (by rw [← this]; exact (σE.symm_apply_apply m).symm)
      simp [hPm0]
    · intro h; exact absurd (Finset.mem_univ (π k)) h
  -- From hstar at m = π k, β k * (∑ j, x j * A j k) * C q k = (∑ j, x j * A' j (π k)) * C' q (π k)
  have hrank1 : ∀ (k : Fin K) (x : Fin D → ℝ) (q : Fin R),
      β k * (∑ j : Fin D, x j * A j k) * C q k =
      (∑ j : Fin D, x j * A' j (π k)) * C' q (π k) := by
    intro k x q
    have hs := hstar x (π k) q
    rw [Finset.sum_eq_single k] at hs
    · exact hs
    · intro k' _ hk'
      have hPm0 : P (π k) k' = 0 := by
        by_contra hne
        have : k' = σ (π k) := hσ_uniq (π k) k' hne
        have hσπ : σ (π k) = k := σE.apply_symm_apply k
        exact hk' (this.trans hσπ)
      simp [hPm0]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- Recover γ k and α k for each k
  have hex_αγ : ∀ k : Fin K, ∃ a g : ℝ,
      a * β k * g = 1 ∧
      (∀ j, A j k = a * A' j (π k)) ∧
      (∀ q, C q k = g * C' q (π k)) := by
    intro k
    -- Pick x₀ with ∑ j, x₀ j * A j k = 1
    have hAk_ne : (fun j : Fin D => A j k) ≠ 0 := by
      have hli1 := hKA {k} (by simp; omega)
      intro h0
      have := Fintype.linearIndependent_iff.mp hli1 (fun _ => (1 : ℝ)) (by
        ext j; simp [congr_fun h0 j]) ⟨k, Finset.mem_singleton_self k⟩
      norm_num at this
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin D, A j₀ k ≠ 0 := by
      by_contra h; push Not at h; exact hAk_ne (funext h)
    let x₀ : Fin D → ℝ := (A j₀ k)⁻¹ • Pi.single j₀ 1
    have hx₀ : ∑ j : Fin D, x₀ j * A j k = 1 := by
      simp [x₀, Pi.single_apply, inv_mul_cancel₀ hj₀]
    let g : ℝ := (∑ j : Fin D, x₀ j * A' j (π k)) / β k
    have hC_eq : ∀ q : Fin R, C q k = g * C' q (π k) := by
      intro q
      have hr := hrank1 k x₀ q
      rw [hx₀, mul_one] at hr
      dsimp [g]
      field_simp [hβ_ne k]
      linarith
    -- Pick q₀ with C q₀ k ≠ 0
    have hCk_ne : (fun q : Fin R => C q k) ≠ 0 := by
      have hli1 := hKC {k} (by simp; omega)
      intro h0
      have := Fintype.linearIndependent_iff.mp hli1 (fun _ => (1 : ℝ)) (by
        ext q; simp [congr_fun h0 q]) ⟨k, Finset.mem_singleton_self k⟩
      norm_num at this
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Fin R, C q₀ k ≠ 0 := by
      by_contra h; push Not at h; exact hCk_ne (funext h)
    have hg_ne : g ≠ 0 := fun hg0 => hq₀ (by simp [hC_eq q₀, hg0])
    have hC'_ne : C' q₀ (π k) ≠ 0 := fun hc0 => hq₀ (by simp [hC_eq q₀, hc0])
    let a : ℝ := (β k * g)⁻¹
    have hA_eq : ∀ j : Fin D, A j k = a * A' j (π k) := by
      intro j
      have hr := hrank1 k (Pi.single j 1) q₀
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hC_eq q₀] at hr
      have hbg : β k * g * A j k = A' j (π k) := by
        apply mul_right_cancel₀ hC'_ne
        linarith
      dsimp [a]
      field_simp [hβ_ne k, hg_ne]
      linarith
    refine ⟨a, g, ?_, hA_eq, hC_eq⟩
    dsimp [a]
    field_simp [hβ_ne k, hg_ne]
  choose α γ hprod hA_eq hC_eq using hex_αγ
  exact ⟨π, α, β, γ, hprod, hA_eq, hB_rec, hC_eq⟩

/-- Unconditional global identification at order `2K - D` (up to permutation of the `K` groups),
discharging `hKruskal` in `V77PoolingDK.global_id_from_kruskal` with zero axioms. -/
theorem global_id_unconditional {D K : ℕ} (hD : 2 ≤ D) (hDK : D < K)
    (Ω Ω' : Matrix (Fin D) (Fin K) ℝ) (s s' : Fin K → ℝ)
    (hΩ_pos : ∀ j k, 0 < Ω j k) (hΩ'_pos : ∀ j k, 0 < Ω' j k)
    (hs : Function.Injective s) (hs' : Function.Injective s')
    (hKΩ : HasKruskalRank Ω D) (hKΩ' : HasKruskalRank Ω' D)
    (hmom : ∀ p ≤ 2 * K - D, ∀ j : Fin D, moment Ω s p j = moment Ω' s' p j) :
    ∃ π : Equiv.Perm (Fin K),
      (∀ k, s k = s' (π k)) ∧ (∀ j k, Ω j k = Ω' j (π k)) := by
  refine global_id_from_kruskal hD hDK Ω Ω' s s' hΩ_pos hΩ'_pos hs hs' hKΩ hKΩ' hmom ?_
  intro R hKA hKB hKC hKA' hKB' _hKC' _hsum htensor
  exact kruskal_3way_unique_full_rank_B hD hDK Ω Ω'
    (vandermondeRect s K) (vandermondeRect s' K)
    (vandermondeRect s (K + 2 - D)) (vandermondeRect s' (K + 2 - D))
    hKA hKA' hKB hKB' hKC htensor

/-- Unconditional global identification at order `2K - D` for strictly increasing nodes:
exact equality `s = s' ∧ Ω = Ω'`. -/
theorem global_id_ordered_unconditional {D K : ℕ} (hD : 2 ≤ D) (hDK : D < K)
    (Ω Ω' : Matrix (Fin D) (Fin K) ℝ) (s s' : Fin K → ℝ)
    (hΩ_pos : ∀ j k, 0 < Ω j k) (hΩ'_pos : ∀ j k, 0 < Ω' j k)
    (hs : StrictMono s) (hs' : StrictMono s')
    (hKΩ : HasKruskalRank Ω D) (hKΩ' : HasKruskalRank Ω' D)
    (hmom : ∀ p ≤ 2 * K - D, ∀ j : Fin D, moment Ω s p j = moment Ω' s' p j) :
    s = s' ∧ Ω = Ω' := by
  obtain ⟨π, hs_eq, hΩ_eq⟩ := global_id_unconditional hD hDK Ω Ω' s s'
    hΩ_pos hΩ'_pos hs.injective hs'.injective hKΩ hKΩ' hmom
  have hπ_id : ∀ k : Fin K, π k = k := by
    have hmono : StrictMono π := by
      intro a b hab
      by_contra hle
      push Not at hle
      have : s' (π b) ≤ s' (π a) := hs'.monotone hle
      have : s a < s b := hs hab
      linarith [hs_eq a, hs_eq b]
    intro k
    have hle1 : ∀ n : ℕ, (hn : n < K) → n ≤ (π ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt := hmono (show (⟨m, by omega⟩ : Fin K) < ⟨m + 1, hm⟩ by exact Nat.lt_succ_self m)
        have := ih (by omega)
        exact Nat.lt_of_le_of_lt this hlt
    have hle2 : ∀ n : ℕ, (hn : n < K) → (π ⟨n, hn⟩).val ≤ n := by
      intro n hn
      by_contra hgt
      push Not at hgt
      have : ∀ i : ℕ, n ≤ i → (hi : i < K) → i + 1 ≤ (π ⟨i, hi⟩).val := by
        intro i hni hi
        induction i with
        | zero =>
          have : n = 0 := by omega
          subst this; omega
        | succ m ih =>
          by_cases hnm : n = m + 1
          · subst hnm; exact hgt
          · have hlt := hmono (show (⟨m, by omega⟩ : Fin K) < ⟨m + 1, hi⟩ by exact Nat.lt_succ_self m)
            have := ih (by omega) (by omega)
            omega
      have := this (K - 1) (by omega) (by omega)
      have := (π ⟨K - 1, by omega⟩).isLt
      omega
    exact Fin.ext (le_antisymm (hle2 k.val k.isLt) (hle1 k.val k.isLt))
  refine ⟨funext fun k => by rw [hs_eq k, hπ_id k], Matrix.ext fun j k => by rw [hΩ_eq j k, hπ_id k]⟩

/-! ## Part 3: Non-Identification Curve (`D_eff = 1, l = 2K - 2`) & Compact-Class Global Order -/

/-- For a single market (`D = 1`), distinct nodes `s`, and positive weights `w`, the moment
Jacobian at order `2K - 2` is surjective (full row rank `2K - 1`). -/
theorem single_market_jacMap_surjective_pred {K : ℕ} (hK : 1 ≤ K)
    (w : Fin K → ℝ) (s : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hs : Function.Injective s) :
    Function.Surjective (jacMap (Matrix.of fun (_ : Fin 1) k => w k) s (2 * K - 2)) := by
  let J := jacMap (Matrix.of fun (_ : Fin 1) k => w k) s (2 * K - 2)
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : LinearMap.range J < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range J) hlt
  let c : Fin (2 * K - 2 + 1) → ℝ := fun p => φ (fun _ p' => if p' = p then 1 else 0)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hφ_ne
    refine LinearMap.ext fun y => ?_
    have hy : y = ∑ p : Fin (2 * K - 2 + 1), (y 0 p) • (fun _ p' => if p' = p then 1 else 0) := by
      ext j p'
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [Finset.sum_apply]
    rw [hy, map_sum]
    refine Finset.sum_eq_zero fun p _ => by simp [map_smul, c, congr_fun hc0 p]
  let q : Polynomial ℝ := ∑ p : Fin (2 * K - 2 + 1), Polynomial.C (c p) * Polynomial.X ^ p.val
  have hq_deg : q.natDegree ≤ 2 * K - 2 := by
    calc q.natDegree
        ≤ Finset.univ.sup (fun p : Fin (2 * K - 2 + 1) =>
            (Polynomial.C (c p) * Polynomial.X ^ p.val).natDegree) :=
          Polynomial.natDegree_sum_le _ _
      _ ≤ 2 * K - 2 := by
          refine Finset.sup_le fun p _ => ?_
          calc (Polynomial.C (c p) * Polynomial.X ^ p.val).natDegree
              ≤ (Polynomial.C (c p)).natDegree + (Polynomial.X ^ p.val).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + p.val := Nat.add_le_add (by simp) (Polynomial.natDegree_X_pow_le p.val)
            _ ≤ 2 * K - 2 := by omega
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hc_ne
    ext p
    have hp := congr_arg (fun r : Polynomial ℝ => r.coeff p.val) hq0
    simp only [q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow] at hp
    rw [Finset.sum_eq_single p] at hp
    · simpa using hp
    · intro p' _ hp'; simp [Fin.val_ne_of_ne hp'.symm]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hφ_eval : ∀ v : (Fin K → ℝ) × (Fin 1 → Fin K → ℝ),
      ∑ k : Fin K, (v.2 0 k * q.eval (s k) + w k * v.1 k * q.derivative.eval (s k)) = 0 := by
    intro v
    have h0 : φ (J v) = 0 := hφ_ker ⟨v, rfl⟩
    have hJv : J v = ∑ p : Fin (2 * K - 2 + 1), (J v 0 p) • (fun _ p' => if p' = p then 1 else 0) := by
      ext j p'
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [Finset.sum_apply]
    rw [hJv, map_sum] at h0
    have hrew : ∑ k : Fin K, (v.2 0 k * q.eval (s k) + w k * v.1 k * q.derivative.eval (s k)) =
        ∑ p : Fin (2 * K - 2 + 1), J v 0 p * c p := by
      have hq_ev : ∀ x : ℝ, q.eval x = ∑ p : Fin (2 * K - 2 + 1), c p * x ^ p.val := fun x => by
        simp [q, Polynomial.eval_finsetSum]
      have hq_dv : ∀ x : ℝ, q.derivative.eval x =
          ∑ p : Fin (2 * K - 2 + 1), c p * ((p.val : ℝ) * x ^ (p.val - 1)) := fun x => by
        simp only [q, map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_C_mul_X_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hq_ev, hq_dv, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      change ∑ k : Fin K, _ =
        (∑ k : Fin K, (v.2 0 k * s k ^ p.val + w k * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1))) * c p
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    simpa [c, map_smul, smul_eq_mul] using h0
  -- Deduce q(s k) = 0 and q'(s k) = 0 for all k
  have hroot : ∀ k : Fin K, q.eval (s k) = 0 := fun k => by
    have := hφ_eval (0, fun _ k' => if k' = k then 1 else 0)
    simpa using this
  have hdroot : ∀ k : Fin K, q.derivative.eval (s k) = 0 := fun k => by
    have := hφ_eval (fun k' => if k' = k then 1 else 0, 0)
    simp only [Pi.zero_apply, zero_mul, zero_add, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_eq_single k (fun k' _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ k) h)] at this
    simp only [↓reduceIte] at this
    exact (mul_eq_zero.mp this).resolve_left (hw k).ne'
  -- Hence (X - C (s k))^2 ∣ q for all k, so their product of degree 2K divides q
  have hdvd_each : ∀ k : Fin K, (Polynomial.X - Polynomial.C (s k)) ^ 2 ∣ q := by
    intro k
    have h1 : Polynomial.X - Polynomial.C (s k) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr (hroot k)
    obtain ⟨u, hu⟩ := h1
    have h2 : Polynomial.X - Polynomial.C (s k) ∣ u := by
      refine Polynomial.dvd_iff_isRoot.mpr ?_
      have hd := hdroot k
      rw [hu, Polynomial.derivative_mul] at hd
      simp at hd
      exact hd
    obtain ⟨v, hv⟩ := h2
    exact ⟨v, by rw [hu, hv, sq]; ring⟩
  have hprod_dvd : (∏ k : Fin K, (Polynomial.X - Polynomial.C (s k)) ^ 2) ∣ q := by
    refine Finset.prod_dvd_of_coprime ?_ (fun k _ => hdvd_each k)
    intro a _ b _ hne
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (s a)) (Polynomial.X - Polynomial.C (s b)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hs.ne hne)))
    exact hlin.pow
  have hdeg_ge : (∏ k : Fin K, (Polynomial.X - Polynomial.C (s k)) ^ 2).natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_of_dvd hprod_dvd hq_ne
  have hdeg_prod : (∏ k : Fin K, (Polynomial.X - Polynomial.C (s k)) ^ 2).natDegree = 2 * K := by
    rw [Polynomial.natDegree_prod _ _ (fun k _ => pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))]
    have : ∀ k : Fin K, ((Polynomial.X - Polynomial.C (s k)) ^ 2).natDegree = 2 := fun k => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [this]
    simp [mul_comm]
  omega

/-- Single-market moment map of orders `0, …, l`. -/
def singleMomentMap (K l : ℕ) (z : (Fin K → ℝ) × (Fin K → ℝ)) : Fin (l + 1) → ℝ :=
  fun p => ∑ k : Fin K, z.2 k * (z.1 k) ^ p.val

/-- `singleMomentMap K l` has strict Fréchet derivative equal to `jacMap` (restricted to the
single market `0`). -/
lemma singleMomentMap_hasStrictFDerivAt (K l : ℕ) (z : (Fin K → ℝ) × (Fin K → ℝ)) :
    HasStrictFDerivAt (singleMomentMap K l)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v p => jacMap (Matrix.of fun (_ : Fin 1) k => z.2 k) z.1 l
            (v.1, fun _ k => v.2 k) 0 p
          map_add' := fun u v => by
            ext p
            change ∑ k : Fin K, ((u.2 k + v.2 k) * z.1 k ^ p.val +
                z.2 k * (u.1 k + v.1 k) * (p.val : ℝ) * z.1 k ^ (p.val - 1)) =
              (∑ k : Fin K, (u.2 k * z.1 k ^ p.val +
                z.2 k * u.1 k * (p.val : ℝ) * z.1 k ^ (p.val - 1))) +
              (∑ k : Fin K, (v.2 k * z.1 k ^ p.val +
                z.2 k * v.1 k * (p.val : ℝ) * z.1 k ^ (p.val - 1)))
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          map_smul' := fun c v => by
            ext p
            change ∑ k : Fin K, ((c * v.2 k) * z.1 k ^ p.val +
                z.2 k * (c * v.1 k) * (p.val : ℝ) * z.1 k ^ (p.val - 1)) =
              c * ∑ k : Fin K, (v.2 k * z.1 k ^ p.val +
                z.2 k * v.1 k * (p.val : ℝ) * z.1 k ^ (p.val - 1))
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring })
      z := by
  have hcomp : ∀ p : Fin (l + 1),
      HasStrictFDerivAt (fun x : (Fin K → ℝ) × (Fin K → ℝ) => singleMomentMap K l x p)
        (∑ k : Fin K,
          ((z.1 k) ^ p.val • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
              (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ))) +
           (z.2 k * (p.val : ℝ) * (z.1 k) ^ (p.val - 1)) •
             ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
              (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ))))) z := by
    intro p
    have hterm : ∀ k : Fin K,
        HasStrictFDerivAt (fun x : (Fin K → ℝ) × (Fin K → ℝ) => x.2 k * (x.1 k) ^ p.val)
          ((z.1 k) ^ p.val • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
              (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ))) +
           (z.2 k * (p.val : ℝ) * (z.1 k) ^ (p.val - 1)) •
             ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
              (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ)))) z := by
      intro k
      have h1 : HasStrictFDerivAt (fun x : (Fin K → ℝ) × (Fin K → ℝ) => x.2 k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
            (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ))) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
          (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ))).hasStrictFDerivAt
      have h2 : HasStrictFDerivAt (fun x : (Fin K → ℝ) × (Fin K → ℝ) => x.1 k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
            (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ))) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).comp
          (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ))).hasStrictFDerivAt
      have hpow := h2.pow p.val
      have hmul := h1.mul hpow
      convert hmul using 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, nsmul_eq_mul]
      ring
    exact HasStrictFDerivAt.fun_sum fun k _ => hterm k
  have hpi := (hasStrictFDerivAt_pi (𝕜 := ℝ) (φ := fun p x => singleMomentMap K l x p)).mpr hcomp
  convert hpi using 1
  refine ContinuousLinearMap.ext fun v => funext fun p => ?_
  simp only [ContinuousLinearMap.pi_apply, _root_.sum_apply,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    jacMap, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Non-identification via the Inverse Function Theorem: if a `C¹` map `f : E → F` between
finite-dimensional real normed spaces has surjective strict derivative at `x₀` and
`finrank F < finrank E`, then every neighborhood of `x₀` contains a point `x₁ ≠ x₀` with
`f x₁ = f x₀`. -/
lemma exists_ne_same_fiber_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀)
    (hsurj : Function.Surjective f')
    (hdim : Module.finrank ℝ F + 1 = Module.finrank ℝ E)
    {U : Set E} (hU : U ∈ nhds x₀) :
    ∃ x₁ ∈ U, x₁ ≠ x₀ ∧ f x₁ = f x₀ := by
  -- Kernel has dimension 1
  have hker_dim : Module.finrank ℝ (LinearMap.ker f'.toLinearMap) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f'.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    omega
  have hker_nt : Nontrivial (LinearMap.ker f'.toLinearMap) :=
    Module.nontrivial_of_finrank_pos (by rw [hker_dim]; exact Nat.one_pos)
  obtain ⟨⟨v₀, hv₀_ker⟩, hv₀_ne_sub⟩ := exists_ne (0 : LinearMap.ker f'.toLinearMap)
  have hv₀_ne : v₀ ≠ 0 := fun h => hv₀_ne_sub (Subtype.ext h)
  -- Pick a continuous linear functional lam : E →L[ℝ] ℝ with lam v₀ = 1
  obtain ⟨lam, hlam_v₀⟩ : ∃ lam : E →L[ℝ] ℝ, lam v₀ = 1 := by
    have hli : LinearIndependent ℝ (fun _ : Unit => v₀) := by
      rw [Fintype.linearIndependent_iff]; intro g hg u
      have := congr_arg norm (by simpa using hg : g () • v₀ = 0)
      rw [norm_smul, norm_zero] at this
      exact norm_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (norm_ne_zero_iff.mpr hv₀_ne))
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range fun _ : Unit => v₀)
    have hv₀_mem : v₀ ∈ S := Submodule.subset_span ⟨(), rfl⟩
    let φS : S →ₗ[ℝ] ℝ :=
      { toFun := fun x => (Module.Basis.span hli).repr x ()
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    have hφS_v₀ : φS ⟨v₀, hv₀_mem⟩ = 1 := by
      dsimp [φS]
      rw [Module.Basis.span_repr_eq_single hli ()]
      simp
    obtain ⟨φ, hφ_ext⟩ := LinearMap.exists_extend φS
    refine ⟨φ.toContinuousLinearMap, ?_⟩
    have := LinearMap.ext_iff.mp hφ_ext ⟨v₀, hv₀_mem⟩
    simpa [hφS_v₀] using this
  -- Define G(x) = (lam x, f x) : E → ℝ × F
  let G : E → ℝ × F := fun x => (lam x, f x)
  let G' : E →L[ℝ] ℝ × F := lam.prod f'
  have hG : HasStrictFDerivAt G G' x₀ := lam.hasStrictFDerivAt.prodMk hf
  -- Show G' is bijective: surjective + equal finite dimensions ⇒ bijective
  have hsurjG : Function.Surjective G' := by
    intro ⟨t, y⟩
    obtain ⟨u, hu⟩ := hsurj y
    refine ⟨u + (t - lam u) • v₀, ?_⟩
    ext
    · simp [G', hlam_v₀]
    · have hv0 : f' v₀ = 0 := hv₀_ker
      simp [G', hu, hv0]
  have hG'_bij : Function.Bijective G' := by
    have hinj : Function.Injective G' := by
      change Function.Injective G'.toLinearMap
      rw [← LinearMap.ker_eq_bot]
      have hrn := LinearMap.finrank_range_add_finrank_ker G'.toLinearMap
      have htop : LinearMap.range G'.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurjG
      rw [htop, finrank_top] at hrn
      have hcod : Module.finrank ℝ (ℝ × F) = Module.finrank ℝ E := by
        simp [Module.finrank_prod]
        omega
      exact Submodule.finrank_eq_zero.mp (by omega)
    exact ⟨hinj, hsurjG⟩
  -- Apply the inverse function theorem
  let e : E ≃L[ℝ] ℝ × F := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective G'.toLinearMap hG'_bij)
  have hG_e : HasStrictFDerivAt G (e : E →L[ℝ] ℝ × F) x₀ := hG
  let φ := hG_e.toOpenPartialHomeomorph G
  have hx₀_src : x₀ ∈ φ.source := hG_e.mem_toOpenPartialHomeomorph_source
  have hG0_tgt : G x₀ ∈ φ.target := φ.map_source hx₀_src
  have hpre : φ.symm ⁻¹' U ∈ nhds (G x₀) := by
    have hcont : ContinuousAt φ.symm (G x₀) := φ.symm.continuousAt hG0_tgt
    have hleft : φ.symm (G x₀) = x₀ := φ.left_inv hx₀_src
    exact hcont.preimage_mem_nhds (by rwa [hleft])
  have htgt_nhds : φ.target ∈ nhds (G x₀) := φ.open_target.mem_nhds hG0_tgt
  have hboth : φ.target ∩ φ.symm ⁻¹' U ∈ nhds (G x₀) := Filter.inter_mem htgt_nhds hpre
  rw [Metric.mem_nhds_iff] at hboth
  obtain ⟨δ, hδ, hball⟩ := hboth
  let y₁ : ℝ × F := (lam x₀ + δ / 2, f x₀)
  have hy₁_mem : y₁ ∈ Metric.ball (G x₀) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [y₁, G, Real.dist_eq, add_sub_cancel_left, dist_self]
    rw [abs_of_pos (half_pos hδ)]
    exact max_lt (by linarith) hδ
  have ⟨hy₁_tgt, hy₁_U⟩ := hball hy₁_mem
  have hφ_eq : ∀ x, φ x = G x := fun x => HasStrictFDerivAt.toOpenPartialHomeomorph_coe hG_e ▸ rfl
  refine ⟨φ.symm y₁, hy₁_U, ?_, ?_⟩
  · intro heq
    have h1 := congr_arg G heq
    rw [← hφ_eq (φ.symm y₁), φ.right_inv hy₁_tgt] at h1
    have hfst := congr_arg Prod.fst h1
    simp only [y₁, G] at hfst
    linarith
  · have h1 := φ.right_inv hy₁_tgt
    rw [hφ_eq] at h1
    exact congr_arg Prod.snd h1

/-- Non-identification at order `2K - 2` for a single market (`D_eff = 1`): near every strictly
increasing positive configuration `(s, w)` with nodes in `(-1, 1)`, there exists a distinct
strictly increasing positive configuration `(s', w')` with nodes in `(-1, 1)` sharing all moments
of orders `0, …, 2K - 2`. -/
theorem single_market_nonid_curve {K : ℕ} (hK : 1 ≤ K)
    (s w : Fin K → ℝ)
    (hs_mono : StrictMono s)
    (hs_mem : ∀ k, s k ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ k, 0 < w k) :
    ∃ (s' w' : Fin K → ℝ),
      (s', w') ≠ (s, w) ∧
      StrictMono s' ∧
      (∀ k, s' k ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ k, 0 < w' k) ∧
      ∀ p ≤ 2 * K - 2,
        ∑ k : Fin K, w' k * (s' k) ^ p = ∑ k : Fin K, w k * (s k) ^ p := by
  let f := singleMomentMap K (2 * K - 2)
  have hf := singleMomentMap_hasStrictFDerivAt K (2 * K - 2) (s, w)
  have hsurj : Function.Surjective
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v p => jacMap (Matrix.of fun (_ : Fin 1) k => w k) s (2 * K - 2)
             (v.1, fun _ k => v.2 k) 0 p
           map_add' := fun u v => by
             ext p
             change ∑ k : Fin K, ((u.2 k + v.2 k) * s k ^ p.val +
                 w k * (u.1 k + v.1 k) * (p.val : ℝ) * s k ^ (p.val - 1)) =
               (∑ k : Fin K, (u.2 k * s k ^ p.val +
                 w k * u.1 k * (p.val : ℝ) * s k ^ (p.val - 1))) +
               (∑ k : Fin K, (v.2 k * s k ^ p.val +
                 w k * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1)))
             rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun k _ => by ring
           map_smul' := fun c v => by
             ext p
             change ∑ k : Fin K, ((c * v.2 k) * s k ^ p.val +
                 w k * (c * v.1 k) * (p.val : ℝ) * s k ^ (p.val - 1)) =
               c * ∑ k : Fin K, (v.2 k * s k ^ p.val +
                 w k * v.1 k * (p.val : ℝ) * s k ^ (p.val - 1))
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun k _ => by ring } :
          ((Fin K → ℝ) × (Fin K → ℝ)) →ₗ[ℝ] (Fin (2 * K - 2 + 1) → ℝ))) := by
    intro y
    obtain ⟨⟨δs, δΩ⟩, h⟩ := single_market_jacMap_surjective_pred hK w s hw_pos hs_mono.injective (fun _ => y)
    refine ⟨(δs, fun k => δΩ 0 k), ?_⟩
    ext p
    exact congr_fun (congr_fun h 0) p
  -- Open neighborhood of (s, w) preserving StrictMono, (-1, 1), and positivity
  let U : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    {z | StrictMono z.1 ∧ (∀ k, z.1 k ∈ Set.Ioo (-1 : ℝ) 1) ∧ (∀ k, 0 < z.2 k)}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : (Fin K → ℝ) × (Fin K → ℝ) | StrictMono z.1} := by
      have : {z : (Fin K → ℝ) × (Fin K → ℝ) | StrictMono z.1} =
          ⋂ (i : Fin K) (j : Fin K) (_ : i < j), {z | z.1 i < z.1 j} := by
        ext z; simp [StrictMono]
      rw [this]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst)
    have h2 : IsOpen {z : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, z.1 k ∈ Set.Ioo (-1 : ℝ) 1} := by
      have : {z : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, z.1 k ∈ Set.Ioo (-1 : ℝ) 1} =
          ⋂ k : Fin K, {z | -1 < z.1 k ∧ z.1 k < 1} := by
        ext z; simp [Set.mem_Ioo]
      rw [this]
      refine isOpen_iInter_of_finite fun k =>
        (isOpen_lt continuous_const ((continuous_apply k).comp continuous_fst)).inter
        (isOpen_lt ((continuous_apply k).comp continuous_fst) continuous_const)
    have h3 : IsOpen {z : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, 0 < z.2 k} := by
      have : {z : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, 0 < z.2 k} =
          ⋂ k : Fin K, {z | 0 < z.2 k} := by
        ext z; simp
      rw [this]
      refine isOpen_iInter_of_finite fun k =>
        isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd)
    exact h1.inter (h2.inter h3)
  have hU_mem : U ∈ nhds (s, w) := hU_open.mem_nhds ⟨hs_mono, hs_mem, hw_pos⟩
  have hdim : Module.finrank ℝ (Fin (2 * K - 2 + 1) → ℝ) + 1 =
      Module.finrank ℝ ((Fin K → ℝ) × (Fin K → ℝ)) := by
    simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_fin]
    omega
  obtain ⟨⟨s', w'⟩, hmem, hne, hmom⟩ :=
    exists_ne_same_fiber_of_surjective hf hsurj hdim hU_mem
  refine ⟨s', w', hne, hmem.1, hmem.2.1, hmem.2.2, fun p hp => ?_⟩
  exact congr_fun hmom ⟨p, by omega⟩

/-- Non-identification at order `2K - 2` for proportional markets (`Ω j k = α j * w k`,
`α j > 0`): carries the single-market curve to all `D` markets. -/
theorem proportional_nonid_curve {D K : ℕ} (hD : 0 < D) (hK : 1 ≤ K)
    (α : Fin D → ℝ) (hα : ∀ j, 0 < α j)
    (s w : Fin K → ℝ)
    (hs_mono : StrictMono s)
    (hs_mem : ∀ k, s k ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ k, 0 < w k) :
    ∃ (s' : Fin K → ℝ) (Ω' : Matrix (Fin D) (Fin K) ℝ),
      (s', Ω') ≠ (s, Matrix.of fun j k => α j * w k) ∧
      StrictMono s' ∧
      (∀ k, s' k ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ j k, 0 < Ω' j k) ∧
      ∀ p ≤ 2 * K - 2, ∀ j : Fin D,
        moment Ω' s' p j = moment (Matrix.of fun j k => α j * w k) s p j := by
  obtain ⟨s', w', hne, hs'_mono, hs'_mem, hw'_pos, hmom⟩ :=
    single_market_nonid_curve hK s w hs_mono hs_mem hw_pos
  let Ω' : Matrix (Fin D) (Fin K) ℝ := Matrix.of fun j k => α j * w' k
  refine ⟨s', Ω', ?_, hs'_mono, hs'_mem, fun j k => mul_pos (hα j) (hw'_pos k), ?_⟩
  · intro heq
    apply hne
    have hs_eq : s' = s := congr_arg Prod.fst heq
    have hΩ_eq : Ω' = Matrix.of fun j k => α j * w k := congr_arg Prod.snd heq
    have hw_eq : w' = w := by
      ext k
      have h0 := congr_fun (congr_fun hΩ_eq ⟨0, hD⟩) k
      exact mul_left_cancel₀ (hα ⟨0, hD⟩).ne' (by simpa [Ω'] using h0)
    exact Prod.ext hs_eq hw_eq
  · intro p hp j
    unfold moment
    simp only [Ω', Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [hmom p hp]

/-- Compact-class global order equality for `D = K - 1` (`K = D + 1`, `D ≥ 2`): on any compact
class `Q` of strictly ordered configurations with positive weights, Kruskal rank `D` on `Ω`,
and nonempty interior, `lStar K D = 2 * K - D` globally identifies `Q` (and for `D = K - 1`,
`lStar K D = K + 1`). -/
theorem global_order_upper_eq_lStar_of_pred {D : ℕ} (hD : 2 ≤ D)
    (Q : Set ((Fin (D + 1) → ℝ) × Matrix (Fin D) (Fin (D + 1)) ℝ))
    (hQ_ord : ∀ z ∈ Q, StrictMono z.1)
    (hQ_pos : ∀ z ∈ Q, ∀ j k, 0 < z.2 j k)
    (hQ_K : ∀ z ∈ Q, HasKruskalRank z.2 D) :
    ∀ z ∈ Q, ∀ z' ∈ Q,
      (∀ p ≤ lStar (D + 1) D, ∀ j : Fin D, moment z.2 z.1 p j = moment z'.2 z'.1 p j) →
      z = z' := by
  have ⟨hl1, hl2⟩ := lStar_eq_global_of_pred hD
  intro z hz z' hz' hmom
  have hmom' : ∀ p ≤ 2 * (D + 1) - D, ∀ j : Fin D, moment z.2 z.1 p j = moment z'.2 z'.1 p j := by
    intro p hp j
    exact hmom p (by omega) j
  obtain ⟨hs_eq, hΩ_eq⟩ := global_id_ordered_unconditional hD (Nat.lt_succ_self D)
    z.2 z'.2 z.1 z'.1 (hQ_pos z hz) (hQ_pos z' hz')
    (hQ_ord z hz) (hQ_ord z' hz') (hQ_K z hz) (hQ_K z' hz') hmom'
  exact Prod.ext hs_eq hΩ_eq

end V77PoolingDKFull
