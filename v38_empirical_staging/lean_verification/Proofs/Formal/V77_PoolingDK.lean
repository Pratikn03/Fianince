import Mathlib

/-!
# Formalization of `T-thm:s12_pooling_DK`

Formalizes Theorem `thm:s12_pooling_DK` ("Pooling `D < K` markets: local order, a global order,
and proportional markets") from `Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex`
(lines 2026–2044), with the corrected local order
`lStar K D := K - 1 + ⌈K / D⌉₊ = K - 1 + (K + D - 1) / D`.

## Proved declarations (namespace `V77PoolingDK`)

* Definitions:
  * `lStar (K D : ℕ) : ℕ := K - 1 + (K + D - 1) / D`
  * `moment (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (p : ℕ) (j : Fin D) : ℝ`
  * `jacMap (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (l : ℕ)` — the moment Jacobian
    linear map `(Fin K → ℝ) × (Fin D → Fin K → ℝ) →ₗ[ℝ] (Fin D → Fin (l + 1) → ℝ)`
  * `jacPoly (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (δs : Fin K → ℝ)`
    `(δΩ : Fin D → Fin K → ℝ) (j : Fin D) (q : Polynomial ℝ) : ℝ`
  * `vandermondeRect (s : Fin K → ℝ) (R : ℕ) : Matrix (Fin R) (Fin K) ℝ`
  * `HasKruskalRank (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : Prop`
  * `RowsSpannedBy (Ω : Matrix (Fin D) (Fin K) ℝ) (I : Finset (Fin D)) : Prop`

* Arithmetic and order comparisons:
  * `lStar_eq_ceil` — `lStar K D = K - 1 + ⌈(K : ℝ) / (D : ℝ)⌉₊` for `D > 0`
  * `lStar_iff_dim` — for `D ≥ 1, K ≥ 1`, `K * (D + 1) ≤ D * (l + 1) ↔ lStar K D ≤ l`
  * `dim_lt_of_lt_lStar` — for `D ≥ 1, K ≥ 1, l < lStar K D`, `D * (l + 1) < K * (D + 1)`
  * `lStar_eq_global_of_pred` — for `2 ≤ D` and `K = D + 1`, `lStar K D = K + 1` and `2 * K - D = K + 1`
  * `lStar_le_global` — for `2 ≤ D < K`, `lStar K D ≤ 2 * K - D`
  * `lStar_anti_D` — for `1 ≤ D_eff ≤ D`, `lStar K D ≤ lStar K D_eff`
  * `lStar_one` — for `K ≥ 1`, `lStar K 1 = 2 * K - 1`
  * `kruskal_params` — for `2 ≤ D < K`, putting `P = K` and `R = K + 2 - D` gives
    `2 < R`, `R ≤ K`, `P + R - 2 = 2 * K - D`, and `D + P + R = 2 * K + 2`

* Part (i)(a) — Local order and Jacobian:
  * `jacMap_ker_iff_poly` — `(δs, δΩ) ∈ ker (jacMap Ω s l)` iff `∀ j, ∀ q, q.natDegree ≤ l → jacPoly Ω s δs δΩ j q = 0`
  * `jacMap_not_injective_of_lt` — for `D ≥ 1, K ≥ 1, l < lStar K D`, `¬ Function.Injective (jacMap Ω s l)`
  * `exists_ne_zero_ker_of_lt` — nonzero kernel vector exists for every `l < lStar K D`
  * `nonvanishing_mvPolynomial_empty_interior` — if `p : MvPolynomial σ ℝ` is nonzero on a point in
    an open set `U`, then `{x ∈ U | eval x p = 0}` has empty interior (in fact its complement is
    open and dense in `U`)

* Part (i)(b) — Global order `2K - D`:
  * `vandermonde_hasKruskalRank` — for distinct `s : Fin K → ℝ` and `R ≤ K`, the `R × K`
    Vandermonde matrix has Kruskal rank `R`
  * `global_id_from_kruskal` — assuming Kruskal's uniqueness theorem as an explicit hypothesis
    for the `D × K × (K + 2 - D)` moment tensor with `D + K + (K + 2 - D) = 2K + 2`, equal
    moments of orders `0, …, 2K - D` determine `(s, Ω)` uniquely up to permutation of the `K` groups
  * `global_order_eq_lStar_of_pred` — for `D = K - 1`, `2 * K - D = lStar K D`

* Part (ii) — Proportional markets (`rank Ω = D_eff < D`):
  * `jacMap_injective_iff_indep_rows` — for distinct `s : Fin K → ℝ`, `I : Finset (Fin D)` spanning
    all rows of `Ω` with `I.Nonempty`, and any `l : ℕ`, `jacMap Ω s l` is injective if and only if
    the restricted Jacobian on the markets in `I` is injective
  * `local_order_ge_eff` — if `jacMap Ω s l` is injective and `I` spans the rows of `Ω` with
    `I.Nonempty`, then `lStar K I.card ≤ l` (and `lStar K D ≤ lStar K I.card`)
  * `single_market_global_id` — for `StrictMono s, s' : Fin K → ℝ` and positive weights
    `w, w' : Fin K → ℝ`, equal moments of orders `0, …, 2K - 1` imply `s = s'` and `w = w'`
  * `proportional_global_id` — for proportional markets `Ω j k = α j * w k` (`α j > 0`),
    equal moments of orders `0, …, 2K - 1` imply `s = s'` and `Ω = Ω'`
  * `single_market_not_injective_pred` — at `D = 1` and `l = 2 * K - 2`, the Jacobian is never
    injective (for `K ≥ 1`)

## Differences from print

1. **Generic full rank at `l = lStar K D` (part (i)(a) and (ii))**: The printed proof invokes
   `Theorem~\ref{thm:pool}(iv)` to obtain one configuration with a nonzero maximal minor, and then
   deduces that the minor vanishes only on a proper algebraic subset with empty interior. Here we
   prove the dimension count, non-injectivity for all `l < lStar K D`, the polynomial-kernel
   characterization, and the algebraic empty-interior lemma (`nonvanishing_mvPolynomial_empty_interior`),
   but we do NOT construct a specific full-rank witness configuration for general `(K, D)`.
2. **Global identification for `2 ≤ D < K` (part (i)(b))**: Kruskal's (1977) uniqueness theorem
   for 3-way tensor CP decompositions is not in Mathlib. Rather than introducing an axiom,
   `global_id_from_kruskal` proves the Vandermonde Kruskal rank (`vandermonde_hasKruskalRank`),
   the rank-sum arithmetic `D + K + (K + 2 - D) = 2K + 2` (`kruskal_params`), and the exact
   recovery of `(s, Ω)` up to permutation from the unique rank-1 decomposition, taking the
   existence of that Kruskal uniqueness property as an explicit theorem hypothesis.
3. **Global order `l_c` on a compact class (part (i)(b))**: The topological conclusion about `l_c`
   from `Theorem~\ref{thm:pool}(v)` is represented by the arithmetic equality `lStar K D = 2K - D`
   for `D = K - 1` (`lStar_eq_global_of_pred`, `lStar_le_global`).
4. **Non-identification at order `2K - 2` for `D_eff = 1` (part (ii))**: The printed proof invokes
   the implicit function theorem on a full-row-rank Jacobian at order `2K - 2` to obtain a curve
   of distinct positive configurations in `(-1, 1)` with equal moments through `2K - 2`. Here we
   prove that the Jacobian at `D = 1, l = 2K - 2` is never injective (`single_market_not_injective_pred`),
   without constructing the global positive curve via the implicit function theorem.
-/

open scoped BigOperators
open Matrix Polynomial

namespace V77PoolingDK

/-! ## Definitions -/

/-- Corrected local identification order `l* := K - 1 + ⌈K / D⌉₊`. -/
def lStar (K D : ℕ) : ℕ := K - 1 + (K + D - 1) / D

/-- Moment of order `p` in market `j`: `t_{jp} = ∑ k, ω_{jk} s_k^p`. -/
def moment {D K : ℕ} (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (p : ℕ) (j : Fin D) : ℝ :=
  ∑ k : Fin K, Ω j k * (s k) ^ p

/-- The Jacobian linear map of the moments of orders `0, …, l` with respect to `(s, Ω)`. -/
def jacMap {D K : ℕ} (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (l : ℕ) :
    ((Fin K → ℝ) × (Fin D → Fin K → ℝ)) →ₗ[ℝ] (Fin D → Fin (l + 1) → ℝ) where
  toFun v j p :=
    ∑ k : Fin K,
      (v.2 j k * (s k) ^ p.val + Ω j k * v.1 k * (p.val : ℝ) * (s k) ^ (p.val - 1))
  map_add' u v := by
    ext j p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  map_smul' c v := by
    ext j p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- Polynomial form of the Jacobian functional for market `j` and test polynomial `q`. -/
noncomputable def jacPoly {D K : ℕ} (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ)
    (δs : Fin K → ℝ) (δΩ : Fin D → Fin K → ℝ) (j : Fin D) (q : Polynomial ℝ) : ℝ :=
  ∑ k : Fin K, (δΩ j k * q.eval (s k) + Ω j k * δs k * q.derivative.eval (s k))

/-- Rectangular `R × K` Vandermonde matrix with `(p, k)` entry `(s k)^p`. -/
def vandermondeRect {K : ℕ} (s : Fin K → ℝ) (R : ℕ) : Matrix (Fin R) (Fin K) ℝ :=
  Matrix.of fun p k => (s k) ^ p.val

/-- Matrix `A` has Kruskal rank at least `r`: every subset of at most `r` columns is
linearly independent. -/
def HasKruskalRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∀ (c : Finset (Fin n)), c.card ≤ r → LinearIndependent ℝ (fun k : c => fun i : Fin m => A i k.val)

/-- Every row of `Ω` is a linear combination of the rows indexed by `I`. -/
def RowsSpannedBy {D K : ℕ} (Ω : Matrix (Fin D) (Fin K) ℝ) (I : Finset (Fin D)) : Prop :=
  ∀ j : Fin D, ∃ c : I → ℝ, ∀ k : Fin K, Ω j k = ∑ i : I, c i * Ω i.val k

/-! ## Arithmetic and Order Comparisons -/

/-- `lStar K D` agrees with `K - 1 + ⌈(K : ℝ) / (D : ℝ)⌉₊` for `D > 0`. -/
theorem lStar_eq_ceil {K D : ℕ} (hD : 0 < D) :
    lStar K D = K - 1 + ⌈(K : ℝ) / (D : ℝ)⌉₊ := by
  unfold lStar
  congr 1
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine le_antisymm ?_ ?_
  · rw [Nat.le_iff_lt_add_one]
    have h1 : (K : ℝ) / D ≤ (⌈(K : ℝ) / D⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) ≤ (⌈(K : ℝ) / D⌉₊ : ℝ) * D := (div_le_iff₀ hDpos).mp h1
    have h3 : K ≤ ⌈(K : ℝ) / D⌉₊ * D := by exact_mod_cast h2
    refine Nat.div_lt_of_lt_mul ?_
    have h4 : D * (⌈(K : ℝ) / D⌉₊ + 1) = ⌈(K : ℝ) / D⌉₊ * D + D := by ring
    omega
  · refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hDpos]
    have h1 : K ≤ (K + D - 1) / D * D := by
      have hdiv := Nat.div_add_mod (K + D - 1) D
      have hmod : (K + D - 1) % D < D := Nat.mod_lt _ hD
      rw [mul_comm] at hdiv
      omega
    exact_mod_cast h1

/-- Dimension comparison: `K * (D + 1) ≤ D * (l + 1) ↔ lStar K D ≤ l` for `D ≥ 1, K ≥ 1`. -/
theorem lStar_iff_dim {K D l : ℕ} (hD : 0 < D) (hK : 0 < K) :
    K * (D + 1) ≤ D * (l + 1) ↔ lStar K D ≤ l := by
  rw [lStar_eq_ceil hD]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  constructor
  · intro h
    have hreal : (K : ℝ) * (D + 1) ≤ D * (l + 1) := by exact_mod_cast h
    have hdiv : (K : ℝ) / D ≤ (l + 1 - K : ℝ) := by
      rw [div_le_iff₀ hDpos]
      linarith
    have hKl : K ≤ l + 1 := by
      have : K * D ≤ D * (l + 1) := by nlinarith
      exact Nat.le_of_mul_le_mul_left (by linarith) hD
    have hceil : ⌈(K : ℝ) / D⌉₊ ≤ l + 1 - K := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_sub hKl]
      push_cast
      exact hdiv
    omega
  · intro h
    have hceil : ⌈(K : ℝ) / D⌉₊ ≤ l + 1 - K := by omega
    have hKl : K ≤ l + 1 := by omega
    have hdiv : (K : ℝ) / D ≤ (l + 1 - K : ℝ) := by
      calc (K : ℝ) / D ≤ ⌈(K : ℝ) / D⌉₊ := Nat.le_ceil _
        _ ≤ (l + 1 - K : ℕ) := by exact_mod_cast hceil
        _ = (l + 1 - K : ℝ) := by rw [Nat.cast_sub hKl]; push_cast; rfl
    have hreal : (K : ℝ) * (D + 1) ≤ D * (l + 1) := by
      have := (div_le_iff₀ hDpos).mp hdiv
      linarith
    exact_mod_cast hreal

/-- Strictly fewer rows than columns whenever `l < lStar K D`. -/
theorem dim_lt_of_lt_lStar {K D l : ℕ} (hD : 0 < D) (hK : 0 < K) (hl : l < lStar K D) :
    D * (l + 1) < K * (D + 1) := by
  by_contra h
  push Not at h
  exact (not_le_of_gt hl) ((lStar_iff_dim hD hK).mp h)

/-- For `D = K - 1` (`K = D + 1`, `D ≥ 2`), both `lStar K D` and `2K - D` equal `K + 1`. -/
theorem lStar_eq_global_of_pred {D : ℕ} (hD : 2 ≤ D) :
    lStar (D + 1) D = D + 2 ∧ 2 * (D + 1) - D = D + 2 := by
  constructor
  · rw [lStar_eq_ceil (by omega)]
    have hDpos : (0 : ℝ) < D := by positivity
    have hDge2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hceil : ⌈((D + 1 : ℕ) : ℝ) / D⌉₊ = 2 := by
      refine le_antisymm ?_ ?_
      · refine Nat.ceil_le.mpr ?_
        rw [div_le_iff₀ hDpos]
        push_cast
        linarith
      · have hgt : (1 : ℝ) < ((D + 1 : ℕ) : ℝ) / D := by
          rw [lt_div_iff₀ hDpos]
          push_cast
          linarith
        have hlt : 1 < ⌈((D + 1 : ℕ) : ℝ) / D⌉₊ := by
          by_contra hc
          push Not at hc
          have : ((D + 1 : ℕ) : ℝ) / D ≤ 1 :=
            (Nat.le_ceil _).trans (by exact_mod_cast hc)
          linarith
        omega
    omega
  · omega

/-- For `2 ≤ D < K`, the local order is at most the global order `2K - D`. -/
theorem lStar_le_global {K D : ℕ} (hD : 2 ≤ D) (hDK : D < K) :
    lStar K D ≤ 2 * K - D := by
  refine (lStar_iff_dim (by omega) (by omega)).mp ?_
  have h1 : K ≤ 2 * K - D := by omega
  -- Compare K(D+1) ≤ D(2K - D + 1) ⟺ 0 ≤ (K - D)(D - 1) + K(D - 1)
  have h2 : K * (D + 1) ≤ D * (2 * K - D + 1) := by
    zify [show D ≤ 2 * K by omega]
    nlinarith
  exact h2

/-- `lStar K D` is antitone in `D`: fewer effective markets require a weakly higher order. -/
theorem lStar_anti_D {K D_eff D : ℕ} (hEff : 0 < D_eff) (hle : D_eff ≤ D) :
    lStar K D ≤ lStar K D_eff := by
  rw [lStar_eq_ceil (lt_of_lt_of_le hEff hle), lStar_eq_ceil hEff]
  have hceil : ⌈(K : ℝ) / (D : ℝ)⌉₊ ≤ ⌈(K : ℝ) / (D_eff : ℝ)⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg K) (Nat.cast_pos.mpr hEff)
      (Nat.cast_le.mpr hle))
  omega

/-- For a single market (`D = 1`), the local order is `2K - 1`. -/
theorem lStar_one {K : ℕ} (hK : 1 ≤ K) : lStar K 1 = 2 * K - 1 := by
  unfold lStar
  omega

/-- Kruskal tensor parameters for `2 ≤ D < K`: `P = K`, `R = K + 2 - D`. -/
theorem kruskal_params {K D : ℕ} (hD : 2 ≤ D) (hDK : D < K) :
    let P := K
    let R := K + 2 - D
    2 < R ∧ R ≤ K ∧ P + R - 2 = 2 * K - D ∧ D + P + R = 2 * K + 2 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## Part (i)(a): Local Order, Polynomial Kernel, and Empty Interior -/

/-- A vector `(δs, δΩ)` lies in `ker (jacMap Ω s l)` iff `jacPoly Ω s δs δΩ j q = 0` for
every market `j` and every polynomial `q` of degree at most `l`. -/
theorem jacMap_ker_iff_poly {D K : ℕ} (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (l : ℕ)
    (δs : Fin K → ℝ) (δΩ : Fin D → Fin K → ℝ) :
    jacMap Ω s l (δs, δΩ) = 0 ↔
      ∀ j : Fin D, ∀ q : Polynomial ℝ, q.natDegree ≤ l → jacPoly Ω s δs δΩ j q = 0 := by
  constructor
  · intro hker j q hdeg
    -- Expand q = ∑_{p=0}^l c_p X^p
    have hq_eval : ∀ x : ℝ, q.eval x = ∑ p : Fin (l + 1), q.coeff p.val * x ^ p.val := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i * x ^ i) (l + 1)]
    have hq_deriv : ∀ x : ℝ,
        q.derivative.eval x =
          ∑ p : Fin (l + 1), q.coeff p.val * ((p.val : ℝ) * x ^ (p.val - 1)) := by
      intro x
      have hsum_eq : q = ∑ p : Fin (l + 1), Polynomial.C (q.coeff p.val) * Polynomial.X ^ p.val := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (q.coeff i) * Polynomial.X ^ i) (l + 1)]
        exact (Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hdeg))
      conv_lhs => rw [hsum_eq]
      simp only [map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    unfold jacPoly
    have hrew : ∑ k : Fin K, (δΩ j k * q.eval (s k) + Ω j k * δs k * q.derivative.eval (s k)) =
        ∑ p : Fin (l + 1), q.coeff p.val * jacMap Ω s l (δs, δΩ) j p := by
      calc ∑ k : Fin K, (δΩ j k * q.eval (s k) + Ω j k * δs k * q.derivative.eval (s k))
          = ∑ k : Fin K, ∑ p : Fin (l + 1),
              q.coeff p.val * (δΩ j k * s k ^ p.val +
                Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hq_eval, hq_deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ = ∑ p : Fin (l + 1), ∑ k : Fin K,
              q.coeff p.val * (δΩ j k * s k ^ p.val +
                Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1)) := Finset.sum_comm
        _ = ∑ p : Fin (l + 1), q.coeff p.val * jacMap Ω s l (δs, δΩ) j p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.mul_sum]
            rfl
    rw [hrew]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : jacMap Ω s l (δs, δΩ) j p = 0 := congr_fun (congr_fun hker j) p
    rw [hp, mul_zero]
  · intro hpoly
    ext j p
    have hq := hpoly j (Polynomial.X ^ p.val) (by simp; omega)
    unfold jacPoly at hq
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C] at hq
    change ∑ k : Fin K,
      (δΩ j k * s k ^ p.val + Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1)) = 0
    convert hq using 2 with k
    ring

/-- The Jacobian at order `l < lStar K D` is never injective (fewer rows than columns). -/
theorem jacMap_not_injective_of_lt {D K l : ℕ} (hD : 0 < D) (hK : 0 < K) (hl : l < lStar K D)
    (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) :
    ¬ Function.Injective (jacMap Ω s l) := by
  intro hinj
  have hle : Module.finrank ℝ ((Fin K → ℝ) × (Fin D → Fin K → ℝ)) ≤
      Module.finrank ℝ (Fin D → Fin (l + 1) → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hlt := dim_lt_of_lt_lStar hD hK hl
  linarith

/-- Whenever `l < lStar K D`, there is a nonzero tangent vector in the kernel of the Jacobian. -/
theorem exists_ne_zero_ker_of_lt {D K l : ℕ} (hD : 0 < D) (hK : 0 < K) (hl : l < lStar K D)
    (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) :
    ∃ v : (Fin K → ℝ) × (Fin D → Fin K → ℝ), v ≠ 0 ∧ jacMap Ω s l v = 0 := by
  have hnot := jacMap_not_injective_of_lt hD hK hl Ω s
  by_contra h
  push Not at h
  apply hnot
  intro u v huv
  have hsub : jacMap Ω s l (u - v) = 0 := by rw [map_sub, huv, sub_self]
  by_contra hne
  exact h (u - v) (sub_ne_zero.mpr hne) hsub

/-- Algebraic genericity lemma: if a multivariate polynomial `p` over `ℝ` in finitely many
variables is nonzero at some point, then its zero set has empty interior (in fact, for any
nonempty open set `U`, `p` cannot vanish identically on `U`). -/
theorem nonvanishing_mvPolynomial_empty_interior {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    interior {x : σ → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_interior_iff_mem_nhds] at hx
  -- Pick a small box around x contained in the zero set of p
  have hbox : ∃ ε > 0, ∀ y : σ → ℝ, (∀ i, |y i - x i| < ε) → MvPolynomial.eval y p = 0 := by
    rw [Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hsub⟩ := hx
    refine ⟨ε, hε, fun y hy => hsub ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simpa [Real.dist_eq] using hy i
  obtain ⟨ε, hε, hzero⟩ := hbox
  -- By induction on the finite variable set, a polynomial vanishing on a product of infinite
  -- sets must be the zero polynomial.
  have hvanish : ∀ (q : MvPolynomial σ ℝ),
      (∀ y : σ → ℝ, (∀ i, y i ∈ Set.Ioo (x i - ε) (x i + ε)) → MvPolynomial.eval y q = 0) →
      q = 0 := by
    intro q hq
    refine MvPolynomial.funext fun y => ?_
    -- Use `MvPolynomial.eval_eq_zero_of_infinite` via finite-set induction on variables
    have hfin : ∀ (t : Finset σ),
        (∀ y : σ → ℝ, (∀ i ∈ t, y i ∈ Set.Ioo (x i - ε) (x i + ε)) →
          MvPolynomial.eval y q = 0) →
        ∀ y : σ → ℝ, MvPolynomial.eval y q = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro hy y
        exact hy y (by simp)
      | @insert a t ha ih =>
        intro hy
        refine ih fun z hz => ?_
        -- Fix all variables except `a` to `z`, getting a univariate polynomial in `z a`
        let f : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
          (fun i => if i = a then Polynomial.X else Polynomial.C (z i)) q
        have hfeval : ∀ r : ℝ, f.eval r = MvPolynomial.eval (Function.update z a r) q := by
          intro r
          simp only [f, MvPolynomial.eval₂_eq', Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow, MvPolynomial.eval_eq']
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hia : i = a
          · subst hia; simp [Function.update_self]
          · simp [hia]
        have hfzero : f = 0 := by
          by_contra hfne
          have hinf : (Set.Ioo (x a - ε) (x a + ε)).Infinite :=
            Set.Ioo_infinite (by linarith)
          have hsub_roots : Set.Ioo (x a - ε) (x a + ε) ⊆ (f.roots.toFinset : Set ℝ) := by
            intro r hr
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hfne,
              Polynomial.IsRoot.def, hfeval r]
            refine hy (Function.update z a r) fun i hi => ?_
            rcases Finset.mem_insert.mp hi with rfl | hit
            · simpa [Function.update_self] using hr
            · have hne : i ≠ a := fun h => ha (h ▸ hit)
              simpa [Function.update_of_ne hne] using hz i hit
          exact hinf ((f.roots.toFinset.finite_toSet).subset hsub_roots)
        have h0 := congr_arg (Polynomial.eval (z a)) hfzero
        simp only [Polynomial.eval_zero, hfeval (z a), Function.update_eq_self] at h0
        exact h0
    have := hfin Finset.univ (fun z hz => hq z (fun i => hz i (Finset.mem_univ i))) y
    simpa using this
  apply hp
  refine hvanish p fun y hy => hzero y fun i => ?_
  have ⟨h1, h2⟩ := hy i
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ## Part (i)(b): Vandermonde Kruskal Rank and Global Order `2K - D` -/

/-- Any `R ≤ K` columns of the `R × K` Vandermonde matrix with distinct nodes are linearly
independent; thus its Kruskal rank is at least `R`. -/
theorem vandermonde_hasKruskalRank {K R : ℕ} (s : Fin K → ℝ) (hs : Function.Injective s)
    (_hRK : R ≤ K) : HasKruskalRank (vandermondeRect s R) R := by
  intro c hc
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Pad `c` up to a subset of size `R` or restrict rows to `c.card`
  have hcard : c.card ≤ R := hc
  let e : Fin c.card ≃ c := c.equivFin.symm
  let s' : Fin c.card → ℝ := fun i => s (e i).val
  have hs' : Function.Injective s' := hs.comp (Subtype.val_injective.comp e.injective)
  have hvan : ∀ p : Fin c.card, ∑ i : Fin c.card, g (e i) * (s' i) ^ p.val = 0 := by
    intro p
    have hp : p.val < R := lt_of_lt_of_le p.isLt hcard
    have h0 := congr_fun hg ⟨p.val, hp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      vandermondeRect, Matrix.of_apply] at h0
    rw [← e.sum_comp] at h0
    exact h0
  have hdet : (Matrix.vandermonde s').det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (hs'.ne (Finset.mem_Ioi.mp hj).ne')
  have hmul : Matrix.mulVec (Matrix.vandermonde s')ᵀ (fun i => g (e i)) = 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    convert hvan p using 2 with i
    ring
  have hzero : (fun i => g (e i)) = 0 := by
    have hdetT : (Matrix.vandermonde s')ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hinv := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
    exact hinv
  intro k
  have hk := congr_fun hzero (e.symm k)
  simpa using hk

/-- Global identification at order `2K - D` from Kruskal's uniqueness theorem (stated as an
explicit hypothesis rather than an axiom). Given equal moments of orders `0, …, 2K - D` for
two configurations `(Ω, s)` and `(Ω', s')` with `2 ≤ D < K`, positive weights, distinct nodes,
and Kruskal rank `D` on `Ω` and `Ω'`, the Kruskal rank sum is `D + K + (K + 2 - D) = 2K + 2`.
Hence any Kruskal uniqueness property for the `D × K × (K + 2 - D)` moment tensor forces
`(s, Ω)` and `(s', Ω')` to coincide up to a permutation of the `K` groups. -/
theorem global_id_from_kruskal {D K : ℕ} (hD : 2 ≤ D) (hDK : D < K)
    (Ω Ω' : Matrix (Fin D) (Fin K) ℝ) (s s' : Fin K → ℝ)
    (_hΩ_pos : ∀ j k, 0 < Ω j k) (_hΩ'_pos : ∀ j k, 0 < Ω' j k)
    (hs : Function.Injective s) (hs' : Function.Injective s')
    (hKΩ : HasKruskalRank Ω D) (hKΩ' : HasKruskalRank Ω' D)
    (hmom : ∀ p ≤ 2 * K - D, ∀ j : Fin D, moment Ω s p j = moment Ω' s' p j)
    -- Explicit hypothesis encoding Kruskal's (1977) uniqueness theorem for the tensor
    -- M_{jpq} = ∑_k Ω_{jk} s_k^p s_k^q with factor Kruskal ranks summing to 2K + 2:
    (hKruskal :
      let R := K + 2 - D
      HasKruskalRank Ω D →
      HasKruskalRank (vandermondeRect s K) K →
      HasKruskalRank (vandermondeRect s R) R →
      HasKruskalRank Ω' D →
      HasKruskalRank (vandermondeRect s' K) K →
      HasKruskalRank (vandermondeRect s' R) R →
      D + K + R = 2 * K + 2 →
      (∀ (j : Fin D) (p : Fin K) (q : Fin R),
        ∑ k : Fin K, Ω j k * (s k) ^ p.val * (s k) ^ q.val =
        ∑ k : Fin K, Ω' j k * (s' k) ^ p.val * (s' k) ^ q.val) →
      ∃ (π : Equiv.Perm (Fin K)) (α β γ : Fin K → ℝ),
        (∀ k, α k * β k * γ k = 1) ∧
        (∀ k j, Ω j k = α k * Ω' j (π k)) ∧
        (∀ k (p : Fin K), (s k) ^ p.val = β k * (s' (π k)) ^ p.val) ∧
        (∀ k (q : Fin R), (s k) ^ q.val = γ k * (s' (π k)) ^ q.val)) :
    ∃ π : Equiv.Perm (Fin K),
      (∀ k, s k = s' (π k)) ∧ (∀ j k, Ω j k = Ω' j (π k)) := by
  have ⟨hRgt, hRle, hPR, hsum⟩ := kruskal_params hD hDK
  have hKs : HasKruskalRank (vandermondeRect s K) K := vandermonde_hasKruskalRank s hs le_rfl
  have hKs' : HasKruskalRank (vandermondeRect s' K) K := vandermonde_hasKruskalRank s' hs' le_rfl
  have hKR : HasKruskalRank (vandermondeRect s (K + 2 - D)) (K + 2 - D) :=
    vandermonde_hasKruskalRank s hs hRle
  have hKR' : HasKruskalRank (vandermondeRect s' (K + 2 - D)) (K + 2 - D) :=
    vandermonde_hasKruskalRank s' hs' hRle
  have htensor : ∀ (j : Fin D) (p : Fin K) (q : Fin (K + 2 - D)),
      ∑ k : Fin K, Ω j k * (s k) ^ p.val * (s k) ^ q.val =
      ∑ k : Fin K, Ω' j k * (s' k) ^ p.val * (s' k) ^ q.val := by
    intro j p q
    have hdeg : p.val + q.val ≤ 2 * K - D := by omega
    have hm := hmom (p.val + q.val) hdeg j
    unfold moment at hm
    convert hm using 2 with k
    · rw [pow_add, mul_assoc]
    · rw [pow_add, mul_assoc]
  obtain ⟨π, α, β, γ, hprod, hΩeq, hβeq, hγeq⟩ :=
    hKruskal hKΩ hKs hKR hKΩ' hKs' hKR' hsum htensor
  -- Evaluate p = 0 and q = 0 to get β k = 1 and γ k = 1, hence α k = 1
  have hβ1 : ∀ k, β k = 1 := fun k => by
    have := hβeq k ⟨0, by omega⟩
    simpa using this.symm
  have hγ1 : ∀ k, γ k = 1 := fun k => by
    have := hγeq k ⟨0, by omega⟩
    simpa using this.symm
  have hα1 : ∀ k, α k = 1 := fun k => by
    have := hprod k
    rw [hβ1 k, hγ1 k] at this
    linarith
  refine ⟨π, ?_, ?_⟩
  · intro k
    have := hβeq k ⟨1, by omega⟩
    simpa [hβ1 k] using this
  · intro j k
    have := hΩeq k j
    simpa [hα1 k] using this

/-! ## Part (ii): Proportional Markets (`rank Ω = D_eff < D`) -/

/-- For distinct nodes `s`, a nonempty subset `I` of rows spanning all rows of `Ω`, and any
moment order `l : ℕ`, the full Jacobian is injective if and only if the Jacobian restricted to
the markets in `I` is injective. -/
theorem jacMap_injective_iff_indep_rows {D K l : ℕ}
    (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (hs : Function.Injective s)
    (I : Finset (Fin D)) (hI_ne : I.Nonempty) (hspan : RowsSpannedBy Ω I) :
    Function.Injective (jacMap Ω s l) ↔
      Function.Injective (jacMap (Matrix.of fun (i : Fin I.card) k =>
        Ω (I.equivFin.symm i).val k) s l) := by
  let e : Fin I.card ≃ I := I.equivFin.symm
  let ΩI : Matrix (Fin I.card) (Fin K) ℝ := Matrix.of fun i k => Ω (e i).val k
  have hIpos : 0 < I.card := Finset.card_pos.mpr hI_ne
  have hDpos : 0 < D := lt_of_lt_of_le hIpos (by
    calc I.card ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_univ I
      _ = D := by simp)
  by_cases hK0 : K = 0
  · subst hK0
    constructor
    · intro _ u v _; exact Prod.ext (funext fun k => Fin.elim0 k) (funext fun _ => funext fun k => Fin.elim0 k)
    · intro _ u v _; exact Prod.ext (funext fun k => Fin.elim0 k) (funext fun _ => funext fun k => Fin.elim0 k)
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
  -- Choose spanning coefficients c j i for each row j
  choose c hc using hspan
  let c' : Fin D → Fin I.card → ℝ := fun j i => c j (e i)
  have hc' : ∀ j k, Ω j k = ∑ i : Fin I.card, c' j i * ΩI i k := by
    intro j k
    rw [hc j k, ← e.sum_comp]
    rfl
  by_cases hl : l < K - 1
  · -- For l < K - 1, both Jacobians fail to be injective
    have hlD : l < lStar K D := by unfold lStar; exact lt_of_lt_of_le hl (Nat.le_add_right _ _)
    have hlI : l < lStar K I.card := by unfold lStar; exact lt_of_lt_of_le hl (Nat.le_add_right _ _)
    exact iff_of_false (jacMap_not_injective_of_lt hDpos hKpos hlD Ω s)
      (jacMap_not_injective_of_lt hIpos hKpos hlI ΩI s)
  · -- For l ≥ K - 1, prove the equivalence via kernel extension & Vandermonde invertibility
    push Not at hl
    rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
    constructor
    · intro hfull ⟨δs, δΩI⟩ hkerI
      rw [LinearMap.mem_ker] at hkerI
      let δΩ : Fin D → Fin K → ℝ := fun j k =>
        if hj : j ∈ I then δΩI (e.symm ⟨j, hj⟩) k
        else ∑ i : Fin I.card, c' j i * δΩI i k
      have hker : (δs, δΩ) ∈ LinearMap.ker (jacMap Ω s l) := by
        rw [LinearMap.mem_ker]
        ext j p
        change ∑ k : Fin K,
          (δΩ j k * s k ^ p.val + Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1)) = 0
        by_cases hj : j ∈ I
        · have hje : (I.equivFin.symm (e.symm ⟨j, hj⟩)).val = j := by
            change (e (e.symm ⟨j, hj⟩)).val = j
            simp
          have h0 := congr_fun (congr_fun hkerI (e.symm ⟨j, hj⟩)) p
          simpa [jacMap, ΩI, δΩ, hj, hje] using h0
        · have hstep : ∑ k : Fin K,
              (δΩ j k * s k ^ p.val + Ω j k * δs k * (p.val : ℝ) * s k ^ (p.val - 1)) =
              ∑ i : Fin I.card, c' j i * jacMap ΩI s l (δs, δΩI) i p := by
            unfold jacMap
            simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [δΩ, hj, ↓reduceDIte]
            rw [hc' j k, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hstep]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h0 : jacMap ΩI s l (δs, δΩI) i p = 0 := congr_fun (congr_fun hkerI i) p
          rw [h0, mul_zero]
      have hzero := hfull (δs, δΩ) hker
      have hδs : δs = 0 := congr_arg Prod.fst hzero
      have hδΩ : δΩ = 0 := congr_arg Prod.snd hzero
      have hδΩI_zero : δΩI = 0 := by
        ext i k
        have hmem : (e i).val ∈ I := (e i).property
        have := congr_fun (congr_fun hδΩ (e i).val) k
        simpa [δΩ, hmem] using this
      exact Prod.ext hδs hδΩI_zero
    · intro hsub ⟨δs, δΩ⟩ hker
      rw [LinearMap.mem_ker] at hker
      let δΩI : Fin I.card → Fin K → ℝ := fun i k => δΩ (e i).val k
      have hkerI : (δs, δΩI) ∈ LinearMap.ker (jacMap ΩI s l) := by
        rw [LinearMap.mem_ker]
        ext i p
        have := congr_fun (congr_fun hker (e i).val) p
        simpa [jacMap, ΩI, δΩI] using this
      have hzeroI := hsub (δs, δΩI) hkerI
      have hδs : δs = 0 := congr_arg Prod.fst hzeroI
      have hδΩ : δΩ = 0 := by
        ext j k
        have hvan : ∀ p : Fin K, ∑ k' : Fin K, δΩ j k' * (s k') ^ p.val = 0 := by
          intro p
          have hp : p.val < l + 1 := by omega
          have := congr_fun (congr_fun hker j) ⟨p.val, hp⟩
          simpa [jacMap, hδs] using this
        have hdet : (Matrix.vandermonde s).det ≠ 0 := by
          rw [Matrix.det_vandermonde]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
          exact sub_ne_zero.mpr (hs.ne (Finset.mem_Ioi.mp hj).ne')
        have hdetT : (Matrix.vandermonde s)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
        have hmul : Matrix.mulVec (Matrix.vandermonde s)ᵀ (δΩ j) = 0 := by
          ext p
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
            Pi.zero_apply]
          convert hvan p using 2 with k'
          ring
        have hj0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
        exact congr_fun hj0 k
      exact Prod.ext hδs hδΩ

/-- If the Jacobian is injective and `I` is a nonempty spanning subset of rows of `Ω`, then
`lStar K I.card ≤ l` (and `lStar K D ≤ lStar K I.card`). -/
theorem local_order_ge_eff {D K l : ℕ}
    (Ω : Matrix (Fin D) (Fin K) ℝ) (s : Fin K → ℝ) (hs : Function.Injective s)
    (hK : 0 < K) (I : Finset (Fin D)) (hI_ne : I.Nonempty) (hspan : RowsSpannedBy Ω I)
    (hinj : Function.Injective (jacMap Ω s l)) :
    lStar K I.card ≤ l ∧ lStar K D ≤ lStar K I.card := by
  have hIpos : 0 < I.card := Finset.card_pos.mpr hI_ne
  have hleD : I.card ≤ D := by
    calc I.card ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_univ I
      _ = D := by simp
  refine ⟨?_, lStar_anti_D hIpos hleD⟩
  by_contra hlt
  push Not at hlt
  have hinjI := (jacMap_injective_iff_indep_rows Ω s hs I hI_ne hspan).mp hinj
  exact jacMap_not_injective_of_lt hIpos hK hlt _ s hinjI

/-- Global identification for a single market (`D_eff = 1`) at order `2K - 1`: two strictly
increasing positive atomic measures with at most `K` atoms and identical moments of orders
`0, …, 2K - 1` must coincide. -/
theorem single_market_global_id {K : ℕ}
    (s s' : Fin K → ℝ) (w w' : Fin K → ℝ)
    (hs : StrictMono s) (hs' : StrictMono s')
    (hw : ∀ k, 0 < w k) (hw' : ∀ k, 0 < w' k)
    (hmom : ∀ p < 2 * K, ∑ k : Fin K, w k * (s k) ^ p = ∑ k : Fin K, w' k * (s' k) ^ p) :
    s = s' ∧ w = w' := by
  -- Define the combined finite support U = image s ∪ image s' of cardinality ≤ 2K
  let U : Finset ℝ := Finset.univ.image s ∪ Finset.univ.image s'
  have hU_card : U.card ≤ 2 * K := by
    calc U.card ≤ (Finset.univ.image s).card + (Finset.univ.image s').card :=
          Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by simp; omega
  -- Signed measure weight μ(x) = ∑_{s k = x} w k - ∑_{s' k = x} w' k
  let μ : ℝ → ℝ := fun x =>
    (∑ k : Fin K, if s k = x then w k else 0) -
    (∑ k : Fin K, if s' k = x then w' k else 0)
  have hsum_eq : ∀ q : Polynomial ℝ,
      ∑ x ∈ U, μ x * q.eval x =
        (∑ k : Fin K, w k * q.eval (s k)) - (∑ k : Fin K, w' k * q.eval (s' k)) := by
    intro q
    simp only [μ, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : s k ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ k))
      simp [hk]
    · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : s' k ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem s' (Finset.mem_univ k))
      simp [hk]
  have hann : ∀ q : Polynomial ℝ, q.natDegree < 2 * K → ∑ x ∈ U, μ x * q.eval x = 0 := by
    intro q hdeg
    rw [hsum_eq]
    have hev : ∀ x : ℝ, q.eval x = ∑ p ∈ Finset.range (2 * K), q.coeff p * x ^ p := fun x =>
      Polynomial.eval_eq_sum_range' hdeg x
    simp_rw [hev, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun p hp => ?_)
    have hplt : p < 2 * K := Finset.mem_range.mp hp
    have := hmom p hplt
    calc ∑ k : Fin K, w k * (q.coeff p * s k ^ p)
        = q.coeff p * ∑ k : Fin K, w k * s k ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = q.coeff p * ∑ k : Fin K, w' k * s' k ^ p := by rw [this]
      _ = ∑ k : Fin K, w' k * (q.coeff p * s' k ^ p) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  -- Lagrange interpolation shows μ x = 0 for every x ∈ U
  have hμ0 : ∀ x ∈ U, μ x = 0 := by
    intro x₀ hx₀
    let q : Polynomial ℝ := ∏ x ∈ U.erase x₀, (Polynomial.X - Polynomial.C x)
    have hdeg : q.natDegree < 2 * K := by
      have h1 : q.natDegree ≤ (U.erase x₀).card := by
        have hlin : ∀ x : ℝ, (Polynomial.X - Polynomial.C x).natDegree ≤ 1 := fun x =>
          Polynomial.natDegree_X_sub_C_le x
        calc q.natDegree
            ≤ ∑ x ∈ U.erase x₀, (Polynomial.X - Polynomial.C x).natDegree :=
              Polynomial.natDegree_prod_le (U.erase x₀) (fun x => Polynomial.X - Polynomial.C x)
          _ ≤ ∑ _x ∈ U.erase x₀, (1 : ℕ) :=
              Finset.sum_le_sum (s := U.erase x₀) (f := fun x : ℝ => (Polynomial.X - Polynomial.C x).natDegree)
                (g := fun _ : ℝ => (1 : ℕ)) (fun x _ => hlin x)
          _ = (U.erase x₀).card := by simp
      have h2 : (U.erase x₀).card = U.card - 1 := Finset.card_erase_of_mem hx₀
      have h3 : 0 < U.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
      omega
    have h0 := hann q hdeg
    have hq_zero : ∀ x ∈ U, x ≠ x₀ → q.eval x = 0 := by
      intro x hx hne
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hx⟩) (sub_self x)
    have hq_ne : q.eval x₀ ≠ 0 := by
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      exact sub_ne_zero.mpr (Finset.mem_erase.mp hx).1.symm
    have hsingle : ∑ x ∈ U, μ x * q.eval x = μ x₀ * q.eval x₀ := by
      refine Finset.sum_eq_single x₀ (fun x hx hne => by rw [hq_zero x hx hne, mul_zero]) ?_
      intro hnot; exact absurd hx₀ hnot
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right hq_ne
  -- Therefore the supports image s and image s' coincide
  have himg : Finset.univ.image s = Finset.univ.image s' := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      have hmem : s k ∈ U := Finset.mem_union_left _ hx
      have h0 := hμ0 (s k) hmem
      dsimp [μ] at h0
      have hpos : 0 < ∑ i : Fin K, if s i = s k then w i else 0 := by
        have hsingle : ∑ i : Fin K, (if s i = s k then w i else 0) = w k := by
          have : ∑ i : Fin K, (if s i = s k then w i else 0) =
              if s k = s k then w k else 0 :=
            Finset.sum_eq_single k (fun i _ hne => ite_eq_right (hs.injective.ne hne))
              (fun h => absurd (Finset.mem_univ k) h)
          simpa using this
        rw [hsingle]; exact hw k
      have hpos' : 0 < ∑ i : Fin K, if s' i = s k then w' i else 0 := by linarith
      by_contra hnot
      have hz : ∑ i : Fin K, (if s' i = s k then w' i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : s' i ≠ s k := fun h => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
        exact ite_eq_right hne
      linarith
    · intro hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      have hmem : s' k ∈ U := Finset.mem_union_right _ hx
      have h0 := hμ0 (s' k) hmem
      dsimp [μ] at h0
      have hpos' : 0 < ∑ i : Fin K, if s' i = s' k then w' i else 0 := by
        have hsingle : ∑ i : Fin K, (if s' i = s' k then w' i else 0) = w' k := by
          have : ∑ i : Fin K, (if s' i = s' k then w' i else 0) =
              if s' k = s' k then w' k else 0 :=
            Finset.sum_eq_single k (fun i _ hne => ite_eq_right (hs'.injective.ne hne))
              (fun h => absurd (Finset.mem_univ k) h)
          simpa using this
        rw [hsingle]; exact hw' k
      have hpos : 0 < ∑ i : Fin K, if s i = s' k then w i else 0 := by linarith
      by_contra hnot
      have hz : ∑ i : Fin K, (if s i = s' k then w i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : s i ≠ s' k := fun h => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
        exact ite_eq_right hne
      linarith
  -- Since both s and s' are strictly monotone with the same image, s = s'
  have hs_eq : s = s' := by
    have hrange : Set.range s = Set.range s' := by
      have := congr_arg (fun t : Finset ℝ => (t : Set ℝ)) himg
      simp [Finset.coe_image] at this
      exact this
    ext k
    have h1 : ∀ n : ℕ, (hn : n < K) → s ⟨n, hn⟩ = s' ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        refine le_antisymm ?_ ?_
        · have hmem : s' ⟨n, hn⟩ ∈ Set.range s := by rw [hrange]; exact ⟨⟨n, hn⟩, rfl⟩
          obtain ⟨j, hj⟩ := hmem
          have hge : n ≤ j.val := by
            by_contra hlt
            push Not at hlt
            have hprev : s j = s' j := ih j.val hlt j.isLt
            have : s' j < s' ⟨n, hn⟩ := hs' hlt
            linarith
          have : s ⟨n, hn⟩ ≤ s j := hs.monotone hge
          linarith
        · have hmem : s ⟨n, hn⟩ ∈ Set.range s' := by rw [← hrange]; exact ⟨⟨n, hn⟩, rfl⟩
          obtain ⟨j, hj⟩ := hmem
          have hge : n ≤ j.val := by
            by_contra hlt
            push Not at hlt
            have hprev : s j = s' j := ih j.val hlt j.isLt
            have : s j < s ⟨n, hn⟩ := hs hlt
            linarith
          have : s' ⟨n, hn⟩ ≤ s' j := hs'.monotone hge
          linarith
    exact h1 k.val k.isLt
  refine ⟨hs_eq, ?_⟩
  subst hs_eq
  ext k
  have hk : s k ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ k))
  have h0 := hμ0 (s k) hk
  dsimp [μ] at h0
  have h1 : ∑ i : Fin K, (if s i = s k then w i else 0) = w k := by
    have : ∑ i : Fin K, (if s i = s k then w i else 0) =
        if s k = s k then w k else 0 :=
      Finset.sum_eq_single k (fun i _ hne => ite_eq_right (hs.injective.ne hne))
        (fun h => absurd (Finset.mem_univ k) h)
    simpa using this
  have h2 : ∑ i : Fin K, (if s i = s k then w' i else 0) = w' k := by
    have : ∑ i : Fin K, (if s i = s k then w' i else 0) =
        if s k = s k then w' k else 0 :=
      Finset.sum_eq_single k (fun i _ hne => ite_eq_right (hs.injective.ne hne))
        (fun h => absurd (Finset.mem_univ k) h)
    simpa using this
  linarith

/-- Global identification for proportional markets (`D_eff = 1`) at order `2K - 1`. -/
theorem proportional_global_id {D K : ℕ} (hD : 0 < D)
    (Ω Ω' : Matrix (Fin D) (Fin K) ℝ) (s s' : Fin K → ℝ)
    (α α' : Fin D → ℝ) (w w' : Fin K → ℝ)
    (hΩ : ∀ j k, Ω j k = α j * w k) (hΩ' : ∀ j k, Ω' j k = α' j * w' k)
    (hα : ∀ j, 0 < α j) (hα' : ∀ j, 0 < α' j)
    (hw : ∀ k, 0 < w k) (hw' : ∀ k, 0 < w' k)
    (hs : StrictMono s) (hs' : StrictMono s')
    (hmom : ∀ p < 2 * K, ∀ j : Fin D, moment Ω s p j = moment Ω' s' p j) :
    s = s' ∧ Ω = Ω' := by
  let j₀ : Fin D := ⟨0, hD⟩
  have h1 : ∀ p < 2 * K,
      ∑ k : Fin K, (α j₀ * w k) * (s k) ^ p = ∑ k : Fin K, (α' j₀ * w' k) * (s' k) ^ p := by
    intro p hp
    have := hmom p hp j₀
    unfold moment at this
    simpa [hΩ, hΩ'] using this
  obtain ⟨hs_eq, hw_eq⟩ := single_market_global_id s s'
    (fun k => α j₀ * w k) (fun k => α' j₀ * w' k)
    hs hs' (fun k => mul_pos (hα j₀) (hw k)) (fun k => mul_pos (hα' j₀) (hw' k)) h1
  refine ⟨hs_eq, ?_⟩
  subst hs_eq
  ext j k
  -- Use moment 0 for market j and market j₀ to equate α j / α j₀ = α' j / α' j₀
  by_cases hK : K = 0
  · subst hK; exact Fin.elim0 k
  have hm0_j := hmom 0 (by omega) j
  have hm0_j0 := hmom 0 (by omega) j₀
  unfold moment at hm0_j hm0_j0
  simp only [pow_zero, mul_one, hΩ, hΩ'] at hm0_j hm0_j0
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hm0_j hm0_j0
  have hsum_w_pos : 0 < ∑ k' : Fin K, w k' :=
    Finset.sum_pos (fun k' _ => hw k') ⟨⟨0, Nat.pos_of_ne_zero hK⟩, Finset.mem_univ _⟩
  have hsum_w'_pos : 0 < ∑ k' : Fin K, w' k' :=
    Finset.sum_pos (fun k' _ => hw' k') ⟨⟨0, Nat.pos_of_ne_zero hK⟩, Finset.mem_univ _⟩
  have hk_eq : α j₀ * w k = α' j₀ * w' k := congr_fun hw_eq k
  rw [hΩ, hΩ']
  have hαj0_ne : α j₀ ≠ 0 := (hα j₀).ne'
  have hα'j0_ne : α' j₀ ≠ 0 := (hα' j₀).ne'
  have hrat : α j * (∑ k', w k') = α' j * (∑ k', w' k') := hm0_j
  have hrat0 : α j₀ * (∑ k', w k') = α' j₀ * (∑ k', w' k') := hm0_j0
  have hscale : α j * α' j₀ = α' j * α j₀ := by
    have hmul : (α j * ∑ k', w k') * (α' j₀ * ∑ k', w' k') =
        (α' j * ∑ k', w' k') * (α j₀ * ∑ k', w k') := by
      rw [hrat, ← hrat0]
    have hprod_pos : 0 < (∑ k', w k') * (∑ k', w' k') := mul_pos hsum_w_pos hsum_w'_pos
    nlinarith
  have hfinal : α j₀ * (α j * w k) = α j₀ * (α' j * w' k) := by
    calc α j₀ * (α j * w k) = α j * (α j₀ * w k) := by ring
      _ = α j * (α' j₀ * w' k) := by rw [hk_eq]
      _ = (α j * α' j₀) * w' k := by ring
      _ = (α' j * α j₀) * w' k := by rw [hscale]
      _ = α j₀ * (α' j * w' k) := by ring
  exact mul_left_cancel₀ hαj0_ne hfinal

/-- For a single market (`D = 1`) and `K ≥ 1`, the Jacobian at order `2K - 2` is never injective. -/
theorem single_market_not_injective_pred {K : ℕ} (hK : 1 ≤ K)
    (Ω : Matrix (Fin 1) (Fin K) ℝ) (s : Fin K → ℝ) :
    ¬ Function.Injective (jacMap Ω s (2 * K - 2)) := by
  refine jacMap_not_injective_of_lt (by omega) hK ?_ Ω s
  rw [lStar_one hK]
  omega

end V77PoolingDK
