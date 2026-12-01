import PublicationRevision39c

/-!
# Revision 39e: the δ pair, the τ pair, and the Theorem 5.4(iv) grid pair

Instances of `passive_class_whittle_order` (Revision 39c):

* Supplement `prop:passive`(i): a single group against the symmetric pair at
  spacing `δ` with the same total weight: `I = Θ(δ⁴)`.
* Supplement `prop:passive`(ii): the moment-matched two-group `τ` pair at
  spacing `Δη`: `I = Θ(τ²(Δη)⁶)` at fixed `τ`.
* Theorem 5.4(iv): the grid compositions of the uniform equilibrium lower bound,
  whose leading moment gap is the explicit forward difference
  `(2/(2L+1))^{2L+1} (2L+1)!`, so `I = Θ((Δη)^{4K-2})`, `K = L + 1`.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix

namespace Paper1Revision39

open Paper1Revision27 Paper1Revision31 CurrentMM

section GridGap

/-- The leading moment gap of the two grid compositions is a nonzero
forward difference. -/
theorem grid_leading_gap (L : ℕ) :
    ∑ i ∈ Finset.range (L + 1), ((2 * L + 1).choose (2 * i + 1) : ℝ) *
        gridNode L (2 * i + 1) ^ (2 * L + 1) -
      ∑ i ∈ Finset.range (L + 1), ((2 * L + 1).choose (2 * i) : ℝ) *
        gridNode L (2 * i) ^ (2 * L + 1) =
      (2 / (2 * L + 1 : ℝ)) ^ (2 * L + 1) * ((2 * L + 1).factorial : ℝ) := by
  set α : ℝ := 2 / (2 * L + 1)
  have hα : α ≠ 0 := by positivity
  set P : Polynomial ℝ := (Polynomial.C α * Polynomial.X + Polynomial.C (-1 : ℝ)) ^ (2 * L + 1)
  have hlin : (Polynomial.C α * Polynomial.X + Polynomial.C (-1 : ℝ)).natDegree = 1 :=
    Polynomial.natDegree_linear hα
  have hdeg : P.natDegree = 2 * L + 1 := by
    simp only [P, Polynomial.natDegree_pow, hlin, mul_one]
  have hlc : P.leadingCoeff = α ^ (2 * L + 1) := by
    simp only [P, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_linear hα]
  have h := congrFun (P.fwdDiff_iter_degree_eq_factorial) 0
  rw [hdeg, hlc, fwdDiff_iter_eq_sum_shift] at h
  have hsum : ∑ k ∈ Finset.range (2 * L + 1 + 1),
      ((-1 : ℝ) ^ (2 * L + 1 - k) * ((2 * L + 1).choose k : ℝ)) * gridNode L k ^ (2 * L + 1) =
      α ^ (2 * L + 1) * ((2 * L + 1).factorial : ℝ) := by
    rw [← show (α ^ (2 * L + 1) • ((2 * L + 1).factorial : ℝ → ℝ)) 0 =
      α ^ (2 * L + 1) * ((2 * L + 1).factorial : ℝ) by simp, ← h]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [zsmul_eq_mul]
    push_cast
    congr 1
    simp only [P, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_add, nsmul_eq_mul, mul_one]
    unfold gridNode
    congr 1
    simp only [α]
    ring
  rw [p1_sum_range_even_odd] at hsum
  have hsign : ∀ i ∈ Finset.range (L + 1),
      ((-1 : ℝ) ^ (2 * L + 1 - 2 * i) * ((2 * L + 1).choose (2 * i) : ℝ)) *
          gridNode L (2 * i) ^ (2 * L + 1) +
        ((-1 : ℝ) ^ (2 * L + 1 - (2 * i + 1)) * ((2 * L + 1).choose (2 * i + 1) : ℝ)) *
          gridNode L (2 * i + 1) ^ (2 * L + 1) =
      ((2 * L + 1).choose (2 * i + 1) : ℝ) * gridNode L (2 * i + 1) ^ (2 * L + 1) -
        ((2 * L + 1).choose (2 * i) : ℝ) * gridNode L (2 * i) ^ (2 * L + 1) := by
    intro i hi
    have hi' : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have o1 : 2 * L + 1 - 2 * i = 2 * (L - i) + 1 := by omega
    have o2 : 2 * L + 1 - (2 * i + 1) = 2 * (L - i) := by omega
    rw [o1, o2, pow_succ, pow_mul]
    norm_num
    ring
  rw [Finset.sum_congr rfl hsign, Finset.sum_sub_distrib] at hsum
  exact hsum

end GridGap

variable {T : ℝ} [Fact (0 < T)]

/-- **Supplement `prop:passive`(i): the δ pair.** A single group of merged
weight `q` at memory `c` (economy 0) against two groups of weight `q/2` at
memories `c ∓ δ` (economy 1). The stationary rate satisfies
`I ≤ 512 κ² (2q/(1-c-δ)³)² δ⁴ / (1-s)¹⁰` and, once
`κ (2q/(1-c-δ)³)² δ² ≤ (1-s)² q / 2`, `I ≥ (1-s)² κ² q² δ⁴ / 64`. -/
theorem passive_delta_pair_order (a κ c δ q s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hcd : c + δ < 1) (hq0 : 0 ≤ q) (hs : |a| + κ * (q / (1 - (c + δ))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) (q₀ rate₀ : Fin 1 → ℝ) (q₁ rate₁ : Fin 2 → ℝ)
    (hr₀ : ∀ i, 1 - rate₀ i = c + δ * 0)
    (hr₁ : ∀ i, 1 - rate₁ i = c + δ * ![-1, 1] i)
    (hq₀ : ∀ i, q₀ i * rate₀ i = q) (hq₁ : ∀ i, q₁ i * rate₁ i = q / 2) :
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + δ)) ^ 3)
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 I) ∧
      I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * δ^4 ∧
      (κ * C^2 * δ^2 ≤ (1 - s)^2 * q / 2 → (1 - s)^2 / 64 * κ^2 * q^2 * δ^4 ≤ I) := by
  intro g₁ g₀ C I
  have h := passive_class_whittle_order (T := T) a κ c δ q s σ hκ hc hδ hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ (fun _ => q / 2) ![-1, 1] (fun _ => q) (fun _ => 0) hr₁ hr₀ hq₁ hq₀
    (fun _ => by positivity) (fun _ => hq0) (by simp; linarith) (by simp)
    (fun i => by fin_cases i <;> simp) (fun _ => by simp) 2
    (fun j hj => by
      interval_cases j <;> (simp [Fin.sum_univ_two]; try ring))
  obtain ⟨hlim, hup, hlow⟩ := h
  have hG : (∑ i : Fin 2, q / 2 * ![-1, 1] i ^ 2 - ∑ i : Fin 1, q * (0 : ℝ) ^ 2) = q := by
    simp [Fin.sum_univ_two]
    try ring
  rw [hG] at hlow
  refine ⟨hlim, hup.trans_eq (by simp only [C]; ring), fun hsmall => ?_⟩
  have h1 := hlow (by
    rw [abs_of_nonneg hq0]
    have := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hκ.le (sq_nonneg δ))
    calc (κ * (2 * q * δ ^ 2 * (1 / (1 - (c + δ)) ^ (2 + 1))))^2
        = (κ * δ^2) * (κ * C^2 * δ^2) := by simp only [C]; ring
      _ ≤ (κ * δ^2) * ((1 - s)^2 * q / 2) := this
      _ = _ := by ring)
  calc _ = (1 - s)^2 / 64 * (κ * δ ^ 2 * q)^2 := by ring
    _ ≤ _ := h1

/-- **Supplement `prop:passive`(ii): the τ pair.** With `p∓ = 1/2 ∓ τ/q`,
economy 0 places merged weights `(q p₋, q p₊)` at rates
`(η̄ - p₊Δη, η̄ + p₋Δη)` and economy 1 places `(q p₊, q p₋)` at
`(η̄ - p₋Δη, η̄ + p₊Δη)` (memories `1 - η`, centre `c = 1 - η̄`).
Then `I ≤ 512 κ² (2q/(1-c-Δη)⁴)² (Δη)⁶/(1-s)¹⁰`, and once
`κ (2q/(1-c-Δη)⁴)² (Δη)³ ≤ (1-s)² · 4τ p₋p₊ / 2`,
`I ≥ (1-s)² κ² (4τ p₋ p₊)² (Δη)⁶ / 64`. -/
theorem passive_tau_pair_order (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2)
    (hs : |a| + κ * (q / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) →
    (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) →
    (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) →
    (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) →
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + d)) ^ 4)
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 I) ∧
      I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * d^6 ∧
      (κ * C^2 * d^3 ≤ (1 - s)^2 * (4 * τ * pm * pp) / 2 →
        (1 - s)^2 / 64 * κ^2 * (4 * τ * pm * pp)^2 * d^6 ≤ I) := by
  intro pm pp hr₀ hr₁ hq₀ hq₁ g₁ g₀ C I
  have hpm : 0 ≤ pm := by
    simp only [pm]
    have : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hpp : 0 ≤ pp := by simp only [pp]; positivity
  have hsum1 : pm + pp = 1 := by simp only [pm, pp]; ring
  have hpm1 : pm ≤ 1 := by linarith
  have hpp1 : pp ≤ 1 := by linarith
  have h := passive_class_whittle_order (T := T) a κ c d q s σ hκ hc hd hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ ![q * pp, q * pm] ![pm, -pp] ![q * pm, q * pp] ![pp, -pm] hr₁ hr₀ hq₁ hq₀
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; nlinarith) (by simp [Fin.sum_univ_two]; nlinarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith) 3
    (fun j hj => by
      interval_cases j <;> (simp [Fin.sum_univ_two]; try ring))
  obtain ⟨hlim, hup, hlow⟩ := h
  have hG : (∑ i : Fin 2, ![q * pp, q * pm] i * ![pm, -pp] i ^ 3 -
      ∑ i : Fin 2, ![q * pm, q * pp] i * ![pp, -pm] i ^ 3) = -(4 * τ * pm * pp) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpq : pp - pm = 2 * τ / q := by simp only [pm, pp]; ring
    have : q * pp * pm ^ 3 + q * pm * (-pp) ^ 3 - (q * pm * pp ^ 3 + q * pp * (-pm) ^ 3) =
        -(2 * q * pm * pp * (pp - pm) * (pp + pm)) := by ring
    rw [this, hpq, add_comm pp pm, hsum1]
    field_simp
    ring
  rw [hG] at hlow
  have hG0 : 0 ≤ 4 * τ * pm * pp := by positivity
  refine ⟨hlim, hup.trans_eq (by simp only [C]; ring), fun hsmall => ?_⟩
  have h1 := hlow (by
    rw [abs_neg, abs_of_nonneg hG0]
    have := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hκ.le (pow_nonneg hd 3))
    calc (κ * (2 * q * d ^ 3 * (1 / (1 - (c + d)) ^ (3 + 1))))^2
        = (κ * d^3) * (κ * C^2 * d^3) := by simp only [C]; ring
      _ ≤ (κ * d^3) * ((1 - s)^2 * (4 * τ * pm * pp) / 2) := this
      _ = _ := by ring)
  calc _ = (1 - s)^2 / 64 * (κ * d ^ 3 * -(4 * τ * pm * pp))^2 := by ring
    _ ≤ _ := h1

/-- **Theorem 5.4(iv), passive record: exact order.** For the two reduced-form
equilibria of the uniform equilibrium lower bound (grid compositions, `K = L+1`
groups, spacing `d`), with `G = W (2/(2L+1))^{2L+1} (2L+1)!/4^L > 0` and
`C = 2W/(1-c-d)^{2L+2}`, the stationary passive divergence rate satisfies
`I ≤ 512 ks² C² (d^{2L+1})²/(1-s)¹⁰` and, once `ks C² d^{2L+1} ≤ (1-s)² G/2`,
`I ≥ (1-s)² ks² G² (d^{2L+1})²/64`. -/
theorem eqreduced_passive_whittle_order (L : ℕ) (as ks c d W s σ : ℝ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (hks : 0 < ks)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1) (hW : 0 ≤ W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1),
      qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1),
      qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)) :
    let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    let G := W * ((2 / (2 * L + 1 : ℝ)) ^ (2 * L + 1) * ((2 * L + 1).factorial : ℝ)) / 2 ^ (2 * L)
    let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * L + 1 + 1))
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    0 ≤ G ∧ (0 < W → 0 < G) ∧
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 I) ∧
      I ≤ 512 / (1 - s)^10 * ks^2 * C^2 * (d ^ (2 * L + 1))^2 ∧
      (ks * C^2 * d ^ (2 * L + 1) ≤ (1 - s)^2 * G / 2 →
        (1 - s)^2 / 64 * ks^2 * G^2 * (d ^ (2 * L + 1))^2 ≤ I) := by
  intro g₁ g₀ G C I
  have hpow : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  obtain ⟨hodd, heven⟩ := p1_grid_half_weight L
  have hsum : ∑ i : Fin (L + 1), qtilde i * rate i ≤ W := by
    simp only [hq]
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L)),
      ← Finset.sum_div, ← Finset.mul_sum, hodd, mul_div_assoc, div_self hpow.ne', mul_one]
  have hsum' : ∑ i : Fin (L + 1), qtilde' i * rate' i ≤ W := by
    simp only [hq']
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L)),
      ← Finset.sum_div, ← Finset.mul_sum, heven, mul_div_assoc, div_self hpow.ne', mul_one]
  have hmom : ∀ j, j < 2 * L + 1 →
      ∑ i : Fin (L + 1), qtilde i * rate i * gridNode L (2 * (i : ℕ) + 1) ^ j =
        ∑ i : Fin (L + 1), qtilde' i * rate' i * gridNode L (2 * (i : ℕ)) ^ j := by
    intro j hj
    simp only [hq, hq']
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i + 1) ^ j),
      Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i) ^ j)]
    have hm := p1_grid_matched_moments L j hj
    rw [show (∑ i ∈ Finset.range (L + 1), W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i + 1) ^ j) = W / 2 ^ (2 * L) * ∑ i ∈ Finset.range (L + 1),
        ((2 * L + 1).choose (2 * i + 1) : ℝ) * gridNode L (2 * i + 1) ^ j from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring),
      show (∑ i ∈ Finset.range (L + 1), W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i) ^ j) = W / 2 ^ (2 * L) * ∑ i ∈ Finset.range (L + 1),
        ((2 * L + 1).choose (2 * i) : ℝ) * gridNode L (2 * i) ^ j from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), hm]
  have hGeq : (∑ i : Fin (L + 1), qtilde i * rate i * gridNode L (2 * (i : ℕ) + 1) ^ (2 * L + 1) -
      ∑ i : Fin (L + 1), qtilde' i * rate' i * gridNode L (2 * (i : ℕ)) ^ (2 * L + 1)) = G := by
    simp only [hq, hq', G]
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i + 1) ^ (2 * L + 1)),
      Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i) ^ (2 * L + 1)), ← grid_leading_gap L,
      show (∑ i ∈ Finset.range (L + 1), W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i + 1) ^ (2 * L + 1)) = W / 2 ^ (2 * L) * ∑ i ∈ Finset.range (L + 1),
        ((2 * L + 1).choose (2 * i + 1) : ℝ) * gridNode L (2 * i + 1) ^ (2 * L + 1) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring),
      show (∑ i ∈ Finset.range (L + 1), W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L) *
        gridNode L (2 * i) ^ (2 * L + 1)) = W / 2 ^ (2 * L) * ∑ i ∈ Finset.range (L + 1),
        ((2 * L + 1).choose (2 * i) : ℝ) * gridNode L (2 * i) ^ (2 * L + 1) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)]
    ring
  have hG0 : 0 ≤ G := by simp only [G]; positivity
  have h := passive_class_whittle_order (T := T) as ks c d W s σ hks hc hd hcd
    (by rwa [abs_of_pos hks] at hs) hs1 hσ qtilde rate qtilde' rate'
    (fun i => qtilde i * rate i) (fun i => gridNode L (2 * (i : ℕ) + 1))
    (fun i => qtilde' i * rate' i) (fun i => gridNode L (2 * (i : ℕ))) hr hr'
    (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [hq i]; positivity) (fun i => by rw [hq' i]; positivity) hsum hsum'
    (fun i => p1_gridNode_abs_le L _ (by omega)) (fun i => p1_gridNode_abs_le L _ (by omega))
    (2 * L + 1) hmom
  rw [hGeq] at h
  obtain ⟨hlim, hup, hlow⟩ := h
  refine ⟨hG0, fun hW0 => by simp only [G]; positivity, hlim,
    hup.trans_eq (by simp only [C]; ring), fun hsmall => ?_⟩
  have hdp : 0 ≤ d ^ (2 * L + 1) := pow_nonneg hd _
  have h1 := hlow (by
    rw [abs_of_nonneg hG0]
    have := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hks.le hdp)
    calc (ks * (2 * W * d ^ (2 * L + 1) * (1 / (1 - (c + d)) ^ (2 * L + 1 + 1))))^2
        = (ks * d ^ (2 * L + 1)) * (ks * C^2 * d ^ (2 * L + 1)) := by simp only [C]; ring
      _ ≤ (ks * d ^ (2 * L + 1)) * ((1 - s)^2 * G / 2) := this
      _ = _ := by ring)
  calc _ = (1 - s)^2 / 64 * (ks * d ^ (2 * L + 1) * G)^2 := by ring
    _ ≤ _ := h1

end Paper1Revision39
