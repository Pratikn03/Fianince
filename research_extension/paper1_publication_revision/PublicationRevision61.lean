import PublicationRevision59
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Paper 1, revision 61: Theorem 5.1(iv), stability for signed weights

Main text, Theorem 5.1 (`n:thm_inventory`), part (iv): "Let `Λ₀ > 0`, fix `δ > 0` with `max_i r_i < 1 - δ`, and suppose
`ε = sup_{|D - 1| ≤ δ} (|S_M(D)| + |S_M'(D)|)` is small. Then there exists a unique equilibrium near `(κ₋, 1)`". An
equilibrium has Schur-stable state dynamics (part (i)); the paper's proof ends "Stability holds by continuity of
eigenvalues from `M = 0`".

Revision 59 proves stability when `κ ∑ i, |w_i / (D - r_i)| / (1 - r_i) < 1`, that is, for weights of small total
variation. For weights of both signs the paper's `ε` bounds the function `S_M` on an interval, not the weights. This
file closes that step without an eigenvalue-continuity argument:

* `weights_zero_of_SM_zero`: for distinct rates, if `S_M` vanishes at `K` distinct points away from the rates, every
  weight is zero (the functions `D ↦ 1 / (D - r_i)` are linearly independent);
* `weights_bounded_by_SM`: hence, for fixed distinct rates below `1 - δ`, there is a constant `C` with
  `∑ i, |w_i| ≤ C ε` whenever `|S_M| ≤ ε` on `[1, 1 + δ]`;
* `inventory_schur_stable_small_signed`: so there is a threshold `ε₀ > 0`, depending on the rates, `δ` and a bound on
  `κ`, such that every solution of `D = 1 - κ S_M(D)` with `|D - 1| ≤ δ / 2`, `0 < κ ≤ κ_max`, `0 ≤ ā < D`, `ā < 1` and
  `|S_M| ≤ ε₀` on `[1 - δ, 1 + δ]` has Schur-stable state dynamics, whatever the signs of the weights.

Groups with equal rates are merged first, which changes neither `S_M` nor the price process (Theorem 5.1(iii)); the
threshold depends on the rates, as it must for weights of both signs.
-/

namespace Paper1Revision61

open Finset Polynomial

/-- The feedback transform `S_M(D) = ∑ i, w_i / (D - r_i)`. -/
noncomputable def SM {K : ℕ} (w r : Fin K → ℝ) (D : ℝ) : ℝ := ∑ i, w i / (D - r i)

/-- The numerator polynomial `∑ i, w_i ∏_{j ≠ i} (X - r_j)` of `S_M`. -/
noncomputable def numer {K : ℕ} (w r : Fin K → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * ∏ j ∈ univ.erase i, (X - C (r j))

theorem numer_degree_lt {K : ℕ} (w r : Fin K → ℝ) : (numer w r).degree < (K : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [numer]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe K)).mpr (fun i _ => ?_)
  refine lt_of_le_of_lt (degree_mul_le _ _) ?_
  have h1 : (C (w i)).degree ≤ 0 := degree_C_le
  have h2 : (∏ j ∈ univ.erase i, (X - C (r j))).degree ≤ ((K - 1 : ℕ) : WithBot ℕ) := by
    refine le_trans degree_le_natDegree ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  have h3 : (C (w i)).degree + (∏ j ∈ univ.erase i, (X - C (r j))).degree ≤ ((K - 1 : ℕ) : WithBot ℕ) := by
    calc (C (w i)).degree + (∏ j ∈ univ.erase i, (X - C (r j))).degree
        ≤ 0 + ((K - 1 : ℕ) : WithBot ℕ) := add_le_add h1 h2
      _ = ((K - 1 : ℕ) : WithBot ℕ) := zero_add _
  refine lt_of_le_of_lt h3 ?_
  exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hK one_pos)

/-- Away from the rates, the numerator is `S_M` times the product of the denominators. -/
theorem numer_eval {K : ℕ} (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, x ≠ r i) :
    (numer w r).eval x = (∏ i, (x - r i)) * SM w r x := by
  simp only [numer, SM, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hne : x - r i ≠ 0 := sub_ne_zero.mpr (hx i)
  rw [← Finset.mul_prod_erase univ (fun j => x - r j) (Finset.mem_univ i)]
  field_simp

/-- At a rate, only that group's term of the numerator survives. -/
theorem numer_eval_rate {K : ℕ} (w r : Fin K → ℝ) (i : Fin K) :
    (numer w r).eval (r i) = w i * ∏ j ∈ univ.erase i, (r i - r j) := by
  simp only [numer, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro k _ hki
    have : ∏ j ∈ univ.erase k, (r i - r j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hki h.symm, Finset.mem_univ i⟩) (sub_self _)
    rw [this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The partial fractions are linearly independent.** For distinct rates, if `S_M` vanishes at `K` distinct points
that are not rates, every weight is zero. -/
theorem weights_zero_of_SM_zero {K : ℕ} (w r d : Fin K → ℝ) (hr : Function.Injective r)
    (hd : Function.Injective d) (hdr : ∀ j i, d j ≠ r i) (h : ∀ j, SM w r (d j) = 0) : w = 0 := by
  have hP : numer w r = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := d) univ hd.injOn ?_ ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      exact numer_degree_lt w r
    · intro j _
      rw [numer_eval w r (d j) (hdr j), h j, mul_zero]
  funext i
  have h1 := numer_eval_rate w r i
  rw [hP, eval_zero] at h1
  have h2 : ∏ j ∈ univ.erase i, (r i - r j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun hij => (Finset.mem_erase.mp hj).1 (hr hij).symm))
  rcases mul_eq_zero.mp h1.symm with h3 | h3
  · exact h3
  · exact absurd h3 h2

/-- The map from weights to the values of `S_M` at the points `d`. -/
noncomputable def sampleMap {K : ℕ} (r d : Fin K → ℝ) : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) where
  toFun w := fun j => SM w r (d j)
  map_add' w w' := by
    funext j
    simp only [SM, Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' c w := by
    funext j
    simp only [SM, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_div_assoc]

/-- **Small feedback on an interval forces small weights.** For distinct rates below `1 - δ` there is a constant `C`
such that every weight vector, of any signs, has `∑ i, |w_i| ≤ C ε` whenever `|S_M(D)| ≤ ε` for `D ∈ [1, 1 + δ]`. -/
theorem weights_bounded_by_SM {K : ℕ} (r : Fin K → ℝ) (δ : ℝ) (hδ : 0 < δ) (hr : Function.Injective r)
    (hr1 : ∀ i, r i < 1 - δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin K → ℝ) (ε : ℝ),
      (∀ D ∈ Set.Icc (1 : ℝ) (1 + δ), |SM w r D| ≤ ε) → ∑ i, |w i| ≤ C * ε := by
  -- K distinct sample points in [1, 1 + δ]
  set d : Fin K → ℝ := fun j => 1 + δ * ((j : ℕ) : ℝ) / K with hd
  have hK : ∀ j : Fin K, (0 : ℝ) < K := fun j => by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => by subst h; exact j.elim0)
  have hdmem : ∀ j, d j ∈ Set.Icc (1 : ℝ) (1 + δ) := fun j => by
    have hj : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast j.isLt.le
    have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor
    · simp only [hd]
      have : 0 ≤ δ * ((j : ℕ) : ℝ) / K := div_nonneg (mul_nonneg hδ.le h0) (hK j).le
      linarith
    · simp only [hd]
      have : δ * ((j : ℕ) : ℝ) / K ≤ δ := by
        rw [div_le_iff₀ (hK j)]
        exact mul_le_mul_of_nonneg_left hj hδ.le
      linarith
  have hdinj : Function.Injective d := by
    intro j j' hjj
    simp only [hd] at hjj
    have h1 : δ * ((j : ℕ) : ℝ) / K = δ * ((j' : ℕ) : ℝ) / K := by linarith
    have h2 : δ * ((j : ℕ) : ℝ) = δ * ((j' : ℕ) : ℝ) := by
      have e1 : δ * ((j : ℕ) : ℝ) / K * K = δ * ((j : ℕ) : ℝ) := div_mul_cancel₀ _ (hK j).ne'
      have e2 : δ * ((j' : ℕ) : ℝ) / K * K = δ * ((j' : ℕ) : ℝ) := div_mul_cancel₀ _ (hK j).ne'
      rw [← e1, ← e2, h1]
    have h3 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := mul_left_cancel₀ hδ.ne' h2
    exact Fin.ext (by exact_mod_cast h3)
  have hdr : ∀ j i, d j ≠ r i := fun j i h => by
    have := (hdmem j).1
    linarith [hr1 i]
  have hker : LinearMap.ker (sampleMap r d) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact weights_zero_of_SM_zero w r d hr hdinj hdr (fun j => congrFun hw j)
  obtain ⟨L, hL0, hL⟩ := (sampleMap r d).exists_antilipschitzWith hker
  refine ⟨(K + 1) * (L + 1), by positivity, fun w ε hε => ?_⟩
  have hnorm : ‖w‖ ≤ L * ‖sampleMap r d w‖ := by
    have := hL.le_mul_dist w 0
    simpa [dist_eq_norm] using this
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 1 ⟨le_refl _, by linarith⟩)
  have hsample : ‖sampleMap r d w‖ ≤ ε := by
    rw [pi_norm_le_iff_of_nonneg hε0]
    intro j
    rw [Real.norm_eq_abs]
    exact hε (d j) (hdmem j)
  have hw : ‖w‖ ≤ (L : ℝ) * ε := le_trans hnorm (mul_le_mul_of_nonneg_left hsample L.coe_nonneg)
  have hsum : ∑ i, |w i| ≤ K * ‖w‖ := by
    calc ∑ i, |w i| ≤ ∑ _i : Fin K, ‖w‖ :=
          Finset.sum_le_sum (fun i _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i)
      _ = K * ‖w‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc ∑ i, |w i| ≤ K * ‖w‖ := hsum
    _ ≤ K * ((L : ℝ) * ε) := mul_le_mul_of_nonneg_left hw hKnn
    _ ≤ (K + 1) * (L + 1) * ε := by
        have h1 : (K : ℝ) * ((L : ℝ) * ε) = (K * L) * ε := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ hε0
        have hLnn : (0 : ℝ) ≤ L := L.coe_nonneg
        nlinarith

/-- **Theorem 5.1(iv), stability for weights of any sign.** Fix distinct rates in `[0, 1 - δ)` and a bound `κ_max`.
There is a threshold `ε₀ > 0` such that, for every weight vector with `|S_M(D')| ≤ ε₀` on `[1 - δ, 1 + δ]`, every
solution of `D = 1 - κ S_M(D)` with `0 < κ ≤ κ_max`, `|D - 1| ≤ δ / 2` and `0 ≤ ā < D`, `ā < 1` has Schur-stable
state dynamics: every eigenvalue of the transition of Revision 59 lies in the open unit disk. -/
theorem inventory_schur_stable_small_signed {K : ℕ} (r : Fin K → ℝ) (δ κmax : ℝ) (hδ : 0 < δ) (hκmax : 0 < κmax)
    (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1 - δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (w : Fin K → ℝ) (κ D ab : ℝ), 0 < κ → κ ≤ κmax → |D - 1| ≤ δ / 2 → 0 ≤ ab → ab < D →
      ab < 1 → D = 1 - κ * ∑ i, w i / (D - r i) →
      (∀ D' ∈ Set.Icc (1 - δ) (1 + δ), |SM w r D'| ≤ ε₀) →
      ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ Paper1Revision59.inventoryTransC κ D ab w r z = ζ • z) →
        ‖ζ‖ < 1 := by
  obtain ⟨C, hC, hCw⟩ := weights_bounded_by_SM r δ hδ hr hr1
  refine ⟨δ ^ 2 / (4 * κmax * C), by positivity, ?_⟩
  intro w κ D ab hκ hκle hD1 hab0 habD hab1 hD hε
  have hDlow : 1 - δ / 2 ≤ D := by linarith [(abs_le.mp hD1).1]
  have hgap : ∀ i, δ / 2 < D - r i := fun i => by linarith [hr1 i]
  have hgap1 : ∀ i, δ < 1 - r i := fun i => by linarith [hr1 i]
  have hsumw : ∑ i, |w i| ≤ C * (δ ^ 2 / (4 * κmax * C)) :=
    hCw w _ (fun D' hD' => hε D' ⟨by linarith [hD'.1], hD'.2⟩)
  have hCε : C * (δ ^ 2 / (4 * κmax * C)) = δ ^ 2 / (4 * κmax) := by
    field_simp
  rw [hCε] at hsumw
  have hterm : ∀ i, |w i / (D - r i)| / (1 - r i) ≤ |w i| * (2 / δ ^ 2) := fun i => by
    have h1 : 0 < D - r i := by linarith [hgap i]
    have h2 : 0 < 1 - r i := by linarith [hgap1 i]
    rw [abs_div, abs_of_pos h1, div_div]
    have h3 : δ ^ 2 / 2 ≤ (D - r i) * (1 - r i) := by nlinarith [hgap i, hgap1 i]
    have h4 : (0 : ℝ) < δ ^ 2 / 2 := by positivity
    calc |w i| / ((D - r i) * (1 - r i)) ≤ |w i| / (δ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) h4 h3
      _ = |w i| * (2 / δ ^ 2) := by field_simp
  have hc : κ * ∑ i, |w i / (D - r i)| / (1 - r i) < 1 := by
    have h1 : ∑ i, |w i / (D - r i)| / (1 - r i) ≤ (∑ i, |w i|) * (2 / δ ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => hterm i)
    have h2 : (∑ i, |w i|) * (2 / δ ^ 2) ≤ δ ^ 2 / (4 * κmax) * (2 / δ ^ 2) :=
      mul_le_mul_of_nonneg_right hsumw (by positivity)
    have h3 : δ ^ 2 / (4 * κmax) * (2 / δ ^ 2) = 1 / (2 * κmax) := by
      field_simp
      ring
    have h4 : ∑ i, |w i / (D - r i)| / (1 - r i) ≤ 1 / (2 * κmax) := by linarith
    have h5 : 0 ≤ ∑ i, |w i / (D - r i)| / (1 - r i) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (by linarith [hgap1 i]))
    calc κ * ∑ i, |w i / (D - r i)| / (1 - r i) ≤ κmax * (1 / (2 * κmax)) :=
          mul_le_mul hκle h4 h5 hκmax.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  exact Paper1Revision59.inventory_schur_stable_of_abs κ D ab w r hκ hab0 habD hab1 hr0
    (fun i => by linarith [hr1 i]) (fun i => by linarith [hgap i]) hD hc

/-- The hypotheses are satisfiable and the result has content for weights of both signs: with rates `0` and `1/4`,
`δ = 1/2` and `κ_max = 1`, a threshold exists. -/
theorem inventory_schur_stable_small_signed_example :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (w : Fin 2 → ℝ) (κ D ab : ℝ), 0 < κ → κ ≤ 1 → |D - 1| ≤ (1 / 2 : ℝ) / 2 → 0 ≤ ab →
      ab < D → ab < 1 → D = 1 - κ * ∑ i, w i / (D - ![(0 : ℝ), 1 / 4] i) →
      (∀ D' ∈ Set.Icc (1 - (1 / 2 : ℝ)) (1 + 1 / 2), |SM w ![(0 : ℝ), 1 / 4] D'| ≤ ε₀) →
      ∀ ζ : ℂ, (∃ z : Option (Fin 2) → ℂ, z ≠ 0 ∧
        Paper1Revision59.inventoryTransC κ D ab w ![(0 : ℝ), 1 / 4] z = ζ • z) → ‖ζ‖ < 1 := by
  refine inventory_schur_stable_small_signed ![(0 : ℝ), 1 / 4] (1 / 2) 1 (by norm_num) one_pos ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num

end Paper1Revision61
