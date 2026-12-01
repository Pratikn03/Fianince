import PublicationRevision41b

/-!
# Paper 1, Lemma everyK and Proposition 7.2(ii) for every `K ≥ 2`

The paper's Lemma everyK asserts, for every `K ≥ 2`, a pair of `K`-point rules with positive weights, nodes in
`[-1, 1]`, unit mass and equal moments of degree `≤ 2K − 2`, whose largest weights differ. The paper builds them
from quasi-orthogonal quadrature. This file gives a different, fully explicit construction and proves it:

* start from the binomial grid pair (odd versus even nodes of the equally spaced grid on `[-1, 1]` with `2K`
  points, weights `C(2K−1, k)`), whose moments agree through degree `2K − 2` (`CurrentMM.p1_grid_matched_moments`)
  but whose largest weights tie;
* apply the projective map `x ↦ x/(M − x)` with `M = 2L(L + 2) + 3` (`L = K − 1`) and multiply each weight by
  `(M − x)^{2L}`. Moment matching through degree `2L` is preserved (`x^j (M − x)^{2L−j}` is a polynomial of degree
  `2L`), and the tie is broken: the grid point `L` has strictly the largest transformed mass among all points of
  the other parity (`mobMass_lt_center`).

`lemma_everyK` packages the normalised rules; `prop_7_2_ii_halt_everyK` makes Proposition 7.2(ii) unconditional for
every `K ≥ 2` (passive and reset comparators included).
-/

open Finset Polynomial
open scoped NNReal

namespace Paper1Revision41

open CurrentMM

/-- Polynomial form of the grid matching: both halves of the binomial grid integrate every polynomial of degree
`≤ 2L` equally. -/
theorem grid_matched_poly (L : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * L) :
    ∑ i ∈ range (L + 1), ((2 * L + 1).choose (2 * i + 1) : ℝ) * p.eval (gridNode L (2 * i + 1)) =
      ∑ i ∈ range (L + 1), ((2 * L + 1).choose (2 * i) : ℝ) * p.eval (gridNode L (2 * i)) := by
  have hn : p.natDegree < 2 * L + 1 := by omega
  have expand : ∀ (g : ℕ → ℕ), ∑ i ∈ range (L + 1), ((2 * L + 1).choose (g i) : ℝ) * p.eval (gridNode L (g i)) =
      ∑ j ∈ range (2 * L + 1), p.coeff j *
        ∑ i ∈ range (L + 1), ((2 * L + 1).choose (g i) : ℝ) * gridNode L (g i) ^ j := by
    intro g
    simp_rw [eval_eq_sum_range' hn, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [expand (fun i => 2 * i + 1), expand (fun i => 2 * i)]
  exact sum_congr rfl fun j hj => by rw [p1_grid_matched_moments L j (mem_range.1 hj)]

/-- The projective constant `M = 2L(L + 2) + 3`. -/
noncomputable def mobM (L : ℕ) : ℝ := 2 * L * (L + 2) + 3

/-- Transformed node `x_k/(M − x_k)`. -/
noncomputable def mobNode (L k : ℕ) : ℝ := gridNode L k / (mobM L - gridNode L k)

/-- Transformed mass `C(2L+1, k) (M − x_k)^{2L}`. -/
noncomputable def mobMass (L k : ℕ) : ℝ := ((2 * L + 1).choose k : ℝ) * (mobM L - gridNode L k) ^ (2 * L)

theorem mobM_ge (L : ℕ) : 3 ≤ mobM L := by
  unfold mobM
  have : (0 : ℝ) ≤ 2 * L * (L + 2) := by positivity
  linarith

theorem grid_bounds (L k : ℕ) (hk : k ≤ 2 * L + 1) : -1 ≤ gridNode L k ∧ gridNode L k ≤ 1 :=
  abs_le.1 (p1_gridNode_abs_le L k hk)

theorem gridNode_lt (L k k' : ℕ) (h : k < k') : gridNode L k < gridNode L k' := by
  unfold gridNode
  have hpos : (0 : ℝ) < 2 * L + 1 := by positivity
  have : (k : ℝ) < k' := by exact_mod_cast h
  have : 2 * (k : ℝ) / (2 * L + 1) < 2 * (k' : ℝ) / (2 * L + 1) := by
    apply div_lt_div_of_pos_right _ hpos; linarith
  linarith

theorem mobNode_lt (L k k' : ℕ) (h : k < k') (hk' : k' ≤ 2 * L + 1) : mobNode L k < mobNode L k' := by
  have hb := grid_bounds L k (by omega)
  have hb' := grid_bounds L k' hk'
  have hM := mobM_ge L
  have hlt := gridNode_lt L k k' h
  unfold mobNode
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem mobNode_abs (L k : ℕ) (hk : k ≤ 2 * L + 1) : |mobNode L k| ≤ 1 := by
  have hb := grid_bounds L k hk
  have hM := mobM_ge L
  unfold mobNode
  rw [abs_div, abs_of_pos (by linarith : 0 < mobM L - gridNode L k), div_le_one (by linarith)]
  have := abs_le.2 ⟨hb.1, hb.2⟩
  linarith

theorem mobMass_pos (L k : ℕ) (hk : k ≤ 2 * L + 1) : 0 < mobMass L k := by
  have hb := grid_bounds L k hk
  have hM := mobM_ge L
  unfold mobMass
  have : (0 : ℝ) < ((2 * L + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have : 0 < mobM L - gridNode L k := by linarith
  positivity

/-- The transformed pair keeps equal moments through degree `2L`. -/
theorem mob_matched_moments (L j : ℕ) (hj : j < 2 * L + 1) :
    ∑ i ∈ range (L + 1), mobMass L (2 * i + 1) * mobNode L (2 * i + 1) ^ j =
      ∑ i ∈ range (L + 1), mobMass L (2 * i) * mobNode L (2 * i) ^ j := by
  set p : ℝ[X] := X ^ j * (C (mobM L) - X) ^ (2 * L - j) with hp
  have hdeg : p.natDegree ≤ 2 * L := by
    have h1 : (C (mobM L) - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    calc p.natDegree ≤ (X ^ j : ℝ[X]).natDegree + ((C (mobM L) - X) ^ (2 * L - j)).natDegree :=
          natDegree_mul_le
      _ ≤ j + (2 * L - j) * 1 := add_le_add (natDegree_pow_le.trans (by simp))
          (natDegree_pow_le_of_le _ h1)
      _ = 2 * L := by omega
  have hterm : ∀ k, k ≤ 2 * L + 1 → mobMass L k * mobNode L k ^ j =
      ((2 * L + 1).choose k : ℝ) * p.eval (gridNode L k) := by
    intro k hk
    have hb := grid_bounds L k hk
    have hM := mobM_ge L
    have hne : mobM L - gridNode L k ≠ 0 := by linarith
    simp only [hp, eval_mul, eval_pow, eval_X, eval_sub, eval_C, mobMass, mobNode]
    rw [div_pow, show 2 * L = j + (2 * L - j) by omega, pow_add]
    rw [show j + (2 * L - j) - j = 2 * L - j by omega]
    field_simp
  rw [sum_congr rfl fun i hi => hterm (2 * i + 1) (by have := mem_range.1 hi; omega),
    sum_congr rfl fun i hi => hterm (2 * i) (by have := mem_range.1 hi; omega)]
  exact grid_matched_poly L p hdeg

/-- Bernoulli-type upper bound: `(1 + t)^n (1 − n t) ≤ 1` for `0 ≤ t ≤ 1`. -/
theorem bernoulli_upper (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) : (1 + t) ^ n * (1 - n * t) ≤ 1 := by
  have h1 : 1 + n * (-t) ≤ (1 + -t) ^ n := one_add_mul_le_pow (by linarith) n
  have hp : 0 ≤ (1 + t) ^ n := by positivity
  by_cases hc : 1 - n * t ≤ 0
  · nlinarith
  · calc (1 + t) ^ n * (1 - n * t) ≤ (1 + t) ^ n * (1 - t) ^ n := by
          apply mul_le_mul_of_nonneg_left _ hp
          have : 1 + n * (-t) = 1 - n * t := by ring
          rw [← this]; simpa [sub_eq_add_neg] using h1
      _ = (1 - t ^ 2) ^ n := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- The key numerical inequality `L (M + 1)^{2L} < (L + 2)(M − 1)^{2L}` for `M = 2L(L+2) + 3`. -/
theorem mob_key (L : ℕ) (hL : 1 ≤ L) :
    (L : ℝ) * (mobM L + 1) ^ (2 * L) < (L + 2) * (mobM L - 1) ^ (2 * L) := by
  set A : ℝ := (L + 1) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hM1 : mobM L + 1 = 2 * (A + 1) := by simp only [mobM, hA]; ring
  have hM2 : mobM L - 1 = 2 * A := by simp only [mobM, hA]; ring
  rw [hM1, hM2, mul_pow, mul_pow]
  have h2 : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  suffices h : (L : ℝ) * (A + 1) ^ (2 * L) < (L + 2) * A ^ (2 * L) by nlinarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have ht1 : 1 / A ≤ 1 := by rw [div_le_one hA0]; nlinarith
  have hb := bernoulli_upper (1 / A) (by positivity) ht1 (2 * L)
  set P := (A + 1) ^ (2 * L)
  set Q := A ^ (2 * L)
  have hQ : 0 < Q := by positivity
  have e : (1 + 1 / A) ^ (2 * L) = P / Q := by
    rw [show 1 + 1 / A = (A + 1) / A by field_simp, div_pow]
  rw [e] at hb
  have hPQ : P * (A - 2 * L) ≤ Q * A := by
    have hAQ : 0 < Q * A := by positivity
    have : P / Q * (1 - ((2 * L : ℕ) : ℝ) * (1 / A)) * (Q * A) ≤ 1 * (Q * A) :=
      mul_le_mul_of_nonneg_right hb hAQ.le
    have e2 : P / Q * (1 - ((2 * L : ℕ) : ℝ) * (1 / A)) * (Q * A) = P * (A - 2 * L) := by
      push_cast; field_simp
    rw [e2, one_mul] at this
    exact this
  have hAL : A - 2 * L = (L : ℝ) ^ 2 + 1 := by rw [hA]; ring
  rw [hAL] at hPQ
  have hden : (0 : ℝ) < (L : ℝ) ^ 2 + 1 := by positivity
  have h3 : (L : ℝ) * P * ((L : ℝ) ^ 2 + 1) ≤ L * (Q * A) := by
    have := mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ L)
    linarith
  have h4 : (L : ℝ) * (Q * A) < (L + 2) * Q * ((L : ℝ) ^ 2 + 1) := by
    have : (L : ℝ) * A < (L + 2) * ((L : ℝ) ^ 2 + 1) := by rw [hA]; nlinarith
    nlinarith
  have h5 : (L : ℝ) * P * ((L : ℝ) ^ 2 + 1) < (L + 2) * Q * ((L : ℝ) ^ 2 + 1) := h3.trans_lt h4
  have := lt_of_mul_lt_mul_right h5 hden.le
  linarith

theorem choose_le_below_middle (L k : ℕ) (hk : k ≤ L - 1) :
    (2 * L + 1).choose k ≤ (2 * L + 1).choose (L - 1) := by
  have key : ∀ d, k + d ≤ L - 1 → (2 * L + 1).choose k ≤ (2 * L + 1).choose (k + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans ?_
      rw [show k + (d + 1) = k + d + 1 by omega]
      exact Nat.choose_le_succ_of_lt_half_left (by omega)
  have := key (L - 1 - k) (by omega)
  rwa [show k + (L - 1 - k) = L - 1 by omega] at this

/-- **The tie is broken.** Every grid point of parity different from `L` has transformed mass strictly below the
transformed mass of the central point `L`. -/
theorem mobMass_lt_center (L k : ℕ) (hL : 1 ≤ L) (hk : k ≤ 2 * L + 1) (hpar : k % 2 ≠ L % 2) :
    mobMass L k < mobMass L L := by
  have hM := mobM_ge L
  have hbk := grid_bounds L k hk
  have hbL := grid_bounds L L (by omega)
  have hCL : (0 : ℝ) < ((2 * L + 1).choose L : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2L : 2 * L ≠ 0 := by omega
  unfold mobMass
  rcases lt_or_gt_of_ne (show k ≠ L by rintro rfl; exact hpar rfl) with hlt | hgt
  · -- `k ≤ L − 1`: binomial ratio `L/(L+2)` against factor ratio `((M+1)/(M-1))^{2L}`
    have hk1 : k ≤ L - 1 := by omega
    have hC : ((2 * L + 1).choose k : ℝ) ≤ ((2 * L + 1).choose (L - 1) : ℝ) := by
      exact_mod_cast choose_le_below_middle L k hk1
    have hrel : ((2 * L + 1).choose (L - 1) : ℝ) * (L + 2) = ((2 * L + 1).choose L : ℝ) * L := by
      have h := Nat.choose_succ_right_eq (2 * L + 1) (L - 1)
      rw [show L - 1 + 1 = L by omega, show 2 * L + 1 - (L - 1) = L + 2 by omega] at h
      have h' : ((2 * L + 1).choose L : ℝ) * L = ((2 * L + 1).choose (L - 1) : ℝ) * (L + 2) := by
        exact_mod_cast h
      linarith
    have hfk : (mobM L - gridNode L k) ^ (2 * L) ≤ (mobM L + 1) ^ (2 * L) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hfL : (mobM L - 1) ^ (2 * L) ≤ (mobM L - gridNode L L) ^ (2 * L) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hkey := mob_key L hL
    have hCm : (0 : ℝ) ≤ ((2 * L + 1).choose (L - 1) : ℝ) := by positivity
    have step1 : ((2 * L + 1).choose k : ℝ) * (mobM L - gridNode L k) ^ (2 * L) ≤
        ((2 * L + 1).choose (L - 1) : ℝ) * (mobM L + 1) ^ (2 * L) :=
      mul_le_mul hC hfk (pow_nonneg (by linarith) _) hCm
    have step2 : ((2 * L + 1).choose (L - 1) : ℝ) * (mobM L + 1) ^ (2 * L) <
        ((2 * L + 1).choose L : ℝ) * (mobM L - 1) ^ (2 * L) := by
      have hL2 : (0 : ℝ) < L + 2 := by positivity
      rw [← mul_lt_mul_iff_of_pos_right hL2]
      calc ((2 * L + 1).choose (L - 1) : ℝ) * (mobM L + 1) ^ (2 * L) * (L + 2)
          = ((2 * L + 1).choose L : ℝ) * ((L : ℝ) * (mobM L + 1) ^ (2 * L)) := by
            rw [mul_right_comm, hrel]; ring
        _ < ((2 * L + 1).choose L : ℝ) * ((L + 2) * (mobM L - 1) ^ (2 * L)) :=
            mul_lt_mul_of_pos_left hkey hCL
        _ = _ := by ring
    exact step1.trans_lt (step2.trans_le (mul_le_mul_of_nonneg_left hfL hCL.le))
  · -- `k > L`: binomial at most the middle, factor strictly smaller
    have hC : ((2 * L + 1).choose k : ℝ) ≤ ((2 * L + 1).choose L : ℝ) := by
      have := Nat.choose_le_middle k (2 * L + 1)
      rw [show (2 * L + 1) / 2 = L by omega] at this
      exact_mod_cast this
    have hx := gridNode_lt L L k hgt
    have hf : (mobM L - gridNode L k) ^ (2 * L) < (mobM L - gridNode L L) ^ (2 * L) :=
      pow_lt_pow_left₀ (by linarith) (by linarith) h2L
    have hfk0 : 0 ≤ (mobM L - gridNode L k) ^ (2 * L) := by
      have : 0 ≤ mobM L - gridNode L k := by linarith
      positivity
    calc ((2 * L + 1).choose k : ℝ) * (mobM L - gridNode L k) ^ (2 * L)
        ≤ ((2 * L + 1).choose L : ℝ) * (mobM L - gridNode L k) ^ (2 * L) :=
          mul_le_mul_of_nonneg_right hC hfk0
      _ < _ := mul_lt_mul_of_pos_left hf hCL

/-- The two normalised transformed rules for `K = L + 1`. -/
noncomputable def mobZ (L : ℕ) : ℝ := ∑ i ∈ range (L + 1), mobMass L (2 * i + 1)

theorem mobZ_eq (L : ℕ) : mobZ L = ∑ i ∈ range (L + 1), mobMass L (2 * i) := by
  have := mob_matched_moments L 0 (by omega)
  unfold mobZ
  simpa only [pow_zero, mul_one] using this

theorem mobZ_pos (L : ℕ) : 0 < mobZ L := by
  unfold mobZ
  exact sum_pos (fun i hi => mobMass_pos L _ (by have := mem_range.1 hi; omega)) nonempty_range_add_one

/-- **Lemma everyK (explicit construction), `K = L + 1`.** -/
theorem lemma_everyK_succ (L : ℕ) (hL : 1 ≤ L) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin (L + 1) → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * (L + 1) - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      ∀ hne : (univ : Finset (Fin (L + 1))).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂ := by
  have hZ := mobZ_pos L
  -- odd and even rules
  let so : Fin (L + 1) → ℝ := fun i => mobNode L (2 * i + 1)
  let se : Fin (L + 1) → ℝ := fun i => mobNode L (2 * i)
  let wo : Fin (L + 1) → ℝ := fun i => mobMass L (2 * i + 1) / mobZ L
  let we : Fin (L + 1) → ℝ := fun i => mobMass L (2 * i) / mobZ L
  have hso : StrictMono so := fun i j hij => mobNode_lt L _ _ (by
    have : (i : ℕ) < j := hij; omega) (by have := j.isLt; omega)
  have hse : StrictMono se := fun i j hij => mobNode_lt L _ _ (by
    have : (i : ℕ) < j := hij; omega) (by have := j.isLt; omega)
  have hsob : ∀ i, |so i| ≤ 1 := fun i => mobNode_abs L _ (by have := i.isLt; omega)
  have hseb : ∀ i, |se i| ≤ 1 := fun i => mobNode_abs L _ (by have := i.isLt; omega)
  have hwo : ∀ i, 0 < wo i := fun i => div_pos (mobMass_pos L _ (by have := i.isLt; omega)) hZ
  have hwe : ∀ i, 0 < we i := fun i => div_pos (mobMass_pos L _ (by have := i.isLt; omega)) hZ
  have hmo : ∑ i, wo i = 1 := by
    simp only [wo]
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun i => mobMass L (2 * i + 1)) (L + 1)]
    exact div_self hZ.ne'
  have hme : ∑ i, we i = 1 := by
    simp only [we]
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun i => mobMass L (2 * i)) (L + 1), ← mobZ_eq]
    exact div_self hZ.ne'
  have hmom : ∀ j < 2 * (L + 1) - 1, ∑ i, wo i * so i ^ j = ∑ i, we i * se i ^ j := by
    intro j hj
    simp only [wo, we, so, se, div_mul_eq_mul_div]
    rw [← sum_div, ← sum_div,
      Fin.sum_univ_eq_sum_range (fun i => mobMass L (2 * i + 1) * mobNode L (2 * i + 1) ^ j) (L + 1),
      Fin.sum_univ_eq_sum_range (fun i => mobMass L (2 * i) * mobNode L (2 * i) ^ j) (L + 1),
      mob_matched_moments L j (by omega)]
  rcases Nat.even_or_odd L with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
  · -- `L = 2 i₀` is even: the centre is in the even rule
    refine ⟨so, wo, se, we, hso, hse, hsob, hseb, hwo, hwe, hmo, hme, hmom, fun hne => ?_⟩
    have hi₀L : i₀ < L + 1 := by omega
    have hcen : we ⟨i₀, hi₀L⟩ = mobMass L L / mobZ L := by
      simp only [we]; congr 2; omega
    rw [sup'_lt_iff]
    intro i _
    refine lt_of_lt_of_le ?_ (le_sup' we (mem_univ ⟨i₀, hi₀L⟩))
    rw [hcen]
    exact div_lt_div_of_pos_right (mobMass_lt_center L _ hL (by have := i.isLt; omega) (by omega)) hZ
  · -- `L = 2 i₀ + 1` is odd: the centre is in the odd rule; swap
    refine ⟨se, we, so, wo, hse, hso, hseb, hsob, hwe, hwo, hme, hmo,
      fun j hj => (hmom j hj).symm, fun hne => ?_⟩
    have hi₀L : i₀ < L + 1 := by omega
    have hcen : wo ⟨i₀, hi₀L⟩ = mobMass L L / mobZ L := by
      simp only [wo]; congr 2; omega
    rw [sup'_lt_iff]
    intro i _
    refine lt_of_lt_of_le ?_ (le_sup' wo (mem_univ ⟨i₀, hi₀L⟩))
    rw [hcen]
    exact div_lt_div_of_pos_right (mobMass_lt_center L _ hL (by have := i.isLt; omega) (by omega)) hZ

/-- **Lemma everyK.** For every `K ≥ 2` there are two `K`-point rules with strictly increasing nodes in `[-1, 1]`,
positive weights of unit mass and equal moments of every degree `≤ 2K − 2`, whose largest weights differ
(`max ω¹ < max ω²`). -/
theorem lemma_everyK (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      ∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂ := by
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  exact lemma_everyK_succ L (by omega)

/-- The body of Proposition 7.2(ii) for any pair of rules with the listed properties. -/
theorem halt_of_rules (K : ℕ) (hK : 2 ≤ K) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ)
    (hb1 : ∀ i, |s₁ i| ≤ 1) (hb2 : ∀ i, |s₂ i| ≤ 1) (hp1 : ∀ i, 0 < ω₁ i) (hp2 : ∀ i, 0 < ω₂ i)
    (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j)
    (hmax : ∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) :
      ∀ (a κ W μ s rc : ℝ), 0 < κ → 0 < W → 0 < μ → 0 ≤ rc → rc < 1 → |a| + κ * (W / μ) ≤ s → s < 1 →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rc + Δ * s₁ i) → (∀ i, 1 - rate' i = rc + Δ * s₂ i) →
        (∀ i, q i * rate i = W * ω₁ i) → (∀ i, q' i * rate' i = W * ω₂ i) →
        ∀ hne : (univ : Finset (Fin K)).Nonempty,
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
        econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
        (∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
          sbar < econBudget a κ q - κ * univ.sup' hne q →
          econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
          ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ (4 * K) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N) := by
  intro a κ W μ s rc hκ hW hμ hrc hrc1 hs hs1'
  have hne0 : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨δ, hδ, hpos⟩ := p1_targetK_margin_eventually_pos (2 * K - 1) (by omega)
    (by linarith : (0 : ℝ) < 1 - rc) (hmax hne0)
  refine ⟨δ, hδ, ?_⟩
  intro Δ hΔ hΔδ hwin q rate q' rate' hr hr' hq hq' hne
  have h := prop_7_2_ii_halt_matched hne s₁ ω₁ s₂ ω₂ hb1 hb2 (fun i => (hp1 i).le) (fun i => (hp2 i).le)
    hs1 hs2 hmom a κ W μ s rc Δ hκ hW hμ hΔ hrc hwin hs hs1' q rate q' rate' hr hr' hq hq'
  obtain ⟨hgap, -, hsep, hpas, hres⟩ := h
  obtain ⟨hlt, hint⟩ := hsep (hpos Δ hΔ.le hΔδ)
  have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
  have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
  refine ⟨hgap, hlt, hint, fun M T v hv A hA h1 h0 => ?_, fun N T v hv A hA h0 h1 => ?_⟩
  · have := hpas M T v hv A hA h1 h0; rwa [e1, e2] at this
  · have := hres N T v hv A hA h0 h1; rwa [e1, e2] at this


/-- **Proposition 7.2(ii) (halting the largest group), every `K ≥ 2`, unconditional.** The rules of
`lemma_everyK` depend only on `K`. For all primitives with stability `|a| + κ W/μ ≤ s < 1` and `0 ≤ r_c < 1` there
is `δ > 0` such that for every spacing `0 < Δ < δ` (with memories `r_c + Δ s ⊂ [0, 1 − μ]`): the budgets differ by
at most `2κWΔ^{2K−1}/μ^{2K}`; the largest weights differ by the fixed amount `max ω² − max ω¹ > 0`; the post-halt
budgets are strictly ordered and every ceiling between them is met by halting the largest group in economy 2 and
breached in economy 1; deciding which with both error probabilities at most `1/4` needs `T ≥ c Δ^{-(4K-2)}`
passive observations and `N ≥ c' σ² Δ^{-(4K-2)}` reset records. -/
theorem prop_7_2_ii_halt_everyK (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      (∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) ∧
      ∀ (a κ W μ s rc : ℝ), 0 < κ → 0 < W → 0 < μ → 0 ≤ rc → rc < 1 → |a| + κ * (W / μ) ≤ s → s < 1 →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rc + Δ * s₁ i) → (∀ i, 1 - rate' i = rc + Δ * s₂ i) →
        (∀ i, q i * rate i = W * ω₁ i) → (∀ i, q' i * rate' i = W * ω₂ i) →
        ∀ hne : (univ : Finset (Fin K)).Nonempty,
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
        econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
        (∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
          sbar < econBudget a κ q - κ * univ.sup' hne q →
          econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
          ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ (4 * K) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N) := by
  obtain ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax⟩ := lemma_everyK K hK
  exact ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax,
    halt_of_rules K hK s₁ ω₁ s₂ ω₂ hb1 hb2 hp1 hp2 hs1 hs2 hmom hmax⟩

end Paper1Revision41
