import PublicationRevision38

/-!
# Paper 1, Revision 38h: Main Theorem 7.4(ii) without the interior-memory hypothesis

`main_theorem_7_4_ii_general` replaces the hypothesis "one group has memory strictly inside
`(0, b)`" of Revision 38 by "one group has positive memory and one group has memory below
`b`", i.e. the reference population is concentrated neither at memory `0` nor at memory `b`.
The new case (two distinct memories, possibly both endpoints) uses sign-free corrections on two
reference atoms (`equal_mass_pair_two_atoms`).
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open Matrix
open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision35

namespace Paper1Revision38


section Pair2

variable {ι : Type*} [DecidableEq ι]

/-- Effective masses with sign-free corrections at two reference atoms. -/
noncomputable def pairMass2 (m0 : ι → ℝ) (i1 i2 : ι) (β1 β2 : ℝ) (q : ℝ → ℝ) : ι ⊕ ℝ → ℝ
  | Sum.inl i => m0 i + (if i = i1 then β1 else 0) + (if i = i2 then β2 else 0)
  | Sum.inr x => q x

theorem pairMass2_sum (s0 : Finset ι) (S : Finset ℝ) (m0 r0 : ι → ℝ) (i1 i2 : ι)
    (hi1 : i1 ∈ s0) (hi2 : i2 ∈ s0) (β1 β2 : ℝ) (q : ℝ → ℝ) (f : ℝ → ℝ) :
    (∑ k ∈ s0.disjSum S, pairMass2 m0 i1 i2 β1 β2 q k * f (pairMemory r0 k)) =
      (∑ i ∈ s0, m0 i * f (r0 i)) + β1 * f (r0 i1) + β2 * f (r0 i2) + ∑ x ∈ S, q x * f x := by
  rw [Finset.sum_disjSum]
  simp only [pairMass2, pairMemory, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', hi1, hi2, ite_true]

omit [DecidableEq ι] in
theorem refMass_sum' (s0 : Finset ι) (S : Finset ℝ) (m0 r0 : ι → ℝ) (f : ℝ → ℝ) :
    (∑ k ∈ s0.disjSum S, refMass m0 k * f (pairMemory r0 k)) = ∑ i ∈ s0, m0 i * f (r0 i) := by
  rw [Finset.sum_disjSum]
  simp [refMass, pairMemory]

theorem pairMass2_tv (s0 : Finset ι) (S : Finset ℝ) (m0 : ι → ℝ) (i1 i2 : ι)
    (hi1 : i1 ∈ s0) (hi2 : i2 ∈ s0) (β1 β2 : ℝ) (q : ℝ → ℝ) :
    (∑ k ∈ s0.disjSum S, |pairMass2 m0 i1 i2 β1 β2 q k - refMass m0 k|) ≤
      |β1| + |β2| + ∑ x ∈ S, |q x| := by
  rw [Finset.sum_disjSum]
  simp only [pairMass2, refMass, sub_zero]
  have h1 : (∑ i ∈ s0, |m0 i + (if i = i1 then β1 else 0) + (if i = i2 then β2 else 0) - m0 i|)
      ≤ |β1| + |β2| := by
    calc _ ≤ ∑ i ∈ s0, (|(if i = i1 then β1 else 0)| + |(if i = i2 then β2 else 0)|) := by
          apply Finset.sum_le_sum; intro i _
          rw [show m0 i + (if i = i1 then β1 else 0) + (if i = i2 then β2 else 0) - m0 i =
            (if i = i1 then β1 else 0) + (if i = i2 then β2 else 0) by ring]
          exact abs_add_le _ _
      _ = |β1| + |β2| := by
          rw [Finset.sum_add_distrib]
          simp only [apply_ite (fun x : ℝ => |x|), abs_zero, Finset.sum_ite_eq', hi1, hi2,
            ite_true]
  linarith

/-- The exact-root pair when the reference population has two distinct memories: the
correction is placed, with free signs, on the two reference atoms. -/
theorem equal_mass_pair_two_atoms (s0 : Finset ι) (m0 r0 : ι → ℝ) (b z : ℝ) (hz : b < z)
    (hz1 : z ≤ 1) (hr : ∀ i ∈ s0, r0 i ∈ Icc 0 b) (i1 i2 : ι) (hi1 : i1 ∈ s0) (hi2 : i2 ∈ s0)
    (hne : r0 i1 ≠ r0 i2)
    (S : Finset ℝ) (ν : ℝ → ℝ) (hS : ∀ x ∈ S, x ∈ Icc 0 b)
    (hsum : (∑ x ∈ S, ν x) = 0) (Bv : ℝ) (hBv : (∑ x ∈ S, |ν x|) ≤ Bv)
    (hsmall1 : (1 + 2 / ((z - b) * |r0 i1 - r0 i2|)) * Bv ≤ m0 i1)
    (hsmall2 : (2 / ((z - b) * |r0 i1 - r0 i2|)) * Bv ≤ m0 i2) :
    ∃ (T : Finset (ι ⊕ ℝ)) (mP mM : ι ⊕ ℝ → ℝ),
      (∀ i, Sum.inl i ∈ T → i ∈ s0) ∧
      (∀ k ∈ T, pairMemory r0 k ∈ Icc 0 b) ∧
      (∀ k ∈ T, (∀ i, k = Sum.inl i → 0 ≤ m0 i) → 0 ≤ mP k ∧ 0 ≤ mM k) ∧
      (∀ f : ℝ → ℝ, (∑ k ∈ T, mP k * f (pairMemory r0 k)) -
          (∑ k ∈ T, mM k * f (pairMemory r0 k)) = ∑ x ∈ S, ν x * f x) ∧
      (∑ k ∈ T, mP k) = (∑ i ∈ s0, m0 i) ∧ (∑ k ∈ T, mM k) = (∑ i ∈ s0, m0 i) ∧
      finiteStieltjes T mM (pairMemory r0) z = finiteStieltjes s0 m0 r0 z ∧
      (∀ f : ℝ → ℝ, (∑ k ∈ T, refMass m0 k * f (pairMemory r0 k)) =
          ∑ i ∈ s0, m0 i * f (r0 i)) ∧
      (∑ k ∈ T, |mP k - refMass m0 k|) ≤ (2 + 2 * (2 / ((z - b) * |r0 i1 - r0 i2|))) * Bv ∧
      (∑ k ∈ T, |mM k - refMass m0 k|) ≤ (2 + 2 * (2 / ((z - b) * |r0 i1 - r0 i2|))) * Bv := by
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = r0 i1 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = r0 i2 := ⟨_, rfl⟩
  rw [← hP1, ← hP2] at hne hsmall1 hsmall2 ⊢
  have hP1m : P1 ∈ Icc 0 b := hP1 ▸ hr i1 hi1
  have hP2m : P2 ∈ Icc 0 b := hP2 ▸ hr i2 hi2
  have hd0 : 0 < |P1 - P2| := abs_pos.2 (sub_ne_zero.2 hne)
  have hzb : 0 < z - b := by linarith
  have hz1' : 0 < z - P1 := by linarith [hP1m.2]
  have hz2' : 0 < z - P2 := by linarith [hP2m.2]
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ, Cβ = 2 / ((z - b) * |P1 - P2|) := ⟨_, rfl⟩
  rw [← hCβ] at hsmall1 hsmall2 ⊢
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; positivity
  let p : ℝ → ℝ := fun x => max (ν x) 0
  let n : ℝ → ℝ := fun x => max (-ν x) 0
  have hp0 (x : ℝ) : 0 ≤ p x := le_max_right _ _
  have hn0 (x : ℝ) : 0 ≤ n x := le_max_right _ _
  have hpn (x : ℝ) : p x - n x = ν x ∧ p x + n x = |ν x| := by
    rcases le_total 0 (ν x) with h | h
    · simp [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [p, n, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
  obtain ⟨u, hudef⟩ : ∃ u, u = ∑ x ∈ S, p x := ⟨_, rfl⟩
  have hun : (∑ x ∈ S, n x) = u := by
    have h := hsum
    simp_rw [← fun x => (hpn x).1, Finset.sum_sub_distrib] at h
    linarith
  have hu0 : 0 ≤ u := hudef ▸ Finset.sum_nonneg fun x _ => hp0 x
  have huB : u ≤ Bv := by
    have h2 : 2 * u = ∑ x ∈ S, |ν x| := by
      simp_rw [← fun x => (hpn x).2, Finset.sum_add_distrib, hun, ← hudef]; ring
    linarith
  obtain ⟨g, hgdef⟩ : ∃ g, g = ∑ x ∈ S, n x / (z - x) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hgdef ▸ Finset.sum_nonneg fun x hx => div_nonneg (hn0 x)
    (by linarith [(hS x hx).2])
  have hgu : g ≤ u / (z - b) := by
    rw [hgdef, ← hun, Finset.sum_div]
    apply Finset.sum_le_sum
    intro x hx
    exact div_le_div_of_nonneg_left (hn0 x) hzb (by linarith [(hS x hx).2])
  obtain ⟨e, hedef⟩ : ∃ e, e = u / (z - P1) - g := ⟨_, rfl⟩
  have he : |e| ≤ 2 * u / (z - b) := by
    have h1 : u / (z - P1) ≤ u / (z - b) :=
      div_le_div_of_nonneg_left hu0 hzb (by linarith [hP1m.2])
    have h2 : 2 * u / (z - b) = 2 * (u / (z - b)) := by ring
    have h3 : 0 ≤ u / (z - P1) := by positivity
    have h4 : 0 ≤ u / (z - b) := by positivity
    rw [hedef, abs_le, h2]; constructor <;> linarith
  obtain ⟨det, hdet⟩ : ∃ det, det = 1 / (z - P2) - 1 / (z - P1) := ⟨_, rfl⟩
  have hdet_bd : |P1 - P2| ≤ |det| := by
    have heq : det = (P2 - P1) / ((z - P2) * (z - P1)) := by rw [hdet]; field_simp; ring
    have hprod : (z - P2) * (z - P1) ≤ 1 := by
      have := mul_le_mul (show z - P2 ≤ 1 by linarith [hP2m.1])
        (show z - P1 ≤ 1 by linarith [hP1m.1]) hz1'.le zero_le_one
      linarith
    rw [heq, abs_div, abs_of_pos (mul_pos hz2' hz1'), le_div_iff₀ (mul_pos hz2' hz1'),
      abs_sub_comm P2 P1]
    calc |P1 - P2| * ((z - P2) * (z - P1)) ≤ |P1 - P2| * 1 :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = |P1 - P2| := mul_one _
  obtain ⟨β2, hβ2⟩ : ∃ β2, β2 = e / det := ⟨_, rfl⟩
  have hβ2bd : |β2| ≤ Cβ * u := by
    rw [hβ2, abs_div, div_le_iff₀ (hd0.trans_le hdet_bd)]
    calc |e| ≤ 2 * u / (z - b) := he
      _ = Cβ * u * |P1 - P2| := by rw [hCβ]; field_simp
      _ ≤ Cβ * u * |det| := mul_le_mul_of_nonneg_left hdet_bd (by positivity)
  obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = -u - β2 := ⟨_, rfl⟩
  have hβ1bd : |β1| ≤ u + Cβ * u := by
    rw [hβ1]
    calc |-u - β2| ≤ |-u| + |β2| := abs_sub _ _
      _ ≤ u + Cβ * u := by rw [abs_neg, abs_of_nonneg hu0]; linarith
  obtain ⟨_, hmass, hst⟩ := correction_solution P1 P2 z u g hne hz1'.ne' hz2'.ne'
  rw [← hdet, ← hedef, ← hβ2, ← hβ1] at hmass hst
  have hi12 : i1 ≠ i2 := fun h => hne (by rw [hP1, hP2, h])
  refine ⟨s0.disjSum S, pairMass2 m0 i1 i2 β1 β2 p, pairMass2 m0 i1 i2 β1 β2 n,
    fun i hi => Finset.inl_mem_disjSum.1 hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases k with i | x
    · exact hr i (Finset.inl_mem_disjSum.1 hk)
    · exact hS x (Finset.inr_mem_disjSum.1 hk)
  · intro k hk hpos
    rcases k with i | x
    · have hm := hpos i rfl
      have hval : 0 ≤ m0 i + (if i = i1 then β1 else 0) + (if i = i2 then β2 else 0) := by
        have hCu : Cβ * u ≤ Cβ * Bv := mul_le_mul_of_nonneg_left huB hCβ0
        by_cases h1 : i = i1
        · simp only [h1, hi12, ↓reduceIte, add_zero]
          have := (abs_le.1 hβ1bd).1
          linarith
        · by_cases h2 : i = i2
          · simp only [h2, hi12.symm, ↓reduceIte, add_zero]
            have := (abs_le.1 hβ2bd).1
            linarith
          · simp only [h1, h2, ↓reduceIte, add_zero]; linarith
      exact ⟨hval, hval⟩
    · exact ⟨hp0 x, hn0 x⟩
  · intro f
    rw [pairMass2_sum s0 S m0 r0 i1 i2 hi1 hi2 β1 β2 p f,
      pairMass2_sum s0 S m0 r0 i1 i2 hi1 hi2 β1 β2 n f]
    rw [show (∑ x ∈ S, ν x * f x) = ∑ x ∈ S, (p x * f x - n x * f x) by
      apply Finset.sum_congr rfl; intro x _; rw [← (hpn x).1]; ring, Finset.sum_sub_distrib]
    ring
  · have h := pairMass2_sum s0 S m0 r0 i1 i2 hi1 hi2 β1 β2 p (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← hudef]; linarith
  · have h := pairMass2_sum s0 S m0 r0 i1 i2 hi1 hi2 β1 β2 n (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hun]; linarith
  · have h := pairMass2_sum s0 S m0 r0 i1 i2 hi1 hi2 β1 β2 n (fun x => 1 / (z - x))
    unfold finiteStieltjes
    simp only [mul_one_div] at h
    rw [h, ← hgdef, ← hP1, ← hP2]
    linarith [hst]
  · exact refMass_sum' s0 S m0 r0
  · refine (pairMass2_tv s0 S m0 i1 i2 hi1 hi2 β1 β2 p).trans ?_
    have h2 : (∑ x ∈ S, |p x|) = u := by
      rw [hudef]; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hp0 x)
    rw [h2]; nlinarith
  · refine (pairMass2_tv s0 S m0 i1 i2 hi1 hi2 β1 β2 n).trans ?_
    have h2 : (∑ x ∈ S, |n x|) = u := by
      rw [← hun]; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hn0 x)
    rw [h2]; nlinarith

end Pair2


/-- A provider of exact-root equal-mass pairs for a reference effective measure: for every
small centered signed direction it returns two nonnegative effective measures differing by
the direction, with the reference mass, the reference Stieltjes value at `z` for the minus
measure, and total variation `Cm` times the variation of the direction. -/
def PairProvider {ι : Type*} (s0 : Finset ι) (m0 r0 : ι → ℝ) (b z : ℝ) : Prop :=
  ∃ τp > 0, ∃ Cm > 0, ∀ (S : Finset ℝ) (ν : ℝ → ℝ) (Bv : ℝ),
    (∀ x ∈ S, x ∈ Icc 0 b) → (∀ x ∉ S, ν x = 0) → (∑ x ∈ S, ν x) = 0 →
    (∑ x ∈ S, |ν x|) ≤ Bv → Bv ≤ τp →
    ∃ (T : Finset (ι ⊕ ℝ)) (mP mM : ι ⊕ ℝ → ℝ),
      (∀ i, Sum.inl i ∈ T → i ∈ s0) ∧
      (∀ k ∈ T, pairMemory r0 k ∈ Icc 0 b) ∧
      (∀ k ∈ T, 0 ≤ mP k ∧ 0 ≤ mM k) ∧
      (∀ f : ℝ → ℝ, (∑ k ∈ T, mP k * f (pairMemory r0 k)) -
          (∑ k ∈ T, mM k * f (pairMemory r0 k)) = ∑ x ∈ S, ν x * f x) ∧
      (∑ k ∈ T, mP k) = (∑ i ∈ s0, m0 i) ∧ (∑ k ∈ T, mM k) = (∑ i ∈ s0, m0 i) ∧
      finiteStieltjes T mM (pairMemory r0) z = finiteStieltjes s0 m0 r0 z ∧
      (∀ f : ℝ → ℝ, (∑ k ∈ T, refMass m0 k * f (pairMemory r0 k)) =
          ∑ i ∈ s0, m0 i * f (r0 i)) ∧
      (∑ k ∈ T, |mP k - refMass m0 k|) ≤ Cm * Bv ∧
      (∑ k ∈ T, |mM k - refMass m0 k|) ≤ Cm * Bv

/-- A reference population that is neither concentrated at memory `0` nor at memory `b`
has exact-root pairs: either it has two distinct memories (corrections on two reference
atoms) or its single memory is interior (correction on that atom and at an endpoint). -/
theorem pair_provider_of_nondegenerate {ι : Type*} [DecidableEq ι] (s0 : Finset ι)
    (m0 r0 : ι → ℝ) (b z : ℝ) (hz : b < z) (hz1 : z ≤ 1) (hr : ∀ i ∈ s0, r0 i ∈ Icc 0 b)
    (hm0 : ∀ i ∈ s0, 0 < m0 i) (i j : ι) (hi : i ∈ s0) (hj : j ∈ s0) (hri : 0 < r0 i)
    (hrj : r0 j < b) : PairProvider s0 m0 r0 b z := by
  have hzb : 0 < z - b := by linarith
  by_cases h : r0 i = r0 j
  · have hr1 : r0 i ∈ Ioo 0 b := ⟨hri, h ▸ hrj⟩
    have hdm : 0 < min (r0 i) (b - r0 i) := lt_min hr1.1 (by linarith [hr1.2])
    have hC : 0 ≤ 2 / ((z - b) * min (r0 i) (b - r0 i)) := by positivity
    refine ⟨m0 i / (1 + 2 / ((z - b) * min (r0 i) (b - r0 i))), by
      have := hm0 i hi; positivity,
      2 + 2 * (2 / ((z - b) * min (r0 i) (b - r0 i))), by positivity, ?_⟩
    intro S ν Bv hS hν0 hsum hBv hτ
    obtain ⟨T, mP, mM, hinl, hmem, hpos, hdiff, hmP, hmM, hst, href, htvP, htvM⟩ :=
      equal_mass_pair_exact s0 m0 r0 b z hz hz1 hr i hi hr1 S ν hS hν0 hsum Bv hBv
        (by rw [le_div_iff₀ (by positivity)] at hτ; linarith)
    exact ⟨T, mP, mM, hinl, hmem, fun k hk => hpos k hk (fun i' hi' => by
      subst hi'; exact (hm0 i' (hinl i' hk)).le), hdiff, hmP, hmM, hst, href, htvP, htvM⟩
  · have hd : 0 < |r0 i - r0 j| := abs_pos.2 (sub_ne_zero.2 h)
    have hC : 0 ≤ 2 / ((z - b) * |r0 i - r0 j|) := by positivity
    refine ⟨min (m0 i) (m0 j) / (1 + 2 / ((z - b) * |r0 i - r0 j|)), by
      have := lt_min (hm0 i hi) (hm0 j hj); positivity,
      2 + 2 * (2 / ((z - b) * |r0 i - r0 j|)), by positivity, ?_⟩
    intro S ν Bv hS hν0 hsum hBv hτ
    have hBv0 : 0 ≤ Bv := (Finset.sum_nonneg fun x _ => abs_nonneg (ν x)).trans hBv
    rw [le_div_iff₀ (by positivity)] at hτ
    obtain ⟨T, mP, mM, hinl, hmem, hpos, hdiff, hmP, hmM, hst, href, htvP, htvM⟩ :=
      equal_mass_pair_two_atoms s0 m0 r0 b z hz hz1 hr i j hi hj h S ν hS hsum Bv hBv
        (by linarith [min_le_left (m0 i) (m0 j)])
        (by have := min_le_right (m0 i) (m0 j); nlinarith)
    exact ⟨T, mP, mM, hinl, hmem, fun k hk => hpos k hk (fun i' hi' => by
      subst hi'; exact (hm0 i' (hinl i' hk)).le), hdiff, hmP, hmM, hst, href, htvP, htvM⟩


set_option maxHeartbeats 1600000 in
/-- **Main Theorem 7.4(ii), deterministic part.** From a reference population in the class
with strict margins, a pair provider and `Q'(z0) ≠ 0`, every small centered signed
direction `ν` on `[0, b]` with `G_ν(z0) > 0` yields two finite populations in the class with
halved margins, within total variation `Ctv |ν|` of the reference, whose taps differ by
`(κ*(D)) k_j(ν)`, and whose post-cut budgets differ by at least
`Cg G_ν(z0) - Ce (√N ‖k(ν)‖ + |ν| b^N)`. -/
theorem slit_pair_alternatives_of_provider {ι : Type*} (s0 : Finset ι) (w0 r0 : ι → ℝ)
    (a t c θ b μ f D z0 δ1 ν κp m : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hb1 : b < 1)
    (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (hb0 : 0 ≤ b) (i1 : ι) (hi1 : i1 ∈ s0)
    (hprov : PairProvider s0 (effectiveMass w0 r0 D a) r0 b z0)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ τs > 0, ∃ Ctv > 0, ∃ Cg > 0, ∃ Ce ≥ 0, ∀ (S : Finset ℝ) (νd : ℝ → ℝ) (Bv Kk : ℝ) (N : ℕ),
      (∀ x ∈ S, x ∈ Icc 0 b) → (∀ x ∉ S, νd x = 0) → (∑ x ∈ S, νd x) = 0 →
      (∑ x ∈ S, |νd x|) ≤ Bv → Bv ≤ τs → 0 < (∑ x ∈ S, νd x / (z0 - x)) →
      Summable (fun j : ℕ => (∑ x ∈ S, νd x * x ^ j) ^ 2) →
      (∑' j : ℕ, (∑ x ∈ S, νd x * x ^ j) ^ 2) ≤ Kk →
      ∃ (T : Finset (ι ⊕ ℝ)) (wP wM : ι ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass a t c θ b f T wP (pairMemory r0) D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClass a t c θ b f T wM (pairMemory r0) D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ k ∈ T, |wP k - refMass w0 k|) ≤ Ctv * Bv ∧
        (∑ k ∈ T, |wM k - refMass w0 k|) ≤ Ctv * Bv ∧
        (∀ j, populationTap T wP (pairMemory r0) D a (dealerImpact a t c D) j -
            populationTap T wM (pairMemory r0) D a (dealerImpact a t c D) j =
            (dealerImpact a t c D / D) * ∑ x ∈ S, νd x * x ^ j) ∧
        Cg * (∑ x ∈ S, νd x / (z0 - x)) - Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) ≤
          |priceCutBudget a RP (finiteStieltjes T wP (pairMemory r0) 1)
              (finiteStieltjes T wP (pairMemory r0) RP) -
            priceCutBudget a z0 (finiteStieltjes T wM (pairMemory r0) 1)
              (finiteStieltjes T wM (pairMemory r0) z0)| := by
  obtain ⟨_, hr0, hD, hpre0, hpre, hz0, hzf, hpost0, hslope0, habove0, hbud0⟩ := hcls
  set I := dealerImpact a t c with hIdef
  set S0 := finiteStieltjes s0 w0 r0 with hS0def
  set m0 := effectiveMass w0 r0 D a with hm0def
  have hDa : 0 < D - a := by linarith [hD.1]
  have hbf : b < f := by linarith
  have hzb : b < z0 := hbf.trans_le hz0.1
  have hw0n : ∀ i ∈ s0, 0 ≤ w0 i := fun i hi => (hw0 i hi).le
  have hWpos : 0 < ∑ i ∈ s0, w0 i :=
    (hw0 i1 hi1).trans_le (Finset.single_le_sum (fun i hi => (hw0 i hi).le) hi1)
  have hSpos (x : ℝ) (hx : x ∈ Icc f 1) : 0 < S0 x :=
    hWpos.trans_le (finite_stieltjes_mass_bounds s0 w0 r0 b μ x hμ (hfμ.trans hx.1) hx.2
      hw0n hr0).1
  have hf1 : f ≤ 1 := hD.1.trans hD.2
  have h1mem : (1:ℝ) ∈ Icc f 1 := ⟨hf1, le_rfl⟩
  have hIpos (x : ℝ) (hx : x ∈ Icc f 1) := dealerImpact_pos a t c f x ha ht hc hf hx
  have hz1 : z0 < 1 := by
    rcases lt_or_eq_of_le hz0.2 with h | h
    · exact h
    · exfalso
      rw [h] at hpost0
      have := mul_pos (mul_pos hθ (hIpos 1 h1mem).1) (hSpos 1 h1mem)
      linarith
  have hD1 : D < 1 := by
    have := mul_pos (hIpos D hD).1 (hSpos D hD); linarith
  have hDz : D < z0 := by
    have hval : D - 1 + θ * I D * S0 D < 0 := by
      have : I D * S0 D = 1 - D := by linarith
      nlinarith
    by_contra hcon
    push Not at hcon
    rcases lt_or_eq_of_le hcon with h | h
    · have := habove0 D ⟨h, hD.2⟩; linarith
    · rw [← h] at hval; linarith
  obtain ⟨rq, hrq, hqloc⟩ := strictDeriv_local_lower (cutQ a t c) _ z0
    (cutQ_hasStrictDerivAt a t c z0 ht ha (hf.trans_le hz0.1) hz1) hQ
  have hm0n : ∀ i ∈ s0, 0 ≤ m0 i := fun i hi => by
    simp only [hm0def, effectiveMass]
    exact div_nonneg (mul_nonneg (hw0n i hi) hDa.le) (by linarith [(hr0 i hi).2, hD.1])
  -- constants
  obtain ⟨τp, hτp, Cm, hCm0, hprovf⟩ := hprov
  set U := (∑ i ∈ s0, w0 i) + 1 with hU
  set LI := c / t + c * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / t ^ 2 with hLI
  have hLI0 : 0 ≤ LI := by positivity
  set K := 1 + θ * ((c / t) * (U / μ ^ 2) + LI * (U / μ)) with hK
  have hK0 : 0 < K := by have : 0 ≤ U := by positivity
                         positivity
  set Q' := deriv (cutQ a t c) z0 with hQ'
  set τ1 := κp * μ * (D - a) * t / (2 * c) with hτ1
  set τ2 := (ν / 2) * (D - a) / (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2))) with hτ2
  set τ3 := m * μ * t / (2 * c) with hτ3
  set τ4 := D - a with hτ4
  set τ5 := S0 1 * μ * (D - a) / 2 with hτ5
  set b2 := rq * ν * (D - a) * (z0 - b) * t / (2 * θ * c) with hb2def
  have hS01 := hSpos 1 h1mem
  have hτ1p : 0 < τ1 := by positivity
  have hτ2p : 0 < τ2 := by
    have : 0 < θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)) := by positivity
    positivity
  have hτ3p : 0 < τ3 := by positivity
  have hτ5p : 0 < τ5 := by positivity
  have hb2p : 0 < b2 := by have := sub_pos.2 hzb; positivity
  set τs := min (min τp b2) (min (min τ1 τ2) (min (min τ3 τ4) τ5) / Cm) with hτs
  have hτsp : 0 < τs := lt_min (lt_min hτp hb2p)
    (div_pos (lt_min (lt_min hτ1p hτ2p) (lt_min (lt_min hτ3p hDa) hτ5p)) hCm0)
  set Cg := θ * (S0 1 / 2) * (|Q'| / 2) * (θ * (z0 * c / 2) * (z0 - D) / (D - a)) / K with hCg
  have hz0p : 0 < z0 := by linarith [hzb]
  have hCgp : 0 < Cg := by
    have : 0 < |Q'| := abs_pos.2 hQ
    have : 0 < z0 - D := sub_pos.2 hDz
    positivity
  set Ce := θ * |cutQ a t c z0| / (D - a) * (1 + 1 / (1 - b)) with hCe
  have hCe0 : 0 ≤ Ce := by have := sub_pos.2 hb1; positivity
  refine ⟨τs, hτsp, Cm / (D - a), by positivity, Cg, hCgp, Ce, hCe0, ?_⟩
  intro S νd Bv Kk N hS hν0 hsum hTV hBv hG hks hK
  have hBv0 : 0 ≤ Bv := (Finset.sum_nonneg fun x _ => abs_nonneg (νd x)).trans hTV
  set τ := Cm * Bv with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  have hτm : τ ≤ min (min τ1 τ2) (min (min τ3 τ4) τ5) := by
    have := hBv.trans (min_le_right _ _)
    rw [le_div_iff₀ hCm0] at this; rw [hτdef]; linarith
  have hτ1' : τ ≤ τ1 := hτm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2' : τ ≤ τ2 := hτm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3' : τ ≤ τ3 := hτm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτ4' : τ ≤ τ4 := hτm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hτ5' : τ ≤ τ5 := hτm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBb1 : Bv ≤ τp := hBv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBb2 : Bv ≤ b2 := hBv.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the pair of effective measures
  obtain ⟨T, mP, mM, hinl, hmem, hpos, hdiff, hmassP, hmassM, hstM, href, htvP, htvM⟩ :=
    hprovf S νd Bv hS hν0 hsum hTV hBb1
  set rr := pairMemory r0 with hrr
  have hmP : ∀ k ∈ T, 0 ≤ mP k := fun k hk => (hpos k hk).1
  have hmM : ∀ k ∈ T, 0 ≤ mM k := fun k hk => (hpos k hk).2
  have hrrb : ∀ k ∈ T, rr k ≤ b := fun k hk => (hmem k hk).2
  have hsp : (c / t) * (τ / μ) / (D - a) ≤ κp / 2 := by
    rw [hτ1, le_div_iff₀ (by positivity)] at hτ1'
    rw [div_le_iff₀ hDa]
    have : c / t * (τ / μ) = τ * c / (t * μ) := by ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : θ * ((LI * (τ / μ) + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) ≤ ν / 2 := by
    have hden : 0 < θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)) := by positivity
    rw [hτ2, le_div_iff₀ hden] at hτ2'
    have : θ * ((LI * (τ / μ) + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) =
        τ * (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2))) / (D - a) := by ring
    rw [this, div_le_iff₀ hDa]; linarith
  have hclassP := alternative_class s0 w0 r0 T mP rr (refMass m0) a t c θ b μ f D z0 δ1 ν κp τ
    ha ht hc hθ hμ hf hfμ hD hzf hν hτ0 hr0 hmem hmP href (by rw [hmassP]) htvP hpre0 hpre
    hslope0 hsp hsq
  have hclassM := alternative_class s0 w0 r0 T mM rr (refMass m0) a t c θ b μ f D z0 δ1 ν κp τ
    ha ht hc hθ hμ hf hfμ hD hzf hν hτ0 hr0 hmem hmM href (by rw [hmassM]) htvM hpre0 hpre
    hslope0 hsp hsq
  obtain ⟨relP, ΔbP, wnnP, preP, premP, slopeP, massP, budP⟩ := hclassP
  obtain ⟨relM, ΔbM, wnnM, preM, premM, slopeM, massM, budM⟩ := hclassM
  set wP := popWeight mP rr D a with hwP
  set wM := popWeight mM rr D a with hwM
  set SP := finiteStieltjes T wP rr with hSP
  set SM := finiteStieltjes T wM rr with hSM
  set ΔP := fun x => ∑ k ∈ T, (mP k - refMass m0 k) / (x - rr k) with hΔP
  set ΔM := fun x => ∑ k ∈ T, (mM k - refMass m0 k) / (x - rr k) with hΔM
  set G := ∑ x ∈ S, νd x / (z0 - x) with hGdef
  have hrefz : (∑ k ∈ T, refMass m0 k / (z0 - rr k)) = finiteStieltjes s0 m0 r0 z0 := by
    have := href (fun r => 1 / (z0 - r)); simp only [mul_one_div] at this
    rw [this]; rfl
  have hΔM0 : ΔM z0 = 0 := by
    simp only [hΔM, sub_div, Finset.sum_sub_distrib, hrefz]
    rw [← hstM]; unfold finiteStieltjes; ring
  have hΔPM (x : ℝ) : ΔP x - ΔM x = ∑ y ∈ S, νd y / (x - y) := by
    have := hdiff (fun y => 1 / (x - y)); simp only [mul_one_div] at this
    simp only [hΔP, hΔM, sub_div, Finset.sum_sub_distrib]
    rw [← this]; ring
  have htaps : ∀ j : ℕ, (∑ k ∈ T, mP k * rr k ^ j) - (∑ k ∈ T, mM k * rr k ^ j) =
      ∑ x ∈ S, νd x * x ^ j := fun j => hdiff (fun y => y ^ j)
  have hΔP0 : ΔP z0 = G := by have := hΔPM z0; rw [hΔM0] at this; linarith
  have hz0f := hz0.1
  have hSPz : SP z0 = S0 z0 + (D - z0) * G / (D - a) := by rw [relP z0 hz0f, hΔP0]
  have hSMz : SM z0 = S0 z0 := by rw [relM z0 hz0f, hΔM0]; ring
  have hIz := hIpos z0 hz0
  have hFPz : z0 - 1 + θ * I z0 * SP z0 = θ * I z0 * (D - z0) * G / (D - a) := by
    rw [hSPz]; linear_combination hpost0
  -- SP 1 lower bound
  have hSP1 : S0 1 / 2 ≤ SP 1 := by
    rw [relP 1 hf1]
    have hb := ΔbP 1 hf1
    have h1 : |(D - 1) * ΔP 1 / (D - a)| ≤ (τ / μ) / (D - a) := by
      rw [abs_div, abs_mul, abs_of_pos hDa]
      apply div_le_div_of_nonneg_right _ hDa.le
      have hD0 : 0 ≤ D := by linarith [hD.1, hbf, hb0]
      have : |D - 1| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith [hD.2]⟩
      calc |D - 1| * |ΔP 1| ≤ 1 * (τ / μ) := mul_le_mul this hb (abs_nonneg _) zero_le_one
        _ = τ / μ := one_mul _
    have h2 : (τ / μ) / (D - a) ≤ S0 1 / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have h5 : τ ≤ S0 1 * μ * (D - a) / 2 := hτ5'
      have : S0 1 / 2 * (μ * (D - a)) = S0 1 * μ * (D - a) / 2 := by ring
      linarith
    have := neg_abs_le ((D - 1) * ΔP 1 / (D - a))
    linarith
  have hGb : |G| ≤ Bv / (z0 - b) := by
    have h := (signed_stieltjes_bounds S νd (fun x => x) b (z0 - b) Bv (sub_pos.2 hzb)
      (fun x hx => (hS x hx).2) hTV).1 z0 (by linarith only)
    simpa only using h
  -- the plus root
  have hcontP := postRes_continuousOn T wP rr a t c θ b f ht hf hbf hrrb
  have hneg : z0 - 1 + θ * I z0 * SP z0 < 0 := by
    rw [hFPz]
    have : θ * I z0 * (D - z0) * G < 0 := by
      have h := mul_neg_of_pos_of_neg (mul_pos (mul_pos hθ hIz.1) hG) (sub_neg.2 hDz)
      rw [show θ * I z0 * (D - z0) * G = θ * I z0 * G * (D - z0) by ring]; exact h
    exact div_neg_of_neg_of_pos this hDa
  have hposP : 0 < (1:ℝ) - 1 + θ * I 1 * SP 1 := by
    have := mul_pos (mul_pos hθ (hIpos 1 h1mem).1) ((half_pos hS01).trans_le hSP1)
    linarith only [this]
  obtain ⟨RP, hRP, hFR, hdist, _⟩ := plus_root_exists
    (fun u => u - 1 + θ * I u * SP u) z0 δ1 ν hν hδ1 hz1
    (hcontP.mono (Icc_subset_Icc (by linarith) le_rfl)) slopeP hneg hposP
  have hRPf : RP ∈ Icc f 1 := ⟨hz0f.trans hRP.1.le, hRP.2.le⟩
  have hRq : RP ∈ Icc (z0 - rq) (z0 + rq) := by
    have hF : |z0 - 1 + θ * I z0 * SP z0| ≤ θ * (c / t) * (Bv / (z0 - b)) / (D - a) := by
      rw [hFPz, abs_div, abs_of_pos hDa]
      apply div_le_div_of_nonneg_right _ hDa.le
      have hI1 : I z0 ≤ c / t := (dealerImpact_bounds a t c f z0 ha ht hc hf hz0).2
      have hzD : |D - z0| ≤ 1 := by
        rw [abs_le]; constructor
        · linarith only [hz0.2, hD.1, hbf, hb0]
        · linarith only [hDz]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos hIz.1]
      calc θ * I z0 * |D - z0| * |G| ≤ θ * (c / t) * 1 * (Bv / (z0 - b)) := by
            gcongr
        _ = _ := by ring
    have hd2 : RP - z0 ≤ rq := by
      refine hdist.trans ?_
      rw [div_le_iff₀ hν]
      have hb2' := hBb2; rw [hb2def, le_div_iff₀ (by positivity)] at hb2'
      have : 2 * (θ * (c / t) * (Bv / (z0 - b)) / (D - a)) ≤ rq * ν := by
        rw [show 2 * (θ * (c / t) * (Bv / (z0 - b)) / (D - a)) =
          (Bv * (2 * θ * c)) / (t * (z0 - b) * (D - a)) by field_simp]
        rw [div_le_iff₀ (by have := sub_pos.2 hzb; positivity)]
        linarith only [hb2']
      linarith only [this, hF]
    constructor
    · linarith only [hRP.1, hrq]
    · linarith only [hd2]
  -- budgets of the two alternatives
  have hIDD := hIpos D hD
  have hIDD0 : 0 ≤ I D / D := div_nonneg hIDD.1.le (by linarith [hD.1, hbf, hb0])
  have hbudX (Δ1 : ℝ) (hΔ1 : |Δ1| ≤ τ / μ) :
      a / D + (I D / D) * (finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ1) ≤ 1 - m / 2 := by
    have h1 : (I D / D) * Δ1 ≤ (c / t) * (τ / μ) :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hIDD0]
                                exact mul_le_mul hIDD.2.2 hΔ1 (abs_nonneg _) (by positivity))
    have h2 : (c / t) * (τ / μ) ≤ m / 2 := by
      have := hτ3'; rw [hτ3, le_div_iff₀ (by positivity)] at this
      rw [show c / t * (τ / μ) = τ * c / (t * μ) by ring, div_le_iff₀ (by positivity)]
      linarith only [this]
    have h3 : a / D + (I D / D) * (finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ1) =
      (a / D + (I D / D) * finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1) + (I D / D) * Δ1 := by
      ring
    rw [h3]; linarith only [hbud0, h1, h2]
  have hDr : ∀ k ∈ T, D - rr k ≠ 0 := fun k hk => by
    have := (hmem k hk).2; intro h; linarith only [this, h, hD.1, hbf]
  have htvw : ∀ mX : ι ⊕ ℝ → ℝ, (∑ k ∈ T, |mX k - refMass m0 k|) ≤ τ →
      (∑ k ∈ T, |popWeight mX rr D a k - refMass w0 k|) ≤ Cm / (D - a) * Bv := by
    intro mX hX
    have hk : ∀ k ∈ T, |popWeight mX rr D a k - refMass w0 k| ≤ |mX k - refMass m0 k| / (D - a) := by
      intro k hk
      have hrk := hmem k hk
      have hDk : |D - rr k| ≤ 1 := by
        rw [abs_le]; constructor
        · linarith only [hrk.2, hD.2, hD.1, hbf, hrk.1]
        · linarith only [hrk.1, hD.2]
      have heq : popWeight mX rr D a k - refMass w0 k = (mX k - refMass m0 k) * (D - rr k) / (D - a) := by
        rcases k with i | x
        · have hi := hinl i hk
          have hw := popWeight_effectiveMass w0 r0 D a i hDa.ne' (by
            have := (hr0 i hi).2; intro h; linarith only [this, h, hD.1, hbf])
          simp only [popWeight, refMass, hrr, pairMemory] at hw ⊢
          rw [← hw]; ring
        · simp only [popWeight, refMass, sub_zero]
      rw [heq, abs_div, abs_mul, abs_of_pos hDa]
      apply div_le_div_of_nonneg_right _ hDa.le
      calc |mX k - refMass m0 k| * |D - rr k| ≤ |mX k - refMass m0 k| * 1 :=
            mul_le_mul_of_nonneg_left hDk (abs_nonneg _)
        _ = _ := mul_one _
    calc (∑ k ∈ T, |popWeight mX rr D a k - refMass w0 k|)
        ≤ ∑ k ∈ T, |mX k - refMass m0 k| / (D - a) := Finset.sum_le_sum hk
      _ = (∑ k ∈ T, |mX k - refMass m0 k|) / (D - a) := (Finset.sum_div _ _ _).symm
      _ ≤ τ / (D - a) := div_le_div_of_nonneg_right hX hDa.le
      _ = Cm / (D - a) * Bv := by rw [hτdef]; ring
  -- continuity for the root-positivity statements
  have hcontM := postRes_continuousOn T wM rr a t c θ b f ht hf hbf hrrb
  refine ⟨T, wP, wM, RP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨wnnP, hmem, hD, preP, premP, hRPf, by linarith [hRP.1], hFR, ?_, ?_, ?_⟩
    · intro x hx; exact slopeP x ⟨by linarith [hx.1, hRP.1], hx.2⟩
    · exact positive_above_root _ RP (δ1 / 2) (ν / 2) (by positivity) (by positivity)
        (hcontP.mono (Icc_subset_Icc (by linarith [hRP.1]) le_rfl))
        (fun x hx => slopeP x ⟨by linarith [hx.1, hRP.1], hx.2⟩) hFR
    · rw [budP]; exact hbudX _ (ΔbP 1 hf1)
  · have hFM : z0 - 1 + θ * I z0 * SM z0 = 0 := by rw [hSMz]; exact hpost0
    refine ⟨wnnM, hmem, hD, preM, premM, hz0, by linarith, hFM, ?_, ?_, ?_⟩
    · intro x hx; exact slopeM x ⟨by linarith [hx.1], hx.2⟩
    · exact positive_above_root _ z0 (δ1 / 2) (ν / 2) (by positivity) (by positivity)
        (hcontM.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun x hx => slopeM x ⟨by linarith [hx.1], hx.2⟩) hFM
    · rw [budM]; exact hbudX _ (ΔbM 1 hf1)
  · exact htvw mP htvP
  · exact htvw mM htvM
  · intro j
    rw [populationTap_popWeight T mP rr D a (I D) j hDa.ne' hDr,
      populationTap_popWeight T mM rr D a (I D) j hDa.ne' hDr, ← htaps j]
    ring
  · -- the budget gap
    have hUP : (∑ k ∈ T, wP k) ≤ U := by
      have h1 : τ / (D - a) ≤ 1 := by rw [div_le_one hDa]; exact hτ4'
      have := (abs_le.1 massP).2
      simp only [hU]; linarith only [this, h1]
    have hLip := finite_cut_residual_lipschitz T wP rr a t c θ b μ f U z0 RP ha ht hc hθ.le hf hfμ
      hμ hz0 hRPf hUP wnnP hmem
    have hqv := hqloc z0 ⟨by linarith only [hrq], by linarith only [hrq]⟩ RP hRq
    have hFM : z0 - 1 + θ * I z0 * SM z0 = 0 := by rw [hSMz]; exact hpost0
    set η := θ * (z0 * c / 2) * (z0 - D) * G / (D - a) with hη
    have hsep : η ≤ |(z0 - 1 + θ * I z0 * SP z0) - (z0 - 1 + θ * I z0 * SM z0)| := by
      rw [hFM, sub_zero, hFPz, abs_div, abs_of_pos hDa, hη]
      apply div_le_div_of_nonneg_right _ hDa.le
      rw [show θ * I z0 * (D - z0) * G = -(θ * I z0 * (z0 - D) * G) by ring, abs_neg,
        abs_of_pos (by have := sub_pos.2 hDz; have := hIz.1; positivity)]
      have h1 : z0 * c / 2 ≤ I z0 := by linarith only [hIz.2.1]
      have h2 : 0 ≤ (z0 - D) * G := by have := sub_pos.2 hDz; positivity
      have := mul_le_mul_of_nonneg_right h1 h2
      have := mul_le_mul_of_nonneg_left this hθ.le
      linarith only [this]
    set E := 1 / (D - a) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) with hE
    have hunit : |SM 1 - SP 1| ≤ E := by
      rw [relP 1 hf1, relM 1 hf1]
      have h1 := hΔPM 1
      have h2 := stieltjes_one_bound S νd b Bv Kk N hb0 hb1 hS hTV hks hK
      have h3 : finiteStieltjes s0 w0 r0 1 + (D - 1) * ΔM 1 / (D - a) -
          (finiteStieltjes s0 w0 r0 1 + (D - 1) * ΔP 1 / (D - a)) =
          (1 - D) / (D - a) * (ΔP 1 - ΔM 1) := by field_simp; ring
      rw [h3, h1, abs_mul, abs_div, abs_of_pos hDa, hE]
      have hD0 : 0 ≤ 1 - D := by linarith only [hD.2]
      rw [abs_of_nonneg hD0]
      have h4 : (1 - D) / (D - a) ≤ 1 / (D - a) :=
        div_le_div_of_nonneg_right (by linarith only [hD.1, hbf, hb0]) hDa.le
      exact mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    have hgap := alternative_budget_gap_of_transform (fun u => u - 1 + θ * I u * SP u)
      (fun u => u - 1 + θ * I u * SM u) (cutQ a t c) RP z0 θ (SP 1) (SM 1) K (|Q'| / 2) η E
      (|cutQ a t c z0|) hθ ((half_pos hS01).le.trans hSP1) hK0 (by positivity) hFR hFM hsep
      hLip hqv hunit le_rfl
    have hRP0 : RP ≠ 0 := by have := hRPf.1; intro h; rw [h] at this; linarith only [this, hbf, hb0]
    have hz00 : z0 ≠ 0 := hz0p.ne'
    rw [priceCutBudget_eq_cutQ a t c θ RP (SP 1) (SP RP) hθ.ne' hRP0 hRP.2.ne
        (hIpos RP hRPf).1.ne' hFR,
      priceCutBudget_eq_cutQ a t c θ z0 (SM 1) (SM z0) hθ.ne' hz00 hz1.ne hIz.1.ne' hFM,
      abs_sub_comm]
    refine le_trans ?_ hgap
    have hκη : 0 ≤ |Q'| / 2 * (η / K) := by
      have := sub_pos.2 hDz
      have : 0 ≤ η := by rw [hη]; positivity
      positivity
    have hA : Cg * G ≤ θ * (SP 1 * (|Q'| / 2) * (η / K)) := by
      have h1 : Cg * G = θ * (S0 1 / 2 * (|Q'| / 2 * (η / K))) := by
        rw [hCg, hη]; field_simp
      rw [h1, mul_assoc (SP 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSP1 hκη) hθ.le
    have hB : θ * (E * |cutQ a t c z0|) ≤ Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by
      have hb1' : 0 < 1 - b := sub_pos.2 hb1
      have hx : 0 ≤ Real.sqrt N * Real.sqrt Kk := by positivity
      have hy : 0 ≤ Bv * b ^ N := by positivity
      have h1 : Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b) ≤
          (1 + 1 / (1 - b)) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by
        have h2 : 0 ≤ 1 / (1 - b) * (Real.sqrt N * Real.sqrt Kk) := by positivity
        have h3 : Bv * b ^ N / (1 - b) = 1 / (1 - b) * (Bv * b ^ N) := by ring
        rw [h3]; nlinarith only [h2, hx, hy]
      rw [hE, hCe]
      have hq0 : 0 ≤ θ * |cutQ a t c z0| / (D - a) := by positivity
      calc θ * (1 / (D - a) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) *
            |cutQ a t c z0|)
          = θ * |cutQ a t c z0| / (D - a) *
              (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) := by ring
        _ ≤ θ * |cutQ a t c z0| / (D - a) *
              ((1 + 1 / (1 - b)) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N)) :=
            mul_le_mul_of_nonneg_left h1 hq0
        _ = _ := by ring
    have : θ * (SP 1 * (|Q'| / 2) * (η / K) - E * |cutQ a t c z0|) =
        θ * (SP 1 * (|Q'| / 2) * (η / K)) - θ * (E * |cutQ a t c z0|) := by ring
    rw [this]
    linarith only [hA, hB]



set_option maxHeartbeats 1000000 in
/-- **Main Theorem 7.4(ii)** (no method is faster than `h(D_θ)/2`), for a slit-annulus
certificate `Cert` of the memory segment `[0, b]`. For a reference population in the class with
strict margins, a group with positive memory, a group with memory below `b` (the
population is concentrated neither at memory `0` nor at memory `b`) and `Q'(z0) ≠ 0`, for all large `T` there are two finite
populations in the class (margins halved), each within total variation `Ctv (log T)^(-4)` of
the reference, such that every measurable estimator from the stationary Gaussian pricing-error
record `x_0, …, x_T`, or from any measurable observation of that record together with an
independent fundamental (in particular the price record), errs by at least
`c' T^(-h/2) (log T)^(-5)`, `h = hSlit b z0`, with probability at least `1/12` under one of
them. -/
theorem main_theorem_7_4_ii_general {b : ℝ} (Cert : SlitAnnulusCert b) {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hri : 0 < r0 i1)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Tset : Finset (ι ⊕ ℝ)) (wP wM : ι ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass a t c θ b f Tset wP (pairMemory r0) D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClass a t c θ b f Tset wM (pairMemory r0) D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ k ∈ Tset, |wP k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ k ∈ Tset, |wM k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes Tset wP (pairMemory r0) 1)
          (finiteStieltjes Tset wP (pairMemory r0) RP)
        let SM := priceCutBudget a z0 (finiteStieltjes Tset wM (pairMemory r0) 1)
          (finiteStieltjes Tset wM (pairMemory r0) z0)
        let rad := c' * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hcls0 := hcls
  obtain ⟨_, hr0, hD, _, _, hz0, hzf, _, _, _, _⟩ := hcls0
  have hb0 : 0 < b := lt_of_le_of_lt (hr0 j1 hj1).1 hrj
  have hb1 : b < 1 := by linarith [hfμ, hz0.2, hz0.1, hμ]
  have hz1 : z0 < 1 := class_root_lt_one s0 w0 r0 a t c θ b μ f D z0 δ1 ν κp m ha ht hc hθ hμ hf
    hfμ i1 hi1 (hw0 i1 hi1) hcls
  have hzb : b < z0 := by linarith [hz0.1]
  have hzmem : z0 ∈ Ioo b 1 := ⟨hzb, hz1⟩
  obtain ⟨hh0, hh1⟩ := cert_hSlit_mem Cert hzmem
  obtain ⟨cA, hcA, x0, hx0, hx01, hLA⟩ := lemmaA_signed_measure Cert hzmem
  have hprov : PairProvider s0 (effectiveMass w0 r0 D a) r0 b z0 :=
    pair_provider_of_nondegenerate s0 _ r0 b z0 hzb hz1.le hr0 (fun i hi => by
      unfold effectiveMass
      exact div_pos (mul_pos (hw0 i hi) (by linarith [hD.1, ht])) (by
        linarith [(hr0 i hi).2, hD.1, hfμ, hμ])) i1 j1 hi1 hj1 hri hrj
  obtain ⟨τs, hτs, Ctv, hCtv, Cg, hCg, Ce, hCe, hpair⟩ := slit_pair_alternatives_of_provider
    s0 w0 r0 a t c θ b μ f D z0 δ1 ν κp m ha ht hc hθ hθ1 hb1 hμ hf hfμ hw0 hb0.le i1 hi1 hprov
    hδ1 hν hκp hm hcls hQ
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  obtain ⟨Kq, hKq⟩ : ∃ Kq, Kq = 4 * (1 + 1 / (1 - b ^ 2)) := ⟨_, rfl⟩
  have hKq0 : 0 < Kq := by rw [hKq]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (4 * σ / (m / 2) ^ 4) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = 2 * ((σ / 4) / (σ / (m / 2) ^ 2)) * (σ / 4) ^ 2 := ⟨_, rfl⟩
  have hA2p : 0 < A2 := by rw [hA2]; positivity
  have hr0' : 0 < (c / t) ^ 2 := by positivity
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = Real.sqrt (A2 / (2 * (q * (c / t) ^ 2 * Kq))) := ⟨_, rfl⟩
  have hc0p : 0 < c0 := by rw [hc0]; exact Real.sqrt_pos.2 (by positivity)
  have hc0sq : c0 ^ 2 = A2 / (2 * (q * (c / t) ^ 2 * Kq)) := by
    rw [hc0]; exact Real.sq_sqrt (by positivity)
  obtain ⟨ℓb, hℓb⟩ : ∃ ℓb, ℓb = Real.log (1 / b) := ⟨_, rfl⟩
  have hℓb0 : 0 < ℓb := by rw [hℓb, one_div, Real.log_inv]; linarith [Real.log_neg hb0 hb1]
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = Cg * cA * c0 ^ hSlit b z0 /
      (4 * (Cg * Real.sqrt 2 / (z0 - b) + Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1)) * c0) :=
    ⟨_, rfl⟩
  have hKc0 : 0 < Kc := by
    rw [hKc]
    have : 0 < Cg * Real.sqrt 2 / (z0 - b) := by have := sub_pos.2 hzb; positivity
    have : 0 ≤ Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1) := by positivity
    have : 0 < 4 * (Cg * Real.sqrt 2 / (z0 - b) + Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1)) * c0 := by
      positivity
    positivity
  obtain ⟨T1, hT1⟩ := eventual_record_length x0 c0 (min τs 1) Kc ((1 - hSlit b z0) / 2) hx0 hc0p
    (lt_min hτs one_pos) hKc0 (by linarith)
  obtain ⟨T2, hT2⟩ := eventual_record_length (1 / Real.sqrt 2) c0 1 1 1 (by positivity) hc0p
    one_pos one_pos one_pos
  refine ⟨2 * Ctv, Cg * cA * c0 ^ hSlit b z0 / 4, by positivity, max T1 T2, ?_⟩
  intro T hT
  obtain ⟨hL1, hcond2, hcond3, hcond4, hcond5⟩ := hT1 T (le_of_max_le_left hT)
  obtain ⟨_, hcond2', _, _, _⟩ := hT2 T (le_of_max_le_right hT)
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, Real.log_zero] at hL1; linarith
  have hTpos : (0:ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)
  obtain ⟨hB0, hB1, hδ0, hδB, hδ1, hlogδ, hBvτ, hBv2, hBδ, hlgL, hδsq⟩ :=
    record_scales (Real.log T) T c0 x0 (min τs 1) hL1 hTpos hc0p hx01 rfl hcond2 hcond3 hcond4
      hcond2'
  obtain ⟨S, νs, hS, hνs0, hTVA, hsA, hmA, hGA⟩ :=
    hLA (1 / Real.log T ^ 4) (c0 / Real.sqrt T) hB0 hδ0 hδB
  have hsq2 : (Real.sqrt 2 * (c0 / Real.sqrt T)) ^ 2 = 2 * (c0 / Real.sqrt T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨hS', hsum0, hTV', hs', hm', hG'⟩ := center_signed_at_endpoint S νs b z0
    (Real.sqrt 2 * (c0 / Real.sqrt T)) (1 / Real.log T ^ 4) hS hb0.le hb1 hzb hνs0 hTVA
    (by positivity) hsA (by rw [hsq2]; exact hmA)
  have hν'0 : ∀ x ∉ insert b S,
      (fun r => νs r - (if r = b then (∑ r ∈ insert b S, νs r) else 0)) x = 0 := by
    intro x hx
    have hxb : x ≠ b := fun h => hx (h ▸ Finset.mem_insert_self b S)
    have hxS : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
    show νs x - (if x = b then (∑ r ∈ insert b S, νs r) else 0) = 0
    rw [show (if x = b then (∑ r ∈ insert b S, νs r) else 0) = 0 from by simp [hxb], sub_zero]
    exact hνs0 x hxS
  have hmK : (∑' j : ℕ, (∑ x ∈ insert b S,
      (fun r => νs r - (if r = b then (∑ r ∈ insert b S, νs r) else 0)) x * x ^ j) ^ 2) ≤
      Kq * (c0 / Real.sqrt T) ^ 2 := by
    refine hm'.trans (le_of_eq ?_)
    rw [hsq2, hKq]; ring
  obtain ⟨N, hbN, hsqN⟩ := depth_choice b (c0 / Real.sqrt T) (Real.log T) hb0 hb1 hδ0 hδ1
    (by linarith) hlogδ
  have hmain := lemmaA_main_term (Real.log T) T c0 (hSlit b z0)
    (Real.log (1 / Real.log T ^ 4 / (c0 / Real.sqrt T))) hL1 hTpos hc0p hh0 hh1
    (Real.log_pos hBδ) hlgL
  have hGν := (mul_le_mul_of_nonneg_left hmain hcA.le).trans hGA
  have hBvle1 : 1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T) ≤ 1 :=
    hBvτ.trans (min_le_right _ _)
  have hBvb : (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) * b ^ N ≤ c0 / Real.sqrt T := by
    calc (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) * b ^ N
        ≤ 1 * (c0 / Real.sqrt T) := mul_le_mul hBvle1 hbN (by positivity) zero_le_one
      _ = c0 / Real.sqrt T := one_mul _
  have hsqK : Real.sqrt (Kq * (c0 / Real.sqrt T) ^ 2) = Real.sqrt Kq * (c0 / Real.sqrt T) := by
    rw [Real.sqrt_mul hKq0.le, Real.sqrt_sq hδ0.le]
  obtain ⟨hGpos, hbal⟩ := final_balance _ _ (c0 / Real.sqrt T) (Real.log T) T c0 (hSlit b z0) cA Cg Ce
    Kq ℓb (Real.sqrt N) (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) (b ^ N) (z0 - b)
    (c0 ^ hSlit b z0 * (T:ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5)
    hL1 hTpos hc0p hcA hCg hCe hKq0 hℓb0 (sub_pos.2 hzb) hδ0 rfl rfl hGν hG'
    (Real.sqrt_nonneg _) (by rw [hℓb]; exact hsqN) (by positivity) hBvb (by positivity)
    (by rw [← hKc]; exact hcond5)
  obtain ⟨Tset, wP, wM, RP, hclsP, hclsM, htvP, htvM, htaps, hgap⟩ :=
    hpair (insert b S) _ _ (Kq * (c0 / Real.sqrt T) ^ 2) N hS' hν'0 hsum0 hTV'
      (hBvτ.trans (min_le_left _ _)) hGpos hs' hmK
  have hCtvL : Ctv * (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) ≤
      2 * Ctv / Real.log T ^ 4 := by
    have := mul_le_mul_of_nonneg_left hBv2 hCtv.le
    rw [show 2 * Ctv / Real.log T ^ 4 = Ctv * (2 / Real.log T ^ 4) by ring]; exact this
  refine ⟨Tset, wP, wM, RP, hclsP, hclsM, htvP.trans hCtvL, htvM.trans hCtvL, ?_⟩
  intro PP PM SP SM rad
  have hsep : 2 * rad ≤ |SP - SM| := by
    have h5 : 2 * rad = Cg * cA * (c0 ^ hSlit b z0 * (T:ℝ) ^ (-(hSlit b z0 / 2)) /
        Real.log T ^ 5) / 2 := by
      simp only [rad]; ring
    rw [h5]
    refine le_trans ?_ hgap
    rw [hsqK]; exact hbal
  obtain ⟨hφPs, hbP, hψPs, hψP0, hrecP⟩ := class_record_filter Tset wP (pairMemory r0)
    a t c θ b μ f D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ha ht hc hb0.le hb1 hμ hf hfμ
    (by positivity) hclsP
  obtain ⟨hφMs, hbM, hψMs, hψM0, hrecM⟩ := class_record_filter Tset wM (pairMemory r0)
    a t c θ b μ f D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ha ht hc hb0.le hb1 hμ hf hfμ
    (by positivity) hclsM
  have hIDD := dealerImpact_pos a t c f D ha ht hc hf hD
  have hIDD0 : 0 ≤ dealerImpact a t c D / D :=
    div_nonneg hIDD.1.le (by linarith [hD.1, hfμ, hb0, hμ])
  have hX : (∑' j, (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j -
      populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2) ≤
      (c / t) ^ 2 * (Kq * (c0 / Real.sqrt T) ^ 2) := by
    simp_rw [htaps, mul_pow]
    rw [tsum_mul_left]
    exact mul_le_mul (pow_le_pow_left₀ hIDD0 hIDD.2.2 2) hmK (tsum_nonneg fun j => sq_nonneg _)
      (by positivity)
  have hKLgap := kl_gap_numeric T hT0 q ((c / t) ^ 2) Kq A2 c0 (c0 / Real.sqrt T) _ hq0.le hr0'
    hKq0 hA2p hc0sq hq0 hδsq (tsum_nonneg fun j => sq_nonneg _) hX
  rw [hq, hA2] at hKLgap
  have hKLgap' : ((T + 1 : ℕ) : ℝ) * ((4 * σ / (m / 2) ^ 4) ^ 2 * ∑' j,
      (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j -
        populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2) ≤
      2 * ((σ / 4) / (σ / (m / 2) ^ 2)) * (σ / 4) ^ 2 := by
    have : (fun j => (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j -
        populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2) =
        fun j => (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j -
        populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2 := by
      funext j; ring
    rw [this]; exact hKLgap
  constructor
  · intro est hest
    exact stable_records_minimax (T + 1) _ _ _ _ (m / 2) σ (by positivity) hσ hφPs hφMs hψPs
      hψMs hbP hbM hψP0 hψM0 hrecP hrecM hKLgap est hest SP SM rad hsep
  · intro F Y _ _ R _ obs hobs est hest
    have hKL1 := stable_records_kl (T + 1) _ _ _ _ (m / 2) σ (by positivity) hσ hφPs hφMs hψPs
      hψMs hbP hbM hψP0 hψM0 hrecP hrecM hKLgap
    have hKL2 := stable_records_kl (T + 1) _ _ _ _ (m / 2) σ (by positivity) hσ hφMs hφPs hψMs
      hψPs hbM hbP hψM0 hψP0 hrecM hrecP hKLgap'
    rcases le_total SP SM with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hsep
      exact common_fundamental_price_minimax PP PM R obs hobs est hest SP SM rad hKL1 hsep
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hsep
      rw [max_comm]
      exact common_fundamental_price_minimax PM PP R obs hobs est hest SM SP rad hKL2 hsep

end Paper1Revision38
