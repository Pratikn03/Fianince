import PublicationRevision34

/-!
# Paper 1, Revision 38b: the two alternative populations of Main Theorem 7.4(ii)

Effective-mass bookkeeping, the exact-root equal-mass pair built from a centered signed
direction, and the perturbation margins of the pre-cut and post-cut residuals.
-/

open Set Filter Topology
open Paper1Revision32 Paper1Revision33

namespace Paper1Revision38


/-- Primitive weights reconstructed from effective masses at the pre-cut root `D`. -/
noncomputable def popWeight {κ : Type*} (m r : κ → ℝ) (D a : ℝ) (k : κ) : ℝ :=
  m k * (D - r k) / (D - a)

theorem effectiveMass_popWeight {κ : Type*} (m r : κ → ℝ) (D a : ℝ) (k : κ)
    (hDa : D - a ≠ 0) (hDr : D - r k ≠ 0) :
    effectiveMass (popWeight m r D a) r D a k = m k := by
  unfold effectiveMass popWeight
  field_simp

theorem popWeight_effectiveMass {κ : Type*} (w r : κ → ℝ) (D a : ℝ) (k : κ)
    (hDa : D - a ≠ 0) (hDr : D - r k ≠ 0) :
    popWeight (effectiveMass w r D a) r D a k = w k := by
  unfold effectiveMass popWeight
  field_simp

/-- Stieltjes transform of the primitive population in terms of its effective masses. -/
theorem stieltjes_popWeight {κ : Type*} (s : Finset κ) (m r : κ → ℝ) (D a z : ℝ)
    (hDa : D - a ≠ 0) (hz : ∀ k ∈ s, z - r k ≠ 0) :
    finiteStieltjes s (popWeight m r D a) r z =
      ((∑ k ∈ s, m k) + (D - z) * finiteStieltjes s m r z) / (D - a) := by
  unfold finiteStieltjes popWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have := hz k hk
  field_simp
  ring

/-- The equilibrium taps of the primitive population built from effective masses. -/
theorem populationTap_popWeight {κ : Type*} (s : Finset κ) (m r : κ → ℝ) (D a k : ℝ) (j : ℕ)
    (hDa : D - a ≠ 0) (hDr : ∀ i ∈ s, D - r i ≠ 0) :
    populationTap s (popWeight m r D a) r D a k j =
      (if j = 0 then a / D else 0) + (k / D) * (∑ i ∈ s, m i * (r i) ^ j) := by
  unfold populationTap
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [effectiveMass_popWeight m r D a i hDa (hDr i hi)]

/-- Solution of the 2×2 correction system with its size bound. -/
theorem correction_solution (P1 P2 z u g : ℝ) (hP : P1 ≠ P2) (hz1 : z - P1 ≠ 0)
    (hz2 : z - P2 ≠ 0) :
    let det := 1 / (z - P2) - 1 / (z - P1)
    let β2 := (u / (z - P1) - g) / det
    let β1 := -u - β2
    det ≠ 0 ∧ β1 + β2 + u = 0 ∧ β1 / (z - P1) + β2 / (z - P2) + g = 0 := by
  intro det β2 β1
  have hdet : det ≠ 0 := by
    simp only [det]
    intro h
    rw [sub_eq_zero, one_div, one_div, inv_inj] at h
    exact hP (by linarith)
  refine ⟨hdet, by simp only [β1]; ring, ?_⟩
  simp only [β1, β2]
  have e : det = 1 / (z - P2) - 1 / (z - P1) := rfl
  field_simp
  rw [e]
  field_simp
  ring


section Pair

variable {ι : Type*} [DecidableEq ι]

/-- Combined memory map on the reference atoms and new real atoms. -/
def pairMemory (r0 : ι → ℝ) : ι ⊕ ℝ → ℝ
  | Sum.inl i => r0 i
  | Sum.inr x => x

/-- Effective masses of the alternative populations: the reference masses, a two-point
correction (at reference atom `i1` and new atom `P2`) and one part `q` of the signed
direction. -/
noncomputable def pairMass (m0 : ι → ℝ) (i1 : ι) (P2 β1 β2 : ℝ) (q : ℝ → ℝ) : ι ⊕ ℝ → ℝ
  | Sum.inl i => m0 i + (if i = i1 then β1 else 0)
  | Sum.inr x => (if x = P2 then β2 else 0) + q x

/-- The reference masses extended by zero to the new atoms. -/
def refMass (m0 : ι → ℝ) : ι ⊕ ℝ → ℝ
  | Sum.inl i => m0 i
  | Sum.inr _ => 0

theorem pairMass_sum (s0 : Finset ι) (S : Finset ℝ) (m0 r0 : ι → ℝ) (i1 : ι) (hi1 : i1 ∈ s0)
    (P2 β1 β2 : ℝ) (q : ℝ → ℝ) (hq : ∀ x ∉ S, q x = 0) (f : ℝ → ℝ) :
    (∑ k ∈ s0.disjSum (insert P2 S), pairMass m0 i1 P2 β1 β2 q k * f (pairMemory r0 k)) =
      (∑ i ∈ s0, m0 i * f (r0 i)) + β1 * f (r0 i1) + β2 * f P2 + ∑ x ∈ S, q x * f x := by
  classical
  rw [Finset.sum_disjSum]
  simp only [pairMass, pairMemory]
  have h1 : (∑ i ∈ s0, (m0 i + (if i = i1 then β1 else 0)) * f (r0 i)) =
      (∑ i ∈ s0, m0 i * f (r0 i)) + β1 * f (r0 i1) := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hi1,
      ite_true]
  have h2 : (∑ x ∈ insert P2 S, ((if x = P2 then β2 else 0) + q x) * f x) =
      β2 * f P2 + ∑ x ∈ S, q x * f x := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_insert_self, ite_true]
    congr 1
    by_cases hP : P2 ∈ S
    · rw [Finset.insert_eq_of_mem hP]
    · rw [Finset.sum_insert hP, hq P2 hP, zero_mul, zero_add]
  rw [h1, h2]
  ring

omit [DecidableEq ι] in
theorem refMass_sum (s0 : Finset ι) (S : Finset ℝ) (m0 r0 : ι → ℝ) (P2 : ℝ) (f : ℝ → ℝ) :
    (∑ k ∈ s0.disjSum (insert P2 S), refMass m0 k * f (pairMemory r0 k)) =
      ∑ i ∈ s0, m0 i * f (r0 i) := by
  rw [Finset.sum_disjSum]
  simp [refMass, pairMemory]

theorem pairMass_tv (s0 : Finset ι) (S : Finset ℝ) (m0 : ι → ℝ) (i1 : ι) (hi1 : i1 ∈ s0)
    (P2 β1 β2 : ℝ) (q : ℝ → ℝ) (hq : ∀ x ∉ S, q x = 0) :
    (∑ k ∈ s0.disjSum (insert P2 S), |pairMass m0 i1 P2 β1 β2 q k - refMass m0 k|) ≤
      |β1| + |β2| + ∑ x ∈ S, |q x| := by
  classical
  rw [Finset.sum_disjSum]
  simp only [pairMass, refMass, add_sub_cancel_left, sub_zero]
  have h1 : (∑ i ∈ s0, |(if i = i1 then β1 else 0)|) = |β1| := by
    simp only [apply_ite (fun x : ℝ => |x|), abs_zero, Finset.sum_ite_eq', hi1, ite_true]
  have h2 : (∑ x ∈ insert P2 S, |(if x = P2 then β2 else 0) + q x|) ≤
      |β2| + ∑ x ∈ S, |q x| := by
    calc (∑ x ∈ insert P2 S, |(if x = P2 then β2 else 0) + q x|)
        ≤ ∑ x ∈ insert P2 S, (|(if x = P2 then β2 else 0)| + |q x|) :=
          Finset.sum_le_sum fun _ _ => abs_add_le _ _
      _ = |β2| + ∑ x ∈ insert P2 S, |q x| := by
          rw [Finset.sum_add_distrib]
          simp only [apply_ite (fun x : ℝ => |x|), abs_zero, Finset.sum_ite_eq',
            Finset.mem_insert_self, ite_true]
      _ = |β2| + ∑ x ∈ S, |q x| := by
          congr 1
          by_cases hP : P2 ∈ S
          · rw [Finset.insert_eq_of_mem hP]
          · rw [Finset.sum_insert hP, hq P2 hP, abs_zero, zero_add]
  rw [h1]
  linarith


/-- C6, combinatorial part. A centered signed direction `ν` on `[0, b]` and a reference
population with an interior memory give two nonnegative effective measures `M̃±` with
`M̃₊ - M̃₋ = ν`, the reference total mass, the reference Stieltjes value at `z` for `M̃₋`
(so the post-cut root of the minus population is exactly the reference root), and total
variation from the reference at most a constant times the variation of `ν`. -/
theorem equal_mass_pair_exact (s0 : Finset ι) (m0 r0 : ι → ℝ) (b z : ℝ) (hz : b < z)
    (hz1 : z ≤ 1)
    (hr : ∀ i ∈ s0, r0 i ∈ Icc 0 b) (i1 : ι) (hi1 : i1 ∈ s0) (hr1 : r0 i1 ∈ Ioo 0 b)
    (S : Finset ℝ) (ν : ℝ → ℝ) (hS : ∀ x ∈ S, x ∈ Icc 0 b) (hν0 : ∀ x ∉ S, ν x = 0)
    (hsum : (∑ x ∈ S, ν x) = 0) (Bv : ℝ) (hBv : (∑ x ∈ S, |ν x|) ≤ Bv)
    (hsmall : (1 + 2 / ((z - b) * min (r0 i1) (b - r0 i1))) * Bv ≤ m0 i1) :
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
      (∑ k ∈ T, |mP k - refMass m0 k|) ≤
          (2 + 2 * (2 / ((z - b) * min (r0 i1) (b - r0 i1)))) * Bv ∧
      (∑ k ∈ T, |mM k - refMass m0 k|) ≤
          (2 + 2 * (2 / ((z - b) * min (r0 i1) (b - r0 i1)))) * Bv := by
  classical
  set r1 := r0 i1 with hr1def
  set dmin := min r1 (b - r1) with hdmin
  have hdmin0 : 0 < dmin := lt_min hr1.1 (by linarith [hr1.2])
  have hzb : 0 < z - b := by linarith
  have hz0 : 0 < z := by linarith [hr1.1, hr1.2]
  have hzr1 : 0 < z - r1 := by linarith [hr1.2]
  set Cβ := 2 / ((z - b) * dmin) with hCβ
  have hCβ0 : 0 ≤ Cβ := by positivity
  let p : ℝ → ℝ := fun x => max (ν x) 0
  let n : ℝ → ℝ := fun x => max (-ν x) 0
  have hp0 (x : ℝ) : 0 ≤ p x := le_max_right _ _
  have hn0 (x : ℝ) : 0 ≤ n x := le_max_right _ _
  have hpn (x : ℝ) : p x - n x = ν x ∧ p x + n x = |ν x| := by
    rcases le_total 0 (ν x) with h | h
    · simp [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [p, n, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
  have hpS : ∀ x ∉ S, p x = 0 := fun x hx => by simp [p, hν0 x hx]
  have hnS : ∀ x ∉ S, n x = 0 := fun x hx => by simp [n, hν0 x hx]
  set u := ∑ x ∈ S, p x with hudef
  have hun : (∑ x ∈ S, n x) = u := by
    have h := hsum
    simp_rw [← fun x => (hpn x).1, Finset.sum_sub_distrib] at h
    linarith
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun x _ => hp0 x
  have huB : u ≤ Bv := by
    have h2 : 2 * u = ∑ x ∈ S, |ν x| := by
      simp_rw [← fun x => (hpn x).2, Finset.sum_add_distrib, hun]; ring
    linarith
  set g := ∑ x ∈ S, n x / (z - x) with hgdef
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun x hx => div_nonneg (hn0 x)
    (by linarith [(hS x hx).2])
  have hgu : g ≤ u / (z - b) := by
    rw [hgdef, ← hun, Finset.sum_div]
    apply Finset.sum_le_sum
    intro x hx
    exact div_le_div_of_nonneg_left (hn0 x) hzb (by linarith [(hS x hx).2])
  set e := u / (z - r1) - g with hedef
  have he : |e| ≤ 2 * u / (z - b) := by
    have h1 : u / (z - r1) ≤ u / (z - b) :=
      div_le_div_of_nonneg_left hu0 hzb (by linarith [hr1.2])
    have h2 : 2 * u / (z - b) = 2 * (u / (z - b)) := by ring
    have h3 : 0 ≤ u / (z - r1) := by positivity
    have h4 : 0 ≤ u / (z - b) := by positivity
    rw [abs_le, h2]; constructor
    · linarith
    · linarith
  set P2 : ℝ := if 0 ≤ e then b else 0 with hP2
  have hP2mem : P2 ∈ Icc 0 b := by
    simp only [hP2]; split_ifs
    · exact ⟨by linarith [hr1.1, hr1.2], le_rfl⟩
    · exact ⟨le_rfl, by linarith [hr1.1, hr1.2]⟩
  have hzP2 : 0 < z - P2 := by linarith [hP2mem.2]
  set det := 1 / (z - P2) - 1 / (z - r1) with hdet
  have hdet_bd : dmin ≤ |det| := by
    simp only [hdet, hP2]
    split_ifs with h
    · have heq : 1 / (z - b) - 1 / (z - r1) = (b - r1) / ((z - b) * (z - r1)) := by
        field_simp; ring
      rw [heq, abs_of_pos (by have := hr1.2; positivity)]
      rw [le_div_iff₀ (by have := hr1.2; positivity)]
      have h1 : (z - b) * (z - r1) ≤ 1 := by
        have := mul_le_mul (show z - b ≤ 1 by linarith [hr1.1, hr1.2])
          (show z - r1 ≤ 1 by linarith [hr1.1]) hzr1.le zero_le_one
        linarith
      have h2 : dmin ≤ b - r1 := min_le_right _ _
      calc dmin * ((z - b) * (z - r1)) ≤ dmin * 1 :=
            mul_le_mul_of_nonneg_left h1 hdmin0.le
        _ ≤ b - r1 := by linarith
    · have heq : 1 / (z - 0) - 1 / (z - r1) = -(r1 / (z * (z - r1))) := by
        rw [sub_zero]
        field_simp
        ring
      rw [heq, abs_neg, abs_of_pos (by have := hr1.1; positivity)]
      rw [le_div_iff₀ (by positivity)]
      have h1 : z * (z - r1) ≤ 1 := by
        have := mul_le_mul hz1 (show z - r1 ≤ 1 by linarith [hr1.1]) hzr1.le zero_le_one
        linarith
      have h2 : dmin ≤ r1 := min_le_left _ _
      calc dmin * (z * (z - r1)) ≤ dmin * 1 :=
            mul_le_mul_of_nonneg_left h1 hdmin0.le
        _ ≤ r1 := by linarith
  set β2 := e / det with hβ2
  have hβ2nn : 0 ≤ β2 := by
    simp only [hβ2, hdet, hP2]
    split_ifs with h
    · apply div_nonneg h
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hzb (by linarith [hr1.2])
    · apply div_nonneg_of_nonpos (by linarith)
      rw [sub_nonpos, sub_zero]
      exact one_div_le_one_div_of_le hzr1 (by linarith [hr1.1])
  have hβ2bd : β2 ≤ Cβ * u := by
    have hab : β2 = |e| / |det| := by
      rw [← abs_div]; exact (abs_of_nonneg hβ2nn).symm
    rw [hab, div_le_iff₀ (hdmin0.trans_le hdet_bd)]
    calc |e| ≤ 2 * u / (z - b) := he
      _ = Cβ * u * dmin := by rw [hCβ]; field_simp
      _ ≤ Cβ * u * |det| := mul_le_mul_of_nonneg_left hdet_bd (by positivity)
  set β1 := -u - β2 with hβ1
  have hP12 : r1 ≠ P2 := by
    simp only [hP2]; split_ifs
    · exact (ne_of_lt hr1.2)
    · exact (ne_of_gt hr1.1)
  obtain ⟨_, hmass, hst⟩ := correction_solution r1 P2 z u g hP12 hzr1.ne' hzP2.ne'
  -- the populations
  refine ⟨s0.disjSum (insert P2 S), pairMass m0 i1 P2 β1 β2 p,
    pairMass m0 i1 P2 β1 β2 n, fun i hi => Finset.inl_mem_disjSum.1 hi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases k with i | x
    · exact hr i (Finset.inl_mem_disjSum.1 hk)
    · rcases Finset.mem_insert.1 (Finset.inr_mem_disjSum.1 hk) with h | h
      · rw [h]; exact hP2mem
      · exact hS x h
  · intro k hk hpos
    rcases k with i | x
    · have hm := hpos i rfl
      simp only [pairMass]
      by_cases hi : i = i1
      · subst hi
        simp only [ite_true]
        have : (1 + Cβ) * Bv ≤ m0 i := hsmall
        have h3 : u + β2 ≤ (1 + Cβ) * Bv := by nlinarith
        constructor <;> linarith
      · simp only [hi, ite_false, add_zero]; exact ⟨hm, hm⟩
    · simp only [pairMass]
      have : 0 ≤ (if x = P2 then β2 else 0) := by split_ifs <;> simp [hβ2nn]
      exact ⟨add_nonneg this (hp0 x), add_nonneg this (hn0 x)⟩
  · intro f
    rw [pairMass_sum s0 S m0 r0 i1 hi1 P2 β1 β2 p hpS f,
      pairMass_sum s0 S m0 r0 i1 hi1 P2 β1 β2 n hnS f]
    rw [show (∑ x ∈ S, ν x * f x) = ∑ x ∈ S, (p x * f x - n x * f x) by
      apply Finset.sum_congr rfl; intro x _; rw [← (hpn x).1]; ring, Finset.sum_sub_distrib]
    ring
  · have h := pairMass_sum s0 S m0 r0 i1 hi1 P2 β1 β2 p hpS (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← hudef]; linarith
  · have h := pairMass_sum s0 S m0 r0 i1 hi1 P2 β1 β2 n hnS (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hun]; linarith
  · have h := pairMass_sum s0 S m0 r0 i1 hi1 P2 β1 β2 n hnS (fun x => 1 / (z - x))
    unfold finiteStieltjes
    simp only [mul_one_div] at h
    rw [h, ← hgdef]
    linarith [hst]
  · exact refMass_sum s0 S m0 r0 P2
  · refine (pairMass_tv s0 S m0 i1 hi1 P2 β1 β2 p hpS).trans ?_
    have h1 : |β1| ≤ u + β2 := by
      rw [hβ1, abs_le]; constructor <;> linarith
    have h2 : (∑ x ∈ S, |p x|) = u := by
      rw [hudef]; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hp0 x)
    rw [h2, abs_of_nonneg hβ2nn]
    nlinarith
  · refine (pairMass_tv s0 S m0 i1 hi1 P2 β1 β2 n hnS).trans ?_
    have h1 : |β1| ≤ u + β2 := by
      rw [hβ1, abs_le]; constructor <;> linarith
    have h2 : (∑ x ∈ S, |n x|) = u := by
      rw [← hun]; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hn0 x)
    rw [h2, abs_of_nonneg hβ2nn]
    nlinarith

end Pair



theorem dealerImpact_differentiableAt (a t c x : ℝ) (ht : 0 < t) (hx : a + t < x) :
    DifferentiableAt ℝ (dealerImpact a t c) x := by
  have hpos : 0 < (x - a) ^ 2 - t ^ 2 := by nlinarith
  have hden : (x - a) + Real.sqrt ((x - a) ^ 2 - t ^ 2) ≠ 0 := by
    have := Real.sqrt_nonneg ((x - a) ^ 2 - t ^ 2); intro h; linarith
  have hd : DifferentiableAt ℝ (fun z => (z - a) + Real.sqrt ((z - a) ^ 2 - t ^ 2)) x := by
    apply DifferentiableAt.add (by fun_prop)
    exact DifferentiableAt.sqrt (by fun_prop) hpos.ne'
  have : dealerImpact a t c = fun z => z * (c / ((z - a) + Real.sqrt ((z - a) ^ 2 - t ^ 2))) := by
    funext z; rfl
  rw [this]
  exact differentiableAt_id.mul ((differentiableAt_const c).div hd hden)

theorem dealerImpact_bounds (a t c f x : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c)
    (hf : a + t < f) (hx : x ∈ Icc f 1) :
    0 ≤ dealerImpact a t c x ∧ dealerImpact a t c x ≤ c / t := by
  have hb := dealer_den_band a t f x ha ht hf hx
  have hden : 0 < dealerDen a t x := ht.trans_le hb.1
  have hx0 : 0 ≤ x := by linarith [hx.1]
  unfold dealerImpact
  constructor
  · positivity
  · calc x * (c / dealerDen a t x) ≤ 1 * (c / dealerDen a t x) :=
          mul_le_mul_of_nonneg_right hx.2 (by positivity)
      _ ≤ c / t := by rw [one_mul]; exact div_le_div_of_nonneg_left hc.le ht hb.1

theorem dealerImpact_continuousOn (a t c f : ℝ) (ht : 0 < t) (hf : a + t < f) :
    ContinuousOn (dealerImpact a t c) (Icc f 1) := fun x hx =>
  (dealerImpact_differentiableAt a t c x ht (hf.trans_le hx.1)).continuousAt.continuousWithinAt

/-- C6, analytic part. A perturbation of the primitive Stieltjes transform of the form
`(D - x) Δ(x)/(D - a)`, with `Δ` small and Lipschitz on the dealer branch, keeps the pre-cut
root `D` (with a halved linear margin) and halves the post-cut slope margin. -/
theorem perturbed_residual_margins (a t c θ f D z0 δ1 ν κp E E' : ℝ)
    (S0 SX Δ : ℝ → ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hf : a + t < f)
    (hν0 : 0 < ν) (hD : D ∈ Icc f 1) (hDa : 0 < D - a) (hzf : f ≤ z0 - δ1) (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (hSX : ∀ x, f ≤ x → SX x = S0 x + (D - x) * Δ x / (D - a))
    (hΔ : ∀ x ∈ Icc f 1, |Δ x| ≤ E)
    (hΔL : ∀ x ∈ Icc f 1, ∀ y ∈ Icc f 1, |Δ x - Δ y| ≤ E' * |x - y|)
    (hΔd : ∀ x ∈ Ioo f 1, DifferentiableAt ℝ Δ x)
    (hpre : ∀ x ∈ Icc D 1, κp * (x - D) ≤ x - 1 + dealerImpact a t c x * S0 x)
    (hslope : ∀ x ∈ Ioo (z0 - δ1) 1,
      ν ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * S0 u) x)
    (hsmallpre : (c / t) * E / (D - a) ≤ κp / 2)
    (hsmallpost : θ * (((c / t + c * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / t ^ 2) * E
        + (c / t) * (E + E')) / (D - a)) ≤ ν / 2) :
    (D - 1 + dealerImpact a t c D * SX D = D - 1 + dealerImpact a t c D * S0 D) ∧
    (∀ x ∈ Icc D 1, κp / 2 * (x - D) ≤ x - 1 + dealerImpact a t c x * SX x) ∧
    (∀ x ∈ Ioo (z0 - δ1) 1,
      ν / 2 ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * SX u) x) := by
  set I := dealerImpact a t c with hIdef
  have hIb (x : ℝ) (hx : x ∈ Icc f 1) := dealerImpact_bounds a t c f x ha ht hc hf hx
  refine ⟨?_, ?_, ?_⟩
  · rw [hSX D hD.1]; ring
  · intro x hx
    have hxf : x ∈ Icc f 1 := ⟨hD.1.trans hx.1, hx.2⟩
    rw [hSX x hxf.1]
    have h0 := hpre x hx
    have hxD : 0 ≤ x - D := by linarith [hx.1]
    obtain ⟨hI0, hI1⟩ := hIb x hxf
    have hterm : -( (c / t) * E / (D - a) * (x - D)) ≤ I x * ((D - x) * Δ x / (D - a)) := by
      have habs : |I x * ((D - x) * Δ x / (D - a))| ≤ (c / t) * E / (D - a) * (x - D) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hI0, abs_of_pos hDa,
          show |D - x| = x - D by rw [abs_sub_comm]; exact abs_of_nonneg hxD]
        calc I x * ((x - D) * |Δ x| / (D - a)) ≤ (c / t) * ((x - D) * E / (D - a)) := by
              apply mul_le_mul hI1 _ (by positivity) (by positivity)
              apply div_le_div_of_nonneg_right _ hDa.le
              exact mul_le_mul_of_nonneg_left (hΔ x hxf) hxD
          _ = _ := by ring
      linarith [neg_abs_le (I x * ((D - x) * Δ x / (D - a)))]
    have hk : κp / 2 * (x - D) = κp * (x - D) - κp / 2 * (x - D) := by ring
    have hk2 : (c / t) * E / (D - a) * (x - D) ≤ κp / 2 * (x - D) :=
      mul_le_mul_of_nonneg_right hsmallpre hxD
    nlinarith
  · intro x hx
    have hxf : x ∈ Ioo f 1 := ⟨hzf.trans_lt hx.1, hx.2⟩
    set P := fun u => θ * I u * ((D - u) * Δ u / (D - a)) with hP
    have heq : (fun u => u - 1 + θ * I u * SX u) =ᶠ[𝓝 x]
        (fun u => (u - 1 + θ * I u * S0 u) + P u) := by
      filter_upwards [Ioi_mem_nhds hxf.1] with u hu
      rw [hSX u hu.le]
      simp only [hP]; ring
    rw [heq.deriv_eq]
    have hd0 : DifferentiableAt ℝ (fun u => u - 1 + θ * I u * S0 u) x := by
      by_contra hnd
      have := hslope x hx
      rw [deriv_zero_of_not_differentiableAt hnd] at this
      linarith
    have hdP : DifferentiableAt ℝ P x := by
      simp only [hP]
      apply DifferentiableAt.mul
      · exact (differentiableAt_const θ).mul
          (dealerImpact_differentiableAt a t c x ht (hf.trans hxf.1))
      · exact (((differentiableAt_const D).sub differentiableAt_id).mul
          (hΔd x hxf)).div_const _
    rw [deriv_fun_add hd0 hdP]
    -- Lipschitz bound for P on a neighbourhood
    set LI := c / t + c * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / t ^ 2 with hLI
    have hLI0 : 0 ≤ LI := by positivity
    set K := θ * ((LI * E + (c / t) * (E + E')) / (D - a)) with hK
    have hlip : ∀ u ∈ Icc f 1, ∀ v ∈ Icc f 1, |P u - P v| ≤ K * |u - v| := by
      intro u hu v hv
      obtain ⟨hIu0, hIu1⟩ := hIb u hu
      have hIL := dealer_impact_lipschitz a t c f u v ha ht hc hf hu hv
      have hDu : |D - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hD.1, hD.2]
      have hDv : |D - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hD.1, hD.2]
      have hgu : |(D - u) * Δ u - (D - v) * Δ v| ≤ (E + E') * |u - v| := by
        have : (D - u) * Δ u - (D - v) * Δ v = (v - u) * Δ u + (D - v) * (Δ u - Δ v) := by ring
        rw [this]
        calc |(v - u) * Δ u + (D - v) * (Δ u - Δ v)| ≤ |v - u| * |Δ u| + |D - v| * |Δ u - Δ v| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          _ ≤ |u - v| * E + 1 * (E' * |u - v|) := by
              rw [abs_sub_comm v u]
              exact add_le_add (mul_le_mul_of_nonneg_left (hΔ u hu) (abs_nonneg _))
                (mul_le_mul hDv (hΔL u hu v hv) (abs_nonneg _) zero_le_one)
          _ = (E + E') * |u - v| := by ring
      have hgv : |(D - v) * Δ v| ≤ E := by
        rw [abs_mul]
        calc |D - v| * |Δ v| ≤ 1 * E := mul_le_mul hDv (hΔ v hv) (abs_nonneg _) zero_le_one
          _ = E := one_mul E
      have : P u - P v = θ / (D - a) * ((I u - I v) * ((D - v) * Δ v) +
          I u * ((D - u) * Δ u - (D - v) * Δ v)) := by
        simp only [hP]; field_simp; ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ / (D - a))]
      calc θ / (D - a) * |(I u - I v) * ((D - v) * Δ v) + I u * ((D - u) * Δ u - (D - v) * Δ v)|
          ≤ θ / (D - a) * (LI * |u - v| * E + c / t * ((E + E') * |u - v|)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul hIL hgv (abs_nonneg _) (by positivity)
            · rw [abs_mul, abs_of_nonneg (show 0 ≤ I u from hIu0)]
              exact mul_le_mul hIu1 hgu (abs_nonneg _) (by positivity)
        _ = K * |u - v| := by simp only [hK]; field_simp
    have hK0 : 0 ≤ K := by positivity
    have hlipOn : LipschitzOnWith (Real.toNNReal K) P (Ioo f 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]
      exact hlip u ⟨hu.1.le, hu.2.le⟩ v ⟨hv.1.le, hv.2.le⟩
    have hderP := norm_deriv_le_of_lipschitzOn (Ioo_mem_nhds hxf.1 hxf.2) hlipOn
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hK0] at hderP
    have h1 := hslope x hx
    have h2 : K ≤ ν / 2 := by simpa only [hK, hLI] using hsmallpost
    have h3 := neg_abs_le (deriv P x)
    linarith

end Paper1Revision38
