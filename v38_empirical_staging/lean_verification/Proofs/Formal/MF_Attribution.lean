import Mathlib

/-!
# Attribution of billing units: algebraic cores (Online Supplement Section `app:attribution`)

Formalization of the algebraic cores only of Online Supplement Proposition `prop:attr_bill`,
Theorem `thm:attr_proof` and Remark `rem:attr_atom` (splitting, merging and the billing unit).

Covered:
* Proposition `prop:attr_bill`(i): monotonicity of the split bill `n τ(x/n)` in `n` (`split_le`,
  `split_antitone`; the limit `n τ(x/n) → ℓ_τ(x)` is NOT formalized) and the lower envelope
  `∑ τ(v_j) ≥ ℓ(∑ v_j)` given `τ ≥ ℓ` as a hypothesis (`envelope_lower`);
* Proposition `prop:attr_bill`(ii): merging opposite-sign flows never raises a convex fee
  (`merge_opposite_le`);
* Proposition `prop:attr_bill`(iii): split-invariance of the pure kink and, on the positive
  half-line, split-invariance ⇒ linearity (`kink_split_invariant`, `kink_split_invariant_neg`,
  `split_invariant_imp_linear`);
* Proposition `prop:attr_bill`(iv), nonnegative case: no nonzero nonnegative fee is merge-invariant
  (`merge_invariant_zero`);
* the sign-pair contradiction closing Theorem `thm:attr_proof`(ii) (`sign_pair_impossible`);
* the asymmetric-kink algebra of Remark `rem:attr_atom` (`atom_kink_solves`, `atom_kink_necessary`).

Not formalized: Theorem `thm:attr_proof` itself (limits, dominated convergence, the merged margin
`c E[s]`), part (ii-b) (smoothing by a background density), the rebate half of
Proposition `prop:attr_bill`(iv), and the atom margin formula of Remark `rem:attr_atom`.
-/

open Finset

noncomputable section

namespace MFAttribution

/-- Pure kink fee `ℓ(x) = a x₊ + b x₋`. -/
def kinkFee (a b x : ℝ) : ℝ := a * max x 0 + b * max (-x) 0

/-- Convex fee with `τ 0 = 0`: shrinking a flow by `t ∈ [0,1]` shrinks the fee at least
proportionally. -/
lemma scale_le {τ : ℝ → ℝ} (hτ : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0)
    (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : τ (t * x) ≤ t * τ x := by
  have h := hτ.2 (Set.mem_univ x) (Set.mem_univ (0:ℝ)) ht0 (by linarith : (0:ℝ) ≤ 1 - t)
    (by ring)
  simpa [smul_eq_mul, h0] using h

/-- (Splitting, Supplement Proposition `prop:attr_bill`(i)) splitting a flow into `n` equal billing units never raises a
convex fee: `n τ(x/n) ≤ τ(x)`. -/
theorem split_le {τ : ℝ → ℝ} (hτ : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0)
    (x : ℝ) (n : ℕ) (hn : 0 < n) : (n:ℝ) * τ (x / n) ≤ τ x := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]; exact_mod_cast hn
  have h := scale_le hτ h0 x (1 / n) (by positivity) h1
  have hx : (1:ℝ) / n * x = x / n := by ring
  rw [hx] at h
  calc (n:ℝ) * τ (x / n) ≤ (n:ℝ) * (1 / n * τ x) := by
        exact mul_le_mul_of_nonneg_left h hnR.le
    _ = τ x := by field_simp

/-- (Splitting, Supplement Proposition `prop:attr_bill`(i)) the bill `n τ(x/n)` is antitone in the number of units. -/
theorem split_antitone {τ : ℝ → ℝ} (hτ : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0)
    (x : ℝ) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (n:ℝ) * τ (x / n) ≤ (m:ℝ) * τ (x / m) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := lt_of_lt_of_le hmR (by exact_mod_cast hmn)
  have ht1 : (m:ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]; exact_mod_cast hmn
  have h := scale_le hτ h0 (x / m) ((m:ℝ) / n) (by positivity) ht1
  have hx : (m:ℝ) / n * (x / m) = x / n := by field_simp
  rw [hx] at h
  calc (n:ℝ) * τ (x / n) ≤ (n:ℝ) * ((m:ℝ) / n * τ (x / m)) :=
        mul_le_mul_of_nonneg_left h hnR.le
    _ = (m:ℝ) * τ (x / m) := by field_simp

/-- The pure kink is subadditive: billing two flows jointly never costs more. -/
theorem kink_subadd (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kinkFee a b (x + y) ≤ kinkFee a b x + kinkFee a b y := by
  unfold kinkFee
  have h1 : max (x + y) 0 ≤ max x 0 + max y 0 := by
    apply max_le
    · linarith [le_max_left x 0, le_max_left y 0]
    · linarith [le_max_right x 0, le_max_right y 0]
  have h2 : max (-(x + y)) 0 ≤ max (-x) 0 + max (-y) 0 := by
    apply max_le
    · linarith [le_max_left (-x) 0, le_max_left (-y) 0]
    · linarith [le_max_right (-x) 0, le_max_right (-y) 0]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Finite subadditivity of the pure kink. -/
theorem kink_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kinkFee a b (∑ i ∈ s, v i) ≤ ∑ i ∈ s, kinkFee a b (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kinkFee]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    calc kinkFee a b (v j + ∑ i ∈ s, v i)
        ≤ kinkFee a b (v j) + kinkFee a b (∑ i ∈ s, v i) := kink_subadd a b _ _ ha hb
      _ ≤ kinkFee a b (v j) + ∑ i ∈ s, kinkFee a b (v i) := by linarith

/-- (Supplement Proposition `prop:attr_bill`(i)--(ii)) lower envelope: if the fee lies above its kink
linearisation, then for ANY family of billing units whose flows sum to `U`,
the total bill is at least `ℓ(U)`. -/
theorem envelope_lower {ι : Type*} (s : Finset ι) (v : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (τ : ℝ → ℝ) (hτ : ∀ x, kinkFee a b x ≤ τ x) :
    kinkFee a b (∑ i ∈ s, v i) ≤ ∑ i ∈ s, τ (v i) :=
  le_trans (kink_sum_le s v a b ha hb) (Finset.sum_le_sum fun i _ => hτ (v i))

/-- The pure kink's bill is invariant to every same-sign (nonnegative) split. -/
theorem kink_split_invariant {ι : Type*} (s : Finset ι) (v : ι → ℝ) (a b : ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    kinkFee a b (∑ i ∈ s, v i) = ∑ i ∈ s, kinkFee a b (v i) := by
  have hsum : 0 ≤ ∑ i ∈ s, v i := Finset.sum_nonneg hv
  have hL : kinkFee a b (∑ i ∈ s, v i) = a * ∑ i ∈ s, v i := by
    unfold kinkFee
    rw [max_eq_left hsum, max_eq_right (by linarith)]; ring
  rw [hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold kinkFee
  rw [max_eq_left (hv i hi), max_eq_right (by linarith [hv i hi])]; ring

/-- The pure kink's bill is invariant to every same-sign (nonpositive) split. -/
theorem kink_split_invariant_neg {ι : Type*} (s : Finset ι) (v : ι → ℝ) (a b : ℝ)
    (hv : ∀ i ∈ s, v i ≤ 0) :
    kinkFee a b (∑ i ∈ s, v i) = ∑ i ∈ s, kinkFee a b (v i) := by
  have hsum : ∑ i ∈ s, v i ≤ 0 := Finset.sum_nonpos hv
  have hL : kinkFee a b (∑ i ∈ s, v i) = b * ∑ i ∈ s, (-v i) := by
    unfold kinkFee
    rw [max_eq_right hsum, max_eq_left (by linarith), Finset.sum_neg_distrib]
    ring
  rw [hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold kinkFee
  rw [max_eq_right (hv i hi), max_eq_left (by linarith [hv i hi])]; ring

/-- (Supplement Proposition `prop:attr_bill`(iii)) split-invariance characterises the pure kink: a convex fee with
`τ 0 = 0` whose bill is invariant to two-way same-sign splits on the half-line is linear
there, `τ y = y τ 1`. (The negative half-line is symmetric.) -/
theorem split_invariant_imp_linear {τ : ℝ → ℝ} (hτ : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y) :
    ∀ y, 0 ≤ y → τ y = y * τ 1 := by
  -- step 1: τ (t x) = t τ x for x ≥ 0, t ∈ [0,1]
  have hom : ∀ x t, 0 ≤ x → 0 ≤ t → t ≤ 1 → τ (t * x) = t * τ x := by
    intro x t hx ht0 ht1
    have e : t * x + (1 - t) * x = x := by ring
    have hs := hadd (t * x) ((1 - t) * x) (mul_nonneg ht0 hx)
      (mul_nonneg (by linarith) hx)
    rw [e] at hs
    have u1 := scale_le hτ h0 x t ht0 ht1
    have u2 := scale_le hτ h0 x (1 - t) (by linarith) (by linarith)
    linarith
  intro y hy
  rcases le_or_gt y 1 with hy1 | hy1
  · simpa using hom 1 y zero_le_one hy hy1
  · have hypos : 0 < y := by linarith
    have h := hom y (1 / y) hy (by positivity) (by rw [div_le_one hypos]; linarith)
    have e : 1 / y * y = 1 := by field_simp
    rw [e] at h
    field_simp at h
    linarith

/-- (Supplement Proposition `prop:attr_bill`(iv), nonnegative case) no nonzero nonnegative fee is invariant to merging:
additivity on all of ℝ plus nonnegativity forces `τ ≡ 0`. -/
theorem merge_invariant_zero {τ : ℝ → ℝ} (hnn : ∀ x, 0 ≤ τ x)
    (hadd : ∀ x y, τ (x + y) = τ x + τ y) : ∀ x, τ x = 0 := by
  have h00 : τ 0 = 0 := by have := hadd 0 0; simp at this; linarith
  intro x
  have h := hadd x (-x)
  simp [h00] at h
  linarith [hnn x, hnn (-x)]

/-- (Supplement Proposition `prop:attr_bill`(ii)) merging opposite-sign flows never raises a convex nonnegative fee. -/
theorem merge_opposite_le {τ : ℝ → ℝ} (hτ : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0)
    (hnn : ∀ x, 0 ≤ τ x) (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 0) :
    τ (x + y) ≤ τ x + τ y := by
  rcases le_or_gt 0 (x + y) with hs | hs
  · rcases eq_or_lt_of_le hx with hx0 | hxpos
    · have : y = 0 := by linarith
      subst this; rw [← hx0]; simp [h0]
    · have ht0 : 0 ≤ (x + y) / x := div_nonneg hs hx
      have ht1 : (x + y) / x ≤ 1 := by rw [div_le_one hxpos]; linarith
      have h := scale_le hτ h0 x ((x + y) / x) ht0 ht1
      have e : (x + y) / x * x = x + y := by field_simp
      rw [e] at h
      nlinarith [hnn x, hnn y, mul_le_mul_of_nonneg_right ht1 (hnn x)]
  · have hyneg : y < 0 := by linarith
    have ht0 : 0 ≤ (x + y) / y := div_nonneg_of_nonpos hs.le hy
    have ht1 : (x + y) / y ≤ 1 := by rw [div_le_one_of_neg hyneg]; linarith
    have h := scale_le hτ h0 y ((x + y) / y) ht0 ht1
    have e : (x + y) / y * y = x + y := div_mul_cancel₀ (x + y) hyneg.ne
    rw [e] at h
    nlinarith [hnn x, hnn y, mul_le_mul_of_nonneg_right ht1 (hnn y)]

/-- (Supplement Theorem `thm:attr_proof`(ii), last step) once merging makes the twin's marginal fee linear in its
signal, `M(s) = c E[s]`, no fee locks both sign-twins: their lock conditions add up to
`0 ≥ ḡ(μ₊+μ₋) > 0`. -/
theorem sign_pair_impossible (c gbar μp μm : ℝ) (hg : 0 < gbar) (hp : 0 < μp)
    (hm : 0 < μm) : ¬ (gbar * μp ≤ c * μp ∧ gbar * μm ≤ -c * μm) := by
  rintro ⟨h1, h2⟩
  have : gbar ≤ c := le_of_mul_le_mul_right h1 hp
  have : gbar ≤ -c := le_of_mul_le_mul_right (by linarith) hm
  linarith

/-- Ex post merging with a pure kink is always weakly cheaper than a separate unit
(the incremental merged fee never exceeds the stand-alone fee). -/
theorem merge_incremental_le (a b u0 y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kinkFee a b (u0 + y) - kinkFee a b u0 ≤ kinkFee a b y := by
  linarith [kink_subadd a b u0 y ha hb]

/-- (Supplement Remark `rem:attr_atom`) the asymmetric kink that solves both lock conditions (bracket algebra) with equality for the independent sign-twins
under free attribution when `P(u0=0)=p0>0`, `P(u0>0)=Pp`, `P(u0<0)=Pm`. -/
theorem atom_kink_solves (gbar p0 Pp Pm : ℝ) (hp0 : 0 < p0) (hsum : Pp + Pm + p0 = 1) :
    let a := gbar * (2 * Pm + p0) / p0
    let b := gbar * (2 * Pp + p0) / p0
    a * (Pp + p0) - b * Pm = gbar ∧ b * (Pm + p0) - a * Pp = gbar := by
  intro a b
  have hPp : Pp = 1 - Pm - p0 := by linarith
  constructor
  · simp only [a, b]; field_simp; rw [hPp]; ring
  · simp only [a, b]; field_simp; rw [hPp]; ring

/-- (Supplement Remark `rem:attr_atom`) necessity: locking both sign-twins forces `(a+b) p0 ≥ 2 ḡ`. -/
theorem atom_kink_necessary (a b gbar p0 Pp Pm : ℝ)
    (h1 : gbar ≤ a * (Pp + p0) - b * Pm) (h2 : gbar ≤ b * (Pm + p0) - a * Pp) :
    2 * gbar ≤ (a + b) * p0 := by nlinarith

end MFAttribution

#print axioms MFAttribution.split_le
#print axioms MFAttribution.split_antitone
#print axioms MFAttribution.kink_subadd
#print axioms MFAttribution.kink_sum_le
#print axioms MFAttribution.envelope_lower
#print axioms MFAttribution.kink_split_invariant
#print axioms MFAttribution.kink_split_invariant_neg
#print axioms MFAttribution.split_invariant_imp_linear
#print axioms MFAttribution.merge_invariant_zero
#print axioms MFAttribution.merge_opposite_le
#print axioms MFAttribution.sign_pair_impossible
#print axioms MFAttribution.merge_incremental_le
#print axioms MFAttribution.atom_kink_solves
#print axioms MFAttribution.atom_kink_necessary
#print axioms MFAttribution.scale_le
