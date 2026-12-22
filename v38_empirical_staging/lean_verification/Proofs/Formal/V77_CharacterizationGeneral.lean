import Mathlib

/-!
# Which records allow a lock: general cones, any set of possibly dormant strategies

thm:char_record of the Online Supplement in the printed generality.  Strategy `i ∈ ι` chooses `x i` in a
closed convex cone `C i` of a finite-dimensional normed space `E i`; the supervisor sees `L x` for a
linear `L`; the strategies in `D` may be dormant; `g > 0` is the ceiling on unit profit.

* `lock_iff_step`: prop:char_exact(i), a charge locks every admissible population iff inequality (L) holds.
* `Poly`, `Poly.add_line`, `Poly.image_closed`: a cone given by finitely many linear inequalities, one step
  of Fourier-Motzkin elimination, and the closedness of its linear images.
* `image_closed_of_no_free`: the image of a closed cone that meets the kernel only at `0` is closed.
* `positive_functional`: the linear charge of the proof, from Farkas' lemma and compactness.
* `char_record`: the equivalence of (1), (2) and (3) when `D` is everything or every `C j` is polyhedral.
* `char_record_reversible`: part (i); `char_record_additive`, `total_locks`: part (ii).

Differences from print.
* A payoff equal to `-∞` is a set `A` of possible positions, as in `V77_Characterization`.
* In (1) the charge is nonnegative on the records of possible actions; in (2) it is nonnegative, convex and
  positively homogeneous on the whole record space, which is more than printed.
* The linear charge of `positive_functional` is found by a finite cover instead of a relative interior.
* In part (i) "the i-th unit vector is a combination of the rows of `L`" is stated as: some linear map of
  the record gives `x i` for every possible `x`.  The two agree when the cones span their spaces.
-/

set_option linter.unusedSectionVars false

open Finset Set

namespace V77CharGen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## Setting -/

/-- `x` with the action of `i` replaced by `0`. -/
def drop (i : ι) (x : ∀ i, E i) : ∀ i, E i := Function.update x i 0

/-- `x` with the actions of all strategies in `S` replaced by `0`. -/
def dropS (S : Finset ι) (x : ∀ i, E i) : ∀ i, E i := fun i => if i ∈ S then 0 else x i

/-- The possible actions: `x i ∈ C i` for every `i`. -/
def Pos (C : ∀ i, PointedCone ℝ (E i)) : Set (∀ i, E i) := {x | ∀ i, x i ∈ C i}

/-- A population: positions `A` that are possible (`W = -∞` off `A`), payoff `W`, dormant set `S`. -/
def Admissible (g : ℝ) (A : Set (∀ i, E i)) (W : (∀ i, E i) → ℝ) (S : Finset ι) : Prop :=
  ∀ x ∈ A, ∀ i ∈ S, drop i x ∈ A ∧ W x ≤ W (drop i x) + g * ‖x i‖

/-- From no possible position does the firm lose by setting the strategies in `S` to zero. -/
def Locks (U : (∀ i, E i) → ℝ) (A : Set (∀ i, E i)) (W : (∀ i, E i) → ℝ) (S : Finset ι) : Prop :=
  ∀ x ∈ A, W x - U x ≤ W (dropS S x) - U (dropS S x)

/-- The bill `U` locks every admissible population with actions in the cones and dormant set in `D`. -/
def LocksAll (C : ∀ i, PointedCone ℝ (E i)) (g : ℝ) (D : Set ι) (U : (∀ i, E i) → ℝ) : Prop :=
  ∀ (A : Set (∀ i, E i)) (W : (∀ i, E i) → ℝ) (S : Finset ι), A ⊆ Pos C → ↑S ⊆ D →
    Admissible g A W S → Locks U A W S

/-- Inequality (L). -/
def Step (C : ∀ i, PointedCone ℝ (E i)) (g : ℝ) (D : Set ι) (U : (∀ i, E i) → ℝ) : Prop :=
  ∀ x ∈ Pos C, ∀ i ∈ D, U (drop i x) + g * ‖x i‖ ≤ U x

lemma drop_self (i : ι) (x : ∀ i, E i) : drop i x i = 0 := by simp [drop]

lemma drop_ne {i j : ι} (h : j ≠ i) (x : ∀ i, E i) : drop i x j = x j := by simp [drop, h]

lemma drop_idem (i : ι) (x : ∀ i, E i) : drop i (drop i x) = drop i x := by simp [drop]

lemma drop_add (i : ι) (x y : ∀ i, E i) : drop i (x + y) = drop i x + drop i y := by
  funext j; by_cases h : j = i
  · subst h; simp [drop]
  · simp [drop, h]

lemma drop_smul (i : ι) (c : ℝ) (x : ∀ i, E i) : drop i (c • x) = c • drop i x := by
  funext j; by_cases h : j = i
  · subst h; simp [drop]
  · simp [drop, h]

lemma drop_split (i : ι) (x : ∀ i, E i) : x = drop i x + Pi.single i (x i) := by
  funext j; by_cases h : j = i
  · subst h; simp [drop]
  · simp [drop, h]

lemma dropS_insert (i : ι) (S : Finset ι) (x : ∀ i, E i) :
    dropS (insert i S) x = dropS S (drop i x) := by
  funext j; by_cases h : j = i
  · subst h; simp [dropS, drop]
  · simp [dropS, drop, h]

lemma dropS_empty (x : ∀ i, E i) : dropS ∅ x = x := by funext j; simp [dropS]

lemma dropS_singleton (i : ι) (x : ∀ i, E i) : dropS {i} x = drop i x := by
  rw [← insert_empty_eq i, dropS_insert, dropS_empty]

variable {C : ∀ i, PointedCone ℝ (E i)}

lemma pos_zero : (0 : ∀ i, E i) ∈ Pos C := fun i => (C i).zero_mem

lemma pos_add {x y : ∀ i, E i} (hx : x ∈ Pos C) (hy : y ∈ Pos C) : x + y ∈ Pos C :=
  fun i => (C i).add_mem (hx i) (hy i)

lemma pos_smul {c : ℝ} (hc : 0 ≤ c) {x : ∀ i, E i} (hx : x ∈ Pos C) : c • x ∈ Pos C :=
  fun i => (C i).smul_mem hc (hx i)

lemma pos_drop {x : ∀ i, E i} (hx : x ∈ Pos C) (i : ι) : drop i x ∈ Pos C := fun j => by
  by_cases h : j = i
  · subst h; rw [drop_self]; exact (C j).zero_mem
  · rw [drop_ne h]; exact hx j

lemma pos_single {i : ι} {a : E i} (ha : a ∈ C i) : (Pi.single i a : ∀ i, E i) ∈ Pos C := fun j => by
  by_cases h : j = i
  · subst h; simpa using ha
  · rw [Pi.single_eq_of_ne h]; exact (C j).zero_mem

/-- **prop:char_exact(i), any cones.** -/
theorem lock_iff_step (g : ℝ) (D : Set ι) (U : (∀ i, E i) → ℝ) :
    LocksAll C g D U ↔ Step C g D U := by
  constructor
  · intro h x hx i hi
    have hadm : Admissible g {x, drop i x} (fun y => g * ‖y i‖) {i} := by
      intro y hy j hj
      rw [Finset.mem_singleton] at hj; subst hj
      refine ⟨?_, by simp [drop_self]⟩
      rcases hy with rfl | rfl
      · right; rfl
      · right; exact drop_idem _ _
    have := h {x, drop i x} (fun y => g * ‖y i‖) {i} (by
      rintro y (rfl | rfl)
      · exact hx
      · exact pos_drop hx i) (by simpa using hi) hadm x (by simp)
    simp only [dropS_singleton, drop_self, norm_zero, mul_zero] at this
    linarith
  · intro h A W S hA
    induction S using Finset.induction_on with
    | empty => intro _ _ x _; rw [dropS_empty]
    | insert i S _ ih =>
      intro hS hadm x hx
      have hS' : (↑S : Set ι) ⊆ D := fun j hj => hS (by simp [Finset.mem_coe.1 hj])
      obtain ⟨hd, hW⟩ := hadm x hx i (mem_insert_self i S)
      have h1 := ih hS' (fun y hy j hj => hadm y hy j (mem_insert_of_mem hj)) (drop i x) hd
      have h2 := h x (hA hx) i (hS (by simp))
      rw [dropS_insert]; linarith

/-- The span of the possible actions consists of differences of possible actions. -/
lemma mem_span_pos {k : ∀ i, E i} (hk : k ∈ Submodule.span ℝ (Pos C)) :
    ∃ u ∈ Pos C, ∃ v ∈ Pos C, k = u - v := by
  induction hk using Submodule.span_induction with
  | mem x hx => exact ⟨x, hx, 0, pos_zero, by simp⟩
  | zero => exact ⟨0, pos_zero, 0, pos_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨u', hu', v', hv', rfl⟩ := hy
    exact ⟨u + u', pos_add hu hu', v + v', pos_add hv hv', by abel⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rcases le_total 0 c with hc | hc
    · exact ⟨c • u, pos_smul hc hu, c • v, pos_smul hc hv, smul_sub _ _ _⟩
    · refine ⟨(-c) • v, pos_smul (by linarith) hv, (-c) • u, pos_smul (by linarith) hu, ?_⟩
      rw [smul_sub, neg_smul, neg_smul]; abel

/-! ## Necessity -/

/-- (3a), no free action. -/
def NoFree (C : ∀ i, PointedCone ℝ (E i)) (L : (∀ i, E i) →ₗ[ℝ] F) (i : ι) : Prop :=
  ∀ k ∈ Pos C, L k = 0 → k i = 0

/-- (3b), no hidden reversal: a change in the span of the possible actions that the record does not show
moves `i` by an action that can be undone only if it does not move `i`. -/
def NoReversal (C : ∀ i, PointedCone ℝ (E i)) (L : (∀ i, E i) →ₗ[ℝ] F) (i : ι) : Prop :=
  ∀ k ∈ Submodule.span ℝ (Pos C), L k = 0 → k i ∈ C i → -k i ∈ C i → k i = 0

/-- **(1) ⇒ (3).** The charge need only be nonnegative on the records of possible actions. -/
theorem necessity {L : (∀ i, E i) →ₗ[ℝ] F} {g : ℝ} (hg : 0 < g) {D : Set ι} {T : F → ℝ}
    (h0 : ∀ x ∈ Pos C, 0 ≤ T (L x)) (h : Step C g D fun x => T (L x)) {i : ι} (hi : i ∈ D) :
    NoFree C L i ∧ NoReversal C L i := by
  constructor
  · intro k hk hLk
    by_contra hne
    have hpos : 0 < g * ‖k i‖ := mul_pos hg (norm_pos_iff.2 hne)
    have key : ∀ n : ℕ, T (L ((n : ℝ) • drop i k)) + n * (g * ‖k i‖) ≤ T (L 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hz : (n : ℝ) • drop i k ∈ Pos C := pos_smul n.cast_nonneg (pos_drop hk i)
        have h1 := h _ (pos_add hz hk) i hi
        have e1 : drop i ((n : ℝ) • drop i k + k) = ((n + 1 : ℕ) : ℝ) • drop i k := by
          rw [drop_add, drop_smul, drop_idem]; push_cast; rw [add_smul, one_smul]
        have e2 : ((n : ℝ) • drop i k + k) i = k i := by simp [drop_self]
        simp only [e1, e2, map_add, hLk, add_zero] at h1
        push_cast at h1 ⊢
        simp only [map_smul] at h1 ih ⊢
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (T (L 0) / (g * ‖k i‖))
    rw [div_lt_iff₀ hpos] at hn
    linarith [key n, h0 _ (pos_smul n.cast_nonneg (pos_drop hk i) : (n : ℝ) • drop i k ∈ Pos C)]
  · intro k hk hLk h1 h2
    by_contra hne
    have hpos : 0 < g * ‖k i‖ := mul_pos hg (norm_pos_iff.2 hne)
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_span_pos hk
    set k := u - v with hkdef
    -- `x = v` and `x + k = u`, both without `i`
    have hx := pos_drop hv i
    have hxu := pos_drop hu i
    have a1 := h _ (pos_add hxu (pos_single h1)) i hi
    have a2 := h _ (pos_add hx (pos_single h2)) i hi
    have d : ∀ (w : ∀ i, E i) (a : E i), drop i (drop i w + Pi.single i a) = drop i w := fun w a => by
      funext j; by_cases hj : j = i
      · subst hj; simp [drop]
      · simp [drop, hj]
    have c : ∀ (w : ∀ i, E i) (a : E i), (drop i w + Pi.single i a) i = a := fun w a => by
      simp [drop]
    have huv : drop i u = drop i v + drop i k := by rw [← drop_add, hkdef]; congr 1; abel
    have r1 : L (drop i u + Pi.single i (k i)) = L (drop i v) := by
      rw [huv, add_assoc, ← drop_split, map_add, hLk, add_zero]
    have r2 : L (drop i v + Pi.single i (-k i)) = L (drop i u) := by
      have : drop i u = drop i v + Pi.single i (-k i) + k := by
        have e := drop_split i k
        rw [huv, Pi.single_neg]
        nth_rewrite 3 [e]
        abel
      rw [this, map_add L (_ + _) k, hLk, add_zero]
    simp only [d, c, r1] at a1
    simp only [d, c, r2, norm_neg] at a2
    linarith

/-! ## Closed images -/

/-- A polyhedral cone: finitely many linear inequalities. -/
def Poly {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∃ s : Finset (V →ₗ[ℝ] ℝ), S = {x | ∀ f ∈ s, 0 ≤ f x}

section poly
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma Poly.isClosed {S : Set V} (h : Poly S) : IsClosed S := by
  obtain ⟨s, rfl⟩ := h
  have : {x : V | ∀ f ∈ s, 0 ≤ f x} = ⋂ f ∈ s, {x | 0 ≤ f x} := by ext; simp
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_le continuous_const f.continuous_of_finiteDimensional

/-- One step of Fourier-Motzkin elimination: adding a line to a polyhedral cone. -/
lemma Poly.add_line {S : Set V} (h : Poly S) (k : V) : Poly {x | ∃ t : ℝ, x + t • k ∈ S} := by
  classical
  obtain ⟨s, rfl⟩ := h
  refine ⟨(s.filter fun f => f k = 0) ∪ ((s.filter fun f => 0 < f k) ×ˢ (s.filter fun f => f k < 0)).image
    (fun p => (-(p.2 k)) • p.1 + p.1 k • p.2), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨t, ht⟩ f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
      simpa [h2] using ht f h1
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpq
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 h1
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 h2
      have a := ht p p1
      have b := ht q q1
      simp only at p2 q2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (neg_pos.2 q2).le a, mul_nonneg p2.le b]
  · intro hx
    -- lower bounds `-f x / f k` for `f k > 0`, upper bounds for `f k < 0`
    have hzero : ∀ f ∈ s, f k = 0 → 0 ≤ f x := fun f hf h0 =>
      hx f (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hf, h0⟩))
    have hpair : ∀ p ∈ s, 0 < p k → ∀ q ∈ s, q k < 0 → -(p x) / p k ≤ -(q x) / q k := by
      intro p hp p2 q hq q2
      have := hx ((-(q k)) • p + p k • q) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp, p2⟩, Finset.mem_filter.2 ⟨hq, q2⟩⟩, rfl⟩))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
      rw [div_le_iff₀ p2, div_mul_eq_mul_div, le_div_iff_of_neg q2]
      nlinarith
    obtain ⟨t, h1, h2⟩ : ∃ t : ℝ, (∀ p ∈ s, 0 < p k → -(p x) / p k ≤ t) ∧
        ∀ q ∈ s, q k < 0 → t ≤ -(q x) / q k := by
      by_cases hne : (s.filter fun f => 0 < f k).Nonempty
      · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun f => -(f x) / f k) hne
        obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
        exact ⟨-(p x) / p k, fun p' h h' => hmax p' (Finset.mem_filter.2 ⟨h, h'⟩),
          fun q hq q2 => hpair p p1 p2 q hq q2⟩
      · have hno : ∀ p ∈ s, ¬0 < p k := fun p hp h => hne ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩
        by_cases hne' : (s.filter fun f => f k < 0).Nonempty
        · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ (fun f => -(f x) / f k) hne'
          exact ⟨-(q x) / q k, fun p hp h => absurd h (hno p hp),
            fun q' h h' => hmin q' (Finset.mem_filter.2 ⟨h, h'⟩)⟩
        · exact ⟨0, fun p hp h => absurd h (hno p hp),
            fun q hq h => absurd ⟨q, Finset.mem_filter.2 ⟨hq, h⟩⟩ hne'⟩
    refine ⟨t, fun f hf => ?_⟩
    rcases lt_trichotomy (f k) 0 with h | h | h
    · have := h2 f hf h
      rw [le_div_iff_of_neg h] at this; linarith
    · rw [h, mul_zero, add_zero]; exact hzero f hf h
    · have := h1 f hf h
      rw [div_le_iff₀ h] at this; linarith

/-- Adding a subspace to a polyhedral cone. -/
lemma Poly.add_submodule {S : Set V} (h : Poly S) (K : Submodule ℝ V) :
    Poly {x | ∃ k ∈ K, x + k ∈ S} := by
  obtain ⟨s, rfl⟩ : K.FG := IsNoetherian.noetherian K
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s _ ih =>
    convert ih.add_line a using 1
    ext x
    simp only [Finset.coe_insert, Submodule.mem_span_insert, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨t, z, hz, rfl⟩, hx⟩
      exact ⟨t, z, hz, by rwa [add_assoc]⟩
    · rintro ⟨t, z, hz, hx⟩
      exact ⟨_, ⟨t, z, hz, rfl⟩, by rwa [← add_assoc]⟩

/-- A linear image of a polyhedral cone is closed. -/
theorem Poly.image_closed {S : Set V} (h : Poly S) (L : V →ₗ[ℝ] F) : IsClosed (L '' S) := by
  obtain ⟨r, hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨R, hR⟩ := LinearMap.exists_extend r
  have hLR : ∀ x, L (R (L x)) = L x := fun x => by
    have h1 : R (L x) = r (L.rangeRestrict x) := by rw [← hR]; rfl
    have h2 := LinearMap.congr_fun hr (L.rangeRestrict x)
    rw [h1]; exact congrArg Subtype.val h2
  have e : L '' S = (L.range : Set F) ∩ R ⁻¹' {x | ∃ k ∈ L.ker, x + k ∈ S} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x - R (L x), by simp [hLR], by simpa using hx⟩
    · rintro ⟨⟨x, rfl⟩, k, hk, hx⟩
      exact ⟨_, hx, by rw [map_add, hLR, LinearMap.mem_ker.1 hk, add_zero]⟩
  rw [e]
  exact (Submodule.closed_of_finiteDimensional _).inter
    ((h.add_submodule _).isClosed.preimage R.continuous_of_finiteDimensional)

end poly

lemma poly_pos (h : ∀ j, Poly (C j : Set (E j))) : Poly (Pos C) := by
  classical
  choose s hs using h
  refine ⟨univ.biUnion fun j => (s j).image fun f => f ∘ₗ LinearMap.proj j, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_ofPred_eq, Pos]
  constructor
  · rintro hx _ ⟨j, f, hf, rfl⟩
    have := hx j
    rw [← SetLike.mem_coe, hs j] at this
    exact this f hf
  · intro hx j
    rw [← SetLike.mem_coe, hs j]
    exact fun f hf => hx _ ⟨j, f, hf, rfl⟩

lemma pos_closed (hC : ∀ i, IsClosed (C i : Set (E i))) : IsClosed (Pos C) := by
  have : Pos C = ⋂ i, (fun x : ∀ i, E i => x i) ⁻¹' (C i : Set (E i)) := by ext; simp [Pos]
  rw [this]; exact isClosed_iInter fun i => (hC i).preimage (continuous_apply i)

/-- If the kernel meets the closed cone only at `0`, the image is closed. -/
theorem image_closed_of_no_free (hC : ∀ i, IsClosed (C i : Set (E i))) (L : (∀ i, E i) →ₗ[ℝ] F)
    (h : ∀ k ∈ Pos C, L k = 0 → k = 0) : IsClosed (L '' Pos C) := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hP := pos_closed hC
  -- `‖L x‖ ≥ ε ‖x‖` on the cone
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ x ∈ Pos C, ε * ‖x‖ ≤ ‖L x‖ := by
    have hK : IsCompact (Pos C ∩ Metric.sphere (0 : ∀ i, E i) 1) := (isCompact_sphere _ _).inter_left hP
    have hscale : ∀ ε : ℝ, (∀ x ∈ Pos C ∩ Metric.sphere (0 : ∀ i, E i) 1, ε ≤ ‖L x‖) →
        ∀ x ∈ Pos C, ε * ‖x‖ ≤ ‖L x‖ := fun ε hε x hx => by
      rcases eq_or_ne x 0 with rfl | hne
      · simp
      · have hn : 0 < ‖x‖ := norm_pos_iff.2 hne
        have := hε (‖x‖⁻¹ • x) ⟨pos_smul (by positivity) hx, by
          simp [norm_smul, hn.ne']⟩
        rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at this
        exact this
    rcases (Pos C ∩ Metric.sphere (0 : ∀ i, E i) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, hscale 1 (by rw [he]; simp)⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hLc.norm.continuousOn
      refine ⟨‖L x‖, norm_pos_iff.2 fun h0 => ?_, hscale _ fun y hy => hmin hy⟩
      have := h x hx.1 h0
      rw [this] at hx; simp at hx
  refine isClosed_of_closure_subset fun y hy => ?_
  set K := Pos C ∩ Metric.closedBall (0 : ∀ i, E i) ((‖y‖ + 1) / ε)
  have hK : IsCompact (L '' K) := ((isCompact_closedBall _ _).inter_left hP).image hLc
  have h1 : y ∈ closure (Metric.ball y 1 ∩ L '' Pos C) :=
    Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hy⟩
  have h2 : Metric.ball y 1 ∩ L '' Pos C ⊆ L '' K := by
    rintro _ ⟨hz, x, hx, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hε, mul_comm]
    refine (hle x hx).trans ?_
    have h3 : ‖L x - y‖ < 1 := by simpa [dist_eq_norm] using hz
    have h4 := norm_add_le (L x - y) y
    rw [sub_add_cancel] at h4; linarith
  have h3 := closure_mono h2 h1
  rw [hK.isClosed.closure_eq] at h3
  exact (Set.image_mono Set.inter_subset_left) h3

/-! ## Sufficiency -/

/-- Farkas and compactness: on a compact part `Y` of a closed convex cone `M` whose elements cannot be
reversed in `M`, some linear functional that is nonnegative on `M` is positive. -/
theorem positive_functional {M : Set F} (h0 : (0 : F) ∈ M) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    (hsm : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ M, c • x ∈ M) (hcl : IsClosed M) {Y : Set F} (hY : IsCompact Y)
    (hYM : Y ⊆ M) (hrev : ∀ y ∈ Y, -y ∉ M) :
    ∃ l : F →L[ℝ] ℝ, (∀ x ∈ M, 0 ≤ l x) ∧ ∀ y ∈ Y, 0 < l y := by
  let P : ProperCone ℝ F :=
    { carrier := M
      add_mem' := fun {a b} ha hb => hadd a ha b hb
      zero_mem' := h0
      smul_mem' := fun c x hx => hsm c.1 c.2 x hx
      isClosed' := hcl }
  suffices ∃ l : F →L[ℝ] ℝ, (∀ x ∈ M, 0 ≤ l x) ∧ ∀ y ∈ Y ∩ M, 0 < l y by
    obtain ⟨l, h1, h2⟩ := this
    exact ⟨l, h1, fun y hy => h2 y ⟨hy, hYM hy⟩⟩
  refine hY.induction_on (p := fun s => ∃ l : F →L[ℝ] ℝ, (∀ x ∈ M, 0 ≤ l x) ∧ ∀ y ∈ s ∩ M, 0 < l y)
    ⟨0, by simp, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨l, h1, h2⟩
    exact ⟨l, h1, fun y hy => h2 y ⟨hst hy.1, hy.2⟩⟩
  · rintro s t ⟨l, h1, h2⟩ ⟨l', h1', h2'⟩
    refine ⟨l + l', fun x hx => add_nonneg (h1 x hx) (h1' x hx), ?_⟩
    rintro y ⟨hy | hy, hM⟩
    · exact add_pos_of_pos_of_nonneg (h2 y ⟨hy, hM⟩) (h1' y hM)
    · exact add_pos_of_nonneg_of_pos (h1 y hM) (h2' y ⟨hy, hM⟩)
  · intro y hy
    obtain ⟨l, h1, h2⟩ := P.hyperplane_separation_point (x₀ := -y) (hrev y hy)
    rw [map_neg, neg_lt_zero] at h2
    exact ⟨{z | 0 < l z}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const l.continuous).mem_nhds h2),
      l, h1, fun z hz => hz.1⟩

lemma image_cone (L : (∀ i, E i) →ₗ[ℝ] F) : (0 : F) ∈ L '' Pos C ∧
    (∀ x ∈ L '' Pos C, ∀ y ∈ L '' Pos C, x + y ∈ L '' Pos C) ∧
    ∀ c : ℝ, 0 ≤ c → ∀ x ∈ L '' Pos C, c • x ∈ L '' Pos C := by
  refine ⟨⟨0, pos_zero, map_zero L⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x + y, pos_add hx hy, map_add L x y⟩
  · rintro c hc _ ⟨x, hx, rfl⟩; exact ⟨c • x, pos_smul hc hx, map_smul L c x⟩

/-- An action of `i` whose record can be reversed can itself be reversed. -/
lemma reversible_of_record {L : (∀ i, E i) →ₗ[ℝ] F} {i : ι} (h : NoFree C L i) {a : E i} (ha : a ∈ C i)
    (hr : -L (Pi.single i a) ∈ L '' Pos C) : -a ∈ C i := by
  obtain ⟨x, hx, hLx⟩ := hr
  have := h (x + Pi.single i a) (pos_add hx (pos_single ha)) (by rw [map_add, hLx]; abel)
  rw [Pi.add_apply, Pi.single_eq_same] at this
  rw [← eq_neg_of_add_eq_zero_left this]; exact hx i

/-- A linear map of the record that vanishes exactly when `x i ∈ K_i`. -/
lemma exists_part (L : (∀ i, E i) →ₗ[ℝ] F) (i : ι) : ∃ p : F →ₗ[ℝ] E i,
    ∃ q : E i →ₗ[ℝ] E i, (∀ x ∈ Pos C, p (L x) = q (x i)) ∧
      ∀ a, q a = 0 → ∃ k ∈ Submodule.span ℝ (Pos C), L k = 0 ∧ k i = a := by
  set S := Submodule.span ℝ (Pos C)
  set K : Submodule ℝ (E i) := (S ⊓ L.ker).map (LinearMap.proj i)
  obtain ⟨W, hW⟩ := K.exists_isCompl
  set q : E i →ₗ[ℝ] E i := W.subtype ∘ₗ W.projectionOnto K hW.symm with hq
  have hker : ∀ a, q a = 0 ↔ a ∈ K := fun a => by
    rw [hq, LinearMap.comp_apply, Submodule.subtype_apply, ZeroMemClass.coe_eq_zero,
      Submodule.projectionOnto_apply_eq_zero_iff]
  -- factor `q ∘ proj i` through `L` on the span
  set M := L.domRestrict S
  obtain ⟨r, hr⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  obtain ⟨R, hR⟩ := LinearMap.exists_extend r
  have hMR : ∀ x, M (R (M x)) = M x := fun x => by
    have h1 : R (M x) = r (M.rangeRestrict x) := by rw [← hR]; rfl
    rw [h1]; exact congrArg Subtype.val (LinearMap.congr_fun hr (M.rangeRestrict x))
  refine ⟨(q ∘ₗ LinearMap.proj i) ∘ₗ S.subtype ∘ₗ R, q, fun x hx => ?_, fun a ha => ?_⟩
  · have hxS : x ∈ S := Submodule.subset_span hx
    have h1 := hMR ⟨x, hxS⟩
    have h2 : q ((x - (R (L x) : ∀ i, E i)) i) = 0 :=
      (hker _).2 ⟨x - R (L x), ⟨S.sub_mem hxS (R (L x)).2, by
        show L (x - (R (L x) : ∀ i, E i)) = 0
        rw [map_sub, sub_eq_zero]; exact h1.symm⟩, rfl⟩
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h2
    exact h2.symm
  · obtain ⟨k, ⟨hk, hLk⟩, rfl⟩ := (hker a).1 ha
    exact ⟨k, hk, hLk, rfl⟩

/-- The linear charge: nonnegative on the records of possible actions and positive on the records of
given compact sets of irreversible actions. -/
lemma linear_charge {L : (∀ i, E i) →ₗ[ℝ] F} (hcl : IsClosed (L '' Pos C)) {D : Set ι}
    (hfree : ∀ i ∈ D, NoFree C L i) (K : ∀ i, Set (E i)) (hK : ∀ i, IsCompact (K i))
    (hKC : ∀ i, K i ⊆ C i) (hrev : ∀ i ∈ D, ∀ a ∈ K i, -a ∉ C i) :
    ∃ l : F →L[ℝ] ℝ, (∀ x ∈ Pos C, 0 ≤ l (L x)) ∧ ∀ i ∈ D, ∀ a ∈ K i, 0 < l (L (Pi.single i a)) := by
  classical
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  set Y : Set F := ⋃ i ∈ D, (fun a : E i => L (Pi.single i a)) '' K i with hY
  have hYc : IsCompact Y := (Set.toFinite D).isCompact_biUnion fun i _ =>
    (hK i).image (hLc.comp (continuous_single i))
  obtain ⟨h0, h1, h2⟩ := image_cone (C := C) L
  obtain ⟨l, hl, hpos⟩ := positive_functional h0 h1 h2 hcl hYc (by
      intro y hy
      obtain ⟨i, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨_, pos_single (hKC i ha), rfl⟩) (by
      intro y hy
      obtain ⟨i, hi, a, ha, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact fun hr => hrev i hi a ha (reversible_of_record (hfree i hi) (hKC i ha) hr))
  exact ⟨l, fun x hx => hl _ ⟨x, hx, rfl⟩, fun i hi a ha =>
    hpos _ (Set.mem_iUnion₂.2 ⟨i, hi, a, ha, rfl⟩)⟩

/-- A continuous positively homogeneous function that is positive on the unit sphere of a closed cone
dominates `g ‖a‖` there after scaling. -/
lemma scale_up {i : ι} (hC : IsClosed (C i : Set (E i))) {f : E i → ℝ} (hf : Continuous f)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ a, f (c • a) = c * f a) (hpos : ∀ a ∈ C i, ‖a‖ = 1 → 0 < f a)
    {g : ℝ} (hg : 0 ≤ g) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a ∈ C i, 0 ≤ f a ∧ g * ‖a‖ ≤ A * f a := by
  have hK : IsCompact ((C i : Set (E i)) ∩ Metric.sphere (0 : E i) 1) :=
    (isCompact_sphere _ _).inter_left hC
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ a ∈ C i, ‖a‖ = 1 → ε ≤ f a := by
    rcases ((C i : Set (E i)) ∩ Metric.sphere (0 : E i) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun a ha h1 => ?_⟩
      have : a ∈ (C i : Set (E i)) ∩ Metric.sphere (0 : E i) 1 := ⟨ha, by simpa using h1⟩
      rw [he] at this; exact this.elim
    · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      exact ⟨f a, hpos a ha.1 (by simpa using ha.2), fun b hb h1 => hmin ⟨hb, by simpa using h1⟩⟩
  refine ⟨g / ε, by positivity, fun a ha => ?_⟩
  have key : ε * ‖a‖ ≤ f a := by
    rcases eq_or_ne a 0 with rfl | hne
    · have := hhom 0 le_rfl 0
      simp only [zero_smul, zero_mul] at this
      simp [this]
    · have hn : 0 < ‖a‖ := norm_pos_iff.2 hne
      have h1 := hle (‖a‖⁻¹ • a) ((C i).smul_mem (by positivity) ha) (by simp [norm_smul, hn.ne'])
      rw [hhom _ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hn] at h1
      exact h1
  refine ⟨le_trans (by positivity) key, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith [mul_le_mul_of_nonneg_left key hg]

/-- Polyhedral cones, or every strategy possibly dormant: the records of the possible actions are closed. -/
lemma records_closed (hC : ∀ i, IsClosed (C i : Set (E i))) {D : Set ι}
    (hD : D = Set.univ ∨ ∀ j, Poly (C j : Set (E j))) {L : (∀ i, E i) →ₗ[ℝ] F}
    (hfree : ∀ i ∈ D, NoFree C L i) : IsClosed (L '' Pos C) := by
  rcases hD with rfl | hP
  · exact image_closed_of_no_free hC L fun k hk hLk => funext fun i => hfree i (Set.mem_univ i) k hk hLk
  · exact (poly_pos hP).image_closed L

/-- **(3) ⇒ (2).** -/
theorem sufficiency (hC : ∀ i, IsClosed (C i : Set (E i))) {D : Set ι} {L : (∀ i, E i) →ₗ[ℝ] F}
    (hcl : IsClosed (L '' Pos C)) {g : ℝ} (hg : 0 ≤ g) (h : ∀ i ∈ D, NoFree C L i ∧ NoReversal C L i) :
    ∃ T : F → ℝ, (∀ y, 0 ≤ T y) ∧ ConvexOn ℝ Set.univ T ∧ (∀ c : ℝ, 0 ≤ c → ∀ y, T (c • y) = c * T y) ∧
      LocksAll C g D fun x => T (L x) := by
  classical
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  choose p q hpq hq using exists_part (C := C) L
  have hqc : ∀ i, Continuous (q i) := fun i => (q i).continuous_of_finiteDimensional
  obtain ⟨l, hl, hpos⟩ := linear_charge hcl (fun i hi => (h i hi).1)
    (fun i => (C i : Set (E i)) ∩ (Metric.sphere 0 1 ∩ {a | q i a = 0}))
    (fun i => ((isCompact_sphere _ _).inter_right (isClosed_eq (hqc i) continuous_const)).inter_left (hC i))
    (fun i => Set.inter_subset_left) (by
      rintro i hi a ⟨ha, h1, h2⟩ hna
      obtain ⟨k, hk, hLk, rfl⟩ := hq i a h2
      have := (h i hi).2 k hk hLk ha hna
      rw [this] at h1; simp at h1)
  -- one constant for every `i ∈ D`
  have hA : ∀ i, ∃ A : ℝ, 0 ≤ A ∧ (i ∈ D → ∀ a ∈ C i, 0 ≤ l (L (Pi.single i a)) + ‖q i a‖ ∧
      g * ‖a‖ ≤ A * (l (L (Pi.single i a)) + ‖q i a‖)) := fun i => by
    by_cases hi : i ∈ D
    · obtain ⟨A, h0, h1⟩ := scale_up (C := C) (i := i) (hC i)
        (f := fun a => l (L (Pi.single i a)) + ‖q i a‖)
        ((l.continuous.comp (hLc.comp (continuous_single i))).add (hqc i).norm) (fun c hc a => by
          rw [Pi.single_smul, map_smul, map_smul, map_smul, norm_smul, Real.norm_of_nonneg hc,
            smul_eq_mul]; ring) (fun a ha h1 => by
          have h2 := hl _ (pos_single ha)
          rcases eq_or_ne (q i a) 0 with h3 | h3
          · exact add_pos_of_pos_of_nonneg (hpos i hi a ⟨ha, by simpa using h1, h3⟩) (norm_nonneg _)
          · exact add_pos_of_nonneg_of_pos h2 (norm_pos_iff.2 h3)) hg
      exact ⟨A, h0, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose A hA0 hA1 using hA
  set B := ∑ i, A i
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => hA0 i
  let T : F → ℝ := fun y => B * (max (l y) 0 + ∑ j with j ∈ D, ‖p j y‖)
  have hhom : ∀ c : ℝ, 0 ≤ c → ∀ y, T (c • y) = c * T y := fun c hc y => by
    simp only [T, map_smul, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
    rw [← mul_sum, ← mul_zero c, ← mul_max_of_nonneg _ _ hc, mul_zero]; ring
  have hadd : ∀ y z, T (y + z) ≤ T y + T z := fun y z => by
    simp only [T]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have h1 : max (l (y + z)) 0 ≤ max (l y) 0 + max (l z) 0 := by
      rw [map_add]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h2 : ∑ j with j ∈ D, ‖p j (y + z)‖ ≤ ∑ j with j ∈ D, ‖p j y‖ + ∑ j with j ∈ D, ‖p j z‖ := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => by rw [map_add]; exact norm_add_le _ _
    linarith
  refine ⟨T, fun y => mul_nonneg hB0 (add_nonneg (le_max_right _ _) (sum_nonneg fun _ _ => norm_nonneg _)),
    ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩, hhom, (lock_iff_step g D _).2 fun x hx i hi => ?_⟩
  · refine (hadd _ _).trans (le_of_eq ?_)
    rw [hhom a ha, hhom b hb]; rfl
  · have e : ∀ x ∈ Pos C, T (L x) = B * (l (L x) + ∑ j with j ∈ D, ‖q j (x j)‖) := fun x hx => by
      simp only [T]
      rw [max_eq_left (hl x hx), sum_congr rfl fun j _ => by rw [hpq j x hx]]
    have e1 : l (L x) = l (L (drop i x)) + l (L (Pi.single i (x i))) := by
      conv_lhs => rw [drop_split i x]
      rw [map_add, map_add]
    have e2 : ∑ j with j ∈ D, ‖q j (x j)‖ = ∑ j with j ∈ D, ‖q j (drop i x j)‖ + ‖q i (x i)‖ := by
      have hm : i ∈ univ.filter fun j => j ∈ D := by simpa using hi
      rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun j => ‖q j (drop i x j)‖) hm, drop_self,
        map_zero, norm_zero, zero_add, add_comm]
      congr 1
      exact sum_congr rfl fun j hj => by rw [drop_ne (Finset.ne_of_mem_erase hj)]
    rw [e x hx, e _ (pos_drop hx i), e1, e2]
    obtain ⟨h0, h1⟩ := hA1 i hi (x i) (hx i)
    have h2 : A i ≤ B := single_le_sum (f := A) (fun j _ => hA0 j) (mem_univ i)
    have h3 := mul_le_mul_of_nonneg_right h2 h0
    linarith

/-- **thm:char_record.**  Let every strategy be possibly dormant, or let every cone be polyhedral.
Equivalent: (1) some finite charge on the record, of any shape and nonnegative on the records of possible
actions, locks every admissible population; (2) some nonnegative, convex, positively homogeneous charge
does; (3) for every possibly dormant strategy, no action is free and no reversal is hidden. -/
theorem char_record (hC : ∀ i, IsClosed (C i : Set (E i))) {D : Set ι}
    (hD : D = Set.univ ∨ ∀ j, Poly (C j : Set (E j))) (L : (∀ i, E i) →ₗ[ℝ] F) {g : ℝ} (hg : 0 < g) :
    List.TFAE [
      ∃ T : F → ℝ, (∀ x ∈ Pos C, 0 ≤ T (L x)) ∧ LocksAll C g D fun x => T (L x),
      ∃ T : F → ℝ, (∀ y, 0 ≤ T y) ∧ ConvexOn ℝ Set.univ T ∧
        (∀ c : ℝ, 0 ≤ c → ∀ y, T (c • y) = c * T y) ∧ LocksAll C g D fun x => T (L x),
      ∀ i ∈ D, (∀ k ∈ Pos C, L k = 0 → k i = 0) ∧
        ∀ k ∈ Submodule.span ℝ (Pos C), L k = 0 → k i ∈ C i → -k i ∈ C i → k i = 0] := by
  tfae_have 2 → 1 := fun ⟨T, h0, _, _, h⟩ => ⟨T, fun x _ => h0 _, h⟩
  tfae_have 1 → 3 := fun ⟨T, h0, h⟩ i hi => necessity hg h0 ((lock_iff_step g D _).1 h) hi
  tfae_have 3 → 2 := fun h => sufficiency hC (records_closed hC hD fun i hi => (h i hi).1) hg.le h
  tfae_finish

/-- (1) ⇔ (3) alone. -/
theorem lockable_iff (hC : ∀ i, IsClosed (C i : Set (E i))) {D : Set ι}
    (hD : D = Set.univ ∨ ∀ j, Poly (C j : Set (E j))) (L : (∀ i, E i) →ₗ[ℝ] F) {g : ℝ} (hg : 0 < g) :
    (∃ T : F → ℝ, (∀ x ∈ Pos C, 0 ≤ T (L x)) ∧ LocksAll C g D fun x => T (L x)) ↔
      ∀ i ∈ D, NoFree C L i ∧ NoReversal C L i := (char_record hC hD L hg).out 1 3

/-- **thm:char_record(i).**  If the possibly dormant strategies can take every action and its reverse, a
lock exists iff the record determines the action of each of them, iff a linear map of the record gives
it.  For one such strategy `g ‖x i‖` is then a charge on the record that locks, and no nonnegative locking
charge is smaller. -/
theorem char_record_reversible (hC : ∀ i, IsClosed (C i : Set (E i))) {D : Set ι}
    (hD : D = Set.univ ∨ ∀ j, Poly (C j : Set (E j))) (hrev : ∀ i ∈ D, C i = ⊤)
    (L : (∀ i, E i) →ₗ[ℝ] F) {g : ℝ} (hg : 0 < g) :
    List.TFAE [
      ∃ T : F → ℝ, (∀ x ∈ Pos C, 0 ≤ T (L x)) ∧ LocksAll C g D fun x => T (L x),
      ∀ i ∈ D, ∀ x ∈ Pos C, ∀ y ∈ Pos C, L x = L y → x i = y i,
      ∀ i ∈ D, ∃ p : F →ₗ[ℝ] E i, ∀ x ∈ Submodule.span ℝ (Pos C), p (L x) = x i] ∧
    ∀ i ∈ D, ∀ p : F →ₗ[ℝ] E i, (∀ x ∈ Pos C, p (L x) = x i) →
      LocksAll C g {i} (fun x => g * ‖p (L x)‖) ∧
      ∀ T : F → ℝ, (∀ x ∈ Pos C, 0 ≤ T (L x)) → LocksAll C g {i} (fun x => T (L x)) →
        ∀ x ∈ Pos C, g * ‖p (L x)‖ ≤ T (L x) := by
  constructor
  · tfae_have 1 → 2 := by
      intro h i hi x hx y hy hxy
      have h3 := (lockable_iff hC hD L hg).1 h i hi
      have := h3.2 (x - y) (Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))
        (by rw [map_sub, hxy, sub_self]) (by rw [hrev i hi]; trivial) (by rw [hrev i hi]; trivial)
      rwa [Pi.sub_apply, sub_eq_zero] at this
    tfae_have 2 → 3 := by
      intro h i hi
      obtain ⟨p, q, h1, h2⟩ := exists_part (C := C) L i
      have hinj : Function.Injective q := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨k, hk, hLk, rfl⟩ := h2 a ha
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_span_pos hk
        rw [map_sub, sub_eq_zero] at hLk
        rw [Pi.sub_apply, sub_eq_zero]; exact h i hi u hu v hv hLk
      obtain ⟨r, hr⟩ := q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
      refine ⟨r ∘ₗ p, fun x hx => ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_span_pos hx
      have hr' : ∀ a, r (q a) = a := fun a => LinearMap.congr_fun hr a
      simp only [LinearMap.comp_apply, map_sub, h1 u hu, h1 v hv, hr', Pi.sub_apply]
    tfae_have 3 → 1 := by
      intro h
      refine (lockable_iff hC hD L hg).2 fun i hi => ?_
      obtain ⟨p, hp⟩ := h i hi
      exact ⟨fun k hk hLk => by rw [← hp k (Submodule.subset_span hk), hLk, map_zero],
        fun k hk hLk _ _ => by rw [← hp k hk, hLk, map_zero]⟩
    tfae_finish
  · intro i hi p hp
    refine ⟨(lock_iff_step g _ _).2 ?_, fun T h0 hT x hx => ?_⟩
    · rintro x hx j rfl
      simp only
      rw [hp x hx, hp _ (pos_drop hx j), drop_self, norm_zero, mul_zero, zero_add]
    · rw [hp x hx]
      linarith [(lock_iff_step g _ _).1 hT x hx i rfl, h0 _ (pos_drop hx i)]

/-- **thm:char_record(ii).**  If no possibly dormant strategy can reverse a nonzero action, a lock exists
iff none of its actions is free, and then a linear charge locks. -/
theorem char_record_additive (hC : ∀ i, IsClosed (C i : Set (E i))) {D : Set ι}
    (hD : D = Set.univ ∨ ∀ j, Poly (C j : Set (E j)))
    (hadd : ∀ i ∈ D, ∀ a ∈ C i, -a ∈ C i → a = 0) (L : (∀ i, E i) →ₗ[ℝ] F) {g : ℝ} (hg : 0 < g) :
    ((∃ T : F → ℝ, (∀ x ∈ Pos C, 0 ≤ T (L x)) ∧ LocksAll C g D fun x => T (L x)) ↔
      ∀ i ∈ D, ∀ k ∈ Pos C, L k = 0 → k i = 0) ∧
    ((∀ i ∈ D, ∀ k ∈ Pos C, L k = 0 → k i = 0) → ∃ T : F →ₗ[ℝ] ℝ, (∀ x ∈ Pos C, 0 ≤ T (L x)) ∧
      LocksAll C g D fun x => T (L x)) := by
  classical
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have main : (∀ i ∈ D, ∀ k ∈ Pos C, L k = 0 → k i = 0) → ∃ T : F →ₗ[ℝ] ℝ,
      (∀ x ∈ Pos C, 0 ≤ T (L x)) ∧ LocksAll C g D fun x => T (L x) := by
    intro h
    obtain ⟨l, hl, hpos⟩ := linear_charge (records_closed hC hD h) h
      (fun i => (C i : Set (E i)) ∩ Metric.sphere 0 1) (fun i => (isCompact_sphere _ _).inter_left (hC i))
      (fun i => Set.inter_subset_left) (by
        rintro i hi a ⟨ha, h1⟩ hna
        rw [hadd i hi a ha hna] at h1; simp at h1)
    have hA : ∀ i, ∃ A : ℝ, 0 ≤ A ∧ (i ∈ D → ∀ a ∈ C i, 0 ≤ l (L (Pi.single i a)) ∧
        g * ‖a‖ ≤ A * l (L (Pi.single i a))) := fun i => by
      by_cases hi : i ∈ D
      · obtain ⟨A, h0, h1⟩ := scale_up (C := C) (i := i) (hC i) (f := fun a => l (L (Pi.single i a)))
          (l.continuous.comp (hLc.comp (continuous_single i))) (fun c hc a => by
            rw [Pi.single_smul, map_smul, map_smul, smul_eq_mul])
          (fun a ha h1 => hpos i hi a ⟨ha, by simpa using h1⟩) hg.le
        exact ⟨A, h0, fun _ => h1⟩
      · exact ⟨0, le_rfl, fun h => absurd h hi⟩
    choose A hA0 hA1 using hA
    have hB0 : 0 ≤ ∑ i, A i := sum_nonneg fun i _ => hA0 i
    refine ⟨(∑ i, A i) • l.toLinearMap, fun x hx => mul_nonneg hB0 (hl x hx),
      (lock_iff_step g D _).2 fun x hx i hi => ?_⟩
    have e1 : l (L x) = l (L (drop i x)) + l (L (Pi.single i (x i))) := by
      conv_lhs => rw [drop_split i x]
      rw [map_add, map_add]
    show (∑ i, A i) * l (L (drop i x)) + g * ‖x i‖ ≤ (∑ i, A i) * l (L x)
    obtain ⟨h0, h1⟩ := hA1 i hi (x i) (hx i)
    have h3 := mul_le_mul_of_nonneg_right
      (single_le_sum (f := A) (fun j _ => hA0 j) (mem_univ i)) h0
    rw [e1]; linarith
  refine ⟨⟨fun h i hi => ((lockable_iff hC hD L hg).1 h i hi).1, fun h => ?_⟩, main⟩
  obtain ⟨T, h0, h1⟩ := main h
  exact ⟨T, h0, h1⟩

/-- **thm:char_record(ii), last sentence.**  Actions in `[0,∞)`: the charge `g Σ x_i` on the total locks all
strategies, and the total is the same whoever acts. -/
theorem total_locks (C : ι → PointedCone ℝ ℝ) (hC : ∀ i, (C i : Set ℝ) = Set.Ici 0) (g : ℝ) :
    LocksAll (E := fun _ => ℝ) C g Set.univ (fun x => g * ∑ i, x i) ∧
    ∀ (i j : ι) (r : ℝ), ∑ l, (Pi.single i r : ι → ℝ) l = ∑ l, (Pi.single j r : ι → ℝ) l := by
  refine ⟨(lock_iff_step g _ _).2 fun x hx i _ => ?_, fun i j r => by simp⟩
  have h0 : 0 ≤ x i := by
    have : x i ∈ (C i : Set ℝ) := hx i
    rwa [hC i] at this
  have e : ∑ l, x l = ∑ l, drop i x l + x i := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (drop i x) (mem_univ i), drop_self,
      zero_add, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [drop_ne (Finset.ne_of_mem_erase hj)]
  rw [Real.norm_of_nonneg h0, e]; linarith

/-- The two scalar cones, the line and the half line, are polyhedral. -/
theorem poly_scalar : Poly (Set.univ : Set ℝ) ∧ Poly (Set.Ici (0 : ℝ)) :=
  ⟨⟨∅, by simp⟩, ⟨{LinearMap.id}, by ext; simp⟩⟩

end V77CharGen

#print axioms V77CharGen.char_record
#print axioms V77CharGen.char_record_reversible
#print axioms V77CharGen.char_record_additive
#print axioms V77CharGen.total_locks
#print axioms V77CharGen.lock_iff_step
