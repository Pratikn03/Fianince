import Proofs.Formal.V77_KinkCurve
import Proofs.Formal.V77_LeastKink
import Proofs.Formal.MF_SmoothClarke

/-!
# thm:rule — when one billing rule both locks and reveals

A *layout* lists strategies, says which are active, and assigns each to a billing unit.  A class of
populations is a set `𝓛` of layouts, arbitrary active flows at the swept history `h`, and for every
dormant strategy a set `𝓓` of admissible twins (background flow `u` of its unit, signal `s`,
marginal profit `g`, all at the post-rule law `P`).

`the_rule`: the standing fee locks every dormant strategy **and** the sweep determines the number
and sizes of the (nonzero) active flows at `h`, for every population in the class, iff
(1) no unit holds an active strategy with any other strategy, (2) `[-ḡ,ḡ] ⊆ ∂τ(0)`,
(3) buy and sell rates are swept separately and each sweep covers all positive rates.

Differences from the printed statement, all explicit below.
* (3) is stated as "each interval contains `(0,∞)`".  For intervals closed in `[0,∞)` this is
  `[0,∞)` (`Icc_like`); a sweep over the open interval `(0,∞)` also suffices, by continuity.
* Two non-degeneracy hypotheses that the printed class description leaves implicit are needed for
  "only if": some layout has a dormant strategy (`hdorm`), and some layout has two active
  strategies (`htwo`).  With a single active strategy a two-sided sweep already determines it, so
  (3) would not be necessary: `single_two_sided`.
* "Locked" is: small positive exposures are unprofitable, `w g ≤ E[τ(u+ws)] - E[τ(u)]` for all small
  `w > 0`.  For convex `τ` this is the same as a nonpositive right derivative of net profit at `0`.
-/

open Set Filter Topology MeasureTheory

namespace V77Rule
open V77KinkCurve V77KinkReveals

/-! ## Reveal -/

/-- Strategies, active or dormant, assigned to billing units. -/
structure Layout where
  I : Type
  U : Type
  [fI : Fintype I]
  [fU : Fintype U]
  act : I → Prop
  unit : I → U

attribute [instance] Layout.fI Layout.fU

open Classical in
/-- Net no-fee flow of a unit at `h` (dormant strategies have zero flow). -/
noncomputable def Layout.net (L : Layout) (f : L.I → ℝ) (b : L.U) : ℝ :=
  ∑ i with L.act i ∧ L.unit i = b, f i

/-- Total flow at buy rate `p` and sell rate `m`. -/
noncomputable def Layout.flow (L : Layout) (f : L.I → ℝ) (p m : ℝ) : ℝ :=
  ∑ b, resp (L.net f b) p m

open Classical in
/-- Number and sizes of the nonzero active flows. -/
noncomputable def Layout.sizes (L : Layout) (f : L.I → ℝ) : Multiset ℝ :=
  ((Finset.univ.filter L.act).val.map f).filter fun x => x ≠ 0

/-- Condition (1). -/
def Layout.Sep (L : Layout) : Prop := ∀ i j, L.act i → L.unit i = L.unit j → i = j

/-- A sweep: one two-sided rate, or each rate over an interval with the other held fixed. -/
inductive Sweep
  | equal (J : Set ℝ)
  | separate (Jb Js : Set ℝ) (p0 m0 : ℝ)

/-- Rate pairs visited. -/
def Sweep.rates : Sweep → Set (ℝ × ℝ)
  | .equal J => {x | x.1 ∈ J ∧ x.2 = x.1}
  | .separate Jb Js p0 m0 => {x | (x.1 ∈ Jb ∧ x.2 = m0) ∨ (x.1 = p0 ∧ x.2 ∈ Js)}

/-- Rates are nonnegative and are swept over intervals. -/
def Sweep.Valid : Sweep → Prop
  | .equal J => J ⊆ Ici 0 ∧ J.OrdConnected
  | .separate Jb Js p0 m0 => Jb ⊆ Ici 0 ∧ Js ⊆ Ici 0 ∧ Jb.OrdConnected ∧ Js.OrdConnected ∧
      0 ≤ p0 ∧ 0 ≤ m0

/-- Condition (3). -/
def Sweep.Full : Sweep → Prop
  | .equal _ => False
  | .separate Jb Js _ _ => Ioi 0 ⊆ Jb ∧ Ioi 0 ⊆ Js

/-- For a closed subset of `[0,∞)`, containing `(0,∞)` is being `[0,∞)`. -/
theorem Icc_like {J : Set ℝ} (h0 : J ⊆ Ici 0) (hc : IsClosed J) : Ioi 0 ⊆ J ↔ J = Ici 0 := by
  refine ⟨fun h => h0.antisymm ?_, fun h => h ▸ Ioi_subset_Ici_self⟩
  rw [← closure_Ioi (0 : ℝ)]; exact hc.closure_subset_iff.2 h

/-- The sweep determines the active sizes across the class. -/
def Reveals (𝓛 : Set Layout) (S : Sweep) : Prop :=
  ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, ∀ (f : L.I → ℝ) (f' : L'.I → ℝ),
    (∀ x ∈ S.rates, L.flow f x.1 x.2 = L'.flow f' x.1 x.2) → L.sizes f = L'.sizes f'

lemma resp_zero {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) : resp 0 p m = 0 := by simp [resp, hp, hm]

open Classical in
lemma flow_eq (L : Layout) (hS : L.Sep) (f : L.I → ℝ) {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    L.flow f p m = F (L.sizes f) p m := by
  have h1 : F (L.sizes f) p m = F ((Finset.univ.filter L.act).val.map f) p m :=
    (curve_iff _ _).2 (by unfold Layout.sizes; rw [Multiset.filter_filter]; simp) p m hp hm
  rw [h1, F_eq_sum, Multiset.map_map]
  show _ = ∑ i ∈ Finset.univ.filter L.act, resp (f i) p m
  rw [← Finset.sum_fiberwise (Finset.univ.filter L.act) L.unit]
  unfold Layout.flow Layout.net
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun i => L.act i ∧ L.unit i = b) with
    h | ⟨i, hi⟩
  · rw [h]; simp [resp_zero hp hm]
  · have : (Finset.univ.filter fun i => L.act i ∧ L.unit i = b) = {i} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hS j i hj.1 (hj.2.trans hi.2.symm)
    rw [this]; simp

lemma sizes_ne (L : Layout) (f : L.I → ℝ) : ((L.sizes f).filter fun x => x ≠ 0) = L.sizes f := by
  unfold Layout.sizes; rw [Multiset.filter_filter]; simp

/-- **If**: (1) and (3) give the active sizes. -/
theorem reveals_of {𝓛 : Set Layout} {S : Sweep} (hV : S.Valid) (h1 : ∀ L ∈ 𝓛, L.Sep)
    (h3 : S.Full) : Reveals 𝓛 S := by
  intro L hL L' hL' f f' h
  cases S with
  | equal J => exact h3.elim
  | separate Jb Js p0 m0 =>
    obtain ⟨_, _, _, _, hp0, hm0⟩ := hV
    obtain ⟨hb, hs⟩ := h3
    have e : ∀ p m, 0 ≤ p → 0 ≤ m → (p, m) ∈ (Sweep.separate Jb Js p0 m0).rates →
        F (L.sizes f) p m = F (L'.sizes f') p m := fun p m hp hm hx => by
      rw [← flow_eq L (h1 L hL) f hp hm, ← flow_eq L' (h1 L' hL') f' hp hm]; exact h _ hx
    -- positive rates suffice, by continuity
    have eb : ∀ p, 0 ≤ p → F (L.sizes f) p m0 = F (L'.sizes f') p m0 := by
      have hc : ∀ s : Multiset ℝ, Continuous fun p => F s p m0 := fun s =>
        (B_continuous s).sub continuous_const
      have : EqOn (fun p => F (L.sizes f) p m0) (fun p => F (L'.sizes f') p m0)
          (closure (Ioi 0)) :=
        EqOn.closure (fun p hp => e p m0 (le_of_lt hp) hm0 (Or.inl ⟨hb hp, rfl⟩)) (hc _) (hc _)
      rw [closure_Ioi] at this; exact fun p hp => this hp
    have es : ∀ m, 0 ≤ m → F (L.sizes f) p0 m = F (L'.sizes f') p0 m := by
      have hc : ∀ s : Multiset ℝ, Continuous fun m => F s p0 m := fun s =>
        continuous_const.sub (B_continuous (neg s))
      have : EqOn (fun m => F (L.sizes f) p0 m) (fun m => F (L'.sizes f') p0 m)
          (closure (Ioi 0)) :=
        EqOn.closure (fun m hm => e p0 m hp0 (le_of_lt hm) (Or.inr ⟨rfl, hs hm⟩)) (hc _) (hc _)
      rw [closure_Ioi] at this; exact fun m hm => this hm
    rw [← sizes_ne L f, ← sizes_ne L' f']
    refine (curve_iff _ _).1 fun p m hp hm => ?_
    -- F p m = F p m0 + F p0 m - F p0 m0
    have := eb p hp; have := es m hm; have := eb p0 hp0
    unfold F at *; linarith

open Classical in
/-- Flows `x` at `i`, `y` at `j`, zero elsewhere. -/
noncomputable def two (L : Layout) (i j : L.I) (x y : ℝ) (k : L.I) : ℝ :=
  if k = i then x else if k = j then y else 0

open Classical in
lemma sizes_two (L : Layout) {i j : L.I} (hij : i ≠ j) (hi : L.act i) (hj : L.act j) (x y : ℝ) :
    L.sizes (two L i j x y) = ({x, y} : Multiset ℝ).filter fun z => z ≠ 0 := by
  have hs : (Finset.univ.filter L.act) =
      insert i (insert j ((Finset.univ.filter L.act).erase i |>.erase j)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases h1 : k = i
    · simp [h1, hi]
    · by_cases h2 : k = j <;> simp [h1, h2, hj]
  unfold Layout.sizes
  rw [hs, Finset.insert_val_of_notMem (by simp [hij]), Finset.insert_val_of_notMem (by simp),
    Multiset.map_cons, Multiset.map_cons]
  have h0 : ((((Finset.univ.filter L.act).erase i).erase j).val.map (two L i j x y)).filter
      (fun z => z ≠ 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hz
    have hk' : k ∈ ((Finset.univ.filter L.act).erase i).erase j := hk
    simp only [Finset.mem_erase] at hk'
    simp [two, hk'.1, hk'.2.1]
  have ei : two L i j x y i = x := by simp [two]
  have ej : two L i j x y j = y := by simp [two, hij.symm]
  rw [ei, ej, Multiset.filter_cons, Multiset.filter_cons, h0, add_zero]
  show _ = Multiset.filter _ (x ::ₘ y ::ₘ 0)
  rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_zero, add_zero]

lemma pair_ne {x y z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) (w : ℝ) (hxw : x ≠ w) :
    (({x, y} : Multiset ℝ).filter fun a => a ≠ 0) ≠ ({z, w} : Multiset ℝ).filter fun a => a ≠ 0 := by
  intro h
  have hm : x ∈ (({x, y} : Multiset ℝ).filter fun a => a ≠ 0) :=
    Multiset.mem_filter.2 ⟨by simp, hx⟩
  rw [h] at hm
  have := (Multiset.mem_filter.1 hm).1
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
  tauto

lemma flow_two (L : Layout) (hS : L.Sep) {i j : L.I} (hij : i ≠ j) (hi : L.act i) (hj : L.act j)
    (x y : ℝ) {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    L.flow (two L i j x y) p m = resp x p m + resp y p m := by
  rw [flow_eq L hS _ hp hm, sizes_two L hij hi hj]
  have : F (({x, y} : Multiset ℝ).filter fun z => z ≠ 0) p m = F {x, y} p m :=
    (curve_iff _ _).2 (by rw [Multiset.filter_filter]; simp) p m hp hm
  rw [this, F_eq_sum]; simp

/-- Two buyers inside one linear piece of every swept response are seen only through their sum. -/
lemma buyers_hidden {J : Set ℝ} (hJ : J ⊆ Ici 0) (ho : J.OrdConnected) {c : ℝ} (hc : 0 < c)
    (hcJ : c ∉ J) {p0 : ℝ} (hp0 : 0 ≤ p0) :
    ∃ x e : ℝ, 0 < e ∧ 0 < x - e ∧ (∀ p ∈ J, max (x + e - p) 0 + max (x - e - p) 0 =
      max (x - p) 0 + max (x - p) 0) ∧
      max (x + e - p0) 0 + max (x - e - p0) 0 = max (x - p0) 0 + max (x - p0) 0 := by
  have lin : ∀ x e q : ℝ, 0 < e → (q ≤ x - e ∨ x + e ≤ q) →
      max (x + e - q) 0 + max (x - e - q) 0 = max (x - q) 0 + max (x - q) 0 := by
    intro x e q he h
    rcases h with h | h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  by_cases hb : ∃ q ∈ J, q < c
  · -- J stops before c
    obtain ⟨q, hq, hqc⟩ := hb
    have hJc : ∀ p ∈ J, p < c := fun p hp => by
      by_contra h
      exact hcJ (ho.out hq hp ⟨hqc.le, not_lt.1 h⟩)
    have hmc := le_max_left c p0
    have hmp := le_max_right c p0
    refine ⟨max c p0 + 2, 1, one_pos, by linarith, fun p hp => lin _ _ _ one_pos (Or.inl ?_),
      lin _ _ _ one_pos (Or.inl ?_)⟩
    · linarith [hJc p hp]
    · linarith
  · push Not at hb
    have hJc : ∀ p ∈ J, c ≤ p := hb
    by_cases h : p0 < c
    · refine ⟨(p0 + c) / 2, (c - p0) / 4, by linarith, by linarith, fun p hp =>
        lin _ _ _ (by linarith) (Or.inr ?_), lin _ _ _ (by linarith) (Or.inl (by linarith))⟩
      linarith [hJc p hp]
    · refine ⟨c / 2, c / 4, by linarith, by linarith, fun p hp =>
        lin _ _ _ (by linarith) (Or.inr ?_), lin _ _ _ (by linarith) (Or.inr ?_)⟩
      · linarith [hJc p hp]
      · linarith [not_lt.1 h]

open Classical in
/-- **Only if, (1) for active pairs**: two active strategies in one unit are not separated. -/
theorem no_shared_active {𝓛 : Set Layout} {S : Sweep} (h : Reveals 𝓛 S) {L : Layout}
    (hL : L ∈ 𝓛) {i j : L.I} (hi : L.act i) (hj : L.act j) (hu : L.unit i = L.unit j) : i = j := by
  by_contra hij
  have key := h L hL L hL (two L i j 1 3) (two L i j 2 2) fun x _ => by
    unfold Layout.flow
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold Layout.net
    by_cases hb : L.unit i = b
    · have hs : ∀ x y : ℝ, ∑ k with L.act k ∧ L.unit k = b, two L i j x y k = x + y := by
        intro x y
        have h2 : ∀ k, two L i j x y k = (if k = i then x else 0) + (if k = j then y else 0) := by
          intro k; unfold two
          by_cases h1 : k = i
          · have : k ≠ j := fun h => hij (h1 ▸ h)
            simp [h1, hij]
          · simp [h1]
        simp only [h2, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simp [hi, hb]),
          if_pos (by simp [hj, ← hu, hb])]
      rw [hs, hs]; norm_num
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have h1 : k ≠ i := fun h => hb (h ▸ hk.2)
      have h2 : k ≠ j := fun h => hb (hu ▸ h ▸ hk.2)
      simp [two, h1, h2]
  rw [sizes_two L hij hi hj, sizes_two L hij hi hj] at key
  exact pair_ne (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num) key

/-- **Only if, (3)**. -/
theorem full_of_reveals {𝓛 : Set Layout} {S : Sweep} (hV : S.Valid) (h1 : ∀ L ∈ 𝓛, L.Sep)
    (htwo : ∃ L ∈ 𝓛, ∃ i j : L.I, i ≠ j ∧ L.act i ∧ L.act j) (h : Reveals 𝓛 S) : S.Full := by
  obtain ⟨L, hL, i, j, hij, hi, hj⟩ := htwo
  have sep : ∀ x y z w : ℝ, x ≠ 0 → z ≠ 0 → x ≠ z → x ≠ w →
      (∀ q ∈ S.rates, resp x q.1 q.2 + resp y q.1 q.2 = resp z q.1 q.2 + resp w q.1 q.2) →
      (∀ q ∈ S.rates, 0 ≤ q.1 ∧ 0 ≤ q.2) → False := by
    intro x y z w hx hz hxz hxw he h0
    have := h L hL L hL (two L i j x y) (two L i j z w) fun q hq => by
      rw [flow_two L (h1 L hL) hij hi hj x y (h0 q hq).1 (h0 q hq).2,
        flow_two L (h1 L hL) hij hi hj z w (h0 q hq).1 (h0 q hq).2]; exact he q hq
    rw [sizes_two L hij hi hj, sizes_two L hij hi hj] at this
    exact pair_ne hx hz hxz w hxw this
  cases S with
  | equal J =>
    -- flows 1,-1 look like 2,-2
    refine (sep 1 (-1) 2 (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_).elim
    · rintro ⟨p, m⟩ ⟨_, hm⟩
      have hm : m = p := hm
      subst hm; simp [resp, add_comm]
    · rintro ⟨p, m⟩ ⟨hp, hm⟩; dsimp only at *; subst hm; exact ⟨hV.1 hp, hV.1 hp⟩
  | separate Jb Js p0 m0 =>
    obtain ⟨vb, vs, ob, os, hp0, hm0⟩ := hV
    have h0 : ∀ q ∈ (Sweep.separate Jb Js p0 m0).rates, 0 ≤ q.1 ∧ 0 ≤ q.2 := by
      rintro ⟨p, m⟩ (⟨hp, hm⟩ | ⟨hp, hm⟩) <;> dsimp only at *
      · subst hm; exact ⟨vb hp, hm0⟩
      · subst hp; exact ⟨hp0, vs hm⟩
    constructor
    · intro c hc
      by_contra hcJ
      obtain ⟨x, e, he, hxe, hJ, hp⟩ := buyers_hidden vb ob hc hcJ hp0
      refine sep (x + e) (x - e) x x (by linarith) (by linarith) (by linarith) (by linarith) ?_ h0
      rintro ⟨p, m⟩ hq
      have hm : 0 ≤ m := (h0 _ hq).2
      have z : ∀ a : ℝ, 0 < a → resp a p m = max (a - p) 0 := fun a ha => by
        unfold resp; rw [max_eq_right (by linarith : -a - m ≤ 0), sub_zero]
      show resp _ p m + resp _ p m = resp _ p m + resp _ p m
      rw [z _ (by linarith), z _ hxe, z _ (by linarith)]
      rcases hq with ⟨hq, _⟩ | ⟨hq, _⟩
      · exact hJ p hq
      · have : p = p0 := hq
        rw [this]; exact hp
    · intro c hc
      by_contra hcJ
      obtain ⟨x, e, he, hxe, hJ, hp⟩ := buyers_hidden vs os hc hcJ hm0
      refine sep (-(x + e)) (-(x - e)) (-x) (-x) (by linarith) (by linarith)
        (fun h => by linarith) (fun h => by linarith) ?_ h0
      rintro ⟨p, m⟩ hq
      have hp' : 0 ≤ p := (h0 _ hq).1
      have z : ∀ a : ℝ, 0 < a → resp (-a) p m = -max (a - m) 0 := fun a ha => by
        unfold resp; rw [max_eq_right (by linarith : -a - p ≤ 0), neg_neg, zero_sub]
      show resp _ p m + resp _ p m = resp _ p m + resp _ p m
      rw [z _ (by linarith), z _ hxe, z _ (by linarith)]
      rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · have : m = m0 := hq
        rw [this]; linarith
      · linarith [hJ m hq]

/-- With a single unit, a two-sided sweep over `[0,∞)` already determines the flow, so the
hypothesis `htwo` cannot be dropped. -/
theorem single_two_sided {f f' : ℝ} (h : ∀ θ, 0 ≤ θ → resp f θ θ = resp f' θ θ) : f = f' := by
  have h0 := h 0 le_rfl
  have r0 : ∀ a : ℝ, resp a 0 0 = a := fun a => by
    unfold resp; rcases le_total 0 a with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rwa [r0, r0] at h0

/-! ## Lock -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A dormant strategy at the post-rule law: background flow `u` of its unit, signal, marginal
gross profit. -/
structure Dorm (P : Measure Ω) (τ : ℝ → ℝ) (g : ℝ) where
  u : Ω → ℝ
  s : Ω → ℝ
  π : ℝ
  δ0 : ℝ
  meas_u : Measurable u
  int_s : Integrable s P
  mu_pos : 0 < ∫ ω, |s ω| ∂P
  δ0_pos : 0 < δ0
  int_plus : Integrable (fun ω => τ (δ0 * s ω)) P
  int_minus : Integrable (fun ω => τ (-δ0 * s ω)) P
  int_u : Integrable (fun ω => τ (u ω)) P
  bounded : |π| ≤ g * ∫ ω, |s ω| ∂P

/-- Zero exposure is optimal against small positive exposures. -/
def Dorm.Locked {P : Measure Ω} {τ : ℝ → ℝ} {g : ℝ} (k : Dorm P τ g) : Prop :=
  ∀ᶠ w in 𝓝[>] (0 : ℝ), w * k.π ≤ ∫ ω, τ (k.u ω + w * k.s ω) ∂P - ∫ ω, τ (k.u ω) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ} {g : ℝ}

lemma fee_int (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) (k : Dorm P τ g)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ k.δ0) : Integrable (fun ω => τ (w * k.s ω)) P := by
  have hc : Continuous τ := continuousOn_univ.1 (hτ.continuousOn isOpen_univ)
  refine k.int_plus.mono' (hc.comp_aestronglyMeasurable (k.int_s.aestronglyMeasurable.const_mul w))
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
  have ht : 0 ≤ w / k.δ0 := div_nonneg hw.le k.δ0_pos.le
  have ht1 : w / k.δ0 ≤ 1 := (div_le_one k.δ0_pos).2 hw1
  have := hτ.2 (mem_univ (k.δ0 * k.s ω)) (mem_univ 0) ht (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at this
  have e : w / k.δ0 * (k.δ0 * k.s ω) = w * k.s ω := by
    have := k.δ0_pos.ne'; field_simp
  rw [e] at this
  nlinarith [hnn (k.δ0 * k.s ω)]

/-- **If**, locking: with no other flow in the unit and `[-ḡ,ḡ] ⊆ ∂τ(0)`. -/
theorem locked_of (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) (hg : 0 ≤ g)
    (hkink : Icc (-g) g ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0))
    (k : Dorm P τ g) (hu : k.u =ᵐ[P] 0) : k.Locked := by
  filter_upwards [Ioo_mem_nhdsGT k.δ0_pos] with w hw
  have e1 : ∫ ω, τ (k.u ω + w * k.s ω) ∂P = ∫ ω, τ (w * k.s ω) ∂P :=
    integral_congr_ae (by filter_upwards [hu] with ω h; rw [h]; simp)
  have e2 : ∫ ω, τ (k.u ω) ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by filter_upwards [hu] with ω h; rw [h]; simpa)]
    simp
  rw [e1, e2, sub_zero]
  calc w * k.π ≤ w * (g * ∫ ω, |k.s ω| ∂P) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans k.bounded) hw.1.le
    _ = ∫ ω, g * |w * k.s ω| ∂P := by
        rw [integral_const_mul]
        simp only [abs_mul, abs_of_pos hw.1]; rw [integral_const_mul]; ring
    _ ≤ _ := integral_mono ((k.int_s.const_mul w).abs.const_mul g)
        (fee_int hτ hnn h0 k hw.1 hw.2.le) fun ω => V77LeastKink.least_locking_fee hτ h0 hg hkink _

/-- **Only if, (2)**: locking the two sign twins of (R) forces the kink. -/
theorem kink_of_locked (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0)
    {kp km : Dorm P τ g} (hp : kp.u =ᵐ[P] 0) (hm : km.u =ᵐ[P] 0)
    (sp : ∀ᵐ ω ∂P, 0 ≤ kp.s ω) (sm : ∀ᵐ ω ∂P, km.s ω ≤ 0)
    (gp : kp.π = g * ∫ ω, |kp.s ω| ∂P) (gm : km.π = g * ∫ ω, |km.s ω| ∂P)
    (lp : kp.Locked) (lm : km.Locked) :
    Icc (-g) g ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0) := by
  have key : ∀ k : Dorm P τ g, k.u =ᵐ[P] 0 → k.Locked → k.π ≤ MFSmoothClarke.marginalFee P τ k.s := by
    intro k hu hl
    have hlim := MFSmoothClarke.tendsto_convex_fee_quotient hτ h0 k.int_s k.δ0_pos k.int_plus
    refine ge_of_tendsto hlim ?_
    filter_upwards [hl, self_mem_nhdsWithin] with w h hw
    have e1 : ∫ ω, τ (k.u ω + w * k.s ω) ∂P = ∫ ω, τ (w * k.s ω) ∂P :=
      integral_congr_ae (by filter_upwards [hu] with ω h; rw [h]; simp)
    have e2 : ∫ ω, τ (k.u ω) ∂P = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))
        (by filter_upwards [hu] with ω h; rw [h]; simpa)]; simp
    rw [e1, e2, sub_zero] at h
    rw [le_div_iff₀ (show (0 : ℝ) < w from hw)]; linarith
  have h1 := key kp hp lp
  have h2 := key km hm lm
  unfold MFSmoothClarke.marginalFee at h1 h2
  have a1 : ∫ ω, max (kp.s ω) 0 ∂P = ∫ ω, |kp.s ω| ∂P :=
    integral_congr_ae (by filter_upwards [sp] with ω h; rw [max_eq_left h, abs_of_nonneg h])
  have a2 : ∫ ω, max (-kp.s ω) 0 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [sp] with ω h; rw [max_eq_right (by linarith)])]; simp
  have a3 : ∫ ω, max (km.s ω) 0 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [sm] with ω h; rw [max_eq_right h])]; simp
  have a4 : ∫ ω, max (-km.s ω) 0 ∂P = ∫ ω, |km.s ω| ∂P :=
    integral_congr_ae (by
      filter_upwards [sm] with ω h; rw [max_eq_left (by linarith), abs_of_nonpos h])
  rw [a1, a2, gp, mul_zero, sub_zero] at h1
  rw [a3, a4, gm, mul_zero, zero_sub] at h2
  have b1 := le_of_mul_le_mul_right h1 kp.mu_pos
  have b2 : g ≤ -derivWithin τ (Iio 0) 0 := le_of_mul_le_mul_right (by linarith) km.mu_pos
  exact Icc_subset_Icc (by linarith) b1

/-- **Only if, (1) for dormant strategies**: a profitable twin that always trades against the other
flow of its unit is never locked by a convex fee with minimum at zero. -/
theorem against_flow_not_locked (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0)
    (k : Dorm P τ g) (hs : ∀ᵐ ω ∂P, k.s ω = -Real.sign (k.u ω)) (hπ : 0 < k.π) : ¬ k.Locked := by
  intro hl
  have hc : Continuous τ := continuousOn_univ.1 (hτ.continuousOn isOpen_univ)
  set C := max (τ 1) (τ (-1))
  have hC : 0 ≤ C := (hnn 1).trans (le_max_left _ _)
  have small : ∀ v : ℝ, |v| ≤ 1 → τ v ≤ |v| * C := by
    intro v hv
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at *
      have := hτ.2 (mem_univ 1) (mem_univ 0) h (sub_nonneg.2 hv) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, h0, mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h)
    · rw [abs_of_nonpos h] at *
      have := hτ.2 (mem_univ (-1)) (mem_univ 0) (neg_nonneg.2 h) (sub_nonneg.2 hv) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, h0, mul_neg, mul_one, neg_neg] at this
      exact this.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (neg_nonneg.2 h))
  have shrink : ∀ x t : ℝ, 0 ≤ t → t ≤ 1 → τ (t * x) ≤ τ x := by
    intro x t ht ht1
    have := hτ.2 (mem_univ x) (mem_univ 0) ht (sub_nonneg.2 ht1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, h0] at this
    nlinarith [hnn x]
  -- the event `0 < |u| < w`
  set E : ℝ → Set Ω := fun w => {ω | 0 < |k.u ω| ∧ |k.u ω| < w}
  have hE : ∀ w, MeasurableSet (E w) := fun w =>
    (measurableSet_lt measurable_const k.meas_u.abs).inter
      (measurableSet_lt k.meas_u.abs measurable_const)
  have ptw : ∀ w, 0 < w → w ≤ 1 → ∀ᵐ ω ∂P, τ (k.u ω + w * k.s ω) ≤
      τ (k.u ω) + (E w).indicator (fun _ => w * C) ω := by
    intro w hw hw1
    filter_upwards [hs] with ω h
    rw [h]
    rcases lt_trichotomy (k.u ω) 0 with hu | hu | hu
    · rw [Real.sign_of_neg hu]
      by_cases hb : |k.u ω| < w
      · rw [indicator_of_mem (show ω ∈ E w from ⟨abs_pos.2 hu.ne, hb⟩)]
        rw [abs_of_neg hu] at hb
        have hv : |k.u ω + w * -(-1)| ≤ w := by rw [abs_le]; constructor <;> linarith
        have := small _ (hv.trans hw1)
        have := mul_le_mul_of_nonneg_right hv hC
        linarith [hnn (k.u ω)]
      · rw [indicator_of_notMem (show ω ∉ E w from fun h => hb h.2), add_zero]
        rw [abs_of_neg hu, not_lt] at hb
        have := shrink (k.u ω) ((k.u ω + w) / k.u ω) (div_nonneg_of_nonpos (by linarith) hu.le)
          (by rw [div_le_one_of_neg hu]; linarith)
        rw [div_mul_cancel₀ _ hu.ne] at this
        simpa using this
    · rw [hu, Real.sign_zero]
      simp only [neg_zero, mul_zero, add_zero]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)
    · rw [Real.sign_of_pos hu]
      by_cases hb : |k.u ω| < w
      · rw [indicator_of_mem (show ω ∈ E w from ⟨abs_pos.2 hu.ne', hb⟩)]
        rw [abs_of_pos hu] at hb
        have hv : |k.u ω + w * -1| ≤ w := by rw [abs_le]; constructor <;> linarith
        have := small _ (hv.trans hw1)
        have := mul_le_mul_of_nonneg_right hv hC
        linarith [hnn (k.u ω)]
      · rw [indicator_of_notMem (show ω ∉ E w from fun h => hb h.2), add_zero]
        rw [abs_of_pos hu, not_lt] at hb
        have := shrink (k.u ω) ((k.u ω - w) / k.u ω) (div_nonneg (by linarith) hu.le)
          (by rw [div_le_one hu]; linarith)
        rw [div_mul_cancel₀ _ hu.ne'] at this
        simpa [sub_eq_add_neg] using this
  have bound : ∀ᶠ w in 𝓝[>] (0 : ℝ), k.π ≤ C * P.real (E w) := by
    filter_upwards [hl, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with w h hw
    have hint : Integrable (fun ω => τ (k.u ω) + (E w).indicator (fun _ => w * C) ω) P :=
      k.int_u.add ((integrable_const _).indicator (hE w))
    have h1 : ∫ ω, τ (k.u ω + w * k.s ω) ∂P ≤
        ∫ ω, (τ (k.u ω) + (E w).indicator (fun _ => w * C) ω) ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => hnn _) hint (ptw w hw.1 hw.2.le)
    rw [integral_add k.int_u ((integrable_const _).indicator (hE w)),
      integral_indicator_const _ (hE w), smul_eq_mul] at h1
    have h2 : w * k.π ≤ w * (C * P.real (E w)) := by linarith
    exact le_of_mul_le_mul_left h2 hw.1
  -- `P(0 < |u| < w) → 0`
  have hlim : Tendsto (fun n : ℕ => P.real (E (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ => E (1 / ((n : ℝ) + 1)) := by
      intro a b hab ω hω
      exact ⟨hω.1, hω.2.trans_le (one_div_le_one_div_of_le (by positivity) (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith))⟩
    have hempty : ⋂ n : ℕ, E (1 / ((n : ℝ) + 1)) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      rw [mem_iInter] at hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hω 0).1
      exact absurd (hω n).2 (not_lt.2 hn.le)
    have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hE _).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by show (0 : ℝ) < _; positivity⟩
  have := ge_of_tendsto (hlim.const_mul C) (hseq.eventually bound)
  rw [mul_zero] at this
  linarith

/-! ## The rule -/

/-- No active strategy shares the unit of `d`. -/
def Layout.Alone (L : Layout) (d : L.I) : Prop := ∀ i, L.act i → L.unit i ≠ L.unit d

/-- **thm:rule.** -/
theorem the_rule (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) (hg : 0 < g)
    (𝓛 : Set Layout) (𝓓 : (L : Layout) → L.I → Set (Dorm P τ g)) (S : Sweep) (hV : S.Valid)
    -- a dormant strategy without active flow in its unit has no background flow, and (R) holds
    (hsolo : ∀ L ∈ 𝓛, ∀ d, ¬ L.act d → L.Alone d → ∀ k ∈ 𝓓 L d, k.u =ᵐ[P] 0)
    (hR : ∀ L ∈ 𝓛, ∀ d, ¬ L.act d → L.Alone d →
      (∃ k ∈ 𝓓 L d, (∀ᵐ ω ∂P, 0 ≤ k.s ω) ∧ k.π = g * ∫ ω, |k.s ω| ∂P) ∧
      (∃ k ∈ 𝓓 L d, (∀ᵐ ω ∂P, k.s ω ≤ 0) ∧ k.π = g * ∫ ω, |k.s ω| ∂P))
    -- a dormant strategy whose unit has active flow has a profitable twin trading against it
    (hmix : ∀ L ∈ 𝓛, ∀ d, ¬ L.act d → ¬ L.Alone d →
      ∃ k ∈ 𝓓 L d, (∀ᵐ ω ∂P, k.s ω = -Real.sign (k.u ω)) ∧ 0 < k.π)
    (hdorm : ∃ L ∈ 𝓛, ∃ d, ¬ L.act d)
    (htwo : ∃ L ∈ 𝓛, ∃ i j : L.I, i ≠ j ∧ L.act i ∧ L.act j) :
    ((∀ L ∈ 𝓛, ∀ d, ¬ L.act d → ∀ k ∈ 𝓓 L d, k.Locked) ∧ Reveals 𝓛 S) ↔
      (∀ L ∈ 𝓛, L.Sep) ∧
      Icc (-g) g ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0) ∧
      S.Full := by
  constructor
  · rintro ⟨hlock, hrev⟩
    have h1 : ∀ L ∈ 𝓛, L.Sep := by
      intro L hL i j hi hij
      by_cases hj : L.act j
      · exact no_shared_active hrev hL hi hj hij
      · obtain ⟨k, hk, hs, hπ⟩ := hmix L hL j hj fun h => h i hi hij
        exact absurd (hlock L hL j hj k hk) (against_flow_not_locked hτ hnn h0 k hs hπ)
    refine ⟨h1, ?_, full_of_reveals hV h1 htwo hrev⟩
    obtain ⟨L, hL, d, hd⟩ := hdorm
    have ha : L.Alone d := fun i hi h => hd (h1 L hL i d hi h ▸ hi)
    obtain ⟨⟨kp, hkp, sp, gp⟩, ⟨km, hkm, sm, gm⟩⟩ := hR L hL d hd ha
    exact kink_of_locked hτ hnn h0 (hsolo L hL d hd ha kp hkp) (hsolo L hL d hd ha km hkm)
      sp sm gp gm (hlock L hL d hd kp hkp) (hlock L hL d hd km hkm)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun L hL d hd k hk => ?_, reveals_of hV h1 h3⟩
    have ha : L.Alone d := fun i hi h => hd (h1 L hL i d hi h ▸ hi)
    exact locked_of hτ hnn h0 hg.le h2 k (hsolo L hL d hd ha k hk)

end V77Rule
