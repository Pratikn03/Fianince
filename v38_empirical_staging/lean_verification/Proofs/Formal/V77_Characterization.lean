import Mathlib

/-!
# Which records allow a fee to lock dormant strategies

Statements of the Online Supplement subsection "Which records allow a lock".  A firm runs strategies `ι` (finite where
stated) with flows `x : ι → ℝ`; `g ≥ 0` is the ceiling on unit profit; `U x` is the effective bill.

* The lock inequality: `lock_iff_step` (one price-taking strategy beside fixed orders already makes it
  necessary), the decomposition `step_iff_decomp`.
* Existence for general billing with a cost `c x y` of passing `x` off as `y`: `lock_exists_iff` (longest
  chains `Billing.M`), `proportional_iff` (the charge `g * gross` locks iff hiding costs `g` per unit hidden).
* Records `L x`, strategies that buy and sell: `two_gains` (a charge of any sign), `determines_iff_ker`,
  `determines_iff_rowspace`, `lockable_iff_determines`, `least_single`, `lockable_all_iff`, `joint_gain`.
* Records `L x`, some strategies that can only add: `cone_criterion`.
* Small trades, locally Lipschitz charge: `small_trades`.
* Fees charged unit by unit: `unit_fees_lock_iff`.
* Partitions into billing units: `partition_tfae`, `unit_fees_iff`.
* Regrouping within one sign: `same_sign_iff`.
* Audits (`α` = audit probability times assessment multiple): `audit_full`, `audit_partial`,
  `audit_none`, `audit_one_rate`, `audit_rate_exists_iff`.

Differences from print.
* A payoff equal to `-∞` is a set `A` of possible positions.  Admissibility asks that removing a dormant
  strategy leads from `A` to `A`, as the printed inequality with `W = -∞` does.
* `cone_criterion` is the scalar case (each strategy has the half line or the line) with every strategy
  possibly dormant.  General closed cones, vector actions and a proper set of possibly dormant strategies are not formalised.
* `Billing.can x y` is `c x y < ∞`; `Billing.M` is a supremum in `ℝ`, used only where it is finite.
* `joint_gain` takes the supremum `v` as given by `IsLUB` and, instead of a supremum over positions, gives
  for each `a` below the bound a position that beats `a`.  The set `F` holds the records at which the charge is finite.
* In `small_trades` the flows of the others are a function on `{l // l ≠ i}` with Lebesgue measure.
* `same_sign_iff` starts from the reduced form `F (buys x) (sells x)`, not from lists of unit flows.
* The sentence of the printed corollary on the rate sweep is not here; it is the sweep theorem.
-/

set_option linter.unusedSectionVars false

open Finset

namespace V77Char

variable {ι : Type*} [DecidableEq ι]

/-! ## Setting -/

/-- `x` with coordinate `i` set to zero. -/
def drop (i : ι) (x : ι → ℝ) : ι → ℝ := Function.update x i 0

/-- `x` with the coordinates in `S` set to zero. -/
def dropS (S : Finset ι) (x : ι → ℝ) : ι → ℝ := fun i => if i ∈ S then 0 else x i

/-- Gross volume. -/
def gross [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, |x i|

/-- A population: positions `A` that are possible (`W = -∞` off `A`), payoff `W`, dormant set `S`.
Unit profit is at most `g` at every size and whatever the others do. -/
def Admissible (g : ℝ) (A : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (S : Finset ι) : Prop :=
  ∀ x ∈ A, ∀ i ∈ S, drop i x ∈ A ∧ W x - W (drop i x) ≤ g * |x i|

/-- From no possible position does running the dormant strategies pay, at effective charge `U`. -/
def Locks (U : (ι → ℝ) → ℝ) (A : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (S : Finset ι) : Prop :=
  ∀ x ∈ A, W x - U x ≤ W (dropS S x) - U (dropS S x)

/-- `U` locks every admissible population whose dormant strategies lie in `D`. -/
def LocksAll (g : ℝ) (D : Set ι) (U : (ι → ℝ) → ℝ) : Prop :=
  ∀ (A : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (S : Finset ι), ↑S ⊆ D → Admissible g A W S → Locks U A W S

/-- Inequality (L). -/
def Step (g : ℝ) (D : Set ι) (U : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, ∀ i ∈ D, U (drop i x) + g * |x i| ≤ U x

theorem drop_self (i : ι) (x : ι → ℝ) : drop i x i = 0 := by simp [drop]

theorem drop_ne {i j : ι} (h : j ≠ i) (x : ι → ℝ) : drop i x j = x j := by simp [drop, h]

theorem drop_of_zero {i : ι} {x : ι → ℝ} (h : x i = 0) : drop i x = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp [drop, h]
  · simp [drop, hj]

theorem dropS_insert (i : ι) (S : Finset ι) (x : ι → ℝ) :
    dropS (insert i S) x = dropS S (drop i x) := by
  ext j; by_cases hj : j = i
  · subst hj; simp [dropS, drop]
  · simp [dropS, drop, hj]

theorem dropS_empty (x : ι → ℝ) : dropS ∅ x = x := by ext j; simp [dropS]

theorem dropS_singleton (i : ι) (x : ι → ℝ) : dropS {i} x = drop i x := by
  ext j; by_cases hj : j = i
  · subst hj; simp [dropS, drop]
  · simp [dropS, drop, hj]

/-! ## The lock inequality -/

/-- **prop:char_exact(i), sufficiency.** Joint decisions and interactions are allowed. -/
theorem locksAll_of_step {g : ℝ} {D : Set ι} {U : (ι → ℝ) → ℝ} (h : Step g D U) :
    LocksAll g D U := by
  intro A W S
  induction S using Finset.induction_on with
  | empty => intro _ _ x _; rw [dropS_empty]
  | insert i S _ ih =>
    intro hS hadm x hx
    have hS' : (↑S : Set ι) ⊆ D := fun j hj => hS (by simp [Finset.mem_coe.1 hj])
    have hadm' : Admissible g A W S := fun y hy j hj => hadm y hy j (mem_insert_of_mem hj)
    obtain ⟨hA, hW⟩ := hadm x hx i (mem_insert_self i S)
    have h1 := ih hS' hadm' (drop i x) hA
    have h2 := h x i (hS (by simp))
    rw [dropS_insert]
    linarith

/-- The witness: strategy `i` earns `±g` per unit, the others' orders are fixed at `z`. -/
def line (i : ι) (z : ι → ℝ) : Set (ι → ℝ) := {x | ∀ j, j ≠ i → x j = z j}

theorem witness_admissible (g : ℝ) (hg : 0 ≤ g) (i : ι) (z : ι → ℝ) (σ : ℝ) (hσ : |σ| ≤ 1) :
    Admissible g (line i z) (fun x => g * σ * x i) {i} := by
  intro x hx j hj
  rw [mem_singleton] at hj; subst hj
  refine ⟨fun k hk => by rw [drop_ne hk]; exact hx k hk, ?_⟩
  simp only [drop_self, mul_zero, sub_zero]
  have h1 : σ * x j ≤ |x j| := by
    calc σ * x j ≤ |σ * x j| := le_abs_self _
      _ = |σ| * |x j| := abs_mul _ _
      _ ≤ 1 * |x j| := by gcongr
      _ = _ := one_mul _
  nlinarith [mul_le_mul_of_nonneg_left h1 hg]

/-- **prop:char_exact(i).** `U` locks every admissible population iff (L) holds, and one price-taking
strategy of unit profit `±g` beside fixed orders already makes (L) necessary. -/
theorem lock_iff_step {g : ℝ} (hg : 0 ≤ g) (D : Set ι) (U : (ι → ℝ) → ℝ) :
    (LocksAll g D U ↔ Step g D U) ∧
    ((∀ i ∈ D, ∀ z, ∀ σ ∈ ({1, -1} : Set ℝ), Locks U (line i z) (fun x => g * σ * x i) {i}) →
      Step g D U) := by
  have key : (∀ i ∈ D, ∀ z, ∀ σ ∈ ({1, -1} : Set ℝ),
      Locks U (line i z) (fun x => g * σ * x i) {i}) → Step g D U := by
    intro h x i hi
    rcases le_total 0 (x i) with hx | hx
    · have := h i hi x 1 (by simp) x (fun _ _ => rfl)
      simp only [dropS_singleton, drop_self, mul_zero] at this
      rw [abs_of_nonneg hx]; linarith
    · have := h i hi x (-1) (by simp) x (fun _ _ => rfl)
      simp only [dropS_singleton, drop_self, mul_zero] at this
      rw [abs_of_nonpos hx]; linarith
  refine ⟨⟨fun h => key fun i hi z σ hσ => h _ _ _ (by simpa using hi)
    (witness_admissible g hg i z σ ?_), locksAll_of_step⟩, key⟩
  rcases hσ with rfl | hσ
  · simp
  · rw [Set.mem_singleton_iff.1 hσ]; simp

theorem gross_drop [Fintype ι] (x : ι → ℝ) (i : ι) : gross x = gross (drop i x) + |x i| := by
  unfold gross
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => |drop i x j|) (mem_univ i)]
  rw [drop_self, abs_zero, zero_add, add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [drop_ne (ne_of_mem_erase hj)]

theorem gross_nonneg [Fintype ι] (x : ι → ℝ) : 0 ≤ gross x := sum_nonneg fun _ _ => abs_nonneg _

theorem gross_zero [Fintype ι] : gross (0 : ι → ℝ) = 0 := by simp [gross]

/-- **The decomposition of a locking bill**: constant, `g` times gross volume, and a remainder that does
not fall when a strategy enters. -/
theorem step_iff_decomp [Fintype ι] (g : ℝ) (U : (ι → ℝ) → ℝ) :
    Step g Set.univ U ↔ ∃ R : (ι → ℝ) → ℝ, R 0 = 0 ∧ (∀ x i, R (drop i x) ≤ R x) ∧
      ∀ x, U x = U 0 + g * gross x + R x := by
  constructor
  · intro h
    refine ⟨fun x => U x - U 0 - g * gross x, by simp [gross_zero], fun x i => ?_, fun x => by ring⟩
    have h1 := h x i (Set.mem_univ i)
    have h2 := gross_drop x i
    simp only; rw [h2]; linarith
  · rintro ⟨R, -, hR, hU⟩ x i -
    rw [hU x, hU (drop i x), gross_drop x i]
    linarith [hR x i]

/-- Removing all strategies: a step function dominates `U 0 + g * gross`. -/
theorem step_ge_gross [Fintype ι] {g : ℝ} {U : (ι → ℝ) → ℝ} (h : Step g Set.univ U) (x : ι → ℝ) :
    U 0 + g * gross x ≤ U x := by
  have key : ∀ S : Finset ι, U (dropS S x) + g * ∑ i ∈ S, |x i| ≤ U x := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [dropS_empty]; simp
    | insert i S hi ih =>
      have h1 := h (dropS S x) i (Set.mem_univ i)
      have h2 : drop i (dropS S x) = dropS (insert i S) x := by
        ext j; by_cases hj : j = i
        · subst hj; simp [dropS, drop]
        · simp [dropS, drop, hj]
      have h3 : dropS S x i = x i := by simp [dropS, hi]
      rw [h2, h3] at h1
      rw [sum_insert hi]; linarith
  have := key univ
  have h0 : dropS univ x = 0 := by ext; simp [dropS]
  rwa [h0] at this

/-- What can be passed off as what (`can`), and at which extra cost. -/
structure Billing (ι : Type*) where
  can : (ι → ℝ) → (ι → ℝ) → Prop
  c : (ι → ℝ) → (ι → ℝ) → ℝ
  nonneg : ∀ x y, 0 ≤ c x y
  refl : ∀ x, can x x
  zero : ∀ x, c x x = 0

/-- The effective charge `inf_y {t y + c x y}`. -/
noncomputable def Billing.eff (B : Billing ι) (t : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  sInf {r | ∃ y, B.can x y ∧ r = t y + B.c x y}

/-- Whatever can be passed off in two steps can be passed off in one. -/
def Billing.Tri (B : Billing ι) : Prop :=
  ∀ x y z, B.can x y → B.can y z → B.can x z ∧ B.c x z ≤ B.c x y + B.c y z

section eff
variable (B : Billing ι) {t : (ι → ℝ) → ℝ}

theorem Billing.bdd (ht : ∀ y, 0 ≤ t y) (x : ι → ℝ) :
    BddBelow {r | ∃ y, B.can x y ∧ r = t y + B.c x y} :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact add_nonneg (ht y) (B.nonneg x y)⟩

theorem Billing.eff_le (ht : ∀ y, 0 ≤ t y) {x y : ι → ℝ} (h : B.can x y) :
    B.eff t x ≤ t y + B.c x y := csInf_le (B.bdd ht x) ⟨y, h, rfl⟩

theorem Billing.le_eff {x : ι → ℝ} {a : ℝ} (h : ∀ y, B.can x y → a ≤ t y + B.c x y) :
    a ≤ B.eff t x :=
  le_csInf ⟨_, x, B.refl x, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem Billing.eff_nonneg (ht : ∀ y, 0 ≤ t y) (x : ι → ℝ) : 0 ≤ B.eff t x :=
  B.le_eff fun y _ => add_nonneg (ht y) (B.nonneg x y)

theorem Billing.eff_relabel (hB : B.Tri) (ht : ∀ y, 0 ≤ t y) {x y : ι → ℝ} (h : B.can x y) :
    B.eff t x ≤ B.eff t y + B.c x y := by
  rw [← sub_le_iff_le_add]
  refine B.le_eff fun z hz => ?_
  obtain ⟨h1, h2⟩ := hB x y z h hz
  linarith [B.eff_le ht h1]

/-- Values of finite chains "relabel `x` as `z`, remove strategy `i`, repeat" from `z`. -/
inductive Billing.Chain (g : ℝ) (D : Set ι) : (ι → ℝ) → ℝ → Prop
  | nil (z) : Billing.Chain g D z 0
  | cons (z x : ι → ℝ) (i : ι) (r : ℝ) (hi : i ∈ D) (h : B.can x z)
      (hr : Billing.Chain g D (drop i x) r) : Billing.Chain g D z (g * |x i| - B.c x z + r)

/-- `M z`: the supremum over chains. -/
noncomputable def Billing.M (g : ℝ) (D : Set ι) (z : ι → ℝ) : ℝ := sSup {r | B.Chain g D z r}

theorem Billing.chain_le {g : ℝ} {D : Set ι} (hB : B.Tri) (ht : ∀ y, 0 ≤ t y)
    (h : Step g D (B.eff t)) {z : ι → ℝ} {r : ℝ} (hr : B.Chain g D z r) : r ≤ B.eff t z := by
  induction hr with
  | nil z => exact B.eff_nonneg ht z
  | cons z x i r hi hx _ ih => linarith [B.eff_relabel hB ht hx, h x i hi]

/-- **prop:char_exact(ii).** A finite nonnegative locking charge exists iff chains are bounded; then `M` is
one, it is its own effective charge, and every locking charge has effective charge at least `M`. -/
theorem lock_exists_iff {g : ℝ} (hg : 0 ≤ g) (D : Set ι) (hB : B.Tri) :
    ((∃ t : (ι → ℝ) → ℝ, (∀ y, 0 ≤ t y) ∧ LocksAll g D (B.eff t)) ↔
      ∀ z, BddAbove {r | B.Chain g D z r}) ∧
    ((∀ z, BddAbove {r | B.Chain g D z r}) →
      (∀ y, 0 ≤ B.M g D y) ∧ B.eff (B.M g D) = B.M g D ∧ LocksAll g D (B.eff (B.M g D)) ∧
      ∀ t : (ι → ℝ) → ℝ, (∀ y, 0 ≤ t y) → LocksAll g D (B.eff t) → ∀ z, B.M g D z ≤ B.eff t z) := by
  have main : (∀ z, BddAbove {r | B.Chain g D z r}) →
      (∀ y, 0 ≤ B.M g D y) ∧ B.eff (B.M g D) = B.M g D ∧ LocksAll g D (B.eff (B.M g D)) ∧
      ∀ t : (ι → ℝ) → ℝ, (∀ y, 0 ≤ t y) → LocksAll g D (B.eff t) →
        ∀ z, B.M g D z ≤ B.eff t z := by
    intro hb
    have h0 : ∀ y, 0 ≤ B.M g D y := fun y => le_csSup (hb y) (.nil y)
    have hrel : ∀ x y, B.can x y → B.M g D x ≤ B.M g D y + B.c x y := by
      intro y z hyz
      refine csSup_le ⟨0, .nil y⟩ fun r hr => ?_
      cases hr with
      | nil => exact add_nonneg (h0 z) (B.nonneg _ _)
      | cons _ x i r hi hx hr =>
        obtain ⟨h1, h2⟩ := hB x y z hx hyz
        have : _ ≤ B.M g D z := le_csSup (hb z) (.cons z x i r hi h1 hr)
        linarith
    have heq : B.eff (B.M g D) = B.M g D := by
      ext x
      refine le_antisymm ?_ (B.le_eff fun y hy => hrel x y hy)
      simpa [B.zero] using B.eff_le h0 (B.refl x)
    refine ⟨h0, heq, ?_, fun t ht hl z => ?_⟩
    · rw [heq]
      refine locksAll_of_step fun x i hi => ?_
      rw [← le_sub_iff_add_le]
      refine csSup_le ⟨0, .nil _⟩ fun r hr => ?_
      have : _ ≤ B.M g D x := le_csSup (hb x) (.cons x x i r hi (B.refl x) hr)
      rw [B.zero] at this; linarith
    · exact csSup_le ⟨0, .nil z⟩ fun r hr => B.chain_le hB ht ((lock_iff_step hg D _).1.1 hl) hr
  refine ⟨⟨?_, fun hb => ⟨_, (main hb).1, (main hb).2.2.1⟩⟩, main⟩
  rintro ⟨t, ht, hl⟩ z
  exact ⟨B.eff t z, fun r hr => B.chain_le hB ht ((lock_iff_step hg D _).1.1 hl) hr⟩

/-- **prop:char_exact(iii).** The proportional charge on gross volume locks everything iff hiding volume
costs at least `g` per unit; it is then paid in full, and no locking charge bills less. -/
theorem proportional_iff [Fintype ι] {g : ℝ} (hg : 0 ≤ g) :
    (LocksAll g Set.univ (B.eff fun y => g * gross y) ↔
      ∀ x y, B.can x y → g * (gross x - gross y) ≤ B.c x y) ∧
    ((∀ x y, B.can x y → g * (gross x - gross y) ≤ B.c x y) →
      ∀ x, B.eff (fun y => g * gross y) x = g * gross x) ∧
    (∀ t : (ι → ℝ) → ℝ, (∀ y, 0 ≤ t y) → LocksAll g Set.univ (B.eff t) →
      ∀ x, g * gross x ≤ B.eff t x) := by
  have h0 : ∀ y : ι → ℝ, 0 ≤ g * gross y := fun y => mul_nonneg hg (gross_nonneg y)
  have hfull : (∀ x y, B.can x y → g * (gross x - gross y) ≤ B.c x y) →
      ∀ x, B.eff (fun y => g * gross y) x = g * gross x := by
    intro h x
    refine le_antisymm ?_ (B.le_eff fun y hy => by linarith [h x y hy])
    simpa [B.zero] using B.eff_le h0 (B.refl x)
  have hmin : ∀ t : (ι → ℝ) → ℝ, (∀ y, 0 ≤ t y) → LocksAll g Set.univ (B.eff t) →
      ∀ x, g * gross x ≤ B.eff t x := fun t ht hl x => by
    linarith [step_ge_gross ((lock_iff_step hg _ _).1.1 hl) x, B.eff_nonneg ht 0]
  refine ⟨⟨fun hl x y hy => ?_, fun h => ?_⟩, hfull, hmin⟩
  · linarith [hmin _ h0 hl x, B.eff_le h0 hy]
  · rw [funext (hfull h)]
    exact locksAll_of_step fun x i _ => by rw [gross_drop x i]; linarith

end eff

/-! ## records that add up signed flows -/

section linear
variable {κ : Type*} [Fintype ι]

/-- **The two-step cycle.** For any charge on the record `L x`, any base point `z` with `z i = 0` and
any `k` with `L k = 0`, the net gains of the two trades of size `|k i|` add up to `2 g |k i|`. -/
theorem two_gains (L : Matrix κ ι ℝ) (T : (κ → ℝ) → ℝ) (g : ℝ) (i : ι) (z k : ι → ℝ)
    (hz : z i = 0) (hk : L.mulVec k = 0) :
    (g * |(z + k) i| - (T (L.mulVec (z + k)) - T (L.mulVec (drop i (z + k))))) +
    (g * |(z - Pi.single i (k i) : ι → ℝ) i| - (T (L.mulVec (z - Pi.single i (k i))) -
      T (L.mulVec (drop i (z - Pi.single i (k i)))))) = 2 * (g * |k i|) := by
  have e1 : drop i (z + k) = (z - Pi.single i (k i)) + k := by
    ext j; by_cases hj : j = i
    · subst hj; simp [drop, hz]
    · simp [drop, hj]
  have e2 : drop i (z - Pi.single i (k i)) = z := by
    ext j; by_cases hj : j = i
    · subst hj; simp [drop, hz]
    · simp [drop, hj]
  rw [e1, e2, Matrix.mulVec_add, Matrix.mulVec_add, hk, add_zero, add_zero]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, hz, zero_add, zero_sub, abs_neg]
  ring

/-- The record determines the flow of `i`. -/
def Determines (L : Matrix κ ι ℝ) (i : ι) : Prop :=
  ∀ x y : ι → ℝ, L.mulVec x = L.mulVec y → x i = y i

theorem determines_iff_ker (L : Matrix κ ι ℝ) (i : ι) :
    Determines L i ↔ ∀ k : ι → ℝ, L.mulVec k = 0 → k i = 0 := by
  constructor
  · intro h k hk; simpa using h k 0 (by simpa using hk)
  · intro h x y hxy
    have := h (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
    simpa [sub_eq_zero] using this

/-- `x i` is determined by `L x` iff the `i`-th unit vector is in the row space of `L`. -/
theorem determines_iff_rowspace [Fintype κ] (L : Matrix κ ι ℝ) (i : ι) :
    Determines L i ↔ ∃ a : κ → ℝ, Matrix.vecMul a L = Pi.single i 1 := by
  constructor
  · intro h
    have hk := (determines_iff_ker L i).1 h
    have hle : ⨅ j, LinearMap.ker ((LinearMap.proj j : (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L.mulVecLin) ≤
        LinearMap.ker (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) := by
      intro x hx
      rw [Submodule.mem_iInf] at hx
      exact hk x (funext fun j => by simpa using hx j)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (mem_span_of_iInf_ker_le_ker hle)
    refine ⟨a, funext fun l => ?_⟩
    have := congrArg (fun f : (ι → ℝ) →ₗ[ℝ] ℝ => f (Pi.single l 1)) ha
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, smul_eq_mul] at this
    simp only [Matrix.vecMul, dotProduct]
    rw [Pi.single_comm] at this
    simpa [Matrix.col] using this
  · rintro ⟨a, ha⟩ x y hxy
    have : ∀ x : ι → ℝ, x i = a ⬝ᵥ L.mulVec x := fun x => by
      rw [Matrix.dotProduct_mulVec, ha, single_dotProduct, one_mul]
    rw [this x, this y, hxy]

/-- **thm:char_record(i).** Some finite charge on `L x`, of any form and sign, locks `i` in every
admissible population iff the record determines `x i`. -/
theorem lockable_iff_determines (L : Matrix κ ι ℝ) {g : ℝ} (hg : 0 < g) (i : ι) :
    (∃ T : (κ → ℝ) → ℝ, LocksAll g {i} fun x => T (L.mulVec x)) ↔ Determines L i := by
  constructor
  · rintro ⟨T, hT⟩
    rw [determines_iff_ker]
    intro k hk
    by_contra hne
    have hs := (lock_iff_step hg.le _ _).1.1 hT
    have h := two_gains L T g i 0 k rfl hk
    have h1 := hs (0 + k) i rfl
    have h2 := hs (0 - Pi.single i (k i)) i rfl
    simp only at h1 h2
    nlinarith [mul_pos hg (abs_pos.2 hne)]
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ x, L.mulVec x = v then g * |hv.choose i| else 0,
      locksAll_of_step ?_⟩
    have e : ∀ x : ι → ℝ, (if hv : ∃ y, L.mulVec y = L.mulVec x then g * |hv.choose i| else 0) =
        g * |x i| := fun x => by
      have hv : ∃ y, L.mulVec y = L.mulVec x := ⟨x, rfl⟩
      rw [dite_eq_left hv, h _ _ hv.choose_spec]
    rintro x j rfl
    simp only [e, drop_self, abs_zero, mul_zero, zero_add, le_refl]

/-- The least one is `g |x i|`. -/
theorem least_single {g : ℝ} (hg : 0 ≤ g) (i : ι) {U : (ι → ℝ) → ℝ} (h0 : ∀ x, 0 ≤ U x)
    (h : LocksAll g {i} U) (x : ι → ℝ) : g * |x i| ≤ U x := by
  linarith [(lock_iff_step hg _ _).1.1 h x i rfl, h0 (drop i x)]

/-- **thm:char_record(i), all strategies**: some finite charge locks all iff the record reveals all. -/
theorem lockable_all_iff (L : Matrix κ ι ℝ) {g : ℝ} (hg : 0 < g) :
    (∃ T : (κ → ℝ) → ℝ, LocksAll g Set.univ fun x => T (L.mulVec x)) ↔
      Function.Injective L.mulVec := by
  constructor
  · rintro ⟨T, hT⟩ x y hxy
    ext i
    exact (lockable_iff_determines L hg i).1
      ⟨T, fun A W S _ => hT A W S (Set.subset_univ _)⟩ x y hxy
  · intro h
    refine ⟨fun v => g * gross (Function.invFun L.mulVec v), locksAll_of_step fun x i _ => ?_⟩
    simp only [Function.leftInverse_invFun h _]
    rw [gross_drop x i]; linarith

/-- **prop:char_signed(i).** `F` is the set of records with a finite charge.  A firm that moves strategies
together gains at least `g² (k i)² / (2 q)`, `q = kᵀQk > 0`, for one of the two twins. -/
theorem joint_gain (L : Matrix κ ι ℝ) (F : Set (κ → ℝ)) (T : (κ → ℝ) → ℝ) (W : (ι → ℝ) → ℝ)
    (G : (ι → ℝ) → (ι → ℝ) → ℝ) (Q : Matrix ι ι ℝ) (hG : ∀ x (s : ℝ) h, G x (s • h) = s * G x h)
    (hW : ∀ x h, W x + G x h - h ⬝ᵥ Q.mulVec h / 2 ≤ W (x + h)) {g v : ℝ} (hg : 0 ≤ g) (i : ι)
    (hv : IsLUB {r | ∃ x : ι → ℝ, x i = 0 ∧ L.mulVec x ∈ F ∧ r = W x - T (L.mulVec x)} v)
    (hne : ∃ x : ι → ℝ, x i = 0 ∧ L.mulVec x ∈ F)
    (k : ι → ℝ) (hk : L.mulVec k = 0) (hq : 0 < k ⬝ᵥ Q.mulVec k) :
    ∃ γ ∈ ({g, -g} : Set ℝ), ∀ a < v + g ^ 2 * k i ^ 2 / (2 * (k ⬝ᵥ Q.mulVec k)),
      ∃ x : ι → ℝ, L.mulVec x ∈ F ∧ a < W x + γ * x i - T (L.mulVec x) := by
  set q := k ⬝ᵥ Q.mulVec k with hqdef
  set b := g ^ 2 * k i ^ 2 / (2 * q)
  -- at each near-optimal plan one of the two twins works
  have one : ∀ a < v + b, ∃ γ ∈ ({g, -g} : Set ℝ), ∃ x : ι → ℝ, L.mulVec x ∈ F ∧
      a < W x + γ * x i - T (L.mulVec x) := by
    intro a ha
    obtain ⟨_, ⟨x, hx0, hxF, rfl⟩, hx, -⟩ := hv.exists_between (show a - b < v by linarith)
    -- move by `r • k`, where `r` has the sign that makes the first-order term nonnegative
    have move : ∀ r γ : ℝ, 0 ≤ r * G x k → γ * (r * k i) - r ^ 2 * q / 2 = b →
        ∃ y : ι → ℝ, L.mulVec y ∈ F ∧ a < W y + γ * y i - T (L.mulVec y) := by
      intro r γ h1 h2
      have hL : L.mulVec (x + r • k) = L.mulVec x := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hk, smul_zero, add_zero]
      refine ⟨x + r • k, by rwa [hL], ?_⟩
      have h3 := hW x (r • k)
      rw [hG, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← hqdef] at h3
      rw [hL]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, zero_add]
      nlinarith
    have hb : ∀ e : ℝ, e ^ 2 = 1 → (e * g) * (e * g * k i / q * k i) -
        (e * g * k i / q) ^ 2 * q / 2 = b := by
      intro e he
      have h2 : (e * g) * (e * g * k i / q * k i) - (e * g * k i / q) ^ 2 * q / 2 =
          e ^ 2 * (g ^ 2 * k i ^ 2 / (2 * q)) := by field_simp; ring
      rw [h2, he, one_mul]
    rcases le_total 0 (g * k i / q * G x k) with h | h
    · exact ⟨g, by simp, move (g * k i / q) g h (by simpa using hb 1 (by norm_num))⟩
    · refine ⟨-g, by simp, move (-g * k i / q) (-g) ?_ (by simpa using hb (-1) (by norm_num))⟩
      have : -g * k i / q * G x k = -(g * k i / q * G x k) := by ring
      linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, h1, h1'⟩ := hcon g (by simp)
  obtain ⟨a2, h2, h2'⟩ := hcon (-g) (by simp)
  obtain ⟨γ, hγ, x, hxF, hx⟩ := one (max a1 a2) (max_lt h1 h2)
  rcases hγ with rfl | hγ
  · linarith [h1' x hxF, le_max_left a1 a2]
  · rw [Set.mem_singleton_iff.1 hγ] at hx
    linarith [h2' x hxF, le_max_right a1 a2]

end linear

/-! ## cor:char_units: partitions into billing units -/

section partition
variable {κ : Type*} [Fintype ι] [DecidableEq κ]

/-- Net flow of each unit. -/
def net (unit : ι → κ) (x : ι → ℝ) : κ → ℝ := fun b => ∑ i with unit i = b, x i

/-- Number and sizes of the nonzero flows. -/
noncomputable def sizes (x : ι → ℝ) : Multiset ℝ := (univ.val.map x).filter fun r => r ≠ 0

theorem card_sizes (x : ι → ℝ) : Multiset.card (sizes x) = #{i | x i ≠ 0} := by
  simp only [sizes, Multiset.filter_map, Multiset.card_map]; rfl

theorem net_of_injective {unit : ι → κ} (h : Function.Injective unit) (x : ι → ℝ) (i : ι) :
    net unit x (unit i) = x i := by
  unfold net
  rw [filter_congr (q := fun j => j = i) fun j _ => h.eq_iff]
  simp [filter_eq']

/-- The record of a partition as a matrix record. -/
theorem net_eq_mulVec (unit : ι → κ) (x : ι → ℝ) :
    net unit x = (Matrix.of fun b i => if unit i = b then (1 : ℝ) else 0).mulVec x := by
  ext b; simp [net, Matrix.mulVec, dotProduct, sum_filter]

theorem injective_of_net {unit : ι → κ} (h : Function.Injective (net unit)) :
    Function.Injective unit := by
  intro i j hij
  by_contra hne
  have : net unit (Pi.single i 1) = net unit (Pi.single j 1) := by
    ext b; simp [net, sum_filter, Pi.single_apply, hij]
  have := congrFun (h this) i
  simp [Pi.single_apply, hne] at this

/-- **cor:char_units, (1) ⇔ (2) ⇔ (3).** -/
theorem partition_tfae (unit : ι → κ) {g : ℝ} (hg : 0 < g) :
    List.TFAE [∃ T : (κ → ℝ) → ℝ, LocksAll g Set.univ fun x => T (net unit x),
      Function.Injective unit,
      ∀ x y : ι → ℝ, net unit x = net unit y → sizes x = sizes y] := by
  have inj_iff : Function.Injective unit ↔ Function.Injective (net unit) :=
    ⟨fun h x y hxy => funext fun i => by
      rw [← net_of_injective h x i, ← net_of_injective h y i, hxy], injective_of_net⟩
  tfae_have 1 ↔ 2 := by
    rw [inj_iff]
    simp only [show net unit = (Matrix.of fun b i => if unit i = b then (1 : ℝ) else 0).mulVec from
      funext (net_eq_mulVec unit)]
    exact lockable_all_iff _ hg
  tfae_have 2 → 3 := fun h x y hxy => by rw [inj_iff.1 h hxy]
  tfae_have 3 → 2 := by
    intro h i j hij
    by_contra hne
    have h1 : net unit (Pi.single i 1) = net unit (Pi.single i (1 / 2) + Pi.single j (1 / 2)) := by
      have e : ∀ (l : ι) (c : ℝ), net unit (Pi.single l c) = Pi.single (unit l) c := fun l c => by
        ext b; simp [net, sum_filter, Pi.single_apply, eq_comm]
      have ea : ∀ x y : ι → ℝ, net unit (x + y) = net unit x + net unit y := fun x y => by
        ext b; simp [net, sum_add_distrib]
      rw [ea, e, e, e, hij, ← Pi.single_add]; norm_num
    have h2 := congrArg Multiset.card (h _ _ h1)
    rw [card_sizes, card_sizes] at h2
    have e1 : (univ.filter fun l => (Pi.single i (1 : ℝ) : ι → ℝ) l ≠ 0) = {i} := by
      ext l; simp [Pi.single_apply]
    have e2 : (univ.filter fun l =>
        (Pi.single i (1 / 2 : ℝ) + Pi.single j (1 / 2) : ι → ℝ) l ≠ 0) = {i, j} := by
      ext l
      by_cases hi : l = i
      · subst hi; simp [Pi.single_apply, hne]
      · by_cases hj : l = j
        · subst hj; simp [Pi.single_apply, hi]
        · simp [Pi.single_apply, hi, hj]
    rw [e1, e2, card_singleton, card_pair hne] at h2
    omega
  tfae_finish

/-- **cor:char_units, fees by unit.** If units are single strategies, fees `τ j` with `τ j 0 = 0` lock
every admissible population iff `τ (unit i) x ≥ g |x|` for every strategy `i` and every `x`. -/
theorem unit_fees_iff [Fintype κ] (unit : ι → κ) (hu : Function.Injective unit) {g : ℝ} (hg : 0 ≤ g)
    (τ : κ → ℝ → ℝ) (h0 : ∀ b, τ b 0 = 0) :
    (LocksAll g Set.univ fun x => ∑ b, τ b (net unit x b)) ↔ ∀ i r, g * |r| ≤ τ (unit i) r := by
  have e : ∀ x : ι → ℝ, ∑ b, τ b (net unit x b) = ∑ i, τ (unit i) (x i) := fun x => by
    rw [← sum_subset (subset_univ (univ.image unit)) fun b _ hb => ?_, sum_image fun _ _ _ _ h => hu h]
    · exact sum_congr rfl fun i _ => by rw [net_of_injective hu]
    · have : net unit x b = 0 := sum_eq_zero fun i hi =>
        absurd (mem_image.2 ⟨i, mem_univ i, (mem_filter.1 hi).2⟩) hb
      rw [this, h0]
  have split : ∀ (x : ι → ℝ) i, ∑ l, τ (unit l) (x l) =
      ∑ l, τ (unit l) (drop i x l) + τ (unit i) (x i) := fun x i => by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun l => τ _ (drop i x l)) (mem_univ i)]
    rw [drop_self, h0, zero_add, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [drop_ne (ne_of_mem_erase hj)]
  simp only [e]
  rw [(lock_iff_step hg _ _).1]
  constructor
  · intro h i r
    have := h (Pi.single i r) i (Set.mem_univ i)
    simp only [split (Pi.single i r) i, Pi.single_eq_same] at this
    linarith
  · intro h x i _
    simp only [split x i]
    linarith [h i (x i)]

end partition

/-! ## prop:char_signed(ii): small trades, one strategy -/

section small
open MeasureTheory Filter Topology

theorem ae_differentiableAt_of_locallyLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : LocallyLipschitz f) : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x _ => ?_
  obtain ⟨K, t, ht, hK⟩ := hf x
  obtain ⟨u, hut, hu, hxu⟩ := mem_nhds_iff.1 ht
  refine ⟨{x | ¬DifferentiableAt ℝ f x} ∩ u,
    inter_mem_nhdsWithin _ (hu.mem_nhds hxu), ?_⟩
  have h1 := (hK.mono hut).ae_differentiableWithinAt_of_mem (μ := μ)
  rw [ae_iff] at h1
  refine measure_mono_null (fun y hy => ?_) h1
  simp only [Set.mem_ofPred_eq, Classical.not_imp]
  exact ⟨hy.2, fun h => hy.1 (h.differentiableAt (hu.mem_nhds hy.2))⟩

/-- Flows of all strategies from the flows `y` of the others and the flow `s` of `i`. -/
def join (i : ι) (y : {l // l ≠ i} → ℝ) (s : ℝ) : ι → ℝ :=
  fun l => if h : l = i then s else y ⟨l, h⟩

/-- **prop:char_signed(ii).** If the record does not determine `x i` and the charge is locally Lipschitz,
then for almost every flow of the others the marginal charge on `i` at zero is linear in the
direction of trade: buying and selling have opposite marginal charges. -/
theorem small_trades {κ : Type*} [Fintype ι] [Fintype κ] (L : Matrix κ ι ℝ) {T : (κ → ℝ) → ℝ}
    (hT : LocallyLipschitz T) (i : ι) (hi : ¬Determines L i) :
    ∀ᵐ y : {l // l ≠ i} → ℝ, ∃ d : ℝ, HasDerivAt (fun s => T (L.mulVec (join i y s))) d 0 := by
  rw [determines_iff_ker] at hi
  push Not at hi
  obtain ⟨k, hk, hki⟩ := hi
  let J : ({l // l ≠ i} → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun y => L.mulVec (join i y 0)
      map_add' := fun y z => by
        rw [← Matrix.mulVec_add]; congr 1; ext l; by_cases h : l = i <;> simp [join, h]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← Matrix.mulVec_smul]; congr 1; ext l
        by_cases h : l = i <;> simp [join, h] }
  have hG : LocallyLipschitz fun y => T (J y) :=
    hT.comp (LinearMap.toContinuousLinearMap J).lipschitz.locallyLipschitz
  let k' : {l // l ≠ i} → ℝ := fun l => k l / k i
  have hshift : ∀ y s, L.mulVec (join i y s) = J (y + s • (-k')) := by
    intro y s
    have : join i y s = join i (y + s • (-k')) 0 + (s / k i) • k := by
      ext l; by_cases h : l = i
      · subst h; simp [join, hki]
      · simp [join, h, k']; ring
    rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, hk, smul_zero, add_zero]; rfl
  filter_upwards [ae_differentiableAt_of_locallyLipschitz volume hG] with y hy
  simp only [hshift]
  have hline : HasDerivAt (fun s : ℝ => y + s • (-k')) (-k') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-k')).const_add y
  have hy' : HasFDerivAt (fun y => T (J y)) (fderiv ℝ (fun y => T (J y)) y)
      (y + (0 : ℝ) • (-k')) := by simpa using hy.hasFDerivAt
  exact ⟨_, HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun y => T (J y)) hy' hline⟩

end small

/-! ## prop:char_signed(iii): fees charged unit by unit -/

section units
open MeasureTheory Filter Topology
variable {κ : Type*} [Fintype κ] [Fintype ι]

/-- **prop:char_signed(iii).** Fees `τ j` on single units, finite, locally integrable and of any sign, can lock
`i` in every admissible population iff some unit carries `i` and nothing else. -/
theorem unit_fees_lock_iff (L : Matrix κ ι ℝ) {g : ℝ} (hg : 0 < g) (i : ι) :
    (∃ τ : κ → ℝ → ℝ, (∀ j, LocallyIntegrable (τ j)) ∧
      LocksAll g {i} fun x => ∑ j, τ j (L.mulVec x j)) ↔
    ∃ j, L j i ≠ 0 ∧ ∀ l, l ≠ i → L j l = 0 := by
  classical
  constructor
  · rintro ⟨τ, hτ, hl⟩
    by_contra hno
    push Not at hno
    have hs := (lock_iff_step hg.le _ _).1.1 hl
    -- a direction of the others that every unit containing `i` sees
    obtain ⟨d, hd0, hd⟩ : ∃ d : ι → ℝ, d i = 0 ∧ ∀ j, L j i ≠ 0 → L.mulVec d j ≠ 0 := by
      let V := {j // L j i ≠ 0}
      let f : V → Module.Dual ℝ (ι → ℝ) := fun j =>
        (LinearMap.proj j.1 ∘ₗ L.mulVecLin) ∘ₗ
          (LinearMap.id - LinearMap.single ℝ (fun _ => ℝ) i ∘ₗ LinearMap.proj i)
      have hf : ∀ j : V, ∃ x, f j x ≠ 0 := by
        rintro ⟨j, hj⟩
        obtain ⟨l, hli, hl⟩ := hno j hj
        refine ⟨Pi.single l 1, ?_⟩
        simpa [f, Matrix.mulVec_sub, Pi.single_apply, hli.symm, hli] using hl
      obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
      refine ⟨x - Pi.single i (x i), by simp, fun j hj => ?_⟩
      simpa [f] using hx ⟨j, hj⟩
    set m : κ → ℝ := L.mulVec d
    let Ψ : κ → ℝ → ℝ := fun j x => ∫ t in (0 : ℝ)..x, τ j t
    have hint : ∀ j a b, IntervalIntegrable (τ j) volume a b := fun j a b =>
      intervalIntegrable_iff.mpr <|
        ((hτ j).integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc
    have hgood : ∀ᵐ x : ℝ, ∀ j, L j i ≠ 0 → HasDerivAt (Ψ j) (τ j (m j * x)) (m j * x) := by
      rw [ae_all_iff]
      intro j
      by_cases hj : L j i = 0
      · exact ae_of_all _ fun x h => absurd hj h
      have h1 := LocallyIntegrable.ae_hasDerivAt_integral (hτ j)
      rw [ae_iff] at h1 ⊢
      refine measure_mono_null (t := (m j * ·) ⁻¹' {x | ¬∀ c, HasDerivAt
        (fun x => ∫ t in c..x, τ j t) (τ j x) x}) (fun x hx h => hx fun _ => h 0) ?_
      rw [Real.volume_preimage_mul_left (hd j hj), h1, mul_zero]
    have hdense := Measure.dense_of_ae hgood
    obtain ⟨a, ha, -, -⟩ := hdense.exists_between (zero_lt_one' ℝ)
    obtain ⟨b, hb, hab, -⟩ := hdense.exists_between (lt_add_one a)
    -- second difference of `Ψ`
    let A : κ → ℝ → ℝ → ℝ := fun j x s =>
      Ψ j (m j * x + L j i * s) + Ψ j (m j * x + -(L j i * s)) - 2 * Ψ j (m j * x)
    let H : ℝ → ℝ := fun s => ∑ j with L j i ≠ 0, (m j)⁻¹ * (A j b s - A j a s)
    have hA : ∀ j x, HasDerivAt (Ψ j) (τ j (m j * x)) (m j * x) → HasDerivAt (A j x) 0 0 := by
      intro j x hx
      have l1 : HasDerivAt (fun s : ℝ => m j * x + L j i * s) (L j i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (L j i)).const_add (m j * x)
      have l2 : HasDerivAt (fun s : ℝ => m j * x + -(L j i * s)) (-L j i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (L j i)).neg.const_add (m j * x)
      have h1 := HasDerivAt.comp (0 : ℝ) (h₂ := Ψ j) (h₂' := τ j (m j * x)) (by simpa using hx) l1
      have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := Ψ j) (h₂' := τ j (m j * x)) (by simpa using hx) l2
      have := (h1.add h2).sub_const (2 * Ψ j (m j * x))
      rw [show τ j (m j * x) * L j i + τ j (m j * x) * -L j i = 0 by ring] at this
      exact this
    have hH : HasDerivAt H 0 0 := by
      have : HasDerivAt H (∑ j with L j i ≠ 0, (m j)⁻¹ * (0 - 0)) 0 := by
        refine HasDerivAt.fun_sum fun j hj => ?_
        have hj' := (mem_filter.1 hj).2
        exact ((hA j b (hb j hj')).sub (hA j a (ha j hj'))).const_mul _
      simpa using this
    have hH0 : H 0 = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp only [A, mul_zero, neg_zero, add_zero]; ring
    -- the lock at `r • d ± s eᵢ`, integrated over `r ∈ [a, b]`
    have hlow : ∀ s > 0, 2 * (g * s) * (b - a) ≤ H s := by
      intro s hs0
      have rec1 : ∀ (r σ : ℝ) j, L.mulVec (r • d + Pi.single i σ) j = m j * r + L j i * σ := by
        intro r σ j
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        simp [m, mul_comm]
      have hdrop : ∀ r σ : ℝ, drop i (r • d + Pi.single i σ : ι → ℝ) = r • d + Pi.single i 0 := by
        intro r σ; ext l; by_cases h : l = i
        · subst h; simp [drop, hd0]
        · simp [drop, h]
      have hpt : ∀ r : ℝ, 2 * (g * s) ≤ ∑ j with L j i ≠ 0, (τ j (m j * r + L j i * s) +
          τ j (m j * r + -(L j i * s)) - 2 * τ j (m j * r)) := by
        intro r
        have h1 := hs (r • d + Pi.single i s) i rfl
        have h2 := hs (r • d + Pi.single i (-s)) i rfl
        simp only [hdrop, rec1] at h1 h2
        have e1 : |(r • d + Pi.single i s : ι → ℝ) i| = s := by simp [hd0, abs_of_pos hs0]
        have e2 : |(r • d + Pi.single i (-s) : ι → ℝ) i| = s := by simp [hd0, abs_of_pos hs0]
        rw [e1] at h1; rw [e2] at h2
        have e3 : ∑ j with L j i ≠ 0, (τ j (m j * r + L j i * s) +
            τ j (m j * r + -(L j i * s)) - 2 * τ j (m j * r)) = ∑ j, (τ j (m j * r + L j i * s) +
            τ j (m j * r + -(L j i * s)) - 2 * τ j (m j * r)) := by
          refine sum_filter_of_ne fun j _ h hj => h ?_
          simp only [hj, zero_mul, neg_zero, add_zero]; ring
        rw [e3, sum_sub_distrib, sum_add_distrib, ← mul_sum]
        simp only [mul_zero, add_zero, mul_neg] at h1 h2
        linarith
      have hii : ∀ j c, L j i ≠ 0 →
          IntervalIntegrable (fun r => τ j (m j * r + c)) volume a b := by
        intro j c hj
        have h1 := (hint j (m j * a + c) (m j * b + c)).comp_add_right c
        have h2 := h1.comp_mul_left (c := m j)
        simpa [hd j hj, mul_div_cancel_left₀] using h2
      have hval : ∀ j c, L j i ≠ 0 → ∫ r in a..b, τ j (m j * r + c) =
          (m j)⁻¹ * (Ψ j (m j * b + c) - Ψ j (m j * a + c)) := by
        intro j c hj
        rw [intervalIntegral.integral_comp_mul_add _ (hd j hj), smul_eq_mul]
        congr 1
        exact (intervalIntegral.integral_interval_sub_left (hint j _ _) (hint j _ _)).symm
      have hii0 : ∀ j, L j i ≠ 0 → IntervalIntegrable (fun r => τ j (m j * r)) volume a b :=
        fun j hj => by simpa using hii j 0 hj
      have hval0 : ∀ j, L j i ≠ 0 → ∫ r in a..b, τ j (m j * r) =
          (m j)⁻¹ * (Ψ j (m j * b) - Ψ j (m j * a)) := fun j hj => by simpa using hval j 0 hj
      have hterm : ∀ j ∈ univ.filter fun j => L j i ≠ 0, IntervalIntegrable (fun r =>
          τ j (m j * r + L j i * s) + τ j (m j * r + -(L j i * s)) - 2 * τ j (m j * r))
          volume a b := fun j hj => by
        have hj' := (mem_filter.1 hj).2
        exact ((hii j _ hj').add (hii j _ hj')).sub ((hii0 j hj').const_mul 2)
      have hI := intervalIntegral.integral_mono_on hab.le (f := fun _ => 2 * (g * s))
        intervalIntegrable_const (IntervalIntegrable.sum _ hterm) (μ := volume)
        (fun r _ => by simpa [Finset.sum_apply] using hpt r)
      simp only [Finset.sum_apply] at hI
      rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finset_sum hterm]
        at hI
      have hsum : ∑ j with L j i ≠ 0, ∫ r in a..b, (τ j (m j * r + L j i * s) +
          τ j (m j * r + -(L j i * s)) - 2 * τ j (m j * r)) = H s := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := (mem_filter.1 hj).2
        rw [intervalIntegral.integral_sub ((hii j _ hj').add (hii j _ hj'))
          ((hii0 j hj').const_mul 2), intervalIntegral.integral_add (hii j _ hj') (hii j _ hj'),
          intervalIntegral.integral_const_mul, hval j _ hj', hval j _ hj', hval0 j hj']
        simp only [A]; ring
      rw [hsum] at hI
      linarith
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hH).mono_left
      (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    have hge : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * g * (b - a) ≤ s⁻¹ • (H (0 + s) - H 0) := by
      filter_upwards [self_mem_nhdsWithin] with s hs0
      have hs0' : (0 : ℝ) < s := hs0
      rw [zero_add, hH0, sub_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hs0']
      linarith [hlow s hs0']
    have := ge_of_tendsto hslope hge
    nlinarith [mul_pos hg (sub_pos.2 hab)]
  · rintro ⟨j, hj, hpriv⟩
    refine ⟨fun b r => if b = j then g / |L j i| * |r| else 0, fun b => ?_,
      locksAll_of_step ?_⟩
    · by_cases h : b = j
      · have hc : Continuous fun r : ℝ => g / |L j i| * |r| := by fun_prop
        simpa [h] using hc.locallyIntegrable
      · simpa [h] using (continuous_const (y := (0 : ℝ))).locallyIntegrable
    · have e : ∀ x : ι → ℝ, ∑ b, (if b = j then g / |L j i| * |L.mulVec x b| else 0) =
          g * |x i| := fun x => by
        have : L.mulVec x j = L j i * x i := by
          rw [Matrix.mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i),
            sum_eq_zero fun l hl => by rw [hpriv l (ne_of_mem_erase hl), zero_mul], add_zero]
        rw [sum_ite_eq' univ j, ite_eq_left (mem_univ j), this, abs_mul]
        field_simp [abs_ne_zero.2 hj]
      rintro x l rfl
      simp only [e, drop_self, abs_zero, mul_zero, zero_add, le_refl]

end units

/-! ## Regrouping and audits -/

section regroup
variable [Fintype ι]

/-- Total bought and total sold. -/
def buys (x : ι → ℝ) : ℝ := ∑ i, max (x i) 0
def sells (x : ι → ℝ) : ℝ := ∑ i, max (-x i) 0

theorem gross_eq (x : ι → ℝ) : gross x = buys x + sells x := by
  unfold gross buys sells
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (x i) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]

theorem buys_drop (x : ι → ℝ) (i : ι) : buys (drop i x) = buys x - max (x i) 0 := by
  unfold buys
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => max (x j) 0) (mem_univ i),
    drop_self, max_self, sum_congr rfl fun j hj => by rw [drop_ne (ne_of_mem_erase hj)]]
  ring

theorem sells_drop (x : ι → ℝ) (i : ι) : sells (drop i x) = sells x - max (-x i) 0 := by
  unfold sells
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => max (-x j) 0) (mem_univ i),
    drop_self, neg_zero, max_self, sum_congr rfl fun j hj => by rw [drop_ne (ne_of_mem_erase hj)]]
  ring

theorem buys_nonneg (x : ι → ℝ) : 0 ≤ buys x := sum_nonneg fun _ _ => le_max_right _ _
theorem sells_nonneg (x : ι → ℝ) : 0 ≤ sells x := sum_nonneg fun _ _ => le_max_right _ _

/-- **prop:char_audit(i).** If firms regroup freely within one sign, the bill is a function `F` of total
bought and total sold.  With at least three strategies it locks every admissible population iff it is
a constant plus `g` per unit plus a remainder nondecreasing in each total. -/
theorem same_sign_iff (h3 : 3 ≤ Fintype.card ι) {g : ℝ} (hg : 0 ≤ g) (F : ℝ → ℝ → ℝ) :
    (LocksAll g Set.univ fun x : ι → ℝ => F (buys x) (sells x)) ↔
      ∃ R : ℝ → ℝ → ℝ, R 0 0 = 0 ∧
        (∀ b b' s, 0 ≤ b → b ≤ b' → 0 ≤ s → R b s ≤ R b' s) ∧
        (∀ b s s', 0 ≤ b → 0 ≤ s → s ≤ s' → R b s ≤ R b s') ∧
        ∀ b s, F b s = F 0 0 + g * (b + s) + R b s := by
  rw [(lock_iff_step hg _ _).1]
  constructor
  · intro h
    obtain ⟨p, q, r, hpq, hpr, hqr⟩ : ∃ p q r : ι, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
      have := Finset.two_lt_card.1 (show 2 < (univ : Finset ι).card by rw [card_univ]; omega)
      obtain ⟨p, -, q, -, r, -, h⟩ := this
      exact ⟨p, q, r, h⟩
    let v : ℝ → ℝ → ℝ → ι → ℝ := fun a b c => Pi.single p a + Pi.single q b + Pi.single r c
    have sum3 : ∀ (f : ℝ → ℝ), f 0 = 0 → ∀ a b c, ∑ i, f (v a b c i) = f a + f b + f c := by
      intro f hf a b c
      rw [← sum_subset (subset_univ {p, q, r}) fun l _ hl => ?_]
      · rw [sum_insert (by simp [hpq, hpr]), sum_pair hqr]
        simp [v, Pi.single_apply, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm, add_assoc]
      · simp only [mem_insert, mem_singleton, not_or] at hl
        simp [v, Pi.single_apply, hl.1, hl.2.1, hl.2.2, hf]
    have vp : ∀ a b c, v a b c p = a := fun a b c => by simp [v, Pi.single_apply, hpq, hpr]
    refine ⟨fun b s => F b s - F 0 0 - g * (b + s), by simp, ?_, ?_, fun b s => by ring⟩
    · intro b b' s hb hbb hs
      have h1 := h (v (b' - b) b (-s)) p (Set.mem_univ p)
      have hB : buys (v (b' - b) b (-s)) = b' := by
        unfold buys
        rw [sum3 (fun t => max t 0) (by simp)]
        simp only [max_eq_left hb, max_eq_left (sub_nonneg.2 hbb),
          max_eq_right (neg_nonpos.2 hs)]; ring
      have hS : sells (v (b' - b) b (-s)) = s := by
        unfold sells
        rw [sum3 (fun t => max (-t) 0) (by simp)]
        simp only [neg_neg, max_eq_left hs, max_eq_right (neg_nonpos.2 hb),
          max_eq_right (neg_nonpos.2 (sub_nonneg.2 hbb))]; ring
      simp only at h1
      rw [buys_drop, sells_drop, hB, hS, vp, max_eq_left (sub_nonneg.2 hbb),
        max_eq_right (neg_nonpos.2 (sub_nonneg.2 hbb)), abs_of_nonneg (sub_nonneg.2 hbb),
        sub_sub_cancel, sub_zero] at h1
      simp only; linarith
    · intro b s s' hb hs hss
      have h1 := h (v (-(s' - s)) b (-s)) p (Set.mem_univ p)
      have hB : buys (v (-(s' - s)) b (-s)) = b := by
        unfold buys
        rw [sum3 (fun t => max t 0) (by simp)]
        simp only [max_eq_left hb, max_eq_right (neg_nonpos.2 (sub_nonneg.2 hss)),
          max_eq_right (neg_nonpos.2 hs)]; ring
      have hS : sells (v (-(s' - s)) b (-s)) = s' := by
        unfold sells
        rw [sum3 (fun t => max (-t) 0) (by simp)]
        simp only [neg_neg, max_eq_left hs, max_eq_right (neg_nonpos.2 hb),
          max_eq_left (sub_nonneg.2 hss)]; ring
      simp only at h1
      rw [buys_drop, sells_drop, hB, hS, vp, neg_neg, max_eq_left (sub_nonneg.2 hss),
        max_eq_right (neg_nonpos.2 (sub_nonneg.2 hss)), abs_neg, abs_of_nonneg (sub_nonneg.2 hss),
        sub_sub_cancel, sub_zero] at h1
      simp only; linarith
  · rintro ⟨R, -, h1, h2, hF⟩ x i -
    have hb := buys_nonneg (drop i x)
    have hs := sells_nonneg (drop i x)
    have e := gross_drop x i
    rw [gross_eq, gross_eq] at e
    simp only [hF (buys x), hF (buys (drop i x))]
    have m1 : buys (drop i x) ≤ buys x := by rw [buys_drop]; linarith [le_max_right (x i) 0]
    have m2 : sells (drop i x) ≤ sells x := by rw [sells_drop]; linarith [le_max_right (-x i) 0]
    have := (h1 _ _ _ hb m1 hs).trans (h2 _ _ _ (hb.trans m1) hs m2)
    rw [e]; linarith

end regroup

section audits
variable [Fintype ι]

/-- Expected bill when `x` can be billed as `y` if `r x y`, and an audit (probability times
assessment multiple `= α`) assesses the evaded charge. -/
noncomputable def bill (r : (ι → ℝ) → (ι → ℝ) → Prop) (α : ℝ) (t : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  sInf {v | ∃ y, r x y ∧ v = t y + α * max (t x - t y) 0}

variable {r : (ι → ℝ) → (ι → ℝ) → Prop} {α : ℝ} {t : (ι → ℝ) → ℝ}

theorem bill_le (hα : 0 ≤ α) (ht : ∀ y, 0 ≤ t y) {x y : ι → ℝ} (h : r x y) :
    bill r α t x ≤ t y + α * max (t x - t y) 0 :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; have := ht z; positivity⟩ ⟨y, h, rfl⟩

theorem le_bill (hr : ∀ x, r x x) {x : ι → ℝ} {a : ℝ}
    (h : ∀ y, r x y → a ≤ t y + α * max (t x - t y) 0) : a ≤ bill r α t x :=
  le_csInf ⟨_, x, hr x, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem locks_gross {g : ℝ} : LocksAll g Set.univ fun x : ι → ℝ => g * gross x :=
  locksAll_of_step fun x i _ => by rw [gross_drop x i]; linarith

/-- **prop:char_audit(ii)**: from `α = 1` on, the charge `g * gross` is paid in full and locks. -/
theorem audit_full (hr : ∀ x, r x x) {g : ℝ} (hg : 0 ≤ g) (hα : 1 ≤ α) :
    (bill r α fun x => g * gross x) = (fun x => g * gross x) ∧
      LocksAll g Set.univ (bill r α fun x => g * gross x) := by
  have e : (bill r α fun x => g * gross x) = fun x => g * gross x := by
    ext x
    refine le_antisymm ?_ (le_bill hr fun y _ => ?_)
    · simpa using bill_le (by linarith) (fun y => mul_nonneg hg (gross_nonneg y)) (hr x)
    · nlinarith [le_max_left (g * gross x - g * gross y) 0, le_max_right (g * gross x - g * gross y) 0]
  exact ⟨e, by rw [e]; exact locks_gross⟩

/-- Least gross volume as which `x` can be billed. -/
noncomputable def hide (r : (ι → ℝ) → (ι → ℝ) → Prop) (x : ι → ℝ) : ℝ :=
  sInf {v | ∃ y, r x y ∧ v = gross y}

/-- The raised charge of prop:char_audit(iii). -/
noncomputable def raised (r : (ι → ℝ) → (ι → ℝ) → Prop) (g α : ℝ) (x : ι → ℝ) : ℝ :=
  g * (gross x - (1 - α) * hide r x) / α

/-- **prop:char_audit(iii)**: for any `0 < α < 1` the raised charge has expected bill `g * gross`, so it
locks; a firm that can hide nothing is charged `g * gross`. -/
theorem audit_partial (hr : ∀ x, r x x) (htr : ∀ x y z, r x y → r y z → r x z) {g : ℝ} (hg : 0 ≤ g)
    (h0 : 0 < α) (h1 : α < 1) :
    bill r α (raised r g α) = (fun x => g * gross x) ∧
      LocksAll g Set.univ (bill r α (raised r g α)) ∧
      ∀ x, hide r x = gross x → raised r g α x = g * gross x := by
  have bdd : ∀ x, BddBelow {v | ∃ y, r x y ∧ v = gross y} := fun x =>
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact gross_nonneg y⟩
  have hle : ∀ x y, r x y → hide r x ≤ gross y := fun x y h => csInf_le (bdd x) ⟨y, h, rfl⟩
  have hmono : ∀ x y, r x y → hide r x ≤ hide r y := fun x y h =>
    le_csInf ⟨_, y, hr y, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hle x z (htr x y z h hz))
  have hnn : ∀ x, 0 ≤ hide r x := fun x =>
    le_csInf ⟨_, x, hr x, rfl⟩ (by rintro _ ⟨z, -, rfl⟩; exact gross_nonneg z)
  have key : ∀ x, α * raised r g α x = g * (gross x - (1 - α) * hide r x) := fun x => by
    unfold raised; field_simp
  have low : ∀ y, g * hide r y ≤ raised r g α y := fun y => by
    unfold raised; rw [le_div_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left (hle y y (hr y)) hg]
  have hpos : ∀ y, 0 ≤ raised r g α y := fun y => (mul_nonneg hg (hnn y)).trans (low y)
  have e : bill r α (raised r g α) = fun x => g * gross x := by
    ext x
    refine le_antisymm ?_ (le_bill hr fun y hy => ?_)
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      -- a claim whose gross volume is within `δ` of the least one
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        (⟨_, x, hr x, rfl⟩ : {v | ∃ y, r x y ∧ v = gross y}.Nonempty)
        (show hide r x < hide r x + ε * α / (g + 1) by
          have : 0 < ε * α / (g + 1) := by positivity
          linarith)
      have hb := bill_le h0.le hpos hy
      have hy1 := hmono x y hy
      have hup : raised r g α y ≤ g * hide r x + ε := by
        unfold raised; rw [div_le_iff₀ h0]
        have h2 : (g + 1) * (gross y - hide r x) ≤ ε * α := by
          have := (sub_lt_iff_lt_add'.2 hlt).le
          rw [le_div_iff₀ (by linarith)] at this; linarith
        have h3 : 0 ≤ gross y - hide r x := by linarith [hle x y hy]
        nlinarith [mul_nonneg (mul_nonneg hg (sub_nonneg.2 h1.le)) (sub_nonneg.2 hy1)]
      have hm : raised r g α y + α * max (raised r g α x - raised r g α y) 0 ≤
          g * hide r x + ε + α * (raised r g α x - g * hide r x) := by
        rcases le_total (raised r g α x - raised r g α y) 0 with h | h
        · rw [max_eq_right h, mul_zero, add_zero]
          nlinarith [mul_nonneg h0.le (sub_nonneg.2 (low x))]
        · rw [max_eq_left h]
          nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hup)]
      have := key x
      nlinarith
    · have hy1 := (mul_le_mul_of_nonneg_left (hmono x y hy) hg).trans (low y)
      have := key x
      rcases le_total (raised r g α x - raised r g α y) 0 with h | h
      · rw [max_eq_right h, mul_zero, add_zero]
        have := low x
        nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 (low x))]
      · rw [max_eq_left h]
        nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hy1)]
  refine ⟨e, by rw [e]; exact locks_gross, fun x hx => ?_⟩
  unfold raised; rw [hx]; field_simp; ring

/-- **prop:char_audit(iv)**: without audits, if some `x ≠ 0` can be billed as `0`, nothing locks. -/
theorem audit_none (hr : ∀ x, r x x) (htr : ∀ x y z, r x y → r y z → r x z) {g : ℝ} (hg : 0 < g)
    {x : ι → ℝ} (hx : x ≠ 0) (hx0 : r x 0) (t : (ι → ℝ) → ℝ) (ht : ∀ y, 0 ≤ t y) :
    ¬LocksAll g Set.univ (bill r 0 t) := by
  intro h
  have h1 := step_ge_gross ((lock_iff_step hg.le _ _).1.1 h) x
  have h2 : bill r 0 t x ≤ bill r 0 t 0 := le_bill hr fun z hz => by
    simpa using bill_le le_rfl ht (htr x 0 z hx0 hz)
  have h3 : 0 < gross x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.2 hi⟩
  nlinarith [mul_pos hg h3]

/-- Free netting inside the firm. -/
def Netting (x y : ι → ℝ) : Prop := ∑ i, x i = ∑ i, y i

theorem abs_sum_le_gross (x : ι → ℝ) : |∑ i, x i| ≤ gross x := abs_sum_le_sum_abs _ _

/-- **prop:char_audit(v)**: one proportional rate `τ ≥ 0`, free netting, `N ≥ 2`.  The expected bill is
`τ (α gross + (1-α) |net|)`, and it locks iff `τ (2α - 1) ≥ g`. -/
theorem audit_one_rate (h2 : 2 ≤ Fintype.card ι) {g τ : ℝ} (hg : 0 ≤ g) (hτ : 0 ≤ τ) (h0 : 0 ≤ α)
    (h1 : α < 1) :
    (∀ x : ι → ℝ, bill Netting α (fun y => τ * gross y) x =
      τ * (α * gross x + (1 - α) * |∑ i, x i|)) ∧
    (LocksAll g Set.univ (bill (Netting (ι := ι)) α fun y => τ * gross y) ↔ g ≤ τ * (2 * α - 1)) := by
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  have gs : ∀ a : ℝ, gross (Pi.single p a : ι → ℝ) = |a| := fun a => by
    rw [gross, sum_eq_single p (fun l _ hl => by simp [hl]) (by simp)]; simp
  have e : ∀ x : ι → ℝ, bill Netting α (fun y => τ * gross y) x =
      τ * (α * gross x + (1 - α) * |∑ i, x i|) := by
    intro x
    have hx := mul_le_mul_of_nonneg_left (abs_sum_le_gross x) hτ
    refine le_antisymm ?_ (le_bill (r := Netting) (fun _ => rfl) fun y hy => ?_)
    · have := bill_le (r := Netting) (t := fun y => τ * gross y) h0
        (fun y => mul_nonneg hτ (gross_nonneg y))
        (show Netting x (Pi.single p (∑ i, x i)) by simp [Netting])
      simp only [gs] at this
      rw [max_eq_left (by linarith)] at this
      linarith
    · have hy1 : τ * |∑ i, x i| ≤ τ * gross y := by
        rw [show ∑ i, x i = ∑ i, y i from hy]
        exact mul_le_mul_of_nonneg_left (abs_sum_le_gross y) hτ
      rcases le_total (τ * gross x - τ * gross y) 0 with h | h
      · rw [max_eq_right h, mul_zero, add_zero]
        nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hx)]
      · rw [max_eq_left h]
        nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hy1)]
  refine ⟨e, ?_⟩
  rw [(lock_iff_step hg _ _).1]
  have sd : ∀ (x : ι → ℝ) i, ∑ l, x l = ∑ l, drop i x l + x i := fun x i => by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (drop i x) (mem_univ i), drop_self,
      sum_congr rfl fun j hj => (drop_ne (ne_of_mem_erase hj) x).symm]
    ring
  constructor
  · intro h
    have := h (Pi.single p 1 + Pi.single q (-1)) p (Set.mem_univ p)
    have hd : drop p (Pi.single p 1 + Pi.single q (-1) : ι → ℝ) = Pi.single q (-1) := by
      ext l; by_cases hl : l = p
      · subst hl; simp [drop, hpq]
      · simp [drop, hl]
    rw [e, e, gross_drop (Pi.single p 1 + Pi.single q (-1)) p, hd] at this
    have gq : gross (Pi.single q (-1) : ι → ℝ) = 1 := by
      rw [gross, sum_eq_single q (fun l _ hl => by simp [hl]) (by simp)]; simp
    simp [gq, sum_add_distrib, hpq] at this
    linarith
  · intro h x i _
    rw [e, e, gross_drop x i, sd x i]
    have ha := abs_sub_abs_le_abs_sub (∑ l, drop i x l) (∑ l, drop i x l + x i)
    rw [show ∑ l, drop i x l - (∑ l, drop i x l + x i) = -x i by ring, abs_neg] at ha
    have hc : 0 ≤ τ * (1 - α) := mul_nonneg hτ (sub_nonneg.2 h1.le)
    nlinarith [mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_right h (abs_nonneg (x i))]

/-- A finite proportional rate exists iff `α > 1/2`. -/
theorem audit_rate_exists_iff (h2 : 2 ≤ Fintype.card ι) {g : ℝ} (hg : 0 < g) (h0 : 0 ≤ α)
    (h1 : α < 1) :
    (∃ τ, 0 ≤ τ ∧ LocksAll g Set.univ (bill (Netting (ι := ι)) α fun y => τ * gross y)) ↔
      1 / 2 < α := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    have := (audit_one_rate h2 hg.le hτ h0 h1).2.1 h
    by_contra hc
    nlinarith [mul_nonneg hτ (show 0 ≤ 1 - 2 * α by linarith [not_lt.1 hc])]
  · intro h
    have hp : 0 < 2 * α - 1 := by linarith
    exact ⟨g / (2 * α - 1), by positivity,
      (audit_one_rate h2 hg.le (by positivity) h0 h1).2.2 (by rw [div_mul_cancel₀ _ hp.ne'])⟩

end audits

/-! ## Partly reversible actions: scalar strategies, some of which can only add -/

section cone
variable {κ : Type*} [Fintype ι] [Fintype κ]

/-- Positions when the strategies in `two` can buy and sell and the others can only add. -/
def Cone (two : Set ι) : Set (ι → ℝ) := {x | ∀ i, i ∉ two → 0 ≤ x i}

theorem drop_mem_cone {two : Set ι} {x : ι → ℝ} (hx : x ∈ Cone two) (i : ι) :
    drop i x ∈ Cone two := fun j hj => by
  by_cases h : j = i
  · subst h; rw [drop_self]
  · rw [drop_ne h]; exact hx j hj

/-- `U` locks every admissible population whose possible positions lie in `Cone two`. -/
def LocksOn (g : ℝ) (two : Set ι) (U : (ι → ℝ) → ℝ) : Prop :=
  ∀ (A : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (S : Finset ι), A ⊆ Cone two → Admissible g A W S →
    Locks U A W S

theorem locksOn_iff {g : ℝ} (hg : 0 ≤ g) (two : Set ι) (U : (ι → ℝ) → ℝ) :
    LocksOn g two U ↔ ∀ x ∈ Cone two, ∀ i, U (drop i x) + g * |x i| ≤ U x := by
  constructor
  · intro h x hx i
    obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| ≤ 1 ∧ σ * x i = |x i| := by
      rcases le_total 0 (x i) with h0 | h0
      · exact ⟨1, by simp, by rw [abs_of_nonneg h0, one_mul]⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos h0]; ring⟩
    have hadm : Admissible g (line i x ∩ Cone two) (fun y => g * σ * y i) {i} := fun y hy j hj => by
      obtain ⟨h1, h2⟩ := witness_admissible g hg i x σ hσ y hy.1 j hj
      exact ⟨⟨h1, drop_mem_cone hy.2 j⟩, h2⟩
    have := h _ _ {i} Set.inter_subset_right hadm x ⟨fun _ _ => rfl, hx⟩
    simp only [dropS_singleton, drop_self, mul_zero] at this
    rw [mul_assoc, hσx] at this
    linarith
  · intro h A W S hA
    induction S using Finset.induction_on with
    | empty => intro _ x _; rw [dropS_empty]
    | insert i S _ ih =>
      intro hadm x hx
      obtain ⟨hA', hW⟩ := hadm x hx i (mem_insert_self i S)
      have h1 := ih (fun y hy j hj => hadm y hy j (mem_insert_of_mem hj)) (drop i x) hA'
      have h2 := h x (hA hx) i
      rw [dropS_insert]; linarith

theorem mulVec_drop (L : Matrix κ ι ℝ) (x : ι → ℝ) (i : ι) :
    L.mulVec (drop i x) = L.mulVec x - x i • L.mulVec (Pi.single i 1) := by
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1; ext j
  by_cases h : j = i
  · subst h; simp [drop]
  · simp [drop, h]

/-- **thm:char_record, scalar strategies, all possibly dormant.**  Some finite nonnegative charge
on the record `L x`, of any shape, locks every admissible population iff (a) no nonzero possible position has the
record of `0`, and (b) the record determines the flow of every strategy that can buy and sell.  Then a
charge `v ⬝ y + c ∑ |f i ⬝ y|` does: a linear price plus the size of the identified flows. -/
theorem cone_criterion {g : ℝ} (hg : 0 < g) (L : Matrix κ ι ℝ) (two : Set ι) :
    [∃ T : (κ → ℝ) → ℝ, (∀ x ∈ Cone two, 0 ≤ T (L.mulVec x)) ∧ LocksOn g two fun x => T (L.mulVec x),
     (∀ k ∈ Cone two, L.mulVec k = 0 → k = 0) ∧ ∀ i ∈ two, Determines L i,
     ∃ (v : κ → ℝ) (f : ι → κ → ℝ), (∀ x ∈ Cone two, 0 ≤ v ⬝ᵥ L.mulVec x) ∧
       LocksOn g two fun x => v ⬝ᵥ L.mulVec x + ∑ i, |f i ⬝ᵥ L.mulVec x|].TFAE := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨T, hT, hl⟩
    rw [locksOn_iff hg.le] at hl
    refine ⟨fun k hk hk0 => ?_, fun i hi => ?_⟩
    · by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      -- the state `n k` without `i` has the record of the same state plus `k`
      have hmem : ∀ n : ℕ, (fun j => if j = i then k j else (n + 1) * k j) ∈ Cone two :=
        fun n j hj => by
          have := hk j hj
          by_cases h : j = i <;> simp only [h, if_true, if_false]
          · exact h ▸ this
          · positivity
      let s : ℕ → ι → ℝ := fun n => (n : ℝ) • drop i k
      have h1 : ∀ n : ℕ, T (L.mulVec (s (n + 1))) + g * |k i| ≤ T (L.mulVec (s n)) := by
        intro n
        have h2 := hl _ (hmem n) i
        have e1 : drop i (fun j => if j = i then k j else ((n : ℝ) + 1) * k j) = s (n + 1) := by
          ext j; by_cases h : j = i
          · subst h; simp [s, drop]
          · simp [s, drop, h]
        have e2 : (fun j => if j = i then k j else ((n : ℝ) + 1) * k j) = s n + k := by
          ext j; by_cases h : j = i
          · subst h; simp [s, drop]
          · simp [s, drop, h]; ring
        simp only [e1] at h2
        rw [e2, Matrix.mulVec_add, hk0, add_zero] at h2
        simpa [s, drop] using h2
      have h3 : ∀ n : ℕ, n * (g * |k i|) ≤ T (L.mulVec (s 0)) - T (L.mulVec (s n)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => push_cast; linarith [h1 n]
      have hp : 0 < g * |k i| := mul_pos hg (abs_pos.2 hi)
      obtain ⟨n, hn⟩ := exists_nat_gt (T (L.mulVec (s 0)) / (g * |k i|))
      rw [div_lt_iff₀ hp] at hn
      have h4 := hT (s n) fun j hj => by
        have := drop_mem_cone hk i j hj
        simp only [s, Pi.smul_apply, smul_eq_mul]; positivity
      linarith [h3 n]
    · rw [determines_iff_ker]
      intro k hk
      by_contra hki
      -- a state without `i` that can absorb `k`
      let x : ι → ℝ := drop i fun j => |k j|
      have hx0 : x i = 0 := drop_self _ _
      have m1 : x + k ∈ Cone two := fun j hj => by
        have hne : j ≠ i := fun h => hj (h ▸ hi)
        simp only [x, Pi.add_apply, drop_ne hne]; linarith [neg_abs_le (k j)]
      have m2 : x - Pi.single i (k i) ∈ Cone two := fun j hj => by
        have hne : j ≠ i := fun h => hj (h ▸ hi)
        simp [x, drop_ne hne, hne]
      have h1 := hl _ m1 i
      have h2 := hl _ m2 i
      have e1 : L.mulVec (x + k) = L.mulVec x := by rw [Matrix.mulVec_add, hk, add_zero]
      have e2 : drop i (x - Pi.single i (k i)) = x := by
        ext j; by_cases h : j = i
        · subst h; rw [drop_self, hx0]
        · rw [drop_ne h]; simp [h]
      have e3 : L.mulVec (drop i (x + k)) = L.mulVec (x - Pi.single i (k i)) := by
        have : drop i (x + k) = x - Pi.single i (k i) + k := by
          ext j; by_cases h : j = i
          · subst h; simp [drop, hx0]
          · simp [drop, h]
        rw [this, Matrix.mulVec_add, hk, add_zero]
      simp only [e1, e3] at h1
      simp only [e2] at h2
      have a1 : |(x + k) i| = |k i| := by simp [hx0]
      have a2 : |(x - Pi.single i (k i) : ι → ℝ) i| = |k i| := by simp [hx0]
      rw [a1] at h1; rw [a2] at h2
      linarith [mul_pos hg (abs_pos.2 hki)]
  tfae_have 3 → 1 := by
    rintro ⟨v, f, h0, hl⟩
    exact ⟨fun y => v ⬝ᵥ y + ∑ i, |f i ⬝ᵥ y|,
      fun x hx => add_nonneg (h0 x hx) (sum_nonneg fun _ _ => abs_nonneg _), hl⟩
  tfae_have 2 → 3 := by
    rintro ⟨ha, hb⟩
    -- rows that read off the two-sided flows
    have hf : ∀ i, ∃ f : κ → ℝ, i ∈ two → ∀ x : ι → ℝ, f ⬝ᵥ L.mulVec x = x i := fun i => by
      by_cases hi : i ∈ two
      · obtain ⟨f, hf⟩ := (determines_iff_rowspace L i).1 (hb i hi)
        exact ⟨f, fun _ x => by rw [Matrix.dotProduct_mulVec, hf]; simp⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose f hf using hf
    -- a price that is positive on every one-sided action
    obtain ⟨v, u, hu, hv⟩ : ∃ (v : κ → ℝ) (u : ℝ), 0 < u ∧
        ∀ i, i ∉ two → u ≤ v ⬝ᵥ L.mulVec (Pi.single i 1) := by
      let Δ : Set (ι → ℝ) := {x ∈ stdSimplex ℝ ι | ∀ i ∈ two, x i = 0}
      have hcl : IsClosed (⋂ i : ι, ⋂ _ : i ∈ two, {x : ι → ℝ | x i = 0}) :=
        isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      have hΔ : IsCompact Δ := by
        convert (isCompact_stdSimplex ℝ ι).inter_right hcl using 1
        ext x; simp [Δ]
      have hcv : Convex ℝ Δ := (convex_stdSimplex ℝ ι).inter fun x hx y hy a b _ _ _ i hi => by
        simp [hx i hi, hy i hi]
      have h0 : (0 : κ → ℝ) ∉ L.mulVecLin '' Δ := by
        rintro ⟨x, ⟨⟨hx0, hx1⟩, -⟩, hx⟩
        have := ha x (fun i _ => hx0 i) hx
        simp [this] at hx1
      obtain ⟨φ, u, hφ, hu⟩ := geometric_hahn_banach_point_closed (hcv.linear_image L.mulVecLin)
        (hΔ.image (LinearMap.toContinuousLinearMap L.mulVecLin).continuous).isClosed h0
      rw [map_zero] at hφ
      refine ⟨fun j => φ (Pi.single j 1), u, hφ, fun i hi => ?_⟩
      have h1 := hu _ ⟨Pi.single i 1, ⟨single_mem_stdSimplex ℝ i, fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]⟩, rfl⟩
      have h2 : ∀ y : κ → ℝ, φ y = (fun j => φ (Pi.single j 1)) ⬝ᵥ y := fun y => by
        conv_lhs => rw [← Finset.univ_sum_single y]
        rw [map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [show (Pi.single j (y j) : κ → ℝ) = y j • Pi.single j 1 by
          ext l; by_cases h : l = j <;> simp [Pi.single_apply, h], map_smul, smul_eq_mul, mul_comm]
      rw [h2] at h1
      exact h1.le
    -- remove the price from the two-sided flows
    let w : κ → ℝ := (g / u) • (v - ∑ i ∈ univ.filter (· ∈ two), (v ⬝ᵥ L.mulVec (Pi.single i 1)) • f i)
    have hw : ∀ x : ι → ℝ, w ⬝ᵥ L.mulVec x =
        ∑ i ∈ univ.filter (· ∉ two), g / u * (v ⬝ᵥ L.mulVec (Pi.single i 1)) * x i := by
      intro x
      have e1 : v ⬝ᵥ L.mulVec x = ∑ i, (v ⬝ᵥ L.mulVec (Pi.single i 1)) * x i := by
        have : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [this, Matrix.mulVec_sum, dotProduct_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      have e2 : (∑ i ∈ univ.filter (· ∈ two), (v ⬝ᵥ L.mulVec (Pi.single i 1)) • f i) ⬝ᵥ L.mulVec x =
          ∑ i ∈ univ.filter (· ∈ two), (v ⬝ᵥ L.mulVec (Pi.single i 1)) * x i := by
        rw [sum_dotProduct]
        refine sum_congr rfl fun i hi => ?_
        rw [smul_dotProduct, hf i (mem_filter.1 hi).2, smul_eq_mul]
      simp only [w]
      rw [smul_dotProduct, sub_dotProduct, e1, e2, ← sum_filter_add_sum_filter_not univ (· ∈ two),
        add_sub_cancel_left, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hpos : ∀ i, i ∉ two → g ≤ g / u * (v ⬝ᵥ L.mulVec (Pi.single i 1)) := fun i hi => by
      calc g = g / u * u := by field_simp
        _ ≤ _ := by have := hv i hi; gcongr
    refine ⟨w, fun i => if i ∈ two then g • f i else 0, fun x hx => ?_, ?_⟩
    · rw [hw]
      exact sum_nonneg fun i hi => mul_nonneg (hg.le.trans (hpos i (mem_filter.1 hi).2))
        (hx i (mem_filter.1 hi).2)
    · rw [locksOn_iff hg.le]
      have habs : ∀ x : ι → ℝ, ∑ i, |(if i ∈ two then g • f i else 0) ⬝ᵥ L.mulVec x| =
          ∑ i ∈ univ.filter (· ∈ two), g * |x i| := fun x => by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ two
        · simp only [hi, if_true]
          rw [smul_dotProduct, hf i hi, smul_eq_mul, abs_mul, abs_of_pos hg]
        · simp [hi]
      have hdiff : ∀ (s : Finset ι) (φ : ι → ℝ → ℝ), (∀ i, φ i 0 = 0) → ∀ (x : ι → ℝ) (i : ι),
          ∑ j ∈ s, φ j (x j) = ∑ j ∈ s, φ j (drop i x j) + if i ∈ s then φ i (x i) else 0 := by
        intro s φ h0 x i
        have hr : ∀ j ∈ s.erase i, φ j (drop i x j) = φ j (x j) := fun j hj => by
          rw [drop_ne (ne_of_mem_erase hj)]
        by_cases hi : i ∈ s
        · rw [← add_sum_erase s _ hi, ← add_sum_erase s (fun j => φ j (drop i x j)) hi,
            sum_congr rfl hr, drop_self, h0, if_pos hi]; ring
        · rw [if_neg hi, add_zero]
          exact sum_congr rfl fun j hj => by
            rw [drop_ne (by rintro rfl; exact hi hj)]
      intro x hx i
      simp only [hw, habs]
      rw [hdiff _ (fun i t => g / u * (v ⬝ᵥ L.mulVec (Pi.single i 1)) * t) (by simp) x i,
        hdiff _ (fun _ t => g * |t|) (by simp) x i]
      by_cases hi : i ∈ two
      · simp only [mem_filter, mem_univ, true_and, hi, not_true_eq_false, if_true, if_false]
        linarith
      · simp only [mem_filter, mem_univ, true_and, hi, not_false_eq_true, if_true, if_false]
        have := mul_le_mul_of_nonneg_right (hpos i hi) (hx i hi)
        rw [abs_of_nonneg (hx i hi)]; linarith
  tfae_finish

end cone


#print axioms lock_iff_step
#print axioms step_iff_decomp
#print axioms lock_exists_iff
#print axioms proportional_iff
#print axioms two_gains
#print axioms determines_iff_rowspace
#print axioms lockable_iff_determines
#print axioms least_single
#print axioms lockable_all_iff
#print axioms joint_gain
#print axioms cone_criterion
#print axioms small_trades
#print axioms unit_fees_lock_iff
#print axioms partition_tfae
#print axioms unit_fees_iff
#print axioms same_sign_iff
#print axioms audit_full
#print axioms audit_partial
#print axioms audit_none
#print axioms audit_one_rate
#print axioms audit_rate_exists_iff

end V77Char
