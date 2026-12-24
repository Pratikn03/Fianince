import Mathlib
import Proofs.Formal.V77_CharacterizationGeneral
import Proofs.Formal.V77_Characterization

/-!
# Deterministic gaps in the characterization subsection

Covers the remaining deterministic gaps noted at the end of the Online Supplement subsection
"Which records allow a lock":

* **S-prop:char_exact (ii)** (general cones):
  `BillingGen`, `BillingGen.eff`, `BillingGen.Tri`, `BillingGen.Chain`, `BillingGen.M`,
  `BillingGen.bdd`, `BillingGen.eff_le`, `BillingGen.le_eff`, `BillingGen.eff_nonneg`,
  `BillingGen.eff_relabel`, `BillingGen.chain_le`, `lock_exists_iff_gen`.
* **S-prop:char_exact (iii)** (general cones):
  `gross`, `gross_drop`, `gross_nonneg`, `gross_zero`, `step_ge_gross_gen`,
  `proportional_iff_gen`.
* **S-prop:char_signed (i)** (case `kᵀ Q k = 0`):
  `joint_gain_zero`.
* **S-prop:char_signed (ii)** (last sentence: one of two price-taking strategies with unit profits
  `±g` gains from a small trade, for a.e. flow of the others):
  `small_trades_gain`.

Not covered here:
* **S-thm:base_deficiency**: Le Cam deficiency between Gaussian billing-base experiments with
  Markov kernels and `(log n / n)^{D/2}` rates is outside the scope of this file.

Differences from print.
* In `S-prop:char_exact` (ii)–(iii), as in `V77_Characterization.lean`, `B.can x y` encodes
  `c(x, y) < ∞` with a real-valued `B.c x y ≥ 0`; `B.M` is an `ℝ`-valued `sSup`, used under
  `BddAbove`.
* In `lock_exists_iff_gen`, `t` is assumed nonnegative everywhere (not only on `Pos C`), and
  boundedness of chains is quantified over all `z : ∀ i, E i` so that `B.eff (B.M) = B.M` holds
  everywhere without an extra closedness assumption on `B.can` with respect to `Pos C`.
* In `proportional_iff_gen`, `D = Set.univ` and `y` in `B.eff` ranges over all of `∀ i, E i`,
  matching `V77Char.proportional_iff`.
* In `joint_gain_zero`, `F` holds the records at which `T` is finite, `v` is given by `IsLUB`,
  and instead of `sup_x = +∞` the conclusion states that for every `a : ℝ` some position with
  record in `F` strictly beats `a`.
* In `small_trades_gain`, flows of the others live on `{l // l ≠ i}` with Lebesgue measure,
  matching `V77Char.small_trades`.
-/

set_option linter.unusedSectionVars false

open Finset Set MeasureTheory

namespace V77CharGaps

/-! ## S-prop:char_exact (ii)–(iii): general cones -/

section general_billing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Gross volume on a product of normed spaces. -/
def gross (x : ∀ i, E i) : ℝ := ∑ i, ‖x i‖

lemma gross_drop (x : ∀ i, E i) (i : ι) :
    gross x = gross (V77CharGen.drop i x) + ‖x i‖ := by
  unfold gross
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase univ (fun j => ‖V77CharGen.drop i x j‖) (mem_univ i)]
  rw [V77CharGen.drop_self, norm_zero, zero_add, add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [V77CharGen.drop_ne (ne_of_mem_erase hj)]

lemma gross_nonneg (x : ∀ i, E i) : 0 ≤ gross x := sum_nonneg fun _ _ => norm_nonneg _

lemma gross_zero : gross (0 : ∀ i, E i) = 0 := by simp [gross]

/-- Removing all strategies on a cone: a step function dominates `U 0 + g * gross x`. -/
lemma step_ge_gross_gen {C : ∀ i, PointedCone ℝ (E i)} {g : ℝ}
    {U : (∀ i, E i) → ℝ} (h : V77CharGen.Step C g Set.univ U)
    {x : ∀ i, E i} (hx : x ∈ V77CharGen.Pos C) :
    U 0 + g * gross x ≤ U x := by
  have pos_dropS : ∀ S : Finset ι, V77CharGen.dropS S x ∈ V77CharGen.Pos C := fun S j => by
    unfold V77CharGen.dropS
    by_cases hj : j ∈ S
    · simp [hj, (C j).zero_mem]
    · simp [hj, hx j]
  have key : ∀ S : Finset ι, U (V77CharGen.dropS S x) + g * ∑ i ∈ S, ‖x i‖ ≤ U x := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [V77CharGen.dropS_empty]; simp
    | insert i S hi ih =>
      have h1 := h (V77CharGen.dropS S x) (pos_dropS S) i (Set.mem_univ i)
      have h2 : V77CharGen.drop i (V77CharGen.dropS S x) = V77CharGen.dropS (insert i S) x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [V77CharGen.dropS, V77CharGen.drop]
        · simp [V77CharGen.dropS, V77CharGen.drop, hj]
      have h3 : V77CharGen.dropS S x i = x i := by simp [V77CharGen.dropS, hi]
      rw [h2, h3] at h1
      rw [sum_insert hi]; linarith
  have := key univ
  have h0 : V77CharGen.dropS univ x = 0 := by funext j; simp [V77CharGen.dropS]
  rwa [h0] at this

/-- What can be passed off as what (`can`), and at what extra cost (`c`), on `∀ i, E i`. -/
structure BillingGen (E : ι → Type*) where
  can : (∀ i, E i) → (∀ i, E i) → Prop
  c : (∀ i, E i) → (∀ i, E i) → ℝ
  nonneg : ∀ x y, 0 ≤ c x y
  refl : ∀ x, can x x
  zero : ∀ x, c x x = 0

/-- The effective charge `inf_y {t y + c x y}`. -/
noncomputable def BillingGen.eff (B : BillingGen E) (t : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : ℝ :=
  sInf {r | ∃ y, B.can x y ∧ r = t y + B.c x y}

/-- Triangle inequality for billing relabeling. -/
def BillingGen.Tri (B : BillingGen E) : Prop :=
  ∀ x y z, B.can x y → B.can y z → B.can x z ∧ B.c x z ≤ B.c x y + B.c y z

section eff

variable (B : BillingGen E) {t : (∀ i, E i) → ℝ}

lemma BillingGen.bdd (ht : ∀ y, 0 ≤ t y) (x : ∀ i, E i) :
    BddBelow {r | ∃ y, B.can x y ∧ r = t y + B.c x y} :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact add_nonneg (ht y) (B.nonneg x y)⟩

lemma BillingGen.eff_le (ht : ∀ y, 0 ≤ t y) {x y : ∀ i, E i} (h : B.can x y) :
    B.eff t x ≤ t y + B.c x y := csInf_le (B.bdd ht x) ⟨y, h, rfl⟩

lemma BillingGen.le_eff {x : ∀ i, E i} {a : ℝ}
    (h : ∀ y, B.can x y → a ≤ t y + B.c x y) :
    a ≤ B.eff t x :=
  le_csInf ⟨_, x, B.refl x, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

lemma BillingGen.eff_nonneg (ht : ∀ y, 0 ≤ t y) (x : ∀ i, E i) : 0 ≤ B.eff t x :=
  B.le_eff fun y _ => add_nonneg (ht y) (B.nonneg x y)

lemma BillingGen.eff_relabel (hB : B.Tri) (ht : ∀ y, 0 ≤ t y) {x y : ∀ i, E i}
    (h : B.can x y) :
    B.eff t x ≤ B.eff t y + B.c x y := by
  rw [← sub_le_iff_le_add]
  refine B.le_eff fun z hz => ?_
  obtain ⟨h1, h2⟩ := hB x y z h hz
  linarith [B.eff_le ht h1]

/-- Finite chains "relabel `x ∈ Pos C` as `z`, remove strategy `i ∈ D`, repeat" from `z`. -/
inductive BillingGen.Chain (C : ∀ i, PointedCone ℝ (E i)) (g : ℝ) (D : Set ι) :
    (∀ i, E i) → ℝ → Prop
  | nil (z) : BillingGen.Chain C g D z 0
  | cons (z x : ∀ i, E i) (i : ι) (r : ℝ) (hxC : x ∈ V77CharGen.Pos C) (hi : i ∈ D)
      (h : B.can x z) (hr : BillingGen.Chain C g D (V77CharGen.drop i x) r) :
      BillingGen.Chain C g D z (g * ‖x i‖ - B.c x z + r)

/-- `M z`: supremum over finite chains starting at `z`. -/
noncomputable def BillingGen.M (C : ∀ i, PointedCone ℝ (E i)) (g : ℝ) (D : Set ι)
    (z : ∀ i, E i) : ℝ :=
  sSup {r | B.Chain C g D z r}

lemma BillingGen.chain_le {C : ∀ i, PointedCone ℝ (E i)} {g : ℝ} {D : Set ι}
    (hB : B.Tri) (ht : ∀ y, 0 ≤ t y) (h : V77CharGen.Step C g D (B.eff t))
    {z : ∀ i, E i} {r : ℝ} (hr : B.Chain C g D z r) : r ≤ B.eff t z := by
  induction hr with
  | nil z => exact B.eff_nonneg ht z
  | cons z x i r hxC hi hx _ ih => linarith [B.eff_relabel hB ht hx, h x hxC i hi]

/-- **S-prop:char_exact(ii), general cones.** A finite nonnegative locking charge exists iff
all finite chains are bounded above; then `M` is one, equals its own effective charge, and every
nonnegative locking charge has effective charge at least `M`. -/
theorem lock_exists_iff_gen {C : ∀ i, PointedCone ℝ (E i)} (g : ℝ) (D : Set ι) (hB : B.Tri) :
    ((∃ t : (∀ i, E i) → ℝ, (∀ y, 0 ≤ t y) ∧ V77CharGen.LocksAll C g D (B.eff t)) ↔
      ∀ z, BddAbove {r | B.Chain C g D z r}) ∧
    ((∀ z, BddAbove {r | B.Chain C g D z r}) →
      (∀ y, 0 ≤ B.M C g D y) ∧ B.eff (B.M C g D) = B.M C g D ∧
      V77CharGen.LocksAll C g D (B.eff (B.M C g D)) ∧
      ∀ t : (∀ i, E i) → ℝ, (∀ y, 0 ≤ t y) → V77CharGen.LocksAll C g D (B.eff t) →
        ∀ z, B.M C g D z ≤ B.eff t z) := by
  have main : (∀ z, BddAbove {r | B.Chain C g D z r}) →
      (∀ y, 0 ≤ B.M C g D y) ∧ B.eff (B.M C g D) = B.M C g D ∧
      V77CharGen.LocksAll C g D (B.eff (B.M C g D)) ∧
      ∀ t : (∀ i, E i) → ℝ, (∀ y, 0 ≤ t y) → V77CharGen.LocksAll C g D (B.eff t) →
        ∀ z, B.M C g D z ≤ B.eff t z := by
    intro hb
    have h0 : ∀ y, 0 ≤ B.M C g D y := fun y => le_csSup (hb y) (.nil y)
    have hrel : ∀ x y, B.can x y → B.M C g D x ≤ B.M C g D y + B.c x y := by
      intro y z hyz
      refine csSup_le ⟨0, .nil y⟩ fun r hr => ?_
      cases hr with
      | nil => exact add_nonneg (h0 z) (B.nonneg _ _)
      | cons _ x i r hxC hi hx hr =>
        obtain ⟨h1, h2⟩ := hB x y z hx hyz
        have : _ ≤ B.M C g D z := le_csSup (hb z) (.cons z x i r hxC hi h1 hr)
        linarith
    have heq : B.eff (B.M C g D) = B.M C g D := by
      ext x
      refine le_antisymm ?_ (B.le_eff fun y hy => hrel x y hy)
      simpa [B.zero] using B.eff_le h0 (B.refl x)
    refine ⟨h0, heq, ?_, fun t ht hl z => ?_⟩
    · rw [heq]
      refine (V77CharGen.lock_iff_step g D _).2 fun x hxC i hi => ?_
      rw [← le_sub_iff_add_le]
      refine csSup_le ⟨0, .nil _⟩ fun r hr => ?_
      have : _ ≤ B.M C g D x := le_csSup (hb x) (.cons x x i r hxC hi (B.refl x) hr)
      rw [B.zero] at this; linarith
    · exact csSup_le ⟨0, .nil z⟩ fun r hr => B.chain_le hB ht ((V77CharGen.lock_iff_step g D _).1 hl) hr
  refine ⟨⟨?_, fun hb => ⟨_, (main hb).1, (main hb).2.2.1⟩⟩, main⟩
  rintro ⟨t, ht, hl⟩ z
  exact ⟨B.eff t z, fun r hr => B.chain_le hB ht ((V77CharGen.lock_iff_step g D _).1 hl) hr⟩

/-- **S-prop:char_exact(iii), general cones.** The proportional charge on gross volume locks
every admissible population iff hiding costs at least `g` per unit hidden; it is then paid in
full on `Pos C`, and no nonnegative locking charge bills less on `Pos C`. -/
theorem proportional_iff_gen {C : ∀ i, PointedCone ℝ (E i)} {g : ℝ} (hg : 0 ≤ g) :
    (V77CharGen.LocksAll C g Set.univ (B.eff fun y => g * gross y) ↔
      ∀ x ∈ V77CharGen.Pos C, ∀ y, B.can x y → g * (gross x - gross y) ≤ B.c x y) ∧
    ((∀ x ∈ V77CharGen.Pos C, ∀ y, B.can x y → g * (gross x - gross y) ≤ B.c x y) →
      ∀ x ∈ V77CharGen.Pos C, B.eff (fun y => g * gross y) x = g * gross x) ∧
    (∀ t : (∀ i, E i) → ℝ, (∀ y, 0 ≤ t y) → V77CharGen.LocksAll C g Set.univ (B.eff t) →
      ∀ x ∈ V77CharGen.Pos C, g * gross x ≤ B.eff t x) := by
  have h0 : ∀ y : ∀ i, E i, 0 ≤ g * gross y := fun y => mul_nonneg hg (gross_nonneg y)
  have hfull : (∀ x ∈ V77CharGen.Pos C, ∀ y, B.can x y → g * (gross x - gross y) ≤ B.c x y) →
      ∀ x ∈ V77CharGen.Pos C, B.eff (fun y => g * gross y) x = g * gross x := by
    intro h x hx
    refine le_antisymm ?_ (B.le_eff fun y hy => by linarith [h x hx y hy])
    simpa [B.zero] using B.eff_le h0 (B.refl x)
  have hmin : ∀ t : (∀ i, E i) → ℝ, (∀ y, 0 ≤ t y) → V77CharGen.LocksAll C g Set.univ (B.eff t) →
      ∀ x ∈ V77CharGen.Pos C, g * gross x ≤ B.eff t x := fun t ht hl x hx => by
    linarith [step_ge_gross_gen ((V77CharGen.lock_iff_step g _ _).1 hl) hx, B.eff_nonneg ht 0]
  refine ⟨⟨fun hl x hx y hy => ?_, fun h => ?_⟩, hfull, hmin⟩
  · linarith [hmin _ h0 hl x hx, B.eff_le h0 hy]
  · refine (V77CharGen.lock_iff_step g _ _).2 fun x hx i _ => ?_
    rw [hfull h x hx, hfull h (V77CharGen.drop i x) (V77CharGen.pos_drop hx i), gross_drop x i]
    linarith

end eff

end general_billing

/-! ## S-prop:char_signed (i): the case `kᵀ Q k = 0` -/

section signed_zero

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **S-prop:char_signed(i), case `kᵀ Q k = 0`.** Companion to `V77Char.joint_gain`:
when `k ∈ ker L` has `k i ≠ 0` and `k ⬝ᵥ Q.mulVec k = 0`, for at least one `γ ∈ {g, -g}`
the payoff `W x + γ * x i - T (L x)` is unbounded above over positions with record in `F`. -/
theorem joint_gain_zero (L : Matrix κ ι ℝ) (F : Set (κ → ℝ)) (T : (κ → ℝ) → ℝ)
    (W : (ι → ℝ) → ℝ) (G : (ι → ℝ) → (ι → ℝ) → ℝ) (Q : Matrix ι ι ℝ)
    (hG : ∀ x (s : ℝ) h, G x (s • h) = s * G x h)
    (hW : ∀ x h, W x + G x h - h ⬝ᵥ Q.mulVec h / 2 ≤ W (x + h))
    {g v : ℝ} (hg : 0 < g) (i : ι)
    (hv : IsLUB {r | ∃ x : ι → ℝ, x i = 0 ∧ L.mulVec x ∈ F ∧ r = W x - T (L.mulVec x)} v)
    (k : ι → ℝ) (hk : L.mulVec k = 0) (hki : k i ≠ 0) (hq : k ⬝ᵥ Q.mulVec k = 0) :
    ∃ γ ∈ ({g, -g} : Set ℝ), ∀ a : ℝ,
      ∃ x : ι → ℝ, L.mulVec x ∈ F ∧ a < W x + γ * x i - T (L.mulVec x) := by
  have one : ∀ a : ℝ, ∃ γ ∈ ({g, -g} : Set ℝ), ∃ x : ι → ℝ, L.mulVec x ∈ F ∧
      a < W x + γ * x i - T (L.mulVec x) := by
    intro a
    obtain ⟨_, ⟨x, hx0, hxF, rfl⟩, hx, -⟩ := hv.exists_between (show v - 1 < v by linarith)
    set s : ℝ := max 1 ((a - v + 2) / (g * |k i|))
    have hs : 0 < s := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hgain_pos : 0 < g * |k i| := mul_pos hg (abs_pos.2 hki)
    have hsg : a - v + 1 < s * (g * |k i|) := by
      have h1 : (a - v + 2) / (g * |k i|) ≤ s := le_max_right _ _
      have h2 := (div_le_iff₀ hgain_pos).1 h1
      linarith
    have move : ∀ (r γ : ℝ), 0 ≤ r * G x k → γ * (r * k i) = s * (g * |k i|) →
        ∃ y : ι → ℝ, L.mulVec y ∈ F ∧ a < W y + γ * y i - T (L.mulVec y) := by
      intro r γ h1 h2
      have hL : L.mulVec (x + r • k) = L.mulVec x := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hk, smul_zero, add_zero]
      refine ⟨x + r • k, by rwa [hL], ?_⟩
      have h3 := hW x (r • k)
      rw [hG, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hq, mul_zero, mul_zero, zero_div, sub_zero] at h3
      rw [hL]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, zero_add]
      linarith
    -- Pick sign of `r` so `r * G x k ≥ 0`, then sign of `γ` so `γ * (r * k i) = s * g * |k i|`.
    rcases le_total 0 (G x k) with hGx | hGx
    · rcases le_total 0 (k i) with hk0 | hk0
      · refine ⟨g, by simp, move s g (mul_nonneg hs.le hGx) ?_⟩
        rw [abs_of_nonneg hk0]; ring
      · refine ⟨-g, by simp, move s (-g) (mul_nonneg hs.le hGx) ?_⟩
        rw [abs_of_nonpos hk0]; ring
    · rcases le_total 0 (k i) with hk0 | hk0
      · refine ⟨-g, by simp, move (-s) (-g) (by nlinarith) ?_⟩
        rw [abs_of_nonneg hk0]; ring
      · refine ⟨g, by simp, move (-s) g (by nlinarith) ?_⟩
        rw [abs_of_nonpos hk0]; ring
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, h1⟩ := hcon g (by simp)
  obtain ⟨a2, h2⟩ := hcon (-g) (by simp)
  obtain ⟨γ, hγ, x, hxF, hx⟩ := one (max a1 a2)
  rcases hγ with rfl | hγ
  · linarith [h1 x hxF, le_max_left a1 a2]
  · rw [Set.mem_singleton_iff.1 hγ] at hx
    linarith [h2 x hxF, le_max_right a1 a2]

end signed_zero

/-! ## S-prop:char_signed (ii): last sentence -/

section small_gain

open Filter Topology

/-- **S-prop:char_signed(ii), last sentence.** If `L` does not determine `x i` and `T` is
locally Lipschitz, then for almost every flow of the others, one of two price-taking strategies
with unit profits `g` and `-g` strictly gains from every sufficiently small trade in its
profitable direction. -/
theorem small_trades_gain {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (L : Matrix κ ι ℝ) {T : (κ → ℝ) → ℝ} (hT : LocallyLipschitz T)
    (i : ι) (hi : ¬V77Char.Determines L i) {g : ℝ} (hg : 0 < g) :
    ∀ᵐ y : {l // l ≠ i} → ℝ, ∃ γ ∈ ({g, -g} : Set ℝ), ∃ σ ∈ ({1, -1} : Set ℝ),
      ∃ δ > 0, ∀ s, 0 < s → s < δ →
        T (L.mulVec (V77Char.join i y (σ * s))) - T (L.mulVec (V77Char.join i y 0)) <
          γ * (σ * s) := by
  filter_upwards [V77Char.small_trades L hT i hi] with y ⟨d, hd⟩
  set f : ℝ → ℝ := fun s => T (L.mulVec (V77Char.join i y s))
  have hslope : Tendsto (fun s => s⁻¹ * (f s - f 0)) (𝓝[≠] 0) (𝓝 d) := by
    simpa [f, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hd
  by_cases hd0 : d ≤ 0
  · refine ⟨g, by simp, 1, by simp, ?_⟩
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (f s - f 0) < g :=
      (hslope.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')).eventually
        (gt_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hlt
    refine ⟨δ, hδ, fun s hs0 hsδ => ?_⟩
    have h1 : s⁻¹ * (f s - f 0) < g :=
      hball ⟨by simpa [Real.dist_eq, abs_of_pos hs0] using hsδ, hs0⟩
    rw [inv_mul_eq_div, div_lt_iff₀ hs0] at h1
    simpa [f] using h1
  · push Not at hd0
    refine ⟨-g, by simp, -1, by simp, ?_⟩
    have hgt : ∀ᶠ s in 𝓝[<] (0 : ℝ), -g < s⁻¹ * (f s - f 0) :=
      (hslope.mono_left (nhdsWithin_mono 0 fun x (hx : x < 0) => hx.ne)).eventually
        (lt_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hgt
    refine ⟨δ, hδ, fun s hs0 hsδ => ?_⟩
    have h1 : -g < (-s)⁻¹ * (f (-s) - f 0) :=
      hball ⟨by simpa [Real.dist_eq, abs_of_pos hs0] using hsδ, show -s < 0 by linarith⟩
    rw [inv_mul_eq_div, lt_div_iff_of_neg (show -s < 0 by linarith)] at h1
    simpa [f] using h1

end small_gain

end V77CharGaps

#print axioms V77CharGaps.lock_exists_iff_gen
#print axioms V77CharGaps.proportional_iff_gen
#print axioms V77CharGaps.joint_gain_zero
#print axioms V77CharGaps.small_trades_gain
