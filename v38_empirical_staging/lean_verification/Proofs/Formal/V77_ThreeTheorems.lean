import Proofs.Formal.MF_SmoothClarke
import Proofs.Formal.MF_NettingAtom
import Proofs.Formal.V77_LeastKink
import Proofs.Formal.V77_Invisibility
import Proofs.Formal.V77_AuditFloor
import Proofs.Formal.V77_BangBang
import Proofs.Formal.V77_BillingUnits
import Proofs.Formal.V77_Scaling
import Proofs.Formal.V77_ReactingAtom
import Proofs.Formal.V77_Rule
import Proofs.Formal.V77_UnitRateFull

/-!
# Theorems A, B and C of the main text, each as one statement

`theorem_A`, `theorem_B`, `theorem_C` are conjunctions of `A_i`, `A_ii`, `A_iii`; `B_i`-`B_iv`; `C_i`-`C_iii`,
one theorem for each printed clause.  The parts come from the modules imported above; the links that were
argued on paper are proved here:

* `subdiff_eq`: `∂τ(0) = {c : c x ≤ τ x for all x}` is `[τ'₋(0), τ'₊(0)]`;
* `Added.dormant`, `noFee_tape`: a strategy whose marginal profit without a fee is `≤ 0` is at zero, so every
  population has the tape of `𝒫_A`;
* `A_iii`: the coverage statement of prop:audit_floor on the fibre given by `A_i`;
* `deadband_netted`: the deadband as half-width of the subdifferential of the expected charge;
* `netted_locks_iff`: the lock condition `τ p ≥ ḡ`, used at a fixed law and at the law `u_τ` of a desk that
  reacts to the fee.

Differences from print.
* Theorem A.  The market is the recursion `V77Invisibility.path`.  "Almost surely" holds for every state.  The one-date
  signal `s` that enters the unit profit and the flow rule `sig` on histories are separate data.
  The incumbents' flow rule may change with the fee; it is the same function of the history in every
  population.  "Outcome" is any function of the tape, of the incumbents' flows and of the added flows.
* Theorem A (iii).  The dormant strategies that `𝒫_A` itself may contain enter through a number `θA ∈ [0,∞]`.
* Theorem B (ii).  Mesh `δ`, steps `δ u`, maximal span `d δ`; the printed `d ∈ {1,2}` is not needed.
* Theorem B (iii), (iv) and C (iii).  "Locks" is a nonpositive, "enters" a positive right derivative of net profit
  at zero.
* Theorem C (i).  "Locked" is: no small positive exposure pays (`V77Rule.Dorm.Locked`).  The conditions of the
  footnote are the hypotheses `hsolo`, `hR`, `hmix`, `hdorm`; "some population has two active ones" is not needed
  when the sweep is the full separate one.
* Theorem C (iii).  The conditioning strategy has unit profit at most `ḡ`, like the rest of the class.
* Theorem C (ii).  See `V77_UnitRateFull`: records have exactly `T` dates.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace V77Three

/-! ## The slopes of a convex fee at zero -/

/-- `∂τ(0)`. -/
def subdiff (τ : ℝ → ℝ) : Set ℝ := {c | ∀ x, τ 0 + c * x ≤ τ x}

theorem subdiff_eq {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) :
    subdiff τ = Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0) := by
  ext c
  simp only [subdiff, mem_ofPred_eq, h0, zero_add]
  constructor
  · intro h
    have hr := hτ.hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) (by simp)
    have hl := hτ.hasDerivWithinAt_leftDeriv_of_mem_interior (x := 0) (by simp)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hr hl
    constructor
    · refine le_of_tendsto hl ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, h0, sub_zero, sub_zero, div_le_iff_of_neg hx]; exact h x
    · refine ge_of_tendsto hr ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, h0, sub_zero, sub_zero, le_div_iff₀ hx]; exact h x
  · rintro ⟨h1, h2⟩ x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · nlinarith [V77LeastKink.left_line hτ h0 hx]
    · simp [h0]
    · nlinarith [V77LeastKink.right_line hτ h0 hx]

lemma abs_fee (r : ℝ) (hr : 0 ≤ r) : ConvexOn ℝ univ (fun x : ℝ => r * |x|) ∧ (∀ x : ℝ, 0 ≤ r * |x|) ∧
    r * |(0 : ℝ)| = 0 ∧ subdiff (fun x => r * |x|) = Icc (-r) r := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => r * |x|) := (convexOn_norm convex_univ).smul hr
  refine ⟨hc, fun x => by positivity, by simp, ?_⟩
  rw [subdiff_eq hc (by simp)]
  have h := MFSmoothClarke.thm_2_6_L1_kink r (σ := fun _ => 0) (hasDerivAt_const 0 0)
  simp only [add_zero] at h
  rw [h.1, h.2]

/-! ## Theorem A -/

section A
open MFSmoothClarke
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A strategy added to `𝒫_A`.  Under the fee `τ` (law `P`): signal `s`, profit before the fee, marginal profit
`g`, exposure `w`.  Without a fee (law `P0`): marginal profit `g0 ≤ 0` and exposure `w0`.  Both exposures
follow the entry rule.  `sig` is its flow per unit of exposure as a function of date, state and history. -/
structure Added (P0 P : Measure Ω) (τ : ℝ → ℝ) extends DormSleeve P τ where
  sig : ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ
  Pig0 : ℝ → ℝ
  g0 : ℝ
  w0 : ℝ
  hasDeriv0 : HasRightDerivZero Pig0 g0
  loss0 : g0 ≤ 0
  seek0 : ProfitSeeking (netObjective P0 Pig0 (fun _ => 0) s) w0

/-- Unit profit under `τ`, before paying the fee. -/
noncomputable def Added.unit {P0 P : Measure Ω} {τ : ℝ → ℝ} (k : Added P0 P τ) : ℝ := k.g / k.mu

/-- Without a fee the strategy does not trade. -/
theorem Added.dormant {P0 P : Measure Ω} {τ : ℝ → ℝ} (k : Added P0 P τ) : k.w0 = 0 := by
  have e : netObjective P0 k.Pig0 (fun _ => 0) k.s = k.Pig0 := by funext w; simp [netObjective]
  have h := k.seek0
  rw [e] at h
  exact (h k.g0 k.hasDeriv0).stay k.loss0

/-- The public tape: `(price, total flow)` at every date. -/
noncomputable def tape {ι : Type*} [Fintype ι] (Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (u : ι → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) (ω : Ω) (t : ℕ) : ℝ × ℝ :=
  V77Invisibility.path Φ ξ u (t + 1) ω t

/-- Flows of a population: those of `𝒫_A` and those of the added strategies at exposures `w`. -/
def flows {A J : Type*} (uA : A → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) (w : J → ℝ)
    (sig : J → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) : A ⊕ J → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ :=
  Sum.elim uA fun j t ω h => w j * sig j t ω h

lemma path_eq {A J : Type*} [Fintype A] [Fintype J] (Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ)
    (ξ : ℕ → Ω → ℝ) (uA : A → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) {w : J → ℝ} (hw : ∀ j, w j = 0)
    (sig : J → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) :
    V77Invisibility.path Φ ξ (flows uA w sig) = V77Invisibility.path Φ ξ uA := by
  funext t ω
  refine (V77Invisibility.netting_invisible (0 : Measure Ω) Φ ξ _ _ (fun t ω x => ?_) t).1 ω
  rw [Fintype.sum_sum_type]; simp [flows, hw]

variable {P0 P : Measure Ω} [IsProbabilityMeasure P0] [IsProbabilityMeasure P] {τ : ℝ → ℝ}
  {Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ} {ξ : ℕ → Ω → ℝ} {A : Type*} [Fintype A]
  {uA0 uA : A → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ} {I : Type*} {J : I → Type*} [∀ i, Fintype (J i)]

/-- Some added strategy trades only that sign and has unit profit exactly `ḡ`, for each sign. -/
def Rich (k : ∀ i, J i → Added P0 P τ) (gbar : ℝ) : Prop :=
  ∀ σ ∈ ({1, -1} : Set ℝ), ∃ i j, (∀ᵐ ω ∂P, 0 ≤ σ * (k i j).s ω) ∧ (k i j).unit = gbar

/-- Tape of population `i` without a fee. -/
noncomputable def noFee (Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (uA0 : A → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) (k : ∀ i, J i → Added P0 P τ) (i : I) : Ω → ℕ → ℝ × ℝ :=
  tape Φ ξ (flows uA0 (fun j => (k i j).w0) fun j => (k i j).sig)

omit [IsProbabilityMeasure P0] [IsProbabilityMeasure P] in
/-- **Theorem A (i).** -/
theorem A_i (k : ∀ i, J i → Added P0 P τ) (i : I) : noFee Φ ξ uA0 k i = tape Φ ξ uA0 := by
  unfold noFee tape
  rw [path_eq Φ ξ uA0 (fun j => (k i j).dormant)]

/-- Everything realized in population `i` under the fee: the tape, the flows of the strategies of `𝒫_A`, and
the total flow of the added strategies. -/
noncomputable def withFee (Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (uA : A → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) (k : ∀ i, J i → Added P0 P τ) (i : I) :
    (Ω → ℕ → ℝ × ℝ) × (A → Ω → ℕ → ℝ) × (Ω → ℕ → ℝ) :=
  let u := flows uA (fun j => (k i j).w) fun j => (k i j).sig
  (tape Φ ξ u, fun a ω t => uA a t ω (V77Invisibility.path Φ ξ u t ω),
    fun ω t => ∑ j, (k i j).w * (k i j).sig t ω (V77Invisibility.path Φ ξ u t ω))

omit [IsProbabilityMeasure P0] in
/-- **Theorem A (ii).**  If `[-ḡ,ḡ] ⊆ ∂τ(0)`, every added strategy is locked and every outcome is the same in
all populations.  If the class is rich and every added strategy is locked, the condition holds, `ḡ|x|` lies
below the fee at every `x`, and the fee is not differentiable at zero; `ḡ|x|` meets the condition itself. -/
theorem A_ii (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) {gbar : ℝ} (hg : 0 < gbar)
    (k : ∀ i, J i → Added P0 P τ) (hbd : ∀ i j, |(k i j).unit| ≤ gbar) :
    (Icc (-gbar) gbar ⊆ subdiff τ → (∀ i j, (k i j).w = 0) ∧
      ∀ {β : Type*} (O : (Ω → ℕ → ℝ × ℝ) × (A → Ω → ℕ → ℝ) × (Ω → ℕ → ℝ) → β) (i i' : I),
        O (withFee Φ ξ uA k i) = O (withFee Φ ξ uA k i')) ∧
    (Rich k gbar → (∀ i j, (k i j).w = 0) →
      Icc (-gbar) gbar ⊆ subdiff τ ∧ (∀ x, gbar * |x| ≤ τ x) ∧ ¬ DifferentiableAt ℝ τ 0) ∧
    Icc (-gbar) gbar ⊆ subdiff (fun x => gbar * |x|) := by
  refine ⟨fun hk => ?_, fun hR hl => ?_, (abs_fee gbar hg.le).2.2.2.ge⟩
  · rw [subdiff_eq hτ h0] at hk
    have hw : ∀ i j, (k i j).w = 0 := fun i j => by
      refine (thm_2_6_sufficiency hτ hnn h0 hg hk (k i j).toDormSleeve ?_).2.2
      have h1 : 0 < (k i j).mu := (k i j).mu_pos
      have h2 := hbd i j
      rwa [Added.unit, abs_div, abs_of_pos h1] at h2
    refine ⟨hw, fun O i i' => ?_⟩
    have e : ∀ i, withFee Φ ξ uA k i = (tape Φ ξ uA,
        fun a ω t => uA a t ω (V77Invisibility.path Φ ξ uA t ω), fun _ _ => 0) := fun i => by
      have hp := path_eq Φ ξ uA (hw i) fun j => (k i j).sig
      unfold withFee tape
      simp only [hp]
      simp only [hw i, zero_mul, Finset.sum_const_zero]
    rw [e i, e i']
  · have hkink := thm_2_6_necessity hτ hnn h0 hg fun σ hσ => by
      obtain ⟨i, j, h1, h2⟩ := hR σ hσ
      refine ⟨(k i j).toDormSleeve, h1, ?_, hl i j⟩
      rwa [Added.unit, div_eq_iff (show (k i j).mu ≠ 0 from (k i j).mu_pos.ne')] at h2
    refine ⟨by rwa [subdiff_eq hτ h0], V77LeastKink.least_locking_fee hτ h0 hg.le hkink, fun hd => ?_⟩
    have e1 := hd.hasDerivAt.hasDerivWithinAt (s := Ioi 0) |>.derivWithin (uniqueDiffWithinAt_Ioi 0)
    have e2 := hd.hasDerivAt.hasDerivWithinAt (s := Iio 0) |>.derivWithin (uniqueDiffWithinAt_Iio 0)
    rw [e1, e2] at hkink
    have a1 := (hkink (left_mem_Icc.2 (by linarith))).1
    have a2 := (hkink (right_mem_Icc.2 (by linarith))).2
    linarith

/-- The largest absolute unit profit under `τ` of a dormant strategy in population `i`; `θA` is that number for
the dormant strategies of `𝒫_A` itself. -/
noncomputable def largest (θA : ENNReal) (k : ∀ i, J i → Added P0 P τ) (i : I) : ENNReal :=
  θA ⊔ ⨆ j, ENNReal.ofReal |(k i j).unit|

omit [IsProbabilityMeasure P] in
/-- **Theorem A (iii).**  `U ∈ [0,∞]` is computed from the no-fee tape and covers the largest unit profit with
probability at least `1-δ` in every population.  Rich class: `U ≥ ḡ` with probability at least `1-δ`.  Unit profits
unbounded in the class: `U = ∞` with probability at least `1-δ`. -/
theorem A_iii {gbar : ℝ} (k : ∀ i, J i → Added P0 P τ) (θA : ENNReal) (hD : Measurable (tape Φ ξ uA0))
    {U : (ℕ → ℝ × ℝ) → ENNReal} (hU : Measurable U) {δ : ℝ}
    (hcov : ∀ i, 1 - δ ≤ P0.real {ω | largest θA k i ≤ U (noFee Φ ξ uA0 k i ω)}) :
    (Rich k gbar → ∀ i, 1 - δ ≤ P0.real {ω | ENNReal.ofReal gbar ≤ U (noFee Φ ξ uA0 k i ω)}) ∧
    ((∀ c : ℝ, ∃ i j, c < |(k i j).unit|) →
      ∀ i, 1 - δ ≤ P0.real {ω | U (noFee Φ ξ uA0 k i ω) = ⊤}) := by
  simp only [A_i] at hcov ⊢
  have main : ∀ i : I, 1 - δ ≤ P0.real {ω | (⨆ i, largest θA k i) ≤ U (tape Φ ξ uA0 ω)} := fun i => by
    have : Nonempty I := ⟨i⟩
    exact V77AuditFloor.audit_floor_printed (P := fun _ : I => P0) hD (fun _ => rfl) hU hcov i
  have hle : ∀ i j, ENNReal.ofReal |(k i j).unit| ≤ ⨆ i, largest θA k i := fun i j =>
    (le_trans (le_iSup (fun j => ENNReal.ofReal |(k i j).unit|) j) le_sup_right).trans
      (le_iSup (largest θA k) i)
  constructor
  · intro hR i
    obtain ⟨i', j, -, h⟩ := hR 1 (by simp)
    refine (main i).trans (measureReal_mono fun ω hω => ?_)
    refine le_trans ?_ (show (⨆ i, largest θA k i) ≤ U (tape Φ ξ uA0 ω) from hω)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hle i' j)
    rw [h]; exact le_abs_self _
  · intro hun i
    have htop : (⨆ i, largest θA k i) = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨i', j, h⟩ := hun r
      refine le_trans ?_ (hle i' j)
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.le
    have := main i
    rw [htop] at this
    simpa only [top_le_iff] using this

/-- **Theorem A.** -/
theorem theorem_A (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) {gbar : ℝ}
    (hg : 0 < gbar) (k : ∀ i, J i → Added P0 P τ) :
    -- (i) without a fee every population has the tape of `𝒫_A`
    (∀ i, noFee Φ ξ uA0 k i = tape Φ ξ uA0) ∧
    -- (ii) locked iff kinked
    ((∀ i j, |(k i j).unit| ≤ gbar) →
      (Icc (-gbar) gbar ⊆ subdiff τ → (∀ i j, (k i j).w = 0) ∧
        ∀ {β : Type} (O : (Ω → ℕ → ℝ × ℝ) × (A → Ω → ℕ → ℝ) × (Ω → ℕ → ℝ) → β) (i i' : I),
          O (withFee Φ ξ uA k i) = O (withFee Φ ξ uA k i')) ∧
      (Rich k gbar → (∀ i j, (k i j).w = 0) →
        Icc (-gbar) gbar ⊆ subdiff τ ∧ (∀ x, gbar * |x| ≤ τ x) ∧ ¬ DifferentiableAt ℝ τ 0) ∧
      Icc (-gbar) gbar ⊆ subdiff (fun x => gbar * |x|)) ∧
    -- (iii) the ceiling cannot be read from prices
    (∀ (θA : ENNReal) (U : (ℕ → ℝ × ℝ) → ENNReal) (δ : ℝ), Measurable (tape Φ ξ uA0) → Measurable U →
      (∀ i, 1 - δ ≤ P0.real {ω | largest θA k i ≤ U (noFee Φ ξ uA0 k i ω)}) →
      (Rich k gbar → ∀ i, 1 - δ ≤ P0.real {ω | ENNReal.ofReal gbar ≤ U (noFee Φ ξ uA0 k i ω)}) ∧
      ((∀ c : ℝ, ∃ i j, c < |(k i j).unit|) →
        ∀ i, 1 - δ ≤ P0.real {ω | U (noFee Φ ξ uA0 k i ω) = ⊤})) :=
  ⟨A_i k, fun hbd => ⟨fun h => ⟨((A_ii.{_, _, _, _, 0} (Φ := Φ) (ξ := ξ) (uA := uA) hτ hnn h0 hg k hbd).1 h).1,
      fun O i i' => ((A_ii (Φ := Φ) (ξ := ξ) (uA := uA) hτ hnn h0 hg k hbd).1 h).2 O i i'⟩,
      (A_ii.{_, _, _, _, 0} (Φ := Φ) (ξ := ξ) (uA := uA) hτ hnn h0 hg k hbd).2⟩,
    fun θA _ _ hD hU hcov => A_iii k θA hD hU hcov⟩

end A

/-! ## Theorem B -/

section B
open MFNettingAtom V77BangBang V77BillingUnits
open MFSmoothClarke (marginalFee)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {u0 s : Ω → ℝ}

/-- `h` is the half-width of the subdifferential of `C` at `w = 0`. -/
def Deadband (C : ℝ → ℝ) (h : ℝ) : Prop := 0 ≤ h ∧ ∃ c, subdiff C = Icc (c - h) (c + h)

lemma Deadband.unique {C : ℝ → ℝ} {h h' : ℝ} (a : Deadband C h) (b : Deadband C h') : h = h' := by
  obtain ⟨h0, c, hc⟩ := a
  obtain ⟨h0', c', hc'⟩ := b
  rw [hc, Icc_eq_Icc_iff (by linarith)] at hc'
  linarith [hc'.1, hc'.2]

/-- The deadband of the netted charge `E τ|u₀ + w s|`. -/
lemma deadband_netted (hm : Measurable u0) (hu : Integrable u0 μ) (hs : Integrable s μ) {τ : ℝ}
    (hτ : 0 < τ) : Deadband (fun w => ∫ ω, τ * |u0 ω + w * s ω| ∂μ)
      (τ * ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ) := by
  refine ⟨mul_nonneg hτ.le (integral_nonneg fun _ => abs_nonneg _), τ * center μ u0 s, ?_⟩
  rw [← atomTerm_eq hm, ← mul_sub, ← mul_add]
  ext c
  have h := netting_subdifferential hm hu hs (c / τ)
  simp only [subdiff, mem_ofPred_eq, integral_const_mul]
  have e : (∀ w, netCost μ u0 s 0 + c / τ * w ≤ netCost μ u0 s w) ↔
      ∀ w, τ * ∫ ω, |u0 ω + 0 * s ω| ∂μ + c * w ≤ τ * ∫ ω, |u0 ω + w * s ω| ∂μ := by
    refine forall_congr' fun w => ?_
    unfold netCost
    rw [← mul_le_mul_iff_right₀ hτ, mul_add]
    rw [show τ * (c / τ * w) = c * w by field_simp]
  rw [← e, h, mem_Icc, mem_Icc, le_div_iff₀ hτ, div_le_iff₀ hτ, mul_comm _ τ, mul_comm _ τ]

/-- For `s` independent of `u₀`, `E[|s| | u₀ = 0] = E|s|`. -/
lemma cond_of_indep (hm : Measurable u0) (hsm : Measurable s) (hind : IndepFun u0 s μ)
    (hp : 0 < pAtom μ u0) : ∫ ω, |s ω| ∂(μ[|{ω | u0 ω = 0}]) = ∫ ω, |s ω| ∂μ := by
  have hz : MeasurableSet {ω | u0 ω = 0} := measurableSet_zero hm
  have hI : IndepFun (fun ω => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω)) (fun ω => |s ω|) μ :=
    hind.comp (measurable_const.indicator (measurableSet_singleton 0)) measurable_norm
  have h1 := hI.integral_fun_mul_eq_mul_integral
    ((measurable_const.indicator (measurableSet_singleton 0)).comp hm).aestronglyMeasurable
    hsm.norm.aestronglyMeasurable
  have e1 : ∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω) ∂μ = pAtom μ u0 := by
    have : (fun ω => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω))
        = {ω | u0 ω = 0}.indicator (fun _ => (1 : ℝ)) := by funext ω; simp [Set.indicator]
    rw [this, integral_indicator hz]; simp [pAtom, Measure.real]
  have e2 : ∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω) * |s ω| ∂μ
      = ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ := by
    rw [← integral_indicator hz]; congr 1; funext ω; simp [Set.indicator]
  rw [e1, e2, ← atomTerm_eq hm, atomTerm] at h1
  exact mul_left_cancel₀ hp.ne' h1

/-- **Theorem B (i).** -/
theorem B_i (hm : Measurable u0) (hu : Integrable u0 μ) (hs : Integrable s μ) {τ : ℝ} (hτ : 0 < τ) :
    Deadband (fun w => ∫ ω, τ * |u0 ω + w * s ω| ∂μ) (τ * ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ) ∧
    Deadband (fun w => ∫ ω, τ * |w * s ω| ∂μ) (τ * ∫ ω, |s ω| ∂μ) ∧
    ((0 < pAtom μ u0 → ∫ ω, |s ω| ∂(μ[|{ω | u0 ω = 0}]) = ∫ ω, |s ω| ∂μ) →
      τ * ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ = pAtom μ u0 * (τ * ∫ ω, |s ω| ∂μ)) ∧
    (Measurable s → IndepFun u0 s μ → 0 < pAtom μ u0 →
      ∫ ω, |s ω| ∂(μ[|{ω | u0 ω = 0}]) = ∫ ω, |s ω| ∂μ) ∧
    (pAtom μ u0 = 0 → τ * ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ = 0) := by
  have hp0 : 0 ≤ pAtom μ u0 := ENNReal.toReal_nonneg
  refine ⟨deadband_netted hm hu hs hτ, ?_, fun h => ?_, fun hsm hi hp => cond_of_indep hm hsm hi hp,
    fun h => ?_⟩
  · have h := deadband_netted (μ := μ) (u0 := fun _ => 0) measurable_const (integrable_const 0) hs hτ
    simpa using h
  · rw [← atomTerm_eq hm, atomTerm]
    rcases hp0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [h h0]; ring
  · rw [← atomTerm_eq hm, atomTerm, h]; simp

/-- **Theorem B (i), last sentence.**  One desk that responds optimally: the share does not fall as the rate
rises, and it tends to one. -/
theorem B_i_desk {V : Ω → ℝ → ℝ} {f : Ω → ℝ} (H : V77React.Desk V f) :
    (∀ τ τ', 0 ≤ τ → τ ≤ τ' → pAtom μ (fun ω => V77React.resp (V ω) τ) ≤
      pAtom μ (fun ω => V77React.resp (V ω) τ')) ∧
    Tendsto (fun τ => pAtom μ (fun ω => V77React.resp (V ω) τ)) atTop (𝓝 1) := by
  have e : ∀ τ, 0 ≤ τ → pAtom μ (fun ω => V77React.resp (V ω) τ) = V77React.F μ V τ := fun τ hτ =>
    V77React.atom_eq H hτ
  refine ⟨fun τ τ' h h' => ?_, ?_⟩
  · rw [e τ h, e τ' (h.trans h')]; exact V77React.F_mono (μ := μ) H h'
  · refine (V77React.F_tendsto_one (μ := μ) H).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with τ hτ using (e τ hτ).symm

/-- **Theorem B (ii).**  `u₀ = δ Σ_{m<M,t<B} u_{m,t}` with i.i.d. integer steps, `X = u_{0,0} ∈ a + dℤ`; zero lies on the
lattice of `u₀` iff `d ∣ M B a`. -/
theorem B_ii {u : ℕ × ℕ → Ω → ℤ} (hm : ∀ i, Measurable (u i)) (hi : iIndepFun u μ)
    (hid : ∀ i, IdentDistrib (u i) (u (0, 0)) μ μ)
    (h3 : Integrable (fun ω => |(u (0, 0) ω : ℝ)| ^ 3) μ) (h0 : ∫ ω, (u (0, 0) ω : ℝ) ∂μ = 0)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hvar : Var[fun ω => δ * (u (0, 0) ω : ℝ); μ] = σ ^ 2)
    {d : ℕ} (hd : V77Scaling.MaxSpan μ (u (0, 0)) d) {a : ℤ} (ha : ∀ᵐ ω ∂μ, (d : ℤ) ∣ u (0, 0) ω - a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M B : ℕ, 1 ≤ M → 1 ≤ B → (d : ℤ) ∣ M * B * a → ∃ ε : ℝ, |ε| ≤ C / √(M * B) ∧
      pAtom μ (fun ω => δ * ∑ i ∈ Finset.range M ×ˢ Finset.range B, (u i ω : ℝ)) =
        d * δ / (σ * √(2 * Real.pi * M * B)) * (1 + ε) := by
  obtain ⟨C, hC, h⟩ := (V77Scaling.scaling_i hm hi hid h3 h0 hδ (by rw [hvar]; positivity) hd ha).1
  refine ⟨C, hC, fun M B hM hB hl => ?_⟩
  obtain ⟨ε, h1, h2⟩ := h M B hM hB hl
  refine ⟨ε, h1, ?_⟩
  rw [hvar, Real.sqrt_sq hσ.le, mul_comm (√_) σ] at h2
  rw [← h2]
  unfold pAtom V77Scaling.atom V77Scaling.SMB
  push_cast; rfl

/-- The lock condition is `τ p ≥ ḡ`. -/
theorem netted_locks_iff (hm : Measurable u0) (hu : Integrable u0 μ) {gbar : ℝ} {K : Set (Twin μ)}
    (hK : SpreadClass μ u0 gbar K) (τ : ℝ) :
    (∀ k ∈ K, Locked k (netFee μ u0 τ k.s)) ↔ gbar ≤ τ * pAtom μ u0 := by
  constructor
  · intro h
    obtain ⟨k, hk, hg⟩ := hK.ceiling
    rw [mul_comm]
    exact (balanced_locked_iff hm hu k (hK.balanced k hk) hg τ).1 (h k hk)
  · intro h k hk
    rw [locked_iff k (balanced_netFee_deriv hm hu k (hK.balanced k hk) τ)]
    refine (le_abs_self _).trans ((hK.bounded k hk).trans ?_)
    rw [mul_comm (pAtom μ u0)]
    exact mul_le_mul_of_nonneg_right h k.mu_pos.le

/-- **Theorem B (iii).**  `K` is the class of balanced strategies with unit profit at most `ḡ`, one of them at `ḡ`.
The last part holds for whatever flow `u₀` is in force at the rate `τ`; the strategy trades only if `P(u₀=0) < 1`. -/
theorem B_iii {gbar : ℝ} (hg : 0 < gbar) :
    (∀ u0 : Ω → ℝ, Measurable u0 → Integrable u0 μ → 0 < pAtom μ u0 → ∀ K : Set (Twin μ),
      SpreadClass μ u0 gbar K → ∀ τ, 0 ≤ τ →
        ((∀ k ∈ K, Locked k (netFee μ u0 τ k.s)) ↔ gbar / pAtom μ u0 ≤ τ)) ∧
    (∀ (V : Ω → ℝ → ℝ) (f : Ω → ℝ), V77React.Desk V f →
      (∀ τ, 0 ≤ τ → Integrable (fun ω => V77React.resp (V ω) τ) μ → ∀ K : Set (Twin μ),
        SpreadClass μ (fun ω => V77React.resp (V ω) τ) gbar K →
        ((∀ k ∈ K, Locked k (netFee μ (fun ω => V77React.resp (V ω) τ) τ k.s)) ↔
          gbar ≤ τ * pAtom μ (fun ω => V77React.resp (V ω) τ))) ∧
      ∃ τ₁, 0 < τ₁ ∧ ∀ τ, τ₁ ≤ τ → gbar ≤ τ * pAtom μ (fun ω => V77React.resp (V ω) τ)) ∧
    (∀ u0 : Ω → ℝ, Measurable u0 → Integrable u0 μ → ∀ (τ : ℝ) (k : Twin μ) (s : Ω → ℝ), Measurable s →
      Integrable s μ → IndepFun u0 s μ → ∫ ω, s ω ∂μ = 0 → k.s = {ω | u0 ω ≠ 0}.indicator s → 0 < k.g →
      ¬ Locked k (netFee μ u0 τ k.s)) := by
  refine ⟨fun u0 hm hu hp K hK τ _ => ?_, fun V f H => ⟨fun τ hτ hi K hK =>
    netted_locks_iff (H.resp_meas hτ) hi hK τ, ?_⟩, fun u0 hm hu τ k s hsm hs hind h0 hk hgk hl => ?_⟩
  · rw [netted_locks_iff hm hu hK τ, div_le_iff₀ hp]
  · obtain ⟨⟨h1, h2⟩, -⟩ := (V77React.F_dist (μ := μ) H).tauN_isLeast hg
    refine ⟨_, h1, fun τ hτ => ?_⟩
    have e : pAtom μ (fun ω => V77React.resp (V ω) τ) = V77React.F μ V τ :=
      V77React.atom_eq H (h1.le.trans hτ)
    rw [e]
    exact h2.trans ((V77React.F_dist (μ := μ) H).prod_mono h1.le hτ)
  · rw [hk, locked_iff k (conditioning_netFee_deriv hm hu hsm hs hind h0 τ)] at hl
    linarith

omit [IsProbabilityMeasure μ] in
/-- **Theorem B (iv).** -/
theorem B_iv {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) :
    -- splitting: any number of units and any report policy, fixed or chosen after the flows are seen
    (∀ s : Ω → ℝ, Integrable s μ → ∀ δ0 : ℝ, 0 < δ0 → Integrable (fun ω => τ (δ0 * s ω)) μ →
      ∀ (n : ℝ → Ω → ℕ) (θ : ℝ → Ω → ℕ → ℝ), (∀ w ω j, 0 ≤ θ w ω j) →
      (∀ w ω, ∑ j ∈ Finset.range (n w ω), θ w ω j = 1) →
      (∀ w, AEStronglyMeasurable (fun ω => ∑ j ∈ Finset.range (n w ω), τ (θ w ω j * (w * s ω))) μ) →
      HasDerivWithinAt (fun w => ∫ ω, ∑ j ∈ Finset.range (n w ω), τ (θ w ω j * (w * s ω)) ∂μ)
        (marginalFee μ τ s) (Ioi 0) 0 ∧
      HasDerivWithinAt (fun w => ∫ ω, τ (w * s ω) ∂μ) (marginalFee μ τ s) (Ioi 0) 0) ∧
    -- merging: independent atomless other flow
    (∀ u0 : Ω → ℝ, Measurable u0 → (∀ x, μ {ω | u0 ω = x} = 0) → Integrable (fun ω => τ (u0 ω)) μ →
      ∀ δ0 : ℝ, 0 < δ0 →
      (∀ s : Ω → ℝ, Measurable s → IndepFun u0 s μ → Integrable s μ → 0 < ∫ ω, |s ω| ∂μ →
        Integrable (fun ω => τ (u0 ω + δ0 * s ω)) μ → Integrable (fun ω => τ (u0 ω - δ0 * s ω)) μ →
        Integrable (fun ω => deriv τ (u0 ω)) μ ∧ HasDerivWithinAt (mergeFee μ u0 τ s)
          ((∫ ω, deriv τ (u0 ω) ∂μ) * ∫ ω, s ω ∂μ) (Ioi 0) 0) ∧
      ∀ gbar : ℝ, 0 < gbar → ∀ kp km : Twin μ,
        (∀ k ∈ ({kp, km} : Set (Twin μ)), Measurable k.s ∧ IndepFun u0 k.s μ ∧
          k.g = gbar * ∫ ω, |k.s ω| ∂μ ∧ Integrable (fun ω => τ (u0 ω + δ0 * k.s ω)) μ ∧
          Integrable (fun ω => τ (u0 ω - δ0 * k.s ω)) μ) →
        (∀ᵐ ω ∂μ, 0 ≤ kp.s ω) → (∀ᵐ ω ∂μ, km.s ω ≤ 0) →
        Awakens kp (mergeFee μ u0 τ kp.s) ∨ Awakens km (mergeFee μ u0 τ km.s)) :=
  ⟨fun _ hs _ hδ hint n θ hθ hsum hmeas => split_marginal_fee hτ h0 hs hδ hint n θ hθ hsum hmeas,
    fun _ hum hat hu _ hδ => ⟨fun _ hsm hind hs hpos hp hm =>
      merge_marginal_fee hτ hum hsm hind hs hpos (ae_differentiable_of_atomless hτ hat) hu hδ hp hm,
      fun _ hg kp km hk h1 h2 => sign_pair_awakens hτ hum hat hu hg hδ kp km hk h1 h2⟩⟩

/-- **Theorem B**: the clauses above, on one probability space. -/
theorem theorem_B : type_of% (@B_i Ω _ μ _) ∧ type_of% (@B_i_desk Ω _ μ _) ∧ type_of% (@B_ii Ω _ μ _) ∧
    type_of% (@B_iii Ω _ μ _) ∧ type_of% (@B_iv Ω _ μ) :=
  ⟨B_i, B_i_desk, B_ii, B_iii, B_iv⟩

end B

/-! ## Theorem C -/

section C
open MFNettingAtom V77BangBang V77Rule V77Unit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The sweep of Theorem C (i): each rate over `[0,∞)`, the other held at `p0` or `m0`. -/
def fullSweep (p0 m0 : ℝ) : Sweep := .separate (Ici 0) (Ici 0) p0 m0

/-- **Theorem C (i).**  `𝓛` is the class of populations with their billing units, `𝓓 L d` the strategies that the
dormant slot `d` of `L` may hold.  Richness is asked of the class as a whole, not of each population. -/
theorem C_i {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) {gbar : ℝ}
    (hg : 0 < gbar) (𝓛 : Set Layout) (𝓓 : (L : Layout) → L.I → Set (Dorm P τ gbar)) {p0 m0 : ℝ}
    (hp0 : 0 ≤ p0) (hm0 : 0 ≤ m0)
    (hsolo : ∀ L ∈ 𝓛, ∀ d, ¬ L.act d → L.Alone d → ∀ k ∈ 𝓓 L d, k.u =ᵐ[P] 0)
    (hR : (∃ L ∈ 𝓛, ∃ d, ¬ L.act d ∧ L.Alone d) →
      (∃ L ∈ 𝓛, ∃ d, ¬ L.act d ∧ L.Alone d ∧
        ∃ k ∈ 𝓓 L d, (∀ᵐ ω ∂P, 0 ≤ k.s ω) ∧ k.π = gbar * ∫ ω, |k.s ω| ∂P) ∧
      (∃ L ∈ 𝓛, ∃ d, ¬ L.act d ∧ L.Alone d ∧
        ∃ k ∈ 𝓓 L d, (∀ᵐ ω ∂P, k.s ω ≤ 0) ∧ k.π = gbar * ∫ ω, |k.s ω| ∂P))
    (hmix : ∀ L ∈ 𝓛, ∀ d, ¬ L.act d → ¬ L.Alone d →
      ∃ k ∈ 𝓓 L d, (∀ᵐ ω ∂P, k.s ω = -Real.sign (k.u ω)) ∧ 0 < k.π)
    (hdorm : ∃ L ∈ 𝓛, ∃ d, ¬ L.act d) :
    (((∀ L ∈ 𝓛, ∀ d, ¬ L.act d → ∀ k ∈ 𝓓 L d, k.Locked) ∧ Reveals 𝓛 (fullSweep p0 m0)) ↔
      (∀ L ∈ 𝓛, ∀ i j, L.act i → L.unit i = L.unit j → i = j) ∧ Icc (-gbar) gbar ⊆ subdiff τ) ∧
    ∀ r : ℝ, 0 ≤ r → (Icc (-gbar) gbar ⊆ subdiff (fun x => r * |x|) ↔ gbar ≤ r) := by
  have hV : (fullSweep p0 m0).Valid :=
    ⟨subset_rfl, subset_rfl, ordConnected_Ici, ordConnected_Ici, hp0, hm0⟩
  have hF : (fullSweep p0 m0).Full := ⟨Ioi_subset_Ici_self, Ioi_subset_Ici_self⟩
  refine ⟨?_, fun r hr => ?_⟩
  · rw [subdiff_eq hτ h0]
    constructor
    · rintro ⟨hlock, hrev⟩
      have h1 : ∀ L ∈ 𝓛, L.Sep := by
        intro L hL i j hi hij
        by_cases hj : L.act j
        · exact no_shared_active hrev hL hi hj hij
        · obtain ⟨k, hk, hs, hπ⟩ := hmix L hL j hj fun h => h i hi hij
          exact absurd (hlock L hL j hj k hk) (against_flow_not_locked hτ hnn h0 k hs hπ)
      refine ⟨h1, ?_⟩
      obtain ⟨L, hL, d, hd⟩ := hdorm
      obtain ⟨⟨L1, hL1, d1, a1, b1, kp, hkp, sp, gp⟩, ⟨L2, hL2, d2, a2, b2, km, hkm, sm, gm⟩⟩ :=
        hR ⟨L, hL, d, hd, fun i hi h => hd (h1 L hL i d hi h ▸ hi)⟩
      exact kink_of_locked hτ hnn h0 (hsolo L1 hL1 d1 a1 b1 kp hkp) (hsolo L2 hL2 d2 a2 b2 km hkm)
        sp sm gp gm (hlock L1 hL1 d1 a1 kp hkp) (hlock L2 hL2 d2 a2 km hkm)
    · rintro ⟨h1, h2⟩
      refine ⟨fun L hL d hd k hk => ?_, reveals_of hV h1 hF⟩
      have ha : L.Alone d := fun i hi h => hd (h1 L hL i d hi h ▸ hi)
      exact locked_of hτ hnn h0 hg.le h2 k (hsolo L hL d hd ha k hk)
  · rw [(abs_fee r hr).2.2.2, Icc_subset_Icc_iff (by linarith)]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩

/-- **Theorem C (ii).**  `K = K'` bounds the number of distinct memory rates in a unit, `U` is the number of
units; the bound holds whether units may be charged different rates (`False`) or not (`True`). -/
theorem C_ii {K U T : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hT : 2 * K + 1 ≤ T) {a κ σ W R m Ab : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hA : 0 < Ab) :
    (∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ common ∈ ({False, True} : Set Prop),
      Reaches K U T a κ σ W R Ab ε common (Nstar K U T a κ σ W R Ab ε common) ∧
      c * (1 / ε ^ (4 * K - 2)) ≤ Nstar K U T a κ σ W R Ab ε common ∧
      (Nstar K U T a κ σ W R Ab ε common : ℝ) ≤ C * (1 / ε ^ (4 * K - 2)) * Real.log (1 / ε) ^ 2) ∧
    (K = 1 → 4 * K - 2 = 2) := by
  refine ⟨?_, fun h => by subst h; rfl⟩
  obtain ⟨c, C, ε₀, hc, hC, hε, h⟩ := unit_rate hK hU hT ha hκ hσ hW hR0 hR1 hm hst hA
  refine ⟨c, C, ε₀, hc, hC, hε, fun ε h1 h2 common hco => ?_⟩
  obtain ⟨r1, r2, l, le, u⟩ := h ε h1 h2
  have le' : (Nstar K U T a κ σ W R Ab ε False : ℝ) ≤ Nstar K U T a κ σ W R Ab ε True := by
    exact_mod_cast le
  rcases hco with rfl | rfl
  · exact ⟨r1, l, le'.trans u⟩
  · exact ⟨r2, l.trans le', u⟩

/-- **Theorem C (iii).**  First: an audit that assesses `m` times the fee evaded deters merging iff `q ≥ 1/m`
(whenever some fee is evaded).  Then the least loss, the comparison, and the conditioning strategy. -/
theorem C_iii {u0 : Ω → ℝ} (hm : Measurable u0) (hu : Integrable u0 P) {gbar m α c : ℝ}
    {K : Set (Twin P)} (hK : SpreadClass P u0 gbar K) (hm1 : 1 < m) (hg : 0 < gbar) (hα : 0 < α)
    (hc : 0 < c) (hp : 0 < pAtom P u0) :
    (∀ s : Ω → ℝ, Integrable s P → ∀ τ, 0 ≤ τ → ∀ q w, netFee P u0 τ s w < grossFee P τ s w →
      (grossFee P τ s w ≤ netFee P u0 τ s w + q * m * (grossFee P τ s w - netFee P u0 τ s w) ↔
        1 / m ≤ q)) ∧
    Certifies P u0 K m gbar (1 / m) ∧ Certifies P u0 K m (gbar / pAtom P u0) 0 ∧
    (∀ τ q, Certifies P u0 K m τ q →
      min (loss α c gbar (1 / m)) (loss α c (gbar / pAtom P u0) 0) ≤ loss α c τ q) ∧
    (loss α c gbar (1 / m) < loss α c (gbar / pAtom P u0) 0 ↔
      c / m < α * gbar ^ 2 / 2 * (1 / pAtom P u0 ^ 2 - 1)) ∧
    ∀ k : Twin P, k.Bounded gbar → 0 < k.g → ∀ s : Ω → ℝ, Measurable s → Integrable s P →
      IndepFun u0 s P → ∫ ω, s ω ∂P = 0 → k.s = {ω | u0 ω ≠ 0}.indicator s →
      Locked k (policyFee P u0 gbar (1 / m) k.s) ∧
        ¬ Locked k (policyFee P u0 (gbar / pAtom P u0) 0 k.s) := by
  have hm0 : 0 < m := by linarith
  have hmi : 1 / m ≠ 0 := by positivity
  obtain ⟨h1, h2, h3, h4, h5⟩ := bang_bang_i hm hu hK hm1 hg hα hc hp
  refine ⟨fun s hs τ hτ q w hlt => ⟨fun h => ?_, (complies_every_twin hu hs hτ hm0 w).1⟩, h1, h3,
    fun τ q h => ?_, ?_, fun k hb hkg s hsm hs hind h0 hks => ⟨?_, fun hl => ?_⟩⟩
  · by_contra hq
    exact absurd h (not_le.2 ((complies_every_twin hu hs hτ hm0 w).2 (not_le.1 hq) hlt))
  · rw [h2, h4]; exact (h5 τ q h).1
  · rw [h2, h4, bang_bang_ii_threshold,
      show α * gbar ^ 2 / 2 = 1 / 2 * α * gbar ^ 2 by ring, one_div (pAtom P u0 ^ 2)]
  · rw [policyFee, ite_eq_right hmi]; exact gross_locks_all le_rfl k hb
  · rw [policyFee, ite_eq_left rfl, hks,
      locked_iff k (conditioning_netFee_deriv hm hu hsm hs hind h0 _)] at hl
    linarith

/-- **Theorem C**: the clauses above. -/
theorem theorem_C : type_of% (@C_i Ω _ P _) ∧ type_of% @C_ii ∧ type_of% (@C_iii Ω _ P _) :=
  ⟨C_i, C_ii, C_iii⟩

end C

end V77Three

#print axioms V77Three.theorem_A
#print axioms V77Three.theorem_B
#print axioms V77Three.theorem_C
