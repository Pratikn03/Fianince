import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Lattice

/-!
# Paper 1, revision 95e, part 3: the disclosure game with many classes and general primitives (Theorem T4.4)

Classes are the elements of a finite type `ι`. The supervisor posts a retention `x j ∈ [0, 1]` for every label. A unit
of activity of class `j` may be routed through one label `k` of a nonempty finite set `E j`, in a share `z ∈ [0, 1]`,
at cost `c j k · C(z)`. Revisions 3 and 5 hold the inequalities for one class; here the whole game is stated.

* `IsReply`: the pair `(k, z)` is a best response of class `j`; `exists_reply`, `exists_selection`: one exists.
* `IsSelection ρ`: `ρ x` picks one best response of every class at every policy `x`. All results hold for every
  selection.
* `valueTags`: the supremum of welfare over policies, given a selection. This is `W_C(c)`.
* `GeneralPrimitives`: the printed assumptions on payoffs, the cost function and welfare, and nothing else.
* `appendix_T4_4_i` to `appendix_T4_4_iv`: the four parts. `stability_externality`: the printed example of `U`.

Covered: deterministic policies, and routing through one label per class (as printed).
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

/-! ### The game -/

/-- The label policies `[0, 1]^K`. -/
def Cube (ι : Type*) : Set (ι → ℝ) := {x | ∀ j, x j ∈ Icc (0:ℝ) 1}

/-- Effective retention of class `j` when it routes the share `r.2` through label `r.1`. -/
def eff (x : ι → ℝ) (j : ι) (r : ι × ℝ) : ℝ := x j+r.2*(x r.1-x j)

/-- `r = (k, z)` is a best response of class `j` at the policy `x`. -/
def IsReply (π C : ℝ → ℝ) (E : Finset ι) (c : ι → ℝ) (x : ι → ℝ) (j : ι) (r : ι × ℝ) : Prop :=
  r.1 ∈ E ∧ r.2 ∈ Icc (0:ℝ) 1 ∧
    ∀ k ∈ E, ∀ z ∈ Icc (0:ℝ) 1, π (eff x j (k, z))-c k*C z ≤ π (eff x j r)-c r.1*C r.2

/-- A fixed selection among private best responses. -/
def IsSelection (π : ι → ℝ → ℝ) (C : ℝ → ℝ) (E : ι → Finset ι) (c : ι → ι → ℝ) (ρ : (ι → ℝ) → ι → ι × ℝ) : Prop :=
  ∀ x ∈ Cube ι, ∀ j, IsReply (π j) C (E j) (c j) x j (ρ x j)

/-- Social welfare `U(e) - ∑ χ_j cost_j` at the policy `x` when classes respond by `ρ`. -/
noncomputable def netWelfare (U : (ι → ℝ) → ℝ) (χ : ι → ℝ) (C : ℝ → ℝ) (c : ι → ι → ℝ) (ρ : (ι → ℝ) → ι → ι × ℝ)
    (x : ι → ℝ) : ℝ := U (fun j => eff x j (ρ x j))-∑ j, χ j*(c j (ρ x j).1*C (ρ x j).2)

/-- `W_C(c)`: the supremum of welfare under class tags. -/
noncomputable def valueTags (U : (ι → ℝ) → ℝ) (χ : ι → ℝ) (C : ℝ → ℝ) (c : ι → ι → ℝ)
    (ρ : (ι → ℝ) → ι → ι × ℝ) : ℝ := sSup (netWelfare U χ C c ρ '' Cube ι)

/-- `W_N`: the best uniform retention. -/
noncomputable def valueUniform (U : (ι → ℝ) → ℝ) : ℝ := sSup ((fun θ : ℝ => U fun _ => θ) '' Icc 0 1)

/-- `W_A`: the best effective retentions. -/
noncomputable def valueAudit (U : (ι → ℝ) → ℝ) : ℝ := sSup (U '' Cube ι)

open Classical in
/-- `m_j(x)`: the best retention among the labels class `j` can reach, its own included. -/
noncomputable def reach (E : ι → Finset ι) (x : ι → ℝ) (j : ι) : ℝ :=
  (insert j (E j)).sup' ⟨j, Finset.mem_insert_self j (E j)⟩ x

/-- The coarse value `max_x U(m(x))`. -/
noncomputable def valueCoarse (U : (ι → ℝ) → ℝ) (E : ι → Finset ι) : ℝ := sSup ((fun x => U (reach E x)) '' Cube ι)

/-- The printed assumptions: shares; increasing payoffs with slopes in `[β_j, B_j]`; `C` continuous, strictly
increasing, zero at zero and at least `κ_C z²`; `U` Lipschitz with constants `L_j`; nonempty channel sets. -/
structure GeneralPrimitives (χ β B L : ι → ℝ) (π : ι → ℝ → ℝ) (C : ℝ → ℝ) (κC : ℝ) (U : (ι → ℝ) → ℝ)
    (E : ι → Finset ι) : Prop where
  share : ∀ j, 0 ≤ χ j
  slope_pos : ∀ j, 0 < β j
  slope_le : ∀ j, β j ≤ B j
  slope : ∀ j, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → β j*(t-s) ≤ π j t-π j s ∧ π j t-π j s ≤ B j*(t-s)
  cost_continuous : ContinuousOn C (Icc 0 1)
  cost_zero : C 0 = 0
  cost_mono : StrictMonoOn C (Icc 0 1)
  cost_pos : 0 < κC
  cost_quad : ∀ z ∈ Icc (0:ℝ) 1, κC*z^2 ≤ C z
  lipschitz : ∀ e ∈ Cube ι, ∀ e' ∈ Cube ι, |U e-U e'| ≤ ∑ j, L j*|e j-e' j|
  channel : ∀ j, (E j).Nonempty

/-! ### Elementary facts -/

theorem cube_nonempty : (Cube ι).Nonempty := ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem cube_compact : IsCompact (Cube ι) := by
  have e : Cube ι = Set.univ.pi fun _ => Icc (0:ℝ) 1 := by
    ext x; simp only [Cube, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [e]; exact isCompact_univ_pi fun _ => isCompact_Icc

theorem const_mem_cube {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) : (fun _ => θ) ∈ Cube ι := fun _ => hθ

theorem eff_mem {x : ι → ℝ} (hx : x ∈ Cube ι) (j : ι) {r : ι × ℝ} (hr : r.2 ∈ Icc (0:ℝ) 1) :
    eff x j r ∈ Icc (0:ℝ) 1 := by
  have e : eff x j r = (1-r.2)*x j+r.2*x r.1 := by unfold eff; ring
  rw [e]
  have h1 := hx j
  have h2 := hx r.1
  have h3 : 0 ≤ 1-r.2 := by linarith [hr.2]
  refine ⟨add_nonneg (mul_nonneg h3 h1.1) (mul_nonneg hr.1 h2.1), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1.2 h3, mul_le_mul_of_nonneg_left h2.2 hr.1]

theorem le_reach_self (E : ι → Finset ι) (x : ι → ℝ) (j : ι) : x j ≤ reach E x j := by
  classical
  exact Finset.le_sup' x (Finset.mem_insert_self j (E j))

theorem le_reach (E : ι → Finset ι) (x : ι → ℝ) {j k : ι} (hk : k ∈ E j) : x k ≤ reach E x j := by
  classical
  exact Finset.le_sup' x (Finset.mem_insert_of_mem hk)

theorem reach_attained (E : ι → Finset ι) (x : ι → ℝ) (j : ι) : ∃ k, (k = j ∨ k ∈ E j) ∧ reach E x j = x k := by
  classical
  obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup' ⟨j, Finset.mem_insert_self j (E j)⟩ x
  exact ⟨k, Finset.mem_insert.mp hk, e⟩

theorem reach_mem (E : ι → Finset ι) {x : ι → ℝ} (hx : x ∈ Cube ι) : reach E x ∈ Cube ι := by
  intro j
  obtain ⟨k, -, e⟩ := reach_attained E x j
  rw [e]; exact hx k

theorem eff_le_reach (E : ι → Finset ι) (x : ι → ℝ) (j : ι) {r : ι × ℝ} (hk : r.1 ∈ E j) (hr : r.2 ∈ Icc (0:ℝ) 1) :
    eff x j r ≤ reach E x j := by
  have e : eff x j r = (1-r.2)*x j+r.2*x r.1 := by unfold eff; ring
  have h3 : 0 ≤ 1-r.2 := by linarith [hr.2]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (le_reach_self E x j) h3, mul_le_mul_of_nonneg_left (le_reach E x hk) hr.1]

theorem continuous_reach (E : ι → Finset ι) : Continuous (reach E) := by
  classical
  refine continuous_pi fun j => ?_
  exact Continuous.finset_sup'_apply ⟨j, Finset.mem_insert_self j (E j)⟩ fun k _ => continuous_apply k

/-- Two functions within `D` of each other on a set have suprema within `D`. -/
theorem sSup_image_close {X : Type*} {S : Set X} (hS : S.Nonempty) {f g : X → ℝ} {D : ℝ}
    (hg : BddAbove (g '' S)) (h : ∀ x ∈ S, |f x-g x| ≤ D) : |sSup (f '' S)-sSup (g '' S)| ≤ D := by
  have hg1 : ∀ x ∈ S, f x ≤ sSup (g '' S)+D := fun x hx => by
    have h1 := le_csSup hg (mem_image_of_mem g hx)
    have h2 := (abs_le.mp (h x hx)).2
    linarith
  have hf : BddAbove (f '' S) := ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hg1 x hx⟩
  rw [abs_le]
  constructor
  · have : sSup (g '' S) ≤ sSup (f '' S)+D := csSup_le (hS.image g) (by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := le_csSup hf (mem_image_of_mem f hx)
      have h2 := (abs_le.mp (h x hx)).1
      linarith)
    linarith
  · have : sSup (f '' S) ≤ sSup (g '' S)+D := csSup_le (hS.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hg1 x hx)
    linarith

section General

variable {χ β B L : ι → ℝ} {π : ι → ℝ → ℝ} {C : ℝ → ℝ} {κC : ℝ} {U : (ι → ℝ) → ℝ} {E : ι → Finset ι}

theorem GeneralPrimitives.cost_nonneg (h : GeneralPrimitives χ β B L π C κC U E) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ C z := (mul_nonneg h.cost_pos.le (sq_nonneg z)).trans (h.cost_quad z hz)

/-- The Lipschitz constants are nonnegative: this follows from the inequality on the cube. -/
theorem GeneralPrimitives.lip_nonneg (h : GeneralPrimitives χ β B L π C κC U E) (j : ι) : 0 ≤ L j := by
  classical
  have h1 := h.lipschitz (Pi.single j 1) (fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]) (fun _ => 0) (const_mem_cube ⟨le_rfl, zero_le_one⟩)
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (fun hj => by simp at hj)] at h1
  simpa using (abs_nonneg _).trans h1

theorem GeneralPrimitives.continuousOn (h : GeneralPrimitives χ β B L π C κC U E) : ContinuousOn U (Cube ι) := by
  intro e he
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun e' : ι → ℝ => ∑ j, L j*|e' j-e j|) (𝓝[Cube ι] e) (𝓝 0) := by
    have hc : Continuous fun e' : ι → ℝ => ∑ j, L j*|e' j-e j| := by fun_prop
    have h0 := hc.tendsto e
    simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with e' he'
  rw [Real.dist_eq]; exact h.lipschitz e' he' e he

theorem GeneralPrimitives.bddAbove (h : GeneralPrimitives χ β B L π C κC U E) : BddAbove (U '' Cube ι) :=
  (cube_compact.image_of_continuousOn h.continuousOn).bddAbove

theorem GeneralPrimitives.payoff_continuousOn (h : GeneralPrimitives χ β B L π C κC U E) (j : ι) :
    ContinuousOn (π j) (Icc 0 1) := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => B j*|t-s|) (𝓝[Icc 0 1] s) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => B j*|t-s| := by fun_prop
    have h0 := hc.tendsto s
    simp only [sub_self, abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hβ := h.slope_pos j
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq]
  rcases le_total s t with hst | hst
  · obtain ⟨h1, h2⟩ := h.slope j s hs t ht hst
    have h3 : 0 ≤ β j*(t-s) := mul_nonneg hβ.le (sub_nonneg.mpr hst)
    rwa [abs_of_nonneg (h3.trans h1), abs_of_nonneg (sub_nonneg.mpr hst)]
  · obtain ⟨h1, h2⟩ := h.slope j t ht s hs hst
    have h3 : 0 ≤ β j*(s-t) := mul_nonneg hβ.le (sub_nonneg.mpr hst)
    rwa [abs_sub_comm, abs_of_nonneg (h3.trans h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- **Best responses exist.** -/
theorem exists_reply (h : GeneralPrimitives χ β B L π C κC U E) (c : ι → ℝ) {x : ι → ℝ} (hx : x ∈ Cube ι) (j : ι) :
    ∃ r, IsReply (π j) C (E j) c x j r := by
  have h1 (k : ι) : ∃ z ∈ Icc (0:ℝ) 1, IsMaxOn (fun z => π j (eff x j (k, z))-c k*C z) (Icc 0 1) z := by
    refine isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ (ContinuousOn.sub ?_ (h.cost_continuous.const_mul _))
    refine (h.payoff_continuousOn j).comp ?_ fun z hz => eff_mem hx j hz
    unfold eff; fun_prop
  choose z hz hmax using h1
  obtain ⟨k, hk, hkmax⟩ := (E j).exists_max_image (fun k => π j (eff x j (k, z k))-c k*C (z k)) (h.channel j)
  exact ⟨(k, z k), hk, hz k, fun k' hk' z' hz' => (hmax k' hz').trans (hkmax k' hk')⟩

/-- A selection among best responses exists, for every cost profile. -/
theorem exists_selection (h : GeneralPrimitives χ β B L π C κC U E) (c : ι → ι → ℝ) :
    ∃ ρ, IsSelection π C E c ρ := by
  classical
  have hne : ∀ j : ι, ∃ k, k ∈ E j := h.channel
  choose f hf using fun (x : Cube ι) (j : ι) => exists_reply h (c j) x.2 j
  exact ⟨fun x j => if hx : x ∈ Cube ι then f ⟨x, hx⟩ j else (j, 0), fun x hx j => by
    simpa only [hx, dite_true] using hf ⟨x, hx⟩ j⟩

/-! ### The per-class steps -/

/-- Cheap channels, one class: the effective retention is at most `c̃ C(1)/β` below the best reachable one and the
cost is at most `c̃ C(1)`, if no channel costs more than `c̃`. -/
theorem reply_cheap (h : GeneralPrimitives χ β B L π C κC U E) {c x : ι → ℝ} (hx : x ∈ Cube ι) {j : ι} {r : ι × ℝ}
    (hc : ∀ k ∈ E j, 0 < c k) {cm : ℝ} (hcm : ∀ k ∈ E j, c k ≤ cm) (hr : IsReply (π j) C (E j) c x j r) :
    |eff x j r-reach E x j| ≤ cm*C 1/β j ∧ 0 ≤ c r.1*C r.2 ∧ c r.1*C r.2 ≤ cm*C 1 := by
  obtain ⟨hk, hz, hbest⟩ := hr
  have h1mem : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hC1 := h.cost_nonneg h1mem
  have hcm0 : 0 ≤ cm := (hc _ hk).le.trans (hcm _ hk)
  have hcost : 0 ≤ c r.1*C r.2 := mul_nonneg (hc _ hk).le (h.cost_nonneg hz)
  have hopt : π j (reach E x j)-cm*C 1 ≤ π j (eff x j r)-c r.1*C r.2 := by
    obtain ⟨k, hk', e⟩ := reach_attained E x j
    rcases hk' with rfl | hk'
    · have h2 := hbest _ hk 0 ⟨le_rfl, zero_le_one⟩
      have e2 : eff x k (r.1, 0) = x k := by unfold eff; ring
      rw [e2, h.cost_zero, mul_zero, sub_zero] at h2
      rw [e]; have := mul_nonneg hcm0 hC1; linarith
    · have h2 := hbest _ hk' 1 h1mem
      have e2 : eff x j (k, 1) = x k := by unfold eff; ring
      rw [e2] at h2
      rw [e]; have := mul_le_mul_of_nonneg_right (hcm k hk') hC1; linarith
  have hle := eff_le_reach E x j hk hz
  obtain ⟨h3, -⟩ := h.slope j _ (eff_mem hx j hz) _ (reach_mem E hx j) hle
  have hβ := h.slope_pos j
  refine ⟨?_, hcost, ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), le_div_iff₀ hβ]; linarith
  · have : 0 ≤ β j*(reach E x j-eff x j r) := mul_nonneg hβ.le (sub_nonneg.mpr hle)
    linarith

/-- Expensive channels, one class: if every channel costs at least `c̲ > 0`, the effective retention moves by at most
`B/(c̲ κ_C)` and the cost is at most `B²/(c̲ κ_C)`. -/
theorem reply_expensive (h : GeneralPrimitives χ β B L π C κC U E) {c x : ι → ℝ} (hx : x ∈ Cube ι) {j : ι}
    {r : ι × ℝ} {cl : ℝ} (hcl : 0 < cl) (hc : ∀ k ∈ E j, cl ≤ c k) (hr : IsReply (π j) C (E j) c x j r) :
    |eff x j r-x j| ≤ B j/(cl*κC) ∧ 0 ≤ c r.1*C r.2 ∧ c r.1*C r.2 ≤ B j^2/(cl*κC) := by
  obtain ⟨hk, hz, hbest⟩ := hr
  have hck := hc _ hk
  have hC := h.cost_nonneg hz
  have hB : 0 < B j := (h.slope_pos j).trans_le (h.slope_le j)
  have hcost : 0 ≤ c r.1*C r.2 := mul_nonneg (hcl.le.trans hck) hC
  have h2 := hbest _ hk 0 ⟨le_rfl, zero_le_one⟩
  have e2 : eff x j (r.1, 0) = x j := by unfold eff; ring
  rw [e2, h.cost_zero, mul_zero, sub_zero] at h2
  have hmove : |eff x j r-x j| ≤ r.2 := by
    have e : eff x j r-x j = r.2*(x r.1-x j) := by unfold eff; ring
    have h1 : |x r.1-x j| ≤ 1 := by
      have := hx r.1; have := hx j
      rw [abs_le]; constructor <;> linarith [(hx r.1).1, (hx r.1).2, (hx j).1, (hx j).2]
    rw [e, abs_mul, abs_of_nonneg hz.1]
    nlinarith [hz.1]
  have hpay : c r.1*C r.2 ≤ B j*r.2 := by
    rcases le_total (x j) (eff x j r) with hle | hle
    · have h3 := (h.slope j _ (hx j) _ (eff_mem hx j hz) hle).2
      have h4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmove) hB.le
      linarith
    · have h3 := (h.slope j _ (eff_mem hx j hz) _ (hx j) hle).1
      have h4 : 0 ≤ β j*(x j-eff x j r) := mul_nonneg (h.slope_pos j).le (sub_nonneg.mpr hle)
      have h5 := mul_nonneg hB.le hz.1
      linarith
  have hclκ : 0 < cl*κC := mul_pos hcl h.cost_pos
  have hquad : cl*κC*r.2^2 ≤ B j*r.2 := by
    have h3 := mul_le_mul_of_nonneg_left (h.cost_quad _ hz) hcl.le
    have h4 := mul_le_mul_of_nonneg_right hck hC
    linarith
  have hz' : r.2 ≤ B j/(cl*κC) := by
    rw [le_div_iff₀ hclκ]
    rcases hz.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hB.le
    · nlinarith
  refine ⟨hmove.trans hz', hcost, hpay.trans ?_⟩
  calc B j*r.2 ≤ B j*(B j/(cl*κC)) := mul_le_mul_of_nonneg_left hz' hB.le
    _ = B j^2/(cl*κC) := by ring

/-- From the classes to welfare: effective retentions within `δ` of `m` and costs in `[0, γ]`. -/
theorem welfare_close (h : GeneralPrimitives χ β B L π C κC U E) (c : ι → ι → ℝ) (ρ : (ι → ℝ) → ι → ι × ℝ)
    {x m δ γ : ι → ℝ} (hm : m ∈ Cube ι) (he : (fun j => eff x j (ρ x j)) ∈ Cube ι)
    (hδ : ∀ j, |eff x j (ρ x j)-m j| ≤ δ j) (h0 : ∀ j, 0 ≤ c j (ρ x j).1*C (ρ x j).2)
    (hγ : ∀ j, c j (ρ x j).1*C (ρ x j).2 ≤ γ j) :
    |netWelfare U χ C c ρ x-U m| ≤ ∑ j, (L j*δ j+χ j*γ j) := by
  have h1 : |U (fun j => eff x j (ρ x j))-U m| ≤ ∑ j, L j*δ j :=
    (h.lipschitz _ he _ hm).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hδ j) (h.lip_nonneg j))
  have h2 : 0 ≤ ∑ j, χ j*(c j (ρ x j).1*C (ρ x j).2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (h.share j) (h0 j)
  have h3 : ∑ j, χ j*(c j (ρ x j).1*C (ρ x j).2) ≤ ∑ j, χ j*γ j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hγ j) (h.share j)
  rw [Finset.sum_add_distrib]
  unfold netWelfare
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem reply_eff_mem {c : ι → ι → ℝ} {ρ : (ι → ℝ) → ι → ι × ℝ} (hρ : IsSelection π C E c ρ) {x : ι → ℝ}
    (hx : x ∈ Cube ι) : (fun j => eff x j (ρ x j)) ∈ Cube ι := fun j => eff_mem hx j (hρ x hx j).2.1

theorem netWelfare_le (h : GeneralPrimitives χ β B L π C κC U E) {c : ι → ι → ℝ} (hc : ∀ j, ∀ k ∈ E j, 0 < c j k)
    {ρ : (ι → ℝ) → ι → ι × ℝ} (hρ : IsSelection π C E c ρ) {x : ι → ℝ} (hx : x ∈ Cube ι) :
    netWelfare U χ C c ρ x ≤ valueAudit U := by
  have h1 := le_csSup h.bddAbove (mem_image_of_mem U (reply_eff_mem hρ hx))
  have h2 : 0 ≤ ∑ j, χ j*(c j (ρ x j).1*C (ρ x j).2) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (h.share j) (mul_nonneg (hc j _ (hρ x hx j).1).le (h.cost_nonneg (hρ x hx j).2.1))
  unfold netWelfare valueAudit
  linarith

theorem netWelfare_bddAbove (h : GeneralPrimitives χ β B L π C κC U E) {c : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < c j k) {ρ : (ι → ℝ) → ι → ι × ℝ} (hρ : IsSelection π C E c ρ) :
    BddAbove (netWelfare U χ C c ρ '' Cube ι) :=
  ⟨valueAudit U, by rintro _ ⟨x, hx, rfl⟩; exact netWelfare_le h hc hρ hx⟩

/-- No class routes under a uniform policy. -/
theorem reply_uniform (h : GeneralPrimitives χ β B L π C κC U E) {c : ι → ℝ} {j : ι} (hc : ∀ k ∈ E j, 0 < c k)
    (θ : ℝ) {r : ι × ℝ} (hr : IsReply (π j) C (E j) c (fun _ => θ) j r) : r.2 = 0 := by
  obtain ⟨hk, hz, hbest⟩ := hr
  have e (r : ι × ℝ) : eff (fun _ => θ) j r = θ := by unfold eff; ring
  have h2 := hbest _ hk 0 ⟨le_rfl, zero_le_one⟩
  rw [e, e, h.cost_zero] at h2
  have h3 : C r.2 ≤ 0 := by
    by_contra h4
    have := mul_pos (hc _ hk) (not_le.mp h4)
    linarith
  have h4 := h.cost_quad _ hz
  have h5 : r.2^2 ≤ 0 := by
    by_contra h6
    have := mul_pos h.cost_pos (not_le.mp h6)
    linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h5 (sq_nonneg _))

theorem netWelfare_uniform (h : GeneralPrimitives χ β B L π C κC U E) {c : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < c j k) {ρ : (ι → ℝ) → ι → ι × ℝ} (hρ : IsSelection π C E c ρ) {θ : ℝ}
    (hθ : θ ∈ Icc (0:ℝ) 1) : netWelfare U χ C c ρ (fun _ => θ) = U fun _ => θ := by
  have hz (j : ι) : (ρ (fun _ => θ) j).2 = 0 := reply_uniform h (hc j) θ (hρ _ (const_mem_cube hθ) j)
  unfold netWelfare
  have e : (fun j => eff (fun _ => θ) j (ρ (fun _ => θ) j)) = fun _ => θ := by
    funext j; unfold eff; ring
  rw [e, Finset.sum_eq_zero (fun j _ => by rw [hz, h.cost_zero, mul_zero, mul_zero]), sub_zero]

/-! ### Theorem T4.4 -/

/-- The three benchmark values are attained: the suprema are the printed maxima. -/
theorem appendix_T4_4_maxima (h : GeneralPrimitives χ β B L π C κC U E) :
    IsGreatest ((fun θ : ℝ => U fun _ => θ) '' Icc 0 1) (valueUniform U) ∧
    IsGreatest (U '' Cube ι) (valueAudit U) ∧
    IsGreatest ((fun x => U (reach E x)) '' Cube ι) (valueCoarse U E) := by
  refine ⟨(isCompact_Icc.image_of_continuousOn ?_).isGreatest_sSup (nonempty_Icc.mpr zero_le_one |>.image _),
    (cube_compact.image_of_continuousOn h.continuousOn).isGreatest_sSup (cube_nonempty.image _),
    (cube_compact.image_of_continuousOn ?_).isGreatest_sSup (cube_nonempty.image _)⟩
  · exact h.continuousOn.comp (by fun_prop) fun θ hθ => const_mem_cube hθ
  · exact h.continuousOn.comp (continuous_reach E).continuousOn fun x hx => reach_mem E hx

/-- **T4.4(i).** `W_N ≤ W_C(c) ≤ W_A` for every positive cost profile and every selection of best responses. -/
theorem appendix_T4_4_i (h : GeneralPrimitives χ β B L π C κC U E) {c : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < c j k) {ρ : (ι → ℝ) → ι → ι × ℝ} (hρ : IsSelection π C E c ρ) :
    valueUniform U ≤ valueTags U χ C c ρ ∧ valueTags U χ C c ρ ≤ valueAudit U := by
  constructor
  · refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    show (U fun _ => θ) ≤ _
    rw [← netWelfare_uniform h hc hρ hθ]
    exact le_csSup (netWelfare_bddAbove h hc hρ) (mem_image_of_mem _ (const_mem_cube hθ))
  · refine csSup_le (cube_nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact netWelfare_le h hc hρ hx

/-- **T4.4(ii).** With costs `ε c̄`, `W_C` is within `ε C(1) ∑_j max c̄_j (L_j/β_j + χ_j)` of the coarse value. -/
theorem appendix_T4_4_ii (h : GeneralPrimitives χ β B L π C κC U E) {cbar : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k) {ε : ℝ} (hε : 0 < ε) {ρ : (ι → ℝ) → ι → ι × ℝ}
    (hρ : IsSelection π C E (fun j k => ε*cbar j k) ρ) :
    |valueTags U χ C (fun j k => ε*cbar j k) ρ-valueCoarse U E| ≤
      ε*C 1*∑ j, (E j).sup' (h.channel j) (cbar j)*(L j/β j+χ j) := by
  have hb : BddAbove ((fun x => U (reach E x)) '' Cube ι) := (appendix_T4_4_maxima h).2.2.bddAbove
  refine sSup_image_close cube_nonempty hb fun x hx => ?_
  have hj (j : ι) := reply_cheap h hx (c := fun k => ε*cbar j k) (cm := ε*(E j).sup' (h.channel j) (cbar j))
    (fun k hk => mul_pos hε (hc j k hk))
    (fun k hk => mul_le_mul_of_nonneg_left (Finset.le_sup' (cbar j) hk) hε.le) (hρ x hx j)
  refine (welfare_close h _ ρ (reach_mem E hx) (reply_eff_mem hρ hx) (fun j => (hj j).1) (fun j => (hj j).2.1)
    (fun j => (hj j).2.2)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (h.slope_pos j).ne'
  field_simp

/-- **T4.4(iii).** With costs `ε c̄`, `W_C` is within `ε⁻¹ κ_C⁻¹ ∑_j (L_j B_j + χ_j B_j²)/min c̄_j` of `W_A`. -/
theorem appendix_T4_4_iii (h : GeneralPrimitives χ β B L π C κC U E) {cbar : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k) {ε : ℝ} (hε : 0 < ε) {ρ : (ι → ℝ) → ι → ι × ℝ}
    (hρ : IsSelection π C E (fun j k => ε*cbar j k) ρ) :
    |valueTags U χ C (fun j k => ε*cbar j k) ρ-valueAudit U| ≤
      ε⁻¹*κC⁻¹*∑ j, (L j*B j+χ j*B j^2)/(E j).inf' (h.channel j) (cbar j) := by
  have hm (j : ι) : 0 < (E j).inf' (h.channel j) (cbar j) := (Finset.lt_inf'_iff _).mpr (hc j)
  refine sSup_image_close cube_nonempty h.bddAbove fun x hx => ?_
  have hj (j : ι) := reply_expensive h hx (c := fun k => ε*cbar j k) (mul_pos hε (hm j))
    (fun k hk => mul_le_mul_of_nonneg_left (Finset.inf'_le (cbar j) hk) hε.le) (hρ x hx j)
  refine (welfare_close h _ ρ hx (reply_eff_mem hρ hx) (fun j => (hj j).1) (fun j => (hj j).2.1)
    (fun j => (hj j).2.2)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (hm j).ne'
  have := h.cost_pos.ne'
  field_simp

/-- If every class reaches every label, the coarse value is the value of the best uniform policy. -/
theorem valueCoarse_complete [Nonempty ι] (U : (ι → ℝ) → ℝ) (E : ι → Finset ι)
    (hE : ∀ j k, k ≠ j → k ∈ E j) : valueCoarse U E = valueUniform U := by
  have hr (x : ι → ℝ) : reach E x = fun _ => Finset.univ.sup' Finset.univ_nonempty x := by
    funext j
    apply le_antisymm
    · obtain ⟨k, -, e⟩ := reach_attained E x j
      rw [e]; exact Finset.le_sup' x (Finset.mem_univ k)
    · refine Finset.sup'_le _ _ fun k _ => ?_
      by_cases hk : k = j
      · rw [hk]; exact le_reach_self E x j
      · exact le_reach E x (hE j k hk)
  unfold valueCoarse valueUniform
  congr 1
  ext W
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Finset.univ.sup' Finset.univ_nonempty x, ?_, by simp only [hr]⟩
    obtain ⟨k, -, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    rw [e]; exact hx k
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨fun _ => θ, const_mem_cube hθ, ?_⟩
    simp only [hr, Finset.sup'_const]

/-- The cheap limit: for every family of selections, `W_C(ε c̄)` tends to the coarse value as `ε → 0`. -/
theorem valueTags_tendsto_coarse (h : GeneralPrimitives χ β B L π C κC U E) {cbar : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k) (ρ : ℝ → (ι → ℝ) → ι → ι × ℝ)
    (hρ : ∀ ε, 0 < ε → IsSelection π C E (fun j k => ε*cbar j k) (ρ ε)) :
    Tendsto (fun ε => valueTags U χ C (fun j k => ε*cbar j k) (ρ ε)) (𝓝[>] 0) (𝓝 (valueCoarse U E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ => ε*C 1*∑ j, (E j).sup' (h.channel j) (cbar j)*(L j/β j+χ j)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ => ε*C 1*∑ j, (E j).sup' (h.channel j) (cbar j)*(L j/β j+χ j) := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.dist_eq]; exact appendix_T4_4_ii h hc hε (hρ ε hε)

/-- The expensive limit: `W_C(ε c̄) → W_A` as `ε → ∞`. -/
theorem valueTags_tendsto_audit (h : GeneralPrimitives χ β B L π C κC U E) {cbar : ι → ι → ℝ}
    (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k) (ρ : ℝ → (ι → ℝ) → ι → ι × ℝ)
    (hρ : ∀ ε, 0 < ε → IsSelection π C E (fun j k => ε*cbar j k) (ρ ε)) :
    Tendsto (fun ε => valueTags U χ C (fun j k => ε*cbar j k) (ρ ε)) atTop (𝓝 (valueAudit U)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ => ε⁻¹*κC⁻¹*∑ j, (L j*B j+χ j*B j^2)/(E j).inf' (h.channel j) (cbar j)) atTop
      (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
      (κC⁻¹*∑ j, (L j*B j+χ j*B j^2)/(E j).inf' (h.channel j) (cbar j))
    rw [zero_mul] at h0
    exact h0.congr fun ε => by ring
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with ε hε
  rw [Real.dist_eq]; exact appendix_T4_4_iii h hc hε (hρ ε hε)

/-- **T4.4(iv).** If every class can route through every other label, the coarse value of (ii) is `W_N`, and the gain
`W_C(ε c̄) - W_N` of class tags over the uniform cut tends to zero as `ε → 0`, for every family of selections. -/
theorem appendix_T4_4_iv [Nonempty ι] (h : GeneralPrimitives χ β B L π C κC U E)
    (hE : ∀ j k, k ≠ j → k ∈ E j) {cbar : ι → ι → ℝ} (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k)
    (ρ : ℝ → (ι → ℝ) → ι → ι × ℝ) (hρ : ∀ ε, 0 < ε → IsSelection π C E (fun j k => ε*cbar j k) (ρ ε)) :
    valueCoarse U E = valueUniform U ∧
    Tendsto (fun ε => valueTags U χ C (fun j k => ε*cbar j k) (ρ ε)-valueUniform U) (𝓝[>] 0) (𝓝 0) := by
  have e := valueCoarse_complete U E hE
  refine ⟨e, ?_⟩
  have h1 := (valueTags_tendsto_coarse h hc ρ hρ).sub_const (valueUniform U)
  rwa [e, sub_self] at h1

end General

/-- The printed example: `U(e) = ∑ χ_j b_j e_j - (λ/2)(∑ χ_j w_j e_j)²` with `χ, w, λ ≥ 0` satisfies the Lipschitz
condition with `L_j = χ_j(|b_j| + λ w_j ∑ χ_i w_i)`. -/
theorem stability_externality (χ b w : ι → ℝ) (lam : ℝ) (hχ : ∀ j, 0 ≤ χ j) (hw : ∀ j, 0 ≤ w j) (hl : 0 ≤ lam)
    {e e' : ι → ℝ} (he : e ∈ Cube ι) (he' : e' ∈ Cube ι) :
    |(∑ j, χ j*b j*e j-lam/2*(∑ j, χ j*w j*e j)^2)-(∑ j, χ j*b j*e' j-lam/2*(∑ j, χ j*w j*e' j)^2)| ≤
      ∑ j, χ j*(|b j|+lam*w j*∑ i, χ i*w i)*|e j-e' j| := by
  set W := ∑ i, χ i*w i with hW
  set s := ∑ j, χ j*w j*e j with hs
  set s' := ∑ j, χ j*w j*e' j with hs'
  have hcw (j : ι) : 0 ≤ χ j*w j := mul_nonneg (hχ j) (hw j)
  have hbd {f : ι → ℝ} (hf : f ∈ Cube ι) : 0 ≤ ∑ j, χ j*w j*f j ∧ ∑ j, χ j*w j*f j ≤ W :=
    ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hcw j) (hf j).1,
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hcw j) (hf j).2⟩
  have h1 : |∑ j, χ j*b j*e j-∑ j, χ j*b j*e' j| ≤ ∑ j, χ j*|b j| * |e j-e' j| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hχ j)]
  have h2 : |s-s'| ≤ ∑ j, χ j*w j*|e j-e' j| := by
    rw [hs, hs', ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hcw j)]
  have h3 : |s+s'| ≤ 2*W := by
    have := hbd he; have := hbd he'
    rw [abs_le]; constructor <;> linarith [(hbd he).1, (hbd he).2, (hbd he').1, (hbd he').2]
  have h4 : |lam/2*s^2-lam/2*s'^2| ≤ lam*W*∑ j, χ j*w j*|e j-e' j| := by
    have e1 : lam/2*s^2-lam/2*s'^2 = lam/2*((s-s')*(s+s')) := by ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam/2)]
    have h5 := mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)
    calc lam/2*(|s-s'| * |s+s'|) ≤ lam/2*((∑ j, χ j*w j*|e j-e' j|)*(2*W)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have e2 : ∑ j, χ j*(|b j|+lam*w j*W)*|e j-e' j| =
      ∑ j, χ j*|b j| * |e j-e' j|+lam*W*∑ j, χ j*w j*|e j-e' j| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2]
  rw [abs_le] at h1 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

end Paper1Revision95E
