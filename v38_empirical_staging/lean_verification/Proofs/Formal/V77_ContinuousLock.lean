import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# prop:cts_lock (Technical Appendix, proportional fees in continuous time): the lock and martingales

* `lock_iff_martingale`: every round trip is locked at the rate `τ` iff some `P`-martingale `M` has
  `|M_t - S_t| ≤ τ` a.s. for every date `t`.
* `lock_duality`, `unit_profit_isLUB`: the supremum of unit round-trip profit equals the minimum over
  `P`-martingales of `sup_t ‖S_t - M_t‖_∞`; the minimum is attained; both sides are `∞` together.
* `beliefs`: the version with one law `Q k` per strategy.
* `one_belief_example`: `S₀ = 0`, `S₁ = ±1` with probabilities `0.9, 0.1`, `τ = 0.1`.

The probability space is arbitrary and the set of dates is any linear order with a last date: `[0,T]`
as `Set.Icc 0 T`, or a finite grid.  `S` is adapted with `S_t ∈ L¹`, nothing more.

Differences from print.
1. Strategies here are simple: bounded trades at finitely many deterministic dates.  Print allows all
   adapted càdlàg finite-variation strategies with three integrability conditions.  So "only if" is
   stronger here, and "if" (and `≤` in the formula) is weaker: the step `E ∫ M dX = E[M_T X_T]` for
   càdlàg `X` is not formalized.
2. The band is "for every `t`, almost surely"; print has "almost surely, for every `t`".  They agree
   for right-continuous paths (`band_all_times`).  That `M` has a right-continuous version is not
   proved here; no path regularity or usual conditions are assumed instead.
3. The rate may be `0` as well as positive.  Laws `Q k` need not be equivalent to one another.
4. The remark that the supremum need not be attained is not formalized.

The proof differs from print.  For finitely many dates it is constructive: Snell envelopes of `S - τ`
and `-S - τ`, whose crossing would give a profitable round trip.  The passage to all dates uses minimal
norm elements of directed closed convex subsets of `L²`, not Sion's theorem.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace V77ContinuousLock

/-! ### A. Bounded closed convex sets in a Hilbert space -/

/-- A downward directed family of nonempty, closed, convex, uniformly bounded sets in a Hilbert space
has a common point. (This replaces weak-* compactness and Sion's theorem of the printed proof.) -/
theorem directed_inter_nonempty {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nonempty κ] {C : κ → Set H} {R : ℝ} (hdir : ∀ i j, ∃ k, C k ⊆ C i ∩ C j)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hcv : ∀ i, Convex ℝ (C i))
    (hR : ∀ i, ∀ x ∈ C i, ‖x‖ ≤ R) : ∃ x, ∀ i, x ∈ C i := by
  choose p hp hmin using fun i =>
    exists_norm_eq_iInf_of_complete_convex (hne i) (hcl i).isComplete (hcv i) 0
  have hmin' : ∀ i, ∀ x ∈ C i, ‖p i‖ ≤ ‖x‖ := by
    intro i x hx
    have h1 := hmin i
    simp only [zero_sub, norm_neg] at h1
    rw [h1]
    exact ciInf_le (f := fun w : C i => ‖(w : H)‖)
      ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx⟩
  set D := ⨆ i, ‖p i‖ with hD
  have hbdd : BddAbove (range fun i => ‖p i‖) := ⟨R, by rintro _ ⟨i, rfl⟩; exact hR i _ (hp i)⟩
  have hle : ∀ i, ‖p i‖ ≤ D := fun i => le_ciSup hbdd i
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hle (Classical.arbitrary κ))
  set K : κ → Set H := fun i => C i ∩ Metric.closedBall 0 D
  have hdiam : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, ‖x - y‖ ^ 2 ≤ 4 * (D ^ 2 - ‖p i‖ ^ 2) := by
    intro i x hx y hy
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C i :=
      hcv i hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    have h1 := hmin' i _ hm
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    have h2 := parallelogram_law_with_norm ℝ x y
    have hx2 : ‖x‖ ≤ D := by simpa using hx.2
    have hy2 : ‖y‖ ≤ D := by simpa using hy.2
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (p i), norm_nonneg (x + y)]
  have hKd : Directed (· ≥ ·) fun i => 𝓟 (K i) := by
    intro i j
    obtain ⟨k, hk⟩ := hdir i j
    exact ⟨k, principal_mono.2 fun x hx => ⟨(hk hx.1).1, hx.2⟩,
      principal_mono.2 fun x hx => ⟨(hk hx.1).2, hx.2⟩⟩
  have hnb : (⨅ i, 𝓟 (K i)).NeBot := by
    have : Nonempty H := ⟨0⟩
    refine iInf_neBot_of_directed hKd fun i => principal_neBot_iff.2 ⟨p i, hp i, ?_⟩
    simpa using hle i
  have hc : Cauchy (⨅ i, 𝓟 (K i)) := by
    refine Metric.cauchy_iff.2 ⟨hnb, fun ε hε => ?_⟩
    have hex : ∃ i, 4 * (D ^ 2 - ‖p i‖ ^ 2) < ε ^ 2 := by
      have hc : ContinuousAt (fun s : ℝ => 4 * (D ^ 2 - s ^ 2)) D := by fun_prop
      have : ∀ᶠ s in 𝓝 D, 4 * (D ^ 2 - s ^ 2) < ε ^ 2 :=
        hc.eventually (gt_mem_nhds (by simp; positivity))
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
      obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show D - δ < ⨆ i, ‖p i‖ by rw [← hD]; linarith)
      refine ⟨i, h ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hle i]
    obtain ⟨i, hi⟩ := hex
    refine ⟨K i, mem_iInf_of_mem i (mem_principal_self _), fun x hx y hy => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hdiam i x hx y hy).trans_lt hi)
  obtain ⟨x, hx⟩ := CompleteSpace.complete hc
  refine ⟨x, fun i => ?_⟩
  have : x ∈ closure (K i) := by
    rw [mem_closure_iff_clusterPt]
    exact hnb.mono (le_inf hx (iInf_le _ i))
  have h2 := closure_mono (s := K i) (t := C i) inter_subset_left this
  rwa [(hcl i).closure_eq] at h2

/-! ### B. Discrete dates: the Snell envelope and its liquidation plan -/

section discrete

lemma sm_max {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) : StronglyMeasurable fun ω => max (f ω) (g ω) := hf.sup hg

lemma sm_min {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) : StronglyMeasurable fun ω => min (f ω) (g ω) := hf.inf hg

lemma sm_div {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) : StronglyMeasurable fun ω => f ω / g ω :=
  (hf.measurable.div hg.measurable).stronglyMeasurable

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) 
  (G : Filtration ℕ m0) (N : ℕ)

/-- The Snell envelope of `Y` with horizon `N`. -/
noncomputable def snell (Y : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  if N ≤ k then Y N else fun ω => max (Y k ω) ((P[snell Y (k + 1) | G k]) ω)
termination_by N - k

variable {P G N}
variable {Y : ℕ → Ω → ℝ}

lemma snell_top : snell P G N Y N = Y N := by rw [snell]; simp

lemma snell_lt {k : ℕ} (h : k < N) :
    snell P G N Y k = fun ω => max (Y k ω) ((P[snell P G N Y (k + 1) | G k]) ω) := by
  rw [snell]; simp [not_le.2 h]

lemma snell_meas (hY : ∀ k ≤ N, StronglyMeasurable[G k] (Y k)) {k : ℕ} (hk : k ≤ N) :
    StronglyMeasurable[G k] (snell P G N Y k) := by
  rcases hk.eq_or_lt with rfl | h
  · rw [snell_top]; exact hY _ le_rfl
  · rw [snell_lt h]; exact sm_max (hY k hk) stronglyMeasurable_condExp

lemma snell_int (hi : ∀ k ≤ N, Integrable (Y k) P) {k : ℕ} (hk : k ≤ N) :
    Integrable (snell P G N Y k) P := by
  rcases hk.eq_or_lt with rfl | h
  · rw [snell_top]; exact hi _ le_rfl
  · rw [snell_lt h]; exact (hi k hk).sup integrable_condExp

lemma le_snell {k : ℕ} (hk : k ≤ N) (ω : Ω) : Y k ω ≤ snell P G N Y k ω := by
  rcases hk.eq_or_lt with rfl | h
  · rw [snell_top]
  · rw [snell_lt h]; exact le_max_left _ _

lemma condExp_le_snell {k : ℕ} (h : k < N) (ω : Ω) :
    (P[snell P G N Y (k + 1) | G k]) ω ≤ snell P G N Y k ω := by
  conv_rhs => rw [snell_lt h]
  exact le_max_right _ _

variable [IsProbabilityMeasure P]

/-- The envelope at date `k` is the value of a liquidation plan: one unit is split over the dates
`k, …, N`, each part known at its date. -/
lemma snell_plan (hY : ∀ k ≤ N, StronglyMeasurable[G k] (Y k)) (hi : ∀ k ≤ N, Integrable (Y k) P)
    {k : ℕ} (hk : k ≤ N) :
    ∃ ξ : ℕ → Ω → ℝ, (∀ j ≤ N, StronglyMeasurable[G j] (ξ j)) ∧ (∀ j ω, 0 ≤ ξ j ω ∧ ξ j ω ≤ 1) ∧
      (∀ j < k, ξ j = 0) ∧ (∀ ω, ∑ j ∈ Finset.range (N + 1), ξ j ω = 1) ∧
      ∀ A, MeasurableSet[G k] A → ∫ ω in A, snell P G N Y k ω ∂P =
        ∫ ω in A, ∑ j ∈ Finset.range (N + 1), ξ j ω * Y j ω ∂P := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨fun j _ => if j = N then 1 else 0, fun j _ => stronglyMeasurable_const, ?_, ?_, ?_, ?_⟩
    · intro j ω; dsimp only; split_ifs <;> norm_num
    · intro j hj; ext ω; simp [hj.ne]
    · intro ω; simp
    · intro A _; rw [snell_top]; simp
  | of_succ k hk ih =>
    obtain ⟨ξ, hm, h01, h0, h1, hint⟩ := ih
    have hk : k < N := hk
    set c := P[snell P G N Y (k + 1) | G k] with hc
    set S : Set Ω := {ω | c ω ≤ Y k ω} with hS
    have hSm : MeasurableSet[G k] S :=
      stronglyMeasurable_condExp.measurableSet_le (hY k hk.le)
    have hξk : ξ k = 0 := h0 k (Nat.lt_succ_self k)
    classical
    refine ⟨fun j => if j = k then S.indicator 1 else Sᶜ.indicator (ξ j), ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; simp only [ite_true]; exact stronglyMeasurable_one.indicator hSm
      · simp only [hjk, ite_false]
        by_cases hlt : j < k
        · rw [h0 j (by omega)]; simp only [indicator_zero']; exact stronglyMeasurable_zero
        · exact (hm j hj).indicator (G.mono (by omega : k ≤ j) _ hSm.compl)
    · intro j ω
      dsimp only
      split_ifs
      · by_cases h : ω ∈ S <;> simp [h]
      · by_cases h : ω ∈ S <;> simp [h, h01 j ω]
    · intro j hj
      simp only [hj.ne, ite_false, h0 j (by omega)]; simp
    · intro ω
      by_cases h : ω ∈ S
      · rw [Finset.sum_eq_single k]
        · simp [h]
        · intro j _ hj; simp [hj, h]
        · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
      · rw [← h1 ω]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = k
        · subst hj; simp [h, hξk]
        · simp [hj, h]
    · intro A hA
      have hAm := G.le k A hA
      have hSm' := G.le k S hSm
      have hI : Integrable (fun ω => ∑ j ∈ Finset.range (N + 1), ξ j ω * Y j ω) P := by
        refine integrable_finsetSum _ fun j hj => ?_
        have hj : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
        exact (hi j hj).bdd_mul ((hm j hj).mono (G.le j)).aestronglyMeasurable (c := 1)
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (h01 j ω).1]; exact (h01 j ω).2)
      have e1 : ∀ ω, (∑ j ∈ Finset.range (N + 1),
          (if j = k then S.indicator 1 else Sᶜ.indicator (ξ j) : Ω → ℝ) ω * Y j ω) =
          S.indicator (Y k) ω +
            Sᶜ.indicator (fun ω => ∑ j ∈ Finset.range (N + 1), ξ j ω * Y j ω) ω := by
        intro ω
        by_cases h : ω ∈ S
        · rw [Finset.sum_eq_single k]
          · simp [h]
          · intro j _ hj; simp [hj, h]
          · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
        · simp only [indicator_of_notMem h, zero_add,
            indicator_of_mem (show ω ∈ Sᶜ from h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = k
          · subst hj; simp [h, hξk]
          · simp [hj, h]
      have e2 : ∀ ω, snell P G N Y k ω = S.indicator (Y k) ω + Sᶜ.indicator c ω := by
        intro ω
        rw [snell_lt hk]
        by_cases h : ω ∈ S
        · have : c ω ≤ Y k ω := h
          simp [h, ← hc, this]
        · have : Y k ω ≤ c ω := (not_le.1 h).le
          simp [h, ← hc, this]
      simp_rw [e1, e2]
      have hcI : Integrable c P := integrable_condExp
      rw [integral_add ((hi k hk.le).indicator hSm').integrableOn
        (hcI.indicator hSm'.compl).integrableOn,
        integral_add ((hi k hk.le).indicator hSm').integrableOn
        (hI.indicator hSm'.compl).integrableOn]
      congr 1
      rw [setIntegral_indicator hSm'.compl, setIntegral_indicator hSm'.compl,
        ← hint _ (G.mono (Nat.le_succ k) _ (hA.inter hSm.compl)), hc,
        setIntegral_condExp (G.le k) (snell_int hi hk) (hA.inter hSm.compl)]

omit [IsProbabilityMeasure P] in
lemma ae_nonpos_of_setIntegral {g : Ω → ℝ} (hg : Integrable g P)
    (hm : MeasurableSet {ω | 0 < g ω}) (h : ∫ ω in {ω | 0 < g ω}, g ω ∂P ≤ 0) :
    ∀ᵐ ω ∂P, g ω ≤ 0 := by
  rw [← integral_indicator hm] at h
  have hnn : 0 ≤ ({ω | 0 < g ω}.indicator g) := indicator_nonneg fun ω hω => le_of_lt hω
  have h0 := (integral_eq_zero_iff_of_nonneg hnn (hg.indicator hm)).1
    (le_antisymm h (integral_nonneg hnn))
  filter_upwards [h0] with ω hω
  by_contra hc
  have hc : 0 < g ω := not_le.1 hc
  rw [indicator_of_mem (show ω ∈ {ω | 0 < g ω} from hc)] at hω
  exact hc.ne' hω

variable {S : ℕ → Ω → ℝ} {τ : ℝ}

/-- The lock on a finite grid, for trades bounded by one. -/
def GridLock (P : Measure Ω) (G : Filtration ℕ m0) (N : ℕ) (S : ℕ → Ω → ℝ) (τ : ℝ) : Prop :=
  ∀ ξ : ℕ → Ω → ℝ, (∀ j ≤ N, StronglyMeasurable[G j] (ξ j)) → (∀ j ω, |ξ j ω| ≤ 1) →
    (∀ ω, ∑ j ∈ Finset.range (N + 1), ξ j ω = 0) →
    -∫ ω, ∑ j ∈ Finset.range (N + 1), S j ω * ξ j ω ∂P ≤
      τ * ∫ ω, ∑ j ∈ Finset.range (N + 1), |ξ j ω| ∂P

omit [IsProbabilityMeasure P] in
lemma bdd_int {f g : Ω → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f P) (hb : ∀ ω, |f ω| ≤ C)
    (hg : Integrable g P) : Integrable (fun ω => f ω * g ω) P :=
  hg.bdd_mul hf (c := C) (Eventually.of_forall hb)

/-- The two envelopes do not cross. -/
lemma envelopes (hS : ∀ k ≤ N, StronglyMeasurable[G k] (S k)) (hi : ∀ k ≤ N, Integrable (S k) P)
    (hτ : 0 ≤ τ) (hL : GridLock P G N S τ) {k : ℕ} (hk : k ≤ N) :
    ∀ᵐ ω ∂P, snell P G N (fun j ω => S j ω - τ) k ω +
      snell P G N (fun j ω => -S j ω - τ) k ω ≤ 0 := by
  have hY1 : ∀ k ≤ N, StronglyMeasurable[G k] (fun ω => S k ω - τ) := fun k hk =>
    (hS k hk).sub stronglyMeasurable_const
  have hY2 : ∀ k ≤ N, StronglyMeasurable[G k] (fun ω => -S k ω - τ) := fun k hk =>
    (hS k hk).neg.sub stronglyMeasurable_const
  have hi1 : ∀ k ≤ N, Integrable (fun ω => S k ω - τ) P := fun k hk =>
    (hi k hk).sub (integrable_const _)
  have hi2 : ∀ k ≤ N, Integrable (fun ω => -S k ω - τ) P := fun k hk =>
    (hi k hk).neg.sub (integrable_const _)
  obtain ⟨ξ, xm, x01, x0, x1, xint⟩ := snell_plan hY1 hi1 hk
  obtain ⟨η, em, e01, e0, e1, eint⟩ := snell_plan hY2 hi2 hk
  set a := snell P G N (fun j ω => S j ω - τ) k
  set b := snell P G N (fun j ω => -S j ω - τ) k
  have ham : StronglyMeasurable[G k] a := snell_meas hY1 hk
  have hbm : StronglyMeasurable[G k] b := snell_meas hY2 hk
  have hai : Integrable a P := snell_int hi1 hk
  have hbi : Integrable b P := snell_int hi2 hk
  have hAk : MeasurableSet[G k] {ω | 0 < a ω + b ω} :=
    stronglyMeasurable_const.measurableSet_lt (ham.add hbm)
  set A := {ω | 0 < a ω + b ω} with hA
  have hAm : MeasurableSet A := G.le k _ hAk
  have hsumint : ∀ (ζ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ), (∀ j ≤ N, StronglyMeasurable[G j] (ζ j)) →
      (∀ j ω, |ζ j ω| ≤ 1) → (∀ j ≤ N, Integrable (Y j) P) →
      Integrable (fun ω => ∑ j ∈ Finset.range (N + 1), ζ j ω * Y j ω) P := by
    intro ζ Y hm hb hY
    refine integrable_finsetSum _ fun j hj => ?_
    have hj : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    exact bdd_int ((hm j hj).mono (G.le j)).aestronglyMeasurable (hb j) (hY j hj)
  have x1' : ∀ j ω, |ξ j ω| ≤ 1 := fun j ω => by rw [abs_of_nonneg (x01 j ω).1]; exact (x01 j ω).2
  have e1' : ∀ j ω, |η j ω| ≤ 1 := fun j ω => by rw [abs_of_nonneg (e01 j ω).1]; exact (e01 j ω).2
  refine ae_nonpos_of_setIntegral (hai.add hbi) hAm ?_
  -- before date `k` both plans are zero, so the trade below is adapted
  set X : ℕ → Ω → ℝ := fun j => A.indicator fun ω => η j ω - ξ j ω with hX
  have hXm : ∀ j ≤ N, StronglyMeasurable[G j] (X j) := by
    intro j hj
    by_cases hjk : j < k
    · have : X j = 0 := by ext ω; simp [hX, x0 j hjk, e0 j hjk]
      rw [this]; exact stronglyMeasurable_zero
    · exact ((em j hj).sub (xm j hj)).indicator (G.mono (not_lt.1 hjk) _ hAk)
  have hXb : ∀ j ω, |X j ω| ≤ 1 := by
    intro j ω
    by_cases h : ω ∈ A
    · simp only [hX, indicator_of_mem h]
      rw [abs_le]; constructor <;> linarith [(x01 j ω).1, (x01 j ω).2, (e01 j ω).1, (e01 j ω).2]
    · simp [hX, h]
  have hX0 : ∀ ω, ∑ j ∈ Finset.range (N + 1), X j ω = 0 := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [hX, indicator_of_mem h, Finset.sum_sub_distrib, x1, e1, sub_self]
    · simp [hX, h]
  have hlock := hL X hXm hXb hX0
  have hvol : ∫ ω, ∑ j ∈ Finset.range (N + 1), |X j ω| ∂P ≤
      ∫ ω, A.indicator (fun _ => (2 : ℝ)) ω ∂P := by
    refine integral_mono ?_ ((integrable_const _).indicator hAm) fun ω => ?_
    · refine integrable_finsetSum _ fun j hj => ?_
      have hj : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
      exact (Integrable.of_bound ((hXm j hj).mono (G.le j)).aestronglyMeasurable 1
        (Eventually.of_forall (hXb j))).abs
    · by_cases h : ω ∈ A
      · simp only [hX, indicator_of_mem h]
        calc _ ≤ ∑ j ∈ Finset.range (N + 1), (η j ω + ξ j ω) :=
              Finset.sum_le_sum fun j _ => by
                rw [abs_le]; constructor <;> linarith [(x01 j ω).1, (e01 j ω).1]
          _ = 2 := by rw [Finset.sum_add_distrib, x1, e1]; norm_num
      · simp [hX, h]
  have key : ∫ ω in A, (a ω + b ω) ∂P =
      -(∫ ω, ∑ j ∈ Finset.range (N + 1), S j ω * X j ω ∂P) -
        τ * ∫ ω, A.indicator (fun _ => (2 : ℝ)) ω ∂P := by
    rw [integral_add hai.integrableOn hbi.integrableOn, xint A hAk, eint A hAk,
      ← integral_add (hsumint ξ _ xm x1' hi1).integrableOn (hsumint η _ em e1' hi2).integrableOn,
      ← integral_indicator hAm, ← integral_neg, ← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ A
      · simp only [hX, indicator_of_mem h]
        have h1 : ∑ j ∈ Finset.range (N + 1), ξ j ω * (S j ω - τ) =
            ∑ j ∈ Finset.range (N + 1), S j ω * ξ j ω - τ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x1, one_mul, mul_comm]
        have h2 : ∑ j ∈ Finset.range (N + 1), η j ω * (-S j ω - τ) =
            -∑ j ∈ Finset.range (N + 1), S j ω * η j ω - τ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, e1, one_mul, mul_neg,
            Finset.sum_neg_distrib, mul_comm]
        simp_rw [h1, h2, mul_sub, Finset.sum_sub_distrib]
        ring
      · simp [hX, h]
    · have := hsumint X S hXm hXb hi
      simp_rw [mul_comm (S _ _)]
      exact this.neg
    · exact ((integrable_const _).indicator hAm).const_mul _
  change ∫ ω in A, (a ω + b ω) ∂P ≤ 0
  rw [key]
  have := mul_le_mul_of_nonneg_left hvol hτ
  linarith

/-- **Finite grid.** If every round trip on the dates `0, …, N` is locked, one integrable terminal
value has all its conditional expectations in the fee band. General probability space. -/
theorem grid_band (hS : ∀ k ≤ N, StronglyMeasurable[G k] (S k))
    (hi : ∀ k ≤ N, Integrable (S k) P) (hτ : 0 ≤ τ) (hL : GridLock P G N S τ) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[G N] Z ∧ Integrable Z P ∧
      ∀ k ≤ N, ∀ᵐ ω ∂P, |(P[Z | G k]) ω - S k ω| ≤ τ := by
  have hY1 : ∀ k ≤ N, StronglyMeasurable[G k] (fun ω => S k ω - τ) := fun k hk =>
    (hS k hk).sub stronglyMeasurable_const
  have hY2 : ∀ k ≤ N, StronglyMeasurable[G k] (fun ω => -S k ω - τ) := fun k hk =>
    (hS k hk).neg.sub stronglyMeasurable_const
  have hi1 : ∀ k ≤ N, Integrable (fun ω => S k ω - τ) P := fun k hk =>
    (hi k hk).sub (integrable_const _)
  have hi2 : ∀ k ≤ N, Integrable (fun ω => -S k ω - τ) P := fun k hk =>
    (hi k hk).neg.sub (integrable_const _)
  set a := snell P G N (fun j ω => S j ω - τ) with ha
  set b := snell P G N (fun j ω => -S j ω - τ) with hb
  have hab : ∀ k ≤ N, ∀ᵐ ω ∂P, a k ω + b k ω ≤ 0 := fun k hk => envelopes hS hi hτ hL hk
  have aS : ∀ k ≤ N, ∀ ω, S k ω - τ ≤ a k ω := fun k hk ω =>
    le_snell (Y := fun j ω => S j ω - τ) hk ω
  have bS : ∀ k ≤ N, ∀ ω, -S k ω - τ ≤ b k ω := fun k hk ω =>
    le_snell (Y := fun j ω => -S j ω - τ) hk ω
  suffices H : ∀ k ≤ N, ∃ Z : Ω → ℝ, StronglyMeasurable[G k] Z ∧ Integrable Z P ∧
      (∀ᵐ ω ∂P, a k ω ≤ Z ω ∧ Z ω ≤ -b k ω) ∧
      ∀ j ≤ k, ∀ᵐ ω ∂P, |(P[Z | G j]) ω - S j ω| ≤ τ by
    obtain ⟨Z, h1, h2, -, h3⟩ := H N le_rfl
    exact ⟨Z, h1, h2, h3⟩
  have last : ∀ k ≤ N, ∀ Z : Ω → ℝ, StronglyMeasurable[G k] Z → Integrable Z P →
      (∀ᵐ ω ∂P, a k ω ≤ Z ω ∧ Z ω ≤ -b k ω) → ∀ᵐ ω ∂P, |(P[Z | G k]) ω - S k ω| ≤ τ := by
    intro k hk Z hZ hZi h
    rw [condExp_of_stronglyMeasurable (G.le k) hZ hZi]
    filter_upwards [h] with ω hω
    rw [abs_le]; constructor <;> linarith [aS k hk ω, bS k hk ω, hω.1, hω.2]
  intro k
  induction k with
  | zero =>
    intro hk
    have h : ∀ᵐ ω ∂P, a 0 ω ≤ a 0 ω ∧ a 0 ω ≤ -b 0 ω := by
      filter_upwards [hab 0 hk] with ω hω; exact ⟨le_rfl, by linarith⟩
    refine ⟨a 0, snell_meas hY1 hk, snell_int hi1 hk, h, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact last 0 hk _ (snell_meas hY1 hk) (snell_int hi1 hk) h
  | succ k ih =>
    intro hk
    obtain ⟨Z, hZm, hZi, hZ, hZb⟩ := ih (by omega)
    have hkN : k < N := hk
    have am := snell_meas (P := P) hY1 hk
    have bm := snell_meas (P := P) hY2 hk
    have ai := snell_int (G := G) hi1 hk
    have bi := snell_int (G := G) hi2 hk
    rw [← ha] at am ai; rw [← hb] at bm bi
    set u := P[a (k + 1) | G k] with hu
    set v := P[b (k + 1) | G k] with hv
    have um : StronglyMeasurable[G k] u := stronglyMeasurable_condExp
    have vm : StronglyMeasurable[G k] v := stronglyMeasurable_condExp
    set l : Ω → ℝ := fun ω => max 0 (min 1 ((Z ω - u ω) / (-v ω - u ω))) with hl
    have lm : StronglyMeasurable[G k] l :=
      sm_max stronglyMeasurable_const (sm_min stronglyMeasurable_const
        (sm_div (hZm.sub um) (vm.neg.sub um)))
    have lb : ∀ ω, |l ω| ≤ 1 := fun ω => by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    set d : Ω → ℝ := fun ω => -b (k + 1) ω - a (k + 1) ω with hd
    have di : Integrable d P := bi.neg.sub ai
    have ldi : Integrable (l * d) P := bdd_int (lm.mono (G.le k)).aestronglyMeasurable lb di
    set Z' : Ω → ℝ := a (k + 1) + l * d with hZ'
    have hZ'm : StronglyMeasurable[G (k + 1)] Z' :=
      am.add ((lm.mono (G.mono (Nat.le_succ k))).mul (bm.neg.sub am))
    have hZ'i : Integrable Z' P := ai.add ldi
    have hZ'ab : ∀ᵐ ω ∂P, a (k + 1) ω ≤ Z' ω ∧ Z' ω ≤ -b (k + 1) ω := by
      filter_upwards [hab _ hk] with ω hω
      have h0 : 0 ≤ l ω := le_max_left _ _
      have h1 : l ω ≤ 1 := (le_abs_self _).trans (lb ω)
      have hd0 : 0 ≤ d ω := by simp only [hd]; linarith
      have e : Z' ω = a (k + 1) ω + l ω * d ω := rfl
      rw [e]
      refine ⟨by nlinarith, ?_⟩
      have : l ω * d ω ≤ d ω := by nlinarith
      simp only [hd] at this ⊢; linarith
    have hcond : P[Z' | G k] =ᵐ[P] Z := by
      have e1 : P[Z' | G k] =ᵐ[P] u + P[l * d | G k] := condExp_add ai ldi _
      have e2 : P[l * d | G k] =ᵐ[P] l * P[d | G k] :=
        condExp_mul_of_stronglyMeasurable_left lm ldi di
      have e3 : P[d | G k] =ᵐ[P] P[-b (k + 1) | G k] - u := condExp_sub bi.neg ai _
      have e4 : P[-b (k + 1) | G k] =ᵐ[P] -v := condExp_neg _ _
      filter_upwards [e1, e2, e3, e4, hZ] with ω h1 h2 h3 h4 h5
      have hua : u ω ≤ a k ω := condExp_le_snell hkN ω
      have hvb : v ω ≤ b k ω := condExp_le_snell hkN ω
      rw [h1, Pi.add_apply, h2, Pi.mul_apply, h3, Pi.sub_apply, h4, Pi.neg_apply]
      have huZ : u ω ≤ Z ω := hua.trans h5.1
      have hZv : Z ω ≤ -v ω := by linarith [h5.2]
      rcases (huZ.trans hZv).eq_or_lt with h | h
      · have : Z ω = u ω := le_antisymm (h ▸ hZv) huZ
        rw [← h, sub_self, mul_zero, add_zero, this]
      · have hpos : 0 < -v ω - u ω := by linarith
        have hle : (Z ω - u ω) / (-v ω - u ω) ≤ 1 := by rw [div_le_one hpos]; linarith
        have h0 : 0 ≤ (Z ω - u ω) / (-v ω - u ω) := div_nonneg (by linarith) hpos.le
        simp only [hl]
        rw [min_eq_right hle, max_eq_right h0, div_mul_cancel₀ _ hpos.ne']; ring
    refine ⟨Z', hZ'm, hZ'i, hZ'ab, fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact last _ hk _ hZ'm hZ'i hZ'ab
    · have hj : j ≤ k := by omega
      have h1 : P[Z' | G j] =ᵐ[P] P[Z | G j] :=
        (condExp_condExp_of_le (G.mono hj) (G.le k)).symm.trans (condExp_congr_ae hcond)
      filter_upwards [h1, hZb j hj] with ω h2 h3
      rw [h2]; exact h3

end discrete

/-! ### C. General time index: simple round trips -/

section general

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} [LinearOrder ι]

/-- A simple round trip: bounded trades at finitely many deterministic dates, each known at its date,
that sum to zero. -/
structure RoundTrip (F : Filtration ι m0) where
  /-- the trading dates -/
  times : Finset ι
  /-- the trade at each date -/
  trade : ι → Ω → ℝ
  adapted : ∀ t ∈ times, StronglyMeasurable[F t] (trade t)
  bounded : ∃ C, ∀ t ∈ times, ∀ ω, |trade t ω| ≤ C
  closed : ∀ ω, ∑ t ∈ times, trade t ω = 0

variable {F : Filtration ι m0}

/-- Expected gain `-E ∫ S dX`. -/
noncomputable def gain (P : Measure Ω) (S : ι → Ω → ℝ) (X : RoundTrip F) : ℝ :=
  -∫ ω, ∑ t ∈ X.times, S t ω * X.trade t ω ∂P

/-- Expected volume `E|X|_T`. -/
noncomputable def volume (P : Measure Ω) (X : RoundTrip F) : ℝ :=
  ∫ ω, ∑ t ∈ X.times, |X.trade t ω| ∂P

/-- The strategy `wX`. -/
def RoundTrip.scale (w : ℝ) (X : RoundTrip F) : RoundTrip F where
  times := X.times
  trade := fun t ω => w * X.trade t ω
  adapted := fun t ht => (X.adapted t ht).const_mul w
  bounded := by
    obtain ⟨C, hC⟩ := X.bounded
    exact ⟨|w| * C, fun t ht ω => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC t ht ω) (abs_nonneg w)⟩
  closed := fun ω => by rw [← Finset.mul_sum, X.closed, mul_zero]

/-- The printed definition of "locked": the right derivative at `w = 0` of expected gain minus
expected charge at size `wX` is at most zero. -/
def Locked (P : Measure Ω) (S : ι → Ω → ℝ) (τ : ℝ) (X : RoundTrip F) : Prop :=
  ∃ d ≤ 0, HasDerivWithinAt (fun w => gain P S (X.scale w) - τ * volume P (X.scale w)) d (Ici 0) 0

lemma gain_scale (P : Measure Ω) (S : ι → Ω → ℝ) (X : RoundTrip F) (w : ℝ) :
    gain P S (X.scale w) = w * gain P S X := by
  simp only [gain, RoundTrip.scale]
  rw [mul_neg, ← integral_const_mul]
  congr 2; ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring

lemma volume_scale (P : Measure Ω) (X : RoundTrip F) (w : ℝ) :
    volume P (X.scale w) = |w| * volume P X := by
  simp only [volume, RoundTrip.scale]
  rw [← integral_const_mul]
  congr 1; ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => abs_mul _ _

lemma volume_nonneg (P : Measure Ω) (X : RoundTrip F) : 0 ≤ volume P X :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem locked_iff {P : Measure Ω} {S : ι → Ω → ℝ} {τ : ℝ} {X : RoundTrip F} :
    Locked P S τ X ↔ gain P S X ≤ τ * volume P X := by
  have h : HasDerivWithinAt (fun w => gain P S (X.scale w) - τ * volume P (X.scale w))
      (gain P S X - τ * volume P X) (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun w : ℝ => w * (gain P S X - τ * volume P X))
        (1 * (gain P S X - τ * volume P X)) (Ici 0) 0 :=
      (hasDerivWithinAt_id _ _).mul_const _
    rw [one_mul] at h1
    refine h1.congr (fun w hw => ?_) ?_
    · rw [gain_scale, volume_scale, abs_of_nonneg hw]; ring
    · simp [gain_scale, volume_scale]
  constructor
  · rintro ⟨d, hd, hd'⟩
    have := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hd' h
    linarith
  · intro h'; exact ⟨_, by linarith, h⟩

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : ι → Ω → ℝ} {τ : ℝ}

lemma trade_int (X : RoundTrip F) {t : ι} (ht : t ∈ X.times) : Integrable (X.trade t) P := by
  obtain ⟨C, hC⟩ := X.bounded
  exact Integrable.of_bound ((X.adapted t ht).mono (F.le t)).aestronglyMeasurable C
    (Eventually.of_forall (hC t ht))

omit [IsProbabilityMeasure P] in
lemma mul_trade_int (X : RoundTrip F) {t : ι} (ht : t ∈ X.times) {g : Ω → ℝ}
    (hg : Integrable g P) : Integrable (fun ω => g ω * X.trade t ω) P := by
  obtain ⟨C, hC⟩ := X.bounded
  simp_rw [mul_comm (g _)]
  exact bdd_int ((X.adapted t ht).mono (F.le t)).aestronglyMeasurable (hC t ht) hg

/-- A round trip earns nothing on a martingale. -/
lemma gain_martingale [OrderTop ι] {M : ι → Ω → ℝ} (hM : Martingale M F P) (X : RoundTrip F) :
    gain P M X = 0 := by
  have h1 : ∀ t ∈ X.times, ∫ ω, M t ω * X.trade t ω ∂P = ∫ ω, M ⊤ ω * X.trade t ω ∂P := by
    intro t ht
    have hi := mul_trade_int (P := P) X ht (hM.integrable ⊤)
    rw [← integral_condExp (F.le t) (f := fun ω => M ⊤ ω * X.trade t ω)]
    refine integral_congr_ae ?_
    have h2 : P[M ⊤ * X.trade t | F t] =ᵐ[P] P[M ⊤ | F t] * X.trade t :=
      condExp_mul_of_stronglyMeasurable_right (X.adapted t ht) hi (hM.integrable ⊤)
    filter_upwards [h2, hM.condExp_ae_eq (le_top (a := t))] with ω h3 h4
    exact (by rw [h3, Pi.mul_apply, h4] :
      (P[M ⊤ * X.trade t | F t]) ω = M t ω * X.trade t ω).symm
  rw [gain, integral_finsetSum _ fun t ht => mul_trade_int X ht (hM.integrable t),
    Finset.sum_congr rfl h1,
    ← integral_finsetSum _ fun t ht => mul_trade_int X ht (hM.integrable ⊤)]
  simp_rw [← Finset.mul_sum, X.closed]
  simp

/-- A martingale at distance at most `τ` locks every round trip at the rate `τ`. -/
theorem gain_le_of_band [OrderTop ι] (hi : ∀ t, Integrable (S t) P) {M : ι → Ω → ℝ}
    (hM : Martingale M F P) (hb : ∀ t, ∀ᵐ ω ∂P, |M t ω - S t ω| ≤ τ) (X : RoundTrip F) :
    gain P S X ≤ τ * volume P X := by
  have h0 := gain_martingale hM X
  have hS := integrable_finsetSum X.times fun t ht => mul_trade_int (P := P) X ht (hi t)
  have hMi := integrable_finsetSum X.times fun t ht =>
    mul_trade_int (P := P) X ht (hM.integrable t)
  have e : gain P S X = ∫ ω, (∑ t ∈ X.times, M t ω * X.trade t ω -
      ∑ t ∈ X.times, S t ω * X.trade t ω) ∂P := by
    rw [integral_sub hMi hS]
    simp only [gain] at h0 ⊢; linarith
  rw [e, volume, ← integral_const_mul]
  refine integral_mono_ae (hMi.sub hS) ((integrable_finsetSum _ fun t ht =>
    (trade_int X ht).abs).const_mul _) ?_
  have hb' : ∀ᵐ ω ∂P, ∀ t ∈ X.times, |M t ω - S t ω| ≤ τ :=
    (ae_ball_iff X.times.countable_toSet).2 fun t _ => hb t
  filter_upwards [hb'] with ω hω
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [← sub_mul]
  calc _ ≤ |(M t ω - S t ω) * X.trade t ω| := le_abs_self _
    _ = |M t ω - S t ω| * |X.trade t ω| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hω t ht) (abs_nonneg _)

/-- Finitely many dates: one integrable terminal value serves all of them. -/
lemma finite_dates [OrderTop ι] (hS : StronglyAdapted F S) (hi : ∀ t, Integrable (S t) P)
    (hτ : 0 ≤ τ) (hL : ∀ X : RoundTrip F, gain P S X ≤ τ * volume P X) (s : Finset ι) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[F ⊤] Z ∧ Integrable Z P ∧
      ∀ t ∈ insert ⊤ s, ∀ᵐ ω ∂P, |(P[Z | F t]) ω - S t ω| ≤ τ := by
  classical
  set s' := insert ⊤ s with hs'
  obtain ⟨N, hN⟩ : ∃ N, s'.card = N + 1 :=
    ⟨s'.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨⊤, by simp [hs']⟩)).symm⟩
  set e := s'.orderEmbOfFin hN
  set t : ℕ → ι := fun k => if h : k < N + 1 then e ⟨k, h⟩ else ⊤ with ht
  have htm : Monotone t := by
    intro i j hij
    simp only [ht]
    by_cases hj : j < N + 1
    · rw [dite_eq_left hj, dite_eq_left (hij.trans_lt hj)]; exact e.monotone hij
    · rw [dite_eq_right hj]; exact le_top
  have hinj : Set.InjOn t (Finset.range (N + 1) : Set ℕ) := by
    intro i hi j hj h
    have hi : i < N + 1 := by simpa using hi
    have hj : j < N + 1 := by simpa using hj
    simp only [ht, dite_eq_left hi, dite_eq_left hj] at h
    exact congrArg Fin.val (e.injective h)
  have himg : (Finset.range (N + 1)).image t = s' := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk : k < N + 1 := by simpa using hk
      simp only [ht, dite_eq_left hk]; exact Finset.orderEmbOfFin_mem _ _ _
    · intro hx
      have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, by simpa using k.2, by simp only [ht, dite_eq_left k.2]⟩
  have htop : t N = ⊤ := by
    have : (⊤ : ι) ∈ (Finset.range (N + 1)).image t := by rw [himg]; simp [hs']
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 this
    have hk : k ≤ N := by simpa [Nat.lt_succ_iff] using hk
    exact top_le_iff.1 (hk' ▸ htm hk)
  set G : Filtration ℕ m0 := ⟨fun k => F (t k), fun i j h => F.mono (htm h), fun k => F.le _⟩
  have hGL : GridLock P G N (fun k => S (t k)) τ := by
    intro ξ hξ hb h0
    set idx := Function.invFunOn t (Finset.range (N + 1) : Set ℕ)
    have hidx : ∀ k ∈ Finset.range (N + 1), idx (t k) = k := fun k hk =>
      hinj.leftInvOn_invFunOn (by exact_mod_cast hk)
    let X : RoundTrip F :=
      { times := (Finset.range (N + 1)).image t
        trade := fun i => ξ (idx i)
        adapted := by
          intro i hi
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
          show StronglyMeasurable[F (t k)] (ξ (idx (t k)))
          rw [hidx k hk]; exact hξ k (by simpa [Nat.lt_succ_iff] using hk)
        bounded := ⟨1, fun i _ ω => hb _ ω⟩
        closed := by
          intro ω
          rw [Finset.sum_image hinj, ← h0 ω]
          exact Finset.sum_congr rfl fun k hk => by rw [hidx k hk] }
    have h := hL X
    have e1 : gain P S X = -∫ ω, ∑ j ∈ Finset.range (N + 1), S (t j) ω * ξ j ω ∂P := by
      simp only [gain, X]
      congr 2; ext ω
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun k hk => by rw [hidx k hk]
    have e2 : volume P X = ∫ ω, ∑ j ∈ Finset.range (N + 1), |ξ j ω| ∂P := by
      simp only [volume, X]
      congr 1; ext ω
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun k hk => by rw [hidx k hk]
    rwa [e1, e2] at h
  obtain ⟨Z, hZ, hZi, hZb⟩ := grid_band (G := G) (fun k _ => hS (t k)) (fun k _ => hi (t k)) hτ hGL
  refine ⟨Z, by have := hZ; rwa [show (G N : MeasurableSpace Ω) = F ⊤ by
    change F (t N) = _; rw [htop]] at this, hZi, fun x hx => ?_⟩
  rw [← himg] at hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  exact hZb k (by simpa [Nat.lt_succ_iff] using hk)

lemma setIntegral_inner (z : Lp ℝ 2 P) {A : Set Ω} (hA : MeasurableSet A) :
    inner ℝ (indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℝ)) z = ∫ ω in A, z ω ∂P :=
  L2.inner_indicatorConstLp_one hA (measure_ne_top P A) z

/-- **Proposition `cts_lock`, first statement, simple strategies.** For any linearly ordered set of
dates with a last date and any probability space, every simple round trip is locked at the rate `τ` if
and only if some `P`-martingale stays within `τ` of the price. -/
theorem lock_iff_martingale [OrderTop ι] (hS : StronglyAdapted F S) (hi : ∀ t, Integrable (S t) P)
    (hτ : 0 ≤ τ) :
    (∀ X : RoundTrip F, Locked P S τ X) ↔
      ∃ M : ι → Ω → ℝ, Martingale M F P ∧ ∀ t, ∀ᵐ ω ∂P, |M t ω - S t ω| ≤ τ := by
  classical
  simp_rw [locked_iff]
  refine ⟨fun hL => ?_, fun ⟨M, hM, hb⟩ X => gain_le_of_band hi hM hb X⟩
  -- the admissible terminal corrections for the dates `s`
  set C : Finset ι → Set (Lp ℝ 2 P) := fun s =>
    {z | (∀ A, MeasurableSet A → |∫ ω in A, z ω ∂P| ≤ τ * P.real A) ∧
      ∀ t ∈ s, ∀ A, MeasurableSet[F t] A →
        |(∫ ω in A, z ω ∂P) + ∫ ω in A, (S ⊤ ω - S t ω) ∂P| ≤ τ * P.real A} with hC
  have pos_part : ∀ (m : MeasurableSpace Ω) (hm : m ≤ m0) (g : Ω → ℝ), StronglyMeasurable[m] g →
      Integrable g P → (∀ A, MeasurableSet[m] A → |∫ ω in A, g ω ∂P| ≤ τ * P.real A) →
      ∀ᵐ ω ∂P, |g ω| ≤ τ := by
    intro m hm g hg hgi hA
    have key : ∀ f : Ω → ℝ, StronglyMeasurable[m] f → Integrable f P →
        (∀ A, MeasurableSet[m] A → ∫ ω in A, f ω ∂P ≤ τ * P.real A) → ∀ᵐ ω ∂P, f ω - τ ≤ 0 := by
      intro f hf hfi h
      have hAm : MeasurableSet[m] {ω | 0 < f ω - τ} :=
        stronglyMeasurable_const.measurableSet_lt (hf.sub stronglyMeasurable_const)
      refine ae_nonpos_of_setIntegral (hfi.sub (integrable_const _)) (hm _ hAm) ?_
      have := h _ hAm
      rw [integral_sub hfi.integrableOn (integrable_const _).integrableOn]
      simp only [setIntegral_const, smul_eq_mul]
      linarith [mul_comm τ (P.real {ω | 0 < f ω - τ})]
    have h1 := key g hg hgi fun A h => (le_abs_self _).trans (hA A h)
    have h2 := key (fun ω => -g ω) hg.neg hgi.neg fun A h => by
      rw [integral_neg]; exact (neg_le_abs _).trans (hA A h)
    filter_upwards [h1, h2] with ω h3 h4
    rw [abs_le]; constructor <;> linarith
  have zint : ∀ z : Lp ℝ 2 P, Integrable z P := fun z => (Lp.memLp z).integrable one_le_two
  have hex : ∃ z, ∀ s, z ∈ C s := by
    refine directed_inter_nonempty (C := C) (R := τ) ?_ ?_ ?_ ?_ ?_
    · intro s s'
      refine ⟨s ∪ s', fun z hz => ⟨⟨hz.1, fun t ht => hz.2 t (Finset.mem_union_left _ ht)⟩,
        ⟨hz.1, fun t ht => hz.2 t (Finset.mem_union_right _ ht)⟩⟩⟩
    · -- nonempty: the finite-date theorem
      intro s
      obtain ⟨Z, hZ, hZi, hZb⟩ := finite_dates hS hi hτ hL s
      have hb : ∀ᵐ ω ∂P, |Z ω - S ⊤ ω| ≤ τ := by
        have := hZb ⊤ (by simp)
        rwa [condExp_of_stronglyMeasurable (F.le ⊤) hZ hZi] at this
      have hmem : MemLp (fun ω => Z ω - S ⊤ ω) 2 P :=
        MemLp.of_bound (hZi.sub (hi ⊤)).aestronglyMeasurable τ hb
      have hzi : Integrable (fun ω => Z ω - S ⊤ ω) P := hZi.sub (hi ⊤)
      have bd : ∀ g : Ω → ℝ, (∀ᵐ ω ∂P, |g ω| ≤ τ) → ∀ A : Set Ω, |∫ ω in A, g ω ∂P| ≤ τ * P.real A :=
        fun g hg A => by
          have := norm_setIntegral_le_of_norm_le_const_ae' (f := g) (C := τ) (measure_lt_top P A)
            (hg.mono fun ω h _ => h)
          exact this
      have ez : ∀ A : Set Ω, ∫ ω in A, (hmem.toLp _) ω ∂P = ∫ ω in A, (Z ω - S ⊤ ω) ∂P := fun A =>
        integral_congr_ae (ae_restrict_of_ae hmem.coeFn_toLp)
      refine ⟨hmem.toLp _, fun A _ => ?_, fun t ht A hA => ?_⟩
      · rw [ez]; exact bd _ hb A
      · have h0 : ∫ ω in A, (Z ω - S ⊤ ω + (S ⊤ ω - S t ω)) ∂P = _ :=
          integral_add hzi.integrableOn (g := fun ω => S ⊤ ω - S t ω)
            ((hi ⊤).sub (hi t)).integrableOn
        rw [ez, ← h0]
        have h1 : ∫ ω in A, (Z ω - S ⊤ ω + (S ⊤ ω - S t ω)) ∂P =
            ∫ ω in A, ((P[Z | F t]) ω - S t ω) ∂P := by
          rw [integral_sub integrable_condExp.integrableOn (hi t).integrableOn,
            setIntegral_condExp (F.le t) hZi hA, ← integral_sub hZi.integrableOn (hi t).integrableOn]
          congr 1; ext ω; ring
        rw [h1]
        exact bd _ (hZb t (Finset.mem_insert_of_mem ht)) A
    · -- closed
      intro s
      have hc : ∀ A, MeasurableSet A → Continuous fun z : Lp ℝ 2 P => ∫ ω in A, z ω ∂P := by
        intro A hA
        simp_rw [← setIntegral_inner _ hA]
        exact continuous_const.inner continuous_id
      simp only [hC, ofPred_and, ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun A => isClosed_iInter fun hA =>
        isClosed_le (hc A hA).abs continuous_const) (isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_iInter fun A => isClosed_iInter fun hA =>
        isClosed_le ((hc A (F.le t A hA)).add continuous_const).abs continuous_const)
    · -- convex
      intro s z hz z' hz' p q hp hq hpq
      have el : ∀ A, MeasurableSet A → ∫ ω in A, (p • z + q • z' : Lp ℝ 2 P) ω ∂P =
          p * ∫ ω in A, z ω ∂P + q * ∫ ω in A, z' ω ∂P := by
        intro A hA
        rw [← setIntegral_inner _ hA, ← setIntegral_inner _ hA, ← setIntegral_inner _ hA,
          inner_add_right, inner_smul_right, inner_smul_right]
      have cv : ∀ x y c R : ℝ, |x + c| ≤ R → |y + c| ≤ R → |p * x + q * y + c| ≤ R := by
        intro x y c R hx hy
        have : p * x + q * y + c = p * (x + c) + q * (y + c) := by
          linear_combination (-c) * hpq
        rw [this]
        rw [abs_le] at hx hy ⊢
        constructor <;> nlinarith
      refine ⟨fun A hA => ?_, fun t ht A hA => ?_⟩
      · rw [el A hA]
        simpa using cv _ _ 0 _ (by simpa using hz.1 A hA) (by simpa using hz'.1 A hA)
      · rw [el A (F.le t A hA)]
        exact cv _ _ _ _ (hz.2 t ht A hA) (hz'.2 t ht A hA)
    · -- bounded
      intro s z hz
      have h := pos_part m0 le_rfl z (Lp.stronglyMeasurable z) (zint z) hz.1
      have := Lp.norm_le_of_ae_bound (p := 2) (f := z) hτ (h.mono fun ω h => h)
      simpa [measureUnivNNReal] using this
  obtain ⟨z, hz⟩ := hex
  -- the martingale closed by `S_T + z`
  have hZi : Integrable (fun ω => S ⊤ ω + z ω) P := (hi ⊤).add (zint z)
  refine ⟨fun t => P[fun ω => S ⊤ ω + z ω | F t], martingale_condExp _ F P, fun t => ?_⟩
  refine pos_part (F t) (F.le t) _ (stronglyMeasurable_condExp.sub (hS t))
    (integrable_condExp.sub (hi t)) fun A hA => ?_
  have h := (hz {t}).2 t (by simp) A hA
  rw [integral_sub integrable_condExp.integrableOn (hi t).integrableOn,
    setIntegral_condExp (F.le t) hZi hA, integral_add (hi ⊤).integrableOn (zint z).integrableOn]
  rw [integral_sub (hi ⊤).integrableOn (hi t).integrableOn] at h
  convert h using 2; ring

/-- **Beliefs.** If strategy `k` is valued under its own law `Q k`, all round trips of all strategies
are locked if and only if for every `k` some `Q k`-martingale lies in the band. -/
theorem beliefs [OrderTop ι] {κ : Type*} {Q : κ → Measure Ω} [∀ k, IsProbabilityMeasure (Q k)]
    (hS : StronglyAdapted F S) (hi : ∀ k t, Integrable (S t) (Q k)) (hτ : 0 ≤ τ) :
    (∀ k, ∀ X : RoundTrip F, Locked (Q k) S τ X) ↔
      ∀ k, ∃ M : ι → Ω → ℝ, Martingale M F (Q k) ∧ ∀ t, ∀ᵐ ω ∂(Q k), |M t ω - S t ω| ≤ τ :=
  forall_congr' fun k => lock_iff_martingale hS (hi k) hτ

/-- Uniform distance `sup_t ‖S_t - M_t‖_∞` in `[0,∞]`. -/
noncomputable def bandDist (P : Measure Ω) (S M : ι → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ t, eLpNormEssSup (fun ω => S t ω - M t ω) P

omit [IsProbabilityMeasure P] [LinearOrder ι] in
lemma bandDist_le {M : ι → Ω → ℝ} {d : ℝ} (hb : ∀ t, ∀ᵐ ω ∂P, |M t ω - S t ω| ≤ d) :
    bandDist P S M ≤ ENNReal.ofReal d := by
  refine iSup_le fun t => ?_
  refine eLpNormEssSup_le_of_ae_bound ((hb t).mono fun ω h => ?_)
  rw [Real.norm_eq_abs, abs_sub_comm]; exact h

omit [IsProbabilityMeasure P] [LinearOrder ι] in
lemma band_of_bandDist {M : ι → Ω → ℝ} (h : bandDist P S M ≠ ⊤) (t : ι) :
    ∀ᵐ ω ∂P, |M t ω - S t ω| ≤ (bandDist P S M).toReal := by
  have h1 : eLpNormEssSup (fun ω => S t ω - M t ω) P ≤ bandDist P S M :=
    le_iSup (fun t => eLpNormEssSup (fun ω => S t ω - M t ω) P) t
  filter_upwards [ae_le_eLpNormEssSup (f := fun ω => S t ω - M t ω) (μ := P)] with ω hω
  have h2 := ENNReal.toReal_mono h (hω.trans h1)
  rw [abs_sub_comm]
  simpa using h2

lemma volume_zero_gain {X : RoundTrip F} (h : volume P X = 0) : gain P S X = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg
    (fun ω => Finset.sum_nonneg fun t _ => abs_nonneg (X.trade t ω))
    (integrable_finsetSum _ fun t ht => (trade_int (P := P) X ht).abs)).1 h
  have : ∫ ω, ∑ t ∈ X.times, S t ω * X.trade t ω ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1] with ω hω
    refine Finset.sum_eq_zero fun t ht => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => abs_nonneg (X.trade t ω)).1 hω t ht
    rw [abs_eq_zero.1 this, mul_zero]
  rw [gain, this, neg_zero]

/-- **Proposition `cts_lock`, the formula, simple strategies.** The supremum of the unit profit of
round trips equals the least uniform distance from the price to the `P`-martingales, and that least
distance is attained. Both sides are in `[0,∞]`; they are `∞` together. -/
theorem lock_duality [OrderTop ι] (hS : StronglyAdapted F S) (hi : ∀ t, Integrable (S t) P) :
    IsLeast {d : ℝ≥0∞ | ∃ M : ι → Ω → ℝ, Martingale M F P ∧ d = bandDist P S M}
      (⨆ X : RoundTrip F, ENNReal.ofReal (gain P S X / volume P X)) := by
  set ℓ := ⨆ X : RoundTrip F, ENNReal.ofReal (gain P S X / volume P X) with hℓ
  have lower : ∀ M : ι → Ω → ℝ, Martingale M F P → ℓ ≤ bandDist P S M := by
    intro M hM
    by_cases h : bandDist P S M = ⊤
    · rw [h]; exact le_top
    refine iSup_le fun X => ?_
    have h1 := gain_le_of_band hi hM (band_of_bandDist h) X
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rcases (volume_nonneg P X).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact ENNReal.toReal_nonneg
    · exact (div_le_iff₀ h0).2 h1
  refine ⟨?_, by rintro _ ⟨M, hM, rfl⟩; exact lower M hM⟩
  by_cases hf : ℓ = ⊤
  · exact ⟨0, martingale_zero ℝ F P,
      le_antisymm (lower 0 (martingale_zero ℝ F P)) (hf ▸ le_top)⟩
  have hL : ∀ X : RoundTrip F, Locked P S ℓ.toReal X := by
    intro X
    rw [locked_iff]
    rcases (volume_nonneg P X).eq_or_lt with h0 | h0
    · rw [volume_zero_gain h0.symm, ← h0, mul_zero]
    · rw [← div_le_iff₀ h0]
      exact (ENNReal.ofReal_le_iff_le_toReal hf).1
        (le_iSup (fun X : RoundTrip F => ENNReal.ofReal (gain P S X / volume P X)) X)
  obtain ⟨M, hM, hb⟩ := (lock_iff_martingale hS hi ENNReal.toReal_nonneg).1 hL
  refine ⟨M, hM, le_antisymm (lower M hM) ?_⟩
  have := bandDist_le hb
  rwa [ENNReal.ofReal_toReal hf] at this

omit [IsProbabilityMeasure P] in
/-- The same supremum over ratios in `ℝ` with positive volume, as printed (when it is finite and
some round trip trades). -/
theorem unit_profit_isLUB (hne : ∃ X : RoundTrip F, 0 < volume P X)
    (hf : (⨆ X : RoundTrip F, ENNReal.ofReal (gain P S X / volume P X)) ≠ ⊤) :
    IsLUB {r : ℝ | ∃ X : RoundTrip F, 0 < volume P X ∧ r = gain P S X / volume P X}
      (⨆ X : RoundTrip F, ENNReal.ofReal (gain P S X / volume P X)).toReal := by
  constructor
  · rintro _ ⟨X, -, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hf).1
      (le_iSup (fun X : RoundTrip F => ENNReal.ofReal (gain P S X / volume P X)) X)
  · intro r hr
    have hr0 : 0 ≤ r := by
      obtain ⟨X, hX⟩ := hne
      have h1 := hr ⟨X, hX, rfl⟩
      have h2 := hr ⟨X.scale (-1), by rw [volume_scale]; simpa using hX, rfl⟩
      rw [gain_scale, volume_scale, abs_neg, abs_one, one_mul, neg_one_mul, neg_div] at h2
      linarith
    refine ENNReal.toReal_le_of_le_ofReal hr0 (iSup_le fun X => ENNReal.ofReal_le_ofReal ?_)
    rcases (volume_nonneg P X).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact hr0
    · exact hr ⟨X, h0, rfl⟩

end general

/-- On `[0,T]`, with right-continuous paths, "for each `t` almost surely" is "almost surely for all
`t`". -/
theorem band_all_times {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ} (hT : 0 ≤ T)
    {S M : Icc (0 : ℝ) T → Ω → ℝ} {τ : ℝ}
    (hS : ∀ ω t, ContinuousWithinAt (fun s => S s ω) (Ioi t) t)
    (hM : ∀ ω t, ContinuousWithinAt (fun s => M s ω) (Ioi t) t)
    (hb : ∀ t, ∀ᵐ ω ∂P, |M t ω - S t ω| ≤ τ) : ∀ᵐ ω ∂P, ∀ t, |M t ω - S t ω| ≤ τ := by
  set top : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have h : ∀ᵐ ω ∂P, ∀ t ∈ insert top D, |M t ω - S t ω| ≤ τ :=
    (ae_ball_iff (hDc.insert top)).2 fun t _ => hb t
  filter_upwards [h] with ω hω t
  rcases eq_or_lt_of_le (show t ≤ top from t.2.2) with rfl | ht
  · exact hω _ (mem_insert _ _)
  · have hcl : t ∈ closure (D ∩ Ioi t) := by
      have h1 : t ∈ closure (Ioi t) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have ht' : (t : ℝ) < T := ht
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        refine ⟨⟨min T (t + ε / 2), le_min hT (by linarith), min_le_left _ _⟩, ?_, ?_⟩
        · have : (t : ℝ) < min T (t + ε / 2) := lt_min ht' (by linarith)
          exact this
        · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg]
          · have := min_le_right T ((t : ℝ) + ε / 2)
            simp only; linarith
          · exact sub_nonneg.2 (le_min ht'.le (by linarith : (t : ℝ) ≤ t + ε / 2))
      rw [inter_comm]
      exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioi) isClosed_closure h1
    have hcont : ContinuousWithinAt (fun s => |M s ω - S s ω|) (D ∩ Ioi t) t :=
      (((hM ω t).sub (hS ω t)).abs).mono inter_subset_right
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs =>
      hω s (mem_insert_of_mem _ hs.1))

/-! ### D. One belief: no arbitrage is weaker than the lock -/

section example_one_belief

/-- `P(true) = 0.9`, `P(false) = 0.1`. -/
noncomputable def Pex : Measure Bool :=
  ENNReal.ofReal 0.9 • Measure.dirac true + ENNReal.ofReal 0.1 • Measure.dirac false

/-- `Q(true) = Q(false) = 1/2`. -/
noncomputable def Qex : Measure Bool :=
  ENNReal.ofReal 0.5 • Measure.dirac true + ENNReal.ofReal 0.5 • Measure.dirac false

instance : IsProbabilityMeasure Pex := ⟨by
  simp only [Pex, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

instance : IsProbabilityMeasure Qex := ⟨by
  simp only [Qex, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

lemma int_Pex (f : Bool → ℝ) : ∫ ω, f ω ∂Pex = 0.9 * f true + 0.1 * f false := by
  rw [Pex, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp

lemma int_Qex (f : Bool → ℝ) : ∫ ω, f ω ∂Qex = 0.5 * f true + 0.5 * f false := by
  rw [Qex, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]
  simp

/-- Nothing is known at date 0, everything at date 1. -/
def Fex : Filtration (Fin 2) (⊤ : MeasurableSpace Bool) where
  seq i := if i = 0 then ⊥ else ⊤
  mono' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  le' _ := le_top

/-- `S₀ = 0`, `S₁ = ±1`. -/
def Sex : Fin 2 → Bool → ℝ := fun i ω => if i = 0 then 0 else if ω then 1 else -1

lemma Sex_adapted : StronglyAdapted Fex Sex := by
  intro i
  fin_cases i
  · exact stronglyMeasurable_const
  · exact (measurable_from_top (f := Sex 1)).stronglyMeasurable

/-- Buy one unit at date 0, sell it at date 1. -/
def Xex : RoundTrip Fex where
  times := Finset.univ
  trade := fun i _ => if i = 0 then 1 else -1
  adapted := fun _ _ => stronglyMeasurable_const
  bounded := ⟨1, fun i _ _ => by split_ifs <;> simp⟩
  closed := fun ω => by simp [Fin.sum_univ_two]

/-- Net gain of a round trip on one path at the fee rate `τ`. -/
def pathNet (τ : ℝ) (X : RoundTrip Fex) (ω : Bool) : ℝ :=
  -(∑ t ∈ X.times, Sex t ω * X.trade t ω) - τ * ∑ t ∈ X.times, |X.trade t ω|

/-- **The one-belief example.** `S₀ = 0`, `S₁ = 1` with probability `0.9` and `-1` otherwise,
`τ = 0.1`. (i) No arbitrage: no round trip is nonnegative net of fees in both states and positive in
one. (ii) An equivalent law has a martingale in the band. (iii) One round trip has gain `0.8` and
charge `0.2`. (iv) So not every round trip is locked and no `P`-martingale lies in the band. -/
theorem one_belief_example :
    (∀ X : RoundTrip Fex, (∀ ω, 0 ≤ pathNet 0.1 X ω) → ∀ ω, pathNet 0.1 X ω = 0) ∧
    (Qex ≪ Pex ∧ Pex ≪ Qex ∧ ∃ M : Fin 2 → Bool → ℝ, Martingale M Fex Qex ∧
      ∀ t ω, |M t ω - Sex t ω| ≤ 0.1) ∧
    (gain Pex Sex Xex = 0.8 ∧ 0.1 * volume Pex Xex = 0.2) ∧
    (¬ Locked Pex Sex 0.1 Xex ∧
      ¬ ∃ M : Fin 2 → Bool → ℝ, Martingale M Fex Pex ∧ ∀ t, ∀ᵐ ω ∂Pex, |M t ω - Sex t ω| ≤ 0.1) := by
  have hg : gain Pex Sex Xex = 0.8 := by
    rw [gain, int_Pex]; simp [Xex, Sex, Fin.sum_univ_two]; norm_num
  have hv : volume Pex Xex = 2 := by
    rw [volume, int_Pex]; simp [Xex, Fin.sum_univ_two]; norm_num
  have hnl : ¬ Locked Pex Sex 0.1 Xex := by rw [locked_iff, hg, hv]; norm_num
  have ac : ∀ a b c d : ℝ, 0 < a → 0 < b →
      (ENNReal.ofReal c • Measure.dirac true + ENNReal.ofReal d • Measure.dirac false : Measure Bool)
        ≪ ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal b • Measure.dirac false := by
    intro a b c d ha hb s hs
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
      ENNReal.ofReal_eq_zero, not_le.2 ha, not_le.2 hb, false_or] at hs ⊢
    simp [hs.1, hs.2]
  refine ⟨?_, ⟨ac _ _ _ _ (by norm_num) (by norm_num), ac _ _ _ _ (by norm_num) (by norm_num),
    Sex, ⟨Sex_adapted, ?_⟩, by intro t ω; norm_num⟩, ⟨hg, by rw [hv]; norm_num⟩, hnl, ?_⟩
  · -- no arbitrage
    intro X h
    -- normal form of the two trades
    set x : Fin 2 → Bool → ℝ := fun t ω => if t ∈ X.times then X.trade t ω else 0 with hx
    have hsum : ∀ (φ : Fin 2 → ℝ → ℝ) (ω : Bool), (∀ t, φ t 0 = 0) →
        ∑ t ∈ X.times, φ t (X.trade t ω) = φ 0 (x 0 ω) + φ 1 (x 1 ω) := by
      intro φ ω h0
      rw [← Fin.sum_univ_two (f := fun t => φ t (x t ω)),
        ← Finset.sum_subset (Finset.subset_univ X.times)]
      · exact Finset.sum_congr rfl fun t ht => by simp [hx, ht]
      · intro t _ ht; simp [hx, ht, h0]
    have hconst : x 0 true = x 0 false := by
      by_cases h0 : (0 : Fin 2) ∈ X.times
      · have := X.adapted 0 h0
        have h2 : StronglyMeasurable[⊥] (X.trade 0) := this
        obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.1 h2
        simp [hx, h0, hc]
      · simp [hx, h0]
    have hcl : ∀ ω, x 1 ω = -x 0 ω := fun ω => by
      have := X.closed ω
      rw [hsum (fun _ y => y) ω fun _ => rfl] at this; linarith
    have hnet : ∀ ω, pathNet 0.1 X ω = (if ω then 1 else -1) * x 0 ω - 0.2 * |x 0 ω| := by
      intro ω
      rw [pathNet, hsum (fun t y => Sex t ω * y) ω fun t => mul_zero _,
        hsum (fun _ y => |y|) ω fun _ => abs_zero, hcl, abs_neg]
      simp [Sex]; ring
    have h1 := h true; have h2 := h false
    rw [hnet] at h1 h2
    simp only [ite_true, Bool.false_eq_true, ite_false, ← hconst] at h1 h2
    have h3 : |x 0 true| ≤ 0 := by linarith
    have h4 : x 0 true = 0 := abs_nonpos_iff.1 h3
    intro ω
    rw [hnet]
    cases ω
    · rw [← hconst, h4]; simp
    · rw [h4]; simp
  · -- `S` is a `Q`-martingale
    intro i j hij
    by_cases hj : i = j
    · subst hj
      rw [condExp_of_stronglyMeasurable (Fex.le i) (Sex_adapted i) Integrable.of_finite]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      have : (Fex 0 : MeasurableSpace Bool) = ⊥ := rfl
      rw [this, condExp_bot, int_Qex]
      refine Eventually.of_forall fun ω => ?_
      simp [Sex]
  · intro h
    exact hnl (((lock_iff_martingale Sex_adapted (fun _ => Integrable.of_finite)
      (by norm_num)).2 h) Xex)

end example_one_belief

end V77ContinuousLock

#print axioms V77ContinuousLock.lock_iff_martingale
#print axioms V77ContinuousLock.lock_duality
#print axioms V77ContinuousLock.unit_profit_isLUB
#print axioms V77ContinuousLock.beliefs
#print axioms V77ContinuousLock.band_all_times
#print axioms V77ContinuousLock.one_belief_example
#print axioms V77ContinuousLock.grid_band
