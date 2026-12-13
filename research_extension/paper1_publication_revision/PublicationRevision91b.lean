import PublicationRevision91a
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Paper 1, Revision 91b: merged measure, games, laws and flow identification

* `mergedMeasure`: the signed measure `M = ∑_i w_i δ_{r_i}`; `eqKernel_eq_integral`: `k_m = ∫ r^m dM`;
  `mergedMeasure_eq_iff_kernel`: two populations have the same `M` exactly when their kernels agree at every lag.
* `GameForm`, `kernelGame`: public history, insider trades, inventory and payoffs of every profile in every state, for
  arbitrary payoffs of the realization, the public history and the trades. `kernelGame_eq`: equal kernels below `T`
  give the same game for every end date `T₀ ≤ T`; `same_equilibria` lists what follows.
* `law_upTo`, `law_all`, `law_two_spaces`: equality in law for random primitives, on finite horizons and for whole
  sequences with the product σ-algebra, on one probability space or on two with the same law of the primitives.
* `flow_iff_kernel`, `onlyIf_of_first_signal`, `zero_rule_fails`, `constant_rule`: part (ii) of Theorem S2.1.
* `largest_weight_not_invariant`, `gauss_radau_pair`: group-level quantities are not functions of the kernel.
* `outcome_factor`, `decomposition_uninformative`: Proposition S2.2(iii).
-/

open MeasureTheory ProbabilityTheory Finset ContinuousLinearMap

namespace Paper1Revision91

open CurrentMM

/-! ## The merged measure -/

/-- The merged measure `M = ∑_i w_i δ_{r_i}`. It is a signed measure because weights may have either sign. -/
noncomputable def mergedMeasure {K : ℕ} (w r : Fin K → ℝ) : SignedMeasure ℝ := ∑ i, VectorMeasure.dirac (r i) (w i)

/-- The kernel is the sequence of moments of the merged measure: `k_m = ∫ r^m dM(r)`. -/
theorem eqKernel_eq_integral {K : ℕ} (w r : Fin K → ℝ) (m : ℕ) :
    eqKernel w r m = ∫ᵛ ρ, ρ ^ m ∂•(mergedMeasure w r) := by
  unfold mergedMeasure eqKernel
  rw [VectorMeasure.integral_finsetSum_vectorMeasure]
  · refine sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_dirac]
    simp [mul_comm]
  · intro i _
    have : IsFiniteMeasure (‖w i‖ₑ • Measure.dirac (r i)) := by
      have : ‖w i‖ₑ • Measure.dirac (r i) = ‖w i‖₊ • Measure.dirac (r i) := rfl
      rw [this]; infer_instance
    show Integrable _ _
    rw [VectorMeasure.variation_dirac]
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- The mass of the merged measure at a rate is the total weight of the groups with that rate. -/
theorem mergedMeasure_singleton {K : ℕ} (w r : Fin K → ℝ) (ρ : ℝ) :
    mergedMeasure w r {ρ} = mergedWeight univ r w ρ := by
  unfold mergedMeasure mergedWeight
  rw [FunLike.coe_sum, Finset.sum_apply, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton ρ) h
  · exact VectorMeasure.dirac_apply_of_notMem h

theorem mergedMeasure_apply {K : ℕ} (w r : Fin K → ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    mergedMeasure w r B = ∑ i, w i * B.indicator (fun _ => (1 : ℝ)) (r i) := by
  unfold mergedMeasure
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : r i ∈ B
  · rw [VectorMeasure.dirac_apply_of_mem hB h, Set.indicator_of_mem h, mul_one]
  · rw [VectorMeasure.dirac_apply_of_notMem h, Set.indicator_of_notMem h, mul_zero]

/-- Two merged measures coincide exactly when they give every rate the same merged weight. -/
theorem mergedMeasure_eq_iff {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    mergedMeasure w r = mergedMeasure w' r' ↔ ∀ ρ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ := by
  constructor
  · intro h ρ
    rw [← mergedMeasure_singleton, h, mergedMeasure_singleton]
  · intro h
    refine VectorMeasure.ext fun B hB => ?_
    rw [mergedMeasure_apply w r hB, mergedMeasure_apply w' r' hB]
    exact p1_weighted_sum_eq_of_mergedWeight_eq univ univ r w r' w' _ h

/-- Two merged measures coincide exactly when the kernels agree at every lag. -/
theorem mergedMeasure_eq_iff_kernel {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    mergedMeasure w r = mergedMeasure w' r' ↔ ∀ m, eqKernel w r m = eqKernel w' r' m := by
  constructor
  · intro h m
    rw [eqKernel_eq_integral, eqKernel_eq_integral, h]
  · intro h
    exact (mergedMeasure_eq_iff w r w' r').2 (p1_thm_merged_measure_identified univ univ r w r' w' h)

/-! ## The flow as a function of the signal (Theorem S2.1(ii)) -/

/-- The public signal along given paths of prices, fundamentals and exogenous variables. -/
def signalAlong {E : Type*} (S : SignalRule E) (p F : ℕ → ℝ) (e : ℕ → E) (t : ℕ) : ℝ :=
  S t (fun j => p j) (fun j => F j) (fun j => e j)

/-- Flows on dates `t ≤ T` agree for every signal sequence if and only if the kernels agree at lags `m < T`. -/
theorem flow_iff_kernel {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ) :
    (∀ s : ℕ → ℝ, ∀ t ≤ T, eqAggFlow w r s t = eqAggFlow w' r' s t) ↔ ∀ m < T, eqKernel w r m = eqKernel w' r' m :=
  ⟨p1_kernel_of_eqAggFlow w r w' r' T, fun h s t ht => p1_eqAggFlow_of_kernel w r w' r' T h s t ht⟩

/-- Flows agree at every date for every signal sequence if and only if the merged measures coincide. -/
theorem flow_iff_measure {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    (∀ s : ℕ → ℝ, ∀ t, eqAggFlow w r s t = eqAggFlow w' r' s t) ↔ mergedMeasure w r = mergedMeasure w' r' := by
  rw [mergedMeasure_eq_iff, ← p1_eq_unbounded_horizon_merged]
  exact ⟨fun h _ s t _ => h s t, fun h s t => h t s t le_rfl⟩

/-- One signal sequence whose date-0 value is not zero already determines the kernel. -/
theorem kernel_of_flow_one_signal {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ) (s : ℕ → ℝ)
    (hs : s 0 ≠ 0) (h : ∀ t ≤ T, eqAggFlow w r s t = eqAggFlow w' r' s t) :
    ∀ m < T, eqKernel w r m = eqKernel w' r' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have e := h (m + 1) hm
    rw [p1_eqAggFlow_kernel, p1_eqAggFlow_kernel, sum_range_succ, sum_range_succ] at e
    have e2 : ∑ j ∈ range m, eqKernel w r j * s (m + 1 - 1 - j) = ∑ j ∈ range m, eqKernel w' r' j * s (m + 1 - 1 - j) :=
      sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [ih j hj (hj.trans hm)]
    rw [e2] at e
    have e3 := add_left_cancel e
    rw [show m + 1 - 1 - m = 0 by omega] at e3
    exact mul_right_cancel₀ hs e3

section FixedRule

variable {E : Type*}

/-- The rule `S` can produce an impulse on dates below `T`: some public paths give `s_0 = 1` and `s_j = 0` for
`0 < j < T`. -/
def CanImpulse (S : SignalRule E) (T : ℕ) : Prop :=
  ∃ (p F : ℕ → ℝ) (e : ℕ → E), ∀ j < T, signalAlong S p F e j = if j = 0 then 1 else 0

/-- For a fixed signal rule the `if` direction holds along all price, fundamental and exogenous paths. -/
theorem fixed_rule_if {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ)
    (h : ∀ m < T, eqKernel w r m = eqKernel w' r' m) (S : SignalRule E) (p F : ℕ → ℝ) (e : ℕ → E) :
    ∀ t ≤ T, eqAggFlow w r (signalAlong S p F e) t = eqAggFlow w' r' (signalAlong S p F e) t :=
  fun t ht => p1_eqAggFlow_of_kernel w r w' r' T h _ t ht

/-- The `only if` direction holds for every rule that can make the date-0 signal nonzero. -/
theorem onlyIf_of_first_signal {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ) (S : SignalRule E)
    (hS : ∃ (p F : ℕ → ℝ) (e : ℕ → E), signalAlong S p F e 0 ≠ 0)
    (h : ∀ (p F : ℕ → ℝ) (e : ℕ → E), ∀ t ≤ T,
      eqAggFlow w r (signalAlong S p F e) t = eqAggFlow w' r' (signalAlong S p F e) t) :
    ∀ m < T, eqKernel w r m = eqKernel w' r' m := by
  obtain ⟨p, F, e, hs⟩ := hS
  exact kernel_of_flow_one_signal w r w' r' T _ hs (h p F e)

/-- The `only if` direction for a rule that can produce an impulse signal, as printed. -/
theorem onlyIf_of_impulse {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ) (S : SignalRule E)
    (hS : CanImpulse S T)
    (h : ∀ (p F : ℕ → ℝ) (e : ℕ → E), ∀ t ≤ T,
      eqAggFlow w r (signalAlong S p F e) t = eqAggFlow w' r' (signalAlong S p F e) t) :
    ∀ m < T, eqKernel w r m = eqKernel w' r' m := by
  obtain ⟨p, F, e, hs⟩ := hS
  intro m hm
  have h0 := hs 0 (Nat.lt_of_le_of_lt (Nat.zero_le m) hm)
  exact onlyIf_of_first_signal w r w' r' T S ⟨p, F, e, by rw [h0]; simp⟩ h m hm

/-- Under the rule `S ≡ 0` every configuration has zero flow at every date. -/
theorem zero_rule_flow {K : ℕ} (w r : Fin K → ℝ) (p F : ℕ → ℝ) (e : ℕ → E) (t : ℕ) :
    eqAggFlow w r (signalAlong (fun _ _ _ _ => 0) p F e) t = 0 := by
  rw [p1_eqAggFlow_kernel]
  exact sum_eq_zero fun m _ => mul_zero _

/-- So the `only if` direction fails for `S ≡ 0`: groups of weight `1` and `2` at rate `1/2` have the same flow along
all paths, and different kernels at lag `0`. -/
theorem zero_rule_fails :
    (∀ (p F : ℕ → ℝ) (e : ℕ → E) (t : ℕ), eqAggFlow ![1] ![1 / 2] (signalAlong (fun _ _ _ _ => 0) p F e) t =
      eqAggFlow ![2] ![1 / 2] (signalAlong (fun _ _ _ _ => 0) p F e) t) ∧
    eqKernel ![1] ![1 / 2] 0 ≠ eqKernel ![2] ![1 / 2] 0 := by
  refine ⟨fun p F e t => by rw [zero_rule_flow, zero_rule_flow], ?_⟩
  simp [eqKernel]

/-- An impulse is sufficient for the `only if` direction and not necessary: the rule `S ≡ 1` cannot produce an impulse
on two or more dates, and yet equal flows along its signals force equal kernels. -/
theorem constant_rule [Nonempty E] (T : ℕ) :
    (2 ≤ T → ¬ CanImpulse (fun _ _ _ _ => 1 : SignalRule E) T) ∧
    ∀ {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ),
      (∀ (p F : ℕ → ℝ) (e : ℕ → E), ∀ t ≤ T, eqAggFlow w r (signalAlong (fun _ _ _ _ => 1) p F e) t =
        eqAggFlow w' r' (signalAlong (fun _ _ _ _ => 1) p F e) t) →
      ∀ m < T, eqKernel w r m = eqKernel w' r' m := by
  constructor
  · rintro hT ⟨p, F, e, h⟩
    have := h 1 (by omega)
    simp [signalAlong] at this
  · intro K K' w r w' r' h
    exact onlyIf_of_first_signal w r w' r' T _ ⟨0, 0, fun _ => Classical.arbitrary E, one_ne_zero⟩ h

end FixedRule

/-! ## Group-level quantities -/

/-- The weight of the largest group. -/
noncomputable def largestWeight {n : ℕ} (w : Fin (n + 1) → ℝ) : ℝ := univ.sup' univ_nonempty w

/-- The weight of the largest group is not a function of the kernel: one group of weight `2` and two groups of weight
`1` at the same rate have equal kernels at every lag. -/
theorem largest_weight_not_invariant (ρ : ℝ) :
    (∀ m, eqKernel ![2] ![ρ] m = eqKernel ![1, 1] ![ρ, ρ] m) ∧
      mergedMeasure ![2] ![ρ] = mergedMeasure ![1, 1] ![ρ, ρ] ∧
      largestWeight ![2] = 2 ∧ largestWeight ![1, 1] = 1 := by
  have h : ∀ m, eqKernel ![2] ![ρ] m = eqKernel ![1, 1] ![ρ, ρ] m := fun m => by
    simp [eqKernel, Fin.sum_univ_two]; ring
  refine ⟨h, (mergedMeasure_eq_iff_kernel _ _ _ _).2 h, ?_, ?_⟩
  · simp [largestWeight]
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.le_sup' ![(1 : ℝ), 1] (mem_univ 0))
    fin_cases i <;> simp

/-- The Gauss pair (weights `1/2, 1/2` at `c ± dσ`, `σ² = 1/3`) and the Radau pair (weights `1/4, 3/4` at `c - d` and
`c + d/3`) have equal kernels at lags `0, 1, 2`, different ones at lag `3` when `d ≠ 0`, and largest weights `1/2` and
`3/4`. -/
theorem gauss_radau_pair (c d σ : ℝ) (hσ : σ ^ 2 = 1 / 3) (hd : d ≠ 0) :
    (∀ m < 3, eqKernel ![1 / 2, 1 / 2] ![c - d * σ, c + d * σ] m = eqKernel ![1 / 4, 3 / 4] ![c - d, c + d / 3] m) ∧
      eqKernel ![1 / 2, 1 / 2] ![c - d * σ, c + d * σ] 3 ≠ eqKernel ![1 / 4, 3 / 4] ![c - d, c + d / 3] 3 ∧
      largestWeight ![(1 : ℝ) / 2, 1 / 2] = 1 / 2 ∧ largestWeight ![(1 : ℝ) / 4, 3 / 4] = 3 / 4 := by
  refine ⟨p1_eq_gauss_radau_kernels c d σ hσ, ?_, ?_, ?_⟩
  · intro h
    simp only [eqKernel, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h3 : d ^ 3 * (2 / 9) = 0 := by linear_combination h - 3 * c * d ^ 2 * hσ
    exact hd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith))
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.le_sup' ![(1 : ℝ) / 2, 1 / 2] (mem_univ 0))
    fin_cases i <;> simp
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.le_sup' ![(1 : ℝ) / 4, 3 / 4] (mem_univ 1))
    fin_cases i <;> norm_num

/-- The pair of `gauss_radau_pair` exists with all rates in `(0,1)`: `c = 1/2`, `d = 1/4`. -/
theorem gauss_radau_rates : ∃ σ : ℝ, σ ^ 2 = 1 / 3 ∧ (∀ i, ![(1 : ℝ) / 2 - 1 / 4 * σ, 1 / 2 + 1 / 4 * σ] i ∈
    Set.Ioo (0 : ℝ) 1) ∧ ∀ i, ![(1 : ℝ) / 2 - 1 / 4, 1 / 2 + 1 / 4 / 3] i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (1 / 3) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  refine ⟨Real.sqrt (1 / 3), Real.sq_sqrt (by norm_num), fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · show (1 : ℝ) / 2 - 1 / 4 * Real.sqrt (1 / 3) ∈ Set.Ioo (0 : ℝ) 1
      constructor <;> linarith
    · show (1 : ℝ) / 2 + 1 / 4 * Real.sqrt (1 / 3) ∈ Set.Ioo (0 : ℝ) 1
      constructor <;> linarith
  · fin_cases i <;> constructor <;> norm_num

/-- Zero initial states are needed. If the memory states may start at `y_i(0) = c_i`, two populations with equal kernels
at every lag can have different flow at date `0`. -/
theorem nonzero_initial_states_matter (ρ : ℝ) :
    (∀ m, eqKernel ![1, 1] ![ρ, ρ] m = eqKernel ![2, 0] ![ρ, ρ] m) ∧
      ∃ c : Fin 2 → ℝ, ∑ i, ![(1 : ℝ), 1] i * c i ≠ ∑ i, ![(2 : ℝ), 0] i * c i := by
  refine ⟨fun m => by simp [eqKernel, Fin.sum_univ_two]; ring, ![1, 0], ?_⟩
  simp [Fin.sum_univ_two]

/-- A common public signal is needed. If group `i` updates on its own signal `s i`, two populations with equal kernels
at every lag can have different flow at date `1`. -/
theorem private_signals_matter (ρ : ℝ) :
    (∀ m, eqKernel ![1, 1] ![ρ, ρ] m = eqKernel ![2, 0] ![ρ, ρ] m) ∧
      ∃ s : Fin 2 → ℕ → ℝ, ∑ i, ![(1 : ℝ), 1] i * eqMem ρ (s i) 1 ≠ ∑ i, ![(2 : ℝ), 0] i * eqMem ρ (s i) 1 := by
  refine ⟨(nonzero_initial_states_matter ρ).1, ![fun _ => 1, fun _ => 0], ?_⟩
  simp [Fin.sum_univ_two, eqMem]

/-! ## Games -/

section Games

variable {Ω E RI RD : Type*}

/-- A strategy profile: the insider's rule and the dealer's rule. -/
abbrev Profile (E RI RD : Type*) := InsiderRule E RI × DealerRule E RD

/-- What a game that ends at date `T` gives for every profile and every state: the public history through `T`, the
insider's trades, the dealer's inventory and the two payoffs. The two games compared below have the same set of
profiles, because a rule reads only the public history and its own private inputs. -/
structure GameForm (Ω E RI RD : Type*) (T : ℕ) where
  history : Profile E RI RD → Ω → Hist E (T + 1)
  trades : Profile E RI RD → Ω → Fin (T + 1) → ℝ
  inventory : Profile E RI RD → Ω → Fin (T + 1) → ℝ
  payI : Profile E RI RD → Ω → ℝ
  payD : Profile E RI RD → Ω → ℝ

/-- A payoff is any function of the realization, the public history and the insider's trades through `T`. -/
abbrev Payoff (Ω E : Type*) (T : ℕ) := Ω → Hist E (T + 1) → (Fin (T + 1) → ℝ) → ℝ

/-- The game around a population with kernel `k`, evaluated on the unique market paths. -/
noncomputable def kernelGame (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ)
    (uI uD : Payoff Ω E T) : GameForm Ω E RI RD T where
  history σ ω := histOf π ω (runPaths k π σ.1 σ.2 S ω) (T + 1)
  trades σ ω := fun j => (runPaths k π σ.1 σ.2 S ω).trade j
  inventory σ ω := fun j => (runPaths k π σ.1 σ.2 S ω).inventory j
  payI σ ω := uI ω (histOf π ω (runPaths k π σ.1 σ.2 S ω) (T + 1)) fun j => (runPaths k π σ.1 σ.2 S ω).trade j
  payD σ ω := uD ω (histOf π ω (runPaths k π σ.1 σ.2 S ω) (T + 1)) fun j => (runPaths k π σ.1 σ.2 S ω).trade j

/-- The game with feedback groups. -/
noncomputable def groupGame {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ)
    (uI uD : Payoff Ω E T) : GameForm Ω E RI RD T := kernelGame (eqKernel w r) π S T uI uD

/-- The game with linear traders. -/
noncomputable def linearGame {J : ℕ} (k : Fin J → ℕ → ℝ) (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ)
    (uI uD : Payoff Ω E T) : GameForm Ω E RI RD T := kernelGame (linPopKernel k) π S T uI uD

/-- The game with groups is read off any paths that satisfy the printed equations. -/
theorem groupGame_spec {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ)
    (uI uD : Payoff Ω E T) (σ : Profile E RI RD) (ω : Ω) (A : Paths) (hA : GroupMarket w r π σ.1 σ.2 S ω A) :
    (groupGame w r π S T uI uD).history σ ω = histOf π ω A (T + 1) ∧
    (groupGame w r π S T uI uD).trades σ ω = (fun j : Fin (T + 1) => A.trade j) ∧
    (groupGame w r π S T uI uD).inventory σ ω = (fun j : Fin (T + 1) => A.inventory j) ∧
    (groupGame w r π S T uI uD).payI σ ω = uI ω (histOf π ω A (T + 1)) (fun j => A.trade j) ∧
    (groupGame w r π S T uI uD).payD σ ω = uD ω (histOf π ω A (T + 1)) (fun j => A.trade j) := by
  rw [(groupMarket_iff w r π σ.1 σ.2 S ω A).1 hA]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Realized insider profit as a payoff. -/
def profitPayoff (π : Primitives Ω E RI RD) (T : ℕ) : Payoff Ω E T :=
  fun ω h x => ∑ j, (π.value ω - (h j).1) * x j

theorem profitPayoff_eq (π : Primitives Ω E RI RD) (T : ℕ) (ω : Ω) (A : Paths) :
    profitPayoff π T ω (histOf π ω A (T + 1)) (fun j => A.trade j) = A.profit (π.value ω) T := by
  unfold profitPayoff Paths.profit
  rw [Finset.sum_range]; rfl

/-- **The same game.** Kernels that agree at lags `m < T` give the same game for every end date `T₀ ≤ T`. -/
theorem kernelGame_eq (T : ℕ) {k k' : ℕ → ℝ} (hk : ∀ m < T, k m = k' m) (π : Primitives Ω E RI RD) (S : SignalRule E)
    (T₀ : ℕ) (hT : T₀ ≤ T) (uI uD : Payoff Ω E T₀) : kernelGame k π S T₀ uI uD = kernelGame k' π S T₀ uI uD := by
  have h (σ : Profile E RI RD) (ω : Ω) := runPaths_agree T hk π σ.1 σ.2 S ω
  have hh (σ : Profile E RI RD) (ω : Ω) : histOf π ω (runPaths k π σ.1 σ.2 S ω) (T₀ + 1) =
      histOf π ω (runPaths k' π σ.1 σ.2 S ω) (T₀ + 1) := by
    funext j
    obtain ⟨h1, h2, _, h4, _⟩ := h σ ω j (by omega)
    simp only [histOf, h1, h2, h4]
  have hx (σ : Profile E RI RD) (ω : Ω) : (fun j : Fin (T₀ + 1) => (runPaths k π σ.1 σ.2 S ω).trade j) =
      fun j : Fin (T₀ + 1) => (runPaths k' π σ.1 σ.2 S ω).trade j :=
    funext fun j => (h σ ω j (by omega)).2.2.1
  have hi (σ : Profile E RI RD) (ω : Ω) : (fun j : Fin (T₀ + 1) => (runPaths k π σ.1 σ.2 S ω).inventory j) =
      fun j : Fin (T₀ + 1) => (runPaths k' π σ.1 σ.2 S ω).inventory j :=
    funext fun j => (h σ ω j (by omega)).2.2.2.2.2.2
  unfold kernelGame
  congr 1
  · funext σ ω; exact hh σ ω
  · funext σ ω; exact hx σ ω
  · funext σ ω; exact hi σ ω
  · funext σ ω; rw [hh σ ω, hx σ ω]
  · funext σ ω; rw [hh σ ω, hx σ ω]

/-- Nash equilibrium of expected payoffs, for strategy sets `AI` and `AD` and a law `μ` of the state. -/
def IsNash [MeasurableSpace Ω] {T : ℕ} (μ : Measure Ω) (AI : Set (InsiderRule E RI)) (AD : Set (DealerRule E RD))
    (G : GameForm Ω E RI RD T) (σ : Profile E RI RD) : Prop :=
  σ.1 ∈ AI ∧ σ.2 ∈ AD ∧ (∀ X ∈ AI, ∫ ω, G.payI (X, σ.2) ω ∂μ ≤ ∫ ω, G.payI σ ω ∂μ) ∧
    ∀ P ∈ AD, ∫ ω, G.payD (σ.1, P) ω ∂μ ≤ ∫ ω, G.payD σ ω ∂μ

/-- The information in the public history before date `t ≤ T + 1`. -/
@[instance_reducible]
def GameForm.publicInfo [MeasurableSpace E] {T : ℕ} (G : GameForm Ω E RI RD T) (σ : Profile E RI RD) (t : ℕ)
    (ht : t ≤ T + 1) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (j : Fin t) => G.history σ ω (Fin.castLE ht j)) inferInstance

/-- **The same equilibria.** For populations with kernels that agree at lags `m < T`, and games that end by `T`: the
payoff functions agree for every profile and state; so do Nash equilibria of expected payoffs for all strategy sets and
all laws of the state, the public information and the conditional expected payoffs given it, the histories, trades and
inventories of every profile, and the solution set of every concept that is a function of the game. -/
theorem same_equilibria [MeasurableSpace Ω] [MeasurableSpace E] (T : ℕ) {k k' : ℕ → ℝ} (hk : ∀ m < T, k m = k' m)
    (π : Primitives Ω E RI RD) (S : SignalRule E) (T₀ : ℕ) (hT : T₀ ≤ T) (uI uD : Payoff Ω E T₀) :
    let G := kernelGame k π S T₀ uI uD
    let G' := kernelGame k' π S T₀ uI uD
    (G.payI = G'.payI ∧ G.payD = G'.payD) ∧
    (G.history = G'.history ∧ G.trades = G'.trades ∧ G.inventory = G'.inventory) ∧
    (∀ (μ : Measure Ω) AI AD σ, IsNash μ AI AD G σ ↔ IsNash μ AI AD G' σ) ∧
    (∀ σ t (ht : t ≤ T₀ + 1), G.publicInfo σ t ht = G'.publicInfo σ t ht) ∧
    (∀ (μ : Measure Ω) σ t (ht : t ≤ T₀ + 1), μ[G.payI σ | G.publicInfo σ t ht] = μ[G'.payI σ | G'.publicInfo σ t ht] ∧
      μ[G.payD σ | G.publicInfo σ t ht] = μ[G'.payD σ | G'.publicInfo σ t ht]) ∧
    ∀ Sol : GameForm Ω E RI RD T₀ → Set (Profile E RI RD), Sol G = Sol G' := by
  intro G G'
  have h : G = G' := kernelGame_eq T hk π S T₀ hT uI uD
  rw [h]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

end Games

/-! ## Equality in law -/

section Laws

variable {Ω Ω' E RI RD : Type*}

/-- The values of all primitives in one tuple: `v`, `F`, the exogenous variables, `z`, the probes, the two seeds. -/
abbrev PrimValues (E RI RD : Type*) := ℝ × (ℕ → ℝ) × (ℕ → E) × (ℕ → ℝ) × (ℕ → ℝ) × RI × RD

/-- The primitives as one random element. -/
def Primitives.all (π : Primitives Ω E RI RD) (ω : Ω) : PrimValues E RI RD :=
  (π.value ω, π.fund ω, π.exo ω, π.noise ω, π.probe ω, π.seedI ω, π.seedD ω)

/-- The primitives on the space of their own values. -/
def canon : Primitives (PrimValues E RI RD) E RI RD where
  value a := a.1
  fund a := a.2.1
  exo a := a.2.2.1
  noise a := a.2.2.2.1
  probe a := a.2.2.2.2.1
  seedI a := a.2.2.2.2.2.1
  seedD a := a.2.2.2.2.2.2

/-- Outcomes depend on the state only through the values of the primitives. -/
theorem runHist_canon (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (t : ℕ) : runHist k π X P S ω t = runHist k canon X P S (π.all ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [runHist]; rw [ih]; rfl

theorem runPaths_canon (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) : runPaths k π X P S ω = runPaths k canon X P S (π.all ω) := by
  ext t <;> simp only [runPaths, runHist_canon k π] <;> rfl

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD]

theorem Primitives.Meas.all {π : Primitives Ω E RI RD} (h : π.Meas) : Measurable π.all :=
  h.value.prodMk (h.fund.prodMk (h.exo.prodMk (h.noise.prodMk (h.probe.prodMk (h.seedI.prodMk h.seedD)))))

theorem canon_meas : (canon : Primitives (PrimValues E RI RD) E RI RD).Meas where
  value := measurable_fst
  fund := measurable_fst.comp measurable_snd
  exo := (measurable_fst.comp measurable_snd).comp measurable_snd
  noise := measurable_snd.snd.snd.fst
  probe := measurable_snd.snd.snd.snd.fst
  seedI := measurable_snd.snd.snd.snd.snd.fst
  seedD := measurable_snd.snd.snd.snd.snd.snd

/-- The observables at dates `0,…,T`. -/
noncomputable def obsUpTo (T : ℕ) (v : ℝ) (A : Paths) : Fin (T + 1) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun j => A.obs v j

/-- The observables at all dates, an element of a countable product with the product σ-algebra. -/
noncomputable def obsAll (v : ℝ) (A : Paths) : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun t => A.obs v t

theorem obsUpTo_eq {T : ℕ} {v : ℝ} {A B : Paths} (h : AgreeUpTo T v A B) : obsUpTo T v A = obsUpTo T v B :=
  funext fun j => (agreeUpTo_iff_obs T v A B).1 h j (Nat.lt_succ_iff.1 j.2)

theorem obsAll_measurable {π : Primitives Ω E RI RD} (hπ : π.Meas) {X : InsiderRule E RI} {P : DealerRule E RD}
    {S : SignalRule E} (hR : MeasRules X P S) {k : ℕ → ℝ} {A : Ω → Paths} (hA : ∀ ω, KernelMarket k π X P S ω (A ω)) :
    Measurable fun ω => obsAll (π.value ω) (A ω) := by
  simp only [fun ω => (kernelMarket_iff k π X P S ω (A ω)).1 (hA ω)]
  exact Measurable.of_eval fun t => measurable_obs hπ hR measurable_const t

theorem obsUpTo_measurable {π : Primitives Ω E RI RD} (hπ : π.Meas) {X : InsiderRule E RI} {P : DealerRule E RD}
    {S : SignalRule E} (hR : MeasRules X P S) {k : ℕ → ℝ} {A : Ω → Paths} (hA : ∀ ω, KernelMarket k π X P S ω (A ω))
    (T : ℕ) : Measurable fun ω => obsUpTo T (π.value ω) (A ω) :=
  Measurable.of_eval fun j => (measurable_pi_apply j.1).comp (obsAll_measurable hπ hR hA)

/-- **Equality in law, finite horizon, two spaces.** Two markets with the same rules, kernels that agree at lags
`m < T` and primitives with the same joint law, possibly on different probability spaces, give the primitives together
with all observables at dates `t ≤ T` the same joint law. The fundamental and the exogenous variables may be random. -/
theorem law_two_spaces (T : ℕ) {k k' : ℕ → ℝ} (hk : ∀ m < T, k m = k' m) {π : Primitives Ω E RI RD} (hπ : π.Meas)
    {π' : Primitives Ω' E RI RD} (hπ' : π'.Meas) {X : InsiderRule E RI} {P : DealerRule E RD} {S : SignalRule E}
    (hR : MeasRules X P S) (μ : Measure Ω) (μ' : Measure Ω') (hlaw : μ.map π.all = μ'.map π'.all)
    {A : Ω → Paths} {B : Ω' → Paths} (hA : ∀ ω, KernelMarket k π X P S ω (A ω))
    (hB : ∀ ω, KernelMarket k' π' X P S ω (B ω)) :
    μ.map (fun ω => (π.all ω, obsUpTo T (π.value ω) (A ω))) =
      μ'.map (fun ω => (π'.all ω, obsUpTo T (π'.value ω) (B ω))) := by
  let Φ : PrimValues E RI RD → PrimValues E RI RD × (Fin (T + 1) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    fun a => (a, obsUpTo T a.1 (runPaths k canon X P S a))
  have hΦ : Measurable Φ :=
    measurable_id.prodMk (obsUpTo_measurable canon_meas hR (fun a => runPaths_market k canon X P S a) T)
  have e1 : (fun ω => (π.all ω, obsUpTo T (π.value ω) (A ω))) = Φ ∘ π.all := by
    funext ω
    rw [(kernelMarket_iff k π X P S ω (A ω)).1 (hA ω), runPaths_canon]; rfl
  have e2 : (fun ω => (π'.all ω, obsUpTo T (π'.value ω) (B ω))) = Φ ∘ π'.all := by
    funext ω
    rw [← obsUpTo_eq (coupling T hk π' X P S ω (runPaths_market k π' X P S ω) (hB ω)), runPaths_canon]; rfl
  rw [e1, e2, ← Measure.map_map hΦ hπ.all, ← Measure.map_map hΦ hπ'.all, hlaw]

/-- **Equality in law for whole sequences.** With kernels that agree at every lag the joint law of the primitives and
of all observables at all dates is the same, on the countable product with the product σ-algebra. -/
theorem law_all_two_spaces {k k' : ℕ → ℝ} (hk : ∀ m, k m = k' m) {π : Primitives Ω E RI RD} (hπ : π.Meas)
    {π' : Primitives Ω' E RI RD} (hπ' : π'.Meas) {X : InsiderRule E RI} {P : DealerRule E RD} {S : SignalRule E}
    (hR : MeasRules X P S) (μ : Measure Ω) (μ' : Measure Ω') (hlaw : μ.map π.all = μ'.map π'.all)
    {A : Ω → Paths} {B : Ω' → Paths} (hA : ∀ ω, KernelMarket k π X P S ω (A ω))
    (hB : ∀ ω, KernelMarket k' π' X P S ω (B ω)) :
    μ.map (fun ω => (π.all ω, obsAll (π.value ω) (A ω))) =
      μ'.map (fun ω => (π'.all ω, obsAll (π'.value ω) (B ω))) := by
  obtain rfl : k = k' := funext hk
  let Φ : PrimValues E RI RD → PrimValues E RI RD × (ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    fun a => (a, obsAll a.1 (runPaths k canon X P S a))
  have hΦ : Measurable Φ :=
    measurable_id.prodMk (obsAll_measurable canon_meas hR (fun a => runPaths_market k canon X P S a))
  have e1 : (fun ω => (π.all ω, obsAll (π.value ω) (A ω))) = Φ ∘ π.all := by
    funext ω
    rw [(kernelMarket_iff k π X P S ω (A ω)).1 (hA ω), runPaths_canon]; rfl
  have e2 : (fun ω => (π'.all ω, obsAll (π'.value ω) (B ω))) = Φ ∘ π'.all := by
    funext ω
    rw [(kernelMarket_iff k π' X P S ω (B ω)).1 (hB ω), runPaths_canon]; rfl
  rw [e1, e2, ← Measure.map_map hΦ hπ.all, ← Measure.map_map hΦ hπ'.all, hlaw]

/-! ## Outcomes carry no information on the decomposition beyond the kernel -/

/-- Every kernel has decompositions into any number `J + 1` of individual kernels, with the first `J` arbitrary. -/
theorem decomposition_exists (k : ℕ → ℝ) {J : ℕ} (c : Fin J → ℕ → ℝ) :
    ∃ d : Fin (J + 1) → ℕ → ℝ, (∀ j : Fin J, d j.castSucc = c j) ∧ ∀ m, linPopKernel d m = k m := by
  refine ⟨Fin.snoc (α := fun _ => ℕ → ℝ) c (fun m => k m - ∑ j, c j m), fun j => Fin.snoc_castSucc _ _ _,
    fun m => ?_⟩
  unfold linPopKernel
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- The map from the kernel and the values of the primitives to all observables at all dates. -/
noncomputable def outcomeMap (X : InsiderRule E RI) (P : DealerRule E RD) (S : SignalRule E)
    (a : (ℕ → ℝ) × PrimValues E RI RD) : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  obsAll a.2.1 (runPaths a.1 canon X P S a.2)

theorem outcomeMap_measurable {X : InsiderRule E RI} {P : DealerRule E RD} {S : SignalRule E}
    (hR : MeasRules X P S) : Measurable (outcomeMap X P S) := by
  let π₂ : Primitives ((ℕ → ℝ) × PrimValues E RI RD) E RI RD :=
    ⟨fun a => canon.value a.2, fun a => canon.fund a.2, fun a => canon.exo a.2, fun a => canon.noise a.2,
      fun a => canon.probe a.2, fun a => canon.seedI a.2, fun a => canon.seedD a.2⟩
  have hc := canon_meas (E := E) (RI := RI) (RD := RD)
  have h₂ : π₂.Meas := ⟨hc.value.comp measurable_snd, hc.fund.comp measurable_snd, hc.exo.comp measurable_snd,
    hc.noise.comp measurable_snd, hc.probe.comp measurable_snd, hc.seedI.comp measurable_snd,
    hc.seedD.comp measurable_snd⟩
  refine Measurable.of_eval fun t => ?_
  have h := measurable_obs h₂ hR (measurable_fst : Measurable fun a : (ℕ → ℝ) × PrimValues E RI RD => a.1) t
  simp only [fun a : (ℕ → ℝ) × PrimValues E RI RD => runPaths_canon a.1 π₂ X P S a] at h
  exact h

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- **The outcome factors through the summed kernel**, by one measurable map that does not depend on the population. -/
theorem outcome_factor {J : ℕ} (k : Fin J → ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) (hA : LinearMarket k π X P S ω A) :
    obsAll (π.value ω) A = outcomeMap X P S (linPopKernel k, π.all ω) := by
  rw [(linearMarket_iff k π X P S ω A).1 hA, runPaths_canon]; rfl

/-- The conditional law of all observables given the kernel, for primitives with law `ν`. -/
noncomputable def outcomeLaw {X : InsiderRule E RI} {P : DealerRule E RD} {S : SignalRule E}
    (_hR : MeasRules X P S) (ν : Measure (PrimValues E RI RD)) :
    Kernel (ℕ → ℝ) (ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  (Kernel.id ×ₖ Kernel.const _ ν).map (outcomeMap X P S)

theorem measurable_linPopKernel {J : ℕ} : Measurable (linPopKernel : (Fin J → ℕ → ℝ) → ℕ → ℝ) :=
  Measurable.of_eval fun m => Finset.measurable_sum _ fun j _ => (measurable_pi_apply m).comp (measurable_pi_apply j)

/-- **No information beyond the kernel.** Let the decomposition `D` be random and independent of the primitives. Then
the conditional law of all observables given `D` is `outcomeLaw` at the summed kernel of `D`: it is the same for any
two decompositions with the same sum. -/
theorem decomposition_uninformative {X : InsiderRule E RI} {P : DealerRule E RD} {S : SignalRule E}
    (hR : MeasRules X P S) {π : Primitives Ω E RI RD} (hπ : π.Meas) (μ : Measure Ω) [IsProbabilityMeasure μ] {J : ℕ}
    {D : Ω → Fin J → ℕ → ℝ} (hD : Measurable D) (hind : IndepFun D π.all μ) {A : Ω → Paths}
    (hA : ∀ ω, LinearMarket (D ω) π X P S ω (A ω)) :
    μ.map (fun ω => (D ω, obsAll (π.value ω) (A ω))) =
      (μ.map D) ⊗ₘ (outcomeLaw hR (μ.map π.all)).comap linPopKernel measurable_linPopKernel := by
  have : IsProbabilityMeasure (μ.map π.all) := inferInstance
  have : IsProbabilityMeasure (μ.map D) := inferInstance
  have hΦ := outcomeMap_measurable hR
  have : IsMarkovKernel (outcomeLaw hR (μ.map π.all)) := Kernel.IsMarkovKernel.map _ hΦ
  have hO : (fun ω => (D ω, obsAll (π.value ω) (A ω))) =
      (fun a : (Fin J → ℕ → ℝ) × PrimValues E RI RD => (a.1, outcomeMap X P S (linPopKernel a.1, a.2))) ∘
        fun ω => (D ω, π.all ω) := by
    funext ω
    simp only [Function.comp, outcome_factor (D ω) π X P S ω (A ω) (hA ω)]
  have hm : Measurable fun a : (Fin J → ℕ → ℝ) × PrimValues E RI RD =>
      (a.1, outcomeMap X P S (linPopKernel a.1, a.2)) :=
    measurable_fst.prodMk (hΦ.comp ((measurable_linPopKernel.comp measurable_fst).prodMk measurable_snd))
  rw [hO, ← Measure.map_map hm (hD.prodMk hπ.all),
    (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hπ.all.aemeasurable).1 hind]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, lintegral_prod (fun a : (Fin J → ℕ → ℝ) × PrimValues E RI RD =>
    f (a.1, outcomeMap X P S (linPopKernel a.1, a.2))) (hf.comp hm).aemeasurable, Measure.lintegral_compProd hf]
  refine lintegral_congr fun d => ?_
  have hfd : Measurable fun o => f (d, o) := hf.comp measurable_prodMk_left
  rw [Kernel.comap_apply, outcomeLaw, Kernel.lintegral_map _ hΦ _ hfd, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    lintegral_map (f := fun a => f (d, outcomeMap X P S a)) (hfd.comp hΦ) measurable_prodMk_left]

end Laws

end Paper1Revision91
