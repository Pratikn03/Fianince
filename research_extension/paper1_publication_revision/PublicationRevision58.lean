import CurrentProofs.Paper1GeneralIdentification
import CurrentProofs.Paper1EquilibriumAndMinimalityClosure

/-!
# Paper 1, revision 58: Theorem 4.2 (what prices identify) as one statement

Main text, Theorem 4.2 (`n:ident`): "In model (1), fix known $(a, \kappa)$, $x_{-1} = 0$, and zero initial group
states, and compare noiseless probe responses. Two economies produce identical price responses to every probe sequence
if and only if their merged measures $M$ coincide."

The Lean project already proves the two halves separately:

* `CurrentMM.p1_general_identification_iff`: two flow maps have the same probe responses if and only if they agree on
  every price path;
* `CurrentMM.p1_eq_unbounded_horizon_merged`: two finite populations have the same aggregate flow at every horizon if
  and only if their merged weights agree at every rate.

This file composes them. It defines the price path `response` that model (1) produces from a probe sequence, with no
news, `x_{-1} = 0` and zero initial group states, proves that it is the unique path satisfying the probing recursion,
and proves Theorem 4.2 for it: `thm_4_2_what_prices_identify`.
-/

namespace Paper1Revision58

open CurrentMM Finset

/-- The aggregate flow map of a finite population with merged weights `w` and memory rates `r`: at date `t` the flow
is `∑ i, w i * ∑_{m < t} (r i)^m x_{t-1-m}`, the feedback term of model (1) with zero initial group states. -/
def flowMap {K : ℕ} (w r : Fin K → ℝ) : (ℕ → ℝ) → ℕ → ℝ := fun x t => eqAggFlow w r x t

/-- **Theorem 4.2 for response relations.** Two populations have the same set of (probe, price path) pairs if and only
if their merged weights agree at every rate. -/
theorem thm_4_2_relation (a κ : ℝ) (hκ : κ ≠ 0) {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    ProbeResponses a κ (flowMap w r) = ProbeResponses a κ (flowMap w' r') ↔
      ∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ := by
  rw [p1_general_identification_iff a κ _ _ hκ, ← p1_eq_unbounded_horizon_merged]
  constructor
  · intro h T s t _
    exact h s t
  · intro h x t
    exact h t x t le_rfl

/-- The memory state at date `t` uses only the path before `t`. -/
theorem eqMem_congr (r : ℝ) (s s' : ℕ → ℝ) (t : ℕ) (h : ∀ m < t, s m = s' m) : eqMem r s t = eqMem r s' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show r * eqMem r s t + s t = r * eqMem r s' t + s' t
    rw [ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h t (Nat.lt_succ_self t)]

/-- The joint state of model (1) under a probe sequence `v`: the price `x_t` and each group's memory state after
date `t`. -/
noncomputable def state (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) : ℕ → ℝ × (Fin K → ℝ)
  | 0 => (κ * v 0, fun _ => κ * v 0)
  | t + 1 =>
    (a * (state a κ w r v t).1 + κ * (∑ i, w i * (state a κ w r v t).2 i + v (t + 1)),
      fun i => r i * (state a κ w r v t).2 i
        + (a * (state a κ w r v t).1 + κ * (∑ i, w i * (state a κ w r v t).2 i + v (t + 1))))

/-- The price path that the economy produces from the probe sequence `v`. -/
noncomputable def response (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun t => (state a κ w r v t).1

/-- The second component of the state is the memory state of the response path. -/
theorem state_snd (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) (t : ℕ) (i : Fin K) :
    (state a κ w r v t).2 i = eqMem (r i) (response a κ w r v) (t + 1) := by
  induction t with
  | zero =>
    show κ * v 0 = r i * 0 + κ * v 0
    ring
  | succ t ih =>
    show r i * (state a κ w r v t).2 i
        + (a * (state a κ w r v t).1 + κ * (∑ i, w i * (state a κ w r v t).2 i + v (t + 1)))
      = r i * eqMem (r i) (response a κ w r v) (t + 1) + response a κ w r v (t + 1)
    rw [ih]
    rfl

/-- The response path satisfies the probing recursion of model (1). -/
theorem response_isPath (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) :
    ProbePricePath a κ (flowMap w r) v (response a κ w r v) := by
  refine ⟨?_, fun t => ?_⟩
  · show κ * v 0 = κ * ((∑ i, w i * (0 : ℝ)) + v 0)
    simp
  · show a * (state a κ w r v t).1 + κ * (∑ i, w i * (state a κ w r v t).2 i + v (t + 1))
      = a * response a κ w r v t
        + κ * ((∑ i, w i * eqMem (r i) (response a κ w r v) (t + 1)) + v (t + 1))
    have h : ∀ i, w i * (state a κ w r v t).2 i = w i * eqMem (r i) (response a κ w r v) (t + 1) :=
      fun i => by rw [state_snd]
    rw [Finset.sum_congr rfl (fun i _ => h i)]
    rfl

/-- The probing recursion has only one solution: the response path. -/
theorem path_unique (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v x : ℕ → ℝ)
    (hx : ProbePricePath a κ (flowMap w r) v x) : x = response a κ w r v := by
  have hy := response_isPath a κ w r v
  have key : ∀ t, ∀ m ≤ t, x m = response a κ w r v m := by
    intro t
    induction t with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rw [hx.1, hy.1]
      rfl
    | succ t ih =>
      intro m hm
      rcases Nat.lt_or_ge m (t + 1) with h | h
      · exact ih m (Nat.lt_succ_iff.mp h)
      · obtain rfl : m = t + 1 := le_antisymm hm h
        rw [hx.2 t, hy.2 t, ih t le_rfl]
        have hflow : flowMap w r x (t + 1) = flowMap w r (response a κ w r v) (t + 1) := by
          show ∑ i, w i * eqMem (r i) x (t + 1) = ∑ i, w i * eqMem (r i) (response a κ w r v) (t + 1)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [eqMem_congr (r i) x (response a κ w r v) (t + 1) (fun m hm => ih m (Nat.lt_succ_iff.mp hm))]
        rw [hflow]
  funext t
  exact key t t le_rfl

/-- The response relation of a finite population is the graph of its response map. -/
theorem probeResponses_eq_graph (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) :
    ProbeResponses a κ (flowMap w r) = {p | p.2 = response a κ w r p.1} := by
  ext p
  constructor
  · intro hp
    exact path_unique a κ w r p.1 p.2 hp
  · intro hp
    have h : p.2 = response a κ w r p.1 := hp
    show ProbePricePath a κ (flowMap w r) p.1 p.2
    rw [h]
    exact response_isPath a κ w r p.1

/-- **Theorem 4.2 (what prices identify).** With `κ ≠ 0`, two finite populations produce the same price path from
every probe sequence if and only if their merged weights agree at every memory rate, that is, if and only if their
merged measures coincide. Weights may have any sign and rates may repeat. -/
theorem thm_4_2_what_prices_identify (a κ : ℝ) (hκ : κ ≠ 0) {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    (∀ v : ℕ → ℝ, response a κ w r v = response a κ w' r' v) ↔
      ∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ := by
  rw [← thm_4_2_relation a κ hκ w r w' r', probeResponses_eq_graph, probeResponses_eq_graph]
  constructor
  · intro h
    ext p
    show p.2 = response a κ w r p.1 ↔ p.2 = response a κ w' r' p.1
    rw [h p.1]
  · intro h v
    have hmem : (v, response a κ w r v) ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 = response a κ w r p.1} := rfl
    rw [h] at hmem
    exact hmem

/-- The hypotheses are satisfiable and the statement has content: one group with weight `1` and rate `1/2`, and one
with weight `2` and the same rate, have different merged weights, so some probe sequence separates their prices. -/
theorem thm_4_2_example :
    ∃ v : ℕ → ℝ, response 0 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) v
      ≠ response 0 1 (fun _ : Fin 1 => (2 : ℝ)) (fun _ => (1 / 2 : ℝ)) v := by
  by_contra hne
  have hall : ∀ v : ℕ → ℝ, response 0 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) v
      = response 0 1 (fun _ : Fin 1 => (2 : ℝ)) (fun _ => (1 / 2 : ℝ)) v :=
    fun v => by_contra (fun hv => hne ⟨v, hv⟩)
  have h := (thm_4_2_what_prices_identify 0 1 one_ne_zero (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (1 / 2 : ℝ))
    (fun _ : Fin 1 => (2 : ℝ)) (fun _ => (1 / 2 : ℝ))).mp hall (1 / 2)
  simp [mergedWeight] at h

end Paper1Revision58
