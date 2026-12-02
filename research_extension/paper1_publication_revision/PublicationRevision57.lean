import Mathlib.Basic.Real.Basic

/-!
# Paper 1, revision 57: Technical Appendix Proposition T1.1 (`n:interv`) part (i)

Technical Appendix, Proposition `n:interv`: "Suppose supervisory observations depend on the trader population only
through its aggregate flow map. (i) If the observation law identifies the flow map and the loss depends on the
population only through that map, the set of safe actions is identified in that experiment."

Formalization. Populations `p : Pop` have aggregate flow maps `flow p : FlowMap`; the observation law of `p` is
`obs (flow p)` (observations depend on `p` only through its flow map); the observation law identifies the flow map:
`obs` is injective on the flow maps of the class (`Set.InjOn obs (Set.range flow)`); the loss depends on `p` only
through its flow map, `loss a p = ℓ a (flow p)`; an action is safe when its loss is at most the ceiling `c`.
"Identified" is the standard notion: the safe set is a function of the observation law. Parts (ii) and (iii) are in
`PublicationRevision52b` (`interv_rule_same`, `interv_rule_tv`).
-/

namespace Paper1Revision57

/-- The safe actions of population `p`: loss at most the ceiling `c`. -/
def safeSet {Pop Action : Type*} (loss : Action → Pop → ℝ) (c : ℝ) (p : Pop) : Set Action :=
  {a | loss a p ≤ c}

/-- **Proposition T1.1(i).** If observations depend on the population only through its flow map, the observation law
identifies the flow map, and the loss depends on the population only through that map, then the set of safe actions
is a function of the observation law: there is `G` with `safeSet loss c p = G (obs (flow p))` for every population. -/
theorem interv_i_identified {Pop FlowMap Law Action : Type*} (flow : Pop → FlowMap) (obs : FlowMap → Law)
    (ℓ : Action → FlowMap → ℝ) (loss : Action → Pop → ℝ) (c : ℝ)
    (hobs : Set.InjOn obs (Set.range flow)) (hloss : ∀ a p, loss a p = ℓ a (flow p)) :
    ∃ G : Law → Set Action, ∀ p, safeSet loss c p = G (obs (flow p)) := by
  refine ⟨fun L => {a | ∃ q, obs (flow q) = L ∧ ℓ a (flow q) ≤ c}, fun p => ?_⟩
  ext a
  constructor
  · intro ha
    exact ⟨p, rfl, (hloss a p) ▸ ha⟩
  · rintro ⟨q, hq, ha⟩
    have hflow : flow q = flow p := hobs ⟨q, rfl⟩ ⟨p, rfl⟩ hq
    show loss a p ≤ c
    rw [hloss a p, ← hflow]
    exact ha

/-- Equivalently: two populations with the same observation law have the same safe actions. -/
theorem interv_i_same_law {Pop FlowMap Law Action : Type*} (flow : Pop → FlowMap) (obs : FlowMap → Law)
    (ℓ : Action → FlowMap → ℝ) (loss : Action → Pop → ℝ) (c : ℝ)
    (hobs : Set.InjOn obs (Set.range flow)) (hloss : ∀ a p, loss a p = ℓ a (flow p)) (p p' : Pop)
    (hlaw : obs (flow p) = obs (flow p')) : safeSet loss c p = safeSet loss c p' := by
  obtain ⟨G, hG⟩ := interv_i_identified flow obs ℓ loss c hobs hloss
  rw [hG p, hG p', hlaw]

/-- The hypotheses are satisfiable: the identity observation law identifies every flow map. -/
theorem interv_i_instance : ∃ G : ℝ → Set ℝ, ∀ p : ℝ,
    safeSet (fun (a q : ℝ) => a * q) 1 p = G (id (id p)) :=
  interv_i_identified (Pop := ℝ) (FlowMap := ℝ) (Law := ℝ) (Action := ℝ) id id (fun a q => a * q)
    (fun a q => a * q) 1 (fun _ _ _ _ h => h) (fun _ _ => rfl)

end Paper1Revision57
