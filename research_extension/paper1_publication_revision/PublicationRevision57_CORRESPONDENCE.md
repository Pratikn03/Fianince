# PublicationRevision57.lean: correspondence note

Subject: Technical Appendix Proposition T1.1 (`n:interv`), part (i). Namespace `Paper1Revision57`. Parts (ii) and
(iii) are in `PublicationRevision52b.lean` (`interv_rule_same`, `interv_rule_tv`).

## Paper statement (quoted)

Technical Appendix, Proposition `n:interv` (`Paper1_Technical_Appendix.tex`):

> Suppose supervisory observations depend on the trader population only through its aggregate flow map.
> (i) If the observation law identifies the flow map and the loss depends on the population only through that map,
> the set of safe actions is identified in that experiment.

## Lean statements (verbatim)

```lean
def safeSet {Pop Action : Type*} (loss : Action → Pop → ℝ) (c : ℝ) (p : Pop) : Set Action :=
  {a | loss a p ≤ c}

theorem interv_i_identified {Pop FlowMap Law Action : Type*} (flow : Pop → FlowMap) (obs : FlowMap → Law)
    (ℓ : Action → FlowMap → ℝ) (loss : Action → Pop → ℝ) (c : ℝ)
    (hobs : Set.InjOn obs (Set.range flow)) (hloss : ∀ a p, loss a p = ℓ a (flow p)) :
    ∃ G : Law → Set Action, ∀ p, safeSet loss c p = G (obs (flow p))

theorem interv_i_same_law {Pop FlowMap Law Action : Type*} (flow : Pop → FlowMap) (obs : FlowMap → Law)
    (ℓ : Action → FlowMap → ℝ) (loss : Action → Pop → ℝ) (c : ℝ)
    (hobs : Set.InjOn obs (Set.range flow)) (hloss : ∀ a p, loss a p = ℓ a (flow p)) (p p' : Pop)
    (hlaw : obs (flow p) = obs (flow p')) : safeSet loss c p = safeSet loss c p'

theorem interv_i_instance : ∃ G : ℝ → Set ℝ, ∀ p : ℝ,
    safeSet (fun (a q : ℝ) => a * q) 1 p = G (id (id p))
```

## Correspondence

| Paper | Lean |
|---|---|
| trader population | `p : Pop` |
| aggregate flow map | `flow p : FlowMap` |
| observations depend on the population only through its flow map | the observation law of `p` is `obs (flow p)` |
| the observation law identifies the flow map | `Set.InjOn obs (Set.range flow)` |
| the loss depends on the population only through that map | `hloss : ∀ a p, loss a p = ℓ a (flow p)` |
| set of safe actions | `safeSet loss c p = {a | loss a p ≤ c}` (loss at most the ceiling) |
| identified in that experiment | a function `G` of the observation law with `safeSet loss c p = G (obs (flow p))` |

`interv_i_same_law` is the equivalent pairwise form: equal observation laws give equal safe sets.

## Hypotheses

The hypotheses are the proposition's own and are satisfiable: `interv_i_instance` takes the identity observation law,
which identifies every flow map, and the loss `a * q`.

## What is not formalized

The Technical Appendix does not define "safe". The Lean file takes an action to be safe when its loss is at most a
threshold `c`; the proof uses only that safety is decided by the loss, so any threshold rule gives the same result.
Identification is the standard notion (the target is a function of the observation law). `PublicationRevision52b`'s
note said part (i) had no Lean statement; this file supplies it.

## Axioms

`PublicationRevision57Axioms.lean`: all three theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
