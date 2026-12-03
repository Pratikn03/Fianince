# PublicationRevision58.lean: correspondence note

Subject: main text Theorem 4.2 (`n:ident`, "What prices identify") as one Lean statement. Namespace
`Paper1Revision58`. The Lean project already proves the two equivalences the theorem rests on; this file composes them
for the price path that model (1) produces.

## Paper statement (quoted)

Main text, Theorem 4.2 (`Paper1_JEDC_main.tex`):

> In model (1), fix known $(a, \kappa)$, $x_{-1} = 0$, and zero initial group states, and compare noiseless probe
> responses (Section S-`sec:suff`). Two economies produce identical price responses to every probe sequence if and
> only if their merged measures $M$ coincide.

## Lean statements (verbatim)

```lean
def flowMap {K : ℕ} (w r : Fin K → ℝ) : (ℕ → ℝ) → ℕ → ℝ := fun x t => eqAggFlow w r x t

noncomputable def state (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) : ℕ → ℝ × (Fin K → ℝ)
  | 0 => (κ * v 0, fun _ => κ * v 0)
  | t + 1 =>
    (a * (state a κ w r v t).1 + κ * (∑ i, w i * (state a κ w r v t).2 i + v (t + 1)),
      fun i => r i * (state a κ w r v t).2 i
        + (a * (state a κ w r v t).1 + κ * (∑ i, w i * (state a κ w r v t).2 i + v (t + 1))))

noncomputable def response (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun t => (state a κ w r v t).1

theorem thm_4_2_what_prices_identify (a κ : ℝ) (hκ : κ ≠ 0) {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    (∀ v : ℕ → ℝ, response a κ w r v = response a κ w' r' v) ↔
      ∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ

theorem thm_4_2_relation (a κ : ℝ) (hκ : κ ≠ 0) {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    ProbeResponses a κ (flowMap w r) = ProbeResponses a κ (flowMap w' r') ↔
      ∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ

theorem response_isPath (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v : ℕ → ℝ) :
    ProbePricePath a κ (flowMap w r) v (response a κ w r v)

theorem path_unique (a κ : ℝ) {K : ℕ} (w r : Fin K → ℝ) (v x : ℕ → ℝ)
    (hx : ProbePricePath a κ (flowMap w r) v x) : x = response a κ w r v

theorem thm_4_2_example :
    ∃ v : ℕ → ℝ, response 0 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) v
      ≠ response 0 1 (fun _ : Fin 1 => (2 : ℝ)) (fun _ => (1 / 2 : ℝ)) v
```

The file also proves `eqMem_congr`, `state_snd` and `probeResponses_eq_graph`, which are steps of the proof.

## Correspondence

| Paper | Lean |
|---|---|
| model (1), no news, $x_{-1} = 0$, zero initial group states | `state`: at date 0 the price is `κ v 0`; afterwards `x_{t+1} = a x_t + κ (∑ i, w i * (memory of group i) + v (t+1))`, and each group's memory is updated by `r i * memory + price` |
| an economy (a finite trader population) | weights `w : Fin K → ℝ` and memory rates `r : Fin K → ℝ`, with `w i = q_i η_i` and `r i = 1 - η_i`; any signs, rates may repeat, and the two economies may have different `K` |
| known $(a, \kappa)$ | the same `a` and `κ` on both sides, with `κ ≠ 0` (the paper's $\kappa > 0$) |
| a probe sequence | `v : ℕ → ℝ`, every real sequence |
| the price response to a probe sequence | `response a κ w r v` |
| identical price responses to every probe sequence | `∀ v, response a κ w r v = response a κ w' r' v` |
| the merged measures coincide | `∀ ρ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ`: the total weight at every rate agrees |

`response_isPath` and `path_unique` show that `response` is the one path satisfying the project's probing recursion
`ProbePricePath`, so the theorem is about the same object as `CurrentMM.p1_general_identification_iff`.

## Proof

`thm_4_2_relation` composes `CurrentMM.p1_general_identification_iff` (equal response relations if and only if equal
flow maps) with `CurrentMM.p1_eq_unbounded_horizon_merged` (equal aggregate flow at every horizon if and only if equal
merged weights). `probeResponses_eq_graph` identifies the response relation with the graph of `response`.

## Hypotheses

Only `κ ≠ 0`. `thm_4_2_example` shows the statement has content: two one-group economies with different weights are
separated by some probe sequence.

## What is not formalized

Nothing of the theorem's sentence. The remark after it (the kernel is a minimal identifying functional) combines it
with Theorem 4.1, which has its own receipts.

## Axioms

`PublicationRevision58Axioms.lean`: all 8 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
