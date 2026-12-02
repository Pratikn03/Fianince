# PublicationRevision57b.lean: correspondence note

Subject: the Pinsker envelope of Online Supplement Theorem S9.4 (`n:paradox`) for randomized tests. Namespace
`Paper1Revision57`. `PublicationRevision54a.pinsker_envelope` covers non-randomized tests (measurable rejection
regions); this file covers every randomized test.

## Paper statement (quoted)

Online Supplement, Theorem S9.4 (`Paper1_JEDC_online_supplement.tex`):

> Every level-$\alpha$ test satisfies the Pinsker envelope $P_{\mathrm{d}}(J) - \alpha \le \sqrt{J/2}$, which part (i)
> uses.

Here $J$ is the Kullback--Leibler divergence from the economy at distance $\delta$ to the closest null economy, and
$P_{\mathrm{d}}(J)$ the test's detection probability.

## Lean statements (verbatim)

```lean
theorem pinsker_envelope_randomized {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {α J : ℝ} (hlevel : ∫ x, φ x ∂P0 ≤ α)
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) :
    ∫ x, φ x ∂P1 - α ≤ Real.sqrt (J / 2)

theorem pinsker_envelope_randomized_instance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∫ _x, (0 : ℝ) ∂P ≤ 0 ∧ klDiv P P ≤ ENNReal.ofReal 0 ∧ ∫ _x, (0 : ℝ) ∂P - 0 ≤ Real.sqrt (0 / 2)
```

## Correspondence

| Paper | Lean |
|---|---|
| a test | a measurable `φ : Ω → [0, 1]`, the probability of rejecting given the record (randomized tests included) |
| level $\alpha$ | `∫ φ dP₀ ≤ α` under the law `P₀` of the closest null economy (a level-$\alpha$ test of the composite null has size at most $\alpha$ there) |
| $P_{\mathrm{d}}(J)$ | `∫ φ dP₁`, the rejection probability under the law `P₁` of the economy at distance $\delta$ |
| divergence $J$ | `klDiv P₁ P₀ ≤ ENNReal.ofReal J` (the paper's $J$ is an equality; `≤` is more general) |
| $P_{\mathrm{d}}(J) - \alpha \le \sqrt{J/2}$ | the conclusion |

## Proof

`abs_integral_sub_le_tvDist` (a `[0, 1]`-valued function's integrals under two probability laws differ by at most the
total variation) and `tvDist_le_sqrt_of_klDiv_le` (Pinsker's inequality), both from `PublicationRevision52a.lean`.

## Hypotheses

Typing, measurability and `0 ≤ φ ≤ 1` (what a randomized test is), plus the level and divergence premises of the
paper's sentence. `pinsker_envelope_randomized_instance` shows them satisfiable.

## What is not formalized

Nothing of the sentence. The link between the model's price record and the divergence $J = cN\delta^n$ is a premise
of Theorem S9.4 (its setting), not a step of this envelope.

## Axioms

`PublicationRevision57bAxioms.lean`: both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
