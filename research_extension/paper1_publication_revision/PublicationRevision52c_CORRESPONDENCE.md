# PublicationRevision52c: correspondence note (Supplement Theorem `n:recordvalue`, part (i), arbitrary record spaces)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision52c.lean` (namespace `Paper1Revision52`, 8 theorems), `PublicationRevision52cAxioms.lean`.
Import: `PublicationRevision52a`.

## Status

Part (i) of Theorem `n:recordvalue`: FULLY closed for measurable deterministic policy rules on an arbitrary
measurable record space (randomized rules are covered by `record_gain_le_tv`, in a less direct form, difference 2).
Parts (ii) and (iii) are not in this file.

## Paper statement (quoted, `Paper1_JEDC_online_supplement.tex`)

> \begin{theorem}[More data does not substitute for records]\label{n:recordvalue}
> Consider one supervisory cycle with two equally likely states: in state $1$ the untagged group of Theorem~\ref{n:paradox} is present at distance $\delta$ from its neighbor, and in state $0$ the record comes from the closest merged economy. A policy $\theta$ in a compact set $\Theta$ earns welfare $W(\theta, \omega)$, continuous in $\theta$. Let $W_\varnothing = \max_\theta \tfrac12\{W(\theta, 0) + W(\theta, 1)\}$ be the best welfare without information, and $V^* = \tfrac12\{\max_\theta W(\theta, 0) + \max_\theta W(\theta, 1)\} - W_\varnothing \ge 0$ the value of knowing the state, which an owner-linked record supplies.

> \begin{enumerate}
>   \item[(i)] \emph{Value of a record.} Every policy chosen from a record whose laws in the two states are $P_0$ and $P_1$ gains at most $\TV(P_0, P_1)\, V^* \le V^* \sqrt{\KL(P_1 \| P_0)/2}$ over $W_\varnothing$.


## Lean statements (verbatim)

```lean
/-- Best welfare without information, `W∅ = max_θ ½{W(θ, 0) + W(θ, 1)}`. -/
noncomputable def welfareNoInfo (W0 W1 : Θ → ℝ) : ℝ := ⨆ θ, (W0 θ + W1 θ) / 2

/-- Value of knowing the state, `V* = ½{max_θ W(θ, 0) + max_θ W(θ, 1)} - W∅`. -/
noncomputable def valueOfState (W0 W1 : Θ → ℝ) : ℝ :=
  ((⨆ θ, W0 θ) + (⨆ θ, W1 θ)) / 2 - welfareNoInfo W0 W1
```

```lean
/-- **Theorem `n:recordvalue` (i), total-variation form.** `Θ` compact, `W(·, 0)`, `W(·, 1)` continuous, record laws
`P₀, P₁` on an arbitrary measurable space, `pol` any measurable policy rule. The gain of the policy over `W∅`, under
equal priors, is at most `TV(P₀, P₁) V*`. -/
theorem record_value_le_tv [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ) (hpol : Measurable pol) :
    (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1 ≤
      tvDist P0 P1 * valueOfState W0 W1 := by
```

```lean
/-- **Theorem `n:recordvalue` (i), divergence form with a budget.** If `KL(P₁ ‖ P₀) ≤ κ`, the gain is at most
`TV(P₀, P₁) V* ≤ V* √(κ/2)`. -/
theorem record_value_le_kl [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ) (hpol : Measurable pol)
    {κ : ℝ} (hκ : klDiv P1 P0 ≤ ENNReal.ofReal κ) :
    (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1 ≤
        tvDist P0 P1 * valueOfState W0 W1 ∧
      tvDist P0 P1 * valueOfState W0 W1 ≤ valueOfState W0 W1 * Real.sqrt (κ / 2) := by
```

```lean
/-- **Theorem `n:recordvalue` (i)** with the divergence itself (finite): the gain is at most
`TV(P₀, P₁) V* ≤ V* √(KL(P₁ ‖ P₀)/2)`. -/
theorem record_value_le_sqrt_kl [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ) (hpol : Measurable pol)
    (hfin : klDiv P1 P0 ≠ ⊤) :
    (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1 ≤
        tvDist P0 P1 * valueOfState W0 W1 ∧
      tvDist P0 P1 * valueOfState W0 W1 ≤
        valueOfState W0 W1 * Real.sqrt ((klDiv P1 P0).toReal / 2) :=
```

The underlying integral inequality:

```lean
/-- **Value of a record, integral form.** For record laws `P₀, P₁` and integrable record-measurable welfare
`u₀, u₁` (welfare of the chosen policy in states 0 and 1) with `u₀ ≤ M₀`, `u₁ ≤ M₁` and `(u₀ + u₁)/2 ≤ W∅`
pointwise, the expected welfare under equal priors is at most `W∅ + TV(P₀, P₁)((M₀ + M₁)/2 - W∅)`. -/
theorem record_gain_le_tv (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (u0 u1 : X → ℝ) (iu0 : Integrable u0 P0) (iu1 : Integrable u1 P1) (Wn M0 M1 : ℝ)
    (h0 : ∀ x, u0 x ≤ M0) (h1 : ∀ x, u1 x ≤ M1) (hn : ∀ x, (u0 x + u1 x) / 2 ≤ Wn) :
    (∫ x, u0 x ∂P0 + ∫ x, u1 x ∂P1) / 2 ≤ Wn + tvDist P0 P1 * ((M0 + M1) / 2 - Wn) := by
```


## Differences and modelling choices

1. The policy set is a type `Θ` with `[TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
   [OpensMeasurableSpace Θ]` (the paper's compact set `Θ`, taken as the whole type; nonemptiness is implicit in the
   paper; the measurable structure must make open sets measurable so that `W ∘ pol` is measurable). Welfare is two
   continuous functions `W0, W1 : Θ → ℝ` (`W(·, 0)`, `W(·, 1)`).
2. "Every policy chosen from a record" is a measurable map `pol : X → Θ`. A randomized rule (a kernel from records
   to policies) is not stated in this form; it is covered by `record_gain_le_tv` with
   `uᵢ(x) = ∫ Wᵢ dκ(x)`, since that theorem only needs `u₀ ≤ M₀`, `u₁ ≤ M₁`, `(u₀ + u₁)/2 ≤ W∅` pointwise and
   integrability. That instantiation is not written as a theorem.
3. `W∅` and `V*` are defined with `⨆` instead of `max`. On a compact nonempty `Θ` with continuous welfare the
   supremum is attained (`exists_eq_iSup_of_compact`), so they agree with the paper.
4. The gain is `(∫ W0(pol x) dP0 + ∫ W1(pol x) dP1)/2 - W∅`: equal priors, as in the paper ("two equally likely
   states").
5. `P0, P1` are arbitrary probability measures on an arbitrary measurable space `X`. The paper's description of the
   two states (untagged group at distance `δ`; closest merged economy) is not modelled and is not needed for (i).
6. Second inequality: direction `KL(P₁ ‖ P₀)` as in the paper (`klDiv P1 P0`). `record_value_le_sqrt_kl` needs
   `klDiv P1 P0 ≠ ⊤` (necessary in Lean because `(⊤).toReal = 0`; when the divergence is infinite the paper's bound
   is trivially true in `[0, ∞]`). `record_value_le_kl` is the budget form with no finiteness hypothesis. Constant
   `√(KL/2)` matches.
7. Satisfiability: the hypotheses are type-class side conditions and continuity; any compact metric `Θ` (for
   example a closed interval with its Borel sets) with continuous welfare satisfies them. There is no instance
   theorem, and none is needed for non-vacuity.

## Problems found

None.

## What remains open

* Parts (ii) and (iii) of Theorem `n:recordvalue` (crowding bounds and record choice) are not addressed here.
* The explicit kernel form of a randomized policy (difference 2).

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52cAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52c.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 8 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision52c.lean` is listed in
`PublicationRevision52cAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision52c.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision52c.lean
```

Result of the grep: no match.
