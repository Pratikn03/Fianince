# PublicationRevision51b: correspondence note (Main Theorem 7.1(ii), halting the largest group: lower and upper bound for one record law)

Files (all new; no existing file was edited):

| File | Content |
| --- | --- |
| `PublicationRevision51b.lean` | Identification of the two Lean forms of the stationary record law; the 48f decision argument for any given pair; Theorem 7.1(ii) for the largest-group halt with both bounds for the same law |
| `PublicationRevision51bAxioms.lean` | `#print axioms` for all 13 theorems of the file |

All new declarations are in namespace `Paper1Revision51`. Imports: `PublicationRevision48f`, `PublicationRevision41e`.
The file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`); every theorem prints
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `set_option`.

Reused, not re-proved: `cohortAR`, `cohortFilter`, `stationaryRecordLaw`, `stationary_matched_length` (41e);
`recordLaw` (41f); `econBudget` (41b); `halt_of_rules`, `lemma_everyK` (41c); `haltLargestBudget`,
`haltLargestBudget_eq_econ`, `groupLoad`, `pronyEstimate` (48a); `confLog`, `thm_7_1_ii_decide_logconf` (48e);
`targetK_margin_eventually_half`, `pair_in_class`, `haltLargestBudget_rule` (48f);
`Paper1Revision40.passiveAR`, `Paper1Revision40.kernelTap`; `CurrentMM.cohortKernel`,
`p1_impulse_zero`, `p1_impulse_closed_loop_recursion`, `p1_targetK_separation`, `p1Activity`, `p1TargetKMargin`.

## Paper statement (quoted)

Main text, Theorem 7.1(ii) (`\label{n:separation}`), `Paper1_JEDC_main.tex`:

> (ii) *Targeted restrictions need composition.* Consider two restrictions: halting the largest group, and halting
> every group whose memory lies below a cutoff. For each, there are pairs of $K$-group economies with memory rates in
> an interval of length $3\Delta\eta$ on which, over a nonempty interval of ceilings, the restriction meets $\bar s$
> in one economy and breaches it in the other. Deciding which, with both error probabilities at most $1/4$, requires
> $T \ge c\,(\Delta\eta)^{-(4K-2)}$. On the compact classes of Theorem~\ref{n:cost}(iii), a record of that length up
> to a logarithm suffices to recover the composition to any fixed accuracy. On these classes, such a record also
> suffices to decide, with both error probabilities at most $1/4$, for every ceiling at a fixed distance from the
> post-restriction budget. [...] For halting the largest group, it covers the hard pair, at the midpoint ceiling,
> whose distance from both budgets does not shrink with $\Delta\eta$.

Setting: "A *passive record* is one stationary record of the pricing error with i.i.d. Gaussian news."

Claims register, row Thm. `n:separation`, hypotheses column: "the lower and upper bounds are stated for two Lean forms
of the stationary record law". Revision 48 note, item 5: "Lean does not contain a lemma identifying the two filters
for the same economy, so 'matching' is stated as two theorems, not one."

## The two filters (conventions matched)

* `cohortKernel q rate m = Σ_i q_i η_i (1 − η_i)^m` (`rate = η`); `kernelTap s w r j = Σ_{i∈s} w_i r_i^j`. With merged
  weights `w_i = q_i η_i` and memories `r_i = 1 − η_i` they are equal (`cohortKernel_eq_kernelTap`), hence
  `cohortAR a κ q rate = passiveAR univ w r a κ` (`cohortAR_eq_passiveAR`; both are `(if j = 0 then a else 0) + κ k_j`).
* `cohortFilter a κ q rate j = actualCohortImpulse a κ q rate j / κ` (reset impulse response over impact) satisfies
  `ψ 0 = 1` and the recursion `ψ_{j+1} = Σ_{k ≤ j} passiveAR_k ψ_{j−k}` for every `κ ≠ 0`, with no stability
  assumption (`cohortFilter_recursion`, from `p1_impulse_closed_loop_recursion`).
* The recursion determines the filter (`causal_filter_unique`), so every `ψ` allowed by the 48-series theorems
  **is** `cohortFilter` (`filter_eq_cohortFilter`), and `recordLaw n (cohortFilter …) σ` is by definition
  `stationaryRecordLaw … σ n` (`recordLaw_cohortFilter`, `rfl`).

```lean
theorem cohortFilter_passive_recursion {K : ℕ} (a κ : ℝ) (hκ : κ ≠ 0) (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) :
    cohortFilter a κ q rate 0 = 1 ∧
      ∀ j, cohortFilter a κ q rate (j + 1) =
        ∑ k ∈ range (j + 1), Paper1Revision40.passiveAR univ w r a κ k * cohortFilter a κ q rate (j - k)
```

```lean
theorem recordLaw_eq_stationaryRecordLaw {K : ℕ} (n : ℕ) (a κ : ℝ) (hκ : κ ≠ 0) (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) (σ : ℝ) (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j + 1) = ∑ k ∈ range (j + 1), Paper1Revision40.passiveAR univ w r a κ k * ψ (j - k)) :
    recordLaw n ψ σ = stationaryRecordLaw a κ q rate σ n
```

Both laws are the exact law of the actual stationary pricing-error record (`cohort_stationary_record_law`, 41e;
`Paper1Revision40.actual_error_record_law`), so this identifies two descriptions of one object.

Satisfiability of the economy hypotheses `(∀ i, 1 − rate i = r_i)`, `(∀ i, q i * rate i = w_i)`:
`cohort_economy_exists` (for memories `r_i < 1`: `η_i = 1 − r_i`, `q_i = w_i/(1 − r_i)`).

## The final theorem (verbatim)

```lean
theorem thm_7_1_ii_one_law (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      (∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) ∧
      ∀ (a κ W μ s rc σ : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → 0 < rc → rc < 1 - μ →
        a + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → Δ ≤ rc → rc + Δ ≤ 1 - μ →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ (q rate q' rate' : Fin K → ℝ),
          (∀ i, 1 - rate i = rc + Δ * s₁ i) → (∀ i, 1 - rate' i = rc + Δ * s₂ i) →
          (∀ i, q i * rate i = W * ω₁ i) → (∀ i, q' i * rate' i = W * ω₂ i) →
          ∀ hne : (univ : Finset (Fin K)).Nonempty,
          |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
          econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
          (∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
            sbar < econBudget a κ q - κ * univ.sup' hne q →
            econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
            ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
          (∀ (n : ℕ) (Acc : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet Acc →
            (stationaryRecordLaw a κ q rate σ n).real Acc ≤ 1 / 4 →
            (stationaryRecordLaw a κ q' rate' σ n).real Accᶜ ≤ 1 / 4 →
            (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
          (∀ β : ℝ, 0 < β → β ≤ 1 →
            ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
            (stationaryRecordLaw a κ q rate σ n).real {y | haltLargestBudget hne a κ rc Δ
                (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - κ * univ.sup' hne q) +
                (econBudget a κ q' - κ * univ.sup' hne q')) / 2} ≤ β ∧
            (stationaryRecordLaw a κ q' rate' σ n).real {y | ¬ haltLargestBudget hne a κ rc Δ
                (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - κ * univ.sup' hne q) +
                (econBudget a κ q' - κ * univ.sup' hne q')) / 2} ≤ β)
```

Proof: the pair is `lemma_everyK`'s (the pair of Proposition 7.2(ii), used by both 41e and 48f). The 7.2(ii) clauses
are `halt_of_rules`; the lower bound is `stationary_matched_length` at `J = 2K − 1` (exactly the proof of
`prop_7_2_ii_halt_everyK_stationary`); the upper bound is `halt_pair_decides_of_rules` (the proof of 48f's
`thm_7_1_ii_hard_pair_decides`, restated for an explicitly given pair because 48f states it only existentially) at
`m = 1 − s`, `r̄ = 1 − μ`, `W̄ = W`, with `ψ = cohortFilter` (`cohortFilter_passive_recursion`), the economy hypotheses
of file 48 derived from those of 41e (`economy_bounds_of_window`), and `haltLargestBudget` of the composition rewritten
as the paper's `R = S − κ max_i q_i` (`haltLargestBudget_cohort`).

Reading. For the same two economies `(q, rate)`, `(q', rate')` and the same law `stationaryRecordLaw`: any test with
both errors at most `1/4` needs `n ≥ c Δ^{-(4K−2)}`, `c = (1 − s)^{10} μ^{4K}/(4096 κ² W²)`; and the plug-in decision at
the midpoint ceiling errs with probability at most `β` in each economy once
`n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`, `L ≤ A(1 + log(1/Δ))`. With `β = 1/4` both errors are at most `1/4`
at a length that matches the lower bound up to the factor `L (1 + confLog L (1/4))² ≍ log(1/Δ) (log log(1/Δ))²`.

## Differences from the paper (every one)

1. **Confidence factor.** The upper bound carries `(1 + log(2(L² + L)/β))²` (48e/48f); at fixed `β` this is
   `log(1/Δ) (log log(1/Δ))² Δ^{-(4K−2)}`, i.e. "that length up to a logarithm" with an extra `(log log)²`. The
   Chebyshev form (`1/β`, 48a's `thm_7_1_ii_decide`) was not carried to the one-law theorem.
2. **Supervisor's knowledge.** The plug-in rule uses the class centring `r_c` and spacing `Δ` (as in 41d/41f/41k/48).
3. **Extra hypotheses** relative to the 41e lower bound, needed by the upper bound (Theorem 6.2's setting):
   `a ≥ 0`, `Δ ≤ r_c` (memories `r_c + Δ s_i ≥ 0`), `r_c < 1 − μ` (so that `r̄ = 1 − μ ≥ 0` is fixed before `Δ`).
   The stability condition is the 41e one, `a + κ W/μ ≤ s < 1`; it implies 48's `a + κ Σ W ω_i/(1 − r_i) ≤ 1 − m` with
   `m = 1 − s`. All are satisfiable (e.g. `a = 0`, `κ = 1`, `W = 1/4`, `μ = s = 1/2`, `r_c = 1/4`, `Δ ≤ 1/4`).
4. **Midpoint ceiling.** The decision is proved at the midpoint `(R + R')/2` (the paper's statement for the hard
   pair); for other ceilings at a fixed distance from the post-halt budget, 48e's `thm_7_1_ii_decide_logconf` applies
   with the same law after `recordLaw_eq_stationaryRecordLaw`.
5. The constants `δ, A, B` depend on the primitives `(a, κ, W, μ, s, r_c)` and on `K` (through the rules), not on `Δ`,
   the record, or `β`.

## What remains open

Nothing of the item: the two record laws are identified for every economy, and Theorem 7.1(ii)'s lower and upper
bound for the largest-group halt are one theorem about one law. (The horizon rule is file 51c.)

## check.sh commands run (final exit status)

From `research_extension/paper1_publication_revision` (development runs that failed and were fixed: two, an ambiguous
`mem_range`, a hypothesis `0 ≤ 1 − μ` not derivable from the first draft's assumptions (replaced by `r_c < 1 − μ`),
and a `linarith` step):

```
/home/claude/leanbuild/check.sh PublicationRevision51b.lean -o /home/claude/leanbuild/olean/PublicationRevision51b.olean   # exit 0
/home/claude/leanbuild/check.sh PublicationRevision51bAxioms.lean                                              # exit 0, 13 theorems, [propext, Classical.choice, Quot.sound]
```
