# PublicationRevision51c: correspondence note (Main Theorem 7.1(ii) for the cutoff rule: margins uniform in Δη, decision, one law)

Files (all new; no existing file was edited):

| File | Content |
| --- | --- |
| `PublicationRevision51c.lean` | Node ordering of the Gauss/Gauss–Radau pair; node margin and budget margin of the horizon hard pair, uniform in `Δ`; the plug-in decision at the midpoint ceiling; the one-law form with the lower bound |
| `PublicationRevision51cAxioms.lean` | `#print axioms` for all 8 theorems of the file |

All new declarations are in namespace `Paper1Revision51`. Imports: `PublicationRevision51b`, `PublicationRevision41j`.
The file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`); every theorem prints
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `set_option`.

Reused, not re-proved: `gauss_radau_paper_pair` (41j); `horizon_of_rules`, `econBudget`, `horizonRemoved` (41b);
`stationary_matched_length`, `stationaryRecordLaw` (41e); `recordLaw` (41f); `horizonBudget`, `groupLoad`,
`pronyEstimate` (48a); `confLog`, `thm_7_1_ii_decide_logconf` (48e, horizon conjunct); `pair_in_class` (48f);
`cohortFilter_passive_recursion`, `recordLaw_cohortFilter`, `economy_bounds_of_window` (51b).

## Paper statement (quoted)

Main text, Theorem 7.1(ii) (`\label{n:separation}`): "On these classes, such a record also suffices to decide, with
both error probabilities at most $1/4$, for every ceiling at a fixed distance from the post-restriction budget. For
the cutoff rule, this guarantee also assumes that every memory lies at a fixed multiple of $\Delta\eta$ from the
cutoff."

Proposition 7.2(iii) (`\label{n:target}`): "Halting every group whose memory rate lies below a cutoff
$\hat r \in (0, 1)$ likewise fails to be kernel-determined. Under the conditions of Theorem~\ref{n:cost}, for every
$K \ge 2$ and all small $\Delta\eta > 0$, there exist two $K$-group economies with memories in
$[\hat r - \Delta\eta, \hat r + 2\Delta\eta]$ whose merged measures match moments $0, \dots, 2K-2$. In one economy the
restriction removes at least $\kappa W/K^2$ of the budget, where $W$ is the total merged weight. In the other it
removes nothing. Over a nonempty interval of ceilings $\bar{s}$, the restriction satisfies the ceiling in one economy
and breaches it in the other. [...] From one passive record it requires $T \ge c (\Delta\eta)^{-(4K-2)}$."

Claims register, row Thm. `n:separation`, paper-only column: "(ii): a margin uniform in $\Delta\eta$ for the cutoff
hard pair of Proposition~\ref{M-n:target}(iii)". Revision 48 note, item 4: "For the horizon hard pair (Proposition
7.2(iii)) the analogue of 48f was not formalized; the node margin there is the fixed rescaled distance of the Gauss
and Gauss–Radau nodes from the cutoff, which is positive for the explicit construction but was not extracted in Lean."

## The pair and the placement

The paper's pair (`gauss_radau_paper_pair`, file 41j; the pair of `prop_7_2_iii_horizon_gauss_paper`): the `K`-point
Gauss–Legendre rule `(s^G, ω^G)` (nodes in `(−1, 1)`) and the left Gauss–Radau rule `(s^R, ω^R)` (`s^R_0 = −1`,
`ω^R_0 = 1/K²`), moments equal through degree `2K − 2`. Placement as in `horizon_of_rules`: memories `r_c + Δ s_i` with
`r_c = horizonCentre (s^G_0) r̂ Δ = r̂ + Δ(1 − s^G_0)/2`; the cutoff is `r̂`.

## (a) The node margin

The rescaled distance of node `s` from the cutoff is `|(1 − s^G_0)/2 + s|`. For Gauss nodes (`s ≥ s^G_0`) it is at
least `(1 + s^G_0)/2`; for the Radau endpoint `s^R_0 = −1` it equals `(1 + s^G_0)/2`. For the other Radau nodes the
extraction needs that no Radau node lies at `(s^G_0 − 1)/2`; this is proved in the stronger form
**every Radau node other than `−1` lies strictly above the smallest Gauss node** (`radau_node_above_gauss`), from the
matched moments and positive weights alone: if `s^R_1 ≤ s^G_0`, the polynomial
`p(x) = (x − s^G_0) ∏_{i ≥ 2} (x − s^R_i)²` (degree `2K − 3 < 2K − 1`, so both rules integrate it alike,
`poly_moment_match`) is `≥ 0` at every Gauss node, `≤ 0` at every Radau node and `< 0` at `−1`, a contradiction.

```lean
theorem radau_node_above_gauss {K : ℕ} (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ)
    (hsGm : StrictMono sG) (hsRm : StrictMono sR) (hsR0 : sR ⟨0, by omega⟩ = -1)
    (hsG0 : -1 < sG ⟨0, by omega⟩) (hωGp : ∀ i, 0 < ωG i) (hωRp : ∀ i, 0 < ωR i)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) :
    ∀ i : Fin K, i ≠ ⟨0, by omega⟩ → sG ⟨0, by omega⟩ < sR i
```

```lean
theorem horizon_node_margin {K : ℕ} (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ)
    (hsGm : StrictMono sG) (hsRm : StrictMono sR) (hsR0 : sR ⟨0, by omega⟩ = -1)
    (hsG0 : -1 < sG ⟨0, by omega⟩) (hωGp : ∀ i, 0 < ωG i) (hωRp : ∀ i, 0 < ωR i)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) :
    0 < (1 + sG ⟨0, by omega⟩) / 2 ∧
    (∀ i, (1 + sG ⟨0, by omega⟩) / 2 ≤ |(1 - sG ⟨0, by omega⟩) / 2 + sG i|) ∧
    (∀ i, (1 + sG ⟨0, by omega⟩) / 2 ≤ |(1 - sG ⟨0, by omega⟩) / 2 + sR i|)
```

So `ν = (1 + s^G_0)/2 > 0` is a constant of the rule (depends only on `K`), and every memory of both economies is at
distance at least `ν Δ` from the cutoff (`horizon_node_margin_memory`).

## (b) The budget margin

`horizonBudget a κ r_c Δ r̂ (s, W ω) = econBudget a κ q − horizonRemoved κ r̂ q rate` for the cohort economy
(`horizonBudget_cohort`). By `horizon_of_rules`: the budgets differ by at most `2κWΔ^{2K−1}/μ^{2K}`, the restriction
removes nothing in the Gauss economy and at least `κ W ω^R_0` in the Radau economy. For `Δ < δ = min(1, ω^R_0 μ^{2K}/4)`,
`Δ^{2K−1} ≤ Δ`, so the post-restriction budgets differ by at least `κ W ω^R_0/2 = κW/(2K²)`; the midpoint ceiling is at
distance at least `κW/(4K²)` from both.

## (c) The decision, and the final theorems (verbatim)

`horizon_pair_decides_of_rules` proves (a), (b) and the decision for any pair satisfying the hypotheses of
`horizon_of_rules`, with arbitrary filters `ψ₁, ψ₂` satisfying the 48-series hypotheses; the decision is 48e's
`thm_7_1_ii_decide_logconf` (horizon conjunct) with `μ_d = κ W ω^R_0/4`, `ν = (1 + s^G_0)/2`, `m = 1 − s`, `r̄ = 1 − μ`,
`W̄ = W`, and the class of `pair_in_class`.

On the paper's pair (general filters, as 48f):

```lean
theorem thm_7_1_ii_horizon_hard_pair_decides (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
      (∀ i : Fin K, i ≠ ⟨0, by omega⟩ → sG ⟨0, by omega⟩ < sR i) ∧
      0 < (1 + sG ⟨0, by omega⟩) / 2 ∧
      ∀ (a κ W μ s : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → μ < 1 → a + κ * (W / μ) ≤ s → s < 1 →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ rhat : ℝ, Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤
            |horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sG i - rhat|) ∧
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤
            |horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sR i - rhat|) ∧
          κ * W / (2 * (K : ℝ) ^ 2) ≤
            horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) -
              horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sR, fun i => W * ωR i) ∧
          ∀ β : ℝ, 0 < β → β ≤ 1 →
          ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
          ∀ (σ : ℝ), 0 < σ →
          ∀ (ψ₁ ψ₂ : ℕ → ℝ),
            ψ₁ 0 = 1 → (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
              Paper1Revision40.passiveAR univ (fun i => W * ωG i)
                (fun i => horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sG i) a κ k * ψ₁ (j - k)) →
            ψ₂ 0 = 1 → (∀ j, ψ₂ (j + 1) = ∑ k ∈ Finset.range (j + 1),
              Paper1Revision40.passiveAR univ (fun i => W * ωR i)
                (fun i => horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sR i) a κ k * ψ₂ (j - k)) →
            (recordLaw n ψ₁ σ).real {y | horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              (horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) +
                horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                  (sR, fun i => W * ωR i)) / 2} ≤ β ∧
            (recordLaw n ψ₂ σ).real {y | ¬ horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              (horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) +
                horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                  (sR, fun i => W * ωR i)) / 2} ≤ β
```

One-law form (lower and upper bound for the same economies and the same `stationaryRecordLaw`, together with the
clauses of Proposition 7.2(iii)):

```lean
theorem thm_7_1_ii_horizon_one_law (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
      0 < (1 + sG ⟨0, by omega⟩) / 2 ∧
      ∀ (a κ W μ s σ : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → μ < 1 → a + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ rhat : ℝ, Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        ∀ (q rate q' rate' : Fin K → ℝ),
          (∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i) →
          (∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i) →
          (∀ i, q i * rate i = W * ωG i) → (∀ i, q' i * rate' i = W * ωR i) →
          (∀ i, rhat - Δ ≤ 1 - rate i ∧ 1 - rate i ≤ rhat + 2 * Δ) ∧
          (∀ i, rhat - Δ ≤ 1 - rate' i ∧ 1 - rate' i ≤ rhat + 2 * Δ) ∧
          |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
          horizonRemoved κ rhat q rate = 0 ∧
          κ * W / (K : ℝ) ^ 2 ≤ horizonRemoved κ rhat q' rate' ∧
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤ |(1 - rate i) - rhat|) ∧
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤ |(1 - rate' i) - rhat|) ∧
          κ * W / (2 * (K : ℝ) ^ 2) ≤
            (econBudget a κ q - horizonRemoved κ rhat q rate) -
              (econBudget a κ q' - horizonRemoved κ rhat q' rate') ∧
          (∀ sbar, econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar →
            sbar < econBudget a κ q - horizonRemoved κ rhat q rate →
            econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar ∧
            ¬ (econBudget a κ q - horizonRemoved κ rhat q rate ≤ sbar)) ∧
          (∀ (n : ℕ) (Acc : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet Acc →
            (stationaryRecordLaw a κ q rate σ n).real Acc ≤ 1 / 4 →
            (stationaryRecordLaw a κ q' rate' σ n).real Accᶜ ≤ 1 / 4 →
            (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
          (∀ β : ℝ, 0 < β → β ≤ 1 →
            ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
            (stationaryRecordLaw a κ q rate σ n).real {y | horizonBudget a κ
                (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - horizonRemoved κ rhat q rate) +
                (econBudget a κ q' - horizonRemoved κ rhat q' rate')) / 2} ≤ β ∧
            (stationaryRecordLaw a κ q' rate' σ n).real {y | ¬ horizonBudget a κ
                (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - horizonRemoved κ rhat q rate) +
                (econBudget a κ q' - horizonRemoved κ rhat q' rate')) / 2} ≤ β)
```

Reading: `δ, A, B` depend only on the primitives `(a, κ, W, μ, s)` and on `K`, not on `Δ`, the cutoff `r̂`, the record or
`β`. For every `Δ < δ` and every cutoff with `Δ ≤ r̂`, `r̂ + 2Δ ≤ 1 − μ`: any test with both errors at most `1/4` needs
`n ≥ (1 − s)^{10} μ^{4K}/(4096 κ² W²) · Δ^{-(4K−2)}`, while the plug-in decision at the midpoint ceiling errs with
probability at most `β` in each economy once `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`, `L ≤ A(1 + log(1/Δ))`.

## Differences from the paper (every one)

1. **Record length / confidence factor.** Same form as 48f: `L + B L (1 + confLog L β)² Δ^{-(4K−2)}`, i.e. of order
   `log(1/Δ) (log log(1/Δ) + log(1/β))² Δ^{-(4K−2)}`: "that length up to a logarithm", with an extra
   `(log log(1/Δ))²` at fixed `β`. The Chebyshev form (`β^{-1}`, 48a) was not carried to the horizon pair.
2. **Supervisor's knowledge.** The plug-in rule uses the centring `r_c = r̂ + Δ(1 − s^G_0)/2` and the spacing `Δ`
   (class centring and spacing known, as in 48); `s^G_0` is a constant of the rule.
3. **Hypotheses.** `a ≥ 0`, `0 < μ < 1`, stability `a + κW/μ ≤ s < 1`, window `Δ ≤ r̂`, `r̂ + 2Δ ≤ 1 − μ`
   (Proposition 7.2(iii)'s window inside `[0, 1 − μ]`), `σ > 0`. Satisfiable, e.g. `a = 0`, `κ = 1`, `W = 1/4`,
   `μ = s = 1/2`, `r̂ = 1/4`, `Δ ≤ 1/8`; the cohort parametrization `(q, rate)` always exists
   (`cohort_economy_exists`, 51b).
4. **"All small Δη".** The margins and the decision hold for `Δ < δ = min(1, μ^{2K}/(4K²))` (explicit).
5. **Ceiling.** The decision is proved at the midpoint ceiling, the natural choice whose distance from both budgets
   does not shrink with `Δ` (`≥ κW/(4K²)`). For any ceiling at a fixed distance `μ_d` from the post-restriction budget,
   48e's theorem applies with `ν` above and the same law.
6. **ν explicitly.** `ν = (1 + s^G_0)/2` with `s^G_0` the smallest Gauss–Legendre node; Lean proves `ν > 0`
   (`−1 < s^G_0` from `gauss_rule`) but gives no numerical value.

## What remains open

Nothing of the item: the margin uniform in `Δη` for the cutoff hard pair (both the node margin and the budget
margin) is proved, the decision follows, and the one-law form combines it with the lower bound. Not done: the
Chebyshev-factor variant of the decision for this pair (difference 1).

## check.sh commands run (final exit status)

From `research_extension/paper1_publication_revision` (development: the scratch file
`/home/claude/leanbuild/scratch_R51/T51c1.lean` failed twice on the use of `natDegree_prod_le` and then compiled; the
file itself compiled at the first attempt):

```
/home/claude/leanbuild/check.sh /home/claude/leanbuild/scratch_R51/T51c1.lean                                  # exit 0
/home/claude/leanbuild/check.sh PublicationRevision51c.lean -o /home/claude/leanbuild/olean/PublicationRevision51c.olean   # exit 0
/home/claude/leanbuild/check.sh PublicationRevision51cAxioms.lean                                              # exit 0, 8 theorems, [propext, Classical.choice, Quot.sound]
```
