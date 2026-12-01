# PublicationRevision41 — correspondence note (agent W6, items 8 and 10)

Files: `PublicationRevision41a.lean` (Theorem 7.5(ii)), `PublicationRevision41b.lean` (Theorem 7.1(ii)–(iii) targeted
lower bounds, Proposition 7.2(ii)–(iii)), `PublicationRevision41.lean` (umbrella; Theorem 7.5(iii) one group per side),
with `PublicationRevision41aAxioms.lean`, `PublicationRevision41bAxioms.lean`, `PublicationRevision41Axioms.lean`.
All compile through `check.sh` with `-DwarningAsError=true`; all 23 theorems print only
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `set_option`.

Paper source: `ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.tex` (Theorem 7.1 `n:separation`, Proposition 7.2
`n:target`, Theorem 7.5 `n:pilot`; proofs in Appendix `app:proofs`) and the Online Supplement (proofs of Proposition
`M-n:target`(i)–(iii)).

Dependencies reused (not re-proved): `Paper1Revision30.joint_pilot_budget_failure` (joint-law combination),
`Paper1Revision29.ceilingDecision`/`ceiling_decision_sound`, `CurrentMM.p1_reset_sum_tail`, `p1_mean_noise_tail`,
`p1_gaussian_hasSubgaussianMGF`, `p1_pilot_difference`, `p1_one_atom_recovery`, `p1_gauss_radau_general_K_exists`,
`p1_thm_passive_cost_matched`, `p1_targetK_budget_gap`, `p1_targetK_separation`, `p1_targetK_margin_eventually_pos`,
the K = 2 Gauss/Radau facts of `Paper1GaussRadau.lean`, and the reset-record helpers used by
`p1_thm_kcohort_gauss_radau_every_K`.

---

## Item 8 — Theorem 7.5 (pilot inference)

### Paper statement (7.5, preamble and (ii), quoted)

> Fix known $(a, \kappa)$, a memory bound $\bar r < 1$ and total merged weight at most $\bar W$. A restriction removes a
> set $R$ of groups [...] and leaves the other rules unchanged; in parts (i)–(iii) it also leaves impact and persistence
> unchanged. [...] The supervisor records $N_0$ experiments before the restriction and $N_1$ during a pilot, each recording
> kernel taps with independent $N(0, \sigma^2)$ noise (or, by Theorem 6.2, one passive record in each regime).
> (ii) *The effect.* The taps before the restriction minus the taps during the pilot are the moments of $M_R$. The
> restriction's budget effect $\kappa \int (1 - r)^{-1}\, dM_R$ is therefore estimated to accuracy $\epsilon$ with
> probability at least $1 - \beta$ from $N_0 = N_1 = O(\sigma^2 \kappa^2 \epsilon^{-2} \log(1/\epsilon) \log(1/\beta))$
> records, whatever the number of groups and their spacing.

Proof in the paper (Appendix): estimator $\kappa\sum_{m<L}(\hat k_m - \hat k^1_m)$, tail $\le \kappa\bar W\bar r^L/(1-\bar r)$,
Gaussian noise, "the argument for Theorem 7.1(i) gives the rate".

### Lean statement (verbatim)

```lean
theorem thm_7_5_ii_pilot_effect (κ rbar Wbar : ℝ) (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1)
    (hW : 0 < Wbar) :
    ∃ CL > 0, ∃ CN > 0, ∀ ε β : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < β → β ≤ 1 / 2 →
      ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ CL * Real.log (1 / ε) ∧
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i ≤ Wbar → (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N₀ N₁ : ℕ)
        (ξ₀ : Fin N₀ × Fin L → Ω → ℝ) (ξ₁ : Fin N₁ × Fin L → Ω → ℝ) (σsq : ℝ≥0), 0 < σsq →
        0 < N₀ → 0 < N₁ →
        CN * σsq * κ ^ 2 * Real.log (1 / ε) * Real.log (1 / β) / ε ^ 2 ≤ N₀ →
        CN * σsq * κ ^ 2 * Real.log (1 / ε) * Real.log (1 / β) / ε ^ 2 ≤ N₁ →
        (∀ q, Measurable (ξ₀ q)) → (∀ q, P.map (ξ₀ q) = gaussianReal 0 σsq) → iIndepFun ξ₀ P →
        (∀ q, Measurable (ξ₁ q)) → (∀ q, P.map (ξ₁ q) = gaussianReal 0 σsq) → iIndepFun ξ₁ P →
        P.real {ω | ε < |pilotEffectEstimate κ (observedRecord (popTap s w r) ξ₀ ω)
          (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω) - budgetEffect s p w r κ|} ≤ β
```

Definitions: `popTap s w r j = Σ_{i∈s} w i * r i ^ j`; `observedRecord k ξ ω (n, j) = k j + ξ (n, j) ω`;
`summedTaps y = Σ_{j : Fin L} (Σ_n y (n, j))/N`; `pilotEffectEstimate κ y₀ y₁ = κ * summedTaps y₀ - κ * summedTaps y₁`;
`budgetEffect s p w r κ = κ * Σ_{i ∈ s.filter p} w i / (1 - r i)`.

Proof chain (all in Lean): marginal bound of the baseline record and of the pilot record
(`scaled_record_failure`, from `record_sum_failure` ← `CurrentMM.p1_reset_sum_tail`), each at radius `ε/4` and level
`β/2`; truncation `pilot_truncation` (uses `p1_pilot_difference`: before-minus-pilot taps are the moments of `M_R`);
success of the concrete estimator on the intersection of the two good events (`pilot_effect_succeeds`); combination
under an arbitrary joint law by `Paper1Revision30.joint_pilot_budget_failure` (`pilot_effect_failure`); Gaussian noise
(`pilot_effect_failure_gaussian`); logarithmic depth `pilot_depth` and the count arithmetic `pilot_count`.

### Differences

1. The constant: `C_N = 96 C_L`, `C_L` explicit from `(κ, r̄, W̄)` (`pilot_depth`); explicit form available as
   `pilot_effect_failure` (`N ≥ 32 κ² L σ² log(4/β)/ε²`, tail `κ W̄ r̄^L/(1−r̄) ≤ ε/2`).
2. The O-statement is stated for `ε, β ∈ (0, 1/2]` (the regime where `log(1/ε), log(1/β)` are bounded below) and
   `0 < r̄` (`r̄ = 0` is a subcase of any positive bound), `σ² > 0`.
3. Weights `w_i ≥ 0`, memories `0 ≤ r_i ≤ r̄`, finite population (the paper's groups). The estimator uses the
   reset/tap-record model; the parenthetical alternative "one passive record in each regime" is **not** covered.
4. Dependence: the two regimes may have any joint law (stronger than the paper, which does not discuss it).
5. Extra policy result: `pilot_post_budget_ceiling` — the ceiling decision on the post-restriction budget read
   from the pilot record alone errs with probability at most `β/2`.

```lean
theorem pilot_post_budget_ceiling {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w r : ι → ℝ) (a κ rbar Wbar ε β ceiling : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N₁ L : ℕ} (ξ₁ : Fin N₁ × Fin L → Ω → ℝ) (v : ℝ≥0)
    (hκ : 0 < κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hε : 0 < ε) (hβ : 0 < β) (hL : 0 < L) (hN₁ : 0 < N₁) (hv : 0 < v)
    (htail : κ * Wbar * rbar ^ L / (1 - rbar) ≤ ε / 2)
    (hcount₁ : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N₁)
    (hind₁ : iIndepFun ξ₁ P) (hsub₁ : ∀ q, HasSubgaussianMGF (ξ₁ q) v P) :
    let post := a + κ * ∑ i ∈ s.filter (fun i => ¬ p i), w i / (1 - r i)
    let est := fun ω => a + κ * summedTaps (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω)
    P.real {ω | (Paper1Revision29.ceilingDecision (est ω) ε ceiling = some true ∧ ceiling ≤ post) ∨
      (Paper1Revision29.ceilingDecision (est ω) ε ceiling = some false ∧ post ≤ ceiling)} ≤ β / 2
```

### Theorem 7.5(iii), one group on each side (quoted)

> With one group on each side of the cut and weights at least $w_{\min} > 0$, weights and memories are recovered to
> accuracy $\epsilon$ from $O(\sigma^2 \epsilon^{-2} w_{\min}^{-2})$ records in each regime, independent of
> $\Delta\eta$, by $\hat w = \hat k_0$ and $\hat r = \hat k_1 / \hat k_0$ on each side.

```lean
theorem thm_7_5_iii_one_atom (wR rR wB rB wmin ε β : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N₀ N₁ : ℕ} (ξ₀ : Fin N₀ × Fin 2 → Ω → ℝ)
    (ξ₁ : Fin N₁ × Fin 2 → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hwmin : 0 < wmin) (hwmin1 : wmin ≤ 1) (hwR : wmin ≤ wR) (hwB : wmin ≤ wB)
    (hrR : 0 ≤ rR ∧ rR ≤ 1) (hrB : 0 ≤ rB ∧ rB ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ : 0 < β)
    (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hcount₀ : 128 * v * Real.log (8 / β) / (ε ^ 2 * wmin ^ 2) ≤ N₀)
    (hcount₁ : 128 * v * Real.log (8 / β) / (ε ^ 2 * wmin ^ 2) ≤ N₁)
    (hind₀ : iIndepFun ξ₀ P) (hsub₀ : ∀ q, HasSubgaussianMGF (ξ₀ q) v P)
    (hind₁ : iIndepFun ξ₁ P) (hsub₁ : ∀ q, HasSubgaussianMGF (ξ₁ q) v P) :
    P.real {ω |
      let y₀ := observedRecord (preTaps wR rR wB rB) ξ₀ ω
      let y₁ := observedRecord (pilotTaps wB rB) ξ₁ ω
      ¬ (|(tapAvg y₀ 0 - tapAvg y₁ 0) - wR| ≤ ε ∧
         |(tapAvg y₀ 1 - tapAvg y₁ 1) / (tapAvg y₀ 0 - tapAvg y₁ 0) - rR| ≤ ε ∧
         |tapAvg y₁ 0 - wB| ≤ ε ∧ |tapAvg y₁ 1 / tapAvg y₁ 0 - rB| ≤ ε)} ≤ β
```

Differences: the count carries the explicit `log(8/β)` (the paper's O fixes β); `w_min ≤ 1`, `ε ≤ 1` and memories in
`[0, 1]` are assumed (harmless normalisations: a smaller `w_min` is always a valid lower bound); sub-Gaussian noise
(Gaussian via `gaussian_noise_subgaussian`); arbitrary joint law across regimes.

### Satisfiability (item 8)
The population hypotheses hold for any finite population in the paper's class (e.g. `s = ∅`, or any `w ≥ 0`,
`r ∈ [0, r̄]`). The noise hypotheses (measurable coordinates, each with law `N(0, σ²)`, `iIndepFun` within a regime)
hold for the coordinate maps of the product measure `Measure.pi (fun _ => gaussianReal 0 σ²)` on
`(Fin N₀ × Fin L → ℝ) × (Fin N₁ × Fin L → ℝ)` (independence of coordinates of a product measure is Mathlib's
`iIndepFun_pi`); this instance is argued, not constructed in Lean. Counts and depth exist by `pilot_depth`.

### Item 8 status
* 7.5(ii): **closed end to end** for the tap-record (reset) observation model the theorem states.
* 7.5(iii) with one group on each side: **closed** (explicit `log(1/β)`).
* Open: 7.5(ii) with "one passive record in each regime" (needs the concrete passive marginal bounds, i.e. Theorem
  6.2 instantiated — W5's item 12; `Paper1Revision30.two_record_pilot_ceiling_error` then combines them);
  (7.5(iii) for general group counts is now closed in file 41d, see continuation below); 7.5(iv) rate (only the correction
  identity `p1_pilot_equilibrium_correction` and Revision 31 error steps exist); 7.5(i) is Proposition 7.2 (item 10).

---

## Item 10 — Theorems 7.1–7.2 (targeted action: passive comparator)

### Paper statements (quoted)

Proposition 7.2(iii):
> *Restriction by horizon.* Halting every group whose memory rate lies below a cutoff $\hat r \in (0, 1)$ likewise fails to
> be kernel-determined. Under the conditions of Theorem 6.1, for every $K \ge 2$ and all small $\Delta\eta > 0$, there exist
> two $K$-group economies with memories in $[\hat r - \Delta\eta, \hat r + 2\Delta\eta]$ whose merged measures match moments
> $0, \dots, 2K-2$. In one economy the restriction removes at least $\kappa W/K^2$ of the budget, where $W$ is the total
> merged weight; in the other it removes nothing. Over a nonempty interval of ceilings $\bar s$, the restriction
> satisfies the ceiling in one economy and breaches it in the other. Deciding between them from $N$ reset records with
> both errors at most $1/4$ requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$; from one passive record it requires
> $T \ge c (\Delta\eta)^{-(4K-2)}$.

Proposition 7.2(ii):
> *Targeted halt.* Halting the largest group does not. For every $K \ge 2$, there exist two $K$-group economies whose merged
> measures match moments $0, \dots, 2K-2$ (so their aggregate budgets differ only by $O((\Delta\eta)^{2K-1})$) while
> their largest groups differ by a fixed positive margin. Over a nonempty interval of ceilings $\bar s$, halting the
> largest group satisfies the ceiling in one economy and breaches it in the other. Deciding between them from $N$ reset
> records with both errors at most $1/4$ requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ under the reset contract of
> Theorem 6.1; from one passive record it requires $T \ge c (\Delta\eta)^{-(4K-2)}$.

Theorem 7.1(ii) (lower-bound half) and (iii) (second clause): the same targeted decisions require
$T \ge c(\Delta\eta)^{-(4K-2)}$ (passive) and $N \ge c\sigma^2(\Delta\eta)^{-(4K-2)}$ (reset). The first clause of 7.1(iii)
is `CurrentMM.p1_thm_reset_budget` (already machine-checked; unchanged).

### Lean statements (verbatim)

```lean
theorem prop_7_2_iii_horizon (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ∀ (a κ W μ s rhat Δ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        |a| + κ * (W / μ) ≤ s → s < 1 →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i) →
        (∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i) →
        (∀ i, q i * rate i = W * ωG i) → (∀ i, q' i * rate' i = W * ωR i) →
        (∀ i, rhat - Δ ≤ 1 - rate i ∧ 1 - rate i ≤ rhat + 2 * Δ) ∧
        (∀ i, rhat - Δ ≤ 1 - rate' i ∧ 1 - rate' i ≤ rhat + 2 * Δ) ∧
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
        horizonRemoved κ rhat q rate = 0 ∧
        κ * W * ωR ⟨0, by omega⟩ ≤ horizonRemoved κ rhat q' rate' ∧
        (2 * Δ ^ (2 * K - 1) < ωR ⟨0, by omega⟩ * μ ^ (2 * K) →
          econBudget a κ q' - horizonRemoved κ rhat q' rate' <
            econBudget a κ q - horizonRemoved κ rhat q rate ∧
          ∀ sbar, econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar →
            sbar < econBudget a κ q - horizonRemoved κ rhat q rate →
            econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar ∧
            ¬ (econBudget a κ q - horizonRemoved κ rhat q rate ≤ sbar)) ∧
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ (4 * K) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N)
```

```lean
theorem prop_7_2_ii_halt_matched {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty)
    (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hs₁ : ∀ i, |s₁ i| ≤ 1) (hs₂ : ∀ i, |s₂ i| ≤ 1)
    (hω₁ : ∀ i, 0 ≤ ω₁ i) (hω₂ : ∀ i, 0 ≤ ω₂ i) (hm₁ : ∑ i, ω₁ i = 1) (hm₂ : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j)
    (a κ W μ s rc Δ : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ) (hΔ : 0 < Δ) (hrc : 0 ≤ rc)
    (hwin : rc + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s) (hs1 : s < 1)
    (q rate q' rate' : Fin K → ℝ)
    (hr : ∀ i, 1 - rate i = rc + Δ * s₁ i) (hr' : ∀ i, 1 - rate' i = rc + Δ * s₂ i)
    (hq : ∀ i, q i * rate i = W * ω₁ i) (hq' : ∀ i, q' i * rate' i = W * ω₂ i) :
    |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
    κ * W * p1TargetKMargin (univ.sup' hne ω₁) (univ.sup' hne ω₂) (1 - rc) Δ (2 * K - 1) ≤
      (econBudget a κ q - κ * univ.sup' hne q) - (econBudget a κ q' - κ * univ.sup' hne q') ∧
    (0 < p1TargetKMargin (univ.sup' hne ω₁) (univ.sup' hne ω₂) (1 - rc) Δ (2 * K - 1) →
      econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
      ∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
        sbar < econBudget a κ q - κ * univ.sup' hne q →
        econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
        ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
    (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
      (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
      (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
      μ ^ (2 * (2 * K - 1 + 1)) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) /
        Δ ^ (2 * (2 * K - 1)) ≤ T) ∧
    (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
      (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A ≤ 1 / 4 →
      (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
        ≤ 1 / 4 →
      (v : ℝ) * μ ^ (2 * (2 * K - 1 + 1)) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) /
        Δ ^ (2 * (2 * K - 1)) ≤ N)
```

```lean
theorem prop_7_2_ii_halt_two (a κ W μ s rc : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ) (hrc : 0 ≤ rc)
    (hrc1 : rc < 1) (hs : |a| + κ * (W / μ) ≤ s) (hs1 : s < 1) :
    ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
      ∀ (q rate q' rate' : Fin 2 → ℝ),
        (∀ i, 1 - rate i = rc + Δ * grGNode i) → (∀ i, 1 - rate' i = rc + Δ * grRNode i) →
        (∀ i, q i * rate i = W * grGWeight i) → (∀ i, q' i * rate' i = W * grRWeight i) →
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ 3 / μ ^ 4 ∧
        econBudget a κ q' - κ * univ.sup' univ_nonempty q' <
          econBudget a κ q - κ * univ.sup' univ_nonempty q ∧
        (∀ sbar, econBudget a κ q' - κ * univ.sup' univ_nonempty q' ≤ sbar →
          sbar < econBudget a κ q - κ * univ.sup' univ_nonempty q →
          econBudget a κ q' - κ * univ.sup' univ_nonempty q' ≤ sbar ∧
          ¬ (econBudget a κ q - κ * univ.sup' univ_nonempty q ≤ sbar)) ∧
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ 8 * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ 6 ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ 8 * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ 6 ≤ N)
```

Conventions: `rate i` is the decay rate `1 − r_i`; `q i * rate i = W ω_i` makes `q_i = W ω_i/(1 − r_i)`, the group's
budget contribution; `econBudget a κ q = a + κ Σ q_i`; `horizonRemoved κ r̂ q rate = κ Σ_{i : r_i < r̂} q_i`.
A decision rule is any measurable acceptance region `A` ("declare the restriction meets the ceiling"); the two
hypotheses are its two error probabilities. The passive record is `CurrentMM.obsLaw M T v g` (the `T` prices of a
market started from rest `M` periods earlier, i.i.d. `N(0, v)` news, any `M`); reset records are
`gaussianRecordLaw (N*T) (p1RepeatedMean N T h) v`.

Generic comparators proved here: `passive_matched_length` (from `p1_thm_passive_cost_matched`, explicit
`c = μ^{2(J+1)}(1−s)⁴/(8(1+s)²κ²W²)`) and `reset_matched_count` (re-derivation of the reset bound for an arbitrary
matched pair, explicit `c' = μ^{2(J+1)}(1−s)⁴/(16κ⁴W²)`), both with `J = 2K − 1`, i.e. exponent `4K − 2`.

### Differences

1. **(iii) removal constant.** Lean proves removal `≥ κ W ω^R_0` where `ω^R_0 > 0` is the normalised Gauss–Radau endpoint
   weight, a constant depending only on `K`. The paper's value `ω^R_0 = 1/K²` (endpoint weight `2/K²` on `[-1,1]`) is
   not formalised: `p1_gauss_radau_general_K_exists` is existential and does not expose the weight formula.
2. **"All small Δη"** is the explicit condition `2 Δ^{2K−1} < ω^R_0 μ^{2K}` (iii) / positivity of the margin
   (ii, general) / `Δ < δ` with `δ` from `p1_targetK_margin_eventually_pos` (ii, `K = 2`).
3. **Placement.** `r_c = r̂ + Δ(1 − s^G_0)/2` with `s^G_0` the smallest Gauss node (the paper's
   `r_c = r̂ + (1 + x_K)Δ/2`, `x_K` the largest node, equal by symmetry of Gauss–Legendre; Lean uses the smallest node so
   no symmetry fact is needed). Extra hypotheses `Δ ≤ r̂` (memories nonnegative) and `r̂ + 2Δ ≤ 1 − μ` with stability
   `|a| + κ W/μ ≤ s < 1` (the paper's "conditions of Theorem 6.1"/uniform stability).
4. **Passive record.** Lean's record starts from rest and is observed after an arbitrary warm-up `M` (bound uniform
   in `M`); the paper's passive record is stationary. The stationary record law (the `M → ∞` limit) is not formalised.
5. **(ii) for general K.** `prop_7_2_ii_halt_matched` takes the pair of rules as input and requires the margin to be
   positive; the existence for every `K` of moment-matched `K`-point rules with distinct largest weights (the paper's
   Lemma everyK: quasi-orthogonal rule exactness, weight formula, finiteness of weight level sets — only the counting
   step `p1_largest_weight_not_constant` is in Lean) is **not** proved. For `K = 2` it is proved
   (`prop_7_2_ii_halt_two`, largest weights `1/2 < 3/4`).
6. Ordering of economies: in (iii) the restriction meets the ceiling in the Gauss–Radau economy and breaches it in
   the Gauss economy; in (ii) the halt meets in the economy with the larger largest weight.

### Satisfiability (item 10)
The rules come from `p1_gauss_radau_general_K_exists` (proved). For `(a, κ, W, μ, s, r̂, Δ)` take e.g. `a = 0`,
`κ W/μ ≤ 1/2 = s`, `r̂ = 1/4`, `μ = 1/4`, `0 < Δ ≤ 1/8` small enough for the separation condition. `q, rate` are then
determined by `rate i = 1 − r_i > 0` and `q i = W ω_i / rate i`. Error hypotheses on `A` are what a successful policy
satisfies; the theorem's content is that they force the stated lengths.

### Item 10 status
* 7.2(iii) (restriction by horizon), every `K ≥ 2`, passive and reset comparators on the exact Gauss/Gauss–Radau pair
  with the separation: **closed**, except the explicit constant `1/K²` (proved with an unspecified `K`-dependent
  `ω^R_0 > 0`) and the stationary-vs-from-rest passive record (difference 4).
* 7.2(ii) (largest-group halt): **closed for every `K ≥ 2`** (`prop_7_2_ii_halt_everyK`, file 41c, continuation
  below); `prop_7_2_ii_halt_two` remains as the explicit `K = 2` instance.
* 7.1(ii): lower bounds = the above; the matching upper bound ("a record of that length up to a logarithm suffices",
  via Theorem 6.2(ii)) is **open** (W5 / item 12). 7.1(iii): both clauses machine-checked (first by
  `p1_thm_reset_budget`, second by the reset comparators above, with the same caveats on (ii) for general `K`).


---

## Continuation (coordinator request of 30 Nov): files `PublicationRevision41c.lean`, `PublicationRevision41d.lean`

Both compile with `-DwarningAsError=true`; their Axioms files list only `[propext, Classical.choice, Quot.sound]`
for all 22 theorems; no forbidden tokens.

### 1. Lemma everyK (paper: moment-matched `K`-point rules with distinct largest weights) — CLOSED

Paper (Online Supplement, proof of Proposition `M-n:target`(i)–(ii)): "take the quadrature rules at the zeros of
`p_K − c p_{K−1}` [...] Each weight level set is finite, so two such rules have distinct largest weights."

Lean uses a **different, explicit** construction (the lemma is existential, so any pair proves it): the binomial grid
pair on `2K` equally spaced points (`CurrentMM.p1_grid_matched_moments`), transformed by `x ↦ x/(M − x)` with weights
multiplied by `(M − x)^{2L}`, `M = 2L(L+2)+3`, `L = K − 1`. Moment matching through degree `2K − 2` is preserved
(`mob_matched_moments`), and the tie between the two central binomial weights is broken
(`mobMass_lt_center`, via a Bernoulli bound `bernoulli_upper` and `mob_key: L(M+1)^{2L} < (L+2)(M−1)^{2L}`).

```lean
theorem lemma_everyK (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      ∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂
```

Difference from the paper: different rules (not quasi-orthogonal quadrature for the uniform measure); nodes lie in
`[-1/(M−1), 1/(M−1)] ⊂ [-1, 1]`; all properties used by Proposition 7.2(ii) (positive weights, unit mass, strictly
increasing nodes in `[-1, 1]`, equal moments `0, …, 2K−2`, distinct largest weights) are proved.

### Proposition 7.2(ii), every `K ≥ 2`, unconditional

```lean
theorem prop_7_2_ii_halt_everyK (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      (∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) ∧
      ∀ (a κ W μ s rc : ℝ), 0 < κ → 0 < W → 0 < μ → 0 ≤ rc → rc < 1 → |a| + κ * (W / μ) ≤ s → s < 1 →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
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
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ (4 * K) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N)
```

Remaining differences: (a) the "fixed positive margin" between the largest groups is `max ω² − max ω¹ > 0` for the
explicit rules (a constant depending only on `K`), entering the separation through `p1TargetKMargin`; (b) passive
record from rest after any warm-up `M` (see item 3); (c) "for small `Δη`" is `Δ < δ` with `δ` from
`p1_targetK_margin_eventually_pos`.

### 2. Removal constant `κW/K²` in 7.2(iii) — NOT closed

The paper's constant comes from the Gauss–Radau endpoint weight `2/K²` on `[-1, 1]`. `p1_gauss_radau_general_K_exists`
is existential and does not expose exactness for the uniform measure, so the weight cannot be computed from it;
computing it requires the Christoffel function of the Legendre polynomials at `−1` (`λ_K(−1) = 1/K²`), which is not in
Lean or Mathlib. The explicit pair of 41c does not help: its lowest atom has weight of order `2^{-2L}`. Lean keeps
`κ W ω^R_0` with `ω^R_0 > 0` depending only on `K`.

### 3. Stationary passive record — NOT closed

Lean's passive record is the market started from rest `M` periods before observation (`CurrentMM.obsLaw M T v g`),
with lower bounds uniform in `M`. Transferring the bound to the stationary record requires constructing the stationary
Gaussian record (an infinite past of innovations, or `N(0, Σ_∞)` with `Σ_∞` the limiting Toeplitz covariance) and
either total-variation convergence `obsLaw M T → stationary law` (Gaussian covariance convergence plus a uniform
eigenvalue floor) or lower semicontinuity of KL under weak convergence. None of these is in the existing chain or
Mathlib, and they overlap W5's item 12 (the stationary Gaussian record). Reported open.

### 4a. Theorem 7.5(iii), general group counts — CLOSED (tap-record model)

Paper (quoted above): "`M_{R̄}` is recovered from the pilot taps and `M_R` from the difference, each at the rate of
Theorem 6.1(iii) for its own number of groups: the exponent `4K − 2` falls to `max{4K_R − 2, 4K_{R̄} − 2}`."

```lean
theorem pilot_composition_succeeds {KR KB : ℕ} (CR : PronyClass KR) (CB : PronyClass KB) :
    ∃ cR > 0, ∃ LR > 0, ∃ cB > 0, ∃ LB > 0,
    ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1 - |rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1 - |rcB| →
    ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
    ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
    ∀ (pre post : ℕ → ℝ) (T₀ : ℕ) (u : ℝ), 0 ≤ u → 2 * KR ≤ T₀ → 2 * KB ≤ T₀ →
      (∀ j < T₀, |pre j - (atomTaps rcR ΔR sR ωR j + atomTaps rcB ΔB sB ωB j)| ≤ u) →
      (∀ j < T₀, |post j - atomTaps rcB ΔB sB ωB j| ≤ u) →
      2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ cR →
      2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹ ≤ cB →
      PronyRecovers KR rcR ΔR (fun j => pre j - post j) sR ωR
        (LR * (2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
      PronyRecovers KB rcB ΔB post sB ωB (LB * (2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹))
```

```lean
theorem thm_7_5_iii_general {KR KB : ℕ} (CR : PronyClass KR) (CB : PronyClass KB) :
    ∃ cR > 0, ∃ LR > 0, ∃ cB > 0, ∃ LB > 0,
    ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1 - |rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1 - |rcB| →
    ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
    ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N N₀ N₁ : ℕ),
      0 < N → N ≤ N₀ → N ≤ N₁ →
      ∀ (ξ₀ : Fin N₀ × Fin (2 * max KR KB) → Ω → ℝ) (ξ₁ : Fin N₁ × Fin (2 * max KR KB) → Ω → ℝ) (v : ℝ≥0),
      0 < v → iIndepFun ξ₀ P → (∀ q, HasSubgaussianMGF (ξ₀ q) v P) →
      iIndepFun ξ₁ P → (∀ q, HasSubgaussianMGF (ξ₁ q) v P) →
      ∀ β : ℝ, 0 < β → β < 1 → 1 ≤ max KR KB →
      let u := Real.sqrt 2 * Real.sqrt (Real.log (4 * ((2 * max KR KB : ℕ) : ℝ) / β)) * Real.sqrt v / Real.sqrt N
      2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ cR →
      2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹ ≤ cB →
      P.real {ω | ¬ (PronyRecovers KR rcR ΔR
          (fun j => tapSeq (observedRecord (fun j => atomTaps rcR ΔR sR ωR j + atomTaps rcB ΔB sB ωB j) ξ₀ ω) j -
            tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω) j) sR ωR
          (LR * (2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
        PronyRecovers KB rcB ΔB (tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω)) sB ωB
          (LB * (2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹)))} ≤ β
```

`PronyClass K` bundles the compact class of Theorem 6.1(iii) (compact set of `γ`-separated rescaled nodes in
`[-1, 1]`, weights in `[ω_min, ω_max]`, `ω_min > 0`); it is satisfiable (e.g. `S` a singleton `{s₀}` with `s₀`
strictly increasing, `γ` its minimal gap). `kernel_prony_deterministic` restates Theorem 6.1(iii)'s Prony core
(`CurrentMM.p1_prony_deterministic`, same proof) for estimated kernel taps, because the removed side is a difference of
two regimes' taps. Rate: with `u = √2 √(log(4T₀/β)) σ/√N`, node and weight errors are
`L_R 2^{2K_R} 2u Δ_R^{-(2K_R−1)}` and `L_B 2^{2K_B} u Δ_B^{-(2K_B−1)}`, i.e. `N ≍ σ² Δ^{-(4K_side−2)}` per side, so the
exponent is `max(4K_R − 2, 4K_B − 2)`. Differences: each side may have its own centring and spacing (more general);
a smallness condition at error `u` (as in Theorem 6.1(iii)); noise sub-Gaussian, independent within each regime, any
joint law across regimes; `N ≤ N₀, N₁`.

### 4b. Theorem 7.5(iv) rate — NOT closed

The rate is "that of Theorem 7.3(iv)", i.e. passive-record coefficient estimation (Theorem 6.2 / 7.3(iv)), which is
W5's item. The correction identity (`p1_pilot_equilibrium_correction`) and deterministic error steps (Revision 31) are
in Lean; the probabilistic rate is open.

### W5-dependent items

`PublicationRevision40.olean` (agent W5) did not appear while this work ran (only helpers `40a`, `40b` and `40c` exist).
Therefore **open**: Theorem 7.1(ii)'s upper bound ("a record of that length up to a logarithm suffices") and
Theorem 7.5's alternative "one passive record in each regime" (and 7.5(iv)).


---

## Second continuation: files `PublicationRevision41e.lean` … `PublicationRevision41i.lean`

All compile with `-DwarningAsError=true`; every theorem prints only `[propext, Classical.choice, Quot.sound]`; no
forbidden tokens and no `set_option`. Two earlier files were refactored without changing any statement that was
reported: `41b` now exposes `horizon_of_rules` (the body of `prop_7_2_iii_horizon` for any pair of rules; only
`−1 < s^G_0 < 1` is needed of the first rule) and `41c` exposes `halt_of_rules`.

**This section supersedes items 2, 3, 4b and "W5-dependent items" of the first continuation above.**

### A. The stationary passive record (file 41e) — CLOSED

Paper (Section 7.1): "A *passive record* is one stationary record of the pricing error with i.i.d. Gaussian news."

`stationaryRecordLaw a κ q rate σ n` is `multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ σ))`
with `ψ_j = h_j/κ` the normalised closed-loop impulse response. `cohort_stationary_record_law` proves this is the
law of `(x_{o+1}, …, x_{o+n})` for the actual stationary process `x_t = Σ_j ψ_j ε_{t−j}` on any probability space
with i.i.d. `N(0, σ)` news (via `Paper1Revision39.stationary_filter_record_law`; the covariance premise is
discharged). `cohort_ar_facts` verifies the hypotheses of `Paper1Revision39.stationary_ar_record_kl_le` for a cohort
economy with margin `m = 1 − s`; `stationary_matched_length` turns it into the comparator
`n ≥ (1 − s)^{10} μ^{2(J+1)}/(4096 κ² W²) · Δ^{-2J}`.

```lean
theorem cohort_stationary_record_law {K : ℕ} (a κ K1 s : ℝ) (hκ : 0 < κ) (q rate : Fin K → ℝ)
    (hK1 : ∀ N, ∑ m ∈ range N, |cohortKernel q rate m| ≤ K1) (hs : |a| + κ * K1 ≤ s) (hs1 : s < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) μ) (n : ℕ) (offset : ℤ) :
    let X := fun t : ℤ => ((∑' j : ℕ, cohortFilter a κ q rate j • innov (t - (j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    μ.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X (offset + i.val) ω)) =
      stationaryRecordLaw a κ q rate σ n
```

```lean
theorem prop_7_2_ii_halt_everyK_stationary (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      (∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) ∧
      ∀ (a κ W μ s rc σ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 ≤ rc → rc < 1 → |a| + κ * (W / μ) ≤ s → s < 1 →
      0 < σ →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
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
        (∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
          (stationaryRecordLaw a κ q rate σ n).real A ≤ 1 / 4 →
          (stationaryRecordLaw a κ q' rate' σ n).real Aᶜ ≤ 1 / 4 →
          (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N)
```

(`prop_7_2_iii_horizon_stationary` is the same for the Gauss/Gauss–Radau pair; the version with the paper's constant
is in C below.) Differences: explicit constant; `σ` is the news variance; the from-rest versions (uniform in the
warm-up) remain available in 41b/41c.

### B. The Gauss–Radau endpoint weight (file 41g) — CLOSED

```lean
theorem radau_rule (K : ℕ) (hK : 2 ≤ K) :
    ∃ sR : Fin K → ℝ, StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, sR i < 1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 2 →
        ∑ i, polyDefInt (lagrangeBasis sR i) / 2 * p.eval (sR i) = polyDefInt p / 2) ∧
      (∑ i, polyDefInt (lagrangeBasis sR i) / 2 = 1) ∧ (∀ i, 0 < polyDefInt (lagrangeBasis sR i) / 2) ∧
      polyDefInt (lagrangeBasis sR ⟨0, by omega⟩) / 2 = 1 / (K : ℝ) ^ 2
```

Proved from scratch: the Beta integral `beta_integral`, the alternating binomial sum `alt_choose_sum`, the Leibniz
form `radau_leibniz` of the Rodrigues polynomial, `radauH_eval` (`H_K(−1) = K!(−2)^{K−1}`) and `radauH_integral`
(`∫H_K = 2^K (K−1)! (−1)^{K−1}/K`); the endpoint weight is `∫ℓ_0/2 = (∫H_K/H_K(−1))/2 = 1/K²` (`2/K²` for Lebesgue
measure on `[-1, 1]`, the paper's value). The node construction is copied from
`CurrentMM.p1_gauss_radau_general_K_exists` (which is existential and does not expose the nodes).

### C. Proposition 7.2(iii) with the paper's constant `κW/K²` (file 41h) — CLOSED

```lean
theorem prop_7_2_iii_horizon_paper (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
      ∀ (a κ W μ s rhat Δ σ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        |a| + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i) →
        (∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i) →
        (∀ i, q i * rate i = W * ωG i) → (∀ i, q' i * rate' i = W * ωR i) →
        (∀ i, rhat - Δ ≤ 1 - rate i ∧ 1 - rate i ≤ rhat + 2 * Δ) ∧
        (∀ i, rhat - Δ ≤ 1 - rate' i ∧ 1 - rate' i ≤ rhat + 2 * Δ) ∧
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
        horizonRemoved κ rhat q rate = 0 ∧
        κ * W / (K : ℝ) ^ 2 ≤ horizonRemoved κ rhat q' rate' ∧
        (2 * Δ ^ (2 * K - 1) < μ ^ (2 * K) / (K : ℝ) ^ 2 →
          econBudget a κ q' - horizonRemoved κ rhat q' rate' <
            econBudget a κ q - horizonRemoved κ rhat q rate ∧
          ∀ sbar, econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar →
            sbar < econBudget a κ q - horizonRemoved κ rhat q rate →
            econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar ∧
            ¬ (econBudget a κ q - horizonRemoved κ rhat q rate ≤ sbar)) ∧
        (∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
          (stationaryRecordLaw a κ q rate σ n).real A ≤ 1 / 4 →
          (stationaryRecordLaw a κ q' rate' σ n).real Aᶜ ≤ 1 / 4 →
          (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N)
```

**Difference from the paper's proof (not from its statement).** The paper's pair is (Gauss–Legendre, left
Gauss–Radau). Lean's pair here is (right Gauss–Radau, left Gauss–Radau): the reflected rule `R⁻` in place of the
Gauss rule (`radau_pair`). Both rules are exact through degree `2K − 2` for the uniform probability, so their
moments agree through `2K − 2` exactly as the proposition requires, all nodes of `R⁻` lie strictly above `−1`, and
the removed atom has weight exactly `W/K²`. The proposition is existential in the pair, so its statement is
proved as written. If the manuscript wants the comparator to be literally the Section 6 hard pair
(Gauss–Legendre vs Gauss–Radau), `prop_7_2_iii_horizon_stationary` (41e) covers that pair with removal
`≥ κ W ω^R_0`, and identifying its `ω^R_0` with `1/K²` needs only that the rule produced inside
`p1_gauss_radau_general_K_exists` is the rule of `radau_rule` (same construction; not linked because the former
is existential). "For all small `Δη`" is `2Δ^{2K−1} < μ^{2K}/K²`.

### D. Theorem 7.1(ii), upper bound, and Theorem 7.5(ii) with one passive record per regime (file 41f) — CLOSED

Paper 7.1(ii): "on the compact classes of Theorem 6.1(iii), a record of that length up to a logarithm suffices."
Paper 7.5: "(or, by Theorem 6.2, one passive record in each regime)".

```lean
theorem passive_prony_recovery {K : ℕ} (C : PronyClass K) :
    ∃ c₁ > 0, ∃ Lc > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a κ m rbar Wbar σ β : ℝ) (n L : ℕ) (hL : 0 < L),
        0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ → 0 < β →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
        2 * K ≤ L → L < n → 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n - L : ℕ) : ℝ) →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      let η := 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (((n - L : ℕ) : ℝ) * β)) +
        κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2)
      2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹ ≤ c₁ →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω
        (Lc * (2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹))} ≤ 2 * β
```

```lean
theorem pilot_passive_effect {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (a κ m rbar Wbar σ₀ σ₁ β : ℝ) (n₀ n₁ L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn₀ : L < n₀) (hLn₁ : L < n₁)
    (hT₀ : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₀ - L : ℕ) : ℝ))
    (hT₁ : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₁ - L : ℕ) : ℝ))
    (ψ₀ ψ₁ : ℕ → ℝ) (hψ₀ : ψ₀ 0 = 1) (hψ₁ : ψ₁ 0 = 1)
    (hrec₀ : ∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
      Paper1Revision40.passiveAR s w r a κ k * ψ₀ (j - k))
    (hrec₁ : ∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
      Paper1Revision40.passiveAR (s.filter fun i => ¬ p i) w r a κ k * ψ₁ (j - k))
    (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P]
    (hP₀ : P.map Prod.fst = recordLaw n₀ ψ₀ σ₀) (hP₁ : P.map Prod.snd = recordLaw n₁ ψ₁ σ₁) :
    P.real {y | passiveRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ) +
        passiveRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ) <
      |(passiveBudgetFit n₀ L hL a y.1 - passiveBudgetFit n₁ L hL a y.2) - budgetEffect s p w r κ|} ≤
      4 * β
```

`recordLaw n ψ σ` is the exact stationary record law (identified with the actual process by
`Paper1Revision40.actual_error_record_law`); `passiveRadius` is Theorem 6.2's budget radius
`κ√L (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²) + ρ_L`. Differences:
1. `passive_prony_recovery` is the finite-sample form: with `η = (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)` the node and weight
   errors are `L_c 2^{2K} η Δ^{-(2K−1)}`, so `T ≍ L β^{-1} Δ^{-(4K−2)}` suffices once `ρ_L` is negligible
   (`L` logarithmic). The dependence on the confidence level is `1/β` (Chebyshev, as in Revision 40), not
   `log(1/β)`; the explicit "up to a logarithm" simplification of `η` is not carried out symbolically.
2. `pilot_passive_effect`: probability `1 − 4β` (two records, each `2β`), radius `R₀ + R₁`, any joint law of the two
   records with the stationary marginals. The paper's rate for this alternative is not stated separately.

### E. Theorem 7.5(iv) (files 41f, 41i) — CLOSED in finite-sample form

Paper: "The pilot record is a record of that equilibrium, so it estimates the post-restriction effective budget
directly, by the sum of its autoregressive coefficients [...]. The removed groups' effective moments are [formula]
with `D` and `D'` read off each record's first autoregressive coefficient. The correction's weights grow like
`D^{-n}`, so the rate is that of Theorem 7.3(iv) rather than parametric, but it does not depend on the spacing."

```lean
theorem pilot_equilibrium_budget_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a + t < f) (hfμ : b + μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, 0 < Paper1Revision34.fitOrder b n ∧ Paper1Revision34.fitOrder b n < n ∧
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      ψ 0 = 1 →
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        Paper1Revision33.populationTap s w r D a (Paper1Revision33.dealerImpact a t c D) k * ψ (j - k)) →
      a / D + (Paper1Revision33.dealerImpact a t c D / D) *
        Paper1Revision33.finiteStieltjes s (Paper1Revision33.effectiveMass w r D a) r 1 ≤ 1 - m →
      let l := Paper1Revision34.fitOrder b n
      let A := a / D + (Paper1Revision33.dealerImpact a t c D / D) * ((∑ i ∈ s, w i) * (D - a) / μ)
      (recordLaw n ψ σ).real {y | ¬ |∑ j : Fin l, Paper1Revision40b.olsFit n l y j -
          ∑' j, Paper1Revision33.populationTap s w r D a (Paper1Revision33.dealerImpact a t c D) j| ≤
          (C * l + A / (1 - b)) * (n : ℝ) ^ (-(1 / 2 : ℝ))} ≤ β
```

```lean
theorem removed_moment_on_event {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (a t c b μ f U D D' e : ℝ) (l j N : ℕ) (θ θ' : ℕ → ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f)
    (hf1 : f < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hU : ∑ i ∈ s, w i ≤ U)
    (hD : D ∈ Icc f 1) (hD' : D' ∈ Icc f 1)
    (hroot : D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0)
    (hroot' : D' - 1 + dealerImpact a t c D' * finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0)
    (hl : 0 < l) (hN : 1 ≤ N) (hjN : j + N ≤ l) (he : 0 ≤ e)
    (hθ : ∀ k < l, |θ k - populationTap s w r D a (dealerImpact a t c D) k| ≤ e)
    (hθ' : ∀ k < l, |θ' k -
      populationTap (s.filter fun i => ¬ p i) w r D' a (dealerImpact a t c D') k| ≤ e)
    (hsmall : N * (f ^ N)⁻¹ * e ≤ 1) :
    |removedPilotMoment (effTapFit a t c θ (fittedDealerRoot a f 1 (θ 0)))
        (effTapFit a t c θ' (fittedDealerRoot a f 1 (θ' 0))) j N a
        (fittedDealerRoot a f 1 (θ 0)) (fittedDealerRoot a f 1 (θ' 0)) -
      ∑ i ∈ s.filter p, w i * r i ^ j * ((D - a) / (D - r i))| ≤
      pilotJ a t c μ f U * (N * (f ^ N)⁻¹ * e + (b / f) ^ N)
```

```lean
theorem thm_7_5_iv_removed_moment_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a + t < f) (hfμ : b + μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      0 < Paper1Revision34.fitOrder b n ∧ Paper1Revision34.fitOrder b n < n ∧
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (D D' σ σ' : ℝ)
        (ψ ψ' : ℕ → ℝ),
      0 < σ → 0 < σ' → D ∈ Icc f 1 → D' ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 →
      D' - 1 + dealerImpact a t c D' * finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0 →
      ψ 0 = 1 →
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap s w r D a (dealerImpact a t c D) k * ψ (j - k)) →
      ψ' 0 = 1 →
      (∀ j, ψ' (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap (s.filter fun i => ¬ p i) w r D' a (dealerImpact a t c D') k * ψ' (j - k)) →
      a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m →
      a / D' + (dealerImpact a t c D' / D') *
        finiteStieltjes (s.filter fun i => ¬ p i) (effectiveMass w r D' a) r 1 ≤ 1 - m →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n ψ σ → P.map Prod.snd = recordLaw n ψ' σ' →
      ∀ (j N : ℕ), 1 ≤ N → j + N ≤ Paper1Revision34.fitOrder b n →
        N * (f ^ N)⁻¹ * (C * Real.sqrt (Paper1Revision34.fitOrder b n) * (n : ℝ) ^ (-(1 / 2) : ℝ)) ≤ 1 →
        P.real {y | ¬ |removedMomentEstimate a t c f n (Paper1Revision34.fitOrder b n) j N y.1 y.2 -
            ∑ i ∈ s.filter p, w i * r i ^ j * ((D - a) / (D - r i))| ≤
          pilotJ a t c μ f U * (N * (f ^ N)⁻¹ *
            (C * Real.sqrt (Paper1Revision34.fitOrder b n) * (n : ℝ) ^ (-(1 / 2) : ℝ)) + (b / f) ^ N)} ≤
          2 * β
```

`removedMomentEstimate` is the paper's estimator: least squares on `l` lags of each record
(`Paper1Revision40b.olsFit`), roots `d = 1 + ā − φ̂_0` projected to `[f, 1]`, effective taps
`k̂_j = (φ̂_j − [j=0] ā/d)·dealerDen(d)/c`, the correction truncated at `N` terms. The truth
`Σ_{i∈R} w_i r_i^j (D − ā)/(D − r_i)` is `∫ r^j h_D dM_R`. Differences:
1. The bound is `pilotJ · (N f^{-N} e + (b/f)^N)` with `e = C√l n^{-1/2}`. With `N` of order `l` this is
   `n^{-γ/2}` up to logarithms, `γ = log(f/b)/log(1/b)` (the exponent of Theorem 7.3(iv) at the floor
   `f = r̄ + μ`); **this last simplification to a single power of `n` is not carried out in Lean** — the theorem
   keeps `N` free and the bound explicit.
2. Both records have the same length `n`; smallness condition `N f^{-N} e ≤ 1`; probability `1 − 2β`; any joint
   law with the two stationary marginals; hypotheses on each equilibrium as in
   `Paper1Revision40.equilibrium_tap_error_rate` (roots in `[f, 1]`, root equations, effective budgets `≤ 1 − m`).
3. `pilot_equilibrium_budget_rate`: error `(C l + A/(1 − b)) n^{-1/2}` at `l = ⌈log n/(2 log(1/b))⌉`.

### Final status after the second continuation

* Item 8 (Theorem 7.5): (i) = Proposition 7.2 (closed below); (ii) closed for tap records and for one passive
  record per regime; (iii) closed (one group per side, and general group counts, tap records); (iv) closed in
  finite-sample form (difference E.1).
* Item 10 (Theorems 7.1–7.2): 7.2(ii) closed for every `K` (stationary and from-rest passive records, reset
  records); 7.2(iii) closed for every `K` with the constant `κW/K²` (on the left/right Gauss–Radau pair; see C);
  7.1(ii) lower bounds closed, upper bound closed in finite-sample form (difference D.1); 7.1(iii) closed.
* Still open / not done: 7.5(iii) for general group counts with **passive** records (tap-record version only);
  the symbolic reduction of the finite-sample bounds in D.1 and E.1 to the paper's one-line rates; linking the
  Section 6 Gauss/Gauss–Radau pair to the constant `1/K²` (C). 7.1(i) and 7.1(iv) were not part of items 8/10.


---

## Third continuation (1 Dec 2026): files `PublicationRevision41j.lean`, `PublicationRevision41k.lean`

Both compile through `check.sh` with `-DwarningAsError=true` (oleans written); `PublicationRevision41jAxioms.lean` and
`PublicationRevision41kAxioms.lean` print only `[propext, Classical.choice, Quot.sound]` for all 11 theorems; no
`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque` or `set_option`.
This section closes the residuals listed in "Final status after the second continuation".

### F. Proposition 7.2(iii) on the paper's own pair, constant `κW/K²` (file 41j) — CLOSED

Paper (main text, Section 6): "Our hard pair consists of the $K$-point Gauss--Legendre and Gauss--Radau quadrature rules";
Proposition 7.2(iii): "In one economy the restriction removes at least $\kappa W/K^2$ of the budget". File 41h proved
7.2(iii) on the (right Radau, left Radau) pair. File 41j constructs the Gauss–Legendre rule **with its exactness**
(the existential `CurrentMM.p1_gauss_radau_general_K_exists` hides it) and pairs it with `radau_rule`.

```lean
theorem gauss_rule (K : ℕ) (hK : 2 ≤ K) :
    ∃ sG : Fin K → ℝ, StrictMono sG ∧ (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 1 →
        ∑ i, polyDefInt (lagrangeBasis sG i) / 2 * p.eval (sG i) = polyDefInt p / 2) ∧
      (∑ i, polyDefInt (lagrangeBasis sG i) / 2 = 1) ∧ (∀ i, 0 < polyDefInt (lagrangeBasis sG i) / 2)
```

```lean
theorem gauss_radau_paper_pair (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2
```

```lean
theorem prop_7_2_iii_horizon_gauss_paper (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 1 → ∑ i, ωG i * p.eval (sG i) = polyDefInt p / 2) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 2 → ∑ i, ωR i * p.eval (sR i) = polyDefInt p / 2) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
      ∀ (a κ W μ s rhat Δ σ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        |a| + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i) →
        (∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i) →
        (∀ i, q i * rate i = W * ωG i) → (∀ i, q' i * rate' i = W * ωR i) →
      ... -- remaining clauses verbatim as in prop_7_2_iii_horizon_paper (41h), see file
```

`prop_7_2_iii_horizon_gauss_paper` has exactly the conclusions of `prop_7_2_iii_horizon_paper` (41h, quoted in C),
with the first economy now the Gauss–Legendre economy and its exactness through degree `2K − 1` exposed.
Remaining difference: the Gauss–Legendre rule here is constructed in 41j (same Rodrigues/Rolle construction as the
Section 6 lemma); Lean does not prove it is *the same term* as the rule inside the existential Section 6 lemma
(uniqueness of Gauss quadrature is not formalised), but it is a Gauss–Legendre rule with all the properties the
proposition uses. Placement and "all small `Δη`" as in C. **The paper's constant `κW/K²` stands; no weakening needed.**

### G. Theorem 7.1(ii), upper bound, as a one-line rate (file 41k) — CLOSED (with the confidence factor `1/β`)

Paper 7.1(ii): "on the compact classes of Theorem 6.1(iii), a record of that length up to a logarithm suffices."

```lean
theorem log_depth_exists (c0 x : ℝ) (L0 : ℕ) (hc0 : 0 ≤ c0) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ A > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ L : ℕ, L0 ≤ L ∧ 1 ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / δ)) ∧ c0 * L * x ^ L ≤ δ
```

```lean
theorem thm_7_1_ii_upper_log {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar β ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ n : ℕ, (L : ℝ) + B * L / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω ε} ≤ 2 * β
```

Reading: for every accuracy `ε`, constants `A, B` free of `Δ`, the record and the economy (they depend on the class,
`κ, m, r̄, W̄, β, ε`) give, for each `Δ ∈ (0, 1]`, a fit depth `L ≤ A(1 + log(1/Δ))` such that every stationary record
of length `n ≥ L + B L Δ^{-(4K−2)}`, i.e. `n ≍ log(1/Δ) Δ^{-(4K−2)}`, recovers every node and merged weight within `ε`
except with probability `2β`. Differences: (1) the conclusion is recovery of the composition (nodes and merged
weights) to accuracy `ε`; the step "recovered composition ⇒ correct targeted decision" is not stated as a separate
theorem (for the largest-group halt it needs `ε` below half the weight gap and the stability margin; for the
horizon rule it needs node accuracy below the distance to the cutoff); (2) `B ∝ β^{-1}` (Chebyshev, inherited from
Revision 40), so the confidence dependence is `1/β`, not `log(1/β)`; the paper's statement fixes the error level, so
this does not change the claimed order in `Δ`; (3) `K ≥ 1`, `Δ ≤ 1`; economy hypotheses as in `passive_prony_recovery`.

### H. Theorem 7.5(ii), one passive record per regime, with a rate (file 41k) — CLOSED

Paper 7.5: "(or, by Theorem 6.2, one passive record in each regime)"; (ii): accuracy `ε` with probability `1 − β`.

```lean
theorem pilot_passive_effect_rate (κ m rbar Wbar β : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar)
    (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) :
    ∃ A > 0, ∃ B > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / ε)) ∧
      ∀ n₀ n₁ : ℕ, (L : ℝ) + B * L ^ 2 / ε ^ 2 ≤ n₀ → (L : ℝ) + B * L ^ 2 / ε ^ 2 ≤ n₁ →
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (a σ₀ σ₁ : ℝ),
        0 ≤ a → 0 < σ₀ → 0 < σ₁ →
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
        a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR s w r a κ k * ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (s.filter fun i => ¬ p i) w r a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
        P.real {y | ε < |(passiveBudgetFit n₀ L hL a y.1 - passiveBudgetFit n₁ L hL a y.2) -
          budgetEffect s p w r κ|} ≤ 4 * β
```

Reading: records of length `n₀, n₁ ≥ L + B L² ε^{-2}` with `L ≤ A(1 + log(1/ε))`, `B = 8192/(m⁴β)`, i.e.
`n = O(ε^{-2} β^{-1} log²(1/ε))` (the rate of Theorem 7.1(i), as the paper's parenthetical implies), estimate the
budget effect `κ∫(1 − r)^{-1} dM_R` within `ε` except with probability `4β`, uniformly over finite populations
(any number of groups, any spacing), under any joint law of the two records with the stationary marginals.
Differences: probability `4β` (rescale `β`); confidence `1/β`; `ε ≤ 1`; positive population with budget `≤ 1 − m`
(the hypotheses of Theorem 6.2/Revision 40).

### I. Theorem 7.5(iv), the rate as a power of `n` (file 41k) — CLOSED up to a `√log n` factor

```lean
theorem thm_7_5_iv_power_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a + t < f) (hfμ : b + μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) (j : ℕ) :
    0 < Real.log (f / b) / Real.log (1 / b) ∧
    ∃ C' > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (D D' σ σ' : ℝ)
        (ψ ψ' : ℕ → ℝ),
      0 < σ → 0 < σ' → D ∈ Icc f 1 → D' ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 →
      D' - 1 + dealerImpact a t c D' * finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0 →
      ψ 0 = 1 →
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap s w r D a (dealerImpact a t c D) k * ψ (j - k)) →
      ψ' 0 = 1 →
      (∀ j, ψ' (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap (s.filter fun i => ¬ p i) w r D' a (dealerImpact a t c D') k * ψ' (j - k)) →
      a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m →
      a / D' + (dealerImpact a t c D' / D') *
        finiteStieltjes (s.filter fun i => ¬ p i) (effectiveMass w r D' a) r 1 ≤ 1 - m →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n ψ σ → P.map Prod.snd = recordLaw n ψ' σ' →
        P.real {y | ¬ |removedMomentEstimate a t c f n (Paper1Revision34.fitOrder b n) j
              (Paper1Revision34.fitOrder b n - j) y.1 y.2 -
            ∑ i ∈ s.filter p, w i * r i ^ j * ((D - a) / (D - r i))| ≤
          C' * (Real.log n * Real.sqrt (Real.log n)) *
            (n : ℝ) ^ (-(Real.log (f / b) / Real.log (1 / b) / 2))} ≤ 2 * β
```

Paper: "the rate is that of Theorem 7.3(iv)", i.e. `C (log T) T^{-γ/2}`, `γ = log((r̄ + μ)/r̄)/log(1/r̄)`. Lean:
truncation `N = l − j`, error `C' (log n)^{3/2} n^{-γ/2}` with `γ = log(f/b)/log(1/b)` (`b` the memory bound, `f` the
floor of the roots; `f = b + μ` gives the paper's `γ`), probability `1 − 2β`, for all large `n`, constants uniform over
the class, for each fixed moment order `j`. Differences: (1) **one extra `√log n`** (from `√l` in Revision 40's tap
error `C √l n^{-1/2}` times the `N ≈ l` correction terms); the exponent `γ/2` is the paper's; (2) both records of
equal length `n`; (3) the hypotheses on each equilibrium are those of `thm_7_5_iv_removed_moment_rate`.

### Final status after the third continuation

| Target | Status |
| --- | --- |
| 7.2(iii) removal constant `κW/K²` | **Closed** on the paper's Gauss–Legendre/Gauss–Radau pair (41j) and on the Radau pair (41h). No weakening needed. |
| Stationary passive record (via Revision 39) | **Closed** (41e: `cohort_stationary_record_law`, stationary comparators; used in 41h, 41j). |
| 7.1(ii) upper bound | **Closed** as `n ≍ log(1/Δ) Δ^{-(4K−2)}` for composition recovery (41k); decision step and `log(1/β)` not done (G). |
| 7.5 one-passive-record alternative | **Closed** with rate `O(ε^{-2}β^{-1}log²(1/ε))` (41k), finite-sample form in 41f. |
| 7.5(iv) | **Closed** with `(log n)^{3/2} n^{-γ/2}` (41k); paper says `log n` — either prove the sharper tap bound or write `(log T)^{3/2}`. |
| Still open | 7.5(iii) for general group counts from **passive** records (tap-record version closed in 41d); explicit decision corollary of 7.1(ii). |
