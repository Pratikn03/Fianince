# PublicationRevision51a: correspondence note (Main Theorem 4.1 / Supplement Theorem `thm:eqinv`(iii): equal information structures)

Files (all new; no existing file was edited):

| File | Content |
| --- | --- |
| `PublicationRevision51a.lean` | Public-history map, public and insider σ-algebras, conditional-expectation versions; Theorem 4.1 with the information structure, for the exponential-memory cohorts of the existing chain and for any causal aggregate-flow map (in particular any finite population of causal linear traders) |
| `PublicationRevision51aAxioms.lean` | `#print axioms` for all 19 theorems of the file |

All new declarations are in namespace `Paper1Revision51`. Imports: `CurrentProofs.Paper1EquilibriumAndMinimalityClosure`,
`Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`, `Mathlib.Probability.Process.Filtration`.
The file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`); every theorem prints
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `set_option`.

Reused, not re-proved: `CurrentMM.causalPathPair`, `p1_causal_path_is_eqMarketPath`, `p1_eq_market_invariance`,
`p1_eq_insider_profit_invariance`, `realizedInsiderPayoff`, `realizedDealerPayoff`, `IsTwoPlayerNash`, `EqCausal`,
`eqKernel` (CurrentProofs `Paper1EquilibriumInvariance`, `Paper1EquilibriumAndMinimalityClosure`);
`FlowMarketPath`, `p1_flow_market_invariance` (`Paper1SaturatingSufficiency`); `linPopFlow`, `linPopKernel`,
`p1_anylinear_flow_kernel`, `p1_anylinear_iff` (`Paper1CoreExtensions`); Mathlib's `condExp`,
`stronglyMeasurable_condExp`, `integrable_condExp`, `setIntegral_condExp`, `MeasurableSpace.comap`, `Filtration`.

## Paper statement (quoted)

Main text, Theorem 4.1 (`\label{n:suff}`), `Paper1_JEDC_main.tex`:

> If two feedback-group configurations satisfy $k_m = k'_m$ for all $m < T$, then for every strategy profile $(X, P)$
> and every realization of $(v, z)$, the price path, total order-flow path, insider trades and realized profit, and
> dealer inventory coincide on all dates $t \le T$. For games that end by date $T$, the two games share identical
> strategy sets and payoff functions, and hence identical equilibria under any solution concept defined from public
> histories and payoffs. With equal kernels at every lag, the statement holds for every horizon. The same holds for
> any finite population whose individual flows are causal linear functions of the public signal, with $k$ the sum
> of individual kernels. Group-level quantities, such as the weight of the largest group, are not invariant.

Supplement, Theorem `thm:eqinv`(iii) (`Paper1_JEDC_online_supplement.tex`):

> If $k_m=k'_m$ for $m<T$, then for every strategy profile and every realization of $(v,z)$ the following coincide on
> $t\le T$: the price and order-flow paths, the insider's trades and realized profit, and the dealer's inventory. The
> two games therefore have the same strategy sets and the same payoff for every profile. They have the same
> equilibria, with the same outcomes, under any equilibrium concept defined from these payoffs and the public history.

Machine-check paragraph after the proof: "The unbounded-horizon moment statement and the passage from pathwise
equality to equal equilibria are machine-checked as well (Table~\ref{tab:claims}); uniqueness under a continuous
filtration is proved on paper." Claims register, row Thm. `n:suff`, paper-only column: "continuous-filtration
uniqueness only (pathwise and $T$-horizon equilibrium invariance checked)".

## What was missing and what is proved

`p1_eq_nash_and_solution_equivalence` covers concepts that are functions of the expected-payoff pair `(UI, UD)`
only. Concepts that also use the information structure (perfect Bayesian, sequential, or any equilibrium whose
conditions are stated with beliefs, i.e. conditional expectations or conditional laws given the σ-algebra generated
by public histories) were covered only on paper, and with continuous laws of `(v, z)` conditional expectations are
defined only up to null sets.

**This is an identity of information structures, so no uniqueness of conditional expectations is needed.** The file
proves that the public-history map `(profile, t, ω) ↦ (p_j, y_j)_{j ≤ t}` is *the same function* in the two games
(not merely equal almost surely), for every state space `Omega` with *any* σ-algebra and every measure on it (so any
law of `(v, z)`, continuous or not). Hence the σ-algebras it generates are the same σ-algebra
(`MeasurableSpace.comap` of the same map), the realized payoffs are the same random variables, and every object a
solution concept builds from (measure, payoff random variables, public σ-algebras) is literally the same input in
the two games. A concept that selects versions of conditional expectations selects from the same set of versions
(`IsCondExpVersion` equivalence), and Mathlib's canonical `condExp` returns the same function. The two equilibrium
sets are then equal because the concept is applied to equal arguments; one never has to compare two different
versions of a conditional expectation, so the a.e.-uniqueness of conditional expectations (the "uniqueness under a
continuous filtration" of the paper) is not used.

### Definitions

* `publicHistory w r S vOf zOf Xof Prof prof t ω : Fin (t + 1) → ℝ × ℝ` — `j ↦ causalPathPair w r (vOf ω) (zOf ω)
  (Xof prof.1) (Prof prof.2) S j` (price and total order flow at date `j ≤ t`).
* `publicSigma … prof t := MeasurableSpace.comap (publicHistory … prof t) inferInstance` (Borel on `ℝ`, product on
  histories); `insiderSigma … prof t := MeasurableSpace.comap (fun ω => (vOf ω, publicHistory … prof t ω))`.
* `publicFiltration … prof T hmeas : Filtration (Fin (T + 1)) m0` — the public σ-algebras as a Mathlib
  `Filtration`, for a profile whose history is measurable at every date.
* `IsCondExpVersion μ m f g` — `g` is `m`-strongly measurable, integrable, and `∫_s g = ∫_s f` on every `m`-measurable
  `s` (the defining property of a version). Non-vacuous: `isCondExpVersion_condExp` (Mathlib's `μ[f|m]` is a version).
* `flowPathPair F v z X Pr S`, `flowPublicHistory`, `flowPublicSigma`, `flowInsiderSigma`, `flowInsiderPayoff`,
  `flowDealerPayoff` — the same objects for an arbitrary causal aggregate-flow map `F` (the market of
  `CurrentMM.FlowMarketPath`).

### Lean statements (verbatim)

(a) Public-history map:

```lean
theorem publicHistory_eq_of_kernel (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ)
    (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m) (S : ℕ → (ℕ → ℝ) → ℝ)
    (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (prof : StratI × StratD) (t : ℕ) (ht : t ≤ T) :
    publicHistory w r S vOf zOf Xof Prof prof t = publicHistory w' r' S vOf zOf Xof Prof prof t
```

(b) Public σ-algebras (the insider's are `insiderSigma_eq_of_kernel`, same form), increasing in `t`
(`publicSigma_mono`), and equal as `Filtration`s:

```lean
theorem publicSigma_eq_of_kernel (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ)
    (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m) (S : ℕ → (ℕ → ℝ) → ℝ)
    (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (prof : StratI × StratD) (t : ℕ) (ht : t ≤ T) :
    publicSigma w r S vOf zOf Xof Prof prof t = publicSigma w' r' S vOf zOf Xof Prof prof t
```

```lean
theorem publicFiltration_eq_of_kernel [MeasurableSpace Omega] (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ)
    (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m) (S : ℕ → (ℕ → ℝ) → ℝ)
    (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (prof : StratI × StratD)
    (hmeas : ∀ t : Fin (T + 1), Measurable (publicHistory w r S vOf zOf Xof Prof prof t.1)) :
    ∃ hmeas' : ∀ t : Fin (T + 1), Measurable (publicHistory w' r' S vOf zOf Xof Prof prof t.1),
      publicFiltration w r S vOf zOf Xof Prof prof T hmeas =
        publicFiltration w' r' S vOf zOf Xof Prof prof T hmeas'
```

Conditional expectations:

```lean
theorem condExp_eq_of_kernel [MeasurableSpace Omega] (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) (T : ℕ)
    (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m) (S : ℕ → (ℕ → ℝ) → ℝ)
    (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (μ : Measure Omega) (prof : StratI × StratD) (t : ℕ) (ht : t ≤ T) (f : Omega → ℝ) :
    μ[f | publicSigma w r S vOf zOf Xof Prof prof t] = μ[f | publicSigma w' r' S vOf zOf Xof Prof prof t] ∧
      (∀ g, IsCondExpVersion μ (publicSigma w r S vOf zOf Xof Prof prof t) f g ↔
        IsCondExpVersion μ (publicSigma w' r' S vOf zOf Xof Prof prof t) f g)
```

(c) The final theorem (cohorts of the existing chain). Its first conjunct is verbatim the conclusion of
`p1_eq_nash_and_solution_equivalence` (same hypotheses, same `let`s for `UI, UD, UI', UD'`):

```lean
theorem thm_4_1_information_invariance [MeasurableSpace Omega] (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ)
    (T : ℕ) (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m)
    (S : ℕ → (ℕ → ℝ) → ℝ)
    (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (uD : ℝ → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ)
    (E : (Omega → ℝ) → ℝ) :
    let uI := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      realizedInsiderPayoff w r T (vOf ω) (zOf ω) S (Xof si) (Prof sd)
    let uDr := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      realizedDealerPayoff w r T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd)
    let uI' := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      realizedInsiderPayoff w' r' T (vOf ω) (zOf ω) S (Xof si) (Prof sd)
    let uDr' := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      realizedDealerPayoff w' r' T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd)
    let UI := fun si sd => E (fun ω => realizedInsiderPayoff w r T (vOf ω) (zOf ω) S (Xof si) (Prof sd))
    let UD := fun si sd => E (fun ω => realizedDealerPayoff w r T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd))
    let UI' := fun si sd => E (fun ω => realizedInsiderPayoff w' r' T (vOf ω) (zOf ω) S (Xof si) (Prof sd))
    let UD' := fun si sd => E (fun ω => realizedDealerPayoff w' r' T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd))
    let H := fun (prof : StratI × StratD) (t : Fin (T + 1)) => publicHistory w r S vOf zOf Xof Prof prof t.1
    let H' := fun (prof : StratI × StratD) (t : Fin (T + 1)) => publicHistory w' r' S vOf zOf Xof Prof prof t.1
    let F := fun (prof : StratI × StratD) (t : Fin (T + 1)) => publicSigma w r S vOf zOf Xof Prof prof t.1
    let F' := fun (prof : StratI × StratD) (t : Fin (T + 1)) => publicSigma w' r' S vOf zOf Xof Prof prof t.1
    let G := fun (prof : StratI × StratD) (t : Fin (T + 1)) => insiderSigma w r S vOf zOf Xof Prof prof t.1
    let G' := fun (prof : StratI × StratD) (t : Fin (T + 1)) => insiderSigma w' r' S vOf zOf Xof Prof prof t.1
    ((UI = UI' ∧ UD = UD') ∧
      (∀ prof : StratI × StratD, IsTwoPlayerNash UI UD prof ↔ IsTwoPlayerNash UI' UD' prof) ∧
      (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) → Set (StratI × StratD),
        Sol (UI, UD) = Sol (UI', UD'))) ∧
    (uI = uI' ∧ uDr = uDr') ∧
    H = H' ∧
    (F = F' ∧ G = G' ∧ ∀ prof : StratI × StratD, Monotone (F prof)) ∧
    (∀ (μ : Measure Omega) (prof : StratI × StratD) (t : Fin (T + 1)),
      (∀ f : Omega → ℝ, μ[f | F prof t] = μ[f | F' prof t] ∧ μ[f | G prof t] = μ[f | G' prof t] ∧
        ∀ g, (IsCondExpVersion μ (F prof t) f g ↔ IsCondExpVersion μ (F' prof t) f g) ∧
          (IsCondExpVersion μ (G prof t) f g ↔ IsCondExpVersion μ (G' prof t) f g)) ∧
      μ[uI prof.1 prof.2 | F prof t] = μ[uI' prof.1 prof.2 | F' prof t] ∧
      μ[uDr prof.1 prof.2 | F prof t] = μ[uDr' prof.1 prof.2 | F' prof t] ∧
      μ[uI prof.1 prof.2 | G prof t] = μ[uI' prof.1 prof.2 | G' prof t]) ∧
    (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) →
        ((StratI → StratD → Omega → ℝ) × (StratI → StratD → Omega → ℝ)) →
        (StratI × StratD → (t : Fin (T + 1)) → Omega → (Fin (t.1 + 1) → ℝ × ℝ)) →
        Set (StratI × StratD),
      Sol (UI, UD) (uI, uDr) H = Sol (UI', UD') (uI', uDr') H') ∧
    (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) →
        ((StratI → StratD → Omega → ℝ) × (StratI → StratD → Omega → ℝ)) →
        (StratI × StratD → Fin (T + 1) → MeasurableSpace Omega) →
        (StratI × StratD → Fin (T + 1) → MeasurableSpace Omega) →
        Set (StratI × StratD),
      Sol (UI, UD) (uI, uDr) F G = Sol (UI', UD') (uI', uDr') F' G')
```

`thm_4_1_contains_nash_equivalence` re-derives the exact statement of `p1_eq_nash_and_solution_equivalence` (same
binders, no σ-algebra on states assumed) as the first conjunct of `thm_4_1_information_invariance`, so the earlier
theorem is formally a special case.

Any finite population of causal linear traders (Theorem 4.1's last-but-one sentence, Supplement Proposition
`prop:anylinear`(ii)); `thm_4_1_information_invariance_flow` is the same statement for any two causal aggregate-flow
maps `F, F'` that agree on `t ≤ T` for every signal (hypotheses `hFc`, `hF'c`, `hFF`):

```lean
theorem thm_4_1_information_invariance_linear [MeasurableSpace Omega] {J J' : ℕ}
    (κ : Fin J → ℕ → ℝ) (κ' : Fin J' → ℕ → ℝ) (T : ℕ)
    (hk : ∀ m < T, linPopKernel κ m = linPopKernel κ' m)
    (S : ℕ → (ℕ → ℝ) → ℝ)
    (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (uD : ℝ → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ)
    (E : (Omega → ℝ) → ℝ) :
    let F := linPopFlow κ
    let F' := linPopFlow κ'
    let uI := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      flowInsiderPayoff F T (vOf ω) (zOf ω) S (Xof si) (Prof sd)
    let uDr := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      flowDealerPayoff F T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd)
    let uI' := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      flowInsiderPayoff F' T (vOf ω) (zOf ω) S (Xof si) (Prof sd)
    let uDr' := fun (si : StratI) (sd : StratD) (ω : Omega) =>
      flowDealerPayoff F' T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd)
    let UI := fun si sd => E (uI si sd)
    let UD := fun si sd => E (uDr si sd)
    let UI' := fun si sd => E (uI' si sd)
    let UD' := fun si sd => E (uDr' si sd)
    let H := fun (prof : StratI × StratD) (t : Fin (T + 1)) => flowPublicHistory F S vOf zOf Xof Prof prof t.1
    let H' := fun (prof : StratI × StratD) (t : Fin (T + 1)) => flowPublicHistory F' S vOf zOf Xof Prof prof t.1
    let G0 := fun (prof : StratI × StratD) (t : Fin (T + 1)) => flowPublicSigma F S vOf zOf Xof Prof prof t.1
    let G0' := fun (prof : StratI × StratD) (t : Fin (T + 1)) => flowPublicSigma F' S vOf zOf Xof Prof prof t.1
    let G := fun (prof : StratI × StratD) (t : Fin (T + 1)) => flowInsiderSigma F S vOf zOf Xof Prof prof t.1
    let G' := fun (prof : StratI × StratD) (t : Fin (T + 1)) => flowInsiderSigma F' S vOf zOf Xof Prof prof t.1
    ((UI = UI' ∧ UD = UD') ∧
      (∀ prof : StratI × StratD, IsTwoPlayerNash UI UD prof ↔ IsTwoPlayerNash UI' UD' prof) ∧
      (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) → Set (StratI × StratD),
        Sol (UI, UD) = Sol (UI', UD'))) ∧
    (uI = uI' ∧ uDr = uDr') ∧
    H = H' ∧
    (G0 = G0' ∧ G = G') ∧
    (∀ (μ : Measure Omega) (prof : StratI × StratD) (t : Fin (T + 1)),
      (∀ f : Omega → ℝ, μ[f | G0 prof t] = μ[f | G0' prof t] ∧ μ[f | G prof t] = μ[f | G' prof t] ∧
        ∀ g, (IsCondExpVersion μ (G0 prof t) f g ↔ IsCondExpVersion μ (G0' prof t) f g) ∧
          (IsCondExpVersion μ (G prof t) f g ↔ IsCondExpVersion μ (G' prof t) f g)) ∧
      μ[uI prof.1 prof.2 | G0 prof t] = μ[uI' prof.1 prof.2 | G0' prof t] ∧
      μ[uDr prof.1 prof.2 | G0 prof t] = μ[uDr' prof.1 prof.2 | G0' prof t] ∧
      μ[uI prof.1 prof.2 | G prof t] = μ[uI' prof.1 prof.2 | G' prof t]) ∧
    (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) →
        ((StratI → StratD → Omega → ℝ) × (StratI → StratD → Omega → ℝ)) →
        (StratI × StratD → (t : Fin (T + 1)) → Omega → (Fin (t.1 + 1) → ℝ × ℝ)) →
        Set (StratI × StratD),
      Sol (UI, UD) (uI, uDr) H = Sol (UI', UD') (uI', uDr') H') ∧
    (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) →
        ((StratI → StratD → Omega → ℝ) × (StratI → StratD → Omega → ℝ)) →
        (StratI × StratD → Fin (T + 1) → MeasurableSpace Omega) →
        (StratI × StratD → Fin (T + 1) → MeasurableSpace Omega) →
        Set (StratI × StratD),
      Sol (UI, UD) (uI, uDr) G0 G = Sol (UI', UD') (uI', uDr') G0' G')
```

## Differences from the paper (every one)

1. **Solution concepts.** "Any equilibrium concept defined from these payoffs and the public history" is formalized
   as an arbitrary function `Sol` of (i) the expected-payoff pair `(UI, UD)`, (ii) the realized payoffs as random
   variables on states, and (iii) the public-history map over `t ≤ T` (or, in the second form, the families of public
   and insider σ-algebras). `Sol` may also depend on anything common to the two games (the measure `μ`, the maps
   `vOf`, `zOf`, the strategy sets), since it is universally quantified. Perfect Bayesian and sequential equilibrium
   (beliefs = conditional laws or expectations given public σ-algebras, consistency with Bayes' rule under `μ`) are
   such functions. The conclusion is equality of the solution *sets*; "the same outcomes" is equality of the
   public-history maps (outcome paths) and of the realized payoffs, both proved.
2. **Strategies** are, as in the paper and the existing chain, pure causal rules indexed by arbitrary types `StratI`,
   `StratD` (the strategy sets are literally the same types in both games). Mixed strategies over pure profiles are
   covered (their payoffs are functions of the pure payoff functions, so any mixed-strategy concept is a `Sol` of
   item (i)). Rules that read a private randomization device beyond `v` and the public history are not in the
   inherited `EqCausal` signature and are not modelled.
3. **Expectations.** `E : (Omega → ℝ) → ℝ` is an arbitrary functional (as in `p1_eq_nash_and_solution_equivalence`);
   conditional expectations are Mathlib's `condExp` for an arbitrary `μ : Measure Omega`, plus the version-free
   `IsCondExpVersion`. No integrability, σ-finiteness or measurability is assumed for (a), (b), (c) or the
   `condExp` equalities; they hold as identities of functions.
4. **Filtration object.** `publicFiltration_eq_of_kernel` needs the public history of the profile to be measurable
   (otherwise the comap σ-algebras are not sub-σ-algebras of the state σ-algebra and do not form a Mathlib
   `Filtration`); measurability in one game implies it in the other. Satisfiability: `publicHistory_measurable_top`
   (every profile, discrete σ-algebra). For general measurable rules the measurability of the recursively defined
   path was not proved (not needed for (a)–(c)).
5. **Horizon.** The statement is for games that end by `T` (index set `Fin (T + 1)`), as in the paper. "With equal
   kernels at every lag, the statement holds for every horizon" follows by applying the theorem at each `T`.
6. **Insider's information** is formalized as the σ-algebra generated by `(v, public history)`; the insider's own past
   orders are functions of these by causality. The dealer's date-`t` information is the public history through `t`
   (which contains `y_t`).
7. **Populations.** `thm_4_1_information_invariance` is for the exponential-memory cohorts `(w, r)` of the existing
   chain (`eqKernel`); `thm_4_1_information_invariance_linear` covers any finite population of causal linear
   traders with equal summed kernels (via `p1_anylinear_iff`), and `thm_4_1_information_invariance_flow` any causal
   aggregate-flow map. The "group-level quantities are not invariant" sentence is `CurrentMM.p1_eq_group_level_differs`
   (not restated here).

## What remains open

Nothing of the claim. The only unproved side remark is the measurability of the public history for general
measurable rules (difference 4), which the claim does not need.

## check.sh commands run (final exit status)

From `research_extension/paper1_publication_revision` (development runs that failed and were fixed: the scratch file
`/home/claude/leanbuild/scratch_R51/T51a.lean` once (reducibility attribute, deprecated lemma), the file itself twice
(an instance clash in `isCondExpVersion_condExp`; deprecated `dif_pos`/`if_pos` names in the copied recursion), and
once more on a `letI` style lint in the corollary):

```
/home/claude/leanbuild/check.sh /home/claude/leanbuild/scratch_R51/T51a.lean                                   # exit 0
/home/claude/leanbuild/check.sh PublicationRevision51a.lean -o /home/claude/leanbuild/olean/PublicationRevision51a.olean   # exit 0
/home/claude/leanbuild/check.sh PublicationRevision51aAxioms.lean                                              # exit 0, 19 theorems, [propext, Classical.choice, Quot.sound]
```
