# PublicationRevision55c: correspondence note (Supplement Corollary S8.2, `cor:eqdisclosure`)

Files (new): `PublicationRevision55c.lean` (27 theorems, namespace `Paper1Revision55c`),
`PublicationRevision55cAxioms.lean` (`#print axioms` for all 27). Imports:
`CurrentProofs.Paper1EquilibriumAndMinimalityClosure`, `CurrentProofs.Paper1EquilibriumExtras`,
`CurrentProofs.Paper1TaggedRates`, `CurrentProofs.Paper1TaggedIV`, `CurrentProofs.CeilingSuitePaper1`,
`PublicationRevision13`.
The file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`); every theorem prints
`[propext, Classical.choice, Quot.sound]` in the Axioms file. No `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `set_option`. No existing file was edited.

Reused, not re-proved: `CurrentMM.p1_inventory_price_law`, `p1_eq_reduced_form`, `p1_eq_scaled_cohort`,
`p1_eq_stability_K`, `p1_eq_effective_stability_iff`, `actualCohortImpulse`, `cohortImpulseMemory`,
`p1_impulse_zero`, `p1_impulse_price_step`, `p1_impulse_memory_zero`, `p1_impulse_memory_step`,
`p1_tagged_weight_recovery`, `p1_tagged_mean_chebyshev`, `p1_tagged_rate_perturb`,
`p1_prop_tagged_flow_removes_barrier`, `p1_thm_discvalue_ratio`, `p1_eqreduced_minimax_lower_bound_uniform`,
`p1_gridNode_abs_le`, `PublicationRevision13.tagged_inversion`.

## Paper statement (quoted)

> **Corollary (Disclosure in equilibrium).** Take a positive-impact equilibrium of Theorem `thm:inventory` with
> positive weights and $D>\max_ir_i$.
> (i) The groups' flows obey $u_{i,t+1}=r_iu_{i,t}+w_ix_t$ with their *true* weights. The price is the stable closed
> loop of Theorem `thm:eqreduced`, driven by $\xi$, with positive effective weights. So Proposition `prop:tagged`
> applies: tagged flow identifies each group's $(r_i,w_i)$, with a limiting covariance that has no singularity as
> rates collide.
> (ii) On classes in which both the true and the effective weights lie in compact positive intervals, Theorem
> `thm:discvalue` holds in equilibrium. Tagging cuts the experiments needed by a factor of order
> $(\Delta\eta)^{-(4K-2)}$ for weights and $(\Delta\eta)^{-(4K-4)}$ for rates.

## Lean statements (verbatim)

The equilibrium and its paths:

```lean
structure PosEq (K : ℕ) where
  A : ℝ
  sF2 : ℝ
  sX2 : ℝ
  ab : ℝ
  κ : ℝ
  D : ℝ
  V : ℝ
  w : Fin K → ℝ
  r : Fin K → ℝ
  hA : 0 < A
  hsF2 : 0 < sF2
  hsX2 : 0 < sX2
  hab0 : 0 ≤ ab
  hab1 : ab < 1
  hκ : 0 < κ
  hw : ∀ i, 0 < w i
  hr0 : ∀ i, 0 ≤ r i
  hr1 : ∀ i, r i < 1
  hDr : ∀ i, r i < D
  hcoh : D = 1 - κ * ∑ i, w i / (D - r i)
  hdeal : κ * (D - ab) = A * V * D
  hV : V = sF2 + κ ^ 2 * sX2 / D ^ 2
```

```lean
def IsEqPath {K : ℕ} (P : PosEq K) (ξ Hs x : ℕ → ℝ) (u : Fin K → ℕ → ℝ) : Prop :=
  ∀ t, Hs (t + 1) = P.ab * Hs t - ∑ i, u i t - ξ t ∧
    P.D * x t = -P.κ * Hs (t + 1) + ∑ i, P.β i * P.r i * u i t ∧
    ∀ i, u i (t + 1) = P.r i * u i t + P.w i * x t
```

```lean
theorem PosEq.exists_of_rates {K : ℕ} (hK : 0 < K) (r : Fin K → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (D : ℝ) (hDr : ∀ i, r i < D) (hD1 : D < 1) : ∃ P : PosEq K, P.r = r ∧ P.D = D
```

```lean
theorem eqPath_exists {K : ℕ} (P : PosEq K) (ξ : ℕ → ℝ) (H0 : ℝ) (u0 : Fin K → ℝ) :
    IsEqPath P ξ (fun t => (eqState P ξ H0 u0 t).1)
      (fun t => (-P.κ * (eqState P ξ H0 u0 (t + 1)).1 + ∑ i, P.β i * P.r i * (eqState P ξ H0 u0 t).2 i) / P.D)
      (fun i t => (eqState P ξ H0 u0 t).2 i)
```

Part (i):

```lean
theorem eqPath_reduced {K : ℕ} (P : PosEq K) {ξ Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P ξ Hs x u) (t : ℕ) :
    x (t + 1) = P.astar * x t +
      P.kstar * (ξ (t + 1) + ∑ i, (P.D - P.ab) / (P.D - P.r i) * u i (t + 1))
```

```lean
theorem eqPath_scaled {K : ℕ} (P : PosEq K) {ξ Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P ξ Hs x u) (i : Fin K) (t : ℕ) :
    (P.D - P.ab) / (P.D - P.r i) * u i (t + 1) =
      P.r i * ((P.D - P.ab) / (P.D - P.r i) * u i t) + P.wt i * x t
```

```lean
theorem cor_eqdisclosure_i {K : ℕ} (P : PosEq K) {ξ Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P ξ Hs x u) (sigma_f : ℝ) (hσ : 0 < sigma_f) :
    (∀ i t, u i (t + 1) = P.r i * u i t + P.w i * x t) ∧ (∀ i, 0 < P.w i) ∧
    (∀ t, x (t + 1) = P.astar * x t +
      P.kstar * (ξ (t + 1) + ∑ i, (P.D - P.ab) / (P.D - P.r i) * u i (t + 1))) ∧
    (∀ i t, (P.D - P.ab) / (P.D - P.r i) * u i (t + 1) =
      P.r i * ((P.D - P.ab) / (P.D - P.r i) * u i t) + P.wt i * x t) ∧
    0 ≤ P.astar ∧ P.astar < 1 ∧ 0 < P.kstar ∧ (∀ i, 0 < P.wt i) ∧
    P.astar + P.kstar * ∑ i, P.wt i / (1 - P.r i) < 1 ∧
    (∀ i t, u i (t + 1) - P.r i * u i t = P.w i * x t ∧ 0 < P.kstar ^ 2 * P.sX2 / sigma_f ^ 2)
```

```lean
theorem eqPath_reset {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0) :
    ∀ t, x t = actualCohortImpulse P.astar P.kstar (effQ P) (effRate P) t ∧
      ∀ i, u i (t + 1) = P.w i / (1 - P.r i) *
        cohortImpulseMemory P.astar P.kstar (effQ P) (effRate P) i t
```

```lean
theorem eqPath_reset_taps {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0) :
    x 0 = P.kstar ∧ (∀ i, u i 1 = P.w i * P.kstar) ∧
    (∀ i, u i 2 = P.w i * (P.r i * P.kstar + x 1)) ∧
    x 1 = P.astar * P.kstar + P.kstar ^ 2 * ∑ i, P.wt i
```

```lean
theorem eq_tagged_inversion {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (i : Fin K) :
    P.w i = u i 1 / x 0 ∧ P.r i = (u i 2 / P.w i - x 1) / x 0
```

```lean
theorem eq_tagged_weight_recovery {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (v : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (u i 1) v)
      (⋃ i : Fin K, {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|}) ≤
      K * ENNReal.ofReal (v / (N * P.kstar ^ 2 * ε ^ 2))
```

```lean
theorem eq_tagged_rate_recovery {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (i : Fin K) (ωmin ωmax B : ℝ) (hωmin : 0 < ωmin)
    (hw1 : ωmin ≤ P.w i) (hw2 : P.w i ≤ ωmax) (hB : |x 1| ≤ B) (v : ℝ≥0) (e : ℝ) (he0 : 0 < e)
    (he : e ≤ ωmin * |P.kstar| / 2) :
    (Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (![u i 1, u i 2, x 1] j) v)
      {X | ((2 * (ωmax * |P.kstar| + ωmax * (|P.kstar| + B)) / (ωmin ^ 2 * |P.kstar|) + 1) / |P.kstar|) * e <
        |((∑ n, X 1 n) / N * P.kstar / ((∑ n, X 0 n) / N) - (∑ n, X 2 n) / N) / P.kstar - P.r i|} ≤
      3 * ENNReal.ofReal (v / (N * e ^ 2))
```

(`PosEq.effective_stable`, `astar_nonneg`, `astar_lt_one`, `kstar_pos`, `wt_pos` are the components used.)

Part (ii):

```lean
theorem wt_comparable {K : ℕ} (P : PosEq K) (i : Fin K) (g : ℝ) (hg : 0 < g) (hgi : g ≤ P.D - P.r i) :
    P.wt i = (P.D - P.ab) / (P.D - P.r i) * P.w i ∧
    (P.D - P.ab) * P.w i ≤ P.wt i ∧ P.wt i ≤ (P.D - P.ab) / g * P.w i
```

```lean
theorem eq_tagged_weight_sample_size {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (v : ℝ≥0) (ε β : ℝ) (hε : 0 < ε)
    (hsize : K * (v : ℝ) ≤ N * P.kstar ^ 2 * ε ^ 2 * β) :
    (Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (u i 1) v)
      (⋃ i : Fin K, {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|}) ≤
      ENNReal.ofReal β
```

```lean
theorem eq_tagged_rate_sample_size {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (i : Fin K) (ωmin ωmax B : ℝ) (hωmin : 0 < ωmin)
    (hw1 : ωmin ≤ P.w i) (hw2 : P.w i ≤ ωmax) (hB : |x 1| ≤ B) (v : ℝ≥0) (e β : ℝ) (he0 : 0 < e)
    (he : e ≤ ωmin * |P.kstar| / 2) (hsize : 3 * (v : ℝ) ≤ N * e ^ 2 * β) :
    (Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (![u i 1, u i 2, x 1] j) v)
      {X | ((2 * (ωmax * |P.kstar| + ωmax * (|P.kstar| + B)) / (ωmin ^ 2 * |P.kstar|) + 1) / |P.kstar|) * e <
        |((∑ n, X 1 n) / N * P.kstar / ((∑ n, X 0 n) / N) - (∑ n, X 2 n) / N) / P.kstar - P.r i|} ≤
      ENNReal.ofReal β
```

```lean
theorem eq_disclosure_factors (K : ℕ) (hK : 1 ≤ K) (Δ c C Np : ℝ) (hΔ : 0 < Δ) (hc : 0 < c) (hC : 0 < C)
    (hNp : c / Δ ^ (4 * K - 2) ≤ Np) :
    (∀ Nt : ℝ, 0 < Nt → Nt ≤ C → c / C / Δ ^ (4 * K - 2) ≤ Np / Nt) ∧
    (∀ Nt : ℝ, 0 < Nt → Nt ≤ C / Δ ^ 2 → c / C / Δ ^ (4 * K - 4) ≤ Np / Nt)
```

```lean
theorem eq_discvalue_ratio (K : ℕ) (hK : 1 ≤ K) (sigma sigma_f Δ : ℝ) (hσ : 0 < sigma) (hσf : 0 < sigma_f)
    (hΔ : 0 < Δ) :
    sigma ^ 2 * Δ ^ 2 / (sigma_f ^ 2 * (Δ ^ 2 * Δ ^ (4 * K - 4) * Δ ^ 2)) =
      (sigma / sigma_f) ^ 2 / Δ ^ (4 * K - 2) ∧
    sigma ^ 2 * Δ ^ 2 / (sigma_f ^ 2 * (Δ ^ 2 * Δ ^ (4 * K - 4))) = (sigma / sigma_f) ^ 2 / Δ ^ (4 * K - 4)
```

```lean
theorem cor_eqdisclosure_ii_pair
    (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)) :
    ∃ P P' : PosEq (L + 1),
      P.A = P'.A ∧ P.sF2 = P'.sF2 ∧ P.sX2 = P'.sX2 ∧ P.ab = P'.ab ∧ P.κ = P'.κ ∧ P.D = P'.D ∧
      (∀ i, P.r i = 1 - rate i) ∧ (∀ i, P'.r i = 1 - rate' i) ∧
      P.astar = as ∧ P.kstar = ks ∧ P'.astar = as ∧ P'.kstar = ks ∧
      (∀ i, P.wt i = qtilde i * rate i) ∧ (∀ i, P'.wt i = qtilde' i * rate' i) ∧
      (∀ (α₀ β₀ : ℝ), α₀ + β₀ < 1 →
        ∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde rate))
            variance).real Ev ≤ α₀ →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde' rate'))
            variance).real Evᶜ ≤ β₀ →
          4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 /
              (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
              d ^ (4 * (L + 1) - 2) ≤ N)
```

## How the Lean statement matches the paper

* `PosEq K` is "a positive-impact equilibrium of Theorem `thm:inventory` with positive weights and `D > max r_i`":
  the three equilibrium equations `D = 1 - κ S_M(D)`, `κ(D - ā) = A V D`, `V = σ_F² + κ²σ_ξ²/D²`, with `κ > 0`,
  `w_i > 0`, `r_i ∈ [0,1)`, `ā ∈ [0,1)`, `r_i < D`. It is satisfiable for every `K ≥ 1`, every rate vector and
  every `D ∈ (max r_i, 1)` (`PosEq.exists_of_rates`). `IsEqPath` is the equilibrium law of motion (inventory,
  price law `D x_t = -κ H_t + Σ β_i r_i u_{i,t}`, group recursion); paths exist for every shock sequence and
  initial state (`eqPath_exists`).
* `cor_eqdisclosure_i` is part (i) up to the words "So Proposition `prop:tagged` applies": true-weight recursion;
  the reduced-form closed loop with `a* = ā/D ∈ [0,1)`, `κ* = κ/D > 0`, `w̃_i = (D-ā)w_i/(D-r_i) > 0`; stability
  `a* + κ* Σ w̃_i/(1-r_i) < 1`; and the hypotheses of the Lean version of `prop:tagged`
  (`p1_prop_tagged_flow_removes_barrier`: `σ_f > 0` and a positive regressor variance) with its conclusion.
* `eqPath_reset`: in the reset experiment the equilibrium price is the impulse response of the effective closed loop
  (`h_0 = κ* > 0`) and each group's TRUE flow is `w_i/η_i` times the effective memory state — the tagged record of
  Theorem `thm:discvalue`. `eq_tagged_inversion` (via `PublicationRevision13.tagged_inversion`): the first two
  tagged flows and prices determine the true `(w_i, r_i)` exactly. `eq_tagged_weight_recovery`,
  `eq_tagged_rate_recovery`: finite-sample recovery of the TRUE weights and rates from noisy tagged records, with
  error bounds that contain no spacing.
* Part (ii): `wt_comparable` is the Lipschitz equivalence of true and effective weights;
  `eq_tagged_weight_sample_size` gives `N_t ≤ C` (a sample size free of `Δη`) for the weights and
  `eq_tagged_rate_sample_size` gives `N_t ≤ C(Δη)^(-2)` for rates to accuracy proportional to `Δη` (take
  `e ∝ Δη`); `cor_eqdisclosure_ii_pair` puts the price-only lower bound `N_p ≥ c·d^(-(4K-2))` (`K = L+1`, `d` the
  spacing) and the tagged side inside the same two equilibria with the same primitives; `eq_disclosure_factors`
  turns these into `N_p/N_t ≥ (c/C)(Δη)^(-(4K-2))` for weights and `≥ (c/C)(Δη)^(-(4K-4))` for rates;
  `eq_discvalue_ratio` is the Lean version of `thm:discvalue` (`p1_thm_discvalue_ratio`) at these orders.

## Differences from the paper, and what remains open

1. **The stationary-record central limit theorem behind `prop:tagged` stays on paper.** Nothing in this file is a
   law of large numbers or a CLT for the passive stationary record. Precisely what is left for part (i): (a) that
   the stationary price process of the closed loop exists and has `Var(x_t) ≥ κ*²σ_ξ² > 0` (the Lean statement uses
   the number `κ*²σ_ξ²` as the regressor variance; the innovation form `x_{t+1} = [a*x_t + κ*Σũ_{i,t+1}] +
   κ*ξ_{t+1}` with the bracket determined by the past is `eqPath_reduced`, the variance inequality itself is not
   stated for a process); (b) the IV estimator's consistency and asymptotic normality `√T(β̂_i-β_i) → N(0,V_i)`;
   (c) the uniform bound on `V_i`. The Lean substitute for "tagged flow identifies each group's `(r_i,w_i)` with no
   singularity as rates collide" is the reset-experiment version: exact inversion and finite-sample Chebyshev
   bounds free of the spacing.
2. `p1_prop_tagged_flow_removes_barrier` and `p1_thm_discvalue_ratio` are algebraic statements (a regression
   identity with a positive Fisher ratio; a ratio of orders). Showing their hypotheses hold in equilibrium is
   therefore light; the substantive equilibrium content is in `cor_eqdisclosure_i`, `eqPath_reset`, the two
   recovery theorems and `cor_eqdisclosure_ii_pair`.
3. Part (ii) is proved as **one-sided** bounds giving `N_p/N_t ≳ (Δη)^(-(4K-2))` and `≳ (Δη)^(-(4K-4))`. The
   matching upper bounds on the ratio (`N_p ≤ C(Δη)^(-(4K-2))` by Prony in equilibrium, and the lower bounds
   `N_t ≥ c`, `N_t ≥ c(Δη)^(-2)`) are not composed here, so `≍` is not proved.
4. The hard pair in `cor_eqdisclosure_ii_pair` is the binomial-grid pair of
   `p1_eqreduced_minimax_lower_bound_uniform` (the pair the Lean lower bound uses), with the extra hypothesis
   `d ≤ c` so that all rates `1 - η_i = c + d·node` are nonnegative; the paper speaks of the Gauss and Gauss–Radau
   pair. The tagged estimators use the first one or two taps and treat `κ* = h_0` as known, as in
   `p1_tagged_weight_recovery`; the rate bound needs a bound `B` on `|x_1|` and the true weight in
   `[ω_min, ω_max]`.
5. `eq_tagged_rate_sample_size` states accuracy `L·e` for tap accuracy `e`; the specialization `e = c₀Δη` and the
   resulting `N = 3v/(β c₀²(Δη)²)` is by substitution and is not a separate theorem.

**Status: the algebraic reduction is closed (part (i) up to the stationary CLT; part (ii) as one-sided factors).**
