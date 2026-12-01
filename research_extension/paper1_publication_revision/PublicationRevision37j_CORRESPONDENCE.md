# PublicationRevision37h–37k: correspondence note (Main Theorem 7.4(iii), end to end)

Files (all new, namespace `Paper1Revision37`):

| File | Content |
| --- | --- |
| `PublicationRevision37h.lean` | sharp scalar lemmas at a general noise exponent `κ`; sharp price-record tap radius `(log T)^(3+ε) T^(-1/2)` (`uniform_price_record_tap_event_sharp`) |
| `PublicationRevision37i.lean` | `adaptive_population_step_sharp`: one population, one record length, rate `(log n)^5 n^(-h(D_θ)/2)` |
| `PublicationRevision37j.lean` | `adaptive_rate_core_sharp` (uniform over the class), `price_record_exact_rate`, `error_record_exact_rate` (relative to a certificate `C : SlitAnnulusCert b`) |
| `PublicationRevision37k.lean` | the same two theorems and Lemma B with the certificate discharged by `Paper1Revision36.slitAnnulusCert_exists` |
| `PublicationRevision37{h,i,j,k}Axioms.lean` | `#print axioms` for every theorem of each file |

Earlier W2 files used: 37 (`stieltjes_estimate_from_taps`), 37a (Lemma B), 37b (tap event), 37c (bounds and
local Lipschitz modulus of `hSlit`), 37d (the estimator `adaptivePriceCut`, grid root rule), 37e, 37f, 37g.
External: Revision 36 (certificate), Revision 40 (`equilibrium_tap_error_rate`, `olsFit`), Revisions 29–34.

## Paper statement (Paper1_JEDC_main.tex, Theorem `n:exactrate`, quoted)

> Keep the setting of Theorem~\ref{n:eqcut}(iv) and fix $\theta \in [0, 1)$, with post-cut principal root
> $D_\theta$. [...] Parts (ii) and (iii) concern $0<\theta<1$.
>
> (iii) *The exponent $h(D_\theta)/2$ is attained.* An estimator computed from either record has
> $|\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^5\, T^{-h(D_\theta)/2}$ with probability at least $1 - \beta$.
> [...] Fix $0<\beta<1$. The constants in (i) and (iii) depend on $\theta$ and the bounds and primitives listed in
> Theorem~\ref{n:eqcut}(iv).

Proof: Supplement S18, "Proof of Main Theorem 7.4(iii)" (two-stage estimator, Lemma B plug-in, grid with linear
interpolation, largest root on the pilot window, Lipschitz final map).

## Lean statements (verbatim, `PublicationRevision37k.lean`)

```lean
theorem price_record_exact_rate_unconditional
    (a t c θ b μ f δ₁ ν M U m σLo σHi σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      σ ∈ Icc σLo σHi → D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n
          (observedReturnCovariance (innovationCovariance ψ σ) σF))).real
        {y | ¬ ∃ est, adaptivePriceCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n)
          hl y a θ f (searchCeiling a t c θ μ f δ₁ M U) n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2))} ≤ β
```

```lean
theorem error_record_exact_rate_unconditional
    (a t c θ b μ f δ₁ ν M U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ ∃ est, adaptiveCutFromErrors (coef n) n (fitOrder b n) hl y a θ f
          (searchCeiling a t c θ μ f δ₁ M U) n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2))} ≤ β
```

`price_record_exact_rate` and `error_record_exact_rate` (37j) are the same statements with an extra explicit
argument `C : Paper1Revision35.SlitAnnulusCert b`; 37k obtains `C` from `slitAnnulusCert_exists b hb hb1`.

## How the Lean statement reads

* `n` is the record length `T`; `y ∈ ℝⁿ` is the record. Price record: returns, whose law is the centred Gaussian
  with the covariance of the stationary pricing-error process (innovation variance `σ`, MA(∞) coefficients `ψ`)
  plus fundamental news of variance `σF` (`observedReturnCovariance`). Pricing-error record: the stationary
  Gaussian pricing errors themselves.
* The population is any finite family `(w i, r i)_{i ∈ s}` with masses summing to `[M, U]`, memories in `[0, b]`
  (`b` = the paper's `r̄`), pre-cut root `D ∈ [f, 1]` solving the pre-cut equation, effective budget `≤ 1 - m`,
  post-cut root `R` (= `D_θ`) with `f ≤ R - δ₁` and post-cut residual slope `≥ ν` on `[R - δ₁, 1]`.
  Hence `R` is the largest root, i.e. the principal root.
* The target `priceCutBudget a R S(1) S(R) = 1 - (1 - a/R) S_M(1)/S_M(R)`. At the post-cut root this equals the
  paper's `1 - θ S_M(1) Q(D_θ)` with `Q(D) = (1 - ā/D) κ₋(D)/(1 - D)` (Revision 32).
* The estimator (`adaptivePriceCutFromReturns`, `adaptiveCutFromErrors`, Revisions 37d/37g) is computed from `y`
  and the known class constants only. `coef n` (Lemma B coefficients at the noise level), `ρ` and `J` are chosen
  before `n` and the population. So `J` is free of the number and spacing of the groups and of the population.
* "With probability at least `1 - β`": the Gaussian measure of the set where the estimator fails or errs by more
  than `J (log n)^5 n^(-hSlit b R / 2)` is at most `β`, for all `n` beyond some `n₀` (`∀ᶠ n in atTop`).

## Differences from the paper

1. **Exponent `h`.** Lean uses `hSlit b z`, the elliptic-integral formula of S18 (Revision 35). Revision 36 proves
   `‖ζ₀ z‖ = R^(1 - hSlit b z)` for the constructed conformal map. Harmonic measure (Brownian hitting
   probability) is not defined in Lean, so the identity `hSlit = h` is a paper-level identification (see the
   Revision 36 correspondence note, difference 2). The rate exponent is therefore machine-checked in the form
   `hSlit b D_θ / 2`.
2. **Estimator.** The paper uses two stages (a pilot window `W_T` of width `τ_T`, then the largest root on
   `W_T`, linear interpolation). Lean uses one stage: the largest node of a uniform grid with `n` cells on
   `[f, searchCeiling]` at which the estimated residual is nonpositive, with no interpolation and fallback
   `none`. `searchCeiling < 1` is a class-level bound on every post-cut root (Revision 33's branch margins).
   The theorem claims "an estimator ... has", so a different estimator attaining the same bound proves the claim.
   The paper's specific two-stage construction is **not** formalized.
3. **Tap rate.** The paper takes `δ_T = C(log T)^3 {log(log T/β)/T}^(1/2)`. Lean uses `(log T)^(3+ε) T^(-1/2)` for
   the price record, with `ε > 0` chosen from the class so that `(3+ε) hSlit ≤ 3` on the search interval
   (`exists_sharp_exponent`). It uses `(log T)^(1/2) T^(-1/2)` for the error record (Revision 40). Both give the
   paper's final `(log T)^5`.
4. **Large-`T` form.** The paper says "for `T ≥ T₀`" implicitly. Lean has `∀ᶠ n in atTop`, which is the same.
5. **Class.** The hypotheses are those of Lean's finite-population class for Theorem 7.4 (Revisions 33–34, and
   37g). They are explicit lower and upper mass bounds, a memory bound, a pre-cut and a post-cut margin, a budget
   margin, a slope `ν` and an innovation-variance range. Only finite populations are covered, as the closure
   plan's item 1 states. The parameter hypotheses are satisfiable, for example `a = 0`, `t = μ = 1/10`, `b = 1/2`,
   `f = 7/10`, any positive `θ, δ₁, ν, M ≤ U, m, σLo ≤ σHi, σF` and `β ∈ (0,1)`. Every population condition sits
   inside the `∀`, so no unproved step is assumed. This file does **not** prove that the class contains a
   population for given constants. A vacuous class would make the theorem vacuous, but would not make it false.
6. **θ.** Only `0 < θ` is assumed. The paper's `θ < 1` is not used, so the Lean statement is weaker in its
   hypotheses, which makes it stronger. At `θ = 0` the estimator returns `a`. That case is the paper's "known
   budget" remark and is not covered here.
7. **`r̄ > 0`.** Lean requires `0 < b`, because the certificate construction and `fitOrder` use `log b`.

## What is machine-checked, and what remains open

* Machine-checked once the compile receipts below are exit 0:
  * the full probability statement of 7.4(iii) for both records, from the Gaussian record law to the
    `(log T)^5 T^(-hSlit(D_θ)/2)` bound with probability `≥ 1 - β`;
  * uniformity over the finite-population class;
  * no certificate hypothesis (37k).
* Open, at paper level only:
  * the identification of `hSlit` with the harmonic measure;
  * surjectivity of the certificate map onto the slit disk. This is not used by 7.4(iii).
* Not formalized: the paper's specific two-stage estimator (difference 2), and the remark "Since `γ < h`, the
  truncation bound has a strictly smaller exponent". The inequality `γ < hSlit` is Revision 36's
  `hSlit_gt_gamma`, so the remark's comparison is available but is not restated here.

## Compile receipts

The working directory is `research_extension/paper1_publication_revision`. Each line is a `check.sh` run, its exit
status, and what it printed.

* `/home/claude/leanbuild/check.sh PublicationRevision37j.lean -o /home/claude/leanbuild/olean/PublicationRevision37j.olean`: exit 0.
* `/home/claude/leanbuild/check.sh PublicationRevision37k.lean -o /home/claude/leanbuild/olean/PublicationRevision37k.olean`: exit 0.
* `/home/claude/leanbuild/check.sh PublicationRevision37hAxioms.lean`: exit 0. All 7 theorems use only `[propext, Classical.choice, Quot.sound]`.
* `/home/claude/leanbuild/check.sh PublicationRevision37iAxioms.lean`: exit 0. The 1 theorem uses only the same three axioms.
* `/home/claude/leanbuild/check.sh PublicationRevision37jAxioms.lean`: exit 0. All 7 theorems use only the same three axioms.
* `/home/claude/leanbuild/check.sh PublicationRevision37kAxioms.lean`: exit 0. All 3 theorems use only the same three axioms.

`#print axioms` is transitive. So the receipt for the two `*_unconditional` theorems covers the whole dependency
chain: Revisions 27–36, 37–37j and 40.

37h and 37i were compiled to oleans by the previous W2 run, which recorded exit 0. They were not recompiled here.

`set_option maxHeartbeats` appears once in 37i and twice in 37j. It raises the elaboration time limit only and
does not weaken checking. A grep finds no `sorry`, `admit`, `axiom` declaration, `native_decide`,
`implemented_by`, `unsafe` or `opaque` in 37h–37k.
