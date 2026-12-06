# Revision 50 correspondence note: the Theorem 7.4 results stated with the harmonic measure

> **Status note (5 December 2026).** This note records Revision 50 as it was made, with the paper's wording of that time. The current Main Theorem 7.4 defines $h$ by its boundary-value problem (Brownian motion is mentioned only as Kakutani's classical description), states in part (ii) the margins $\mu, \nu, \delta_1, \mathfrak m$ and $\kappa_p$ instead of "strict inequalities" and "simple root", and lists in part (iii) the inputs of the estimator. The current match of printed and Lean statements is Table T6 of the Technical Appendix and `PublicationRevisionTheorem74Audit_CORRESPONDENCE.md`. The files compile in the CI chain of the repository.


Files (namespace `Paper1Revision50`):

| File | Content |
| --- | --- |
| `PublicationRevision50.lean` | the 7.4 results and the four properties of `h`, restated with `Paper1Revision46.slitHarmonicMeasure` in place of `Paper1Revision35.hSlit`; helper `postcut_root_mem_Ioo` |
| `PublicationRevision50Axioms.lean` | `#print axioms` for all 9 theorems of the file |

Imports: `PublicationRevision37k`, `PublicationRevision38i`, `PublicationRevision46`, all compiled in the CI chain of
the repository. No existing file was edited.

| new theorem | original (statement copied, only `hSlit` changed) |
| --- | --- |
| `harmonic_gt_gamma` | `Paper1Revision36.hSlit_gt_gamma` (Revision 36) |
| `harmonic_strictMonoOn` | `Paper1Revision36.hSlit_strictMonoOn` (Revision 36a) |
| `harmonic_continuousOn` | `Paper1Revision36.hSlit_continuousOn` (Revision 36a) |
| `harmonic_mem_Ioo` | `Paper1Revision36.hSlit_mem_Ioo` (Revision 36a) |
| `lemmaB_upper_modulus_harmonic` | `Paper1Revision37.lemmaB_upper_modulus_unconditional` (Revision 37k) |
| `price_record_exact_rate_harmonic` | `Paper1Revision37.price_record_exact_rate_unconditional` (Revision 37k) |
| `error_record_exact_rate_harmonic` | `Paper1Revision37.error_record_exact_rate_unconditional` (Revision 37k) |
| `main_theorem_7_4_ii_harmonic` | `Paper1Revision38.main_theorem_7_4_ii_unconditional` (Revision 38i) |
| `postcut_root_mem_Ioo` (helper) | new: every post-cut root of the class lies in `(b, 1)` |

Axiom audit: all 9 theorems print `[propext, Classical.choice, Quot.sound]`. A word grep finds no `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `set_option` or `decide` in either file.

## 1. Paper statements as quoted at Revision 50 (superseded wording; the current statements are in Table T6)

Main text (`Paper1_JEDC_main.tex`), paragraph before Theorem `n:exactrate`:

> "Let $h(z)$ be the probability that a planar Brownian motion started at $z$ reaches the unit circle before it
> reaches the segment $[0, \bar r]$; equivalently, the harmonic measure of the unit circle at $z$ in the slit disk
> $\{|w| < 1\} \setminus [0, \bar r]$. Write $\gamma(z) = \log(z/\bar r)/\log(1/\bar r)$, ..."

Theorem `n:exactrate`:

> "(ii) *No method is faster than $h(D_\theta)/2$.* Suppose the population $M_0$ meets the hypotheses with strict
> inequalities, its memory rates are not all equal to $\bar r$, its pre-cut principal root is simple, and
> $Q'(D_\theta) \ne 0$, where $Q(D) = (1 - \bar a/D)\kappa_-(D)/(1 - D)$, so that
> $S^*_\theta = 1 - \theta S_M(1) Q(D_\theta)$. Then for all large $T$ there are two finite populations, each
> within total variation $C(\log T)^{-4}$ of $M_0$, such that every estimator computed from the pricing-error
> record $x_0, \dots, x_T$ or the price record $p_0, \dots, p_T$ errs by at least
> $c\,T^{-h(D_\theta)/2}(\log T)^{-5}$ with probability at least $1/12$ under one of them.
>
> (iii) *The exponent $h(D_\theta)/2$ is attained.* An estimator computed from either record has
> $|\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^5\, T^{-h(D_\theta)/2}$ with probability at least $1 - \beta$.
> Since $\gamma(z) < h(z)$ for every $z \in (\bar r, 1)$, the truncation bound of Theorem~\ref{n:eqcut}(iv) has a
> strictly smaller exponent."

Main text, after the theorem:

> "... parts~(ii) and~(iii) are machine-checked from the Gaussian law of either record, with $h$ given by the
> elliptic formula of Section~\ref{S-sec:exactrate}; ... Lean also proves that on $(\bar r,1)$ the elliptic formula
> equals the harmonic measure of the unit circle in the slit disk, with harmonic measure defined as the unique
> bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every
> point of the slit (existence and uniqueness are machine-checked). The equivalence of that definition with the
> Brownian-motion description above is classical and is not formalized."

Supplement S18 (`Paper1_JEDC_online_supplement.tex`, `\label{sec:exactrate}`), opening:

> "Throughout, $\Omega = \{|w| < 1\} \setminus [0, \bar r]$, $h$ is the harmonic measure of the unit circle in
> $\Omega$, the unique bounded harmonic function on $\Omega$ with boundary limit $1$ at every point of the unit
> circle and $0$ at every point of the slit (classically, the probability that Brownian motion from $w$ leaves
> $\Omega$ through the circle), ..."

Lemma B:

> "Let $K \subset \Omega$ be compact. There is $C$ such that for every $z \in K$, $B > 0$ and $0<\delta\le B/2$
> there is $c = c(z) \in \ell^2$ with $\delta\|c\|_2 + B\sup_{[0, \bar r]}|g - p_c| \le C B^{1 - h(z)}\delta^{h(z)}
> \log^2(B/\delta)$; ... For real compact $K \subset (\bar r, 1)$, with $h$ given by the elliptic formula below
> (equal there to the harmonic measure), Lemma~B is machine-checked; for non-real $K$ it is proved on paper only."

After Lemma B:

> "... the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus, for
> $z \in (\bar r, 1)$ (machine-checked by a Phragm\'en--Lindel\"of argument on the explicit map)."

Elliptic-integral formula paragraph:

> "Since $x$ decreases strictly with $z$, $h$ increases strictly. Lean proves that this expression is continuous,
> strictly increasing, in $(0,1)$ and larger than $\gamma$, and that it equals $h$ on $(\bar r,1)$; existence and
> uniqueness of the solution of the Dirichlet problem are machine-checked, its Brownian-motion description is
> not."

## 2. Lean statements (verbatim, `PublicationRevision50.lean`)

Context: `namespace Paper1Revision50`, `universe u`,
`open Paper1Revision46 (slitHarmonicMeasure slitHarmonicMeasure_eq_hSlit)`, and in each section the same `open`s
as the original file (`Paper1Revision37` / `Paper1Revision38` are opened where the original was inside that
namespace).

```lean
theorem postcut_root_mem_Ioo {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a t c θ b μ f δ R : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ)
    (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ : 0 < δ)
    (hR : R ∈ Icc f 1) (hleft : f ≤ R-δ)
    (hmass : 0 < ∑ i ∈ s, w i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hroot : R-1+θ*Paper1Revision33.dealerImpact a t c R*Paper1Revision33.finiteStieltjes s w r R = 0) :
    R ∈ Ioo b 1

theorem harmonic_gt_gamma {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < slitHarmonicMeasure b z

theorem harmonic_strictMonoOn {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    StrictMonoOn (fun z : ℝ => slitHarmonicMeasure b z) (Ioo b 1)

theorem harmonic_continuousOn {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ContinuousOn (fun z : ℝ => slitHarmonicMeasure b z) (Ioo b 1)

theorem harmonic_mem_Ioo {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    slitHarmonicMeasure b z ∈ Ioo 0 1

theorem lemmaB_upper_modulus_harmonic (b : ℝ) (hb : 0 < b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (ε : ℝ),
        (∀ r ∈ Icc (0:ℝ) b, |1/(z - r) - ∑ j : Fin N, c j * r^(j:ℕ)| ≤ ε) ∧
        δ*‖c‖ + B*ε ≤ K * B^(1 - slitHarmonicMeasure b z) * δ^(slitHarmonicMeasure b z) *
          (Real.log (B/δ))^2

theorem price_record_exact_rate_harmonic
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
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β

theorem error_record_exact_rate_harmonic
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
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β

theorem main_theorem_7_4_ii_harmonic {b : ℝ} {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hri : 0 < r0 i1)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Tset : Finset (ι ⊕ ℝ)) (wP wM : ι ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass a t c θ b f Tset wP (pairMemory r0) D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClass a t c θ b f Tset wM (pairMemory r0) D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ k ∈ Tset, |wP k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ k ∈ Tset, |wM k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes Tset wP (pairMemory r0) 1)
          (finiteStieltjes Tset wP (pairMemory r0) RP)
        let SM := priceCutBudget a z0 (finiteStieltjes Tset wM (pairMemory r0) 1)
          (finiteStieltjes Tset wM (pairMemory r0) z0)
        let rad := c' * (T : ℝ) ^ (-(slitHarmonicMeasure b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|}))
```

The harmonic measure (Revision 46, verbatim):

```lean
structure IsSlitHarmonicMeasure (b : ℝ) (ω : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd ω (slitDisk b)
  bounded : ∃ M : ℝ, ∀ w ∈ slitDisk b, |ω w| ≤ M
  tendsto_outer : ∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 1)
  tendsto_slit : ∀ ξ ∈ slitSet b, Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 0)

noncomputable def slitHarmonicMeasure (b : ℝ) : ℂ → ℝ :=
  Classical.epsilon (IsSlitHarmonicMeasure b)

theorem slitHarmonicMeasure_eq_hSlit {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    slitHarmonicMeasure b z = hSlit b z
```

## 3. How each statement was obtained, and every difference

### 3.1 Relation to the original Lean statements

* **Only `hSlit` changed.** For each of the 8 theorems, a scratch meta-program
  (`/home/claude/leanbuild/scratch_W50/StatementCheck50.lean`, not a deliverable) takes the elaborated type of the
  new theorem, replaces every `slitHarmonicMeasure b (Complex.ofReal x)` by `hSlit b x`, eta-reduces only the
  lambdas `fun z => hSlit b z`, and compares the result with the elaborated type of the original theorem using
  Lean's `Expr` equality (alpha-equivalence). All 8 are equal. All 8 have the same universe parameters as the
  original, contain no `hSlit`, and contain `slitHarmonicMeasure`. In particular, every name in the statements
  resolves to the same constant as in the original files, although Revision 50 opens the namespaces instead of
  being inside them.
* **Real arguments.** `slitHarmonicMeasure b : ℂ → ℝ`, so `slitHarmonicMeasure b z` with `z : ℝ` is
  `slitHarmonicMeasure b ↑z` (`Complex.ofReal`). Where the original uses the function `hSlit b : ℝ → ℝ` itself
  (`StrictMonoOn`, `ContinuousOn`), the new statement uses `fun z : ℝ => slitHarmonicMeasure b z`, the harmonic
  measure restricted to the real axis. So `harmonic_continuousOn` and `harmonic_strictMonoOn` are about that
  restriction on `(b, 1)`. Continuity of `h` on all of `Ω` follows from harmonicity (field `harmonic` of
  `IsSlitHarmonicMeasure`), but it is not stated or proved here.
* **No hypothesis was added.** `slitHarmonicMeasure_eq_hSlit` needs `0 < b`, `b < 1` and the evaluation point in
  `(b, 1)`. Each is derived from the original hypotheses:
  * `harmonic_*`: `z ∈ Ioo b 1` is a hypothesis, and for `StrictMonoOn`/`ContinuousOn` every point is in
    `Ioo b 1`.
  * `lemmaB_upper_modulus_harmonic`: `z ∈ Icc zlo zhi` with `b < zlo`, `zhi < 1`.
  * `price_record_exact_rate_harmonic`, `error_record_exact_rate_harmonic`: the exponent is evaluated at the
    post-cut root `R` of each population inside the `∀`. `b < 1` follows from `b + μ ≤ f < 1`. `R ∈ (b, 1)` is
    `postcut_root_mem_Ioo` applied to the hypotheses already inside the `∀`: `R ∈ Icc f 1`, `f ≤ R - δ₁`, the
    post-cut equation, `0 ≤ w i`, `r i ∈ [0, b]`, and `0 < M ≤ ∑ w i`.
  * `main_theorem_7_4_ii_harmonic`: the exponent is evaluated at `z0`, the post-cut root of the reference
    population. `InCutClass` gives `z0 ∈ Icc f 1`, `f ≤ z0 - δ1`, the post-cut equation, nonnegative weights and
    memories in `[0, b]`. `hw0`, `hi1` give positive total mass. So `postcut_root_mem_Ioo` gives `z0 ∈ (b, 1)`,
    hence `b < 1`, and `0 < b` follows from `0 ≤ r0 j1 < b`, as in Revision 38i.
* `postcut_root_mem_Ioo`: `R > b` because `R ≥ f + δ > b + μ > b`. `R < 1` follows from Revision 33's
  `finite_cut_branch_margins` (with `M = U = ∑ w i`), which gives `R + gap ≤ 1` with `gap > 0`. The underlying
  reason is that at `R = 1` the post-cut residual equals `θ κ₋(1) S_M(1) > 0`.
* **Duplicates.** `harmonic_gt_gamma` has the same statement as Revision 46's
  `Paper1Revision46.slitHarmonicMeasure_gt_gamma`. `harmonic_mem_Ioo` is the real-point special case of
  `Paper1Revision46.slitHarmonicMeasure_mem_Ioo`, which holds for every `w ∈ Ω`. Both are kept under the requested
  names.

### 3.2 Differences from the paper

1. **Definition of `h`.** `slitHarmonicMeasure b` is the solution of the Dirichlet problem: harmonic and bounded
   on `Ω`, with boundary limit `1` at every point of the unit circle and `0` at every point of the slit. Revision
   46 proves that a solution exists and is unique on `Ω`, and `Classical.epsilon` picks one. This is the
   definition S18 states ("the unique bounded harmonic function on $\Omega$ with boundary limit $1$ at every point
   of the unit circle and $0$ at every point of the slit"). Harmonic means Mathlib's `HarmonicOnNhd`, and the
   boundary limits are taken within `Ω`. The main text's Brownian-motion description (exit probability) is **not
   formalized**; Revision 46 records its equivalence with the Dirichlet definition as classical and open in Lean.
   The values of `slitHarmonicMeasure b` off `Ω` are unspecified, but every evaluation point in this file lies in
   `(b, 1) ⊂ Ω`.
2. **Everything else is inherited unchanged from the original theorems.** Their correspondence notes record the
   differences, which are not repeated in full here:
   * 7.4(iii) (`PublicationRevision37j_CORRESPONDENCE.md`, differences 2–7): a one-stage grid estimator instead
     of the paper's two-stage one; tap rates `(log T)^(3+ε) T^(-1/2)` (price record) and `(log T)^(1/2) T^(-1/2)`
     (error record); `∀ᶠ n in atTop` for "`T ≥ T₀`"; the quantitative finite-population class, with innovation
     variance in a known band `[σLo, σHi]` for the price record; only `0 < θ` used; `0 < b` assumed.
   * 7.4(ii) (`PublicationRevision38_CORRESPONDENCE.md`, sections 38, 38h, 38i): the quantitative class
     `InCutClass` with positive margins in place of "strict inequalities" and "simple root"; `hrj : r0 j1 < b` is
     the paper's "memory rates not all equal to `r̄`", and `hri : 0 < r0 i1` excludes "all memories `0`", which
     the Lean class allows but the paper's memory rates in `(0, 1)` do not; alternatives in the class with margins
     halved and the same pre-cut root; the innovation
     variance `σ` is a common parameter; the price record is covered as any measurable observation of
     (pricing-error record, independent fundamental).
   * Lemma B: real compact intervals `[zlo, zhi] ⊂ (b, 1)` only. Non-real compact `K ⊂ Ω` is not covered, as the
     paper itself says.
   * `h > γ`: Revision 36 proves it by Phragmén–Lindelöf on the explicit map, not by the maximum principle on the
     annulus as in the paper. The statement is the paper's.
3. The paper's "`h` is smooth" (proof of 7.4(iii)) is not restated. Only continuity and strict monotonicity on
   `(b, 1)` are transferred, as listed.

## 4. Closed, and not transferred

* **Closed.** All 8 assigned theorems are transferred with no added hypothesis and no other change to the
  statement. Theorem 7.4(ii), 7.4(iii) (both records), Lemma B (real form), `h > γ`, and continuity, strict
  monotonicity and `(0, 1)`-valuedness of `h` on `(r̄, 1)` are therefore machine-checked with `h` = the harmonic
  measure of the Dirichlet problem, with no reference to the elliptic formula in their statements. This resolves
  difference 1 of `PublicationRevision37j_CORRESPONDENCE.md` ("the rate exponent is machine-checked in the form
  `hSlit b D_θ / 2`") and the 38i remark that `hSlit b z0` is the elliptic-integral exponent, for the 8
  theorems listed.
* **Not transferred (not in the assigned list).**
  * `Paper1Revision38.main_theorem_7_4_ii_example_unconditional` (38i). Its exponent is
    `hSlit (1/5) (17/18)`, and `17/18 ∈ (1/5, 1)`, so it would transfer the same way.
  * `Paper1Revision36.hSlit_properties` (the four properties bundled).
  * Lemma A, `Paper1Revision38.lemmaA_signed_measure` (38a). Its statement uses `hSlit b z` with `z ∈ Ioo b 1` as
    a hypothesis and takes a certificate argument. The paper still says "Lemma A is machine-checked, with `h`
    given by the elliptic formula below".
  * Intermediate theorems of Revisions 37–38 that take a certificate `C`.
* **Open, unchanged:** the Brownian-motion characterization of `h` (Revision 46), and the items listed as open in
  the 37j and 38 notes.

### Suggested wording (not applied; no manuscript was edited)

* Main text, after Theorem `n:exactrate`: "parts (ii) and (iii) are machine-checked from the Gaussian law of
  either record, with $h$ given by the elliptic formula of Section S18" could become "... with $h$ the harmonic
  measure of the unit circle in the slit disk (defined as below; Lean also proves that on $(\bar r, 1)$ it equals
  the elliptic formula of Section S18)".
* S18, Lemma B: "with $h$ given by the elliptic formula below (equal there to the harmonic measure)" could become
  "with $h$ the harmonic measure defined above".
* S18, elliptic-formula paragraph: Lean now proves continuity, strict monotonicity, values in $(0,1)$ and $h>\gamma$
  for $h$ itself on $(\bar r, 1)$, as well as for the formula.

## 5. Compilation log at Revision 50 (build machine of that time; its paths are not part of the archive, and the CI chain of the repository compiles the files now)

```
/home/claude/leanbuild/check.sh /home/claude/fianince/research_extension/paper1_publication_revision/PublicationRevision50.lean -o /home/claude/leanbuild/olean/PublicationRevision50.olean
```
exit 0, no messages (warnings as errors).

```
/home/claude/leanbuild/check.sh /home/claude/fianince/research_extension/paper1_publication_revision/PublicationRevision50Axioms.lean
```
exit 0. Output (saved in `/home/claude/leanbuild/scratch_W50/ax50.out`):

```
'Paper1Revision50.postcut_root_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.harmonic_gt_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.harmonic_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.harmonic_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.harmonic_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.lemmaB_upper_modulus_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.price_record_exact_rate_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.error_record_exact_rate_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision50.main_theorem_7_4_ii_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`#print axioms` is transitive, so each receipt covers every declaration the theorem depends on. That includes the
original theorems of Revisions 36, 37k and 38i, and Revision 46's identification `slitHarmonicMeasure_eq_hSlit`.

Statement-identity check (scratch, not a deliverable):
`/home/claude/leanbuild/check.sh /home/claude/leanbuild/scratch_W50/StatementCheck50.lean`: exit 0, all 8 pairs
`identical-after-substitution = true` (output in `/home/claude/leanbuild/scratch_W50/stmtcheck.out`).
