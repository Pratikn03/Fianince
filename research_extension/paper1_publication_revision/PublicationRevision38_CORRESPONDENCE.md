# PublicationRevision38 — correspondence note (Main Theorem 7.4(ii))

Files: `PublicationRevision38a.lean` … `PublicationRevision38f.lean`, `PublicationRevision38.lean`
(namespace `Paper1Revision38`), with `…Axioms.lean` audit files for each.

## Paper statement (Paper1_JEDC_main.tex, Theorem `n:exactrate`(ii), quoted)

> (ii) *No method is faster than $h(D_\theta)/2$.* Suppose the population $M_0$ meets the hypotheses
> with strict inequalities, its pre-cut principal root is simple, and $Q'(D_\theta) \ne 0$, where
> $Q(D) = (1 - \bar a/D)\kappa_-(D)/(1 - D)$, so that $S^*_\theta = 1 - \theta S_M(1) Q(D_\theta)$. Then for
> all large $T$ there are two finite populations, each within total variation $C(\log T)^{-4}$ of
> $M_0$, such that every estimator computed from the pricing-error record $x_0, \dots, x_T$ or the
> price record $p_0, \dots, p_T$ errs by at least $c\,T^{-h(D_\theta)/2}(\log T)^{-5}$ with probability
> at least $1/12$ under one of them.

(The theorem concerns $0<\theta<1$; constants may depend on $M_0$.)

## Lean statement (verbatim)

```lean
theorem main_theorem_7_4_ii {b : ℝ} (Cert : SlitAnnulusCert b) {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hr1 : r0 i1 ∈ Ioo 0 b)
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
        let rad := c' * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) 
```

with the class predicate

```lean
def InCutClass (a t c θ b f : ℝ) {κ : Type*} (s : Finset κ) (w r : κ → ℝ)
    (D R δ ν κp m : ℝ) : Prop :=
  (∀ k ∈ s, 0 ≤ w k) ∧ (∀ k ∈ s, r k ∈ Icc 0 b) ∧ D ∈ Icc f 1 ∧
  D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 ∧
  (∀ x ∈ Icc D 1, κp * (x - D) ≤ x - 1 + dealerImpact a t c x * finiteStieltjes s w r x) ∧
  R ∈ Icc f 1 ∧ f ≤ R - δ ∧
  R - 1 + θ * dealerImpact a t c R * finiteStieltjes s w r R = 0 ∧
  (∀ x ∈ Ioo (R - δ) 1,
    ν ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes s w r u) x) ∧
  (∀ x ∈ Ioc R 1, 0 < x - 1 + θ * dealerImpact a t c x * finiteStieltjes s w r x) ∧
  a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m
```

## Dictionary

* `b` = $\bar r$; `Cert : SlitAnnulusCert b` (Revision 35) is an explicit argument; `hSlit b z0` = $h(D_\theta)$.
* `dealerImpact a t c` = $\kappa_-$ (rationalized, Revision 33), `a` = $\bar a$; `cutQ a t c` = $Q$.
* Population $M$ = `(s, w, r)`; `finiteStieltjes s w r` = $S_M$; `effectiveMass` = $\tilde M$.
* `D` = pre-cut root, `z0` = $D_\theta(M_0)$; `RP`, `z0` = post-cut roots of the two alternatives.
* `priceCutBudget a R (S 1) (S R)` = $S^*_\theta$ (equal to $1-\theta S_M(1)Q(R)$, `priceCutBudget_eq_cutQ`).
* Pricing-error record law: centered Gaussian on $\mathbb R^{T+1}$ with the Toeplitz section of the
  stationary AR covariance `innovationCovariance (causalInverse φ) σ`, `φ = populationTap …` (the
  equilibrium AR taps of Revision 33, `causalInverse` = the causal MA(∞) filter, defined in 38c).
* Price record: any measurable observation `obs` of (pricing-error record, independent fundamental
  with arbitrary law `R`); $p_t = F_t + x_t$ is one such map.
* Total variation: $\sum_k |w_\pm(k) - w_0(k)|$ on the common finite support `Tset` (reference
  weights extended by zero to the new atoms: `refMass w0`).

## Differences from the paper (every one)

1. **Certificate as hypothesis.** The theorem takes a `SlitAnnulusCert b` (a conformal map of an annulus
   onto the slit disk with the Revision-35 fields). Its existence for every $0<\bar r<1$ is workstream W1,
   not proved here. The identification of the exponent is through `ζ₀_norm` (`|ζ₀(z)| = R^{1-hSlit}`).
2. **Extra nondegeneracy hypothesis** (weakened in Revision 38h, see the follow-up section below) `hr1 : r0 i1 ∈ Ioo 0 b`: the reference population has one group
   with memory strictly between $0$ and $\bar r$. The paper has no such hypothesis. It is used by the
   exact-root construction (38b `equal_mass_pair_exact`); populations concentrated on the endpoint
   memories $\{0,\bar r\}$ only are not covered.
3. **Hypotheses in quantitative form.** "Meets the hypotheses with strict inequalities" and "pre-cut
   principal root simple" are stated as `InCutClass … D z0 δ1 ν κp m` with positive margins: weights
   `w0 > 0`, memories in $[0,\bar r]$, pre-cut root `D ∈ [f,1]` with the linear margin
   `κp (x-D) ≤ F_pre(x)` on `[D,1]` (equivalent, by compactness, to: $D$ is the largest pre-cut root on
   $[D,1]$ and $F_{pre}'(D)>0$), post-cut root `z0` with slope `deriv F ≥ ν` on `(z0-δ1,1)` and
   `F > 0` on `(z0,1]`, `f ≤ z0 - δ1`, `a+t<f`, `b+μ ≤ f`, effective budget `≤ 1-m`. The weight band
   $[W_{\min},\bar W]$ of the class is not part of `InCutClass`; it holds for the alternatives within
   `|Σ w± - Σ w0| ≤ Ctv(log T)^-4` (they are within that total variation of $M_0$).
   `Q'(D_θ) ≠ 0` is `deriv (cutQ a t c) z0 ≠ 0`; differentiability (C¹) of `cutQ` at `z0` is proved
   (`cutQ_hasStrictDerivAt`).
4. **"Both meet the hypotheses"** is proved as `InCutClass` with margins halved
   `(δ1/2, ν/2, κp/2, m/2)`, same pre-cut root `D`; the minus alternative keeps the post-cut root
   exactly at `z0` (`RM = z0`).
5. **Innovation variance** `σ` is a parameter common to both records (in the model it is a function
   of the common pre-cut root `D` and the dealer primitives, so it is common; this is not re-derived).
6. **Duality replaced.** Sion's minimax theorem is not used. Lemma A is proved for every finite moment
   depth by the finite-dimensional separation of Revisions 33–34 (`interval_signed_certificate_full_moments`)
   applied to the two-constants bound in the certificate's annular coordinate (`cert_residual_tradeoff`,
   `lemmaA_signed_measure`), with the moment tail made ≤ δ² by the depth choice. Lemma A is proved in
   the form `G_ν(z) ≥ c B^(1-h) (δ/√log(B/δ))^h` for `δ ≤ x₀ B`, exactly the paper's form.
7. **Separation without Lemma B.** The paper bounds `|G_ν'|` near `z0` by Lemma B and Cauchy's estimate.
   Here the minus alternative is corrected (two-point correction at an interior reference atom and at
   `0` or `b̄`) so that its post-cut root is exactly `z0`; the separation then needs only the residual
   gap at `z0` and the Lipschitz bound of the plus residual (`alternative_budget_gap_of_transform`).
   W2's `lemmaB_upper_modulus` (Revision 37a) and W4's `stationary_ar_record_kl_le` (Revision 39b) were
   not needed; C7 is proved in 38c (`stable_records_kl`) from Revisions 30–32.
8. **Radius** is `c' T^(-h/2) / (log T)^5` and total variation `Ctv/(log T)^4`, as in the paper.

## What remains open

* Existence of `SlitAnnulusCert b` for each `0<b<1` and its identification with harmonic measure (W1).
* Removing hypothesis `hr1` (endpoint-only reference populations).
* The equivalence between the quantitative class hypotheses of item 3 and the paper's verbal ones is
  argued here, not formalized (except the C¹/strict-derivative part for `Q`).

## Main declarations
`lemmaA_signed_measure`, `cert_residual_tradeoff`, `cert_signed_certificate`, `center_signed_at_endpoint`
(38a); `equal_mass_pair_exact`, `perturbed_residual_margins` (38b); `cutQ_hasStrictDerivAt`,
`plus_root_exists`, `priceCutBudget_eq_cutQ`, `stable_record_facts`, `stable_records_kl`,
`stable_records_minimax` (38c); `alternative_class`, `stieltjes_one_bound`, `InCutClass` (38d);
`slit_pair_alternatives` (38e); `class_record_filter`, `eventual_record_length`, `record_scales`,
`final_balance` (38f); `main_theorem_7_4_ii` (38).


---

# Follow-up (Revisions 38g and 38h)

## 38g — the hypotheses are satisfiable (`main_theorem_7_4_ii_nonvacuous`)

```lean
theorem main_theorem_7_4_ii_nonvacuous :
    ∃ (b a t c θ μ f D z0 δ1 ν κp m σ : ℝ) (s0 : Finset Unit) (w0 r0 : Unit → ℝ) (i1 : Unit),
      0 < b ∧ b < 1 ∧ 0 ≤ a ∧ 0 < t ∧ 0 < c ∧ 0 < θ ∧ θ < 1 ∧ 0 < μ ∧ a + t < f ∧ b + μ ≤ f ∧
      0 < σ ∧ (∀ i ∈ s0, 0 < w0 i) ∧ i1 ∈ s0 ∧ r0 i1 ∈ Ioo 0 b ∧ 0 < δ1 ∧ 0 < ν ∧ 0 < κp ∧
      0 < m ∧ InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m ∧ deriv (cutQ a t c) z0 ≠ 0
```

The witness (all exact, checked by `norm_num` after evaluating two square roots):

| object | value |
| --- | --- |
| dealer primitives | `ā = 0`, `t = 2/5`, `c = 1` (so `κ₋(x) = x/(x + √(x² − 4/25))`) |
| memory bound, search floor | `r̄ = b = 1/5`, `f = 3/4`, `μ = 11/20` |
| population | one group, weight `18/85`, memory `1/10` |
| pre-cut root | `D = 17/20` (`κ₋(D) = 17/32`, `S_M(D) = 24/85`) |
| cut | `θ = 19/45` |
| post-cut root | `D_θ = z0 = 17/18` (`κ₋ = 85/162`, `S_M = 81/323`) |
| margins | `δ1 = 7/36`, `ν = 3/4`, `κp = 1/2`, `m = 1/2` (effective budget is `1/6`) |
| innovation variance | `σ = 1` |

`ex_class` proves `InCutClass` for it (the slope, the pre-cut linear margin and the largest-root
conditions follow from `ex_product_lipschitz`: `κ₋ S_M` is `2/5`-Lipschitz on `[3/4, 1]`), and
`ex_cutQ_deriv` proves `Q'(17/18) ≥ 3/10 > 0`. `main_theorem_7_4_ii_example` applies the main
theorem to this population: its only remaining hypothesis is `Cert : SlitAnnulusCert (1/5)`.
So the theorem is non-vacuous as soon as one certificate for `b = 1/5` exists (W1).

## 38h — the interior-memory hypothesis is weakened (`main_theorem_7_4_ii_general`)

Hypotheses (verbatim; the conclusion is word for word that of `main_theorem_7_4_ii`):

```lean
theorem main_theorem_7_4_ii_general {b : ℝ} (Cert : SlitAnnulusCert b) {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hri : 0 < r0 i1)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
```

The hypothesis `hr1 : r0 i1 ∈ Ioo 0 b` of Revision 38 is replaced by
`hri : 0 < r0 i1` (some group has positive memory) and `hrj : r0 j1 < b` (some group has memory
below `r̄`). The new case — two distinct memories, possibly both at the endpoints `0` and `r̄` —
is `equal_mass_pair_two_atoms` (the exact-root correction is placed, with free signs, on two
reference atoms); `pair_provider_of_nondegenerate` combines it with the interior-atom case.

**Reading for the manuscript (confirmed).** In the paper memory rates are `r_i = 1 − η_i ∈ (0, 1)`
(Section 3), so `hri` holds for every population of the paper. The only populations of the paper
excluded by `main_theorem_7_4_ii_general` are therefore those with **all memories equal to `r̄`**
(a single merged group sitting exactly at the class bound). The Lean class allows memory `0`; there
the excluded cases are "all memories `0`" and "all memories `r̄`". For those two cases the
exact-root construction is not available for a general direction (a positive measure of given mass
on `[0, r̄]` attains the extreme Stieltjes value only when concentrated at the corresponding
endpoint), so they need the paper's route.

**Lemma B route (not done).** Removing the remaining case by the paper's argument requires, beyond
W2's `lemmaB_upper_modulus_annulus`: (a) a quantitative local inverse of the certificate map `Ψ`
near `ζ₀(z0)` (inverse-function theorem with a Lipschitz bound, to place complex discs of radius
`1/log(B/δ)` around real points near `z0` inside a fixed closed sub-annulus and to control the
variation of the annular coordinate on them); (b) the complex duality upper bound
`|G_ν(w)| ≤ δ‖c‖ + B ε` and Cauchy's estimate for `G_ν'`; (c) a new pair theorem in which both
post-cut roots move by `O(B)` (two intermediate-value arguments and a bound
`G_ν(R₋) ≥ G_ν(z0)/2`); (d) new record-length asymptotics (`B L^{3+h/2} → 0`). I judge this a
further development of the size of Revisions 38e–38f and did not attempt it. Recommended manuscript
change instead: add "and not all memories equal `r̄`" to the hypotheses of Theorem 7.4(ii).

## Sentence for the manuscript

> Part (ii) is machine-checked in the following form (Lean theorem
> `Paper1Revision38.main_theorem_7_4_ii_general`). Take as given a conformal map of a round annulus
> onto the slit disk $\{|w|<1\}\setminus[0,\bar r]$ with the boundary, collar and
> harmonic-coordinate properties of Supplement S18 (the structure `SlitAnnulusCert`, an explicit
> hypothesis of the theorem). Let $M_0$ be a finite population with positive weights whose memory
> rates are not all equal to $\bar r$, lying in the class of Theorem 7.3(iv) with strictly positive
> margins (search floor above $\max(D_{\min},\bar r)$, effective budget below one, post-cut slope
> bounded below on $[D_\theta-\delta_1,1]$), whose pre-cut principal root $D$ satisfies
> $F(x;1)\ge\kappa(x-D)$ on $[D,1]$ for some $\kappa>0$, and with $Q'(D_\theta)\ne 0$, $0<\theta<1$.
> Then there are $C$, $c>0$ and $T_0$ such that for every $T\ge T_0$ there are two finite
> populations in the same class with all margins halved and the same pre-cut root, each within total
> variation $C(\log T)^{-4}$ of $M_0$, such that every measurable estimator computed from the
> stationary Gaussian pricing-error record $x_0,\dots,x_T$, or from any measurable function of that
> record and an independent fundamental (in particular the price record $p_0,\dots,p_T$), misses
> the post-cut budget $S^*_\theta$ by at least $c\,T^{-h(D_\theta)/2}(\log T)^{-5}$ with
> probability at least $1/12$ under one of the two. The hypotheses on the population and primitives
> are satisfiable (Lean theorem `main_theorem_7_4_ii_nonvacuous`). The innovation variance is a
> common parameter of the two records, and Sion's minimax theorem and Lemma B are not used.

(If W1's certificate construction is accepted, replace "Take as given … hypothesis of the theorem"
by a reference to it.)

## Updated list of what remains open

* Existence of `SlitAnnulusCert b` (W1).
* The case "all memories equal `r̄`" (and, in the Lean class only, "all memories `0`").
* Formal equivalence between the quantitative class hypotheses and the paper's verbal ones.


---

# Revision 38i — unconditional statements (certificate discharged)

`Paper1Revision36.slitAnnulusCert_exists (b) (hb : 0 < b) (hb1 : b < 1) :
Nonempty (SlitAnnulusCert b)` (W1) removes the certificate argument. `0 < b` and `b < 1` are
derived from the other hypotheses (`hrj`, the class and `hfμ`).

## `main_theorem_7_4_ii_unconditional` (verbatim)

```lean
theorem main_theorem_7_4_ii_unconditional {b : ℝ} {ι : Type*} [DecidableEq ι]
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
        let rad := c' * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|}))
```

## `main_theorem_7_4_ii_example_unconditional` (verbatim; no hypothesis)

```lean
theorem main_theorem_7_4_ii_example_unconditional :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Tset : Finset (Unit ⊕ ℝ)) (wP wM : Unit ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass 0 (2/5) 1 (19/45) (1/5) (3/4) Tset wP (pairMemory exR) (17/20) RP
          (7/36 / 2) (3/4 / 2) (1/2 / 2) (1/2 / 2) ∧
        InCutClass 0 (2/5) 1 (19/45) (1/5) (3/4) Tset wM (pairMemory exR) (17/20) (17/18)
          (7/36 / 2) (3/4 / 2) (1/2 / 2) (1/2 / 2) ∧
        (∑ k ∈ Tset, |wP k - refMass exW k|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ k ∈ Tset, |wM k - refMass exW k|) ≤ Ctv / Real.log T ^ 4 ∧
        ∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max
            ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
              (covarianceSection (T + 1) (innovationCovariance (causalInverse
                (populationTap Tset wP (pairMemory exR) (17/20) 0
                  (dealerImpact 0 (2/5) 1 (17/20)))) 1))).real
              {y | c' * (T : ℝ) ^ (-(hSlit (1/5) (17/18) / 2)) / Real.log T ^ 5 ≤
                |est y - priceCutBudget 0 RP (finiteStieltjes Tset wP (pairMemory exR) 1)
                  (finiteStieltjes Tset wP (pairMemory exR) RP)|})
            ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
              (covarianceSection (T + 1) (innovationCovariance (causalInverse
                (populationTap Tset wM (pairMemory exR) (17/20) 0
                  (dealerImpact 0 (2/5) 1 (17/20)))) 1))).real
              {y | c' * (T : ℝ) ^ (-(hSlit (1/5) (17/18) / 2)) / Real.log T ^ 5 ≤
                |est y - priceCutBudget 0 (17/18) (finiteStieltjes Tset wM (pairMemory exR) 1)
                  (finiteStieltjes Tset wM (pairMemory exR) (17/18))|})
```

Both depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Effect on the lists above.** Difference 1 ("certificate as hypothesis") no longer applies to the
38i statements, and "existence of `SlitAnnulusCert b`" is no longer open. In the manuscript
sentence, drop "Take as given a conformal map … (an explicit hypothesis of the theorem)" and cite
`Paper1Revision38.main_theorem_7_4_ii_unconditional`. Still open: the case "all memories equal `r̄`"
(and "all memories `0`" in the Lean class), and the formal equivalence between the quantitative
class hypotheses and the paper's verbal ones. Note that `hSlit b z0` is the elliptic-integral
exponent of Revision 35; its identification with harmonic measure is W1's item 4, not part of this
file.
