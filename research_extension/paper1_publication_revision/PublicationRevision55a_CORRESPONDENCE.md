# PublicationRevision55a: correspondence note (Supplement Theorem S8.1, `thm:fragility`, parts (ii)–(iii))

Files (new): `PublicationRevision55a.lean` (22 theorems, namespace `Paper1Revision55a`),
`PublicationRevision55aAxioms.lean` (`#print axioms` for all 22). Imports:
`CurrentProofs.Paper1EquilibriumAndMinimalityClosure`, `CurrentProofs.Paper1EquilibriumExtras`.
The file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`); every theorem prints
`[propext, Classical.choice, Quot.sound]` in the Axioms file. No `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `set_option`. No existing file was edited.

Reused, not re-proved: `CurrentMM.p1_fragility_sqrt_fold_asymptotics` (the fold statement whose three inputs are
proved here), `p1_kappaMinus`, `p1_kappaMinusDeriv`, `p1_kappaMinusSecondDeriv`, `p1_hasDerivAt_kappaMinus`,
`p1_hasDerivAt_kappaMinusDeriv`, `p1_fragilityDisc`, `p1_fragility_discriminant_pos_iff`,
`p1_fragility_kappaMinus_deriv_signs`, `p1_fragility_FDD_pos_all_K`, `p1_fragility_vieta_variance_bound`,
`p1_eq_stability_K`, `p1_eq_effective_stability_iff`.

## Paper statement (quoted, `Paper1_JEDC_online_supplement.tex`, Theorem `thm:fragility`)

> (ii) *Collapse near the threshold.* Under the non-degenerate quadratic fold condition
> $F_{DD}(D_{\mathrm{crit}}; \lambda_{\mathrm{crit}}) > 0$ on $F_-(D; \lambda) \equiv D - 1 + \lambda \kappa_-(D) S_M(D)$,
> which we assume, as $\lambda \uparrow \lambda_{\mathrm{crit}}$, $D(\lambda) - D_{\mathrm{crit}} \asymp \sqrt{\lambda_{\mathrm{crit}} - \lambda}$
> and effective depth $D/\kappa$ shrinks with square-root fold asymptotics.
>
> (iii) *Finite variance at the threshold.* At $\lambda = \lambda_{\mathrm{crit}}$ with
> $D_{\mathrm{crit}} > \max(D_{\min}, \max_i r_i)$ and $F_{DD} > 0$, conditional variance
> $V(\lambda_{\mathrm{crit}}) < 2\sigma_F^2 < \infty$, the effective closed-loop budget $S^*(\lambda_{\mathrm{crit}}) < 1$, and
> $\Var(H_t) < \infty$ remain strictly finite, while sensitivities $d\kappa/d\lambda$, $dV/d\lambda$, and
> $d\Var(H_t)/d\lambda$ diverge as $(\lambda_{\mathrm{crit}} - \lambda)^{-1/2} \to +\infty$ as $\lambda \uparrow \lambda_{\mathrm{crit}}$.

The claims register entry being closed: "that $F_{DD}>0$ gives those bounds (Taylor expansion at the fold)".

## Lean statements (verbatim)

The general fold theorem, for `F(D; λ) = D - 1 + λ g(D)` with any twice differentiable `g` (no sign assumption on
`g'`; the term `(λ_c - λ) g'(D)` in `F_D(D; λ) = F_D(D; λ_c) - (λ_c - λ) g'(D)` is absorbed by shrinking the
neighbourhood):

```lean
theorem taylor2_lagrange (φ φ' φ'' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Icc a b, HasDerivAt φ' (φ'' x) x) :
    ∃ ξ ∈ Ioo a b, φ b = φ a + φ' a * (b - a) + φ'' ξ / 2 * (b - a) ^ 2
```

```lean
theorem fold_quadratic_bounds (g g' g'' : ℝ → ℝ) (Dc lc ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hg : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g' (g'' x) x)
    (hg''c : ContinuousAt g'' Dc)
    (hgpos : 0 < g Dc)
    (hF : Dc - 1 + lc * g Dc = 0)
    (hFD : 1 + lc * g' Dc = 0)
    (hFDD : 0 < lc * g'' Dc) :
    ∃ δ m2 M2 gmin gmax : ℝ, 0 < δ ∧ δ ≤ ρ0 ∧ 0 < m2 ∧ m2 ≤ M2 ∧ 0 < gmin ∧ gmin ≤ gmax ∧
      ∀ D lam : ℝ, D - 1 + lam * g D = 0 → lam < lc → Dc < D → D < Dc + δ →
        m2 / 2 * (D - Dc) ^ 2 ≤ (lc - lam) * gmax ∧
        (lc - lam) * gmin ≤ M2 / 2 * (D - Dc) ^ 2 ∧
        gmin ≤ g D ∧ g D ≤ gmax ∧
        m2 / 2 * (D - Dc) ≤ 1 + lam * g' D ∧ 1 + lam * g' D ≤ M2 * (D - Dc)
```

```lean
theorem fold_sqrt_asymptotics (g g' g'' : ℝ → ℝ) (Dc lc ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hg : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g' (g'' x) x)
    (hg''c : ContinuousAt g'' Dc)
    (hgpos : 0 < g Dc)
    (hF : Dc - 1 + lc * g Dc = 0)
    (hFD : 1 + lc * g' Dc = 0)
    (hFDD : 0 < lc * g'' Dc) :
    ∃ δ c1 c2 c3 c6 : ℝ, 0 < δ ∧ δ ≤ ρ0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c6 ∧
      ∀ D lam : ℝ, D - 1 + lam * g D = 0 → lam < lc → Dc < D → D < Dc + δ →
        c1 * Real.sqrt (lc - lam) ≤ D - Dc ∧ D - Dc ≤ c2 * Real.sqrt (lc - lam) ∧
        0 < 1 + lam * g' D ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * g (Dfun μ) = 0) →
          c3 / Real.sqrt (lc - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (lc - lam)
```

```lean
theorem fold_branch_exists (g g' g'' : ℝ → ℝ) (Dc lc ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hg : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g' (g'' x) x)
    (hg''c : ContinuousAt g'' Dc)
    (hgpos : 0 < g Dc)
    (hF : Dc - 1 + lc * g Dc = 0)
    (hFD : 1 + lc * g' Dc = 0)
    (hFDD : 0 < lc * g'' Dc) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ0 ∧ ∀ D : ℝ, Dc < D → D < Dc + δ →
      0 < g D ∧ D - 1 + (1 - D) / g D * g D = 0 ∧ (1 - D) / g D < lc
```

```lean
theorem fold_example :
    ∃ δ c1 c2 c3 c6 : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c6 ∧
      ∀ D lam : ℝ, D - 1 + lam * (1 - D + D ^ 2) = 0 → lam < 1 → 0 < D → D < 0 + δ →
        c1 * Real.sqrt (1 - lam) ≤ D - 0 ∧ D - 0 ≤ c2 * Real.sqrt (1 - lam) ∧
        0 < 1 + lam * (-1 + 2 * D) ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * (1 - Dfun μ + Dfun μ ^ 2) = 0) →
          c3 / Real.sqrt (1 - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (1 - lam)
```

The paper's `g = κ_- · S_M` and the theorem:

```lean
noncomputable def fragG {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  p1_kappaMinus A sF sXi abar x * ∑ i, w i / (x - r i)
```

```lean
noncomputable def fragG' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  p1_kappaMinusDeriv A sF sXi abar x * ∑ i, w i / (x - r i) +
    p1_kappaMinus A sF sXi abar x * (-∑ i, w i / (x - r i) ^ 2)
```

```lean
noncomputable def fragG'' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  p1_kappaMinusSecondDeriv A sF sXi abar x * ∑ i, w i / (x - r i) +
    2 * p1_kappaMinusDeriv A sF sXi abar x * (-∑ i, w i / (x - r i) ^ 2) +
    p1_kappaMinus A sF sXi abar x * ∑ i, 2 * w i / (x - r i) ^ 3
```

```lean
theorem hasDerivAt_fragG {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    HasDerivAt (fragG A sF sXi abar w r) (fragG' A sF sXi abar w r x) x
```

```lean
theorem hasDerivAt_fragG' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    HasDerivAt (fragG' A sF sXi abar w r) (fragG'' A sF sXi abar w r x) x
```

```lean
theorem continuousAt_fragG'' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    ContinuousAt (fragG'' A sF sXi abar w r) x
```

```lean
theorem fold_of_local_max (g g' : ℝ → ℝ) (Dc : ℝ) (hg : HasDerivAt g (g' Dc) Dc) (hgpos : 0 < g Dc)
    (hmax : IsLocalMax (fun D => (1 - D) / g D) Dc) :
    Dc - 1 + (1 - Dc) / g Dc * g Dc = 0 ∧ 1 + (1 - Dc) / g Dc * g' Dc = 0
```

```lean
theorem fragility_fold_sqrt {K : ℕ} (hK : 0 < K) (A sF sXi abar Dc lc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar)
    (hw : ∀ i, 0 < w i) (hDr : ∀ i, r i < Dc) (hDmin : abar + 2 * A * sF * sXi < Dc) (hlc : 0 < lc)
    (hfold0 : Dc - 1 + lc * fragG A sF sXi abar w r Dc = 0)
    (hfold1 : 1 + lc * fragG' A sF sXi abar w r Dc = 0) :
    ∃ δ c1 c2 c3 c6 : ℝ, 0 < δ ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c6 ∧
      ∀ D lam : ℝ, D - 1 + lam * fragG A sF sXi abar w r D = 0 → lam < lc → Dc < D → D < Dc + δ →
        c1 * Real.sqrt (lc - lam) ≤ D - Dc ∧ D - Dc ≤ c2 * Real.sqrt (lc - lam) ∧
        0 < 1 + lam * fragG' A sF sXi abar w r D ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0) →
          c3 / Real.sqrt (lc - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (lc - lam)
```

```lean
theorem thm_S8_1_ii_iii {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1,
      (1 - D) / fragG A sF sXi abar w r D ≤ (1 - Dc) / fragG A sF sXi abar w r Dc) :
    let lc := (1 - Dc) / fragG A sF sXi abar w r Dc
    0 < lc ∧
    Dc - 1 + lc * fragG A sF sXi abar w r Dc = 0 ∧ 1 + lc * fragG' A sF sXi abar w r Dc = 0 ∧
    0 < lc * fragG'' A sF sXi abar w r Dc ∧
    sF ^ 2 + (p1_kappaMinus A sF sXi abar Dc / Dc) ^ 2 * sXi ^ 2 < 2 * sF ^ 2 ∧
    abar / Dc + p1_kappaMinus A sF sXi abar Dc / Dc *
      ∑ i, (Dc - abar) * (lc * w i / (Dc - r i)) / (1 - r i) < 1 ∧
    ∃ δ c1 c2 c3 c4 c5 e1 e2 c6 c7 c8 : ℝ, 0 < δ ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < c5 ∧
      0 < e1 ∧ 0 < e2 ∧ 0 < c6 ∧ 0 < c7 ∧ 0 < c8 ∧
      ∀ D lam : ℝ, D - 1 + lam * fragG A sF sXi abar w r D = 0 → lam < lc → Dc < D → D < Dc + δ →
        c1 * Real.sqrt (lc - lam) ≤ D - Dc ∧ D - Dc ≤ c2 * Real.sqrt (lc - lam) ∧
        e1 * Real.sqrt (lc - lam) ≤
          D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc ∧
        D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc ≤
          e2 * Real.sqrt (lc - lam) ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0) →
          c3 / Real.sqrt (lc - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (lc - lam) ∧
          HasDerivAt (fun μ => p1_kappaMinus A sF sXi abar (Dfun μ))
            (p1_kappaMinusDeriv A sF sXi abar D * D') lam ∧
          c4 / Real.sqrt (lc - lam) ≤ p1_kappaMinusDeriv A sF sXi abar D * D' ∧
          p1_kappaMinusDeriv A sF sXi abar D * D' ≤ c7 / Real.sqrt (lc - lam) ∧
          HasDerivAt (fun μ => sF ^ 2 + (p1_kappaMinus A sF sXi abar (Dfun μ) / Dfun μ) ^ 2 * sXi ^ 2)
            (2 * (p1_kappaMinus A sF sXi abar D / D) *
              ((p1_kappaMinusDeriv A sF sXi abar D * D' * D - p1_kappaMinus A sF sXi abar D * D') / D ^ 2) *
              sXi ^ 2) lam ∧
          c5 / Real.sqrt (lc - lam) ≤
            2 * (p1_kappaMinus A sF sXi abar D / D) *
              ((p1_kappaMinusDeriv A sF sXi abar D * D' * D - p1_kappaMinus A sF sXi abar D * D') / D ^ 2) *
              sXi ^ 2 ∧
          2 * (p1_kappaMinus A sF sXi abar D / D) *
              ((p1_kappaMinusDeriv A sF sXi abar D * D' * D - p1_kappaMinus A sF sXi abar D * D') / D ^ 2) *
              sXi ^ 2 ≤ c8 / Real.sqrt (lc - lam)
```

## How the Lean statement matches the paper

* `fold_quadratic_bounds` is exactly the missing step: from `F = 0`, `F_D = 0`, `F_DD > 0` at `(D_c, λ_c)` and
  `g(D_c) > 0` it produces `δ, m₂, M₂, g_min, g_max` such that every branch point in the neighbourhood satisfies
  `htaylor_lo`, `htaylor_hi`, `hFD_ub` (and `hFD_pos`, strengthened to `m₂/2·(D - D_c) ≤ F_D`) of
  `p1_fragility_sqrt_fold_asymptotics`. `fold_sqrt_asymptotics` then applies that theorem, so its conclusion holds
  with no Taylor hypothesis left.
* `thm_S8_1_ii_iii`: `sF`, `sXi` are the standard deviations `σ_F`, `σ_ξ`; `Dstar` is the paper's
  `D_* = max(D_min, max_i r_i)` (any number with `D_min ≤ Dstar`, `r_i ≤ Dstar`); `D_c` is a maximizer of
  `(1 - D)/(κ_-(D) S_M(D))` on `(D_*, 1)` and `λ_c` is the maximum, which is the paper's definition of
  `(D_crit, λ_crit)`. From that the theorem PROVES the fold equations (`fold_of_local_max`), `λ_c > 0`, and
  `F_DD(D_c; λ_c) > 0` (by `p1_fragility_FDD_pos_all_K`: the paper *assumes* the non-degeneracy; in Lean it is a
  conclusion). Then: `V(λ_crit) < 2σ_F²`; `S*(λ_crit) < 1`; `c₁√(λ_c-λ) ≤ D - D_c ≤ c₂√(λ_c-λ)`; the effective
  depth satisfies `e₁√(λ_c-λ) ≤ D/κ_-(D) - D_c/κ_-(D_c) ≤ e₂√(λ_c-λ)`; and for every differentiable local branch
  `D(·)` through the point, `-D'(λ)`, `dκ/dλ = κ_-'(D) D'(λ)` and `dV/dλ` are each between two positive multiples
  of `(λ_c-λ)^(-1/2)` (so they diverge to `+∞` at exactly that rate).
* `fold_branch_exists`: the branch is not empty — every `D` slightly above `D_c` is a branch point with
  `λ = (1-D)/g(D) < λ_c`. `fold_example` shows the hypotheses of the general theorem are satisfiable.

## Differences from the paper, and what remains open

1. **Existence of the interior maximizer `D_crit`** (part (i) of the theorem) is a hypothesis (`hDc`, `hmax`), not
   proved in this file. It is the definition of `D_crit`, and part (i) is outside this item.
2. **The branch as a function.** The asymptotics for `D - D_c` and the depth are for every branch *point*
   `(D, λ)`; the derivative statements are for every differentiable function `Dfun` that solves `F = 0` near `λ`.
   That such a function exists and is differentiable (implicit function theorem; its hypothesis `F_D > 0` IS proved
   here) is not constructed in Lean.
3. **`Var(H_t)`**: `Var(H_t) < ∞` and the divergence of `dVar(H_t)/dλ` are not stated in Lean (no stationary
   variance is defined in this file). `S*(λ_crit) < 1`, which is what the paper uses to get `Var(H_t) < ∞`, is proved.
4. The hypothesis `0 ≤ ā` is used; `ā < 1` and `Λ₀ > 0` are not needed for (ii)–(iii) given `D_c`.
5. The neighbourhood is one-sided, `D_c < D < D_c + δ`, which is the principal branch of the paper.

**Status: item 1 is closed for the stated claim** (the step from `F_DD > 0` to the quadratic bounds, in general and
for the paper's `F_-`), with points 1–3 above remaining on paper.
