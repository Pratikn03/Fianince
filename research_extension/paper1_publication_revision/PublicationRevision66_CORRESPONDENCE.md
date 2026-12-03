# PublicationRevision66.lean: correspondence note

Subject: Online Supplement, Theorem S8.1 (`thm:fragility`), existence in part (i) and of the branch. Namespace
`Paper1Revision66`. The file imports `PublicationRevision55a` and `PublicationRevision59`.

## Paper statement (quoted)

Online Supplement, Theorem S8.1 (`Paper1_JEDC_online_supplement.tex`):

> (i) There exists a finite threshold $\lambda_{\mathrm{crit}}\in(0,[\kappa_-S_M(1)]^{-1})$ such that a stable linear
> equilibrium $(\kappa(\lambda),D(\lambda),V(\lambda))$ exists on the principal branch for
> $\lambda<\lambda_{\mathrm{crit}}$, whereas for $\lambda>\lambda_{\mathrm{crit}}$ no real equilibrium exists on
> $(\max(D_{\min},\max_ir_i),1]$ at fixed $A$.

Revision 55a proves parts (ii)-(iii) for a given maximizer $D_{\mathrm{crit}}$ of
$\Psi(D)=(1-D)/(\kappa_-(D)S_M(D))$ and a given differentiable branch. The registers listed "the existence claims of
(i), of an interior maximizer and of the branch (implicit function theorem)" as proved on paper only.

## Lean statements (verbatim)

```lean
noncomputable def fragPsi {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  (1 - x) / fragG A sF sXi abar w r x

theorem continuous_kappaMinus (A sF sXi abar : ℝ) : Continuous (p1_kappaMinus A sF sXi abar)

theorem fragDisc_factor (A sF sXi abar x : ℝ) :
    p1_fragilityDisc A sF sXi abar x =
      (x - abar - 2 * A * sF * sXi) * (x - abar + 2 * A * sF * sXi)

theorem kappaMinus_pos_of_le (A sF sXi abar x : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hab0 : 0 ≤ abar) (hx : abar + 2 * A * sF * sXi ≤ x) : 0 < p1_kappaMinus A sF sXi abar x

theorem kappaMinus_antitoneOn (A sF sXi abar : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hab0 : 0 ≤ abar) :
    AntitoneOn (p1_kappaMinus A sF sXi abar) (Icc (abar + 2 * A * sF * sXi) 1)

theorem SM_pos {K : ℕ} (hK : 0 < K) (w r : Fin K → ℝ) (x : ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i, r i < x) :
    0 < ∑ i, w i / (x - r i)

theorem SM_antitone {K : ℕ} (w r : Fin K → ℝ) (x y : ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i, r i < x)
    (hxy : x ≤ y) : ∑ i, w i / (y - r i) ≤ ∑ i, w i / (x - r i)

theorem fragG_pos_of_le {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi ≤ x) : 0 < fragG A sF sXi abar w r x

theorem continuousAt_fragG {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, r i < x) :
    ContinuousAt (fragG A sF sXi abar w r) x

theorem continuousAt_fragPsi {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi ≤ x) :
    ContinuousAt (fragPsi A sF sXi abar w r) x

theorem fragPsi_one {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) : fragPsi A sF sXi abar w r 1 = 0

theorem fragPsi_pos {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi ≤ x) (hx1 : x < 1) :
    0 < fragPsi A sF sXi abar w r x

theorem fragPsi_increases_at_Dmin {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDmin1 : abar + 2 * A * sF * sXi < 1) (hr : ∀ i, r i < abar + 2 * A * sF * sXi) :
    ∃ D1, abar + 2 * A * sF * sXi < D1 ∧ D1 < 1 ∧
      fragPsi A sF sXi abar w r (abar + 2 * A * sF * sXi) < fragPsi A sF sXi abar w r D1

theorem fragPsi_maximizer {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDmin1 : abar + 2 * A * sF * sXi < 1) (hr1 : ∀ i, r i < 1)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDstar3 : Dstar = abar + 2 * A * sF * sXi ∨ ∃ j, Dstar = r j) :
    ∃ Dc ∈ Ioo Dstar 1, ∀ D ∈ Ioo Dstar 1,
      fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc

theorem lambda_crit_bounds {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Ioo Dstar 1) :
    0 < fragPsi A sF sXi abar w r Dc ∧
    fragPsi A sF sXi abar w r Dc <
      1 / (p1_kappaMinus A sF sXi abar 1 * ∑ i, w i / (1 - r i))

theorem equilibrium_exists_below {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Ioo Dstar 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < fragPsi A sF sXi abar w r Dc) :
    ∃ D ∈ Ioc Dc 1,
      D - 1 + lam * fragG A sF sXi abar w r D = 0 ∧
      0 < p1_kappaMinus A sF sXi abar D ∧
      D = 1 - p1_kappaMinus A sF sXi abar D * ∑ i, lam * w i / (D - r i) ∧
      p1_kappaMinus A sF sXi abar D * (D - abar) =
        A * (sF ^ 2 + p1_kappaMinus A sF sXi abar D ^ 2 * sXi ^ 2 / D ^ 2) * D ∧
      ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧
        Paper1Revision59.inventoryTransC (p1_kappaMinus A sF sXi abar D) D abar (fun i => lam * w i) r z =
          ζ • z) → ‖ζ‖ < 1

theorem no_equilibrium_above {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc)
    (lam : ℝ) (hlam : fragPsi A sF sXi abar w r Dc < lam) (D κ V : ℝ) (hD : D ∈ Ioc Dstar 1)
    (h1 : D = 1 - κ * ∑ i, lam * w i / (D - r i)) (h2 : κ * (D - abar) = A * V * D)
    (h3 : V = sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2) : False

theorem thm_S8_1_i {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hDmin1 : abar + 2 * A * sF * sXi < 1)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDstar3 : Dstar = abar + 2 * A * sF * sXi ∨ ∃ j, Dstar = r j) :
    ∃ Dc ∈ Ioo Dstar 1,
      (∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc) ∧
      0 < fragPsi A sF sXi abar w r Dc ∧
      fragPsi A sF sXi abar w r Dc < 1 / (p1_kappaMinus A sF sXi abar 1 * ∑ i, w i / (1 - r i)) ∧
      (∀ lam, 0 ≤ lam → lam < fragPsi A sF sXi abar w r Dc →
        ∃ D ∈ Ioc Dc 1,
          D - 1 + lam * fragG A sF sXi abar w r D = 0 ∧
          0 < p1_kappaMinus A sF sXi abar D ∧
          D = 1 - p1_kappaMinus A sF sXi abar D * ∑ i, lam * w i / (D - r i) ∧
          p1_kappaMinus A sF sXi abar D * (D - abar) =
            A * (sF ^ 2 + p1_kappaMinus A sF sXi abar D ^ 2 * sXi ^ 2 / D ^ 2) * D ∧
          ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧
            Paper1Revision59.inventoryTransC (p1_kappaMinus A sF sXi abar D) D abar (fun i => lam * w i) r z =
              ζ • z) → ‖ζ‖ < 1) ∧
      (∀ lam, fragPsi A sF sXi abar w r Dc < lam → ∀ D κ V : ℝ, D ∈ Ioc Dstar 1 →
        D = 1 - κ * ∑ i, lam * w i / (D - r i) → κ * (D - abar) = A * V * D →
        V = sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2 → False)

theorem branch_exists_of_FD_ne_zero {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (D : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDr : ∀ i, r i < D) (hDmin : abar + 2 * A * sF * sXi < D)
    (hFD : 1 + fragPsi A sF sXi abar w r D * fragG' A sF sXi abar w r D ≠ 0) :
    ∃ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun (fragPsi A sF sXi abar w r D) = D ∧
      HasDerivAt Dfun D' (fragPsi A sF sXi abar w r D) ∧
      ∀ᶠ μ in 𝓝 (fragPsi A sF sXi abar w r D), Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0

theorem thm_S8_1_branch {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, Dc < D → D < Dc + δ →
      fragPsi A sF sXi abar w r D < fragPsi A sF sXi abar w r Dc ∧
      D - 1 + fragPsi A sF sXi abar w r D * fragG A sF sXi abar w r D = 0 ∧
      ∃ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun (fragPsi A sF sXi abar w r D) = D ∧
        HasDerivAt Dfun D' (fragPsi A sF sXi abar w r D) ∧
        ∀ᶠ μ in 𝓝 (fragPsi A sF sXi abar w r D), Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0

theorem thm_S8_1_branch_asymptotics {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc) :
    ∃ δ c1 c2 c3 c4 c5 c6 c7 c8 : ℝ, 0 < δ ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < c5 ∧ 0 < c6 ∧
      0 < c7 ∧ 0 < c8 ∧
      ∀ D : ℝ, Dc < D → D < Dc + δ →
        fragPsi A sF sXi abar w r D < fragPsi A sF sXi abar w r Dc ∧
        c1 * Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ D - Dc ∧
        D - Dc ≤ c2 * Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ∧
        ∃ (Dfun : ℝ → ℝ) (D' κ' V' : ℝ), Dfun (fragPsi A sF sXi abar w r D) = D ∧
          HasDerivAt Dfun D' (fragPsi A sF sXi abar w r D) ∧
          (∀ᶠ μ in 𝓝 (fragPsi A sF sXi abar w r D),
            Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0) ∧
          HasDerivAt (fun μ => p1_kappaMinus A sF sXi abar (Dfun μ)) κ' (fragPsi A sF sXi abar w r D) ∧
          HasDerivAt (fun μ => sF ^ 2 + (p1_kappaMinus A sF sXi abar (Dfun μ) / Dfun μ) ^ 2 * sXi ^ 2) V'
            (fragPsi A sF sXi abar w r D) ∧
          c3 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ -D' ∧
          -D' ≤ c6 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ∧
          c4 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ κ' ∧
          κ' ≤ c7 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ∧
          c5 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ V' ∧
          V' ≤ c8 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D)

theorem fold_sensitivity_of_deriv_ne_zero (v v' : ℝ → ℝ) (Dc : ℝ) (hv'c : ContinuousAt v' Dc)
    (hv'0 : v' Dc ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, |D - Dc| < δ → HasDerivAt v (v' D) D →
      ∀ (Dfun : ℝ → ℝ) (D' lam s c3 c6 : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
        0 ≤ c3 → 0 < s → c3 / s ≤ -D' → -D' ≤ c6 / s →
        HasDerivAt (fun μ => v (Dfun μ)) (v' D * D') lam ∧
        |v' Dc| / 2 * (c3 / s) ≤ |v' D * D'| ∧ |v' D * D'| ≤ 3 * |v' Dc| / 2 * (c6 / s)
```

`fragG`, `fragG'`, `fragG''`, `thm_S8_1_ii_iii`, `fragility_fold_sqrt` and `fold_branch_exists` are those of
Revision 55a; `p1_kappaMinus` and its derivatives those of the main project; `inventoryTransC` that of Revision 59.

## Correspondence

| Paper | Lean |
|---|---|
| $D_{\min}=\bar a+2A\sigma_F\sigma_\xi$; $\Lambda_0>0$ | `abar + 2 * A * sF * sXi`; `hDmin1 : abar + 2 * A * sF * sXi < 1` (the same condition, by `p1_fragility_discriminant_pos_iff` at `D = 1`) |
| $D_*=\max(D_{\min},\max_ir_i)$ | `Dstar` with `hDstar1`, `hDstar2`, `hDstar3` |
| $F_-(D;\lambda)=D-1+\lambda\kappa_-(D)S_M(D)$ | `D - 1 + lam * fragG A sF sXi abar w r D` |
| $\lambda_{\mathrm{crit}}=\sup_{D\in(D_*,1)}(1-D)/[\kappa_-(D)S_M(D)]$, attained at an interior $D_{\mathrm{crit}}$ | `fragPsi_maximizer`; `λ_crit = fragPsi A sF sXi abar w r Dc` |
| the system of Theorem 5.1 with feedback scaled by $\lambda$ | `D = 1 - κ * ∑ i, lam * w i / (D - r i)`, `κ * (D - abar) = A * V * D`, `V = sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2` |
| stable | every eigenvalue of `inventoryTransC κ D abar (fun i => lam * w i) r` has modulus below one |
| the branch $D(\lambda)$ | `Dfun` with `HasDerivAt Dfun D' lam` and `F_-(Dfun μ; μ) = 0` for `μ` near `lam` |

## What is established

* `fragPsi_maximizer`: $\Psi$ has a maximizer over $(D_*,1)$ inside the open interval.
* `lambda_crit_bounds`: $0<\lambda_{\mathrm{crit}}<1/(\kappa_-(1)S_M(1))$.
* `equilibrium_exists_below`: for $0\le\lambda<\lambda_{\mathrm{crit}}$ there is $D\in(D_{\mathrm{crit}},1]$ with
  $F_-(D;\lambda)=0$; $(\kappa_-(D),D,V)$ solves the system, and the dynamics are Schur stable.
* `no_equilibrium_above`: for $\lambda>\lambda_{\mathrm{crit}}$ no real $(\kappa,D,V)$ with $D\in(D_*,1]$ solves the
  system, on either root.
* `thm_S8_1_i`: the four statements together, with no maximizer assumed.
* `branch_exists_of_FD_ne_zero`, `thm_S8_1_branch`: every $D$ slightly above $D_{\mathrm{crit}}$ lies on a
  differentiable branch through $\lambda=\Psi(D)<\lambda_{\mathrm{crit}}$.
* `thm_S8_1_branch_asymptotics`: along these branches $D-D_{\mathrm{crit}}$ is of order
  $\sqrt{\lambda_{\mathrm{crit}}-\lambda}$, and $-dD/d\lambda$, $d\kappa/d\lambda$, $dV/d\lambda$ are of order
  $(\lambda_{\mathrm{crit}}-\lambda)^{-1/2}$. No branch is assumed.
* `fold_sensitivity_of_deriv_ne_zero`: any function $v$ of $D$ whose derivative is continuous and nonzero at
  $D_{\mathrm{crit}}$ has $|dv/d\lambda|$ of that order along the branch. This is the conditional statement about
  $\mathrm{Var}(H_t)$ in part (iii) as revised on 3 December 2026.

## Proof

The maximizer. If $D_*$ is a rate, $S_M\to\infty$ at $D_*$ and $\kappa_-\ge\kappa_-(1)>0$, so $\Psi\to0$ there;
$\Psi(1)=0$; a maximum over a compact subinterval is a maximum over $(D_*,1)$. If $D_*=D_{\min}$ exceeds every
rate, $\Psi$ is continuous on $[D_{\min},1]$, and at $D_{\min}+h$ with $h=ct^2/2$, $c=2A\sigma_F\sigma_\xi$, the
square root in $\kappa_-$ is at least $ct$, which gives $\Psi(D_{\min}+h)>\Psi(D_{\min})$ for an explicit small
$t$ (`fragPsi_increases_at_Dmin`); so the maximum over $[D_{\min},1]$ is interior.

Existence below the threshold: the intermediate value theorem for $\Psi$ on $[D_{\mathrm{crit}},1]$. Stability:
Revision 59. Above the threshold: the quadratic for $\kappa$ forces $\kappa\ge\kappa_-(D)$, so
$1-D=\lambda\kappa S_M(D)\ge\lambda\kappa_-(D)S_M(D)>1-D$.

The branch: $\Psi$ is continuously differentiable with $\Psi'(D)=-(1+\Psi(D)g'(D))/g(D)$, nonzero where
$F_D\ne0$; the inverse function theorem gives a differentiable local inverse.

## Hypotheses and scope

$A,\sigma_F,\sigma_\xi>0$, $\bar a\ge0$, $D_{\min}<1$, positive weights, at least one group, rates in $[0,1)$.
`equilibrium_exists_below` gives existence, not uniqueness, of the equilibrium at each $\lambda$. The branch and the
asymptotics are local: for $D$ within $\delta$ of $D_{\mathrm{crit}}$.

## What is not formalized

Nothing in part (i) or in the existence of the branch is left on paper.

## Axioms

`PublicationRevision66Axioms.lean` prints the axioms of all 21 theorems of the file. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and compiles with warnings as errors.
