# Revision 36 correspondence note (workstream W1: items 2a and 4)

Files: `PublicationRevision36.lean` (final statements) with helper modules `PublicationRevision36a.lean` …
`PublicationRevision36j.lean`, each with an `…Axioms.lean` audit file. Namespace `Paper1Revision36`.
Interface: `PublicationRevision35.lean` (`slitSet`, `ellipticDensity`, `hSlit`, `SlitAnnulusCert`), unchanged.

## 1. Item 2a: the conformal map of the slit disk onto an annulus

### Paper statement (Online Supplement, Section S18 `\label{sec:exactrate}`, proof of Lemma B)

> "$\Omega$ is doubly connected, so there is a conformal map $\Phi$ of $\Omega$ onto an annulus
> $\{R < |\zeta| < 1\}$ taking the unit circle to $|\zeta| = 1$ and the slit to $|\zeta| = R$; then
> $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$, and $\Phi$ extends analytically across the unit circle by reflection.
> Let $t = |\Phi(z)| = R^{1 - h(z)}$ …"

with $\Omega = \{|w| < 1\} \setminus [0, \bar r]$ and, later in the same proof, "distance at least $cn^{-2}$
from the slit" for the level curve $|\Phi| = Re^{1/n}$, and (proof of Lemma A) "$1 - h(w) \le C(1 - |w|)$".

### Lean statement (verbatim, `PublicationRevision36.lean`)

```lean
theorem slitAnnulusCert_exists (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    Nonempty (Paper1Revision35.SlitAnnulusCert b)
```

where `SlitAnnulusCert b` (Revision 35) packages the inverse map `Ψ = Φ⁻¹` with: `0 < Rin < R < 1 < Rout`;
`Ψ` holomorphic on `Rin < |ζ| < Rout`; `|Ψ ζ| < 1 ∧ Ψ ζ ∉ slitSet b` on `R < |ζ| < 1`; `|Ψ| = 1` on `|ζ| = 1`;
`Ψ ζ ∈ slitSet b` on `|ζ| = R`; `Ψ` injective with nonzero derivative on the open annulus;
`collar_c (1 - |ζ|) ≤ 1 - |Ψ ζ|` and `slit_c (|ζ| - R)² ≤ |Ψ ζ - w|` (`w` on the slit) on `R ≤ |ζ| ≤ 1`;
and a continuous `ζ₀ : (b, 1) → annulus` with `Ψ (ζ₀ z) = z` and `‖ζ₀ z‖ = R ^ (1 - hSlit b z)`.

### How the certificate is constructed (all in Lean, no assumptions)

For `ℓ > 0` let `L` be the lattice `4ℓℤ + 2πiℤ`, `℘` Mathlib's Weierstrass function for `L`,
`e₁ = ℘(2ℓ)`, `e₂ = ℘(πi)`, `e₃ = ℘(2ℓ + πi)`, `κ = -1/√((e₁-e₂)(e₁-e₃))`, and

    Ψ_ℓ(ζ) = κ (℘(log ζ − ℓ − πi) − e₁),   R = e^{−ℓ},   b_ℓ = κ (e₃ − e₁).

| Step | Lean | File |
| --- | --- | --- |
| `℘'' = 6℘² − g₂/2`; local uniqueness for `y'' = 6y² − c`; `(℘, ℘')` separates points of `ℂ/Λ`; `℘` has degree two; `e₁, e₂, e₃` distinct, `℘'² = 4∏(℘ − e_j)`; half-period formula | `deriv_derivWeierstrassP`, `ode_unique`, `sub_mem_lattice_of_eq`, `eq_or_neg_of_weierstrassP_eq`, `derivWeierstrassP_sq_factor`, `weierstrassP_add_hp₁`, `hpi_product` | 36c |
| conjugation symmetry of `℘`, `℘'`; `e₂ < e₃ < e₁` | `weierstrassP_conj`, `e_order` | 36d |
| `Ψ_ℓ` holomorphic on `e^{−2ℓ} < |ζ| < e^{ℓ}`; `|Ψ_ℓ| = 1` on the unit circle; inner circle onto `[0, b_ℓ]` | `Psi_differentiableOn`, `norm_Fmap_of_re_zero`, `Fmap_inner` | 36e |
| cubic ODE `F'² = (4/κ) F (F − 1/b)(F − b)`; `hSlit b_ℓ (Ψ_ℓ(e^s)) = 1 + s/ℓ` for `−ℓ < s < 0` | `Frd_sq`, `hSlit_Fr` | 36f |
| injectivity, slit avoidance, `Ψ' ≠ 0`, `ζ₀` fields | `Psi_injOn`, `Psi_notMem_slit`, `Psi_deriv_ne`, `zeta0_*` | 36g |
| modulus identity `N(b_ℓ)/D(b_ℓ) = 2ℓ/π`, injectivity of `N/D`, hence every `b ∈ (0,1)` is some `b_ℓ` | `ratio_eq`, `ratio_injOn`, `exists_ell` | 36h |
| Joukowski coordinate `W` with `4FW = b(W+1)²`, `|W| > 1` | `exists_jouk` | 36i |
| slit-distance bound | `Psi_slit_dist` | 36j |
| `|Ψ| ≤ |ζ|^κ` (two-circle bound), collar | `norm_le_rpow_kappa`, `norm_lt_rpow_kappa`, `collar_rpow` | 36b |

### Differences from the paper

1. The paper asserts existence of `Φ : Ω → annulus` from double connectivity (uniformization). Lean constructs
   the inverse `Ψ = Φ⁻¹ : annulus → Ω` explicitly and proves it is injective into `Ω`. **Surjectivity of `Ψ`
   onto `Ω` is not a field of `SlitAnnulusCert` and is not proved.** What is proved instead is what the
   downstream arguments use: injectivity, the boundary behaviour, and that every real `z ∈ (b, 1)` has a
   preimage (`ζ₀_maps`).
2. The paper's identity `h(w) = log(|Φ(w)|/R)/log(1/R)` is stated for all `w ∈ Ω` with `h` the harmonic
   measure. Lean proves it only for real `w = z ∈ (b, 1)` and with `h` *defined* by the elliptic-integral
   formula (`hSlit`): `‖ζ₀ z‖ = R^(1 − hSlit b z)`. Harmonic measure is not defined in Lean.
3. The paper says `Φ` "extends analytically across the unit circle by reflection". In Lean, `Ψ` is holomorphic
   on the explicit larger annulus `e^{−2ℓ} < |ζ| < e^{ℓ}` (both circles), by the formula rather than reflection.
4. The collar and slit-distance constants are explicit: `collar_c = min(κ, 1)` with `κ = log b / log R`, and
   `slit_c = b μ²/8` with `μ = log M / ℓ`, `M = min_{|ζ|=1} |W|`.
5. `R` in Lean is `e^{−ℓ}` with `ℓ = π N(b)/(2 D(b))`,
   `N(b) = ∫₀^{π/2} (b² cos²φ + sin²φ)^{−1/2} dφ`, `D(b) = ∫₀^{π/2} (1 − b² sin²φ)^{−1/2} dφ`.
   The paper does not give `R`.

## 2. Item 4: the elliptic formula and the properties of `h`

### Paper statement (S18, "Elliptic-integral formula")

> "Set $b=\bar r$, $a=b/(1+\sqrt{1-b^2})$, $w=(z-a)/(1-az)$, $A=a+a^{-1}$, and $x=w+w^{-1}$. For $b<z<1$,
> $h(z)=\int_x^A[(t^2-4)(A^2-t^2)]^{-1/2}dt \big/ \int_2^A[(t^2-4)(A^2-t^2)]^{-1/2}dt$. … Since $x$ decreases
> strictly with $z$, $h$ increases strictly."

and (after Lemma B)

> "the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus,
> for $z \in (\bar r, 1)$."

with `γ(z) = log(z/b)/log(1/b)`.

### Lean statements (verbatim)

```lean
-- PublicationRevision36a.lean
theorem hSlit_continuousOn (hb : 0 < b) (hb1 : b < 1) : ContinuousOn (hSlit b) (Ioo b 1)
theorem hSlit_strictMonoOn (hb : 0 < b) (hb1 : b < 1) : StrictMonoOn (hSlit b) (Ioo b 1)
theorem hSlit_mem_Ioo (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) : hSlit b z ∈ Ioo 0 1
-- PublicationRevision36.lean
theorem hSlit_gt_gamma {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < hSlit b z
-- PublicationRevision36b.lean (the same inequality from any certificate)
theorem hSlit_gt_gamma_of_cert {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b)
    {z : ℝ} (hz : z ∈ Ioo b 1) : Real.log (z / b) / Real.log (1 / b) < hSlit b z
-- PublicationRevision36f.lean (identification of the formula with the annular coordinate)
theorem hSlit_Fr {s : ℝ} (hs : s ∈ Ioo (-ℓ) 0) : hSlit (bOf hℓ) (Fr hℓ s) = 1 + s / ℓ
```

### Differences from the paper

1. `hSlit` *is* the elliptic formula (Revision 35 definition), so "the formula holds" is not a separate Lean
   theorem. What Lean proves is that the formula equals the annular coordinate of the explicit conformal map:
   `hSlit b (Ψ(e^s)) = 1 + s/ℓ = log(e^s/R)/log(1/R)`. The paper's sentence that this coordinate is the
   harmonic measure of the unit circle in `Ω` is **not** formalized (no harmonic measure in Lean).
2. The paper's Schwarz–Christoffel justification of the formula is replaced by a direct argument: the cubic
   ODE for `Ψ` along the real axis, the algebraic identity
   `x'(z)²/((x²−4)(A²−x²)) = b/(4z(z−b)(1/b−z))`, and the mean value theorem.
3. `h > γ` is proved in Lean by the Phragmén–Lindelöf principle applied to `Ψ(e^u) e^{−κu}` on the strip,
   not by the maximum principle for harmonic functions; the statement is the paper's.
4. Continuity of `h` and `0 < h < 1` are implicit in the paper; Lean states them.
5. All statements are for real `z ∈ (b, 1)`, as in the paper's formula.

## 3. Numerical validation (Step 1)

`ceiling_suite/p1_theory/slit_certificate_check.py` (results in `slit_certificate_check_results.json`,
log in `slit_certificate_check.log`) checks, for `b ∈ {0.1, 0.3, 0.5, 0.8, 0.95}`, the product formula for `Ψ`,
its `℘` representation, the cubic ODE, `ℓ = πK(b')/(2K(b))`, all certificate fields on grids, and
`|ζ₀(z)| = R^(1−hSlit b z)` (max error `3 × 10⁻¹²`, limited by quadrature).

## 4. What remains open

Nothing in items 2a and 4 as scoped by the Revision 35 interface. Not formalized, and not claimed:
surjectivity of `Ψ` onto the slit disk; the definition of harmonic measure and the identification of `h` with
it; the identity `h(w) = log(|Φ(w)|/R)/log(1/R)` for non-real `w`.
