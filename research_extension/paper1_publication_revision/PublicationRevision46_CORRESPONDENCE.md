# Revision 46 correspondence note: surjectivity of the slit map and `h` = harmonic measure

Files (namespace `Paper1Revision46`), each with an `…Axioms.lean` audit file:

| File | Content |
| --- | --- |
| `PublicationRevision46a.lean` | slit disk `Ω`; `Ω` is preconnected; **any** certificate map is onto `Ω` (Goal A); the inverse `Φ = Ψ⁻¹` is holomorphic with `Φ' ≠ 0`, bijective `Ω → annulus`, with boundary limits of `|Φ|`; the explicit Weierstrass map of Revision 36 is onto; unconditional conformal map `Φ` for every `0 < b < 1` |
| `PublicationRevision46b.lean` | maximum principle for harmonic functions on bounded open subsets of `ℂ` (not in the pinned Mathlib), uniqueness for the Dirichlet problem |
| `PublicationRevision46.lean` | definition of the harmonic measure of the unit circle in `Ω` (Dirichlet problem); existence, uniqueness; `h(w) = log(|Φ(w)|/R)/log(1/R)` on all of `Ω`; `h = hSlit` on `(b, 1)` (Goal B); `h > γ`; `1 − h(w) ≤ K(1 − |w|)` |

Imports: Revision 35 (interface `slitSet`, `hSlit`, `SlitAnnulusCert`, `annular_coordinate_eq_hSlit`) and Revision 36
(`slitAnnulusCert_exists`, `certOfEll`, `Psi`, `hSlit_gt_gamma`). No existing file was edited.

Axiom audit: all 59 declarations (38 in 46a, 3 in 46b, 18 in 46) print
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque`, or `set_option` in the three files.

## 1. Paper statements (Online Supplement, Section S18, `\label{sec:exactrate}`)

Opening paragraph:

> "Throughout, $\Omega = \{|w| < 1\} \setminus [0, \bar r]$, $h$ is the harmonic measure of the unit circle in
> $\Omega$, …"

Proof of Lemma B:

> "$\Omega$ is doubly connected, so there is a conformal map $\Phi$ of $\Omega$ onto an annulus
> $\{R < |\zeta| < 1\}$ taking the unit circle to $|\zeta| = 1$ and the slit to $|\zeta| = R$; then
> $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$, and $\Phi$ extends analytically across the unit circle by reflection.
> Lean constructs $\Psi = \Phi^{-1}$ explicitly and proves injectivity and the boundary correspondence;
> surjectivity, and the identity for non-real $w$, are proved on paper only."

Elliptic-integral formula paragraph:

> "For $b<z<1$, $h(z)=\int_x^A[(t^2-4)(A^2-t^2)]^{-1/2}dt \big/ \int_2^A[(t^2-4)(A^2-t^2)]^{-1/2}dt$. … Lean takes
> $h$ to be this expression and proves it continuous, strictly increasing, in $(0,1)$, larger than $\gamma$, and
> equal to the annular coordinate of an explicit conformal map; its identification with the harmonic measure is
> proved on paper only."

Proof of Lemma A:

> "The function $h$ equals $1$ on the unit circle and extends harmonically across it by reflection, so
> $1 - h(w) \le C(1 - |w|)$ for $|w| \ge (1 + z)/2$; …"

After Lemma B:

> "… the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus,
> for $z \in (\bar r, 1)$."

## 2. Goal A: the map is onto

### Lean statements (verbatim)

```lean
def slitDisk (b : ℝ) : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ w ∉ slitSet b}

theorem isPreconnected_slitDisk {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : IsPreconnected (slitDisk b)

theorem slit_map_surjective (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    SurjOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} (slitDisk b)

theorem slit_map_bijOn (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    BijOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} (slitDisk b)

theorem Psi_surjOn {ℓ : ℝ} (hℓ : 0 < ℓ) :
    SurjOn (Paper1Revision36.Psi hℓ) {ζ : ℂ | Paper1Revision36.Rad ℓ < ‖ζ‖ ∧ ‖ζ‖ < 1}
      (slitDisk (Paper1Revision36.bOf hℓ))

noncomputable def invMap (C : SlitAnnulusCert b) : ℂ → ℂ :=
  Function.invFunOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1}

theorem invMap_differentiableOn (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    DifferentiableOn ℂ (invMap C) (slitDisk b)
theorem invMap_deriv_ne (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) : deriv (invMap C) w ≠ 0
theorem invMap_bijOn (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    BijOn (invMap C) (slitDisk b) {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1}
theorem tendsto_norm_invMap_outer (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) : Tendsto (fun w => ‖invMap C w‖) (𝓝[slitDisk b] ξ) (𝓝 1)
theorem tendsto_norm_invMap_slit (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {ξ : ℂ}
    (hξ : ξ ∈ slitSet b) : Tendsto (fun w => ‖invMap C w‖) (𝓝[slitDisk b] ξ) (𝓝 C.R)

theorem exists_conformal_slit_annulus (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ Φ : ℂ → ℂ,
      BijOn Φ (slitDisk b) {ζ : ℂ | R < ‖ζ‖ ∧ ‖ζ‖ < 1} ∧
      DifferentiableOn ℂ Φ (slitDisk b) ∧ (∀ w ∈ slitDisk b, deriv Φ w ≠ 0) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 1)) ∧
      (∀ ξ ∈ slitSet b, Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 R)) ∧
      (∀ z ∈ Ioo b 1, ‖Φ z‖ = R ^ (1 - hSlit b z))
```

### Proof outline (as formalized)

* `Ω = ` (upper half disk) ∪ (left part `Re w < 0`) ∪ (lower half disk) ∪ (right part `Re w > b`), four convex sets
  chained by common points, so `Ω` is preconnected (`slitDisk_eq_union`, `isPreconnected_slitDisk`).
* Open mapping: at each `ζ` of the open annulus `Ψ` has strict derivative `Ψ'(ζ) ≠ 0`
  (`C.holo` on the larger annulus ⇒ analytic), so `map Ψ (𝓝 ζ) = 𝓝 (Ψ ζ)` and `Ψ(annulus)` is open.
* Relative closedness: `Ψ(closed annulus)` is compact hence closed, so `closure Ψ(annulus) ⊆ Ψ(closed annulus)`;
  a point of `Ω` there is not the image of `|ζ| = 1` (`C.outer`: image on the unit circle) nor of `|ζ| = R`
  (`C.inner`: image in the slit), so it is in `Ψ(annulus)`.
* `IsPreconnected.subset_of_closure_inter_subset` gives `Ω ⊆ Ψ(annulus)`.
* Inverse: `Φ := invFunOn Ψ annulus`; `Φ ∘ Ψ = id` on the annulus by injectivity, so by the 1-D inverse function
  theorem (`HasStrictDerivAt.to_local_left_inverse`) `Φ` has strict derivative `Ψ'(Φ w)⁻¹` at each `w ∈ Ω`.
* Boundary limits: the collar field gives `1 − |Φ w| ≤ (1 − |w|)/collar_c`; the slit-distance field gives
  `|Φ w| − R ≤ √(|w − ξ|/slit_c)` for `ξ` on the slit; squeeze.

Uses only the certificate fields `holo`, `maps_in`, `outer`, `inner`, `inj`, `deriv_ne`, `collar`, `slit_dist`, `ζ₀_*`.
Surjectivity itself does not use `inj`, `collar` or `slit_dist`.

### Differences from the paper

1. The paper obtains `Φ` from double connectivity (uniformization). Lean obtains `Φ` as the inverse of the
   explicit `Ψ` (Revision 36) and proves `Φ` is a holomorphic bijection `Ω → {R < |ζ| < 1}` with `Φ' ≠ 0`.
2. "Taking the unit circle to `|ζ| = 1` and the slit to `|ζ| = R`" is formalized as limits of `|Φ(w)|` as `w`
   tends to boundary points within `Ω`; no continuous extension of `Φ` itself to `∂Ω` is stated (Φ has no
   continuous extension to the slit: the two sides of the slit go to different points of `|ζ| = R`).
3. "`Φ` extends analytically across the unit circle by reflection" is not formalized for `Φ`; `Ψ` is holomorphic on
   the larger annulus `Rin < |ζ| < Rout` (Revision 36), which is what the downstream arguments use.
4. All statements assume `0 < b < 1` (the paper's `0 < r̄ < 1`).

## 3. Goal B: `h` is the harmonic measure

### Definition (verbatim)

```lean
structure IsSlitHarmonicMeasure (b : ℝ) (ω : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd ω (slitDisk b)
  bounded : ∃ M : ℝ, ∀ w ∈ slitDisk b, |ω w| ≤ M
  tendsto_outer : ∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 1)
  tendsto_slit : ∀ ξ ∈ slitSet b, Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 0)

noncomputable def slitHarmonicMeasure (b : ℝ) : ℂ → ℝ :=
  Classical.epsilon (IsSlitHarmonicMeasure b)
```

`HarmonicOnNhd` is Mathlib's `InnerProductSpace.HarmonicOnNhd` (C² with vanishing Laplacian near each point).
The definition is satisfiable (`slitHarmonicMeasure_existsUnique`), and it does not mention `hSlit` or any
certificate, so the identification below is not built into it.

### Lean statements (verbatim)

```lean
-- uniqueness (maximum principle, Revision 46b); valid for every real b
theorem IsSlitHarmonicMeasure.eqOn {b : ℝ} {ω₁ ω₂ : ℂ → ℝ} (h₁ : IsSlitHarmonicMeasure b ω₁)
    (h₂ : IsSlitHarmonicMeasure b ω₂) : EqOn ω₁ ω₂ (slitDisk b)

-- existence from ANY certificate
noncomputable def annularCoord (C : SlitAnnulusCert b) (w : ℂ) : ℝ :=
  (Real.log ‖invMap C w‖ - Real.log C.R) / (Real.log 1 - Real.log C.R)
theorem annularCoord_isSlitHarmonicMeasure (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    IsSlitHarmonicMeasure b (annularCoord C)

theorem slitHarmonicMeasure_existsUnique {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ ω : ℂ → ℝ, IsSlitHarmonicMeasure b ω ∧
      ∀ ω' : ℂ → ℝ, IsSlitHarmonicMeasure b ω' → EqOn ω' ω (slitDisk b)

-- the paper's identity on all of Ω (non-real w included), for any certificate
theorem isSlitHarmonicMeasure_eq_log (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b)
    {ω : ℂ → ℝ} (hω : IsSlitHarmonicMeasure b ω) {w : ℂ} (hw : w ∈ slitDisk b) :
    ω w = Real.log (‖invMap C w‖ / C.R) / Real.log (1 / C.R)

-- the elliptic formula computes the harmonic measure
theorem isSlitHarmonicMeasure_eq_hSlit {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {ω : ℂ → ℝ}
    (hω : IsSlitHarmonicMeasure b ω) {z : ℝ} (hz : z ∈ Ioo b 1) : ω z = hSlit b z
theorem slitHarmonicMeasure_eq_hSlit {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    slitHarmonicMeasure b z = hSlit b z

theorem slitHarmonicMeasure_eq_log_conformal {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ Φ : ℂ → ℂ,
      BijOn Φ (slitDisk b) {ζ : ℂ | R < ‖ζ‖ ∧ ‖ζ‖ < 1} ∧
      DifferentiableOn ℂ Φ (slitDisk b) ∧ (∀ w ∈ slitDisk b, deriv Φ w ≠ 0) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 1)) ∧
      (∀ ξ ∈ slitSet b, Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 R)) ∧
      ∀ w ∈ slitDisk b, slitHarmonicMeasure b w = Real.log (‖Φ w‖ / R) / Real.log (1 / R)

-- consequences for the harmonic measure itself
theorem slitHarmonicMeasure_mem_Ioo {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {w : ℂ} (hw : w ∈ slitDisk b) :
    slitHarmonicMeasure b w ∈ Ioo 0 1
theorem slitHarmonicMeasure_gt_gamma {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < slitHarmonicMeasure b z
theorem slitHarmonicMeasure_one_sub_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ w ∈ slitDisk b, 1 - slitHarmonicMeasure b w ≤ K * (1 - ‖w‖)
```

Maximum principle (Revision 46b, general, verbatim):

```lean
theorem harmonic_le_zero_of_tendsto {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : ℂ → ℝ} (hv : HarmonicOnNhd v U)
    (hbd : ∀ q ∈ closure U, q ∉ U → Tendsto v (𝓝[U] q) (𝓝 0)) : ∀ w ∈ U, v w ≤ 0
theorem harmonic_eqOn_of_tendsto {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {u₁ u₂ : ℂ → ℝ} (h₁ : HarmonicOnNhd u₁ U) (h₂ : HarmonicOnNhd u₂ U)
    (hbd : ∀ q ∈ closure U, q ∉ U →
      ∃ c : ℝ, Tendsto u₁ (𝓝[U] q) (𝓝 c) ∧ Tendsto u₂ (𝓝[U] q) (𝓝 c)) :
    EqOn u₁ u₂ U
```

### Proof outline (as formalized)

* Harmonicity: `Φ` is analytic and nonzero on `Ω` (Revision 46a), so `log ‖Φ‖` is harmonic
  (Mathlib `AnalyticAt.harmonicAt_log_norm`); `annularCoord` is an affine function of it.
* Boundary values: from `tendsto_norm_invMap_outer`/`_slit` and continuity of `log` at `1` and at `R > 0`.
* Maximum principle: local step — on a disc `v = Re F` with `F` holomorphic (Mathlib
  `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), and `|exp F| = e^v`, so an interior maximum of `v` makes
  `exp F` locally constant (Mathlib `Complex.eventually_eq_of_isLocalMax_norm`). Global step — if `v(w₀) > 0`, the
  superlevel set `{v ≥ v(w₀)}` is compact (boundary limits are `0`), `v` attains its maximum `M` there, and
  `{v = M}` is nonempty, open and closed in `ℂ` but bounded: contradiction. Connectedness of `U` is not needed.
* `hSlit`: for real `z ∈ (b, 1)`, `Φ z = ζ₀ z` (injectivity) and `|ζ₀ z| = R^(1 − hSlit b z)` (certificate field),
  then `annular_coordinate_eq_hSlit` (Revision 35).
* `1 − h ≤ K(1 − |w|)`: `1 − h(w) = −log|Φ w| / log(1/R) ≤ (1 − |Φ w|)/(R log(1/R)) ≤ (1 − |w|)/(c R log(1/R))`
  by `log x ≥ 1 − 1/x` and the collar field; `K = 1/(collar_c · R · log(1/R))`.

### Differences from the paper

1. **Definition of harmonic measure.** The paper says "the harmonic measure of the unit circle in `Ω`" (classically
   `P^w(Brownian motion exits Ω through the unit circle)`, or the Perron solution with boundary data `1` on the
   circle and `0` on the slit). Lean defines it as the solution of the classical Dirichlet problem: harmonic,
   bounded, boundary limit `1` at every point of the unit circle and `0` at every point of the slit (both sides,
   endpoints included). The equivalence with the probabilistic/Perron definition (every boundary point of `Ω` is
   regular because each boundary component is a nondegenerate continuum) is classical and **not formalized**
   (Brownian motion and Perron's method are not in Mathlib). Since the Lean definition is satisfiable and
   determines `ω` uniquely on `Ω`, it is a complete characterization; only the bridge to other definitions is
   absent.
2. The `bounded` field is redundant (uniqueness does not use it; the boundary limits on the bounded set `Ω` imply
   it); it is kept to match the usual "unique bounded harmonic function" wording.
3. `slitHarmonicMeasure b` is chosen by `Classical.epsilon`; its values are only meaningful on `Ω` and for
   `0 < b < 1`, which every theorem about it assumes.
4. The paper's identity `h(w) = log(|Φ(w)|/R)/log(1/R)` is now proved for **all** `w ∈ Ω` (including non-real `w`)
   and for the conformal map of *any* certificate, and `h = hSlit` on `(b, 1)`.
5. Lemma A's bound `1 − h(w) ≤ C(1 − |w|)` is proved on all of `Ω` (the paper states it for `|w| ≥ (1+z)/2`) with
   an explicit constant, from the collar bound rather than from reflection.
6. `h > γ` for the harmonic measure is derived from `hSlit_gt_gamma` (Phragmén–Lindelöf, Revision 36b), not from
   the maximum principle on the annulus `{b < |w| < 1}` as in the paper; the statement is the paper's.

## 4. What is closed and what remains open

* **Goal A: fully closed** for every certificate with `0 < b < 1` (and for the explicit map `Psi hℓ`), together
  with the holomorphic inverse and its boundary behaviour.
* **Goal B: fully closed** relative to the Dirichlet-problem definition of harmonic measure: existence,
  uniqueness (maximum principle proved here), the identity on all of `Ω`, and `h = hSlit` on `(b, 1)`.
* **Open (not formalized):** the equivalence of the Dirichlet-problem definition with the Brownian-motion or Perron
  definitions of harmonic measure; the harmonic measures `h_ρ` of `{|w| = ρ}` in `Ω_ρ` and the comparison
  `0 ≤ h_ρ − h ≤ C(1 − ρ)` used in the paper's proof of Lemma A (not in scope here); Lemma B for non-real compact
  `K ⊂ Ω`; the duality equality (eq. `exactdual`).

### Suggested wording for the supplement (not applied; no manuscript was edited)

The sentences "surjectivity, and the identity for non-real $w$, are proved on paper only" (proof of Lemma B) and
"its identification with the harmonic measure is proved on paper only" (elliptic-formula paragraph), and the
table entry "its identification with harmonic measure is on paper", could be replaced by a statement that Lean
proves surjectivity of `Ψ`, the identity for all `w ∈ Ω`, and `h = hSlit` on `(r̄, 1)` with harmonic measure
defined as the bounded solution of the Dirichlet problem (Revision 46), its equivalence with the Brownian-motion
definition being classical.

## 5. Compilation (all via `/home/claude/leanbuild/check.sh`)

Final runs (exit status 0 each):

```
/home/claude/leanbuild/check.sh .../PublicationRevision46a.lean -o /home/claude/leanbuild/olean/PublicationRevision46a.olean
/home/claude/leanbuild/check.sh .../PublicationRevision46b.lean -o /home/claude/leanbuild/olean/PublicationRevision46b.olean
/home/claude/leanbuild/check.sh .../PublicationRevision46.lean  -o /home/claude/leanbuild/olean/PublicationRevision46.olean
/home/claude/leanbuild/check.sh .../PublicationRevision46aAxioms.lean
/home/claude/leanbuild/check.sh .../PublicationRevision46bAxioms.lean
/home/claude/leanbuild/check.sh .../PublicationRevision46Axioms.lean
```

(`...` = `/home/claude/fianince/research_extension/paper1_publication_revision`.) Axiom outputs are in
`/home/claude/leanbuild/scratch_W46/ax46a.out`, `ax46b.out`, `ax46.out`.
