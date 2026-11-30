import Mathlib

/-!
# Paper 1, Revision 35: the slit-disk annulus certificate (interface)

This file fixes the interface shared by the Lean work on Main Theorem 7.4(ii)–(iii).

* `slitSet b` is the segment `[0, b]` of the real axis.
* `hSlit b z` is the exponent of Theorem 7.4, defined by the elliptic-integral formula of Supplement S18
  (the paper identifies it with the harmonic measure of the unit circle in the slit disk).
* `SlitAnnulusCert b` packages a holomorphic map `Ψ` from a round annulus onto the slit disk, analytic across both
  boundary circles, with the quantitative facts the contour and two-constants arguments use.

Later revisions prove 7.4(ii)–(iii) from a certificate and construct a certificate for every `0 < b < 1`.
Nothing here is assumed as an axiom: a certificate is an ordinary structure, and theorems that take one as an
argument say so in their statements.
-/

namespace Paper1Revision35

open Real Set

/-- The memory segment `[0, b]` as a subset of the complex plane. -/
def slitSet (b : ℝ) : Set ℂ := {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ b}

/-- The elliptic-integral integrand `((t²-4)(A²-t²))^(-1/2)`. -/
noncomputable def ellipticDensity (A t : ℝ) : ℝ := ((t ^ 2 - 4) * (A ^ 2 - t ^ 2)) ^ (-(1 / 2 : ℝ))

/-- The exponent `h(z)` of Main Theorem 7.4 for memory bound `b`, by the elliptic-integral formula of Section S18:
with `a = b/(1+√(1-b²))`, `w = (z-a)/(1-az)`, `A = a + a⁻¹`, `x = w + w⁻¹`,
`h(z) = ∫_x^A ellipticDensity / ∫_2^A ellipticDensity`. -/
noncomputable def hSlit (b z : ℝ) : ℝ :=
  let a := b / (1 + Real.sqrt (1 - b ^ 2))
  let w := (z - a) / (1 - a * z)
  let A := a + a⁻¹
  let x := w + w⁻¹
  (∫ t in x..A, ellipticDensity A t) / (∫ t in (2 : ℝ)..A, ellipticDensity A t)

/-- A uniformization certificate for the slit disk `{|w| < 1} \ [0, b]`: a holomorphic map from the annulus
`R < |ζ| < 1` (extended analytically to `Rin < |ζ| < Rout`) that sends the outer circle to the unit circle, the
inner circle into the slit, the open annulus injectively into the slit disk, and whose preimages of real points
`z ∈ (b, 1)` have modulus `R^(1 - hSlit b z)`. -/
structure SlitAnnulusCert (b : ℝ) where
  R : ℝ
  Rin : ℝ
  Rout : ℝ
  hRin : 0 < Rin
  hRinR : Rin < R
  hR1 : R < 1
  hRout : 1 < Rout
  Ψ : ℂ → ℂ
  holo : DifferentiableOn ℂ Ψ {ζ : ℂ | Rin < ‖ζ‖ ∧ ‖ζ‖ < Rout}
  maps_in : ∀ ζ : ℂ, R < ‖ζ‖ → ‖ζ‖ < 1 → ‖Ψ ζ‖ < 1 ∧ Ψ ζ ∉ slitSet b
  outer : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖Ψ ζ‖ = 1
  inner : ∀ ζ : ℂ, ‖ζ‖ = R → Ψ ζ ∈ slitSet b
  inj : InjOn Ψ {ζ : ℂ | R < ‖ζ‖ ∧ ‖ζ‖ < 1}
  deriv_ne : ∀ ζ : ℂ, R < ‖ζ‖ → ‖ζ‖ < 1 → deriv Ψ ζ ≠ 0
  collar_c : ℝ
  collar_pos : 0 < collar_c
  collar : ∀ ζ : ℂ, R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → collar_c * (1 - ‖ζ‖) ≤ 1 - ‖Ψ ζ‖
  slit_c : ℝ
  slit_pos : 0 < slit_c
  slit_dist : ∀ ζ : ℂ, R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ∀ w ∈ slitSet b, slit_c * (‖ζ‖ - R) ^ 2 ≤ ‖Ψ ζ - w‖
  ζ₀ : ℝ → ℂ
  ζ₀_cont : ContinuousOn ζ₀ (Ioo b 1)
  ζ₀_mem : ∀ z ∈ Ioo b 1, R < ‖ζ₀ z‖ ∧ ‖ζ₀ z‖ < 1
  ζ₀_maps : ∀ z ∈ Ioo b 1, Ψ (ζ₀ z) = (z : ℂ)
  ζ₀_norm : ∀ z ∈ Ioo b 1, ‖ζ₀ z‖ = R ^ (1 - hSlit b z)

/-- Sanity check of the interface: the certificate's annular coordinate at `ζ₀ z` is `hSlit b z`. -/
theorem annular_coordinate_eq_hSlit {b : ℝ} (C : SlitAnnulusCert b) {z : ℝ} (hz : z ∈ Ioo b 1) :
    (Real.log ‖C.ζ₀ z‖ - Real.log C.R) / (Real.log 1 - Real.log C.R) = hSlit b z := by
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have hlogR : Real.log C.R < 0 := Real.log_neg hR0 C.hR1
  have hne : Real.log C.R ≠ 0 := hlogR.ne
  rw [C.ζ₀_norm z hz, Real.log_rpow hR0, Real.log_one]
  field_simp
  ring_nf

end Paper1Revision35
