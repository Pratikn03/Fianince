# PublicationRevision37a: correspondence note (Lemma B, Supplement S18)

## Paper statement (Paper1_JEDC_online_supplement.tex, Section S18, quoted)

**Lemma B (approximants that attain it).** Let $K \subset \Omega$ be compact. There is $C$ such that for every $z \in K$, $B > 0$ and $0<\delta\le B/2$ there is $c = c(z) \in \ell^2$ with $\delta\|c\|_2 + B\sup_{[0, \bar r]}|g - p_c| \le C B^{1 - h(z)}\delta^{h(z)}\log^2(B/\delta)$; in particular $\omega_z(\delta, B)$ is at most the same bound.

Here $\Omega=\{|w|<1\}\setminus[0,\bar r]$, $g(r)=1/(z-r)$, $p_c(r)=\sum_t c_t r^t$ and $h$ is the harmonic measure of the unit circle in $\Omega$.

## Lean statements (verbatim)

```lean
theorem lemmaB_upper_modulus_annulus (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {tlo thi : ℝ} (hlo : C.R < tlo) (hhi : thi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ζ : ℂ, tlo ≤ ‖ζ‖ → ‖ζ‖ ≤ thi → ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : ℕ → ℂ) (A ε : ℝ), 0 ≤ A ∧ (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ A^2 ∧
        (∀ r ∈ Icc (0:ℝ) b, ‖(C.Ψ ζ - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r:ℂ)^j‖ ≤ ε) ∧
        δ*A + B*ε ≤ K * B^(1 - annularCoord C ζ) * δ^(annularCoord C ζ) *
          (Real.log (B/δ))^2
```

```lean
theorem lemmaB_upper_modulus (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (ε : ℝ),
        (∀ r ∈ Icc (0:ℝ) b, |1/(z - r) - ∑ j : Fin N, c j * r^(j:ℕ)| ≤ ε) ∧
        δ*‖c‖ + B*ε ≤ K * B^(1 - hSlit b z) * δ^(hSlit b z) * (Real.log (B/δ))^2
```

`annularCoord C ζ = (Real.log ‖ζ‖ - Real.log C.R)/(Real.log 1 - Real.log C.R)`. `C : SlitAnnulusCert b` is the Revision 35 interface, which another workstream constructs.

## Proof route (as in the paper)

The proof works in the coordinates ζ of the annulus. The projection is `projF C n w = (2πi)⁻¹ ∮_{|ζ|=1} ζⁿ Ψ'(ζ)/(Ψ(ζ)-w) dζ`. It is holomorphic on the unit disk (`projF_differentiableOn`, by differentiating under the integral). The contour is deformed to `|ζ| = s = R(1+1/n)`. If `w` has no preimage between the circles, the integral does not change (`cauchyKernel_deform`, by the annulus Cauchy theorem). At `w = Ψ(ζ_w)`, the deformation picks up exactly `2πi ζ_wⁿ` (`cauchyKernel_residue`, using injectivity, `deriv_ne` and `dslope`). The certificate's `slit_dist`, `collar` and `inner` fields give three bounds, together with a radial Lipschitz bound from a compactness bound on `Ψ'` (`cert_deriv_bound`, `cert_near_slit`):

* `|F_n(z)| ≥ |ζ₁|ⁿ/2`.
* `|F_n| ≤ M sⁿ⁺¹ n²/(slit_c R²)` on the slit.
* `|F_n| ≤ 1 + 4M/(1-b)` on the circle of radius `ρ = exp(-1/N)`.

Revision 34's `hardy_polynomial_of_cauchy_quotient` is applied on that circle, rescaled (`rescaled_hardy`). It gives coefficients with `‖c‖₂ ≤ e·A` and the uniform error (`degree_approximant`, `degree_bound`). The rounded degree `n = ⌈log(δ/B)/log R⌉` and Revision 32's `annulus_hardy_power_balance` give the `B^(1-h)δ^h log²(B/δ)` rate (`lemmaB_rate_arith`). For bounded `B/δ` the zero approximant is used, as in the paper.

## Differences from the paper

1. **Domain of z.**
   * The paper takes an arbitrary compact set `K ⊂ Ω`.
   * The real form covers every compact interval `[zlo, zhi] ⊂ (b, 1)`.
   * The complex form covers points `z = Ψ(ζ)` with `ζ` in a closed sub-annulus `tlo ≤ |ζ| ≤ thi`, where `R < tlo` and `thi < 1`.
   * The certificate does not assert that `Ψ` is onto `Ω`. So the complex form covers exactly the compact sets of the image `Ψ(annulus)`. That is all of `Ω` once surjectivity is added to, or proved for, the certificate.
2. **Exponent.**
   * Real form: the exponent is `hSlit b z`, the elliptic formula of S18. It equals the annular coordinate through `C.ζ₀_norm` (Revision 35's `annular_coordinate_eq_hSlit`).
   * Complex form: the exponent is the annular coordinate of `ζ`.
   * This file does not prove that these equal the harmonic measure `h`. That is workstream W1 (item 2).
3. **Coefficients.**
   * The paper's `c ∈ ℓ²` is a finite vector here (`N` coefficients), which is stronger.
   * The real form gives real coefficients, as the paper's last sentence says.
   * The complex form gives complex coefficients.
4. **Hypotheses.** `0 ≤ b < 1` is explicit. `K` depends on the certificate, `b`, and the interval or sub-annulus.
5. **Not stated in Lean.** The "in particular `ω_z(δ,B) ≤ …`" clause, the modulus bound, is not stated in Lean. It follows from the bound proved here by the easy direction of the duality: `G_ν(z) = ∫(g - p_c)dν + Σ c_t k_t(ν)` and Cauchy–Schwarz. Revision 37's `stieltjes_estimate_from_taps` proves exactly this direction for finite positive populations.

## Status

Lemma B is **fully closed relative to a certificate**, for the domains stated in difference 1. It does not depend on the probabilistic items.

Compile commands:
* `check.sh PublicationRevision37a.lean -o /home/claude/leanbuild/olean/PublicationRevision37a.olean`: exit 0.
* `PublicationRevision37aAxioms.lean`: all 26 theorems use only `propext`, `Classical.choice` and `Quot.sound`.
