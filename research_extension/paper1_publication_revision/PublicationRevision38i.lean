import PublicationRevision36
import PublicationRevision38g
import PublicationRevision38h

/-!
# Paper 1, Revision 38i: Main Theorem 7.4(ii), unconditional

The certificate argument of Revisions 38 and 38h is discharged by
`Paper1Revision36.slitAnnulusCert_exists`. `main_theorem_7_4_ii_unconditional` is
`main_theorem_7_4_ii_general` with no certificate argument, and
`main_theorem_7_4_ii_example_unconditional` is the concrete `b = 1/5` example with no
hypothesis at all.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open Matrix
open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision35

namespace Paper1Revision38

/-- **Main Theorem 7.4(ii), unconditional.** For a finite reference population in the class
with strict margins, a group with positive memory, a group with memory below `b`, and
`Q'(z0) ≠ 0`, for all large `T` there are two finite populations in the class (margins halved),
each within total variation `Ctv (log T)^(-4)` of the reference, such that every measurable
estimator from the stationary Gaussian pricing-error record `x_0, …, x_T`, or from any
measurable observation of that record together with an independent fundamental, errs by at
least `c' T^(-h/2) (log T)^(-5)`, `h = hSlit b z0`, with probability at least `1/12` under one
of them. No certificate is assumed. -/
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
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hcls0 := hcls
  obtain ⟨_, hr0, _, _, _, hz0, _, _, _, _, _⟩ := hcls0
  have hb0 : 0 < b := lt_of_le_of_lt (hr0 j1 hj1).1 hrj
  have hb1 : b < 1 := by linarith [hz0.1, hz0.2, hfμ, hμ]
  obtain ⟨Cert⟩ := Paper1Revision36.slitAnnulusCert_exists b hb0 hb1
  exact main_theorem_7_4_ii_general Cert s0 w0 r0 a t c θ μ f D z0 δ1 ν κp m σ ha ht hc hθ hθ1
    hμ hf hfμ hσ hw0 i1 hi1 hri j1 hj1 hrj hδ1 hν hκp hm hcls hQ

/-- The concrete example (`ā = 0`, `t = 2/5`, `c = 1`, `θ = 19/45`, `r̄ = 1/5`, one group of
weight `18/85` and memory `1/10`, `D = 17/20`, `D_θ = 17/18`, `σ = 1`) with no hypothesis. -/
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
                  (finiteStieltjes Tset wM (pairMemory exR) (17/18))|}) := by
  obtain ⟨Cert⟩ := Paper1Revision36.slitAnnulusCert_exists (1/5 : ℝ) (by norm_num) (by norm_num)
  exact main_theorem_7_4_ii_example Cert

end Paper1Revision38
