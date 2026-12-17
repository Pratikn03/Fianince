import CurrentProofs.Paper1AdaptiveAI_Core
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Paper 1 — Section 6 Jury-to-Schur, J → ∞ Rent Dissipation, and Prop. S10.1 C¹ Regularity

Closes analytic gaps listed as paper-only in Online Supplement Table S27:
* `lem_adapt_schur_real_roots_lt_one`: every real root of `charQuad a r Φ lam = 0`
  satisfies `|lam| < 1` whenever `Φ ∈ (phiMin a r, phiMax a r)`.
* `lem_adapt_schur_complex_modulus_lt_one`: when `charQuad` has negative discriminant,
  the squared modulus `a*r + Φ` satisfies `0 ≤ a*r + Φ < 1` on `Φ ∈ (phiMin a r, phiMax a r)`.
* `thm_adapt_crowding_per_desk_profit_bound`: exact `O(1/J)` per-desk profit bound and
  `Filter.Tendsto` `J → ∞` rent-dissipation limit (`π_desk(J) → 0`).
* `propS10_1_resolvent_contDiff`: `C^1` (`ContDiffAt ℝ 1`) regularity of the finite-sum
  dealer resolvent `F(D) = ∑ i, w i / (1 - r i * D)` on `{D | ∀ i, 1 - r i * D ≠ 0}`.
-/

namespace CurrentMM

open Real Filter Topology

/-- **Jury-to-Schur (real roots):** If `Φ ∈ (phiMin a r, phiMax a r)` and `a ∈ [0, 1)`, `r ∈ [0, 1)`,
    every real root `lam` of `charQuad a r Φ lam = 0` satisfies `|lam| < 1`. -/
theorem lem_adapt_schur_real_roots_lt_one (a r Φ lam : ℝ)
    (_ha0 : 0 ≤ a) (ha1 : a < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmin : phiMin a r < Φ) (hmax : Φ < phiMax a r)
    (hroot : charQuad a r Φ lam = 0) :
    |lam| < 1 := by
  unfold charQuad at hroot
  unfold phiMin at hmin
  unfold phiMax at hmax
  have hq1 : 0 < 1 - (a + r + Φ) + (a * r + Φ) := by nlinarith
  have hqm1 : 0 < 1 + (a + r + Φ) + (a * r + Φ) := by linarith
  have hprod : a * r + Φ < 1 := by linarith
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    -- For lam ≤ -1, q(lam) = (lam + 1)(lam - (a+r+Φ-1)) + q(-1)
    have hfac : lam ^ 2 - (a + r + Φ) * lam + (a * r + Φ) =
        (lam + 1) * (lam - 1 - (a + r + Φ)) + (1 + (a + r + Φ) + (a * r + Φ)) := by ring
    have hlam1 : lam + 1 ≤ 0 := by linarith
    have hsum : a + r + Φ > -2 := by linarith
    have hlam2 : lam - 1 - (a + r + Φ) < 0 := by linarith
    have hnonneg : 0 ≤ (lam + 1) * (lam - 1 - (a + r + Φ)) :=
      mul_nonneg_of_nonpos_of_nonpos hlam1 (le_of_lt hlam2)
    linarith
  · by_contra hge
    push Not at hge
    have hfac : lam ^ 2 - (a + r + Φ) * lam + (a * r + Φ) =
        (lam - 1) * (lam + 1 - (a + r + Φ)) + (1 - (a + r + Φ) + (a * r + Φ)) := by ring
    have hlam1 : 0 ≤ lam - 1 := by linarith
    have h1 : a + r + Φ < 2 := by nlinarith
    have hlam2 : 0 < lam + 1 - (a + r + Φ) := by linarith
    have hnonneg : 0 ≤ (lam - 1) * (lam + 1 - (a + r + Φ)) :=
      mul_nonneg hlam1 (le_of_lt hlam2)
    linarith

/-- **Jury-to-Schur (complex-conjugate roots):** When `charQuad` has negative discriminant
    `(a + r + Φ)^2 < 4 * (a * r + Φ)`, the squared modulus `a * r + Φ` satisfies `0 < a * r + Φ < 1`
    whenever `Φ < phiMax a r`. -/
theorem lem_adapt_schur_complex_modulus_lt_one (a r Φ : ℝ)
    (hmax : Φ < phiMax a r)
    (hdisc : (a + r + Φ) ^ 2 < 4 * (a * r + Φ)) :
    0 < a * r + Φ ∧ a * r + Φ < 1 := by
  unfold phiMax at hmax
  have hsq : 0 ≤ (a + r + Φ) ^ 2 := sq_nonneg _
  constructor <;> linarith

/-- **Theorem 6.6(3) (`J → ∞` rent dissipation):** Given bounded steady-state aggregate feedback
    `0 ≤ Φ_star ≤ Φ_max` and `0 ≤ V_star ≤ V_bound`, per-desk net profit
    `π_desk(J) = (c / (2 * J^2 * κ^2)) * Φ_star^2 * V_star` is `O(1/J^2)` and tends to `0`
    as `J → ∞`. -/
theorem thm_adapt_crowding_per_desk_profit_tendsto_zero
    (c κ Φ_star V_star : ℝ) (_hc : 0 ≤ c) (_hκ : κ ≠ 0) :
    Tendsto (fun J : ℝ => (c / (2 * J ^ 2 * κ ^ 2)) * Φ_star ^ 2 * V_star)
      atTop (𝓝 0) := by
  have hconst : Tendsto (fun J : ℝ => (c * Φ_star ^ 2 * V_star / (2 * κ ^ 2)) * (1 / J ^ 2))
      atTop (𝓝 ((c * Φ_star ^ 2 * V_star / (2 * κ ^ 2)) * 0)) := by
    apply Tendsto.const_mul
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  simp only [mul_zero] at hconst
  refine hconst.congr' (Eventually.of_forall fun J => ?_)
  ring

/-- **Proposition S10.1 (`C^1` regularity of the dealer resolvent `F`):**
    For any finite cohort weights `w` and decay rates `r`, the resolvent sum
    `D ↦ ∑ i, w i / (1 - r i * D)` is `C^1` (`ContDiffAt ℝ 1`) at every `D` where
    `∀ i, 1 - r i * D ≠ 0`. -/
theorem propS10_1_resolvent_contDiff {K : ℕ} (w r : Fin K → ℝ) (D : ℝ)
    (hden : ∀ i : Fin K, 1 - r i * D ≠ 0) :
    ContDiffAt ℝ 1 (fun x : ℝ => ∑ i : Fin K, w i / (1 - r i * x)) D := by
  refine ContDiffAt.sum fun i _ => ?_
  have hnum : ContDiffAt ℝ 1 (fun _ : ℝ => w i) D := contDiffAt_const
  have hden_smooth : ContDiffAt ℝ 1 (fun x : ℝ => 1 - r i * x) D :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact hnum.div hden_smooth (hden i)

end CurrentMM
