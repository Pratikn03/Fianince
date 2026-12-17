import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Adverse Selection and Continuous-Time OU / Exponential-Hawkes Limit

Formal verification of:
1. `prop:adverse_selection`: Adverse selection strictly tightens the composition barrier
   (noise variance inflation, information loss, sample inflation, and strict monotonicity
   of the principal low-impact coupling threshold `κ_-`).
2. `rem:ct_ou_hawkes`: Continuous-time OU / exponential-Hawkes limit
   (budget limit identity, `K = 1` Hurwitz equivalence, `K = 2` Routh-Hurwitz positivity,
   and wall-clock exponential kernel scaling).
-/

namespace AdverseSelectionAndOU

/-! ## 1. Adverse Selection (`prop:adverse_selection`) -/

theorem adverse_selection_variance_strict_pos
    {σ_e2 lam_AS σ_I2 : ℝ}
    (_hσe : 0 ≤ σ_e2) (hlam : lam_AS ≠ 0) (hσI : 0 < σ_I2) :
    σ_e2 < σ_e2 + lam_AS ^ 2 * σ_I2 := by
  have hlam2 : 0 < lam_AS ^ 2 := sq_pos_of_ne_zero hlam
  have hpos : 0 < lam_AS ^ 2 * σ_I2 := mul_pos hlam2 hσI
  linarith

theorem adverse_selection_info_loss_strict_neg
    {c0 Δη σ_e2 lam_AS σ_I2 : ℝ} {K : ℕ}
    (hc0 : 0 < c0) (hΔη : 0 < Δη) (_hK : 1 ≤ K)
    (hσe : 0 < σ_e2) (hlam : lam_AS ≠ 0) (hσI : 0 < σ_I2) :
    c0 ^ 2 * Δη ^ (4 * K - 2) / (2 * (σ_e2 + lam_AS ^ 2 * σ_I2)) -
      c0 ^ 2 * Δη ^ (4 * K - 2) / (2 * σ_e2) =
      -(c0 ^ 2 * Δη ^ (4 * K - 2) * lam_AS ^ 2 * σ_I2) /
        (2 * σ_e2 * (σ_e2 + lam_AS ^ 2 * σ_I2)) ∧
    c0 ^ 2 * Δη ^ (4 * K - 2) / (2 * (σ_e2 + lam_AS ^ 2 * σ_I2)) -
      c0 ^ 2 * Δη ^ (4 * K - 2) / (2 * σ_e2) < 0 := by
  have hlam2 : 0 < lam_AS ^ 2 := sq_pos_of_ne_zero hlam
  have hsum : 0 < σ_e2 + lam_AS ^ 2 * σ_I2 := by positivity
  have heq :
      c0 ^ 2 * Δη ^ (4 * K - 2) / (2 * (σ_e2 + lam_AS ^ 2 * σ_I2)) -
        c0 ^ 2 * Δη ^ (4 * K - 2) / (2 * σ_e2) =
        -(c0 ^ 2 * Δη ^ (4 * K - 2) * lam_AS ^ 2 * σ_I2) /
          (2 * σ_e2 * (σ_e2 + lam_AS ^ 2 * σ_I2)) := by
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq, neg_div]
  have hnum : 0 < c0 ^ 2 * Δη ^ (4 * K - 2) * lam_AS ^ 2 * σ_I2 := by positivity
  have hden : 0 < 2 * σ_e2 * (σ_e2 + lam_AS ^ 2 * σ_I2) := by positivity
  have hdiv : 0 < (c0 ^ 2 * Δη ^ (4 * K - 2) * lam_AS ^ 2 * σ_I2) /
      (2 * σ_e2 * (σ_e2 + lam_AS ^ 2 * σ_I2)) := div_pos hnum hden
  linarith

theorem adverse_selection_sample_inflation_strict
    {N0 σ_e2 lam_AS σ_I2 : ℝ}
    (hN0 : 0 < N0) (hσe : 0 < σ_e2) (hlam : lam_AS ≠ 0) (hσI : 0 < σ_I2) :
    N0 < N0 * (1 + lam_AS ^ 2 * σ_I2 / σ_e2) := by
  have hlam2 : 0 < lam_AS ^ 2 := sq_pos_of_ne_zero hlam
  have hfrac : 0 < lam_AS ^ 2 * σ_I2 / σ_e2 := div_pos (mul_pos hlam2 hσI) hσe
  nlinarith

noncomputable def kappaMinus (A D a_bar σ_ξ2 V : ℝ) : ℝ :=
  ((D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - 4 * A ^ 2 * σ_ξ2 * V)) / (2 * A * σ_ξ2)

theorem adverse_selection_kappa_monotone
    {A D a_bar σ_ξ2 σ_F2 δ_V : ℝ}
    (hA : 0 < A) (_hD : 0 < D) (hξ : 0 < σ_ξ2)
    (_hF : 0 ≤ σ_F2) (hδ : 0 < δ_V)
    (hbranch : 4 * A ^ 2 * σ_ξ2 * (σ_F2 + δ_V) < (D - a_bar) ^ 2) :
    kappaMinus A D a_bar σ_ξ2 σ_F2 < kappaMinus A D a_bar σ_ξ2 (σ_F2 + δ_V) := by
  unfold kappaMinus
  have hstep : 0 < 4 * A ^ 2 * σ_ξ2 * δ_V := by positivity
  have hrad_lt :
      (D - a_bar) ^ 2 - 4 * A ^ 2 * σ_ξ2 * (σ_F2 + δ_V) <
        (D - a_bar) ^ 2 - 4 * A ^ 2 * σ_ξ2 * σ_F2 := by
    linarith
  have hsqrt_lt :
      Real.sqrt ((D - a_bar) ^ 2 - 4 * A ^ 2 * σ_ξ2 * (σ_F2 + δ_V)) <
        Real.sqrt ((D - a_bar) ^ 2 - 4 * A ^ 2 * σ_ξ2 * σ_F2) :=
    Real.sqrt_lt_sqrt (by linarith) hrad_lt
  have hden : 0 < 2 * A * σ_ξ2 := by positivity
  exact div_lt_div_of_pos_right (by linarith) hden

/-! ## 2. Continuous-Time OU / Exponential-Hawkes Limit (`rem:ct_ou_hawkes`) -/

theorem ou_ct_budget_limit
    {θ0 Δt Q κ0 : ℝ}
    (hθ0 : 0 < θ0) (_hΔt : 0 < Δt) (_hQ : 0 ≤ Q) :
    1 - θ0 * (1 - κ0 * Q / θ0) * Δt = 1 - θ0 * Δt + κ0 * Q * Δt := by
  have hθne : θ0 ≠ 0 := hθ0.ne'
  field_simp
  ring

theorem ou_hurwitz_k1_iff
    {β1 θ0 q1 κ0 : ℝ}
    (hβ1 : 0 < β1) (hθ0 : 0 < θ0) (_hq1 : 0 ≤ q1) (_hκ0 : 0 < κ0) :
    (0 < β1 * (θ0 - κ0 * q1) ↔ κ0 * q1 / θ0 < 1) ∧ -(β1 + θ0) < 0 := by
  refine ⟨?_, by linarith⟩
  rw [mul_pos_iff_of_pos_left hβ1, sub_pos, div_lt_one hθ0]

theorem ou_routh_hurwitz_k2
    {β1 β2 θ0 q1 q2 κ0 : ℝ}
    (hβ1 : 0 < β1) (hβ2 : 0 < β2) (hθ0 : 0 < θ0)
    (_hq1 : 0 ≤ q1) (_hq2 : 0 ≤ q2) (_hκ0 : 0 < κ0)
    (hbudget : κ0 * (q1 + q2) / θ0 < 1) :
    0 < β1 * β2 * (θ0 - κ0 * (q1 + q2)) := by
  have hlt : κ0 * (q1 + q2) < θ0 := (div_lt_one hθ0).mp hbudget
  have hdiff : 0 < θ0 - κ0 * (q1 + q2) := sub_pos.mpr hlt
  exact mul_pos (mul_pos hβ1 hβ2) hdiff

theorem ou_wall_clock_kernel_eq
    {β Δt τ : ℝ} {m : ℕ}
    (_hΔt : 0 < Δt) (_hτ0 : 0 ≤ τ) (_hm : (m : ℝ) * Δt = τ) :
    (Real.exp (-β * Δt)) ^ m = Real.exp (-β * ((m : ℝ) * Δt)) := by
  rw [← Real.exp_nat_mul]
  ring_nf

end AdverseSelectionAndOU
