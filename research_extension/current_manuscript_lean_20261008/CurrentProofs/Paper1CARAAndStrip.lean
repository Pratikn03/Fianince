import Mathlib.Tactic

namespace CurrentMM

/-!
# Proposition 3.6, Theorem 6.9, and Section 6 Strip Corner Certificate

Machine-checked Lean 4.34.1 algebraic and rational proofs for:
1. Proposition 3.6: CARA return-EMA equilibrium quadratic, liquidity fold
   `Λ_ret`, K=1 Jury stability bound `B_max`, and M=0 ignition suppression.
2. Theorem 6.9: Imperfect-information CARA return decomposition, under-reaction
   ignition threshold (reducing to Lemma 6.2 at `ρ_D = 0`), and universal
   elimination of Schur-boundary escape (`Λ_CARA(a_bar, r) < 0`).
3. Section 6 exact rational strip corner certificate `m_strip` (`J_2 = 9146`).
-/

-- ============================================================================
-- 1. Proposition 3.6: CARA Return-EMA Equilibrium & Full-Info Suppression
-- ============================================================================

theorem prop36_market_clearing_quad
    (A a_bar rho_F sigma_F sigma_xi kappa S_M : ℝ)
    (h_BM : 1 - kappa * S_M ≠ 0)
    (h_clear : A * ((sigma_F ^ 2 / (1 - rho_F) ^ 2 + kappa ^ 2 * sigma_xi ^ 2) /
      (1 - kappa * S_M) ^ 2) * (1 - kappa * S_M) = kappa * (1 - a_bar)) :
    (A * sigma_xi ^ 2 + (1 - a_bar) * S_M) * kappa ^ 2 - (1 - a_bar) * kappa +
      A * sigma_F ^ 2 / (1 - rho_F) ^ 2 = 0 := by
  have h1 : A * (sigma_F ^ 2 / (1 - rho_F) ^ 2 + kappa ^ 2 * sigma_xi ^ 2) =
      kappa * (1 - a_bar) * (1 - kappa * S_M) := by
    field_simp [h_BM] at h_clear ⊢
    linarith
  linear_combination h1

theorem prop36_lambda_ret_discriminant
    (A a_bar rho_F sigma_F sigma_xi S_M : ℝ) :
    let a_coef := A * sigma_xi ^ 2 + (1 - a_bar) * S_M
    let b_coef := -(1 - a_bar)
    let c_coef := A * sigma_F ^ 2 / (1 - rho_F) ^ 2
    b_coef ^ 2 - 4 * a_coef * c_coef =
      (1 - a_bar) ^ 2 - 4 * A * sigma_F ^ 2 / (1 - rho_F) ^ 2 *
        (A * sigma_xi ^ 2 + (1 - a_bar) * S_M) := by
  ring

theorem prop36_jury_bmax_lt_one
    (a_bar r : ℝ) (ha1 : a_bar < 1) (hr1 : r < 1) :
    (1 - a_bar * r) / (2 - a_bar - r) < 1 := by
  have hden : 0 < 2 - a_bar - r := by linarith
  rw [div_lt_one hden]
  nlinarith

theorem prop36_one_minus_bmax
    (a_bar r : ℝ) (hden : 2 - a_bar - r ≠ 0) :
    1 - (1 - a_bar * r) / (2 - a_bar - r) = (1 - a_bar) * (1 - r) / (2 - a_bar - r) := by
  field_simp [hden]
  ring

theorem prop36_full_info_ignition_suppression
    (a_bar r kappa sigma_xi : ℝ)
    (ha : 0 ≤ a_bar) (ha1 : a_bar < 1) (hr1 : r < 1) :
    -(a_bar * (1 - a_bar) * kappa ^ 2 * sigma_xi ^ 2) / ((1 + a_bar) * (1 - a_bar * r)) ≤ 0 := by
  have hnum : 0 ≤ a_bar * (1 - a_bar) * kappa ^ 2 * sigma_xi ^ 2 := by
    have : 0 ≤ 1 - a_bar := by linarith
    positivity
  have h1 : 0 < 1 + a_bar := by linarith
  have h2 : 0 < 1 - a_bar * r := by nlinarith
  have hden : 0 < (1 + a_bar) * (1 - a_bar * r) := mul_pos h1 h2
  rw [div_nonpos_iff]
  right
  exact ⟨by linarith, hden.le⟩

-- ============================================================================
-- 2. Theorem 6.9: Imperfect-Info CARA Equilibrium & Elimination of Escape
-- ============================================================================

theorem thm69_return_decomposition_coeff
    (rho_F rho_D B_M : ℝ) (hD : 1 - rho_D ≠ 0) (hB : 1 - B_M ≠ 0) :
    (rho_F + (rho_D / (1 - rho_D)) * (rho_F - 1)) / (1 - B_M) =
      (rho_F - rho_D) / ((1 - rho_D) * (1 - B_M)) := by
  field_simp [hD, hB]
  ring

theorem thm69_ignition_reduces_to_lem62
    (a_bar r rho_F : ℝ) :
    let rhs (rho_D : ℝ) :=
      a_bar * (1 - a_bar) * (1 - rho_D) ^ 2 * (1 - rho_F ^ 2) * (1 - r * rho_F) /
        ((1 + a_bar) * (1 - a_bar * r) * rho_F * (rho_F - rho_D) * (1 - rho_D * rho_F))
    rhs 0 = a_bar * (1 - a_bar) * (1 - rho_F ^ 2) * (1 - r * rho_F) /
      ((1 + a_bar) * (1 - a_bar * r) * rho_F ^ 2) := by
  simp only
  ring

theorem thm69_lambda_cara_trig_identity (a_bar r : ℝ) :
    let c := (a_bar + r) / 2
    (2 * c ^ 2 - 1) - r * c = (a_bar ^ 2 + a_bar * r - 2) / 2 := by
  ring

theorem thm69_lambda_cara_strictly_neg
    (a_bar r : ℝ) (ha : 0 ≤ a_bar) (ha1 : a_bar < 1) (hr1 : r < 1) :
    (a_bar ^ 2 + a_bar * r - 2) / 2 < 0 := by
  have ha2 : a_bar ^ 2 < 1 := by nlinarith
  have har : a_bar * r < 1 := by nlinarith
  linarith

-- ============================================================================
-- 3. Section 6 Exact Rational Strip Corner Certificate (m_strip, J_2 = 9146)
-- ============================================================================

theorem sec6_m_strip_corner_pos :
    (0 : ℝ) < (10869031091136 : ℝ) / 4945390881950125 := by
  norm_num

theorem sec6_m_strip_j2_9146_sufficient :
    (9146 : ℝ) * ((10869031091136 : ℝ) / 4945390881950125) ≥
      ((0.01 : ℝ) + 2.0) / 0.10 := by
  norm_num

theorem sec6_m_strip_j2_9145_insufficient :
    (9145 : ℝ) * ((10869031091136 : ℝ) / 4945390881950125) <
      ((0.01 : ℝ) + 2.0) / 0.10 := by
  norm_num

end CurrentMM
