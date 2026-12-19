import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.SocialWelfareFrontier

/-!
# Proposition `prop:welfare_frontier`: Explicit Social-Welfare Frontier
& Three-Regime Triple Point (Paper 1 v33)

Formalizes the core algebraic excess-loss identity, regime-gap linear decompositions,
three-regime triple-point identity, and Section 6.3 rational calibration witnesses for
Proposition `prop:welfare_frontier` over `Rat` with zero external dependencies and
complete proofs.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Optimal Cut / Audit Threshold Excess-Loss Identity (Part i)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Cleared-denominator numerator of the audit-threshold loss L(u) = (omega_v * sig_eps2) / u^2 + c_d * u,
    i.e., u^2 * L(u) = omega_v * sig_eps2 + c_d * u^3. -/
def auditLossNum (omega_v sig_eps2 c_d u : Rat) : Rat :=
  omega_v * sig_eps2 + c_d * (u * u * u)

/-- Exact cleared-denominator excess-loss identity around the first-order optimum u_star:
    given the cubic FOC `c_d * u_star^3 = 2 * omega_v * sig_eps2`,
    `2 * (u_star^2 * (omega_v * sig_eps2 + c_d * u^3) - u^2 * (omega_v * sig_eps2 + c_d * u_star^3))`
    `= c_d * u_star^2 * (u - u_star)^2 * (2 * u + u_star)`,
    i.e., `2 * u^2 * u_star^2 * (L(u) - L(u_star)) = c_d * u_star^2 * (u - u_star)^2 * (2 * u + u_star)`. -/
theorem optimal_cut_excess_loss_identity (omega_v sig_eps2 c_d u u_star : Rat)
    (h_foc : c_d * (u_star * u_star * u_star) = 2 * omega_v * sig_eps2) :
    2 * (u_star * u_star * auditLossNum omega_v sig_eps2 c_d u -
         u * u * auditLossNum omega_v sig_eps2 c_d u_star) =
    c_d * (u_star * u_star) * ((u - u_star) * (u - u_star)) * (2 * u + u_star) := by
  unfold auditLossNum
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Social-Welfare-Loss Gaps & Three-Regime Triple Point (Parts ii–iv)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Social-loss objective under Smooth (S) as an affine function of wakefulness
    probability q_B: W_sm(q_B) = L_sm_A + q_B * Delta_L_wake, where
    Delta_L_wake = L_sm_B - L_sm_A. -/
def welfareLossSm (L_sm_A Delta_L_wake q_B : Rat) : Rat :=
  L_sm_A + q_B * Delta_L_wake

/-- Social-loss objective under Audited (A) as an affine function of per-audit cost
    c_aud: W_aud(c_aud) = L_aud_0 + c_aud * p_aud_star. -/
def welfareLossAud (L_aud_0 p_aud_star c_aud : Rat) : Rat :=
  L_aud_0 + c_aud * p_aud_star

/-- Exact welfare-loss gap between Smooth (S) and Elastic-Net (EN):
    given `q_B_star * Delta_L_wake = L_EN - L_sm_A`,
    `W_sm(q_B) - W_EN = (q_B - q_B_star) * Delta_L_wake`. -/
theorem welfare_gap_sm_en (L_sm_A L_EN Delta_L_wake q_B q_B_star : Rat)
    (h_qstar : q_B_star * Delta_L_wake = L_EN - L_sm_A) :
    welfareLossSm L_sm_A Delta_L_wake q_B - L_EN =
    (q_B - q_B_star) * Delta_L_wake := by
  unfold welfareLossSm
  grind

/-- Exact welfare-loss gap between Elastic-Net (EN) and Audited (A):
    given `c_aud_EN * p_aud_star = L_EN - L_aud_0`,
    `W_EN - W_aud(c_aud) = (c_aud_EN - c_aud) * p_aud_star`. -/
theorem welfare_gap_en_aud (L_EN L_aud_0 p_aud_star c_aud c_aud_EN : Rat)
    (h_cEN : c_aud_EN * p_aud_star = L_EN - L_aud_0) :
    L_EN - welfareLossAud L_aud_0 p_aud_star c_aud =
    (c_aud_EN - c_aud) * p_aud_star := by
  unfold welfareLossAud
  grind

/-- Three-regime triple-point identity (cleared-denominator polynomial form):
    at the indifference wakefulness probability `q_B_star` where
    `q_B_star * Delta_L_wake = L_EN - L_sm_A`, the Smooth-vs-Audited cost threshold
    `c_aud_sm(q_B_star)` equals the Elastic-Net-vs-Audited threshold `c_aud_EN`,
    i.e., `c_aud_sm(q_B_star) * p_aud_star = c_aud_EN * p_aud_star`. -/
theorem welfare_triple_point_identity
    (L_sm_A L_EN L_aud_0 Delta_L_wake p_aud_star q_B_star c_aud_EN c_aud_sm_star : Rat)
    (h_qstar : q_B_star * Delta_L_wake = L_EN - L_sm_A)
    (h_cEN : c_aud_EN * p_aud_star = L_EN - L_aud_0)
    (h_csm : c_aud_sm_star * p_aud_star = welfareLossSm L_sm_A Delta_L_wake q_B_star - L_aud_0) :
    c_aud_sm_star * p_aud_star = c_aud_EN * p_aud_star := by
  unfold welfareLossSm at h_csm
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Section 6.3 Rational Calibration Witnesses
-- ─────────────────────────────────────────────────────────────────────────────

/-- Social loss `omega_v * V + omega_d * D` at weight ratio `r = omega_d / omega_v`
    (normalized by `omega_v = 1`). -/
def normLoss (V D r : Rat) : Rat :=
  V + r * D

/-- Indifference wakefulness probability `q_B_star` between Smooth and Elastic-Net
    under equal branch disruption (`D_sm_B = D_sm_A`):
    `q_B_star = ((V_EN - V_sm_A) + r * (D_EN - D_sm_A)) / (V_sm_B - V_sm_A)`. -/
def qBStarEqualD (V_sm_A V_sm_B V_EN D_sm_A D_EN r : Rat) : Rat :=
  ((V_EN - V_sm_A) + r * (D_EN - D_sm_A)) / (V_sm_B - V_sm_A)

/-- Exact Section 6.3 rational calibration witness:
    `V_sm_A = 12507/10000`, `V_sm_B = 22855/10000`, `V_EN = 10313/10000`,
    `D_sm_A = 18135/10000`, `D_EN = 19310/10000`.
    Certifies:
    1. Exact dominance threshold ratio `(V_sm_A - V_EN) / (D_EN - D_sm_A) = 2194 / 1175`.
    2. Exact equality `L_EN = L_sm_A` at `omega_d / omega_v = 2194 / 1175`.
    3. Elastic-Net dominates Smooth in P_A (`L_EN < L_sm_A`) at `r = 1 < 2194 / 1175`
       and Smooth dominates Elastic-Net in P_A (`L_sm_A < L_EN`) at `r = 2 > 2194 / 1175`.
    4. Exact triple-point wakefulness probabilities `q_B_star` for `omega_d / omega_v in {2, 5, 10}`,
       all strictly in `(0, 1)`, including `q_B_star = 3681 / 10348` at `omega_d / omega_v = 5`. -/
theorem welfare_rational_witness :
    let V_sm_A : Rat := 12507 / 10000
    let V_sm_B : Rat := 22855 / 10000
    let V_EN   : Rat := 10313 / 10000
    let D_sm_A : Rat := 18135 / 10000
    let D_EN   : Rat := 19310 / 10000
    let r_crit : Rat := 2194 / 1175
    (V_sm_A - V_EN) / (D_EN - D_sm_A) = r_crit ∧
    normLoss V_EN D_EN r_crit = normLoss V_sm_A D_sm_A r_crit ∧
    normLoss V_EN D_EN 1 < normLoss V_sm_A D_sm_A 1 ∧
    normLoss V_sm_A D_sm_A 2 < normLoss V_EN D_EN 2 ∧
    qBStarEqualD V_sm_A V_sm_B V_EN D_sm_A D_EN 2 = 3 / 199 ∧
    qBStarEqualD V_sm_A V_sm_B V_EN D_sm_A D_EN 5 = 3681 / 10348 ∧
    qBStarEqualD V_sm_A V_sm_B V_EN D_sm_A D_EN 10 = 2389 / 2587 ∧
    0 < qBStarEqualD V_sm_A V_sm_B V_EN D_sm_A D_EN 5 ∧
    qBStarEqualD V_sm_A V_sm_B V_EN D_sm_A D_EN 5 < 1 := by
  unfold normLoss qBStarEqualD
  decide +kernel

end MachineMarkets.SocialWelfareFrontier
