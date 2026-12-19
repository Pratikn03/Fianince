import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.InternalNetting

/-!
Scope note. This module checks identities of the variance polynomial `Var(u0 + w2 y2)`, the
curvature numerator, sign conditions, the gross-flow restoration inequalities, audit IC
equivalence, and a rational witness. It does NOT formalize the folded-normal step
`E|Z| = sqrt(2/pi) * sd(Z)` for Gaussian `Z`, nor the derivative formulas for
`f(w2) = E|u0 + w2 y2|` that follow from it; those are proved on paper and checked numerically in
`scripts/verify_internal_netting.py`. `netProfitDeriv0` takes the closed-form derivative as its
definition, so `orthogonal_impossibility_derivative` is an evaluation of that formula.
-/

/-!
# Proposition `prop:internal_netting`: Internal Multi-Strategy Netting Impossibility
and Gross-Flow Restoration (Paper 1 v34)

Formalizes the cleared-denominator rational identities for the net-flow Gaussian
variance polynomial, its first derivative at zero, its strictly positive curvature
numerator, orthogonal net-flow dormancy impossibility and local quadratic profit
lower bound, negatively correlated netting-subsidy reversal, gross-flow triangle
inequality and deadband restoration, audit incentive-compatibility equivalence,
and exact Section 6.3 rational witnesses over `Rat` with zero external dependencies
and complete proofs.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 0. Elementary Helpers over `Rat`
-- ─────────────────────────────────────────────────────────────────────────────

/-- Absolute value on `Rat`. -/
def absRat (x : Rat) : Rat :=
  if x ≥ 0 then x else -x

private theorem rat_mul_nonneg {a b : Rat} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : a > 0 := by grind
      have hb' : b > 0 := by grind
      have hp : a * b > 0 := Rat.mul_pos ha' hb'
      grind

private theorem rat_sq_nonneg (x : Rat) : x * x ≥ 0 := by
  by_cases hx : x ≥ 0
  · exact rat_mul_nonneg hx hx
  · have hnx : -x ≥ 0 := by grind
    have h := rat_mul_nonneg hnx hnx
    grind

private theorem rat_half_nonneg {a : Rat} (ha : a ≥ 0) : a / 2 ≥ 0 := by
  by_cases h : a / 2 ≥ 0
  · exact h
  · have hneg : -(a / 2) > 0 := by grind
    have h2 : (2 : Rat) > 0 := by decide
    have hp : (2 : Rat) * (-(a / 2)) > 0 := Rat.mul_pos h2 hneg
    grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Net-Flow Variance Polynomial, Derivative at Zero, and Curvature Numerator
-- ─────────────────────────────────────────────────────────────────────────────

/-- Net-flow variance `V(w2) = Var(u0 + w2 * y2) = s0^2 + 2*rho*s0*sy*w2 + sy^2*w2^2`. -/
def netVar (s0 sy rho w2 : Rat) : Rat :=
  s0 * s0 + 2 * rho * s0 * sy * w2 + sy * sy * (w2 * w2)

/-- First derivative `V'(w2) = 2*rho*s0*sy + 2*sy^2*w2`. -/
def netVarDeriv (s0 sy rho w2 : Rat) : Rat :=
  2 * rho * s0 * sy + 2 * sy * sy * w2

/-- Second derivative `V''(w2) = 2*sy^2`. -/
def netVarDeriv2 (sy : Rat) : Rat :=
  2 * sy * sy

/-- Sum-of-squares decompositions of `V(w2)` establishing global strict positivity
    for `s0 > 0` and `rho^2 < 1`:
    1. `V(w2) = (s0 + rho*sy*w2)^2 + (1 - rho^2)*sy^2*w2^2`.
    2. `V(w2) = (sy*w2 + rho*s0)^2 + (1 - rho^2)*s0^2`. -/
theorem variance_pos_decomp (s0 sy rho w2 : Rat) :
    netVar s0 sy rho w2 =
      (s0 + rho * sy * w2) * (s0 + rho * sy * w2) + (1 - rho * rho) * (sy * sy) * (w2 * w2) ∧
    netVar s0 sy rho w2 =
      (sy * w2 + rho * s0) * (sy * w2 + rho * s0) + (1 - rho * rho) * (s0 * s0) := by
  unfold netVar
  refine ⟨by grind, by grind⟩

/-- Variance derivative at `w2 = 0`. The second conjunct is a rearrangement of the closed-form
    value `2 * rho * s0 * mu2`; the step from the variance to `f'(0) = rho * mu2` uses the
    folded-normal formula and is proved on paper, not here. -/
theorem squared_variance_derivative_at_zero (s0 sy rho mu2 : Rat) :
    netVarDeriv s0 sy rho 0 = 2 * rho * s0 * sy ∧
    2 * s0 * (rho * mu2) = 2 * rho * s0 * mu2 := by
  unfold netVarDeriv
  refine ⟨by grind, by grind⟩

/-- Cleared-denominator curvature numerator identity for `f''(w2)`:
    `2 * V''(w2) * V(w2) - (V'(w2))^2 = 4 * (1 - rho^2) * s0^2 * sy^2`,
    which is identically constant in `w2`. -/
theorem curvature_numerator_identity (s0 sy rho w2 : Rat) :
    2 * netVarDeriv2 sy * netVar s0 sy rho w2 -
      netVarDeriv s0 sy rho w2 * netVarDeriv s0 sy rho w2 =
    4 * (1 - rho * rho) * (s0 * s0) * (sy * sy) := by
  unfold netVar netVarDeriv netVarDeriv2
  grind

/-- Strict positivity of the cleared-denominator curvature numerator for all
    `w2 : Rat` whenever `s0 > 0`, `sy > 0`, and `rho^2 < 1`. -/
theorem curvature_numerator_pos
    (s0 sy rho w2 : Rat)
    (hs0 : s0 > 0)
    (hsy : sy > 0)
    (hrho : rho * rho < 1) :
    2 * netVarDeriv2 sy * netVar s0 sy rho w2 -
      netVarDeriv s0 sy rho w2 * netVarDeriv s0 sy rho w2 > 0 := by
  rw [curvature_numerator_identity]
  have h4 : (4 : Rat) > 0 := by decide
  have h1 : 1 - rho * rho > 0 := by grind
  have h2 : 4 * (1 - rho * rho) > 0 := Rat.mul_pos h4 h1
  have hs02 : s0 * s0 > 0 := Rat.mul_pos hs0 hs0
  have hsy2 : sy * sy > 0 := Rat.mul_pos hsy hsy
  have h3 : 4 * (1 - rho * rho) * (s0 * s0) > 0 := Rat.mul_pos h2 hs02
  exact Rat.mul_pos h3 hsy2

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Orthogonal Net-Flow Impossibility & Netting-Subsidy Reversal
-- ─────────────────────────────────────────────────────────────────────────────

/-- First-order net-flow expected profit derivative at `w2 = 0` under sleeve-specific
    quadratic trading friction: `C2 - tau_lin * rho * mu2 - tau_quad * rho * s0 * sy`. -/
def netProfitDeriv0 (C2 tau_lin tau_quad rho s0 sy mu2 : Rat) : Rat :=
  C2 - tau_lin * rho * mu2 - tau_quad * rho * s0 * sy

/-- Orthogonal net-flow impossibility: at `rho = 0`, the first-order profit
    derivative at `w2 = 0` equals `C2` identically, independent of `(tau_lin, tau_quad)`. -/
theorem orthogonal_impossibility_derivative (C2 tau_lin tau_quad s0 sy mu2 : Rat) :
    netProfitDeriv0 C2 tau_lin tau_quad 0 s0 sy mu2 = C2 := by
  unfold netProfitDeriv0
  grind

/-- Cleared-denominator quadratic lower-bound profit identity under `rho = 0`:
    with `K_num = tau_lin * mu2 * sy + (c2 + tau_quad) * s0 * sy^2 > 0`, `s0 > 0`,
    and local awakening weight `w2_tilde = C2 * s0 / K_num`,
    `2 * s0 * K_num * (w2_tilde * C2) - K_num^2 * w2_tilde^2 = s0^2 * C2^2`. -/
theorem orthogonal_quad_lb_identity
    (C2 c2 tau_lin tau_quad s0 sy mu2 : Rat)
    (hK : tau_lin * mu2 * sy + (c2 + tau_quad) * s0 * (sy * sy) > 0) :
    let K_num : Rat := tau_lin * mu2 * sy + (c2 + tau_quad) * s0 * (sy * sy)
    let w2_tilde : Rat := C2 * s0 / K_num
    2 * s0 * K_num * (w2_tilde * C2) - K_num * K_num * (w2_tilde * w2_tilde) =
      (s0 * s0) * (C2 * C2) := by
  intro K_num w2_tilde
  have hK_ne : K_num ≠ 0 := by grind
  have hmul : w2_tilde * K_num = C2 * s0 := by
    dsimp [w2_tilde]
    grind
  have h_id :
      2 * s0 * K_num * (w2_tilde * C2) - K_num * K_num * (w2_tilde * w2_tilde) =
      2 * s0 * C2 * (w2_tilde * K_num) - (w2_tilde * K_num) * (w2_tilde * K_num) := by
    grind
  rw [h_id, hmul]
  grind

/-- Netting-subsidy reversal (positive entry gradient `C2 > 0`, negatively correlated
    baseline `rho < 0`): any `tau_lin > 0` and `tau_quad >= 0` strictly increase
    the awakening gradient above `C2`. -/
theorem netting_subsidy_reversal_pos
    (C2 tau_lin tau_quad rho s0 sy mu2 : Rat)
    (_hC2 : C2 > 0)
    (hrho : rho < 0)
    (htlin : tau_lin > 0)
    (hmu2 : mu2 > 0)
    (htquad : tau_quad ≥ 0)
    (hs0 : s0 > 0)
    (hsy : sy > 0) :
    netProfitDeriv0 C2 tau_lin tau_quad rho s0 sy mu2 > C2 := by
  unfold netProfitDeriv0
  have hnrho : -rho > 0 := by grind
  have h1 : tau_lin * (-rho) > 0 := Rat.mul_pos htlin hnrho
  have h2 : tau_lin * (-rho) * mu2 > 0 := Rat.mul_pos h1 hmu2
  have h3 : (-rho) * s0 > 0 := Rat.mul_pos hnrho hs0
  have h4 : (-rho) * s0 * sy > 0 := Rat.mul_pos h3 hsy
  have h5 : tau_quad * ((-rho) * s0 * sy) ≥ 0 := rat_mul_nonneg htquad (by grind)
  grind

/-- Netting-subsidy reversal (negative entry gradient `C2 < 0`, positively correlated
    baseline `rho > 0`): any `tau_lin > 0` and `tau_quad >= 0` strictly push the
    awakening gradient further below `C2` (larger magnitude in the contrarian direction). -/
theorem netting_subsidy_reversal_neg
    (C2 tau_lin tau_quad rho s0 sy mu2 : Rat)
    (_hC2 : C2 < 0)
    (hrho : rho > 0)
    (htlin : tau_lin > 0)
    (hmu2 : mu2 > 0)
    (htquad : tau_quad ≥ 0)
    (hs0 : s0 > 0)
    (hsy : sy > 0) :
    netProfitDeriv0 C2 tau_lin tau_quad rho s0 sy mu2 < C2 := by
  unfold netProfitDeriv0
  have h1 : tau_lin * rho > 0 := Rat.mul_pos htlin hrho
  have h2 : tau_lin * rho * mu2 > 0 := Rat.mul_pos h1 hmu2
  have h3 : rho * s0 > 0 := Rat.mul_pos hrho hs0
  have h4 : rho * s0 * sy > 0 := Rat.mul_pos h3 hsy
  have h5 : tau_quad * (rho * s0 * sy) ≥ 0 := rat_mul_nonneg htquad (by grind)
  grind

/-- Net-flow trading friction shift: assessing quadratic trading friction `c2` on net
    flow rather than sleeve flow shifts the profit derivative by `-c2 * rho * s0 * sy`. -/
theorem net_flow_friction_shift (C2 c2 tau_lin tau_quad rho s0 sy mu2 : Rat) :
    netProfitDeriv0 C2 tau_lin (tau_quad + c2) rho s0 sy mu2 -
      netProfitDeriv0 C2 tau_lin tau_quad rho s0 sy mu2 =
    -(c2 * rho * s0 * sy) := by
  unfold netProfitDeriv0
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Gross-Flow Triangle Inequality, Deadband Restoration, and Audit IC
-- ─────────────────────────────────────────────────────────────────────────────

/-- Pointwise triangle inequality on `Rat`: `|u0 + u2| <= |u0| + |u2|`. -/
theorem absRat_triangle (u0 u2 : Rat) :
    absRat (u0 + u2) ≤ absRat u0 + absRat u2 := by
  unfold absRat
  by_cases h1 : u0 ≥ 0
  · by_cases h2 : u2 ≥ 0
    · by_cases h3 : u0 + u2 ≥ 0 <;> simp [h1, h2, h3] <;> grind
    · by_cases h3 : u0 + u2 ≥ 0 <;> simp [h1, h2, h3] <;> grind
  · by_cases h2 : u2 ≥ 0
    · by_cases h3 : u0 + u2 ≥ 0 <;> simp [h1, h2, h3] <;> grind
    · by_cases h3 : u0 + u2 ≥ 0 <;> simp [h1, h2, h3] <;> grind

/-- Squared Gaussian standard-deviation triangle inequality:
    `(s0 + sy*|w2|)^2 - V(w2) = 2 * s0 * sy * (|w2| - rho * w2) >= 0`
    for `s0 >= 0`, `sy >= 0`, and `rho in [-1, 1]`. -/
theorem gross_flow_variance_triangle
    (s0 sy rho w2 : Rat)
    (hs0 : s0 ≥ 0)
    (hsy : sy ≥ 0)
    (hrho_lo : -1 ≤ rho)
    (hrho_hi : rho ≤ 1) :
    (s0 + sy * absRat w2) * (s0 + sy * absRat w2) - netVar s0 sy rho w2 =
      2 * s0 * sy * (absRat w2 - rho * w2) ∧
    (s0 + sy * absRat w2) * (s0 + sy * absRat w2) ≥ netVar s0 sy rho w2 := by
  have h_id :
      (s0 + sy * absRat w2) * (s0 + sy * absRat w2) - netVar s0 sy rho w2 =
      2 * s0 * sy * (absRat w2 - rho * w2) := by
    unfold netVar absRat
    by_cases hw : w2 ≥ 0
    · simp [hw]; grind
    · simp [hw]; grind
  have h_diff_nn : absRat w2 - rho * w2 ≥ 0 := by
    unfold absRat
    by_cases hw : w2 ≥ 0
    · simp [hw]
      have h1 : 1 - rho ≥ 0 := by grind
      have hp : w2 * (1 - rho) ≥ 0 := rat_mul_nonneg hw h1
      grind
    · simp [hw]
      have hnw : -w2 ≥ 0 := by grind
      have h1 : 1 + rho ≥ 0 := by grind
      have hp : (-w2) * (1 + rho) ≥ 0 := rat_mul_nonneg hnw h1
      grind
  have h2s0 : 2 * s0 ≥ 0 := by grind
  have h2s0sy : 2 * s0 * sy ≥ 0 := rat_mul_nonneg h2s0 hsy
  have hprod : 2 * s0 * sy * (absRat w2 - rho * w2) ≥ 0 := rat_mul_nonneg h2s0sy h_diff_nn
  refine ⟨h_id, by grind⟩

/-- Incremental slow-sleeve expected profit under gross-flow Elastic-Net assessment
    `tau_gross(u0, u2) = tau_lin*(|u0| + |u2|) + (tau_quad/2)*(u0^2 + u2^2)`,
    identically independent of `(s0, rho)`. -/
def grossProfit (C2 c2 sy mu2 tau_lin tau_quad w2 : Rat) : Rat :=
  w2 * C2 - tau_lin * mu2 * absRat w2 - ((c2 + tau_quad) / 2) * (sy * sy) * (w2 * w2)

/-- Gross-flow deadband restoration: whenever `|C2| <= tau_lin * mu2` with
    `c2 >= 0` and `tau_quad >= 0`, `grossProfit <= 0` for every `w2 : Rat`,
    locking dormant slow desks at `w2 = 0` identically for all `(s0, rho)`. -/
theorem gross_flow_deadband_restoration
    (C2 c2 sy mu2 tau_lin tau_quad w2 : Rat)
    (h_hi : C2 ≤ tau_lin * mu2)
    (h_lo : -C2 ≤ tau_lin * mu2)
    (hc2 : c2 ≥ 0)
    (hquad : tau_quad ≥ 0) :
    grossProfit C2 c2 sy mu2 tau_lin tau_quad w2 ≤ 0 := by
  have hlin : w2 * C2 - tau_lin * mu2 * absRat w2 ≤ 0 := by
    unfold absRat
    by_cases hw : w2 ≥ 0
    · simp [hw]
      have hdiff : tau_lin * mu2 - C2 ≥ 0 := by grind
      have hp : w2 * (tau_lin * mu2 - C2) ≥ 0 := rat_mul_nonneg hw hdiff
      grind
    · simp [hw]
      have hnw : -w2 ≥ 0 := by grind
      have hdiff : tau_lin * mu2 + C2 ≥ 0 := by grind
      have hp : (-w2) * (tau_lin * mu2 + C2) ≥ 0 := rat_mul_nonneg hnw hdiff
      grind
  have hq_nn : ((c2 + tau_quad) / 2) * (sy * sy) * (w2 * w2) ≥ 0 := by
    have h1 : (c2 + tau_quad) / 2 ≥ 0 := rat_half_nonneg (by grind)
    have h2 : sy * sy ≥ 0 := rat_sq_nonneg sy
    have h3 : ((c2 + tau_quad) / 2) * (sy * sy) ≥ 0 := rat_mul_nonneg h1 h2
    have h4 : w2 * w2 ≥ 0 := rat_sq_nonneg w2
    exact rat_mul_nonneg h3 h4
  unfold grossProfit
  grind

/-- Audit incentive-compatibility equivalence: truthful gross-flow separation
    weakly dominates hidden internal netting iff `p_aud * fbar >= g_net - c_R`. -/
theorem audit_ic_equivalence (g_net c_R p_aud fbar : Rat) :
    g_net - c_R - p_aud * fbar ≤ 0 ↔ p_aud * fbar ≥ g_net - c_R := by
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 4. Concrete Section 6.3 Rational Witness
-- ─────────────────────────────────────────────────────────────────────────────

/-- Concrete rational witness at the Section 6.3 benchmark (`tau_star = 2451/10000`,
    `tau_lin = 2573/10000 > tau_star`, `tau_quad = 3/2`, `c2 = 1/20`, `s0 = 1`, `sy = 1`,
    `mu2 = 7979/10000`, `C2 = tau_star * mu2`):
    1. Gross-flow deadband holds (`C2 < tau_lin * mu2`).
    2. Orthogonal (`rho = 0`) net-flow profit derivative equals `C2 > 0`.
    3. Negatively correlated (`rho = -1/2`) net-flow profit derivative strictly exceeds `C2`
       (netting-subsidy reversal).
    4. Curvature numerator at `rho = -1/2` equals `3 > 0`.
    5. Audit IC holds at `p_aud = 7/100` for `g_net = 21617/1000000`, `c_R = 5/1000`,
       `fbar = 1/4`. -/
theorem internal_netting_rational_witness :
    let tau_star : Rat := 2451 / 10000
    let tau_lin  : Rat := 2573 / 10000
    let tau_quad : Rat := 3 / 2
    let s0       : Rat := 1
    let sy       : Rat := 1
    let mu2      : Rat := 7979 / 10000
    let C2       : Rat := tau_star * mu2
    let rho_sub  : Rat := -1 / 2
    let g_net    : Rat := 21617 / 1000000
    let c_R      : Rat := 5 / 1000
    let fbar     : Rat := 1 / 4
    let p_aud    : Rat := 7 / 100
    C2 < tau_lin * mu2 ∧
    netProfitDeriv0 C2 tau_lin tau_quad 0 s0 sy mu2 = C2 ∧
    C2 > 0 ∧
    netProfitDeriv0 C2 tau_lin tau_quad rho_sub s0 sy mu2 > C2 ∧
    2 * netVarDeriv2 sy * netVar s0 sy rho_sub 0 -
      netVarDeriv s0 sy rho_sub 0 * netVarDeriv s0 sy rho_sub 0 = 3 ∧
    g_net - c_R - p_aud * fbar ≤ 0 := by
  unfold netProfitDeriv0 netVar netVarDeriv netVarDeriv2
  decide +kernel

end MachineMarkets.InternalNetting
