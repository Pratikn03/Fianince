import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.InfiniteHorizonCarry

/-!
# Proposition `prop:inf_horizon_carry`: Infinite-Horizon Dynamic CARA Carry

Formalizes the cleared-denominator polynomial ring identities, the fold discriminant,
strict monotonicity of the fold ceiling in carry, Blaschke convex combination, Schur upper-bound shift
`B_max - 1/2`, and rational sign-flip witnesses for Proposition
`prop:inf_horizon_carry` over `Rat` with zero external dependencies and complete proofs.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Bellman Fixed Point & Innovation Cancellation
-- ─────────────────────────────────────────────────────────────────────────────

/-- Cleared-denominator Bellman and innovation-cancellation identity:
    if `kappa_tilde * (1 - lam * a_bar) = kappa * (1 - lam)`,
    `A_V_inf * (1 - B_M) * (1 - lam * a_bar) = kappa * (1 - a_bar)`, and
    `beta * (1 - r) * (1 - lam * a_bar) = kappa * (1 - lam) * w`,
    then (1) `beta * (1 - r) = kappa_tilde * w` (cleared of `1 - lam * a_bar`) and
    (2) `(kappa / (1 - B_M)) - lam * A_V_inf = kappa_tilde / (1 - B_M)`
    (cleared of `(1 - B_M) * (1 - lam * a_bar)`). -/
theorem bellman_kappa_tilde_identity
    (beta r kappa kappa_tilde w lam a_bar A_V_inf B_M : Rat)
    (h_kt : kappa_tilde * (1 - lam * a_bar) = kappa * (1 - lam))
    (h_av : A_V_inf * (1 - B_M) * (1 - lam * a_bar) = kappa * (1 - a_bar))
    (h_bell : beta * (1 - r) * (1 - lam * a_bar) = kappa * (1 - lam) * w) :
    beta * (1 - r) * (1 - lam * a_bar) = kappa_tilde * w * (1 - lam * a_bar) ∧
    (kappa - lam * A_V_inf * (1 - B_M)) * (1 - lam * a_bar) =
      kappa_tilde * (1 - lam * a_bar) := by
  refine ⟨by grind, by grind⟩

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Carry Fold Discriminant & Expansion Derivative
-- ─────────────────────────────────────────────────────────────────────────────

/-- Infinite-horizon carry fixed-point quadratic:
    `q(kt) = (A * sig_xi2 + (1 - a_bar) * (1 + lam) * S1) * kt^2
             - (1 - a_bar) * (1 + lam) * kt + A * V_news`. -/
def carryQuad (a_bar lam S1 V_news sig_xi2 A kt : Rat) : Rat :=
  (A * sig_xi2 + (1 - a_bar) * (1 + lam) * S1) * (kt * kt) -
    (1 - a_bar) * (1 + lam) * kt + A * V_news

/-- Carry return-feedback discriminant:
    `Lambda_ret_lam = (1 - a_bar)^2 * (1 + lam)^2
                      - 4 * A * V_news * (A * sig_xi2 + (1 - a_bar) * (1 + lam) * S1)`. -/
def lambdaRetLam (a_bar lam S1 V_news sig_xi2 A : Rat) : Rat :=
  ((1 - a_bar) * (1 - a_bar)) * ((1 + lam) * (1 + lam)) -
    4 * A * V_news * (A * sig_xi2 + (1 - a_bar) * (1 + lam) * S1)

/-- Cleared-denominator quadratic discriminant (completing-the-square) identity for
    `carryQuad = 0` and `lambdaRetLam`. -/
theorem fold_discriminant_identity (a_bar lam S1 V_news sig_xi2 A kt : Rat) :
    let c2 := A * sig_xi2 + (1 - a_bar) * (1 + lam) * S1
    let c1 := (1 - a_bar) * (1 + lam)
    4 * c2 * carryQuad a_bar lam S1 V_news sig_xi2 A kt =
      (2 * c2 * kt - c1) * (2 * c2 * kt - c1) -
        lambdaRetLam a_bar lam S1 V_news sig_xi2 A := by
  unfold carryQuad lambdaRetLam
  grind

/-- Fold ceiling of Proposition `prop:inf_horizon_carry`(ii) as a function of carry `lam`:
    `S_fold(lam) = (1 - a_bar)(1 + lam) / (4 A V_news) - A sig_xi2 / ((1 - a_bar)(1 + lam))`. -/
def sfoldCarry (a_bar A V_news sig_xi2 lam : Rat) : Rat :=
  (1 - a_bar) * (1 + lam) / (4 * A * V_news) - A * sig_xi2 / ((1 - a_bar) * (1 + lam))

/-- The fold ceiling strictly increases with carry: for `A, V_news > 0`, `sig_xi2 >= 0`,
    `a_bar < 1`, and `-1 < lam1 < lam2`, `S_fold(lam1) < S_fold(lam2)`. This is the content of
    `dS_fold/dlam > 0`; the derivative formula itself is checked symbolically in
    `verify_inf_horizon_carry.py`, not here. -/
theorem fold_ceiling_strictly_increasing_in_carry (a_bar A V_news sig_xi2 l1 l2 : Rat)
    (hA : 0 < A) (hV : 0 < V_news) (hs : 0 ≤ sig_xi2)
    (ha : a_bar < 1) (h1 : -1 < l1) (h12 : l1 < l2) :
    sfoldCarry a_bar A V_news sig_xi2 l1 < sfoldCarry a_bar A V_news sig_xi2 l2 := by
  unfold sfoldCarry
  have hc1 : 0 < (1 - a_bar) * (1 + l1) := Rat.mul_pos (by grind) (by grind)
  have hc2 : 0 < (1 - a_bar) * (1 + l2) := Rat.mul_pos (by grind) (by grind)
  have hc12 : (1 - a_bar) * (1 + l1) < (1 - a_bar) * (1 + l2) := by
    have := Rat.mul_lt_mul_of_pos_left (show 1 + l1 < 1 + l2 by grind) (show (0:Rat) < 1 - a_bar by grind); grind
  have hK : 0 < 4 * A * V_news := Rat.mul_pos (Rat.mul_pos (by decide) hA) hV
  have hKi : 0 < (4 * A * V_news)⁻¹ := Rat.inv_pos.mpr hK
  have t1 : (1 - a_bar) * (1 + l1) * (4 * A * V_news)⁻¹ < (1 - a_bar) * (1 + l2) * (4 * A * V_news)⁻¹ :=
    Rat.mul_lt_mul_of_pos_right hc12 hKi
  have hi1 : 0 < ((1 - a_bar) * (1 + l1))⁻¹ := Rat.inv_pos.mpr hc1
  have hi2 : 0 < ((1 - a_bar) * (1 + l2))⁻¹ := Rat.inv_pos.mpr hc2
  have hid : ((1 - a_bar) * (1 + l1))⁻¹ - ((1 - a_bar) * (1 + l2))⁻¹
      = ((1 - a_bar) * (1 + l2) - (1 - a_bar) * (1 + l1)) * ((1 - a_bar) * (1 + l1))⁻¹ * ((1 - a_bar) * (1 + l2))⁻¹ := by
    have n1 : (1 - a_bar) * (1 + l1) ≠ 0 := by grind
    have n2 : (1 - a_bar) * (1 + l2) ≠ 0 := by grind
    grind
  have hpos : 0 ≤ ((1 - a_bar) * (1 + l2) - (1 - a_bar) * (1 + l1)) * ((1 - a_bar) * (1 + l1))⁻¹ * ((1 - a_bar) * (1 + l2))⁻¹ :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  have hAs : 0 ≤ A * sig_xi2 := Rat.mul_nonneg (by grind) hs
  have t2 : A * sig_xi2 * ((1 - a_bar) * (1 + l2))⁻¹ ≤ A * sig_xi2 * ((1 - a_bar) * (1 + l1))⁻¹ :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hAs
  simp only [Rat.div_def] at *
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Blaschke Convex Combination Identity
-- ─────────────────────────────────────────────────────────────────────────────

/-- Cleared-denominator convex combination identity showing
    `f_lam(z) = (1 - theta) * f_0(z) + theta * f_abar(z)`
    where `f_0(z) = 1`, `f_abar(z) = (1 - a_bar * z) / (1 - a_bar)`,
    `f_lam(z) = (1 - lam * z) / (1 - lam)`, and
    `theta = lam * (1 - a_bar) / (a_bar * (1 - lam))`. -/
theorem blaschke_convex_identity (a_bar lam z theta : Rat)
    (h_th : theta * (a_bar * (1 - lam)) = lam * (1 - a_bar)) :
    a_bar * (1 - a_bar) * (1 - lam * z) =
      (1 - theta) * (a_bar * (1 - lam)) * (1 - a_bar) +
        theta * (a_bar * (1 - lam)) * (1 - a_bar * z) := by
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 4. Schur Upper Bound `B_max - 1/2` & Sign-Flip Witness
-- ─────────────────────────────────────────────────────────────────────────────

/-- Exact numerator identity for `B_max - 1/2`:
    given `(2 - a_bar - r - delta * a_bar * (1 - a_bar * r)) * B_max
           = (1 - delta * a_bar) * (1 - a_bar * r)`,
    `2 * (2 - a_bar - r - delta * a_bar * (1 - a_bar * r)) * (B_max - 1/2)
       = (1 - delta) * a_bar * (1 - a_bar * r) + r * (1 - a_bar)^2`. -/
theorem bmax_minus_half_num (a_bar r delta B_max : Rat)
    (h_bmax :
      (2 - a_bar - r - delta * a_bar * (1 - a_bar * r)) * B_max =
        (1 - delta * a_bar) * (1 - a_bar * r)) :
    2 * (2 - a_bar - r - delta * a_bar * (1 - a_bar * r)) * (B_max - 1 / 2) =
      (1 - delta) * a_bar * (1 - a_bar * r) + r * ((1 - a_bar) * (1 - a_bar)) := by
  grind

/-- Dynamic carry Schur upper bound `B_max(a_bar, r, delta)`. -/
def carryBmax (a_bar r delta : Rat) : Rat :=
  ((1 - delta * a_bar) * (1 - a_bar * r)) /
    (2 - a_bar - r - delta * a_bar * (1 - a_bar * r))

/-- Carry-adjusted Schur-boundary cosine `cos(phi^(lambda)) = (a_bar + r + delta*a_bar*(1 - a_bar*r))/2`. -/
def cosPhiCarry (a_bar r delta : Rat) : Rat :=
  (a_bar + r + delta * a_bar * (1 - a_bar * r)) / 2

/-- Carry-adjusted CARA momentum-covariance residue `Lambda_CARA^(lambda)(a_bar, r) = 2*cos^2 - 1 - r*cos`. -/
def lambdaCARA (a_bar r delta : Rat) : Rat :=
  let c := cosPhiCarry a_bar r delta
  2 * (c * c) - 1 - r * c

/-- Exact rational sign-flip witness (Proposition `prop:inf_horizon_carry`(iii)):
    at `a_bar = 3/4, r = 0, delta = 1`, `cosPhi = 3/4`, `Lambda_CARA = 1/8 > 0`, `B_max = 1/2`;
    at `a_bar = 1/2, r = 0, delta = 0`, `cosPhi = 1/4`, `Lambda_CARA = -7/8 < 0`. -/
theorem lambda_cara_sign_flip_witness :
    cosPhiCarry (3 / 4) 0 1 = 3 / 4 ∧
    lambdaCARA (3 / 4) 0 1 = 1 / 8 ∧
    lambdaCARA (3 / 4) 0 1 > 0 ∧
    carryBmax (3 / 4) 0 1 = 1 / 2 ∧
    cosPhiCarry (1 / 2) 0 0 = 1 / 4 ∧
    lambdaCARA (1 / 2) 0 0 = -7 / 8 ∧
    lambdaCARA (1 / 2) 0 0 < 0 := by
  unfold lambdaCARA cosPhiCarry carryBmax
  decide +kernel

end MachineMarkets.InfiniteHorizonCarry
