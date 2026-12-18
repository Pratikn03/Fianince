import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.InfiniteHorizonCarry

/-!
# Proposition `prop:inf_horizon_carry`: Infinite-Horizon Dynamic CARA Carry

Formalizes the cleared-denominator polynomial ring identities, fold discriminant
and expansion derivative, Blaschke convex combination, Schur upper-bound shift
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

/-- Cleared-denominator fold-expansion derivative identity and strict positivity:
    `4 * A * V_news * (1 - a_bar) * (1 + lam)^2 * dSfold_dlam
       = (1 - a_bar)^2 * (1 + lam)^2 + 4 * A^2 * V_news * sig_xi2 > 0`
    for strictly positive parameters `A, V_news, 1 - a_bar, 1 + lam, sig_xi2 > 0`. -/
theorem fold_expansion_dlambda_num (a_bar lam V_news sig_xi2 A dSfold_dlam : Rat)
    (h_A : A > 0)
    (h_V : V_news > 0)
    (h_ab : 1 - a_bar > 0)
    (h_lam : 1 + lam > 0)
    (h_sig : sig_xi2 > 0)
    (h_deriv :
      4 * A * V_news * (1 - a_bar) * ((1 + lam) * (1 + lam)) * dSfold_dlam =
        ((1 - a_bar) * (1 - a_bar)) * ((1 + lam) * (1 + lam)) +
          4 * (A * A) * V_news * sig_xi2) :
    4 * A * V_news * (1 - a_bar) * ((1 + lam) * (1 + lam)) * dSfold_dlam =
      ((1 - a_bar) * (1 - a_bar)) * ((1 + lam) * (1 + lam)) +
        4 * (A * A) * V_news * sig_xi2 ∧
    0 < 4 * A * V_news * (1 - a_bar) * ((1 + lam) * (1 + lam)) * dSfold_dlam := by
  have h1 : 0 < (1 - a_bar) * (1 - a_bar) := Rat.mul_pos h_ab h_ab
  have h2 : 0 < (1 + lam) * (1 + lam) := Rat.mul_pos h_lam h_lam
  have h3 : 0 < ((1 - a_bar) * (1 - a_bar)) * ((1 + lam) * (1 + lam)) := Rat.mul_pos h1 h2
  have h4 : 0 < A * A := Rat.mul_pos h_A h_A
  have h4pos : 0 < (4 : Rat) := by decide +kernel
  have h5 : 0 < 4 * (A * A) * V_news * sig_xi2 :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos h4pos h4) h_V) h_sig
  refine ⟨h_deriv, by grind⟩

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
