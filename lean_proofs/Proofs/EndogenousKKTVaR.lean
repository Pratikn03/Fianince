import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.EndogenousKKTVaR

/-!
# Proposition `prop:endog_kkt_var`: Endogenous Complementary-Slackness VaR Equilibrium
& Pure-Dealer VaR-Spiral Impossibility (Paper 1 v34)

Formalizes the core algebraic identities, global Schur-stability denominator inequality,
KKT multiplier clearing identities, and baseline rational witness for Proposition
`prop:endog_kkt_var` over `Rat` with zero external dependencies and complete proofs.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Pure-Dealer VaR-Spiral Impossibility Identities
-- ─────────────────────────────────────────────────────────────────────────────

/-- Calm-branch pure-dealer fixed-point quadratic:
    q(k, A_eff) = (A_eff * sig_xi2 + (1 - a_bar) * S1) * k^2 - (1 - a_bar) * k + A_eff * V_news. -/
def pureDealerQuad (a_bar S1 V_news sig_xi2 k A_eff : Rat) : Rat :=
  (A_eff * sig_xi2 + (1 - a_bar) * S1) * (k * k) - (1 - a_bar) * k + A_eff * V_news

/-- Exact polynomial numerator identity for dV/dk of V(k) = (V_news + k^2 * sig_xi2) / (1 - k * S1)^2:
    2*k*sig_xi2*(1 - k*S1) + 2*S1*(V_news + k*k*sig_xi2) = 2*(k*sig_xi2 + S1*V_news). -/
theorem pure_dealer_dV_dk_num (k sig_xi2 S1 V_news : Rat) :
    2 * k * sig_xi2 * (1 - k * S1) + 2 * S1 * (V_news + k * k * sig_xi2) =
    2 * (k * sig_xi2 + S1 * V_news) := by
  grind

/-- Exact partial derivative of the calm-branch pure-dealer quadratic with respect to A_eff:
    since q(k, A_eff) is affine in A_eff, its exact difference quotient over any increment dA
    equals dA * (V_news + k^2 * sig_xi2), and for unit increment equals V_news + k^2 * sig_xi2. -/
theorem pure_dealer_quad_dA_num (a_bar S1 V_news sig_xi2 k A_eff dA : Rat) :
    pureDealerQuad a_bar S1 V_news sig_xi2 k (A_eff + dA) -
      pureDealerQuad a_bar S1 V_news sig_xi2 k A_eff =
      dA * (V_news + k * k * sig_xi2) ∧
    pureDealerQuad a_bar S1 V_news sig_xi2 k (A_eff + 1) -
      pureDealerQuad a_bar S1 V_news sig_xi2 k A_eff =
      V_news + k * k * sig_xi2 := by
  unfold pureDealerQuad
  refine ⟨by grind, by grind⟩

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Elastic Outside-Liquidity Clearing & Global Schur Bound (B_M < 1/2)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Cleared-denominator elastic clearing identity:
    if kappa * (1 - a_bar + m * S1) = m (i.e., kappa(m) = m / (1 - a_bar + m * S1)),
    then (1 - kappa * S1) * (1 - a_bar + m * S1) = 1 - a_bar
    and kappa * (1 - a_bar) = m * (1 - kappa * S1). -/
theorem elastic_clearing_identity (kappa a_bar m S1 : Rat)
    (h_kap : kappa * (1 - a_bar + m * S1) = m) :
    (1 - kappa * S1) * (1 - a_bar + m * S1) = 1 - a_bar ∧
    kappa * (1 - a_bar) = m * (1 - kappa * S1) := by
  refine ⟨by grind, by grind⟩

/-- Global calm-branch Schur denominator inequality:
    2 * m * S1 < 1 - a_bar + m * S1 whenever m * eta < 1, S1 < eta * (1 - a_bar),
    eta > 0, m > 0, S1 >= 0, and 1 - a_bar > 0.
    Equivalently B_M(m) = m * S1 / (1 - a_bar + m * S1) < 1/2 globally for all A_eff > 0. -/
theorem elastic_calm_schur_denom_ineq (a_bar S1 m eta : Rat)
    (h_meta : m * eta < 1)
    (h_S1 : S1 < eta * (1 - a_bar))
    (_h_eta : eta > 0)
    (h_m : m > 0)
    (_h_S1_nn : S1 ≥ 0)
    (h_ab : 1 - a_bar > 0) :
    2 * m * S1 < 1 - a_bar + m * S1 := by
  have h1 : 0 < eta * (1 - a_bar) - S1 := by grind
  have h2 : 0 < m * (eta * (1 - a_bar) - S1) := Rat.mul_pos h_m h1
  have h3 : 0 < 1 - m * eta := by grind
  have h4 : 0 < (1 - m * eta) * (1 - a_bar) := Rat.mul_pos h3 h_ab
  have h_id : (1 - a_bar + m * S1) - 2 * m * S1 =
      (1 - m * eta) * (1 - a_bar) + m * (eta * (1 - a_bar) - S1) := by grind
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Endogenous KKT Multiplier Clearing Identities
-- ─────────────────────────────────────────────────────────────────────────────

/-- Cleared-denominator KKT multiplier clearing identity:
    if A_eff * (V * (1 - eta * m)) = m, then
    A_eff * V = m * (1 + eta * A_eff * V) and 1 = (1 - eta * m) * (1 + eta * A_eff * V). -/
theorem kkt_multiplier_clearing_identity (A_eff V eta m : Rat)
    (h_kkt : A_eff * (V * (1 - eta * m)) = m) :
    A_eff * V = m * (1 + eta * A_eff * V) ∧
    1 = (1 - eta * m) * (1 + eta * A_eff * V) := by
  refine ⟨by grind, by grind⟩

-- ─────────────────────────────────────────────────────────────────────────────
-- 4. Baseline Rational Witness (Exact KKT Checkpoints & Monotonicity)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Elastic price-impact coefficient kappa(m) = m / (1 - a_bar + m * S1). -/
def kktKappa (a_bar S1 m : Rat) : Rat :=
  m / (1 - a_bar + m * S1)

/-- Calm-branch Schur factor 1 - B_M(m) = (1 - a_bar) / (1 - a_bar + m * S1). -/
def kktOneMinusBM (a_bar S1 m : Rat) : Rat :=
  (1 - a_bar) / (1 - a_bar + m * S1)

/-- Endogenous feedback share B_M(m) = kappa(m) * S1. -/
def kktBM (a_bar S1 m : Rat) : Rat :=
  kktKappa a_bar S1 m * S1

/-- Endogenous return variance V(m) = (V_news + kappa(m)^2 * sig_xi2) / (1 - B_M(m))^2. -/
def kktVariance (a_bar V_news sig_xi2 S1 m : Rat) : Rat :=
  let kap := kktKappa a_bar S1 m
  let omb := kktOneMinusBM a_bar S1 m
  (V_news + kap * kap * sig_xi2) / (omb * omb)

/-- Dealer liquidity share theta_D(m) = 1 - eta * m. -/
def kktThetaD (eta m : Rat) : Rat :=
  1 - eta * m

/-- Dealer VaR utilization U(m) = V(m) * theta_D(m)^2. -/
def kktVarUtil (a_bar V_news sig_xi2 S1 eta m : Rat) : Rat :=
  let th := kktThetaD eta m
  kktVariance a_bar V_news sig_xi2 S1 m * (th * th)

/-- Effective dealer risk aversion A_eff(m) = m / (V(m) * theta_D(m)). -/
def kktAeff (a_bar V_news sig_xi2 S1 eta m : Rat) : Rat :=
  m / (kktVariance a_bar V_news sig_xi2 S1 m * kktThetaD eta m)

/-- Endogenous KKT VaR shadow price lam_VaR(m) = (A_eff(m) - A0) / 2. -/
def kktLamVaR (a_bar V_news sig_xi2 S1 A0 eta m : Rat) : Rat :=
  (kktAeff a_bar V_news sig_xi2 S1 eta m - A0) / 2

/-- Exact rational witness at baseline calibration
    a_bar = 1/2, V_news = 1/4, sig_xi2 = 1/4, S1 = 2/5, A = 3/20, eta = 1:
    1. B_M_inf = 4/9 < 1/2 and S1 < eta * (1 - a_bar).
    2. Exact rational brackets certify the binding KKT roots at c_cap = 24/100
       (m1 in (216/1000, 217/1000)) and c_cap = 10/100 (m2 in (697/1000, 698/1000)).
    3. Strict monotonicity holds across the two binding checkpoints:
       0 < lam_VaR(m1) < lam_VaR(m2), kappa(m1) < kappa(m2),
       V(m1) < V(m2), theta_D(m2) < theta_D(m1), and B_M < 1/2 at both checkpoints. -/
theorem kkt_baseline_rational_witness :
    let a_bar   : Rat := 1 / 2
    let V_news  : Rat := 1 / 4
    let sig_xi2 : Rat := 1 / 4
    let S1      : Rat := 2 / 5
    let A0      : Rat := 3 / 20
    let eta     : Rat := 1
    let B_M_inf : Rat := S1 / (eta * (1 - a_bar) + S1)
    let c1      : Rat := 24 / 100
    let c2      : Rat := 10 / 100
    let m1_lo   : Rat := 216 / 1000
    let m1_hi   : Rat := 217 / 1000
    let m2_lo   : Rat := 697 / 1000
    let m2_hi   : Rat := 698 / 1000
    B_M_inf = 4 / 9 ∧
    B_M_inf < 1 / 2 ∧
    S1 < eta * (1 - a_bar) ∧
    kktVarUtil a_bar V_news sig_xi2 S1 eta m1_lo > c1 ∧
    kktVarUtil a_bar V_news sig_xi2 S1 eta m1_hi < c1 ∧
    kktVarUtil a_bar V_news sig_xi2 S1 eta m2_lo > c2 ∧
    kktVarUtil a_bar V_news sig_xi2 S1 eta m2_hi < c2 ∧
    kktLamVaR a_bar V_news sig_xi2 S1 A0 eta m1_hi > 0 ∧
    kktLamVaR a_bar V_news sig_xi2 S1 A0 eta m1_hi < kktLamVaR a_bar V_news sig_xi2 S1 A0 eta m2_hi ∧
    kktKappa a_bar S1 m1_hi < kktKappa a_bar S1 m2_hi ∧
    kktVariance a_bar V_news sig_xi2 S1 m1_hi < kktVariance a_bar V_news sig_xi2 S1 m2_hi ∧
    kktThetaD eta m2_hi < kktThetaD eta m1_hi ∧
    kktBM a_bar S1 m1_hi < 1 / 2 ∧
    kktBM a_bar S1 m2_hi < 1 / 2 := by
  unfold kktLamVaR kktAeff kktVarUtil kktThetaD kktVariance kktBM kktOneMinusBM kktKappa
  decide +kernel

end MachineMarkets.EndogenousKKTVaR
