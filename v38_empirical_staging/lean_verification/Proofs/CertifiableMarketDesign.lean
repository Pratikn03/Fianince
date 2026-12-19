/-
  CertifiableMarketDesign.lean — Lean 4.34.1 (Init / Rat only, complete kernel proofs)
  Rational arithmetic around the Section 2 netting and deadband formulas of the paper.
  Scope: these lemmas take the closed-form netted half-width p0 * mu_y (Theorem 2.7(i) of the
  paper, proved there by dominated convergence) as a DEFINITION and check arithmetic about it:
    1. the half-width and netted deadband vanish at p0 = 0;
    2. p0 = 1 recovers the gross deadband;
    3. the deadband-loss identity (1 - p0) * tau1 * mu_y and strict shrinkage for p0 < 1;
    4. a fee rate of at least M / mu_y gives a gross deadband of at least M;
    5. a rational benchmark witness.
  Nothing here proves Theorems 2.5-2.8 (Clarke subdifferentials, dominated convergence, the trilemma).
-/

import Init.GrindInstances.Ring.Rat

namespace CertifiableMarketDesign

/-- Closed-form netted half-width p0 * mu_y, taken here as a definition. Theorem 2.7(i) of the paper
    shows it equals the Clarke half-width of E[|u0 + w*y|] at w = 0 when P(u0 = 0) = p0 and
    E[|y| | u0 = 0] = mu_y; that analytic step is not formalized. -/
def clarkeHalfWidth (p0 mu_y : Rat) : Rat := p0 * mu_y

/-- Effective gross-flow L1 deadband barrier for a sleeve with E[|y|] = mu_y
    under linear fee rate tau1. -/
def grossDeadband (tau1 mu_y : Rat) : Rat := tau1 * mu_y

/-- Effective netted-flow L1 deadband barrier under background zero-atom mass p0. -/
def nettedDeadband (tau1 p0 mu_y : Rat) : Rat := tau1 * clarkeHalfWidth p0 mu_y

/-- Theorem 1 (Atom-Zero Kink Annihilation):
    Whenever the background flow has no atom at zero (p0 = 0), the Clarke
    subdifferential half-width and netted deadband vanish identically. -/
theorem continuous_background_annihilates_kink (tau1 mu_y : Rat) :
    clarkeHalfWidth 0 mu_y = 0 ∧ nettedDeadband tau1 0 mu_y = 0 := by
  simp [clarkeHalfWidth, nettedDeadband]

/-- Theorem 2 (Standalone Limit Restoration):
    When p0 = 1 (pure standalone sleeve, u0 = 0 a.s.), the netted deadband
    recovers the exact gross-flow deadband. -/
theorem standalone_recovers_gross_deadband (tau1 mu_y : Rat) :
    nettedDeadband tau1 1 mu_y = grossDeadband tau1 mu_y := by
  simp [nettedDeadband, clarkeHalfWidth, grossDeadband]

/-- Theorem 3 (Exact Kink-Loss Identity Under Partial Netting):
    The loss in deadband barrier from netting against a background desk with
    zero-atom mass p0 equals (1 - p0) * tau1 * mu_y. -/
theorem netting_deadband_loss_identity (tau1 p0 mu_y : Rat) :
    grossDeadband tau1 mu_y - nettedDeadband tau1 p0 mu_y = (1 - p0) * (tau1 * mu_y) := by
  unfold grossDeadband nettedDeadband clarkeHalfWidth
  grind

/-- Theorem 4 (Monotone Shrinkage of Netted Deadband):
    If 0 <= p0 < 1, tau1 > 0, and mu_y > 0, then nettedDeadband < grossDeadband. -/
theorem netting_strictly_shrinks_deadband
    (tau1 p0 mu_y : Rat)
    (ht : 0 < tau1) (hm : 0 < mu_y) (hp : p0 < 1) :
    nettedDeadband tau1 p0 mu_y < grossDeadband tau1 mu_y := by
  have h1 : 0 < 1 - p0 := by grind
  have h2 : 0 < tau1 * mu_y := Rat.mul_pos ht hm
  have h3 : 0 < (1 - p0) * (tau1 * mu_y) := Rat.mul_pos h1 h2
  have hid := netting_deadband_loss_identity tau1 p0 mu_y
  grind

/-- Theorem 5 (Dormancy-Proof Sufficiency):
    For signal scale mu_y > 0, a fee rate at least M / mu_y gives
    grossDeadband tau1 mu_y >= M. -/
theorem gross_deadband_dormancy_sufficient
    (tau1 mu_y M : Rat)
    (hm : 0 < mu_y) (h_tau : M / mu_y ≤ tau1) :
    M ≤ grossDeadband tau1 mu_y := by
  unfold grossDeadband
  have hne : mu_y ≠ 0 := by grind
  have e : M = (M / mu_y) * mu_y := by grind
  have : (M / mu_y) * mu_y ≤ tau1 * mu_y := Rat.mul_le_mul_of_nonneg_right h_tau (by grind)
  grind

/-- Theorem 6 (Rational Witness for Benchmark Calibration):
    At tau1 = 13/20 (0.65), mu_y = 708/1000 (0.708), and M = 2/5 (0.40):
    gross deadband (0.4602) exceeds M (0.40), whereas netted deadband at p0 = 1/4
    (0.11505) and p0 = 0 (0) both fall strictly below M. -/
theorem benchmark_separation_witness :
    (2 / 5 : Rat) < grossDeadband (13 / 20) (708 / 1000) ∧
    nettedDeadband (13 / 20) (1 / 4) (708 / 1000) < (2 / 5 : Rat) ∧
    nettedDeadband (13 / 20) 0 (708 / 1000) = 0 := by
  unfold nettedDeadband clarkeHalfWidth grossDeadband
  refine ⟨?_, ?_, ?_⟩ <;> grind

end CertifiableMarketDesign
