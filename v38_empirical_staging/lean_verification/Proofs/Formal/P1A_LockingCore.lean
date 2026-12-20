import Mathlib

/-!
# Elementary real-arithmetic steps of the locking characterisation
(Online Supplement Section "Locking sets of arbitrary signal classes, and intrinsic kinks")

Covered (finite real algebra only):
* `rinf_wakes`: under (R_inf, +), a kink with `a < gbar` fails to lock an almost one-signed,
  almost-`gbar` twin once `ε (1 + b) < gbar - a`;
* `rinf_fail_locks`: if (R_inf, +) fails at `ε ∈ (0, min 1 gbar]`, the kink `(gbar - ε, gbar / ε)`
  locks every twin of normalized profitability at most `gbar`;
* `mean_zero_margin`, `mean_zero_lock_iff`: in mean-zero classes the margin is `(a+b)/2 · E|s|`;
* `sum_lower`, `symmetric_least`: the symmetrised lower bound and the symmetric least fee;
* `osc_bound`: `⟨s,ρ⟩ ≤ (sup ρ - inf ρ) E|s| / 2` for mean-zero `s` (given the two one-sided bounds);
* `intrinsic_R`, `sign_pair_jump`: intrinsic-kink algebra.

Not covered: limits, dominated convergence, the directional-derivative formula, the
intermediate-value step and every measure-theoretic statement; these are on paper only.
-/

namespace P1A

theorem rinf_wakes (a b π γ g ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hπ1 : π ≤ 1)
    (h1 : 1 - π ≤ ε) (h2 : g - ε ≤ γ) (h3 : ε * (1 + b) < g - a) :
    a * π + b * (1 - π) < γ := by
  have e1 : a * π ≤ a := by nlinarith
  have e2 : b * (1 - π) ≤ b * ε := by nlinarith
  nlinarith

theorem rinf_fail_locks (a b π γ g ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεg : ε ≤ g)
    (ha : a = g - ε) (hb : b = g / ε) (hγ : γ ≤ g) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (h : ε < 1 - π ∨ γ < a) :
    γ ≤ a * π + b * (1 - π) := by
  have hg : 0 < g := lt_of_lt_of_le hε hεg
  have hbε : b * ε = g := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hba : a ≤ b := by
    have : g ≤ g / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    rw [ha, hb]; linarith
  rcases h with h | h
  · have : b * ε ≤ b * (1 - π) := mul_le_mul_of_nonneg_left (le_of_lt h) hb0
    nlinarith [mul_nonneg ha0 hπ0]
  · have : a * (1 - π) ≤ b * (1 - π) := mul_le_mul_of_nonneg_right hba (by linarith)
    nlinarith

theorem mean_zero_margin (a b sp sm : ℝ) (h : sp = sm) :
    a * sp + b * sm = (a + b) / 2 * (sp + sm) := by
  subst h; ring

theorem mean_zero_lock_iff (a b g μ : ℝ) (hμ : 0 < μ) :
    g * μ ≤ (a + b) / 2 * μ ↔ 2 * g ≤ a + b := by
  constructor
  · intro h
    have := le_of_mul_le_mul_right h hμ
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ)

theorem sum_lower (a b γ u t1 t2 : ℝ) (hu : 0 ≤ u) (hJ : 2 * γ ≤ a + b)
    (h1 : a * u ≤ t1) (h2 : b * u ≤ t2) : 2 * γ * u ≤ t1 + t2 := by
  nlinarith

theorem symmetric_least (a γ : ℝ) (h : 2 * γ ≤ a + a) : γ ≤ a := by linarith

theorem osc_bound (M m sp sm r : ℝ) (heq : sp = sm)
    (hr : r ≤ M * sp - m * sm) : r ≤ (M - m) / 2 * (sp + sm) := by
  subst heq; nlinarith

theorem intrinsic_R (a cp g μ : ℝ) (hμ : 0 < μ) :
    g * μ ≤ (a + cp) * μ ↔ g - cp ≤ a := by
  constructor
  · intro h
    have := le_of_mul_le_mul_right h hμ
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ)

theorem sign_pair_jump (a b ck g : ℝ) (h1 : g ≤ a + ck) (h2 : g ≤ b - ck) : 2 * g ≤ a + b := by
  linarith

end P1A

#print axioms P1A.rinf_wakes
#print axioms P1A.rinf_fail_locks
#print axioms P1A.osc_bound
