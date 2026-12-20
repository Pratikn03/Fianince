import Mathlib

/-!
# Feedback dynamics and anticipating dealers: algebraic cores (Online Supplement Section `app:h1_dynamic`)

Algebraic cores only. Labels refer to Online Supplement Section `app:h1_dynamic`.

* `psi` : coefficients of `1/(1-Γ(z))` for a power series `Γ` with `Γ 0 = 0`;
  `psi_nonneg`, `psi_mono` : coefficientwise positivity and monotonicity (core of Proposition
  `prop:dyn_activation`(ii)).
* `psi_one` : first coefficient `ψ₁ = Γ₁`.
* `sumsq_mono`, `sumsq_gap` : truncated variance multipliers are monotone, with the bound of
  Proposition `prop:dyn_activation`(iii) for every truncation.
* `sandwich_integral` : the closed form of the integral in the budget lower bound of Proposition
  `prop:dyn_activation`(iv) (the Parseval and integral-comparison steps are on paper).
* `ar1_twin_harmless_iff` : exact harmless interval for an AR(1) market and a zero-memory twin
  (Proposition `prop:dyn_firstorder`(ii)).
* `one_group_yule_walker` : the one-group closed-form autocovariances solve the ARMA(2,1)
  Yule--Walker system (Proposition `prop:dyn_activation`(v); stationarity is on paper).
* `dyn_floor` : the dynamic Cauchy--Schwarz floor (Proposition `prop:dyn_floor`).
* `norm_m_antitone` : monotone comparative statics of `‖m‖` in the impact parameter
  (Lemma `lem:dyn_mono`).
* `ceiling_lambda_free`, `kink_g2_lambda_free` : λ-free kink certificate cores
  (Proposition `prop:ant_invariance`(iv) and (v)).
* `preposition_positive` : zero-propagation argument for forward-looking twins, taking the KKT
  conditions as hypotheses (Proposition `prop:ant_preposition`(ii)).

Not formalized: stationarity and convergence in `ℓ¹`, the Parseval step, the first-order
derivative formula of Proposition `prop:dyn_firstorder`, the reduction of class 𝔇 to class 𝔏,
Corollary `cor:dyn_derived`, Propositions `prop:dyn_distfree`, `prop:ant_breach` and
`prop:ant_announce`, existence of the optimum in Proposition `prop:ant_preposition`, and all numbers.
-/

open Finset BigOperators

namespace MFDynamicH1

noncomputable section

/-- `psi G n` is the `n`-th coefficient of `1/(1 - Γ(z))` where `Γ(z) = ∑_{k≥1} G k z^k`. -/
def psi (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k ∈ range (n + 1), G (k + 1) * psi G (n - k)
decreasing_by all_goals omega

theorem psi_zero (G : ℕ → ℝ) : psi G 0 = 1 := by simp [psi]

theorem psi_succ (G : ℕ → ℝ) (n : ℕ) :
    psi G (n + 1) = ∑ k ∈ range (n + 1), G (k + 1) * psi G (n - k) := by
  rw [psi]

theorem psi_one (G : ℕ → ℝ) : psi G 1 = G 1 := by
  rw [psi_succ]; simp [psi_zero]

theorem psi_nonneg (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) : ∀ n, 0 ≤ psi G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [psi_zero]
    | succ n =>
      rw [psi_succ]
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (hG _) (ih _ (by omega))

/-- Coefficientwise monotonicity: if `0 ≤ G ≤ H` coefficientwise then `ψ_G ≤ ψ_H`. -/
theorem psi_mono (G H : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) (hGH : ∀ k, G k ≤ H k) :
    ∀ n, psi G n ≤ psi H n := by
  have hH : ∀ k, 0 ≤ H k := fun k => (hG k).trans (hGH k)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [psi_zero]
    | succ n =>
      rw [psi_succ, psi_succ]
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul (hGH _) (ih _ (by omega)) (psi_nonneg G hG _) (hH _)

/-- Truncated variance multipliers `∑_{j<N} ψ_j²` are monotone. -/
theorem sumsq_mono (G H : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) (hGH : ∀ k, G k ≤ H k) (N : ℕ) :
    ∑ j ∈ range N, (psi G j) ^ 2 ≤ ∑ j ∈ range N, (psi H j) ^ 2 := by
  apply Finset.sum_le_sum
  intro j _
  have h0 := psi_nonneg G hG j
  have h1 := psi_mono G H hG hGH j
  nlinarith

/-- The first-two-terms lower bound of Supplement Proposition `prop:dyn_activation`(iii): for `N ≥ 2`,
`∑_{j<N} ψ_H(j)² - ∑_{j<N} ψ_G(j)² ≥ (H 1)² - (G 1)²`. -/
theorem sumsq_gap (G H : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) (hGH : ∀ k, G k ≤ H k) (N : ℕ)
    (hN : 2 ≤ N) :
    (H 1) ^ 2 - (G 1) ^ 2 ≤
      ∑ j ∈ range N, (psi H j) ^ 2 - ∑ j ∈ range N, (psi G j) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ range N, f j = f 1 + ∑ j ∈ (range N).erase 1, f j := by
    intro f
    rw [Finset.add_sum_erase]
    simp; omega
  rw [hsplit]
  have hrest : 0 ≤ ∑ j ∈ (range N).erase 1, ((psi H j) ^ 2 - (psi G j) ^ 2) := by
    apply Finset.sum_nonneg
    intro j _
    have h0 := psi_nonneg G hG j
    have h1 := psi_mono G H hG hGH j
    nlinarith
  rw [psi_one, psi_one]
  linarith

/-- The integral `(1/π)∫_0^π dω/((1-S)+μω)²` in closed form (algebraic step). -/
theorem sandwich_integral (S μ : ℝ) (hS : S < 1) (hμ : 0 < μ) :
    (1 / (Real.pi * μ)) * (1 / (1 - S) - 1 / (1 - S + Real.pi * μ)) =
      1 / ((1 - S) * (1 - S + Real.pi * μ)) := by
  have hp := Real.pi_pos
  have h1 : (1 - S) ≠ 0 := by linarith
  have h2 : (1 - S + Real.pi * μ) ≠ 0 := by nlinarith
  have h3 : Real.pi * μ ≠ 0 := by positivity
  field_simp
  ring

/-- AR(1) market with persistence `a` and a zero-memory twin of signed weight `c`:
the stationary variance `σ²/(1-(a+κc)²)` does not exceed `σ²/(1-a²)` iff `c ∈ [-2a/κ, 0]`. -/
theorem ar1_twin_harmless_iff (a κ c σ2 : ℝ) (hκ : 0 < κ) (ha : 0 ≤ a) (hσ : 0 < σ2)
    (hA : a ^ 2 < 1) (hB : (a + κ * c) ^ 2 < 1) :
    σ2 / (1 - (a + κ * c) ^ 2) ≤ σ2 / (1 - a ^ 2) ↔ (-2 * a / κ ≤ c ∧ c ≤ 0) := by
  have hA' : 0 < 1 - a ^ 2 := by linarith
  have hB' : 0 < 1 - (a + κ * c) ^ 2 := by linarith
  rw [div_le_div_iff₀ hB' hA', div_le_iff₀ hκ]
  have key : σ2 * (1 - a ^ 2) ≤ σ2 * (1 - (a + κ * c) ^ 2) ↔ κ * c * (2 * a + κ * c) ≤ 0 := by
    constructor
    · intro h
      have h' : 1 - a ^ 2 ≤ 1 - (a + κ * c) ^ 2 := le_of_mul_le_mul_left h hσ
      nlinarith
    · intro h
      apply mul_le_mul_of_nonneg_left _ hσ.le
      nlinarith
  rw [key]
  constructor
  · intro h
    constructor
    · by_contra hlt
      push Not at hlt
      have hc : c < 0 := by nlinarith
      have h1 : κ * c < 0 := mul_neg_of_pos_of_neg hκ hc
      have h2 : 2 * a + κ * c < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
    · by_contra hpos
      push Not at hpos
      have h1 : 0 < κ * c := mul_pos hκ hpos
      have h2 : 0 < 2 * a + κ * c := by linarith
      nlinarith [mul_pos h1 h2]
  · rintro ⟨h1, h2⟩
    have hk2 : 0 ≤ 2 * a + κ * c := by linarith
    have hkc : κ * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le h2
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hkc hk2]

/-- One-group economy, closed-form autocovariances (denominator `D`). -/
def ogD (a r κ w : ℝ) : ℝ :=
  (1 - a * r) * ((1 - a) * (1 - r) - κ * w) * ((1 + a) * (1 + r) + κ * w)
def og0 (a r κ w σ2 : ℝ) : ℝ := σ2 * ((1 - r ^ 2) * (1 - a * r) - 2 * κ * r * w) / ogD a r κ w
def og1 (a r κ w σ2 : ℝ) : ℝ :=
  σ2 * (a ^ 2 * r ^ 3 - a ^ 2 * r - 2 * a * κ * r * w - a * r ^ 2 + a
        - κ ^ 2 * r * w ^ 2 - κ * r ^ 2 * w + κ * w) / ogD a r κ w
def og2 (a r κ w σ2 : ℝ) : ℝ :=
  σ2 * (a ^ 3 * r ^ 3 - a ^ 3 * r + a ^ 2 * κ * r ^ 3 * w - 3 * a ^ 2 * κ * r * w
        - a ^ 2 * r ^ 2 + a ^ 2 - 3 * a * κ ^ 2 * r * w ^ 2 - 2 * a * κ * r ^ 2 * w
        + 2 * a * κ * w - κ ^ 3 * r * w ^ 3 - 2 * κ ^ 2 * r ^ 2 * w ^ 2 + κ ^ 2 * w ^ 2
        - κ * r ^ 3 * w + κ * r * w) / ogD a r κ w

/-- The closed-form autocovariances solve the ARMA(2,1) Yule--Walker system
`γ₀ = φ₁γ₁ + φ₂γ₂ + σ²(1+θψ₁)`, `γ₁ = φ₁γ₀ + φ₂γ₁ + σ²θ`, `γ₂ = φ₁γ₁ + φ₂γ₀`,
with `φ₁ = a+r+κw`, `φ₂ = -ar`, `θ = -r`, `ψ₁ = φ₁+θ`. -/
theorem one_group_yule_walker (a r κ w σ2 : ℝ)
    (h1 : (1 - a * r) ≠ 0) (h2 : (1 - a) * (1 - r) - κ * w ≠ 0)
    (h3 : (1 + a) * (1 + r) + κ * w ≠ 0) :
    og0 a r κ w σ2 = (a + r + κ * w) * og1 a r κ w σ2 + (-(a * r)) * og2 a r κ w σ2
        + σ2 * (1 + (-r) * ((a + r + κ * w) + (-r))) ∧
    og1 a r κ w σ2 = (a + r + κ * w) * og0 a r κ w σ2 + (-(a * r)) * og1 a r κ w σ2
        + σ2 * (-r) ∧
    og2 a r κ w σ2 = (a + r + κ * w) * og1 a r κ w σ2 + (-(a * r)) * og0 a r κ w σ2 := by
  have hD : ogD a r κ w ≠ 0 := by
    unfold ogD; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [og0, og1, og2]
    field_simp
    (try simp only [ogD])
    ring

/-- Dynamic Cauchy--Schwarz floor (Supplement Proposition `prop:dyn_floor`): with effective impact `κ(1-ψ₁)`, twin KKT
`ι - μ ≤ κ(1-ψ₁)⟨s,m⟩` and Cauchy--Schwarz `⟨s,m⟩² ≤ ‖s‖²‖m‖²`,
`‖ψ‖²(σ_n² + κ²‖m‖²) ≥ ‖ψ‖²(σ_n² + (ι-μ)²/((1-ψ₁)²‖s‖²))`. -/
theorem dyn_floor (κ ψ1 P2 σn2 ι μ sm ss mm : ℝ) (hκ : 0 < κ) (hψ : ψ1 < 1)
    (hP : 0 ≤ P2) (hss : 0 < ss) (hcs : sm ^ 2 ≤ ss * mm)
    (hkkt : ι - μ ≤ κ * (1 - ψ1) * sm) (hpos : 0 ≤ ι - μ) :
    P2 * (σn2 + (ι - μ) ^ 2 / ((1 - ψ1) ^ 2 * ss)) ≤ P2 * (σn2 + κ ^ 2 * mm) := by
  apply mul_le_mul_of_nonneg_left _ hP
  have h1 : 0 < 1 - ψ1 := by linarith
  have hden : 0 < (1 - ψ1) ^ 2 * ss := by positivity
  have hsm : 0 ≤ κ * (1 - ψ1) * sm := le_trans hpos hkkt
  have hsq : (ι - μ) ^ 2 ≤ (κ * (1 - ψ1) * sm) ^ 2 := by
    exact pow_le_pow_left₀ hpos hkkt 2
  have hsq2 : (κ * (1 - ψ1) * sm) ^ 2 ≤ κ ^ 2 * (1 - ψ1) ^ 2 * (ss * mm) := by
    have : (κ * (1 - ψ1) * sm) ^ 2 = κ ^ 2 * (1 - ψ1) ^ 2 * sm ^ 2 := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left hcs
    positivity
  have key : (ι - μ) ^ 2 / ((1 - ψ1) ^ 2 * ss) ≤ κ ^ 2 * mm := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-- Monotone comparative statics (Supplement Lemma `lem:dyn_mono`): if `v₁` minimizes `Φ_{λ₁}` and `v₂` minimizes
`Φ_{λ₂}` where `Φ_λ(v) = C(v) + (λ/2)‖m(v)‖² - L(v)`, and `λ₁ < λ₂`, then `‖m₂‖² ≤ ‖m₁‖²`. -/
theorem norm_m_antitone (C1 C2 n1 n2 L1 L2 l1 l2 : ℝ)
    (h1 : C1 + l1 / 2 * n1 - L1 ≤ C2 + l1 / 2 * n2 - L2)
    (h2 : C2 + l2 / 2 * n2 - L2 ≤ C1 + l2 / 2 * n1 - L1) (hl : l1 < l2) : n2 ≤ n1 := by
  have : (l2 - l1) * (n2 - n1) ≤ 0 := by nlinarith
  by_contra h
  push Not at h
  have : 0 < (l2 - l1) * (n2 - n1) := mul_pos (by linarith) (by linarith)
  linarith

/-- λ-free ceiling (Supplement Proposition `prop:ant_invariance`(iv)): `g = ι - λ q` with `λ ≥ 0`, `q ≥ 0` gives `g ≤ ι`. -/
theorem ceiling_lambda_free (ι lam q : ℝ) (hl : 0 ≤ lam) (hq : 0 ≤ q) : ι - lam * q ≤ ι := by
  nlinarith

/-- λ-free twin margin under the incumbent kink (Supplement Proposition `prop:ant_invariance`(v)): if the incumbent's
interior first-order condition is `φ - λ w₁ = θ₁` then the copycat's marginal profit
`c(φ - λ w₁)` equals `c θ₁` whatever `λ`. -/
theorem kink_g2_lambda_free (c φ lam w1 θ1 : ℝ) (hfoc : φ - lam * w1 = θ1) :
    c * (φ - lam * w1) = c * θ1 := by rw [hfoc]

/-- Zero propagation for a forward-looking twin with quadratic adjustment cost
(Supplement Proposition `prop:ant_preposition`(ii)).
Hypotheses are the KKT conditions at coordinates with `w t = 0`:
before the effective date `Te` the marginal value is `β^t k w(t-1) + β^(t+1) k w(t+1)`;
from `Te` on it is (after dividing by `β^t > 0`) `(g-θ) + k w(t-1) + β k w(t+1)`.
If `θ < g`, then `w t > 0` for every `t ≥ T`. -/
theorem preposition_positive (w : ℕ → ℝ) (β k g θ : ℝ) (T Te : ℕ)
    (hβ : 0 < β) (hk : 0 < k) (hgt : θ < g) (hw : ∀ t, 0 ≤ w t)
    (hpre : ∀ t, T ≤ t → t < Te → w t = 0 →
      β ^ t * k * w (t - 1) + β ^ (t + 1) * k * w (t + 1) ≤ 0)
    (hpost : ∀ t, Te ≤ t → w t = 0 → (g - θ) + k * w (t - 1) + β * k * w (t + 1) ≤ 0) :
    ∀ t, T ≤ t → 0 < w t := by
  -- step: a zero before Te forces a zero at the next date
  have step : ∀ t, T ≤ t → t < Te → w t = 0 → w (t + 1) = 0 := by
    intro t hT ht h0
    have h := hpre t hT ht h0
    have a1 : 0 ≤ β ^ t * k * w (t - 1) := by
      have := hw (t - 1); positivity
    have a2 : 0 ≤ β ^ (t + 1) * k * w (t + 1) := by
      have := hw (t + 1); positivity
    have a3 : β ^ (t + 1) * k * w (t + 1) = 0 := by linarith
    have hb : β ^ (t + 1) * k ≠ 0 := by positivity
    rcases mul_eq_zero.mp a3 with h' | h'
    · exact absurd h' hb
    · exact h'
  -- a zero at or after Te is impossible
  have nozero_post : ∀ t, Te ≤ t → w t ≠ 0 := by
    intro t ht h0
    have h := hpost t ht h0
    have a1 : 0 ≤ k * w (t - 1) := mul_nonneg hk.le (hw _)
    have a2 : 0 ≤ β * k * w (t + 1) := by have := hw (t + 1); positivity
    linarith
  intro t hT
  rcases lt_or_eq_of_le (hw t) with hpos | hzero
  · exact hpos
  · exfalso
    have h0 : w t = 0 := hzero.symm
    by_cases hlt : t < Te
    · -- propagate the zero up to Te
      have prop : ∀ j, t + j ≤ Te → w (t + j) = 0 := by
        intro j
        induction j with
        | zero => intro _; simpa using h0
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hnext := step (t + j) (by omega) (by omega) hprev
          have e : t + (j + 1) = t + j + 1 := by omega
          rw [e]
          exact hnext
      have hTe0 := prop (Te - t) (by omega)
      have : t + (Te - t) = Te := by omega
      rw [this] at hTe0
      exact nozero_post Te le_rfl hTe0
    · exact nozero_post t (by omega) h0

end

end MFDynamicH1

#print axioms MFDynamicH1.psi_nonneg
#print axioms MFDynamicH1.psi_mono
#print axioms MFDynamicH1.psi_one
#print axioms MFDynamicH1.sumsq_mono
#print axioms MFDynamicH1.sumsq_gap
#print axioms MFDynamicH1.sandwich_integral
#print axioms MFDynamicH1.ar1_twin_harmless_iff
#print axioms MFDynamicH1.one_group_yule_walker
#print axioms MFDynamicH1.dyn_floor
#print axioms MFDynamicH1.norm_m_antitone
#print axioms MFDynamicH1.ceiling_lambda_free
#print axioms MFDynamicH1.kink_g2_lambda_free
#print axioms MFDynamicH1.preposition_positive
#print axioms MFDynamicH1.psi_zero
#print axioms MFDynamicH1.psi_succ
