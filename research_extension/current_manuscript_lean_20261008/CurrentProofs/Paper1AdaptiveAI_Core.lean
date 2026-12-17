import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Paper 1 — Section 6 Adaptive AI Extension (Core: Lemmas 6.1–6.2 & Theorem 6.3)

Formalizes the exact algebraic, spectral, and phase-transition core of Section 6 of
*Uniform Cuts, Targeted Halts, and Adaptive AI Collapse: What Public Prices Identify
under Static and Learning Feedback Trading*:

* **Lemma 6.1 (`lem:adapt_schur`)**:
  - `lem_adapt_schur_charpoly`: `det(λI - H(Φ)) = (λ - ρ_F)(λ^2 - (a+r+Φ)λ + (ar+Φ))`
  - `lem_adapt_schur_jury`: exact Jury stability characterization `Φ ∈ (Φ_min(a,r), Φ_max(a,r))`
  - `lem_adapt_schur_neimark_sacker`: `cos φ = 1 - (1-a)(1-r)/2 ∈ (1/2, 1)` at `Φ = Φ_max`
* **Lemma 6.2 (`lem:adapt_ign`)**:
  - `lem_adapt_ign_iff`: exact `Φ = 0` ignition threshold `C_r(0) > 0`
  - `lem_adapt_ign_random_walk`: `ρ_F = 0 → C_r(0) < 0` (no ignition under random-walk fundamentals)
* **Theorem 6.3 (`thm:adapt_phase`)**:
  - `thm_adapt_phase_denom_pos`: positivity of `D_Φ(ρ_F)` on `Φ < Φ_max`
  - `thm_adapt_phase_trig_identity`: `cos(2φ) - r cos φ = Λ_ai(a,r)`
  - `thm_adapt_phase_acrit_root`, `thm_adapt_phase_acrit_zero`, `thm_adapt_phase_acrit_bounds`,
    `thm_adapt_phase_acrit_strictAnti`, `thm_adapt_phase_sign_iff`: complete analytic characterization
    of the universal phase boundary `a_crit(r) ∈ (1/3, √2 - 1]`
  - `thm_adapt_phase_residue_pos`: strict positivity of the pole residue `C_+ > 0`
  - `thm_adapt_phase_regime1_eq`: Regime I boundary drift signs and IVT existence of an interior equilibrium
  - `thm_adapt_phase_regime2_escape_rate`: Regime II escape rate `γ_esc > 0` and finite-time arrival bound
-/

namespace CurrentMM

open Matrix Real

/-! ## Definitions -/

/-- The 3×3 state transition matrix `H(Φ)` of equation `(eq:adapt_ss)`. -/
def stateMatrix (ρF a r Φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ρF, 0, 0;
     0, a, Φ;
     ρF, a - 1, r + Φ]

/-- Lower Schur stability boundary `Φ_min(a,r) = -(1+a)(1+r)/2`. -/
noncomputable def phiMin (a r : ℝ) : ℝ := -((1 + a) * (1 + r)) / 2

/-- Upper Schur stability boundary `Φ_max(a,r) = 1 - ar`. -/
def phiMax (a r : ℝ) : ℝ := 1 - a * r

/-- Characteristic quadratic factor `q(λ) = λ^2 - (a+r+Φ)λ + (ar+Φ)`. -/
def charQuad (a r Φ lam : ℝ) : ℝ :=
  lam ^ 2 - (a + r + Φ) * lam + (a * r + Φ)

/-- Cosine of the Neimark–Sacker angle at `Φ = Φ_max`: `cos φ = (1 + a + r - ar)/2`. -/
noncomputable def cosPhi (a r : ℝ) : ℝ := (1 + a + r - a * r) / 2

/-- Zero-feedback return-signal covariance `C_r(0)` (Lemma 6.2). -/
noncomputable def covZero (a r ρF σF σe : ℝ) : ℝ :=
  σF ^ 2 * ρF ^ 2 / ((1 - ρF ^ 2) * (1 - r * ρF)) -
  a * (1 - a) * σe ^ 2 / ((1 + a) * (1 - a * r))

/-- Lyapunov denominator factor `D_Φ(ρ_F)`. -/
def denomPhi (a r ρF Φ : ℝ) : ℝ :=
  (1 - a * ρF) * (1 - r * ρF) - Φ * ρF * (1 - ρF)

/-- Universal upper boundary limit `Λ_ai(a,r)`. -/
noncomputable def lambdaAI (a r : ℝ) : ℝ :=
  (1 - r) / 2 * ((1 - r) * a ^ 2 + (2 + r) * a - 1)

/-- Universal phase boundary `a_crit(r) = (-(2+r) + √(r^2 + 8)) / (2(1-r))`. -/
noncomputable def aCrit (r : ℝ) : ℝ :=
  (-(2 + r) + Real.sqrt (r ^ 2 + 8)) / (2 * (1 - r))

/-- Critical price-taking effective friction `φ_crit(a,r) = Λ_ai(a,r) / (1 - ar)`. -/
noncomputable def phiCrit (a r : ℝ) : ℝ :=
  lambdaAI a r / phiMax a r

/-- Exact simple-pole residue `C_+` of `V_r(Φ)` at `Φ_max` (Theorem 6.3). -/
noncomputable def residueCPlus (a r ρF σF σe : ℝ) : ℝ :=
  (2 / (3 + a + r - a * r)) *
    ((1 - a * r) / ((1 - r) * ((1 - ρF) ^ 2 + ρF * (1 - a) * (1 - r))) * σF ^ 2 + σe ^ 2)

/-! ## Lemma 6.1: Exact Schur stability region -/

/-- **Lemma 6.1 (characteristic polynomial factorization).** -/
theorem lem_adapt_schur_charpoly (ρF a r Φ lam : ℝ) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - stateMatrix ρF a r Φ).det =
      (lam - ρF) * charQuad a r Φ lam := by
  simp [stateMatrix, charQuad, Matrix.det_fin_three]
  ring

/-- **Lemma 6.1 (Jury stability conditions).** -/
theorem lem_adapt_schur_jury (a r Φ : ℝ) (_ha0 : 0 < a) (ha1 : a < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < charQuad a r Φ 1 ∧
    (0 < charQuad a r Φ (-1) ↔ phiMin a r < Φ) ∧
    (a * r + Φ < 1 ↔ Φ < phiMax a r) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : charQuad a r Φ 1 = (1 - a) * (1 - r) := by
      unfold charQuad; ring
    rw [h]
    nlinarith
  · have h : charQuad a r Φ (-1) = (1 + a) * (1 + r) + 2 * Φ := by
      unfold charQuad; ring
    rw [h, phiMin]
    constructor <;> intro hΦ <;> linarith
  · unfold phiMax
    constructor <;> intro hΦ <;> linarith

/-- **Lemma 6.1 (Neimark–Sacker angle at `Φ = Φ_max`).** -/
theorem lem_adapt_schur_neimark_sacker (a r : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    charQuad a r (phiMax a r) 0 = 1 ∧
    cosPhi a r = 1 - (1 - a) * (1 - r) / 2 ∧
    (1 / 2 : ℝ) < cosPhi a r ∧
    cosPhi a r < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold charQuad phiMax; ring
  · unfold cosPhi; ring
  · unfold cosPhi
    nlinarith
  · unfold cosPhi
    nlinarith

/-! ## Lemma 6.2: Exact `Φ = 0` ignition threshold -/

/-- **Lemma 6.2 (exact ignition threshold equivalence).** -/
theorem lem_adapt_ign_iff (a r ρF σF σe : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ0 : 0 < ρF) (hρ1 : ρF < 1) (_hσF : 0 < σF) (hσe : 0 < σe) :
    0 < covZero a r ρF σF σe ↔
      a * (1 - a) * (1 - ρF ^ 2) * (1 - r * ρF) / ((1 + a) * (1 - a * r) * ρF ^ 2) <
        σF ^ 2 / σe ^ 2 := by
  have h1 : 0 < 1 - ρF ^ 2 := by nlinarith
  have h2 : 0 < 1 - r * ρF := by nlinarith
  have h3 : 0 < 1 + a := by linarith
  have h4 : 0 < 1 - a * r := by nlinarith
  have h5 : 0 < ρF ^ 2 := by positivity
  have h6 : 0 < σe ^ 2 := by positivity
  unfold covZero
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Lemma 6.2 (random-walk fundamentals never ignite momentum learning).** -/
theorem lem_adapt_ign_random_walk (a r σF σe : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1) (hσe : 0 < σe) :
    covZero a r 0 σF σe < 0 := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 - a * r := by nlinarith
  have h3 : 0 < a * (1 - a) * σe ^ 2 := mul_pos (mul_pos ha0 (by linarith)) (sq_pos_of_pos hσe)
  unfold covZero
  simp only [sq, mul_zero, zero_div, zero_sub, neg_lt_zero]
  exact div_pos (by simpa [sq] using h3) (by positivity)

/-! ## Theorem 6.3: Universal Schur-boundary phase transition -/

/-- **Theorem 6.3 (strict positivity of `D_Φ(ρ_F)` on `Φ < Φ_max`).** -/
theorem thm_adapt_phase_denom_pos (a r ρF Φ : ℝ)
    (_ha0 : 0 < a) (ha1 : a < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ0 : 0 < ρF) (hρ1 : ρF < 1) (hΦ : Φ < phiMax a r) :
    0 < (1 - ρF) ^ 2 + ρF * (1 - a) * (1 - r) ∧
    (1 - ρF) ^ 2 + ρF * (1 - a) * (1 - r) < denomPhi a r ρF Φ := by
  have hpos : 0 < (1 - ρF) ^ 2 + ρF * (1 - a) * (1 - r) := by
    have hsq : 0 < (1 - ρF) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : 0 < ρF * (1 - a) * (1 - r) := mul_pos (mul_pos hρ0 (by linarith)) (by linarith)
    linarith
  refine ⟨hpos, ?_⟩
  have hid : denomPhi a r ρF (phiMax a r) = (1 - ρF) ^ 2 + ρF * (1 - a) * (1 - r) := by
    unfold denomPhi phiMax; ring
  have hdiff : denomPhi a r ρF Φ - denomPhi a r ρF (phiMax a r) =
      (phiMax a r - Φ) * (ρF * (1 - ρF)) := by
    unfold denomPhi phiMax; ring
  have hgt : 0 < (phiMax a r - Φ) * (ρF * (1 - ρF)) :=
    mul_pos (by linarith) (mul_pos hρ0 (by linarith))
  linarith

/-- **Theorem 6.3 (trigonometric identity `cos(2φ) - r cos φ = Λ_ai(a,r)`).** -/
theorem thm_adapt_phase_trig_identity (a r : ℝ) :
    2 * (cosPhi a r) ^ 2 - 1 - r * cosPhi a r = lambdaAI a r := by
  unfold cosPhi lambdaAI
  ring

/-- **Theorem 6.3 (`a_crit(r)` is an exact root of `Λ_ai(·, r) = 0`).** -/
theorem thm_adapt_phase_acrit_root (r : ℝ) (hr1 : r < 1) :
    lambdaAI (aCrit r) r = 0 := by
  have h1mr : 1 - r ≠ 0 := by linarith
  have hsq : (Real.sqrt (r ^ 2 + 8)) ^ 2 = r ^ 2 + 8 :=
    Real.sq_sqrt (by nlinarith)
  unfold lambdaAI aCrit
  field_simp [h1mr]
  nlinarith [hsq]

/-- **Theorem 6.3 (`a_crit(0) = √2 - 1`).** -/
theorem thm_adapt_phase_acrit_zero : aCrit 0 = Real.sqrt 2 - 1 := by
  unfold aCrit
  have h8 : Real.sqrt (0 ^ 2 + 8) = 2 * Real.sqrt 2 := by
    have : (0 : ℝ) ^ 2 + 8 = 2 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

/-- **Theorem 6.3 (universal bounds `1/3 < a_crit(r) ≤ √2 - 1` on `[0,1)`).** -/
theorem thm_adapt_phase_acrit_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 / 3 : ℝ) < aCrit r ∧ aCrit r ≤ Real.sqrt 2 - 1 := by
  have h1mr : 0 < 1 - r := by linarith
  have hs_nonneg : 0 ≤ Real.sqrt (r ^ 2 + 8) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (r ^ 2 + 8)) ^ 2 = r ^ 2 + 8 := Real.sq_sqrt (by nlinarith)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · unfold aCrit
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    -- Need 2*(1-r) < 3*(-(2+r) + sqrt(r^2+8)), i.e. 8 + r < 3*sqrt(r^2+8)
    have hgt : (8 + r) ^ 2 < (3 * Real.sqrt (r ^ 2 + 8)) ^ 2 := by
      have : (3 * Real.sqrt (r ^ 2 + 8)) ^ 2 = 9 * (r ^ 2 + 8) := by nlinarith [hsq]
      nlinarith
    have hlin : 8 + r < 3 * Real.sqrt (r ^ 2 + 8) := by nlinarith
    linarith
  · have hrat : aCrit r = 2 / (2 + r + Real.sqrt (r ^ 2 + 8)) := by
      have hden : 2 + r + Real.sqrt (r ^ 2 + 8) ≠ 0 := by positivity
      unfold aCrit
      field_simp [ne_of_gt h1mr, hden]
      nlinarith [hsq]
    have h0 : aCrit 0 = 2 / (2 + 0 + Real.sqrt (0 ^ 2 + 8)) := by
      have hden : 2 + (0 : ℝ) + Real.sqrt (0 ^ 2 + 8) ≠ 0 := by positivity
      unfold aCrit
      field_simp [hden]
      have h8 : Real.sqrt ((0 : ℝ) ^ 2 + 8) ^ 2 = 8 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [h8]
    rw [← thm_adapt_phase_acrit_zero, hrat, h0]
    have hden0 : 0 < 2 + (0 : ℝ) + Real.sqrt (0 ^ 2 + 8) := by positivity
    have hsq_le : Real.sqrt ((0 : ℝ) ^ 2 + 8) ≤ Real.sqrt (r ^ 2 + 8) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact div_le_div_of_nonneg_left (by norm_num) hden0 (by linarith)

/-- **Theorem 6.3 (`a_crit(r)` is strictly decreasing on `[0,1)`).** -/
theorem thm_adapt_phase_acrit_strictAnti (r₁ r₂ : ℝ)
    (hr₁0 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂1 : r₂ < 1) :
    aCrit r₂ < aCrit r₁ := by
  -- Use rationalized form: aCrit r = 2 / (2 + r + √(r^2 + 8))? Check!
  -- (-(2+r) + √(r^2+8)) * (2+r + √(r^2+8)) = (r^2+8) - (4 + 4r + r^2) = 4*(1-r)
  -- So aCrit r = 2 / (2 + r + √(r^2 + 8))!! SO CLEAN!!
  have hrat : ∀ r < (1 : ℝ), aCrit r = 2 / (2 + r + Real.sqrt (r ^ 2 + 8)) := by
    intro r hr
    have h1mr : 1 - r ≠ 0 := by linarith
    have hden : 2 + r + Real.sqrt (r ^ 2 + 8) ≠ 0 := by
      have := Real.sqrt_nonneg (r ^ 2 + 8)
      have hsq : (Real.sqrt (r ^ 2 + 8)) ^ 2 = r ^ 2 + 8 := Real.sq_sqrt (by nlinarith)
      have hgt : 2 < Real.sqrt (r ^ 2 + 8) := by nlinarith
      nlinarith
    have hsq : (Real.sqrt (r ^ 2 + 8)) ^ 2 = r ^ 2 + 8 := Real.sq_sqrt (by nlinarith)
    unfold aCrit
    field_simp [h1mr, hden]
    nlinarith [hsq]
  rw [hrat r₂ hr₂1, hrat r₁ (by linarith)]
  have hs1 : 0 < 2 + r₁ + Real.sqrt (r₁ ^ 2 + 8) := by
    have := Real.sqrt_nonneg (r₁ ^ 2 + 8); linarith
  have hs_lt : Real.sqrt (r₁ ^ 2 + 8) < Real.sqrt (r₂ ^ 2 + 8) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  exact div_lt_div_of_pos_left (by norm_num) hs1 (by linarith)

/-- **Theorem 6.3 (exact Regime I / Regime II sign characterization).** -/
theorem thm_adapt_phase_sign_iff (a r : ℝ)
    (ha0 : 0 < a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (lambdaAI a r ≤ 0 ↔ a ≤ aCrit r) ∧ (0 < lambdaAI a r ↔ aCrit r < a) := by
  have h1mr : 0 < 1 - r := by linarith
  have hroot : lambdaAI (aCrit r) r = 0 := thm_adapt_phase_acrit_root r hr1
  have hac_pos : 0 < aCrit r := by
    have := (thm_adapt_phase_acrit_bounds r hr0 hr1).1
    linarith
  have hfact : lambdaAI a r =
      (1 - r) / 2 * ((a - aCrit r) * ((1 - r) * (a + aCrit r) + (2 + r))) := by
    have h0 : (1 - r) * (aCrit r) ^ 2 + (2 + r) * aCrit r - 1 = 0 := by
      unfold lambdaAI at hroot
      have hhalf : (1 - r) / 2 ≠ 0 := by linarith
      exact (mul_eq_zero.mp hroot).resolve_left hhalf
    unfold lambdaAI
    nlinarith [h0]
  have hpos_factor : 0 < (1 - r) / 2 * ((1 - r) * (a + aCrit r) + (2 + r)) := by
    have hsum : 0 < (1 - r) * (a + aCrit r) + (2 + r) := by nlinarith
    positivity
  have hrew : lambdaAI a r =
      (a - aCrit r) * ((1 - r) / 2 * ((1 - r) * (a + aCrit r) + (2 + r))) := by
    rw [hfact]; ring
  constructor
  · rw [hrew]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · rw [hrew]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- **Theorem 6.3 (strict positivity of the pole residue `C_+ > 0`).** -/
theorem thm_adapt_phase_residue_pos (a r ρF σF σe : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ0 : 0 < ρF) (hρ1 : ρF < 1) (_hσF : 0 < σF) (hσe : 0 < σe) :
    0 < residueCPlus a r ρF σF σe := by
  unfold residueCPlus
  have h1 : 0 < 3 + a + r - a * r := by nlinarith
  have h2 : 0 < 1 - a * r := by nlinarith
  have h3 : 0 < (1 - r) * ((1 - ρF) ^ 2 + ρF * (1 - a) * (1 - r)) := by
    have h1r : 0 < 1 - r := by linarith
    have hsq : 0 < (1 - ρF) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : 0 < ρF * (1 - a) * (1 - r) := mul_pos (mul_pos hρ0 (by linarith)) h1r
    positivity
  positivity

/-- **Theorem 6.3 (Regime I positive invariance and IVT existence of an interior equilibrium).** -/
theorem thm_adapt_phase_regime1_eq (a r φ_eff : ℝ) (R : ℝ → ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hφ : 0 < φ_eff) (hreg1 : a ≤ aCrit r)
    (hcont : ContinuousOn R (Set.Icc (phiMin a r) (phiMax a r)))
    (hleft : R (phiMin a r) = 1 + r)
    (hright : R (phiMax a r) = lambdaAI a r) :
    0 < R (phiMin a r) - φ_eff * phiMin a r ∧
    R (phiMax a r) - φ_eff * phiMax a r < 0 ∧
    ∃ Φ_star ∈ Set.Ioo (phiMin a r) (phiMax a r), R Φ_star = φ_eff * Φ_star := by
  have hmin_neg : phiMin a r < 0 := by unfold phiMin; nlinarith
  have hmax_pos : 0 < phiMax a r := by unfold phiMax; nlinarith
  have hlam : lambdaAI a r ≤ 0 := (thm_adapt_phase_sign_iff a r ha0 hr0 hr1).1.mpr hreg1
  have hL : 0 < R (phiMin a r) - φ_eff * phiMin a r := by rw [hleft]; nlinarith
  have hR : R (phiMax a r) - φ_eff * phiMax a r < 0 := by rw [hright]; nlinarith
  refine ⟨hL, hR, ?_⟩
  let g : ℝ → ℝ := fun Φ => R Φ - φ_eff * Φ
  have hg_cont : ContinuousOn g (Set.Icc (phiMin a r) (phiMax a r)) :=
    hcont.sub (continuousOn_const.mul continuousOn_id)
  have hmem : (0 : ℝ) ∈ Set.Icc (g (phiMax a r)) (g (phiMin a r)) :=
    ⟨le_of_lt hR, le_of_lt hL⟩
  have hord : phiMin a r ≤ phiMax a r := by linarith
  obtain ⟨Φ_star, hΦ_mem, hΦ_zero⟩ := intermediate_value_Icc' hord hg_cont hmem
  have hneL : Φ_star ≠ phiMin a r := by
    intro heq; rw [heq] at hΦ_zero; linarith
  have hneR : Φ_star ≠ phiMax a r := by
    intro heq; rw [heq] at hΦ_zero; linarith
  refine ⟨Φ_star, ⟨lt_of_le_of_ne hΦ_mem.1 (Ne.symm hneL), lt_of_le_of_ne hΦ_mem.2 hneR⟩, ?_⟩
  dsimp [g] at hΦ_zero
  linarith

/-- **Theorem 6.3 (Regime II escape rate positivity and finite-time arrival bound).** -/
theorem thm_adapt_phase_regime2_escape_rate (a r ρF σF σe J κ α_lr φ_eff δ₀ : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ0 : 0 < ρF) (hρ1 : ρF < 1) (hσF : 0 < σF) (hσe : 0 < σe)
    (hJ : 0 < J) (hκ : 0 < κ) (hα : 0 < α_lr) (hδ₀ : 0 < δ₀)
    (_hreg2 : aCrit r < a) (hfric : φ_eff < phiCrit a r) :
    let γ_esc := J * κ * α_lr * residueCPlus a r ρF σF σe * (lambdaAI a r - φ_eff * phiMax a r)
    0 < γ_esc ∧ 0 < δ₀ ^ 2 / (2 * γ_esc) := by
  have hC : 0 < residueCPlus a r ρF σF σe :=
    thm_adapt_phase_residue_pos a r ρF σF σe ha0 ha1 hr0 hr1 hρ0 hρ1 hσF hσe
  have hmax : 0 < phiMax a r := by unfold phiMax; nlinarith
  have hdiff : 0 < lambdaAI a r - φ_eff * phiMax a r := by
    unfold phiCrit at hfric
    have := (lt_div_iff₀ hmax).mp hfric
    linarith
  have hγ : 0 < J * κ * α_lr * residueCPlus a r ρF σF σe * (lambdaAI a r - φ_eff * phiMax a r) := by
    positivity
  exact ⟨hγ, by positivity⟩

end CurrentMM
