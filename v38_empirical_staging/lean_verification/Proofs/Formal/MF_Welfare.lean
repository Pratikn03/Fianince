import Mathlib

/-!
# Welfare cost of the certificate in class 𝔏: algebraic cores (Online Supplement Section `app:h1_welfare`)

Formalization of the algebraic cores only of Online Supplement Section `app:h1_welfare`. Setting: a real inner-product space `V`
stands for the mean-zero square-integrable functions of the public state, `⟪u,v⟫ = E[uv]`.
Only exact algebra, Cauchy–Schwarz and scalar inequalities are formalized; equilibrium
existence, dominated-convergence limits and all probability are NOT formalized.

* `potential_completed_square` : the potential of Main Lemma `lem:h1_potential` equals
  `‖ρ‖²/(2λ)` minus a constant (used in Supplement Proposition `prop:w_fullclass`).
* `wx_upper` : `0 ≤ ⟪v, f - λ v⟫`, `λ > 0` ⇒ `λ²‖v‖² ≤ ‖f‖²` (upper bound of Supplement Proposition `prop:w_fullclass`, `b = 0`).
* `admissible_split` : `h = (h + t e) + t (-e)` with `⟪h + t e, ρ⟫ = ⟪h, ρ⟫` when `e ⟂ ρ`.
* `pure_kink_increase` : pure-kink identity `ΔW_x = ‖ρ_B - ρ_A‖²` (Supplement Remark `rem:w_partial`).
* `welfare_excess`, `welfare_price`, `kink_optimal_iff`, `nofee_better_iff` :
  scalar cores of Supplement Proposition `prop:w_compare`.
* `implement_quadratic`, `implement_kink` : fee levels implementing `w*`.
* `harberger` : Harberger triangle (a deadweight loss only under the Supplement's convention) `= ‖λ(w⁰-w)s₁‖²/(2λ)`.
* `instance_thresholds` : `θ = 2/π` gives `κ̄ = (π-2)/2`, `κ₂ = π - 1` (Supplement Remark `rem:w_instance`).

Not formalized: equilibrium existence and uniqueness, Lemmas `lem:w_lock` and `lem:w_implement`
(limits, Karush--Kuhn--Tucker conditions, the netted cost), the convergence step of
Proposition `prop:w_fullclass`, and all numbers of Remark `rem:w_instance`.
-/

open RealInnerProductSpace

namespace MFWelfare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Completed square of the potential: `(λ/2)‖v‖² - ⟪f - λ b, v⟫
  = ‖f - λ(b+v)‖²/(2λ) - ‖f - λ b‖²/(2λ)`. -/
theorem potential_completed_square (f b v : V) (lam : ℝ) (hlam : lam ≠ 0) :
    lam / 2 * ‖v‖ ^ 2 - ⟪f - lam • b, v⟫
      = ‖f - lam • (b + v)‖ ^ 2 / (2 * lam) - ‖f - lam • b‖ ^ 2 / (2 * lam) := by
  have h : f - lam • (b + v) = (f - lam • b) - lam • v := by
    rw [smul_add]; abel
  rw [h]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm]
  field_simp
  ring

/-- Upper bound with `b = 0`: if `⟪v, f - λ v⟫ ≥ 0` and `λ > 0`, then `λ²‖v‖² ≤ ‖f‖²`. -/
theorem wx_upper (f v : V) (lam : ℝ) (hlam : 0 < lam) (h : 0 ≤ ⟪v, f - lam • v⟫) :
    lam ^ 2 * ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h1 : lam * ‖v‖ ^ 2 ≤ ⟪v, f⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    linarith
  have h2 : ⟪v, f⟫ ≤ ‖v‖ * ‖f‖ := real_inner_le_norm v f
  have h3 : lam * ‖v‖ ^ 2 ≤ ‖v‖ * ‖f‖ := le_trans h1 h2
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  rcases eq_or_lt_of_le hv with h0 | hpos
  · rw [← h0]; nlinarith [sq_nonneg ‖f‖]
  · have h4 : lam * ‖v‖ ≤ ‖f‖ := by
      have : ‖v‖ * (lam * ‖v‖) ≤ ‖v‖ * ‖f‖ := by nlinarith
      exact le_of_mul_le_mul_left this hpos
    have h5 : 0 ≤ lam * ‖v‖ := by positivity
    calc lam ^ 2 * ‖v‖ ^ 2 = (lam * ‖v‖) ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 := by nlinarith

/-- Splitting any target `h` into two admissible signals: `h + t e` has the same
profitability `⟪·, ρ⟫` as `h` when `e ⟂ ρ`, and `h = (h + t e) + t (-e)`. -/
theorem admissible_split (h e ρ : V) (t : ℝ) (he : ⟪e, ρ⟫ = 0) :
    ⟪h + t • e, ρ⟫ = ⟪h, ρ⟫ ∧ ⟪-e, ρ⟫ = 0 ∧ h = (h + t • e) + t • (-e) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, he]; ring
  · rw [inner_neg_left, he]; ring
  · rw [smul_neg]; abel

/-- Pure-kink identity. If the fundamental and the incumbent's predicted return at `A` are
multiples of the incumbent signal `s₁`, and the incumbent's first-order condition pins
`⟪s₁, ρ⟫` at the same value at `A` and `B`, then with `λ m = f - ρ`
`‖f - ρ_B‖² - ‖f - ρ_A‖² = ‖ρ_B - ρ_A‖²  (≥ 0)`. -/
theorem pure_kink_increase (s₁ f ρA ρB : V) (a c : ℝ) (hf : f = a • s₁) (hA : ρA = c • s₁)
    (hfoc : ⟪s₁, ρB⟫ = ⟪s₁, ρA⟫) :
    ‖f - ρB‖ ^ 2 - ‖f - ρA‖ ^ 2 = ‖ρB - ρA‖ ^ 2 := by
  have key : ⟪s₁, ρB - ρA⟫ = 0 := by rw [inner_sub_right, hfoc]; ring
  have k1 : ⟪f, ρB - ρA⟫ = 0 := by rw [hf, real_inner_smul_left, key]; ring
  have k2 : ⟪ρA, ρB - ρA⟫ = 0 := by
    calc ⟪ρA, ρB - ρA⟫ = ⟪c • s₁, ρB - ρA⟫ := by rw [← hA]
      _ = c * ⟪s₁, ρB - ρA⟫ := real_inner_smul_left _ _ _
      _ = 0 := by rw [key]; ring
  have e1 : f - ρB = (f - ρA) - (ρB - ρA) := by abel
  rw [e1]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right] at *
  simp only [real_inner_comm] at *
  nlinarith [k1, k2]

theorem pure_kink_nonneg (s₁ f ρA ρB : V) (a c : ℝ) (hf : f = a • s₁) (hA : ρA = c • s₁)
    (hfoc : ⟪s₁, ρB⟫ = ⟪s₁, ρA⟫) : ‖f - ρA‖ ^ 2 ≤ ‖f - ρB‖ ^ 2 := by
  have := pure_kink_increase s₁ f ρA ρB a c hf hA hfoc
  nlinarith [sq_nonneg ‖ρB - ρA‖]

/-! ### Scalar cores (normalized loss `ℓ(w) = w² + κ (w⁰ - w)²`, i.e. `ℒ_κ` divided by
`λ²σ₁₁` after removing the constant `λ²σ_η²`). -/

/-- Exact excess loss around `w* = κ w⁰/(1+κ)`. -/
theorem welfare_excess (κ w0 w : ℝ) (hκ : 0 ≤ κ) :
    (w ^ 2 + κ * (w0 - w) ^ 2) - ((κ * w0 / (1 + κ)) ^ 2 + κ * (w0 - κ * w0 / (1 + κ)) ^ 2)
      = (1 + κ) * (w - κ * w0 / (1 + κ)) ^ 2 := by
  have h : (1 + κ) ≠ 0 := by linarith
  field_simp
  ring

/-- Price of certification at the cheapest locking exposure `w_ḡ = w⁰(1-θ)`. -/
theorem welfare_price (κ w0 θ : ℝ) (hκ : 0 ≤ κ) :
    ((w0 * (1 - θ)) ^ 2 + κ * (w0 - w0 * (1 - θ)) ^ 2)
        - ((κ * w0 / (1 + κ)) ^ 2 + κ * (w0 - κ * w0 / (1 + κ)) ^ 2)
      = w0 ^ 2 * (1 - θ * (1 + κ)) ^ 2 / (1 + κ) := by
  have h : (1 + κ) ≠ 0 := by linarith
  field_simp
  ring

/-- The welfare optimum lies in the locking range iff `κ ≤ (1-θ)/θ`. -/
theorem kink_optimal_iff (κ w0 θ : ℝ) (hκ : 0 ≤ κ) (hw0 : 0 < w0) (hθ : 0 < θ) :
    κ * w0 / (1 + κ) ≤ w0 * (1 - θ) ↔ κ ≤ (1 - θ) / θ := by
  have h1 : 0 < 1 + κ := by linarith
  rw [div_le_iff₀ h1, le_div_iff₀ hθ]
  constructor
  · intro h
    have : w0 * (κ * θ) ≤ w0 * (1 - θ) := by nlinarith
    exact le_of_mul_le_mul_left this hw0
  · intro h
    nlinarith

/-- No fee (`w = w⁰`) is weakly better than the cheapest locking exposure iff `θ(1+κ) ≥ 2`. -/
theorem nofee_better_iff (κ w0 θ : ℝ) (hw0 : 0 < w0) (hθ : 0 < θ) :
    (w0 ^ 2 + κ * (w0 - w0) ^ 2) ≤ ((w0 * (1 - θ)) ^ 2 + κ * (w0 - w0 * (1 - θ)) ^ 2)
      ↔ 2 ≤ θ * (1 + κ) := by
  have e : ((w0 * (1 - θ)) ^ 2 + κ * (w0 - w0 * (1 - θ)) ^ 2) - (w0 ^ 2 + κ * (w0 - w0) ^ 2)
      = w0 ^ 2 * θ * (θ * (1 + κ) - 2) := by ring
  have hp : 0 < w0 ^ 2 * θ := by positivity
  constructor
  · intro h
    have : 0 ≤ w0 ^ 2 * θ * (θ * (1 + κ) - 2) := by linarith
    have := nonneg_of_mul_nonneg_right (by linarith [this] : 0 ≤ (w0 ^ 2 * θ) * (θ * (1 + κ) - 2)) hp
    linarith
  · intro h
    have : 0 ≤ w0 ^ 2 * θ * (θ * (1 + κ) - 2) := mul_nonneg hp.le (by linarith)
    linarith

/-- Quadratic fee `γ = λ/κ` implements `w* = κ w⁰/(1+κ)` (`w = λ w⁰/(λ + γ)`). -/
theorem implement_quadratic (lam κ w0 : ℝ) (hlam : 0 < lam) (hκ : 0 < κ) :
    lam * w0 / (lam + lam / κ) = κ * w0 / (1 + κ) := by
  have h1 : κ ≠ 0 := hκ.ne'
  have h2 : 1 + κ ≠ 0 := by linarith
  have h3 : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- Gross linear kink `k* = ι₁/((1+κ) μ₁)` satisfies the incumbent FOC at `w*`:
`λ σ₁₁ (w⁰ - w*) = k* μ₁`, where `ι₁ = λ σ₁₁ w⁰`. -/
theorem implement_kink (lam s11 κ w0 mu : ℝ) (hκ : 0 ≤ κ) (hmu : mu ≠ 0) :
    lam * s11 * (w0 - κ * w0 / (1 + κ)) = (lam * s11 * w0 / ((1 + κ) * mu)) * mu := by
  have h2 : 1 + κ ≠ 0 := by linarith
  field_simp
  ring

/-- Harberger triangle `(λσ₁₁/2)(w⁰-w)² = ‖λ (w⁰-w) s₁‖²/(2λ)`, i.e. `= W_ρ/(2λ)`. -/
theorem harberger (s₁ : V) (lam w0 w : ℝ) (hlam : lam ≠ 0) :
    lam * ‖s₁‖ ^ 2 / 2 * (w0 - w) ^ 2 = ‖(lam * (w0 - w)) • s₁‖ ^ 2 / (2 * lam) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- Instance thresholds for `θ = 2/π`. -/
theorem instance_thresholds :
    (1 - 2 / Real.pi) / (2 / Real.pi) = (Real.pi - 2) / 2 ∧
      (2 - 2 / Real.pi) / (2 / Real.pi) = Real.pi - 1 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> field_simp

end MFWelfare

#print axioms MFWelfare.potential_completed_square
#print axioms MFWelfare.wx_upper
#print axioms MFWelfare.admissible_split
#print axioms MFWelfare.pure_kink_increase
#print axioms MFWelfare.pure_kink_nonneg
#print axioms MFWelfare.welfare_excess
#print axioms MFWelfare.welfare_price
#print axioms MFWelfare.kink_optimal_iff
#print axioms MFWelfare.nofee_better_iff
#print axioms MFWelfare.implement_quadratic
#print axioms MFWelfare.implement_kink
#print axioms MFWelfare.harberger
#print axioms MFWelfare.instance_thresholds
