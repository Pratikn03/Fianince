import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Economic Welfare, CARA Certainty Equivalence, Bias-Variance, and No-Arbitrage

Formalizes six core economic and statistical theorems for adaptive AI markets:
1. `cara_certainty_equivalent_max`: Exact quadratic optimality of the CARA
   myopic demand `q_star = μ / (A * V)` maximizing `caraCE A V μ q`.
2. `cara_demand_shrinks_under_var`: Strict shrinkage of optimal CARA demand
   magnitude when effective risk aversion increases (`A1 < A2`) under a VaR
   shadow multiplier.
3. `bias_variance_decomposition_integral`: Measure-theoretic bias-variance
   decomposition in Bochner `L²` for finite measures.
4. `martingale_zero_drift_price_expectation`: Zero-drift martingale condition
   implies equality of expected current and next-period prices.
5. `prudential_welfare_loss_strict_reduction`: Strict reduction in weighted
   prudential welfare loss under variance/volatility cuts.
6. `supervisory_minimax_dominance`: Strict minimax dominance and separation
   margin between uniform and targeted supervisory risk bounds.
-/

namespace DeepEconomicWelfareAndNoArbitrage

open MeasureTheory

/-- CARA certainty equivalent objective `μ * q - (A / 2) * V * q ^ 2`. -/
noncomputable def caraCE (A V μ q : ℝ) : ℝ :=
  μ * q - (A / 2) * V * q ^ 2

/-- Theorem 1: The CARA certainty equivalent `caraCE A V μ q` is globally
maximized at `q_star = μ / (A * V)` for `0 < A` and `0 < V`. -/
theorem cara_certainty_equivalent_max
    (A V μ q : ℝ) (hA : 0 < A) (hV : 0 < V) :
    let q_star := μ / (A * V)
    caraCE A V μ q ≤ caraCE A V μ q_star := by
  intro q_star
  have hdiff :
      caraCE A V μ q_star - caraCE A V μ q = (A / 2) * V * (q - q_star) ^ 2 := by
    simp only [caraCE, q_star]
    field_simp [hA.ne', hV.ne']
    ring
  have hnonneg : 0 ≤ (A / 2) * V * (q - q_star) ^ 2 := by
    positivity
  linarith

/-- Theorem 2: Increasing effective risk aversion (`0 < A1 < A2`), e.g. via a
binding VaR shadow price, strictly shrinks optimal CARA demand magnitude. -/
theorem cara_demand_shrinks_under_var
    (A1 A2 V μ : ℝ) (hA1 : 0 < A1) (hA12 : A1 < A2) (hV : 0 < V) (hμ : μ ≠ 0) :
    |μ / (A2 * V)| < |μ / (A1 * V)| := by
  have hA2 : 0 < A2 := lt_trans hA1 hA12
  have hA1V : 0 < A1 * V := mul_pos hA1 hV
  have hA2V : 0 < A2 * V := mul_pos hA2 hV
  have hlt : A1 * V < A2 * V := mul_lt_mul_of_pos_right hA12 hV
  rw [abs_div, abs_div, abs_of_pos hA2V, abs_of_pos hA1V]
  exact div_lt_div_of_pos_left (abs_pos.mpr hμ) hA1V hlt

/-- Theorem 3: Measure-theoretic bias-variance decomposition for finite
measures using the Bochner integral. -/
theorem bias_variance_decomposition_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (m c : ℝ)
    (hX2 : Integrable (fun ω => (X ω) ^ 2) μ)
    (hX : Integrable X μ)
    (hmean : ∫ ω, X ω ∂μ = m * (μ Set.univ).toReal) :
    ∫ ω, (X ω - c) ^ 2 ∂μ =
      (∫ ω, (X ω - m) ^ 2 ∂μ) + (m - c) ^ 2 * (μ Set.univ).toReal := by
  have hconst_m : Integrable (fun _ : Ω => m) μ := integrable_const m
  have hconst_m2 : Integrable (fun _ : Ω => m ^ 2) μ := integrable_const (m ^ 2)
  have hconst_mc2 : Integrable (fun _ : Ω => (m - c) ^ 2) μ := integrable_const ((m - c) ^ 2)
  have hXm_sq_int : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have hfun : (fun ω => (X ω - m) ^ 2) =
        (fun ω => (X ω) ^ 2 - (2 * m) * X ω + m ^ 2) := by
      ext ω
      ring
    rw [hfun]
    exact (hX2.sub (hX.const_mul (2 * m))).add hconst_m2
  have hcross_int : Integrable (fun ω => 2 * (m - c) * (X ω - m)) μ :=
    (hX.sub hconst_m).const_mul (2 * (m - c))
  have hsum_int : Integrable (fun ω => (X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) μ :=
    hXm_sq_int.add hcross_int
  have hexpand : (fun ω => (X ω - c) ^ 2) =
      (fun ω => ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) + (m - c) ^ 2) := by
    ext ω
    ring
  rw [hexpand, integral_add hsum_int hconst_mc2, integral_add hXm_sq_int hcross_int]
  have hcross_zero : ∫ ω, 2 * (m - c) * (X ω - m) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hX hconst_m, hmean, integral_const,
      MeasureTheory.measureReal_def, smul_eq_mul]
    ring
  have hconst_eval : ∫ _ : Ω, (m - c) ^ 2 ∂μ = (m - c) ^ 2 * (μ Set.univ).toReal := by
    rw [integral_const, MeasureTheory.measureReal_def, smul_eq_mul]
    ring
  rw [hcross_zero, hconst_eval]
  ring

/-- Theorem 4: Zero expected price drift implies equality of expected next and
current prices (martingale no-arbitrage expectation). -/
theorem martingale_zero_drift_price_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p_now p_next : Ω → ℝ)
    (hp_now : Integrable p_now μ)
    (hp_next : Integrable p_next μ)
    (hdrift : ∫ ω, (p_next ω - p_now ω) ∂μ = 0) :
    ∫ ω, p_next ω ∂μ = ∫ ω, p_now ω ∂μ := by
  rw [integral_sub hp_next hp_now] at hdrift
  linarith

/-- Theorem 5: Strict reduction in weighted prudential welfare loss when
`σ_x_cut < σ_x_0` and `σ_u_cut ≤ σ_u_0` with positive weights `w_x, w_u > 0`. -/
theorem prudential_welfare_loss_strict_reduction
    (w_x w_u σ_x_cut σ_x_0 σ_u_cut σ_u_0 : ℝ)
    (hwx : 0 < w_x) (hwu : 0 < w_u)
    (hσx : σ_x_cut < σ_x_0) (hσu : σ_u_cut ≤ σ_u_0) :
    w_x * σ_x_cut + w_u * σ_u_cut < w_x * σ_x_0 + w_u * σ_u_0 := by
  have h1 : w_x * σ_x_cut < w_x * σ_x_0 := mul_lt_mul_of_pos_left hσx hwx
  have h2 : w_u * σ_u_cut ≤ w_u * σ_u_0 := mul_le_mul_of_nonneg_left hσu hwu.le
  linarith

/-- Theorem 6: Supervisory minimax dominance with explicit separation gap
`c - ε ≤ R_targ - R_unif`. -/
theorem supervisory_minimax_dominance
    (R_unif R_targ ε c : ℝ)
    (h1 : R_unif ≤ ε) (h2 : ε < c) (h3 : c ≤ R_targ) :
    R_unif < R_targ ∧ c - ε ≤ R_targ - R_unif := by
  exact ⟨by linarith, by linarith⟩

end DeepEconomicWelfareAndNoArbitrage
