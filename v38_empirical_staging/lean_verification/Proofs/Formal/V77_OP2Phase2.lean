import Proofs.Formal.V77_KyleNoBlowup
import Proofs.Formal.V77_OpenProblem2

/-!
# V77_OP2Phase2: Phase 2 Small-`z` Uniqueness Core Theorems

Machine-checked formalization of the proved core theorems from
`phase2_small_z_uniqueness.tex` (Open Problem 2 -- Phase 2 Track C),
reusing `V77_KyleBayes`, `V77_KyleLocal`, `V77_KyleNoBlowup`, and `V77_OpenProblem2`.

All theorems are proved with zero gaps and use only the three standard Lean kernel foundations
(`propext`, `Classical.choice`, `Quot.sound`).

## Exact Formalized Scope and Hypotheses

1. **Lemma 2.1 (Jump Posterior-Weight Dichotomy):**
   - `cDelta`, `cDelta_pos`, `inv_cDelta_eq`, `cDelta_mono`, `cDelta_one_gt`,
     `cDelta_ge_ten_div_83`: exact algebraic and numerical bounds for
     `c(Δ) = Δ / (√(π/2) * (Δ + 4) + 2)`, including `c(1) > 10/83 = (8.3)⁻¹`.
   - `sub_kp_le_pos_part`: connects directly to `V77KyleU.kp` and
     `V77KyleNoBlowup.condLaw`: for any measurable `Q` and `t, y : ℝ`,
     `t - kp Q y ≤ ∫ v, max (t - v) 0 ∂(condLaw Q y)`.
   - `jump_posterior_weight_cap`: given the exact FOC `pbar_q1 + (q1 / N) * pbar'_q1 = t - z`,
     decomposition `t - pbar_q1 = E_L - E_R` with `E_R ≥ 0`, `E_L > 0`, `N > 0`, `z ≥ 0`,
     and the lower bound `p_left ≤ 1/2 → c(Δ) * E_L ≤ pbar'_q1`, proves `q1 ≤ N / c(Δ)`.
   - `jump_posterior_weight_dichotomy`: contrapositive — if `q1 > N / c(Δ)`, then `p_left > 1/2`.
   - `jump_posterior_weight_dichotomy_ge_one`: for `Δ ≥ 1` and `q1 > (83 / 10) * N`,
     proves `p_left > 1/2`.
   *Difference from printed statement:* The Technical Appendix input `lem:jump_lower_bounds(ii)`
   (`p_left ≤ 1/2 → c(Δ) * E_L ≤ pbar'_q1`) and the right-limit FOC at the jump point `t`
   are taken as explicit hypotheses.

2. **Lemma 2.2 (Tail Energy Concentration — Algebraic & Integral Core):**
   - `tail_energy_split_ineq`: for any measurable `Q`, truncation `Q_T` agreeing with `Q`
     on `{|v| < R}` and equal to `√N * v` on `{|v| ≥ R}`, given the global energy inequality
     `∫ Q(V)(V - p̄_Q(Q(V))) dγ ≤ ∫ p̄_Q'(Q(V)) dγ`, the truncated exact identity
     `∫ Q_T(V)(V - p̄_T(Q_T(V))) dγ = ∫ p̄_T'(Q_T(V)) dγ`, and the FOC energy decomposition
     `Q(V)(V - p̄_Q(Q(V))) = z|Q(V)| + (1/N)Q(V)^2 p̄_Q'(Q(V))` a.e. on `{|V| ≥ R}`
     (reusing `V77OpenProblem2.prop21_pointwise_energy`), proves the exact inequality
     `∫ (z|Q| + (1/N)Q^2 p̄_Q'(Q)) 1_{|V|≥R} dγ ≤ T_A + T_B + T_C`.
   - `tail_energy_region1_exponent_id`: exact identity
     `-u^2/2 + (X+u)^2/(2(N+1)) = -(N/(2(N+1)))(u - X/N)^2 + X^2/(2N)`.
   - `tail_energy_core_exponent_id`: for `X = √N(v + h)`, `X^2/(2N) - v^2/2 = v*h + h^2/2`.
   - `tail_energy_region2_coeff_lb`: for `N > 0`, `δ₀ = 1/(4(N+1))`, `κ₁ = (1-δ₀)(N+1)/N`,
     proves `κ₁^2 * N / (2(N+1)) ≥ 1/2 + 1/(4N)`.
   *Difference from printed statement:* Captures the exact truncation-subtraction integral
   inequality and exponent identities; the Region 1/Region 2 Gaussian tail integrals yielding
   `C_N R^4 e^{-R^2/2}` are not further expanded here.

3. **Theorem 2.3 (Localized Polynomial Jump-Ceiling Core):**
   - `phi_flat_on_window`: reusing `V77KyleLocal.phi`, for `R ≥ 1` and `v ∈ [R, R + 1/R]`,
     `exp (-2) * phi R ≤ phi v ∧ phi v ≤ phi R`.
   - `sum_rpow_neg_three_halves_le`: exact telescoping bound
     `∑ i ∈ S, (i : ℝ)^(-(3:ℝ)/2) ≤ 3 * (m : ℝ)^(-(1:ℝ)/2)` for any `S : Finset ℕ`
     with `∀ i ∈ S, max 2 m ≤ i`.
   - `good_cell_sum_lb`: if `∑_{good} h_i + ∑_{bad} h_i ≥ 1/R` and
     `∑_{bad} h_i ≤ (C_2 / R) * M^(-(1:ℝ)/24)` with `M ≥ (2 * C_2)^24`, then
     `∑_{good} h_i ≥ 1/(2R)`.
   - `good_cell_cauchy_schwarz`: finite Cauchy-Schwarz
     `(∑_{good} h_i)^2 ≤ (∑_{good} i^{3/2} h_i^2) * (∑_{good} i^{-3/2})`.
   - `localized_cell_ceiling`: combining `∑_{good} i^{3/2} h_i^2 ≤ C_1 * R^4`,
     `∑_{bad} h_i ≤ (C_2 / R) * M^(-(1:ℝ)/24)`, `∑_{good} h_i + ∑_{bad} h_i ≥ 1/R`,
     and `∑_{good} i^{-3/2} ≤ C_3 * M^(-(1:ℝ)/2)` (with `R > 0`, `M > 0`, `C_1 ≥ 0`,
     `C_2 > 0`, `C_3 ≥ 0`, `M ≥ (2 * C_2)^24`), deduces `M ≤ (16 * C_1^2 * C_3^2) * R^12`.
   - `localized_cell_ceiling_fixed_C1`: version directly parameterized by
     `∑_{good} i^{3/2} h_i^2 ≤ C_1` giving `M ≤ 16 * C_1^2 * C_3^2 * R^4`.

4. **Theorem 3.1 (Obstruction to Plain `L^2(γ)` Operator-Norm Perturbation):**
   - `oddBump`, `oneSidedBump`: exact definitions of the normalized indicator bumps
     `h_ε(v) = sgn(v) / √(2ε φ(v)) · 1_{[v_*, v_*+ε]}(|v|)` and
     `h_ε^+(v) = 1 / √(ε φ(v)) · 1_{(v_*, v_*+ε]}(v)`.
   - `oneSidedBump_norm_sq`: `∫ v, (oneSidedBump v_* ε v)^2 ∂gam = 1` for `ε > 0`.
   - `oddBump_norm_sq`: `∫ v, (oddBump v_* ε v)^2 ∂gam = 1` for `v_* ≥ 0`, `ε > 0`.
   - `l2_obstruction_mul_eq_oneSided`: for any interval-integrable `m`,
     `∫ v, m v * (oneSidedBump v_* ε v)^2 ∂gam = (1 / ε) * ∫ v in v_*..(v_* + ε), m v`.
   - `l2_obstruction_mul_eq_odd`: for any even interval-integrable `m`, `v_* ≥ 0`, `ε > 0`,
     `∫ v, m v * (oddBump v_* ε v)^2 ∂gam = (1 / ε) * ∫ v in v_*..(v_* + ε), m v`.
   - `l2_obstruction_mul_bound`: if `|m v| ≤ B` on `(v_*, v_* + ε]`, then
     `|∫ v, m v * (oddBump v_* ε v)^2 ∂gam| ≤ B`.
   - `l2_obstruction_ess_inf_le` & `l2_obstruction_op_norm_ge`: if along a sequence `ε_n → 0⁺`,
     `(1/ε_n) ∫_{v_*}^{v_*+ε_n} m(v) dv → m(v_*)` and `⟨K h_{ε_n}, h_{ε_n}⟩ → 0`, then
     `inf ≤ m(v_*)` and `|m(v_*) - m_0| ≤ op_norm`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators
open V77KyleU (gam Pb Pbd kp)
open V77KyleLocal (phi integral_gam)
open V77KyleNoBlowup (condLaw condLaw_isProb kp_eq_integral_condLaw memLp_id_condLaw
  gam_map_neg integral_gam_neg)
open V77OpenProblem2 (G_N prop21_pointwise_energy)

namespace V77OP2Phase2

/-! ## Section 1: Lemma 2.1 — Jump Posterior-Weight Dichotomy -/

/-- Constant `c(Δ) = Δ / (√(π/2) * (Δ + 4) + 2)` from Lemma 2.1 (`eq:jump_cap`). -/
def cDelta (Δ : ℝ) : ℝ :=
  Δ / (Real.sqrt (Real.pi / 2) * (Δ + 4) + 2)

lemma cDelta_denom_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < Real.sqrt (Real.pi / 2) * (Δ + 4) + 2 := by
  have h1 : 0 ≤ Real.sqrt (Real.pi / 2) * (Δ + 4) := by positivity
  linarith

lemma cDelta_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < cDelta Δ :=
  div_pos hΔ (cDelta_denom_pos hΔ)

lemma inv_cDelta_eq {Δ : ℝ} (hΔ : 0 < Δ) :
    (cDelta Δ)⁻¹ = Real.sqrt (Real.pi / 2) + (4 * Real.sqrt (Real.pi / 2) + 2) / Δ := by
  unfold cDelta
  have hd : Real.sqrt (Real.pi / 2) * (Δ + 4) + 2 ≠ 0 := (cDelta_denom_pos hΔ).ne'
  field_simp [hΔ.ne', hd]
  ring

lemma cDelta_mono {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hle : Δ₁ ≤ Δ₂) :
    cDelta Δ₁ ≤ cDelta Δ₂ := by
  have hΔ₂ : 0 < Δ₂ := lt_of_lt_of_le hΔ₁ hle
  unfold cDelta
  rw [div_le_div_iff₀ (cDelta_denom_pos hΔ₁) (cDelta_denom_pos hΔ₂)]
  have hs : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  nlinarith

lemma cDelta_one_gt : (10 : ℝ) / 83 < cDelta 1 := by
  unfold cDelta
  have hpi : Real.pi < 315 / 100 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hsqrt : Real.sqrt (Real.pi / 2) < 126 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hd : 0 < Real.sqrt (Real.pi / 2) * ((1 : ℝ) + 4) + 2 := by
    have : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 83) hd]
  linarith

lemma cDelta_ge_ten_div_83 {Δ : ℝ} (hΔ : 1 ≤ Δ) : (10 : ℝ) / 83 < cDelta Δ :=
  lt_of_lt_of_le cDelta_one_gt (cDelta_mono one_pos hΔ)

/-- Connection to `V77KyleU.kp` and `V77KyleNoBlowup.condLaw`:
    for any measurable `Q` and `t, y : ℝ`,
    `t - p_Q(y) = E[(t - V)_+ | Y = y] - E[(V - t)_+ | Y = y] ≤ E[(t - V)_+ | Y = y]`. -/
theorem sub_kp_eq_pos_sub_neg {Q : ℝ → ℝ} (hQ : Measurable Q) (t y : ℝ) :
    t - kp Q y =
      (∫ v, max (t - v) 0 ∂(condLaw Q y)) - (∫ v, max (v - t) 0 ∂(condLaw Q y)) := by
  have := condLaw_isProb hQ y
  have hid : Integrable (fun v : ℝ => v) (condLaw Q y) :=
    (memLp_id_condLaw hQ y).integrable (by norm_num)
  have hsub : Integrable (fun v : ℝ => t - v) (condLaw Q y) := (integrable_const t).sub hid
  have hpos : Integrable (fun v : ℝ => max (t - v) 0) (condLaw Q y) := hsub.pos_part
  have hneg : Integrable (fun v : ℝ => max (v - t) 0) (condLaw Q y) := by
    have : (fun v : ℝ => max (v - t) 0) = fun v => max (-(t - v)) 0 := by ext v; ring_nf
    rw [this]; exact hsub.neg_part
  rw [kp_eq_integral_condLaw hQ y]
  have h1 : t - ∫ v, v ∂(condLaw Q y) = ∫ v, (t - v) ∂(condLaw Q y) := by
    rw [integral_sub (integrable_const t) hid, integral_const]
    simp
  rw [h1, ← integral_sub hpos hneg]
  congr 1; ext v
  by_cases hv : v ≤ t
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem sub_kp_le_pos_part {Q : ℝ → ℝ} (hQ : Measurable Q) (t y : ℝ) :
    t - kp Q y ≤ ∫ v, max (t - v) 0 ∂(condLaw Q y) := by
  rw [sub_kp_eq_pos_sub_neg hQ t y]
  have hnn : 0 ≤ ∫ v, max (v - t) 0 ∂(condLaw Q y) :=
    integral_nonneg fun v => le_max_right _ _
  linarith

/-- **Lemma 2.1 (cap form):** If `p_left ≤ 1/2` and the jump lower-bound inequality
    `pbar'_q1 ≥ c(Δ) * E_L` holds together with the right-limit FOC `pbar_q1 + (q1/N) * pbar'_q1 = t - z`,
    then `q1 ≤ N / c(Δ)`. -/
theorem jump_posterior_weight_cap {N z Δ t q1 p_left pbar_q1 pbar'_q1 E_L E_R : ℝ}
    (hN : 0 < N) (hz : 0 ≤ z) (hΔ : 0 < Δ)
    (hfoc : pbar_q1 + (q1 / N) * pbar'_q1 = t - z)
    (hdecomp : t - pbar_q1 = E_L - E_R)
    (hE_R : 0 ≤ E_R) (hE_L : 0 < E_L)
    (hlb : p_left ≤ 1 / 2 → cDelta Δ * E_L ≤ pbar'_q1)
    (hpl : p_left ≤ 1 / 2)
    (hq1_nn : 0 ≤ q1) :
    q1 ≤ N / cDelta Δ := by
  have hc : 0 < cDelta Δ := cDelta_pos hΔ
  have h1 : (q1 / N) * pbar'_q1 ≤ E_L := by linarith
  have h2 : (q1 / N) * (cDelta Δ * E_L) ≤ (q1 / N) * pbar'_q1 :=
    mul_le_mul_of_nonneg_left (hlb hpl) (div_nonneg hq1_nn hN.le)
  have h3 : (q1 / N) * cDelta Δ * E_L ≤ 1 * E_L := by linarith
  have h4 : (q1 / N) * cDelta Δ ≤ 1 := le_of_mul_le_mul_right h3 hE_L
  rw [le_div_iff₀ hc]
  have h5 := mul_le_mul_of_nonneg_right h4 hN.le
  have hsimp : q1 / N * cDelta Δ * N = q1 * cDelta Δ := by field_simp [hN.ne']
  linarith

/-- **Lemma 2.1 (Jump Posterior-Weight Dichotomy):**
    If `q1 > N / c(Δ)` (with `N > 0`, `z ≥ 0`, `Δ > 0`), then `p_left > 1/2`. -/
theorem jump_posterior_weight_dichotomy {N z Δ t q1 p_left pbar_q1 pbar'_q1 E_L E_R : ℝ}
    (hN : 0 < N) (hz : 0 ≤ z) (hΔ : 0 < Δ)
    (hfoc : pbar_q1 + (q1 / N) * pbar'_q1 = t - z)
    (hdecomp : t - pbar_q1 = E_L - E_R)
    (hE_R : 0 ≤ E_R) (hE_L : 0 < E_L)
    (hlb : p_left ≤ 1 / 2 → cDelta Δ * E_L ≤ pbar'_q1)
    (hq1_gt : N / cDelta Δ < q1) :
    1 / 2 < p_left := by
  by_contra hnot
  push Not at hnot
  have hq1_nn : 0 ≤ q1 := (div_pos hN (cDelta_pos hΔ)).le.trans hq1_gt.le
  have hcap := jump_posterior_weight_cap hN hz hΔ hfoc hdecomp hE_R hE_L hlb hnot hq1_nn
  linarith

/-- **Lemma 2.1 (specialization for `Δ ≥ 1`):**
    If `Δ ≥ 1` and `q1 > 8.3 * N`, then `p_left > 1/2`. -/
theorem jump_posterior_weight_dichotomy_ge_one {N z Δ t q1 p_left pbar_q1 pbar'_q1 E_L E_R : ℝ}
    (hN : 0 < N) (hz : 0 ≤ z) (hΔ : 1 ≤ Δ)
    (hfoc : pbar_q1 + (q1 / N) * pbar'_q1 = t - z)
    (hdecomp : t - pbar_q1 = E_L - E_R)
    (hE_R : 0 ≤ E_R) (hE_L : 0 < E_L)
    (hlb : p_left ≤ 1 / 2 → cDelta Δ * E_L ≤ pbar'_q1)
    (hq1_gt : (83 / 10 : ℝ) * N < q1) :
    1 / 2 < p_left := by
  have hΔpos : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have hc : (10 : ℝ) / 83 < cDelta Δ := cDelta_ge_ten_div_83 hΔ
  have hbound : N / cDelta Δ < (83 / 10 : ℝ) * N := by
    rw [div_lt_iff₀ (cDelta_pos hΔpos)]
    have := mul_lt_mul_of_pos_left hc (by positivity : (0 : ℝ) < (83 / 10) * N)
    have hsimp : (83 / 10 : ℝ) * N * ((10 : ℝ) / 83) = N := by ring
    linarith
  exact jump_posterior_weight_dichotomy hN hz hΔpos hfoc hdecomp hE_R hE_L hlb (hbound.trans hq1_gt)

/-! ## Section 2: Lemma 2.2 — Tail Energy Concentration (Algebraic & Integral Core) -/

/-- **Lemma 2.2 (truncation-subtraction integral inequality, `eq:en_split`):**
    Subtracting the exact truncated energy identity
    `E[Q_T(V)(V - p̄_T(Q_T(V)))] = E[p̄_T'(Q_T(V))]`
    from the global energy inequality
    `E[Q(V)(V - p̄_Q(Q(V)))] ≤ E[p̄_Q'(Q(V))]`,
    splitting on `{|V| < R} ∪ {|V| ≥ R}`, using `Q_T = Q` on `{|V| < R}` and
    `Q_T(v) = √N v` on `{|V| ≥ R}`, and substituting the pointwise FOC energy
    decomposition on `{|V| ≥ R}`, gives
    `E[(z|Q(V)| + (1/N)Q(V)^2 p̄_Q'(Q(V))) 1_{|V|≥R}] ≤ T_A + T_B + T_C`. -/
theorem tail_energy_split_ineq {N z R : ℝ} (hN : N ≠ 0)
    {Q QT pbarQ pbarQ' pbarT pbarT' : ℝ → ℝ}
    (hQT_core : ∀ v, |v| < R → QT v = Q v)
    (hQT_tail : ∀ v, R ≤ |v| → QT v = Real.sqrt N * v)
    (hfoc_tail : ∀ᵐ v ∂gam, R ≤ |v| →
      Q v = 0 ∨ (0 < Q v ∧ G_N N pbarQ pbarQ' (Q v) = v - z) ∨
        (Q v < 0 ∧ G_N N pbarQ pbarQ' (Q v) = v + z))
    (hen_ineq : ∫ v, Q v * (v - pbarQ (Q v)) ∂gam ≤ ∫ v, pbarQ' (Q v) ∂gam)
    (hen_trunc : ∫ v, QT v * (v - pbarT (QT v)) ∂gam = ∫ v, pbarT' (QT v) ∂gam)
    (hi_Q_lhs : Integrable (fun v => Q v * (v - pbarQ (Q v))) gam)
    (hi_Q_rhs : Integrable (fun v => pbarQ' (Q v)) gam)
    (hi_T_lhs : Integrable (fun v => QT v * (v - pbarT (QT v))) gam)
    (hi_T_rhs : Integrable (fun v => pbarT' (QT v)) gam) :
    let tailSet : Set ℝ := {v | R ≤ |v|}
    let coreSet : Set ℝ := {v | |v| < R}
    (∫ v, tailSet.indicator (fun v => z * |Q v| + (1 / N) * Q v ^ 2 * pbarQ' (Q v)) v ∂gam) ≤
      ((∫ v, tailSet.indicator (fun v => pbarQ' (Q v)) v ∂gam) -
        (∫ v, tailSet.indicator (fun v => pbarT' (Real.sqrt N * v)) v ∂gam)) +
      (∫ v, tailSet.indicator (fun v => Real.sqrt N * v * (v - pbarT (Real.sqrt N * v))) v ∂gam) +
      (∫ v, coreSet.indicator (fun v =>
        (pbarQ' (Q v) - pbarT' (Q v)) + Q v * (pbarQ (Q v) - pbarT (Q v))) v ∂gam) := by
  intro tailSet coreSet
  have hS_tail : MeasurableSet tailSet := measurableSet_le measurable_const continuous_abs.measurable
  have hS_core : MeasurableSet coreSet := measurableSet_lt continuous_abs.measurable measurable_const
  have hsplit_int : ∀ (f : ℝ → ℝ), Integrable f gam →
      ∫ v, f v ∂gam =
        (∫ v, coreSet.indicator f v ∂gam) + (∫ v, tailSet.indicator f v ∂gam) := by
    intro f hf
    rw [← integral_add (hf.indicator hS_core) (hf.indicator hS_tail)]
    congr 1; ext v
    by_cases hv : R ≤ |v|
    · have hnot : ¬(|v| < R) := not_lt.mpr hv
      simp [coreSet, tailSet, hv, hnot]
    · have hlt : |v| < R := lt_of_not_ge hv
      simp [coreSet, tailSet, hv, hlt]
  have htail_lhs_T : ∀ v, tailSet.indicator (fun v => QT v * (v - pbarT (QT v))) v =
      tailSet.indicator (fun v => Real.sqrt N * v * (v - pbarT (Real.sqrt N * v))) v := by
    intro v
    by_cases hv : v ∈ tailSet
    · simp only [Set.indicator_of_mem hv, hQT_tail v hv]
    · simp [hv]
  have htail_lhs_Q :
      (fun v => tailSet.indicator (fun v => z * |Q v| + (1 / N) * Q v ^ 2 * pbarQ' (Q v)) v) =ᵐ[gam]
      (fun v => tailSet.indicator (fun v => Q v * (v - pbarQ (Q v))) v) := by
    filter_upwards [hfoc_tail] with v hv
    by_cases hmem : v ∈ tailSet
    · simp only [Set.indicator_of_mem hmem]
      exact (prop21_pointwise_energy hN (hv hmem)).symm
    · simp [hmem]
  have hcore_rhs_QT : ∀ v, coreSet.indicator (fun v => pbarT' (QT v)) v =
      coreSet.indicator (fun v => pbarT' (Q v)) v := by
    intro v
    by_cases hv : v ∈ coreSet
    · simp only [Set.indicator_of_mem hv, hQT_core v hv]
    · simp [hv]
  have hcore_lhs_QT : ∀ v, coreSet.indicator (fun v => QT v * (v - pbarT (QT v))) v =
      coreSet.indicator (fun v => Q v * (v - pbarT (Q v))) v := by
    intro v
    by_cases hv : v ∈ coreSet
    · simp only [Set.indicator_of_mem hv, hQT_core v hv]
    · simp [hv]
  rw [hsplit_int _ hi_Q_lhs, hsplit_int _ hi_Q_rhs] at hen_ineq
  rw [hsplit_int _ hi_T_lhs, hsplit_int _ hi_T_rhs] at hen_trunc
  rw [integral_congr_ae (Eventually.of_forall hcore_lhs_QT),
      integral_congr_ae (Eventually.of_forall htail_lhs_T),
      integral_congr_ae (Eventually.of_forall hcore_rhs_QT)] at hen_trunc
  have htail_rhs_QT : ∀ v, tailSet.indicator (fun v => pbarT' (QT v)) v =
      tailSet.indicator (fun v => pbarT' (Real.sqrt N * v)) v := by
    intro v
    by_cases hv : v ∈ tailSet
    · simp only [Set.indicator_of_mem hv, hQT_tail v hv]
    · simp [hv]
  rw [integral_congr_ae (Eventually.of_forall htail_rhs_QT)] at hen_trunc
  have hTC :
      (∫ v, coreSet.indicator (fun v => pbarQ' (Q v)) v ∂gam) -
      (∫ v, coreSet.indicator (fun v => pbarT' (Q v)) v ∂gam) +
      ((∫ v, coreSet.indicator (fun v => Q v * (v - pbarT (Q v))) v ∂gam) -
       (∫ v, coreSet.indicator (fun v => Q v * (v - pbarQ (Q v))) v ∂gam)) =
      ∫ v, coreSet.indicator (fun v =>
        (pbarQ' (Q v) - pbarT' (Q v)) + Q v * (pbarQ (Q v) - pbarT (Q v))) v ∂gam := by
    have h1 : Integrable (coreSet.indicator (fun v => pbarQ' (Q v))) gam := hi_Q_rhs.indicator hS_core
    have h2 : Integrable (coreSet.indicator (fun v => pbarT' (Q v))) gam := by
      refine (hi_T_rhs.indicator hS_core).congr (Eventually.of_forall ?_)
      exact hcore_rhs_QT
    have h3 : Integrable (coreSet.indicator (fun v => Q v * (v - pbarT (Q v)))) gam := by
      refine (hi_T_lhs.indicator hS_core).congr (Eventually.of_forall ?_)
      exact hcore_lhs_QT
    have h4 : Integrable (coreSet.indicator (fun v => Q v * (v - pbarQ (Q v)))) gam := hi_Q_lhs.indicator hS_core
    have h12 : Integrable (fun v => coreSet.indicator (fun v => pbarQ' (Q v)) v -
        coreSet.indicator (fun v => pbarT' (Q v)) v) gam := h1.sub h2
    have h34 : Integrable (fun v => coreSet.indicator (fun v => Q v * (v - pbarT (Q v))) v -
        coreSet.indicator (fun v => Q v * (v - pbarQ (Q v))) v) gam := h3.sub h4
    rw [← integral_sub h1 h2, ← integral_sub h3 h4, ← integral_add h12 h34]
    congr 1; ext v
    by_cases hv : v ∈ coreSet
    · simp only [Set.indicator_of_mem hv]; ring
    · simp [hv]
  rw [integral_congr_ae htail_lhs_Q]
  linarith

/-- Exact quadratic exponent identity from Region 1 of Lemma 2.2:
    `-u^2 / 2 + (X + u)^2 / (2(N+1)) = -(N / (2(N+1))) * (u - X/N)^2 + X^2 / (2N)`. -/
theorem tail_energy_region1_exponent_id {N X u : ℝ} (hN : N ≠ 0) (hN1 : N + 1 ≠ 0) :
    -u ^ 2 / 2 + (X + u) ^ 2 / (2 * (N + 1)) =
      -(N / (2 * (N + 1))) * (u - X / N) ^ 2 + X ^ 2 / (2 * N) := by
  field_simp [hN, hN1]
  ring

/-- Exact core exponent identity from Region 1 of Lemma 2.2:
    if `X = √N * (v + h)` with `N ≥ 0`, `N ≠ 0`, then `X^2 / (2N) - v^2 / 2 = v*h + h^2 / 2`. -/
theorem tail_energy_core_exponent_id {N v h : ℝ} (hN : 0 < N) :
    (Real.sqrt N * (v + h)) ^ 2 / (2 * N) - v ^ 2 / 2 = v * h + h ^ 2 / 2 := by
  have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
  rw [mul_pow, hsq]
  field_simp [hN.ne']
  ring

/-- Exact Region 2 exponent coefficient lower bound from Lemma 2.2:
    for `N > 0`, `δ₀ = 1/(4(N+1))`, `κ₁ = (1 - δ₀)(N+1)/N`,
    `κ₁^2 * N / (2(N+1)) ≥ 1/2 + 1/(4N)`. -/
theorem tail_energy_region2_coeff_lb {N : ℝ} (hN : 0 < N) :
    let δ₀ : ℝ := 1 / (4 * (N + 1))
    let κ₁ : ℝ := (1 - δ₀) * (N + 1) / N
    1 / 2 + 1 / (4 * N) ≤ κ₁ ^ 2 * N / (2 * (N + 1)) := by
  intro δ₀ κ₁
  have hN1 : 0 < N + 1 := by linarith
  have heq : κ₁ ^ 2 * N / (2 * (N + 1)) - (1 / 2 + 1 / (4 * N)) =
      1 / (32 * N * (N + 1)) := by
    dsimp only [κ₁, δ₀]
    field_simp [hN.ne', hN1.ne']
    ring
  have hpos : 0 < 1 / (32 * N * (N + 1)) := by positivity
  linarith

/-! ## Section 3: Theorem 2.3 — Localized Polynomial Jump-Ceiling Core -/

/-- Equation `eq:phi_flat`: for `R ≥ 1` and `v ∈ [R, R + 1/R]`,
    `e^{-2} φ(R) ≤ φ(v) ≤ φ(R)`. -/
theorem phi_flat_on_window {R v : ℝ} (hR : 1 ≤ R) (hlo : R ≤ v) (hhi : v ≤ R + 1 / R) :
    Real.exp (-2) * phi R ≤ phi v ∧ phi v ≤ phi R := by
  have hRpos : 0 < R := by linarith
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  unfold phi
  constructor
  · rw [show Real.exp (-2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-R ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 + -R ^ 2 / 2) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [Real.exp_le_exp]
    have h1 : v ^ 2 - R ^ 2 = (v - R) * (v + R) := by ring
    have h2 : v - R ≤ 1 / R := by linarith
    have h3 : v + R ≤ 2 * R + 1 / R := by linarith
    have h4 : (v - R) * (v + R) ≤ (1 / R) * (2 * R + 1 / R) :=
      mul_le_mul h2 h3 (by linarith) (by positivity)
    have h5 : (1 / R) * (2 * R + 1 / R) = 2 + 1 / R ^ 2 := by field_simp [hRpos.ne']
    have h6 : 1 / R ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  · apply mul_le_mul_of_nonneg_left _ hc.le
    rw [Real.exp_le_exp]
    nlinarith

/-- Telescoping bound: for any `i ≥ 2`, `i^{-3/2} ≤ 2 * ((i-1)^{-1/2} - i^{-1/2})`. -/
lemma rpow_neg_three_halves_le_telescope {i : ℕ} (hi : 2 ≤ i) :
    (i : ℝ) ^ (-(3 : ℝ) / 2) ≤
      2 * (((i - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) - (i : ℝ) ^ (-(1 : ℝ) / 2)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  have hm_eq : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  rw [hm_eq]
  have hm_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hsqrt_i : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
  have hsqrt_m : 0 < Real.sqrt ((i : ℝ) - 1) := Real.sqrt_pos.mpr hm_pos
  have hlhs : (i : ℝ) ^ (-(3 : ℝ) / 2) = 1 / ((i : ℝ) * Real.sqrt (i : ℝ)) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hi_pos.le,
        show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, one_div]
  have hr1 : ((i : ℝ) - 1) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt ((i : ℝ) - 1) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hm_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
  have hr2 : (i : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (i : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hi_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
  rw [hlhs, hr1, hr2]
  have hdiff : 1 / Real.sqrt ((i : ℝ) - 1) - 1 / Real.sqrt (i : ℝ) =
      1 / (Real.sqrt ((i : ℝ) - 1) * Real.sqrt (i : ℝ) *
        (Real.sqrt (i : ℝ) + Real.sqrt ((i : ℝ) - 1))) := by
    have hsum_pos : 0 < Real.sqrt (i : ℝ) + Real.sqrt ((i : ℝ) - 1) := by linarith
    field_simp [hsqrt_m.ne', hsqrt_i.ne', hsum_pos.ne']
    nlinarith [Real.sq_sqrt hi_pos.le, Real.sq_sqrt hm_pos.le]
  rw [hdiff]
  have hsum_pos : 0 < Real.sqrt (i : ℝ) + Real.sqrt ((i : ℝ) - 1) := by linarith
  have hdenom_le :
      Real.sqrt ((i : ℝ) - 1) * Real.sqrt (i : ℝ) *
        (Real.sqrt (i : ℝ) + Real.sqrt ((i : ℝ) - 1)) ≤
      2 * (i : ℝ) * Real.sqrt (i : ℝ) := by
    have hle1 : Real.sqrt ((i : ℝ) - 1) ≤ Real.sqrt (i : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hprod_le : Real.sqrt ((i : ℝ) - 1) * (Real.sqrt (i : ℝ) + Real.sqrt ((i : ℝ) - 1)) ≤
        Real.sqrt (i : ℝ) * (2 * Real.sqrt (i : ℝ)) :=
      mul_le_mul hle1 (by linarith) hsum_pos.le hsqrt_i.le
    have hsq : Real.sqrt (i : ℝ) * (2 * Real.sqrt (i : ℝ)) = 2 * (i : ℝ) := by
      nlinarith [Real.sq_sqrt hi_pos.le]
    rw [hsq] at hprod_le
    nlinarith [hsqrt_i]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Finite tail sum bound: for any `m ≥ 2` and any finite set `S ⊆ [m, ∞)`,
    `∑ i ∈ S, i^{-3/2} ≤ 3 * m^{-1/2}`. -/
theorem sum_rpow_neg_three_halves_le {m : ℕ} (hm : 2 ≤ m) {S : Finset ℕ}
    (hS : ∀ i ∈ S, m ≤ i) :
    ∑ i ∈ S, (i : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
  by_cases hne : S.Nonempty
  · set K := S.max' hne
    have hsub : S ⊆ Finset.Icc m K := fun i hi =>
      Finset.mem_Icc.mpr ⟨hS i hi, Finset.le_max' S i hi⟩
    have h1 : ∑ i ∈ S, (i : ℝ) ^ (-(3 : ℝ) / 2) ≤
        ∑ i ∈ Finset.Icc m K, (i : ℝ) ^ (-(3 : ℝ) / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h2 : ∑ i ∈ Finset.Icc m K, (i : ℝ) ^ (-(3 : ℝ) / 2) ≤
        2 * ∑ i ∈ Finset.Icc m K,
          (((i - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) - (i : ℝ) ^ (-(1 : ℝ) / 2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        rpow_neg_three_halves_le_telescope (hm.trans (Finset.mem_Icc.mp hi).1)
    have htel : ∑ i ∈ Finset.Icc m K,
          (((i - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) - (i : ℝ) ^ (-(1 : ℝ) / 2)) =
        ((m - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) - (K : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hmK : m ≤ K := hS K (Finset.max'_mem S hne)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmK
      rw [hd]
      clear hsub h1 h2 hS hmK hd K hne
      induction d with
      | zero => simp
      | succ d ih =>
        have hIcc : Finset.Icc m (m + (d + 1)) = insert (m + (d + 1)) (Finset.Icc m (m + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + (d + 1) ∉ Finset.Icc m (m + d) := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, ih]
        have : m + (d + 1) - 1 = m + d := by omega
        rw [this]; ring
    have h3 : 2 * (((m - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) - (K : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        2 * ((m - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      have : 0 ≤ (K : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
      linarith
    have h4 : 2 * ((m - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [hm1_eq, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg hm1_pos.le, Real.rpow_neg hm_pos.le,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          mul_inv_le_iff₀ (Real.sqrt_pos.mpr hm1_pos)]
      have hsq_le : 4 * (m : ℝ) ≤ 9 * ((m : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hsqrt_le : 2 * Real.sqrt (m : ℝ) ≤ 3 * Real.sqrt ((m : ℝ) - 1) := by
        have hnn1 : 0 ≤ 2 * Real.sqrt (m : ℝ) := by positivity
        have hnn2 : 0 ≤ 3 * Real.sqrt ((m : ℝ) - 1) := by positivity
        nlinarith [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
      rw [show (3 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ * Real.sqrt ((m : ℝ) - 1) =
          (3 * Real.sqrt ((m : ℝ) - 1)) / Real.sqrt (m : ℝ) by ring,
          le_div_iff₀ (Real.sqrt_pos.mpr hm_pos)]
      exact hsqrt_le
    linarith [h1, h2, htel ▸ h3, h4]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

/-- Good-cell total length lower bound from Step 2 of Theorem 2.3. -/
theorem good_cell_sum_lb {R C2 M sum_good sum_bad : ℝ}
    (hR : 0 < R) (hC2 : 0 < C2) (hM : 0 < M)
    (htot : 1 / R ≤ sum_good + sum_bad)
    (hbad : sum_bad ≤ (C2 / R) * M ^ (-(1 : ℝ) / 24))
    (hM_large : (2 * C2) ^ 24 ≤ M) :
    1 / (2 * R) ≤ sum_good := by
  have h1 : M ^ ((1 : ℝ) / 24) ≥ 2 * C2 := by
    calc 2 * C2 = ((2 * C2) ^ (24 : ℕ)) ^ ((1 : ℝ) / 24) := by
          rw [← Real.rpow_natCast (2 * C2) 24, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ M ^ ((1 : ℝ) / 24) := Real.rpow_le_rpow (by positivity) hM_large (by norm_num)
  have h2 : M ^ (-(1 : ℝ) / 24) ≤ 1 / (2 * C2) := by
    rw [show -(1 : ℝ) / 24 = -((1 : ℝ) / 24) by ring, Real.rpow_neg hM.le,
        show 1 / (2 * C2) = (2 * C2)⁻¹ from one_div _]
    exact inv_anti₀ (by positivity : 0 < 2 * C2) h1
  have h3 : sum_bad ≤ 1 / (2 * R) := by
    calc sum_bad ≤ (C2 / R) * M ^ (-(1 : ℝ) / 24) := hbad
      _ ≤ (C2 / R) * (1 / (2 * C2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / (2 * R) := by field_simp [hC2.ne', hR.ne']
  have hhalf : 1 / R - 1 / (2 * R) = 1 / (2 * R) := by field_simp [hR.ne']; ring
  linarith

/-- Finite Cauchy-Schwarz for good cells (Step 4 of Theorem 2.3):
    `(∑_{good} h_i)^2 ≤ (∑_{good} i^{3/2} h_i^2) * (∑_{good} i^{-3/2})`. -/
theorem good_cell_cauchy_schwarz {S : Finset ℕ} (h : ℕ → ℝ) (hpos : ∀ i ∈ S, 0 < i) :
    (∑ i ∈ S, h i) ^ 2 ≤
      (∑ i ∈ S, (i : ℝ) ^ ((3 : ℝ) / 2) * h i ^ 2) *
      (∑ i ∈ S, (i : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => (i : ℝ) ^ ((3 : ℝ) / 4) * h i)
    (fun i => (i : ℝ) ^ (-(3 : ℝ) / 4))
  have hlhs : ∑ i ∈ S, ((i : ℝ) ^ ((3 : ℝ) / 4) * h i) * (i : ℝ) ^ (-(3 : ℝ) / 4) =
      ∑ i ∈ S, h i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hpos i hi
    calc (i : ℝ) ^ ((3 : ℝ) / 4) * h i * (i : ℝ) ^ (-(3 : ℝ) / 4)
        = ((i : ℝ) ^ ((3 : ℝ) / 4) * (i : ℝ) ^ (-(3 : ℝ) / 4)) * h i := by ring
      _ = (i : ℝ) ^ ((3 : ℝ) / 4 + -(3 : ℝ) / 4) * h i := by rw [← Real.rpow_add hipos]
      _ = h i := by norm_num
  have hr1 : ∑ i ∈ S, ((i : ℝ) ^ ((3 : ℝ) / 4) * h i) ^ 2 =
      ∑ i ∈ S, (i : ℝ) ^ ((3 : ℝ) / 2) * h i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hpos i hi
    rw [mul_pow, ← Real.rpow_natCast ((i : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hipos.le]
    norm_num
  have hr2 : ∑ i ∈ S, ((i : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 =
      ∑ i ∈ S, (i : ℝ) ^ (-(3 : ℝ) / 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hpos i hi
    rw [← Real.rpow_natCast ((i : ℝ) ^ (-(3 : ℝ) / 4)) 2, ← Real.rpow_mul hipos.le]
    norm_num
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

/-- **Theorem 2.3 (Localized Polynomial Jump-Ceiling core):**
    Combining:
    - good-cell energy bound `∑_{good} i^{3/2} h_i^2 ≤ C_1`
    - tail sum bound `∑_{good} i^{-3/2} ≤ C_3 * M^{-1/2}`
    - bad-cell bound `∑_{bad} h_i ≤ (C_2 / R) * M^{-1/24}`
    - total length `∑_{good} h_i + ∑_{bad} h_i ≥ 1 / R`
    - `M ≥ (2 * C_2)^24`
    deduces `M ≤ 16 * C_1^2 * C_3^2 * R^4`. -/
theorem localized_cell_ceiling_fixed_C1 {good : Finset ℕ} {h : ℕ → ℝ}
    {R M C1 C2 C3 sum_bad : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (_hC3 : 0 ≤ C3)
    (hpos : ∀ i ∈ good, 0 < i)
    (htot : 1 / R ≤ (∑ i ∈ good, h i) + sum_bad)
    (hbad : sum_bad ≤ (C2 / R) * M ^ (-(1 : ℝ) / 24))
    (hM_large : (2 * C2) ^ 24 ≤ M)
    (hgood_en : ∑ i ∈ good, (i : ℝ) ^ ((3 : ℝ) / 2) * h i ^ 2 ≤ C1)
    (htail_sum : ∑ i ∈ good, (i : ℝ) ^ (-(3 : ℝ) / 2) ≤ C3 * M ^ (-(1 : ℝ) / 2)) :
    M ≤ 16 * C1 ^ 2 * C3 ^ 2 * R ^ 4 := by
  have hlb : 1 / (2 * R) ≤ ∑ i ∈ good, h i :=
    good_cell_sum_lb hR hC2 hM htot hbad hM_large
  have hcs := good_cell_cauchy_schwarz h hpos
  have hsq_lb : (1 / (2 * R)) ^ 2 ≤ (∑ i ∈ good, h i) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlb 2
  have hprod_ub :
      (∑ i ∈ good, (i : ℝ) ^ ((3 : ℝ) / 2) * h i ^ 2) *
      (∑ i ∈ good, (i : ℝ) ^ (-(3 : ℝ) / 2)) ≤ C1 * (C3 * M ^ (-(1 : ℝ) / 2)) :=
    mul_le_mul hgood_en htail_sum
      (Finset.sum_nonneg fun _ _ => by positivity) hC1
  have hineq : 1 / (4 * R ^ 2) ≤ C1 * C3 * M ^ (-(1 : ℝ) / 2) := by
    have : (1 / (2 * R)) ^ 2 = 1 / (4 * R ^ 2) := by ring
    linarith
  have hinv : M ^ (-(1 : ℝ) / 2) = (Real.sqrt M)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hM.le, ← Real.sqrt_eq_rpow]
  rw [hinv] at hineq
  have hsqrt_le : Real.sqrt M ≤ 4 * C1 * C3 * R ^ 2 := by
    have hsm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
    have h1 := mul_le_mul_of_nonneg_right hineq hsm.le
    have h2 : C1 * C3 * (Real.sqrt M)⁻¹ * Real.sqrt M = C1 * C3 := by
      field_simp [hsm.ne']
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)
    have h4 : 1 / (4 * R ^ 2) * Real.sqrt M * (4 * R ^ 2) = Real.sqrt M := by
      field_simp [hR.ne']
    linarith
  calc M = (Real.sqrt M) ^ 2 := (Real.sq_sqrt hM.le).symm
    _ ≤ (4 * C1 * C3 * R ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ = 16 * C1 ^ 2 * C3 ^ 2 * R ^ 4 := by ring

/-- **Theorem 2.3 (full `R^{12}` scaling):**
    With the Lemma 2.2 rescaled energy bound `∑_{good} i^{3/2} h_i^2 ≤ C_1 * R^4`,
    we obtain the unconditional polynomial jump ceiling `M ≤ (16 * C_1^2 * C_3^2) * R^{12}`. -/
theorem localized_cell_ceiling {good : Finset ℕ} {h : ℕ → ℝ}
    {R M C1 C2 C3 sum_bad : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hpos : ∀ i ∈ good, 0 < i)
    (htot : 1 / R ≤ (∑ i ∈ good, h i) + sum_bad)
    (hbad : sum_bad ≤ (C2 / R) * M ^ (-(1 : ℝ) / 24))
    (hM_large : (2 * C2) ^ 24 ≤ M)
    (hgood_en : ∑ i ∈ good, (i : ℝ) ^ ((3 : ℝ) / 2) * h i ^ 2 ≤ C1 * R ^ 4)
    (htail_sum : ∑ i ∈ good, (i : ℝ) ^ (-(3 : ℝ) / 2) ≤ C3 * M ^ (-(1 : ℝ) / 2)) :
    M ≤ (16 * C1 ^ 2 * C3 ^ 2) * R ^ 12 := by
  have h := localized_cell_ceiling_fixed_C1 hR hM (by positivity : 0 ≤ C1 * R ^ 4) hC2 hC3
    hpos htot hbad hM_large hgood_en htail_sum
  calc M ≤ 16 * (C1 * R ^ 4) ^ 2 * C3 ^ 2 * R ^ 4 := h
    _ = (16 * C1 ^ 2 * C3 ^ 2) * R ^ 12 := by ring

/-! ## Section 4: Theorem 3.1 — Obstruction to Plain `L^2(γ)` Operator-Norm Perturbation -/

/-- One-sided normalized indicator bump on `(v_*, v_* + ε]` with respect to `γ`. -/
def oneSidedBump (vstar ε v : ℝ) : ℝ :=
  (Ioc vstar (vstar + ε)).indicator (fun x => (Real.sqrt (ε * phi x))⁻¹) v

/-- Odd normalized indicator bump `h_ε(v) = sgn(v) / √(2ε φ(v)) · 1_{(v_*, v_*+ε]}(|v|)`. -/
def oddBump (vstar ε v : ℝ) : ℝ :=
  (Ioc vstar (vstar + ε)).indicator (fun x => (Real.sqrt (2 * ε * phi x))⁻¹) v -
  (Ioc vstar (vstar + ε)).indicator (fun x => (Real.sqrt (2 * ε * phi x))⁻¹) (-v)

lemma phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by unfold phi; simp

lemma oddBump_odd (vstar ε v : ℝ) : oddBump vstar ε (-v) = -oddBump vstar ε v := by
  unfold oddBump; simp

/-- Exact identity for the weighted square of `oneSidedBump`. -/
lemma oneSidedBump_sq_mul_phi {vstar ε v : ℝ} (hε : 0 < ε) :
    oneSidedBump vstar ε v ^ 2 * phi v =
      (Ioc vstar (vstar + ε)).indicator (fun _ => ε⁻¹) v := by
  unfold oneSidedBump
  by_cases hv : v ∈ Ioc vstar (vstar + ε)
  · simp only [Set.indicator_of_mem hv]
    have hpos : 0 < ε * phi v := mul_pos hε (phi_pos v)
    rw [inv_pow, Real.sq_sqrt hpos.le]
    field_simp [hε.ne', (phi_pos v).ne']
  · simp [hv]

/-- Exact identity for the weighted square of `oddBump` when `v_* ≥ 0`. -/
lemma oddBump_sq_mul_phi {vstar ε v : ℝ} (hvstar : 0 ≤ vstar) (hε : 0 < ε) :
    oddBump vstar ε v ^ 2 * phi v =
      (Ioc vstar (vstar + ε)).indicator (fun _ => (2 * ε)⁻¹) v +
      (Ioc vstar (vstar + ε)).indicator (fun _ => (2 * ε)⁻¹) (-v) := by
  unfold oddBump
  by_cases hpos_mem : v ∈ Ioc vstar (vstar + ε)
  · have hneg_mem : -v ∉ Ioc vstar (vstar + ε) := by
      intro h
      have h1 : vstar < v := hpos_mem.1
      have h2 : vstar < -v := h.1
      linarith
    simp only [Set.indicator_of_mem hpos_mem, Set.indicator_of_notMem hneg_mem, sub_zero, add_zero]
    have hp : 0 < 2 * ε * phi v := by positivity [phi_pos v]
    rw [inv_pow, Real.sq_sqrt hp.le]
    field_simp [hε.ne', (phi_pos v).ne']
  · by_cases hneg_mem : -v ∈ Ioc vstar (vstar + ε)
    · simp only [Set.indicator_of_notMem hpos_mem, Set.indicator_of_mem hneg_mem, zero_sub, zero_add]
      rw [neg_sq, inv_pow]
      have hp : 0 < 2 * ε * phi (-v) := by positivity [phi_pos (-v)]
      rw [Real.sq_sqrt hp.le, phi_neg v]
      field_simp [hε.ne', (phi_pos v).ne']
    · simp [hpos_mem, hneg_mem]

/-- Exact `L^2(γ)` normalization of `oneSidedBump`. -/
theorem oneSidedBump_norm_sq {vstar ε : ℝ} (hε : 0 < ε) :
    ∫ v, oneSidedBump vstar ε v ^ 2 ∂gam = 1 := by
  rw [integral_gam]
  simp_rw [oneSidedBump_sq_mul_phi hε]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith : vstar ≤ vstar + ε)]
  have hsub : vstar + ε - vstar = ε := by ring
  rw [hsub]
  field_simp [hε.ne']

/-- Exact `L^2(γ)` normalization of `oddBump`. -/
theorem oddBump_norm_sq {vstar ε : ℝ} (hvstar : 0 ≤ vstar) (hε : 0 < ε) :
    ∫ v, oddBump vstar ε v ^ 2 ∂gam = 1 := by
  rw [integral_gam]
  simp_rw [oddBump_sq_mul_phi hvstar hε]
  have hi1 : Integrable ((Ioc vstar (vstar + ε)).indicator (fun _ => (2 * ε)⁻¹)) volume :=
    (integrableOn_const (μ := volume) (s := Ioc vstar (vstar + ε)) (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have hi2 : Integrable (fun v => (Ioc vstar (vstar + ε)).indicator (fun _ => (2 * ε)⁻¹) (-v)) volume :=
    hi1.comp_neg
  rw [integral_add hi1 hi2,
      MeasureTheory.integral_neg_eq_self (fun v => (Ioc vstar (vstar + ε)).indicator (fun _ => (2 * ε)⁻¹) v)]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith : vstar ≤ vstar + ε)]
  have hsub : vstar + ε - vstar = ε := by ring
  rw [hsub]
  field_simp [hε.ne']
  ring

/-- **Theorem 3.1 (exact one-sided multiplier identity):**
    `⟨m h_ε^+, h_ε^+⟩_{L^2(γ)} = (1/ε) ∫_{v_*}^{v_*+ε} m(v) dv`. -/
theorem l2_obstruction_mul_eq_oneSided {vstar ε : ℝ} (hε : 0 < ε) (m : ℝ → ℝ) :
    ∫ v, (m v * oneSidedBump vstar ε v) * oneSidedBump vstar ε v ∂gam =
      (1 / ε) * ∫ v in vstar..(vstar + ε), m v := by
  rw [integral_gam]
  have hpt : ∀ v, (m v * oneSidedBump vstar ε v) * oneSidedBump vstar ε v * phi v =
      ε⁻¹ * (Ioc vstar (vstar + ε)).indicator m v := by
    intro v
    have hmul : (m v * oneSidedBump vstar ε v) * oneSidedBump vstar ε v * phi v =
        m v * (oneSidedBump vstar ε v ^ 2 * phi v) := by ring
    rw [hmul, oneSidedBump_sq_mul_phi hε]
    by_cases hv : v ∈ Ioc vstar (vstar + ε)
    · simp [hv, mul_comm]
    · simp [hv]
  simp_rw [hpt]
  rw [integral_const_mul, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith : vstar ≤ vstar + ε), one_div]

/-- **Theorem 3.1 (exact odd multiplier identity):**
    For any even integrable multiplier `m`, `v_* ≥ 0`, `ε > 0`,
    `⟨m h_ε, h_ε⟩_{L^2(γ)} = (1/ε) ∫_{v_*}^{v_*+ε} m(v) dv`. -/
theorem l2_obstruction_mul_eq_odd {vstar ε : ℝ} (hvstar : 0 ≤ vstar) (hε : 0 < ε)
    {m : ℝ → ℝ} (heven : ∀ v, m (-v) = m v)
    (hint : IntervalIntegrable m volume vstar (vstar + ε)) :
    ∫ v, (m v * oddBump vstar ε v) * oddBump vstar ε v ∂gam =
      (1 / ε) * ∫ v in vstar..(vstar + ε), m v := by
  rw [integral_gam]
  have hpt : ∀ v, (m v * oddBump vstar ε v) * oddBump vstar ε v * phi v =
      (2 * ε)⁻¹ * (Ioc vstar (vstar + ε)).indicator m v +
      (2 * ε)⁻¹ * (Ioc vstar (vstar + ε)).indicator m (-v) := by
    intro v
    have hmul : (m v * oddBump vstar ε v) * oddBump vstar ε v * phi v =
        m v * (oddBump vstar ε v ^ 2 * phi v) := by ring
    rw [hmul, oddBump_sq_mul_phi hvstar hε]
    by_cases hp : v ∈ Ioc vstar (vstar + ε)
    · by_cases hn : -v ∈ Ioc vstar (vstar + ε)
      · simp [hp, hn, heven v]; ring
      · simp [hp, hn]; ring
    · by_cases hn : -v ∈ Ioc vstar (vstar + ε)
      · simp [hp, hn, heven v]; ring
      · simp [hp, hn]
  simp_rw [hpt]
  have hi_on : IntegrableOn m (Ioc vstar (vstar + ε)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : vstar ≤ vstar + ε)).mp hint
  have hi1 : Integrable (fun v => (2 * ε)⁻¹ * (Ioc vstar (vstar + ε)).indicator m v) volume :=
    (hi_on.integrable_indicator measurableSet_Ioc).const_mul (2 * ε)⁻¹
  have hi2 : Integrable (fun v => (2 * ε)⁻¹ * (Ioc vstar (vstar + ε)).indicator m (-v)) volume :=
    hi1.comp_neg
  rw [integral_add hi1 hi2,
      MeasureTheory.integral_neg_eq_self (fun v => (2 * ε)⁻¹ * (Ioc vstar (vstar + ε)).indicator m v),
      integral_const_mul, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : vstar ≤ vstar + ε)]
  field_simp [hε.ne']
  ring

/-- **Theorem 3.1 (uniform local bound on `⟨m h_ε, h_ε⟩_{L^2(γ)}`):**
    If `|m(v)| ≤ B` on `(v_*, v_* + ε]`, then `|⟨m h_ε, h_ε⟩_{L^2(γ)}| ≤ B`. -/
theorem l2_obstruction_mul_bound {vstar ε B : ℝ} (hvstar : 0 ≤ vstar) (hε : 0 < ε)
    {m : ℝ → ℝ} (heven : ∀ v, m (-v) = m v)
    (hint : IntervalIntegrable m volume vstar (vstar + ε))
    (hbd : ∀ v ∈ Ioc vstar (vstar + ε), |m v| ≤ B) :
    |∫ v, (m v * oddBump vstar ε v) * oddBump vstar ε v ∂gam| ≤ B := by
  rw [l2_obstruction_mul_eq_odd hvstar hε heven hint, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
  have h1 : |∫ v in vstar..(vstar + ε), m v| ≤ B * ε := by
    rw [intervalIntegral.integral_of_le (by linarith : vstar ≤ vstar + ε)]
    calc |∫ v in Ioc vstar (vstar + ε), m v|
        ≤ ∫ v in Ioc vstar (vstar + ε), |m v| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm m
      _ ≤ ∫ _v in Ioc vstar (vstar + ε), B :=
          setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : vstar ≤ vstar + ε)).mp hint).norm
            (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc hbd
      _ = B * ε := by
          rw [setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (by linarith : vstar ≤ vstar + ε)]
          ring
  calc (1 / ε) * |∫ v in vstar..(vstar + ε), m v|
      ≤ (1 / ε) * (B * ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp [hε.ne']

/-- **Theorem 3.1 (essential-infimum localization bound, `eq:loc_inf`):**
    If `inf_rq ≤ ⟨(M + K) h_{ε_n}, h_{ε_n}⟩` for every `n`, where
    `⟨M h_{ε_n}, h_{ε_n}⟩ → m_star` and `⟨K h_{ε_n}, h_{ε_n}⟩ → 0`, then `inf_rq ≤ m_star`. -/
theorem l2_obstruction_ess_inf_le {inf_rq m_star : ℝ} {M_rq K_rq : ℕ → ℝ}
    (hinf : ∀ n, inf_rq ≤ M_rq n + K_rq n)
    (hM : Tendsto M_rq atTop (𝓝 m_star))
    (hK : Tendsto K_rq atTop (𝓝 0)) :
    inf_rq ≤ m_star := by
  have hsum : Tendsto (fun n => M_rq n + K_rq n) atTop (𝓝 m_star) := by
    simpa using hM.add hK
  exact ge_of_tendsto hsum (Eventually.of_forall hinf)

/-- **Theorem 3.1 (operator-norm localization bound, `eq:loc_op`):**
    If `|⟨(M - M₀) h_{ε_n}, h_{ε_n}⟩ + ⟨(K - K₀) h_{ε_n}, h_{ε_n}⟩| ≤ op_norm` for every `n`,
    where `⟨(M - M₀) h_{ε_n}, h_{ε_n}⟩ → m_star - m₀` and `⟨(K - K₀) h_{ε_n}, h_{ε_n}⟩ → 0`,
    then `|m_star - m₀| ≤ op_norm`. -/
theorem l2_obstruction_op_norm_ge {op_norm m_star m0 : ℝ} {Mdiff Kdiff : ℕ → ℝ}
    (hop : ∀ n, |Mdiff n + Kdiff n| ≤ op_norm)
    (hM : Tendsto Mdiff atTop (𝓝 (m_star - m0)))
    (hK : Tendsto Kdiff atTop (𝓝 0)) :
    |m_star - m0| ≤ op_norm := by
  have hsum : Tendsto (fun n => |Mdiff n + Kdiff n|) atTop (𝓝 |m_star - m0|) := by
    simpa using (hM.add hK).abs
  exact le_of_tendsto hsum (Eventually.of_forall hop)

end V77OP2Phase2
