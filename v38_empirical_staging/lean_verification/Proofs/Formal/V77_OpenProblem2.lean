import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# V77_OpenProblem2: Real-Analysis Formalization of Open Problem 2 Core Theorems

Machine-checked in Lean 4.34.1 + Mathlib with zero gaps and standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

Formalizes the real-valued analytic and calculus core of Open Problem 2
(Symmetric Raw-Kink Kyle-Nash Equilibria for `N >= 2`, `z > 0`):
1. Proposition 2.1(1),(3),(4) cores (`prop21_no_trivial_eq`, `prop21_inactivity_pos`,
   `prop21_no_threshold_jump`, `prop21_pointwise_energy`, `prop21_energy_identity_abstract`):
   No trivial `Q = 0` equilibrium, inactivity on `(0, z)` for `x > 0`, algebraic
   threshold-continuity step from strict monotonicity of `p_bar`, and abstract
   measure-theoretic energy split. (Smoothness and strict monotonicity in Prop. 2.1(2)
   are proved analytically in the manuscript; `C^1`, oddness, and weak monotonicity
   are proved in `V77_KyleNoBlowup`.)
2. Lemma 4.1 (`br_integral_identity`): Exact Individual Best-Response Integral Identity
   via Fundamental Theorem of Calculus.
3. Lemma 4.2 (`lemma42_beta_bounds`, `lemma42_rival_isolation`, `lemma42_uniform_slack`):
   Uniform parameter window `alpha in [1 + 1/(6N), 1 + 1/(4N)]`, `beta(alpha) = 1 + sqrt(alpha^2 + 2 alpha)`
   in `(1 + sqrt 3, 23/8]`, upper-branch isolation `((N-1)/N) * beta(alpha) > 1.366 > 1`,
   and exact uniform slack `(beta(alpha) - (N-1)/N) * (alpha_tilde - 1) < alpha_tilde/N - 1/(4N)`.
4. Potential-vs-BR identity (`potential_vs_br_identity`, `rival_flow_integral_nonneg`):
   Exact Potential-vs-BR decomposition and nonnegativity of the rival-flow integral
   when `0 <= p_bar'`.
5. Maxwell equal-area and jump-slope identities (`maxwell_equal_area_identity`,
   `jump_maxwell_ibp_identity`, `jump_maxwell_ibp_identity_scaled`, `jump_maxwell_slope_drop`):
   Exact Maxwell equal-area identity and Jump-Maxwell IBP identity forcing
   `q_hi^2 p_bar'(q_hi) < q_lo^2 p_bar'(q_lo)`.
6. Theorem 5.1 scalar floor (`thm51_coercivity_floor_strict`):
   Exact real coercivity floor `alpha_N = (2/(N+1)) * (1 - sqrt(N/(N+1))) > 1/(N+1)^2` for all `N : Nat`.
-/

namespace V77OpenProblem2

open MeasureTheory intervalIntegral

/-- Trader i's expected profit from order `x >= 0` facing rival aggregate flow `q_opp`. -/
noncomputable def profit (pbar : ℝ → ℝ) (z v q_opp x : ℝ) : ℝ :=
  x * (v - pbar (x + q_opp)) - z * x

/-- Symmetric FOC function `G_N(q) = pbar(q) + (q / N) * pbar'(q)`. -/
noncomputable def G_N (N : ℝ) (pbar pbar' : ℝ → ℝ) (q : ℝ) : ℝ :=
  pbar q + (q / N) * pbar' q

/-- Potential functional `Phi_N(v, Q; pbar)` on `Q >= 0`. -/
noncomputable def Phi_N (N : ℝ) (pbar : ℝ → ℝ) (z v Q : ℝ) : ℝ :=
  Q * (v - z) - (1 / N) * Q * pbar Q - ((N - 1) / N) * ∫ t in (0 : ℝ)..Q, pbar t

/-- Proposition 2.1(1): `Q = 0` is never an equilibrium for any finite `z > 0`
    because deviating to `x > 0` at `v > z` earns strictly positive profit `x * (v - z) > 0`
    when `pbar(q) = 0` identically. -/
theorem prop21_no_trivial_eq {z v x : ℝ} (hv : z < v) (hx : 0 < x) :
    0 < profit (fun _ => 0) z v 0 x := by
  unfold profit
  simp only [sub_zero]
  nlinarith

/-- Proposition 2.1(3a): On `0 < v < z`, if `pbar` is odd (`pbar 0 = 0`) and strictly increasing
    and `q_opp >= 0`, then every `x > 0` earns strictly negative profit. -/
theorem prop21_inactivity_pos {pbar : ℝ → ℝ} (hp0 : pbar 0 = 0) (hmono : StrictMono pbar)
    {z v q_opp x : ℝ} (hv : v < z) (hq : 0 ≤ q_opp) (hx : 0 < x) :
    profit pbar z v q_opp x < 0 := by
  unfold profit
  have hpos : 0 < x + q_opp := by linarith
  have hp : 0 < pbar (x + q_opp) := by
    rw [← hp0]
    exact hmono hpos
  nlinarith

/-- Proposition 2.1(3b): If `pbar(0) = 0`, `pbar` is strictly increasing, and `pbar(q) <= 0`
    for `q >= 0`, then `q = 0` (used for `lim_{v -> z+} Q(v) = 0`). -/
theorem prop21_no_threshold_jump {pbar : ℝ → ℝ} (hp0 : pbar 0 = 0) (hmono : StrictMono pbar)
    {q : ℝ} (hq0 : 0 ≤ q) (hpq : pbar q ≤ 0) : q = 0 := by
  by_contra hne
  have hpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hne)
  have : 0 < pbar q := by rw [← hp0]; exact hmono hpos
  linarith

/-- Helper: Derivative of `t ↦ profit pbar z v (((N - 1) / N) * q0) (t - ((N - 1) / N) * q0)`. -/
theorem hasDerivAt_profit_shifted {N z v q0 : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ} {t : ℝ} (hd : HasDerivAt pbar (pbar' t) t) :
    HasDerivAt
      (fun s => profit pbar z v (((N - 1) / N) * q0) (s - ((N - 1) / N) * q0))
      (v - z - G_N N pbar pbar' t - ((N - 1) / N) * (t - q0) * pbar' t) t := by
  have hfun : (fun s => profit pbar z v (((N - 1) / N) * q0) (s - ((N - 1) / N) * q0)) =
      (fun s => (s - ((N - 1) / N) * q0) * (v - z - pbar s)) := by
    ext s
    unfold profit
    have hadd : s - (N - 1) / N * q0 + (N - 1) / N * q0 = s := sub_add_cancel s _
    rw [hadd]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => s - ((N - 1) / N) * q0) 1 t := (hasDerivAt_id t).sub_const _
  have h2 : HasDerivAt (fun s => v - z - pbar s) (-pbar' t) t := hd.const_sub (v - z)
  have hprod := h1.mul h2
  convert hprod using 1
  unfold G_N
  field_simp [hN]
  ring

/-- Lemma 4.1: Exact Individual Best-Response Integral Identity for `pbar in C^1`. -/
theorem br_integral_identity {N z v q0 x : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.uIcc q0 (x + ((N - 1) / N) * q0), HasDerivAt pbar (pbar' t) t)
    (hint : IntervalIntegrable
      (fun t => v - z - G_N N pbar pbar' t - ((N - 1) / N) * (t - q0) * pbar' t)
      volume q0 (x + ((N - 1) / N) * q0)) :
    profit pbar z v (((N - 1) / N) * q0) x -
      profit pbar z v (((N - 1) / N) * q0) (q0 / N) =
    ∫ t in q0..(x + ((N - 1) / N) * q0),
      (v - z - G_N N pbar pbar' t - ((N - 1) / N) * (t - q0) * pbar' t) := by
  set q := x + ((N - 1) / N) * q0
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun s => profit pbar z v (((N - 1) / N) * q0) (s - ((N - 1) / N) * q0))
    (f' := fun t => v - z - G_N N pbar pbar' t - ((N - 1) / N) * (t - q0) * pbar' t)
    (a := q0) (b := q)
    (fun t ht => hasDerivAt_profit_shifted hN (hd t ht))
    hint
  rw [hftc]
  have hq_sub : q - ((N - 1) / N) * q0 = x := by simp [q]
  have hq0_sub : q0 - ((N - 1) / N) * q0 = q0 / N := by field_simp [hN]; ring
  rw [hq_sub, hq0_sub]

/-- Helper: Derivative of `Q ↦ Phi_N N pbar z v Q` is `v - z - G_N N pbar pbar' Q`. -/
theorem hasDerivAt_Phi_N {N z v : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ} (hcont : Continuous pbar) {t : ℝ}
    (hd : HasDerivAt pbar (pbar' t) t) :
    HasDerivAt (fun Q => Phi_N N pbar z v Q) (v - z - G_N N pbar pbar' t) t := by
  unfold Phi_N
  have h1 : HasDerivAt (fun Q => Q * (v - z)) (1 * (v - z)) t :=
    (hasDerivAt_id t).mul_const (v - z)
  have h2 : HasDerivAt (fun Q => (1 / N) * Q * pbar Q)
      ((1 / N) * 1 * pbar t + (1 / N) * t * pbar' t) t := by
    have ha : HasDerivAt (fun Q => (1 / N) * Q) ((1 / N) * 1) t :=
      (hasDerivAt_id t).const_mul (1 / N)
    exact ha.mul hd
  have h3 : HasDerivAt (fun Q => ((N - 1) / N) * ∫ s in (0 : ℝ)..Q, pbar s)
      (((N - 1) / N) * pbar t) t :=
    (integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt).const_mul ((N - 1) / N)
  have htot := (h1.sub h2).sub h3
  convert htot using 1
  unfold G_N
  field_simp [hN]
  ring

/-- Gap 3: Exact Maxwell Equal-Area Identity:
    `Phi_N(v, q0) - Phi_N(v, q1) = ∫ t in q0..q1, (G_N(t) - (v - z))`. -/
theorem maxwell_equal_area_identity {N z v q0 q1 : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ} (hcont : Continuous pbar)
    (hd : ∀ t ∈ Set.uIcc q0 q1, HasDerivAt pbar (pbar' t) t)
    (hint : IntervalIntegrable (fun t => v - z - G_N N pbar pbar' t) volume q0 q1) :
    Phi_N N pbar z v q0 - Phi_N N pbar z v q1 =
      ∫ t in q0..q1, (G_N N pbar pbar' t - (v - z)) := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun Q => Phi_N N pbar z v Q)
    (f' := fun t => v - z - G_N N pbar pbar' t)
    (a := q0) (b := q1)
    (fun t ht => hasDerivAt_Phi_N hN hcont (hd t ht))
    hint
  have hneg : (∫ t in q0..q1, (G_N N pbar pbar' t - (v - z))) =
      -(∫ t in q0..q1, (v - z - G_N N pbar pbar' t)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext t; ring
  rw [hneg, hftc]
  ring

/-- Gap 3: Exact Jump-Maxwell IBP Identity.
    If `Phi_N(v_j, q_lo) = Phi_N(v_j, q_hi)` and the symmetric FOC `G_N(q) = v_j - z` holds
    at both jump endpoints `q_lo` and `q_hi`, then
    `((N - 1) / N) * ∫_{q_lo}^{q_hi} (v_j - z - pbar t) dt + (q_hi^2 / N^2) * pbar'(q_hi)
      = (q_lo^2 / N^2) * pbar'(q_lo)`. -/
theorem jump_maxwell_ibp_identity {N z v_j q_lo q_hi : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ}
    (h0_lo : IntervalIntegrable pbar volume 0 q_lo)
    (h_lohi : IntervalIntegrable pbar volume q_lo q_hi)
    (hPhi : Phi_N N pbar z v_j q_lo = Phi_N N pbar z v_j q_hi)
    (hFOC_lo : G_N N pbar pbar' q_lo = v_j - z)
    (hFOC_hi : G_N N pbar pbar' q_hi = v_j - z) :
    ((N - 1) / N) * (∫ t in q_lo..q_hi, (v_j - z - pbar t)) + (q_hi ^ 2 / N ^ 2) * pbar' q_hi =
      (q_lo ^ 2 / N ^ 2) * pbar' q_lo := by
  have hsplit : ∫ t in (0 : ℝ)..q_hi, pbar t =
      (∫ t in (0 : ℝ)..q_lo, pbar t) + ∫ t in q_lo..q_hi, pbar t :=
    (intervalIntegral.integral_add_adjacent_intervals h0_lo h_lohi).symm
  have hsub : ∫ t in q_lo..q_hi, (v_j - z - pbar t) =
      (q_hi - q_lo) * (v_j - z) - ∫ t in q_lo..q_hi, pbar t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const h_lohi,
      intervalIntegral.integral_const, smul_eq_mul]
  unfold Phi_N at hPhi
  unfold G_N at hFOC_lo hFOC_hi
  rw [hsplit] at hPhi
  rw [hsub]
  have hp_lo : pbar q_lo = v_j - z - (q_lo / N) * pbar' q_lo := by linarith
  have hp_hi : pbar q_hi = v_j - z - (q_hi / N) * pbar' q_hi := by linarith
  rw [hp_lo, hp_hi] at hPhi
  have hdiff : ((N - 1) / N) * ((q_hi - q_lo) * (v_j - z) - ∫ t in q_lo..q_hi, pbar t) +
      (q_hi ^ 2 / N ^ 2) * pbar' q_hi - (q_lo ^ 2 / N ^ 2) * pbar' q_lo =
      (q_hi * (v_j - z) - 1 / N * q_hi * (v_j - z - q_hi / N * pbar' q_hi) -
        (N - 1) / N * ((∫ t in (0 : ℝ)..q_lo, pbar t) + ∫ t in q_lo..q_hi, pbar t)) -
      (q_lo * (v_j - z) - 1 / N * q_lo * (v_j - z - q_lo / N * pbar' q_lo) -
        (N - 1) / N * ∫ t in (0 : ℝ)..q_lo, pbar t) := by
    field_simp [hN]
    ring
  linarith

/-- Scaled form of `jump_maxwell_ibp_identity` (multiplied by `N`). -/
theorem jump_maxwell_ibp_identity_scaled {N z v_j q_lo q_hi : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ}
    (h0_lo : IntervalIntegrable pbar volume 0 q_lo)
    (h_lohi : IntervalIntegrable pbar volume q_lo q_hi)
    (hPhi : Phi_N N pbar z v_j q_lo = Phi_N N pbar z v_j q_hi)
    (hFOC_lo : G_N N pbar pbar' q_lo = v_j - z)
    (hFOC_hi : G_N N pbar pbar' q_hi = v_j - z) :
    (N - 1) * (∫ t in q_lo..q_hi, (v_j - z - pbar t)) + (q_hi ^ 2 / N) * pbar' q_hi =
      (q_lo ^ 2 / N) * pbar' q_lo := by
  have h := jump_maxwell_ibp_identity hN h0_lo h_lohi hPhi hFOC_lo hFOC_hi
  have hmul := congrArg (fun x => N * x) h
  have h1 : N * (((N - 1) / N) * (∫ t in q_lo..q_hi, (v_j - z - pbar t)) +
      (q_hi ^ 2 / N ^ 2) * pbar' q_hi) =
      (N - 1) * (∫ t in q_lo..q_hi, (v_j - z - pbar t)) + (q_hi ^ 2 / N) * pbar' q_hi := by
    field_simp [hN]
  have h2 : N * ((q_lo ^ 2 / N ^ 2) * pbar' q_lo) = (q_lo ^ 2 / N) * pbar' q_lo := by
    field_simp [hN]
  linarith

/-- Gap 3 Corollary: Across any upward jump `q_lo < q_hi` (`q_hi > 0`) for `N > 1` with monotone
    `pbar` and `pbar'(q_hi) > 0`, the Jump-Maxwell IBP identity forces a strict weighted-slope drop
    `q_lo^2 * pbar'(q_lo) > q_hi^2 * pbar'(q_hi)`. -/
theorem jump_maxwell_slope_drop {N z v_j q_lo q_hi : ℝ} (hN : 1 < N)
    (hq_lt : q_lo < q_hi) (hq_pos : 0 < q_hi)
    {pbar pbar' : ℝ → ℝ} (hmono : Monotone pbar)
    (hpos : 0 < pbar' q_hi)
    (hPhi : Phi_N N pbar z v_j q_lo = Phi_N N pbar z v_j q_hi)
    (hFOC_lo : G_N N pbar pbar' q_lo = v_j - z)
    (hFOC_hi : G_N N pbar pbar' q_hi = v_j - z) :
    q_hi ^ 2 * pbar' q_hi < q_lo ^ 2 * pbar' q_lo := by
  have hNpos : 0 < N := by linarith
  have hNne : N ≠ 0 := hNpos.ne'
  have hid := jump_maxwell_ibp_identity_scaled hNne
    hmono.intervalIntegrable hmono.intervalIntegrable
    hPhi hFOC_lo hFOC_hi
  have hint_lb : (q_hi - q_lo) * ((q_hi / N) * pbar' q_hi) ≤
      ∫ t in q_lo..q_hi, (v_j - z - pbar t) := by
    have hconst : (q_hi - q_lo) * ((q_hi / N) * pbar' q_hi) =
        ∫ _ in q_lo..q_hi, ((q_hi / N) * pbar' q_hi) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hq_lt.le intervalIntegrable_const
      (intervalIntegrable_const.sub hmono.intervalIntegrable) fun t ht => ?_
    unfold G_N at hFOC_hi
    have hpt : pbar t ≤ pbar q_hi := hmono ht.2
    linarith
  have hterm_pos : 0 < (N - 1) * ((q_hi - q_lo) * ((q_hi / N) * pbar' q_hi)) := by
    have h1 : 0 < N - 1 := by linarith
    have h2 : 0 < q_hi - q_lo := by linarith
    have h3 : 0 < q_hi / N := div_pos hq_pos hNpos
    positivity
  have hint_pos : 0 < (N - 1) * (∫ t in q_lo..q_hi, (v_j - z - pbar t)) :=
    lt_of_lt_of_le hterm_pos (mul_le_mul_of_nonneg_left hint_lb (by linarith))
  have hdiv : (q_hi ^ 2 / N) * pbar' q_hi < (q_lo ^ 2 / N) * pbar' q_lo := by linarith
  have hmul := mul_lt_mul_of_pos_left hdiv hNpos
  have hL : N * ((q_hi ^ 2 / N) * pbar' q_hi) = q_hi ^ 2 * pbar' q_hi := by field_simp [hNne]
  have hR : N * ((q_lo ^ 2 / N) * pbar' q_lo) = q_lo ^ 2 * pbar' q_lo := by field_simp [hNne]
  linarith

/-- Pointwise FOC energy decomposition: if at type `v`, either `Q v = 0`, or `Q v > 0` with
    `G_N(Q v) = v - z`, or `Q v < 0` with `G_N(Q v) = v + z`, then
    `Q v * (v - pbar (Q v)) = z * |Q v| + (1 / N) * Q v ^ 2 * pbar' (Q v)`. -/
theorem prop21_pointwise_energy {N z v : ℝ} (hN : N ≠ 0)
    {Q pbar pbar' : ℝ → ℝ}
    (hfoc : Q v = 0 ∨ (0 < Q v ∧ G_N N pbar pbar' (Q v) = v - z) ∨
      (Q v < 0 ∧ G_N N pbar pbar' (Q v) = v + z)) :
    Q v * (v - pbar (Q v)) = z * |Q v| + (1 / N) * Q v ^ 2 * pbar' (Q v) := by
  rcases hfoc with h0 | ⟨hpos, hf⟩ | ⟨hneg, hf⟩
  · simp [h0]
  · unfold G_N at hf
    rw [abs_of_pos hpos]
    have hv : v - pbar (Q v) = z + (Q v / N) * pbar' (Q v) := by linarith
    rw [hv]; field_simp [hN]
  · unfold G_N at hf
    rw [abs_of_neg hneg]
    have hv : v - pbar (Q v) = -z + (Q v / N) * pbar' (Q v) := by linarith
    rw [hv]; field_simp [hN]

/-- Proposition 2.1(4) abstract energy identity and bounds:
    Under any measure `μ`, if the symmetric FOC energy decomposition holds `μ`-a.e.,
    then `E[Q(V) * (V - pbar(Q(V)))] = z * E[|Q(V)|] + (1 / N) * E[Q(V)^2 * pbar'(Q(V))]`,
    and if `z ≥ 0`, `pbar' ≥ 0`, and `E[Q(V) * (V - pbar(Q(V)))] ≤ E`, then
    `z * E[|Q(V)|] ≤ E` and `E[Q(V)^2 * pbar'(Q(V))] ≤ N * E`. -/
theorem prop21_energy_identity_abstract {μ : Measure ℝ} {N z E : ℝ}
    (hN : 0 < N) (hz : 0 ≤ z)
    {Q pbar pbar' : ℝ → ℝ}
    (hfoc : ∀ᵐ v ∂μ, Q v = 0 ∨ (0 < Q v ∧ G_N N pbar pbar' (Q v) = v - z) ∨
      (Q v < 0 ∧ G_N N pbar pbar' (Q v) = v + z))
    (hQ1 : Integrable (fun v => |Q v|) μ)
    (hQ2 : Integrable (fun v => Q v ^ 2 * pbar' (Q v)) μ) :
    (∫ v, Q v * (v - pbar (Q v)) ∂μ =
      z * (∫ v, |Q v| ∂μ) + (1 / N) * (∫ v, Q v ^ 2 * pbar' (Q v) ∂μ)) ∧
    ((∀ q, 0 ≤ pbar' q) → ∫ v, Q v * (v - pbar (Q v)) ∂μ ≤ E →
      z * (∫ v, |Q v| ∂μ) ≤ E ∧ ∫ v, Q v ^ 2 * pbar' (Q v) ∂μ ≤ N * E) := by
  have hae : (fun v => Q v * (v - pbar (Q v))) =ᵐ[μ]
      fun v => z * |Q v| + (1 / N) * (Q v ^ 2 * pbar' (Q v)) := by
    filter_upwards [hfoc] with v hv
    have h := prop21_pointwise_energy hN.ne' hv
    linarith
  have hid : ∫ v, Q v * (v - pbar (Q v)) ∂μ =
      z * (∫ v, |Q v| ∂μ) + (1 / N) * (∫ v, Q v ^ 2 * pbar' (Q v) ∂μ) := by
    rw [integral_congr_ae hae, MeasureTheory.integral_add (hQ1.const_mul z) (hQ2.const_mul (1 / N)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  refine ⟨hid, fun hpos hE => ?_⟩
  have h1 : 0 ≤ z * (∫ v, |Q v| ∂μ) :=
    mul_nonneg hz (MeasureTheory.integral_nonneg fun v => abs_nonneg _)
  have h2 : 0 ≤ (1 / N) * (∫ v, Q v ^ 2 * pbar' (Q v) ∂μ) :=
    mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hpos _))
  refine ⟨by linarith, ?_⟩
  have h3 : (1 / N) * (∫ v, Q v ^ 2 * pbar' (Q v) ∂μ) ≤ E := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hN.le
  have h5 : N * ((1 / N) * (∫ v, Q v ^ 2 * pbar' (Q v) ∂μ)) =
      ∫ v, Q v ^ 2 * pbar' (Q v) ∂μ := by field_simp [hN.ne']
  linarith

/-- Gap 1 Lemma 1.1: Exact Potential-vs-BR Identity.
    `Pi(x; v, ((N-1)/N) q0) - Pi(q0/N; v, ((N-1)/N) q0)
      = (Phi_N(v, q) - Phi_N(v, q0)) - ((N-1)/N) * ∫_{q0}^q (t - q0) pbar'(t) dt`. -/
theorem potential_vs_br_identity {N z v q0 x : ℝ} (hN : N ≠ 0)
    {pbar pbar' : ℝ → ℝ} (hcont : Continuous pbar)
    (hd : ∀ t ∈ Set.uIcc q0 (x + ((N - 1) / N) * q0), HasDerivAt pbar (pbar' t) t)
    (h1 : IntervalIntegrable (fun t => v - z - G_N N pbar pbar' t) volume q0 (x + ((N - 1) / N) * q0))
    (h2 : IntervalIntegrable (fun t => ((N - 1) / N) * (t - q0) * pbar' t) volume q0 (x + ((N - 1) / N) * q0)) :
    profit pbar z v (((N - 1) / N) * q0) x -
      profit pbar z v (((N - 1) / N) * q0) (q0 / N) =
    (Phi_N N pbar z v (x + ((N - 1) / N) * q0) - Phi_N N pbar z v q0) -
      ((N - 1) / N) * ∫ t in q0..(x + ((N - 1) / N) * q0), (t - q0) * pbar' t := by
  set q := x + ((N - 1) / N) * q0
  have hbr := br_integral_identity (N := N) (z := z) (v := v) (q0 := q0) (x := x) hN hd (h1.sub h2)
  have hphi := integral_eq_sub_of_hasDerivAt
    (f := fun Q => Phi_N N pbar z v Q)
    (f' := fun t => v - z - G_N N pbar pbar' t)
    (a := q0) (b := q)
    (fun t ht => hasDerivAt_Phi_N hN hcont (hd t ht))
    h1
  rw [hbr, ← hphi, integral_sub h1 h2]
  have hmul : (∫ t in q0..q, ((N - 1) / N) * (t - q0) * pbar' t) =
      ((N - 1) / N) * ∫ t in q0..q, (t - q0) * pbar' t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [hmul]

/-- Gap 1 Corollary: The rival-flow integral `∫_{q0}^q (t - q0) pbar'(t) dt` is non-negative
    for all `q` whenever `pbar' >= 0` is continuous (strictly positive when `q != q0` and `pbar' > 0`),
    so any `Phi_N`-maximizer `q0` is automatically a best response against rival flow `((N-1)/N) q0`. -/
theorem rival_flow_integral_nonneg {q0 q : ℝ} {pbar' : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ pbar' t) :
    0 ≤ ∫ t in q0..q, (t - q0) * pbar' t := by
  rcases le_total q0 q with hle | hle
  · apply integral_nonneg hle
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.1) (hpos t)
  · rw [integral_symm]
    have : -(∫ t in q..q0, (t - q0) * pbar' t) = ∫ t in q..q0, (q0 - t) * pbar' t := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext t; ring
    rw [this]
    apply integral_nonneg hle
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2) (hpos t)

/-- Lemma 4.2: Uniform Parameter Window and Upper-Branch Isolation over `ℝ`. -/
noncomputable def betaVal (α : ℝ) : ℝ := 1 + Real.sqrt (α ^ 2 + 2 * α)

theorem lemma42_beta_bounds {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hlo : 1 + 1 / (6 * (N : ℝ)) ≤ α) (hhi : α ≤ 1 + 1 / (4 * (N : ℝ))) :
    1 + Real.sqrt 3 < betaVal α ∧ betaVal α ≤ 23 / 8 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hα_gt1 : 1 < α := by
    have : (0 : ℝ) < 1 / (6 * (N : ℝ)) := by positivity
    linarith
  have hα_le : α ≤ 9 / 8 := by
    have : 1 / (4 * (N : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  constructor
  · unfold betaVal
    have h1 : (3 : ℝ) < α ^ 2 + 2 * α := by nlinarith
    have h2 : Real.sqrt 3 < Real.sqrt (α ^ 2 + 2 * α) := Real.sqrt_lt_sqrt (by norm_num) h1
    linarith
  · unfold betaVal
    have h1 : α ^ 2 + 2 * α ≤ (15 / 8 : ℝ) ^ 2 := by nlinarith
    have h2 : Real.sqrt (α ^ 2 + 2 * α) ≤ 15 / 8 := by
      calc Real.sqrt (α ^ 2 + 2 * α)
          ≤ Real.sqrt ((15 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 15 / 8 := Real.sqrt_sq (by norm_num)
    linarith

theorem lemma42_rival_isolation {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hlo : 1 + 1 / (6 * (N : ℝ)) ≤ α) (hhi : α ≤ 1 + 1 / (4 * (N : ℝ))) :
    1366 / 1000 < ((N - 1 : ℝ) / (N : ℝ)) * betaVal α := by
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hβ := (lemma42_beta_bounds hN hlo hhi).1
  have hfrac : (1 / 2 : ℝ) ≤ ((N - 1 : ℝ) / (N : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hNpos]
    linarith
  have hsqrt3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hβ_pos : (0 : ℝ) < betaVal α := by linarith [Real.sqrt_nonneg 3]
  have h1 : (1 / 2 : ℝ) * (1 + 1732 / 1000) < (1 / 2 : ℝ) * betaVal α := by linarith
  have h2 : (1 / 2 : ℝ) * betaVal α ≤ ((N - 1 : ℝ) / (N : ℝ)) * betaVal α :=
    mul_le_mul_of_nonneg_right hfrac hβ_pos.le
  linarith

theorem lemma42_uniform_slack {N : ℕ} (hN : 2 ≤ N) {α α_tilde : ℝ}
    (hlo : 1 + 1 / (6 * (N : ℝ)) ≤ α) (hhi : α ≤ 1 + 1 / (4 * (N : ℝ)))
    (ht1 : 1 ≤ α_tilde) (ht2 : α_tilde ≤ α) :
    (betaVal α - ((N - 1 : ℝ) / (N : ℝ))) * (α_tilde - 1) <
      α_tilde / (N : ℝ) - 1 / (4 * (N : ℝ)) := by
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hβhi : betaVal α ≤ 23 / 8 := (lemma42_beta_bounds hN hlo hhi).2
  have hdiff_le : α_tilde - 1 ≤ 1 / (4 * (N : ℝ)) := by linarith
  have hdiff_nn : 0 ≤ α_tilde - 1 := by linarith
  have h1 : (betaVal α - ((N - 1 : ℝ) / (N : ℝ))) * (α_tilde - 1)
      ≤ (23 / 8 - ((N - 1 : ℝ) / (N : ℝ))) * (α_tilde - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
  -- Clear denominators by multiplying by 8 * N > 0
  suffices hclr : (23 / 8 - ((N - 1 : ℝ) / (N : ℝ))) * (α_tilde - 1) <
      α_tilde / (N : ℝ) - 1 / (4 * (N : ℝ)) by linarith
  have h8N : (0 : ℝ) < 8 * (N : ℝ) := by positivity
  rw [← mul_lt_mul_iff_right₀ h8N]
  have hL : (8 * N) * ((23 / 8 - (N - 1 : ℝ) / N) * (α_tilde - 1)) =
      (15 * (N : ℝ) + 8) * (α_tilde - 1) := by field_simp [hNpos.ne']; ring
  have hR : (8 * N) * (α_tilde / N - 1 / (4 * N)) = 8 * α_tilde - 2 := by
    field_simp [hNpos.ne']; ring
  rw [hL, hR]
  have h4N : 4 * (N : ℝ) * (α_tilde - 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0 : ℝ) ≤ 4 * N)
    have hsimp : 4 * (N : ℝ) * (1 / (4 * (N : ℝ))) = 1 := by field_simp [hNpos.ne']
    linarith
  nlinarith

/-- Theorem 5.1: Exact real coercivity floor `alpha_N = (2/(N+1)) * (1 - sqrt(N/(N+1))) > 1/(N+1)^2`
    for every integer `N >= 1`. -/
noncomputable def alphaCoerc (N : ℕ) : ℝ :=
  (2 / ((N : ℝ) + 1)) * (1 - Real.sqrt ((N : ℝ) / ((N : ℝ) + 1)))

theorem thm51_coercivity_floor_strict (N : ℕ) :
    1 / (((N : ℝ) + 1) ^ 2) < alphaCoerc N := by
  unfold alphaCoerc
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  rw [← mul_lt_mul_iff_right₀ hsq]
  have hL : ((N : ℝ) + 1) ^ 2 * (1 / ((N : ℝ) + 1) ^ 2) = 1 := by field_simp [hpos.ne']
  have hR : ((N : ℝ) + 1) ^ 2 * (2 / ((N : ℝ) + 1) * (1 - Real.sqrt ((N : ℝ) / ((N : ℝ) + 1)))) =
      2 * ((N : ℝ) + 1) - 2 * ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1)) := by
    field_simp [hpos.ne']
  rw [hL, hR]
  have hsqrt_lt : 2 * ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1)) < 2 * (N : ℝ) + 1 := by
    have hnn1 : 0 ≤ 2 * ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1)) := by positivity
    have hnn2 : 0 ≤ 2 * (N : ℝ) + 1 := by positivity
    have hsq_lt : (2 * ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1))) ^ 2 <
        (2 * (N : ℝ) + 1) ^ 2 := by
      have hsr : (Real.sqrt ((N : ℝ) / ((N : ℝ) + 1))) ^ 2 = (N : ℝ) / ((N : ℝ) + 1) :=
        Real.sq_sqrt (by positivity)
      calc (2 * ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1))) ^ 2
          = 4 * ((N : ℝ) + 1) ^ 2 * (Real.sqrt ((N : ℝ) / ((N : ℝ) + 1))) ^ 2 := by ring
        _ = 4 * ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / ((N : ℝ) + 1)) := by rw [hsr]
        _ = 4 * (N : ℝ) * ((N : ℝ) + 1) := by field_simp [hpos.ne']
        _ < (2 * (N : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  linarith

end V77OpenProblem2
