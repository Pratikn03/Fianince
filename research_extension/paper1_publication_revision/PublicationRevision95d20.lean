import PublicationRevision95d11
import CurrentProofs.Paper1T82IngWei

/-!
# Paper 1, Revision 95D, part 20: Ing & Wei (2005) Proposition 2 rate (`appendix_T8_2_ii_rate`)

Bridges the paper's `PositiveLoop` / `StationaryLoop` / `GaussianShocks` setting to the
common-row OLS `AR(L_T)` screening tail (`ingWei_goodEvent_prob_tail`) and exact asymptotic MSE
rate theorem (`ingWei_proposition2_mse_rate`) proved in `CurrentProofs.Paper1T82IngWei`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace Paper1Revision95D

open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)
open Paper1Revision40 (passiveAR kernelTap passive_ar_nonneg)
open Paper1Revision84 (GaussianShocks)
open Paper1Revision85 (StationaryLoop)

section IngWeiBridge

/-- Gaussian i.i.d. shocks form a `WhiteShocks` process with variance `v`. -/
theorem gaussianShocks_whiteShocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {v : ℝ≥0} (h : GaussianShocks P e v) :
    WhiteShocks P e v := by
  have hm (t : ℤ) : MemLp (e t) 2 P :=
    CurrentMM.memLp_pow_of_hasLaw_gaussianReal (h.law t) 2
  have h0 (t : ℤ) : ∫ ω, e t ω ∂P = 0 := by
    rw [(h.law t).integral_eq]
    exact integral_id_gaussianReal
  refine ⟨hm, h0, fun s t => ?_⟩
  split_ifs with hst
  · subst hst
    simpa [pow_two] using CurrentMM.integral_hasLaw_gaussianReal_sq (h.law s)
  · rw [(h.indep.indepFun hst).integral_fun_mul_eq_mul_integral
      (hm s).aestronglyMeasurable (hm t).aestronglyMeasurable, h0 s, zero_mul]

/-- The autoregressive taps `minuteTap a κ q r` of a `PositiveLoop` are nonnegative. -/
theorem minuteTap_nonneg {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}
    (h : PositiveLoop a κ q r) (j : ℕ) : 0 ≤ minuteTap a κ q r j := by
  rw [minuteTap_eq_unit]
  exact passive_ar_nonneg _ _ _ _ _ h.carry zero_le_one
    (fun i _ => mul_nonneg (h.weight i) (by linarith [(h.memory i).2]))
    (fun i _ => (h.memory i).1) j

/-- Total tap sum of a `PositiveLoop` is bounded by `1 - (1 - (a + κ ∑ i, q i))`. -/
theorem minuteTap_sum_le {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}
    (h : PositiveLoop a κ q r) :
    (∑' j, minuteTap a κ q r j) ≤ 1 - (1 - (a + κ * ∑ i, q i)) := by
  have hb := h.stable.budget
  have heq : (fun j => ‖minuteTap a κ q r j‖) = minuteTap a κ q r :=
    funext fun j => Real.norm_of_nonneg (minuteTap_nonneg h j)
  rw [heq] at hb
  exact hb

/-- Exponential decay `minuteTap a κ q r j ≤ 1 * rbar ^ j` when `∀ i, r i ≤ rbar`. -/
theorem minuteTap_decay {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}
    (h : PositiveLoop a κ q r) {rbar : ℝ} (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hr : ∀ i, r i ≤ rbar) (j : ℕ) :
    minuteTap a κ q r j ≤ 1 * rbar ^ j := by
  have _ := hr1
  have hsum_nn : 0 ≤ κ * ∑ i, q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => h.weight i
  have hbud1 : a + κ * ∑ i, q i ≤ 1 := h.budget.le
  have hk_le1 : κ * ∑ i, q i ≤ 1 := by linarith [h.carry]
  unfold minuteTap passiveAR kernelTap
  rw [Finset.mul_sum]
  cases j with
  | zero =>
    simp only [↓reduceIte, pow_zero, mul_one]
    have hterm : ∑ i : ι, κ * (q i * (1 - r i)) ≤ ∑ i : ι, κ * q i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (h.weight i) (by linarith [(h.memory i).1])
    have hsum_eq : ∑ i : ι, κ * q i = κ * ∑ i : ι, q i := by
      rw [← Finset.mul_sum]
    linarith
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    have hterm : ∑ i : ι, κ * (q i * (1 - r i) * r i ^ (k + 1)) ≤
        ∑ i : ι, (κ * q i) * rbar ^ (k + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1r : (1 - r i) * r i ^ (k + 1) ≤ rbar ^ (k + 1) := by
        calc (1 - r i) * r i ^ (k + 1)
            ≤ 1 * r i ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (by linarith [(h.memory i).1])
                (pow_nonneg (h.memory i).1 _)
          _ = r i ^ (k + 1) := one_mul _
          _ ≤ rbar ^ (k + 1) := pow_le_pow_left₀ (h.memory i).1 (hr i) _
      calc κ * (q i * (1 - r i) * r i ^ (k + 1))
          = (κ * q i) * ((1 - r i) * r i ^ (k + 1)) := by ring
        _ ≤ (κ * q i) * rbar ^ (k + 1) := mul_le_mul_of_nonneg_left h1r (h.weight i)
    have hkq : ∑ i : ι, (κ * q i) * rbar ^ (k + 1) = (κ * ∑ i : ι, q i) * rbar ^ (k + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc ∑ i : ι, κ * (q i * (1 - r i) * r i ^ (k + 1))
        ≤ (κ * ∑ i : ι, q i) * rbar ^ (k + 1) := hterm.trans_eq hkq
      _ ≤ 1 * rbar ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hk_le1 (pow_nonneg hr0 _)

/-- A `StationaryLoop` driven by `GaussianShocks` agrees a.e. at every date `t` with
`CurrentMM.exactFilter (minuteResponse a κ q r) e' t` for measurable versions `e'` of `e`. -/
theorem stationaryLoop_ae_exactFilter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}
    (h : PositiveLoop a κ q r) {v : ℝ≥0} {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}
    (hp : StationaryLoop P Finset.univ q (fun i => 1 - r i) a κ e x y)
    (he : GaussianShocks P e v) :
    ∃ e' : ℤ → Ω → ℝ,
      (∀ t, Measurable (e' t)) ∧ iIndepFun e' P ∧
        (∀ t, HasLaw (e' t) (gaussianReal 0 v) P) ∧
        (∀ t, e' t =ᵐ[P] e t) ∧
        (∀ t, x t =ᵐ[P] CurrentMM.exactFilter (minuteResponse a κ q r) e' t) := by
  let e' : ℤ → Ω → ℝ := fun t => (he.law t).aemeasurable.mk (e t)
  have he'_meas : ∀ t, Measurable (e' t) := fun t => (he.law t).aemeasurable.measurable_mk
  have he'_ae : ∀ t, e' t =ᵐ[P] e t := fun t => (he.law t).aemeasurable.ae_eq_mk.symm
  have he'_law : ∀ t, HasLaw (e' t) (gaussianReal 0 v) P :=
    fun t => (he.law t).congr (he'_ae t)
  have he'_indep : iIndepFun e' P := he.indep.congr fun t => (he'_ae t).symm
  have he_ws : WhiteShocks P e v := gaussianShocks_whiteShocks he
  have he'_ws : WhiteShocks P e' v := gaussianShocks_whiteShocks ⟨he'_law, he'_indep⟩
  let ψ : ℕ → ℝ := minuteResponse a κ q r
  have hψ_summ : Summable fun k => |ψ k| := by
    refine h.response_summable.congr fun k => ?_
    rw [Real.norm_eq_abs]
  refine ⟨e', he'_meas, he'_indep, he'_law, he'_ae, fun t => ?_⟩
  have h_filt := (stationary_filters h he_ws hp t).1
  have he_toLp_eq : (fun s => (he_ws.memLp s).toLp (e s)) =
      fun s => (he'_ws.memLp s).toLp (e' s) := by
    funext s
    apply Lp.ext
    filter_upwards [(he_ws.memLp s).coeFn_toLp, (he'_ws.memLp s).coeFn_toLp, he'_ae s]
      with ω h1 h2 h3
    rw [h1, h2, h3]
  rw [he_toLp_eq] at h_filt
  let S : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, ψ k * e' (t - k) ω
  have hS_mem : ∀ N : ℕ, MemLp (S N) 2 P := fun N =>
    memLp_finsetSum _ fun k _ => (he'_ws.memLp _).const_mul _
  have hS_toLp : ∀ N : ℕ, (hS_mem N).toLp (S N) =
      ∑ k ∈ Finset.range N, ψ k • (he'_ws.memLp (t - k)).toLp (e' (t - k)) := by
    intro N
    apply Lp.ext
    have hsum_fn : ((∑ k ∈ Finset.range N,
          ψ k • (he'_ws.memLp (t - k)).toLp (e' (t - k)) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] S N := by
      have h1 := Lp.coeFn_fun_finsetSum (Finset.range N)
        fun k => ψ k • (he'_ws.memLp (t - k)).toLp (e' (t - k))
      have h2 : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N,
          (ψ k • (he'_ws.memLp (t - k)).toLp (e' (t - k)) : Lp ℝ 2 P) ω = ψ k * e' (t - k) ω := by
        rw [ae_all_iff]
        intro k
        filter_upwards [Lp.coeFn_smul (ψ k) ((he'_ws.memLp (t - k)).toLp (e' (t - k))),
          (he'_ws.memLp (t - k)).coeFn_toLp] with ω hsm hc _
        rw [hsm, Pi.smul_apply, hc, smul_eq_mul]
      filter_upwards [h1, h2] with ω hω1 hω2
      rw [hω1]
      exact Finset.sum_congr rfl fun k hk => hω2 k hk
    filter_upwards [(hS_mem N).coeFn_toLp, hsum_fn] with ω hω1 hω2
    rw [hω1, hω2]
  have h_filt_tend : Tendsto (fun N : ℕ => (hS_mem N).toLp (S N)) atTop
      (𝓝 (filt (fun s => (he'_ws.memLp s).toLp (e' s)) ψ t)) := by
    have hs := (filt_summable he'_ws.whiteNoise.norm_le h.response_summable t).hasSum.tendsto_sum_nat
    exact hs.congr fun N => (hS_toLp N).symm
  have h_ex := CurrentMM.exactFilter_memLp_two_and_hasLaw he'_meas he'_indep he'_law hψ_summ t
  have h_ex_tend : Tendsto (fun N : ℕ => (hS_mem N).toLp (S N)) atTop
      (𝓝 (h_ex.1.toLp (CurrentMM.exactFilter ψ e' t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htail_tend : Tendsto (fun N : ℕ =>
        Real.sqrt ((v : ℝ) * ∑' k : ℕ, ψ (k + N) ^ 2)) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun N : ℕ => (v : ℝ) * ∑' k : ℕ, ψ (k + N) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (v : ℝ))).mul (tendsto_sum_nat_add fun k => ψ k ^ 2)
      simpa using ht0.sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_tend
      (fun _ => norm_nonneg _) fun N => ?_
    have hsub_toLp : (hS_mem N).toLp (S N) - h_ex.1.toLp (CurrentMM.exactFilter ψ e' t) =
        ((hS_mem N).sub h_ex.1).toLp (S N - CurrentMM.exactFilter ψ e' t) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((hS_mem N).toLp (S N)) (h_ex.1.toLp (CurrentMM.exactFilter ψ e' t)),
        (hS_mem N).coeFn_toLp, h_ex.1.coeFn_toLp,
        ((hS_mem N).sub h_ex.1).coeFn_toLp] with ω h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
    have hnorm_eq : ‖(hS_mem N).toLp (S N) - h_ex.1.toLp (CurrentMM.exactFilter ψ e' t)‖ ^ 2 =
        ∫ ω, (CurrentMM.exactFilter ψ e' t ω - S N ω) ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, hsub_toLp, inner_toLp]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only [S, Pi.sub_apply]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_eq]
    exact Real.sqrt_le_sqrt (h_ex.2.2.1 N)
  have hLp_eq : (hp.memx t).toLp (x t) = h_ex.1.toLp (CurrentMM.exactFilter ψ e' t) := by
    rw [h_filt]
    exact tendsto_nhds_unique h_filt_tend h_ex_tend
  have hfn_ae := (Lp.ext_iff.mp hLp_eq)
  filter_upwards [(hp.memx t).coeFn_toLp, h_ex.1.coeFn_toLp, hfn_ae] with ω h1 h2 h3
  rw [← h1, ← h2, h3]

/-- **Ing & Wei (2005) good-event probability tail in the stationary loop**:
the screened common-row OLS event holds with probability at least `1 - T⁻⁴` eventually. -/
theorem appendix_T8_2_ii_good_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}
    (h : PositiveLoop a κ q r) {rbar : ℝ} (hr0 : 0 < rbar) (hr1 : rbar < 1)
    (hr : ∀ i, r i ≤ rbar) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}
    (hp : StationaryLoop P Finset.univ q (fun i => 1 - r i) a κ e x y)
    (he : GaussianShocks P e v) {c ε R_cut : ℝ} (hc : 0 < c) (hε : 0 < ε) (hR : 2 ≤ R_cut) :
    ∀ᶠ T : ℕ in atTop,
      1 - (T : ℝ) ^ (-4 : ℝ) ≤
        P.real {ω | CurrentMM.ingWeiGoodEvent x c ε R_cut (v : ℝ) T ω} := by
  obtain ⟨e', he'_meas, he'_indep, he'_law, _, hx_eq⟩ :=
    stationaryLoop_ae_exactFilter h hp he
  exact CurrentMM.ingWei_goodEvent_prob_tail he'_meas he'_indep hv he'_law
    (causalInverse_zero _) (causalInverse_rec _) (minuteTap_nonneg h)
    (sub_pos.mpr h.budget) (minuteTap_sum_le h) zero_le_one hr0 hr1
    (minuteTap_decay h hr0.le hr1 hr) hx_eq hc hε hR

/-- **Appendix Theorem T8.2(ii) (Ing & Wei 2005, Proposition 2 rate)**:
in a `PositiveLoop` stationary economy driven by i.i.d. Gaussian shocks of variance `v > 0`
with maximal class memory rate at most `r̄ ∈ (0, 1)`, the screened common-row OLS `AR(L_T)`
predictor with `L_T = ⌈c log T⌉` (`c log(1 / r̄) > 1 / 2`) and origin `K_T = ⌊T^{1/(2+ε)}⌋`
achieves exact asymptotic excess MSE `(v L_T / T) (1 + o(1))`. -/
theorem appendix_T8_2_ii_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}
    (h : PositiveLoop a κ q r) {rbar : ℝ} (hr0 : 0 < rbar) (hr1 : rbar < 1)
    (hr : ∀ i, r i ≤ rbar) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}
    (hp : StationaryLoop P Finset.univ q (fun i => 1 - r i) a κ e x y)
    (he : GaussianShocks P e v)
    {c ε R_cut : ℝ} (hc_rate : 1 / 2 < c * Real.log (1 / rbar)) (hε : 0 < ε) (hR : 2 ≤ R_cut) :
    Tendsto (fun T : ℕ =>
      (T : ℝ) / ((v : ℝ) * (CurrentMM.ingWeiLag c T : ℝ)) *
        ((∫ ω, (x (T + 1) ω - CurrentMM.ingWeiPred x c ε R_cut (v : ℝ) T ω) ^ 2 ∂P) -
          (v : ℝ)))
      atTop (𝓝 1) := by
  obtain ⟨e', he'_meas, he'_indep, he'_law, _, hx_eq⟩ :=
    stationaryLoop_ae_exactFilter h hp he
  exact CurrentMM.ingWei_proposition2_mse_rate he'_meas he'_indep hv he'_law
    (causalInverse_zero _) (causalInverse_rec _) (minuteTap_nonneg h)
    (sub_pos.mpr h.budget) (minuteTap_sum_le h) zero_le_one hr0 hr1
    (minuteTap_decay h hr0.le hr1 hr) hx_eq hc_rate hε hR

end IngWeiBridge

end Paper1Revision95D
