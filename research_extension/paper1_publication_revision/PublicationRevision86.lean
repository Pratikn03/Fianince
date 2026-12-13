import PublicationRevision40d
import PublicationRevision48e
import PublicationRevision51c
import PublicationRevision85

/-!
# Paper 1, Revision 86: from the recursion to the supervisory decisions, finitely many groups

Earlier revisions bound the estimators and decisions of Theorems 6.2, 7.1, 7.2 and 7.5 under the stationary Gaussian law
of a record. This file states them for records of the processes themselves. `PassiveProcess P s w r a κ e x` says that the
pricing error `x` is a stationary solution of the closed loop at fixed impact with merged weights `w` and memory rates
`r`, driven by the news `e`. Nothing about the law of the record, the impulse response or its summability is assumed: they
are derived from the printed margins (`stableTaps_of_passive`, `passive_record_law`), and such a process exists
(`passiveProcess_exists`).

The paper's record `x_{1-L}, …, x_T` has `T + L` observations and `T` usable rows; here it is `errorRecord x (T + L) o`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision86

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision40 Paper1Revision41 Paper1Revision82 Paper1Revision84
  Paper1Revision85

section Process

/-- An absolutely summable autoregression with sum of coefficients at most `1 - m` has a summable impulse response. -/
theorem response_summable (φ ψ : ℕ → ℝ) (m : ℝ) (hm : 0 < m) (hφ : Summable (fun j => ‖φ j‖))
    (hq : (∑' j, ‖φ j‖) ≤ 1-m) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k)) : Summable (fun j => ‖ψ j‖) := by
  have hq0 : 0 ≤ ∑' j, ‖φ j‖ := tsum_nonneg fun _ => norm_nonneg _
  have hpart (N : ℕ) : (∑ j ∈ Finset.range N, ‖ψ j‖) ≤ 1/m := by
    induction N with
    | zero => simp; exact hm.le
    | succ N ih =>
      rw [Finset.sum_range_succ', h0, norm_one]
      have hconv : (∑ j ∈ Finset.range N, ‖ψ (j+1)‖) ≤ (∑' j, ‖φ j‖)*(∑ j ∈ Finset.range N, ‖ψ j‖) := by
        calc (∑ j ∈ Finset.range N, ‖ψ (j+1)‖)
            ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j+1), ‖φ k‖*‖ψ (j-k)‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [hrec]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul _ _).le)
          _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (N-k), ‖φ k‖*‖ψ i‖ :=
              (Finset.sum_range_diag_flip N fun i k => ‖φ i‖*‖ψ k‖)
          _ ≤ ∑ k ∈ Finset.range N, ‖φ k‖*(∑ i ∈ Finset.range N, ‖ψ i‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
                fun _ _ _ => norm_nonneg _
          _ = (∑ k ∈ Finset.range N, ‖φ k‖)*(∑ i ∈ Finset.range N, ‖ψ i‖) := by rw [Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hφ.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have h1 : (∑' j, ‖φ j‖)*(∑ j ∈ Finset.range N, ‖ψ j‖) ≤ (1-m)*(1/m) :=
        mul_le_mul hq ih (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hq0.trans hq)
      have h2 : (1-m)*(1/m)+1 = 1/m := by field_simp; ring
      linarith
  exact summable_of_sum_range_le (fun _ => norm_nonneg _) hpart

/-- **Stable taps from the printed margins.** -/
theorem stableTaps_of_passive {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ m b : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hm : 0 < m) (hb1 : b < 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hS : a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m) (ψ : ℕ → ℝ) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k*ψ (j-k)) :
    StableTaps (passiveAR s w r a κ) ψ m := by
  have hsum := passive_ar_hasSum s w r a κ fun i hi =>
    ⟨⟨(hr i hi).1, (hr i hi).2.trans hb1.le⟩, (hr i hi).2.trans_lt hb1⟩
  have hnn (j : ℕ) : ‖passiveAR s w r a κ j‖ = passiveAR s w r a κ j :=
    Real.norm_of_nonneg (passive_ar_nonneg s w r a κ ha hκ hw (fun i hi => (hr i hi).1) j)
  have h1 : Summable (fun j => ‖passiveAR s w r a κ j‖) := by simp_rw [hnn]; exact hsum.summable
  have h2 : (∑' j, ‖passiveAR s w r a κ j‖) ≤ 1-m := by simp_rw [hnn]; rw [hsum.tsum_eq]; exact hS
  exact ⟨hm, h1, h2, response_summable _ ψ m hm h1 h2 h0 hrec, h0, hrec⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The pricing error `x` is a stationary solution of the closed loop with merged weights `w` and memory rates `r`: the
groups have adaptation rates `η_i = 1 - r_i` and intensities `q_i = w_i/(1 - r_i)`. -/
def PassiveProcess (P : Measure Ω) {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (e x : ℤ → Ω → ℝ) : Prop :=
  ∃ y : ι → ℤ → Ω → ℝ, StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y

theorem passiveAR_rates {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (hr : ∀ i ∈ s, r i < 1) :
    passiveAR s (fun i => w i/(1-r i)*(1-r i)) (fun i => 1-(1-r i)) a κ = passiveAR s w r a κ := by
  funext j
  unfold passiveAR kernelTap
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have : 1-r i ≠ 0 := by have := hr i hi; intro h; linarith
  simp only [div_mul_cancel₀ _ this, sub_sub_cancel]

variable {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a κ m b : ℝ} {P : Measure Ω} {e x : ℤ → Ω → ℝ}

theorem passive_record_aemeasurable (h : PassiveProcess P s w r a κ e x) (n : ℕ) (o : ℤ) :
    AEMeasurable (errorRecord x n o) P := by
  obtain ⟨y, hy⟩ := h
  exact (WithLp.measurable_toLp 2 _).comp_aemeasurable
    (AEMeasurable.of_eval fun _ => (hy.memx _).aestronglyMeasurable.aemeasurable)

/-- **The law of a passive record, from the recursion and the margins.** -/
theorem passive_record_law [IsProbabilityMeasure P] (h : PassiveProcess P s w r a κ e x) {σ : ℝ≥0} (hσ : 0 < σ)
    (he : GaussianShocks P e σ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hm : 0 < m) (hb1 : b < 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hS : a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m) (ψ : ℕ → ℝ) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k*ψ (j-k)) (n : ℕ) (o : ℤ) :
    P.map (errorRecord x n o) = recordLaw n ψ σ := by
  obtain ⟨y, hy⟩ := h
  have hst := stableTaps_of_passive s w r a κ m b ha hκ hm hb1 hw hr hS ψ h0 hrec
  rw [← passiveAR_rates s w r a κ fun i hi => (hr i hi).2.trans_lt hb1] at hst
  exact hy.record_law hσ he hb1 (fun i hi => by simpa using hr i hi) hst n o

/-- The impulse response used for the law. -/
noncomputable def response (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) : ℕ → ℝ :=
  Paper1Revision38.causalInverse (passiveAR s w r a κ)

theorem response_zero : response s w r a κ 0 = 1 := Paper1Revision38.causalInverse_zero _

theorem response_step (j : ℕ) :
    response s w r a κ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k*response s w r a κ (j-k) :=
  Paper1Revision38.causalInverse_rec _ j

/-- **A passive process exists** for every population with the printed margins. -/
theorem passiveProcess_exists [IsProbabilityMeasure P] {σ : ℝ≥0} (he : GaussianShocks P e σ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hm : 0 < m) (hb1 : b < 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hS : a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m) : ∃ x, PassiveProcess P s w r a κ e x := by
  classical
  have hst := stableTaps_of_passive s w r a κ m b ha hκ hm hb1 hw hr hS _ response_zero response_step
  rw [← passiveAR_rates s w r a κ fun i hi => (hr i hi).2.trans_lt hb1] at hst
  obtain ⟨x, y, hL, C, hx, hy⟩ := loopPath_exists s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ b m _
    (fun t => (shock_memLp he.law t).toLp (e t)) hb1 (fun i hi => by simpa using hr i hi) _ hst (shock_norm he.law)
  have hsq (F : Lp ℝ 2 P) (hF : ‖F‖ ≤ C) : (∫ ω, (F ω)^2 ∂P) ≤ C^2 := by
    have h1 : (∫ ω, (F ω)^2 ∂P) = ‖F‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
    rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hsum (t : ℤ) : ((∑ i ∈ s, (w i/(1-r i)) • y i t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ s, w i/(1-r i)*y i t ω := by
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => (w i/(1-r i)) • y i t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, ((w i/(1-r i)) • y i t : Lp ℝ 2 P) ω = w i/(1-r i)*y i t ω := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul (w i/(1-r i)) (y i t)] with ω h3
      rw [h3, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  refine ⟨fun t => x t, fun i t => y i t, fun t => Lp.memLp _, fun i _ t => Lp.memLp _, fun t => ?_, fun i hi t => ?_,
    C^2, fun t => hsq _ (hx t), fun i hi t => hsq _ (hy i hi t)⟩
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hL.price t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, (shock_memLp he.law (t+1)).coeFn_toLp, hsum t,
      Lp.coeFn_add (a • x t + κ • ∑ i ∈ s, (w i/(1-r i)) • y i t) ((shock_memLp he.law (t+1)).toLp (e (t+1))),
      Lp.coeFn_add (a • x t) (κ • ∑ i ∈ s, (w i/(1-r i)) • y i t), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul κ (∑ i ∈ s, (w i/(1-r i)) • y i t)] with ω e1 e4 e5 e6 e7 e8 e9
    rw [e1, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply, e4, e5, smul_eq_mul, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hL.memory i hi t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_add ((1-(1-r i)) • y i t) ((1-r i) • x (t+1)),
      Lp.coeFn_smul (1-(1-r i)) (y i t), Lp.coeFn_smul (1-r i) (x (t+1))] with ω e1 e5 e6 e7
    rw [e1, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Two records on one probability space, with any dependence between them. -/
theorem two_records [IsProbabilityMeasure P] {n₀ n₁ : ℕ} {R₀ : Ω → EuclideanSpace ℝ (Fin n₀)}
    {R₁ : Ω → EuclideanSpace ℝ (Fin n₁)} (h₀ : AEMeasurable R₀ P) (h₁ : AEMeasurable R₁ P)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin n₀))} {Q₁ : Measure (EuclideanSpace ℝ (Fin n₁))} (l₀ : P.map R₀ = Q₀)
    (l₁ : P.map R₁ = Q₁) (A : Set (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) (β : ℝ)
    (hA : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure Q],
      Q.map Prod.fst = Q₀ → Q.map Prod.snd = Q₁ → Q.real A ≤ β) : P.real {ω | (R₀ ω, R₁ ω) ∈ A} ≤ β := by
  have hp : AEMeasurable (fun ω => (R₀ ω, R₁ ω)) P := h₀.prodMk h₁
  have : IsProbabilityMeasure (P.map fun ω => (R₀ ω, R₁ ω)) := (Measure.isProbabilityMeasure_map_iff hp).2 inferInstance
  refine record_bound hp rfl A β (hA _ ?_ ?_)
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp]; exact l₀
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp]; exact l₁

end Process

section Passive

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 6.2, displayed bounds, on the record of the process.** `T` usable rows, `T + L` observations. -/
theorem main_6_2_display (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar β : ℝ) (σ : ℝ≥0) (T L : ℕ) (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m) (hL : 0 < L) (hT0 : 0 < T) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ T)
    {e x : ℤ → Ω → ℝ} (h : PassiveProcess P s w r a κ e x) (he : GaussianShocks P e σ) (o : ℤ) :
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => kernelTap s w r j.val)
    let khat := fun ω => κ⁻¹ • passiveThetaFit (T+L) L hL a (errorRecord x (T+L) o ω)
    let Shat := fun ω => a+∑ j, passiveThetaFit (T+L) L hL a (errorRecord x (T+L) o ω) j
    P.real {ω | ¬ (‖khat ω-k‖ ≤ 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))+ρL/m^2) ∧
      |Shat ω-(a+κ*∑ i ∈ s, w i/(1-r i))| ≤ κ*Real.sqrt L*‖khat ω-k‖+ρL)} ≤ 2*β := by
  intro ρL k khat Shat
  have hsub : T+L-L = T := Nat.add_sub_cancel T L
  have hfin := passive_record_rate s w r a κ m rbar Wbar σ β (T+L) L ha hκ hm hr0 hr1 hσ hβ hw hr hW hS hL (by omega)
    (by rw [hsub]; exact hT) (response s w r a κ) response_zero response_step
  simp only [hsub] at hfin
  exact record_bound (passive_record_aemeasurable h (T+L) o)
    (passive_record_law h hσ he ha hκ.le hm hr1 hw hr hS _ response_zero response_step (T+L) o) _ (2*β) hfin

/-- **Theorem 6.2(i) on the record of the process**, with the printed depth and record length. -/
theorem main_6_2_i (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar β ε : ℝ) (σ : ℝ≥0) (T L : ℕ) (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 < rbar)
    (hr1 : rbar < 1) (hσ : 0 < σ) (hβ : 0 < β) (hε : 0 < ε) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar)
    (hW : ∑ i ∈ s, w i ≤ Wbar) (hS : a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m) (hL : 0 < L) (hT0 : 0 < T)
    (hdepth : 2/Real.log (1/rbar)*Real.log (2*(2*(8*κ*Wbar/((1-rbar)*m^2))/Real.log (1/rbar)+κ*Wbar/(1-rbar))/ε) ≤ L)
    (hT : max (128*(L:ℝ)^2/(m^4*β)) (2048*(L:ℝ)^2/(m^4*β*ε^2)) ≤ (T:ℝ))
    {e x : ℤ → Ω → ℝ} (h : PassiveProcess P s w r a κ e x) (he : GaussianShocks P e σ) (o : ℤ) :
    P.real {ω | ¬ |a+∑ j, passiveThetaFit (T+L) L hL a (errorRecord x (T+L) o ω) j-
      (a+κ*∑ i ∈ s, w i/(1-r i))| ≤ ε} ≤ 2*β := by
  have hsub : T+L-L = T := Nat.add_sub_cancel T L
  have hfin := Paper1Revision40d.passive_budget_record_length s w r a κ m rbar Wbar σ β ε (T+L) L ha hκ hm hr0 hr1 hσ hβ
    hε hw hr hW hS hL (by omega) (le_trans (le_of_eq (by rw [div_div_eq_mul_div]; ring_nf)) hdepth)
    (by rw [hsub]; exact (le_max_left _ _).trans hT) (by rw [hsub]; exact (le_max_right _ _).trans hT)
    (response s w r a κ) response_zero response_step
  exact record_bound (passive_record_aemeasurable h (T+L) o)
    (passive_record_law h hσ he ha hκ.le hm hr1 hw hr hS _ response_zero response_step (T+L) o) _ (2*β) hfin

/-- The rate of Theorem 6.2(i) under the law of the record, with one constant for all impacts `κ ≤ κ₁` and all margins
`m ≤ 1`: the dependence on the margin is `m⁻⁴ (1 + log(1/m))²`, the last sentence of Theorem 6.2. -/
theorem budget_rate_margin (κ₁ rbar Wbar : ℝ) (hκ₁ : 0 < κ₁) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T : ℕ, C*((m^4)⁻¹*(1+Real.log (1/m))^2)*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (a κ σ : ℝ) (ψ : ℕ → ℝ), 0 < κ → κ ≤ κ₁ → 0 ≤ a → 0 < σ →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
      a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m → ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k*ψ (j-k)) →
      (recordLaw (T+L) ψ σ).real {y | ε < |passiveBudgetFit (T+L) L hL a y-(a+κ*∑ i ∈ s, w i/(1-r i))|} ≤ 2*β := by
  have h1r : 0 < 1-rbar := by linarith
  set c1 : ℝ := κ₁*Wbar/(1-rbar) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  obtain ⟨A, hA, hdepth⟩ := log_depth_exists (2*(9*c1)) rbar 1 (by positivity) hr0 hr1
  refine ⟨2048*(2*A)^2, by positivity, fun m hm hm1 ε hε hε1 => ?_⟩
  have hm2 : m^2 ≤ 1 := pow_le_one₀ hm.le hm1
  have hεm : ε*m^2 ≤ 1 := (mul_le_mul hε1 hm2 (by positivity) one_pos.le).trans_eq (one_mul 1)
  obtain ⟨L, hL1, _, hLA0, htail⟩ := hdepth (ε*m^2) (by positivity) hεm
  have hL : 0 < L := by omega
  have hlog : 0 ≤ Real.log (1/ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlogm : 0 ≤ Real.log (1/m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  have hLA : (L:ℝ) ≤ 2*A*((1+Real.log (1/m))*(1+Real.log (1/ε))) := by
    refine hLA0.trans ?_
    have e1 : Real.log (1/(ε*m^2)) = Real.log (1/ε)+2*Real.log (1/m) := by
      rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv, Real.log_mul hε.ne' (by positivity),
        Real.log_pow]; push_cast; ring
    rw [e1, show 2*A*((1+Real.log (1/m))*(1+Real.log (1/ε))) =
      A*(2*((1+Real.log (1/m))*(1+Real.log (1/ε)))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    nlinarith [mul_nonneg hlogm hlog]
  refine ⟨L, hL, fun β hβ hβ1 T hT ι s w r a κ σ ψ hκ hκκ ha hσ hw hr hWs hS h0 hrec => ?_⟩
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  have hL2 : (L:ℝ)^2 ≤ (2*A)^2*((1+Real.log (1/m))^2*(1+Real.log (1/ε))^2) := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ hLpos.le hLA 2
  have hTε : 2048*(L:ℝ)^2/(m^4*β*ε^2) ≤ T := by
    refine le_trans ?_ hT
    rw [show 2048*(L:ℝ)^2/(m^4*β*ε^2) = 2048/m^4*(ε^2)⁻¹*β⁻¹*(L:ℝ)^2 by field_simp,
      show 2048*(2*A)^2*((m^4)⁻¹*(1+Real.log (1/m))^2)*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 =
        2048/m^4*(ε^2)⁻¹*β⁻¹*((2*A)^2*((1+Real.log (1/m))^2*(1+Real.log (1/ε))^2)) by ring]
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hT128 : 128*(L:ℝ)^2/(m^4*β) ≤ T := by
    refine le_trans ?_ hTε
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2 : ε^2 ≤ 1 := pow_le_one₀ hε.le hε1
    have hp : 0 ≤ (L:ℝ)^2*(m^4*β) := by positivity
    nlinarith
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hTε
  have hT0' : 0 < T := by exact_mod_cast hT0
  have hsub : T+L-L = T := Nat.add_sub_cancel T L
  have htail' : (8/m^2+1)*(κ*Wbar/(1-rbar))*L*rbar^L ≤ ε/2 := by
    have h9 : 8/m^2+1 ≤ 9/m^2 := by
      rw [div_add_one (by positivity)]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h1 : (8/m^2+1)*(κ*Wbar/(1-rbar))*L*rbar^L ≤ 9/m^2*c1*L*rbar^L := by
      rw [hc1]; gcongr
    have h2 : 9/m^2*c1*L*rbar^L = (2*(9*c1)*L*rbar^L)/(2*m^2) := by field_simp
    have h3 : (2*(9*c1)*L*rbar^L)/(2*m^2) ≤ ε/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hrad : passiveRadius κ m rbar Wbar β L T ≤ ε :=
    passiveRadius_le κ m rbar Wbar β ε L T hκ hm hr0 hr1 hW hβ hε (by omega) hT0 htail' hTε
  have hfin := passive_budget_failure s w r a κ m rbar Wbar σ β (T+L) L ha hκ hm hr0 hr1 hσ hβ hw hr hWs hS hL
    (by omega) (by rw [hsub]; exact hT128) ψ h0 hrec
  rw [hsub] at hfin
  exact (measureReal_mono fun y hy => lt_of_le_of_lt hrad hy).trans hfin

/-- The rate of Theorem 6.2(i) under the law of the record, with one constant for all impacts `κ ≤ κ₁`. -/
theorem budget_rate_law (κ₁ m rbar Wbar : ℝ) (hκ₁ : 0 < κ₁) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T : ℕ, C*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (a κ σ : ℝ) (ψ : ℕ → ℝ), 0 < κ → κ ≤ κ₁ → 0 ≤ a → 0 < σ →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
      a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m → ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k*ψ (j-k)) →
      (recordLaw (T+L) ψ σ).real {y | ε < |passiveBudgetFit (T+L) L hL a y-(a+κ*∑ i ∈ s, w i/(1-r i))|} ≤ 2*β := by
  obtain ⟨C, hC, h⟩ := budget_rate_margin.{u} κ₁ rbar Wbar hκ₁ hr0 hr1 hW
  have hm0 : 0 < min m 1 := lt_min hm one_pos
  have hl : 0 ≤ Real.log (1/min m 1) :=
    Real.log_nonneg (by rw [le_div_iff₀ hm0, one_mul]; exact min_le_right _ _)
  refine ⟨C*(((min m 1)^4)⁻¹*(1+Real.log (1/min m 1))^2), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL, h⟩ := h (min m 1) hm0 (min_le_right _ _) ε hε hε1
  exact ⟨L, hL, fun β hβ hβ1 T hT ι s w r a κ σ ψ hκ hκκ ha hσ hw hr hWs hS h0 hrec =>
    h β hβ hβ1 T hT s w r a κ σ ψ hκ hκκ ha hσ hw hr hWs (hS.trans (by linarith [min_le_left m 1])) h0 hrec⟩

/-- **Theorem 6.2, last sentence, for the budget.** The constant of part (i) grows at most like `𝔪⁻⁴ (1 + log(1/𝔪))²` as the
stability margin shrinks; `C` depends only on `(κ, r̄, W̄)`. -/
theorem main_6_2_margin_budget (κ rbar Wbar : ℝ) (hκ : 0 < κ) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T : ℕ, C*((m^4)⁻¹*(1+Real.log (1/m))^2)*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (a : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (o : ℤ),
      0 ≤ a → 0 < σ → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
      a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m → PassiveProcess P s w r a κ e x → GaussianShocks P e σ →
      P.real {ω | ε < |passiveBudgetFit (T+L) L hL a (errorRecord x (T+L) o ω)-(a+κ*∑ i ∈ s, w i/(1-r i))|} ≤
        2*β := by
  obtain ⟨C, hC, h⟩ := budget_rate_margin.{u} κ rbar Wbar hκ hr0 hr1 hW
  refine ⟨C, hC, fun m hm hm1 ε hε hε1 => ?_⟩
  obtain ⟨L, hL, h⟩ := h m hm hm1 ε hε hε1
  refine ⟨L, hL, fun β hβ hβ1 T hT Ω _ P _ ι s w r a σ e x o ha hσ hw hr hWs hS hx he => ?_⟩
  exact record_bound (passive_record_aemeasurable hx (T+L) o)
    (passive_record_law hx hσ he ha hκ.le hm hr1 hw hr hS _ response_zero response_step (T+L) o)
    {y | ε < |passiveBudgetFit (T+L) L hL a y-(a+κ*∑ i ∈ s, w i/(1-r i))|} (2*β)
    (h β hβ hβ1 T hT s w r a κ σ _ hκ le_rfl ha (by exact_mod_cast hσ) hw hr hWs hS response_zero response_step)

/-- **Theorem 7.1(i): the rate with one constant.** `C` depends only on `(κ, 𝔪, r̄, W̄)`. For every accuracy `ε ≤ 1` some
depth `L` makes `T ≥ C ε⁻² β⁻¹ (1 + log(1/ε))²` usable rows enough, for every population, spacing, news variance and
confidence level `β ≤ 1`. -/
theorem main_7_1_i_rate (κ m rbar Wbar : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T : ℕ, C*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (a : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (o : ℤ),
      0 ≤ a → 0 < σ → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
      a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m → PassiveProcess P s w r a κ e x → GaussianShocks P e σ →
      P.real {ω | ε < |passiveBudgetFit (T+L) L hL a (errorRecord x (T+L) o ω)-(a+κ*∑ i ∈ s, w i/(1-r i))|} ≤
        2*β := by
  obtain ⟨C, hC, h⟩ := budget_rate_law.{u} κ m rbar Wbar hκ hm hr0 hr1 hW
  refine ⟨C, hC, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL, h⟩ := h ε hε hε1
  refine ⟨L, hL, fun β hβ hβ1 T hT Ω _ P _ ι s w r a σ e x o ha hσ hw hr hWs hS hx he => ?_⟩
  exact record_bound (passive_record_aemeasurable hx (T+L) o)
    (passive_record_law hx hσ he ha hκ.le hm hr1 hw hr hS _ response_zero response_step (T+L) o)
    {y | ε < |passiveBudgetFit (T+L) L hL a y-(a+κ*∑ i ∈ s, w i/(1-r i))|} (2*β)
    (h β hβ hβ1 T hT s w r a κ σ _ hκ le_rfl ha (by exact_mod_cast hσ) hw hr hWs hS response_zero response_step)

/-- **Theorem 7.1(i) and Proposition 7.2(i): the uniform cut.** The budget after scaling every weight by `θ` is
`a + θ (S - a)`, so whether it meets the ceiling depends on the population only through `S`; for `S > a` the largest
admissible scale is `(s̄ - a)/(S - a)`. -/
theorem main_7_2_i {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ θ sbar : ℝ) :
    let S := a+κ*∑ i ∈ s, w i/(1-r i)
    (a+κ*∑ i ∈ s, θ*w i/(1-r i) = a+θ*(S-a)) ∧
    (a+κ*∑ i ∈ s, θ*w i/(1-r i) ≤ sbar ↔ a+θ*(S-a) ≤ sbar) ∧
    (a < S → (a+κ*∑ i ∈ s, θ*w i/(1-r i) ≤ sbar ↔ θ ≤ (sbar-a)/(S-a))) := by
  intro S
  have h1 : a+κ*∑ i ∈ s, θ*w i/(1-r i) = a+θ*(S-a) := by
    simp only [S, add_sub_cancel_left]
    rw [← mul_assoc, mul_comm θ κ, mul_assoc, Finset.mul_sum (a := θ)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨h1, by rw [h1], fun hS => ?_⟩
  rw [h1, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Theorem 6.2(ii) and 7.1(ii), recovery, on the record of the process.** On a compact class of Theorem 6.1(iii) the
composition is recovered within `ε` from `L + B L Δ^{-(4K-2)}` observations with `L` of order `1 + log(1/Δ)`. -/
theorem main_7_1_ii_recovery {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar β ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2*K ≤ L ∧ (L:ℝ) ≤ A*(1+Real.log (1/Δ)) ∧
      ∀ n : ℕ, (L:ℝ)+B*L/Δ^(4*K-2) ≤ n → ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1-|rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) → ∀ (a : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < σ →
        (∀ i, rc+Δ*sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar → a+κ*∑ i, ω i/(1-(rc+Δ*sn i)) ≤ 1-m →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (e x : ℤ → Ω → ℝ) (o : ℤ),
        PassiveProcess P Finset.univ ω (fun i => rc+Δ*sn i) a κ e x → GaussianShocks P e σ →
      P.real {z | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ (errorRecord x n o z)) sn ω ε} ≤ 2*β := by
  obtain ⟨A, hA, B, hB, h⟩ := thm_7_1_ii_upper_log hK C κ m rbar Wbar β ε hκ hm hr0 hr1 hW hβ hε
  refine ⟨A, hA, B, hB, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨L, hL, h2K, hLA, h⟩ := h Δ hΔ hΔ1
  refine ⟨L, hL, h2K, hLA, fun n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWs hS Ω _ P _ e x o hx he => ?_⟩
  have hω0 : ∀ i ∈ Finset.univ, 0 ≤ ω i := fun i _ => C.ωmin_pos.le.trans (hω i).1
  exact record_bound (passive_record_aemeasurable hx n o)
    (passive_record_law hx hσ he ha hκ.le hm hr1 hω0 (fun i _ => hr i) hS _ response_zero response_step n o) _ (2*β)
    (h n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWs hS _ response_zero response_step)

/-- **Theorem 7.1(ii), the decisions, on the record of the process.** Under the printed node and ceiling margins the
plug-in decisions (halting the largest group; halting all memories below a cutoff) are right except with probability
`2β`. -/
theorem main_7_1_ii_decide {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar β μd ν : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hμd : 0 < μd)
    (hν : 0 < ν) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2*K ≤ L ∧ (L:ℝ) ≤ A*(1+Real.log (1/Δ)) ∧
      ∀ n : ℕ, (L:ℝ)+B*L/Δ^(4*K-2) ≤ n → ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1-|rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) → ∀ (a : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < σ →
        (∀ i, rc+Δ*sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar → a+κ*∑ i, ω i/(1-(rc+Δ*sn i)) ≤ 1-m →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (e x : ℤ → Ω → ℝ) (o : ℤ),
        PassiveProcess P Finset.univ ω (fun i => rc+Δ*sn i) a κ e x → GaussianShocks P e σ →
      (∀ (hne : (Finset.univ : Finset (Fin K)).Nonempty) (sbar : ℝ),
        μd ≤ |Paper1Revision48.haltLargestBudget hne a κ rc Δ (sn, ω)-sbar| →
        P.real {z | ¬ (Paper1Revision48.haltLargestBudget hne a κ rc Δ
            (Paper1Revision48.pronyEstimate K rc Δ (passiveTapSeq n L hL a κ (errorRecord x n o z))) ≤ sbar ↔
          Paper1Revision48.haltLargestBudget hne a κ rc Δ (sn, ω) ≤ sbar)} ≤ 2*β) ∧
      (∀ rcut sbar : ℝ, (∀ i, ν*Δ ≤ |rc+Δ*sn i-rcut|) →
        μd ≤ |Paper1Revision48.horizonBudget a κ rc Δ rcut (sn, ω)-sbar| →
        P.real {z | ¬ (Paper1Revision48.horizonBudget a κ rc Δ rcut
            (Paper1Revision48.pronyEstimate K rc Δ (passiveTapSeq n L hL a κ (errorRecord x n o z))) ≤ sbar ↔
          Paper1Revision48.horizonBudget a κ rc Δ rcut (sn, ω) ≤ sbar)} ≤ 2*β) := by
  obtain ⟨A, hA, B, hB, h⟩ := Paper1Revision48.thm_7_1_ii_decide hK C κ m rbar Wbar β μd ν hκ hm hr0 hr1 hW hβ hμd hν
  refine ⟨A, hA, B, hB, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨L, hL, h2K, hLA, h⟩ := h Δ hΔ hΔ1
  refine ⟨L, hL, h2K, hLA, fun n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWs hS Ω _ P _ e x o hx he => ?_⟩
  have hω0 : ∀ i ∈ Finset.univ, 0 ≤ ω i := fun i _ => C.ωmin_pos.le.trans (hω i).1
  have hlaw := passive_record_law hx hσ he ha hκ.le hm hr1 hω0 (fun i _ => hr i) hS _ response_zero response_step n o
  obtain ⟨h1, h2⟩ := h n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWs hS _ response_zero response_step
  exact ⟨fun hne sbar hs => record_bound (passive_record_aemeasurable hx n o) hlaw _ (2*β) (h1 hne sbar hs),
    fun rcut sbar hc hs => record_bound (passive_record_aemeasurable hx n o) hlaw _ (2*β) (h2 rcut sbar hc hs)⟩

end Passive

end Paper1Revision86
