import PublicationRevision95b18
import PublicationRevision95h3
import PublicationRevision95h8

/-!
# Paper 1, Revision 95H, part 9: one passive record gives the reduction at the rate `n^{-1/2}`

Online Supplement Proposition S20.1(i)-(ii) (`thm:instruments`) and Theorem S22.3(i) (`n:instruments`), the passive
record.

* `loop_isRef`, `loop_isSignal`: in a stationary closed loop the price is a reference process with the covariances of
  its record, and the signal of group `i` is the desk's filter.
* `deskReduction`: the fall of the feedback budget, `κ ∑ w_i/(1-r_i) (1 - q¹_i/q⁰_i)`, with the actual variances of
  each desk's signal and of its revisions over the cycle.
* `analytic_part`: the reduction is `(1 - A)` times the initial feedback plus the value of the incidence series.
* `supp_S20_1_i_passive`, `supp_S22_3_i`: the charge. `supp_S20_1_ii_passive`: the longer cycle.
* `supp_S20_1_ii_negative`: with white-noise reference prices a longer cycle lowers the adjustment cost and the net
  reduction is negative.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95H

open Paper1Revision31 Paper1Revision41 Paper1Revision84 Paper1Revision85 Paper1Revision86

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Processes

variable {ι : Type*} {Sb rb : ℝ} {s : Finset ι} {w r : ι → ℝ} {a κ : ℝ} {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} {σ : ℝ≥0}

/-- The law of the record of the closed loop. -/
theorem loop_record_law [IsProbabilityMeasure P] (hL : LoopClass Sb rb s w r a κ) (hSb1 : Sb < 1) (hrb1 : rb < 1)
    (hσ : 0 < σ)
    (he : GaussianShocks P e σ)
    (hy : StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y) (n : ℕ) (o : ℤ) :
    P.map (errorRecord x n o) = recordLaw n (response s w r a κ) σ :=
  passive_record_law (m := 1-Sb) ⟨y, hy⟩ hσ he hL.a0 hL.κ0.le (by linarith) hrb1 hL.w0 hL.mem (by linarith [hL.budget])
      _
    response_zero response_step n o

/-- The price of the closed loop has the covariances of its record. -/
theorem loop_isRef [IsProbabilityMeasure P] (hL : LoopClass Sb rb s w r a κ) (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1)
    (hrb0 : 0 ≤ rb)
    (hrb1 : rb < 1) (hσ : 0 < σ) (he : GaussianShocks P e σ)
    (hy : StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y) :
    IsRef P x fun k => innovationCovariance (response s w r a κ) σ k := by
  refine ⟨hy.memx, fun t n => ?_⟩
  obtain ⟨ρ, hρ0, hρ1, hclass⟩ := loop_class hSb0 hSb1 hrb0 hrb1
  obtain ⟨hφ, hbud, hψ, -⟩ := hclass s w r a κ hL
  set ψ := response s w r a κ with hψd
  have hψs : Summable (fun j => ‖ψ j‖) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hψ j)
  obtain ⟨hPD, -, -, -, -, heven, -⟩ := Paper1Revision40c.causal_error_section_margins _ ψ (n+1) 0 (1-Sb) σ
      (by linarith)
    (by exact_mod_cast hσ) hφ hψs hbud response_zero response_step
  have hlaw := loop_record_law hL hSb1 hrb1 hσ he hy (n+1) t
  set S := Paper1Revision27.covarianceSection (n+1) (innovationCovariance ψ σ) with hS
  have hrec : AEMeasurable (errorRecord x (n+1) t) P := passive_record_aemeasurable ⟨y, hy⟩ (n+1) t
  let i0 : Fin (n+1) := ⟨0, by omega⟩
  let i1 : Fin (n+1) := ⟨n, by omega⟩
  have hL2 (i : Fin (n+1)) : MemLp (fun z : EuclideanSpace ℝ (Fin (n+1)) => z i) 2 (multivariateGaussian 0 S) := by
    have := (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) S))
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' this
  have hmean (i : Fin (n+1)) : ∫ z : EuclideanSpace ℝ (Fin (n+1)), z i ∂(multivariateGaussian 0 S) = 0 := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] ℝ).integral_comp_comm
      ((IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) S)).integrable one_le_two)
    simp only [id_eq] at h1
    rw [integral_id_multivariateGaussian, map_zero] at h1
    exact h1
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin (n+1)))) hPD.posSemidef i0 i1
  rw [covariance_eq_sub (hL2 i0) (hL2 i1), hmean i0, zero_mul, sub_zero] at hcov
  have e1 : ∫ ω, x t ω*x (t+n) ω ∂P = ∫ z : EuclideanSpace ℝ (Fin (n+1)), z i0*z i1 ∂(multivariateGaussian 0 S) := by
    have h2 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) S = P.map (errorRecord x (n+1) t) := hlaw.symm
    rw [h2, integral_map hrec (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [errorRecord, i0, i1]
  rw [e1]
  refine hcov.trans ?_
  show innovationCovariance ψ σ (((0 : ℕ):ℤ)-((n : ℕ):ℤ)) = innovationCovariance ψ σ n
  rw [← heven]; congr 1; ring

theorem loop_isSignal (hy : StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y) (i : ι) (hi : i ∈ s) :
    IsSignal P x (r i) (y i) := by
  obtain ⟨C, -, hC⟩ := hy.bounded
  refine ⟨hy.memy i hi, fun t => ?_, C, hC i hi⟩
  filter_upwards [hy.memory i hi t] with ω hω
  rw [hω]; ring

end Processes

section Reduction

/-- The average persistence `A_h = h⁻¹ ∑_{j<h} ρ^j` of the desk's forecast over a cycle of `h` dates. -/
noncomputable def avgPersist (pers : ℝ) (h : ℕ) : ℝ := (∑ j ∈ Finset.range h, pers^j)/h

/-- Ratio of the new to the old scale of the desk with signal `y`: charge `ν₀` and daily revisions before, charge `ν`
and a cycle of `h` dates after; `β, b, pers` are the desk's parameters. The variances are those of the actual signal.
-/
noncomputable def scaleRatio (P : Measure Ω) (β b pers ν₀ ν : ℝ) (h : ℕ) (y : ℤ → Ω → ℝ) : ℝ :=
  deskScale β b (avgPersist pers h) (∫ ω, (y 0 ω)^2 ∂P) (∫ ω, (y (0+h) ω-y 0 ω)^2 ∂P) h ν/
    deskScale β b 1 (∫ ω, (y 0 ω)^2 ∂P) (∫ ω, (y (0+1) ω-y 0 ω)^2 ∂P) 1 ν₀

/-- **The fall of the feedback budget** at fixed persistence and impact: group `i` contributes `κ w_i/(1-r_i)` before
and `κ w_i/(1-r_i) q¹_i/q⁰_i` after. -/
noncomputable def deskReduction {ι : Type*} (P : Measure Ω) (β b pers ν₀ ν : ℝ) (h : ℕ) (s : Finset ι) (w r : ι → ℝ)
    (κ : ℝ)
    (y : ι → ℤ → Ω → ℝ) : ℝ := κ*∑ i ∈ s, w i/(1-r i)*(1-scaleRatio P β b pers ν₀ ν h (y i))

theorem evB_ne {Γ ρ f₀ : ℝ} {γ : ℕ → ℝ} (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hγ : RefLaw Γ ρ f₀ γ)
    {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : ev r (serB γ) ≠ 0 := by
  obtain ⟨μ₀, hμ₀, L, hL, Cc, hCc, hinc⟩ := incidence_l1 hΓ hρ0 hρ1 hf one_pos 1
  obtain ⟨hD, hinv, -⟩ := hinc γ hγ 0 le_rfl hμ₀.le
  have aB := absSum_serB hΓ.le hρ0 hρ1 hγ.decay
  have aC := absSum_serC hΓ.le hρ0 hρ1 hγ.decay 1
  have d1 : AbsSum (C (1:ℝ)*serB γ) := (absSum_C 1).mul aB
  have d2 : AbsSum (C (0:ℝ)*((1-X)*serC 1 γ)) := (absSum_C 0).mul (absSum_one_sub_X.mul aC)
  have aD : AbsSum (den 1 0 1 γ) := d1.add d2
  have h1 := ev_mul (r := r) aD (absSum_of_pn hinv) hr0 hr1.le
  rw [PowerSeries.mul_inv_cancel _ hD] at h1
  have h2 : ev r (den 1 0 1 γ) = ev r (serB γ) := by
    unfold den
    rw [ev_add d1 d2 hr0 hr1.le, ev_mul (absSum_C 1) aB hr0 hr1.le,
        ev_mul (absSum_C 0) (absSum_one_sub_X.mul aC) hr0 hr1.le,
      ev_C, ev_C]; ring
  intro h0
  rw [h2, h0, zero_mul] at h1
  have h3 : ev r (1 : ℝ⟦X⟧) = 1 := by have := ev_C 1 r; simpa using this
  rw [h3] at h1
  exact one_ne_zero h1

/-- The incidence of one desk: the term `(1-A)/(1-r)` and the value of the incidence series at its memory. -/
theorem desk_incidence [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ} {y : ℤ → Ω → ℝ} {γ : ℕ → ℝ}
    {Γ ρ f₀ β b pers ν₀ ν r : ℝ} {h : ℕ}
    (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hγ : RefLaw Γ ρ f₀ γ) (hx : IsRef P x γ)
    (hy : IsSignal P x r y)
    (hh : 0 < h) (hβ : β ≠ 0) (hb : 0 < b) (hν₀ : 0 ≤ ν₀) (hν : 0 ≤ ν) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let c := fitted (avgPersist pers h*ν/h) (-(avgPersist pers h*ν₀)) b (ν/h) h γ
    constantCoeff (den b (ν/h) h γ) ≠ 0 → AbsSum c →
      (1-scaleRatio P β b pers ν₀ ν h y)/(1-r) = (1-avgPersist pers h)/(1-r)+ev r c := by
  intro c hD hc
  have hbd (k : ℕ) : |γ k| ≤ Γ := (hγ.decay k).trans (mul_le_of_le_one_right hΓ.le (pow_le_one₀ hρ0.le hρ1.le))
  have v0 := signal_var hx hy hr0 hr1 hbd 0
  have v1 := signal_revision hx hy hr0 hr1 hbd 1 0
  have vh := signal_revision hx hy hr0 hr1 hbd h 0
  rw [Nat.cast_one] at v1
  have hV : 0 < ∫ ω, (y 0 ω)^2 ∂P := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero] at v0
    rcases mul_eq_zero.mp v0.symm with h1 | h1
    · linarith
    · exact evB_ne hΓ hρ0 hρ1 hf hγ hr0 hr1 h1
  exact incidence_eq hh hβ hr0 hr1 hV hb hν₀ hν (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)
    v0 v1 vh (ev_incidence hΓ.le hρ0 hρ1 hγ.decay hD hc hr0 hr1.le)

/-- **The reduction is a multiple of the initial feedback plus the analytic part.** -/
theorem analytic_part {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {κ A : ℝ} {c : ℝ⟦X⟧} {q : ι → ℝ} (hr : ∀ i ∈ s, r i < 1)
    (hq : ∀ i ∈ s, (1-q i)/(1-r i) = (1-A)/(1-r i)+ev (r i) c) :
    κ*∑ i ∈ s, w i/(1-r i)*(1-q i) = (1-A)*(κ*∑ i ∈ s, w i/(1-r i))+κ*∑ i ∈ s, w i*ev (r i) c := by
  have h1 : ∑ i ∈ s, w i/(1-r i)*(1-q i) = (1-A)*(∑ i ∈ s, w i/(1-r i))+∑ i ∈ s, w i*ev (r i) c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 : 1-r i ≠ 0 := (sub_pos.mpr (hr i hi)).ne'
    calc w i/(1-r i)*(1-q i) = w i*((1-q i)/(1-r i)) := by ring
      _ = _ := by rw [hq i hi]; ring
  rw [h1]; ring

end Reduction

section Rates

/-- **One passive record, any cycle.** The closed loops of the class: known persistence `a ∈ [0, 1)`, any impact
`κ > 0`, nonnegative weights, memories in `[0, r̄]`, budget at most `S̄ < 1`, innovation variance in `[v₀, v₁]`.
Before: charge `ν₀` and daily revisions; after: charge `ν` and a cycle of `h` dates. There is `ν̄ > 0` such that for
every charge `ν ≤ ν̄` there is an estimator, a measurable function of the record and of `a`, with this property: for
every `δ > 0` there is `C` such that for every record length `n ≥ 1` and every economy of the class the error for the
reduction net of `(1 - A_h)(S - a)` exceeds `C n^{-1/2}` with probability at most `δ`. The estimator does not use `κ`,
probes or a second sample. -/
theorem cycle_passive_rate {Sb rb v₀ v₁ b : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hv₀ : 0 < v₀)
    (hv : v₀ ≤ v₁) (hb : 0 < b) (h : ℕ) (hh : 0 < h) : ∃ νbar > 0, ∀ pers ν₀ ν : ℝ, 0 ≤ ν₀ → 0 ≤ ν → ν ≤ νbar →
      ∃ est : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ, (∀ n a, Measurable (est n a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          {ι : Type*}
        (s : Finset ι) (w r : ι → ℝ) (a κ β : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (o : ℤ),
        LoopClass Sb rb s w r a κ → v₀ ≤ σ → σ ≤ v₁ → β ≠ 0 → GaussianShocks P e σ →
        StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y →
        P.real {ω | ¬ |est n a (fun t : Fin n => x (o+t.val) ω)-(deskReduction P β b pers ν₀ ν h s w r κ y-
          (1-avgPersist pers h)*(κ*∑ i ∈ s, w i/(1-r i)))| ≤ C*(Real.sqrt n)⁻¹} ≤ δ := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  obtain ⟨μ₀, hμ₀, hrate⟩ := passive_law_rate hSb0 hSb1 hrb0 hrb1 hv₀ hv hb h
  refine ⟨μ₀*h, by positivity, fun pers ν₀ ν hν₀ hν hν1 => ?_⟩
  set A := avgPersist pers h with hA
  obtain ⟨B, hB, hrate⟩ := hrate (A*ν/h) (-(A*ν₀))
  refine ⟨fun n a y => passiveEstimate B (A*ν/h) (-(A*ν₀)) b (ν/h) h a n y,
      fun n a => passiveEstimate_measurable _ _ _ _ _ _ _ _,
    fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  refine ⟨C, hC, fun n hn Ω _ P _ ι s w r a κ β σ e x y o hL hσ0 hσ1 hβ he hy => ?_⟩
  have hσ : 0 < σ := by exact_mod_cast hv₀.trans_le hσ0
  obtain ⟨hcS, hD, hprob⟩ := hrate (ν/h) (by positivity) (by rw [div_le_iff₀ hh']; exact hν1) n hn s w r a κ σ hL hσ0
      hσ1
  obtain ⟨ρ, hρ0, hρ1, hclass⟩ := loop_class hSb0 hSb1 hrb0 hrb1
  obtain ⟨hφ, hbud, hψ, -⟩ := hclass s w r a κ hL
  have href := loop_ref hSb1 hρ0 hρ1 hv₀ hσ0 hσ1 hφ hbud hψ
  have hx := loop_isRef hL hSb0 hSb1 hrb0 hrb1 hσ he hy
  have hρ2 : 0 < 1-ρ^2 := by nlinarith
  have hv₁ : 0 < v₁ := hv₀.trans_le hv
  have hred := analytic_part (κ := κ) (w := w) (fun i hi => (hL.mem i hi).2.trans_lt hrb1) fun i hi =>
    desk_incidence (P := P) (β := β) (pers := pers) (ν₀ := ν₀) (show 0 < v₁/(1-ρ^2) by positivity) hρ0 hρ1
      (show 0 < v₀/4 by positivity) href hx (loop_isSignal hy i hi) hh hβ hb hν₀ hν (hL.mem i hi).1
      ((hL.mem i hi).2.trans_lt hrb1) hD hcS
  have hred' : deskReduction P β b pers ν₀ ν h s w r κ y-(1-A)*(κ*∑ i ∈ s, w i/(1-r i)) = κ*∑ i ∈ s, w i*ev (r i)
      (fitted (A*ν/h) (-(A*ν₀)) b (ν/h) h fun k => innovationCovariance (response s w r a κ) σ k) := by
    unfold deskReduction
    rw [hred]; ring
  rw [hred']
  exact record_bound (passive_record_aemeasurable ⟨y, hy⟩ n o) (loop_record_law hL hSb1 hrb1 hσ he hy n o)
    {z : EuclideanSpace ℝ (Fin n) | ¬ |passiveEstimate B (A*ν/h) (-(A*ν₀)) b (ν/h) h a n z-κ*∑ i ∈ s, w i*ev (r i)
      (fitted (A*ν/h) (-(A*ν₀)) b (ν/h) h fun k => innovationCovariance (response s w r a κ) σ k)| ≤ C*(Real.sqrt n)⁻¹}
      δ hprob

theorem avgPersist_one (pers : ℝ) : avgPersist pers 1 = 1 := by simp [avgPersist]

theorem avgPersist_rho_one {h : ℕ} (hh : 0 < h) : avgPersist 1 h = 1 := by
  have : (h:ℝ) ≠ 0 := by positivity
  simp [avgPersist, this]

/-- **Proposition S20.1(i), the passive record.** A small quadratic charge `ν`, from no charge, with daily revisions. -/
theorem supp_S20_1_i_passive {Sb rb v₀ v₁ b : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hv₀ : 0 < v₀)
    (hv : v₀ ≤ v₁) (hb : 0 < b) (pers : ℝ) : ∃ νbar > 0, ∀ ν : ℝ, 0 ≤ ν → ν ≤ νbar →
      ∃ est : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ, (∀ n a, Measurable (est n a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          {ι : Type*}
        (s : Finset ι) (w r : ι → ℝ) (a κ β : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (o : ℤ),
        LoopClass Sb rb s w r a κ → v₀ ≤ σ → σ ≤ v₁ → β ≠ 0 → GaussianShocks P e σ →
        StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y →
        P.real {ω | ¬ |est n a (fun t : Fin n => x (o+t.val) ω)-deskReduction P β b pers 0 ν 1 s w r κ y| ≤
          C*(Real.sqrt n)⁻¹} ≤ δ := by
  obtain ⟨νbar, hνbar, hrate⟩ := cycle_passive_rate hSb0 hSb1 hrb0 hrb1 hv₀ hv hb 1 one_pos
  refine ⟨νbar, hνbar, fun ν hν hν1 => ?_⟩
  obtain ⟨est, hest, hrate⟩ := hrate pers 0 ν le_rfl hν hν1
  refine ⟨est, hest, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  refine ⟨C, hC, fun n hn Ω _ P _ ι s w r a κ β σ e x y o h1 h2 h3 h4 h5 h6 => ?_⟩
  have := hrate n hn P s w r a κ β σ e x y o h1 h2 h3 h4 h5 h6
  simp only [avgPersist_one, sub_self, zero_mul, sub_zero] at this
  exact this

/-- **Proposition S20.1(ii), the passive record.** At a small charge `ν` the cycle is lengthened from `1` to `h` dates.
The reduction is `(1 - A_h)(S - a)` plus a first component that one passive record gives at the rate `n^{-1/2}`; for
`ρ = 1` the other term vanishes and the record gives the whole reduction. -/
theorem supp_S20_1_ii_passive {Sb rb v₀ v₁ b : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hv₀ : 0 < v₀)
    (hv : v₀ ≤ v₁) (hb : 0 < b) (h : ℕ) (hh : 0 < h) : ∃ νbar > 0, ∀ pers ν : ℝ, 0 ≤ ν → ν ≤ νbar →
      ∃ est : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ, (∀ n a, Measurable (est n a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          {ι : Type*}
        (s : Finset ι) (w r : ι → ℝ) (a κ β : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (o : ℤ),
        LoopClass Sb rb s w r a κ → v₀ ≤ σ → σ ≤ v₁ → β ≠ 0 → GaussianShocks P e σ →
        StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y →
        P.real {ω | ¬ |est n a (fun t : Fin n => x (o+t.val) ω)-(deskReduction P β b pers ν ν h s w r κ y-
          (1-avgPersist pers h)*(κ*∑ i ∈ s, w i/(1-r i)))| ≤ C*(Real.sqrt n)⁻¹} ≤ δ ∧
        (pers = 1 → P.real {ω | ¬ |est n a (fun t : Fin n => x (o+t.val) ω)-deskReduction P β b pers ν ν h s w r κ y| ≤
          C*(Real.sqrt n)⁻¹} ≤ δ) := by
  obtain ⟨νbar, hνbar, hrate⟩ := cycle_passive_rate hSb0 hSb1 hrb0 hrb1 hv₀ hv hb h hh
  refine ⟨νbar, hνbar, fun pers ν hν hν1 => ?_⟩
  obtain ⟨est, hest, hrate⟩ := hrate pers ν ν hν hν hν1
  refine ⟨est, hest, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  refine ⟨C, hC, fun n hn Ω _ P _ ι s w r a κ β σ e x y o h1 h2 h3 h4 h5 h6 => ?_⟩
  have h7 := hrate n hn P s w r a κ β σ e x y o h1 h2 h3 h4 h5 h6
  refine ⟨h7, fun hp => ?_⟩
  subst hp
  simp only [avgPersist_rho_one hh, sub_self, zero_mul, sub_zero] at h7
  exact h7

/-- **Theorem S22.3(i), the rate.** One passive record of length `n`, with the persistence known, gives the reduction
under a small quadratic charge with error `O_P(n^{-1/2})`, without probes and without `κ`. -/
theorem supp_S22_3_i {Sb rb v₀ v₁ b : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1) (hv₀ : 0 < v₀)
    (hv : v₀ ≤ v₁) (hb : 0 < b) : ∃ νbar > 0, ∀ ν : ℝ, 0 < ν → ν ≤ νbar →
      ∃ est : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ, (∀ n a, Measurable (est n a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          {ι : Type*}
        (s : Finset ι) (w r : ι → ℝ) (a κ β : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (o : ℤ),
        LoopClass Sb rb s w r a κ → v₀ ≤ σ → σ ≤ v₁ → 0 < β → GaussianShocks P e σ →
        StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x y →
        P.real {ω | ¬ |est n a (fun t : Fin n => x (o+t.val) ω)-deskReduction P β b 1 0 ν 1 s w r κ y| ≤
          C*(Real.sqrt n)⁻¹} ≤ δ := by
  obtain ⟨νbar, hνbar, hrate⟩ := supp_S20_1_i_passive hSb0 hSb1 hrb0 hrb1 hv₀ hv hb 1
  refine ⟨νbar, hνbar, fun ν hν hν1 => ?_⟩
  obtain ⟨est, hest, hrate⟩ := hrate ν hν.le hν1
  refine ⟨est, hest, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  exact ⟨C, hC, fun n hn Ω _ P _ ι s w r a κ β σ e x y o h1 h2 h3 h4 h5 h6 =>
    hrate n hn P s w r a κ β σ e x y o h1 h2 h3 h4.ne' h5 h6⟩

end Rates

section Negative

/-- Covariances of white noise with variance `g`. -/
noncomputable def whiteCov (g : ℝ) (k : ℕ) : ℝ := if k = 0 then g else 0

/-- **A negative net reduction.** Reference prices are white noise, `ρ = 1`, and the cycle is lengthened from `1` to
`h ≥ 2` dates at a charge `ν > 0`: every desk with memory in `(0, 1)` raises its scale, and with a positive weight the
feedback budget rises. -/
theorem supp_S20_1_ii_negative [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {κ β b ν g : ℝ} {h : ℕ}
    {x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (hg : 0 < g) (hx : IsRef P x (whiteCov g))
    (hy : ∀ i ∈ s, IsSignal P x (r i) (y i))
    (hr : ∀ i ∈ s, r i ∈ Ioo 0 1) (hw : ∀ i ∈ s, 0 < w i) (hs : s.Nonempty) (hκ : 0 < κ) (hβ : 0 < β) (hb : 0 < b)
    (hν : 0 < ν)
    (hh : 2 ≤ h) : (∀ i ∈ s, 1 < scaleRatio P β b 1 ν ν h (y i)) ∧ deskReduction P β b 1 ν ν h s w r κ y < 0 := by
  have hratio (i : ι) (hi : i ∈ s) : 1 < scaleRatio P β b 1 ν ν h (y i) := by
    obtain ⟨hr0, hr1⟩ := hr i hi
    have hbd (k : ℕ) : |whiteCov g k| ≤ g := by
      unfold whiteCov; split_ifs
      · rw [abs_of_pos hg]
      · rw [abs_zero]; exact hg.le
    have htail (n : ℕ) : tailSum (r i) (whiteCov g) (n+1) = 0 := by
      unfold tailSum whiteCov; simp
    have hpeak (n : ℕ) : peakSum (r i) (whiteCov g) n = r i^n*g := by
      induction n with
      | zero =>
        rw [peakSum_zero, tailSum_succ hr0.le hr1 hbd, htail]; simp [whiteCov]
      | succ n ih => rw [peakSum_succ hr0.le hr1 hbd, ih]; simp [whiteCov]; ring
    have hauto (n : ℕ) : (1+r i)*∫ ω, y i (0+n) ω*y i 0 ω ∂P = (1-r i)*(r i^n*g) := by
      rw [signal_auto hx (hy i hi) hr0.le hr1 n 0, hpeak, htail]; ring
    have v0 := signal_var hx (hy i hi) hr0.le hr1 hbd 0
    have vn (n : ℕ) := signal_revision hx (hy i hi) hr0.le hr1 hbd n 0
    have hB : ev (r i) (serB (whiteCov g)) = g := by
      rw [ev_serB hr0.le hr1 hbd, hpeak, show (1:ℕ) = 0+1 from rfl, htail]; ring
    have hC (n : ℕ) : ev (r i) (serC n (whiteCov g)) = 2*(∑ j ∈ Finset.range n, r i^j)*g := by
      rw [ev_serC hr0.le hr1 hbd]
      simp only [hpeak, htail, sub_zero]
      rw [← Finset.sum_mul]; ring
    have _ := hauto
    set V := ∫ ω, (y i 0 ω)^2 ∂P with hV
    have hV0 : 0 < V := by
      rw [hB] at v0
      have : 0 < (1+r i)*V := by rw [v0]; exact mul_pos (by linarith) hg
      exact pos_of_mul_pos_right this (by linarith)
    have hD (n : ℕ) : ∫ ω, (y i (0+n) ω-y i 0 ω)^2 ∂P = 2*(1-r i)*(∑ j ∈ Finset.range n, r i^j)*V := by
      have h1 := vn n
      rw [hC] at h1
      rw [hB] at v0
      have h2 : 1+r i ≠ 0 := by linarith
      refine mul_left_cancel₀ h2 ?_
      rw [h1, show (1+r i)*(2*(1-r i)*(∑ j ∈ Finset.range n, r i^j)*V) =
        2*(1-r i)*(∑ j ∈ Finset.range n, r i^j)*((1+r i)*V) by ring, v0]; ring
    have hD1 := hD 1
    rw [Nat.cast_one] at hD1
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hD1
    have hh' : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    -- the average of the powers is below one
    have hsum : ∑ j ∈ Finset.range h, r i^j < h := by
      calc ∑ j ∈ Finset.range h, r i^j < ∑ _j ∈ Finset.range h, (1:ℝ) :=
            Finset.sum_lt_sum (fun j _ => pow_le_one₀ hr0.le hr1.le)
              ⟨1, Finset.mem_range.mpr (by omega), by rw [pow_one]; exact hr1⟩
        _ = h := by simp
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range h, r i^j := Finset.sum_nonneg fun j _ => pow_nonneg hr0.le j
    unfold scaleRatio deskScale
    rw [avgPersist_rho_one (by omega : 0 < h), hD h, hD1, ← hV]
    have h1r : 0 < 1-r i := by linarith
    have d1 : 0 < b*V+ν*(2*(1-r i)*(∑ j ∈ Finset.range h, r i^j)*V)/h := by positivity
    have d2 : 0 < b*V+ν*(2*(1-r i)*V)/1 := by positivity
    have hlt : b*V+ν*(2*(1-r i)*(∑ j ∈ Finset.range h, r i^j)*V)/h < b*V+ν*(2*(1-r i)*V)/1 := by
      have h3 : ν*(2*(1-r i)*(∑ j ∈ Finset.range h, r i^j)*V)/h =
          ν*(2*(1-r i)*V)*((∑ j ∈ Finset.range h, r i^j)/h) := by ring
      have h4 : (∑ j ∈ Finset.range h, r i^j)/h < 1 := (div_lt_one hh').mpr hsum
      have h5 : 0 < ν*(2*(1-r i)*V) := by positivity
      rw [h3, div_one]
      nlinarith
    have hn : 0 < β*1*V := by positivity
    rw [lt_div_iff₀ (div_pos hn d2), one_mul]
    exact div_lt_div_of_pos_left hn d1 hlt
  refine ⟨hratio, ?_⟩
  unfold deskReduction
  refine mul_neg_of_pos_of_neg hκ (Finset.sum_neg (fun i hi => ?_) hs)
  exact mul_neg_of_pos_of_neg (div_pos (hw i hi) (by linarith [(hr i hi).2])) (by linarith [hratio i hi])

end Negative

end Paper1Revision95H
