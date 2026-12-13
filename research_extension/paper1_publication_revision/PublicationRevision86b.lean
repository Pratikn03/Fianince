import PublicationRevision41j
import PublicationRevision48b
import PublicationRevision86

/-!
# Paper 1, Revision 86b: targeted decisions and pilots on records of the processes

* `main_7_2_ii`, `main_7_2_iii`: the two hard pairs of Proposition 7.2 and the sample sizes of Theorem 7.1(ii)-(iii), from
  one stationary passive record of the processes and from reset records.
  The last clause of both gives the bound for noisy tap records, the records of Theorem 7.5(i) (`tap_record_lower`).
* `main_7_5_ii_passive`, `main_7_5_iii_passive`: effect and composition from one passive record in each regime.
* `main_7_5_iv_budget`, `main_7_5_iv_moment`, `main_7_5_iv_identity`: the pilot in the dealer equilibrium.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision86

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision33 Paper1Revision34 Paper1Revision40 Paper1Revision41
  Paper1Revision82 Paper1Revision84 Paper1Revision85 CurrentMM

section LowerBounds

/-- A lower bound on the record length under the stationary laws of two cohort economies holds for records of any two
processes with these weights and memory rates. -/
theorem lower_transport {K : ℕ} (a κ b m B : ℝ) (w r w' r' : Fin K → ℝ) (σ : ℝ≥0) (n : ℕ) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hm : 0 < m) (hb1 : b < 1) (hσ : 0 < σ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hr : ∀ i, r i ∈ Icc 0 b)
    (hr' : ∀ i, r' i ∈ Icc 0 b) (hS : a+κ*∑ i, w i/(1-r i) ≤ 1-m) (hS' : a+κ*∑ i, w' i/(1-r' i) ≤ 1-m)
    (hlow : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      (stationaryRecordLaw a κ (fun i => w i/(1-r i)) (fun i => 1-r i) σ n).real A ≤ 1/4 →
      (stationaryRecordLaw a κ (fun i => w' i/(1-r' i)) (fun i => 1-r' i) σ n).real Aᶜ ≤ 1/4 → B ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {e x : ℤ → Ω → ℝ} {e' x' : ℤ → Ω' → ℝ} (h : PassiveProcess P Finset.univ w r a κ e x)
    (he : GaussianShocks P e σ) (h' : PassiveProcess P' Finset.univ w' r' a κ e' x') (he' : GaussianShocks P' e' σ) (o : ℤ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) (h1 : P.real {ω | errorRecord x n o ω ∈ A} ≤ 1/4)
    (h2 : P'.real {ω | errorRecord x' n o ω ∉ A} ≤ 1/4) : B ≤ n := by
  have l1 : P.map (errorRecord x n o) = stationaryRecordLaw a κ (fun i => w i/(1-r i)) (fun i => 1-r i) σ n := by
    rw [passive_record_law h hσ he ha hκ.le hm hb1 (fun i _ => hw i) (fun i _ => hr i) hS _ response_zero response_step n o]
    exact Paper1Revision51.recordLaw_eq_stationaryRecordLaw n a κ hκ.ne' _ _ w r
      (fun i => div_mul_cancel₀ _ (by have := (hr i).2; intro h; linarith)) (fun i => by ring) σ _ response_zero
      response_step
  have l2 : P'.map (errorRecord x' n o) =
      stationaryRecordLaw a κ (fun i => w' i/(1-r' i)) (fun i => 1-r' i) σ n := by
    rw [passive_record_law h' hσ he' ha hκ.le hm hb1 (fun i _ => hw' i) (fun i _ => hr' i) hS' _ response_zero
      response_step n o]
    exact Paper1Revision51.recordLaw_eq_stationaryRecordLaw n a κ hκ.ne' _ _ w' r'
      (fun i => div_mul_cancel₀ _ (by have := (hr' i).2; intro h; linarith)) (fun i => by ring) σ _ response_zero
      response_step
  refine hlow A hA ?_ ?_
  · rw [← l1, measureReal_def, Measure.map_apply_of_aemeasurable (passive_record_aemeasurable h n o) hA]; exact h1
  · rw [← l2, measureReal_def, Measure.map_apply_of_aemeasurable (passive_record_aemeasurable h' n o) hA.compl]; exact h2

/-- Budget margin of a cohort economy whose memory rates are at most `1 - μ`. -/
theorem budget_margin {K : ℕ} (a κ W μ S : ℝ) (w r : Fin K → ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hw : ∀ i, 0 ≤ w i)
    (hW : ∑ i, w i ≤ W) (hr : ∀ i, r i ≤ 1-μ) (hs : a+κ*(W/μ) ≤ S) : a+κ*∑ i, w i/(1-r i) ≤ 1-(1-S) := by
  have h1 : (∑ i, w i/(1-r i)) ≤ W/μ := by
    calc (∑ i, w i/(1-r i)) ≤ ∑ i, w i/μ :=
          Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hw i) hμ (by linarith [hr i])
      _ = (∑ i, w i)/μ := by rw [Finset.sum_div]
      _ ≤ W/μ := div_le_div_of_nonneg_right hW hμ.le
  have := mul_le_mul_of_nonneg_left h1 hκ.le
  linarith

/-- **Tap records.** `N` independent records of the first `T` kernel values with `N(0, v)` noise. If two rules match all
moments below `2K - 1`, telling the two populations apart with both errors at most `1/4` takes
`N ≥ v μ^{4K}/(8 W²) Δ^{-(4K-2)}` records, whatever the depth `T`. -/
theorem tap_record_lower (K : ℕ) (hK : 1 ≤ K) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hb1 : ∀ i, |s₁ i| ≤ 1) (hb2 : ∀ i, |s₂ i| ≤ 1)
    (hp1 : ∀ i, 0 ≤ ω₁ i) (hp2 : ∀ i, 0 ≤ ω₂ i) (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) (W μ c Δ : ℝ) (hW : 0 < W) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hc : 0 ≤ c) (hwin : c+Δ ≤ 1-μ) (N T : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (A : Set (ObservationRecord (N*T)))
    (hA : MeasurableSet A)
    (h0 : (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₁ i*(c+Δ*s₁ i)^j) v).real A ≤ 1/4)
    (h1 : (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₂ i*(c+Δ*s₂ i)^j) v).real Aᶜ ≤ 1/4) :
    (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N := by
  have hvpos : 0 < (v:ℝ) := by positivity
  have htest := p1_test_error_kl_lower_bound _ _ hA h0 h1
  rw [p1_repeated_record_kl N T _ _ v hv] at htest
  have hl1 := p1_matched_kernel_gap_l1 (fun i => W*ω₁ i) s₁ (fun i => W*ω₂ i) s₂ c Δ W (2*K-1) hΔ.le
    (by rw [abs_of_nonneg hc]; linarith) (fun i => mul_nonneg hW.le (hp1 i)) (fun i => mul_nonneg hW.le (hp2 i))
    (by rw [← Finset.mul_sum, hs1, mul_one]) (by rw [← Finset.mul_sum, hs2, mul_one]) hb1 hb2
    (fun j hj => by simp only [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]) T
  set d : ℕ → ℝ := fun m => ∑ i, W*ω₁ i*(c+Δ*s₁ i)^m-∑ i, W*ω₂ i*(c+Δ*s₂ i)^m with hd
  have hG : 2*W*Δ^(2*K-1)*(1/(1-(|c|+Δ))^(2*K-1+1)) ≤ 2*W*Δ^(2*K-1)/μ^(2*K) := by
    rw [abs_of_nonneg hc, show 2*K-1+1 = 2*K by omega, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hμ.le (by linarith) _)
  have hsq : (∑ t ∈ Finset.range T, (d t)^2) ≤ (2*W*Δ^(2*K-1)/μ^(2*K))^2 := by
    calc (∑ t ∈ Finset.range T, (d t)^2) ≤ (∑ t ∈ Finset.range T, |d t|)^2 := by
          rw [show (∑ t ∈ Finset.range T, (d t)^2) = ∑ t ∈ Finset.range T, |d t|^2 from
            Finset.sum_congr rfl fun t _ => (sq_abs _).symm]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hl1.trans hG) 2
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
  rw [le_div_iff₀ (by positivity)] at hle
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hv2 : (v:ℝ) ≤ 2*N*(2*W*Δ^(2*K-1)/μ^(2*K))^2 := by nlinarith [mul_le_mul_of_nonneg_left hsq hN]
  rw [div_div, div_le_iff₀ (by positivity)]
  have e1 : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
  have e2 : (μ^(2*K))^2 = μ^(4*K) := by rw [← pow_mul]; congr 1; omega
  have e3 : 2*N*(2*W*Δ^(2*K-1)/μ^(2*K))^2*μ^(4*K) = N*(8*W^2*Δ^(4*K-2)) := by
    rw [div_pow, mul_pow, mul_pow, e1, e2]; field_simp; ring
  calc (v:ℝ)*μ^(4*K) ≤ 2*N*(2*W*Δ^(2*K-1)/μ^(2*K))^2*μ^(4*K) := mul_le_mul_of_nonneg_right hv2 (by positivity)
    _ = _ := e3

/-- **Proposition 7.2(ii) and Theorem 7.1(ii)-(iii), halting the largest group.** For every `K ≥ 2` there are two rescaled
rules, free of all other quantities, such that for all small spacings the two economies with weights `W ω` and memory
rates `r_c + Δ s` have budgets within `O(Δ^{2K-1})`, post-halt budgets strictly apart with every ceiling between them
met in the second economy and breached in the first, and deciding which economy generated the data with both errors at
most `1/4` takes `n ≥ c Δ^{-(4K-2)}` observations of one passive record of the processes, or `N ≥ c' v Δ^{-(4K-2)}` reset
records or tap records (the records of Theorem 7.5(i)). -/
theorem main_7_2_ii (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ, StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) ∧
      (∀ hne : (Finset.univ : Finset (Fin K)).Nonempty, Finset.univ.sup' hne ω₁ < Finset.univ.sup' hne ω₂) ∧
      ∀ (a κ W μ S rc : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → rc < 1 → a+κ*(W/μ) ≤ S → S < 1 → 0 < σ →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → Δ ≤ rc → rc+Δ ≤ 1-μ →
        let r₁ := fun i => rc+Δ*s₁ i
        let r₂ := fun i => rc+Δ*s₂ i
        let q₁ := fun i => W*ω₁ i/(1-r₁ i)
        let q₂ := fun i => W*ω₂ i/(1-r₂ i)
        ∀ hne : (Finset.univ : Finset (Fin K)).Nonempty,
        |econBudget a κ q₁-econBudget a κ q₂| ≤ 2*κ*W*Δ^(2*K-1)/μ^(2*K) ∧
        econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ < econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ ∧
        (∀ sbar, econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ ≤ sbar →
          sbar < econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ →
          econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ ≤ sbar ∧ ¬ econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ ≤ sbar) ∧
        (∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
          [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (e x : ℤ → Ω → ℝ) (e' x' : ℤ → Ω' → ℝ) (o : ℤ) (n : ℕ),
          PassiveProcess P Finset.univ (fun i => W*ω₁ i) r₁ a κ e x → GaussianShocks P e σ →
          PassiveProcess P' Finset.univ (fun i => W*ω₂ i) r₂ a κ e' x' → GaussianShocks P' e' σ →
          ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → P.real {ω | errorRecord x n o ω ∈ A} ≤ 1/4 →
            P'.real {ω | errorRecord x' n o ω ∉ A} ≤ 1/4 →
            (1-S)^10*μ^(4*K)/(4096*κ^2*W^2)/Δ^(4*K-2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N*T)), MeasurableSet A →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₁ fun i => 1-r₁ i)) v).real A ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₂ fun i => 1-r₂ i)) v).real Aᶜ ≤ 1/4 →
          (v:ℝ)*μ^(4*K)*(1-S)^4/(16*κ^4*W^2)/Δ^(4*K-2) ≤ N) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N*T)), MeasurableSet A →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₁ i*r₁ i^j) v).real A ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₂ i*r₂ i^j) v).real Aᶜ ≤ 1/4 →
          (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N) := by
  obtain ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax, hall⟩ := prop_7_2_ii_halt_everyK_stationary K hK
  refine ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax, ?_⟩
  intro a κ W μ S rc σ ha hκ hW hμ hrc1 hS hS1 hσ
  by_cases hrc : 0 ≤ rc
  swap
  · exact ⟨1, one_pos, fun Δ hΔ _ hΔrc => absurd (hΔ.le.trans hΔrc) hrc⟩
  obtain ⟨δ, hδ, hbody⟩ := hall a κ W μ S rc σ hκ hW hμ hrc hrc1 (by rw [abs_of_nonneg ha]; exact hS) hS1 (by exact_mod_cast hσ)
  refine ⟨δ, hδ, fun Δ hΔ hΔδ hΔrc hwin => ?_⟩
  intro r₁ r₂ q₁ q₂ hne
  have hmem (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : rc+Δ*s i ∈ Icc 0 (1-μ) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hs i)
    constructor <;> nlinarith
  have h1mu : 1-μ < 1 := by linarith
  have hne1 (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : 1-(rc+Δ*s i) ≠ 0 := by
    have := (hmem s hs i).2; intro h; linarith
  obtain ⟨g1, g2, -, g3, g5⟩ := hbody Δ hΔ hΔδ hwin q₁ (fun i => 1-r₁ i) q₂ (fun i => 1-r₂ i) (fun i => by simp [r₁])
    (fun i => by simp [r₂]) (fun i => div_mul_cancel₀ _ (hne1 s₁ hb1 i)) (fun i => div_mul_cancel₀ _ (hne1 s₂ hb2 i)) hne
  have hlt : econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ < econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ := g2
  refine ⟨g1, hlt, fun sbar h1 h2 => ⟨h1, not_le.mpr h2⟩, ?_, g5, fun N T v hv A hA h0 h1 =>
    tap_record_lower K (by omega) s₁ ω₁ s₂ ω₂ hb1 hb2 (fun i => (hp1 i).le) (fun i => (hp2 i).le) hs1 hs2 hmom W μ rc Δ hW
      hμ hΔ hrc hwin N T v hv A hA h0 h1⟩
  intro Ω Ω' _ _ P P' _ _ e x e' x' o n hx he hx' he' A hA h1 h2
  have hWsum (ω : Fin K → ℝ) (h : ∑ i, ω i = 1) : ∑ i, W*ω i ≤ W := by rw [← Finset.mul_sum, h, mul_one]
  exact lower_transport a κ (1-μ) (1-S) _ (fun i => W*ω₁ i) r₁ (fun i => W*ω₂ i) r₂ σ n ha hκ (by linarith) h1mu hσ
    (fun i => (mul_pos hW (hp1 i)).le) (fun i => (mul_pos hW (hp2 i)).le) (hmem s₁ hb1) (hmem s₂ hb2)
    (budget_margin a κ W μ S _ r₁ hκ hμ (fun i => (mul_pos hW (hp1 i)).le) (hWsum ω₁ hs1) (fun i => (hmem s₁ hb1 i).2) hS)
    (budget_margin a κ W μ S _ r₂ hκ hμ (fun i => (mul_pos hW (hp2 i)).le) (hWsum ω₂ hs2) (fun i => (hmem s₂ hb2 i).2) hS)
    (g3 n) P P' hx he hx' he' o A hA h1 h2

/-- **Proposition 7.2(iii) and Theorem 7.1(ii)-(iii), halting all memories below a cutoff.** The pair is the Gauss rule
against the Gauss-Radau rule with endpoint weight `1/K²`. All memory rates lie in `[r_cut - Δ, r_cut + 2Δ]`; the rule
removes nothing in the first economy and at least `κW/K²` of the budget in the second; for small spacings every ceiling
between the two post-restriction budgets is met in the second and breached in the first; and the sample sizes are those
of `main_7_2_ii`. -/
theorem main_7_2_iii (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ), StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧ (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧ (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2*K-1, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j) ∧
      ∀ (a κ W μ S rcut Δ : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rcut → rcut+2*Δ ≤ 1-μ →
        a+κ*(W/μ) ≤ S → S < 1 → 0 < σ →
        let c := rcut+Δ*(1-sG ⟨0, by omega⟩)/2
        let r₁ := fun i => c+Δ*sG i
        let r₂ := fun i => c+Δ*sR i
        let q₁ := fun i => W*ωG i/(1-r₁ i)
        let q₂ := fun i => W*ωR i/(1-r₂ i)
        (∀ i, r₁ i ∈ Icc (rcut-Δ) (rcut+2*Δ)) ∧ (∀ i, r₂ i ∈ Icc (rcut-Δ) (rcut+2*Δ)) ∧
        |econBudget a κ q₁-econBudget a κ q₂| ≤ 2*κ*W*Δ^(2*K-1)/μ^(2*K) ∧
        horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) = 0 ∧ κ*W/(K:ℝ)^2 ≤ horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) ∧
        (2*Δ^(2*K-1) < μ^(2*K)/(K:ℝ)^2 →
          econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) <
            econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) ∧
          ∀ sbar, econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) ≤ sbar →
            sbar < econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) →
            econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) ≤ sbar ∧
            ¬ econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) ≤ sbar) ∧
        (∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
          [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (e x : ℤ → Ω → ℝ) (e' x' : ℤ → Ω' → ℝ) (o : ℤ) (n : ℕ),
          PassiveProcess P Finset.univ (fun i => W*ωG i) r₁ a κ e x → GaussianShocks P e σ →
          PassiveProcess P' Finset.univ (fun i => W*ωR i) r₂ a κ e' x' → GaussianShocks P' e' σ →
          ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → P.real {ω | errorRecord x n o ω ∈ A} ≤ 1/4 →
            P'.real {ω | errorRecord x' n o ω ∉ A} ≤ 1/4 →
            (1-S)^10*μ^(4*K)/(4096*κ^2*W^2)/Δ^(4*K-2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N*T)), MeasurableSet A →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₁ fun i => 1-r₁ i)) v).real A ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₂ fun i => 1-r₂ i)) v).real Aᶜ ≤ 1/4 →
          (v:ℝ)*μ^(4*K)*(1-S)^4/(16*κ^4*W^2)/Δ^(4*K-2) ≤ N) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N*T)), MeasurableSet A →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ωG i*r₁ i^j) v).real A ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ωR i*r₂ i^j) v).real Aᶜ ≤ 1/4 →
          (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N) := by
  obtain ⟨sG, ωG, sR, ωR, hm1, hm2, hR0, hin, -, -, hb1, hb2, hp1, hp2, hs1, hs2, hmom, -, hall⟩ :=
    prop_7_2_iii_horizon_gauss_paper K hK
  refine ⟨sG, ωG, sR, ωR, hm1, hm2, hR0, hin, hb1, hb2, hp1, hp2, hs1, hs2, hmom, ?_⟩
  intro a κ W μ S rcut Δ σ ha hκ hW hμ hΔ hΔr hwin hS hS1 hσ c r₁ r₂ q₁ q₂
  have hg0 := hin ⟨0, by omega⟩
  have hc1 : rcut ≤ c := by
    have : 0 ≤ Δ*(1-sG ⟨0, by omega⟩)/2 := by have := hg0.2; have : 0 ≤ 1-sG ⟨0, by omega⟩ := by linarith
                                              positivity
    simp only [c]; linarith
  have hc2 : c+Δ ≤ 1-μ := by
    have h3 : Δ*(1-sG ⟨0, by omega⟩)/2 ≤ Δ := by nlinarith [hg0.1]
    simp only [c]; linarith
  have hmem (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : c+Δ*s i ∈ Icc 0 (1-μ) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hs i)
    constructor <;> nlinarith
  have hne1 (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : 1-(c+Δ*s i) ≠ 0 := by
    have := (hmem s hs i).2; intro h; linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hall a κ W μ S rcut Δ σ hκ hW hμ hΔ hΔr hwin
    (by rw [abs_of_nonneg ha]; exact hS) hS1 (by exact_mod_cast hσ) q₁ (fun i => 1-r₁ i) q₂ (fun i => 1-r₂ i)
    (fun i => by simp [r₁, c]) (fun i => by simp [r₂, c]) (fun i => div_mul_cancel₀ _ (hne1 sG hb1 i))
    (fun i => div_mul_cancel₀ _ (hne1 sR hb2 i))
  refine ⟨fun i => by simpa using g1 i, fun i => by simpa using g2 i, g3, g4, g5, fun hsmall => ?_, ?_, g8,
    fun N T v hv A hA h0 h1 => tap_record_lower K (by omega) sG ωG sR ωR hb1 hb2 (fun i => (hp1 i).le)
      (fun i => (hp2 i).le) hs1 hs2 hmom W μ c Δ hW hμ hΔ (by linarith) hc2 N T v hv A hA h0 h1⟩
  · exact ⟨(g6 hsmall).1, fun sbar h1 h2 => ⟨h1, not_le.mpr h2⟩⟩
  intro Ω Ω' _ _ P P' _ _ e x e' x' o n hx he hx' he' A hA h1 h2
  have hWsum (ω : Fin K → ℝ) (h : ∑ i, ω i = 1) : ∑ i, W*ω i ≤ W := by rw [← Finset.mul_sum, h, mul_one]
  exact lower_transport a κ (1-μ) (1-S) _ (fun i => W*ωG i) r₁ (fun i => W*ωR i) r₂ σ n ha hκ (by linarith)
    (by linarith) hσ (fun i => (mul_pos hW (hp1 i)).le) (fun i => (mul_pos hW (hp2 i)).le) (hmem sG hb1) (hmem sR hb2)
    (budget_margin a κ W μ S _ r₁ hκ hμ (fun i => (mul_pos hW (hp1 i)).le) (hWsum ωG hs1) (fun i => (hmem sG hb1 i).2) hS)
    (budget_margin a κ W μ S _ r₂ hκ hμ (fun i => (mul_pos hW (hp2 i)).le) (hWsum ωR hs2) (fun i => (hmem sR hb2 i).2) hS)
    (g7 n) P P' hx he hx' he' o A hA h1 h2

end LowerBounds

section Pilot

/-- **Theorem 7.5(ii), one passive record in each regime.** The restriction removes the groups with `p`. The two records
may depend on each other in any way. -/
theorem main_7_5_ii_passive (κ m rbar Wbar β : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hW : 0 ≤ Wbar) (hβ : 0 < β) :
    ∃ A > 0, ∃ B > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, (L:ℝ) ≤ A*(1+Real.log (1/ε)) ∧
      ∀ n₀ n₁ : ℕ, (L:ℝ)+B*L^2/ε^2 ≤ n₀ → (L:ℝ)+B*L^2/ε^2 ≤ n₁ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type v} (s : Finset ι)
        (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (a : ℝ) (σ₀ σ₁ : ℝ≥0) (e₀ x₀ e₁ x₁ : ℤ → Ω → ℝ) (o₀ o₁ : ℤ),
        0 ≤ a → 0 < σ₀ → 0 < σ₁ → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
        a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m →
        PassiveProcess P s w r a κ e₀ x₀ → GaussianShocks P e₀ σ₀ →
        PassiveProcess P (s.filter fun i => ¬ p i) w r a κ e₁ x₁ → GaussianShocks P e₁ σ₁ →
        P.real {ω | ε < |(passiveBudgetFit n₀ L hL a (errorRecord x₀ n₀ o₀ ω)-
          passiveBudgetFit n₁ L hL a (errorRecord x₁ n₁ o₁ ω))-κ*∑ i ∈ s.filter p, w i/(1-r i)|} ≤ 4*β := by
  obtain ⟨A, hA, B, hB, h⟩ := pilot_passive_effect_rate κ m rbar Wbar β hκ hm hr0 hr1 hW hβ
  refine ⟨A, hA, B, hB, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL, hLA, h⟩ := h ε hε hε1
  refine ⟨L, hL, hLA, fun n₀ n₁ h0 h1 Ω _ P _ ι s p _ w r a σ₀ σ₁ e₀ x₀ e₁ x₁ o₀ o₁ ha hσ₀ hσ₁ hw hr hWs hS hx₀ he₀ hx₁
    he₁ => ?_⟩
  have hsub : s.filter (fun i => ¬ p i) ⊆ s := Finset.filter_subset _ _
  have hS1 : a+κ*∑ i ∈ s.filter (fun i => ¬ p i), w i/(1-r i) ≤ 1-m := by
    refine le_trans ?_ hS
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i => w i/(1-r i)) fun i hi _ =>
      div_nonneg (hw i hi) (by linarith [(hr i hi).2])
    have := mul_le_mul_of_nonneg_left this hκ.le
    linarith
  have key := two_records (passive_record_aemeasurable hx₀ n₀ o₀) (passive_record_aemeasurable hx₁ n₁ o₁)
    (passive_record_law hx₀ hσ₀ he₀ ha hκ.le hm hr1 hw hr hS _ response_zero response_step n₀ o₀)
    (passive_record_law hx₁ hσ₁ he₁ ha hκ.le hm hr1 (fun i hi => hw i (hsub hi)) (fun i hi => hr i (hsub hi)) hS1 _
      response_zero response_step n₁ o₁) _ (4*β)
    (fun Q _ q0 q1 => h n₀ n₁ h0 h1 s p w r a σ₀ σ₁ ha (by exact_mod_cast hσ₀) (by exact_mod_cast hσ₁) hw hr hWs hS _ _
      response_zero response_zero response_step response_step Q q0 q1)
  exact key

/-- **Theorem 7.5(iii), composition across the cut, from one passive record in each regime.** -/
theorem main_7_5_iii_passive {KR KB : ℕ} (hKR : 1 ≤ KR) (hKB : 1 ≤ KB) (CR : PronyClass KR) (CB : PronyClass KB)
    (κ m rbar Wbar β ε : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β)
    (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ ΔR ΔB : ℝ, 0 < ΔR → ΔR ≤ 1 → 0 < ΔB → ΔB ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2*KR ≤ L ∧ 2*KB ≤ L ∧ (L:ℝ) ≤ A*(1+Real.log (1/ΔR)+Real.log (1/ΔB)) ∧
      ∀ n₀ n₁ : ℕ, (L:ℝ)+B*L*max (1/ΔR^(4*KR-2)) (1/ΔB^(4*KB-2)) ≤ n₀ →
        (L:ℝ)+B*L*max (1/ΔR^(4*KR-2)) (1/ΔB^(4*KB-2)) ≤ n₁ →
      ∀ rcR rcB : ℝ, |rcR| < 1 → ΔR ≤ 1-|rcR| → |rcB| < 1 → ΔB ≤ 1-|rcB| →
      ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
      ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
      ∀ (a : ℝ) (σ₀ σ₁ : ℝ≥0), 0 ≤ a → 0 < σ₀ → 0 < σ₁ →
        (∀ i, rcR+ΔR*sR i ∈ Icc 0 rbar) → (∀ i, rcB+ΔB*sB i ∈ Icc 0 rbar) → ∑ i, ωR i+∑ i, ωB i ≤ Wbar →
        a+κ*(∑ i, ωR i/(1-(rcR+ΔR*sR i))+∑ i, ωB i/(1-(rcB+ΔB*sB i))) ≤ 1-m →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (e₀ x₀ e₁ x₁ : ℤ → Ω → ℝ) (o₀ o₁ : ℤ),
        PassiveProcess P Finset.univ (Paper1Revision48.cutWeights ωR ωB)
          (Paper1Revision48.cutMemories rcR ΔR sR rcB ΔB sB) a κ e₀ x₀ → GaussianShocks P e₀ σ₀ →
        PassiveProcess P (Finset.univ.filter fun i => ¬ Paper1Revision48.removedSide i)
          (Paper1Revision48.cutWeights ωR ωB) (Paper1Revision48.cutMemories rcR ΔR sR rcB ΔB sB) a κ e₁ x₁ →
        GaussianShocks P e₁ σ₁ →
        P.real {ω | ¬ (PronyRecovers KR rcR ΔR
            (fun j => passiveTapSeq n₀ L hL a κ (errorRecord x₀ n₀ o₀ ω) j-
              passiveTapSeq n₁ L hL a κ (errorRecord x₁ n₁ o₁ ω) j) sR ωR ε ∧
          PronyRecovers KB rcB ΔB (passiveTapSeq n₁ L hL a κ (errorRecord x₁ n₁ o₁ ω)) sB ωB ε)} ≤ 4*β := by
  obtain ⟨A, hA, B, hB, h⟩ := Paper1Revision48.thm_7_5_iii_general_passive hKR hKB CR CB κ m rbar Wbar β ε hκ hm hr0 hr1
    hW hβ hε
  refine ⟨A, hA, B, hB, fun ΔR ΔB hR hR1 hB' hB1 => ?_⟩
  obtain ⟨L, hL, h2R, h2B, hLA, h⟩ := h ΔR ΔB hR hR1 hB' hB1
  refine ⟨L, hL, h2R, h2B, hLA, ?_⟩
  intro n₀ n₁ h0 h1 rcR rcB c1 c2 c3 c4 sR hsR ωR hωR sB hsB ωB hωB a σ₀ σ₁ ha hσ₀ hσ₁ hrR hrB hWs hS Ω _ P _ e₀ x₀ e₁ x₁
    o₀ o₁ hx₀ he₀ hx₁ he₁
  have hw (i) (_ : i ∈ (Finset.univ : Finset (Fin KR ⊕ Fin KB))) : 0 ≤ Paper1Revision48.cutWeights ωR ωB i := by
    rcases i with i | i
    · exact CR.ωmin_pos.le.trans (hωR i).1
    · exact CB.ωmin_pos.le.trans (hωB i).1
  have hr (i) (_ : i ∈ (Finset.univ : Finset (Fin KR ⊕ Fin KB))) :
      Paper1Revision48.cutMemories rcR ΔR sR rcB ΔB sB i ∈ Icc 0 rbar := by
    rcases i with i | i
    · exact hrR i
    · exact hrB i
  have hS0 : a+κ*∑ i, Paper1Revision48.cutWeights ωR ωB i/(1-Paper1Revision48.cutMemories rcR ΔR sR rcB ΔB sB i) ≤
      1-m := by rw [Fintype.sum_sum_type]; exact hS
  have hsub : (Finset.univ.filter fun i : Fin KR ⊕ Fin KB => ¬ Paper1Revision48.removedSide i) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have hS1 : a+κ*∑ i ∈ Finset.univ.filter (fun i : Fin KR ⊕ Fin KB => ¬ Paper1Revision48.removedSide i),
      Paper1Revision48.cutWeights ωR ωB i/(1-Paper1Revision48.cutMemories rcR ΔR sR rcB ΔB sB i) ≤ 1-m := by
    refine le_trans ?_ hS0
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => Paper1Revision48.cutWeights ωR ωB i/(1-Paper1Revision48.cutMemories rcR ΔR sR rcB ΔB sB i))
      fun i hi _ => div_nonneg (hw i hi) (by linarith [(hr i hi).2])
    have := mul_le_mul_of_nonneg_left this hκ.le
    linarith
  exact two_records (passive_record_aemeasurable hx₀ n₀ o₀) (passive_record_aemeasurable hx₁ n₁ o₁)
    (passive_record_law hx₀ hσ₀ he₀ ha hκ.le hm hr1 hw hr hS0 _ response_zero response_step n₀ o₀)
    (passive_record_law hx₁ hσ₁ he₁ ha hκ.le hm hr1 (fun i hi => hw i (hsub hi)) (fun i hi => hr i (hsub hi)) hS1 _
      response_zero response_step n₁ o₁) _ (4*β)
    (fun Q _ q0 q1 => h n₀ n₁ h0 h1 rcR rcB c1 c2 c3 c4 sR hsR ωR hωR sB hsB ωB hωB a σ₀ σ₁ ha (by exact_mod_cast hσ₀)
      (by exact_mod_cast hσ₁) hrR hrB hWs hS _ _ response_zero response_zero response_step response_step Q q0 q1)

/-- **Theorem 7.5(iv), the removed groups' effective moments.** Two stationary equilibrium processes, before (root `D`,
all groups) and during the pilot (root `D'`, the groups without `p`), on one probability space. -/
theorem main_7_5_iv_moment (a t c b μ f U m β : ℝ) (q : ℝ≥0) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hU : 0 ≤ U) (hm : 0 < m) (hq : 0 < q) (hβ : 0 < β)
    (hβ1 : β < 1) (j : ℕ) :
    0 < Real.log (f/b)/Real.log (1/b) ∧
    ∃ C' > 0, ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type v} (s : Finset ι)
        (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (D D' : ℝ) (ξ H x ξ' H' x' : ℤ → Ω → ℝ)
        (u u' : ι → ℤ → Ω → ℝ) (o o' : ℤ),
      D ∈ Icc f 1 → D' ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      D-1+dealerImpact a t c D*finiteStieltjes s w r D = 0 →
      D'-1+dealerImpact a t c D'*finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0 →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      a/D'+(dealerImpact a t c D'/D')*finiteStieltjes (s.filter fun i => ¬ p i) (effectiveMass w r D' a) r 1 ≤ 1-m →
      StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      StationaryPath P (s.filter fun i => ¬ p i) w r a (dealerImpact a t c D') D' ξ' H' x' u' → GaussianShocks P ξ' q →
      P.real {ω | ¬ |removedMomentEstimate a t c f n (fitOrder b n) j (fitOrder b n-j) (errorRecord x n o ω)
            (errorRecord x' n o' ω)-∑ i ∈ s.filter p, w i*r i^j*((D-a)/(D-r i))| ≤
          C'*(Real.log n*Real.sqrt (Real.log n))*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b)/2))} ≤ 2*β := by
  obtain ⟨hγ, C', hC', hev⟩ := thm_7_5_iv_power_rate.{v} a t c b μ f U m β ha ht hc hb hf1 hf hfμ hμ hU hm hβ hβ1 j
  refine ⟨hγ, C', hC', hev.mono fun n hn => ?_⟩
  intro Ω _ P _ ι s p _ w r D D' ξ H x ξ' H' x' u u' o o' hD hD' hUw hw hr hroot hroot' hbud hbud' hp hξ hp' hξ'
  have hb1 : b < 1 := by linarith
  have hsub : s.filter (fun i => ¬ p i) ⊆ s := Finset.filter_subset _ _
  have hUw' : (∑ i ∈ s.filter (fun i => ¬ p i), w i) ≤ U :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hw i hi).trans hUw
  have hk (z : ℝ) (hz : z ∈ Icc f 1) : 0 < dealerImpact a t c z/z := by
    have hz0 : 0 < z := by linarith [hz.1]
    exact div_pos (mul_pos hz0 (div_pos hc (ht.trans_le (dealer_den_band a t f z ha ht hf hz).1))) hz0
  have hqr : (0:ℝ) < q := hq
  have l0 := (errorRecord_law (Y := ℝ) ha ht hc hb.le hb1 hμ hf hfμ hU hm hD hUw hw hr hroot hbud hp hq hξ n o).1
  have l1 := (errorRecord_law (Y := ℝ) ha ht hc hb.le hb1 hμ hf hfμ hU hm hD' hUw' (fun i hi => hw i (hsub hi))
    (fun i hi => hr i (hsub hi)) hroot' hbud' hp' hq hξ' n o').1
  exact two_records (errorRecord_aemeasurable hp n o) (errorRecord_aemeasurable hp' n o') l0 l1 _ (2*β)
    (fun Q _ q0 q1 => hn s p w r D D' ((dealerImpact a t c D/D)^2*q) ((dealerImpact a t c D'/D')^2*q) _ _
      (mul_pos (pow_pos (hk D hD) 2) hqr) (mul_pos (pow_pos (hk D' hD') 2) hqr) hD hD' hUw hw hr hroot hroot'
      (Paper1Revision38.causalInverse_zero _) (causalInverse_step _) (Paper1Revision38.causalInverse_zero _)
      (causalInverse_step _) hbud hbud' Q q0 q1)

end Pilot

end Paper1Revision86
