import PublicationRevision95d15

/-!
# Paper 1, Revision 95D, part 19: the kinks of Proposition S20.1(iii),(iv) at a reference price law

Part 15 takes the signal variance `V(r)` and the expected turnover `T(r)` as twice continuously differentiable functions
near the threshold. Here they are the moments of a reference law (`sigV`, `T = √(2 D/π)` with `D = sigD`), and the
smoothness is proved: both moments are real parts of functions analytic in the open unit disk.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open CurrentMM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : ℤ → E} {γ : ℕ → ℝ} {Γ ρ f : ℝ}

/-- The expected absolute daily change of a centered Gaussian signal per unit of scale, `√(2 D/π)`. -/
noncomputable def sigT (X : ℤ → E) (r : ℝ) : ℝ := Real.sqrt (2*sigD X r 1/Real.pi)

/-- **The moments of a reference law are smooth in the memory rate.** At every `r ∈ (0,1)` the signal variance is
positive and `V`, `D_n` are twice continuously differentiable; so is the expected turnover where `D > 0`. -/
theorem reference_smooth (h : ReferenceLaw X γ Γ ρ f) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < sigV X r ∧ ContDiffAt ℝ 2 (sigV X) r ∧ (∀ n, ContDiffAt ℝ 2 (fun r => sigD X r n) r) ∧
      (0 < sigT X r → 0 < sigD X r 1 ∧ ContDiffAt ℝ 2 (sigT X) r) := by
  obtain ⟨s, hs, hρs⟩ := h.radius
  have hmem : (r:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hsub : Metric.ball (0:ℂ) 1 ⊆ Metric.ball 0 s := Metric.ball_subset_ball hs.le
  have hne : ∀ z ∈ Metric.ball (0:ℂ) 1, 1+z ≠ 0 := fun z hz h0 => by
    rw [mem_ball_zero_iff] at hz
    have : z = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hz; exact lt_irrefl _ hz
  have hsm {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {g : ℝ → ℝ}
      (hg : ∀ t : ℝ, 0 ≤ t → t < 1 → (g t : ℂ) = F t) : ContDiffAt ℝ 2 g r := by
    have h1 : AnalyticAt ℂ F (r:ℂ) := hF.analyticAt (Metric.isOpen_ball.mem_nhds hmem)
    refine (h1.re_ofReal.contDiffAt (n := 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [← hg t ht.1.le ht.2, Complex.ofReal_re]
  have hV : ContDiffAt ℝ 2 (sigV X) r := hsm (F := fun z => (1-z)*specGen γ z/(1+z))
    (((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1-z) _).mul
      ((specGen_differentiableOn h (by linarith) hρs).mono hsub)).div (by fun_prop) hne)
    fun t h0 h1 => (signal_moments h h0 h1 0).1
  have hD (n : ℕ) : ContDiffAt ℝ 2 (fun r => sigD X r n) r := hsm (F := fun z => (1-z)^2*adjGen γ n z/(1+z))
    (((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => (1-z)^2) _).mul
      ((adjGen_differentiableOn h n (by linarith) hρs).mono hsub)).div (by fun_prop) hne)
    fun t h0 h1 => (signal_moments h h0 h1 n).2
  have hpos : 0 < sigV X r := by
    have h3 := specGen_re h r (by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2.le)
    have h4 : sigV X r = (1-r)*(specGen γ r).re/(1+r) := by
      have h5 := congrArg Complex.re (signal_moments h hr.1.le hr.2 1).1
      rw [Complex.ofReal_re] at h5
      rw [h5, show (1-(r:ℂ))*specGen γ r/(1+r) = (((1-r)/(1+r) : ℝ):ℂ)*specGen γ r by push_cast; ring,
        Complex.re_ofReal_mul]; ring
    rw [h4]; have h6 := h.pos.trans_le h3; have h7 : 0 < 1-r := by linarith [hr.2]
    have h8 := hr.1
    positivity
  refine ⟨hpos, hV, hD, fun hT => ?_⟩
  have h1 : 0 < 2*sigD X r 1/Real.pi := Real.sqrt_pos.mp hT
  have h2 : 0 < sigD X r 1 := by
    by_contra hcon
    have h3 : 2*sigD X r 1/Real.pi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le
    linarith
  exact ⟨h2, ((contDiffAt_const.mul (hD 1)).div_const _).sqrt h1.ne'⟩

/-- **Proposition S20.1(iii) at a reference law.** `V` and `T` are the moments of the reference law. A transversal zero
of `β V - τ T` at an interior memory is the only hypothesis on them; the conclusion is that of `supp_S20_1_iii`. -/
theorem supp_S20_1_iii_reference (h : ReferenceLaw X γ Γ ρ f) (K : ℕ) (hK : 2 ≤ K) (a κ W s r1 re : ℝ) (hκ : 0 < κ)
    (hW : 0 < W) (hre : re ∈ Ioo 0 r1) (hr1 : r1 < 1) (hs : |a|+|κ| * (W/(1-r1)) ≤ s) (hs1 : s < 1) (β b τ : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (hτ : 0 < τ) (hzero : β*sigV X re-τ*sigT X re = 0)
    (htrans : deriv (fun r => β*sigV X r-τ*sigT X r) re ≠ 0) :
    let g := fun r => incidence (β/b) (max (β*sigV X r-τ*sigT X r) 0/(b*sigV X r)) r
    (∃ mr ml, mr ≠ ml ∧ HasDerivWithinAt g mr (Ici re) re ∧ HasDerivWithinAt g ml (Iic re) re) ∧
      ∃ σ : ℝ, ∃ cgap > 0, ∃ cstar > 0, ∃ d0 > 0, ∀ d, 0 < d → d ≤ d0 → ∃ w r w' r' : Fin K → ℝ,
        KinkPair re σ W d w r w' r' ∧ (∀ i, 0 < β*sigV X (r i)-τ*sigT X (r i)) ∧
        (∃ i0, β*sigV X (r' i0)-τ*sigT X (r' i0) < 0 ∧
          ∀ i, i ≠ i0 → 0 < β*sigV X (r' i)-τ*sigT X (r' i)) ∧
        cgap*d ≤ |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ∧
        |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ≤ 4*cgap*d ∧
        ∀ (N T' : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ Ev : Set (ObservationRecord (N*T')), MeasurableSet Ev →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w r)) v).real Ev ≤ 1/4 →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w' r')) v).real Evᶜ ≤ 1/4 →
          cstar*v/d^(4*K-2) ≤ N := by
  obtain ⟨hV0, hV, -, hT⟩ := reference_smooth h ⟨hre.1, hre.2.trans hr1⟩
  have hT0 : 0 < sigT X re := by
    have h1 : 0 < β*sigV X re := mul_pos hβ hV0
    exact (pos_iff_pos_of_mul_pos (by linarith : 0 < τ*sigT X re)).mp hτ
  exact supp_S20_1_iii K hK a κ W s r1 re hκ hW hre hr1 hs hs1 β b τ hβ hb (sigV X) (sigT X) hV (hT hT0).2 hV0 hzero
    htrans

/-- **Proposition S20.1(iv) at a reference law.** `u` is the scale that the desk chooses without the cap, under any tax
`τ ≥ 0` and charge `ν ≥ 0`, at the moments of the reference law. The unconstrained turnover `u T` crosses the cap
`c > 0` transversally at an interior memory; the conclusion is that of `supp_S20_1_iv`. -/
theorem supp_S20_1_iv_reference (h : ReferenceLaw X γ Γ ρ f) (K : ℕ) (hK : 2 ≤ K) (a κ W s r1 re : ℝ) (hκ : 0 < κ)
    (hW : 0 < W) (hre : re ∈ Ioo 0 r1) (hr1 : r1 < 1) (hs : |a|+|κ| * (W/(1-r1)) ≤ s) (hs1 : s < 1) (β b τ ν c : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (hν : 0 ≤ ν) (hc : 0 < c) (u : ℝ → ℝ)
    (hu : u = fun r => max (β*sigV X r-τ*sigT X r) 0/(b*sigV X r+ν*sigD X r 1)) (hcross : u re*sigT X re = c)
    (htrans : deriv (fun r => u r*sigT X r) re ≠ 0) :
    let g := fun r => incidence (β/b) (min (c/sigT X r) (u r)) r
    (∃ mr ml, mr ≠ ml ∧ HasDerivWithinAt g mr (Ici re) re ∧ HasDerivWithinAt g ml (Iic re) re) ∧
      ∃ σ : ℝ, ∃ cgap > 0, ∃ cstar > 0, ∃ d0 > 0, ∀ d, 0 < d → d ≤ d0 → ∃ w r w' r' : Fin K → ℝ,
        KinkPair re σ W d w r w' r' ∧ (∀ i, u (r i)*sigT X (r i) < c) ∧
        (∃ i0, c < u (r' i0)*sigT X (r' i0) ∧ ∀ i, i ≠ i0 → u (r' i)*sigT X (r' i) < c) ∧
        cgap*d ≤ |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ∧
        |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ≤ 4*cgap*d ∧
        ∀ (N T' : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ Ev : Set (ObservationRecord (N*T')), MeasurableSet Ev →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w r)) v).real Ev ≤ 1/4 →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w' r')) v).real Evᶜ ≤ 1/4 →
          cstar*v/d^(4*K-2) ≤ N := by
  obtain ⟨hV0, hV, hD, hT⟩ := reference_smooth h ⟨hre.1, hre.2.trans hr1⟩
  have hTn : 0 ≤ sigT X re := Real.sqrt_nonneg _
  have hT0 : 0 < sigT X re := lt_of_le_of_ne hTn fun h0 => by rw [← h0, mul_zero] at hcross; linarith
  have hTs := (hT hT0).2
  have hm : 0 < β*sigV X re-τ*sigT X re := by
    by_contra hcon
    have h1 : u re = 0 := by rw [hu]; dsimp only; rw [max_eq_right (not_lt.mp hcon), zero_div]
    rw [h1, zero_mul] at hcross; linarith
  have hms : ContDiffAt ℝ 2 (fun r => β*sigV X r-τ*sigT X r) re :=
    (contDiffAt_const.mul hV).sub (contDiffAt_const.mul hTs)
  have hden : b*sigV X re+ν*sigD X re 1 ≠ 0 := by
    have h1 : 0 < b*sigV X re := mul_pos hb hV0
    have h2 : 0 ≤ ν*sigD X re 1 := mul_nonneg hν (sq_nonneg _)
    linarith
  have hus : ContDiffAt ℝ 2 u re := by
    refine ((hms.div ((contDiffAt_const.mul hV).add (contDiffAt_const.mul (hD 1))) hden)).congr_of_eventuallyEq ?_
    filter_upwards [hms.continuousAt.eventually (lt_mem_nhds hm)] with r hr
    rw [hu]; dsimp only; rw [max_eq_left hr.le]; rfl
  exact supp_S20_1_iv K hK a κ W s r1 re hκ hW hre hr1 hs hs1 (β/b) c (div_pos hβ hb) u (sigT X) hus hTs hT0 hcross
    htrans

end Paper1Revision95D
