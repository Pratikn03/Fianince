import PublicationRevision42a
import PublicationRevision52b
import PublicationRevision62
import PublicationRevision69

/-!
# Paper 1, Revision 95D, part 10: Theorem S10.1, Proposition S10.2 and Corollary S10.3

The class `𝓜(r̄, W̄)` is the set of positive measures on `[0, r̄]` of mass at most `W̄`; the experiment is `tapLaw`: `N`
independent records of the first `L` taps with `N(0, σ²)` noise. Counts are extended natural numbers, infinite when no
number of experiments suffices. `zq β` is the normal quantile `z_{1-β}`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open CurrentMM Paper1Revision52 Paper1Revision69
open Paper1Revision42 (Phi zq Phi_zq Phi_neg Phi_strictMono zq_pos zq_antitone)

/-! ### Gaussian facts -/

section Gauss

theorem gaussian_Iic (m c : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).real (Iic c) = Phi ((c-m)/Real.sqrt v) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'
  have h1 : gaussianReal m v = (gaussianReal 0 1).map fun x => Real.sqrt v*x+m := by
    have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
    have h3 : (gaussianReal 0 1).map (fun x => Real.sqrt v*x+m) =
        ((gaussianReal 0 1).map (Real.sqrt v * ·)).map (· + m) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [h3, h2, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hv'.le]
  rw [h1, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  unfold Phi
  rw [cdf_eq_real]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hs]; constructor <;> intro h <;> linarith

/-- A centered Gaussian variable is within `b` of zero with probability at least `1 - α` when `z_{1-α/2} s ≤ b`. -/
theorem gaussian_cover (v : ℝ≥0) (b α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hb0 : 0 ≤ b)
    (hb : zq (α/2)*Real.sqrt v ≤ b) : 1-α ≤ (gaussianReal 0 v).real {x | |x| ≤ b} := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ (measurableSet_le (by fun_prop) (by fun_prop))]
    simp [hb0]; linarith
  · have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
    have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'
    have h1 := gaussian_Iic 0 b v hv
    have h2 : (gaussianReal 0 v).real (Iio (-b)) ≤ Phi ((-b-0)/Real.sqrt v) := by
      rw [← gaussian_Iic 0 (-b) v hv]; exact measureReal_mono Iio_subset_Iic_self
    have h3 : {x : ℝ | |x| ≤ b} = Iic b \ Iio (-b) := by
      ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt, abs_le]; exact and_comm
    rw [h3, measureReal_sdiff (by intro x hx; simp only [mem_Iio, mem_Iic] at *; linarith) measurableSet_Iio, h1]
    have h4 : zq (α/2) ≤ b/Real.sqrt v := by rwa [le_div_iff₀ hs]
    have h5 : Phi (zq (α/2)) ≤ Phi (b/Real.sqrt v) := Phi_strictMono.monotone h4
    rw [Phi_zq (by linarith) (by linarith)] at h5
    have h6 : Phi ((-b-0)/Real.sqrt v) = 1-Phi (b/Real.sqrt v) := by
      rw [← Phi_neg]; congr 1; ring
    rw [h6] at h2
    rw [sub_zero]; linarith

/-- **Separation of two Gaussian records.** If an event has probability at least `1 - α` under one mean and at most `α`
under another, `α < 1/2`, the means are at least `2 z_{1-α} σ` apart. -/
theorem gaussian_event_separation (v : ℝ≥0) (hv : v ≠ 0) (n : ℕ) (m0 m1 : Fin n → ℝ) (α : ℝ) (hα0 : 0 < α)
    (hα : α < 1/2) (E : Set (ObservationRecord n)) (hE : MeasurableSet E)
    (h0 : 1-α ≤ (gaussianRecordLaw n m0 v).real E) (h1 : (gaussianRecordLaw n m1 v).real E ≤ α) :
    (2*zq α)^2*v ≤ ∑ i, (m1 i-m0 i)^2 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  set D := ∑ i, (m1 i-m0 i)^2
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hD0.eq_or_lt with hD | hD
  · exfalso
    have : m1 = m0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (m1 i-m0 i)).mp hD.symm i (Finset.mem_univ i)
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      linarith
    rw [this] at h1; linarith
  set P0 := gaussianRecordLaw n m0 v
  set P1 := gaussianRecordLaw n m1 v
  set d : Fin n → ℝ := fun i => m1 i-m0 i
  set c := ∑ i, (m1 i-m0 i)*((m0 i+m1 i)/2)
  set S := recordLinear n d
  have hS : Measurable S := measurable_recordLinear n d
  set A : Set (ObservationRecord n) := {x | S x ≤ c}
  have hA : MeasurableSet A := measurableSet_le hS measurable_const
  set R := recordLR n m0 m1 v
  have hR : Measurable R := p1_recordLR_measurable n m0 m1 v
  have hR0 (x : ObservationRecord n) : 0 ≤ R x := p1_recordLR_nonneg n m0 m1 v x
  have hdens : P1 = P0.withDensity fun x => ENNReal.ofReal (R x) := recordLR_is_likelihood_ratio v hv n m0 m1
  have hRint : Integrable R P0 := by
    refine ⟨hR.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hR0)]
    have : ∫⁻ x, ENNReal.ofReal (R x) ∂P0 = P1 univ := by rw [hdens, withDensity_apply _ MeasurableSet.univ]; simp
    rw [this]; exact measure_lt_top _ _
  have hP1 (B : Set (ObservationRecord n)) (hB : MeasurableSet B) : P1.real B = ∫ x in B, R x ∂P0 := by
    rw [measureReal_def, hdens, withDensity_apply _ hB, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hR0)
      hR.aestronglyMeasurable]
  have hmem (x : ObservationRecord n) : x ∈ A ↔ R x ≤ 1 := by
    simp only [A, mem_ofPred_eq, R]
    rw [recordLR_eq_exp, Real.exp_le_one_iff, div_le_iff₀ hv', zero_mul, sub_nonpos]
  have hdiff (B : Set (ObservationRecord n)) (hB : MeasurableSet B) : P0.real B-P1.real B = ∫ x in B, (1-R x) ∂P0 := by
    rw [hP1 B hB, integral_sub (integrable_const _).integrableOn hRint.integrableOn]; simp
  have hg : Integrable (fun x => 1-R x) P0 := (integrable_const _).sub hRint
  have hle : P0.real E-P1.real E ≤ P0.real A-P1.real A := by
    rw [hdiff E hE, hdiff A hA, ← integral_indicator hE, ← integral_indicator hA]
    refine integral_mono (hg.indicator hE) (hg.indicator hA) fun x => ?_
    by_cases hx : x ∈ A
    · have h2 := (hmem x).mp hx
      rw [indicator_of_mem hx]
      by_cases hx' : x ∈ E
      · rw [indicator_of_mem hx']
      · rw [indicator_of_notMem hx']; linarith
    · have h2 : 1 < R x := not_le.mp fun h => hx ((hmem x).mpr h)
      rw [indicator_of_notMem hx]
      by_cases hx' : x ∈ E
      · rw [indicator_of_mem hx']; linarith
      · rw [indicator_of_notMem hx']
  have hvD : Real.toNNReal (v*∑ i, d i^2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact mul_pos hv' hD
  have hcoe : ((Real.toNNReal (v*∑ i, d i^2) : ℝ≥0) : ℝ) = v*D := Real.coe_toNNReal _ (mul_nonneg hv'.le hD0)
  have hprob (m : Fin n → ℝ) : (gaussianRecordLaw n m v).real A = Phi ((c-∑ i, d i*m i)/Real.sqrt (v*D)) := by
    have h2 : (gaussianRecordLaw n m v).real A = ((gaussianRecordLaw n m v).map S).real (Iic c) := by
      rw [map_measureReal_apply hS measurableSet_Iic]; rfl
    rw [h2, map_recordLinear, gaussian_Iic _ _ _ hvD, hcoe]
  have hsq : Real.sqrt (v*D) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hv' hD)).ne'
  have hss : Real.sqrt (v*D)^2 = v*D := Real.sq_sqrt (mul_nonneg hv'.le hD0)
  have hc0 : c-∑ i, d i*m0 i = D/2 := by
    simp only [c, D, d]; rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc1 : c-∑ i, d i*m1 i = -(D/2) := by
    simp only [c, D, d]; rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e0 := hprob m0
  have e1 := hprob m1
  rw [hc0] at e0
  rw [hc1, neg_div, Phi_neg] at e1
  change P0.real A = _ at e0
  change P1.real A = _ at e1
  have h3 : Phi (zq α) ≤ Phi (D/2/Real.sqrt (v*D)) := by
    rw [Phi_zq hα0 (by linarith)]; linarith
  have h4 : zq α ≤ D/2/Real.sqrt (v*D) := Phi_strictMono.le_iff_le.mp h3
  have h5 := pow_le_pow_left₀ (zq_pos hα0 hα).le h4 2
  rw [div_pow, hss] at h5
  have h6 : (D/2)^2/(v*D) = D/(4*v) := by have := hD.ne'; field_simp; ring
  rw [h6, le_div_iff₀ (by positivity)] at h5
  linarith

end Gauss

/-! ### Definitions -/

section Questions

variable {rbar : ℝ}

/-- The answer `F_g(M) = ∫ g dM`. -/
noncomputable def answer (g : C(Icc (0:ℝ) rbar, ℝ)) (M : Measure (Icc (0:ℝ) rbar)) : ℝ := ∫ r, g r ∂M

/-- The tap `k_t = ∫ r^t dM`. -/
noncomputable def tapOf (M : Measure (Icc (0:ℝ) rbar)) (t : ℕ) : ℝ := ∫ r, (r:ℝ)^t ∂M

/-- The class `𝓜(r̄, W̄)`. -/
def InClass (W : ℝ) (M : Measure (Icc (0:ℝ) rbar)) : Prop := M univ ≤ ENNReal.ofReal W

/-- `∑_{t < L} (k_t(M₁) - k_t(M₀))²`. -/
noncomputable def tapGap (L : ℕ) (M0 M1 : Measure (Icc (0:ℝ) rbar)) : ℝ := ∑ t : Fin L, (tapOf M1 t-tapOf M0 t)^2

/-- The modulus `ω_L(δ)`: the largest answer gap between two populations whose first `L` taps differ by at most `δ`. -/
noncomputable def modulus (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (L : ℕ) (δ : ℝ) : ℝ :=
  sSup {v | ∃ M0 M1 : Measure (Icc (0:ℝ) rbar), InClass W M0 ∧ InClass W M1 ∧ tapGap L M0 M1 ≤ δ^2 ∧
    v = answer g M1-answer g M0}

/-- `N` experiments of depth `L` certify `F_g` within `ε` at level `1 - α`: some interval `est ± ε` computed from the
data covers `F_g(M)` with probability at least `1 - α` for every `M` of the class. -/
def CertifiesAnswer (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (σ2 : ℝ≥0) (α : ℝ) (L : ℕ) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ est : ObservationRecord (N*L) → ℝ, Measurable est ∧ ∀ M : Measure (Icc (0:ℝ) rbar), InClass W M →
    1-α ≤ (tapLaw N L (tapOf M) σ2).real {x | |est x-answer g M| ≤ ε}

/-- `N_cert(ε; F_g)`, infinite when no number of experiments certifies. -/
noncomputable def certNumber (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (σ2 : ℝ≥0) (α : ℝ) (L : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ N ∈ {N : ℕ | CertifiesAnswer W g σ2 α L ε N}, (N:ℕ∞)

/-- The condition `ω_L(s/√N) ≤ 2 ε`, written without dividing by `N`: it says that answers of two populations with
`N ∑ (k_t - k'_t)² ≤ s²` differ by at most `2 ε`. At `N = 0` there is no constraint, the reading `s/√0 = ∞`. -/
def ModulusAtMost (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (L : ℕ) (s ε : ℝ) (N : ℕ) : Prop :=
  ∀ M0 M1 : Measure (Icc (0:ℝ) rbar), InClass W M0 → InClass W M1 → N*tapGap L M0 M1 ≤ s^2 →
    answer g M1-answer g M0 ≤ 2*ε

/-- `N_ω(ε) = min {N : ω_L(s/√N) ≤ 2 ε}`. -/
noncomputable def modulusNumber (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (L : ℕ) (s ε : ℝ) : ℕ∞ :=
  ⨅ N ∈ {N : ℕ | ModulusAtMost W g L s ε N}, (N:ℕ∞)

variable {W : ℝ} {g : C(Icc (0:ℝ) rbar, ℝ)}

theorem InClass.finite {M : Measure (Icc (0:ℝ) rbar)} (h : InClass W M) : IsFiniteMeasure M :=
  ⟨h.trans_lt ENNReal.ofReal_lt_top⟩

theorem modulus_greatest (hr : 0 ≤ rbar) (hW : 0 ≤ W) (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest {v | ∃ M0 M1 : Measure (Icc (0:ℝ) rbar), InClass W M0 ∧ InClass W M1 ∧ tapGap L M0 M1 ≤ δ^2 ∧
      v = answer g M1-answer g M0} (modulus W g L δ) ∧
    modulus W g L δ = ⨅ c : EuclideanSpace ℝ (Fin L),
      δ*Real.sqrt (∑ t, c t^2)+W*posRange (g-comb (fun t : Fin L => power rbar t) c) := by
  have h := thm_questions_iv_inf hr L hW hδ g
  have e : {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
          ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ^ 2 ≤ δ ^ 2) ∧
        v = ∫ r, g r ∂M1 - ∫ r, g r ∂M0} = {v | ∃ M0 M1 : Measure (Icc (0:ℝ) rbar), InClass W M0 ∧ InClass W M1 ∧
          tapGap L M0 M1 ≤ δ^2 ∧ v = answer g M1-answer g M0} := by
    ext v; constructor
    · rintro ⟨M0, M1, ⟨h0, h1, h2⟩, h3⟩; exact ⟨M0, M1, h0, h1, h2, h3⟩
    · rintro ⟨M0, M1, h0, h1, h2, h3⟩; exact ⟨M0, M1, ⟨h0, h1, h2⟩, h3⟩
  rw [e] at h
  have h' : modulus W g L δ = _ := h.csSup_eq
  rw [h']; exact ⟨h, rfl⟩

/-- `ModulusAtMost` is the printed inequality `ω_L(s/√N) ≤ 2 ε` for `N ≥ 1`. -/
theorem modulusAtMost_iff (hr : 0 ≤ rbar) (hW : 0 ≤ W) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (ε : ℝ) {N : ℕ} (hN : 0 < N) :
    ModulusAtMost W g L s ε N ↔ modulus W g L (s/Real.sqrt N) ≤ 2*ε := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have key (G : ℝ) : N*G ≤ s^2 ↔ G ≤ (s/Real.sqrt N)^2 := by
    rw [div_pow, Real.sq_sqrt hN'.le, le_div_iff₀ hN', mul_comm]
  obtain ⟨hg, -⟩ := modulus_greatest (g := g) hr hW L (div_nonneg hs (Real.sqrt_nonneg (N:ℝ)))
  constructor
  · intro h
    obtain ⟨M0, M1, h0, h1, h2, h3⟩ := hg.1
    rw [h3]; exact h M0 M1 h0 h1 ((key _).mpr h2)
  · intro h M0 M1 h0 h1 h2
    exact (hg.2 ⟨M0, M1, h0, h1, (key _).mp h2, rfl⟩).trans h

/-- Shrinking a pair of populations shrinks its taps and answers. -/
theorem scaled_pair {M0 M1 : Measure (Icc (0:ℝ) rbar)} (h0 : InClass W M0) (h1 : InClass W M1) (L : ℕ) (l : ℝ)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : let S := fun M : Measure (Icc (0:ℝ) rbar) => ENNReal.ofReal l • M
    InClass W (S M0) ∧ InClass W (S M1) ∧ tapGap L (S M0) (S M1) = l^2*tapGap L M0 M1 ∧
      answer g (S M1)-answer g (S M0) = l*(answer g M1-answer g M0) := by
  intro S
  have hc {M : Measure (Icc (0:ℝ) rbar)} (h : InClass W M) : InClass W (S M) := by
    change ENNReal.ofReal l*M univ ≤ _
    calc _ ≤ 1*M univ := mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl1) _
      _ ≤ _ := by rw [one_mul]; exact h
  have hi (M : Measure (Icc (0:ℝ) rbar)) (f : Icc (0:ℝ) rbar → ℝ) : ∫ r, f r ∂(S M) = l*∫ r, f r ∂M := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hl0, smul_eq_mul]
  refine ⟨hc h0, hc h1, ?_, ?_⟩
  · unfold tapGap tapOf; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hi, hi]; ring
  · unfold answer; rw [hi, hi]; ring

theorem tapLaw_gap (N L : ℕ) (M0 M1 : Measure (Icc (0:ℝ) rbar)) :
    ∑ i, (p1RepeatedMean N L (tapOf M1) i-p1RepeatedMean N L (tapOf M0) i)^2 = N*tapGap L M0 M1 :=
  sum_finProdFinEquiv_snd N L fun t => (tapOf M1 t-tapOf M0 t)^2

/-- **Theorem S10.1(iv), lower bound.** If `N` experiments certify `F_g` to half-width `ε` at level `1 - α`, then
`ω_L(2 z_{1-α} σ/√N) ≤ 2 ε`. -/
theorem modulus_of_certifies (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (α : ℝ) (hα0 : 0 < α) (hα : α < 1/2) (L : ℕ) (ε : ℝ)
    (hε : 0 < ε) (N : ℕ) (h : CertifiesAnswer W g σ2 α L ε N) :
    ModulusAtMost W g L (2*zq α*Real.sqrt σ2) ε N := by
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  have hz := zq_pos hα0 hα
  obtain ⟨est, hest, hcov⟩ := h
  -- strict case
  have hstrict (M0 M1 : Measure (Icc (0:ℝ) rbar)) (h0 : InClass W M0) (h1 : InClass W M1)
      (hd : N*tapGap L M0 M1 < (2*zq α)^2*σ2) : answer g M1-answer g M0 ≤ 2*ε := by
    by_contra hcon
    push Not at hcon
    set E := {x | |est x-answer g M0| ≤ ε}
    have hE : MeasurableSet E := measurableSet_le (hest.sub_const _).abs measurable_const
    have hE1 : MeasurableSet {x | |est x-answer g M1| ≤ ε} := measurableSet_le (hest.sub_const _).abs measurable_const
    have hdisj : E ⊆ {x | |est x-answer g M1| ≤ ε}ᶜ := by
      intro x hx hx'
      have a1 := abs_le.mp (show |est x-answer g M0| ≤ ε from hx)
      have a2 := abs_le.mp (show |est x-answer g M1| ≤ ε from hx')
      linarith [a1.2, a2.1]
    have h3 : (tapLaw N L (tapOf M1) σ2).real E ≤ α := by
      refine (measureReal_mono hdisj).trans ?_
      rw [probReal_compl_eq_one_sub hE1]; linarith [hcov M1 h1]
    have h4 := gaussian_event_separation σ2 hσ (N*L) (p1RepeatedMean N L (tapOf M0)) (p1RepeatedMean N L (tapOf M1)) α
      hα0 hα E hE (hcov M0 h0) h3
    rw [tapLaw_gap] at h4
    linarith
  intro M0 M1 h0 h1 hd
  rw [mul_pow, Real.sq_sqrt hσ'.le] at hd
  by_contra hcon
  push Not at hcon
  set G := answer g M1-answer g M0
  have hG : 0 < G := by linarith
  set l := (2*ε/G+1)/2
  have hl1 : l < 1 := by have : 2*ε/G < 1 := (div_lt_one hG).mpr hcon; simp only [l]; linarith
  have hl0 : 0 < l := by have : 0 < 2*ε/G := by positivity
                         simp only [l]; linarith
  obtain ⟨s0, s1, s2, s3⟩ := scaled_pair (g := g) h0 h1 L l hl0.le hl1.le
  have h5 := hstrict _ _ s0 s1 (by
    rw [s2]
    have hp : 0 < (2*zq α)^2*(σ2:ℝ) := by positivity
    have h6 : 0 ≤ N*tapGap L M0 M1 := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc N*(l^2*tapGap L M0 M1) = l^2*(N*tapGap L M0 M1) := by ring
      _ ≤ l^2*((2*zq α)^2*σ2) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ < 1*((2*zq α)^2*σ2) := mul_lt_mul_of_pos_right (by nlinarith) hp
      _ = _ := one_mul _)
  rw [s3] at h5
  have h7 : l*G = (2*ε+G)/2 := by simp only [l]; field_simp
  change l*G ≤ _ at h5
  rw [h7] at h5; linarith

/-- The affine estimate `∑_{t<L} c_t k̄_t + b`. -/
noncomputable def affineEst (N L : ℕ) (c : ℕ → ℝ) (b : ℝ) : ObservationRecord (N*L) → ℝ :=
  fun x => linEstimate N L c x+b

/-- Without data the linear estimate is zero. -/
theorem linEstimate_zero (L : ℕ) (c : ℕ → ℝ) (x : ObservationRecord (0*L)) : linEstimate 0 L c x = 0 := by
  unfold linEstimate
  have : ∀ (n : ℕ) (a : Fin n → ℝ) (y : ObservationRecord n), (∀ i, a i = 0) → recordLinear n a y = 0 := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro a y ha; simp only [recordLinear]; rw [ha 0, ih _ _ fun i => ha _]; ring
  exact this _ _ _ fun i => by simp

/-- Coverage of an affine estimate whose bias is at most `B` for the population `M`. -/
theorem affine_cover (σ2 : ℝ≥0) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (N L : ℕ) (hN : 0 < N) (c : ℕ → ℝ) (b B ε : ℝ)
    (k : ℕ → ℝ) (F : ℝ) (hB : |∑ t ∈ Finset.range L, c t*k t+b-F| ≤ B)
    (hε : B+zq (α/2)*Real.sqrt (σ2*((∑ t ∈ Finset.range L, c t^2)/N)) ≤ ε) (hB0 : B ≤ ε) :
    1-α ≤ (tapLaw N L k σ2).real {x | |affineEst N L c b x-F| ≤ ε} := by
  set m := ∑ t ∈ Finset.range L, c t*k t
  set v := Real.toNNReal ((σ2:ℝ)*((∑ t ∈ Finset.range L, c t^2)/N))
  have hlaw := linEstimate_law N L hN k c σ2
  have hmeas : Measurable (linEstimate N L c) := measurable_recordLinear _ _
  have h1 := gaussian_cover v (ε-B) α hα0 hα1 (by linarith) (by
    rw [Real.coe_toNNReal _ (by positivity)]; linarith)
  refine h1.trans ?_
  have h2 : gaussianReal 0 v = (tapLaw N L k σ2).map (fun x => linEstimate N L c x-m) := by
    have h3 : (tapLaw N L k σ2).map (fun x => linEstimate N L c x-m) =
        ((tapLaw N L k σ2).map (linEstimate N L c)).map (· - m) := by
      rw [Measure.map_map (by fun_prop) hmeas]; rfl
    rw [h3, hlaw, gaussianReal_map_sub_const, sub_self]
  rw [h2, map_measureReal_apply (hmeas.sub_const m) (measurableSet_le (by fun_prop) (by fun_prop))]
  refine measureReal_mono fun x hx => ?_
  simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
  unfold affineEst
  calc |linEstimate N L c x+b-F| = |(linEstimate N L c x-m)+(m+b-F)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (ε-B)+B := add_le_add hx hB
    _ = ε := by ring

/-- The bias of the centered affine estimate is at most `W̄ 𝓡(h)/2`. -/
theorem affine_bias (hW : 0 ≤ W) (L : ℕ) (c : EuclideanSpace ℝ (Fin L)) (M : Measure (Icc (0:ℝ) rbar))
    (hM : InClass W M) :
    let h := g-comb (fun t : Fin L => power rbar t) c
    |∑ t, c t*tapOf M t+W*(max (⨆ x, h x) 0-max (-(⨅ x, h x)) 0)/2-answer g M| ≤ W*posRange h/2 := by
  intro h
  have := hM.finite
  have hm : M.real univ ≤ W := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hW hM
  have hm0 : 0 ≤ M.real univ := measureReal_nonneg
  have h1 := integral_le_sup M h
  have h2 := neg_integral_le M h
  have h3 : ∫ x, h x ∂M = answer g M-∑ t, c t*tapOf M t := integral_resid M g _ c
  have p1 : max (⨆ x, h x) 0*M.real univ ≤ max (⨆ x, h x) 0*W := mul_le_mul_of_nonneg_left hm (le_max_right _ _)
  have p2 : max (-(⨅ x, h x)) 0*M.real univ ≤ max (-(⨅ x, h x)) 0*W :=
    mul_le_mul_of_nonneg_left hm (le_max_right _ _)
  unfold posRange
  rw [abs_le]
  constructor <;> nlinarith

/-- **Theorem S10.1(iv), upper bound.** If `ω_L(2 z_{1-α/2} σ/√N) ≤ 2 ε`, an affine interval `∑_t c_t k̄_t + b ± ε`
certifies `F_g` with `N` experiments. -/
theorem affine_certifies (hr : 0 ≤ rbar) (hW : 0 ≤ W) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (L : ℕ) (ε : ℝ) (N : ℕ) (h : ModulusAtMost W g L (2*zq (α/2)*Real.sqrt σ2) ε N) :
    ∃ (c : ℕ → ℝ) (b : ℝ), ∀ M : Measure (Icc (0:ℝ) rbar), InClass W M →
      1-α ≤ (tapLaw N L (tapOf M) σ2).real {x | |affineEst N L c b x-answer g M| ≤ ε} := by
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  have hz : 0 < zq (α/2) := zq_pos (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- without data: the answers of any two populations are within `2 ε`
    obtain ⟨M0, M1, c, ⟨a0, a1, -⟩, -, -, hgap⟩ := thm_questions_iv hr 0 hW one_pos g
    have h1 := h M0 M1 a0 a1 (by simp; positivity)
    have h2 : answer g M1-answer g M0 = W*posRange (g-comb (fun t : Fin 0 => power rbar t) c) := by
      unfold answer; rw [hgap]; simp
    rw [h2] at h1
    refine ⟨0, W*(max (⨆ x, (g-comb (fun t : Fin 0 => power rbar t) c) x) 0-
      max (-(⨅ x, (g-comb (fun t : Fin 0 => power rbar t) c) x)) 0)/2, fun M hM => ?_⟩
    have h3 := affine_bias (g := g) hW 0 c M hM
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h3
    have h4 : {x : ObservationRecord (0*L) |
        |affineEst 0 L 0 (W*(max (⨆ x, (g-comb (fun t : Fin 0 => power rbar t) c) x) 0-
        max (-(⨅ x, (g-comb (fun t : Fin 0 => power rbar t) c) x)) 0)/2) x-answer g M| ≤ ε} = univ := by
      refine eq_univ_of_forall fun x => ?_
      have h5 : linEstimate 0 L 0 x = 0 := linEstimate_zero L 0 x
      simp only [mem_ofPred_eq, affineEst, h5, zero_add]
      linarith
    rw [h4]; simp; linarith
  · have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN'
    set δ := 2*zq (α/2)*Real.sqrt σ2/Real.sqrt N
    have hδ : 0 < δ := by have := Real.sqrt_pos.mpr hσ'; positivity
    obtain ⟨M0, M1, c, ⟨a0, a1, a2⟩, -, -, hgap⟩ := thm_questions_iv hr L hW hδ g
    set H := g-comb (fun t : Fin L => power rbar t) c
    have h1 := h M0 M1 a0 a1 (by
      have : tapGap L M0 M1 ≤ δ^2 := a2
      calc _ ≤ N*δ^2 := mul_le_mul_of_nonneg_left this hN'.le
        _ = _ := by simp only [δ]; rw [div_pow, Real.sq_sqrt hN'.le]; field_simp)
    have h2 : answer g M1-answer g M0 = δ*Real.sqrt (∑ t, c t^2)+W*posRange H := hgap
    rw [h2] at h1
    let c' : ℕ → ℝ := fun t => if ht : t < L then c ⟨t, ht⟩ else 0
    have hsum (f : ℕ → ℝ) : ∑ t ∈ Finset.range L, c' t*f t = ∑ t : Fin L, c t*f t := by
      rw [← Fin.sum_univ_eq_sum_range fun t => c' t*f t]
      exact Finset.sum_congr rfl fun t _ => by simp [c']
    have hsq : ∑ t ∈ Finset.range L, c' t^2 = ∑ t : Fin L, c t^2 := by
      rw [← Fin.sum_univ_eq_sum_range fun t => c' t^2]
      exact Finset.sum_congr rfl fun t _ => by simp [c']
    have hR0 : 0 ≤ W*posRange H := mul_nonneg hW (posRange_nonneg _)
    have hnoise : zq (α/2)*Real.sqrt (σ2*((∑ t ∈ Finset.range L, c' t^2)/N)) = δ*Real.sqrt (∑ t, c t^2)/2 := by
      rw [hsq, Real.sqrt_mul hσ'.le, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [δ]; ring
    have hn0 : 0 ≤ δ*Real.sqrt (∑ t, c t^2) := mul_nonneg hδ.le (Real.sqrt_nonneg _)
    refine ⟨c', W*(max (⨆ x, H x) 0-max (-(⨅ x, H x)) 0)/2, fun M hM => ?_⟩
    refine affine_cover σ2 α hα0 hα1 N L hN c' _ (W*posRange H/2) ε _ _ ?_ ?_ ?_
    · rw [hsum]; exact affine_bias (g := g) hW L c M hM
    · rw [hnoise]; linarith
    · linarith

/-- Raising the quantile by the factor `λ ≥ 1` costs at most a factor `λ` in accuracy. -/
theorem modulusAtMost_scale (L : ℕ) (s ε l : ℝ) (hl : 1 ≤ l) (N : ℕ) (h : ModulusAtMost W g L s (ε/l) N) :
    ModulusAtMost W g L (l*s) ε N := by
  intro M0 M1 h0 h1 hd
  have hl0 : 0 < l := by linarith
  obtain ⟨s0, s1, s2, s3⟩ := scaled_pair (g := g) h0 h1 L l⁻¹ (by positivity) (inv_le_one_of_one_le₀ hl)
  have h5 := h _ _ s0 s1 (by
    rw [s2]
    calc N*(l⁻¹^2*tapGap L M0 M1) = l⁻¹^2*(N*tapGap L M0 M1) := by ring
      _ ≤ l⁻¹^2*(l*s)^2 := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = s^2 := by field_simp)
  rw [s3] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hl0.le
  rw [← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul] at h6
  calc _ ≤ _ := h6
    _ = 2*ε := by field_simp

/-- **Theorem S10.1(iv), duality.** For every depth `L` and `δ > 0` the modulus is attained and equals the minimum over
`c ∈ ℝ^L` of `δ ‖c‖₂ + W̄ 𝓡(g - p_c)`; for `L ≥ 1`, `ω_L(0) = 2 W̄ E_L(g)`. -/
theorem supp_S10_1_iv_duality (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (L : ℕ) :
    (∀ δ > 0, IsLeast (range fun c : EuclideanSpace ℝ (Fin L) =>
        δ*Real.sqrt (∑ t, c t^2)+W*posRange (g-comb (fun t : Fin L => power rbar t) c)) (modulus W g L δ)) ∧
      (1 ≤ L → modulus W g L 0 =
        2*W*⨅ c : EuclideanSpace ℝ (Fin L), ‖g-comb (fun t : Fin L => power rbar t) c‖) := by
  constructor
  · intro δ hδ
    obtain ⟨M0, M1, c, ⟨a0, a1, a2⟩, hmax, hmin, hgap⟩ := thm_questions_iv hr L hW hδ g
    have hm : modulus W g L δ = answer g M1-answer g M0 := by
      refine IsGreatest.csSup_eq ⟨⟨M0, M1, a0, a1, a2, rfl⟩, ?_⟩
      rintro _ ⟨M0', M1', b0, b1, b2, rfl⟩
      exact hmax M0' M1' b0 b1 b2
    have hgap' : answer g M1-answer g M0 = _ := hgap
    rw [hm, hgap']
    exact ⟨⟨c, rfl⟩, by rintro _ ⟨c', rfl⟩; exact hmin c'⟩
  · intro hL
    have h := thm_questions_iv_zero hr L hL hW g
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · obtain ⟨M0, M1, ⟨h0, h1, hk⟩, hv⟩ := h.1
      refine ⟨M0, M1, h0, h1, ?_, hv⟩
      have : tapGap L M0 M1 = 0 := Finset.sum_eq_zero fun t _ => by
        unfold tapOf; rw [hk t, sub_self]; norm_num
      rw [this]; norm_num
    · rintro _ ⟨M0, M1, h0, h1, h2, rfl⟩
      refine h.2 ⟨M0, M1, ⟨h0, h1, fun t => ?_⟩, rfl⟩
      have h3 := Finset.single_le_sum (f := fun t : Fin L => (tapOf M1 t-tapOf M0 t)^2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ t)
      have h4 : (tapOf M1 t-tapOf M0 t)^2 = 0 := le_antisymm (h3.trans (h2.trans (by norm_num))) (sq_nonneg _)
      have h5 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
      change tapOf M1 t = tapOf M0 t; linarith

/-- **Theorem S10.1(iv), costs.** For every `N ≥ 1`: certification with `N` experiments forces
`ω_L(2 z_{1-α} σ/√N) ≤ 2 ε`; conversely `ω_L(2 z_{1-α/2} σ/√N) ≤ 2 ε` makes an affine interval certify. -/
theorem supp_S10_1_iv_cost (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (α : ℝ)
    (hα0 : 0 < α) (hα : α < 1/2) (L : ℕ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 0 < N) :
    (CertifiesAnswer W g σ2 α L ε N → modulus W g L (2*zq α*Real.sqrt σ2/Real.sqrt N) ≤ 2*ε) ∧
      (modulus W g L (2*zq (α/2)*Real.sqrt σ2/Real.sqrt N) ≤ 2*ε →
        ∃ (c : ℕ → ℝ) (b : ℝ), ∀ M : Measure (Icc (0:ℝ) rbar), InClass W M →
          1-α ≤ (tapLaw N L (tapOf M) σ2).real {x | |affineEst N L c b x-answer g M| ≤ ε}) := by
  have z1 := (zq_pos hα0 hα).le
  have z2 := (zq_pos (α := α/2) (by linarith) (by linarith)).le
  have hs := Real.sqrt_nonneg (σ2:ℝ)
  refine ⟨fun h => (modulusAtMost_iff hr hW L (by positivity) ε hN).mp
    (modulus_of_certifies σ2 hσ α hα0 hα L ε hε N h), fun h => ?_⟩
  exact affine_certifies hr hW σ2 hσ α hα0 (by linarith) L ε N
    ((modulusAtMost_iff hr hW L (by positivity) ε hN).mpr h)

/-- **Theorem S10.1(iv), the sandwich.** `N_ω(ε) ≤ N_cert(ε) ≤ N_ω(ε/λ_α)` with `λ_α = z_{1-α/2}/z_{1-α}`. -/
theorem supp_S10_1_iv_sandwich (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 1/2) (L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    modulusNumber W g L (2*zq α*Real.sqrt σ2) ε ≤ certNumber W g σ2 α L ε ∧
      certNumber W g σ2 α L ε ≤ modulusNumber W g L (2*zq α*Real.sqrt σ2) (ε/(zq (α/2)/zq α)) := by
  have hz := zq_pos hα0 hα
  have hl : 1 ≤ zq (α/2)/zq α := (one_le_div hz).mpr (zq_antitone (by linarith) (by linarith) (by linarith))
  constructor
  · exact biInf_mono fun N hN => modulus_of_certifies σ2 hσ α hα0 hα L ε hε N hN
  · refine biInf_mono fun N hN => ?_
    have h1 := modulusAtMost_scale L _ ε _ hl N hN
    rw [show zq (α/2)/zq α*(2*zq α*Real.sqrt σ2) = 2*zq (α/2)*Real.sqrt σ2 by field_simp] at h1
    obtain ⟨c, b, h2⟩ := affine_certifies hr hW σ2 hσ α hα0 (by linarith) L ε N h1
    exact ⟨affineEst N L c b, (measurable_recordLinear _ _).add_const b, h2⟩

/-- The tail bound `τ_g(T) = W̄ sup |∑_{t ≥ T} a_t r^t|`. -/
noncomputable def tailBound (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (a : ℕ → ℝ) (T : ℕ) : ℝ :=
  W*⨆ r : Icc (0:ℝ) rbar, |g r-∑ t ∈ Finset.range T, a t*(r:ℝ)^t|

/-- The truncation depth `T_g(ε) = min {T ≥ 1 : τ_g(T) ≤ ε/2}`. -/
noncomputable def truncDepth (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (a : ℕ → ℝ) (ε : ℝ) : ℕ :=
  sInf {T | 1 ≤ T ∧ tailBound W g a T ≤ ε/2}

/-- Certification by the truncated series at any depth `T ≤ L` whose tail bound is at most `ε/2`. -/
theorem truncated_certifies (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (a : ℕ → ℝ) (σ2 : ℝ≥0)
    (hσ : σ2 ≠ 0) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (L T : ℕ) (hT : T ≤ L) (ε : ℝ) (hε : 0 < ε)
    (htail : tailBound W g a T ≤ ε/2) (N : ℕ)
    (hN : 4*zq (α/2)^2*σ2*(∑ t ∈ Finset.range T, a t^2)/ε^2 ≤ N) : CertifiesAnswer W g σ2 α L ε N := by
  have hz : 0 < zq (α/2) := zq_pos (by linarith) (by linarith)
  set A := ∑ t ∈ Finset.range T, a t^2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let c : ℕ → ℝ := fun t => if t < T then a t else 0
  have hfil : (Finset.range L).filter (fun t => t < T) = Finset.range T := by ext t; simp; omega
  have hck (k : ℕ → ℝ) : ∑ t ∈ Finset.range L, c t*k t = ∑ t ∈ Finset.range T, a t*k t := by
    rw [← hfil, Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by simp only [c]; split_ifs <;> ring
  have hc2 : ∑ t ∈ Finset.range L, c t^2 = A := by
    simp only [A]
    rw [← hfil, Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by simp only [c]; split_ifs <;> ring
  -- the bias
  have hbias (M : Measure (Icc (0:ℝ) rbar)) (hM : InClass W M) :
      |∑ t ∈ Finset.range L, c t*tapOf M t+0-answer g M| ≤ ε/2 := by
    have := hM.finite
    have hm : M.real univ ≤ W := by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hW hM
    let P : C(Icc (0:ℝ) rbar, ℝ) := ⟨fun r => ∑ t ∈ Finset.range T, a t*(r:ℝ)^t, by fun_prop⟩
    have hPi : ∫ r, P r ∂M = ∑ t ∈ Finset.range T, a t*tapOf M t := by
      change ∫ r : Icc (0:ℝ) rbar, ∑ t ∈ Finset.range T, a t*(r:ℝ)^t ∂M = _
      rw [integral_finsetSum _ fun t _ => ?_]
      · exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _
      · exact integrable_cm M (⟨fun r : Icc (0:ℝ) rbar => a t*(r:ℝ)^t, by fun_prop⟩)
    set s := ⨆ r : Icc (0:ℝ) rbar, |g r-∑ t ∈ Finset.range T, a t*(r:ℝ)^t|
    have hbd : BddAbove (range fun r : Icc (0:ℝ) rbar => |g r-∑ t ∈ Finset.range T, a t*(r:ℝ)^t|) :=
      bddAbove_cm (⟨fun r => |g r-P r|, by fun_prop⟩)
    have hs (r : Icc (0:ℝ) rbar) : ‖(g-P) r‖ ≤ s := le_ciSup hbd r
    have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs ⟨0, le_rfl, hr⟩)
    have h1 : ∫ r, (g-P) r ∂M = answer g M-∑ t ∈ Finset.range T, a t*tapOf M t := by
      rw [← hPi]; exact integral_sub (integrable_cm M g) (integrable_cm M P)
    have h2 := norm_integral_le_of_norm_le_const (ae_of_all M hs)
    rw [h1, Real.norm_eq_abs] at h2
    rw [hck, add_zero, abs_sub_comm]
    calc _ ≤ _ := h2
      _ ≤ s*W := mul_le_mul_of_nonneg_left hm hs0
      _ = tailBound W g a T := by unfold tailBound; ring
      _ ≤ _ := htail
  refine ⟨affineEst N L c 0, (measurable_recordLinear _ _).add_const 0, fun M hM => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNp
  · -- zero experiments suffice only if the polynomial part vanishes or the noise does
    have h0 : (4*zq (α/2)^2*σ2)*A ≤ 0 := by
      have h1 : 4*zq (α/2)^2*σ2*A/ε^2 ≤ 0 := by simpa using hN
      rwa [div_le_iff₀ (by positivity), zero_mul] at h1
    have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
    have hA : A = 0 := by
      refine le_antisymm ?_ hA0
      by_contra h; push Not at h
      have : 0 < 4*zq (α/2)^2*σ2*A := by positivity
      linarith
    have ha0 (t : ℕ) (ht : t ∈ Finset.range T) : a t = 0 :=
      pow_eq_zero_iff (two_ne_zero) |>.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hA t ht)
    have h2 := hbias M hM
    rw [hck, Finset.sum_eq_zero fun t ht => by rw [ha0 t ht, zero_mul], zero_add] at h2
    have h3 : {x : ObservationRecord (0*L) | |affineEst 0 L c 0 x-answer g M| ≤ ε} = univ :=
      eq_univ_of_forall fun x => by
        simp only [mem_ofPred_eq, affineEst, linEstimate_zero, zero_add]; linarith
    rw [h3]; simp; linarith
  · have hN' : (0:ℝ) < N := by exact_mod_cast hNp
    refine affine_cover σ2 α hα0 hα1 N L hNp c 0 (ε/2) ε _ _ (hbias M hM) ?_ (by linarith)
    rw [hc2]
    have h1 : Real.sqrt (σ2*(A/N)) ≤ ε/(2*zq (α/2)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)] at hN
      rw [mul_div_assoc', div_le_iff₀ hN', div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hz.le
    have h3 : zq (α/2)*(ε/(2*zq (α/2))) = ε/2 := by field_simp
    linarith

/-- **Theorem S10.1(i), upper bound.** For `g = ∑ a_t r^t` with truncation depth `T_g(ε)` (which exists when the tail
bound reaches `ε/2`) and `L ≥ T_g(ε)`, `N_cert(ε; F_g) ≤ ⌈4 z²_{1-α/2} σ² A_g(T_g(ε)) ε^{-2}⌉`. -/
theorem supp_S10_1_i (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (a : ℕ → ℝ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 1/2) (L : ℕ) (ε : ℝ) (hε : 0 < ε) (hex : ∃ T, 1 ≤ T ∧ tailBound W g a T ≤ ε/2)
    (hL : truncDepth W g a ε ≤ L) :
    certNumber W g σ2 α L ε ≤
      (⌈4*zq (α/2)^2*σ2*(∑ t ∈ Finset.range (truncDepth W g a ε), a t^2)/ε^2⌉₊ : ℕ∞) := by
  have hT : 1 ≤ truncDepth W g a ε ∧ tailBound W g a (truncDepth W g a ε) ≤ ε/2 := Nat.sInf_mem hex
  exact iInf₂_le (α := ℕ∞) _ (truncated_certifies hr hW g a σ2 hσ α hα0 (by linarith) L _ hL ε hε hT.2 _
    (Nat.le_ceil _))

/-- **Theorem S10.1(ii), truncation is necessary.** For every `T ≥ 1` two populations of the class have the same
first `T` taps and answers at least `2 W̄ E_T(g)` apart, and every certificate from the first `T` taps, from any
number of experiments, has half-width at least `W̄ E_T(g)`. -/
theorem supp_S10_1_ii (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (T : ℕ) (hT : 1 ≤ T) :
    let ET := ⨅ c : EuclideanSpace ℝ (Fin T), ‖g-comb (fun t : Fin T => power rbar t) c‖
    (∃ M M' : Measure (Icc (0:ℝ) rbar), InClass W M ∧ InClass W M' ∧ (∀ t < T, tapOf M t = tapOf M' t) ∧
        2*W*ET ≤ |answer g M-answer g M'|) ∧
      ∀ (σ2 : ℝ≥0) (α ε : ℝ) (N : ℕ), α < 1/2 → CertifiesAnswer W g σ2 α T ε N → W*ET ≤ ε := by
  intro ET
  obtain ⟨M0, M1, ⟨h0, h1, hk⟩, hv⟩ := (thm_questions_iv_zero hr T hT hW g).1
  have hk' : ∀ t < T, tapOf M1 t = tapOf M0 t := fun t ht => hk ⟨t, ht⟩
  have hv' : 2*W*ET = answer g M1-answer g M0 := hv
  refine ⟨⟨M1, M0, h1, h0, hk', by rw [hv']; exact le_abs_self _⟩, fun σ2 α ε N hα ⟨est, hest, hcov⟩ => ?_⟩
  have hlaw : tapLaw N T (tapOf M1) σ2 = tapLaw N T (tapOf M0) σ2 := by
    unfold tapLaw; congr 1; funext i; exact hk' _ (finProdFinEquiv.symm i).2.2
  have e0 := hcov M0 h0
  have e1 := hcov M1 h1
  rw [hlaw] at e1
  set P := tapLaw N T (tapOf M0) σ2
  have hE : MeasurableSet {x | |est x-answer g M1| ≤ ε} := measurableSet_le (hest.sub_const _).abs measurable_const
  by_contra hcon
  push Not at hcon
  have hdisj : {x | |est x-answer g M0| ≤ ε} ⊆ {x | |est x-answer g M1| ≤ ε}ᶜ := by
    intro x hx hx'
    have a1 := abs_le.mp (show |est x-answer g M0| ≤ ε from hx)
    have a2 := abs_le.mp (show |est x-answer g M1| ≤ ε from hx')
    nlinarith [a1.2, a2.1]
  have h3 := measureReal_mono (μ := P) hdisj
  rw [probReal_compl_eq_one_sub hE] at h3
  linarith

/-- **Theorem S10.1(iii), long memory makes some questions impossible.** Populations are the positive measures on
`[0, 1)` of mass at most `W̄` for which the answer is defined, without a memory bound. If `limsup_{r ↑ 1} |g(r)|
√(1-r) = ∞`, then no number `N` of experiments, of any depth `L`, certifies `F_g` to any accuracy `ε`. -/
theorem supp_S10_1_iii (g : ℝ → ℝ) (hunb : ∀ B ρ : ℝ, ρ < 1 → ∃ r, ρ < r ∧ r < 1 ∧ B < |g r| * √(1-r))
    (hW : 0 < W) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (α : ℝ) (hα : α < 1/2) (hα0 : 0 < α) (N L : ℕ) (ε : ℝ) :
    ¬∃ est : ObservationRecord (N*L) → ℝ, Measurable est ∧
      ∀ M : Measure ℝ, M (Ico 0 1)ᶜ = 0 → M univ ≤ ENNReal.ofReal W →
      Integrable g M → 1-α ≤ (tapLaw N L (fun t => ∫ r, r^t ∂M) σ2).real {x | |est x-∫ r, g r ∂M| ≤ ε} := by
  rintro ⟨est, hest, hcov⟩
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  have hz := zq_pos hα0 hα
  -- a point mass whose taps are small against the noise and whose answer is large
  set s := (2*zq α)^2*(σ2:ℝ)
  have hs : 0 < s := by positivity
  set B := 2*(|ε|+1)*Real.sqrt ((N+1)*2)/Real.sqrt s+2*(|ε|+1)/W
  obtain ⟨r, hr0, hr1, hB⟩ := hunb B 0 one_pos
  have h1r : 0 < 1-r := by linarith
  have hsq : 0 < Real.sqrt (1-r) := Real.sqrt_pos.mpr h1r
  have hsq1 : Real.sqrt (1-r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  set c := min W (Real.sqrt s*Real.sqrt (1-r)/Real.sqrt ((N+1)*2))
  have hN1 : (0:ℝ) < (N+1)*2 := by positivity
  have hc0 : 0 < c := lt_min hW (by have := Real.sqrt_pos.mpr hs; have := Real.sqrt_pos.mpr hN1; positivity)
  have hgap : 2*|ε| < c*|g r| := by
    have hgr : 0 < |g r| := by
      by_contra h; push Not at h
      have : 0 ≤ B := by positivity
      have : |g r| * √(1-r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hsq.le
      linarith
    rcases min_cases W (Real.sqrt s*Real.sqrt (1-r)/Real.sqrt ((N+1)*2)) with ⟨h, -⟩ | ⟨h, -⟩
    · have h2 : 2*(|ε|+1)/W < |g r| := by
        calc _ ≤ B := le_add_of_nonneg_left (by positivity)
          _ < _ := hB
          _ ≤ _ := mul_le_of_le_one_right hgr.le hsq1
      rw [div_lt_iff₀ hW] at h2
      change _ < min W _*_
      rw [h]; linarith
    · have h2 : 2*(|ε|+1)*Real.sqrt ((N+1)*2)/Real.sqrt s < |g r| * √(1-r) :=
        lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hB
      have e1 := Real.sqrt_pos.mpr hs
      have e2 := Real.sqrt_pos.mpr hN1
      rw [div_lt_iff₀ e1] at h2
      change _ < min W _*_
      rw [h, div_mul_eq_mul_div, lt_div_iff₀ e2]
      nlinarith
  have hc0' := hc0.le
  set M1 : Measure ℝ := ENNReal.ofReal c • Measure.dirac r
  have hr0' := hr0.le
  have hM1a : M1 (Ico 0 1)ᶜ = 0 := by
    change ENNReal.ofReal c*Measure.dirac r (Ico (0:ℝ) 1)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Ico.compl]; simp [hr0', hr1]
  have hM1b : M1 univ ≤ ENNReal.ofReal W := by
    change ENNReal.ofReal c*Measure.dirac r univ ≤ _
    rw [measure_univ, mul_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂M1 = c*f r := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc0', smul_eq_mul]
  have hM1c : Integrable g M1 := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have e0 := hcov 0 (by simp) (by simp) (integrable_zero_measure)
  have e1 := hcov M1 hM1a hM1b hM1c
  simp only [integral_zero_measure, sub_zero, hint] at e0 e1
  set E := {x : ObservationRecord (N*L) | |est x| ≤ ε}
  have hE : MeasurableSet E := measurableSet_le hest.abs measurable_const
  have hE1 : MeasurableSet {x | |est x-c*g r| ≤ ε} := measurableSet_le (hest.sub_const _).abs measurable_const
  have hdisj : E ⊆ {x | |est x-c*g r| ≤ ε}ᶜ := by
    intro x hx hx'
    have a1 : |est x| ≤ ε := hx
    have a2 : |est x-c*g r| ≤ ε := hx'
    have a3 : |c*g r| ≤ |est x|+|est x-c*g r| := by
      calc |c*g r| = |est x-(est x-c*g r)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos hc0] at a3
    have := le_abs_self ε
    linarith
  have h3 : (tapLaw N L (fun t => c*r^t) σ2).real E ≤ α := by
    refine (measureReal_mono hdisj).trans ?_
    rw [probReal_compl_eq_one_sub hE1]; linarith
  have h4 := gaussian_event_separation σ2 hσ (N*L) (p1RepeatedMean N L fun _ => 0)
    (p1RepeatedMean N L fun t => c*r^t) α hα0 hα E hE e0 h3
  have h5 : ∑ i, (p1RepeatedMean N L (fun t => c*r^t) i-p1RepeatedMean N L (fun _ => (0:ℝ)) i)^2 =
      N*∑ t : Fin L, (c*r^(t:ℕ)-0)^2 := sum_finProdFinEquiv_snd N L fun t => (c*r^(t:ℕ)-0)^2
  rw [h5] at h4
  have h6 : ∑ t : Fin L, (c*r^(t:ℕ)-0)^2 ≤ c^2/(1-r) := by
    have hg1 := hasSum_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r^2 < 1)
    have hg2 := hg1.mul_left (c^2)
    calc _ = ∑ t ∈ Finset.range L, c^2*(r^2)^t := by
          rw [← Fin.sum_univ_eq_sum_range fun t => c^2*(r^2)^t]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ c^2*(1-r^2)⁻¹ := sum_le_hasSum _ (fun t _ => by positivity) hg2
      _ ≤ c^2*(1-r)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ h1r (by nlinarith)) (sq_nonneg _)
      _ = _ := by ring
  have h7 : c^2 ≤ s*(1-r)/((N+1)*2) := by
    have e3 := pow_le_pow_left₀ hc0' (min_le_right W (Real.sqrt s*Real.sqrt (1-r)/Real.sqrt ((N+1)*2))) 2
    rwa [div_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt h1r.le, Real.sq_sqrt hN1.le] at e3
  have h8 : c^2/(1-r) ≤ s/((N+1)*2) := by
    rw [div_le_iff₀ h1r]; calc _ ≤ _ := h7
      _ = _ := by ring
  have h9 : N*(∑ t : Fin L, (c*r^(t:ℕ)-0)^2) ≤ s/2 := by
    calc _ ≤ N*(s/((N+1)*2)) := mul_le_mul_of_nonneg_left (h6.trans h8) (Nat.cast_nonneg _)
      _ = s/2*(N/(N+1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  change s ≤ _ at h4
  linarith

/-! ### Proposition S10.2 -/

/-- `ω_∞(δ) = inf_L ω_L(δ)`. -/
noncomputable def modulusInf (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (δ : ℝ) : ℝ := ⨅ L, modulus W g L δ

/-- `g` agrees on `[0, r̄]` with the power series `∑ a_t r^t`. -/
def AgreesWith (g : C(Icc (0:ℝ) rbar, ℝ)) (a : ℕ → ℝ) : Prop :=
  ∀ r : Icc (0:ℝ) rbar, HasSum (fun t => a t*(r:ℝ)^t) (g r)

theorem modulus_nonneg (hr : 0 ≤ rbar) (hW : 0 ≤ W) (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ modulus W g L δ := by
  refine (modulus_greatest (g := g) hr hW L hδ).1.2 ⟨0, 0, ?_, ?_, ?_, by simp⟩
  · unfold InClass; simp
  · unfold InClass; simp
  · unfold tapGap; simp; positivity

/-- The tail of a square-summable series. -/
theorem square_tail (hr : 0 ≤ rbar) (hr1 : rbar < 1) {a : ℕ → ℝ} (ha : Summable fun t => a t^2)
    (hag : AgreesWith g a) (T : ℕ) (r : Icc (0:ℝ) rbar) :
    |g r-∑ t ∈ Finset.range T, a t*(r:ℝ)^t| ≤ Real.sqrt (∑' t, a t^2)*rbar^T/(1-rbar) := by
  set A := Real.sqrt (∑' t, a t^2)
  have hab (t : ℕ) : |a t| ≤ A := Real.abs_le_sqrt (ha.le_tsum t fun _ _ => sq_nonneg _)
  have h1 := (hasSum_nat_add_iff' T).mpr (hag r)
  have h2 := (hasSum_geometric_of_lt_one hr hr1).mul_left (A*rbar^T)
  rw [← h1.tsum_eq, ← Real.norm_eq_abs, div_eq_mul_inv]
  refine tsum_of_norm_bounded h2 fun t => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg r.2.1]
  calc |a (t+T)| * (r:ℝ)^(t+T) ≤ A*rbar^(t+T) :=
        mul_le_mul (hab _) (pow_le_pow_left₀ r.2.1 r.2.2 _) (pow_nonneg r.2.1 _) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **Proposition S10.2, sufficiency with the depth.** -/
theorem parametric_modulus (hr : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ W) {a : ℕ → ℝ} (ha : Summable fun t => a t^2)
    (hag : AgreesWith g a) (L : ℕ) (δ : ℝ) (hδ : 0 < δ) (hL : rbar^L ≤ δ) :
    modulus W g L δ ≤ (1+2*W/(1-rbar))*Real.sqrt (∑' t, a t^2)*δ := by
  set A := Real.sqrt (∑' t, a t^2)
  have h1r : 0 < 1-rbar := by linarith
  let c : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 fun t => a t
  have hleast := ((supp_S10_1_iv_duality hr hW g L).1 δ hδ).2 ⟨c, rfl⟩
  refine hleast.trans ?_
  have h1 : Real.sqrt (∑ t : Fin L, c t^2) ≤ A := by
    refine Real.sqrt_le_sqrt ?_
    change ∑ t : Fin L, a t^2 ≤ _
    rw [Fin.sum_univ_eq_sum_range fun t => a t^2]; exact ha.sum_le_tsum _ fun _ _ => sq_nonneg _
  have h2 : ‖g-comb (fun t : Fin L => power rbar t) c‖ ≤ A*rbar^L/(1-rbar) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro r
    have h3 : (g-comb (fun t : Fin L => power rbar t) c) r = g r-∑ t ∈ Finset.range L, a t*(r:ℝ)^t := by
      rw [ContinuousMap.sub_apply]; congr 1
      unfold comb; rw [ContinuousMap.sum_apply, ← Fin.sum_univ_eq_sum_range fun t => a t*(r:ℝ)^t]; rfl
    rw [h3]; exact square_tail hr hr1 ha hag L r
  have hne : Nonempty (Icc (0:ℝ) rbar) := ⟨⟨0, le_rfl, hr⟩⟩
  have h4 := (posRange_le_two_norm (g-comb (fun t : Fin L => power rbar t) c)).trans
    (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have h5 : A*rbar^L/(1-rbar) ≤ A*δ/(1-rbar) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg _)) h1r.le
  calc _ ≤ δ*A+W*(2*(A*δ/(1-rbar))) := add_le_add (mul_le_mul_of_nonneg_left h1 hδ.le)
        (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 zero_le_two)) hW)
    _ = _ := by field_simp

/-- **Proposition S10.2, necessity.** -/
theorem series_of_parametric (hr : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 < W) (g : C(Icc (0:ℝ) rbar, ℝ)) (C : ℝ)
    (hC : ∀ δ, 0 < δ → δ ≤ 1 → modulusInf W g δ ≤ C*δ) : ∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧ AgreesWith g a := by
  have hne : Nonempty (Icc (0:ℝ) rbar) := ⟨⟨0, le_rfl, hr⟩⟩
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 one_pos le_rfl
    have h2 : 0 ≤ modulusInf W g 1 := le_ciInf fun L => modulus_nonneg hr hW.le L zero_le_one
    linarith
  -- near-optimal approximants, padded with zeros
  have hstep (n : ℕ) : ∃ c : ℕ → ℝ, (∀ M, ∑ t ∈ Finset.range M, c t^2 ≤ (C+1)^2) ∧
      ∀ r : Icc (0:ℝ) rbar, ∃ s, HasSum (fun t => c t*(r:ℝ)^t) s ∧ |g r-s| ≤ (C+1)/W*(1/((n:ℝ)+1)) := by
    set δ := 1/((n:ℝ)+1)
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1 : modulusInf W g δ < (C+1)*δ := (hC δ hδ hδ1).trans_lt (by nlinarith)
    obtain ⟨L, hL⟩ := exists_lt_of_ciInf_lt h1
    obtain ⟨⟨c0, hc0⟩, -⟩ := (supp_S10_1_iv_duality hr hW.le g L).1 δ hδ
    dsimp only at hc0
    rw [← hc0] at hL
    set H := g-comb (fun t : Fin L => power rbar t) c0
    have p1 : 0 ≤ W*posRange H := mul_nonneg hW.le (posRange_nonneg _)
    have p2 : 0 ≤ δ*Real.sqrt (∑ t, c0 t^2) := mul_nonneg hδ.le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (∑ t, c0 t^2) ≤ C+1 := by
      have : δ*Real.sqrt (∑ t, c0 t^2) ≤ δ*(C+1) := by linarith
      exact le_of_mul_le_mul_left this hδ
    have h3 : posRange H ≤ (C+1)/W*δ := by rw [div_mul_eq_mul_div, le_div_iff₀ hW]; linarith
    let c : ℕ → ℝ := fun t => if ht : t < L then c0 ⟨t, ht⟩ else 0
    have hzero (t : ℕ) (ht : t ∉ Finset.range L) : c t = 0 := by simp at ht; simp [c, ht]
    have hsq : ∑ t ∈ Finset.range L, c t^2 = ∑ t : Fin L, c0 t^2 := by
      rw [← Fin.sum_univ_eq_sum_range fun t => c t^2]; exact Finset.sum_congr rfl fun t _ => by simp [c]
    refine ⟨c, fun M => ?_, fun r => ⟨∑ t ∈ Finset.range L, c t*(r:ℝ)^t, hasSum_sum_of_ne_finset_zero fun t ht => by
      rw [hzero t ht, zero_mul], ?_⟩⟩
    · calc ∑ t ∈ Finset.range M, c t^2 ≤ ∑ t ∈ Finset.range (max M L), c t^2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) fun _ _ _ => sq_nonneg _
        _ = ∑ t ∈ Finset.range L, c t^2 := (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun t _ ht => by
            rw [hzero t ht]; norm_num).symm
        _ = Real.sqrt (∑ t, c0 t^2)^2 := by rw [hsq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    · have h4 : g r-∑ t ∈ Finset.range L, c t*(r:ℝ)^t = H r := by
        rw [ContinuousMap.sub_apply]; congr 1
        unfold comb; rw [ContinuousMap.sum_apply, ← Fin.sum_univ_eq_sum_range fun t => c t*(r:ℝ)^t]
        exact Finset.sum_congr rfl fun t _ => by simp [c, power]
      rw [h4]
      refine le_trans ?_ h3
      unfold posRange
      have u1 := le_ciSup (bddAbove_cm H) r
      have u2 := ciInf_le (bddBelow_cm H) r
      rw [abs_le]
      constructor
      · linarith [le_max_left (-(⨅ x, H x)) 0, le_max_right (⨆ x, H x) 0]
      · linarith [le_max_left (⨆ x, H x) 0, le_max_right (-(⨅ x, H x)) 0]
  choose c hcsq hcg using hstep
  have hcb (n t : ℕ) : c n t ∈ Icc (-(C+1)) (C+1) := by
    have h1 := (Finset.single_le_sum (f := fun t => c n t^2) (fun _ _ => sq_nonneg _)
      (Finset.self_mem_range_succ t)).trans (hcsq n (t+1))
    exact abs_le.mp (abs_le_of_sq_le_sq h1 (by linarith))
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := -(C+1)) (b := C+1)).tendsto_subseq
    (x := c) fun n t _ => hcb n t
  have hlim' (t : ℕ) : Tendsto (fun k => c (φ k) t) atTop (𝓝 (a t)) := (tendsto_pi_nhds.mp hlim) t
  refine ⟨a, summable_of_sum_range_le (fun _ => sq_nonneg _) (c := (C+1)^2) fun M => ?_, fun r => ?_⟩
  · exact le_of_tendsto (tendsto_finsetSum _ fun t _ => (hlim' t).pow 2) (Eventually.of_forall fun k => hcsq _ M)
  · have hr' : (r:ℝ) < 1 := r.2.2.trans_lt hr1
    have hgeo : Summable fun t => (C+1)*(r:ℝ)^t := (summable_geometric_of_lt_one r.2.1 hr').mul_left _
    have hbd (b : ℝ) (hb : b ∈ Icc (-(C+1)) (C+1)) (t : ℕ) : ‖b*(r:ℝ)^t‖ ≤ (C+1)*(r:ℝ)^t := by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg r.2.1, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hb) (pow_nonneg r.2.1 _)
    have h1 : Tendsto (fun k => ∑' t, c (φ k) t*(r:ℝ)^t) atTop (𝓝 (∑' t, a t*(r:ℝ)^t)) :=
      tendsto_tsum_of_dominated_convergence hgeo (fun t => (hlim' t).mul_const _)
        (Eventually.of_forall fun k t => hbd _ (hcb _ _) t)
    have h2 : Tendsto (fun k => ∑' t, c (φ k) t*(r:ℝ)^t) atTop (𝓝 (g r)) := by
      have h3 : Tendsto (fun k => (C+1)/W*(1/(((φ k : ℕ):ℝ)+1))) atTop (𝓝 0) := by
        have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa using h4.const_mul ((C+1)/W)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h3)
      obtain ⟨s, hs, hs'⟩ := hcg (φ k) r
      rw [hs.tsum_eq, Real.norm_eq_abs, abs_sub_comm]; exact hs'
    have hsum : Summable fun t => a t*(r:ℝ)^t := Summable.of_norm_bounded hgeo fun t =>
      hbd _ ⟨ge_of_tendsto (hlim' t) (Eventually.of_forall fun k => (hcb _ _).1),
        le_of_tendsto (hlim' t) (Eventually.of_forall fun k => (hcb _ _).2)⟩ t
    rw [tendsto_nhds_unique h2 h1]; exact hsum.hasSum

/-- **Proposition S10.2.** For `W̄ > 0` and `0 ≤ r̄ < 1`: `sup_{0 < δ ≤ 1} ω_∞(δ)/δ < ∞` if and only if `g` agrees on
`[0, r̄]` with a power series whose coefficients are square summable. -/
theorem supp_S10_2_iff (hr : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 < W) (g : C(Icc (0:ℝ) rbar, ℝ)) :
    (∃ C, ∀ δ, 0 < δ → δ ≤ 1 → modulusInf W g δ/δ ≤ C) ↔ ∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧ AgreesWith g a := by
  constructor
  · rintro ⟨C, hC⟩
    exact series_of_parametric hr hr1 hW g C fun δ h0 h1 => (div_le_iff₀ h0).mp (hC δ h0 h1)
  · rintro ⟨a, ha, hag⟩
    refine ⟨(1+2*W/(1-rbar))*Real.sqrt (∑' t, a t^2), fun δ h0 _ => (div_le_iff₀ h0).mpr ?_⟩
    obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).eventually (gt_mem_nhds h0)).exists
    exact (ciInf_le ⟨0, by rintro _ ⟨L, rfl⟩; exact modulus_nonneg hr hW.le L h0.le⟩ L).trans
      (parametric_modulus hr hr1 hW.le ha hag L δ h0 hL.le)

/-- **Proposition S10.2, the cost.** For a square-summable question there is a constant `C`, free of `σ` and `ε`, with
`N_cert(ε; F_g) ≤ ⌈C σ² ε^{-2}⌉` at an observation depth `L ≤ C log(1/ε)`, for every `0 < ε ≤ 1/2`. -/
theorem supp_S10_2_cost (hr : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 < W) (g : C(Icc (0:ℝ) rbar, ℝ)) (a : ℕ → ℝ)
    (ha : Summable fun t => a t^2) (hag : AgreesWith g a) (α : ℝ) (hα0 : 0 < α) (hα : α < 1/2) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ∃ L : ℕ, (L:ℝ) ≤ C*Real.log (1/ε) ∧ ∀ σ2 : ℝ≥0, σ2 ≠ 0 →
      certNumber W g σ2 α L ε ≤ (⌈C*σ2/ε^2⌉₊ : ℕ∞) := by
  have hne : Nonempty (Icc (0:ℝ) rbar) := ⟨⟨0, le_rfl, hr⟩⟩
  set A := Real.sqrt (∑' t, a t^2)
  have h1r : 0 < 1-rbar := by linarith
  -- a rate in `(0, 1)` that bounds `r̄`
  set b := max rbar (1/2)
  have hb0 : 0 < b := lt_of_lt_of_le one_half_pos (le_max_right _ _)
  have hb1 : b < 1 := max_lt hr1 one_half_lt_one
  have hlb : 0 < Real.log (1/b) := Real.log_pos ((one_lt_div hb0).mpr hb1)
  set D := 2*W*(A+1)/(1-rbar)+1
  have hD : 1 < D := by simp only [D]; have : 0 < 2*W*(A+1)/(1-rbar) := by positivity
                        linarith
  set C1 := (Real.log D/Real.log 2+1)/Real.log (1/b)+1/Real.log 2
  set C2 := 4*zq (α/2)^2*(∑' t, a t^2)+1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlD : 0 < Real.log D := Real.log_pos hD
  have hC1 : 0 < C1 := by positivity
  have hs0 : 0 ≤ ∑' t, a t^2 := tsum_nonneg fun _ => sq_nonneg _
  have hC2 : 0 < C2 := by positivity
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun ε h0 h2 => ?_⟩
  have hlog : Real.log 2 ≤ Real.log (1/ε) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ h0]; linarith
  have hlog0 : 0 < Real.log (1/ε) := hl2.trans_le hlog
  set L := ⌈Real.log (D/ε)/Real.log (1/b)⌉₊
  have hDe : 0 < Real.log (D/ε) := Real.log_pos ((one_lt_div h0).mpr (by linarith))
  have hL1 : (L:ℝ) < Real.log (D/ε)/Real.log (1/b)+1 := Nat.ceil_lt_add_one (by positivity)
  have hLpow : b^L ≤ ε/D := by
    have h3 : Real.log (D/ε) ≤ L*Real.log (1/b) := (div_le_iff₀ hlb).mp (Nat.le_ceil _)
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    rw [one_div, Real.log_inv] at h3
    rw [show ε/D = (D/ε)⁻¹ by rw [inv_div], Real.log_inv]; linarith
  refine ⟨L, ?_, fun σ2 hσ => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0.le)
    have h3 : Real.log (D/ε) = Real.log D+Real.log (1/ε) := by
      rw [div_eq_mul_one_div, Real.log_mul (by linarith) (by positivity)]
    have h4 : Real.log D ≤ Real.log D/Real.log 2*Real.log (1/ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hlog hlD.le
    have h5 : 1 ≤ 1/Real.log 2*Real.log (1/ε) := by rw [one_div_mul_eq_div, le_div_iff₀ hl2]; linarith
    calc (L:ℝ) ≤ (Real.log D+Real.log (1/ε))/Real.log (1/b)+1 := by rw [← h3]; exact hL1.le
      _ ≤ (Real.log D/Real.log 2*Real.log (1/ε)+Real.log (1/ε))/Real.log (1/b)+1/Real.log 2*Real.log (1/ε) :=
          add_le_add (div_le_div_of_nonneg_right (by linarith) hlb.le) h5
      _ = _ := by simp only [C1]; ring
  · have htail : tailBound W g a L ≤ ε/2 := by
      have h3 : (⨆ r : Icc (0:ℝ) rbar, |g r-∑ t ∈ Finset.range L, a t*(r:ℝ)^t|) ≤ A*rbar^L/(1-rbar) :=
        ciSup_le fun r => square_tail hr hr1 ha hag L r
      have h4 : rbar^L ≤ ε/D := (pow_le_pow_left₀ hr (le_max_left _ _) L).trans hLpow
      calc W*_ ≤ W*(A*rbar^L/(1-rbar)) := mul_le_mul_of_nonneg_left h3 hW.le
        _ ≤ W*((A+1)*(ε/D)/(1-rbar)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h1r.le) hW.le
            exact mul_le_mul (by linarith) h4 (pow_nonneg hr _) (by have := Real.sqrt_nonneg (∑' t, a t^2); linarith)
        _ = (D-1)/D*(ε/2) := by simp only [D]; field_simp; ring
        _ ≤ 1*(ε/2) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
        _ = _ := one_mul _
    refine iInf₂_le (α := ℕ∞) _ (truncated_certifies hr hW.le g a σ2 hσ α hα0 (by linarith) L L le_rfl ε h0 htail _ ?_)
    refine le_trans ?_ (Nat.le_ceil _)
    have h5 : ∑ t ∈ Finset.range L, a t^2 ≤ ∑' t, a t^2 := ha.sum_le_tsum _ fun _ _ => sq_nonneg _
    have h6 : 4*zq (α/2)^2*(∑ t ∈ Finset.range L, a t^2) ≤ max C1 C2 := by
      refine le_trans ?_ (le_max_right _ _)
      calc _ ≤ 4*zq (α/2)^2*∑' t, a t^2 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := by simp only [C2]; linarith
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc _ = 4*zq (α/2)^2*(∑ t ∈ Finset.range L, a t^2)*σ2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 σ2.2

/-- Two power series that agree on `[0, r̄]`, `r̄ > 0`, have the same coefficients. -/
theorem series_unique (hr : 0 < rbar) {a b : ℕ → ℝ} (ha : AgreesWith g a) (hb : AgreesWith g b) : a = b := by
  set d : ℕ → ℝ := fun t => a t-b t
  have hd (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ rbar) : HasSum (fun t => d t*r^t) 0 := by
    have := (ha ⟨r, h0, h1⟩).sub (hb ⟨r, h0, h1⟩)
    simpa only [d, sub_mul, sub_self] using this
  have hz (m : ℕ) : d m = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      -- the terms beyond `m` are bounded by a fixed multiple of `r^{m+1}`
      have hs := (hd rbar hr.le le_rfl).summable.norm
      set K := ∑' t, ‖d (t+(m+1))*rbar^(t+(m+1))‖/rbar^(m+1)
      have hbound (r : ℝ) (h0 : 0 < r) (h1 : r ≤ rbar) : |d m| ≤ r*K := by
        have h2 := (hasSum_nat_add_iff' (m+1)).mpr (hd r h0.le h1)
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun t ht => by rw [ih t (Finset.mem_range.mp ht), zero_mul],
          zero_add, zero_sub] at h2
        have h3 : Summable fun t => ‖d (t+(m+1))*rbar^(t+(m+1))‖/rbar^(m+1) :=
          ((summable_nat_add_iff (m+1)).mpr hs).div_const _
        have h4 : ‖-(d m*r^m)‖ ≤ r^(m+1)*K := by
          rw [← h2.tsum_eq]
          refine tsum_of_norm_bounded (h3.hasSum.mul_left _) fun t => ?_
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hr.le]
          have h5 : r^t ≤ rbar^t := pow_le_pow_left₀ h0.le h1 t
          have h6 : 0 < rbar^(m+1) := by positivity
          have h7 : r^(t+(m+1)) ≤ rbar^t*r^(m+1) := by
            rw [pow_add r t (m+1)]; exact mul_le_mul_of_nonneg_right h5 (by positivity)
          have h8 : r^(m+1)*(‖d (t+(m+1))‖*rbar^(t+(m+1))/rbar^(m+1)) = ‖d (t+(m+1))‖*(rbar^t*r^(m+1)) := by
            rw [pow_add rbar t (m+1)]; field_simp
          rw [h8]; exact mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
        rw [norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg h0.le, Real.norm_eq_abs] at h4
        have h7 : 0 < r^m := by positivity
        refine le_of_mul_le_mul_right ?_ h7
        calc _ ≤ _ := h4
          _ = _ := by ring
      have hlim : Tendsto (fun n : ℕ => rbar*(1/((n:ℝ)+1))*K) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul rbar |>.mul_const K
        simpa using this
      have h8 : |d m| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => hbound _ (by positivity) (by
        refine mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).mpr ?_)
        linarith [Nat.cast_nonneg (α := ℝ) n]))
      exact abs_nonpos_iff.mp h8
  funext m; have := hz m; simp only [d] at this; linarith

/-- **Proposition S10.2, the last sentence.** When `g` is the power series `∑ b_t r^t` on `[0, r̄]`, `r̄ > 0`, the
condition is `∑ b_t² < ∞`. -/
theorem supp_S10_2_taylor (hr : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < W) (g : C(Icc (0:ℝ) rbar, ℝ)) (b : ℕ → ℝ)
    (hb : AgreesWith g b) :
    (∃ C, ∀ δ, 0 < δ → δ ≤ 1 → modulusInf W g δ/δ ≤ C) ↔ Summable fun t => b t^2 := by
  rw [supp_S10_2_iff hr.le hr1 hW g]
  exact ⟨fun ⟨a, ha, hag⟩ => by rwa [← series_unique hr hag hb], fun h => ⟨b, h, hb⟩⟩

end Questions

/-! ### Corollary S10.3 -/

/-- **Corollary S10.3.** `K = L + 1 ≥ 2` groups of total weight `W`, memories in a window of half-width `d = Δη` around
`c ∈ (0,1)`. There are a fraction `φ₀ > 0` of the total weight and constants `c₀, d₀ > 0`, free of `ε`, `σ`, `Δη` and
the depth, such that for every accuracy `0 < ε ≤ σ ‖a‖₂ √(8 log(1/α))` and every large enough depth `T` of the tap
experiment: the experiments needed to recover the weights within `φ₀ W` over any class that contains the two
populations of the hard pair (infinite if no number suffices) are at least `c₀ ε² (Δη)^{-(4K-2)}` times those needed to
certify `F_g` within `ε`; and the certifying count is positive and at most `⌈8 σ² ‖a‖₂² log(1/α)/ε²⌉`. -/
theorem supp_S10_3 (L : ℕ) (hL : 1 ≤ L) (W c : ℝ) (hc : 0 < c) (hc1 : c < 1) (hW : 0 < W) (a : ℕ → ℝ)
    (ha : Summable fun t => a t^2) (Wbar rbar : ℝ) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (α : ℝ) (hα0 : 0 < α)
    (hα : α < 1/2) :
    ∃ φ0 > 0, ∃ c0 ≥ 0, ∃ d0 > 0, (0 < ∑' t, a t^2 → 0 < c0) ∧ ∀ (σ2 : ℝ≥0) (ε : ℝ), σ2 ≠ 0 → 0 < ε →
      ε ≤ Real.sqrt σ2*Real.sqrt (∑' t, a t^2)*Real.sqrt (8*Real.log (1/α)) → ∃ T0, ∀ T ≥ T0, ∀ d, 0 < d → d ≤ d0 →
        ∀ P : Set ((Fin (L+1) → ℝ) × (ℕ → ℝ)), (pairWeightA L W, pairTapsA L W c d) ∈ P →
          (pairWeightB L W, pairTapsB L W c d) ∈ P →
          ENNReal.ofReal (c0*ε^2/d^(4*(L+1)-2))*
              (Paper1Revision62.minCertCount T σ2 (fun k => ∑' t, a t*k t) ε α (tapEnvelope Wbar rbar) : ℝ≥0∞) ≤
            Paper1Revision62.minRecoveryCountE T L σ2 (φ0*W) α P ∧
          0 < Paper1Revision62.minCertCount T σ2 (fun k => ∑' t, a t*k t) ε α (tapEnvelope Wbar rbar) ∧
          Paper1Revision62.minCertCount T σ2 (fun k => ∑' t, a t*k t) ε α (tapEnvelope Wbar rbar) ≤
            certCountParam σ2 (∑' t, a t^2) α ε := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log (1/α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hS0 : 0 ≤ ∑' t, a t^2 := tsum_nonneg fun _ => sq_nonneg _
  have h12 : 0 < 1-2*α := by linarith
  have hc' : 0 < (1-c)/2 := by linarith
  refine ⟨L/4^L/2, by positivity, (1-2*α)^2*((1-c)/2)^(4*L+4)/(16*W^2*(∑' t, a t^2)*Real.log (1/α)), by positivity,
    (1-c)/2, hc', fun h => by positivity, fun σ2 ε hσ hε hεσ => ?_⟩
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  have hSpos : 0 < ∑' t, a t^2 := by
    refine lt_of_le_of_ne hS0 fun h => ?_
    rw [← h, Real.sqrt_zero, mul_zero, zero_mul] at hεσ; linarith
  have hεσ2 : ε^2 ≤ 8*σ2*(∑' t, a t^2)*Real.log (1/α) := by
    have h1 := pow_le_pow_left₀ hε.le hεσ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ'.le, Real.sq_sqrt hS0, Real.sq_sqrt (by positivity)] at h1
    linarith
  -- depth
  have hA : ∀ᶠ T in atTop, 0 < ∑ t ∈ Finset.range T, a t^2 := ha.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hSpos)
  have hbias : ∀ᶠ T in atTop, Wbar*Real.sqrt (∑' t, a t^2)*rbar^T/(1-rbar) ≤ ε/2 := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (Wbar*Real.sqrt (∑' t, a t^2))).div_const (1-rbar)
    rw [mul_zero, zero_div] at h1
    exact (h1.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h => h.le
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hA.and hbias)
  refine ⟨T0, fun T hT d hd hdd P hPA hPB => ?_⟩
  obtain ⟨hA', hT'⟩ := hT0 T hT
  have hφ : (L:ℝ)/4^L/2 < L/4^L := half_lt_self (by positivity)
  have h1 := Paper1Revision62.sep_minimal_counts_ext L W c d hc.le hd hdd hW a ha Wbar rbar hr0 hr1 σ2 hσ ε α _ hε hα0
    hα hφ T hT' hA' hεσ2 P hPA hPB
  have hlarge : 8*σ2*(∑' t, a t^2)*Real.log (1/α)/ε^2 ≤ certCountParam σ2 (∑' t, a t^2) α ε := Nat.le_ceil _
  have hpos : 0 < certCountParam σ2 (∑' t, a t^2) α ε := Nat.ceil_pos.mpr (by positivity)
  have hcert := certifies_parametric a ha Wbar rbar hr0 hr1 σ2 hσ ε α hε hα0 T hT' hA' _ hpos hlarge
  obtain ⟨c1, -, c3⟩ := Paper1Revision62.minCertCount_spec T σ2 (fun k => ∑' t, a t*k t) ε α (tapEnvelope Wbar rbar) _
    hpos hcert
  refine ⟨by rw [show 4*(L+1)-2 = 4*L+2 by omega]; exact h1, c1, c3⟩

end Paper1Revision95D
