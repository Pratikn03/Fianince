import PublicationRevision45c
import PublicationRevision47c
import PublicationRevision86b

/-!
# Paper 1, Revision 95a1: two populations, one passive record

General facts about two finitely supported positive populations with the same persistence `a` and impact `κ`, both with
feedback budget at most `1 - m`. Everything is stated for records of `Paper1Revision86.PassiveProcess`, a stationary
solution of the closed loop, or for the law of such a record.

* `pair_rate`: the divergence rate per observation exists; upper and lower bound from the kernel gap; the bound for
  every record length.
* `pair_test`: every test of a record of length `n`.
* `pair_exponents`: Stein's lemma, the Chernoff information and the minimax error for the fixed pair.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision39 Paper1Revision40 Paper1Revision41 Paper1Revision45
  Paper1Revision47 Paper1Revision82 Paper1Revision84 Paper1Revision85 Paper1Revision86

/-- Passive processes driven by i.i.d. `N(0, σ)` news: the standing description of one observed economy. -/
def PassiveEconomy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ)
    (σ : ℝ≥0) (x : ℤ → Ω → ℝ) : Prop :=
  ∃ e : ℤ → Ω → ℝ, PassiveProcess P s w r a κ e x ∧ GaussianShocks P e σ

/-- The population hypotheses: positive weights, memory rates in `[0, b]`, feedback budget at most `1 - m`. -/
def InClass {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ b m : ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ w i) ∧ (∀ i ∈ s, r i ∈ Icc 0 b) ∧ a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι}
  {w r : ι → ℝ} {a κ b m : ℝ}

theorem economy_law {σ : ℝ≥0} {x : ℤ → Ω → ℝ} (h : PassiveEconomy P s w r a κ σ x) (hσ : 0 < σ) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hm : 0 < m) (hb1 : b < 1) (hc : InClass s w r a κ b m) (n : ℕ) (o : ℤ) :
    P.map (errorRecord x n o) = recordLaw n (response s w r a κ) σ := by
  obtain ⟨e, h1, h2⟩ := h
  exact passive_record_law h1 hσ h2 ha hκ hm hb1 hc.1 hc.2.1 hc.2.2 _ response_zero response_step n o

omit [IsProbabilityMeasure P] in
theorem economy_aemeasurable {σ : ℝ≥0} {x : ℤ → Ω → ℝ} (h : PassiveEconomy P s w r a κ σ x) (n : ℕ) (o : ℤ) :
    AEMeasurable (errorRecord x n o) P := by
  obtain ⟨e, h1, -⟩ := h
  exact passive_record_aemeasurable h1 n o

/-- Such an economy exists on every space that carries i.i.d. Gaussian news. -/
theorem economy_exists {σ : ℝ≥0} {e : ℤ → Ω → ℝ} (he : GaussianShocks P e σ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hb1 : b < 1) (hc : InClass s w r a κ b m) : ∃ x, PassiveEconomy P s w r a κ σ x := by
  obtain ⟨x, hx⟩ := passiveProcess_exists he ha hκ hm hb1 hc.1 hc.2.1 hc.2.2
  exact ⟨x, e, hx, he⟩

omit [MeasurableSpace Ω] in
theorem class_stable (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hm : 0 < m) (hb1 : b < 1) (hc : InClass s w r a κ b m) :
    StableTaps (passiveAR s w r a κ) (response s w r a κ) m :=
  stableTaps_of_passive s w r a κ m b ha hκ hm hb1 hc.1 hc.2.1 hc.2.2 _ response_zero response_step

end Law

instance circleFact : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The reciprocal polynomial of an autoregression. -/
noncomputable def recip (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => -φ j

theorem recip_reciprocal (φ ψ : ℕ → ℝ) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k)) : CurrentMM.IsReciprocal (recip φ) ψ := by
  intro n
  cases n with
  | zero => simp [recip, h0]
  | succ n =>
    rw [Finset.sum_range_succ', ite_eq_right (by omega)]
    simp only [recip, Nat.sub_zero, one_mul, Nat.add_sub_add_right, neg_mul, Finset.sum_neg_distrib]
    rw [hrec n]; ring

theorem recip_mass {φ ψ : ℕ → ℝ} {m : ℝ} (h : StableTaps φ ψ m) (N : ℕ) :
    ∑ j ∈ Finset.range N, |recip φ (j+1)| ≤ 1-m := by
  simp only [recip, abs_neg]
  exact (h.summable.sum_le_tsum _ fun _ _ => norm_nonneg _).trans h.budget

/-- The divergence rate of two stationary autoregressions, as an integral of their spectra. -/
noncomputable def whittleRate (ψ₁ ψ₀ : ℕ → ℝ) (σ : ℝ) : ℝ :=
  (1/2)*∫ x, (filterSymbol ψ₁ σ x/filterSymbol ψ₀ σ x-1-Real.log (filterSymbol ψ₁ σ x/filterSymbol ψ₀ σ x))
    ∂(AddCircle.haarAddCircle (T := 2*Real.pi))

/-- The Chernoff information of two stationary autoregressions. -/
noncomputable def chernoffC (ψ₀ ψ₁ : ℕ → ℝ) (σ : ℝ) : ℝ :=
  chernoffInfo (filterSymbol (T := 2*Real.pi) ψ₀ σ) (filterSymbol ψ₁ σ)

section Pair

variable {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'} {w r : ι → ℝ} {w' r' : ι' → ℝ} {a κ b b' m : ℝ}

theorem ar_gap (j : ℕ) : passiveAR s w r a κ j-passiveAR s' w' r' a κ j =
    κ*(kernelTap s w r j-kernelTap s' w' r' j) := by
  unfold passiveAR; ring

/-- **The divergence of two passive records.** `L` bounds the total gap of the two kernels, `J` is the first lag at
which they can differ. -/
theorem pair_rate (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hb : b < 1) (hb' : b' < 1) (hc : InClass s w r a κ b m)
    (hc' : InClass s' w' r' a κ b' m) {σ : ℝ} (hσ : 0 < σ) (J : ℕ)
    (hz : ∀ j < J, kernelTap s w r j = kernelTap s' w' r' j) (L : ℝ)
    (hL : ∀ N, ∑ j ∈ Finset.range N, |kernelTap s w r j-kernelTap s' w' r' j| ≤ L) :
    Tendsto (fun n : ℕ => (klDiv (recordLaw n (response s w r a κ) σ) (recordLaw n (response s' w' r' a κ) σ)).toReal/
      (n:ℝ)) atTop (𝓝 (whittleRate (response s w r a κ) (response s' w' r' a κ) σ)) ∧
    whittleRate (response s w r a κ) (response s' w' r' a κ) σ ≤ 512/m^10*(κ*L)^2 ∧
    ((κ*L)^2 ≤ m^2*(κ*|kernelTap s w r J-kernelTap s' w' r' J|)/2 →
      m^2/64*(κ*(kernelTap s w r J-kernelTap s' w' r' J))^2 ≤
        whittleRate (response s w r a κ) (response s' w' r' a κ) σ) ∧
    ∀ n : ℕ, klDiv (recordLaw n (response s w r a κ) σ) (recordLaw n (response s' w' r' a κ) σ) ≤
      ENNReal.ofReal (512/m^10*n*(κ*L)^2) := by
  have h1 := class_stable ha hκ.le hm hb hc
  have h0 := class_stable ha hκ.le hm hb' hc'
  set φ₁ := passiveAR s w r a κ
  set φ₀ := passiveAR s' w' r' a κ
  have hdsum : Summable (fun j => ‖φ₁ j-φ₀ j‖) :=
    (h1.summable.add h0.summable).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hl1 : (∑' j, ‖φ₁ j-φ₀ j‖) ≤ κ*L := by
    refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_
    simp only [φ₁, φ₀, ar_gap, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hL N) hκ.le
  have hl0 : 0 ≤ ∑' j, ‖φ₁ j-φ₀ j‖ := tsum_nonneg fun _ => norm_nonneg _
  have h2 : (∑' j, (φ₁ j-φ₀ j)^2) ≤ (κ*L)^2 :=
    (tsum_sq_le_sq_tsum' (fun j => φ₁ j-φ₀ j) hdsum).2.trans (pow_le_pow_left₀ hl0 hl1 2)
  have hbnd := ar_whittle_rate_bounds (T := 2*Real.pi) φ₀ _ φ₁ _ m σ hm hσ h0.summable h0.response h1.summable
    h1.response h0.budget h1.budget h0.zero h1.zero h0.step h1.step (J+1) (by omega)
    (fun i hi => by simp only [φ₁, φ₀, passiveAR]; rw [hz i (by omega)])
  simp only [Nat.add_sub_cancel] at hbnd
  obtain ⟨g1, g2, g3⟩ := hbnd
  refine ⟨g1, g3.trans (mul_le_mul_of_nonneg_left h2 (by positivity)), fun hs => ?_, fun n => ?_⟩
  · have h3 := g2 ((pow_le_pow_left₀ hl0 hl1 2).trans (by simpa only [φ₁, φ₀, ar_gap, abs_mul, abs_of_pos hκ] using hs))
    simp only [φ₁, φ₀, ar_gap] at h3
    exact h3
  · refine (stationary_ar_record_kl_le φ₁ _ φ₀ _ m σ hm hσ h1.summable h1.response h0.summable h0.response h1.budget
      h0.budget h1.zero h0.zero h1.step h0.step n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Tests of one passive record.** Both errors at most `1/4`, or any error levels with sum at most one. -/
theorem pair_test (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hb : b < 1) (hb' : b' < 1) (hc : InClass s w r a κ b m)
    (hc' : InClass s' w' r' a κ b' m) {σ : ℝ≥0} (hσ : 0 < σ) (L : ℝ)
    (hL : ∀ N, ∑ j ∈ Finset.range N, |kernelTap s w r j-kernelTap s' w' r' j| ≤ L)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {x : ℤ → Ω → ℝ} {x' : ℤ → Ω' → ℝ} (hx : PassiveEconomy P s w r a κ σ x)
    (hx' : PassiveEconomy P' s' w' r' a κ σ x') (o o' : ℤ) (n : ℕ) (α β : ℝ) (hab : α+β ≤ 1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) (h1 : P.real {ω | errorRecord x n o ω ∈ A} ≤ α)
    (h2 : P'.real {ω | errorRecord x' n o' ω ∉ A} ≤ β) : 2*(1-α-β)^2 ≤ 512/m^10*n*(κ*L)^2 := by
  have hkl := (pair_rate ha hκ hm hb hb' hc hc' (σ := σ) (by exact_mod_cast hσ) 0 (by simp) L hL).2.2.2 n
  have e1 : (recordLaw n (response s w r a κ) σ).real A ≤ α := by
    rw [← economy_law hx hσ ha hκ.le hm hb hc n o, measureReal_def,
      Measure.map_apply_of_aemeasurable (economy_aemeasurable hx n o) hA]; exact h1
  have e2 : (recordLaw n (response s' w' r' a κ) σ).real Aᶜ ≤ β := by
    rw [← economy_law hx' hσ ha hκ.le hm hb' hc' n o', measureReal_def,
      Measure.map_apply_of_aemeasurable (economy_aemeasurable hx' n o') hA.compl]; exact h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((CurrentMM.p1_test_error_kl_lower_bound_general _ _ hA α β hab e1 e2).trans hkl)

/-- **Error exponents for one fixed pair of passive records.** The null is `(w', r')`, the alternative `(w, r)`; the
budget of both is at most `S`, and `B = ((1+S)/(1-S))²`. Stein's lemma with the exact exponent; the bracket of the
Chernoff information; the converse for every test; the likelihood-ratio test; the limit of the minimax error. -/
theorem pair_exponents (ha : 0 ≤ a) (hκ : 0 < κ) (S : ℝ) (hS : S < 1) (hb : b < 1) (hb' : b' < 1)
    (hc : InClass s w r a κ b (1-S)) (hc' : InClass s' w' r' a κ b' (1-S)) {σ : ℝ} (hσ : 0 < σ) :
    let ψ₁ := response s w r a κ
    let ψ₀ := response s' w' r' a κ
    let I := whittleRate ψ₁ ψ₀ σ
    let C := chernoffC ψ₀ ψ₁ σ
    let B := ((1+S)/(1-S))^2
    (∀ α, 0 < α → α < 1 →
      Tendsto (fun n : ℕ => -Real.log (steinOpt (recordLaw n ψ₀ σ) (recordLaw n ψ₁ σ) α)/n) atTop (𝓝 I)) ∧
    I/(2*B*(B+1)^2) ≤ C ∧ C ≤ I ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n*(C+ε))) ≤ max ((recordLaw n ψ₀ σ).real E) ((recordLaw n ψ₁ σ).real Eᶜ)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (recordLaw n ψ₀ σ).real {y | 0 ≤ llrStat (covarianceSection n (innovationCovariance ψ₀ σ))
        (covarianceSection n (innovationCovariance ψ₁ σ)) y} ≤ Real.exp (-(n*(C-ε))) ∧
      (recordLaw n ψ₁ σ).real {y | llrStat (covarianceSection n (innovationCovariance ψ₀ σ))
        (covarianceSection n (innovationCovariance ψ₁ σ)) y < 0} ≤ Real.exp (-(n*(C-ε)))) ∧
    Tendsto (fun n : ℕ => -Real.log (minimaxError (recordLaw n ψ₀ σ) (recordLaw n ψ₁ σ))/n) atTop (𝓝 C) := by
  intro ψ₁ ψ₀ I C B
  have h1 := class_stable ha hκ.le (by linarith) hb hc
  have h0 := class_stable ha hκ.le (by linarith) hb' hc'
  have m1 := recip_mass h1
  have m0 := recip_mass h0
  simp only [sub_sub_cancel] at m1 m0
  have r1 := recip_reciprocal _ _ h1.zero h1.step
  have r0 := recip_reciprocal _ _ h0.zero h0.step
  have hS0 : 0 ≤ S := by simpa using m0 0
  have hlr := stable_filter_lr_exponents (T := 2*Real.pi) (recip (passiveAR s' w' r' a κ)) ψ₀
    (recip (passiveAR s w r a κ)) ψ₁ S σ hS hσ rfl rfl m0 m1 h0.response h1.response r0 r1
  have hb₀ x := (filterSymbol_band (T := 2*Real.pi) _ ψ₀ S σ hS hσ rfl m0 h0.response r0 x).1
  have hb₁ x := (filterSymbol_band (T := 2*Real.pi) _ ψ₁ S σ hS hσ rfl m1 h1.response r1 x).1
  have hm : 0 < σ/(1+S)^2 := by positivity
  have ev₀ := filterSymbol_even (T := 2*Real.pi) ψ₀ σ h0.response
  have ev₁ := filterSymbol_even (T := 2*Real.pi) ψ₁ σ h1.response
  have hci := continuous_symbol_chernoff_info (filterSymbol (T := 2*Real.pi) ψ₀ σ) (filterSymbol ψ₁ σ)
      ev₀ ev₁ hm hb₀ hb₁
  have hcv := continuous_symbol_chernoff_converse (filterSymbol (T := 2*Real.pi) ψ₀ σ) (filterSymbol ψ₁ σ)
      ev₀ ev₁ hm hb₀
    hb₁
  have hex := continuous_symbol_chernoff_exact (filterSymbol (T := 2*Real.pi) ψ₀ σ) (filterSymbol ψ₁ σ)
      ev₀ ev₁ hm hb₀ hb₁
  have hB : σ/(1-S)^2/(σ/(1+S)^2) = B := by
    have : (0:ℝ) < 1-S := by linarith
    simp only [B]; field_simp
  rw [hB] at hci
  obtain ⟨c1, c2, -, c3⟩ := hci
  simp only [filter_toeplitzSection ψ₀ σ h0.response, filter_toeplitzSection ψ₁ σ h1.response] at c3 hcv hex
  exact ⟨fun α h h' => stein_exponent_limit _ _ I _ hlr.1 α h h', c1, c2, hcv, c3, hex.2⟩

end Pair

end Paper1Revision95A
