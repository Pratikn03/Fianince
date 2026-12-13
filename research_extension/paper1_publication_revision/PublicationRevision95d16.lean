import CurrentProofs.Paper1Identification
import CurrentProofs.Paper1UnknownPrimitives
import PublicationRevision88
import PublicationRevision95d10
import PublicationRevision95d14

/-!
# Paper 1, Revision 95D, part 16: Proposition T21.1(i) and (ii)

`φ` are the autoregressive coefficients of the pricing error at fixed impact. An economy is a persistence `a ≥ 0` and a
finite population with nonnegative (impact-weighted) weights and memory rates in `[0, 1)`; its coefficients are
`passiveAR` with the impact absorbed in the weights.

* `appendix_T21_1_i_compatible`, `_bound`, `_interval`, `_law`: part (i).
* `appendix_T21_1_ii_bound`, `appendix_T21_1_ii_unbounded`: part (ii).
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open CurrentMM (mergedWeight p1_thm_merged_measure_identified p1_mergedWeight_mul_rate
  p1_weighted_sum_eq_of_mergedWeight_eq)
open Paper1Revision40 (passiveAR kernelTap)
open Paper1Revision84 (GaussianShocks errorRecord)
open Paper1Revision86 (PassiveProcess passive_record_law stableTaps_of_passive response response_zero response_step)

/-! ### Part (i) -/

section Fixed

/-- The coefficients `φ` come from an economy with persistence `a`. -/
def CompatibleCarry (φ : ℕ → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ (n : ℕ) (w r : Fin n → ℝ), (∀ i, 0 ≤ w i ∧ r i ∈ Ico (0:ℝ) 1) ∧ φ = passiveAR Finset.univ w r a 1

/-- The data of Section T21: positive atoms `c_i` at positive memory rates `r_i`, at least one, and the remaining mass
`a' = φ_0 - ∑ c_i` at zero, which is nonnegative. -/
structure PriceLaw {K : ℕ} (φ : ℕ → ℝ) (c r : Fin K → ℝ) : Prop where
  atom : ∀ i, 0 < c i
  rate : ∀ i, r i ∈ Ioo (0:ℝ) 1
  some : 0 < K
  taps : ∀ j, 1 ≤ j → φ j = ∑ i, c i*r i^j
  zero : 0 ≤ φ 0-∑ i, c i

variable {K : ℕ} {φ : ℕ → ℝ} {c r : Fin K → ℝ}

/-- **Proposition T21.1(i), the compatible persistences** are exactly the points of `[0, a']`, `a' = φ_0 - ∑ c_i`. -/
theorem appendix_T21_1_i_compatible (h : PriceLaw φ c r) (a : ℝ) :
    CompatibleCarry φ a ↔ a ∈ Icc 0 (φ 0-∑ i, c i) := by
  constructor
  · rintro ⟨ha, n, w, ρ, hw, hφ⟩
    refine ⟨ha, ?_⟩
    have h0 : φ 0 = a+∑ i, w i := by rw [hφ]; unfold passiveAR kernelTap; simp
    have hj (j : ℕ) (hj : 1 ≤ j) : φ j = ∑ i, w i*ρ i^j := by
      rw [hφ]; unfold passiveAR kernelTap; rw [ite_eq_right (by omega)]; ring
    -- the positive atoms are identified by the higher coefficients
    have hk (m : ℕ) : ∑ i, w i*ρ i*ρ i^m = ∑ i, c i*r i*r i^m := by
      have := (hj (m+1) (by omega)).symm.trans (h.taps (m+1) (by omega))
      calc _ = ∑ i, w i*ρ i^(m+1) := Finset.sum_congr rfl fun i _ => by ring
        _ = _ := this
        _ = _ := Finset.sum_congr rfl fun i _ => by ring
    have hm := p1_thm_merged_measure_identified Finset.univ Finset.univ ρ (fun i => w i*ρ i) r (fun i => c i*r i) hk
    have hg := p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ ρ _ r _ (fun z => z⁻¹) hm
    have e1 : ∑ i, c i*r i*(r i)⁻¹ = ∑ i, c i := Finset.sum_congr rfl fun i _ => by
      rw [mul_assoc, mul_inv_cancel₀ (h.rate i).1.ne', mul_one]
    have e2 : ∑ i, w i*ρ i*(ρ i)⁻¹ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by
      by_cases h' : ρ i = 0
      · rw [h']; simp [(hw i).1]
      · rw [mul_assoc, mul_inv_cancel₀ h', mul_one]
    rw [hg, e1] at e2
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨h0, K+1, Fin.cons (φ 0-∑ i, c i-a) c, Fin.cons 0 r, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact ⟨by linarith, le_rfl, zero_lt_one⟩
      · simp only [Fin.cons_succ]; exact ⟨(h.atom i).le, (h.rate i).1.le, (h.rate i).2⟩
    · funext j
      unfold passiveAR kernelTap
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp; ring
      · rw [h.taps j hj, ite_eq_right (by omega), zero_pow (by omega)]; ring

/-- **Proposition T21.1(i), the bound from three coefficients**: `a' ≤ φ_0 - φ_1²/φ_2` (and `φ_2 > 0`, as there is an
atom at a positive rate). -/
theorem appendix_T21_1_i_bound (h : PriceLaw φ c r) : 0 < φ 2 ∧ φ 0-∑ i, c i ≤ φ 0-φ 1^2/φ 2 := by
  have h2 : 0 < φ 2 := by
    rw [h.taps 2 (by norm_num)]
    exact Finset.sum_pos (fun i _ => mul_pos (h.atom i) (pow_pos (h.rate i).1 2)) ⟨⟨0, h.some⟩, Finset.mem_univ _⟩
  refine ⟨h2, sub_le_sub_left ?_ _⟩
  rw [div_le_iff₀ h2, h.taps 1 le_rfl, h.taps 2 (by norm_num)]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (c i)) fun i => Real.sqrt (c i)*r i
  have e1 : ∑ i, Real.sqrt (c i)*(Real.sqrt (c i)*r i) = ∑ i, c i*r i^1 := Finset.sum_congr rfl fun i _ => by
    rw [← mul_assoc, Real.mul_self_sqrt (h.atom i).le, pow_one]
  have e2 : ∑ i, Real.sqrt (c i)^2 = ∑ i, c i := Finset.sum_congr rfl fun i _ => Real.sq_sqrt (h.atom i).le
  have e3 : ∑ i, (Real.sqrt (c i)*r i)^2 = ∑ i, c i*r i^2 := Finset.sum_congr rfl fun i _ => by
    rw [mul_pow, Real.sq_sqrt (h.atom i).le]
  rwa [e1, e2, e3] at h3

/-- **Proposition T21.1(i), the interval of budgets.** The budget `S = ∑_j φ_j` is fixed by the law, and after the
cut `θ` the budget of the economy with persistence `a` is `a + θ (S - a) = θ S + (1-θ) a`. If only `a ∈ [a_lo, a_hi]`
is known, `0 ≤ a_lo ≤ a'`, the budgets compatible with the record fill
`[θ S + (1-θ) a_lo, θ S + (1-θ) min(a_hi, a')]`; they are all at most `s̄` if and only if the upper end is. -/
theorem appendix_T21_1_i_interval (h : PriceLaw φ c r) (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) (alo ahi : ℝ) (h0 : 0 ≤ alo)
    (h1 : alo ≤ ahi) (h2 : alo ≤ φ 0-∑ i, c i) :
    let S := ∑' j, φ j
    (∀ (a : ℝ) (n : ℕ) (w ρ : Fin n → ℝ), (∀ i, 0 ≤ w i ∧ ρ i ∈ Ico (0:ℝ) 1) → φ = passiveAR Finset.univ w ρ a 1 →
        S = a+∑ i, w i/(1-ρ i) ∧ a+∑ i, θ*w i/(1-ρ i) = θ*S+(1-θ)*a) ∧
      {B | ∃ a ∈ Icc alo ahi, CompatibleCarry φ a ∧ B = θ*S+(1-θ)*a} =
        Icc (θ*S+(1-θ)*alo) (θ*S+(1-θ)*min ahi (φ 0-∑ i, c i)) ∧
      ∀ sbar, (∀ a ∈ Icc alo ahi, CompatibleCarry φ a → θ*S+(1-θ)*a ≤ sbar) ↔
        θ*S+(1-θ)*min ahi (φ 0-∑ i, c i) ≤ sbar := by
  intro S
  have hθ1 : 0 < 1-θ := by linarith [hθ.2]
  have hmem (a : ℝ) : (a ∈ Icc alo ahi ∧ CompatibleCarry φ a) ↔ a ∈ Icc alo (min ahi (φ 0-∑ i, c i)) := by
    rw [appendix_T21_1_i_compatible h]
    simp only [mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨b1, b2⟩, b3, b4⟩; exact ⟨b1, b2, b4⟩
    · rintro ⟨b1, b2, b4⟩; exact ⟨⟨b1, b2⟩, h0.trans b1, b4⟩
  refine ⟨fun a n w ρ hw hφ => ?_, ?_, fun sbar => ⟨fun hB => ?_, fun hB a ha hc => ?_⟩⟩
  · have hs := Paper1Revision40.passive_ar_hasSum Finset.univ w ρ a 1 fun i _ =>
      ⟨⟨(hw i).2.1, (hw i).2.2.le⟩, (hw i).2.2⟩
    rw [← hφ, one_mul] at hs
    have hS : S = a+∑ i, w i/(1-ρ i) := hs.tsum_eq
    refine ⟨hS, ?_⟩
    rw [hS]
    have : ∑ i, θ*w i/(1-ρ i) = θ*∑ i, w i/(1-ρ i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [this]; ring
  · ext B
    constructor
    · rintro ⟨a, ha, hc, rfl⟩
      obtain ⟨b1, b2⟩ := (hmem a).mp ⟨ha, hc⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨b1, b2⟩
      have hB : B = θ*S+(1-θ)*((B-θ*S)/(1-θ)) := by rw [mul_div_cancel₀ _ hθ1.ne']; ring
      have hc : (B-θ*S)/(1-θ) ∈ Icc alo (min ahi (φ 0-∑ i, c i)) := by
        constructor
        · rw [le_div_iff₀ hθ1]; linarith
        · rw [div_le_iff₀ hθ1]; linarith
      obtain ⟨b3, b4⟩ := (hmem _).mpr hc
      exact ⟨_, b3, b4, hB⟩
  · obtain ⟨b3, b4⟩ := (hmem _).mpr ⟨le_min h1 h2, le_rfl⟩
    exact hB _ b3 b4
  · obtain ⟨b1, b2⟩ := (hmem a).mp ⟨ha, hc⟩
    nlinarith

/-- **The record and the coefficients.** For stationary passive records with Gaussian news of positive variance, two
economies have the same law of every record if and only if they have the same coefficients `φ` and the same news
variance. So "compatible with the law of the record" means compatible with `φ`. -/
theorem appendix_T21_1_i_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') (w r : ι → ℝ)
    (w' r' : ι' → ℝ) (a a' κ κ' m b : ℝ) (σ σ' : ℝ≥0) (hσ : 0 < σ) (hσ' : 0 < σ') (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hm : 0 < m) (hb1 : b < 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ s', 0 ≤ w' i)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hr' : ∀ i ∈ s', r' i ∈ Icc 0 b) (hS : a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m)
    (hS' : a'+κ'*∑ i ∈ s', w' i/(1-r' i) ≤ 1-m) {e x : ℤ → Ω → ℝ} {e' x' : ℤ → Ω' → ℝ}
    (hp : PassiveProcess P s w r a κ e x) (hp' : PassiveProcess P' s' w' r' a' κ' e' x') (he : GaussianShocks P e σ)
    (he' : GaussianShocks P' e' σ') :
    (∀ (n : ℕ) (o : ℤ), P.map (errorRecord x n o) = P'.map (errorRecord x' n o)) ↔
      passiveAR s w r a κ = passiveAR s' w' r' a' κ' ∧ σ = σ' := by
  have hst := stableTaps_of_passive s w r a κ m b ha hκ hm hb1 hw hr hS _ response_zero response_step
  have hst' := stableTaps_of_passive s' w' r' a' κ' m b ha' hκ' hm hb1 hw' hr' hS' _ response_zero response_step
  have l1 := passive_record_law hp hσ he ha hκ hm hb1 hw hr hS _ response_zero response_step
  have l2 := passive_record_law hp' hσ' he' ha' hκ' hm hb1 hw' hr' hS' _ response_zero response_step
  constructor
  · intro h
    have hγ := Paper1Revision88.covariance_of_record_laws (σ := σ) (σ' := σ') σ.2 σ'.2 hst.response hst'.response
      fun n => by
        have := h n 0
        rw [l1, l2] at this; exact this
    obtain ⟨h1, h2, -⟩ := Paper1Revision88.taps_identified ⟨hst.summable, hst.response, hst.zero, hst.step⟩
      ⟨hst'.summable, hst'.response, hst'.zero, hst'.step⟩ (by exact_mod_cast hσ') hγ
    exact ⟨h2, by exact_mod_cast h1⟩
  · rintro ⟨h1, h2⟩ n o
    rw [l1, l2, h2]; unfold response; rw [h1]

end Fixed

/-! ### Part (ii) -/

section Spacing

open Polynomial

/-- The sum of the absolute values of the coefficients up to degree `N`. -/
noncomputable def coefSum (N : ℕ) (p : ℝ[X]) : ℝ := ∑ j ∈ Finset.range (N+1), |p.coeff j|

/-- A polynomial with constant coefficient one that vanishes at given points of `[ε, ∞)`, with a bound on its
coefficients. -/
theorem vanishing_poly (ε : ℝ) (hε : 0 < ε) (l : List ℝ) (hl : ∀ ρ ∈ l, ε ≤ ρ) :
    ∃ p : ℝ[X], p.natDegree ≤ l.length ∧ p.coeff 0 = 1 ∧ (∀ ρ ∈ l, p.eval ρ = 0) ∧
      coefSum l.length p ≤ (1+1/ε)^l.length := by
  induction l with
  | nil => exact ⟨1, by simp, by simp, by simp, by simp [coefSum]⟩
  | cons ρ l ih =>
    obtain ⟨p, h1, h2, h3, h4⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hρ : ε ≤ ρ := hl ρ List.mem_cons_self
    have hρ0 : 0 < ρ := hε.trans_le hρ
    have hdeg : (p*(1-C ρ⁻¹*X)).natDegree ≤ l.length+1 := by
      refine natDegree_mul_le.trans (add_le_add h1 ?_)
      compute_degree
    have hco (j : ℕ) : (p*(1-C ρ⁻¹*X)).coeff (j+1) = p.coeff (j+1)-ρ⁻¹*p.coeff j := by
      rw [mul_sub, mul_one, coeff_sub, show p*(C ρ⁻¹*X) = C ρ⁻¹*p*X by ring, coeff_mul_X, coeff_C_mul]
    have hc0 : (p*(1-C ρ⁻¹*X)).coeff 0 = p.coeff 0 := by simp [mul_coeff_zero]
    refine ⟨p*(1-C ρ⁻¹*X), by simpa using hdeg, by rw [hc0, h2], fun x hx => ?_, ?_⟩
    · rw [eval_mul]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hρ0.ne']
      · rw [h3 x hx, zero_mul]
    · have htop : p.coeff (l.length+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hsum : coefSum (l.length+1) (p*(1-C ρ⁻¹*X)) ≤ (1+ρ⁻¹)*coefSum l.length p := by
        unfold coefSum
        rw [Finset.sum_range_succ']
        simp only [hc0, hco]
        have e1 : ∀ j ∈ Finset.range (l.length+1), |p.coeff (j+1)-ρ⁻¹*p.coeff j| ≤ |p.coeff (j+1)|+ρ⁻¹*|p.coeff j| :=
          fun j _ => (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (inv_pos.mpr hρ0)])
        have e2 : ∑ j ∈ Finset.range (l.length+1), |p.coeff (j+1)|+|p.coeff 0| =
            ∑ j ∈ Finset.range (l.length+1), |p.coeff j| := by
          rw [← Finset.sum_range_succ' (fun j => |p.coeff j|), Finset.sum_range_succ, htop, abs_zero, add_zero]
        calc _ ≤ ∑ j ∈ Finset.range (l.length+1), (|p.coeff (j+1)|+ρ⁻¹*|p.coeff j|)+|p.coeff 0| :=
              add_le_add (Finset.sum_le_sum e1) le_rfl
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, one_mul, ← e2]; ring
      rw [List.length_cons, pow_succ]
      calc _ ≤ _ := hsum
        _ ≤ (1+1/ε)*(1+1/ε)^l.length := by
            have h5 : ρ⁻¹ ≤ 1/ε := by rw [one_div]; exact inv_anti₀ hε hρ
            have h6 : 0 ≤ coefSum l.length p := Finset.sum_nonneg fun _ _ => abs_nonneg _
            exact mul_le_mul (by linarith) h4 h6 (by positivity)
        _ = _ := by ring

/-- **Proposition T21.1(ii), a bound free of the spacing.** Two economies with at most `K` groups each, weights of
any sign and all memory rates at least `ε > 0`. If `|φ_j - φ̃_j| ≤ m` for `j ≤ 2K`, then `|a - ã| ≤ (1 + 1/ε)^{2K}
m`. -/
theorem appendix_T21_1_ii_bound (K n n' : ℕ) (hn : n ≤ K) (hn' : n' ≤ K) (ε : ℝ) (hε : 0 < ε) (a a' : ℝ)
    (w r : Fin n → ℝ) (w' r' : Fin n' → ℝ) (hr : ∀ i, ε ≤ r i) (hr' : ∀ i, ε ≤ r' i) (m : ℝ)
    (hm : ∀ j ≤ 2*K, |passiveAR Finset.univ w r a 1 j-passiveAR Finset.univ w' r' a' 1 j| ≤ m) :
    |a-a'| ≤ (1+1/ε)^(2*K)*m := by
  set l : List ℝ := List.ofFn r++List.ofFn r'
  have hlen : l.length = n+n' := by simp [l]
  obtain ⟨p, h1, h2, h3, h4⟩ := vanishing_poly ε hε l fun ρ hρ => by
    rcases List.mem_append.mp hρ with h | h
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn).mp h; exact hr i
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn).mp h; exact hr' i
  rw [hlen] at h1 h4
  set δ : ℕ → ℝ := fun j => passiveAR Finset.univ w r a 1 j-passiveAR Finset.univ w' r' a' 1 j
  have hev (x : ℝ) : p.eval x = ∑ j ∈ Finset.range (n+n'+1), p.coeff j*x^j := eval_eq_sum_range' (by omega) x
  have hid : ∑ j ∈ Finset.range (n+n'+1), p.coeff j*δ j = a-a' := by
    have e1 (N : ℕ) (u ρ : Fin N → ℝ) (A : ℝ) (hz : ∀ i, p.eval (ρ i) = 0) :
        ∑ j ∈ Finset.range (n+n'+1), p.coeff j*passiveAR Finset.univ u ρ A 1 j = A := by
      unfold passiveAR kernelTap
      simp only [mul_add, Finset.sum_add_distrib, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have e2 : ∑ i, ∑ j ∈ Finset.range (n+n'+1), p.coeff j*(u i*ρ i^j) = 0 := Finset.sum_eq_zero fun i _ => by
        have := hz i
        rw [hev] at this
        calc _ = u i*∑ j ∈ Finset.range (n+n'+1), p.coeff j*ρ i^j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [this, mul_zero]
      rw [e2, add_zero]
      simp [h2]
    simp only [δ, mul_sub, Finset.sum_sub_distrib]
    rw [e1 n w r a fun i => h3 _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)),
      e1 n' w' r' a' fun i => h3 _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 (by omega))
  rw [← hid]
  calc _ ≤ ∑ j ∈ Finset.range (n+n'+1), |p.coeff j| * m := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j hj => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hm j (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _))
    _ = coefSum (n+n') p*m := by unfold coefSum; rw [Finset.sum_mul]
    _ ≤ (1+1/ε)^(n+n')*m := mul_le_mul_of_nonneg_right h4 hm0
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by
        have : 0 < 1/ε := by positivity
        linarith) (by omega)) hm0

/-- Signed combinations of the vectors `(r, r², r³, …)`, `r ∈ [ε, r̄]`, with total mass one, come arbitrarily close
to zero in `ℓ²`. -/
theorem signed_mass_one {ε rbar : ℝ} (hε : 0 < ε) (h1 : ε < rbar) (h2 : rbar < 1) (η : ℝ) (hη : 0 < η) :
    ∃ (n : ℕ) (u ρ : Fin n → ℝ), (∀ i, ρ i ∈ Icc ε rbar) ∧ ∑ i, u i = 1 ∧
      Summable (fun j : ℕ => (∑ i, u i*ρ i^(j+1))^2) ∧ ∑' j : ℕ, (∑ i, u i*ρ i^(j+1))^2 < η^2 := by
  classical
  let H := lp (fun _ : ℕ => ℝ) 2
  let D := {x : ℝ // x ∈ Icc ε rbar}
  have hmem (x : D) : Memℓp (fun j : ℕ => x.1^j) 2 := by
    refine memℓp_gen ?_
    have hx1 : x.1^2 < 1 := by nlinarith [x.2.1, x.2.2]
    refine (summable_geometric_of_lt_one (sq_nonneg x.1) hx1).congr fun j => ?_
    rw [Real.norm_eq_abs]; simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, sq_abs]; ring
  let V : D → H := fun x => ⟨fun j => x.1^j, hmem x⟩
  set S : Submodule ℝ H := Submodule.span ℝ (range V)
  -- only zero is orthogonal to every vector of powers
  have hperp : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have h3 (x : D) : HasSum (fun j => g j*x.1^j) 0 := by
      have h4 : inner ℝ (V x) g = 0 := (Submodule.mem_orthogonal S g).mp hg (V x) (Submodule.subset_span ⟨x, rfl⟩)
      have h5 := lp.hasSum_inner (𝕜 := ℝ) (V x) g
      rw [h4] at h5
      exact h5
    have hgb (j : ℕ) : ‖(g j:ℂ)‖ ≤ ‖g‖*1^j := by
      rw [one_pow, mul_one, Complex.norm_real]; exact lp.norm_apply_le_norm (by norm_num) g j
    let F : ℂ → ℂ := fun z => ∑' j, (g j:ℂ)*z^j
    have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 := series_differentiableOn (s := (‖z‖+1)/2) zero_le_one (by positivity) (by linarith) hgb
      exact (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]; linarith))).differentiableWithinAt
    have hFr (r : ℝ) : F r = ((∑' j, g j*r^j : ℝ):ℂ) := by simp only [F]; push_cast; rfl
    have hzero := eqOn_of_interval hF (h := fun _ => 0) (differentiableOn_const _) hε.le h1 h2 fun r hr => by
      rw [hFr, (h3 ⟨r, hr⟩).tsum_eq]; simp
    have hag : AgreesWith (rbar := rbar) 0 (fun j => g j) := fun r => by
      have hr1 : (r:ℝ) < 1 := r.2.2.trans_lt h2
      have hs : Summable fun j => g j*(r:ℝ)^j :=
        Summable.of_norm_bounded ((summable_geometric_of_lt_one r.2.1 hr1).mul_left ‖g‖) fun j => by
          rw [norm_mul, norm_pow, Real.norm_of_nonneg r.2.1]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) g j) (pow_nonneg r.2.1 _)
      have h6 : F (r:ℝ) = 0 := hzero (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r.2.1]; exact hr1)
      rw [hFr] at h6
      have h7 : ∑' j, g j*(r:ℝ)^j = 0 := by exact_mod_cast h6
      have h8 := hs.hasSum; rw [h7] at h8; exact h8
    have h9 := series_unique (hε.trans h1) hag (b := fun _ => 0) fun r => by simp
    ext j; exact congrFun h9 j
  have hdense : S.topologicalClosure = ⊤ := (Submodule.topologicalClosure_eq_top_iff).mpr hperp
  set η' := min (1/2) (η/2)
  have hη' : 0 < η' := lt_min one_half_pos (by linarith)
  let e0 : H := lp.single 2 0 (1:ℝ)
  have he0 : e0 ∈ closure (S : Set H) := by
    have : e0 ∈ S.topologicalClosure := by rw [hdense]; trivial
    exact this
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp he0 η' hη'
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hy
  -- coordinates of the approximant
  have hcoord (j : ℕ) : y j = ∑ x ∈ c.support, c x*x.1^j := by
    rw [← hc, Finsupp.sum]
    have h3 := congrArg (fun f : ℕ → ℝ => f j) (lp.coeFn_sum (fun x => c x • V x) c.support)
    simp only [Finset.sum_apply] at h3
    rw [h3]; rfl
  have hnorm : HasSum (fun j => (e0 j-y j)^2) (‖e0-y‖^2) := by
    have h3 := lp.hasSum_norm (p := 2) (by norm_num) (e0-y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h3
    refine h3.congr_fun fun j => ?_
    rw [Real.norm_eq_abs, sq_abs]; rfl
  have hlt : ‖e0-y‖^2 < η'^2 := by
    rw [dist_eq_norm] at hdist; exact pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
  have he00 : e0 0 = 1 := by simp [e0]
  have he0j (j : ℕ) : e0 (j+1) = 0 := by simp [e0, lp.single_apply]
  set mass := ∑ x ∈ c.support, c x
  have hy0 : y 0 = mass := by rw [hcoord]; simp [mass]
  have hsplit := hnorm.summable.tsum_eq_zero_add
  rw [hnorm.tsum_eq, he00, hy0] at hsplit
  simp_rw [he0j, zero_sub, neg_sq] at hsplit
  have hsy : Summable fun j => y (j+1)^2 := by
    have := (summable_nat_add_iff 1).mpr hnorm.summable
    refine this.congr fun j => ?_; rw [he0j]; ring
  have ht0 : 0 ≤ ∑' j, y (j+1)^2 := tsum_nonneg fun _ => sq_nonneg _
  have hmass : 1-η' < mass := by
    have : (1-mass)^2 < η'^2 := by linarith
    have := abs_lt_of_sq_lt_sq this hη'.le
    linarith [(abs_lt.mp this).2]
  have hη2 : η' ≤ 1/2 := min_le_left _ _
  have hmass0 : 1/2 < mass := by linarith
  -- enumerate the support and normalize
  let eq := c.support.equivFin
  refine ⟨c.support.card, fun i => c (eq.symm i).1/mass, fun i => (eq.symm i).1.1, fun i => (eq.symm i).1.2, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have h3 : ∑ i, c (eq.symm i).1 = mass := by
      rw [Equiv.sum_comp eq.symm (fun x : c.support => c x.1)]
      exact Finset.sum_coe_sort c.support fun x => c x
    rw [h3, div_self (by linarith)]
  all_goals
    have hval (j : ℕ) : ∑ i, c (eq.symm i).1/mass*(eq.symm i).1.1^(j+1) = y (j+1)/mass := by
      rw [hcoord, Finset.sum_div, Equiv.sum_comp eq.symm (fun x : c.support => c x.1/mass*x.1.1^(j+1))]
      rw [Finset.sum_coe_sort c.support fun x => c x/mass*x.1^(j+1)]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hval, div_pow]
  · exact hsy.div_const _
  · rw [tsum_div_const, div_lt_iff₀ (by positivity)]
    have h4 : ∑' j, y (j+1)^2 < η'^2 := by nlinarith [sq_nonneg (1-mass)]
    have h5 : η'^2 ≤ η^2*mass^2 := by
      have : η' ≤ η*mass := by
        have h6 : η' ≤ η/2 := min_le_right _ _
        nlinarith
      calc _ ≤ (η*mass)^2 := pow_le_pow_left₀ hη'.le this 2
        _ = _ := by ring
    linarith

/-- **Proposition T21.1(ii), no bound without a limit on the number of groups.** For memory rates in `[ε, r̄]`,
`0 < ε < r̄ < 1`, and every `M` there are two economies, with nonnegative weights and budgets below one, such that
`|a - ã| > M ‖φ - φ̃‖₂`. -/
theorem appendix_T21_1_ii_unbounded {ε rbar : ℝ} (hε : 0 < ε) (h1 : ε < rbar) (h2 : rbar < 1) (M : ℝ) (hM : 0 < M) :
    ∃ (n : ℕ) (w w' r : Fin n → ℝ) (a a' : ℝ), 0 ≤ a ∧ 0 ≤ a' ∧ (∀ i, 0 ≤ w i ∧ 0 ≤ w' i ∧ r i ∈ Icc ε rbar) ∧
      a+∑ i, w i/(1-r i) < 1 ∧ a'+∑ i, w' i/(1-r i) < 1 ∧
      Summable (fun j => (passiveAR Finset.univ w r a 1 j-passiveAR Finset.univ w' r a' 1 j)^2) ∧
      M*Real.sqrt (∑' j, (passiveAR Finset.univ w r a 1 j-passiveAR Finset.univ w' r a' 1 j)^2) < |a-a'| := by
  obtain ⟨n, u, ρ, hρ, hu, hsum, hlt⟩ := signed_mass_one hε h1 h2 (1/M) (by positivity)
  have h1r : 0 < 1-rbar := by linarith
  have hρ1 (i : Fin n) : 0 < 1-ρ i := by linarith [(hρ i).2]
  -- scale the weights down until both economies are stable
  set A := ∑ i, |u i|/(1-ρ i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hρ1 i).le
  set s := 1/(2*(A+1))
  have hs : 0 < s := by positivity
  have hsA : s*(A+1) = 1/2 := by simp only [s]; field_simp
  let w : Fin n → ℝ := fun i => s*max (u i) 0
  let w' : Fin n → ℝ := fun i => s*max (-(u i)) 0
  have hw (i : Fin n) : 0 ≤ w i ∧ 0 ≤ w' i :=
    ⟨mul_nonneg hs.le (le_max_right _ _), mul_nonneg hs.le (le_max_right _ _)⟩
  have hdiff (i : Fin n) : w i-w' i = s*u i := by
    simp only [w, w']; rw [← mul_sub]; congr 1
    rcases le_total 0 (u i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hbud (f : Fin n → ℝ) (hf : ∀ i, f i ≤ s*|u i|) : ∑ i, f i/(1-ρ i) ≤ s*A := by
    simp only [A]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hf i) (hρ1 i).le
  have b1 := hbud w fun i => mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hs.le
  have b2 := hbud w' fun i => mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) hs.le
  have hd (j : ℕ) : passiveAR Finset.univ w ρ 0 1 j-passiveAR Finset.univ w' ρ s 1 j =
      if j = 0 then 0 else s*∑ i, u i*ρ i^j := by
    unfold passiveAR kernelTap
    have e1 : ∑ i, w i*ρ i^j-∑ i, w' i*ρ i^j = s*∑ i, u i*ρ i^j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← sub_mul, hdiff]; ring
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [ite_true, one_mul]
      simp only [pow_zero, mul_one] at e1 ⊢
      rw [hu] at e1; linarith
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
  have hshift (j : ℕ) : (passiveAR Finset.univ w ρ 0 1 (j+1)-passiveAR Finset.univ w' ρ s 1 (j+1))^2 =
      s^2*(∑ i, u i*ρ i^(j+1))^2 := by rw [hd, ite_eq_right (by omega)]; ring
  have hS : Summable fun j => (passiveAR Finset.univ w ρ 0 1 j-passiveAR Finset.univ w' ρ s 1 j)^2 := by
    refine (summable_nat_add_iff 1).mp ?_
    simp_rw [hshift]; exact hsum.mul_left _
  refine ⟨n, w, w', ρ, 0, s, le_rfl, hs.le, fun i => ⟨(hw i).1, (hw i).2, hρ i⟩, by nlinarith, by nlinarith, hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  simp_rw [hshift]
  rw [hd 0, ite_eq_left rfl, tsum_mul_left, zero_sub, abs_neg, abs_of_pos hs]
  have h5 : Real.sqrt (0^2+s^2*∑' j : ℕ, (∑ i, u i*ρ i^(j+1))^2) < s*(1/M) := by
    rw [Real.sqrt_lt' (by positivity)]
    have := mul_lt_mul_of_pos_left hlt (pow_pos hs 2)
    nlinarith
  calc _ < M*(s*(1/M)) := mul_lt_mul_of_pos_left h5 hM
    _ = s := by field_simp

end Spacing

end Paper1Revision95D
