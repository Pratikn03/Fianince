import PublicationRevision91
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Paper 1, Revision 91f: two wording points of Theorems S2.1(ii) and S2.3(ii)

* `onlyIf_iff_first_signal`: for a fixed signal rule `S` and a horizon `T ≥ 1`, equal flows on dates `t ≤ T` along all
  price, fundamental and exogenous paths force equal kernels at lags `m < T` exactly when some path makes the date-0
  signal nonzero. The same holds when the configurations are restricted to positive weights and memory rates in `(0,
  1)`.
* `onlyIf_iff_some_signal`: on an unbounded horizon the exact condition is that some path makes some signal nonzero.
* `unequal_merged_split_fails`: Theorem S2.3(ii) fails for a fixed unequal split also when "total weight" is the total
  merged weight `∑ q_i η_i`. (`unequal_split_fails` is the case of the total activity `∑ q_i`.) -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Paper1Revision91

open CurrentMM

section FixedRule

variable {E : Type*}

/-- Two configurations have equal flows on dates `t ≤ T` along every path of prices, fundamentals and exogenous
variables. -/
def SameFlows (S : SignalRule E) (T : ℕ) {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) : Prop :=
  ∀ (p F : ℕ → ℝ) (e : ℕ → E), ∀ t ≤ T,
    eqAggFlow w r (signalAlong S p F e) t = eqAggFlow w' r' (signalAlong S p F e) t

/-- Two configurations of `T` groups with positive weights and rates in `(0, 1)` whose kernels agree at lags `m < T -
1` and differ at lag `T - 1`. -/
theorem last_lag_pair (T : ℕ) (hT : 1 ≤ T) : ∃ w r w' : Fin T → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    (∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ m < T - 1, eqKernel w r m = eqKernel w' r m) ∧
    eqKernel w r (T - 1) ≠ eqKernel w' r (T - 1) := by
  classical
  set r : Fin T → ℝ := fun i => ((i : ℝ) + 1) / (T + 1) with hr
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  have hinj : Function.Injective r := fun i j h => by
    have h' : ((i : ℝ) + 1) / (T + 1) = ((j : ℝ) + 1) / (T + 1) := h
    rw [div_left_inj' hT0.ne'] at h'
    exact Fin.ext (by exact_mod_cast add_right_cancel h')
  set V := (Matrix.vandermonde r).transpose with hV
  have hdet : IsUnit V.det := by
    rw [hV, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hinj
  set t : Fin T := ⟨T - 1, by omega⟩ with ht
  set c : Fin T → ℝ := V⁻¹.mulVec (Pi.single t 1) with hc
  have hsol (m : Fin T) : ∑ i, c i * r i ^ (m : ℕ) = if m = t then 1 else 0 := by
    have h1 : V.mulVec c = Pi.single t 1 := by
      rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h2 := congrFun h1 m
    rw [Pi.single_apply] at h2
    rw [← h2, Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun i _ => by rw [hV, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  set B : ℝ := 1 + ∑ i, |c i| with hB
  have hB0 : 0 < B := by have := sum_nonneg fun (i : Fin T) (_ : i ∈ univ) => abs_nonneg (c i); linarith
  have hcB (i : Fin T) : |c i| < B := by
    have := single_le_sum (fun j _ => abs_nonneg (c j)) (mem_univ i)
    linarith
  have hdiff (m : Fin T) : eqKernel (fun i => 1 + B⁻¹ * c i) r m - eqKernel (fun _ => 1) r m =
      B⁻¹ * if m = t then 1 else 0 := by
    rw [← hsol m, eqKernel, eqKernel, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨fun _ => 1, r, fun i => 1 + B⁻¹ * c i, fun _ => one_pos, fun i => ?_, fun i => ⟨by positivity, ?_⟩,
    fun m hm => ?_, fun h => ?_⟩
  · have h1 : -1 < B⁻¹ * c i := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hB0]
      linarith [neg_abs_le (c i), hcB i]
    linarith
  · show ((i : ℝ) + 1) / (T + 1) < 1
    rw [div_lt_one hT0]
    have : (i : ℝ) < T := by exact_mod_cast i.2
    linarith
  · have h := hdiff ⟨m, by omega⟩
    rw [ite_eq_right (by rw [ht, Fin.mk.injEq]; omega), mul_zero] at h
    exact (sub_eq_zero.1 h).symm
  · have h' := hdiff t
    rw [ite_eq_left rfl, mul_one] at h'
    have h2 : eqKernel (fun i => 1 + B⁻¹ * c i) r (T - 1) - eqKernel (fun _ => 1) r (T - 1) = B⁻¹ := h'
    rw [h, sub_self] at h2
    exact (inv_pos.2 hB0).ne h2

/-- **Theorem S2.1(ii), fixed signal rule: the exact condition on a horizon `T ≥ 1`.** Equal flows through `T` along
all paths force equal kernels below `T` if and only if some path makes the first signal nonzero; and the same when all
weights are positive and all memory rates lie in `(0, 1)`. The ability to produce an impulse is sufficient and not
necessary (`onlyIf_of_impulse`, `constant_rule`). -/
theorem onlyIf_iff_first_signal (S : SignalRule E) (T : ℕ) (hT : 1 ≤ T) :
    ((∀ {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ), SameFlows S T w r w' r' →
        ∀ m < T, eqKernel w r m = eqKernel w' r' m) ↔
      ∃ (p F : ℕ → ℝ) (e : ℕ → E), signalAlong S p F e 0 ≠ 0) ∧
    ((∀ {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ), (∀ i, 0 < w i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ i, 0 < w' i ∧ r' i ∈ Set.Ioo (0 : ℝ) 1) → SameFlows S T w r w' r' →
        ∀ m < T, eqKernel w r m = eqKernel w' r' m) ↔
      ∃ (p F : ℕ → ℝ) (e : ℕ → E), signalAlong S p F e 0 ≠ 0) := by
  have hcounter : (¬ ∃ (p F : ℕ → ℝ) (e : ℕ → E), signalAlong S p F e 0 ≠ 0) → ∃ w r w' : Fin T → ℝ,
      (∀ i, 0 < w i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, 0 < w' i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧ SameFlows S T w r w' r ∧
      eqKernel w r (T - 1) ≠ eqKernel w' r (T - 1) := by
    intro h0
    obtain ⟨w, r, w', hw, hw', hr, heq, hne⟩ := last_lag_pair T hT
    refine ⟨w, r, w', fun i => ⟨hw i, hr i⟩, fun i => ⟨hw' i, hr i⟩, fun p F e t ht => ?_, hne⟩
    rw [p1_eqAggFlow_kernel, p1_eqAggFlow_kernel]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rcases Nat.lt_or_ge m (T - 1) with h | h
    · rw [heq m h]
    · have h1 : t - 1 - m = 0 := by omega
      have h2 : signalAlong S p F e 0 = 0 := by
        by_contra h3
        exact h0 ⟨p, F, e, h3⟩
      rw [h1, h2, mul_zero, mul_zero]
  refine ⟨⟨fun h => ?_, fun hS K K' w r w' r' h => onlyIf_of_first_signal w r w' r' T S hS h⟩,
    ⟨fun h => ?_, fun hS K K' w r w' r' _ _ h => onlyIf_of_first_signal w r w' r' T S hS h⟩⟩
  · by_contra h0
    obtain ⟨w, r, w', -, -, hf, hne⟩ := hcounter h0
    exact hne (h w r w' r hf (T - 1) (by omega))
  · by_contra h0
    obtain ⟨w, r, w', h1, h2, hf, hne⟩ := hcounter h0
    exact hne (h w r w' r h1 h2 hf (T - 1) (by omega))

/-- **The same on an unbounded horizon.** Equal flows at all dates along all paths force equal merged measures if and
only if some path makes some signal nonzero. -/
theorem onlyIf_iff_some_signal (S : SignalRule E) :
    (∀ {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ), (∀ T, SameFlows S T w r w' r') →
        mergedMeasure w r = mergedMeasure w' r') ↔
      ∃ (p F : ℕ → ℝ) (e : ℕ → E) (j : ℕ), signalAlong S p F e j ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra h0
    have hz (p F : ℕ → ℝ) (e : ℕ → E) (j : ℕ) : signalAlong S p F e j = 0 := by
      by_contra h1
      exact h0 ⟨p, F, e, j, h1⟩
    have hf {K : ℕ} (w r : Fin K → ℝ) (p F : ℕ → ℝ) (e : ℕ → E) (t : ℕ) :
        eqAggFlow w r (signalAlong S p F e) t = 0 := by
      rw [p1_eqAggFlow_kernel]
      exact sum_eq_zero fun m _ => by rw [hz, mul_zero]
    have h2 := h ![1] ![1 / 2] ![2] ![1 / 2] fun T p F e t _ => by rw [hf, hf]
    exact (zero_rule_fails (E := E)).2 ((mergedMeasure_eq_iff_kernel _ _ _ _).1 h2 0)
  · rintro ⟨p, F, e, hj⟩ K K' w r w' r' h
    set s := signalAlong S p F e with hs
    set j := Nat.find hj with hjdef
    have hsj : s j ≠ 0 := Nat.find_spec hj
    have hlt (i : ℕ) (hi : i < j) : s i = 0 := by
      by_contra h1
      exact Nat.find_min hj hi h1
    have hshift {K : ℕ} (w r : Fin K → ℝ) (t : ℕ) : eqAggFlow w r (fun i => s (i + j)) t = eqAggFlow w r s (t + j) := by
      rw [p1_eqAggFlow_kernel, p1_eqAggFlow_kernel, sum_range_add, sum_eq_zero (s := range j) fun m hm => ?_, add_zero]
      · refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [show t + j - 1 - m = t - 1 - m + j by omega]
      · rw [mem_range] at hm
        rw [hlt (t + j - 1 - (t + m)) (by omega), mul_zero]
    refine (mergedMeasure_eq_iff_kernel _ _ _ _).2 fun m => ?_
    exact kernel_of_flow_one_signal w r w' r' (m + 1) (fun i => s (i + j)) (by simpa using hsj)
      (fun t _ => by rw [hshift, hshift]; exact h (t + j) p F e (t + j) le_rfl) m (Nat.lt_succ_self m)

end FixedRule

/-- The probability that one noisy price differs from its mean by at least four standard deviations. -/
theorem noisyRecord_coord_le {T : ℕ} (x : ℕ → ℝ) (t : Fin T) (A : Set ℝ) (hA : MeasurableSet A)
    (h : A ⊆ {y | 4 ≤ |y - x t|}) : (noisyRecord T x 1).real {o | o t ∈ A} ≤ 1 / 16 := by
  have hp := measurePreserving_eval (fun t : Fin T => gaussianReal (x t) 1) t
  have e : (noisyRecord T x 1).real {o | o t ∈ A} = (gaussianReal (x t) 1).real A := by
    rw [measureReal_def, measureReal_def]
    exact congrArg _ (hp.measure_preimage hA.nullMeasurableSet)
  rw [e]
  exact (measureReal_mono h).trans (gaussian_tail_four (x t))

/-- **Theorem S2.3(ii) for a fixed unequal split, total merged weight.** One group with `q = 1/4`, `η = 1/2` (merged
weight `1/8`) against two groups with rates `1/2 ± δ` and merged weights `1/32` and `3/32`, which also add up to
`1/8`. For every `C > 0` there are a spacing `δ`, a probe of average power `P` and a test on three observations, with
both errors at most `1/8` and `σ = 1`, that violates the bound, in a family with a common Schur margin and rates in
`[3/8, 5/8]`. -/
theorem unequal_merged_split_fails (C : ℝ) (hC : 0 < C) : ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 8), ∃ q : Fin 2 → ℝ,
    (∀ i, 0 < q i) ∧ q 0 * (1 / 2 - δ) = 1 / 32 ∧ q 1 * (1 / 2 + δ) = 3 / 32 ∧
    q 0 * (1 / 2 - δ) + q 1 * (1 / 2 + δ) = 1 / 4 * (1 / 2) ∧
    SchurMargin 0 1 ![1 / 4] ![1 / 2] (33 / 128) ∧ SchurMargin 0 1 q ![1 / 2 - δ, 1 / 2 + δ] (33 / 128) ∧
    ∃ (v x₀ x₁ : ℕ → ℝ) (P : ℝ) (φ : (Fin 3 → ℝ) → ℝ), (1 / (3 : ℕ) : ℝ) * ∑ t ∈ range 3, v t ^ 2 ≤ P ∧
      IsResponse 0 1 ![1 / 4] ![1 / 2] v x₀ ∧ IsResponse 0 1 q ![1 / 2 - δ, 1 / 2 + δ] v x₁ ∧
      Measurable φ ∧ (∀ o, φ o ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ o, φ o ∂(noisyRecord 3 x₀ 1) ≤ 1 / 8 ∧
      ∫ o, (1 - φ o) ∂(noisyRecord 3 x₁ 1) ≤ 1 / 8 ∧
      ¬ 4 * ((1 : ℝ≥0) : ℝ) * (1 - 2 * (1 / 8)) ^ 2 / (C ^ 2 * P * δ ^ 4) ≤ ((3 : ℕ) : ℝ) := by
  set δ : ℝ := min (1 / 8) (1 / (512 * C))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδC : C * δ ≤ 1 / 512 := by
    have : δ ≤ 1 / (512 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hm : 0 < 1 / 2 - δ := by linarith
  have hp : 0 < 1 / 2 + δ := by linarith
  set q : Fin 2 → ℝ := ![1 / 32 / (1 / 2 - δ), 3 / 32 / (1 / 2 + δ)] with hq
  have q0 : q 0 * (1 / 2 - δ) = 1 / 32 := div_mul_cancel₀ _ hm.ne'
  have q1 : q 1 * (1 / 2 + δ) = 3 / 32 := div_mul_cancel₀ _ hp.ne'
  have hqpos (i : Fin 2) : 0 < q i := by
    fin_cases i
    · exact div_pos (by norm_num) hm
    · exact div_pos (by norm_num) hp
  have hqsum : q 0 + q 1 ≤ 5 / 16 := by
    have h0 : q 0 ≤ 1 / 12 := by
      show 1 / 32 / (1 / 2 - δ) ≤ 1 / 12
      rw [div_le_iff₀ hm]; linarith
    have h1 : q 1 ≤ 3 / 16 := by
      show 3 / 32 / (1 / 2 + δ) ≤ 3 / 16
      rw [div_le_iff₀ hp]; linarith
    linarith
  refine ⟨δ, ⟨hδ0, hδ1⟩, q, hqpos, q0, q1, by rw [q0, q1]; norm_num, ?_, ?_, ?_⟩
  · have := positive_margin 0 1 (5 / 16) (3 / 8) ![1 / 4] ![1 / 2] le_rfl zero_le_one
      (fun i => by fin_cases i; norm_num) (by norm_num) (by norm_num)
      (fun i => by fin_cases i; constructor <;> norm_num) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  · have := positive_margin 0 1 (5 / 16) (3 / 8) q ![1 / 2 - δ, 1 / 2 + δ] le_rfl zero_le_one
      (fun i => (hqpos i).le) (by norm_num) (by norm_num)
      (fun i => by
        fin_cases i
        · exact ⟨by show (3 : ℝ) / 8 ≤ 1 / 2 - δ; linarith, by show 1 / 2 - δ ≤ (1 : ℝ); linarith⟩
        · exact ⟨by show (3 : ℝ) / 8 ≤ 1 / 2 + δ; linarith, by show 1 / 2 + δ ≤ (1 : ℝ); linarith⟩)
      (by rw [Fin.sum_univ_two]; linarith) (by norm_num)
    convert this using 1; norm_num
  set v : ℕ → ℝ := fun t => if t = 0 then 128 / δ else 0
  obtain ⟨x₀, hx₀, -⟩ := exists_unique_response 0 1 ![(1 : ℝ) / 4] ![1 / 2] v
  obtain ⟨x₁, hx₁, -⟩ := exists_unique_response 0 1 q ![1 / 2 - δ, 1 / 2 + δ] v
  have h0 := (isResponse_iff_kernelLoop _ _ _ _ _ _).1 hx₀
  have h1 := (isResponse_iff_kernelLoop _ _ _ _ _ _).1 hx₁
  have k00 : econKernel ![(1 : ℝ) / 4] ![1 / 2] 0 = 1 / 8 := by
    simp [econKernel, eqKernel, weight, rate]; norm_num
  have k01 : econKernel ![(1 : ℝ) / 4] ![1 / 2] 1 = 1 / 16 := by
    simp [econKernel, eqKernel, weight, rate]; norm_num
  have k10 : econKernel q ![1 / 2 - δ, 1 / 2 + δ] 0 = 1 / 8 := by
    have : econKernel q ![1 / 2 - δ, 1 / 2 + δ] 0 = q 0 * (1 / 2 - δ) + q 1 * (1 / 2 + δ) := by
      simp [econKernel, eqKernel, weight, rate, Fin.sum_univ_two]
    rw [this, q0, q1]; norm_num
  have k11 : econKernel q ![1 / 2 - δ, 1 / 2 + δ] 1 = 1 / 16 - δ / 16 := by
    have : econKernel q ![1 / 2 - δ, 1 / 2 + δ] 1 =
        q 0 * (1 / 2 - δ) * (1 - (1 / 2 - δ)) + q 1 * (1 / 2 + δ) * (1 - (1 / 2 + δ)) := by
      simp [econKernel, eqKernel, weight, rate, Fin.sum_univ_two]
    rw [this, q0, q1]; ring
  have e00 : x₀ 0 = 128 / δ := by rw [h0 0]; simp [v, prev]
  have e10 : x₁ 0 = 128 / δ := by rw [h1 0]; simp [v, prev]
  have e01 : x₀ 1 = 16 / δ := by
    rw [h0 1]
    simp only [v, prev, sum_range_one, e00, k00, Nat.sub_self]
    norm_num; ring
  have e11 : x₁ 1 = 16 / δ := by
    rw [h1 1]
    simp only [v, prev, sum_range_one, e10, k10, Nat.sub_self]
    norm_num; ring
  have e02 : x₀ 2 = 10 / δ := by
    rw [h0 2, sum_range_succ, sum_range_one]
    simp only [v, prev, k00, k01, e00, e01, show 2 - 1 - 0 = 1 from rfl, show 2 - 1 - 1 = 0 from rfl]
    norm_num; ring
  have e12 : x₁ 2 = 10 / δ - 8 := by
    rw [h1 2, sum_range_succ, sum_range_one]
    simp only [v, prev, k10, k11, e10, e11, show 2 - 1 - 0 = 1 from rfl, show 2 - 1 - 1 = 0 from rfl]
    norm_num; field_simp; ring
  set A : Set ℝ := Set.Iio (10 / δ - 4)
  have hA : MeasurableSet A := measurableSet_Iio
  have hAo : MeasurableSet {o : Fin 3 → ℝ | o 2 ∈ A} := (measurable_pi_apply 2) hA
  refine ⟨v, x₀, x₁, 16384 / 3 / δ ^ 2, {o : Fin 3 → ℝ | o 2 ∈ A}.indicator fun _ => 1, ?_, hx₀, hx₁,
    measurable_const.indicator hAo, fun o => ?_, ?_, ?_, ?_⟩
  · refine le_of_eq ?_
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [v]
    norm_num
    field_simp; norm_num
  · by_cases h : o ∈ {o : Fin 3 → ℝ | o 2 ∈ A}
    · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  · rw [integral_indicator_const _ hAo, smul_eq_mul, mul_one]
    refine (noisyRecord_coord_le x₀ 2 A hA fun y hy => ?_).trans (by norm_num)
    have hy' : y < 10 / δ - 4 := hy
    show 4 ≤ |y - x₀ 2|
    rw [e02]
    exact le_trans (by linarith) (neg_le_abs _)
  · have e : (fun o : Fin 3 → ℝ => 1 - {o : Fin 3 → ℝ | o 2 ∈ A}.indicator (fun _ => (1 : ℝ)) o) =
        {o : Fin 3 → ℝ | o 2 ∈ Aᶜ}.indicator fun _ => 1 := by
      funext o
      by_cases h : o 2 ∈ A
      · rw [Set.indicator_of_mem (show o ∈ {o : Fin 3 → ℝ | o 2 ∈ A} from h),
          Set.indicator_of_notMem (show o ∉ {o : Fin 3 → ℝ | o 2 ∈ Aᶜ} from fun h' => h' h), sub_self]
      · rw [Set.indicator_of_notMem (show o ∉ {o : Fin 3 → ℝ | o 2 ∈ A} from h),
          Set.indicator_of_mem (show o ∈ {o : Fin 3 → ℝ | o 2 ∈ Aᶜ} from h), sub_zero]
    have hAc : MeasurableSet {o : Fin 3 → ℝ | o 2 ∈ Aᶜ} := (measurable_pi_apply 2) hA.compl
    rw [e, integral_indicator_const _ hAc, smul_eq_mul, mul_one]
    refine (noisyRecord_coord_le x₁ 2 Aᶜ hA.compl fun y hy => ?_).trans (by norm_num)
    have hy' : 10 / δ - 4 ≤ y := not_lt.1 hy
    show 4 ≤ |y - x₁ 2|
    rw [e12]
    exact le_trans (by linarith) (le_abs_self _)
  · have e : C ^ 2 * (16384 / 3 / δ ^ 2) * δ ^ 4 = 16384 / 3 * (C * δ) ^ 2 := by field_simp
    have hCδ : 0 < C * δ := mul_pos hC hδ0
    rw [e, not_le, lt_div_iff₀ (by positivity)]
    have : (C * δ) ^ 2 ≤ (1 / 512) ^ 2 := pow_le_pow_left₀ hCδ.le hδC 2
    push_cast
    nlinarith

end Paper1Revision91
