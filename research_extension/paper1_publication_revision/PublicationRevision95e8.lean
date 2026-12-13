import PublicationRevision95e7
import PublicationRevision85
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Paper 1, revision 95e, part 8: the summed sub-account estimates have sampling error (Proposition T3.2(i))

Part 7 proves that a sum of independent estimates, one of them not constant, is not almost surely equal to `w`. In the
printed model the estimates share one random price path, so they are independent only given that path, and that one of
them is not constant has to be proved. Both are done here, for the estimator `ivWeight` of Proposition S5.2.

* `priceGram x T = ∑x_t² ∑x_{t+1}² - (∑x_t x_{t+1})²`. By Cauchy-Schwarz it is zero only when the pairs
  `(x_t, x_{t+1})`, `t < T`, are parallel. Then the estimator is undefined for every report (`ivDet_of_gram_zero`);
  `x = 0` and `T ≤ 1` are examples. It is nonzero whenever `dbar x u T ≠ 0` for some flow (`gram_of_dbar`).
* `iv_not_constant`: given a path with `priceGram ≠ 0` and errors that are independent across dates and not almost
  surely constant, the estimate is not both almost surely defined and almost surely constant. No density is needed.
* `iv_not_constant_of_atomless`: if no error takes a value with positive probability (normal errors, for example), the
  estimate is almost surely defined and not almost surely constant.
* `appendix_T3_2_i_sampling_error_of_path`: random prices, conditioning on the path; non-constancy on a set of paths of
  positive probability is a hypothesis here.
* `appendix_T3_2_i_sampling_error`, `appendix_T3_2_i_sampling_error_gaussian`: non-constancy derived.
* `gram_relevant`, `appendix_T3_2_i_sampling_error_model`: the condition on the path derived from a price innovation.
* `appendix_T3_2_i_sampling_error_printed`: the clause in the model of Proposition S5.2, with no condition on the path.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set MeasureTheory ProbabilityTheory Paper1Revision73
open scoped BigOperators NNReal

/-! ### The condition on the price path -/

/-- `∑ x_t² ∑ x_{t+1}² - (∑ x_t x_{t+1})²` over `t < T`. -/
def priceGram (x : ℕ → ℝ) (T : ℕ) : ℝ := m0 x T*s22 x T-s12 x T^2

theorem quad_sum (x : ℕ → ℝ) (T : ℕ) (a b : ℝ) :
    ∑ t ∈ Finset.range T, (x t*a-x (t+1)*b)^2 = a^2*m0 x T-2*a*b*s12 x T+b^2*s22 x T := by
  unfold m0 s12 s22
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem gram_succ (x : ℕ → ℝ) (n : ℕ) :
    priceGram x (n+1) = priceGram x n+∑ t ∈ Finset.range n, (x t*x (n+1)-x (t+1)*x n)^2 := by
  rw [quad_sum]
  unfold priceGram m0 s12 s22
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  ring

theorem gram_mono (x : ℕ → ℝ) : Monotone (priceGram x) := monotone_nat_of_le_succ fun n => by
  rw [gram_succ]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => sq_nonneg _)

theorem gram_zero (x : ℕ → ℝ) : priceGram x 0 = 0 := by simp [priceGram, m0, s12, s22]

theorem gram_two (x : ℕ → ℝ) : priceGram x 2 = (x 0*x 2-x 1^2)^2 := by
  simp only [priceGram, m0, s12, s22, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- The determinant is linear in the reported flow, with coefficients that depend on prices only. -/
theorem ivDet_eq {Ω : Type*} (x v : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ivDet x v ε T ω = ∑ t ∈ Finset.range T, (x t*s22 x T-x (t+1)*s12 x T)*(v t+ε t ω) := by
  unfold ivDet ivS11 ivS21
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem gram_of_coeff {x : ℕ → ℝ} {T : ℕ} (h : ∀ t ∈ Finset.range T, x t*s22 x T-x (t+1)*s12 x T = 0) :
    priceGram x T = 0 := by
  have h1 : ∑ t ∈ Finset.range T, x t*(x t*s22 x T-x (t+1)*s12 x T) = priceGram x T := by
    have e : priceGram x T = (∑ t ∈ Finset.range T, x t^2)*s22 x T-(∑ t ∈ Finset.range T, x t*x (t+1))*s12 x T := by
      unfold priceGram m0; rw [sq]; rfl
    rw [e, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [← h1]
  exact Finset.sum_eq_zero fun t ht => by rw [h t ht, mul_zero]

theorem coeff_of_gram {x : ℕ → ℝ} {T : ℕ} (h : priceGram x T = 0) :
    ∀ t ∈ Finset.range T, x t*s22 x T-x (t+1)*s12 x T = 0 := by
  have h1 : ∑ t ∈ Finset.range T, (x t*s22 x T-x (t+1)*s12 x T)^2 = s22 x T*priceGram x T := by
    rw [quad_sum]; unfold priceGram; ring
  rw [h, mul_zero] at h1
  exact fun t ht => pow_eq_zero_iff two_ne_zero |>.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp h1 t ht)

/-- If `priceGram` is zero the estimator is undefined, whatever is reported. -/
theorem ivDet_of_gram_zero {Ω : Type*} {x : ℕ → ℝ} {T : ℕ} (h : priceGram x T = 0) (v : ℕ → ℝ) (ε : ℕ → Ω → ℝ)
    (ω : Ω) : ivDet x v ε T ω = 0 := by
  rw [ivDet_eq]
  exact Finset.sum_eq_zero fun t ht => by rw [coeff_of_gram h t ht, zero_mul]

/-- A nonzero determinant for the true flow of some group implies `priceGram ≠ 0`. -/
theorem gram_of_dbar {x u : ℕ → ℝ} {T : ℕ} (h : dbar x u T ≠ 0) : priceGram x T ≠ 0 := fun h0 => h (by
  have := ivDet_of_gram_zero h0 u (fun _ (_ : Unit) => 0) ()
  unfold ivDet at this
  rw [ivS11_eq, ivS21_eq] at this
  simpa [dbar] using this)

/-! ### Two facts on independent variables -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A property of `(W, V)` that holds almost surely holds, for almost every value of `W`, almost surely in `V`. -/
theorem ae_slice {P : Measure Ω} [IsProbabilityMeasure P] {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S']
    {W : Ω → S} {V : Ω → S'} (hW : Measurable W) (hV : Measurable V) (hi : IndepFun W V P) {B : Set (S × S')}
    (hB : MeasurableSet B) (h : ∀ᵐ ω ∂P, (W ω, V ω) ∈ B) : ∀ᵐ s ∂(P.map W), ∀ᵐ ω ∂P, (s, V ω) ∈ B := by
  have h1 : ∀ᵐ z ∂((P.map W).prod (P.map V)), z ∈ B := by
    rw [← hi.map_prod_eq_prod_map_map hW.aemeasurable hV.aemeasurable]
    exact (ae_map_iff (hW.prodMk hV).aemeasurable hB).mpr h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with s hs
  exact (ae_map_iff hV.aemeasurable (measurable_prodMk_left hB)).mp hs

/-- If `a(W) + b(W)V = 0` almost surely, `V` is independent of `W` and not almost surely constant, then `b(W) = 0`. -/
theorem slope_zero {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {W : Ω → S} {V : Ω → ℝ}
    (hW : Measurable W) (hV : Measurable V) (hi : IndepFun W V P) (hne : ¬ ∃ c, V =ᵐ[P] fun _ => c) {a b : S → ℝ}
    (ha : Measurable a) (hb : Measurable b) (h : ∀ᵐ ω ∂P, a (W ω)+b (W ω)*V ω = 0) : ∀ᵐ ω ∂P, b (W ω) = 0 := by
  have hB : MeasurableSet {z : S × ℝ | a z.1+b z.1*z.2 = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h1 := ae_slice hW hV hi hB h
  have h2 : ∀ᵐ s ∂(P.map W), b s = 0 := by
    filter_upwards [h1] with s hs
    by_contra hb0
    refine hne ⟨-a s/b s, ?_⟩
    filter_upwards [hs] with ω hω
    have hω' : a s+b s*V ω = 0 := hω
    rw [eq_div_iff hb0]; linarith
  exact (ae_map_iff hW.aemeasurable (measurableSet_eq_fun hb measurable_const)).mp h2

variable {ε : ℕ → Ω → ℝ}

theorem indep_rest {P : Measure Ω} [IsProbabilityMeasure P] (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (k : ℕ → ℝ) (A : Finset ℕ) {s : ℕ} (hs : s ∉ A) : IndepFun (fun ω => ∑ t ∈ A, k t*ε t ω) (ε s) P := by
  have h1 := hi.indepFun_finset A {s} (Finset.disjoint_singleton_right.mpr hs) hm
  have e : (fun ω => ∑ t ∈ A, k t*ε t ω) = (fun r : A → ℝ => ∑ t : A, k t*r t) ∘ fun ω (t : A) => ε t ω := by
    funext ω
    exact (Finset.sum_coe_sort A fun t => k t*ε t ω).symm
  have e2 : ε s = (fun r : ({s} : Finset ℕ) → ℝ => r ⟨s, Finset.mem_singleton_self s⟩) ∘
      fun ω (t : ({s} : Finset ℕ)) => ε t ω := rfl
  rw [e, e2]
  exact h1.comp (by fun_prop) (by fun_prop)

/-- A linear statistic of independent errors, none almost surely constant, is almost surely zero only if all its
coefficients are zero. -/
theorem linear_stat_zero {P : Measure Ω} [IsProbabilityMeasure P] (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hne : ∀ t, ¬ ∃ c, ε t =ᵐ[P] fun _ => c) (k d : ℕ → ℝ) (T : ℕ)
    (h : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range T, k t*(d t+ε t ω) = 0) : ∀ t ∈ Finset.range T, k t = 0 := by
  intro s hs
  have h1 := slope_zero (P := P) (W := fun ω => ∑ t ∈ (Finset.range T).erase s, k t*ε t ω) (V := ε s) (by fun_prop)
    (hm s) (indep_rest hm hi k _ (Finset.notMem_erase s _)) (hne s)
    (a := fun y => y+∑ t ∈ Finset.range T, k t*d t) (b := fun _ => k s) (by fun_prop) (by fun_prop) (by
      filter_upwards [h] with ω hω
      simp only [mul_add, Finset.sum_add_distrib] at hω
      rw [← Finset.add_sum_erase _ (fun t => k t*ε t ω) hs] at hω
      linarith)
  obtain ⟨_, hω⟩ := h1.exists
  exact hω

/-- The same for errors without atoms, at any single value: the statistic is almost surely nonzero. -/
theorem linear_stat_ne_zero {P : Measure Ω} [IsProbabilityMeasure P] (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hat : ∀ t c, P {ω | ε t ω = c} = 0) (k d : ℕ → ℝ) (T : ℕ) (hk : ∃ t ∈ Finset.range T, k t ≠ 0) :
    ∀ᵐ ω ∂P, ∑ t ∈ Finset.range T, k t*(d t+ε t ω) ≠ 0 := by
  obtain ⟨s, hs, hks⟩ := hk
  set W : Ω → ℝ := fun ω => ∑ t ∈ (Finset.range T).erase s, k t*ε t ω with hW
  set D := ∑ t ∈ Finset.range T, k t*d t
  have hWm : Measurable W := by fun_prop
  have hB : MeasurableSet {z : ℝ × ℝ | z.1+D+k s*z.2 = 0} := measurableSet_eq_fun (by fun_prop) measurable_const
  have h1 : (P.map W).prod (P.map (ε s)) {z : ℝ × ℝ | z.1+D+k s*z.2 = 0} = 0 := by
    rw [Measure.measure_prod_null hB]
    refine Eventually.of_forall fun y => ?_
    have h2 : MeasurableSet (Prod.mk y ⁻¹' {z : ℝ × ℝ | z.1+D+k s*z.2 = 0}) := measurable_prodMk_left hB
    show (P.map (ε s)) _ = 0
    rw [Measure.map_apply (hm s) h2]
    refine measure_mono_null (fun ω hω => ?_) (hat s (-(y+D)/k s))
    have hω' : y+D+k s*ε s ω = 0 := hω
    show ε s ω = _
    rw [eq_div_iff hks]; linarith
  rw [← (indep_rest hm hi k _ (Finset.notMem_erase s _)).map_prod_eq_prod_map_map hWm.aemeasurable
    (hm s).aemeasurable, Measure.map_apply (hWm.prodMk (hm s)) hB] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with ω hω h0
  apply hω
  show W ω+D+k s*ε s ω = 0
  have e := Finset.add_sum_erase (Finset.range T) (fun t => k t*ε t ω) hs
  have e2 : ∑ t ∈ Finset.range T, k t*(d t+ε t ω) = D+∑ t ∈ Finset.range T, k t*ε t ω := by
    simp only [mul_add, Finset.sum_add_distrib, D]
  rw [e2, ← e] at h0
  linarith

/-! ### One sub-account, given the path -/

omit [MeasurableSpace Ω] in
theorem iv_drop_last (x v : ℕ → ℝ) (n : ℕ) (h1 : x n = 0) (h2 : x (n+1) = 0) (ω : Ω) :
    ivDet x v ε (n+1) ω = ivDet x v ε n ω ∧ ivWeight x v ε (n+1) ω = ivWeight x v ε n ω ∧
      priceGram x (n+1) = priceGram x n := by
  have a1 : ivS11 x v ε (n+1) ω = ivS11 x v ε n ω := by unfold ivS11; rw [Finset.sum_range_succ, h1]; ring
  have a2 : ivS21 x v ε (n+1) ω = ivS21 x v ε n ω := by unfold ivS21; rw [Finset.sum_range_succ, h2]; ring
  have a3 : ivH1 x v ε (n+1) ω = ivH1 x v ε n ω := by unfold ivH1; rw [Finset.sum_range_succ, h1]; ring
  have a4 : ivH2 x v ε (n+1) ω = ivH2 x v ε n ω := by unfold ivH2; rw [Finset.sum_range_succ, h2]; ring
  have a5 : s12 x (n+1) = s12 x n := by unfold s12; rw [Finset.sum_range_succ, h1]; ring
  have a6 : s22 x (n+1) = s22 x n := by unfold s22; rw [Finset.sum_range_succ, h2]; ring
  have a7 : m0 x (n+1) = m0 x n := by unfold m0; rw [Finset.sum_range_succ, h1]; ring
  refine ⟨by unfold ivDet; rw [a1, a2, a5, a6], by unfold ivWeight ivDet; rw [a1, a2, a3, a4, a5, a6], ?_⟩
  unfold priceGram; rw [a5, a6, a7]

omit [MeasurableSpace Ω] in
/-- The numerator of the weight estimate is affine in the error at the last date. -/
theorem iv_numerator (x v : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ivS11 x v ε (n+1) ω*ivH2 x v ε (n+1) ω-ivS21 x v ε (n+1) ω*ivH1 x v ε (n+1) ω =
      (ivS11 x v ε (n+1) ω*(ivH2 x v ε n ω+x (n+1)*v (n+1))-ivS21 x v ε (n+1) ω*(ivH1 x v ε n ω+x n*v (n+1)))+
        (∑ t ∈ Finset.range (n+1), (x t*x (n+1)-x (t+1)*x n)*(v t+ε t ω))*ε (n+1) ω := by
  have e : ∑ t ∈ Finset.range (n+1), (x t*x (n+1)-x (t+1)*x n)*(v t+ε t ω) =
      ivS11 x v ε (n+1) ω*x (n+1)-ivS21 x v ε (n+1) ω*x n := by
    unfold ivS11 ivS21
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e1 : ivH1 x v ε (n+1) ω = ivH1 x v ε n ω+x n*(v (n+1)+ε (n+1) ω) := by
    unfold ivH1; rw [Finset.sum_range_succ]
  have e2 : ivH2 x v ε (n+1) ω = ivH2 x v ε n ω+x (n+1)*(v (n+1)+ε (n+1) ω) := by
    unfold ivH2; rw [Finset.sum_range_succ]
  rw [e, e1, e2]; ring

/-- **The estimate of one weight is not constant given the path.** Errors independent across dates and at no date almost
surely constant; a path with `priceGram ≠ 0`. Then for no number `c` is the estimator almost surely defined and equal to
`c`. Nothing else is assumed on the law of the errors, and `v` is any flow. -/
theorem iv_not_constant {P : Measure Ω} [IsProbabilityMeasure P] (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hne : ∀ t, ¬ ∃ c, ε t =ᵐ[P] fun _ => c) (x v : ℕ → ℝ) (T : ℕ) (hx : priceGram x T ≠ 0) (c : ℝ) :
    ¬ ∀ᵐ ω ∂P, ivDet x v ε T ω ≠ 0 ∧ ivWeight x v ε T ω = c := by
  induction T with
  | zero => exact absurd (gram_zero x) hx
  | succ n ih =>
    intro h
    by_cases hlast : x n = 0 ∧ x (n+1) = 0
    · rw [(iv_drop_last (ε := fun _ (_ : Unit) => 0) x v n hlast.1 hlast.2 ()).2.2] at hx
      refine ih hx (h.mono fun ω hω => ?_)
      obtain ⟨e1, e2, -⟩ := iv_drop_last (ε := ε) x v n hlast.1 hlast.2 ω
      rwa [e1, e2] at hω
    -- the errors before the last date, as a sequence
    let φ : (Finset.range (n+1) → ℝ) → ℕ → ℝ := fun r t => if ht : t ∈ Finset.range (n+1) then r ⟨t, ht⟩ else 0
    have hφ : Measurable φ := by
      refine measurable_pi_iff.mpr fun t => ?_
      by_cases ht : t ∈ Finset.range (n+1)
      · simp only [φ, ht, dite_true]; exact measurable_pi_apply _
      · simp only [φ, ht, dite_false]; exact measurable_const
    let W : Ω → ℕ → ℝ := fun ω => φ fun t => ε t ω
    have hWm : Measurable W := hφ.comp (measurable_pi_iff.mpr fun t => hm t)
    have hWV : IndepFun W (ε (n+1)) P := by
      have h1 := hi.indepFun_finset (Finset.range (n+1)) {n+1} (by simp) hm
      exact h1.comp hφ (measurable_pi_apply (⟨n+1, Finset.mem_singleton_self _⟩ : ({n+1} : Finset ℕ)))
    have hWt (ω : Ω) {t : ℕ} (ht : t ∈ Finset.range (n+1)) : W ω t = ε t ω := by simp only [W, φ, ht, dite_true]
    let ev : ℕ → (ℕ → ℝ) → ℝ := fun t e => e t
    have hev (t : ℕ) : Measurable (ev t) := measurable_pi_apply t
    have q1 (ω : Ω) : ivS11 x v ev (n+1) (W ω) = ivS11 x v ε (n+1) ω := by
      unfold ivS11; exact Finset.sum_congr rfl fun t ht => by simp only [ev, hWt ω ht]
    have q2 (ω : Ω) : ivS21 x v ev (n+1) (W ω) = ivS21 x v ε (n+1) ω := by
      unfold ivS21; exact Finset.sum_congr rfl fun t ht => by simp only [ev, hWt ω ht]
    have hsucc {t : ℕ} (ht : t ∈ Finset.range n) : t+1 ∈ Finset.range (n+1) := by
      rw [Finset.mem_range] at ht ⊢; omega
    have q3 (ω : Ω) : ivH1 x v ev n (W ω) = ivH1 x v ε n ω := by
      unfold ivH1; exact Finset.sum_congr rfl fun t ht => by simp only [ev, hWt ω (hsucc ht)]
    have q4 (ω : Ω) : ivH2 x v ev n (W ω) = ivH2 x v ε n ω := by
      unfold ivH2; exact Finset.sum_congr rfl fun t ht => by simp only [ev, hWt ω (hsucc ht)]
    have m1 (k : ℕ) : Measurable (ivS11 x v ev k) := by unfold ivS11; fun_prop
    have m2 (k : ℕ) : Measurable (ivS21 x v ev k) := by unfold ivS21; fun_prop
    have m3 (k : ℕ) : Measurable (ivH1 x v ev k) := by unfold ivH1; fun_prop
    have m4 (k : ℕ) : Measurable (ivH2 x v ev k) := by unfold ivH2; fun_prop
    have hs := slope_zero hWm (hm (n+1)) hWV (hne (n+1))
      (a := fun e => (ivS11 x v ev (n+1) e*(ivH2 x v ev n e+x (n+1)*v (n+1))-
        ivS21 x v ev (n+1) e*(ivH1 x v ev n e+x n*v (n+1)))-
        c*(ivS11 x v ev (n+1) e*s22 x (n+1)-s12 x (n+1)*ivS21 x v ev (n+1) e))
      (b := fun e => ∑ t ∈ Finset.range (n+1), (x t*x (n+1)-x (t+1)*x n)*(v t+ev t e))
      ((((m1 _).mul ((m4 _).add_const _)).sub ((m2 _).mul ((m3 _).add_const _))).sub
        ((((m1 _).mul_const _).sub ((m2 _).const_mul _)).const_mul _)) (by fun_prop) (by
        filter_upwards [h] with ω hω
        have hdet := hω.1
        have hc := hω.2
        unfold ivWeight at hc
        rw [div_eq_iff hdet, iv_numerator] at hc
        simp only [q1, q2, q3, q4]
        have e : ∑ t ∈ Finset.range (n+1), (x t*x (n+1)-x (t+1)*x n)*(v t+ev t (W ω)) =
            ∑ t ∈ Finset.range (n+1), (x t*x (n+1)-x (t+1)*x n)*(v t+ε t ω) :=
          Finset.sum_congr rfl fun t ht => by simp only [ev, hWt ω ht]
        rw [e]
        unfold ivDet at hc
        linarith)
    have hk := linear_stat_zero hm hi hne (fun t => x t*x (n+1)-x (t+1)*x n) v (n+1) (by
      filter_upwards [hs] with ω hω
      rw [← hω]
      exact Finset.sum_congr rfl fun t ht => by simp only [ev, hWt ω ht])
    -- all pairs are parallel to the last one, which is not zero
    have h1 : ∑ t ∈ Finset.range (n+1), x t*(x t*x (n+1)-x (t+1)*x n) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hk t ht, mul_zero]
    have h2 : ∑ t ∈ Finset.range (n+1), x (t+1)*(x t*x (n+1)-x (t+1)*x n) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hk t ht, mul_zero]
    have h3 : m0 x (n+1)*x (n+1) = s12 x (n+1)*x n := by
      rw [← sub_eq_zero, ← h1]; unfold m0 s12
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have h4 : s12 x (n+1)*x (n+1) = s22 x (n+1)*x n := by
      rw [← sub_eq_zero, ← h2]; unfold s12 s22
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have h5 : priceGram x (n+1)*x (n+1) = 0 := by
      unfold priceGram; linear_combination s22 x (n+1)*h3-s12 x (n+1)*h4
    have h6 : priceGram x (n+1)*x n = 0 := by
      unfold priceGram; linear_combination s12 x (n+1)*h3-m0 x (n+1)*h4
    exact hlast ⟨(mul_eq_zero.mp h6).resolve_left hx, (mul_eq_zero.mp h5).resolve_left hx⟩

theorem nonconst_of_atomless {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ} (h : ∀ c, P {ω | V ω = c} = 0) :
    ¬ ∃ c, V =ᵐ[P] fun _ => c := by
  rintro ⟨c, hc⟩
  obtain ⟨ω, h1, h2⟩ := (hc.and (measure_eq_zero_iff_ae_notMem.mp (h c))).exists
  exact h2 h1

/-- With errors that take no value with positive probability, the estimator is almost surely defined and the estimate is
not almost surely constant, for every path with `priceGram ≠ 0`. -/
theorem iv_not_constant_of_atomless {P : Measure Ω} [IsProbabilityMeasure P] (hm : ∀ t, Measurable (ε t))
    (hi : iIndepFun ε P) (hat : ∀ t c, P {ω | ε t ω = c} = 0) (x v : ℕ → ℝ) (T : ℕ) (hx : priceGram x T ≠ 0) :
    (∀ᵐ ω ∂P, ivDet x v ε T ω ≠ 0) ∧ ¬ ∃ c, (fun ω => ivWeight x v ε T ω) =ᵐ[P] fun _ => c := by
  have h1 : ∀ᵐ ω ∂P, ivDet x v ε T ω ≠ 0 := by
    have hk : ∃ t ∈ Finset.range T, x t*s22 x T-x (t+1)*s12 x T ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hx (gram_of_coeff hn)
    filter_upwards [linear_stat_ne_zero hm hi hat _ v T hk] with ω hω
    rwa [ivDet_eq]
  refine ⟨h1, fun ⟨c, hc⟩ => ?_⟩
  refine iv_not_constant hm hi (fun t => nonconst_of_atomless (hat t)) x v T hx c ?_
  filter_upwards [h1, hc] with ω h2 h3 using ⟨h2, h3⟩

theorem gaussian_atomless {P : Measure Ω} {V : Ω → ℝ} (hm : Measurable V) {μ : ℝ} {s : ℝ≥0} (hs : s ≠ 0)
    (h : P.map V = gaussianReal μ s) (c : ℝ) : P {ω | V ω = c} = 0 := by
  have e : P {ω | V ω = c} = P.map V {c} := (Measure.map_apply hm (measurableSet_singleton c)).symm
  have := nullSingletonClass_gaussianReal (μ := μ) hs
  rw [e, h]; exact measure_singleton c

end Prob

/-! ### Random prices -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

/-- The summed estimate as a function of the price path, the group's flow and all reporting errors. -/
noncomputable def sumEst (α : Fin M → ℝ) (T : ℕ) (z : ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin M → ℕ → ℝ)) : ℝ :=
  ∑ m, ivWeight z.1.1 (fun t => α m*z.1.2 t) (fun t (e : ℕ → ℝ) => e t) T (z.2 m)

/-- The determinant of one account as such a function. -/
def accDet (α : Fin M → ℝ) (T : ℕ) (m : Fin M) (z : ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin M → ℕ → ℝ)) : ℝ :=
  ivDet z.1.1 (fun t => α m*z.1.2 t) (fun t (e : ℕ → ℝ) => e t) T (z.2 m)

theorem accDet_measurable (α : Fin M → ℝ) (T : ℕ) (m : Fin M) : Measurable (accDet α T m) := by
  unfold accDet ivDet ivS11 ivS21 s12 s22; fun_prop

theorem sumEst_measurable (α : Fin M → ℝ) (T : ℕ) : Measurable (sumEst α T) := by
  unfold sumEst ivWeight ivDet ivS11 ivS21 ivH1 ivH2 s12 s22; fun_prop

theorem iv_measurable {ε : ℕ → Ω → ℝ} (hm : ∀ t, Measurable (ε t)) (x v : ℕ → ℝ) (T : ℕ) :
    Measurable fun ω => ivWeight x v ε T ω := by
  unfold ivWeight ivDet ivS11 ivS21 ivH1 ivH2; fun_prop

/-- Given the path, the estimates of the sub-accounts are independent. -/
theorem iv_indep {P : Measure Ω} {ε : Fin M → ℕ → Ω → ℝ} (hacc : iIndepFun (fun m ω t => ε m t ω) P)
    (x : ℕ → ℝ) (v : Fin M → ℕ → ℝ) (T : ℕ) : iIndepFun (fun m ω => ivWeight x (v m) (ε m) T ω) P :=
  hacc.comp (fun m e => ivWeight x (v m) (fun t (e : ℕ → ℝ) => e t) T e) fun m =>
    iv_measurable (fun t => measurable_pi_apply t) x (v m) T

/-- **T3.2(i), sampling error with random prices.** The price path `x` and the group's flow `u` are random; the error
sequences of the accounts are independent of each other and of `(x, u)`. If on a set `S` of paths of positive
probability some sub-account estimate is not almost surely constant given the path, then the sum of the estimates is
not almost surely equal to `w`. The estimates themselves are dependent, through the common path. -/
theorem appendix_T3_2_i_sampling_error_of_path (P : Measure Ω) [IsProbabilityMeasure P] (x u : ℕ → Ω → ℝ)
    (ε : Fin M → ℕ → Ω → ℝ) (α : Fin M → ℝ) (hx : ∀ t, Measurable (x t)) (hu : ∀ t, Measurable (u t))
    (hε : ∀ m t, Measurable (ε m t)) (hacc : iIndepFun (fun m ω t => ε m t ω) P)
    (hpath : IndepFun (fun ω => ((fun t => x t ω), fun t => u t ω)) (fun ω m t => ε m t ω) P) (T : ℕ)
    (S : Set ((ℕ → ℝ) × (ℕ → ℝ))) (hS : P.map (fun ω => ((fun t => x t ω), fun t => u t ω)) S ≠ 0)
    (hne : ∀ h ∈ S, ∃ m, ¬ ∃ c, (fun ω => ivWeight h.1 (fun t => α m*h.2 t) (ε m) T ω) =ᵐ[P] fun _ => c) (w : ℝ) :
    ¬ ∀ᵐ ω ∂P, ∑ m, ivWeight (fun t => x t ω) (fun t => α m*u t ω) (ε m) T ω = w := by
  intro h
  have hH : Measurable fun ω => ((fun t => x t ω), fun t => u t ω) :=
    (measurable_pi_iff.mpr hx).prodMk (measurable_pi_iff.mpr hu)
  have hE : Measurable fun ω m t => ε m t ω := measurable_pi_iff.mpr fun m => measurable_pi_iff.mpr (hε m)
  have h1 : ∀ᵐ p ∂(P.map fun ω => ((fun t => x t ω), fun t => u t ω)),
      ∀ᵐ ω ∂P, ∑ m, ivWeight p.1 (fun t => α m*p.2 t) (ε m) T ω = w :=
    ae_slice hH hE hpath (measurableSet_eq_fun (sumEst_measurable α T) (measurable_const (a := w))) h
  have h2 : ∃ p ∈ S, ∀ᵐ ω ∂P, ∑ m, ivWeight p.1 (fun t => α m*p.2 t) (ε m) T ω = w := by
    by_contra hn
    exact hS (measure_mono_null (fun p hp hall => hn ⟨p, hp, hall⟩) (ae_iff.mp h1))
  obtain ⟨p, hp, h3⟩ := h2
  obtain ⟨m, hm⟩ := hne p hp
  exact appendix_T3_2_i_sum_not_exact P (fun m ω => ivWeight p.1 (fun t => α m*p.2 t) (ε m) T ω)
    (fun m => iv_measurable (hε m) _ _ T) (iv_indep hacc p.1 (fun m t => α m*p.2 t) T) m hm w h3

/-- **T3.2(i), the estimated sum has sampling error.** Random prices and flow; reporting errors independent across
accounts, across dates and of `(x, u)`, and at no date almost surely constant (any law with positive variance). If the
pairs `(x_t, x_{t+1})`, `t < T`, are not all parallel with positive probability, then it is not the case that almost
surely all sub-account estimates are defined and their sum equals `w`. -/
theorem appendix_T3_2_i_sampling_error (P : Measure Ω) [IsProbabilityMeasure P] (x u : ℕ → Ω → ℝ)
    (ε : Fin M → ℕ → Ω → ℝ) (α : Fin M → ℝ) (hα : ∑ m, α m = 1) (hx : ∀ t, Measurable (x t))
    (hu : ∀ t, Measurable (u t)) (hε : ∀ m t, Measurable (ε m t)) (hacc : iIndepFun (fun m ω t => ε m t ω) P)
    (hdates : ∀ m, iIndepFun (ε m) P) (hne : ∀ m t, ¬ ∃ c, ε m t =ᵐ[P] fun _ => c)
    (hpath : IndepFun (fun ω => ((fun t => x t ω), fun t => u t ω)) (fun ω m t => ε m t ω) P) (T : ℕ)
    (hrel : ¬ ∀ᵐ ω ∂P, priceGram (fun t => x t ω) T = 0) (w : ℝ) :
    ¬ ∀ᵐ ω ∂P, (∀ m, ivDet (fun t => x t ω) (fun t => α m*u t ω) (ε m) T ω ≠ 0) ∧
      ∑ m, ivWeight (fun t => x t ω) (fun t => α m*u t ω) (ε m) T ω = w := by
  intro h
  have hH : Measurable fun ω => ((fun t => x t ω), fun t => u t ω) :=
    (measurable_pi_iff.mpr hx).prodMk (measurable_pi_iff.mpr hu)
  have hE : Measurable fun ω m t => ε m t ω := measurable_pi_iff.mpr fun m => measurable_pi_iff.mpr (hε m)
  have hB : MeasurableSet
      {z : ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin M → ℕ → ℝ) | (∀ m, accDet α T m z ≠ 0) ∧ sumEst α T z = w} := by
    have h1 : MeasurableSet (⋂ m, {z | accDet α T m z = 0}ᶜ) :=
      MeasurableSet.iInter fun m => (measurableSet_eq_fun (accDet_measurable α T m) measurable_const).compl
    have h2 := h1.inter (measurableSet_eq_fun (sumEst_measurable α T) (measurable_const (a := w)))
    convert h2 using 1
    ext z; simp
  have h1 : ∀ᵐ p ∂(P.map fun ω => ((fun t => x t ω), fun t => u t ω)), ∀ᵐ ω ∂P,
      (∀ m, ivDet p.1 (fun t => α m*p.2 t) (ε m) T ω ≠ 0) ∧
        ∑ m, ivWeight p.1 (fun t => α m*p.2 t) (ε m) T ω = w := ae_slice hH hE hpath hB h
  have hG : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | priceGram p.1 T = 0} :=
    measurableSet_eq_fun (by unfold priceGram m0 s12 s22; fun_prop) measurable_const
  apply hrel
  refine (ae_map_iff hH.aemeasurable hG).mp (h1.mono fun p hp => ?_)
  by_contra hgram
  have hM : Nonempty (Fin M) := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hα
    exact zero_ne_one hα
  obtain ⟨m⟩ := hM
  have h2 : ∃ c, (fun ω => ivWeight p.1 (fun t => α m*p.2 t) (ε m) T ω) =ᵐ[P] fun _ => c := by
    by_contra hn
    exact appendix_T3_2_i_sum_not_exact P (fun m ω => ivWeight p.1 (fun t => α m*p.2 t) (ε m) T ω)
      (fun m => iv_measurable (hε m) _ _ T) (iv_indep hacc p.1 (fun m t => α m*p.2 t) T) m hn w (hp.mono fun _ h => h.2)
  obtain ⟨c, hc⟩ := h2
  refine iv_not_constant (hε m) (hdates m) (hne m) p.1 (fun t => α m*p.2 t) T hgram c ?_
  filter_upwards [hp, hc] with ω h3 h4 using ⟨h3.1 m, h4⟩

/-- **The same with normal errors.** Every `ε_{m,t}` is normal with positive variance. Then the sum of the estimates
is not almost surely equal to `w`, and wherever the path has `priceGram ≠ 0` every estimate is almost surely defined. -/
theorem appendix_T3_2_i_sampling_error_gaussian (P : Measure Ω) [IsProbabilityMeasure P] (x u : ℕ → Ω → ℝ)
    (ε : Fin M → ℕ → Ω → ℝ) (α : Fin M → ℝ) (hα : ∑ m, α m = 1) (hx : ∀ t, Measurable (x t))
    (hu : ∀ t, Measurable (u t)) (hε : ∀ m t, Measurable (ε m t)) (hacc : iIndepFun (fun m ω t => ε m t ω) P)
    (hdates : ∀ m, iIndepFun (ε m) P) (σ2 : Fin M → ℝ≥0) (hσ : ∀ m, σ2 m ≠ 0)
    (hlaw : ∀ m t, P.map (ε m t) = gaussianReal 0 (σ2 m))
    (hpath : IndepFun (fun ω => ((fun t => x t ω), fun t => u t ω)) (fun ω m t => ε m t ω) P) (T : ℕ)
    (hrel : ¬ ∀ᵐ ω ∂P, priceGram (fun t => x t ω) T = 0) (w : ℝ) :
    (¬ ∀ᵐ ω ∂P, ∑ m, ivWeight (fun t => x t ω) (fun t => α m*u t ω) (ε m) T ω = w) ∧
    ∀ m, ∀ᵐ ω ∂P, priceGram (fun t => x t ω) T ≠ 0 → ivDet (fun t => x t ω) (fun t => α m*u t ω) (ε m) T ω ≠ 0 := by
  have hat (m : Fin M) (t : ℕ) := gaussian_atomless (hε m t) (hσ m) (hlaw m t)
  have hH : Measurable fun ω => ((fun t => x t ω), fun t => u t ω) :=
    (measurable_pi_iff.mpr hx).prodMk (measurable_pi_iff.mpr hu)
  have hE : Measurable fun ω m t => ε m t ω := measurable_pi_iff.mpr fun m => measurable_pi_iff.mpr (hε m)
  have hgm : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => priceGram p.1 T := by unfold priceGram m0 s12 s22; fun_prop
  constructor
  · have hM : Nonempty (Fin M) := by
      by_contra hM
      rw [not_nonempty_iff] at hM
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hα
      exact zero_ne_one hα
    refine appendix_T3_2_i_sampling_error_of_path P x u ε α hx hu hε hacc hpath T {p | priceGram p.1 T ≠ 0}
      (fun h0 => hrel ?_)
      (fun p hp => ⟨hM.some, (iv_not_constant_of_atomless (hε _) (hdates _) (hat _) p.1 _ T hp).2⟩) w
    exact (ae_map_iff hH.aemeasurable (measurableSet_eq_fun hgm measurable_const)).mp (ae_iff.mpr h0)
  · intro m
    have hB : MeasurableSet {z : ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin M → ℕ → ℝ) | priceGram z.1.1 T ≠ 0 ∧ accDet α T m z = 0} :=
      (measurableSet_eq_fun (hgm.comp measurable_fst) measurable_const).compl.inter
        (measurableSet_eq_fun (accDet_measurable α T m) measurable_const)
    have h1 : (P.map fun ω => ((fun t => x t ω), fun t => u t ω)).prod (P.map fun ω m t => ε m t ω)
        {z | priceGram z.1.1 T ≠ 0 ∧ accDet α T m z = 0} = 0 := by
      rw [Measure.measure_prod_null hB]
      refine Eventually.of_forall fun p => ?_
      show (P.map fun ω m t => ε m t ω) _ = 0
      rw [Measure.map_apply hE (measurable_prodMk_left hB)]
      by_cases hg : priceGram p.1 T = 0
      · refine measure_mono_null (fun ω hω => ?_) measure_empty
        exact absurd hg hω.1
      · have h2 := (iv_not_constant_of_atomless (hε m) (hdates m) (hat m) p.1 (fun t => α m*p.2 t) T hg).1
        exact measure_mono_null (fun ω hω => fun hn => hn hω.2) (ae_iff.mp h2)
    rw [← hpath.map_prod_eq_prod_map_map hH.aemeasurable hE.aemeasurable, Measure.map_apply (hH.prodMk hE) hB] at h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with ω hω hg hd
    exact hω ⟨hg, hd⟩

/-! ### The condition on the path holds in the model -/

/-- **Relevance.** Let `x_2 = f + ξ` with an innovation `ξ` that is independent of `(x_0, x_1, f)` and not almost
surely constant, and let `x_0` not be almost surely zero. Then for every `T ≥ 2` the pairs `(x_t, x_{t+1})`, `t < T`,
are not all parallel with positive probability. -/
theorem gram_relevant (P : Measure Ω) [IsProbabilityMeasure P] (x : ℕ → Ω → ℝ) (f ξ : Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hf : Measurable f) (hξ : Measurable ξ) (hstep : ∀ᵐ ω ∂P, x 2 ω = f ω+ξ ω)
    (hi : IndepFun (fun ω => (x 0 ω, x 1 ω, f ω)) ξ P) (hne : ¬ ∃ c, ξ =ᵐ[P] fun _ => c)
    (h0 : ¬ ∀ᵐ ω ∂P, x 0 ω = 0) {T : ℕ} (hT : 2 ≤ T) : ¬ ∀ᵐ ω ∂P, priceGram (fun t => x t ω) T = 0 := by
  intro h
  refine h0 (slope_zero (W := fun ω => (x 0 ω, x 1 ω, f ω)) (by fun_prop) hξ hi hne
    (a := fun p => p.1*p.2.2-p.2.1^2) (b := fun p => p.1) (by fun_prop) (by fun_prop) ?_)
  filter_upwards [h, hstep] with ω h1 h2
  have h3 : priceGram (fun t => x t ω) 2 ≤ 0 := h1 ▸ gram_mono _ hT
  rw [gram_two] at h3
  have h4 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))
  simp only [h2] at h4
  linarith

/-- **T3.2(i), the estimated sum has sampling error, in the printed model.** The price path `p` on the whole time line
is random, the flow of the group is any measurable function of it, and the reporting errors are independent of the path,
across accounts and across dates, and not almost surely constant. The price at date `2` has an innovation `ξ`, not
almost surely constant and independent of the two earlier prices and of the prediction `f`, and the price at date `0` is
not almost surely zero. Then for every split and every record length `T ≥ 2` it is not the case that almost surely all
estimates are defined and their sum equals `w`. -/
theorem appendix_T3_2_i_sampling_error_model (P : Measure Ω) [IsProbabilityMeasure P] (p : ℤ → Ω → ℝ)
    (flow : (ℤ → ℝ) → ℕ → ℝ) (f ξ : Ω → ℝ) (ε : Fin M → ℕ → Ω → ℝ) (α : Fin M → ℝ) (hα : ∑ m, α m = 1)
    (hp : ∀ t, Measurable (p t)) (hflow : Measurable flow) (hf : Measurable f) (hξ : Measurable ξ)
    (hε : ∀ m t, Measurable (ε m t)) (hacc : iIndepFun (fun m ω t => ε m t ω) P) (hdates : ∀ m, iIndepFun (ε m) P)
    (hne : ∀ m t, ¬ ∃ c, ε m t =ᵐ[P] fun _ => c) (hpath : IndepFun (fun ω t => p t ω) (fun ω m t => ε m t ω) P)
    (hstep : ∀ᵐ ω ∂P, p 2 ω = f ω+ξ ω) (hi : IndepFun (fun ω => (p 0 ω, p 1 ω, f ω)) ξ P)
    (hξne : ¬ ∃ c, ξ =ᵐ[P] fun _ => c) (h0 : ¬ ∀ᵐ ω ∂P, p 0 ω = 0) {T : ℕ} (hT : 2 ≤ T) (w : ℝ) :
    ¬ ∀ᵐ ω ∂P, (∀ m, ivDet (fun t => p t ω) (fun t => α m*flow (fun s => p s ω) t) (ε m) T ω ≠ 0) ∧
      ∑ m, ivWeight (fun t => p t ω) (fun t => α m*flow (fun s => p s ω) t) (ε m) T ω = w := by
  have hpm : Measurable fun ω (t : ℤ) => p t ω := measurable_pi_iff.mpr hp
  refine appendix_T3_2_i_sampling_error P (fun t => p t) (fun t ω => flow (fun s => p s ω) t) ε α hα (fun t => hp t)
    (fun t => (measurable_pi_apply t).comp (hflow.comp hpm)) hε hacc hdates hne ?_ T ?_ w
  · exact hpath.comp (φ := fun q : ℤ → ℝ => ((fun t : ℕ => q t), flow q)) (ψ := id)
      ((measurable_pi_iff.mpr fun t => measurable_pi_apply _).prodMk hflow) measurable_id
  · exact gram_relevant P (fun t => p t) f ξ (fun t => hp t) hf hξ hstep hi hξne h0 hT

end Random

/-! ### The model of Proposition S5.2 -/

section Printed

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

/-- `Z` is almost surely a measurable function of the innovations up to date `t`. -/
def Causal (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (t : ℤ) (Z : Ω → ℝ) : Prop :=
  ∃ G : (Iic t → ℝ) → ℝ, Measurable G ∧ Z =ᵐ[P] fun ω => G fun s => ξ s ω

/-- The innovations up to date `t` are independent of the next one. -/
theorem past_indep {P : Measure Ω} {ξ : ℤ → Ω → ℝ} (hm : ∀ t, Measurable (ξ t)) (hi : iIndepFun ξ P) (t : ℤ) :
    IndepFun (fun ω (s : Iic t) => ξ s ω) (ξ (t+1)) P := by
  rw [IndepFun_iff_Indep]
  have h1 := indep_iSup_of_disjoint (fun s => (hm s).comap_le) hi.iIndep
    (S := Iic t) (T := {t+1}) (Set.disjoint_singleton_right.mpr (by simp))
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · exact le_iSup₂_of_le (t+1) (Set.mem_singleton _) le_rfl
  · unfold MeasurableSpace.pi
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun s => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le s.1 s.2 le_rfl

theorem nonconst_of_variance {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ} (h0 : ∫ ω, V ω ∂P = 0)
    (h2 : 0 < ∫ ω, V ω^2 ∂P) : ¬ ∃ c, V =ᵐ[P] fun _ => c := by
  rintro ⟨c, hc⟩
  rw [integral_congr_ae hc] at h0
  have h3 : ∫ ω, V ω^2 ∂P = ∫ _, c^2 ∂P := integral_congr_ae (hc.mono fun ω h => by simp only [h])
  rw [h3] at h2
  simp only [integral_const, probReal_univ, one_smul] at h0 h2
  rw [h0] at h2
  norm_num at h2

/-- **T3.2(i), the estimated sum has sampling error, in the model of Proposition S5.2.** Prices and signals solve the
closed loop driven by independent centered innovations of positive variance, and are causal. Group `i` has flow
`q_i y_i`, split over `M` linked accounts with shares `α_m` that sum to one; account `m` is reported with centered
errors of positive variance, independent across dates, across accounts and of the whole innovation sequence. Then for
every `T ≥ 2` it is not the case that almost surely every sub-account estimate is defined and the estimates sum to the
weight `w` (or to any other number). No density, no limit theorem and no condition on the price path are used. -/
theorem appendix_T3_2_i_sampling_error_printed {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι)
    (q η : ι → ℝ) (a κ : ℝ) (ξ p : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ)
    (hloop : Paper1Revision85.StationaryLoop P s q η a κ ξ p y) (hξ : ∀ t, Measurable (ξ t)) (hξi : iIndepFun ξ P)
    (hξ0 : ∀ t, ∫ ω, ξ t ω ∂P = 0) (hξ2 : ∀ t, 0 < ∫ ω, ξ t ω^2 ∂P)
    (hp : ∀ t, Measurable (p t)) (hy : ∀ j ∈ s, ∀ t, Measurable (y j t)) (hpc : ∀ t, Causal P ξ t (p t))
    (hyc : ∀ j ∈ s, ∀ t, Causal P ξ t (y j t)) {i : ι} (hi : i ∈ s) (ε : Fin M → ℕ → Ω → ℝ) (α : Fin M → ℝ)
    (hα : ∑ m, α m = 1) (hε : ∀ m t, Measurable (ε m t)) (hacc : iIndepFun (fun m ω t => ε m t ω) P)
    (hdates : ∀ m, iIndepFun (ε m) P) (hε0 : ∀ m t, ∫ ω, ε m t ω ∂P = 0) (hε2 : ∀ m t, 0 < ∫ ω, ε m t ω^2 ∂P)
    (hnoise : IndepFun (fun ω t => ξ t ω) (fun ω m t => ε m t ω) P) {T : ℕ} (hT : 2 ≤ T) (w : ℝ) :
    ¬ ∀ᵐ ω ∂P, (∀ m, ivDet (fun t => p t ω) (fun t => α m*(q i*y i t ω)) (ε m) T ω ≠ 0) ∧
      ∑ m, ivWeight (fun t => p t ω) (fun t => α m*(q i*y i t ω)) (ε m) T ω = w := by
  choose Gp hGp hGpe using hpc
  choose! Gy hGy hGye using hyc
  -- the prediction of the next price from date `t`, as a function of past innovations
  let F : (t : ℤ) → (Iic t → ℝ) → ℝ := fun t r => a*Gp t r+κ*∑ j ∈ s, q j*Gy j t r
  have hFm (t : ℤ) : Measurable (F t) :=
    ((hGp t).const_mul a).add ((Finset.measurable_sum s fun j hj => (hGy j hj t).const_mul (q j)).const_mul κ)
  let f : ℤ → Ω → ℝ := fun t ω => a*p t ω+κ*∑ j ∈ s, q j*y j t ω
  have hfm (t : ℤ) : Measurable (f t) :=
    ((hp t).const_mul a).add ((Finset.measurable_sum s fun j hj => (hy j hj t).const_mul (q j)).const_mul κ)
  have hfe (t : ℤ) : f t =ᵐ[P] fun ω => F t fun r => ξ r ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ j ∈ s, y j t ω = Gy j t fun r => ξ r ω :=
      (Finset.eventually_all s).mpr fun j hj => hGye j hj t
    filter_upwards [hGpe t, h1] with ω h2 h3
    simp only [f, F]
    rw [h2, Finset.sum_congr rfl fun j hj => by rw [h3 j hj]]
  have hne (t : ℤ) := nonconst_of_variance (hξ0 t) (hξ2 t)
  refine appendix_T3_2_i_sampling_error P (fun t => p t) (fun t ω => q i*y i t ω) ε α hα (fun t => hp t)
    (fun t => (hy i hi t).const_mul _) hε hacc hdates (fun m t => nonconst_of_variance (hε0 m t) (hε2 m t)) ?_ T ?_ w
  · -- prices and flow are functions of the innovations
    let Φ : (ℤ → ℝ) → (ℕ → ℝ) × (ℕ → ℝ) := fun e => ((fun t => Gp t fun r => e r), fun t => q i*Gy i t fun r => e r)
    have hΦ : Measurable Φ := by
      refine (measurable_pi_iff.mpr fun t => ?_).prodMk (measurable_pi_iff.mpr fun t => ?_)
      · exact (hGp t).comp (measurable_pi_iff.mpr fun r => measurable_pi_apply _)
      · exact ((hGy i hi t).comp (measurable_pi_iff.mpr fun r => measurable_pi_apply _)).const_mul _
    refine (hnoise.comp hΦ measurable_id).congr ?_ (EventuallyEq.refl _ _)
    have h1 : ∀ᵐ ω ∂P, ∀ t : ℕ, p t ω = Gp t fun r => ξ r ω := ae_all_iff.mpr fun t => hGpe t
    have h2 : ∀ᵐ ω ∂P, ∀ t : ℕ, y i t ω = Gy i t fun r => ξ r ω := ae_all_iff.mpr fun t => hGye i hi t
    filter_upwards [h1, h2] with ω h3 h4
    simp only [Function.comp_apply, Φ]
    exact Prod.ext (funext fun t => (h3 t).symm) (funext fun t => by simp only [h4 t])
  · refine gram_relevant P (fun t => p t) (f 1) (ξ 2) (fun t => hp t) (hfm 1) (hξ 2) (hloop.price 1) ?_ (hne 2) ?_ hT
    · let Ψ : (Iic (1:ℤ) → ℝ) → ℝ × ℝ × ℝ := fun r =>
        (Gp 0 fun k => r ⟨k, show (k:ℤ) ≤ 1 from (show (k:ℤ) ≤ 0 from k.2).trans zero_le_one⟩, Gp 1 r, F 1 r)
      have hΨ : Measurable Ψ := by
        refine Measurable.prodMk ?_ ((hGp 1).prodMk (hFm 1))
        exact (hGp 0).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply _)
      refine ((past_indep hξ hξi 1).comp hΨ measurable_id).congr ?_ (EventuallyEq.refl _ _)
      filter_upwards [hGpe 0, hGpe 1, hfe 1] with ω h1 h2 h3
      simp only [Function.comp_apply, Ψ]
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
    · intro h0
      refine hne 0 (const_of_indep_sum_const (Y := f (-1)) (w := 0) (hξ 0) ?_ ?_)
      · exact (((past_indep hξ hξi (-1)).comp (hFm (-1)) measurable_id).congr (hfe (-1)).symm
          (EventuallyEq.refl _ _)).symm
      · filter_upwards [h0, hloop.price (-1)] with ω h1 h2
        have h3 : p 0 ω = f (-1) ω+ξ 0 ω := h2
        have h4 : p 0 ω = 0 := h1
        linarith

end Printed

end Paper1Revision95E
