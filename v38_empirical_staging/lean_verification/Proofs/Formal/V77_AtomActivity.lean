import Mathlib

/-!
# prop:atom_activity: the atom depends on the number of trades

Given a common factor `z`, the flows `X i`, `i ∈ s`, are independent under `κ z`, each zero with
probability at least `q₀ ∈ (0,1)`; `act P X s = Σ_i P(X i ≠ 0)` is the expected number of nonzero
flows.  The unconditional law is `ν.bind κ`, with `ν` the law of the factor.

* One value of the factor: `atom_lower`, `atom_upper`; no independence: `atom_union`.
* With the factor: `activity_bounds`, `activity_bounds_print`, `activity_union`.
* Along a sequence: `activity_limit`.

Differences from print.
* The upper bound is proved with constant `0.627` (`√(π/8)`), which implies the printed `0.905`
  (`activity_bounds_print`).  The proof is by characteristic functions, not by the printed Bernoulli
  decomposition: `P(S=0)` is the mean of `E e^{itS}` over `t`, `|E e^{itX}|² = E cos(t(X-X'))`, and
  Jensen's inequality reduces to one frequency, where `1 - cos x ≥ 2x²/π²` gives a Gaussian integral.
* `min{1, c (q₀ a)^{-1/2}}` is read as `1` at `a = 0` (`ub`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace V77Activity

/-! ## Mean over one frequency -/

/-- `h(θ) = exp(-½ Λ (1 - cos θ))`. -/
noncomputable def h (L θ : ℝ) : ℝ := Real.exp (-(L / 2) * (1 - Real.cos θ))

lemma h_cont (L : ℝ) : Continuous (h L) := by unfold h; fun_prop
lemma h_pos (L θ : ℝ) : 0 < h L θ := Real.exp_pos _
lemma h_le_one {L : ℝ} (hL : 0 ≤ L) (θ : ℝ) : h L θ ≤ 1 := by
  unfold h; rw [Real.exp_le_one_iff]
  nlinarith [mul_nonneg hL (sub_nonneg.2 (Real.cos_le_one θ))]
lemma h_per (L : ℝ) : Function.Periodic (h L) (2 * Real.pi) := fun θ => by
  unfold h; rw [Real.cos_add_two_pi]
lemma h_int (L a b : ℝ) : IntervalIntegrable (h L) volume a b := (h_cont L).intervalIntegrable _ _

/-- One period. -/
noncomputable def H (L : ℝ) : ℝ := ∫ θ in (-Real.pi)..Real.pi, h L θ

lemma H_nonneg (L : ℝ) : 0 ≤ H L :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (h_pos L _).le

lemma H_le {L : ℝ} (hL : 0 < L) : H L ≤ Real.pi * √(Real.pi / L) := by
  have hp := Real.pi_pos
  have hb : 0 < L / Real.pi ^ 2 := by positivity
  have hI : Integrable fun x : ℝ => Real.exp (-(L / Real.pi ^ 2) * x ^ 2) := integrable_exp_neg_mul_sq hb
  calc H L ≤ ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(L / Real.pi ^ 2) * θ ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith) (h_int _ _ _) hI.intervalIntegrable
          fun θ hθ => ?_
        unfold h
        rw [Real.exp_le_exp]
        have := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 hθ)
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ L / 2)
        have e : L / 2 * (1 - 2 / Real.pi ^ 2 * θ ^ 2) = L / 2 - L / Real.pi ^ 2 * θ ^ 2 := by
          field_simp
        rw [e] at h2; linarith
    _ ≤ ∫ θ, Real.exp (-(L / Real.pi ^ 2) * θ ^ 2) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral hI (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = √(Real.pi / (L / Real.pi ^ 2)) := integral_gaussian _
    _ = Real.pi * √(Real.pi / L) := by
        rw [show Real.pi / (L / Real.pi ^ 2) = Real.pi ^ 2 * (Real.pi / L) by field_simp,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]

/-- Mean over `[-T, T]` at frequency `x ≠ 0`. -/
lemma mean_le (L : ℝ) {T x : ℝ} (hT : 0 < T) (hx : x ≠ 0) :
    (∫ t in (-T)..T, h L (t * x)) / (2 * T) ≤
      (1 / (2 * Real.pi) + 1 / (2 * |x|) * T⁻¹) * H L := by
  have hp := Real.pi_pos
  have hx' : 0 < |x| := abs_pos.2 hx
  have ee : ∀ t, h L (t * x) = h L (t * |x|) := fun t => by
    unfold h
    rcases abs_choice x with e | e <;> rw [e]
    rw [mul_neg, Real.cos_neg]
  simp only [ee]
  rw [intervalIntegral.integral_comp_mul_right _ hx'.ne', smul_eq_mul]
  set R := T * |x| with hR
  have hR0 : 0 < R := mul_pos hT hx'
  rw [neg_mul, ← hR]
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, R ≤ n * Real.pi ∧ (n : ℝ) ≤ R / Real.pi + 1 :=
    ⟨⌈R / Real.pi⌉₊, by rw [← div_le_iff₀ hp]; exact Nat.le_ceil _,
      (Nat.ceil_lt_add_one (by positivity)).le⟩
  have h1 : ∫ t in (-R)..R, h L t ≤ ∫ t in (-(n * Real.pi))..(n * Real.pi), h L t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hn1
      (Eventually.of_forall fun _ => (h_pos L _).le) (h_int _ _ _)
  have h2 : ∫ t in (-(n * Real.pi))..(n * Real.pi), h L t = n * H L := by
    have a := (h_per L).intervalIntegral_add_zsmul_eq n (-(n * Real.pi)) fun _ _ => h_int _ _ _
    have b := (h_per L).intervalIntegral_add_eq (-(n * Real.pi)) (-Real.pi)
    rw [b, show -Real.pi + 2 * Real.pi = Real.pi by ring] at a
    simp only [zsmul_eq_mul, Int.cast_natCast] at a
    rw [show -(n * Real.pi) + n * (2 * Real.pi) = n * Real.pi by ring] at a
    exact a
  have h3 : ∫ t in (-R)..R, h L t ≤ (R / Real.pi + 1) * H L :=
    (h1.trans h2.le).trans (mul_le_mul_of_nonneg_right hn2 (H_nonneg L))
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hx'.le)).trans (le_of_eq ?_)
  rw [hR]; field_simp

lemma mean_le_one {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (∫ t in (-T)..T, h L (t * x)) / (2 * T) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : ∫ t in (-T)..T, h L (t * x) ≤ ∫ _ in (-T)..T, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith)
      (((h_cont L).comp (continuous_mul_const x)).intervalIntegrable _ _)
      intervalIntegrable_const fun _ _ => h_le_one hL _
  refine this.trans (le_of_eq ?_)
  simp; ring

/-! ## Symmetrized laws -/

/-- Law of `X - X'`. -/
noncomputable def sym (p : Measure ℝ) : Measure ℝ := p ∗ (p.map (-1 * ·))

instance (p : Measure ℝ) [IsProbabilityMeasure p] : IsProbabilityMeasure (sym p) := by
  unfold sym; infer_instance

lemma normSq_charFun (p : Measure ℝ) [IsProbabilityMeasure p] (t : ℝ) :
    ‖charFun p t‖ ^ 2 = ∫ x, Real.cos (t * x) ∂(sym p) := by
  have h1 : charFun (sym p) t = ((‖charFun p t‖ ^ 2 : ℝ) : ℂ) := by
    unfold sym
    rw [charFun_conv, charFun_map_mul, neg_one_mul, charFun_neg, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h2 : (charFun (sym p) t).re = ∫ x, Real.cos (t * x) ∂(sym p) := by
    rw [charFun_apply_real]
    have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (sym p) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have := integral_re hi
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    congr 1; funext x
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [← h2, h1, Complex.ofReal_re]

lemma cos_int (q : Measure ℝ) [IsFiniteMeasure q] (t : ℝ) :
    Integrable (fun x => 1 - Real.cos (t * x)) q :=
  (integrable_const _).sub (Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun x => Real.abs_cos_le_one _))

lemma norm_charFun_le_exp (p : Measure ℝ) [IsProbabilityMeasure p] (t : ℝ) :
    ‖charFun p t‖ ≤ Real.exp (-(1 / 2) * ∫ x, (1 - Real.cos (t * x)) ∂(sym p)) := by
  have hc : Integrable (fun x => Real.cos (t * x)) (sym p) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => Real.abs_cos_le_one _)
  rw [integral_sub (integrable_const _) hc, ← normSq_charFun]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
  rw [← Real.exp_nat_mul]
  have := Real.add_one_le_exp (‖charFun p t‖ ^ 2 - 1)
  refine (by linarith : _ ≤ Real.exp (‖charFun p t‖ ^ 2 - 1)).trans (le_of_eq ?_)
  congr 1; push_cast; ring

/-- `P(X ≠ X') ≥ 2 P(X = 0) P(X ≠ 0)`. -/
lemma sym_mass (p : Measure ℝ) [IsProbabilityMeasure p] :
    2 * (p.real {0} * p.real {0}ᶜ) ≤ (sym p).real {0}ᶜ := by
  have hm0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hneg : Measurable fun x : ℝ => -1 * x := by fun_prop
  have a1 : (p.map (-1 * ·)).real {0} = p.real {0} := by
    rw [map_measureReal_apply hneg hm0]; congr 1; ext x; simp
  have a2 : (p.map (-1 * ·)).real {0}ᶜ = p.real {0}ᶜ := by
    rw [map_measureReal_apply hneg hm0.compl]; congr 1; ext x; simp
  have hadd : Measurable fun z : ℝ × ℝ => z.1 + z.2 := by fun_prop
  have e : (sym p).real {0}ᶜ =
      (p.prod (p.map (-1 * ·))).real ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' {0}ᶜ) := by
    unfold sym Measure.conv; exact map_measureReal_apply hadd hm0.compl
  have hd : Disjoint (({0} : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) (({0}ᶜ : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
    Set.disjoint_left.2 fun z a b => b.1 a.1
  have hu := measureReal_union (μ := p.prod (p.map (-1 * ·))) hd (hm0.compl.prod hm0)
  rw [measureReal_prod_prod, measureReal_prod_prod, a1, a2] at hu
  rw [e]
  refine le_trans (le_of_eq (by rw [hu]; ring)) (measureReal_mono ?_)
  rintro ⟨x, y⟩ (⟨a, b⟩ | ⟨a, b⟩)
  · simp only [mem_singleton_iff, mem_compl_iff] at a b ⊢
    show ¬ x + y = 0; rw [a, zero_add]; exact b
  · simp only [mem_singleton_iff, mem_compl_iff] at a b ⊢
    show ¬ x + y = 0; rw [b, add_zero]; exact a

/-! ## One value of the factor -/

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}

/-- Expected number of nonzero flows. -/
noncomputable def act (P : Measure Ω) (X : ι → Ω → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, P.real {ω | X i ω ≠ 0}

lemma act_nonneg : 0 ≤ act P X s := Finset.sum_nonneg fun _ _ => measureReal_nonneg

/-- **Union bound**, without independence. -/
theorem atom_union [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) :
    1 - act P X s ≤ P.real {ω | ∑ i ∈ s, X i ω = 0} := by
  have hS : MeasurableSet {ω | ∑ i ∈ s, X i ω = 0} :=
    (Finset.measurable_sum _ fun i _ => hX i) (measurableSet_singleton 0)
  have h1 := probReal_compl_eq_one_sub (μ := P) hS
  have h2 : P.real {ω | ∑ i ∈ s, X i ω = 0}ᶜ ≤ act P X s := by
    refine (measureReal_mono (s₂ := ⋃ i ∈ s, {ω | X i ω ≠ 0}) (fun ω hω => ?_)
      (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    exact hω (Finset.sum_eq_zero fun i hi => by simpa using hn i hi)
  linarith

lemma pow_le_of_mem {q0 z : ℝ} (hq : 0 < q0) (hq1 : q0 < 1) (h0 : q0 ≤ z) (h1 : z ≤ 1) :
    q0 ^ ((1 - z) / (1 - q0)) ≤ z := by
  have hz : 0 < z := hq.trans_le h0
  have hd : 0 < 1 - q0 := by linarith
  rw [Real.rpow_def_of_pos hq, ← Real.le_log_iff_exp_le hz]
  have ht : (1 - z) / (1 - q0) ≤ 1 := (div_le_one hd).2 (by linarith)
  have ht0 : 0 ≤ (1 - z) / (1 - q0) := div_nonneg (by linarith) hd.le
  have := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hq) (mem_Ioi.2 one_pos) ht0
    (sub_nonneg.2 ht) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at this
  rw [show (1 - z) / (1 - q0) * q0 + (1 - (1 - z) / (1 - q0)) = z by field_simp; ring] at this
  linarith

/-- **Lower bound** `q₀^{a/(1-q₀)} ≤ P(S = 0)`. -/
theorem atom_lower [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {q0 : ℝ} (hq : 0 < q0) (hq1 : q0 < 1) (h0 : ∀ i ∈ s, q0 ≤ P.real {ω | X i ω = 0}) :
    q0 ^ (act P X s / (1 - q0)) ≤ P.real {ω | ∑ i ∈ s, X i ω = 0} := by
  have h1 := hind.measure_inter_preimage_eq_mul s (sets := fun _ => {0})
    fun _ _ => measurableSet_singleton 0
  have h2 : P.real (⋂ i ∈ s, X i ⁻¹' {0}) = ∏ i ∈ s, P.real {ω | X i ω = 0} := by
    rw [measureReal_def, h1, ENNReal.toReal_prod]; rfl
  have h3 : P.real (⋂ i ∈ s, X i ⁻¹' {0}) ≤ P.real {ω | ∑ i ∈ s, X i ω = 0} := by
    refine measureReal_mono fun ω hω => ?_
    simp only [mem_iInter, mem_preimage, mem_singleton_iff] at hω
    exact Finset.sum_eq_zero hω
  refine le_trans ?_ (h2.symm.le.trans h3)
  unfold act
  rw [Finset.sum_div, Real.rpow_sum_of_pos hq]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos hq _).le) fun i hi => ?_
  have hc := probReal_compl_eq_one_sub (μ := P) (hX i (measurableSet_singleton 0))
  have e : P.real {ω | X i ω ≠ 0} = 1 - P.real {ω | X i ω = 0} := hc
  rw [e]
  exact pow_le_of_mem hq hq1 (h0 i hi) measureReal_le_one

/-- `P(S = 0)` as a mean of the characteristic function. -/
lemma atom_mean (p : Measure ℝ) [IsProbabilityMeasure p] :
    Tendsto (fun T : ℝ => (∫ t in (-T)..T, charFun p t).re / (2 * T)) atTop (𝓝 (p.real {0})) := by
  have h1 : Tendsto (fun T : ℝ => ∫ x, Real.sinc (T * x) ∂p) atTop
      (𝓝 (∫ x, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun T => by
        have : Continuous fun x => Real.sinc (T * x) := Real.continuous_sinc.comp (by fun_prop)
        exact this.aestronglyMeasurable
    · exact Eventually.of_forall fun T => Eventually.of_forall fun x => Real.abs_sinc_le_one _
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      · rw [indicator_of_notMem (by simpa using hx)]
        have hb : Tendsto (fun T : ℝ => |x|⁻¹ * T⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul |x|⁻¹
        refine squeeze_zero_norm' ?_ hb
        filter_upwards [eventually_gt_atTop 0] with T hT
        have hTx : T * x ≠ 0 := mul_ne_zero hT.ne' hx
        rw [Real.sinc_of_ne_zero hTx, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hT,
          ← mul_inv, mul_comm |x|, ← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  rw [integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [integral_charFun_Icc hT]
  have e : (2 * (T : ℂ) * ((∫ x, Real.sinc (T * x) ∂p : ℝ) : ℂ)).re =
      2 * T * ∫ x, Real.sinc (T * x) ∂p := by
    rw [show (2 * (T : ℂ)) = ((2 * T : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have e2 : (2 * T * ∫ x, Real.sinc (T * x) ∂p) / (2 * T) = ∫ x, Real.sinc (T * x) ∂p := by
    field_simp
  rw [e, e2]

/-- **Upper bound in terms of `Λ = Σ_i P(X_i ≠ X_i')`**. -/
theorem atom_sym [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {L : ℝ} (hL : L = ∑ i ∈ s, (sym (P.map (X i))).real {0}ᶜ) (hL0 : 0 < L) :
    P.real {ω | ∑ i ∈ s, X i ω = 0} ≤ 1 / 2 * √(Real.pi / L) := by
  have hSm : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_sum _ fun i _ => hX i
  set p : Measure ℝ := P.map fun ω => ∑ i ∈ s, X i ω with hp
  have hz : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  -- the mixture of the symmetrized laws off zero
  set r : Measure ℝ := ∑ i ∈ s, (sym (P.map (X i))).restrict {0}ᶜ with hr
  have hrf : IsFiniteMeasure r := by rw [hr]; infer_instance
  have hrL : r univ = ENNReal.ofReal L := by
    rw [hr, Measure.finsetSum_apply, hL, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.restrict_apply_univ, ofReal_measureReal]
  set π : Measure ℝ := (ENNReal.ofReal L)⁻¹ • r with hπ
  have hLe : ENNReal.ofReal L ≠ 0 := by simpa using hL0
  have hπp : IsProbabilityMeasure π := ⟨by
    rw [hπ, Measure.smul_apply, hrL, smul_eq_mul, ENNReal.inv_mul_cancel hLe ENNReal.ofReal_ne_top]⟩
  have hπ0 : ∀ᵐ x ∂π, x ≠ 0 := by
    have h1 : r {0} = 0 := by
      rw [hr, Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Measure.restrict_apply (measurableSet_singleton 0)]; simp
    rw [ae_iff]
    have : {a : ℝ | ¬a ≠ 0} = {0} := by ext; simp
    rw [this, hπ, Measure.smul_apply, h1, smul_zero]
  -- the exponent
  have hexp : ∀ t : ℝ, ∑ i ∈ s, ∫ x, (1 - Real.cos (t * x)) ∂(sym (P.map (X i))) =
      L * ∫ x, (1 - Real.cos (t * x)) ∂π := by
    intro t
    rw [hπ, integral_smul_measure, hr, integral_finsetSum_measure fun i _ => cos_int _ t,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hL0.le, smul_eq_mul, mul_inv_cancel_left₀ hL0.ne']
    refine Finset.sum_congr rfl fun i _ => (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this]
  have hhi : ∀ t : ℝ, Integrable (fun x => h L (t * x)) π := fun t =>
    Integrable.of_bound ((h_cont L).comp (continuous_const_mul t)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (h_pos _ _)]; exact h_le_one hL0.le _)
  have hchar : ∀ t : ℝ, ‖charFun p t‖ ≤ ∫ x, h L (t * x) ∂π := by
    intro t
    rw [hp, (hind.restrict s).charFun_map_fun_finsetSum_eq_prod fun i _ => (hX i).aemeasurable,
      Finset.prod_apply, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => norm_charFun_le_exp (P.map (X i)) t).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum, hexp]
    have hi : Integrable (fun x => -(L / 2) * (1 - Real.cos (t * x))) π := (cos_int π t).const_mul _
    have := (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hi (hhi t))
    rw [integral_const_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  -- average over `t`
  have havg : ∀ T : ℝ, 0 < T → (∫ t in (-T)..T, charFun p t).re / (2 * T) ≤
      ∫ x, (∫ t in (-T)..T, h L (t * x)) / (2 * T) ∂π := by
    intro T hT
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hT' : -T ≤ T := by linarith
    have hj : Integrable (Function.uncurry fun (t x : ℝ) => h L (t * x))
        ((volume.restrict (Ioc (-T) T)).prod π) :=
      Integrable.of_bound ((h_cont L).comp continuous_mul).aestronglyMeasurable 1
        (Eventually.of_forall fun z => by
          show ‖h L (z.1 * z.2)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_pos (h_pos _ _)]; exact h_le_one hL0.le _)
    have hsw : ∫ x, (∫ t in (-T)..T, h L (t * x)) ∂π = ∫ t in (-T)..T, ∫ x, h L (t * x) ∂π := by
      simp only [intervalIntegral.integral_of_le hT']
      exact (integral_integral_swap hj).symm
    rw [hsw]
    refine (Complex.re_le_norm _).trans ((intervalIntegral.norm_integral_le_integral_norm hT').trans ?_)
    refine intervalIntegral.integral_mono_on hT' intervalIntegrable_charFun.norm ?_ fun t _ => hchar t
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT']
    exact hj.integral_prod_left
  -- limit
  have hlim : Tendsto (fun T : ℝ => ∫ x, min 1 ((1 / (2 * Real.pi) + 1 / (2 * |x|) * T⁻¹) * H L) ∂π)
      atTop (𝓝 (∫ _, min 1 ((1 / (2 * Real.pi) + 0) * H L) ∂π)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun T => (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine Eventually.of_forall fun x => ?_
      have := H_nonneg L
      have hp0 := Real.pi_pos
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_left _ _
    · refine Eventually.of_forall fun x => ?_
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / (2 * |x|))
      rw [mul_zero] at this
      exact tendsto_const_nhds.min ((this.const_add _).mul_const _)
  have hfin := le_of_tendsto_of_tendsto (atom_mean p) hlim (by
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine (havg T hT).trans (integral_mono_ae ?_ ?_ ?_)
    · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
      · have : Continuous fun x : ℝ => ∫ t in (-T)..T, h L (t * x) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x t => h L (t * x)) ((h_cont L).comp (continuous_snd.mul continuous_fst)) _ _
        exact (this.div_const _).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (intervalIntegral.integral_nonneg
          (by linarith) fun _ _ => (h_pos _ _).le) (by positivity))]
        exact mean_le_one hL0.le hT x
    · refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      have := H_nonneg L
      have hp0 := Real.pi_pos
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_left _ _
    · filter_upwards [hπ0] with x hx
      exact le_min (mean_le_one hL0.le hT x) (mean_le L hT hx))
  have e : p.real {0} = P.real {ω | ∑ i ∈ s, X i ω = 0} := by
    rw [hp, map_measureReal_apply hSm (measurableSet_singleton 0)]; rfl
  rw [← e]
  refine hfin.trans ?_
  simp only [integral_const, probReal_univ, one_smul, add_zero]
  refine (min_le_right _ _).trans ?_
  have hp0 := Real.pi_pos
  calc 1 / (2 * Real.pi) * H L ≤ 1 / (2 * Real.pi) * (Real.pi * √(Real.pi / L)) :=
        mul_le_mul_of_nonneg_left (H_le hL0) (by positivity)
    _ = 1 / 2 * √(Real.pi / L) := by field_simp

/-- **Upper bound** `P(S = 0) ≤ 0.627 (q₀ a)^{-1/2}`. -/
theorem atom_upper [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {q0 : ℝ} (hq : 0 < q0) (h0 : ∀ i ∈ s, q0 ≤ P.real {ω | X i ω = 0}) (ha : 0 < act P X s) :
    P.real {ω | ∑ i ∈ s, X i ω = 0} ≤ 0.627 / √(q0 * act P X s) := by
  have hqa : 0 < q0 * act P X s := mul_pos hq ha
  have hle : 2 * (q0 * act P X s) ≤ ∑ i ∈ s, (sym (P.map (X i))).real {0}ᶜ := by
    unfold act
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    refine le_trans ?_ (sym_mass (P.map (X i)))
    rw [map_measureReal_apply (hX i) (measurableSet_singleton 0),
      map_measureReal_apply (hX i) (measurableSet_singleton 0).compl]
    have : P.real (X i ⁻¹' {0}ᶜ) = P.real {ω | X i ω ≠ 0} := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h0 i hi) measureReal_nonneg)
      zero_le_two
  refine (atom_sym hX hind rfl (by linarith)).trans ?_
  have h1 : √(Real.pi / ∑ i ∈ s, (sym (P.map (X i))).real {0}ᶜ) ≤
      √(Real.pi / (2 * (q0 * act P X s))) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hle)
  have h2 : 1 / 2 * √(Real.pi / (2 * (q0 * act P X s))) ≤ 0.627 / √(q0 * act P X s) := by
    rw [show Real.pi / (2 * (q0 * act P X s)) = Real.pi / 2 / (q0 * act P X s) by field_simp,
      Real.sqrt_div (by have := Real.pi_pos; positivity), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have : √(Real.pi / 2) ≤ 1.254 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := Real.pi_lt_d4; norm_num at this ⊢; linarith
    linarith
  linarith

/-! ## With the common factor -/

/-- `min {1, c (q₀ a)^{-1/2}}`, read as `1` at `a = 0`. -/
noncomputable def ub (c q0 a : ℝ) : ℝ := if a = 0 then 1 else min 1 (c / √(q0 * a))

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {κ : Kernel Z Ω}

/-- Flows that are independent given the factor, each zero with conditional probability `≥ q₀`. -/
structure Model (ν : Measure Z) (κ : Kernel Z Ω) (X : ι → Ω → ℝ) (s : Finset ι) (q0 : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  markov : IsMarkovKernel κ
  meas : ∀ i, Measurable (X i)
  indep : ∀ z, iIndepFun X (κ z)
  pos : 0 < q0
  lt_one : q0 < 1
  zero : ∀ z, ∀ i ∈ s, q0 ≤ (κ z).real {ω | X i ω = 0}

section model
variable {q0 : ℝ} (M : Model ν κ X s q0)
include M

/-- The atom `P(S = 0)` under the unconditional law. -/
lemma Model.atom_eq : (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} =
    ∫ z, (κ z).real {ω | ∑ i ∈ s, X i ω = 0} ∂ν := by
  have := M.markov
  have hS : MeasurableSet {ω | ∑ i ∈ s, X i ω = 0} :=
    (Finset.measurable_sum _ fun i _ => M.meas i) (measurableSet_singleton 0)
  rw [measureReal_def, Measure.bind_apply hS κ.aemeasurable]
  exact (integral_toReal (κ.measurable_coe hS).aemeasurable
    (Eventually.of_forall fun z => measure_lt_top _ _)).symm

lemma Model.meas_atom : Measurable fun z => (κ z).real {ω | ∑ i ∈ s, X i ω = 0} :=
  (κ.measurable_coe ((Finset.measurable_sum _ fun i _ => M.meas i)
    (measurableSet_singleton 0))).ennreal_toReal

lemma Model.meas_act : Measurable fun z => act (κ z) X s :=
  Finset.measurable_sum _ fun i _ =>
    (κ.measurable_coe ((M.meas i) (measurableSet_singleton 0)).compl).ennreal_toReal

lemma Model.int_atom : Integrable (fun z => (κ z).real {ω | ∑ i ∈ s, X i ω = 0}) ν := by
  have := M.prob; have := M.markov
  exact Integrable.of_bound M.meas_atom.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- **prop:atom_activity, the two bounds**, with constant `0.627`. -/
theorem activity_bounds :
    ∫ z, q0 ^ (act (κ z) X s / (1 - q0)) ∂ν ≤ (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} ∧
    (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} ≤ ∫ z, ub 0.627 q0 (act (κ z) X s) ∂ν := by
  have := M.prob; have := M.markov
  rw [M.atom_eq]
  constructor
  · refine integral_mono ?_ M.int_atom fun z => atom_lower M.meas (M.indep z) M.pos M.lt_one (M.zero z)
    refine M.int_atom.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((M.meas_act.div_const _).const_pow q0).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos M.pos _)]
      exact atom_lower M.meas (M.indep z) M.pos M.lt_one (M.zero z)
  · refine integral_mono M.int_atom ?_ fun z => ?_
    · have hm : Measurable (ub 0.627 q0) := by
        unfold ub; exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      refine Integrable.of_bound (hm.comp M.meas_act).aestronglyMeasurable 1
        (Eventually.of_forall fun z => ?_)
      unfold ub
      split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _
    · show _ ≤ ub 0.627 q0 (act (κ z) X s)
      unfold ub
      split_ifs with h
      · exact measureReal_le_one
      · exact le_min measureReal_le_one (atom_upper M.meas (M.indep z) M.pos (M.zero z)
          (lt_of_le_of_ne act_nonneg (Ne.symm h)))

/-- **The printed bounds**, constant `0.905`. -/
theorem activity_bounds_print :
    ∫ z, q0 ^ (act (κ z) X s / (1 - q0)) ∂ν ≤ (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} ∧
    (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} ≤ ∫ z, ub 0.905 q0 (act (κ z) X s) ∂ν := by
  have := M.prob
  refine ⟨(activity_bounds M).1, (activity_bounds M).2.trans ?_⟩
  have hi : ∀ c : ℝ, 0 ≤ c → Integrable (fun z => ub c q0 (act (κ z) X s)) ν := fun c hc => by
    have hm : Measurable (ub c q0) := by
      unfold ub; exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
    refine Integrable.of_bound (hm.comp M.meas_act).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    unfold ub
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_left _ _
  refine integral_mono (hi _ (by norm_num)) (hi _ (by norm_num)) fun z => ?_
  show ub _ _ _ ≤ ub _ _ _
  unfold ub
  split_ifs
  · exact le_rfl
  · exact min_le_min le_rfl (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

/-- Two consequences used for the limit. -/
lemma activity_sandwich {C : ℝ} (hC : 0 < C) :
    q0 ^ (C / (1 - q0)) * ν.real {z | act (κ z) X s ≤ C} ≤
      (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} ∧
    (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} ≤
      ν.real {z | act (κ z) X s ≤ C} + 0.627 / √(q0 * C) := by
  have := M.prob; have := M.markov
  have hm : MeasurableSet {z | act (κ z) X s ≤ C} := measurableSet_le M.meas_act measurable_const
  have hq := M.pos
  have hq1 : 0 < 1 - q0 := by linarith [M.lt_one]
  rw [M.atom_eq]
  constructor
  · have e : ∫ z, {z | act (κ z) X s ≤ C}.indicator (fun _ => q0 ^ (C / (1 - q0))) z ∂ν =
        q0 ^ (C / (1 - q0)) * ν.real {z | act (κ z) X s ≤ C} := by
      rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
    rw [← e]
    refine integral_mono ((integrable_const _).indicator hm) M.int_atom fun z => ?_
    by_cases h : act (κ z) X s ≤ C
    · show indicator _ _ z ≤ _
      rw [indicator_of_mem (show z ∈ {z | act (κ z) X s ≤ C} from h)]
      refine le_trans ?_ (atom_lower M.meas (M.indep z) M.pos M.lt_one (M.zero z))
      exact Real.rpow_le_rpow_of_exponent_ge hq M.lt_one.le (div_le_div_of_nonneg_right h hq1.le)
    · show indicator _ _ z ≤ _
      rw [indicator_of_notMem (show z ∉ {z | act (κ z) X s ≤ C} from h)]; exact measureReal_nonneg
  · have e : ∫ z, ({z | act (κ z) X s ≤ C}.indicator (fun _ => (1 : ℝ)) z + 0.627 / √(q0 * C)) ∂ν =
        ν.real {z | act (κ z) X s ≤ C} + 0.627 / √(q0 * C) := by
      rw [integral_add ((integrable_const _).indicator hm) (integrable_const _),
        integral_indicator_const _ hm]; simp
    rw [← e]
    refine integral_mono M.int_atom (((integrable_const _).indicator hm).add (integrable_const _))
      fun z => ?_
    show _ ≤ indicator _ _ z + _
    by_cases h : act (κ z) X s ≤ C
    · rw [indicator_of_mem (show z ∈ {z | act (κ z) X s ≤ C} from h)]
      have : (0 : ℝ) ≤ 0.627 / √(q0 * C) := by positivity
      linarith [measureReal_le_one (μ := κ z) (s := {ω | ∑ i ∈ s, X i ω = 0})]
    · rw [indicator_of_notMem (show z ∉ {z | act (κ z) X s ≤ C} from h), zero_add]
      push Not at h
      refine (atom_upper M.meas (M.indep z) M.pos (M.zero z) (hC.trans h)).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.le hq.le))

end model

/-- **Union bound with the factor**: `P(S = 0) ≥ 1 - E a`, without independence. -/
theorem activity_union [IsProbabilityMeasure ν] [IsMarkovKernel κ] (hX : ∀ i, Measurable (X i)) :
    1 - ∫ z, act (κ z) X s ∂ν ≤ (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} := by
  have hmi : ∀ i, Measurable fun z => (κ z).real {ω | X i ω ≠ 0} := fun i =>
    (κ.measurable_coe ((hX i) (measurableSet_singleton 0)).compl).ennreal_toReal
  have hS : MeasurableSet {ω | ∑ i ∈ s, X i ω = 0} :=
    (Finset.measurable_sum _ fun i _ => hX i) (measurableSet_singleton 0)
  have hia : Integrable (fun z => act (κ z) X s) ν := integrable_finsetSum _ fun i _ =>
    Integrable.of_bound (hmi i).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have e : (ν.bind κ).real {ω | ∑ i ∈ s, X i ω = 0} =
      ∫ z, (κ z).real {ω | ∑ i ∈ s, X i ω = 0} ∂ν := by
    rw [measureReal_def, Measure.bind_apply hS κ.aemeasurable]
    exact (integral_toReal (κ.measurable_coe hS).aemeasurable
      (Eventually.of_forall fun z => measure_lt_top _ _)).symm
  have hc : ∫ z, (1 - act (κ z) X s) ∂ν = 1 - ∫ z, act (κ z) X s ∂ν := by
    rw [integral_sub (integrable_const _) hia]; simp
  rw [e, ← hc]
  refine integral_mono ((integrable_const _).sub hia) ?_ fun z => atom_union hX
  exact Integrable.of_bound (κ.measurable_coe hS).ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- **prop:atom_activity, limit.**  Along any sequence of units with a common `q₀`, the atom tends to
zero iff the expected number of nonzero flows given the factor tends to infinity in probability. -/
theorem activity_limit {Z Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Z n)} {κ : ∀ n, Kernel (Z n) (Ω n)}
    {X : ∀ n, ι n → Ω n → ℝ} {s : ∀ n, Finset (ι n)} {q0 : ℝ}
    (M : ∀ n, Model (ν n) (κ n) (X n) (s n) q0) :
    Tendsto (fun n => ((ν n).bind (κ n)).real {ω | ∑ i ∈ s n, X n i ω = 0}) atTop (𝓝 0) ↔
      ∀ C, Tendsto (fun n => (ν n).real {z | act (κ n z) (X n) (s n) ≤ C}) atTop (𝓝 0) := by
  have hq := (M 0).pos
  constructor
  · intro hlim C
    set C' := max C 1
    have hC' : 0 < C' := lt_max_of_lt_right one_pos
    have hc : 0 < q0 ^ (C' / (1 - q0)) := Real.rpow_pos_of_pos hq _
    have h2 := hlim.const_mul (q0 ^ (C' / (1 - q0)))⁻¹
    rw [mul_zero] at h2
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h2
    have := (M n).prob
    have h1 := (activity_sandwich (M n) hC').1
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz => ?_) hc.le) h1
    exact (show act (κ n z) (X n) (s n) ≤ C from hz).trans (le_max_left _ _)
  · intro hC
    have hsm : Tendsto (fun C : ℝ => 0.627 / √(q0 * C)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hq))
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le measureReal_nonneg, fun a ha => ?_⟩
    obtain ⟨C, h1, h2⟩ := ((hsm.eventually (gt_mem_nhds (half_pos ha))).and
      (eventually_gt_atTop 0)).exists
    filter_upwards [(hC C).eventually (gt_mem_nhds (half_pos ha))] with n hn
    linarith [(activity_sandwich (M n) h2).2]

end V77Activity

#print axioms V77Activity.atom_lower
#print axioms V77Activity.atom_upper
#print axioms V77Activity.atom_union
#print axioms V77Activity.activity_bounds
#print axioms V77Activity.activity_bounds_print
#print axioms V77Activity.activity_union
#print axioms V77Activity.activity_limit
