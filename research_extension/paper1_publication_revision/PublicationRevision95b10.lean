import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Paper 1, Revision 95b10: averages of products of filtered shocks

For Online Supplement Proposition `prop:tagged` (S5.2). Shocks have a finite second moment only; nothing is assumed
about higher moments or densities.

* `Shocks P ξ v`: independent, identically distributed, centered shocks with second moment `v`.
* `Lin P ξ X`: the process `X` is a limit in `L²`, uniformly over dates, of finite moving averages of the shocks. The
  class is closed under sums, multiples, shifts in time and uniform limits.
* `Erg P Z c`: the dates have the common mean `c`, and time averages converge to `c` in `L¹`.
* `erg_mul`: products of two processes of the class satisfy `Erg` (the law of large numbers used in place of the ergodic
  theorem, which is not in Mathlib).
* `uniform_tail`: the squares of a process of the class are uniformly integrable.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent, identically distributed, centered shocks with second moment `v`. -/
structure Shocks (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (v : ℝ) : Prop where
  meas : ∀ t, Measurable (ξ t)
  mem : MemLp (ξ 0) 2 P
  indep : iIndepFun ξ P
  ident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P
  mean : ∫ ω, ξ 0 ω ∂P = 0
  var : ∫ ω, (ξ 0 ω)^2 ∂P = v

section Elementary

variable {P : Measure Ω}

/-- Cauchy-Schwarz. -/
theorem cs {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω*g ω| ∂P ≤ Real.sqrt (∫ ω, (f ω)^2 ∂P)*Real.sqrt (∫ ω, (g ω)^2 ∂P) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
    (by rw [Real.holderConjugate_iff]; norm_num) (f := fun ω => |f ω|) (g := fun ω => |g ω|)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) (by rw [ENNReal.ofReal_ofNat]; exact hf.abs)
    (by rw [ENNReal.ofReal_ofNat]; exact hg.abs)
  simp only [Real.rpow_two, sq_abs, ← abs_mul] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

theorem int_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω => f ω*g ω) P :=
  hf.integrable_mul hg

/-- `∫ (f + g)² ≤ 2 ∫ f² + 2 ∫ g²`. -/
theorem sq_add_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω+g ω)^2 ∂P ≤ 2*∫ ω, (f ω)^2 ∂P+2*∫ ω, (g ω)^2 ∂P := by
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _)]
  exact integral_mono (hf.add hg).integrable_sq ((hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _))
    fun ω => by show (f ω+g ω)^2 ≤ 2*(f ω)^2+2*(g ω)^2; nlinarith [sq_nonneg (f ω-g ω)]

theorem abs_le_sqrt [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, (f ω)^2 ∂P) := by
  have := cs hf (memLp_const (1:ℝ))
  simpa using this

end Elementary

section ShockFacts

variable {P : Measure Ω} {ξ : ℤ → Ω → ℝ} {v : ℝ}

theorem Shocks.memLp (h : Shocks P ξ v) (t : ℤ) : MemLp (ξ t) 2 P := (h.ident t).memLp_iff.mpr h.mem

theorem Shocks.mean_t (h : Shocks P ξ v) (t : ℤ) : ∫ ω, ξ t ω ∂P = 0 := by rw [(h.ident t).integral_eq, h.mean]

theorem Shocks.var_t (h : Shocks P ξ v) (t : ℤ) : ∫ ω, (ξ t ω)^2 ∂P = v := by
  rw [← h.var]
  exact ((h.ident t).comp (measurable_id.pow_const 2)).integral_eq

theorem Shocks.var_nonneg (h : Shocks P ξ v) : 0 ≤ v := by rw [← h.var]; exact integral_nonneg fun _ => sq_nonneg _

/-- A shock is orthogonal to products of three other shocks. -/
theorem Shocks.four (h : Shocks P ξ v) {a b c d : ℤ} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    ∫ ω, ξ a ω*(ξ b ω*(ξ c ω*ξ d ω)) ∂P = 0 := by
  have hi := h.indep.indepFun_finset {a} {b, c, d} (by simp [hb, hc, hd]) h.meas
  have h2 : IndepFun (ξ a) (fun ω => ξ b ω*(ξ c ω*ξ d ω)) P :=
    hi.comp (φ := fun z : ({a} : Finset ℤ) → ℝ => z ⟨a, by simp⟩)
      (ψ := fun z : ({b, c, d} : Finset ℤ) → ℝ => z ⟨b, by simp⟩*(z ⟨c, by simp⟩*z ⟨d, by simp⟩))
      (measurable_pi_apply _) (by fun_prop)
  have hm := h.meas
  rw [h2.integral_fun_mul_eq_mul_integral (hm a).aestronglyMeasurable (by fun_prop), h.mean_t, zero_mul]

theorem Shocks.pair_indep (h : Shocks P ξ v) {a b : ℤ} (hab : a ≠ b) : IndepFun (ξ a) (ξ b) P := h.indep.indepFun hab

theorem Shocks.pair_memLp (h : Shocks P ξ v) {a b : ℤ} (hab : a ≠ b) : MemLp (fun ω => ξ a ω*ξ b ω) 2 P := by
  refine (memLp_two_iff_integrable_sq (f := fun ω => ξ a ω*ξ b ω) ((h.meas a).mul (h.meas b)).aestronglyMeasurable).mpr
      ?_
  have h1 := ((h.pair_indep hab).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    (h.memLp a).integrable_sq (h.memLp b).integrable_sq
  refine h1.congr (ae_of_all _ fun ω => ?_)
  simp [mul_pow]

theorem Shocks.pair_sq (h : Shocks P ξ v) {a b : ℤ} (hab : a ≠ b) : ∫ ω, (ξ a ω*ξ b ω)^2 ∂P = v*v := by
  have h1 := ((h.pair_indep hab).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
    (((h.meas a).pow_const 2).aestronglyMeasurable) (((h.meas b).pow_const 2).aestronglyMeasurable)
  simp only [Function.comp_def, id_eq] at h1
  rw [h.var_t, h.var_t] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_pow _ _ _)

theorem Shocks.pair_mean (h : Shocks P ξ v) {a b : ℤ} (hab : a ≠ b) : ∫ ω, ξ a ω*ξ b ω ∂P = 0 := by
  rw [(h.pair_indep hab).integral_fun_mul_eq_mul_integral (h.meas a).aestronglyMeasurable
    (h.meas b).aestronglyMeasurable, h.mean_t, zero_mul]

end ShockFacts

section Averages

/-- Average over the dates `0, …, T-1`. -/
noncomputable def tavg (Z : ℤ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ := (∑ t ∈ Finset.range T, Z (t:ℤ) ω)/T

/-- Common mean `c`, and convergence of the time averages to it in `L¹`. -/
structure Erg (P : Measure Ω) (Z : ℤ → Ω → ℝ) (c : ℝ) : Prop where
  int : ∀ t, Integrable (Z t) P
  mean : ∀ t, ∫ ω, Z t ω ∂P = c
  lim : Tendsto (fun T : ℕ => ∫ ω, |tavg Z T ω-c| ∂P) atTop (𝓝 0)

variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem tavg_int {Z : ℤ → Ω → ℝ} (h : ∀ t, Integrable (Z t) P) (T : ℕ) : Integrable (tavg Z T) P := by
  unfold tavg
  exact (integrable_finsetSum (Finset.range T) (f := fun (t : ℕ) => Z (t:ℤ)) fun t _ => h t).div_const _

theorem erg_const (c : ℝ) : Erg P (fun _ _ => c) c := by
  refine ⟨fun _ => integrable_const _, fun _ => by simp, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T:ℝ) ≠ 0 := by positivity
  have : ∀ ω : Ω, tavg (fun _ _ => c) T ω-c = 0 := fun ω => by
    unfold tavg; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; ring
  simp [this]

theorem Erg.add {Z Z' : ℤ → Ω → ℝ} {c c' : ℝ} (h : Erg P Z c) (h' : Erg P Z' c') :
    Erg P (fun t ω => Z t ω+Z' t ω) (c+c') := by
  refine ⟨fun t => (h.int t).add (h'.int t), fun t => by rw [integral_add (h.int t) (h'.int t), h.mean, h'.mean], ?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun T => ?_) (by simpa using h.lim.add h'.lim)
  have i1 := (((tavg_int h.int T).sub (integrable_const c)).abs)
  have i2 := (((tavg_int h'.int T).sub (integrable_const c')).abs)
  calc (∫ ω, |tavg (fun t ω => Z t ω+Z' t ω) T ω-(c+c')| ∂P) ≤ ∫ ω, (|tavg Z T ω-c|+|tavg Z' T ω-c'|) ∂P := by
        refine integral_mono ((((tavg_int (fun t => (h.int t).add (h'.int t)) T)).sub (integrable_const _)).abs)
            (i1.add i2)
          fun ω => ?_
        have e : tavg (fun t ω => Z t ω+Z' t ω) T ω-(c+c') = (tavg Z T ω-c)+(tavg Z' T ω-c') := by
          unfold tavg; rw [Finset.sum_add_distrib]; ring
        show |tavg (fun t ω => Z t ω+Z' t ω) T ω-(c+c')| ≤ _
        rw [e]; exact abs_add_le _ _
    _ = _ := integral_add i1 i2

omit [IsProbabilityMeasure P] in
theorem Erg.smul {Z : ℤ → Ω → ℝ} {c : ℝ} (h : Erg P Z c) (a : ℝ) : Erg P (fun t ω => a*Z t ω) (a*c) := by
  refine ⟨fun t => (h.int t).const_mul a, fun t => by rw [integral_const_mul, h.mean], ?_⟩
  have e (T : ℕ) : (∫ ω, |tavg (fun t ω => a*Z t ω) T ω-a*c| ∂P) = |a| * ∫ ω, |tavg Z T ω-c| ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show |tavg (fun t ω => a*Z t ω) T ω-a*c| = |a| * |tavg Z T ω-c|
    rw [← abs_mul]; congr 1; unfold tavg; rw [← Finset.mul_sum]; ring
  simp only [e]
  simpa using h.lim.const_mul |a|

theorem erg_sum {ι : Type*} (s : Finset ι) {Z : ι → ℤ → Ω → ℝ} {c : ι → ℝ} (h : ∀ i ∈ s, Erg P (Z i) (c i)) :
    Erg P (fun t ω => ∑ i ∈ s, Z i t ω) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using erg_const (P := P) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure P] in
theorem tavg_close {Z Z' : ℤ → Ω → ℝ} (hZ : ∀ t, Integrable (Z t) P) (hZ' : ∀ t, Integrable (Z' t) P) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ t, ∫ ω, |Z t ω-Z' t ω| ∂P ≤ δ) (T : ℕ) : ∫ ω, |tavg Z T ω-tavg Z' T ω| ∂P ≤ δ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa [tavg] using hδ
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hi (t : ℤ) : Integrable (fun ω => |Z t ω-Z' t ω|) P := ((hZ t).sub (hZ' t)).abs
  calc (∫ ω, |tavg Z T ω-tavg Z' T ω| ∂P) ≤ ∫ ω, (∑ t ∈ Finset.range T, |Z (t:ℤ) ω-Z' (t:ℤ) ω|)/T ∂P := by
        refine integral_mono ((tavg_int hZ T).sub (tavg_int hZ' T)).abs
          ((integrable_finsetSum (Finset.range T) (f := fun (t : ℕ) ω => |Z (t:ℤ) ω-Z' (t:ℤ) ω|) fun t _ => hi
          t).div_const _)
          fun ω => ?_
        show |tavg Z T ω-tavg Z' T ω| ≤ _
        unfold tavg
        rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hT']
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hT'.le
    _ = (∑ t ∈ Finset.range T, ∫ ω, |Z (t:ℤ) ω-Z' (t:ℤ) ω| ∂P)/T := by
        rw [integral_div, integral_finsetSum (Finset.range T) (f := fun (t : ℕ) ω => |Z (t:ℤ) ω-Z' (t:ℤ) ω|) fun t _ =>
            hi t]
    _ ≤ (∑ _t ∈ Finset.range T, δ)/T := div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => h t) hT'.le
    _ = δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- `Erg` is closed under limits in `L¹` that are uniform over the dates. -/
theorem erg_closure {Z : ℤ → Ω → ℝ} (hZ : ∀ t, Integrable (Z t) P)
    (h : ∀ δ > 0, ∃ (Z' : ℤ → Ω → ℝ) (c' : ℝ), Erg P Z' c' ∧ ∀ t, ∫ ω, |Z t ω-Z' t ω| ∂P ≤ δ) : ∃ c, Erg P Z c := by
  have hmean (Z' : ℤ → Ω → ℝ) (c' δ : ℝ) (h1 : Erg P Z' c') (h2 : ∀ t, ∫ ω, |Z t ω-Z' t ω| ∂P ≤ δ) (t : ℤ) :
      |∫ ω, Z t ω ∂P-c'| ≤ δ := by
    rw [← h1.mean t, ← integral_sub (hZ t) (h1.int t)]
    exact (abs_integral_le_integral_abs).trans (h2 t)
  have hconst (t : ℤ) : ∫ ω, Z t ω ∂P = ∫ ω, Z 0 ω ∂P := by
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨Z', c', h1, h2⟩ := h (ε/2) (by positivity)
    have a1 := hmean Z' c' _ h1 h2 t
    have a2 := hmean Z' c' _ h1 h2 0
    have := abs_sub_le (∫ ω, Z t ω ∂P) c' (∫ ω, Z 0 ω ∂P)
    rw [abs_sub_comm c'] at this
    linarith
  refine ⟨∫ ω, Z 0 ω ∂P, hZ, hconst, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Z', c', h1, h2⟩ := h (ε/4) (by positivity)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp h1.lim (ε/4) (by positivity)
  refine ⟨T₀, fun T hT => ?_⟩
  have b1 := hT₀ T hT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at b1 ⊢
  have b2 := tavg_close hZ h1.int (by positivity) h2 T
  have b3 := hmean Z' c' _ h1 h2 0
  have i1 := ((tavg_int hZ T).sub (tavg_int h1.int T)).abs
  have i2 := ((tavg_int h1.int T).sub (integrable_const c')).abs
  calc (∫ ω, |tavg Z T ω-∫ ω, Z 0 ω ∂P| ∂P) ≤
        ∫ ω, (|tavg Z T ω-tavg Z' T ω|+|tavg Z' T ω-c'|+|∫ ω, Z 0 ω ∂P-c'|) ∂P := by
        refine integral_mono ((tavg_int hZ T).sub (integrable_const _)).abs ((i1.add i2).add (integrable_const _))
            fun ω => ?_
        show |tavg Z T ω-∫ ω, Z 0 ω ∂P| ≤ |tavg Z T ω-tavg Z' T ω|+|tavg Z' T ω-c'|+|∫ ω, Z 0 ω ∂P-c'|
        have := abs_sub_le (tavg Z T ω) c' (∫ ω, Z 0 ω ∂P)
        have := abs_sub_le (tavg Z T ω) (tavg Z' T ω) c'
        rw [abs_sub_comm (∫ ω, Z 0 ω ∂P) c']
        linarith
    _ = (∫ ω, |tavg Z T ω-tavg Z' T ω| ∂P)+(∫ ω, |tavg Z' T ω-c'| ∂P)+|∫ ω, Z 0 ω ∂P-c'| := by
        have e1 := integral_add (i1.add i2) (integrable_const (μ := P) |∫ ω, Z 0 ω ∂P-c'|)
        have e3 : ∫ _ω, |∫ ω, Z 0 ω ∂P-c'| ∂P = |∫ ω, Z 0 ω ∂P-c'| := by simp
        rw [e3] at e1
        exact e1.trans (congrArg (· + |∫ ω, Z 0 ω ∂P-c'|) (integral_add i1 i2))
    _ < ε := by linarith

/-- Centered, pairwise uncorrelated dates with a common second moment. -/
theorem erg_orth {p : ℤ → Ω → ℝ} {w : ℝ} (hp : ∀ t, MemLp (p t) 2 P) (h0 : ∀ t, ∫ ω, p t ω ∂P = 0)
    (horth : ∀ s t, s ≠ t → ∫ ω, p s ω*p t ω ∂P = 0) (hw : ∀ t, ∫ ω, (p t ω)^2 ∂P = w) : Erg P p 0 := by
  refine ⟨fun t => (hp t).integrable one_le_two, h0, ?_⟩
  simp only [sub_zero]
  have hsq (T : ℕ) : ∫ ω, (∑ t ∈ Finset.range T, p (t:ℤ) ω)^2 ∂P = T*w := by
    have e : ∀ ω, (∑ t ∈ Finset.range T, p (t:ℤ) ω)^2 =
        ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, p (s:ℤ) ω*p (t:ℤ) ω := fun ω => by rw [pow_two, Finset.sum_mul_sum]
    simp only [e]
    rw [integral_finsetSum (Finset.range T) (f := fun (s : ℕ) ω => ∑ t ∈ Finset.range T, p (s:ℤ) ω*p (t:ℤ) ω) fun s _ =>
      integrable_finsetSum (Finset.range T) (f := fun (t : ℕ) ω => p (s:ℤ) ω*p (t:ℤ) ω) fun t _ => int_mul (hp s)
          (hp t)]
    have h1 (s : ℕ) (hs : s ∈ Finset.range T) : ∫ ω, ∑ t ∈ Finset.range T, p (s:ℤ) ω*p (t:ℤ) ω ∂P = w := by
      rw [integral_finsetSum (Finset.range T) (f := fun (t : ℕ) ω => p (s:ℤ) ω*p (t:ℤ) ω) fun t _ => int_mul (hp s)
          (hp t),
        Finset.sum_eq_single s (fun t _ ht => horth s t (by exact_mod_cast ht.symm)) (fun hn => absurd hs hn), ← hw s]
      exact integral_congr_ae (ae_of_all _ fun ω => (pow_two _).symm)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmem (T : ℕ) : MemLp (tavg p T) 2 P := by
    have := (memLp_finsetSum (Finset.range T) fun t _ => hp (t:ℤ)).const_mul ((T:ℝ)⁻¹)
    refine (memLp_congr_ae (ae_of_all _ fun ω => ?_)).mpr this
    simp [tavg, div_eq_inv_mul]
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun T => abs_le_sqrt (hmem T)) ?_
  have e (T : ℕ) : ∫ ω, (tavg p T ω)^2 ∂P = w*(T:ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [tavg]
    have hT' : (T:ℝ) ≠ 0 := by positivity
    have e1 : ∀ ω, (tavg p T ω)^2 = ((T:ℝ)^2)⁻¹*(∑ t ∈ Finset.range T, p (t:ℤ) ω)^2 :=
      fun ω => by unfold tavg; rw [div_pow, div_eq_inv_mul]
    simp only [e1]
    rw [integral_const_mul, hsq]; field_simp
  simp only [e]
  have h3 : Tendsto (fun T : ℕ => w*(T:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul w
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  exact h4

/-- **Products of two shocks.** -/
theorem erg_base {ξ : ℤ → Ω → ℝ} {v : ℝ} (h : Shocks P ξ v) (i j : ℤ) :
    Erg P (fun t ω => ξ (t-i) ω*ξ (t-j) ω) (if i = j then v else 0) := by
  refine ⟨fun t => int_mul (h.memLp _) (h.memLp _), fun t => ?_, ?_⟩
  · split
    · next hij => subst hij; rw [← h.var_t (t-i)]; exact integral_congr_ae (ae_of_all _ fun ω => (pow_two _).symm)
    · next hij => exact h.pair_mean (by omega)
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    let X : ℕ → Ω → ℝ := fun n ω => (ξ ((n:ℤ)-i) ω)^2
    have hid (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
      (((h.ident ((n:ℤ)-i)).trans (h.ident (((0:ℕ):ℤ)-i)).symm)).comp (measurable_id.pow_const 2)
    have hlp := strong_law_Lp (μ := P) le_rfl ENNReal.one_ne_top X
      (memLp_one_iff_integrable.mpr (h.memLp _).integrable_sq)
      (fun a b hab => (h.pair_indep (by omega : ((a:ℤ)-i) ≠ (b:ℤ)-i)).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)) hid
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlp
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr fun T => ?_
    have hm : ∫ ω, X 0 ω ∂P = v := h.var_t _
    rw [Function.comp_apply, hm, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show ‖((T:ℝ))⁻¹ • (∑ n ∈ Finset.range T, X n ω)-v‖ = |tavg (fun t ω => ξ (t-i) ω*ξ (t-i) ω) T ω-v|
      rw [Real.norm_eq_abs]; congr 2
      unfold tavg
      rw [smul_eq_mul, div_eq_inv_mul]; congr 1
      exact Finset.sum_congr rfl fun n _ => pow_two _
    all_goals
      have hmX (n : ℕ) : Measurable (X n) := (h.meas _).pow_const 2
      exact (((Finset.measurable_sum _ fun n _ => hmX n).const_smul ((T:ℝ)⁻¹)).sub_const v).aestronglyMeasurable
  · simp only [hij, ite_false]
    refine (erg_orth (w := v*v) (fun t => h.pair_memLp (by omega)) (fun t => h.pair_mean (by omega)) (fun s t hst => ?_)
      fun t => h.pair_sq (by omega)).lim
    by_cases hc : s-i = t-j
    · have := h.four (a := s-j) (b := s-i) (c := t-i) (d := t-j) (by omega) (by omega) (by omega)
      rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    · have := h.four (a := s-i) (b := s-j) (c := t-i) (d := t-j) (by omega) (by omega) hc
      rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => by ring)

end Averages

section Filters

variable {P : Measure Ω} {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- A finite moving average `∑_{j ∈ s} ψ_j ξ_{t-j}`; leads are allowed. -/
def fil (ξ : ℤ → Ω → ℝ) (s : Finset ℤ) (ψ : ℤ → ℝ) (t : ℤ) (ω : Ω) : ℝ := ∑ j ∈ s, ψ j*ξ (t-j) ω

/-- A limit in `L²`, uniform over the dates, of finite moving averages of the shocks. -/
structure Lin (P : Measure Ω) (ξ X : ℤ → Ω → ℝ) : Prop where
  mem : ∀ t, MemLp (X t) 2 P
  approx : ∀ δ > 0, ∃ (s : Finset ℤ) (ψ : ℤ → ℝ), ∀ t, ∫ ω, (X t ω-fil ξ s ψ t ω)^2 ∂P ≤ δ^2

theorem fil_memLp (h : Shocks P ξ v) (s : Finset ℤ) (ψ : ℤ → ℝ) (t : ℤ) : MemLp (fil ξ s ψ t) 2 P := by
  have := memLp_finsetSum s fun j _ => (h.memLp (t-j)).const_mul (ψ j)
  refine (memLp_congr_ae (ae_of_all _ fun ω => ?_)).mpr this
  simp [fil]

theorem fil_bound (h : Shocks P ξ v) (s : Finset ℤ) (ψ : ℤ → ℝ) (t : ℤ) :
    ∫ ω, (fil ξ s ψ t ω)^2 ∂P ≤ s.card*∑ j ∈ s, (ψ j)^2*v := by
  have hi (j : ℤ) : Integrable (fun ω => (ψ j*ξ (t-j) ω)^2) P := ((h.memLp (t-j)).const_mul (ψ j)).integrable_sq
  calc ∫ ω, (fil ξ s ψ t ω)^2 ∂P ≤ ∫ ω, (s.card:ℝ)*∑ j ∈ s, (ψ j*ξ (t-j) ω)^2 ∂P :=
        integral_mono (fil_memLp h s ψ t).integrable_sq ((integrable_finsetSum _ fun j _ => hi j).const_mul _) fun ω =>
          by
            have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) fun j => ψ j*ξ (t-j) ω
            simpa [fil] using this
    _ = s.card*∑ j ∈ s, (ψ j)^2*v := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_pow]
        rw [integral_const_mul, h.var_t]

theorem Lin.bdd (h : Shocks P ξ v) {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) : ∃ B ≥ 0, ∀ t, ∫ ω, (X t ω)^2 ∂P ≤ B := by
  obtain ⟨s, ψ, hs⟩ := hX.approx 1 one_pos
  have hv := h.var_nonneg
  refine ⟨2+2*(s.card*∑ j ∈ s, (ψ j)^2*v), by positivity, fun t => ?_⟩
  have h1 := sq_add_le ((hX.mem t).sub (fil_memLp h s ψ t)) (fil_memLp h s ψ t)
  simp only [Pi.sub_apply, sub_add_cancel] at h1
  linarith [hs t, fil_bound h s ψ t]

omit [MeasurableSpace Ω] in
theorem fil_add (s s' : Finset ℤ) (ψ ψ' : ℤ → ℝ) : ∃ (u : Finset ℤ) (χ : ℤ → ℝ), ∀ t ω,
    fil ξ s ψ t ω+fil ξ s' ψ' t ω = fil ξ u χ t ω := by
  classical
  refine ⟨s ∪ s', fun j => (if j ∈ s then ψ j else 0)+if j ∈ s' then ψ' j else 0, fun t ω => ?_⟩
  unfold fil
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · rw [← Finset.sum_filter]; congr 1; ext j; simp +contextual
  · rw [← Finset.sum_filter]; congr 1; ext j; simp +contextual

theorem Lin.add (h : Shocks P ξ v) {X Y : ℤ → Ω → ℝ} (hX : Lin P ξ X) (hY : Lin P ξ Y) :
    Lin P ξ fun t ω => X t ω+Y t ω := by
  refine ⟨fun t => (hX.mem t).add (hY.mem t), fun δ hδ => ?_⟩
  obtain ⟨s, ψ, hs⟩ := hX.approx (δ/2) (by positivity)
  obtain ⟨s', ψ', hs'⟩ := hY.approx (δ/2) (by positivity)
  obtain ⟨u, χ, hu⟩ := fil_add (ξ := ξ) s s' ψ ψ'
  refine ⟨u, χ, fun t => ?_⟩
  have h1 := sq_add_le ((hX.mem t).sub (fil_memLp h s ψ t)) ((hY.mem t).sub (fil_memLp h s' ψ' t))
  simp only [Pi.sub_apply] at h1
  calc _ = ∫ ω, (X t ω-fil ξ s ψ t ω+(Y t ω-fil ξ s' ψ' t ω))^2 ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by show _ = _; rw [← hu t ω]; ring)
    _ ≤ δ^2 := by nlinarith [hs t, hs' t]

theorem Lin.smul (_h : Shocks P ξ v) {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) (c : ℝ) : Lin P ξ fun t ω => c*X t ω := by
  refine ⟨fun t => (hX.mem t).const_mul c, fun δ hδ => ?_⟩
  obtain ⟨s, ψ, hs⟩ := hX.approx (δ/(|c|+1)) (by positivity)
  refine ⟨s, fun j => c*ψ j, fun t => ?_⟩
  have e : ∀ ω, (c*X t ω-fil ξ s (fun j => c*ψ j) t ω)^2 = c^2*(X t ω-fil ξ s ψ t ω)^2 := fun ω => by
    have : fil ξ s (fun j => c*ψ j) t ω = c*fil ξ s ψ t ω := by
      unfold fil; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  simp only [e]
  rw [integral_const_mul]
  have h1 : c^2 ≤ (|c|+1)^2 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
  calc c^2*∫ ω, (X t ω-fil ξ s ψ t ω)^2 ∂P ≤ (|c|+1)^2*(δ/(|c|+1))^2 :=
        mul_le_mul h1 (hs t) (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = δ^2 := by field_simp

theorem Lin.shift {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) (k : ℤ) : Lin P ξ fun t => X (t+k) := by
  refine ⟨fun t => hX.mem _, fun δ hδ => ?_⟩
  obtain ⟨s, ψ, hs⟩ := hX.approx δ hδ
  refine ⟨s.map (Equiv.subRight k).toEmbedding, fun j => ψ (j+k), fun t => ?_⟩
  have e : ∀ ω, fil ξ (s.map (Equiv.subRight k).toEmbedding) (fun j => ψ (j+k)) t ω = fil ξ s ψ (t+k) ω := fun ω => by
    unfold fil
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
    congr 2; ring
  simp only [e]
  exact hs (t+k)

/-- Uniform limits in `L²` of processes of the class belong to the class. -/
theorem lin_closure (h : Shocks P ξ v) {X : ℤ → Ω → ℝ} (hm : ∀ t, MemLp (X t) 2 P)
    (hX : ∀ δ > 0, ∃ Y, Lin P ξ Y ∧ ∀ t, ∫ ω, (X t ω-Y t ω)^2 ∂P ≤ δ^2) : Lin P ξ X := by
  refine ⟨hm, fun δ hδ => ?_⟩
  obtain ⟨Y, hY, hXY⟩ := hX (δ/2) (by positivity)
  obtain ⟨s, ψ, hs⟩ := hY.approx (δ/2) (by positivity)
  refine ⟨s, ψ, fun t => ?_⟩
  have h1 := sq_add_le ((hm t).sub (hY.mem t)) ((hY.mem t).sub (fil_memLp h s ψ t))
  simp only [Pi.sub_apply, sub_add_sub_cancel] at h1
  nlinarith [hXY t, hs t]

theorem lin_shock (h : Shocks P ξ v) : Lin P ξ ξ :=
  ⟨h.memLp, fun δ hδ => ⟨{0}, fun _ => 1, fun t => by simp [fil]; positivity⟩⟩

/-- **The law of large numbers for products.** -/
theorem erg_mul [IsProbabilityMeasure P] (h : Shocks P ξ v) {X Y : ℤ → Ω → ℝ} (hX : Lin P ξ X) (hY : Lin P ξ Y) :
    Erg P (fun t ω => X t ω*Y t ω) (∫ ω, X 0 ω*Y 0 ω ∂P) := by
  have key : ∃ c, Erg P (fun t ω => X t ω*Y t ω) c := by
    refine erg_closure (fun t => int_mul (hX.mem t) (hY.mem t)) fun δ hδ => ?_
    obtain ⟨B, hB, hBY⟩ := hY.bdd h
    obtain ⟨BX, hBX0, hBX⟩ := hX.bdd h
    set e : ℝ := min 1 (δ/(Real.sqrt B+Real.sqrt (2+2*BX)+1)) with he
    have hr : 0 < Real.sqrt B+Real.sqrt (2+2*BX)+1 := by positivity
    have he0 : 0 < e := by positivity
    obtain ⟨s, ψ, hs⟩ := hX.approx e he0
    obtain ⟨s', χ, hs'⟩ := hY.approx e he0
    refine ⟨fun t ω => fil ξ s ψ t ω*fil ξ s' χ t ω, ∑ i ∈ s, ∑ j ∈ s', ψ i*χ j*(if i = j then v else 0), ?_,
        fun t => ?_⟩
    · have hsum := erg_sum (P := P) s (Z := fun i t ω => ∑ j ∈ s', ψ i*χ j*(ξ (t-i) ω*ξ (t-j) ω))
        (c := fun i => ∑ j ∈ s', ψ i*χ j*(if i = j then v else 0))
        fun i _ => erg_sum s' fun j _ => (erg_base h i j).smul (ψ i*χ j)
      have e1 : (fun (t : ℤ) ω => fil ξ s ψ t ω*fil ξ s' χ t ω) =
          fun t ω => ∑ i ∈ s, ∑ j ∈ s', ψ i*χ j*(ξ (t-i) ω*ξ (t-j) ω) := by
        funext t ω
        unfold fil
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e1]; exact hsum
    · have mX := hX.mem t; have mY := hY.mem t; have mF := fil_memLp h s ψ t; have mG := fil_memLp h s' χ t
      have mD := mX.sub mF
      have mE := mY.sub mG
      have hF : ∫ ω, (fil ξ s ψ t ω)^2 ∂P ≤ 2+2*BX := by
        have h1 := sq_add_le mX (mF.sub mX)
        simp only [Pi.sub_apply, add_sub_cancel] at h1
        have h2 : ∫ ω, (fil ξ s ψ t ω-X t ω)^2 ∂P = ∫ ω, (X t ω-fil ξ s ψ t ω)^2 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => by ring)
        have h3 : e^2 ≤ 1 := pow_le_one₀ he0.le (min_le_left _ _)
        linarith [hs t, hBX t]
      have c1 := cs mD mY
      have c2 := cs mF mE
      have s1 : Real.sqrt (∫ ω, ((X t-fil ξ s ψ t) ω)^2 ∂P) ≤ e := by
        rw [Real.sqrt_le_left he0.le]; exact hs t
      have s2 : Real.sqrt (∫ ω, ((Y t-fil ξ s' χ t) ω)^2 ∂P) ≤ e := by
        rw [Real.sqrt_le_left he0.le]; exact hs' t
      have i1 := (int_mul mD mY).abs
      have i2 := (int_mul mF mE).abs
      calc (∫ ω, |X t ω*Y t ω-fil ξ s ψ t ω*fil ξ s' χ t ω| ∂P)
          ≤ ∫ ω, (|(X t-fil ξ s ψ t) ω*Y t ω|+|fil ξ s ψ t ω*(Y t-fil ξ s' χ t) ω|) ∂P := by
            refine integral_mono ((int_mul mX mY).sub (int_mul mF mG)).abs (i1.add i2) fun ω => ?_
            show |X t ω*Y t ω-fil ξ s ψ t ω*fil ξ s' χ t ω| ≤
                |(X t ω-fil ξ s ψ t ω)*Y t ω|+|fil ξ s ψ t ω*(Y t ω-fil ξ s' χ t ω)|
            rw [show X t ω*Y t ω-fil ξ s ψ t ω*fil ξ s' χ t ω =
                (X t ω-fil ξ s ψ t ω)*Y t ω+fil ξ s ψ t ω*(Y t ω-fil ξ s' χ t ω)
              by ring]
            exact abs_add_le _ _
        _ = _ := integral_add i1 i2
        _ ≤ e*Real.sqrt B+Real.sqrt (2+2*BX)*e := add_le_add
            (c1.trans (mul_le_mul s1 (Real.sqrt_le_sqrt (hBY t)) (Real.sqrt_nonneg _) he0.le))
            (c2.trans (mul_le_mul (Real.sqrt_le_sqrt hF) s2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        _ ≤ e*(Real.sqrt B+Real.sqrt (2+2*BX)+1) := by nlinarith
        _ ≤ δ/(Real.sqrt B+Real.sqrt (2+2*BX)+1)*(Real.sqrt B+Real.sqrt (2+2*BX)+1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
        _ = δ := by field_simp
  obtain ⟨c, hc⟩ := key
  rwa [hc.mean 0]

/-- **Uniform integrability of the squares.** -/
theorem uniform_tail (h : Shocks P ξ v) {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) :
    ∀ δ > 0, ∃ K : ℝ, ∀ L ≥ K, ∀ t, ∫ ω, {ω | L < |X t ω|}.indicator (fun ω => (X t ω)^2) ω ∂P ≤ δ := by
  intro δ hδ
  set e : ℝ := Real.sqrt (δ/8) with he
  have he0 : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have he2 : e^2 = δ/8 := Real.sq_sqrt (by positivity)
  obtain ⟨s, ψ, hs⟩ := hX.approx e he0
  set n : ℝ := s.card+1 with hn
  have hn0 : 0 < n := by positivity
  -- tail of one shock
  let g : ℝ → ℝ := fun L => ∫ ω, {ω | L < |ξ 0 ω|}.indicator (fun ω => (ξ 0 ω)^2) ω ∂P
  have hmeasS (L : ℝ) (f : Ω → ℝ) (hf : Measurable f) : MeasurableSet {ω | L < |f ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h0 : (0:ℝ) = ∫ _ω, (0:ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => (ξ 0 ω)^2) ?_ ?_ h.mem.integrable_sq ?_
    · exact Eventually.of_forall fun L => (((h.meas 0).pow_const 2).indicator
        (hmeasS L _ (h.meas 0))).aestronglyMeasurable
    · refine Eventually.of_forall fun L => ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)]
      exact indicator_le_self' (fun _ _ => sq_nonneg _) _
    · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |ξ 0 ω|] with L hL
      rw [indicator_of_notMem]; simpa using hL
  set A : ℝ := 1+∑ j ∈ s, (ψ j)^2 with hA
  have hA0 : 0 < A := by positivity
  set M : ℝ := 1+∑ j ∈ s, |ψ j| with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (hg.eventually_le_const (show (0:ℝ) < δ/(4*n^2*A) by positivity))
  refine ⟨max 0 (2*n*M*max L₀ 0), fun L hL t => ?_⟩
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 2*n*M*max L₀ 0 ≤ L := (le_max_right _ _).trans hL
  set F := fil ξ s ψ t with hF
  have mF := fil_memLp h s ψ t
  have mD := (hX.mem t).sub mF
  let tail : ℤ → Ω → ℝ := fun j ω => (ψ j)^2*{ω | L/(2*n*M) < |ξ (t-j) ω|}.indicator (fun ω => (ξ (t-j) ω)^2) ω
  have htail_int (j : ℤ) : Integrable (tail j) P :=
    ((h.memLp (t-j)).integrable_sq.indicator (hmeasS _ _ (h.meas _))).const_mul _
  have htail (j : ℤ) : ∫ ω, tail j ω ∂P ≤ (ψ j)^2*(δ/(4*n^2*A)) := by
    simp only [tail]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have e1 : ∫ ω, {ω | L/(2*n*M) < |ξ (t-j) ω|}.indicator (fun ω => (ξ (t-j) ω)^2) ω ∂P = g (L/(2*n*M)) := by
      have hm : Measurable fun y : ℝ => {y | L/(2*n*M) < |y|}.indicator (fun y => y^2) y :=
        (measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const continuous_abs.measurable)
      exact ((h.ident (t-j)).comp hm).integral_eq
    rw [e1]
    refine hL₀ _ ?_
    rw [le_div_iff₀ (by positivity)]
    calc L₀*(2*n*M) ≤ max L₀ 0*(2*n*M) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 2*n*M*max L₀ 0 := by ring
      _ ≤ L := hL1
  -- the pointwise bound
  have hpt (ω : Ω) : {ω | L < |X t ω|}.indicator (fun ω => (X t ω)^2) ω ≤
      4*((X t-F) ω)^2+2*(n^2*∑ j ∈ s, tail j ω) := by
    have hnn (j : ℤ) : 0 ≤ tail j ω := mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
    have hS : 0 ≤ ∑ j ∈ s, tail j ω := Finset.sum_nonneg fun j _ => hnn j
    by_cases hx : L < |X t ω|
    swap
    · rw [indicator_of_notMem (by simpa using hx)]; positivity
    rw [indicator_of_mem (by simpa using hx)]
    have e1 : X t ω = (X t-F) ω+F ω := by simp
    have h2 : (X t ω)^2 ≤ 2*((X t-F) ω)^2+2*(F ω)^2 := by rw [e1]; nlinarith [sq_nonneg ((X t-F) ω-F ω)]
    by_cases hFs : |F ω| ≤ L/2
    · have h3 : |F ω| ≤ |(X t-F) ω| := by
        have : |X t ω| ≤ |(X t-F) ω|+|F ω| := by rw [e1]; simpa using abs_add_le ((X t-F) ω) (F ω)
        linarith
      have h4 : (F ω)^2 ≤ ((X t-F) ω)^2 := sq_le_sq.mpr h3
      nlinarith [mul_nonneg (sq_nonneg n) hS]
    · rw [not_le] at hFs
      -- some term is at least `|F|/n`
      have hex : ∃ j ∈ s, |F ω|/n ≤ |ψ j*ξ (t-j) ω| := by
        by_contra hcon
        push Not at hcon
        have h5 : |F ω| ≤ ∑ j ∈ s, |ψ j*ξ (t-j) ω| := Finset.abs_sum_le_sum_abs _ _
        have h6 : (∑ j ∈ s, |ψ j*ξ (t-j) ω|) ≤ ∑ _j ∈ s, |F ω|/n := Finset.sum_le_sum fun j hj => (hcon j hj).le
        rw [Finset.sum_const, nsmul_eq_mul] at h6
        have h7 : 0 < |F ω| := lt_of_le_of_lt (by positivity) hFs
        have h8 : (s.card:ℝ)*(|F ω|/n) < |F ω| := by
          rw [← mul_div_assoc, div_lt_iff₀ hn0, hn]; nlinarith
        linarith
      obtain ⟨j, hj, hjF⟩ := hex
      have hψM : |ψ j| ≤ M := by
        have := Finset.single_le_sum (f := fun j => |ψ j|) (fun _ _ => abs_nonneg _) hj
        rw [hM]; linarith
      have hin : L/(2*n*M) < |ξ (t-j) ω| := by
        have h9 : L/(2*n) < |ψ j| * |ξ (t-j) ω| := by
          rw [← abs_mul]
          refine lt_of_lt_of_le ?_ hjF
          rw [div_lt_div_iff₀ (by positivity) hn0]; nlinarith
        have h10 : |ψ j| * |ξ (t-j) ω| ≤ M * |ξ (t-j) ω| := mul_le_mul_of_nonneg_right hψM (abs_nonneg _)
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at h9
        nlinarith
      have htj : tail j ω = (ψ j*ξ (t-j) ω)^2 := by
        simp only [tail]; rw [indicator_of_mem (by simpa using hin)]; ring
      have h11 : (F ω)^2 ≤ n^2*tail j ω := by
        rw [htj, ← sq_abs (F ω), ← sq_abs (ψ j*ξ (t-j) ω), ← mul_pow]
        rw [div_le_iff₀ hn0] at hjF
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h12 : tail j ω ≤ ∑ j ∈ s, tail j ω := Finset.single_le_sum (fun j _ => hnn j) hj
      have h13 := mul_le_mul_of_nonneg_left h12 (sq_nonneg n)
      nlinarith [sq_nonneg ((X t-F) ω)]
  have iD := mD.integrable_sq
  have iT : Integrable (fun ω => ∑ j ∈ s, tail j ω) P := integrable_finsetSum _ fun j _ => htail_int j
  calc ∫ ω, {ω | L < |X t ω|}.indicator (fun ω => (X t ω)^2) ω ∂P
      ≤ ∫ ω, (4*((X t-F) ω)^2+2*(n^2*∑ j ∈ s, tail j ω)) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => indicator_nonneg (fun _ _ => sq_nonneg _) _)
          ((iD.const_mul _).add ((iT.const_mul _).const_mul _)) (ae_of_all _ hpt)
    _ = 4*(∫ ω, ((X t-F) ω)^2 ∂P)+2*(n^2*∑ j ∈ s, ∫ ω, tail j ω ∂P) := by
        rw [integral_add (iD.const_mul _) ((iT.const_mul _).const_mul _), integral_const_mul, integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun j _ => htail_int j]
    _ ≤ 4*(δ/8)+2*(n^2*∑ j ∈ s, (ψ j)^2*(δ/(4*n^2*A))) := by
        have h1 := hs t
        rw [he2] at h1
        have h2 : ∑ j ∈ s, ∫ ω, tail j ω ∂P ≤ ∑ j ∈ s, (ψ j)^2*(δ/(4*n^2*A)) := Finset.sum_le_sum fun j _ => htail j
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg n)
        have h4 : ∫ ω, ((X t-F) ω)^2 ∂P ≤ δ/8 := h1
        linarith
    _ ≤ δ := by
        rw [← Finset.sum_mul]
        have h5 : (∑ j ∈ s, (ψ j)^2) ≤ A := by rw [hA]; linarith
        have h6 : n^2*((∑ j ∈ s, (ψ j)^2)*(δ/(4*n^2*A))) ≤ n^2*(A*(δ/(4*n^2*A))) := by gcongr
        have h7 : n^2*(A*(δ/(4*n^2*A))) = δ/4 := by field_simp
        linarith

end Filters

end Paper1Revision95B
