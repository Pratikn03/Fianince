import Mathlib

/-!
# A lattice local central limit theorem with rate, proved from scratch

For integer-valued i.i.d. steps with mean zero, positive variance `σ²`, finite third absolute
moment and maximal span `d`:  `P(S_n = 0) = d/(√(2πn) σ) + O(1/n)` along admissible `n`.
The error constant depends only on bounds for the variance, the third moment, the span and the
characteristic function away from zero, so the result is uniform over families of step laws.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped Real

namespace V77LocalLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Characteristic function of an integer random variable. -/
noncomputable def cf (P : Measure Ω) (X : Ω → ℤ) (t : ℝ) : ℂ := ∫ ω, cexp (t * (X ω : ℝ) * I) ∂P

lemma norm_e (t x : ℝ) : ‖cexp (t * x * I)‖ = 1 := by
  rw [← ofReal_mul]; exact norm_exp_ofReal_mul_I _

lemma cf_int {X : Ω → ℤ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω => cexp (t * (X ω : ℝ) * I)) P := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => (norm_e _ _).le)
  exact Measurable.aestronglyMeasurable
    ((measurable_of_countable fun k : ℤ => cexp (t * (k : ℝ) * I)).comp hX)

lemma cf_norm_le (X : Ω → ℤ) (t : ℝ) : ‖cf P X t‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => cexp (t * (X ω : ℝ) * I))
    (C := 1) (Eventually.of_forall fun ω => (norm_e _ _).le)
  simpa [cf] using this

lemma cf_continuous {X : Ω → ℤ} (hX : Measurable X) : Continuous (cf P X) := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun t => (cf_int hX t).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun ω => (norm_e _ _).le) (integrable_const _)
    (Eventually.of_forall fun ω => by fun_prop)

/-! ## Inversion -/

lemma inner_integral {d : ℕ} (hd : 0 < d) (k : ℤ) (h : (d : ℤ) ∣ k) :
    ∫ t in (-(π / d))..(π / d), cexp (t * (k : ℝ) * I) = if k = 0 then ((2 * π / d : ℝ) : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0]; ring
  · obtain ⟨j, rfl⟩ := h
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hj : (j : ℂ) ≠ 0 := by
      intro hj; apply h0; rw [show j = 0 by exact_mod_cast hj]; simp
    have hc : ((d : ℂ) * j * I) ≠ 0 := by simp [hd', hj]
    have : ∀ t : ℝ, cexp (t * (((d : ℤ) * j : ℤ) : ℝ) * I) = cexp ((d : ℂ) * j * I * t) :=
      fun t => by congr 1; push_cast; ring
    simp only [this]
    rw [integral_exp_mul_complex hc]
    have e1 : (d : ℂ) * j * I * ((π / d : ℝ) : ℂ) = j * (π * I) := by push_cast; field_simp
    have e2 : (d : ℂ) * j * I * ((-(π / d) : ℝ) : ℂ) = j * (π * I) - j * (2 * π * I) := by
      push_cast; field_simp; ring
    rw [e1, e2, exp_sub, exp_int_mul_two_pi_mul_I]; simp

theorem inversion {S : Ω → ℤ} (hS : Measurable S) {d : ℕ} (hd : 0 < d)
    (hdiv : ∀ᵐ ω ∂P, (d : ℤ) ∣ S ω) :
    ∫ t in (-(π / d))..(π / d), cf P S t = ((2 * π / d * P.real {ω | S ω = 0} : ℝ) : ℂ) := by
  have hle : -(π / d) ≤ π / d := by
    have : 0 ≤ π / (d : ℝ) := by positivity
    linarith
  have hsw : ∫ t in (-(π / d))..(π / d), cf P S t =
      ∫ ω, (∫ t in (-(π / d))..(π / d), cexp (t * (S ω : ℝ) * I)) ∂P := by
    simp only [intervalIntegral.integral_of_le hle, cf]
    refine integral_integral_swap ?_
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun p => (norm_e _ _).le)
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun p : ℝ × Ω => (S p.2 : ℝ) :=
      (measurable_of_countable fun k : ℤ => (k : ℝ)).comp (hS.comp measurable_snd)
    fun_prop
  rw [hsw, integral_congr_ae (hdiv.mono fun ω h => inner_integral hd (S ω) h)]
  have hset : MeasurableSet {ω | S ω = 0} := hS (measurableSet_singleton 0)
  have : (fun ω => if S ω = 0 then ((2 * π / d : ℝ) : ℂ) else 0) =
      {ω | S ω = 0}.indicator fun _ => ((2 * π / d : ℝ) : ℂ) := by
    funext ω; simp [indicator]
  rw [this, integral_indicator_const _ hset]
  simp [mul_comm]

/-! ## Taylor bound -/

lemma taylor_unit (x : ℝ) : ‖cexp (x * I) - (1 + x * I - x ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  rcases le_total |x| 1 with h | h
  · have hn : ‖(x * I : ℂ)‖ = |x| := by simp
    have := Complex.exp_bound (x := x * I) (by rw [hn]; exact h) (n := 3) (by norm_num)
    rw [hn] at this
    have e : ∑ m ∈ Finset.range 3, (x * I : ℂ) ^ m / m.factorial = 1 + x * I - x ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, Nat.factorial]; ring
    rw [e] at this
    refine this.trans ?_
    norm_num [Nat.factorial]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have h1 : ‖cexp (x * I)‖ = 1 := norm_exp_ofReal_mul_I x
    have h2 : ‖(1 + x * I - x ^ 2 / 2 : ℂ)‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (by simp)) ?_
      simp
    have h3 := norm_sub_le (cexp (x * I)) (1 + x * I - x ^ 2 / 2)
    have h4 : 1 ≤ |x| ^ 3 := one_le_pow₀ h
    have h5 : |x| ≤ |x| ^ 3 := by nlinarith [sq_nonneg |x|, mul_self_nonneg (|x| - 1)]
    have h6 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h (by norm_num)
    linarith

/-- Second-order expansion of the characteristic function with a cubic remainder. -/
theorem cf_taylor {X : Ω → ℤ} (hX : Measurable X)
    (h3 : Integrable (fun ω => |(X ω : ℝ)| ^ 3) P) (h0 : ∫ ω, (X ω : ℝ) ∂P = 0) (t : ℝ) :
    ‖cf P X t - ((1 - (∫ ω, (X ω : ℝ) ^ 2 ∂P) * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      4 * (∫ ω, |(X ω : ℝ)| ^ 3 ∂P) * |t| ^ 3 := by
  have hm : Measurable fun ω => (X ω : ℝ) := (measurable_of_countable fun k : ℤ => (k : ℝ)).comp hX
  have hsm : ∀ a : ℤ, |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 ∧ (a : ℝ) ^ 2 ≤ |(a : ℝ)| ^ 3 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have : 1 ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
      refine ⟨le_self_pow₀ this (by norm_num), ?_⟩
      rw [← sq_abs]; exact pow_le_pow_right₀ this (by norm_num)
  have i1 : Integrable (fun ω => (X ω : ℝ)) P :=
    h3.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => (hsm _).1)
  have i2 : Integrable (fun ω => (X ω : ℝ) ^ 2) P :=
    h3.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hsm _).2)
  have hpoly : ∫ ω, (1 + ((t * X ω : ℝ) : ℂ) * I - ((t * X ω : ℝ) : ℂ) ^ 2 / 2) ∂P =
      ((1 - (∫ ω, (X ω : ℝ) ^ 2 ∂P) * t ^ 2 / 2 : ℝ) : ℂ) := by
    have j1 : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) * I) P := ((i1.const_mul t).ofReal).mul_const I
    have j2 : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) ^ 2 / 2) P := by
      have := ((i2.const_mul (t ^ 2 / 2)).ofReal (𝕜 := ℂ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp; ring
    have j0 : Integrable (fun ω => (1 : ℂ) + ((t * X ω : ℝ) : ℂ) * I) P := (integrable_const _).add j1
    rw [integral_sub j0 j2, integral_add (integrable_const _) j1,
      integral_mul_const]
    have k1 : ∫ ω, ((t * X ω : ℝ) : ℂ) ∂P = 0 := by
      rw [integral_complex_ofReal, integral_const_mul, h0]; simp
    have k2 : ∫ ω, ((t * X ω : ℝ) : ℂ) ^ 2 / 2 ∂P = (((∫ ω, (X ω : ℝ) ^ 2 ∂P) * t ^ 2 / 2 : ℝ) : ℂ) := by
      rw [show (∫ ω, (X ω : ℝ) ^ 2 ∂P) * t ^ 2 / 2 = ∫ ω, t ^ 2 / 2 * (X ω : ℝ) ^ 2 ∂P by
        rw [integral_const_mul]; ring, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp; ring
    rw [k1, k2]; simp
  have j1 : Integrable (fun ω => 1 + ((t * X ω : ℝ) : ℂ) * I - ((t * X ω : ℝ) : ℂ) ^ 2 / 2) P := by
    refine ((integrable_const _).add (((i1.const_mul t).ofReal).mul_const I)).sub ?_
    refine ((i2.const_mul (t ^ 2 / 2)).ofReal (𝕜 := ℂ)).congr (Eventually.of_forall fun ω => ?_)
    simp; ring
  rw [← hpoly, cf, ← integral_sub (cf_int hX t) j1, ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h3.const_mul 4).mul_const _) (Eventually.of_forall fun ω => ?_)
  have := taylor_unit (t * X ω)
  rw [abs_mul, mul_pow] at this
  calc _ = ‖cexp (((t * X ω : ℝ) : ℂ) * I) - (1 + ((t * X ω : ℝ) : ℂ) * I
        - ((t * X ω : ℝ) : ℂ) ^ 2 / 2)‖ := by push_cast; rfl
    _ ≤ _ := this
    _ = _ := by ring

lemma exp_taylor {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - (1 - x)| ≤ x * √x := by
  have h1 := Real.add_one_le_exp (-x)
  rw [abs_of_nonneg (by linarith)]
  rcases le_total x 1 with h | h
  · have h2 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
      have := Real.add_one_le_exp x
      have h3 : Real.exp (-x) * (1 + x) ≤ 1 := by
        calc _ ≤ Real.exp (-x) * Real.exp x := by gcongr; linarith
          _ = 1 := by rw [← Real.exp_add]; simp
      nlinarith [mul_nonneg hx (sq_nonneg x)]
    have h4 : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  · have h2 : Real.exp (-x) ≤ 1 := by simpa using hx
    have h4 : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt h
    nlinarith

/-! ## The local limit theorem from a Gaussian comparison -/

lemma norm_pow_sub_le (a b : ℂ) {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * ‖a - b‖ * r ^ n := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [e]
    calc _ ≤ ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖a - b‖ * ‖b‖ ^ (n + 1) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ r * ((n + 1) * ‖a - b‖ * r ^ n) + ‖a - b‖ * r ^ (n + 1) := by gcongr
      _ = _ := by push_cast; ring

lemma integrable_cube {a : ℝ} (ha : 0 < a) :
    Integrable fun t : ℝ => |t| ^ 3 * Real.exp (-a * t ^ 2) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq ha (s := 3) (by norm_num)).abs
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [abs_mul, Real.abs_exp]
  congr 1
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow]

/-- `A₃ = ∫ |t|³ e^{-t²} dt`. -/
noncomputable def A3 : ℝ := ∫ t : ℝ, |t| ^ 3 * Real.exp (-t ^ 2)

lemma A3_nonneg : 0 ≤ A3 := integral_nonneg fun _ => by positivity

lemma integral_cube {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, |t| ^ 3 * Real.exp (-a * t ^ 2) = A3 / a ^ 2 := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
  have h := Measure.integral_comp_mul_left (fun t : ℝ => |t| ^ 3 * Real.exp (-t ^ 2)) (√a)
  have e : ∀ t : ℝ, |√a * t| ^ 3 * Real.exp (-(√a * t) ^ 2) =
      √a ^ 3 * (|t| ^ 3 * Real.exp (-a * t ^ 2)) := fun t => by
    rw [abs_mul, abs_of_pos hs, show -(√a * t) ^ 2 = -a * t ^ 2 by
      rw [mul_pow, hsq]; ring]
    ring
  simp only [e, integral_const_mul, smul_eq_mul] at h
  rw [abs_of_pos (inv_pos.2 hs)] at h
  rw [A3, eq_div_iff (by positivity), ← mul_right_inj' (pow_pos hs 3).ne', ← mul_assoc, h]
  have : a ^ 2 = √a ^ 4 := by rw [← hsq]; ring_nf; rw [hsq]
  rw [this]; field_simp

/-- **Core estimate.**  If `φ` is within `K|t|³` of the Gaussian characteristic function and
decays like `e^{-ct²}` on `[-π/d, π/d]`, then `∫ φⁿ = √(2π/(nσ²)) + O(1/n)` with an explicit
constant. -/
theorem core {φ : ℝ → ℂ} (hφc : Continuous φ) {σ2 K c : ℝ} (hσ : 0 < σ2) (hK : 0 ≤ K)
    (hc : 0 < c) (hcσ : c ≤ σ2 / 2) {d : ℕ} (hd : 0 < d)
    (h3 : ∀ t, ‖φ t - (Real.exp (-(σ2 * t ^ 2 / 2)) : ℂ)‖ ≤ K * |t| ^ 3)
    (hdec : ∀ t, |t| ≤ π / d → ‖φ t‖ ≤ Real.exp (-c * t ^ 2)) (n : ℕ) (hn : 0 < n) :
    ‖(∫ t in (-(π / d))..(π / d), φ t ^ n) - ((√(2 * π / (n * σ2)) : ℝ) : ℂ)‖ ≤
      (K * Real.exp (c * π ^ 2) + (d / π) ^ 3) * A3 / c ^ 2 / n := by
  have hπd : 0 < π / (d : ℝ) := by positivity
  have hπd1 : π / (d : ℝ) ≤ π := div_le_self Real.pi_pos.le (by exact_mod_cast hd)
  have hle : -(π / (d : ℝ)) ≤ π / d := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσn : 0 < n * σ2 / 2 := by positivity
  set b : ℝ → ℂ := fun t => (Real.exp (-(σ2 * t ^ 2 / 2)) : ℂ)
  have hbn : ∀ t, b t ^ n = ((Real.exp (-(n * σ2 / 2) * t ^ 2) : ℝ) : ℂ) := fun t => by
    simp only [b]; rw [← ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hgi : Integrable fun t => b t ^ n := by
    simp only [hbn]; exact (integrable_exp_neg_mul_sq hσn).ofReal
  have hg : ∫ t, b t ^ n = ((√(2 * π / (n * σ2)) : ℝ) : ℂ) := by
    simp only [hbn]
    rw [integral_complex_ofReal, integral_gaussian]
    rw [show π / (n * σ2 / 2) = 2 * π / (n * σ2) by field_simp]
  set J : Set ℝ := Ioc (-(π / d)) (π / d)
  have hJi : Integrable (J.indicator fun t => φ t ^ n) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact ((hφc.pow n).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hcn : 0 < c * n := by positivity
  rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc, ← hg,
    ← integral_sub hJi hgi]
  set K1 := K * Real.exp (c * π ^ 2) + (d / π) ^ 3 with hK1
  have hK1' : 0 ≤ K1 := by positivity
  have hbound : ∀ t, ‖J.indicator (fun t => φ t ^ n) t - b t ^ n‖ ≤
      n * K1 * (|t| ^ 3 * Real.exp (-(c * n) * t ^ 2)) := by
    intro t
    have hbt : ‖b t‖ = Real.exp (-(σ2 * t ^ 2 / 2)) := by
      simp only [b]; rw [norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hbd : ‖b t‖ ≤ Real.exp (-c * t ^ 2) := by
      rw [hbt]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg t]
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have habs : |t| ≤ π / d := abs_le.2 ⟨ht.1.le, ht.2⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 := norm_pow_sub_le (φ t) (b t) (hdec t habs) hbd m
      have h2 : Real.exp (-c * t ^ 2) ^ m ≤
          Real.exp (c * π ^ 2) * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)) * t ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : t ^ 2 ≤ π ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans hπd1) 2
        push_cast; nlinarith
      calc _ ≤ (m + 1) * ‖φ t - b t‖ * Real.exp (-c * t ^ 2) ^ m := h1
        _ ≤ (m + 1) * (K * |t| ^ 3) *
            (Real.exp (c * π ^ 2) * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)) * t ^ 2)) := by
          gcongr; exact h3 t
        _ = ((m + 1 : ℕ) : ℝ) * (K * Real.exp (c * π ^ 2)) *
            (|t| ^ 3 * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)) * t ^ 2)) := by push_cast; ring
        _ ≤ _ := by
          gcongr
          rw [hK1]; linarith [show (0 : ℝ) ≤ (d / π) ^ 3 by positivity]
    · rw [indicator_of_notMem ht, zero_sub, norm_neg, norm_pow]
      have habs : π / d ≤ |t| := by
        by_contra hlt
        push Not at hlt
        exact ht ⟨(abs_lt.1 hlt).1, (abs_lt.1 hlt).2.le⟩
      have h1 : 1 ≤ (d / π) ^ 3 * |t| ^ 3 := by
        rw [← mul_pow]; apply one_le_pow₀
        have : d / π * (π / d) = (1 : ℝ) := by field_simp
        rw [← this]; gcongr
      have h2 : ‖b t‖ ^ n ≤ Real.exp (-(c * n) * t ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hbd n).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h4 : (d / π) ^ 3 ≤ n * K1 := by
        have : (d / π) ^ 3 ≤ K1 := by
          rw [hK1]; linarith [show 0 ≤ K * Real.exp (c * π ^ 2) by positivity]
        nlinarith
      calc _ ≤ 1 * Real.exp (-(c * n) * t ^ 2) := by rw [one_mul]; exact h2
        _ ≤ (d / π) ^ 3 * |t| ^ 3 * Real.exp (-(c * n) * t ^ 2) := by gcongr
        _ ≤ n * K1 * |t| ^ 3 * Real.exp (-(c * n) * t ^ 2) := by gcongr
        _ = _ := by ring
  refine (norm_integral_le_of_norm_le ((integrable_cube hcn).const_mul (n * K1))
    (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_cube hcn]
  field_simp

/-- Gaussian comparison for a mean-zero integer variable. -/
theorem cf_gauss {X : Ω → ℤ} (hX : Measurable X)
    (h3 : Integrable (fun ω => |(X ω : ℝ)| ^ 3) P) (h0 : ∫ ω, (X ω : ℝ) ∂P = 0) {V β : ℝ}
    (hV : ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ V) (hβ : ∫ ω, |(X ω : ℝ)| ^ 3 ∂P ≤ β) (t : ℝ) :
    ‖cf P X t - (Real.exp (-((∫ ω, (X ω : ℝ) ^ 2 ∂P) * t ^ 2 / 2)) : ℂ)‖ ≤
      (4 * β + V * √V) * |t| ^ 3 := by
  set σ2 := ∫ ω, (X ω : ℝ) ^ 2 ∂P
  have hσ : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  have h1 := cf_taylor hX h3 h0 t
  have h2 := exp_taylor (x := σ2 * t ^ 2 / 2) (by positivity)
  have hs : √(σ2 * t ^ 2 / 2) ≤ √V * |t| := by
    rw [← Real.sqrt_sq (abs_nonneg t), ← Real.sqrt_mul (hσ.trans hV), sq_abs]
    apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg t]
  have h4 : σ2 * t ^ 2 / 2 * √(σ2 * t ^ 2 / 2) ≤ V * √V * |t| ^ 3 := by
    calc _ ≤ (V * t ^ 2) * (√V * |t|) := by
          gcongr
          · exact hσ.trans hV |> fun h => by positivity
          · nlinarith [sq_nonneg t]
      _ = V * √V * |t| ^ 3 := by rw [← sq_abs t]; ring
  have h5 : ‖(Real.exp (-(σ2 * t ^ 2 / 2)) : ℂ) - ((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      V * √V * |t| ^ 3 := by
    rw [← ofReal_sub, norm_real]; exact h2.trans h4
  calc _ = ‖(cf P X t - ((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ)) -
        ((Real.exp (-(σ2 * t ^ 2 / 2)) : ℂ) - ((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ))‖ := by congr 1; ring
    _ ≤ 4 * (∫ ω, |(X ω : ℝ)| ^ 3 ∂P) * |t| ^ 3 + V * √V * |t| ^ 3 :=
        (norm_sub_le _ _).trans (add_le_add h1 h5)
    _ ≤ 4 * β * |t| ^ 3 + V * √V * |t| ^ 3 := by gcongr
    _ = _ := by ring

/-- Near zero the characteristic function decays like a Gaussian, on an interval that depends
only on moment bounds. -/
theorem cf_near {X : Ω → ℤ} (hX : Measurable X)
    (h3 : Integrable (fun ω => |(X ω : ℝ)| ^ 3) P) (h0 : ∫ ω, (X ω : ℝ) ∂P = 0) {v V β : ℝ}
    (hv : 0 < v) (hv' : v ≤ ∫ ω, (X ω : ℝ) ^ 2 ∂P) (hV : ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ V)
    (hβ : ∫ ω, |(X ω : ℝ)| ^ 3 ∂P ≤ β) {t : ℝ} (ht1 : V * |t| ≤ 1) (ht2 : |t| ≤ 1)
    (ht3 : 16 * β * |t| ≤ v) : ‖cf P X t‖ ≤ Real.exp (-(v / 4) * t ^ 2) := by
  set σ2 := ∫ ω, (X ω : ℝ) ^ 2 ∂P
  have h1 := cf_taylor hX h3 h0 t
  have habs := abs_nonneg t
  have ht : t ^ 2 = |t| * |t| := by rw [← sq_abs]; ring
  have hs1 : σ2 * t ^ 2 ≤ 1 := by
    rw [ht]; nlinarith
  have hn : ‖((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - σ2 * t ^ 2 / 2 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hcube : 4 * (∫ ω, |(X ω : ℝ)| ^ 3 ∂P) * |t| ^ 3 ≤ v / 4 * t ^ 2 := by
    calc _ ≤ 4 * β * |t| ^ 3 := by gcongr
      _ = (16 * β * |t|) * t ^ 2 / 4 := by rw [ht]; ring
      _ ≤ v * t ^ 2 / 4 := by gcongr
      _ = _ := by ring
  have h2 : ‖cf P X t‖ ≤ 1 - σ2 * t ^ 2 / 2 + v / 4 * t ^ 2 := by
    calc _ = ‖((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ) + (cf P X t - ((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ))‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [hn]; linarith)
  have h4 := Real.add_one_le_exp (-(v / 4) * t ^ 2)
  nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_right hv' (sq_nonneg t)]

/-- Radius (depending only on moment bounds) inside which `cf_near` applies. -/
noncomputable def rad (v V β : ℝ) : ℝ := min 1 (min (1 / (V + 1)) (v / (16 * β + 1)))

lemma rad_pos {v V β : ℝ} (hv : 0 < v) (hV : 0 ≤ V) (hβ : 0 ≤ β) : 0 < rad v V β := by
  unfold rad; positivity

/-- **Uniform local limit theorem.**  The constant depends only on the moment bounds `v, V, β`,
the span bound `D` and the bound `r < 1` on `|φ|` away from zero. -/
theorem llt_uniform {v V β r : ℝ} (hv : 0 < v) (hV0 : 0 ≤ V) (hβ0 : 0 ≤ β) (hr : r < 1) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Ω → ℤ) (d : ℕ), Measurable X → 0 < d → d ≤ D →
      Integrable (fun ω => |(X ω : ℝ)| ^ 3) P → ∫ ω, (X ω : ℝ) ∂P = 0 →
      v ≤ ∫ ω, (X ω : ℝ) ^ 2 ∂P → ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ V → ∫ ω, |(X ω : ℝ)| ^ 3 ∂P ≤ β →
      (∀ t, rad v V β ≤ |t| → |t| ≤ π / d → ‖cf P X t‖ ≤ r) →
      ∀ (n : ℕ) (S : Ω → ℤ), 0 < n → Measurable S → (∀ t, cf P S t = cf P X t ^ n) →
        (∀ᵐ ω ∂P, (d : ℤ) ∣ S ω) →
        |P.real {ω | S ω = 0} - d / √(2 * π * n * ∫ ω, (X ω : ℝ) ^ 2 ∂P)| ≤ C / n := by
  set r' := max r (1 / 2)
  have hr1 : r' < 1 := max_lt hr (by norm_num)
  have hr0 : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlog : 0 < -Real.log r' := by linarith [Real.log_neg hr0 hr1]
  set c := min (v / 4) (-Real.log r' / π ^ 2)
  have hc : 0 < c := by simp only [c]; positivity
  set K := 4 * β + V * √V
  have hK : 0 ≤ K := by positivity
  refine ⟨D / (2 * π) * ((K * Real.exp (c * π ^ 2) + (D / π) ^ 3) * A3 / c ^ 2),
    by have := A3_nonneg; positivity, ?_⟩
  intro X d hX hd hdD h3 h0 hv' hV hβ hgap n S hn hS hcf hdiv
  set σ2 := ∫ ω, (X ω : ℝ) ^ 2 ∂P
  have hσ : 0 < σ2 := hv.trans_le hv'
  have hdec : ∀ t, |t| ≤ π / d → ‖cf P X t‖ ≤ Real.exp (-c * t ^ 2) := by
    intro t ht
    rcases le_total (rad v V β) |t| with h | h
    · have htp : |t| ≤ π := ht.trans (div_le_self Real.pi_pos.le (by exact_mod_cast hd))
      have h2 : t ^ 2 ≤ π ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) htp 2
      calc _ ≤ r' := (hgap t h ht).trans (le_max_left _ _)
        _ = Real.exp (Real.log r') := (Real.exp_log hr0).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h5 : c * π ^ 2 ≤ -Real.log r' := by
            calc _ ≤ -Real.log r' / π ^ 2 * π ^ 2 := by gcongr; exact min_le_right _ _
              _ = _ := by field_simp
          nlinarith
    · have a1 : |t| ≤ 1 := h.trans (min_le_left _ _)
      have a2 : |t| ≤ 1 / (V + 1) := h.trans ((min_le_right _ _).trans (min_le_left _ _))
      have a3 : |t| ≤ v / (16 * β + 1) := h.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at a2 a3
      have := cf_near hX h3 h0 hv hv' hV hβ (t := t) (by nlinarith [abs_nonneg t]) a1
        (by nlinarith [abs_nonneg t])
      refine this.trans (Real.exp_le_exp.2 ?_)
      have : c ≤ v / 4 := min_le_left _ _
      nlinarith [sq_nonneg t]
  have hcσ : c ≤ σ2 / 2 := by
    have : c ≤ v / 4 := min_le_left _ _
    linarith
  have h := core (cf_continuous hX) hσ hK hc hcσ hd (cf_gauss hX h3 h0 hV hβ) hdec n hn
  simp only [← hcf] at h
  rw [inversion hS hd hdiv, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmain : (d : ℝ) / √(2 * π * n * σ2) = d / (2 * π) * √(2 * π / (n * σ2)) := by
    have e : 2 * π / (n * σ2) = (2 * π) ^ 2 / (2 * π * n * σ2) := by field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have e2 : P.real {ω | S ω = 0} - d / √(2 * π * n * σ2) =
      d / (2 * π) * (2 * π / d * P.real {ω | S ω = 0} - √(2 * π / (n * σ2))) := by
    rw [hmain]; field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity)]
  have hA := A3_nonneg
  have hDd : (d : ℝ) ≤ D := by exact_mod_cast hdD
  calc _ ≤ d / (2 * π) * ((K * Real.exp (c * π ^ 2) + (d / π) ^ 3) * A3 / c ^ 2 / n) := by gcongr
    _ ≤ D / (2 * π) * ((K * Real.exp (c * π ^ 2) + (D / π) ^ 3) * A3 / c ^ 2 / n) := by gcongr
    _ = _ := by ring

end V77LocalLimit
