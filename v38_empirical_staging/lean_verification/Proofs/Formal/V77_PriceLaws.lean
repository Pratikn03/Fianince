import Mathlib

/-!
# Main Theorem `n:ident` (What prices identify), for price laws

Main economy `eq:canonical`: `x_t = a x_{t-1} + κ Σ_{m ≥ 0} k_m x_{t-1-m} + ε_t`, `ε_t` i.i.d. `N(0, v)`.
A population is a finite-support measure on memory rates, `M : ℝ →₀ ℝ` (weight at each rate);
`ofGroups w r = Σ_i w_i δ_{r_i}` is the population of a list of groups. `kern M m = ∫ r^m dM`.

* `statPrice`, `statLaw`: the stationary price process on `ℤ`, driven by i.i.d. Gaussian news with an infinite past,
  and its law on `ℤ → ℝ`. `statPrice_recursion`: it solves the printed recursion almost surely at every date.
* `ident_stationary`: two admissible populations generate the same stationary price law iff `k_m(M) = k_m(M')` for all
  `m`, iff `M = M'`.
* `ident_rest`: the same for the law of the prices started from rest.
* `perturbation_low`, `perturbation_high`, `perturbation_order`: the last sentence. Two finite measures on
  `[r_c - Δ, r_c + Δ]` (the positive and negative part of a perturbation, or any two populations, finite or not) with
  equal moments of order `≤ 2K - 2` have the same taps `m ≤ 2K - 2`; every later tap moves by at most
  `mass * Δ^(2K-1) / (1 - r_c - Δ)^(2K)`, uniformly in `m`.

The linear-independence lemma `exp_sums_independent` is adapted from `p1_merged_exp_sums_independent` in
`research_extension/current_manuscript_lean_20261008/CurrentProofs/Paper1Identification.lean`.
-/

namespace V77Price

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Causal responses and the Cauchy product -/

/-- Causal convolution. -/
def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), f k * g (n - k)

/-- Unit impulse response of `x_t = Σ_j c_j x_{t-1-j} + ε_t`. -/
noncomputable def resp (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ∑ j : Fin (t + 1), c j * resp c (t - j)
decreasing_by omega

lemma resp_zero (c : ℕ → ℝ) : resp c 0 = 1 := by rw [resp]

lemma resp_succ (c : ℕ → ℝ) (t : ℕ) : resp c (t + 1) = ∑ j ∈ range (t + 1), c j * resp c (t - j) := by
  rw [resp, Finset.sum_range (fun j => c j * resp c (t - j))]

/-- The one-step prediction-error filter `(1, -c_0, -c_1, …)`. -/
def pef (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => -c j

lemma conv_pef_succ (c h : ℕ → ℝ) (t : ℕ) :
    conv (pef c) h (t + 1) = h (t + 1) - ∑ j ∈ range (t + 1), c j * h (t - j) := by
  unfold conv
  rw [sum_range_succ']
  simp [pef, sum_neg_distrib]; ring

lemma conv_pef_resp (c : ℕ → ℝ) (n : ℕ) : conv (pef c) (resp c) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [conv, pef, resp_zero]
  | succ t => rw [conv_pef_succ, resp_succ, sub_self]; simp

/-- The response determines the lag coefficients. -/
lemma coef_unique {c c' : ℕ → ℝ} (h : ∀ n, conv (pef c') (resp c) n = if n = 0 then 1 else 0) : c = c' := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := h (m + 1)
    have h2 := conv_pef_resp c (m + 1)
    rw [conv_pef_succ] at h1 h2
    have e : ∑ j ∈ range (m + 1), c j * resp c (m - j) = ∑ j ∈ range (m + 1), c' j * resp c (m - j) := by
      simp only [Nat.succ_ne_zero, ite_false] at h1 h2; linarith
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj)]] at e
    simpa [resp_zero] using e

lemma conv_abs_le (f g : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ range N, |conv f g t| ≤ (∑ j ∈ range N, |f j|) * ∑ i ∈ range N, |g i| := by
  calc ∑ t ∈ range N, |conv f g t| ≤ ∑ t ∈ range N, ∑ k ∈ range (t + 1), |f k| * |g (t - k)| :=
        sum_le_sum fun t _ => (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ m ∈ range N, ∑ k ∈ range (N - m), |f m| * |g k| :=
        sum_range_diag_flip N fun m k => |f m| * |g k|
    _ ≤ ∑ m ∈ range N, ∑ k ∈ range N, |f m| * |g k| :=
        sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
          fun _ _ _ => by positivity
    _ = _ := by rw [sum_mul_sum]

/-- `Σ_t |h_t| ≤ 1/(1 - s)` when `Σ_j |c_j| ≤ s < 1`. -/
lemma resp_l1 {c : ℕ → ℝ} {s : ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s) (hs : s < 1) (N : ℕ) :
    ∑ t ∈ range N, |resp c t| ≤ 1 / (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  have hs0 : 0 ≤ s := by simpa using hc 0
  rw [le_div_iff₀ h1s]
  have key : ∑ t ∈ range N, |resp c t| ≤ 1 + s * ∑ t ∈ range N, |resp c t| := by
    cases N with
    | zero => simp
    | succ N =>
      have hmono : ∑ i ∈ range N, |resp c i| ≤ ∑ i ∈ range (N + 1), |resp c i| :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun _ _ _ => abs_nonneg _
      have h2 : ∑ t ∈ range N, |resp c (t + 1)| ≤ s * ∑ i ∈ range N, |resp c i| := by
        have := conv_abs_le c (resp c) N
        have e : ∀ t, resp c (t + 1) = conv c (resp c) t := resp_succ c
        simp only [e]
        exact this.trans (mul_le_mul_of_nonneg_right (hc N) (sum_nonneg fun _ _ => abs_nonneg _))
      have h3 := sum_range_succ' (fun i => |resp c i|) N
      rw [resp_zero, abs_one] at h3
      have h4 := mul_le_mul_of_nonneg_left hmono hs0
      linarith
  linarith

lemma summable_of_l1 {f : ℕ → ℝ} {B : ℝ} (h : ∀ N, ∑ j ∈ range N, |f j| ≤ B) : Summable fun j => |f j| :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) h

lemma summable_pef {c : ℕ → ℝ} (h : Summable fun j => |c j|) : Summable fun j => |pef c j| := by
  rw [← summable_nat_add_iff 1]; simpa [pef] using h

lemma summable_conv {f g : ℕ → ℝ} (hf : Summable fun j => |f j|) (hg : Summable fun j => |g j|) :
    Summable fun j => |conv f g j| := by
  simpa only [Real.norm_eq_abs] using! summable_norm_sum_mul_range_of_summable_norm (R := ℝ) hf hg

/-! ### Linear functionals of i.i.d. news -/

/-- I.i.d. `N(0, v)` news on all of `ℤ`. -/
noncomputable def news (v : ℝ≥0) : Measure (ℤ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 v

instance (v : ℝ≥0) : IsProbabilityMeasure (news v) := by unfold news; infer_instance

lemma news_eval (v : ℝ≥0) (i : ℤ) : (news v).map (fun ω => ω i) = gaussianReal 0 v :=
  Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 v) i

lemma news_indep (v : ℝ≥0) : iIndepFun (fun (i : ℤ) (ω : ℤ → ℝ) => ω i) (news v) :=
  iIndepFun_infinitePi (X := fun (_ : ℤ) (x : ℝ) => x) fun _ => measurable_id

lemma news_L2 (v : ℝ≥0) (i : ℤ) : MemLp (fun ω : ℤ → ℝ => ω i) 2 (news v) := by
  have : MemLp id 2 ((news v).map fun ω => ω i) := by rw [news_eval]; exact memLp_id_gaussianReal 2
  exact this.comp_of_map (measurable_pi_apply i).aemeasurable

lemma news_int (v : ℝ≥0) (i : ℤ) : Integrable (fun ω : ℤ → ℝ => ω i) (news v) :=
  (news_L2 v i).integrable (by norm_num)

lemma news_mean (v : ℝ≥0) (i : ℤ) : ∫ ω, ω i ∂(news v) = 0 := by
  have := integral_map (μ := news v) (φ := fun ω => ω i) (measurable_pi_apply i).aemeasurable
    (f := fun x : ℝ => x) (by fun_prop)
  rw [← this, news_eval]; exact integral_id_gaussianReal

lemma news_sq (v : ℝ≥0) (i : ℤ) : ∫ ω, ω i * ω i ∂(news v) = v := by
  have h := integral_map (μ := news v) (φ := fun ω => ω i) (measurable_pi_apply i).aemeasurable
    (f := fun x : ℝ => x * x) (by fun_prop)
  have h2 := variance_eq_integral (μ := gaussianReal 0 v) (X := id) aemeasurable_id
  rw [variance_id_gaussianReal] at h2
  simp only [id, integral_id_gaussianReal, sub_zero] at h2
  rw [← h, news_eval, h2]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq])

lemma news_cov (v : ℝ≥0) (i j : ℤ) : ∫ ω, ω i * ω j ∂(news v) = if i = j then (v : ℝ) else 0 := by
  split_ifs with h
  · subst h; exact news_sq v i
  · have := ((news_indep v).indepFun h).integral_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, news_mean, zero_mul]

lemma news_abs_mul_le (v : ℝ≥0) (i j : ℤ) : ∫ ω, |ω i * ω j| ∂(news v) ≤ v := by
  have hi := (news_L2 v i).integrable_sq
  have hj := (news_L2 v j).integrable_sq
  calc ∫ ω, |ω i * ω j| ∂(news v) ≤ ∫ ω, ((ω i) ^ 2 / 2 + (ω j) ^ 2 / 2) ∂(news v) := by
        refine integral_mono ((news_L2 v i).integrable_mul (news_L2 v j)).abs
          ((hi.div_const 2).add (hj.div_const 2)) fun ω => ?_
        simp only
        rw [abs_mul]; nlinarith [sq_nonneg (|ω i| - |ω j|), sq_abs (ω i), sq_abs (ω j)]
    _ = v := by
        have e : ∀ i, ∫ ω, (ω i) ^ 2 ∂(news v) = v := fun i => by simp only [sq]; exact news_sq v i
        rw [integral_add (hi.div_const 2) (hj.div_const 2), integral_div, integral_div, e, e]; ring

/-- A countable family with summable `L¹` norms is a.s. absolutely summable, with integrable sum. -/
lemma tsum_L1 {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {μ : Measure Ω} {F : I → Ω → ℝ}
    (hF : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ ω, ‖F i ω‖ ∂μ) :
    (∀ᵐ ω ∂μ, Summable fun i => ‖F i ω‖) ∧ Integrable (fun ω => ∑' i, F i ω) μ ∧
      ∫ ω, ∑' i, F i ω ∂μ = ∑' i, ∫ ω, F i ω ∂μ := by
  have hfin : ∑' i, eLpNorm (F i) 1 μ ≠ ∞ := by
    have e : ∀ i, eLpNorm (F i) 1 μ = ENNReal.ofReal (∫ ω, ‖F i ω‖ ∂μ) := fun i => by
      rw [eLpNorm_one_eq_lintegral_enorm (hF i).aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_enorm (hF i)]
    simp only [e]; exact hs.tsum_ofReal_ne_top
  have hae := summable_norm_of_tsum_eLpNorm_ne_top le_rfl hfin
  refine ⟨hae, ⟨AEMeasurable.aestronglyMeasurable (AEMeasurable.tsum fun i => (hF i).aemeasurable), ?_⟩,
    (integral_tsum_of_summable_integral_norm hF hs).symm⟩
  have hle : ∫⁻ ω, ‖∑' i, F i ω‖ₑ ∂μ ≤ ∑' i, eLpNorm (F i) 1 μ := by
    simp only [fun i => eLpNorm_one_eq_lintegral_enorm (hF i).aestronglyMeasurable]
    rw [← lintegral_tsum fun i => (hF i).aestronglyMeasurable.enorm]
    refine lintegral_mono_ae ?_
    filter_upwards with ω
    exact enorm_tsum_le_tsum_enorm
  exact lt_of_le_of_lt hle hfin.lt_top

/-- The linear functional `Σ_n u_n ω(t - n)` of the news. -/
noncomputable def lin (u : ℕ → ℝ) (ω : ℤ → ℝ) (t : ℤ) : ℝ := ∑' n : ℕ, u n * ω (t - n)

lemma lin_measurable (u : ℕ → ℝ) (t : ℤ) : Measurable fun ω => lin u ω t :=
  Measurable.tsum fun _ => (measurable_pi_apply _).const_mul _

lemma news_abs_le (v : ℝ≥0) (i : ℤ) : ∫ ω, |ω i| ∂(news v) ≤ 1 + v := by
  have hi := (news_L2 v i).integrable_sq
  have h1 : Integrable (fun ω : ℤ → ℝ => ω i) (news v) := news_int v i
  have : ∫ ω, |ω i| ∂(news v) ≤ ∫ ω, (1 + (ω i) ^ 2) ∂(news v) :=
    integral_mono h1.abs ((integrable_const _).add hi) fun ω => by
      simp only; nlinarith [sq_nonneg (|ω i| - 1), sq_abs (ω i), abs_nonneg (ω i)]
  rw [integral_add (integrable_const _) hi] at this
  simpa [sq, news_sq] using this

lemma summable_weighted (v : ℝ≥0) {I : Type*} [Countable I] {F : I → ℝ} (hF : Summable fun i => |F i|) (e : I → ℤ) :
    ∀ᵐ ω ∂(news v), Summable fun i => |F i * ω (e i)| := by
  have hi : ∀ i, Integrable (fun ω : ℤ → ℝ => F i * ω (e i)) (news v) := fun i => (news_int v (e i)).const_mul (F i)
  refine (tsum_L1 hi ?_).1
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
    (hF.mul_right (1 + (v : ℝ)))
  simp only [Real.norm_eq_abs, abs_mul]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (news_abs_le v _) (abs_nonneg _)

lemma lin_summable (v : ℝ≥0) {u : ℕ → ℝ} (hu : Summable fun j => |u j|) (t : ℤ) :
    ∀ᵐ ω ∂(news v), Summable fun n : ℕ => |u n * ω (t - n)| := summable_weighted v hu _

/-- **Second moments.** `E[(Σ u_n ε_{t-n})(Σ u'_n ε_{t-n})] = v Σ u_n u'_n`. -/
lemma lin_inner (v : ℝ≥0) {u u' : ℕ → ℝ} (hu : Summable fun j => |u j|) (hu' : Summable fun j => |u' j|) (t : ℤ) :
    Integrable (fun ω => lin u ω t * lin u' ω t) (news v) ∧
      ∫ ω, lin u ω t * lin u' ω t ∂(news v) = v * ∑' n, u n * u' n := by
  let F : ℕ × ℕ → (ℤ → ℝ) → ℝ := fun p ω => u p.1 * u' p.2 * (ω (t - p.1) * ω (t - p.2))
  have hFi : ∀ p, Integrable (F p) (news v) := fun p =>
    ((news_L2 v _).integrable_mul (news_L2 v _)).const_mul _
  have hprod : Summable fun p : ℕ × ℕ => |u p.1| * |u' p.2| :=
    Summable.mul_of_nonneg hu hu' (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hs : Summable fun p => ∫ ω, ‖F p ω‖ ∂(news v) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
      (hprod.mul_right (v : ℝ))
    simp only [F, Real.norm_eq_abs, abs_mul (u p.1 * u' p.2)]
    rw [integral_const_mul, abs_mul (u p.1)]
    exact mul_le_mul_of_nonneg_left (news_abs_mul_le v _ _) (by positivity)
  obtain ⟨-, h2, h3⟩ := tsum_L1 hFi hs
  have hae : ∀ᵐ ω ∂(news v), ∑' p, F p ω = lin u ω t * lin u' ω t := by
    filter_upwards [lin_summable v hu t, lin_summable v hu' t] with ω h h'
    unfold lin
    rw [tsum_mul_tsum_of_summable_norm (by simpa only [Real.norm_eq_abs] using h)
      (by simpa only [Real.norm_eq_abs] using h')]
    exact tsum_congr fun p => by simp only [F]; ring
  refine ⟨h2.congr hae, ?_⟩
  rw [← integral_congr_ae hae, h3]
  have e : ∀ p : ℕ × ℕ, ∫ ω, F p ω ∂(news v) = if p.1 = p.2 then v * (u p.1 * u' p.1) else 0 := by
    intro p
    simp only [F]
    rw [integral_const_mul, news_cov]
    by_cases h : p.1 = p.2
    · simp [h]; ring
    · simp [h]
  simp only [e]
  rw [← tsum_mul_left]
  have hinj : Function.Injective fun n : ℕ => (n, n) := fun a b h => (Prod.mk.inj h).1
  rw [← hinj.tsum_eq (f := fun p : ℕ × ℕ => if p.1 = p.2 then (v : ℝ) * (u p.1 * u' p.1) else 0)]
  · simp
  · intro p hp
    by_cases h : p.1 = p.2
    · exact ⟨p.1, Prod.ext rfl h⟩
    · simp [h] at hp

/-- **Filtering composes.** Almost surely `Σ_j β_j (Σ_i h_i ε_{t-j-i}) = Σ_n (β * h)_n ε_{t-n}`. -/
lemma lin_filter (v : ℝ≥0) {β h : ℕ → ℝ} (hβ : Summable fun j => |β j|) (hh : Summable fun j => |h j|) (t : ℤ) :
    ∀ᵐ ω ∂(news v), (Summable fun j : ℕ => β j * lin h ω (t - j)) ∧
      ∑' j : ℕ, β j * lin h ω (t - j) = lin (conv β h) ω t := by
  have hprod : Summable fun p : ℕ × ℕ => |β p.1 * h p.2| := by
    simp only [abs_mul]; exact Summable.mul_of_nonneg hβ hh (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  filter_upwards [summable_weighted v hprod fun p : ℕ × ℕ => t - p.1 - p.2] with ω hω
  have hω' : Summable fun p : ℕ × ℕ => β p.1 * h p.2 * ω (t - p.1 - p.2) := hω.of_abs
  have e1 : ∀ j : ℕ, β j * lin h ω (t - j) = ∑' i : ℕ, β j * h i * ω (t - j - i) := fun j => by
    unfold lin; rw [← tsum_mul_left]; exact tsum_congr fun i => by ring
  refine ⟨by simp only [e1]; exact hω'.prod, ?_⟩
  simp only [e1]
  rw [← hω'.tsum_prod, ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq]
  have hsig := HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hω'
  refine (Summable.tsum_sigma' (fun n => (hasSum_fintype _).summable) hsig).trans ?_
  unfold lin
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp only [Function.comp, HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal n) fun p : ℕ × ℕ => β p.1 * h p.2 * ω (t - p.1 - p.2),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold conv; rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [Nat.cast_sub this]; congr 2; ring

/-! ### The stationary price process and its law -/

/-- The stationary solution `x_t = Σ_n h_n ε_{t-n}` of `x_t = Σ_j c_j x_{t-1-j} + ε_t`. -/
noncomputable def statPrice (c : ℕ → ℝ) (ω : ℤ → ℝ) (t : ℤ) : ℝ := lin (resp c) ω t

/-- Law of the stationary price process on `ℤ → ℝ`. -/
noncomputable def statLaw (c : ℕ → ℝ) (v : ℝ≥0) : Measure (ℤ → ℝ) := (news v).map (statPrice c)

lemma statPrice_measurable (c : ℕ → ℝ) : Measurable (statPrice c) :=
  measurable_pi_iff.2 fun t => lin_measurable _ t

lemma lin_delta (ω : ℤ → ℝ) (t : ℤ) : lin (fun n => if n = 0 then 1 else 0) ω t = ω t := by
  unfold lin
  rw [tsum_eq_single 0 fun n hn => by simp [hn]]; simp

/-- **The stationary process solves the printed recursion** almost surely, at every date. -/
theorem statPrice_recursion (v : ℝ≥0) {c : ℕ → ℝ} {s : ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s) (hs : s < 1) :
    ∀ᵐ ω ∂(news v), ∀ t : ℤ, (Summable fun j : ℕ => c j * statPrice c ω (t - 1 - j)) ∧
      statPrice c ω t = ∑' j : ℕ, c j * statPrice c ω (t - 1 - j) + ω t := by
  rw [ae_all_iff]; intro t
  have hh := summable_of_l1 (resp_l1 hc hs)
  filter_upwards [lin_filter v (summable_pef (summable_of_l1 hc)) hh t] with ω h
  obtain ⟨h1, h2⟩ := h
  rw [funext (conv_pef_resp c), lin_delta, h1.tsum_eq_zero_add] at h2
  have e : ∀ j : ℕ, pef c (j + 1) * lin (resp c) ω (t - (j + 1 : ℕ)) = -(c j * statPrice c ω (t - 1 - j)) := by
    intro j; simp only [pef, statPrice]; rw [neg_mul]; congr 3; push_cast; ring
  have h3 := (summable_nat_add_iff 1).2 h1
  simp only [e] at h2 h3
  refine ⟨by simpa using h3.neg, ?_⟩
  rw [tsum_neg] at h2
  simp only [pef, one_mul, Nat.cast_zero, sub_zero] at h2
  unfold statPrice at h2 ⊢; linarith

/-- **The law of prices determines the lag coefficients.** -/
theorem coef_of_statLaw {v : ℝ≥0} (hv : v ≠ 0) {c c' : ℕ → ℝ} {s : ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s)
    (hc' : ∀ N, ∑ j ∈ range N, |c' j| ≤ s) (hs : s < 1) (h : statLaw c v = statLaw c' v) : c = c' := by
  have hh := summable_of_l1 (resp_l1 hc hs)
  have hh' := summable_of_l1 (resp_l1 hc' hs)
  have hb := summable_pef (summable_of_l1 hc')
  let Ψ : (ℤ → ℝ) → ℝ := fun x => ∑' j : ℕ, pef c' j * x (0 - j)
  have hΨ : Measurable Ψ := Measurable.tsum fun j => (measurable_pi_apply _).const_mul _
  set u := conv (pef c') (resp c) with hu
  have hus : Summable fun j => |u j| := summable_conv hb hh
  have e1 : (fun ω => Ψ (statPrice c ω)) =ᵐ[news v] fun ω => lin u ω 0 := by
    filter_upwards [lin_filter v hb hh 0] with ω h using h.2
  have e2 : (fun ω => Ψ (statPrice c' ω)) =ᵐ[news v] fun ω => ω 0 := by
    filter_upwards [lin_filter v hb hh' 0] with ω h
    refine h.2.trans ?_
    rw [funext (conv_pef_resp c'), lin_delta]
  have hsq : ∫ ω, (lin u ω 0) ^ 2 ∂(news v) = v := by
    have i1 : ∫ x, (Ψ x) ^ 2 ∂(statLaw c v) = ∫ ω, (Ψ (statPrice c ω)) ^ 2 ∂(news v) :=
      integral_map (statPrice_measurable c).aemeasurable (hΨ.pow_const 2).aestronglyMeasurable
    have i2 : ∫ x, (Ψ x) ^ 2 ∂(statLaw c' v) = ∫ ω, (Ψ (statPrice c' ω)) ^ 2 ∂(news v) :=
      integral_map (statPrice_measurable c').aemeasurable (hΨ.pow_const 2).aestronglyMeasurable
    have j1 : ∫ ω, (Ψ (statPrice c ω)) ^ 2 ∂(news v) = ∫ ω, (lin u ω 0) ^ 2 ∂(news v) :=
      integral_congr_ae (by filter_upwards [e1] with ω h; simp only [h])
    have j2 : ∫ ω, (Ψ (statPrice c' ω)) ^ 2 ∂(news v) = ∫ ω, (ω 0) ^ 2 ∂(news v) :=
      integral_congr_ae (by filter_upwards [e2] with ω h; simp only [h])
    rw [← j1, ← i1, h, i2, j2]; simp only [sq]; exact news_sq v 0
  have hsum : ∑' n, u n * u n = 1 := by
    have := (lin_inner v hus hus 0).2
    simp only [← sq] at this ⊢
    rw [hsq] at this
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    exact mul_left_cancel₀ hv' (by linarith)
  have hu0 : u 0 = 1 := by simp [hu, conv, pef, resp_zero]
  have husq : Summable fun n => u n * u n := by
    have hb1 : ∀ n, |u n| ≤ ∑' j, |u j| := fun n => hus.le_tsum n fun _ _ => abs_nonneg _
    refine Summable.of_nonneg_of_le (fun n => mul_self_nonneg _) (fun n => ?_) (hus.mul_left (∑' j, |u j|))
    rw [← abs_mul_abs_self (u n)]; exact mul_le_mul_of_nonneg_right (hb1 n) (abs_nonneg _)
  refine coef_unique fun n => ?_
  change u n = _
  split_ifs with hn
  · rw [hn, hu0]
  · have h2 := husq.sum_le_tsum {0, n} fun i _ => mul_self_nonneg (u i)
    rw [sum_pair (Ne.symm hn), hu0, hsum] at h2
    exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))

/-! ### Populations -/

/-- `k_m(M) = ∫ r^m dM(r)` for a finite-support population. -/
noncomputable def kern (M : ℝ →₀ ℝ) (m : ℕ) : ℝ := M.sum fun r w => w * r ^ m

/-- Lag coefficients of the economy: `a` at lag one plus `κ k_m`. -/
noncomputable def coef (a κ : ℝ) (M : ℝ →₀ ℝ) (j : ℕ) : ℝ := (if j = 0 then a else 0) + κ * kern M j

/-- Aggregate feedback budget `S(M) = a + κ ∫ dM(r)/(1 - r)`. -/
noncomputable def budget (a κ : ℝ) (M : ℝ →₀ ℝ) : ℝ := a + κ * M.sum fun r w => w / (1 - r)

/-- The population `Σ_i w_i δ_{r_i}` of a list of groups. -/
noncomputable def ofGroups {ι : Type*} [Fintype ι] (w r : ι → ℝ) : ℝ →₀ ℝ := ∑ i, Finsupp.single (r i) (w i)

lemma sum_ofGroups {ι : Type*} [Fintype ι] (w r : ι → ℝ) (f : ℝ → ℝ) :
    (ofGroups w r).sum (fun ρ x => x * f ρ) = ∑ i, w i * f (r i) := by
  unfold ofGroups
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by ring]
  exact sum_congr rfl fun i _ => Finsupp.sum_single_index (by simp)

lemma kern_ofGroups {ι : Type*} [Fintype ι] (w r : ι → ℝ) (m : ℕ) :
    kern (ofGroups w r) m = ∑ i, w i * r i ^ m := sum_ofGroups w r fun ρ => ρ ^ m

lemma budget_ofGroups {ι : Type*} [Fintype ι] (a κ : ℝ) (w r : ι → ℝ) :
    budget a κ (ofGroups w r) = a + κ * ∑ i, w i / (1 - r i) := by
  unfold budget; simp only [div_eq_mul_inv]
  rw [sum_ofGroups w r fun ρ => (1 - ρ)⁻¹]

/-- Main-text class: nonnegative weights, memories in `[0, 1)`, `a ≥ 0`, `κ > 0`, Schur stability `S(M) < 1`. -/
structure Admissible (a κ : ℝ) (M : ℝ →₀ ℝ) : Prop where
  a_nonneg : 0 ≤ a
  κ_pos : 0 < κ
  rate : ∀ r ∈ M.support, 0 ≤ r ∧ r < 1
  weight : ∀ r, 0 ≤ M r
  stable : budget a κ M < 1

lemma coef_nonneg {a κ : ℝ} {M : ℝ →₀ ℝ} (h : Admissible a κ M) (j : ℕ) : 0 ≤ coef a κ M j := by
  unfold coef kern Finsupp.sum
  refine add_nonneg (by split_ifs; exacts [h.a_nonneg, le_rfl]) (mul_nonneg h.κ_pos.le ?_)
  exact sum_nonneg fun r hr => mul_nonneg (h.weight r) (pow_nonneg (h.rate r hr).1 j)

/-- The lag coefficients sum to the budget. -/
lemma coef_hasSum {a κ : ℝ} {M : ℝ →₀ ℝ} (h : Admissible a κ M) : HasSum (coef a κ M) (budget a κ M) := by
  unfold coef budget kern Finsupp.sum
  refine HasSum.add (hasSum_ite_eq 0 a) (HasSum.mul_left κ (hasSum_sum fun r hr => ?_))
  exact (hasSum_geometric_of_lt_one (h.rate r hr).1 (h.rate r hr).2).mul_left (M r)

lemma coef_l1 {a κ : ℝ} {M : ℝ →₀ ℝ} (h : Admissible a κ M) (N : ℕ) :
    ∑ j ∈ range N, |coef a κ M j| ≤ budget a κ M := by
  simp only [abs_of_nonneg (coef_nonneg h _)]
  exact sum_le_hasSum _ (fun j _ => coef_nonneg h j) (coef_hasSum h)

/-- Exponential sums over finitely many distinct rates are linearly independent (adapted from the older bundle). -/
theorem exp_sums_independent (R : Finset ℝ) (c : ℝ → ℝ) (h : ∀ m : ℕ, ∑ ρ ∈ R, c ρ * ρ ^ m = 0) :
    ∀ ρ ∈ R, c ρ = 0 := by
  let e : R ≃ Fin R.card := R.equivFin
  let r : Fin R.card → ℝ := fun i => (e.symm i : ℝ)
  have hr : Function.Injective r := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hsum : ∀ m : ℕ, ∑ i, c (r i) * r i ^ m = 0 := by
    intro m
    have h1 : ∑ i, c (r i) * r i ^ m = ∑ x : R, c x * (x : ℝ) ^ m := Fintype.sum_equiv e.symm _ _ fun i => rfl
    rw [h1, sum_coe_sort R fun x => c x * x ^ m]; exact h m
  have hz : (fun i => c (r i)) = 0 := by
    apply Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
    funext m
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    exact hsum m
  intro ρ hρ
  have := congrFun hz (e ⟨ρ, hρ⟩)
  simpa [r] using this

/-- **Exact taps identify the population.** -/
theorem kern_injective {M M' : ℝ →₀ ℝ} : (∀ m, kern M m = kern M' m) ↔ M = M' := by
  classical
  refine ⟨fun h => ?_, fun h m => by rw [h]⟩
  have hz := exp_sums_independent (M.support ∪ M'.support) (fun ρ => M ρ - M' ρ) fun m => by
    simp only [sub_mul, sum_sub_distrib]
    rw [← Finsupp.sum_of_support_subset M subset_union_left (fun ρ w => w * ρ ^ m) (fun _ _ => by simp),
      ← Finsupp.sum_of_support_subset M' subset_union_right (fun ρ w => w * ρ ^ m) (fun _ _ => by simp)]
    exact sub_eq_zero.2 (h m)
  ext ρ
  by_cases hρ : ρ ∈ M.support ∪ M'.support
  · exact sub_eq_zero.1 (hz ρ hρ)
  · simp only [mem_union, Finsupp.mem_support_iff, not_or, not_not] at hρ; rw [hρ.1, hρ.2]

lemma coef_eq_iff {a κ : ℝ} (hκ : κ ≠ 0) {M M' : ℝ →₀ ℝ} :
    coef a κ M = coef a κ M' ↔ ∀ m, kern M m = kern M' m := by
  refine ⟨fun h m => ?_, fun h => funext fun j => by unfold coef; rw [h]⟩
  have := congrFun h m
  unfold coef at this; exact mul_left_cancel₀ hκ (add_left_cancel this)

/-- **Main Theorem `n:ident`, stationary price laws.** With known `(a, κ)` and Gaussian news of any positive variance,
two admissible finite-support populations generate the same law of the whole stationary price process if and only if
all kernel taps agree, if and only if the populations are equal. -/
theorem ident_stationary {a κ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {M M' : ℝ →₀ ℝ} (h : Admissible a κ M)
    (h' : Admissible a κ M') :
    (statLaw (coef a κ M) v = statLaw (coef a κ M') v ↔ ∀ m, kern M m = kern M' m) ∧
      (statLaw (coef a κ M) v = statLaw (coef a κ M') v ↔ M = M') := by
  have key : statLaw (coef a κ M) v = statLaw (coef a κ M') v ↔ ∀ m, kern M m = kern M' m := by
    rw [← coef_eq_iff h.κ_pos.ne']
    refine ⟨fun hl => ?_, fun hl => by rw [hl]⟩
    exact coef_of_statLaw hv (s := max (budget a κ M) (budget a κ M'))
      (fun N => (coef_l1 h N).trans (le_max_left _ _)) (fun N => (coef_l1 h' N).trans (le_max_right _ _))
      (max_lt h.stable h'.stable) hl
  exact ⟨key, key.trans kern_injective⟩

/-! ### Prices from rest -/

/-- Prices from rest: `x_t = Σ_{i ≤ t} h_i ε_{t-i}`. -/
noncomputable def restPrice (c : ℕ → ℝ) (ω : ℤ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (t + 1), resp c i * ω ((t - i : ℕ) : ℤ)

/-- `restPrice` solves `x_t = Σ_{j < t} c_j x_{t-1-j} + ε_t` with no past. -/
theorem restPrice_recursion (c : ℕ → ℝ) (ω : ℤ → ℝ) (t : ℕ) :
    restPrice c ω t = ∑ j ∈ range t, c j * restPrice c ω (t - 1 - j) + ω t := by
  have hconv : ∀ f g : ℕ → ℝ, ∀ N, ∑ m ∈ range N, f m * conv g (fun i => ω i) (N - 1 - m) =
      ∑ n ∈ range N, conv f g n * ω ((N - 1 - n : ℕ) : ℤ) := by
    intro f g N
    have := sum_range_diag_flip N fun m k => f m * g k * ω ((N - 1 - (m + k) : ℕ) : ℤ)
    have e1 : ∑ n ∈ range N, conv f g n * ω ((N - 1 - n : ℕ) : ℤ) =
        ∑ m ∈ range N, ∑ k ∈ range (m + 1), f k * g (m - k) * ω ((N - 1 - (k + (m - k)) : ℕ) : ℤ) := by
      refine sum_congr rfl fun n _ => ?_
      unfold conv; rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      rw [show k + (n - k) = n by have := mem_range.1 hk; omega]
    rw [e1, this]
    refine sum_congr rfl fun m hm => ?_
    unfold conv; rw [mul_sum, show N - 1 - m + 1 = N - m by have := mem_range.1 hm; omega]
    exact sum_congr rfl fun k _ => by rw [show N - 1 - m - k = N - 1 - (m + k) by omega]; ring
  have hr : ∀ t, restPrice c ω t = conv (resp c) (fun i => ω i) t := fun _ => rfl
  simp only [hr]
  rw [hconv c (resp c) t]
  unfold conv; rw [sum_range_succ']
  simp only [resp_zero, one_mul, Nat.sub_zero, resp_succ]
  congr 1
  exact sum_congr rfl fun n _ => by rw [show t - (n + 1) = t - 1 - n by omega]

noncomputable def restLaw (c : ℕ → ℝ) (v : ℝ≥0) : Measure (ℕ → ℝ) := (news v).map (restPrice c)

/-- **Main Theorem `n:ident`, prices from rest.** No stability is needed. -/
theorem ident_rest {a κ : ℝ} (hκ : κ ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (M M' : ℝ →₀ ℝ) :
    (restLaw (coef a κ M) v = restLaw (coef a κ M') v ↔ ∀ m, kern M m = kern M' m) ∧
      (restLaw (coef a κ M) v = restLaw (coef a κ M') v ↔ M = M') := by
  have key : restLaw (coef a κ M) v = restLaw (coef a κ M') v ↔ ∀ m, kern M m = kern M' m := by
    rw [← coef_eq_iff hκ]
    refine ⟨fun hl => ?_, fun hl => by rw [hl]⟩
    have hm : ∀ c, Measurable (restPrice c) := fun c => measurable_pi_iff.2 fun t =>
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).const_mul _
    have hcov : ∀ c t, ∫ x, x 0 * x t ∂(restLaw c v) = v * resp c t := by
      intro c t
      have i1 : ∫ x, x 0 * x t ∂(restLaw c v) = ∫ ω, restPrice c ω 0 * restPrice c ω t ∂(news v) :=
        integral_map (hm c).aemeasurable
          ((measurable_pi_apply 0).mul (measurable_pi_apply t)).aestronglyMeasurable
      rw [i1]
      have e : ∀ ω, restPrice c ω 0 * restPrice c ω t =
          ∑ i ∈ range (t + 1), resp c i * (ω 0 * ω ((t - i : ℕ) : ℤ)) := fun ω => by
        simp only [restPrice, zero_add, range_one, sum_singleton, resp_zero, one_mul, Nat.sub_zero, Nat.cast_zero,
          mul_sum]
        exact sum_congr rfl fun i _ => by ring
      simp only [e]
      have hi : ∀ i ∈ range (t + 1), Integrable (fun ω : ℤ → ℝ => resp c i * (ω 0 * ω ((t - i : ℕ) : ℤ))) (news v) :=
        fun i _ => ((news_L2 v 0).integrable_mul (news_L2 v ((t - i : ℕ) : ℤ))).const_mul _
      rw [integral_finsetSum _ hi]
      simp only [integral_const_mul, news_cov]
      rw [sum_eq_single t]
      · simp; ring
      · intro i hi hne
        have : (0 : ℤ) ≠ ((t - i : ℕ) : ℤ) := by have := mem_range.1 hi; omega
        simp [this]
      · simp
    have hresp : resp (coef a κ M) = resp (coef a κ M') := funext fun t => by
      have := (hcov (coef a κ M) t).symm.trans (hl ▸ hcov (coef a κ M') t)
      exact mul_left_cancel₀ (by exact_mod_cast hv) this
    exact coef_unique fun n => by rw [hresp]; exact conv_pef_resp _ n
  exact ⟨key, key.trans kern_injective⟩

/-! ### Perturbations that preserve moments -/

/-- Kernel taps of a general finite measure on rates. -/
noncomputable def tap (μ : Measure ℝ) (m : ℕ) : ℝ := ∫ r, r ^ m ∂μ

/-- Taylor remainder: `|r^m - Σ_{j<n} C(m,j) c^{m-j} (r-c)^j| ≤ C(m,n) (c+Δ)^{m-n} Δ^n` on `[c-Δ, c+Δ]`, `c ≥ 0`. -/
lemma pow_remainder {c Δ r : ℝ} (hc : 0 ≤ c) (hr : |r - c| ≤ Δ) (m n : ℕ) :
    |r ^ m - ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j| ≤
      (m.choose n : ℝ) * (c + Δ) ^ (m - n) * Δ ^ n := by
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans hr
  induction n generalizing m with
  | zero =>
    simp only [range_zero, sum_empty, sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
      mul_one, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
    calc |r| = |c + (r - c)| := by ring_nf
      _ ≤ |c| + |r - c| := abs_add_le _ _
      _ ≤ c + Δ := by rw [abs_of_nonneg hc]; linarith
  | succ n ihn =>
    induction m with
    | zero =>
      rw [sum_range_succ', sum_eq_zero fun j _ => by simp]; simp
    | succ m ihm =>
      -- `P_{m+1,n+1} = c P_{m,n+1} + (r - c) P_{m,n}`
      have hrec : ∑ j ∈ range (n + 1), ((m + 1).choose j : ℝ) * c ^ (m + 1 - j) * (r - c) ^ j =
          c * ∑ j ∈ range (n + 1), (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j +
          (r - c) * ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j := by
        rw [sum_range_succ', sum_range_succ' (fun j => (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j), mul_add,
          mul_sum, mul_sum, add_right_comm, ← sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
          rcases Nat.lt_or_ge j m with hj | hj
          · rw [show m - j = m - (j + 1) + 1 by omega]; push_cast; ring
          · rw [Nat.choose_eq_zero_of_lt (show m < j + 1 by omega)]; push_cast; ring
        · simp; ring
      rw [hrec, show r ^ (m + 1) - (c * ∑ j ∈ range (n + 1), (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j +
          (r - c) * ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j) =
          c * (r ^ m - ∑ j ∈ range (n + 1), (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j) +
          (r - c) * (r ^ m - ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j) by ring]
      have hcd : 0 ≤ c + Δ := by linarith
      calc _ ≤ |c| * |r ^ m - ∑ j ∈ range (n + 1), (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j| +
            |r - c| * |r ^ m - ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (c + Δ) * ((m.choose (n + 1) : ℝ) * (c + Δ) ^ (m - (n + 1)) * Δ ^ (n + 1)) +
            Δ * ((m.choose n : ℝ) * (c + Δ) ^ (m - n) * Δ ^ n) := by
          gcongr
          · rw [abs_of_nonneg hc]; linarith
          · exact ihn m
        _ = _ := by
          rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
          rcases Nat.lt_or_ge n m with hn | hn
          · rw [show m - n = m - (n + 1) + 1 by omega]; push_cast; ring
          · rw [Nat.choose_eq_zero_of_lt (show m < n + 1 by omega)]; push_cast; ring

section Perturb

variable {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {c Δ : ℝ}

lemma integrable_poly (hμ : ∀ᵐ r ∂μ, |r - c| ≤ Δ) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := c - Δ) (b := c + Δ)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hμ] with r hr
  have := abs_le.1 hr
  exact hC r ⟨by linarith, by linarith⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure μ'] in
/-- Taps below the matched order do not move. -/
theorem perturbation_low {K m : ℕ} (hmom : ∀ j ≤ 2 * K - 2, ∫ r, r ^ j ∂μ = ∫ r, r ^ j ∂μ') (hm : m ≤ 2 * K - 2) :
    tap μ m = tap μ' m := hmom m hm

/-- **Later taps move only at order `Δ^n`**, `n = 2K - 1`, with an explicit constant. -/
theorem perturbation_high (hc : 0 ≤ c) (hμ : ∀ᵐ r ∂μ, |r - c| ≤ Δ) (hμ' : ∀ᵐ r ∂μ', |r - c| ≤ Δ) {n : ℕ}
    (hmom : ∀ j < n, ∫ r, r ^ j ∂μ = ∫ r, r ^ j ∂μ') (m : ℕ) :
    |tap μ m - tap μ' m| ≤ (μ.real Set.univ + μ'.real Set.univ) * ((m.choose n : ℝ) * (c + Δ) ^ (m - n)) * Δ ^ n := by
  let P : Polynomial ℝ := ∑ j ∈ range n, Polynomial.C ((m.choose j : ℝ) * c ^ (m - j)) *
    (Polynomial.X - Polynomial.C c) ^ j
  have hPe : ∀ r, P.eval r = ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (r - c) ^ j := fun r => by
    simp [P, Polynomial.eval_finsetSum]
  have hdeg : ∀ j ∈ P.support, j < n := by
    intro j hj
    by_contra hcon
    refine (Polynomial.mem_support_iff.1 hj) ?_
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have := mem_range.1 hi; omega
  have hPint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ r ∂ν, |r - c| ≤ Δ) →
      ∫ r, P.eval r ∂ν = ∑ j ∈ P.support, P.coeff j * ∫ r, r ^ j ∂ν := by
    intro ν _ hν
    simp only [Polynomial.eval_eq_sum, Polynomial.sum]
    rw [integral_finsetSum _ fun j _ => (integrable_poly (f := fun r => r ^ j) hν (by fun_prop)).const_mul _]
    simp only [integral_const_mul]
  have hP : ∫ r, P.eval r ∂μ = ∫ r, P.eval r ∂μ' := by
    rw [hPint μ hμ, hPint μ' hμ']; exact sum_congr rfl fun j hj => by rw [hmom j (hdeg j hj)]
  set B := (m.choose n : ℝ) * (c + Δ) ^ (m - n) * Δ ^ n with hB
  have hbd : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ r ∂ν, |r - c| ≤ Δ) →
      |tap ν m - ∫ r, P.eval r ∂ν| ≤ B * ν.real Set.univ := by
    intro ν _ hν
    unfold tap
    rw [← integral_sub (integrable_poly (μ := ν) (f := fun r => r ^ m) hν (by fun_prop))
      (integrable_poly (μ := ν) (f := fun r => P.eval r) hν P.continuous), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (μ := ν) (C := B) ?_
    filter_upwards [hν] with r hr
    rw [Real.norm_eq_abs, hPe]; exact pow_remainder hc hr m n
  have h1 := abs_le.1 (hbd μ hμ)
  have h2 := abs_le.1 (hbd μ' hμ')
  rw [abs_le]; constructor <;> nlinarith

/-- `C(m, n) ρ^{m-n} ≤ 1/(1-ρ)^{n+1}`. -/
lemma choose_mul_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (m n : ℕ) :
    (m.choose n : ℝ) * ρ ^ (m - n) ≤ 1 / (1 - ρ) ^ (n + 1) := by
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one n (r := ρ) (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  rcases Nat.lt_or_ge m n with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm]; simp only [Nat.cast_zero, zero_mul]
    have : 0 < 1 - ρ := by linarith
    positivity
  · have := le_hasSum hs (m - n) fun j _ => by positivity
    simpa [Nat.sub_add_cancel hm] using this

/-- **The last sentence of Main Theorem `n:ident`.** Two finite measures on `[r_c - Δ, r_c + Δ]` that agree on the
moments of order `≤ 2K - 2` have identical taps `m ≤ 2K - 2`, and every tap moves by at most
`(total mass)/(1 - r_c - Δ)^{2K} * Δ^{2K-1}`, uniformly in the lag `m`. -/
theorem perturbation_order (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) (h1 : c + Δ < 1) (hμ : ∀ᵐ r ∂μ, |r - c| ≤ Δ)
    (hμ' : ∀ᵐ r ∂μ', |r - c| ≤ Δ) {K : ℕ} (hK : 1 ≤ K) (hmom : ∀ j ≤ 2 * K - 2, ∫ r, r ^ j ∂μ = ∫ r, r ^ j ∂μ') :
    (∀ m ≤ 2 * K - 2, tap μ m = tap μ' m) ∧
      ∀ m, |tap μ m - tap μ' m| ≤
        (μ.real Set.univ + μ'.real Set.univ) / (1 - (c + Δ)) ^ (2 * K) * Δ ^ (2 * K - 1) := by
  refine ⟨fun m hm => perturbation_low hmom hm, fun m => ?_⟩
  refine (perturbation_high hc hμ hμ' (n := 2 * K - 1) (fun j hj => hmom j (by omega)) m).trans ?_
  have := choose_mul_pow_le (by linarith : 0 ≤ c + Δ) h1 m (2 * K - 1)
  rw [show 2 * K - 1 + 1 = 2 * K by omega] at this
  rw [div_eq_mul_one_div]
  gcongr

end Perturb

end V77Price
