import Mathlib
import Proofs.Formal.V77_CostSeparation

/-!
# Main Theorem `n:passiveupper` (One passive pricing-error record attains the aggregate rate)

`passive_rate` is the printed theorem, with the rate `O_P((log T) T^{-1/2})` written out: for every `ε` there are `C` and
`T₀`, uniform over the class, such that the estimate misses `S(θM)` by more than `C (log T)/√T` with probability at most
`ε`. The estimator is least squares of `x_t` on `L` own lags, `L` of order `log T` computed from the known `r̄`; the
budget estimate is the sum of the fitted lag coefficients (`budgetHat`), and `S(θM) = (1 - θ) a + θ S(M)`
(`budget_smul`). `budgetHat_error` is the finite-sample bound behind it.

No concentration theorem is assumed. The step missing before was the size of the sampling error of a time average of
products of a dependent record. `quad_avg` proves it by second moments: products of i.i.d. Gaussian news at fixed lags
are uncorrelated across dates (`Zc_orth`), and the record is an absolutely summable filter of the news.
Gram-matrix lower bound: `gram_lower`. The deterministic least-squares step: `solve_error`.

Differences from print. The record is the vector of `T` consecutive stationary pricing errors under i.i.d. `N(0, v)` news
with an infinite past; the regression uses only the dates whose `L` lags lie inside the record. The estimator does not
subtract the known `a` from the first lag (it uses `a` only in `S(θM)`), and uses neither `κ` nor `v`. The constants
depend on `(r̄, W̄, κ, 𝔪)` and `ε` only, as printed. `0 < r̄` is no restriction: a class with `r̄ = 0` lies in a larger one.
Total weight is `Σ_r M(r)`.
-/

namespace V77Passive

open Finset MeasureTheory ProbabilityTheory V77Price V77Cost
open scoped NNReal ENNReal

/-! ### Part 1. Products of news: moments up to order four -/

lemma news_L4 (v : ℝ≥0) (i : ℤ) : MemLp (fun ω : ℤ → ℝ => ω i) 4 (news v) := by
  have : MemLp id 4 ((news v).map fun ω => ω i) := by rw [news_eval]; exact memLp_id_gaussianReal' 4 (by simp)
  exact this.comp_of_map (measurable_pi_apply i).aemeasurable

/-- Centered product of two news terms. -/
noncomputable def Zc (v : ℝ≥0) (a b : ℤ) (ω : ℤ → ℝ) : ℝ := ω a * ω b - if a = b then (v : ℝ) else 0

lemma Zc_L2 (v : ℝ≥0) (a b : ℤ) : MemLp (Zc v a b) 2 (news v) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  have h : MemLp (fun ω : ℤ → ℝ => ω a * ω b) 2 (news v) := (news_L4 v a).fun_mul (news_L4 v b)
  exact h.sub (memLp_const _)

lemma news_unique (v : ℝ≥0) {a b c d : ℤ} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    ∫ ω, ω a * (ω b * ω c * ω d) ∂(news v) = 0 := by
  have hdis : Disjoint ({a} : Finset ℤ) {b, c, d} := by simp [hb, hc, hd]
  have h := (news_indep v).indepFun_finset {a} {b, c, d} hdis fun i => measurable_pi_apply i
  let φ : (({a} : Finset ℤ) → ℝ) → ℝ := fun x => x ⟨a, by simp⟩
  let ψ : (({b, c, d} : Finset ℤ) → ℝ) → ℝ := fun x => x ⟨b, by simp⟩ * x ⟨c, by simp⟩ * x ⟨d, by simp⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := by simp only [ψ]; fun_prop
  have h2 : IndepFun (fun ω : ℤ → ℝ => ω a) (fun ω => ω b * ω c * ω d) (news v) := h.comp hφ hψ
  have := h2.integral_mul_eq_mul_integral (measurable_pi_apply a).aestronglyMeasurable
    (((measurable_pi_apply b).mul (measurable_pi_apply c)).mul (measurable_pi_apply d)).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, news_mean, zero_mul]

lemma Zc_diag_mean (v : ℝ≥0) (a : ℤ) : ∫ ω : ℤ → ℝ, (ω a * ω a - v) ∂(news v) = 0 := by
  have h : Integrable (fun ω : ℤ → ℝ => ω a * ω a) (news v) := (news_L2 v a).integrable_mul (news_L2 v a)
  rw [integral_sub h (integrable_const _), news_sq]; simp

/-- Orthogonality over dates. -/
lemma Zc_orth (v : ℝ≥0) (k l : ℤ) {t t' : ℤ} (h : t ≠ t') :
    ∫ ω, Zc v (t - k) (t - l) ω * Zc v (t' - k) (t' - l) ω ∂(news v) = 0 := by
  unfold Zc
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true]
    have h0 : t - k ≠ t' - k := by omega
    have hf : Measurable fun x : ℝ => x * x - v := by fun_prop
    have h2 := ((news_indep v).indepFun h0).comp hf hf
    have := h2.integral_mul_eq_mul_integral (hf.comp (measurable_pi_apply _)).aestronglyMeasurable
      (hf.comp (measurable_pi_apply _)).aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp] at this
    rw [this, Zc_diag_mean, zero_mul]
  · simp only [show ¬ t - k = t - l by omega, show ¬ t' - k = t' - l by omega, ite_false, sub_zero]
    by_cases hd : t - k = t' - l
    · have := news_unique v (a := t - l) (b := t - k) (c := t' - k) (d := t' - l) (by omega) (by omega) (by omega)
      rw [← this]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
    · have := news_unique v (a := t - k) (b := t - l) (c := t' - k) (d := t' - l) (by omega) (by omega) hd
      rw [← this]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)

/-- Absolute constant: one plus the variance of the square of a standard normal. -/
noncomputable def K0 : ℝ := 1 + ∫ x, (x * x - 1) ^ 2 ∂(gaussianReal 0 1)

lemma K0_pos : 0 < K0 := by
  have : 0 ≤ ∫ x, (x * x - 1) ^ 2 ∂(gaussianReal 0 1) := integral_nonneg fun _ => sq_nonneg _
  unfold K0; linarith

lemma Zc_sq (v : ℝ≥0) (a b : ℤ) : ∫ ω, Zc v a b ω * Zc v a b ω ∂(news v) ≤ K0 * v ^ 2 := by
  have h4 : 0 ≤ ∫ x, (x * x - 1) ^ 2 ∂(gaussianReal 0 1) := integral_nonneg fun _ => sq_nonneg _
  unfold Zc
  by_cases h : a = b
  · subst h
    simp only [ite_true]
    have h1 := integral_map (μ := news v) (φ := fun ω => ω a) (measurable_pi_apply a).aemeasurable
      (f := fun x : ℝ => (x * x - v) * (x * x - v)) (by fun_prop)
    have hs : gaussianReal 0 v = (gaussianReal 0 1).map fun x => √(v : ℝ) * x := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp
    rw [← h1, news_eval, hs, integral_map (by fun_prop) (by fun_prop)]
    have e : ∀ x : ℝ, (√(v : ℝ) * x * (√(v : ℝ) * x) - v) * (√(v : ℝ) * x * (√(v : ℝ) * x) - v) =
        (v : ℝ) ^ 2 * (x * x - 1) ^ 2 := fun x => by
      have : √(v : ℝ) * x * (√(v : ℝ) * x) = v * (x * x) := by
        rw [show √(v : ℝ) * x * (√(v : ℝ) * x) = (√(v : ℝ) * √(v : ℝ)) * (x * x) by ring,
          Real.mul_self_sqrt (NNReal.coe_nonneg v)]
      rw [this]; ring
    simp only [e]
    rw [integral_const_mul]; unfold K0
    nlinarith [sq_nonneg (v : ℝ)]
  · simp only [h, ite_false, sub_zero]
    have hf : Measurable fun x : ℝ => x * x := by fun_prop
    have := (((news_indep v).indepFun h).comp hf hf).integral_mul_eq_mul_integral
      (hf.comp (measurable_pi_apply _)).aestronglyMeasurable (hf.comp (measurable_pi_apply _)).aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp] at this
    rw [news_sq, news_sq] at this
    have e : ∫ ω : ℤ → ℝ, ω a * ω b * (ω a * ω b) ∂(news v) = v * v := by
      rw [← this]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
    rw [e]; unfold K0; nlinarith [sq_nonneg (v : ℝ)]

/-- Sum over `n` dates of centered products at fixed lags. -/
noncomputable def Zs (v : ℝ≥0) (n : ℕ) (t₀ k l : ℤ) (ω : ℤ → ℝ) : ℝ := ∑ τ ∈ range n, Zc v (t₀ + τ - k) (t₀ + τ - l) ω

lemma Zs_sq (v : ℝ≥0) (n : ℕ) (t₀ k l : ℤ) : Integrable (fun ω => Zs v n t₀ k l ω ^ 2) (news v) ∧
    ∫ ω, Zs v n t₀ k l ω ^ 2 ∂(news v) ≤ n * (K0 * v ^ 2) := by
  have hi : ∀ τ τ' : ℕ, Integrable (fun ω => Zc v (t₀ + τ - k) (t₀ + τ - l) ω * Zc v (t₀ + τ' - k) (t₀ + τ' - l) ω)
      (news v) := fun τ τ' => (Zc_L2 v _ _).integrable_mul (Zc_L2 v _ _)
  have e : ∀ ω, Zs v n t₀ k l ω ^ 2 = ∑ τ ∈ range n, ∑ τ' ∈ range n,
      Zc v (t₀ + τ - k) (t₀ + τ - l) ω * Zc v (t₀ + τ' - k) (t₀ + τ' - l) ω := fun ω => by
    unfold Zs; rw [sq, sum_mul_sum]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun τ' _ => hi τ τ', ?_⟩
  rw [integral_finsetSum _ fun τ _ => integrable_finsetSum _ fun τ' _ => hi τ τ']
  calc _ ≤ ∑ τ ∈ range n, K0 * (v : ℝ) ^ 2 := sum_le_sum fun τ hτ => by
        rw [integral_finsetSum _ fun τ' _ => hi τ τ', sum_eq_single τ (fun τ' _ hne => ?_) (fun h => absurd hτ h)]
        · exact Zc_sq v _ _
        · exact Zc_orth v k l (by intro h; exact hne (by omega))
    _ = _ := by simp

/-! ### Part 2. Averages of products of two filters -/

lemma prod_summable {u u' : ℕ → ℝ} (hu : Summable fun j => |u j|) (hu' : Summable fun j => |u' j|) :
    Summable fun p : ℕ × ℕ => |u p.1 * u' p.2| := by
  simp only [abs_mul]; exact Summable.mul_of_nonneg hu hu' (fun _ => abs_nonneg _) fun _ => abs_nonneg _

lemma prod_tsum_le {u u' : ℕ → ℝ} {A B : ℝ} (hA : ∀ N, ∑ j ∈ range N, |u j| ≤ A) (hB : ∀ N, ∑ j ∈ range N, |u' j| ≤ B) :
    ∑' p : ℕ × ℕ, |u p.1 * u' p.2| ≤ A * B := by
  have hu := summable_of_l1 hA
  have hu' := summable_of_l1 hB
  have h := hu.tsum_mul_tsum hu' (by simpa only [abs_mul] using prod_summable hu hu')
  simp only [abs_mul]
  rw [← h]
  exact mul_le_mul (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hA)
    (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hB) (tsum_nonneg fun _ => abs_nonneg _) (l1_nonneg hA)

lemma diag_hasSum {u u' : ℕ → ℝ} (hu : Summable fun j => |u j|) (hu' : Summable fun j => |u' j|) (v : ℝ) (t : ℤ) :
    HasSum (fun p : ℕ × ℕ => u p.1 * u' p.2 * if t - p.1 = t - p.2 then v else 0) (v * ∑' n, u n * u' n) := by
  have hinj : Function.Injective fun n : ℕ => (n, n) := fun a b h => (Prod.mk.inj h).1
  have hs : Summable fun n => u n * u' n := by
    have := (prod_summable hu hu').comp_injective hinj
    exact this.of_abs
  rw [← hinj.hasSum_iff]
  · have := hs.hasSum.mul_left v
    refine this.congr_fun fun n => ?_
    simp [Function.comp]; ring
  · intro p hp
    have : ¬ (t - (p.1 : ℤ) = t - p.2) := fun h => hp ⟨p.1, Prod.ext rfl (by simp only; omega)⟩
    simp [this]

/-- **Concentration of a time average of a product of two filters**, in mean square. -/
theorem quad_avg (v : ℝ≥0) {u u' : ℕ → ℝ} {A B : ℝ} (hA : ∀ N, ∑ j ∈ range N, |u j| ≤ A)
    (hB : ∀ N, ∑ j ∈ range N, |u' j| ≤ B) (n : ℕ) (t₀ : ℤ) :
    ∫⁻ ω, ENNReal.ofReal ((∑ τ ∈ range n, lin u ω (t₀ + τ) * lin u' ω (t₀ + τ) - n * (v * ∑' k, u k * u' k)) ^ 2)
      ∂(news v) ≤ ENNReal.ofReal ((A * B) ^ 2 * (n * (K0 * v ^ 2))) := by
  have hu := summable_of_l1 hA
  have hu' := summable_of_l1 hB
  have hAB : 0 ≤ A * B := mul_nonneg (l1_nonneg hA) (l1_nonneg hB)
  have hps := prod_summable hu hu'
  have hpt := prod_tsum_le hA hB
  have hK := K0_pos
  let a : ℕ × ℕ → ℝ := fun p => u p.1 * u' p.2
  let S : ℕ × ℕ → (ℤ → ℝ) → ℝ := fun p ω => Zs v n t₀ p.1 p.2 ω
  have hsum : ∀ᵐ ω ∂(news v), HasSum (fun p => a p * S p ω)
      (∑ τ ∈ range n, lin u ω (t₀ + τ) * lin u' ω (t₀ + τ) - n * (v * ∑' k, u k * u' k)) := by
    have h1 : ∀ᵐ ω ∂(news v), ∀ τ : ℕ, (Summable fun k : ℕ => |u k * ω (t₀ + τ - k)|) ∧
        Summable fun k : ℕ => |u' k * ω (t₀ + τ - k)| :=
      ae_all_iff.2 fun τ => (lin_summable v hu _).and (lin_summable v hu' _)
    filter_upwards [h1] with ω hω
    have h2 : ∀ τ ∈ range n, HasSum (fun p : ℕ × ℕ => a p * Zc v (t₀ + τ - p.1) (t₀ + τ - p.2) ω)
        (lin u ω (t₀ + τ) * lin u' ω (t₀ + τ) - v * ∑' k, u k * u' k) := fun τ _ => by
      obtain ⟨g1, g2⟩ := hω τ
      have h3 := g1.of_abs.hasSum.mul g2.of_abs.hasSum (prod_summable g1 g2).of_abs
      refine (h3.sub (diag_hasSum hu hu' v (t₀ + τ))).congr_fun fun p => ?_
      simp only [a, Zc]; ring
    have h4 := hasSum_sum h2
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h4
    refine h4.congr_fun fun p => ?_
    simp only [S, Zs, mul_sum]
  have hmeas : ∀ p, Measurable (S p) := fun p => by
    simp only [S]; unfold Zs Zc
    fun_prop
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (A * B) * ∑' p, ENNReal.ofReal |a p| * ENNReal.ofReal (S p ω ^ 2) ∂(news v) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsum] with ω hω
        have hlim := (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).tendsto _ |>.comp hω)
        refine le_of_tendsto hlim (Filter.Eventually.of_forall fun F => ?_)
        simp only [Function.comp]
        have c1 : (∑ p ∈ F, a p * S p ω) ^ 2 ≤ (∑ p ∈ F, |a p|) * ∑ p ∈ F, |a p| * S p ω ^ 2 :=
          sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun _ _ => abs_nonneg _)
            (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun p _ => le_of_eq (by
              rw [← mul_assoc, abs_mul_abs_self]; ring)
        have c2 : ∑ p ∈ F, |a p| ≤ A * B := (hps.sum_le_tsum F fun _ _ => abs_nonneg _).trans hpt
        have c3 : 0 ≤ ∑ p ∈ F, |a p| * S p ω ^ 2 := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
        calc ENNReal.ofReal ((∑ p ∈ F, a p * S p ω) ^ 2) ≤ ENNReal.ofReal (A * B * ∑ p ∈ F, |a p| * S p ω ^ 2) :=
              ENNReal.ofReal_le_ofReal (c1.trans (mul_le_mul_of_nonneg_right c2 c3))
          _ = ENNReal.ofReal (A * B) * ∑ p ∈ F, ENNReal.ofReal |a p| * ENNReal.ofReal (S p ω ^ 2) := by
              rw [ENNReal.ofReal_mul hAB, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
                mul_nonneg (abs_nonneg _) (sq_nonneg _)]
              congr 1; exact sum_congr rfl fun p _ => ENNReal.ofReal_mul (abs_nonneg _)
          _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum F
    _ = ENNReal.ofReal (A * B) * ∑' p, ENNReal.ofReal |a p| * ∫⁻ ω, ENNReal.ofReal (S p ω ^ 2) ∂(news v) := by
        have m1 : ∀ p, Measurable fun ω => ENNReal.ofReal (S p ω ^ 2) := fun p => ((hmeas p).pow_const 2).ennreal_ofReal
        rw [lintegral_const_mul _ (Measurable.tsum fun p => (m1 p).const_mul _),
          lintegral_tsum fun p => ((m1 p).const_mul _).aemeasurable]
        simp only [lintegral_const_mul _ (m1 _)]
    _ ≤ ENNReal.ofReal (A * B) * ∑' p, ENNReal.ofReal |a p| * ENNReal.ofReal (n * (K0 * v ^ 2)) := by
        gcongr with p
        obtain ⟨i1, i2⟩ := Zs_sq v n t₀ p.1 p.2
        rw [← ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal i2
    _ ≤ ENNReal.ofReal (A * B) * (ENNReal.ofReal (A * B) * ENNReal.ofReal (n * (K0 * v ^ 2))) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hps]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hAB, ← ENNReal.ofReal_mul hAB]; congr 1; ring

/-! ### Part 3. The population covariance matrix is bounded below -/

lemma young {f g : ℕ → ℝ} {A : ℝ} (hA : ∀ N, ∑ j ∈ range N, |f j| ≤ A) (N : ℕ) :
    ∑ n ∈ range N, conv f g n ^ 2 ≤ A ^ 2 * ∑ n ∈ range N, g n ^ 2 := by
  have hA0 := l1_nonneg hA
  have h1 : ∀ n, conv f g n ^ 2 ≤ A * conv (fun j => |f j|) (fun j => g j ^ 2) n := fun n => by
    unfold conv
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n + 1)) (f := fun k => |f k|)
      (g := fun k => |f k| * g (n - k) ^ 2) (fun _ _ => abs_nonneg _)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun k _ => le_of_eq ?_).trans ?_
    · rw [← mul_assoc, abs_mul_abs_self]; ring
    · exact mul_le_mul_of_nonneg_right (hA _) (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have h2 := conv_abs_le (fun j => |f j|) (fun j => g j ^ 2) N
  have ha : ∀ j, |g j ^ 2| = g j ^ 2 := fun j => abs_of_nonneg (sq_nonneg _)
  simp only [abs_abs, ha] at h2
  calc _ ≤ ∑ n ∈ range N, A * conv (fun j => |f j|) (fun j => g j ^ 2) n := sum_le_sum fun n _ => h1 n
    _ = A * ∑ n ∈ range N, conv (fun j => |f j|) (fun j => g j ^ 2) n := (mul_sum _ _ _).symm
    _ ≤ A * (A * ∑ n ∈ range N, g n ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun n _ => le_abs_self _).trans (h2.trans ?_)) hA0
        exact mul_le_mul_of_nonneg_right (hA N) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

/-- `b` placed at lags `1, …, L`. -/
def place (L : ℕ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if i < L then b i else 0

lemma place_conv (L : ℕ) (b h : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range L, b i * delay (i + 1) h n = conv (place L b) h n := by
  unfold conv
  rw [sum_range_succ']
  simp only [place, zero_mul, add_zero, ite_mul]
  have e : ∀ i, b i * delay (i + 1) h n = if i < n then b i * h (n - (i + 1)) else 0 := fun i => by
    unfold delay
    by_cases hi : i < n
    · rw [ite_eq_right (by omega), ite_eq_left hi]
    · rw [ite_eq_left (by omega), ite_eq_right hi, mul_zero]
  simp only [e]
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; simp only [mem_filter, mem_range]; tauto

lemma pef_conv_conv (c β : ℕ → ℝ) : conv (pef c) (conv β (resp c)) = β := by
  funext n
  rw [conv_eq_coeff, mk_conv, mul_left_comm, mk_pef_resp, mul_one, PowerSeries.coeff_mk]

section Pop

variable {c : ℕ → ℝ} {s H : ℝ}

/-- `Σ_{i<L} b_i² ≤ (1 + s)² Σ_n (Σ_i b_i h_{n-1-i})²`. -/
lemma gram_lower (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s) (hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H) (L : ℕ) (b : ℕ → ℝ) :
    ∑ i ∈ range L, b i ^ 2 ≤ (1 + s) ^ 2 * ∑ i ∈ range L, ∑ j ∈ range L, b i * b j *
      ∑' n, delay (i + 1) (resp c) n * delay (j + 1) (resp c) n := by
  set β := place L b
  let q : ℕ → ℝ := conv β (resp c)
  have hds : ∀ i, Summable fun n => |delay (i + 1) (resp c) n| := fun i => summable_of_l1 (delay_l1 hh _)
  have hinj : Function.Injective fun n : ℕ => (n, n) := fun a b h => (Prod.mk.inj h).1
  have hss : ∀ i j, Summable fun n => delay (i + 1) (resp c) n * delay (j + 1) (resp c) n := fun i j =>
    ((prod_summable (hds i) (hds j)).comp_injective hinj).of_abs
  have hq2 : ∀ n, q n ^ 2 = ∑ i ∈ range L, ∑ j ∈ range L, b i * b j *
      (delay (i + 1) (resp c) n * delay (j + 1) (resp c) n) := fun n => by
    simp only [q, β]; rw [← place_conv, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hHS : HasSum (fun n => q n ^ 2) (∑ i ∈ range L, ∑ j ∈ range L, b i * b j *
      ∑' n, delay (i + 1) (resp c) n * delay (j + 1) (resp c) n) := by
    simp only [hq2]
    exact hasSum_sum fun i _ => hasSum_sum fun j _ => (hss i j).hasSum.mul_left _
  have h1 : ∑ i ∈ range L, b i ^ 2 = ∑ n ∈ range (L + 1), β n ^ 2 := by
    rw [sum_range_succ']
    simp only [β, place, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  have h2 := young (g := q) (pef_l1 hc) (L + 1)
  simp only [q, pef_conv_conv] at h2
  rw [h1]
  exact h2.trans (mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ => sq_nonneg _) hHS) (sq_nonneg _))

/-- Response of the prediction error that uses only `L` lags. -/
noncomputable def errW (c : ℕ → ℝ) (L n : ℕ) : ℝ := resp c n - ∑ i ∈ range L, c i * delay (i + 1) (resp c) n

lemma errW_zero (L : ℕ) : errW c L 0 = 1 := by simp [errW, resp_zero, delay]

lemma errW_succ (L m : ℕ) : errW c L (m + 1) = conv (fun j => if j < L then 0 else c j) (resp c) m := by
  unfold errW
  rw [place_conv, resp_succ]; unfold conv
  rw [sum_range_succ' (fun k => place L c k * resp c (m + 1 - k))]
  simp only [place, zero_mul, add_zero, Nat.add_sub_add_right]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

lemma errW_tail {ϱ : ℝ} {L : ℕ} (hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H)
    (hϱ : ∀ N, ∑ j ∈ range N, |if j < L then 0 else c j| ≤ ϱ) (N : ℕ) :
    ∑ m ∈ range N, |errW c L (m + 1)| ≤ ϱ * H := by
  simp only [errW_succ]
  exact (conv_abs_le _ _ N).trans (mul_le_mul (hϱ N) (hh N) (sum_nonneg fun _ _ => abs_nonneg _) (l1_nonneg hϱ))

lemma errW_l1 (hs : s ≤ 1) (hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H) (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s) (L N : ℕ) :
    ∑ m ∈ range N, |errW c L m| ≤ 2 * H := by
  have h1 : 1 ≤ H := by simpa [resp_zero] using hh 1
  have h2 : ∀ N, ∑ j ∈ range N, |if j < L then 0 else c j| ≤ s := fun N =>
    (sum_le_sum fun j _ => by split_ifs <;> simp).trans (hc N)
  cases N with
  | zero => simp; linarith
  | succ N =>
    rw [sum_range_succ', errW_zero, abs_one]
    have := errW_tail hh h2 N
    nlinarith

/-- Covariance of a regressor and the prediction error: only the omitted lags matter. -/
lemma errW_inner {ϱ : ℝ} {L : ℕ} (hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H)
    (hϱ : ∀ N, ∑ j ∈ range N, |if j < L then 0 else c j| ≤ ϱ) (i : ℕ) :
    |∑' n, delay (i + 1) (resp c) n * errW c L n| ≤ ϱ * H ^ 2 := by
  have hH := l1_nonneg hh
  have ht := errW_tail (L := L) hh hϱ
  have hd : ∀ n, |delay (i + 1) (resp c) n| ≤ H := fun n =>
    (single_le_sum (f := fun n => |delay (i + 1) (resp c) n|) (fun _ _ => abs_nonneg _) (self_mem_range_succ n)).trans
      (delay_l1 hh (i + 1) (n + 1))
  have hb : ∀ N, ∑ n ∈ range N, |delay (i + 1) (resp c) n * errW c L n| ≤ ϱ * H ^ 2 := fun N => by
    have h0 : 0 ≤ ϱ * H ^ 2 := mul_nonneg (l1_nonneg hϱ) (sq_nonneg _)
    cases N with
    | zero => simpa using h0
    | succ N =>
      rw [sum_range_succ', show delay (i + 1) (resp c) 0 = 0 by simp [delay], zero_mul, abs_zero, add_zero]
      calc _ ≤ ∑ m ∈ range N, H * |errW c L (m + 1)| := sum_le_sum fun m _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)
        _ ≤ H * (ϱ * H) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ht N) hH
        _ = _ := by ring
  have hs := summable_of_l1 hb
  calc _ ≤ ∑' n, |delay (i + 1) (resp c) n * errW c L n| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n => delay (i + 1) (resp c) n * errW c L n)
          (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ _ := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hb

end Pop

/-! ### Part 4. The least-squares step, deterministic -/

/-- Least-squares solution from normal equations `G b = g`. -/
noncomputable def solve {L : ℕ} (G : Matrix (Fin L) (Fin L) ℝ) (g : Fin L → ℝ) : Fin L → ℝ := G⁻¹.mulVec g

lemma solve_error {L : ℕ} {G Γ : Matrix (Fin L) (Fin L) ℝ} {g c r : Fin L → ℝ} {lam : ℝ} (hl : 0 < lam)
    (hΓ : ∀ b : Fin L → ℝ, lam * ∑ i, b i ^ 2 ≤ ∑ i, ∑ j, b i * b j * Γ i j)
    (hE : ∑ i, ∑ j, (G i j - Γ i j) ^ 2 ≤ (lam / 2) ^ 2) (hr : ∀ i, r i = g i - ∑ j, G i j * c j) :
    ∑ i, (solve G g i - c i) ^ 2 ≤ 4 / lam ^ 2 * ∑ i, r i ^ 2 := by
  have hG : ∀ b : Fin L → ℝ, lam / 2 * ∑ i, b i ^ 2 ≤ ∑ i, b i * G.mulVec b i := fun b => by
    set D := ∑ i, b i ^ 2 with hD
    have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
    have e1 : ∑ i, b i * G.mulVec b i = ∑ i, ∑ j, b i * b j * Γ i j + ∑ i, ∑ j, b i * b j * (G i j - Γ i j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, Matrix.mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have e2 : (∑ i, ∑ j, b i * b j * (G i j - Γ i j)) ^ 2 ≤ (D * (lam / 2)) ^ 2 := by
      rw [← Fintype.sum_prod_type', mul_pow]
      refine (sum_mul_sq_le_sq_mul_sq univ (fun p : Fin L × Fin L => b p.1 * b p.2) fun p => G p.1 p.2 - Γ p.1 p.2).trans ?_
      have e3 : ∑ p : Fin L × Fin L, (b p.1 * b p.2) ^ 2 = D ^ 2 := by
        rw [Fintype.sum_prod_type, hD, sq, sum_mul_sum]; simp only [mul_pow]
      rw [e3, Fintype.sum_prod_type]
      exact mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    have e4 := (abs_le.1 (abs_le_of_sq_le_sq e2 (by positivity))).1
    have := hΓ b
    rw [e1]; linarith
  have hinj : Function.Injective G.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro b hb
    have h1 := hG b
    rw [Matrix.mulVecLin_apply] at hb
    simp only [hb, Pi.zero_apply, mul_zero, sum_const_zero] at h1
    have h2 : ∑ i, b i ^ 2 = 0 := le_antisymm (by nlinarith) (sum_nonneg fun _ _ => sq_nonneg _)
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 i (mem_univ i)
    simpa using this
  have hunit : IsUnit G := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hunit
  have hsol : G.mulVec (solve G g) = g := by
    unfold solve; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set d : Fin L → ℝ := fun i => solve G g i - c i with hd
  have hGd : ∀ i, G.mulVec d i = r i := fun i => by
    have : d = solve G g - c := rfl
    rw [this, Matrix.mulVec_sub, Pi.sub_apply, hsol, hr]; rfl
  have h1 := hG d
  simp only [hGd] at h1
  set D := ∑ i, d i ^ 2
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (∑ i, d i * r i) ^ 2 ≤ D * ∑ i, r i ^ 2 := sum_mul_sq_le_sq_mul_sq univ d r
  have h3 : (lam / 2 * D) ^ 2 ≤ D * ∑ i, r i ^ 2 := (pow_le_pow_left₀ (by positivity) h1 2).trans h2
  rcases hD0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · have h4 : lam ^ 2 / 4 * D ≤ ∑ i, r i ^ 2 := by
      have : D * (lam ^ 2 / 4 * D) ≤ D * ∑ i, r i ^ 2 := by linarith [h3, show (lam / 2 * D) ^ 2 = D * (lam ^ 2 / 4 * D) by ring]
      exact le_of_mul_le_mul_left this h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-! ### Part 5. The estimator -/

/-- Price at date `t` of the record. -/
def pr {T : ℕ} (x : Fin T → ℝ) (t : ℕ) : ℝ := if h : t < T then x ⟨t, h⟩ else 0

/-- Normal-equation matrix of the regression of `x_t` on `x_{t-1}, …, x_{t-L}`, dates `L ≤ t < T`. -/
noncomputable def gram (L T : ℕ) (x : Fin T → ℝ) : Matrix (Fin L) (Fin L) ℝ := fun i j =>
  ∑ τ ∈ range (T - L), pr x (L + τ - (i + 1)) * pr x (L + τ - (j + 1))

/-- Right side of the normal equations. -/
noncomputable def cross (L T : ℕ) (x : Fin T → ℝ) : Fin L → ℝ := fun i =>
  ∑ τ ∈ range (T - L), pr x (L + τ - (i + 1)) * pr x (L + τ)

/-- **Least-squares estimate of the budget** with `L` lags: the sum of the fitted lag coefficients. -/
noncomputable def budgetHat (L T : ℕ) (x : Fin T → ℝ) : ℝ := ∑ i, solve (gram L T x) (cross L T x) i

lemma pr_measurable {T : ℕ} (t : ℕ) : Measurable fun x : Fin T → ℝ => pr x t := by
  unfold pr; split_ifs
  exacts [measurable_pi_apply _, measurable_const]

lemma det_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {A : Ω → Matrix (Fin L) (Fin L) ℝ}
    (h : ∀ i j, Measurable fun x => A x i j) : Measurable fun x => (A x).det := by
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun i _ => h _ _).const_smul _

lemma budgetHat_measurable (L T : ℕ) : Measurable (budgetHat L T) := by
  have hG : ∀ i j, Measurable fun x => gram L T x i j := fun i j =>
    Finset.measurable_sum _ fun τ _ => (pr_measurable _).mul (pr_measurable _)
  have hg : ∀ i, Measurable fun x => cross L T x i := fun i =>
    Finset.measurable_sum _ fun τ _ => (pr_measurable _).mul (pr_measurable _)
  have hinv : ∀ i j, Measurable fun x => (gram L T x)⁻¹ i j := fun i j => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
    refine (det_measurable hG).inv.mul (det_measurable fun k l => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [measurable_const, hG k l]
  unfold budgetHat solve
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hinv i j).mul (hg j)

/-! ### Part 6. Error bound at a fixed number of lags -/

lemma markov (v : ℝ≥0) {f : (ℤ → ℝ) → ℝ} (hf : Measurable f) {B x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂(news v) ≤ ENNReal.ofReal B) (hB : B ≤ p * x) :
    news v {ω | x < f ω} ≤ ENNReal.ofReal p := by
  have hx' : ENNReal.ofReal x ≠ 0 := by simpa using hx
  calc _ ≤ news v {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (f ω)} :=
        measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (f ω) ∂(news v)) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hf.ennreal_ofReal.aemeasurable hx' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (p * x) / ENNReal.ofReal x := by gcongr; exact h.trans (ENNReal.ofReal_le_ofReal hB)
    _ = _ := by rw [ENNReal.ofReal_mul hp, ENNReal.mul_div_cancel_right hx' ENNReal.ofReal_ne_top]

lemma lint_sum (v : ℝ≥0) {L : ℕ} {f : Fin L → (ℤ → ℝ) → ℝ} (hf : ∀ i, Measurable (f i)) (h0 : ∀ i ω, 0 ≤ f i ω) {B : ℝ}
    (h : ∀ i, ∫⁻ ω, ENNReal.ofReal (f i ω) ∂(news v) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, f i ω) ∂(news v) ≤ ENNReal.ofReal (L * B) := by
  have e : ∀ ω, ENNReal.ofReal (∑ i, f i ω) = ∑ i, ENNReal.ofReal (f i ω) := fun ω =>
    ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i ω
  simp only [e]
  rw [lintegral_finsetSum _ fun i _ => (hf i).ennreal_ofReal]
  refine (sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]

/-- **Finite-sample bound.** Lag coefficients `c` with `Σ|c_j| ≤ s ≤ 1`, unit response of `ℓ¹` norm at most `H`, omitted
lags of total weight at most `ϱ`, `n = T - L ≥ 1` rows. Outside an event of probability at most `2p`, the budget error is
at most `√(128 L² (M/n + ϱ²H⁴)) + ϱ`, when `64 L²H⁴K₀ ≤ p n` and `4H⁴K₀ ≤ p M`. -/
theorem budgetHat_error {v : ℝ≥0} (hv : v ≠ 0) {c : ℕ → ℝ} {s H S ϱ M p : ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s)
    (hs : s ≤ 1) (hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H) (hS : HasSum c S) {L T : ℕ} (hL : 0 < L) (hLT : L < T)
    (hϱ : ∀ N, ∑ j ∈ range N, |if j < L then 0 else c j| ≤ ϱ) (hM : 0 < M) (hp : 0 ≤ p)
    (h1 : 64 * L ^ 2 * H ^ 4 * K0 ≤ p * (T - L : ℕ)) (h2 : 4 * H ^ 4 * K0 ≤ p * M) :
    passiveLaw c v T {x | √(128 * L ^ 2 * (M / (T - L : ℕ) + ϱ ^ 2 * H ^ 4)) + ϱ < |budgetHat L T x - S|} ≤
      ENNReal.ofReal (2 * p) := by
  set n := T - L with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs0 := l1_nonneg hc
  have hH0 := l1_nonneg hh
  have hϱ0 := l1_nonneg hϱ
  have hK := K0_pos
  have hmeasSet : MeasurableSet {x : Fin T → ℝ | √(128 * L ^ 2 * (M / n + ϱ ^ 2 * H ^ 4)) + ϱ < |budgetHat L T x - S|} :=
    measurableSet_lt measurable_const (by
      have := (budgetHat_measurable L T).sub_const S
      exact continuous_abs.measurable.comp this)
  rw [passiveLaw_eq, Measure.map_apply (record_measurable c T) hmeasSet]
  -- population quantities
  let u : ℕ → ℕ → ℝ := fun i => delay (i + 1) (resp c)
  let e : ℕ → ℝ := errW c L
  have hu : ∀ i N, ∑ j ∈ range N, |u i j| ≤ H := fun i => delay_l1 hh _
  have he : ∀ N, ∑ j ∈ range N, |e j| ≤ 2 * H := errW_l1 hs hh hc L
  let Γ : Matrix (Fin L) (Fin L) ℝ := fun i j => n * (v * ∑' k, u i k * u j k)
  let μ : Fin L → ℝ := fun i => n * (v * ∑' k, u i k * e k)
  let P : ℕ → ℕ → (ℤ → ℝ) → ℝ := fun i j ω => ∑ τ ∈ range n, lin (u i) ω ((L : ℤ) + τ) * lin (u j) ω ((L : ℤ) + τ)
  let R : ℕ → (ℤ → ℝ) → ℝ := fun i ω => ∑ τ ∈ range n, lin (u i) ω ((L : ℤ) + τ) * lin e ω ((L : ℤ) + τ)
  let F₁ : (ℤ → ℝ) → ℝ := fun ω => ∑ i : Fin L, ∑ j : Fin L, (P i j ω - Γ i j) ^ 2
  let F₂ : (ℤ → ℝ) → ℝ := fun ω => ∑ i : Fin L, (R i ω - μ i) ^ 2
  have mP : ∀ i j, Measurable (P i j) := fun i j =>
    Finset.measurable_sum _ fun τ _ => (lin_measurable _ _).mul (lin_measurable _ _)
  have mR : ∀ i, Measurable (R i) := fun i =>
    Finset.measurable_sum _ fun τ _ => (lin_measurable _ _).mul (lin_measurable _ _)
  have mF₁ : Measurable F₁ := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((mP i j).sub_const _).pow_const 2
  have mF₂ : Measurable F₂ := Finset.measurable_sum _ fun i _ => ((mR i).sub_const _).pow_const 2
  set lam : ℝ := n * v / 4 with hlam
  have hlam0 : 0 < lam := by positivity
  have b₁ : news v {ω | (lam / 2) ^ 2 < F₁ ω} ≤ ENNReal.ofReal p := by
    refine markov v mF₁ (B := L * (L * ((H * H) ^ 2 * (n * (K0 * v ^ 2))))) (by positivity) hp ?_ ?_
    · exact lint_sum v (f := fun i ω => ∑ j : Fin L, (P i j ω - Γ i j) ^ 2) (fun i => Finset.measurable_sum _ fun j _ => ((mP i j).sub_const _).pow_const 2)
        (fun i ω => sum_nonneg fun j _ => sq_nonneg _) fun i =>
          lint_sum v (f := fun j ω => (P i j ω - Γ i j) ^ 2) (fun j => ((mP i j).sub_const _).pow_const 2) (fun j ω => sq_nonneg _) fun j =>
            quad_avg v (hu i) (hu j) n L
    · have : L * (L * ((H * H) ^ 2 * (n * (K0 * (v : ℝ) ^ 2)))) = (64 * L ^ 2 * H ^ 4 * K0) * (n * v ^ 2 / 64) := by ring
      rw [this, show p * (lam / 2) ^ 2 = p * n * (n * v ^ 2 / 64) by rw [hlam]; ring]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have b₂ : news v {ω | M * L * n * v ^ 2 < F₂ ω} ≤ ENNReal.ofReal p := by
    refine markov v mF₂ (B := L * ((H * (2 * H)) ^ 2 * (n * (K0 * v ^ 2)))) (by positivity) hp ?_ ?_
    · exact lint_sum v (fun i => ((mR i).sub_const _).pow_const 2) (fun i ω => sq_nonneg _) fun i =>
        quad_avg v (hu i) he n L
    · have : L * ((H * (2 * H)) ^ 2 * (n * (K0 * (v : ℝ) ^ 2))) = (4 * H ^ 4 * K0) * (L * n * v ^ 2) := by ring
      rw [this, show p * (M * L * n * v ^ 2) = p * M * (L * n * v ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- almost surely the record is made of the filters
  have hae : ∀ᵐ ω ∂(news v), ∀ t : ℤ, Summable fun k : ℕ => |resp c k * ω (t - k)| :=
    ae_all_iff.2 fun t => lin_summable v (summable_of_l1 hh) t
  have hnull : news v {ω | ¬ ∀ t : ℤ, Summable fun k : ℕ => |resp c k * ω (t - k)|} = 0 := ae_iff.1 hae
  have hsub : (record c T ⁻¹' {x | √(128 * L ^ 2 * (M / n + ϱ ^ 2 * H ^ 4)) + ϱ < |budgetHat L T x - S|}) ⊆
      ({ω | (lam / 2) ^ 2 < F₁ ω} ∪ {ω | M * L * n * v ^ 2 < F₂ ω}) ∪
        {ω | ¬ ∀ t : ℤ, Summable fun k : ℕ => |resp c k * ω (t - k)|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not] at hcon
    obtain ⟨⟨g1, g2⟩, g3⟩ := hcon
    have hω' : √(128 * L ^ 2 * (M / n + ϱ ^ 2 * H ^ 4)) + ϱ < |budgetHat L T (record c T ω) - S| := hω
    refine absurd hω' (not_lt.2 ?_)
    set x := record c T ω with hx
    have hpr : ∀ t : ℕ, t < T → pr x t = lin (resp c) ω t := fun t ht => by
      unfold pr; rw [dite_eq_left ht]; rfl
    have hreg : ∀ i < L, ∀ τ < n, pr x (L + τ - (i + 1)) = lin (u i) ω ((L : ℤ) + τ) := fun i hi τ hτ => by
      rw [hpr _ (by omega), ← lin_delay]; congr 1; omega
    have herr : ∀ τ < n, pr x (L + τ) - ∑ j ∈ range L, c j * lin (u j) ω ((L : ℤ) + τ) = lin e ω ((L : ℤ) + τ) :=
      fun τ hτ => by
        rw [hpr _ (by omega)]
        have hsj : ∀ j, HasSum (fun k : ℕ => u j k * ω ((L : ℤ) + τ - k)) (lin (u j) ω ((L : ℤ) + τ)) := fun j => by
          refine Summable.hasSum ?_
          have hinj : Function.Injective fun k : ℕ => k + (j + 1) := add_left_injective _
          rw [← hinj.summable_iff]
          · refine (g3 ((L : ℤ) + τ - (j + 1 : ℕ))).of_abs.congr fun k => ?_
            simp only [Function.comp, u, delay, Nat.add_sub_cancel, show ¬ k + (j + 1) < j + 1 by omega, ite_false]
            congr 2; push_cast; ring
          · intro k hk
            have : k < j + 1 := by
              by_contra hge
              exact hk ⟨k - (j + 1), by simp only; omega⟩
            simp [u, delay, this]
        have h0 := (g3 ((L : ℤ) + τ)).of_abs.hasSum
        have h3 := h0.sub (hasSum_sum fun j (_ : j ∈ range L) => (hsj j).mul_left (c j))
        have h4 : HasSum (fun k : ℕ => e k * ω ((L : ℤ) + τ - k))
            (lin (resp c) ω ((L : ℤ) + τ) - ∑ j ∈ range L, c j * lin (u j) ω ((L : ℤ) + τ)) := by
          refine h3.congr_fun fun k => ?_
          simp only [e, errW]; rw [sub_mul, sum_mul]
          congr 1; exact sum_congr rfl fun j _ => by ring
        rw [show ((L + τ : ℕ) : ℤ) = (L : ℤ) + τ by push_cast; ring]
        exact h4.tsum_eq.symm
    have hG : ∀ i j : Fin L, gram L T x i j = P i j ω := fun i j =>
      sum_congr rfl fun τ hτ => by rw [hreg i i.2 τ (mem_range.1 hτ), hreg j j.2 τ (mem_range.1 hτ)]
    have hr : ∀ i : Fin L, R i ω = cross L T x i - ∑ j, gram L T x i j * c j := fun i => by
      simp only [hG]
      rw [← sum_range (fun j => P i j ω * c j)]
      simp only [P, sum_mul]
      rw [sum_comm]
      unfold cross
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun τ hτ => ?_
      rw [← herr τ (mem_range.1 hτ), hreg i i.2 τ (mem_range.1 hτ), mul_sub, mul_sum]
      congr 1; exact sum_congr rfl fun j _ => by ring
    have hlow : ∀ b : Fin L → ℝ, lam * ∑ i, b i ^ 2 ≤ ∑ i, ∑ j, b i * b j * Γ i j := fun b => by
      let b' : ℕ → ℝ := fun i => if hi : i < L then b ⟨i, hi⟩ else 0
      have hb' : ∀ i : Fin L, b' i = b i := fun i => by simp [b']
      have := gram_lower hc hh L b'
      rw [sum_range, sum_range] at this
      simp only [sum_range, hb'] at this
      set Q := ∑ i : Fin L, ∑ j : Fin L, b i * b j *
        ∑' n, delay ((i : ℕ) + 1) (resp c) n * delay ((j : ℕ) + 1) (resp c) n
      have e1 : ∑ i, ∑ j, b i * b j * Γ i j = n * v * Q := by
        simp only [Q, mul_sum, Γ, u]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun k => by ring
      have hQ0 : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have hQ : ∑ i, b i ^ 2 ≤ 4 * Q := by
        have h5 : 0 ≤ Q := by
          by_contra hneg
          have : (1 + s) ^ 2 * Q < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)
          linarith
        have : (1 + s) ^ 2 ≤ 4 := by nlinarith
        nlinarith
      rw [e1, hlam]
      calc _ = n * v / 4 * ∑ i, b i ^ 2 := rfl
        _ ≤ n * v / 4 * (4 * Q) := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = _ := by ring
    have hE : ∑ i, ∑ j, (gram L T x i j - Γ i j) ^ 2 ≤ (lam / 2) ^ 2 := by simp only [hG]; exact g1
    have hsol := solve_error (g := cross L T x) (c := fun j : Fin L => c j) (r := fun i => R i ω) hlam0 hlow hE hr
    -- size of the residual
    have hμ : ∀ i, μ i ^ 2 ≤ (n * v * (ϱ * H ^ 2)) ^ 2 := fun i => by
      refine sq_le_sq' ?_ ?_ <;>
      · have h5 := abs_le.1 (errW_inner (L := L) hh hϱ i)
        have h6 : 0 < (n : ℝ) * v := by positivity
        simp only [μ, u, e]
        nlinarith [mul_le_mul_of_nonneg_left h5.1 h6.le, mul_le_mul_of_nonneg_left h5.2 h6.le]
    have hR2 : ∑ i : Fin L, R i ω ^ 2 ≤ 2 * (M * L * n * v ^ 2) + 2 * (L * (n * v * (ϱ * H ^ 2)) ^ 2) := by
      calc _ ≤ ∑ i : Fin L, (2 * (R i ω - μ i) ^ 2 + 2 * (n * v * (ϱ * H ^ 2)) ^ 2) := sum_le_sum fun i _ => by
            nlinarith [hμ i, sq_nonneg (R i ω - 2 * μ i)]
        _ = 2 * F₂ ω + 2 * (L * (n * v * (ϱ * H ^ 2)) ^ 2) := by
            rw [sum_add_distrib, ← mul_sum]; simp only [F₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by linarith
    have hD : ∑ i, (solve (gram L T x) (cross L T x) i - c i) ^ 2 ≤ 128 * L * (M / n + ϱ ^ 2 * H ^ 4) := by
      refine hsol.trans ((mul_le_mul_of_nonneg_left hR2 (by positivity)).trans (le_of_eq ?_))
      rw [hlam]; field_simp; ring
    have hsumD : |∑ i, (solve (gram L T x) (cross L T x) i - c i)| ≤ √(128 * L ^ 2 * (M / n + ϱ ^ 2 * H ^ 4)) := by
      refine Real.abs_le_sqrt ?_
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin L => (1 : ℝ)) fun i => solve (gram L T x) (cross L T x) i - c i
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      calc _ ≤ _ := this
        _ ≤ L * (128 * L * (M / n + ϱ ^ 2 * H ^ 4)) := mul_le_mul_of_nonneg_left hD hL0.le
        _ = _ := by ring
    have htail : |∑ i : Fin L, c i - S| ≤ ϱ := by
      rw [← sum_range (fun j => c j)]
      have h5 : HasSum (fun j => if j < L then 0 else c j) (S - ∑ j ∈ range L, c j) := by
        have h6 := hS.sub (hasSum_sum_of_ne_finset_zero (s := range L) (f := fun j => if j < L then c j else 0)
          fun j hj => ite_eq_right (by simpa using hj))
        have h7 : ∑ j ∈ range L, (if j < L then c j else 0) = ∑ j ∈ range L, c j :=
          sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)
        rw [h7] at h6
        exact h6.congr_fun fun j => by split_ifs <;> ring
      rw [abs_sub_comm, ← h5.tsum_eq]
      have h8 := summable_of_l1 hϱ
      calc _ ≤ ∑' j, |if j < L then 0 else c j| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun j => if j < L then 0 else c j)
              (by simpa only [Real.norm_eq_abs] using h8)
        _ ≤ _ := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hϱ
    have e1 : budgetHat L T x - S = ∑ i, (solve (gram L T x) (cross L T x) i - c i) + (∑ i : Fin L, c i - S) := by
      unfold budgetHat; rw [sum_sub_distrib]; ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add hsumD htail)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ (news v {ω | (lam / 2) ^ 2 < F₁ ω} + news v {ω | M * L * n * v ^ 2 < F₂ ω}) + 0 := by
        refine (measure_union_le _ _).trans ?_
        rw [hnull]; gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal p := by rw [add_zero]; exact add_le_add b₁ b₂
    _ = _ := by rw [← ENNReal.ofReal_add hp hp]; congr 1; ring

/-! ### Part 7. The rate -/

/-- Number of lags used for a record of length `T`: of order `log T`, computed from the known bound `r̄`. -/
noncomputable def lags (rbar : ℝ) (T : ℕ) : ℕ := ⌈Real.log T / (-Real.log rbar)⌉₊ + 1

/-- Estimate of the post-cut budget `S(θM)` from the record: `(1 - θ) a + θ Ŝ`. -/
noncomputable def cutHat (a rbar θ : ℝ) (T : ℕ) (x : Fin T → ℝ) : ℝ :=
  (1 - θ) * a + θ * budgetHat (lags rbar T) T x

/-- The printed identity `S(θM) = (1 - θ) a + θ S(M)`. -/
lemma budget_smul (a κ θ : ℝ) (M : ℝ →₀ ℝ) : budget a κ (θ • M) = (1 - θ) * a + θ * budget a κ M := by
  unfold budget
  rw [Finsupp.sum_smul_index (fun _ => by simp)]
  have : (M.sum fun r w => θ * w / (1 - r)) = θ * M.sum fun r w => w / (1 - r) := by
    unfold Finsupp.sum; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; ring

lemma coef_tail {a κ rbar Wbar : ℝ} {M : ℝ →₀ ℝ} (h : Admissible a κ M) (hr1 : rbar < 1)
    (hr0 : 0 < rbar) (hr : ∀ r ∈ M.support, r ≤ rbar) (hW : (M.sum fun _ w => w) ≤ Wbar) {L : ℕ} (hL : 0 < L) (N : ℕ) :
    ∑ j ∈ range N, |if j < L then 0 else coef a κ M j| ≤ κ * Wbar / (1 - rbar) * rbar ^ L := by
  have hk : ∀ j, kern M j ≤ Wbar * rbar ^ j := fun j => by
    unfold kern Finsupp.sum at *
    calc _ ≤ ∑ r ∈ M.support, M r * rbar ^ j := sum_le_sum fun r hr' =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.rate r hr').1 (hr r hr') j) (h.weight r)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hW (by positivity)
  have hW0 : 0 ≤ Wbar := (sum_nonneg fun r _ => h.weight r).trans hW
  have hκ := h.κ_pos
  have ht : ∀ j, |if j < L then 0 else coef a κ M j| ≤ if j < L then 0 else κ * Wbar * rbar ^ j := fun j => by
    split_ifs with hj
    · simp
    · rw [abs_of_nonneg (coef_nonneg h j)]; unfold coef
      rw [ite_eq_right (by omega), zero_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk j) hκ.le
  calc _ ≤ ∑ j ∈ range N, (if j < L then 0 else κ * Wbar * rbar ^ j) := sum_le_sum fun j _ => ht j
    _ ≤ ∑ j ∈ range (L + N), (if j < L then 0 else κ * Wbar * rbar ^ j) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) fun j _ _ => by
          split_ifs <;> positivity
    _ = κ * Wbar * rbar ^ L * ∑ j ∈ range N, rbar ^ j := by
        rw [sum_range_add, sum_eq_zero fun j hj => ite_eq_left (mem_range.1 hj), zero_add, mul_sum]
        exact sum_congr rfl fun j _ => by rw [ite_eq_right (by omega), pow_add]; ring
    _ ≤ κ * Wbar * rbar ^ L * (1 - rbar)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one hr0.le hr1))
          (by positivity)
    _ = _ := by ring

/-- Arithmetic of the final bound. -/
lemma rate_arith {L T n A Q H C₁ D lg : ℝ} (hL : 0 ≤ L) (hLhi : L ≤ C₁ * lg) (hT1 : 1 ≤ T) (hn : T / 2 ≤ n)
    (hC : 0 < C₁) (hA : 0 < A) (hQ : 0 < Q) (hlog : 1 ≤ lg) (hD0 : 0 < D)
    (hD : D = 128 * (2 * A + Q ^ 2 * H ^ 4)) :
    √(128 * L ^ 2 * (A / n + (Q / T) ^ 2 * H ^ 4)) + Q / T ≤ (C₁ * √D + Q) * (lg / √T) := by
  have hT0 : 0 < T := by linarith
  have hn0 : 0 < n := by linarith
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  have g1 : √(128 * L ^ 2 * (A / n + (Q / T) ^ 2 * H ^ 4)) ≤ C₁ * √D * (lg / √T) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e2 : (C₁ * √D * (lg / √T)) ^ 2 = (C₁ * lg) ^ 2 * (D / T) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hD0.le, Real.sq_sqrt hT0.le]; ring
    rw [e2]
    have e3 : A / n ≤ 2 * A / T := by
      rw [div_le_div_iff₀ hn0 hT0]
      have := mul_le_mul_of_nonneg_left hn hA.le
      linarith
    have e4 : (Q / T) ^ 2 * H ^ 4 ≤ Q ^ 2 * H ^ 4 / T := by
      rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) hT0 ?_
      rw [sq]; exact le_mul_of_one_le_left hT0.le hT1
    have e5 : L ^ 2 ≤ (C₁ * lg) ^ 2 := pow_le_pow_left₀ hL hLhi 2
    have e6 : A / n + (Q / T) ^ 2 * H ^ 4 ≤ 2 * A / T + Q ^ 2 * H ^ 4 / T := add_le_add e3 e4
    have e7 : 0 ≤ A / n + (Q / T) ^ 2 * H ^ 4 := by positivity
    calc _ ≤ 128 * (C₁ * lg) ^ 2 * (2 * A / T + Q ^ 2 * H ^ 4 / T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e5 (by norm_num)) e6 e7 (by positivity)
      _ = _ := by rw [hD]; ring
  have g2 : Q / T ≤ Q * (lg / √T) := by
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hQ.le
    rw [div_le_div_iff₀ hT0 hsT, one_mul]
    have h5 : √T ≤ T := by
      rw [Real.sqrt_le_left hT0.le, sq]; exact le_mul_of_one_le_left hT0.le hT1
    exact h5.trans (le_mul_of_one_le_left hT0.le hlog)
  calc _ ≤ C₁ * √D * (lg / √T) + Q * (lg / √T) := add_le_add g1 g2
    _ = _ := by ring

/-- **Main Theorem `n:passiveupper`.** For known `κ > 0`, `r̄ ∈ (0, 1)`, and class bounds `W̄ > 0`, `𝔪 > 0`: for every
`ε > 0` there are `C` and `T₀` such that for every record length `T ≥ T₀`, every known persistence `a ≥ 0`, every
population with total weight at most `W̄`, memories at most `r̄` and `S(M) ≤ 1 - 𝔪` (any number of groups, any spacing),
every news variance and every cut `θ ∈ [0, 1]`, the estimate `cutHat` computed from one stationary record of `T`
consecutive prices misses `S(θM)` by more than `C (log T) T^{-1/2}` with probability at most `ε`. -/
theorem passive_rate {κ rbar Wbar m : ℝ} (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < Wbar) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ (a : ℝ) (M : ℝ →₀ ℝ), Admissible a κ M → (∀ r ∈ M.support, r ≤ rbar) →
      (M.sum fun _ w => w) ≤ Wbar → budget a κ M ≤ 1 - m → ∀ v : ℝ≥0, v ≠ 0 → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      passiveLaw (coef a κ M) v T {x | C * (Real.log T / √T) < |cutHat a rbar θ T x - budget a κ (θ • M)|} ≤
        ENNReal.ofReal ε := by
  have hK := K0_pos
  set H := 1 / m with hH
  have hH0 : 0 < H := by positivity
  set l := -Real.log rbar with hl
  have hl0 : 0 < l := by rw [hl]; exact neg_pos.2 (Real.log_neg hr0 hr1)
  set C₁ := 1 / l + 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set p := ε / 2 with hp
  have hp0 : 0 < p := by positivity
  set A := 4 * H ^ 4 * K0 / p with hA
  have hA0 : 0 < A := by positivity
  set B := 2 + 128 * H ^ 4 * K0 / p with hB
  have hB0 : 0 < B := by positivity
  set Q := κ * Wbar / (1 - rbar) with hQ
  have h1r : 0 < 1 - rbar := by linarith
  have hQ0 : 0 < Q := by positivity
  set D := 128 * (2 * A + Q ^ 2 * H ^ 4) with hD
  have hD0 : 0 < D := by positivity
  have hev : ∀ᶠ T : ℕ in Filter.atTop, B * (C₁ * Real.log T) ^ 2 ≤ T := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto tendsto_natCast_atTop_atTop
    have h2 := h1.def (c := 1 / (B * C₁ ^ 2)) (by positivity)
    filter_upwards [h2] with T hT
    simp only [Function.comp, id, Real.norm_eq_abs, abs_pow, sq_abs, Nat.abs_cast] at hT
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hT
    calc _ = Real.log T ^ 2 * (B * C₁ ^ 2) := by ring
      _ ≤ _ := hT
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨C₁ * √D + Q, by positivity, max T₁ 3, fun T hT a M hadm hr hWM hS v hv θ hθ => ?_⟩
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hbig := hT₁ T ((le_max_left _ _).trans hT)
  have hTr : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hTr
  set L := lags rbar T with hLdef
  have hL0 : 0 < L := Nat.succ_pos _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLlo : Real.log T / l ≤ L := by
    have := Nat.le_ceil (Real.log T / l)
    have e : (L : ℝ) = ⌈Real.log T / l⌉₊ + 1 := by rw [hLdef]; unfold lags; push_cast; rfl
    rw [e]; linarith
  have hLhi : (L : ℝ) ≤ C₁ * Real.log T := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ Real.log T / l by positivity)).le
    have e : (L : ℝ) = ⌈Real.log T / l⌉₊ + 1 := by rw [hLdef]; unfold lags; push_cast; rfl
    rw [e, hC₁, add_mul, one_div_mul_eq_div]; linarith
  have hL2 : B * (L : ℝ) ^ 2 ≤ T :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLhi 2) hB0.le).trans hbig
  have hLL : (L : ℝ) ≤ L ^ 2 := by nlinarith
  have hrest : 0 ≤ 128 * H ^ 4 * K0 / p := by positivity
  have h2L : 2 * (L : ℝ) ≤ T := by
    have : 2 * (L : ℝ) ^ 2 ≤ B * L ^ 2 := mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (sq_nonneg _)
    linarith
  have hLT : L < T := by
    have : (L : ℝ) < T := by linarith
    exact_mod_cast this
  have hn : (T : ℝ) / 2 ≤ (T - L : ℕ) := by rw [Nat.cast_sub hLT.le]; linarith
  have hn0 : (0 : ℝ) < (T - L : ℕ) := by linarith
  have hrow : 64 * (L : ℝ) ^ 2 * H ^ 4 * K0 ≤ p * (T - L : ℕ) := by
    have h3 : 128 * H ^ 4 * K0 / p * (L : ℝ) ^ 2 ≤ T :=
      (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (sq_nonneg _)).trans hL2
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at h3
    have := mul_le_mul_of_nonneg_left hn hp0.le
    linarith
  have hpow : rbar ^ L ≤ 1 / T := by
    have h3 : rbar ^ L = Real.exp (-(l * L)) := by
      rw [hl, ← Real.rpow_natCast, Real.rpow_def_of_pos hr0]; congr 1; ring
    have h4 : (1 : ℝ) / T = Real.exp (-Real.log T) := by rw [Real.exp_neg, Real.exp_log hT0, one_div]
    rw [h3, h4]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hl0] at hLlo; linarith
  have hϱ : ∀ N, ∑ j ∈ range N, |if j < L then 0 else coef a κ M j| ≤ Q / T := fun N => by
    refine (coef_tail hadm hr1 hr0 hr hWM hL0 N).trans ?_
    calc _ ≤ Q * (1 / T) := mul_le_mul_of_nonneg_left hpow hQ0.le
      _ = _ := by ring
  have hc := fun N => (coef_l1 hadm N).trans hS
  have hh : ∀ N, ∑ j ∈ range N, |resp (coef a κ M) j| ≤ H := fun N => by
    have := resp_l1 hc (by linarith) N
    rwa [sub_sub_cancel] at this
  have main := budgetHat_error hv hc (by linarith) hh (coef_hasSum hadm) hL0 hLT hϱ hA0 hp0.le hrow
    (by rw [hA]; field_simp; exact le_rfl)
  rw [show 2 * p = ε by rw [hp]; ring] at main
  refine (measure_mono fun x hx => ?_).trans main
  have hx' : (C₁ * √D + Q) * (Real.log T / √T) < |cutHat a rbar θ T x - budget a κ (θ • M)| := hx
  change √(128 * (L : ℝ) ^ 2 * (A / (T - L : ℕ) + (Q / T) ^ 2 * H ^ 4)) + Q / T < |budgetHat L T x - budget a κ M|
  have e1 : cutHat a rbar θ T x - budget a κ (θ • M) = θ * (budgetHat L T x - budget a κ M) := by
    rw [budget_smul]; unfold cutHat; ring
  have hle : |cutHat a rbar θ T x - budget a κ (θ • M)| ≤ |budgetHat L T x - budget a κ M| := by
    rw [e1, abs_mul, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  refine lt_of_le_of_lt ?_ (hx'.trans_le hle)
  exact rate_arith (by positivity) hLhi (by linarith) hn hC₁0 hA0 hQ0 hlog hD0 hD

/-- **Main Theorem `n:separation`, uniform cut.** The record length that decides whether a uniform cut meets the ceiling
`s̄`, at margin `e` and error probability `β`, depends on `e`, `β` and the class bounds only: `T₀` is chosen before the
population, so it does not depend on the number of groups or on their spacing. The rule compares `cutHat` with `s̄`. -/
theorem uniform_cut_decision {κ rbar Wbar m : ℝ} (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < Wbar)
    (hm : 0 < m) {e β : ℝ} (he : 0 < e) (hβ : 0 < β) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ (a : ℝ) (M : ℝ →₀ ℝ), Admissible a κ M → (∀ r ∈ M.support, r ≤ rbar) →
      (M.sum fun _ w => w) ≤ Wbar → budget a κ M ≤ 1 - m → ∀ v : ℝ≥0, v ≠ 0 → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      passiveLaw (coef a κ M) v T {x | e / 2 < |cutHat a rbar θ T x - budget a κ (θ • M)|} ≤ ENNReal.ofReal β ∧
      ∀ sbar : ℝ, e ≤ |budget a κ (θ • M) - sbar| →
        passiveLaw (coef a κ M) v T {x | ¬ (cutHat a rbar θ T x ≤ sbar ↔ budget a κ (θ • M) ≤ sbar)} ≤
          ENNReal.ofReal β := by
  obtain ⟨C, hC, T₁, H⟩ := passive_rate hκ hr0 hr1 hW hm hβ
  have hev : ∀ᶠ T : ℕ in Filter.atTop, C * (Real.log T / √T) ≤ e / 2 := by
    have h1 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [h1.def (c := e / (2 * C)) (by positivity), Filter.eventually_gt_atTop 0] with T hT hT0
    have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT0)
    simp only [Function.comp, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_pos hs] at hT
    have h2 : Real.log T / √T ≤ e / (2 * C) := by
      rw [div_le_iff₀ hs]; exact (le_abs_self _).trans hT
    calc _ ≤ C * (e / (2 * C)) := mul_le_mul_of_nonneg_left h2 hC.le
      _ = _ := by field_simp
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max T₁ T₂, fun T hT a M h1 h2 h3 h4 v hv θ hθ => ?_⟩
  have h5 := H T ((le_max_left _ _).trans hT) a M h1 h2 h3 h4 v hv θ hθ
  have h6 := hT₂ T ((le_max_right _ _).trans hT)
  have h7 : passiveLaw (coef a κ M) v T {x | e / 2 < |cutHat a rbar θ T x - budget a κ (θ • M)|} ≤ ENNReal.ofReal β :=
    (measure_mono fun x hx => lt_of_le_of_lt h6 hx).trans h5
  refine ⟨h7, fun sbar hs => (measure_mono fun x hx => ?_).trans h7⟩
  have hx' : ¬ (cutHat a rbar θ T x ≤ sbar ↔ budget a κ (θ • M) ≤ sbar) := hx
  change e / 2 < |cutHat a rbar θ T x - budget a κ (θ • M)|
  by_contra hcon
  obtain ⟨l, r⟩ := abs_le.1 (not_lt.1 hcon)
  refine hx' ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h8
    rw [abs_of_pos (by linarith)] at hs; linarith
  · rw [abs_of_nonpos (by linarith)] at hs; linarith

end V77Passive
