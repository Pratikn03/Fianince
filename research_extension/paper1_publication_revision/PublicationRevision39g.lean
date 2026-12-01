import PublicationRevision39f
import Mathlib.Probability.ProductMeasure

/-!
# Revision 39g: Stein's lemma for stationary Gaussian records

For the actual record laws `P₀⁽ⁿ⁾ = N(0, S_n)` and `P₁⁽ⁿ⁾ = N(0, T_n)` with a
common positive spectral band and divergence rate
`n⁻¹ KL(P₁⁽ⁿ⁾ ‖ P₀⁽ⁿ⁾) → I`:

* the normalized log-likelihood ratio `L_n/n` converges to `I` in
  `P₁⁽ⁿ⁾`-probability;
* (achievability) the likelihood-ratio test accepting `P₁` when
  `L_n ≥ n(I - ε)` has type-I error `→ 0` and type-II error
  `≤ exp(-n(I - ε))` for every `n`;
* (converse) for every `α < 1`, `ε > 0`, eventually every test with type-I
  error at most `α` has type-II error at least `(1-α)/2 · exp(-n(I + ε))`.

Here type-I error is `P₁(reject P₁)` and type-II error is `P₀(accept P₁)`,
the paper's convention for `I = I(θ₁‖θ₀)`.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision39

/-- In-probability convergence of the normalized log-likelihood ratio. -/
theorem llr_tendsto_in_probability (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).PosDef) (hT : ∀ n, (T n).PosDef) (m M I : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hSband : ∀ n i, m ≤ (hS n).isHermitian.eigenvalues i)
    (hTband : ∀ n i, (hT n).isHermitian.eigenvalues i ∈ Icc m M)
    (hKL : Tendsto (fun n => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n))
      (multivariateGaussian 0 (S n))).toReal / (n : ℝ)) atTop (𝓝 I))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n))
      {y | ε ≤ |llrStat (S n) (T n) y / n - I|}) atTop (𝓝 0) := by
  let P := fun n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)
  let μ := Measure.infinitePi P
  let Y := fun (n : ℕ) (ω : (n : ℕ) → EuclideanSpace ℝ (Fin n)) => ω n
  have hY : ∀ n, Measurable (Y n) := fun n => measurable_pi_apply n
  have hLaw : ∀ n, μ.map (Y n) = P n := fun n => Measure.infinitePi_map_eval P n
  have has := Paper1Revision31.gaussian_prefix_log_likelihood_ratio μ Y hY S T hS hT hLaw m M I hm hM
    hSband hTband hKL
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun ω => llrStat (S n) (T n) (Y n ω) / (n : ℝ)) μ := fun n =>
    (((llrStat_continuous _ _).measurable.comp (hY n)).div_const _).aestronglyMeasurable
  have hin := tendstoInMeasure_of_tendsto_ae (g := fun _ => I) hmeas has
  have h := hin (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine h.congr (fun n => ?_)
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ε ≤ |llrStat (S n) (T n) y / n - I|} :=
    measurableSet_le measurable_const
      ((((llrStat_continuous _ _).div_const _).sub continuous_const).abs).measurable
  have hLaw' : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n) = μ.map (Y n) :=
    (hLaw n).symm
  rw [hLaw', Measure.map_apply (hY n) hset]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)

/-- **Stein's lemma (both directions) for the stationary Gaussian records.** -/
theorem gaussian_stein_lemma (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).PosDef) (hT : ∀ n, (T n).PosDef) (m M I : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hSband : ∀ n i, m ≤ (hS n).isHermitian.eigenvalues i)
    (hTband : ∀ n i, (hT n).isHermitian.eigenvalues i ∈ Icc m M)
    (hKL : Tendsto (fun n => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n))
      (multivariateGaussian 0 (S n))).toReal / (n : ℝ)) atTop (𝓝 I)) :
    (∀ ε > 0,
      Tendsto (fun n => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real
        {y | llrStat (S n) (T n) y < n * (I - ε)}) atTop (𝓝 0) ∧
      ∀ n : ℕ, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real
        {y | n * (I - ε) ≤ llrStat (S n) (T n) y} ≤ Real.exp (-(n * (I - ε)))) ∧
    (∀ α < 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real Eᶜ ≤ α →
      (1 - α) / 2 * Real.exp (-(n * (I + ε))) ≤
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real E) := by
  have hprob := llr_tendsto_in_probability S T hS hT m M I hm hM hSband hTband hKL
  refine ⟨fun ε hε => ⟨?_, fun n => ?_⟩, fun α hα ε hε => ?_⟩
  · -- type-I error of the LR test tends to zero
    have h0 := hprob ε hε
    have hreal : Tendsto (fun n => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real
        {y | ε ≤ |llrStat (S n) (T n) y / n - I|}) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : llrStat (S n) (T n) y / n < I - ε := by rw [div_lt_iff₀ hn']; linarith
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · -- type-II error of the LR test
    have h := (gaussian_change_of_measure n (S n) (T n) (hS n) (hT n) univ MeasurableSet.univ
      (n * (I - ε))).1
    simp only [univ_inter] at h
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n))
        {y | n * (I - ε) ≤ llrStat (S n) (T n) y} ≤ 1 := prob_le_one
    have h2 := h.trans (mul_le_of_le_one_right' h1)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
  · -- converse
    have hpos : 0 < (1 - α) / 2 := by linarith
    have h0 := hprob ε hε
    have hev := (tendsto_order.1 h0).2 (ENNReal.ofReal ((1 - α) / 2)) (ENNReal.ofReal_pos.mpr hpos)
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0 E hE hα'
    set P1 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)
    set P0 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)
    set t := (n : ℝ) * (I + ε)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have htail : P1.real {y | t < llrStat (S n) (T n) y} ≤ (1 - α) / 2 := by
      have hsub : {y | t < llrStat (S n) (T n) y} ⊆ {y | ε ≤ |llrStat (S n) (T n) y / n - I|} := by
        intro y hy
        simp only [mem_ofPred_eq] at hy ⊢
        have : I + ε < llrStat (S n) (T n) y / n := by rw [lt_div_iff₀ hn']; linarith
        rw [abs_of_pos (by linarith)]
        linarith
      have h1 := (measure_mono hsub).trans hn.le
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal hpos.le] at h2
    have hcm := (gaussian_change_of_measure n (S n) (T n) (hS n) (hT n) E hE t).2
    have hcm' : P1.real (E ∩ {y | llrStat (S n) (T n) y ≤ t}) ≤
        Real.exp t * P0.real (E ∩ {y | llrStat (S n) (T n) y ≤ t}) := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hcm
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have hE1 : 1 - α ≤ P1.real E := by
      have := probReal_compl_eq_one_sub (μ := P1) hE
      linarith
    have hsplit : P1.real E ≤ P1.real (E ∩ {y | llrStat (S n) (T n) y ≤ t}) +
        P1.real {y | t < llrStat (S n) (T n) y} := by
      refine (measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      by_cases h : llrStat (S n) (T n) y ≤ t
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    have hP0 : P0.real (E ∩ {y | llrStat (S n) (T n) y ≤ t}) ≤ P0.real E :=
      measureReal_mono inter_subset_left (measure_ne_top _ _)
    have hF : (1 - α) / 2 ≤ Real.exp t * P0.real E := by
      have := mul_le_mul_of_nonneg_left hP0 (Real.exp_pos t).le
      linarith
    have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    calc (1 - α) / 2 * Real.exp (-t) ≤ (Real.exp t * P0.real E) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
      _ = P0.real E := by rw [mul_comm (Real.exp t), mul_assoc, mul_comm (Real.exp t), hexp, mul_one]

/-- **Stein's lemma for continuous symbols**, the setting of Theorem 6.1 and
`prop:passive`: the rate is the Whittle integral. -/
theorem continuous_symbol_stein_lemma {T : ℝ} [Fact (0 < T)] (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let I := (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle
    (∀ ε > 0,
      Tendsto (fun n => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (toeplitzSection n a₁)).real
        {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < n * (I - ε)}) atTop (𝓝 0) ∧
      ∀ n : ℕ, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
        {y | n * (I - ε) ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ≤
          Real.exp (-(n * (I - ε)))) ∧
    (∀ α < 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real Eᶜ ≤ α →
      (1 - α) / 2 * Real.exp (-(n * (I + ε))) ≤
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real E) := by
  intro I
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  exact gaussian_stein_lemma (fun n => toeplitzSection n a₀) (fun n => toeplitzSection n a₁)
    (fun n => toeplitzSection_posDef n a₀ hm hb₀) (fun n => toeplitzSection_posDef n a₁ hm hb₁)
    m M I hm hM (fun n i => (toeplitz_eigenvalues_in_band a₀ m M hb₀ i).1)
    (fun n i => toeplitz_eigenvalues_in_band a₁ m M hb₁ i)
    (continuous_whittle_kl_limit a₀ a₁ h₀ h₁ hm hb₀ hb₁)

end Paper1Revision39
