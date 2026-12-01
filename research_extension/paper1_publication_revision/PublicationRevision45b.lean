import PublicationRevision45a

/-!
# Revision 45b: Stein and Chernoff exponents for the paper's passive records

Part 1 is the packaging drafted as `PublicationRevision39i.lean` (which imports the
non-compiling `PublicationRevision39h.lean`), rebuilt on `PublicationRevision45a.lean`:
the statements of Revisions 39g and 45a are collected in `LRTestExponents` and instantiated
on continuous symbols, two stable causal filters, and the model class of Theorem 6.1.

Part 2 (new):
* `stein_exponent_limit`: the optimal type-II error at any fixed type-I level `α ∈ (0,1)`
  satisfies `-(1/n) log β*_n(α) → I` (Stein's lemma, exact exponent);
* `chernoffInfo`, `continuous_symbol_chernoff_info`: the Chernoff information
  `C = sup_{λ∈(0,1)} c(λ)`, `I/(2B(B+1)²) ≤ C ≤ I`, and both errors of the zero-threshold
  likelihood-ratio test are eventually at most `exp(-n(C - ε))`;
* `passive_class_error_exponents` and the instances for `prop:passive` (i), (ii), (iii).
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision45

open Paper1Revision39

open Paper1Revision27 Paper1Revision31 CurrentMM

/-- The error-exponent statements for testing `P₀⁽ⁿ⁾ = N(0, S n)` against
`P₁⁽ⁿ⁾ = N(0, T n)` with the log-likelihood ratio `llrStat (S n) (T n)`:

1. *Stein, achievability*: the likelihood-ratio test with threshold `n(I-ε)`
   has type-I error `P₁(reject) → 0` and type-II error
   `P₀(accept P₁) ≤ exp(-n(I-ε))`.
2. *Stein, converse*: for every `α < 1`, eventually every test whose type-I
   error is at most `α` has type-II error at least `(1-α)/2 · exp(-n(I+ε))`.
3. *Chernoff bound*: for every tilt `l ∈ (0,1)`, eventually both errors of the
   zero-threshold likelihood-ratio test are at most `exp(-n(c l - ε))`. -/
def LRTestExponents (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (I : ℝ) (c : ℝ → ℝ) : Prop :=
  (∀ ε > 0,
    Tendsto (fun n => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real
      {y | llrStat (S n) (T n) y < n * (I - ε)}) atTop (𝓝 0) ∧
    ∀ n : ℕ, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real
      {y | n * (I - ε) ≤ llrStat (S n) (T n) y} ≤ Real.exp (-(n * (I - ε)))) ∧
  (∀ α < 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)),
    MeasurableSet E →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real Eᶜ ≤ α →
    (1 - α) / 2 * Real.exp (-(n * (I + ε))) ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real E) ∧
  (∀ l, 0 < l → l < 1 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real
        {y | 0 ≤ llrStat (S n) (T n) y} ≤ Real.exp (-(n * (c l - ε))) ∧
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real
        {y | llrStat (S n) (T n) y < 0} ≤ Real.exp (-(n * (c l - ε))))

variable {T : ℝ} [Fact (0 < T)]

/-- Stein and Chernoff exponents for continuous even symbols in a positive band. -/
theorem continuous_symbol_lr_exponents (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    LRTestExponents (fun n => toeplitzSection n a₀) (fun n => toeplitzSection n a₁)
      ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle)
      (chernoffExponent a₀ a₁) := by
  have hs := continuous_symbol_stein_lemma a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hc := continuous_symbol_chernoff a₀ a₁ h₀ h₁ hm hb₀ hb₁
  exact ⟨hs.1, hs.2, hc.1⟩

/-- **Two-sided exponents of the zero-threshold likelihood-ratio test.** When
the divergence rate is positive, both error probabilities of the test that
accepts `P₁` iff the log-likelihood ratio is nonnegative are eventually
bracketed: at most `exp(-n(c(l) - ε))` for every tilt `l ∈ (0,1)` (Chernoff
bound) and at least `¼ exp(-n(I + ε))`, respectively `¼ exp(-n(I' + ε))`,
where `I = I(1‖0)` and `I' = I(0‖1)` are the two Whittle rates. -/
theorem continuous_symbol_lr_bracket (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let I := (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle
    let I' := (1 / 2) * ∫ x, (a₀ x / a₁ x - 1 - Real.log (a₀ x / a₁ x)) ∂AddCircle.haarAddCircle
    0 < I → ∀ l, 0 < l → l < 1 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (1 / 4 * Real.exp (-(n * (I + ε))) ≤
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
            {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ∧
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
            {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ≤
          Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε)))) ∧
      (1 / 4 * Real.exp (-(n * (I' + ε))) ≤
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real
            {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} ∧
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real
            {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} ≤
          Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε)))) := by
  intro I I' hI l hl0 hl1 ε hε
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  have hch := continuous_symbol_chernoff a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hst := continuous_symbol_stein_lemma a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hst' := continuous_symbol_stein_lemma a₁ a₀ h₁ h₀ hm hb₁ hb₀
  set ch := chernoffExponent a₀ a₁ (1 / 2)
  have hBpos : 0 < 2 * (M / m) * (M / m + 1) ^ 2 := by positivity
  have hchpos : 0 < ch := lt_of_lt_of_le (div_pos hI hBpos) hch.2.2
  have hk : 0 < ch - ch / 2 := by linarith
  have ht : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (ch - ch / 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hk))
  have hsmall := (tendsto_order.1 ht).2 (1 / 2) (by norm_num)
  filter_upwards [hch.1 l hl0 hl1 ε hε, hch.1 (1 / 2) (by norm_num) (by norm_num) (ch / 2)
    (by linarith), hsmall, hst.2 (1 / 2) (by norm_num) ε hε, hst'.2 (1 / 2) (by norm_num) ε hε]
    with n h1 h2 h3 h4 h5
  have hc := llrStat_continuous (toeplitzSection n a₀) (toeplitzSection n a₁)
  have hE0 : MeasurableSet {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} :=
    measurableSet_le measurable_const hc.measurable
  have hE1 : MeasurableSet {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} :=
    measurableSet_lt hc.measurable measurable_const
  have hcompl0 : {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y}ᶜ =
      {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} := by
    ext y; simp
  have hcompl1 : {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0}ᶜ =
      {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} := by
    ext y; simp
  have l0 := h4 _ hE0 (by rw [hcompl0]; exact (h2.2.trans h3.le))
  have l1 := h5 _ hE1 (by rw [hcompl1]; exact (h2.1.trans h3.le))
  refine ⟨⟨?_, h1.1⟩, ⟨?_, h1.2⟩⟩
  · calc 1 / 4 * Real.exp (-(n * (I + ε))) = (1 - 1 / 2) / 2 * Real.exp (-(n * (I + ε))) := by
          norm_num
      _ ≤ _ := l0
  · calc 1 / 4 * Real.exp (-(n * (I' + ε))) = (1 - 1 / 2) / 2 * Real.exp (-(n * (I' + ε))) := by
          norm_num
      _ ≤ _ := l1

/-- **Stein and Chernoff exponents for two stable causal filters.** The laws
are the exact stationary record laws; `I` is the Whittle rate, the Chernoff
exponents are those of the two filter symbols, and
`I/(2B(B+1)²) ≤ c(½)`, `c(l) ≤ (1-l) I`, with `B = ((1+s)/(1-s))²`. -/
theorem stable_filter_lr_exponents (c₀ ψ₀ c₁ ψ₁ : ℕ → ℝ) (s σ : ℝ) (hs1 : s < 1)
    (hσ : 0 < σ) (hc₀0 : c₀ 0 = 1) (hc₁0 : c₁ 0 = 1)
    (hc₀ : ∀ N, ∑ j ∈ Finset.range N, |c₀ (j + 1)| ≤ s)
    (hc₁ : ∀ N, ∑ j ∈ Finset.range N, |c₁ (j + 1)| ≤ s)
    (hψ₀ : Summable (fun j => ‖ψ₀ j‖)) (hψ₁ : Summable (fun j => ‖ψ₁ j‖))
    (hrec₀ : CurrentMM.IsReciprocal c₀ ψ₀) (hrec₁ : CurrentMM.IsReciprocal c₁ ψ₁) :
    let I := (1 / 2) * ∫ x, (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x - 1 -
        Real.log (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    let ch := chernoffExponent (filterSymbol (T := T) ψ₀ σ) (filterSymbol ψ₁ σ)
    let B := (1 + s) ^ 2 / (1 - s) ^ 2
    LRTestExponents (fun n => covarianceSection n (innovationCovariance ψ₀ σ))
      (fun n => covarianceSection n (innovationCovariance ψ₁ σ)) I ch ∧
    (∀ l, 0 < l → l < 1 → ch l ≤ (1 - l) * I) ∧
    I / (2 * B * (B + 1) ^ 2) ≤ ch (1 / 2) := by
  intro I ch B
  have hs0 : 0 ≤ s := by simpa using hc₀ 0
  have hb₀ x := (filterSymbol_band (T := T) c₀ ψ₀ s σ hs1 hσ hc₀0 hc₀ hψ₀ hrec₀ x).1
  have hb₁ x := (filterSymbol_band (T := T) c₁ ψ₁ s σ hs1 hσ hc₁0 hc₁ hψ₁ hrec₁ x).1
  have hm : 0 < σ / (1 + s) ^ 2 := by positivity
  have hex := continuous_symbol_lr_exponents (filterSymbol (T := T) ψ₀ σ) (filterSymbol ψ₁ σ)
    (filterSymbol_even ψ₀ σ hψ₀) (filterSymbol_even ψ₁ σ hψ₁) hm hb₀ hb₁
  have hch := continuous_symbol_chernoff (filterSymbol (T := T) ψ₀ σ) (filterSymbol ψ₁ σ)
    (filterSymbol_even ψ₀ σ hψ₀) (filterSymbol_even ψ₁ σ hψ₁) hm hb₀ hb₁
  have hsec₀ : (fun n => toeplitzSection n (filterSymbol (T := T) ψ₀ σ)) =
      fun n => covarianceSection n (innovationCovariance ψ₀ σ) :=
    funext fun n => filter_toeplitzSection ψ₀ σ hψ₀ n
  have hsec₁ : (fun n => toeplitzSection n (filterSymbol (T := T) ψ₁ σ)) =
      fun n => covarianceSection n (innovationCovariance ψ₁ σ) :=
    funext fun n => filter_toeplitzSection ψ₁ σ hψ₁ n
  rw [hsec₀, hsec₁] at hex
  have hB : σ / (1 - s) ^ 2 / (σ / (1 + s) ^ 2) = B := by
    have h1 : (0 : ℝ) < 1 - s := by linarith
    simp only [B]
    field_simp
  have h3 := hch.2.2
  rw [hB] at h3
  exact ⟨hex, hch.2.1, h3⟩

/-- **Theorem 6.1 / `prop:passive`: error exponents of the likelihood-ratio
test for the stationary passive records of the model class.** -/
theorem passive_class_lr_exponents {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    let ch := chernoffExponent (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    let B := (1 + s) ^ 2 / (1 - s) ^ 2
    LRTestExponents (fun n => covarianceSection n (innovationCovariance g₀ σ))
      (fun n => covarianceSection n (innovationCovariance g₁ σ)) I ch ∧
    (∀ l, 0 < l → l < 1 → ch l ≤ (1 - l) * I) ∧
    I / (2 * B * (B + 1) ^ 2) ≤ ch (1 / 2) := by
  intro g₁ g₀
  have hk : ∀ m, cohortKernel q rate m = ∑ i, w i * (c + d * sn i) ^ m := fun m => by
    simp only [cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq i, hr i])
  have hk' : ∀ m, cohortKernel q' rate' m = ∑ i, w' i * (c + d * sn' i) ^ m := fun m => by
    simp only [cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
  have hK1 : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q rate m| ≤ W / (1 - (c + d)) :=
    fun N => by simp only [hk]; exact p1_population_kernel_l1 w sn c d W hc hd hcd hw hsum hsn N
  have hK1' : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q' rate' m| ≤ W / (1 - (c + d)) :=
    fun N => by
      simp only [hk']; exact p1_population_kernel_l1 w' sn' c d W hc hd hcd hw' hsum' hsn' N
  obtain ⟨h₁0, h₁c, h₁s, h₁r⟩ := cohort_filter_hypotheses a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨h₀0, h₀c, h₀s, h₀r⟩ := cohort_filter_hypotheses a κ _ s hκ q' rate' hK1' hs hs1
  exact stable_filter_lr_exponents (T := T) _ g₀ _ g₁ s σ hs1 hσ h₀0 h₁0 h₀c h₁c h₀s h₁s h₀r h₁r



/-! ## Exact Stein exponent and the Chernoff information (Revision 45b additions) -/

section SteinExact

/-- The optimal type-II error at type-I level `α`: the infimum of `P₀(E)` over measurable
acceptance regions `E` of `P₁` with `P₁(Eᶜ) ≤ α`. -/
noncomputable def steinOpt {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (α : ℝ) : ℝ :=
  sInf ((fun E => P₀.real E) '' {E : Set X | MeasurableSet E ∧ P₁.real Eᶜ ≤ α})

theorem steinOpt_le {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (α : ℝ)
    (E : Set X) (hE : MeasurableSet E) (hα : P₁.real Eᶜ ≤ α) : steinOpt P₀ P₁ α ≤ P₀.real E :=
  csInf_le ⟨0, by rintro _ ⟨F, _, rfl⟩; exact measureReal_nonneg⟩ ⟨E, ⟨hE, hα⟩, rfl⟩

theorem le_steinOpt {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) [IsFiniteMeasure P₁]
    (α : ℝ) (hα : 0 ≤ α) (b : ℝ)
    (hb : ∀ E : Set X, MeasurableSet E → P₁.real Eᶜ ≤ α → b ≤ P₀.real E) :
    b ≤ steinOpt P₀ P₁ α := by
  refine le_csInf ?_ ?_
  · exact ⟨P₀.real Set.univ, Set.univ, ⟨MeasurableSet.univ, by simpa using hα⟩, rfl⟩
  rintro _ ⟨E, ⟨hE, hEα⟩, rfl⟩
  exact hb E hE hEα

/-- **Stein's lemma, exact exponent.** Under the error-exponent statements of
`LRTestExponents`, for every type-I level `α ∈ (0,1)` the optimal type-II error
`β*_n(α)` satisfies `-(1/n) log β*_n(α) → I`. -/
theorem stein_exponent_limit (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (I : ℝ) (c : ℝ → ℝ)
    (h : LRTestExponents S T I c) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => -Real.log (steinOpt
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)) α) / n) atTop (𝓝 I) := by
  obtain ⟨hach, hconv, -⟩ := h
  -- eventual two-sided bounds for each ε
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.log ((1 - α) / 2) - n * (I + ε) ≤ Real.log (steinOpt
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)) α) ∧
      Real.log (steinOpt
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)) α) ≤ -(n * (I - ε)) := by
    intro ε hε
    obtain ⟨h1, h2⟩ := hach ε hε
    filter_upwards [(tendsto_order.1 h1).2 α hα0, hconv α hα1 ε hε] with n hn hlow
    set P0 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)
    set P1 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)
    have hpos : 0 < (1 - α) / 2 * Real.exp (-(n * (I + ε))) :=
      mul_pos (by linarith) (Real.exp_pos _)
    have hlb : (1 - α) / 2 * Real.exp (-(n * (I + ε))) ≤ steinOpt P0 P1 α :=
      le_steinOpt P0 P1 α hα0.le _ hlow
    have hc := llrStat_continuous (S n) (T n)
    have hE : MeasurableSet {y | (n : ℝ) * (I - ε) ≤ llrStat (S n) (T n) y} :=
      measurableSet_le measurable_const hc.measurable
    have hcompl : {y | (n : ℝ) * (I - ε) ≤ llrStat (S n) (T n) y}ᶜ =
        {y | llrStat (S n) (T n) y < n * (I - ε)} := by
      ext y; simp
    have hub : steinOpt P0 P1 α ≤ Real.exp (-(n * (I - ε))) :=
      (steinOpt_le P0 P1 α _ hE (by rw [hcompl]; exact hn.le)).trans (h2 n)
    constructor
    · have := Real.log_le_log hpos hlb
      rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
    · have := Real.log_le_log (hpos.trans_le hlb) hub
      rwa [Real.log_exp] at this
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : 0 < (I - a) / 2 := by linarith
    filter_upwards [key _ hε, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [lt_div_iff₀ hn']
    nlinarith [hn.2, mul_pos hn' hε]
  · intro b hb
    have hε : 0 < (b - I) / 2 := by linarith
    have hconst : Tendsto (fun n : ℕ => -Real.log ((1 - α) / 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [key _ hε, (tendsto_order.1 hconst).2 _ hε, eventually_gt_atTop 0]
      with n hn hc hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hn'] at hc
    nlinarith [hn.1]

end SteinExact

section ChernoffInfo

variable {T : ℝ} [Fact (0 < T)]

/-- The Whittle integrand is nonnegative, so the divergence rate is nonnegative. -/
theorem whittle_rate_nonneg (a₀ a₁ : C(AddCircle T, ℝ)) {m M : ℝ} (hm : 0 < m)
    (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    0 ≤ (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle := by
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro x
  have hv : 0 < a₁ x / a₀ x := div_pos (hm.trans_le (hb₁ x).1) (hm.trans_le (hb₀ x).1)
  have := Real.log_le_sub_one_of_pos hv
  simp only [Pi.zero_apply]
  linarith

/-- The Chernoff information `C = sup_{λ ∈ (0,1)} c(λ)` of two symbols. -/
noncomputable def chernoffInfo (a₀ a₁ : C(AddCircle T, ℝ)) : ℝ :=
  ⨆ l : Ioo (0 : ℝ) 1, chernoffExponent a₀ a₁ l

/-- **Chernoff information for continuous symbols.** With `I` the divergence rate and
`B = M/m`: `I/(2B(B+1)²) ≤ C ≤ I`; for every `ε > 0`, eventually both error probabilities of
the zero-threshold likelihood-ratio test are at most `exp(-n(C - ε))`; and every tilt gives
`c(λ) ≤ C`. -/
theorem continuous_symbol_chernoff_info (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let I := (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle
    let C := chernoffInfo a₀ a₁
    I / (2 * (M / m) * (M / m + 1)^2) ≤ C ∧ C ≤ I ∧
    (∀ l, 0 < l → l < 1 → chernoffExponent a₀ a₁ l ≤ C) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
          {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ≤
        Real.exp (-(n * (C - ε))) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real
          {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} ≤
        Real.exp (-(n * (C - ε)))) := by
  intro I C
  have hch := continuous_symbol_chernoff a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hI0 : 0 ≤ I := whittle_rate_nonneg a₀ a₁ hm hb₀ hb₁
  have hle : ∀ l : Ioo (0 : ℝ) 1, chernoffExponent a₀ a₁ l ≤ I := by
    intro l
    have h2 : chernoffExponent a₀ a₁ l ≤ (1 - l) * I := hch.2.1 l l.2.1 l.2.2
    nlinarith [mul_nonneg l.2.1.le hI0]
  have hbdd : BddAbove (Set.range fun l : Ioo (0 : ℝ) 1 => chernoffExponent a₀ a₁ l) :=
    ⟨I, by rintro _ ⟨l, rfl⟩; exact hle l⟩
  have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hmem : ∀ l, 0 < l → l < 1 → chernoffExponent a₀ a₁ l ≤ C := fun l h0 h1 =>
    le_ciSup (f := fun l : Ioo (0 : ℝ) 1 => chernoffExponent a₀ a₁ l) hbdd ⟨l, h0, h1⟩
  have hhalf : I / (2 * (M / m) * (M / m + 1)^2) ≤ chernoffExponent a₀ a₁ (1 / 2) := hch.2.2
  refine ⟨hhalf.trans (hmem _ (by norm_num) (by norm_num)), ciSup_le hle, hmem, ?_⟩
  intro ε hε
  obtain ⟨l, hl⟩ := exists_lt_of_lt_ciSup (f := fun l : Ioo (0 : ℝ) 1 => chernoffExponent a₀ a₁ l)
    (show C - ε / 2 < C by linarith)
  filter_upwards [hch.1 l l.2.1 l.2.2 (ε / 2) (by linarith)] with n hn
  have hmono : Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε / 2))) ≤ Real.exp (-(n * (C - ε))) := by
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact ⟨hn.1.trans hmono, hn.2.trans hmono⟩

end ChernoffInfo

section PassiveExponents

variable {T : ℝ} [Fact (0 < T)]

/-- The error-exponent statements of `prop:passive` for one fixed pair of stationary
passive records with impulse responses `g₀` (null) and `g₁` (alternative), news variance `σ`,
spectral ratio bound `B`, and divergence rate `I`:

1. (*Stein, exact*) for every type-I level `α ∈ (0,1)`, the optimal type-II error
   `β*_n(α)` satisfies `-(1/n) log β*_n(α) → I`;
2. (*Chernoff, order*) the Chernoff information `C` of the two spectral symbols satisfies
   `I/(2B(B+1)²) ≤ C ≤ I`;
3. (*Chernoff, achievability*) for every `ε > 0`, eventually both error probabilities of the
   zero-threshold likelihood-ratio test are at most `exp(-n(C - ε))`. -/
def PassiveErrorExponents (T : ℝ) [Fact (0 < T)] (g₀ g₁ : ℕ → ℝ) (σ B I : ℝ) : Prop :=
  (∀ α, 0 < α → α < 1 → Tendsto (fun n : ℕ => -Real.log (steinOpt
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance g₀ σ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance g₁ σ)))
      α) / n) atTop (𝓝 I)) ∧
  I / (2 * B * (B + 1) ^ 2) ≤ chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) ∧
  chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) ≤ I ∧
  (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real
        {y | 0 ≤ llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y} ≤
      Real.exp (-(n * (chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) - ε))) ∧
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real
        {y | llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y < 0} ≤
      Real.exp (-(n * (chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) - ε))))

/-- **`prop:passive`, error exponents, model class of Theorem 6.1.** For two economies of the
class (rates `1 - r_i = c + d s_i`, `|s_i| ≤ 1`, nonnegative merged weights of total at most
`W`, stability index `s < 1`), the stationary passive records satisfy
`PassiveErrorExponents` with the Whittle divergence rate `I` and `B = ((1+s)/(1-s))²`. -/
theorem passive_class_error_exponents {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    PassiveErrorExponents T g₀ g₁ σ ((1 + s) ^ 2 / (1 - s) ^ 2) I := by
  intro g₁ g₀ I
  have hk : ∀ m, cohortKernel q rate m = ∑ i, w i * (c + d * sn i) ^ m := fun m => by
    simp only [cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq i, hr i])
  have hk' : ∀ m, cohortKernel q' rate' m = ∑ i, w' i * (c + d * sn' i) ^ m := fun m => by
    simp only [cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
  have hK1 : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q rate m| ≤ W / (1 - (c + d)) :=
    fun N => by simp only [hk]; exact p1_population_kernel_l1 w sn c d W hc hd hcd hw hsum hsn N
  have hK1' : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q' rate' m| ≤ W / (1 - (c + d)) :=
    fun N => by
      simp only [hk']; exact p1_population_kernel_l1 w' sn' c d W hc hd hcd hw' hsum' hsn' N
  obtain ⟨h₁0, h₁c, h₁s, h₁r⟩ := cohort_filter_hypotheses a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨h₀0, h₀c, h₀s, h₀r⟩ := cohort_filter_hypotheses a κ _ s hκ q' rate' hK1' hs hs1
  have hlr := passive_class_lr_exponents (T := T) a κ c d W s σ hκ hc hd hcd hs hs1 hσ
    q rate q' rate' w sn w' sn' hr hr' hq hq' hw hw' hsum hsum' hsn hsn'
  have hb₀ x := (filterSymbol_band (T := T) _ g₀ s σ hs1 hσ h₀0 h₀c h₀s h₀r x).1
  have hb₁ x := (filterSymbol_band (T := T) _ g₁ s σ hs1 hσ h₁0 h₁c h₁s h₁r x).1
  have hs0 : 0 ≤ s := by simpa using h₀c 0
  have hm : 0 < σ / (1 + s) ^ 2 := by positivity
  have hci := continuous_symbol_chernoff_info (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    (filterSymbol_even g₀ σ h₀s) (filterSymbol_even g₁ σ h₁s) hm hb₀ hb₁
  have hB : σ / (1 - s) ^ 2 / (σ / (1 + s) ^ 2) = (1 + s) ^ 2 / (1 - s) ^ 2 := by
    have h1 : (0 : ℝ) < 1 - s := by linarith
    field_simp
  rw [hB] at hci
  have hsec₀ : ∀ n, toeplitzSection n (filterSymbol (T := T) g₀ σ) =
      covarianceSection n (innovationCovariance g₀ σ) := fun n => filter_toeplitzSection g₀ σ h₀s n
  have hsec₁ : ∀ n, toeplitzSection n (filterSymbol (T := T) g₁ σ) =
      covarianceSection n (innovationCovariance g₁ σ) := fun n => filter_toeplitzSection g₁ σ h₁s n
  obtain ⟨hlo, hhi, -, hach⟩ := hci
  refine ⟨fun α hα0 hα1 => stein_exponent_limit _ _ I _ hlr.1 α hα0 hα1, hlo, hhi, ?_⟩
  intro ε hε
  filter_upwards [hach ε hε] with n hn
  simpa only [hsec₀, hsec₁] using hn

/-- **`prop:passive`(i) with its error exponents.** The δ pair (one group of merged weight `q`
at memory `c` against two groups of weight `q/2` at `c ∓ δ`): Stein exponent `I`, Chernoff
information in `[I/(2B(B+1)²), I]`, and `I = Θ(δ⁴)` with the constants of
`passive_delta_pair_order`. -/
theorem passive_delta_pair_exponents (a κ c δ q s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hcd : c + δ < 1) (hq0 : 0 ≤ q) (hs : |a| + κ * (q / (1 - (c + δ))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) (q₀ rate₀ : Fin 1 → ℝ) (q₁ rate₁ : Fin 2 → ℝ)
    (hr₀ : ∀ i, 1 - rate₀ i = c + δ * 0)
    (hr₁ : ∀ i, 1 - rate₁ i = c + δ * ![-1, 1] i)
    (hq₀ : ∀ i, q₀ i * rate₀ i = q) (hq₁ : ∀ i, q₁ i * rate₁ i = q / 2) :
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + δ)) ^ 3)
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    PassiveErrorExponents T g₀ g₁ σ ((1 + s) ^ 2 / (1 - s) ^ 2) I ∧
      I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * δ^4 ∧
      (κ * C^2 * δ^2 ≤ (1 - s)^2 * q / 2 → (1 - s)^2 / 64 * κ^2 * q^2 * δ^4 ≤ I) := by
  intro g₁ g₀ C I
  have hord := passive_delta_pair_order (T := T) a κ c δ q s σ hκ hc hδ hcd hq0 hs hs1 hσ
    q₀ rate₀ q₁ rate₁ hr₀ hr₁ hq₀ hq₁
  have hex := passive_class_error_exponents (T := T) a κ c δ q s σ hκ hc hδ hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ (fun _ => q / 2) ![-1, 1] (fun _ => q) (fun _ => 0) hr₁ hr₀ hq₁ hq₀
    (fun _ => by positivity) (fun _ => hq0) (by simp; linarith) (by simp)
    (fun i => by fin_cases i <;> simp) (fun _ => by simp)
  exact ⟨hex, hord.2.1, hord.2.2⟩

/-- **`prop:passive`(ii) with its error exponents.** The moment-matched τ pair:
Stein exponent `I`, Chernoff information in `[I/(2B(B+1)²), I]`, and `I = Θ(τ²(Δη)⁶)`
with the constants of `passive_tau_pair_order`. -/
theorem passive_tau_pair_exponents (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2)
    (hs : |a| + κ * (q / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) →
    (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) →
    (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) →
    (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) →
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + d)) ^ 4)
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    PassiveErrorExponents T g₀ g₁ σ ((1 + s) ^ 2 / (1 - s) ^ 2) I ∧
      I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * d^6 ∧
      (κ * C^2 * d^3 ≤ (1 - s)^2 * (4 * τ * pm * pp) / 2 →
        (1 - s)^2 / 64 * κ^2 * (4 * τ * pm * pp)^2 * d^6 ≤ I) := by
  intro pm pp hr₀ hr₁ hq₀ hq₁ g₁ g₀ C I
  have hord := passive_tau_pair_order (T := T) a κ c d q τ s σ hκ hc hd hcd hq hτ hτq hs hs1 hσ
    q₀ rate₀ q₁ rate₁ hr₀ hr₁ hq₀ hq₁
  have hpm : 0 ≤ pm := by
    simp only [pm]
    have : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hpp : 0 ≤ pp := by simp only [pp]; positivity
  have hsum1 : pm + pp = 1 := by simp only [pm, pp]; ring
  have hpm1 : pm ≤ 1 := by linarith
  have hpp1 : pp ≤ 1 := by linarith
  have hex := passive_class_error_exponents (T := T) a κ c d q s σ hκ hc hd hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ ![q * pp, q * pm] ![pm, -pp] ![q * pm, q * pp] ![pp, -pm] hr₁ hr₀ hq₁ hq₀
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; nlinarith) (by simp [Fin.sum_univ_two]; nlinarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
  exact ⟨hex, hord.2.1, hord.2.2⟩

/-- **`prop:passive`(iii) / Theorem 6.1(i) with its error exponents.** The `K`-group
Gauss and Gauss–Radau economies: for each fixed spacing `d = Δη` the Stein exponent is `I`,
the Chernoff information lies in `[I/(2B(B+1)²), I]`, and `I = Θ((Δη)^{4K-2})`. -/
theorem passive_gauss_radau_exponents (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ) (gK : ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧ 0 < gK ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * K))
        let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
            Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
              ∂(AddCircle.haarAddCircle (T := T))
        PassiveErrorExponents T g₀ g₁ σ ((1 + s) ^ 2 / (1 - s) ^ 2) I ∧
          I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * (d ^ (2 * K - 1))^2 ∧
          (κ * C^2 * d ^ (2 * K - 1) ≤ (1 - s)^2 * W * gK / 2 →
            (1 - s)^2 / 64 * κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2 ≤ I) := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, _, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, hgap⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, wG, sR, wR, |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)|,
    hsGm, hsRm, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, abs_pos.mpr (sub_ne_zero.mpr hgap), ?_⟩
  intro q rate q' rate' hr hr' hq hq' g₁ g₀ C I
  have hex := passive_class_error_exponents (T := T) a κ c d W s σ hκ hc hd hcd hs hs1 hσ
    q rate q' rate' (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW0 (hwGp i).le) (fun i => mul_nonneg hW0 (hwRp i).le)
    (by rw [← Finset.mul_sum, hwGs, mul_one]) (by rw [← Finset.mul_sum, hwRs, mul_one])
    hsGb hsRb
  have hJ : 2 * K - 1 + 1 = 2 * K := by omega
  have h := passive_class_whittle_order (T := T) a κ c d W s σ hκ hc hd hcd hs hs1 hσ
    q rate q' rate' (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW0 (hwGp i).le) (fun i => mul_nonneg hW0 (hwRp i).le)
    (by rw [← Finset.mul_sum, hwGs, mul_one]) (by rw [← Finset.mul_sum, hwRs, mul_one])
    hsGb hsRb (2 * K - 1) (fun j hj => by simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj])
  simp only [hJ] at h
  obtain ⟨-, hup, hlow⟩ := h
  set gK := |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)|
  have hG : (∑ i, W * wG i * sG i ^ (2 * K - 1) - ∑ i, W * wR i * sR i ^ (2 * K - 1)) =
      W * (∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  have hE : κ * (2 * W * d ^ (2 * K - 1) * (1 / (1 - (c + d)) ^ (2 * K))) =
      κ * C * d ^ (2 * K - 1) := by simp only [C]; ring
  rw [hG, hE] at hlow
  rw [hE] at hup
  refine ⟨hex, hup.trans_eq (by ring), fun hsmall => ?_⟩
  have hdp : 0 ≤ d ^ (2 * K - 1) := pow_nonneg hd _
  have h1 := hlow (by
    have := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hκ.le hdp)
    rw [abs_mul, abs_of_nonneg hW0]
    calc (κ * C * d ^ (2 * K - 1))^2 = (κ * d ^ (2 * K - 1)) * (κ * C^2 * d ^ (2 * K - 1)) := by
          ring
      _ ≤ (κ * d ^ (2 * K - 1)) * ((1 - s)^2 * W * gK / 2) := this
      _ = _ := by simp only [gK]; ring)
  have e : (κ * d ^ (2 * K - 1) * (W * (∑ i, wG i * sG i ^ (2 * K - 1) -
      ∑ i, wR i * sR i ^ (2 * K - 1))))^2 = κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2 := by
    simp only [gK, sq_abs]
    ring
  rw [e] at h1
  calc _ = (1 - s)^2 / 64 * (κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2) := by ring
    _ ≤ _ := h1

end PassiveExponents

end Paper1Revision45
