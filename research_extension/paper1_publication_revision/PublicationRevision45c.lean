import PublicationRevision45b

/-!
# Revision 45c: finite-record testing bounds for `prop:passive` and Theorem 5.4(iv)

1. The finite-record bound `KL(P₁ⁿ‖P₀ⁿ) ≤ C n ε²` for the stationary passive records of two
   economies of the class of Theorem 6.1 whose merged-measure moments agree below order `J`
   (`ε = d^J`), with `C = 512 κ² (2W/(1-c-d)^{J+1})² / (1-s)¹⁰`, for every record length `n`.
2. Pinsker: every test with error probabilities `α₀, β₀` needs
   `2(1-α₀-β₀)² ≤ C n ε²`, i.e. `n ≥ 2(1-α₀-β₀)²/(C ε²)` passive observations.
3. Instances: the δ pair (`ε = δ²`), the τ pair (`ε = (Δη)³`), the Gauss/Gauss–Radau pair
   (`ε = (Δη)^{2K-1}`), and the grid pair of Theorem 5.4(iv).
4. Theorem 5.4(iv), explicit: two inventory equilibria with identical primitives
   `(A, σ_F², σ_ξ², ā)` differing only in composition; any test with both errors at most
   `α < 1/2` needs `N ≥ c σ² (Δη)^{-(4K-2)}` reset experiments and
   `n ≥ c' (Δη)^{-(4K-2)}` stationary passive observations, with explicit `c, c'`.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision45

open Paper1Revision39 Paper1Revision27 Paper1Revision31 CurrentMM

section FiniteRecord

theorem tsum_sq_le_sq_tsum' (x : ℕ → ℝ) (hx : Summable fun j => ‖x j‖) :
    Summable (fun j => (x j)^2) ∧ (∑' j, (x j)^2) ≤ (∑' j, ‖x j‖)^2 := by
  have hb (j : ℕ) : (x j)^2 ≤ (∑' i, ‖x i‖) * ‖x j‖ := by
    have h1 : ‖x j‖ ≤ ∑' i, ‖x i‖ := hx.le_tsum j (fun i _ => norm_nonneg _)
    have h2 : (x j)^2 = ‖x j‖^2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [h2]
    nlinarith [norm_nonneg (x j)]
  have hs : Summable (fun j => (x j)^2) :=
    (hx.mul_left _).of_nonneg_of_le (fun _ => sq_nonneg _) hb
  refine ⟨hs, (hs.tsum_le_tsum hb (hx.mul_left _)).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, sq]

/-- **Finite-record bound, model class.** For every record length `n`,
`KL(P₁ⁿ‖P₀ⁿ) ≤ 512/(1-s)¹⁰ · n · (κE)²` with `E = 2W d^J/(1-c-d)^{J+1}`, where `Pᵢⁿ` are the
laws of `n` consecutive observations of the stationary passive records. -/
theorem passive_class_record_kl_le {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j) (n : ℕ) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let E := 2 * W * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ))) ≤
      ENNReal.ofReal (512 / (1 - s)^10 * n * (κ * E)^2) := by
  intro g₁ g₀ E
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
  obtain ⟨hφ₁, hb₁, hψ₁, hψ₁0, hrec₁⟩ := cohort_ar_form a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨hφ₀, hb₀, hψ₀, hψ₀0, hrec₀⟩ := cohort_ar_form a κ _ s hκ q' rate' hK1' hs hs1
  set φ₁ := fun j : ℕ => (if j = 0 then a else 0) + κ * cohortKernel q rate j
  set φ₀ := fun j : ℕ => (if j = 0 then a else 0) + κ * cohortKernel q' rate' j
  have hm : 0 < 1 - s := by linarith
  have hdiff (j : ℕ) : φ₁ j - φ₀ j = κ * (∑ i, w i * (c + d * sn i) ^ j -
      ∑ i, w' i * (c + d * sn' i) ^ j) := by
    simp only [φ₁, φ₀, hk, hk']
    ring
  have hcd' : |c| + d < 1 := by rw [abs_of_nonneg hc]; exact hcd
  have hL : (∑' j, ‖φ₁ j - φ₀ j‖) ≤ κ * E := by
    apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro N
    have h := p1_matched_kernel_gap_l1 w sn w' sn' c d W J hd hcd' hw hw' hsum hsum' hsn hsn'
      hmom N
    rw [abs_of_nonneg hc] at h
    simp only [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h hκ.le
  have hdsum : Summable (fun j => ‖φ₁ j - φ₀ j‖) :=
    (hφ₁.add hφ₀).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hkl := stationary_ar_record_kl_le φ₁ g₁ φ₀ g₀ (1 - s) σ hm hσ hφ₁ hψ₁ hφ₀ hψ₀
    (by linarith) (by linarith) hψ₁0 hψ₀0 hrec₁ hrec₀ n
  obtain ⟨-, hsq'⟩ := tsum_sq_le_sq_tsum' (fun j => φ₁ j - φ₀ j) hdsum
  have hL0 : 0 ≤ ∑' j, ‖φ₁ j - φ₀ j‖ := tsum_nonneg fun _ => norm_nonneg _
  refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : (∑' j, (φ₁ j - φ₀ j)^2) ≤ (κ * E)^2 := hsq'.trans (pow_le_pow_left₀ hL0 hL 2)
  have hc0 : 0 ≤ 512 / (1 - s)^10 * (n : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hc0]

/-- **Passive testing lower bound, model class.** Any test based on `n` stationary passive
observations whose error probabilities are at most `α₀` (under economy 1) and `β₀` (under
economy 0) satisfies `2(1-α₀-β₀)² ≤ 512/(1-s)¹⁰ · n · (κE)²`. -/
theorem passive_class_sample_bound {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j) (n : ℕ)
    (α₀ β₀ : ℝ) (hab : α₀ + β₀ ≤ 1) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let E := 2 * W * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
    2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * n * (κ * E)^2 := by
  intro g₁ g₀ E h1 h0
  have hkl := passive_class_record_kl_le a κ c d W s σ hκ hc hd hcd hs hs1 hσ q rate q' rate'
    w sn w' sn' hr hr' hq hq' hw hw' hsum hsum' hsn hsn' J hmom n
  have ht := p1_test_error_kl_lower_bound_general _ _ hA α₀ β₀ hab h1 h0
  have hm : 0 < 1 - s := by linarith
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (ht.trans hkl)

/-- Converting `x ≤ A n e²` into the sample-size form `n ≥ x / A / e²`. -/
theorem samples_of_bound (A e n x : ℝ) (hA : 0 < A) (he : 0 < e) (h : x ≤ A * n * e ^ 2) :
    x / A / e ^ 2 ≤ n := by
  rw [div_div, div_le_iff₀ (by positivity)]
  linarith [show A * n * e ^ 2 = n * (A * e ^ 2) by ring]

/-- **`prop:passive`(i), finite record.** δ pair: every test with error probabilities
`α₀, β₀` based on `n` passive observations has
`2(1-α₀-β₀)² ≤ 512/(1-s)¹⁰ · κ²C² · n · δ⁴`, `C = 2q/(1-c-δ)³`; so `n = Ω(δ⁻⁴)`. -/
theorem passive_delta_pair_sample_bound (a κ c δ q s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hcd : c + δ < 1) (hq0 : 0 ≤ q) (hs : |a| + κ * (q / (1 - (c + δ))) ≤ s)
    (hs1 : s < 1) (hσ : 0 < σ) (q₀ rate₀ : Fin 1 → ℝ) (q₁ rate₁ : Fin 2 → ℝ)
    (hr₀ : ∀ i, 1 - rate₀ i = c + δ * 0)
    (hr₁ : ∀ i, 1 - rate₁ i = c + δ * ![-1, 1] i)
    (hq₀ : ∀ i, q₀ i * rate₀ i = q) (hq₁ : ∀ i, q₁ i * rate₁ i = q / 2)
    (n : ℕ) (α₀ β₀ : ℝ) (hab : α₀ + β₀ ≤ 1) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : MeasurableSet A) :
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + δ)) ^ 3)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
    2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * κ^2 * C^2 * n * δ^4 := by
  intro g₁ g₀ C h1 h0
  have h := passive_class_sample_bound a κ c δ q s σ hκ hc hδ hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ (fun _ => q / 2) ![-1, 1] (fun _ => q) (fun _ => 0) hr₁ hr₀ hq₁ hq₀
    (fun _ => by positivity) (fun _ => hq0) (by simp; linarith) (by simp)
    (fun i => by fin_cases i <;> simp) (fun _ => by simp) 2
    (fun j hj => by
      interval_cases j <;> (simp [Fin.sum_univ_two]; try ring)) n α₀ β₀ hab A hA h1 h0
  exact h.trans_eq (by simp only [C]; ring)

/-- **`prop:passive`(ii), finite record.** τ pair: every test with error probabilities
`α₀, β₀` based on `n` passive observations has
`2(1-α₀-β₀)² ≤ 512/(1-s)¹⁰ · κ²C² · n · (Δη)⁶`, `C = 2q/(1-c-Δη)⁴`. With `τ` fixed this
is `n = Ω((Δη)⁻⁶) = Ω(τ⁻²(Δη)⁻⁶)` (see the correspondence note on the τ factor). -/
theorem passive_tau_pair_sample_bound (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2)
    (hs : |a| + κ * (q / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) →
    (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) →
    (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) →
    (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) →
    ∀ (n : ℕ) (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
    MeasurableSet A →
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + d)) ^ 4)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
    2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * κ^2 * C^2 * n * d^6 := by
  intro pm pp hr₀ hr₁ hq₀ hq₁ n α₀ β₀ hab A hA g₁ g₀ C h1 h0
  have hpm : 0 ≤ pm := by
    simp only [pm]
    have : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hpp : 0 ≤ pp := by simp only [pp]; positivity
  have hsum1 : pm + pp = 1 := by simp only [pm, pp]; ring
  have hpm1 : pm ≤ 1 := by linarith
  have hpp1 : pp ≤ 1 := by linarith
  have h := passive_class_sample_bound a κ c d q s σ hκ hc hd hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ ![q * pp, q * pm] ![pm, -pp] ![q * pm, q * pp] ![pp, -pm] hr₁ hr₀ hq₁ hq₀
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; nlinarith) (by simp [Fin.sum_univ_two]; nlinarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith) 3
    (fun j hj => by
      interval_cases j <;> (simp [Fin.sum_univ_two]; try ring)) n α₀ β₀ hab A hA h1 h0
  exact h.trans_eq (by simp only [C]; ring)

/-- **Theorem 6.1(i) / `prop:passive`(iii), finite record.** For the `K`-group Gauss and
Gauss–Radau economies, every test based on `n` stationary passive observations with both error
probabilities at most `α < 1/2` needs
`n ≥ 2(1-2α)² (1-s)¹⁰ / (512 κ² C²) · (Δη)^{-(4K-2)}`, `C = 2W/(1-c-Δη)^{2K}`. -/
theorem passive_gauss_radau_sample_bound (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 < d)
    (hcd : c + d < 1) (hW : 0 < W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      (∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1)) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        ∀ (n : ℕ) (α : ℝ), α < 1 / 2 → ∀ (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * K))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ α →
        2 * (1 - 2 * α)^2 * (1 - s)^10 / (512 * κ^2 * C^2) / (d ^ (2 * K - 1))^2 ≤ n := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, _, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, hgap⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, wG, sR, wR, hsGm, hsRm, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, hgap, ?_⟩
  intro q rate q' rate' hr hr' hq hq' n α hα A hA g₁ g₀ C h1 h0
  have hJ : 2 * K - 1 + 1 = 2 * K := by omega
  have h := passive_class_sample_bound a κ c d W s σ hκ hc hd.le hcd hs hs1 hσ
    q rate q' rate' (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW.le (hwGp i).le) (fun i => mul_nonneg hW.le (hwRp i).le)
    (by rw [← Finset.mul_sum, hwGs, mul_one]) (by rw [← Finset.mul_sum, hwRs, mul_one])
    hsGb hsRb (2 * K - 1) (fun j hj => by simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj])
    n α α (by linarith) A hA h1 h0
  simp only [hJ] at h
  have hm : 0 < 1 - s := by linarith
  have hC : 0 < C := by
    have : 0 < 1 - (c + d) := by linarith
    simp only [C]; positivity
  have hA' : (0 : ℝ) < 512 * κ^2 * C^2 / (1 - s)^10 := by positivity
  have h' : 2 * (1 - 2 * α)^2 ≤ 512 * κ^2 * C^2 / (1 - s)^10 * n * (d ^ (2 * K - 1))^2 :=
    calc 2 * (1 - 2 * α)^2 = 2 * (1 - α - α)^2 := by ring
      _ ≤ _ := h
      _ = _ := by simp only [C]; ring
  have := samples_of_bound _ _ _ _ hA' (pow_pos hd _) h'
  calc _ = 2 * (1 - 2 * α)^2 / (512 * κ^2 * C^2 / (1 - s)^10) / (d ^ (2 * K - 1))^2 := by
        field_simp
    _ ≤ _ := this

end FiniteRecord

section Thm54iv

/-- **Theorem 5.4(iv), explicit.** Under the uniform stability condition, the two grid
compositions with `K = L + 1` groups at spacing `d = Δη` are realized as inventory equilibria
with *identical* primitives `D, ā = a* D, κ = κ* D, A = κ* D (1-a*)/V` (the same expressions for
both), positive primitive weights `w, w'` and the equilibrium equations. Every test with both
error probabilities at most `α < 1/2`
* from `N` reset experiments recording `T` taps with Gaussian noise of variance `σ²` needs
  `N ≥ c σ² (Δη)^{-(4K-2)}`, `c = 4(1-2α)²/C_U²`, `C_U = 2κ*²W/((1-c-d)^{2K}(1-s)²)`;
* from `n` consecutive observations of the stationary passive record of the equilibrium price
  (news variance `σ₀`) needs `n ≥ c' (Δη)^{-(4K-2)}`, `c' = 2(1-2α)²(1-s)¹⁰/(512 κ*² C²)`,
  `C = 2W/(1-c-d)^{2K}`. -/
theorem eqreduced_iv_explicit
    (L : ℕ) (as ks c d W s sF2 sX2 σ₀ : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ₀ : 0 < σ₀)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (α : ℝ) (hα : α < 1 / 2) :
    let D := 1 - ks * W / (1 - as)
    let ab := as * D
    let κ := ks * D
    let V := sF2 + ks ^ 2 * sX2
    let A := ks * D * (1 - as) / V
    let w := fun i => (qtilde i * rate i) * (D - (1 - rate i)) / (D - ab)
    let w' := fun i => (qtilde' i * rate' i) * (D - (1 - rate' i)) / (D - ab)
    let CU := 2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)
    let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * L + 2))
    let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    0 < D ∧ (∀ i, 1 - rate i < D) ∧ (∀ i, 1 - rate' i < D) ∧
    (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    D + κ * ∑ i, w i / (D - (1 - rate i)) = 1 ∧
    D + κ * ∑ i, w' i / (D - (1 - rate' i)) = 1 ∧
    κ * (D - ab) = A * V * D ∧
    (∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde rate))
          variance).real Ev ≤ α →
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde' rate'))
          variance).real Evᶜ ≤ α →
        4 * (1 - 2 * α) ^ 2 / CU ^ 2 * (variance : ℝ) / (d ^ (2 * L + 1)) ^ 2 ≤ N) ∧
    (∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet E →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₁ σ₀))).real E ≤ α →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₀ σ₀))).real Eᶜ ≤ α →
        2 * (1 - 2 * α) ^ 2 * (1 - s) ^ 10 / (512 * ks ^ 2 * C ^ 2) / (d ^ (2 * L + 1)) ^ 2 ≤ n) := by
  intro D ab κ V A w w' CU C g₁ g₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hreset⟩ := p1_eqreduced_minimax_lower_bound_uniform
    L as ks c d W s sF2 sX2 N T qtilde rate qtilde' rate' variance hv has0 has1 hks hsF2 hsX2
    hc hd hcd hW hs hs1 hr hr' hq hq'
  have h1cd : 0 < 1 - (c + d) := by linarith
  have hm : 0 < 1 - s := by linarith
  have hCU : 0 < CU := by simp only [CU]; positivity
  have hC : 0 < C := by simp only [C]; positivity
  have hdp : 0 < d ^ (2 * L + 1) := pow_pos hd _
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun Ev hEv e0 e1 => ?_, fun n E hE e1 e0 => ?_⟩
  · have h := hreset α α (by linarith) Ev hEv e0 e1
    have h' : 4 * (1 - 2 * α) ^ 2 / CU ^ 2 * (variance : ℝ) ≤ N * (d ^ (2 * L + 1)) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc 4 * (1 - 2 * α) ^ 2 * (variance : ℝ) = 4 * (variance : ℝ) * (1 - α - α) ^ 2 := by ring
        _ ≤ _ := h
        _ = _ := by simp only [CU]; ring
    rw [div_le_iff₀ (by positivity)]
    exact h'
  · -- the passive record: the grid pair lies in the model class
    have hpow : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    obtain ⟨hodd, heven⟩ := p1_grid_half_weight L
    have hsum : ∑ i : Fin (L + 1), qtilde i * rate i ≤ W := by
      simp only [hq]
      rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L)),
        ← Finset.sum_div, ← Finset.mul_sum, hodd, mul_div_assoc, div_self hpow.ne', mul_one]
    have hsum' : ∑ i : Fin (L + 1), qtilde' i * rate' i ≤ W := by
      simp only [hq']
      rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L)),
        ← Finset.sum_div, ← Finset.mul_sum, heven, mul_div_assoc, div_self hpow.ne', mul_one]
    have hmom : ∀ j, j < 2 * L + 1 →
        ∑ i : Fin (L + 1), qtilde i * rate i * gridNode L (2 * (i : ℕ) + 1) ^ j =
          ∑ i : Fin (L + 1), qtilde' i * rate' i * gridNode L (2 * (i : ℕ)) ^ j := by
      intro j hj
      simp only [hq, hq']
      rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L) *
          gridNode L (2 * i + 1) ^ j),
        Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L) *
          gridNode L (2 * i) ^ j)]
      have hm := p1_grid_matched_moments L j hj
      rw [show (∑ i ∈ Finset.range (L + 1), W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L) *
          gridNode L (2 * i + 1) ^ j) = W / 2 ^ (2 * L) * ∑ i ∈ Finset.range (L + 1),
          ((2 * L + 1).choose (2 * i + 1) : ℝ) * gridNode L (2 * i + 1) ^ j from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring),
        show (∑ i ∈ Finset.range (L + 1), W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L) *
          gridNode L (2 * i) ^ j) = W / 2 ^ (2 * L) * ∑ i ∈ Finset.range (L + 1),
          ((2 * L + 1).choose (2 * i) : ℝ) * gridNode L (2 * i) ^ j from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), hm]
    have h := passive_class_sample_bound as ks c d W s σ₀ hks hc hd.le hcd
      (by rwa [abs_of_pos hks] at hs) hs1 hσ₀ qtilde rate qtilde' rate'
      (fun i => qtilde i * rate i) (fun i => gridNode L (2 * (i : ℕ) + 1))
      (fun i => qtilde' i * rate' i) (fun i => gridNode L (2 * (i : ℕ))) hr hr'
      (fun _ => rfl) (fun _ => rfl)
      (fun i => by rw [hq i]; positivity) (fun i => by rw [hq' i]; positivity) hsum hsum'
      (fun i => p1_gridNode_abs_le L _ (by omega)) (fun i => p1_gridNode_abs_le L _ (by omega))
      (2 * L + 1) hmom n α α (by linarith) E hE e1 e0
    have hA' : (0 : ℝ) < 512 * ks^2 * C^2 / (1 - s)^10 := by positivity
    have h' : 2 * (1 - 2 * α)^2 ≤ 512 * ks^2 * C^2 / (1 - s)^10 * n * (d ^ (2 * L + 1))^2 :=
      calc 2 * (1 - 2 * α)^2 = 2 * (1 - α - α)^2 := by ring
        _ ≤ _ := h
        _ = _ := by simp only [C]; ring
    have := samples_of_bound _ _ _ _ hA' hdp h'
    calc _ = 2 * (1 - 2 * α)^2 / (512 * ks^2 * C^2 / (1 - s)^10) / (d ^ (2 * L + 1))^2 := by
          field_simp
      _ ≤ _ := this

end Thm54iv

end Paper1Revision45
