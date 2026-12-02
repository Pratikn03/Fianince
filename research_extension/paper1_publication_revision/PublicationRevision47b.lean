import PublicationRevision45c

/-!
# Revision 47b: `prop:passive`(ii) uniformly in the weight separation `τ`

Revision 39e/45c prove, for the moment-matched two-group `τ` pair,
`I ≤ 512 κ² (2q/(1-c-Δη)⁴)² (Δη)⁶ / (1-s)¹⁰` (no factor `τ²`) and
`I ≥ (1-s)² κ² (4τ p₋p₊)² (Δη)⁶ / 64` (under a smallness condition that itself depends on `τ`).
The upper bound uses the crude bound `|ΔM_j| ≤ 2W` on every moment gap.

Here every moment gap of the `τ` pair is bounded by its leading gap,
`|ΔM_j| ≤ 4τ p₋p₊ ≤ τ` for every `j` (`tau_pair_moment_gap_le`). With this:

* `kernel_gap_of_moment_bound`, `kernel_gap_l1_of_moment_bound`: the kernel gap of two populations
  whose moment gaps vanish below order `J` and are bounded by `B` at every order is at most
  `B d^J / (1-(|c|+d))^{J+1}` in `ℓ¹`;
* `passive_class_bounds_of_moment_bound`: the class theorem (`I` upper bound, `I` lower bound,
  finite-record KL bound, Pinsker sample bound) with `2W` replaced by `B`;
* `passive_tau_pair_uniform`: for the `τ` pair, with `C = 1/(1-c-Δη)⁴`,
  `I ≤ 512 κ² C² (4τp₋p₊)² (Δη)⁶ / (1-s)¹⁰ ≤ 512 κ² C² τ² (Δη)⁶ / (1-s)¹⁰`,
  `I ≥ (1-s)² κ² (4τ p₋p₊)² (Δη)⁶ / 64` as soon as `κ q C² (Δη)³ ≤ (1-s)²` (a condition that does
  not involve `τ`), `KL(P₁ⁿ‖P₀ⁿ) ≤ 512 κ² C² n τ² (Δη)⁶ / (1-s)¹⁰` for every `n`, and every test
  with error probabilities `α₀, β₀` needs `n ≥ 2(1-α₀-β₀)²(1-s)¹⁰/(512 κ² C²) · τ⁻² (Δη)⁻⁶`.
  All constants are independent of `τ`, `Δη` and `n`.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision47

open Paper1Revision39 Paper1Revision45 Paper1Revision27 Paper1Revision31 CurrentMM Finset

section KernelGap

/-- **Moment-matched kernels with a bound on every moment gap.** If the moments of the two
merged measures agree below order `J` and differ by at most `B` at every order, the kernels
differ at lag `m` by at most `B C(m,J) d^J (|c|+d)^{m-J}`, and not at all below lag `J`. -/
theorem kernel_gap_of_moment_bound {ι κι : Type*} [Fintype ι] [Fintype κι]
    (w s : ι → ℝ) (w' s' : κι → ℝ) (c d B : ℝ) (J : ℕ) (hd : 0 ≤ d)
    (hB : ∀ k, |∑ i, w i * s i ^ k - ∑ i, w' i * s' i ^ k| ≤ B)
    (hmom : ∀ j, j < J → ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j) (m : ℕ) :
    |∑ i, w i * (c + d * s i) ^ m - ∑ i, w' i * (c + d * s' i) ^ m| ≤
      if J ≤ m then B * (m.choose J : ℝ) * d ^ J * (|c| + d) ^ (m - J) else 0 := by
  set ΔM : ℕ → ℝ := fun j => ∑ i, w i * s i ^ j - ∑ i, w' i * s' i ^ j with hΔM
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hexp : ∑ i, w i * (c + d * s i) ^ m - ∑ i, w' i * (c + d * s' i) ^ m =
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) * c ^ (m - k) * d ^ k * ΔM k := by
    rw [p1_population_kernel_expand, p1_population_kernel_expand, ← sum_sub_distrib]
    exact sum_congr rfl (fun k _ => by simp only [hΔM]; ring)
  have hΔ0 : ∀ k, k < J → ΔM k = 0 := fun k hk => by simp only [hΔM]; rw [hmom k hk, sub_self]
  rw [hexp]
  have habs : |∑ k ∈ range (m + 1), (m.choose k : ℝ) * c ^ (m - k) * d ^ k * ΔM k| ≤
      ∑ k ∈ range (m + 1), (if J ≤ k then (m.choose k : ℝ) * |c| ^ (m - k) * d ^ k * B else 0) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => ?_))
    split_ifs with hk
    · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hd, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hB k) (by positivity)
    · rw [hΔ0 k (by omega), mul_zero, abs_zero]
  refine habs.trans ?_
  split_ifs with hJm
  · rw [← sum_range_add_sum_Ico _ (show J ≤ m + 1 by omega)]
    have hz : ∑ k ∈ range J, (if J ≤ k then (m.choose k : ℝ) * |c| ^ (m - k) * d ^ k * B else 0) =
        0 := sum_eq_zero (fun k hk => by rw [ite_eq_right (by have := mem_range.mp hk; omega)])
    rw [hz, zero_add]
    have hs2 : ∑ k ∈ Ico J (m + 1), (if J ≤ k then (m.choose k : ℝ) * |c| ^ (m - k) * d ^ k * B
        else 0) = B * ∑ k ∈ Ico J (m + 1), (m.choose k : ℝ) * |c| ^ (m - k) * d ^ k := by
      rw [mul_sum]
      exact sum_congr rfl (fun k hk => by rw [ite_eq_left (mem_Ico.mp hk).1]; ring)
    rw [hs2]
    calc B * ∑ k ∈ Ico J (m + 1), (m.choose k : ℝ) * |c| ^ (m - k) * d ^ k
        ≤ B * ((m.choose J : ℝ) * d ^ J * (|c| + d) ^ (m - J)) :=
          mul_le_mul_of_nonneg_left (p1_binom_tail _ _ (abs_nonneg c) hd m J hJm) hB0
      _ = B * (m.choose J : ℝ) * d ^ J * (|c| + d) ^ (m - J) := by ring
  · exact le_of_eq (sum_eq_zero (fun k hk => by rw [ite_eq_right (by have := mem_range.mp hk; omega)]))

/-- **Summed over every lag**: the kernels differ by at most `B d^J / (1-(|c|+d))^{J+1}` in `ℓ¹`,
for every horizon `N`. -/
theorem kernel_gap_l1_of_moment_bound {ι κι : Type*} [Fintype ι] [Fintype κι]
    (w s : ι → ℝ) (w' s' : κι → ℝ) (c d B : ℝ) (J : ℕ) (hd : 0 ≤ d) (hcd : |c| + d < 1)
    (hB : ∀ k, |∑ i, w i * s i ^ k - ∑ i, w' i * s' i ^ k| ≤ B)
    (hmom : ∀ j, j < J → ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j) (N : ℕ) :
    ∑ m ∈ range N, |∑ i, w i * (c + d * s i) ^ m - ∑ i, w' i * (c + d * s' i) ^ m| ≤
      B * d ^ J * (1 / (1 - (|c| + d)) ^ (J + 1)) := by
  set lam := |c| + d with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpt := kernel_gap_of_moment_bound w s w' s' c d B J hd hB hmom
  refine (sum_le_sum (fun m _ => hpt m)).trans ?_
  have hsum := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) J
    (show ‖lam‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hl0]; exact hcd)
  have hnn : ∀ n, 0 ≤ ((n + J).choose J : ℝ) * lam ^ n := fun n => by positivity
  have hpart : ∀ M', ∑ n ∈ range M', ((n + J).choose J : ℝ) * lam ^ n ≤ 1 / (1 - lam) ^ (J + 1) :=
    fun M' => hsum.summable.sum_le_tsum _ (fun n _ => hnn n) |>.trans (le_of_eq hsum.tsum_eq)
  have hre : ∑ m ∈ range N, (if J ≤ m then B * (m.choose J : ℝ) * d ^ J * lam ^ (m - J) else 0) =
      B * d ^ J * ∑ n ∈ range (N - J), ((n + J).choose J : ℝ) * lam ^ n := by
    by_cases hNJ : J ≤ N
    · rw [← sum_range_add_sum_Ico _ hNJ]
      have hz : ∑ m ∈ range J, (if J ≤ m then B * (m.choose J : ℝ) * d ^ J * lam ^ (m - J)
          else 0) = 0 :=
        sum_eq_zero (fun m hm => by rw [ite_eq_right (by have := mem_range.mp hm; omega)])
      rw [hz, zero_add, sum_Ico_eq_sum_range, mul_sum]
      refine sum_congr rfl (fun n _ => ?_)
      rw [ite_eq_left (by omega), show J + n - J = n by omega, add_comm J n]
      ring
    · rw [show N - J = 0 by omega, Finset.range_zero, sum_empty, mul_zero]
      exact sum_eq_zero (fun m hm => by rw [ite_eq_right (by have := mem_range.mp hm; omega)])
  rw [hre]
  exact mul_le_mul_of_nonneg_left (hpart _) (by positivity)

end KernelGap

section ClassBounds

variable {T : ℝ} [Fact (0 < T)]

/-- **Model class, with a bound `B` on every moment gap.** For two economies of the class of
Theorem 6.1 whose merged-measure moments agree below order `J`, differ by `G` at order `J`, and
differ by at most `B` at every order, put `E = B d^J/(1-c-d)^{J+1}`. Then
1. `I ≤ 512 (κE)² / (1-s)¹⁰`;
2. if `(κE)² ≤ (1-s)² κ d^J |G| / 2` then `I ≥ (1-s)² (κ d^J G)² / 64`;
3. `KL(P₁ⁿ‖P₀ⁿ) ≤ 512/(1-s)¹⁰ · n · (κE)²` for every record length `n`;
4. every test based on `n` observations with error probabilities `α₀` (under economy 1) and
   `β₀` (under economy 0), `α₀ + β₀ ≤ 1`, has `2(1-α₀-β₀)² ≤ 512/(1-s)¹⁰ · n · (κE)²`.
With `B = 2W` this is Revisions 39c/45c. -/
theorem passive_class_bounds_of_moment_bound {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j)
    (B : ℝ) (hB : ∀ k, |∑ i, w i * sn i ^ k - ∑ i, w' i * sn' i ^ k| ≤ B) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let G := ∑ i, w i * sn i ^ J - ∑ i, w' i * sn' i ^ J
    let E := B * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    I ≤ 512 / (1 - s)^10 * (κ * E)^2 ∧
      ((κ * E)^2 ≤ (1 - s)^2 * (κ * d ^ J * |G|) / 2 →
        (1 - s)^2 / 64 * (κ * d ^ J * G)^2 ≤ I) ∧
      (∀ n : ℕ, klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₁ σ)))
        (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ))) ≤
        ENNReal.ofReal (512 / (1 - s)^10 * n * (κ * E)^2)) ∧
      (∀ (n : ℕ) (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
        MeasurableSet A →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
        2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * n * (κ * E)^2) := by
  intro g₁ g₀ G E I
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
    have h := kernel_gap_l1_of_moment_bound w sn w' sn' c d B J hd hcd' hB hmom N
    rw [abs_of_nonneg hc] at h
    simp only [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h hκ.le
  have hdsum : Summable (fun j => ‖φ₁ j - φ₀ j‖) :=
    (hφ₁.add hφ₀).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hzero : ∀ i, i + 1 < J + 1 → φ₁ i = φ₀ i := by
    intro i hi
    have h := kernel_gap_of_moment_bound w sn w' sn' c d B J hd hB hmom i
    rw [ite_eq_right (by omega), abs_nonpos_iff, sub_eq_zero] at h
    have := hdiff i
    rw [h, sub_self, mul_zero] at this
    linarith
  have hlead : φ₁ J - φ₀ J = κ * d ^ J * G := by
    rw [hdiff, p1_population_kernel_expand, p1_population_kernel_expand, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
        rw [← mul_sub, hmom k (Finset.mem_range.mp hk), sub_self, mul_zero])]
    simp only [G, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
    ring
  have hbnd := ar_whittle_rate_bounds (T := T) φ₀ g₀ φ₁ g₁ (1 - s) σ hm hσ hφ₀ hψ₀ hφ₁ hψ₁
    (by linarith) (by linarith) hψ₀0 hψ₁0 hrec₀ hrec₁ (J + 1) (by omega) hzero
  simp only [Nat.add_sub_cancel] at hbnd
  obtain ⟨-, hsq'⟩ := tsum_sq_le_sq_tsum' (fun j => φ₁ j - φ₀ j) hdsum
  have hL0 : 0 ≤ ∑' j, ‖φ₁ j - φ₀ j‖ := tsum_nonneg fun _ => norm_nonneg _
  have h2 : (∑' j, (φ₁ j - φ₀ j)^2) ≤ (κ * E)^2 := hsq'.trans (pow_le_pow_left₀ hL0 hL 2)
  have hkl : ∀ n : ℕ, klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ))) ≤
      ENNReal.ofReal (512 / (1 - s)^10 * n * (κ * E)^2) := by
    intro n
    have hkl0 := stationary_ar_record_kl_le φ₁ g₁ φ₀ g₀ (1 - s) σ hm hσ hφ₁ hψ₁ hφ₀ hψ₀
      (by linarith) (by linarith) hψ₁0 hψ₀0 hrec₁ hrec₀ n
    refine hkl0.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc0 : 0 ≤ 512 / (1 - s)^10 * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0]
  refine ⟨hbnd.2.2.trans (mul_le_mul_of_nonneg_left h2 (by positivity)), fun hsmall => ?_, hkl,
    fun n α₀ β₀ hab A hA h1 h0 => ?_⟩
  · have h := hbnd.2.1 (by
      rw [hlead]
      calc _ ≤ (κ * E)^2 := pow_le_pow_left₀ hL0 hL 2
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg (pow_nonneg hd _)]
          linarith [hsmall])
    rw [hlead] at h
    exact h
  · have ht := p1_test_error_kl_lower_bound_general _ _ hA α₀ β₀ hab h1 h0
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (ht.trans (hkl n))

end ClassBounds

section TauPair

/-- For `0 ≤ x ≤ y` with `x + y ≤ 1`, `0 ≤ y^j - x^j ≤ y - x` for every `j`. -/
theorem pow_sub_pow_le_sub (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hs : x + y ≤ 1) :
    ∀ j : ℕ, 0 ≤ y ^ j - x ^ j ∧ y ^ j - x ^ j ≤ y - x := by
  intro j
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [pow_zero, sub_self]
    linarith
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    have hy : 0 ≤ y := hx.trans hxy
    have hx1 : x ≤ 1 := by linarith
    have hxj : 0 ≤ x ^ j := pow_nonneg hx j
    have e : y ^ (j + 1) - x ^ (j + 1) = y * (y ^ j - x ^ j) + x ^ j * (y - x) := by ring
    rw [e]
    refine ⟨add_nonneg (mul_nonneg hy h0) (mul_nonneg hxj (sub_nonneg.mpr hxy)), ?_⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp
    · have hxjx : x ^ j ≤ x := by
        calc x ^ j = x * x ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1) hx
          _ = x := mul_one x
      nlinarith [mul_le_mul_of_nonneg_left h1 hy, mul_le_mul_of_nonneg_right hxjx (sub_nonneg.mpr hxy),
        mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxy)]

/-- **Every moment gap of the `τ` pair is bounded by the leading one.** With `p∓ = 1/2 ∓ τ/q`,
economy 1 (`w = (q p₊, q p₋)` at `s = (p₋, -p₊)`) and economy 0 (`w = (q p₋, q p₊)` at
`s = (p₊, -p₋)`) satisfy `|ΔM_k| ≤ 4τ p₋ p₊` for every `k`, and `4τ p₋p₊ ≤ τ`. -/
theorem tau_pair_moment_gap_le (q τ : ℝ) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2) (k : ℕ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    |∑ i : Fin 2, ![q * pp, q * pm] i * ![pm, -pp] i ^ k -
        ∑ i : Fin 2, ![q * pm, q * pp] i * ![pp, -pm] i ^ k| ≤ 4 * τ * pm * pp ∧
      4 * τ * pm * pp ≤ τ := by
  intro pm pp
  have htq : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
  have htq0 : 0 ≤ τ / q := div_nonneg hτ hq.le
  have hpm : 0 ≤ pm := by simp only [pm]; linarith
  have hpp : 0 ≤ pp := by simp only [pp]; linarith
  have hsum1 : pm + pp = 1 := by simp only [pm, pp]; ring
  have hle : pm ≤ pp := by simp only [pm, pp]; linarith
  have hdiff : pp - pm = 2 * τ / q := by simp only [pm, pp]; ring
  have hprod : 4 * pm * pp ≤ 1 := by nlinarith [sq_nonneg (pp - pm)]
  refine ⟨?_, by nlinarith [mul_le_mul_of_nonneg_left hprod hτ]⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, mul_one]
    have : q * pp + q * pm - (q * pm + q * pp) = 0 := by ring
    rw [this, abs_zero]
    positivity
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : q * pp * pm ^ (j + 1) + q * pm * (-pp) ^ (j + 1) -
        (q * pm * pp ^ (j + 1) + q * pp * (-pm) ^ (j + 1)) =
        q * pm * pp * ((1 + (-1) ^ j) * (pm ^ j - pp ^ j)) := by
      rw [neg_pow pp, neg_pow pm]
      ring
    rw [e]
    obtain ⟨h0, h1⟩ := pow_sub_pow_le_sub pm pp hpm hle hsum1.le j
    have hsgn : |1 + (-1 : ℝ) ^ j| ≤ 2 := by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
    have hqpp : 0 ≤ q * pm * pp := by positivity
    rw [abs_mul, abs_of_nonneg hqpp, abs_mul, abs_sub_comm, abs_of_nonneg h0]
    calc q * pm * pp * (|1 + (-1 : ℝ) ^ j| * (pp ^ j - pm ^ j))
        ≤ q * pm * pp * (2 * (2 * τ / q)) := by
          apply mul_le_mul_of_nonneg_left _ hqpp
          rw [← hdiff]
          exact mul_le_mul hsgn h1 h0 (by norm_num)
      _ = 4 * τ * pm * pp * (q / q) := by ring
      _ = 4 * τ * pm * pp := by rw [div_self hq.ne', mul_one]

variable {T : ℝ} [Fact (0 < T)]

/-- **`prop:passive`(ii), uniformly in `τ`.** For the moment-matched `τ` pair at spacing `Δη = d`,
with `p∓ = 1/2 ∓ τ/q` and `C = 1/(1-c-d)⁴`:
1. `I ≤ 512/(1-s)¹⁰ · κ² C² (4τp₋p₊)² d⁶ ≤ 512/(1-s)¹⁰ · κ² C² τ² d⁶`;
2. if `κ q C² d³ ≤ (1-s)²` (no `τ`), then `I ≥ (1-s)²/64 · κ² (4τp₋p₊)² d⁶`;
3. `KL(P₁ⁿ‖P₀ⁿ) ≤ 512/(1-s)¹⁰ · κ² C² · n · τ² d⁶` for every record length `n`;
4. every test based on `n` passive observations with error probabilities `α₀, β₀`
   (`α₀ + β₀ ≤ 1`) satisfies `2(1-α₀-β₀)² ≤ 512/(1-s)¹⁰ · κ² C² · n · τ² d⁶`, and, for `τ, d > 0`,
   `n ≥ 2(1-α₀-β₀)²(1-s)¹⁰/(512 κ² C²) · τ⁻² d⁻⁶`.
None of the constants depends on `τ`, `d` or `n`. -/
theorem passive_tau_pair_uniform (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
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
    let C := 1 / (1 - (c + d)) ^ 4
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * (4 * τ * pm * pp)^2 * d^6 ∧
      I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * τ^2 * d^6 ∧
      (κ * q * C^2 * d^3 ≤ (1 - s)^2 →
        (1 - s)^2 / 64 * κ^2 * (4 * τ * pm * pp)^2 * d^6 ≤ I) ∧
      (∀ n : ℕ, klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₁ σ)))
        (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ))) ≤
        ENNReal.ofReal (512 / (1 - s)^10 * κ^2 * C^2 * n * τ^2 * d^6)) ∧
      (∀ (n : ℕ) (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
        MeasurableSet A →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
        2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * κ^2 * C^2 * n * τ^2 * d^6 ∧
        (0 < τ → 0 < d →
          2 * (1 - α₀ - β₀)^2 * (1 - s)^10 / (512 * κ^2 * C^2) / τ^2 / d^6 ≤ n)) := by
  intro pm pp hr₀ hr₁ hq₀ hq₁ g₁ g₀ C I
  have htq : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
  have hpm : 0 ≤ pm := by simp only [pm]; linarith
  have hpp : 0 ≤ pp := by simp only [pp]; positivity
  have hsum1 : pm + pp = 1 := by simp only [pm, pp]; ring
  have hpm1 : pm ≤ 1 := by linarith
  have hpp1 : pp ≤ 1 := by linarith
  set G := 4 * τ * pm * pp with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hgap := fun k => (tau_pair_moment_gap_le q τ hq hτ hτq k).1
  have hGτ : G ≤ τ := (tau_pair_moment_gap_le q τ hq hτ hτq 0).2
  have hm : 0 < 1 - s := by linarith
  have hcd0 : 0 < 1 - (c + d) := by linarith
  have h := passive_class_bounds_of_moment_bound (T := T) a κ c d q s σ hκ hc hd hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ ![q * pp, q * pm] ![pm, -pp] ![q * pm, q * pp] ![pp, -pm] hr₁ hr₀ hq₁ hq₀
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; nlinarith) (by simp [Fin.sum_univ_two]; nlinarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith) 3
    (fun j hj => by
      interval_cases j <;> (simp [Fin.sum_univ_two]; try ring)) G hgap
  obtain ⟨hup, hlow, hkl, htest⟩ := h
  -- the leading gap
  have hlead : (∑ i : Fin 2, ![q * pp, q * pm] i * ![pm, -pp] i ^ 3 -
      ∑ i : Fin 2, ![q * pm, q * pp] i * ![pp, -pm] i ^ 3) = -G := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpq : pp - pm = 2 * τ / q := by simp only [pm, pp]; ring
    have : q * pp * pm ^ 3 + q * pm * (-pp) ^ 3 - (q * pm * pp ^ 3 + q * pp * (-pm) ^ 3) =
        -(2 * q * pm * pp * (pp - pm) * (pp + pm)) := by ring
    rw [this, hpq, add_comm pp pm, hsum1, hGdef]
    field_simp
    ring
  rw [hlead] at hlow
  have hE : κ * (G * d ^ 3 * (1 / (1 - (c + d)) ^ (3 + 1))) = κ * C * G * d ^ 3 := by
    simp only [C]; ring
  rw [hE] at hup hlow hkl htest
  have hC0 : 0 ≤ C := by simp only [C]; positivity
  have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
  -- (κ C G d³)² ≤ κ² C² τ² d⁶
  have hsqτ : (κ * C * G * d ^ 3)^2 ≤ κ^2 * C^2 * τ^2 * d^6 := by
    have h1 : κ * C * G * d ^ 3 ≤ κ * C * τ * d ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ hd3
      exact mul_le_mul_of_nonneg_left hGτ (mul_nonneg hκ.le hC0)
    have h0 : 0 ≤ κ * C * G * d ^ 3 := by positivity
    calc (κ * C * G * d ^ 3)^2 ≤ (κ * C * τ * d ^ 3)^2 := pow_le_pow_left₀ h0 h1 2
      _ = κ^2 * C^2 * τ^2 * d^6 := by ring
  have hup1 : I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * G^2 * d^6 :=
    hup.trans_eq (by ring)
  have hup2 : I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * τ^2 * d^6 := by
    refine hup.trans ?_
    have := mul_le_mul_of_nonneg_left hsqτ (show (0 : ℝ) ≤ 512 / (1 - s)^10 by positivity)
    linarith
  refine ⟨hup1, hup2, fun hsmall => ?_, fun n => ?_, fun n α₀ β₀ hab A hA h1 h0 => ?_⟩
  · -- lower bound with a τ-free smallness condition
    have hcond : (κ * C * G * d ^ 3)^2 ≤ (1 - s)^2 * (κ * d ^ 3 * |-G|) / 2 := by
      rw [abs_neg, abs_of_nonneg hG0]
      have hGq : G ≤ q / 2 := by linarith
      have hk : κ * G * C^2 * d^3 ≤ κ * (q / 2) * C^2 * d^3 := by
        apply mul_le_mul_of_nonneg_right _ hd3
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg C)
        exact mul_le_mul_of_nonneg_left hGq hκ.le
      have hk2 : κ * G * C^2 * d^3 ≤ (1 - s)^2 / 2 := by linarith [hk, hsmall]
      have hpos : 0 ≤ κ * d ^ 3 * G := by positivity
      calc (κ * C * G * d ^ 3)^2 = (κ * d ^ 3 * G) * (κ * G * C^2 * d^3) := by ring
        _ ≤ (κ * d ^ 3 * G) * ((1 - s)^2 / 2) := mul_le_mul_of_nonneg_left hk2 hpos
        _ = _ := by ring
    have := hlow hcond
    calc _ = (1 - s)^2 / 64 * (κ * d ^ 3 * -G)^2 := by ring
      _ ≤ I := this
  · refine (hkl n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hc0 : 0 ≤ 512 / (1 - s)^10 * (n : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsqτ hc0
    calc 512 / (1 - s)^10 * n * (κ * C * G * d ^ 3)^2
        ≤ 512 / (1 - s)^10 * n * (κ^2 * C^2 * τ^2 * d^6) := this
      _ = _ := by ring
  · have ht := htest n α₀ β₀ hab A hA h1 h0
    have hc0 : 0 ≤ 512 / (1 - s)^10 * (n : ℝ) := by positivity
    have hb : 2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * κ^2 * C^2 * n * τ^2 * d^6 := by
      refine ht.trans ?_
      have := mul_le_mul_of_nonneg_left hsqτ hc0
      calc 512 / (1 - s)^10 * n * (κ * C * G * d ^ 3)^2
          ≤ 512 / (1 - s)^10 * n * (κ^2 * C^2 * τ^2 * d^6) := this
        _ = _ := by ring
    refine ⟨hb, fun hτ0 hd0 => ?_⟩
    have hCpos : 0 < C := by simp only [C]; positivity
    have hY : 0 < 512 * κ^2 * C^2 * τ^2 * d^6 / (1 - s)^10 := by positivity
    have hb' : 2 * (1 - α₀ - β₀)^2 ≤ n * (512 * κ^2 * C^2 * τ^2 * d^6 / (1 - s)^10) := by
      calc _ ≤ _ := hb
        _ = _ := by ring
    have hfin := (div_le_iff₀ hY).mpr hb'
    have hm10 : (1 - s)^10 ≠ 0 := by positivity
    have hC2 : 512 * κ^2 * C^2 ≠ 0 := by positivity
    have hτ2 : τ^2 ≠ 0 := by positivity
    have hd6 : d^6 ≠ 0 := by positivity
    calc 2 * (1 - α₀ - β₀)^2 * (1 - s)^10 / (512 * κ^2 * C^2) / τ^2 / d^6
        = 2 * (1 - α₀ - β₀)^2 / (512 * κ^2 * C^2 * τ^2 * d^6 / (1 - s)^10) := by
          field_simp
      _ ≤ (n : ℝ) := hfin

/-- **Two-sided, uniformly in `τ ≤ q/4`.** On `0 ≤ τ ≤ q/4` the factor `4p₋p₊` is at least `3/4`,
so under the `τ`-free smallness condition
`(1-s)²κ² (9/16) τ² d⁶ / 64 ≤ I ≤ 512 κ² C² τ² d⁶ / (1-s)¹⁰`: `I = Θ(τ² (Δη)⁶)` with constants
independent of `τ` and `Δη`. (Near `τ = q/2` the lower constant must degenerate, since
`p₋ → 0`; the exact factor is `(4τp₋p₊)²`.) -/
theorem passive_tau_pair_two_sided (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq4 : τ ≤ q / 4)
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
    let C := 1 / (1 - (c + d)) ^ 4
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * τ^2 * d^6 ∧
      (κ * q * C^2 * d^3 ≤ (1 - s)^2 →
        (1 - s)^2 / 64 * κ^2 * (9 / 16) * τ^2 * d^6 ≤ I) := by
  intro pm pp hr₀ hr₁ hq₀ hq₁ g₁ g₀ C I
  have hτq : τ < q / 2 := by linarith
  have h := passive_tau_pair_uniform (T := T) a κ c d q τ s σ hκ hc hd hcd hq hτ hτq hs hs1 hσ
    q₀ rate₀ q₁ rate₁ hr₀ hr₁ hq₀ hq₁
  obtain ⟨-, hup, hlow, -, -⟩ := h
  refine ⟨hup, fun hsmall => ?_⟩
  have hl := hlow hsmall
  have htq : τ / q ≤ 1 / 4 := by rw [div_le_iff₀ hq]; linarith
  have htq0 : 0 ≤ τ / q := div_nonneg hτ hq.le
  have hpp : 4 * pm * pp ≥ 3 / 4 := by
    simp only [pm, pp]
    nlinarith
  have hG : (3 / 4 * τ) ^ 2 ≤ (4 * τ * pm * pp) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hc0 : 0 ≤ (1 - s)^2 / 64 * κ^2 * d^6 := by positivity
  have := mul_le_mul_of_nonneg_left hG hc0
  calc (1 - s)^2 / 64 * κ^2 * (9 / 16) * τ^2 * d^6 = (1 - s)^2 / 64 * κ^2 * d^6 * (3 / 4 * τ) ^ 2 := by
        ring
    _ ≤ (1 - s)^2 / 64 * κ^2 * d^6 * (4 * τ * pm * pp) ^ 2 := this
    _ = (1 - s)^2 / 64 * κ^2 * (4 * τ * pm * pp)^2 * d^6 := by ring
    _ ≤ I := hl

/-- **Satisfiability of the `τ`-pair hypotheses.** For any `c`, `d ≥ 0` with `c + d < 1`, `q > 0`,
`0 ≤ τ < q/2`, rates and weights solving the four structural hypotheses exist (and the rates are
positive). The scalar hypotheses hold, e.g., for `a = 0`, `κ = 1`, `c = d = q = 1/10`, `s = 1/8`,
`σ = 1`, and the `τ`-free smallness condition holds for all small `d`. -/
theorem tau_pair_hypotheses_exist (c d q τ : ℝ) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    ∃ q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ,
      (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) ∧ (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) ∧
      (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) ∧ (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) ∧
      (∀ i, 0 < rate₀ i) ∧ (∀ i, 0 < rate₁ i) := by
  intro pm pp
  have htq : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
  have htq0 : 0 ≤ τ / q := div_nonneg hτ hq.le
  have hpm : 0 ≤ pm := by simp only [pm]; linarith
  have hpp : 0 ≤ pp := by simp only [pp]; linarith
  have hpm1 : pm ≤ 1 := by simp only [pm]; linarith
  have hpp1 : pp ≤ 1 := by simp only [pp]; linarith
  set r₀ : Fin 2 → ℝ := fun i => 1 - (c + d * ![pp, -pm] i)
  set r₁ : Fin 2 → ℝ := fun i => 1 - (c + d * ![pm, -pp] i)
  have hr₀ : ∀ i, 0 < r₀ i := by
    intro i; fin_cases i <;> simp [r₀] <;> nlinarith
  have hr₁ : ∀ i, 0 < r₁ i := by
    intro i; fin_cases i <;> simp [r₁] <;> nlinarith
  refine ⟨fun i => ![q * pm, q * pp] i / r₀ i, r₀, fun i => ![q * pp, q * pm] i / r₁ i, r₁,
    fun i => by simp [r₀], fun i => by simp [r₁], fun i => ?_, fun i => ?_, hr₀, hr₁⟩
  · exact div_mul_cancel₀ _ (hr₀ i).ne'
  · exact div_mul_cancel₀ _ (hr₁ i).ne'

/-- The scalar hypotheses of `passive_tau_pair_uniform` are satisfiable, with the
`τ`-free smallness condition, at `a = 0`, `κ = 1`, `c = q = 1/10`, `d = 1/20`, `s = 1/8`. -/
theorem tau_pair_scalar_hypotheses_example :
    let a : ℝ := 0
    let κ : ℝ := 1
    let c : ℝ := 1 / 10
    let d : ℝ := 1 / 20
    let q : ℝ := 1 / 10
    let s : ℝ := 1 / 8
    0 < κ ∧ 0 ≤ c ∧ 0 ≤ d ∧ c + d < 1 ∧ 0 < q ∧ |a| + κ * (q / (1 - (c + d))) ≤ s ∧ s < 1 ∧
      κ * q * (1 / (1 - (c + d)) ^ 4) ^ 2 * d ^ 3 ≤ (1 - s) ^ 2 := by
  intro a κ c d q s
  simp only [a, κ, c, d, q, s]
  norm_num

end TauPair

end Paper1Revision47
