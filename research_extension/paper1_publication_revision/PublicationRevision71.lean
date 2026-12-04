import PublicationRevision63
import PublicationRevision47b

/-!
# Paper 1, revision 71: Lemma S7.2 (`lem:nongauss`), the transfer to every moment-matched pair

Online Supplement, Lemma `lem:nongauss`: "`KL(P_1^T ‖ P_0^T) ≤ 2σ² C_f KL(Q_1^T ‖ Q_0^T)`, so every passive lower
bound proved here for Gaussian news from such records holds for `f` with the constant multiplied by `2σ² C_f`."

Revision 63 proves the passive lower bound under news `f` for two closed loops with a given `ℓ¹` kernel gap
(`nongauss_passive_closed_loop`) and for the `K`-group hard pair. The registers listed "the same transfer for the
other passive bounds, each from its kernel gap" as proved on paper only. The passive lower bounds of Theorem
`prop:passive` compare two populations whose merged measures share their first moments. This file proves the
transfer for every such pair, with any numbers of groups, and names the incidence pair of Theorem
`prop:passive`(ii):

* `popTaps`, `popTaps_l1`: the kernel `k_m = ∑_i w_i (c + d s_i)^m` of a finite population with memories
  `c + d s_i`, `|s_i| ≤ 1`, has `‖k‖₁ ≤ ∑_i |w_i| / (1 - (|c| + d))`;
* `nongauss_passive_moment_matched`: two populations (any numbers of groups) whose rescaled moments agree below
  order `J` and differ by at most `B` at every order, in closed loops with the same `(a, κ)` and the market at rest
  at date `0`. Under news `f`, every test from the passive record `x_1, …, x_T` with errors `α, β` has
  `2 (1 - α - β)² ≤ C_f T σ² κ² E² / (1 - ρ)²`, `E = B d^J / (1 - (|c| + d))^(J+1)`;
* `nongauss_passive_moment_matched_length`: so `T ≥ c₀ d^(-2J)`, with
  `c₀ = 2 (1 - α - β)² (1 - ρ)² (1 - (|c| + d))^(2J+2) / (C_f σ² κ² B²)`. The `K`-group pair is `J = 2K - 1`,
  `B = 2W`;
* `tau_pair_moments`, `nongauss_passive_tau_pair`, `nongauss_passive_tau_pair_length`: the two-group pair of
  Theorem `prop:passive`(ii) with weight separation `τ` (`J = 3`, `B = τ`): `T ≥ c₀ τ⁻² (Δη)⁻⁶` under news `f`,
  with `c₀` free of `τ` and `Δη`.
-/

namespace Paper1Revision71

open MeasureTheory ProbabilityTheory InformationTheory Finset CurrentMM Paper1Revision53a Paper1Revision53c
  Paper1Revision63 Paper1Revision47
open scoped ENNReal NNReal

/-- The kernel taps of a finite population with weights `w` and memories `c + d s_i`. -/
def popTaps {ι : Type*} [Fintype ι] (w s : ι → ℝ) (c d : ℝ) : ℕ → ℝ :=
  fun m => ∑ i, w i * (c + d * s i) ^ m

/-- `‖k‖₁ ≤ ∑_i |w_i| / (1 - (|c| + d))` when `|s_i| ≤ 1`. -/
theorem popTaps_l1 {ι : Type*} [Fintype ι] (w s : ι → ℝ) (c d : ℝ) (hd : 0 ≤ d) (hcd : |c| + d < 1)
    (hs : ∀ i, |s i| ≤ 1) (N : ℕ) :
    ∑ m ∈ range N, |popTaps w s c d m| ≤ (∑ i, |w i|) / (1 - (|c| + d)) := by
  have hx0 : 0 ≤ |c| + d := by positivity
  have h1x : 0 < 1 - (|c| + d) := by linarith
  have hnode : ∀ i, |c + d * s i| ≤ |c| + d := fun i => by
    have h1 : |d * s i| ≤ d := by
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_of_le_one_right hd (hs i)
    have h2 := abs_add_le c (d * s i)
    linarith
  have hgeom : ∑ m ∈ range N, (|c| + d) ^ m ≤ 1 / (1 - (|c| + d)) := by
    rw [le_div_iff₀ h1x, geom_sum_mul_neg]
    linarith [pow_nonneg hx0 N]
  have hpt : ∀ m, |popTaps w s c d m| ≤ (∑ i, |w i|) * (|c| + d) ^ m := by
    intro m
    unfold popTaps
    calc |∑ i, w i * (c + d * s i) ^ m| ≤ ∑ i, |w i * (c + d * s i) ^ m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| * (|c| + d) ^ m := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hnode i) m) (abs_nonneg _)
      _ = (∑ i, |w i|) * (|c| + d) ^ m := by rw [sum_mul]
  calc ∑ m ∈ range N, |popTaps w s c d m| ≤ ∑ m ∈ range N, (∑ i, |w i|) * (|c| + d) ^ m :=
        sum_le_sum fun m _ => hpt m
    _ = (∑ i, |w i|) * ∑ m ∈ range N, (|c| + d) ^ m := by rw [mul_sum]
    _ ≤ (∑ i, |w i|) * (1 / (1 - (|c| + d))) :=
        mul_le_mul_of_nonneg_left hgeom (sum_nonneg fun i _ => abs_nonneg _)
    _ = (∑ i, |w i|) / (1 - (|c| + d)) := by ring

/-- **The passive lower bound under news `f` for a moment-matched pair.** Two finite populations with memories
`c + d s_i` and `c + d s'_j` (`|s_i| ≤ 1`), whose rescaled moments `∑ w_i s_i^k` agree for `k < J` and differ by at
most `B` for every `k`; common `(a, κ)` with `|a| + |κ| ∑|w_i| / (1 - (|c| + d)) ≤ ρ < 1`; market at rest at date
`0`. Every test from the passive record `x_1, …, x_T` with errors `α, β` has
`2 (1 - α - β)² ≤ C_f T σ² κ² E² / (1 - ρ)²`, `E = B d^J / (1 - (|c| + d))^(J+1)`. -/
theorem nongauss_passive_moment_matched (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    {ι κι : Type*} [Fintype ι] [Fintype κι] (w s : ι → ℝ) (w' s' : κι → ℝ) (c d B : ℝ) (J : ℕ)
    (hd : 0 ≤ d) (hcd : |c| + d < 1) (hs : ∀ i, |s i| ≤ 1)
    (hB : ∀ k, |∑ i, w i * s i ^ k - ∑ i, w' i * s' i ^ k| ≤ B)
    (hmom : ∀ j, j < J → ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j)
    (a κc ρ : ℝ) (hρ : |a| + |κc| * ((∑ i, |w i|) / (1 - (|c| + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps w s c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps w' s' c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤
      Cf * T * (σ2 * (κc * (B * d ^ J / (1 - (|c| + d)) ^ (J + 1))) ^ 2 / (1 - ρ) ^ 2) := by
  have h := nongauss_passive_closed_loop ν σ2 hσ hint h1 h2 Cf hCf hloc a κc (popTaps w' s' c d)
    (popTaps w s c d) 0 0 ((∑ i, |w i|) / (1 - (|c| + d))) ρ
    (B * d ^ J * (1 / (1 - (|c| + d)) ^ (J + 1))) (fun _ => by simp)
    (popTaps_l1 w s c d hd hcd hs) hρ hρ1
    (fun N => kernel_gap_l1_of_moment_bound w s w' s' c d B J hd hcd hB hmom N) T A hA α β hab hα hβ
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have heq : ((Real.sqrt σ2 + 0) / (1 - ρ) * (|κc| * (B * d ^ J * (1 / (1 - (|c| + d)) ^ (J + 1))))) ^ 2 =
      σ2 * (κc * (B * d ^ J / (1 - (|c| + d)) ^ (J + 1))) ^ 2 / (1 - ρ) ^ 2 := by
    rw [add_zero, mul_pow, div_pow, Real.sq_sqrt hσ0, mul_pow, mul_pow, sq_abs]
    field_simp
  rw [heq] at h
  exact h

/-- **Record length for a moment-matched pair under news `f`**: `T ≥ c₀ d^(-2J)`, with
`c₀ = 2 (1 - α - β)² (1 - ρ)² (1 - (|c| + d))^(2J+2) / (C_f σ² κ² B²)`. -/
theorem nongauss_passive_moment_matched_length (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0)
    (hσ : σ2 ≠ 0) (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0)
    (h2 : ∫ e, e ^ 2 ∂ν = σ2) (Cf : ℝ) (hCf : 0 < Cf)
    (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    {ι κι : Type*} [Fintype ι] [Fintype κι] (w s : ι → ℝ) (w' s' : κι → ℝ) (c d B : ℝ) (J : ℕ)
    (hd : 0 < d) (hcd : |c| + d < 1) (hs : ∀ i, |s i| ≤ 1) (hB0 : 0 < B)
    (hB : ∀ k, |∑ i, w i * s i ^ k - ∑ i, w' i * s' i ^ k| ≤ B)
    (hmom : ∀ j, j < J → ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j)
    (a κc ρ : ℝ) (hκ : κc ≠ 0) (hρ : |a| + |κc| * ((∑ i, |w i|) / (1 - (|c| + d))) ≤ ρ) (hρ1 : ρ < 1)
    (T : ℕ) (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps w s c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps w' s' c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * (1 - (|c| + d)) ^ (2 * J + 2) / (Cf * σ2 * κc ^ 2 * B ^ 2) /
      d ^ (2 * J) ≤ T := by
  have h := nongauss_passive_moment_matched ν σ2 hσ hint h1 h2 Cf hCf.le hloc w s w' s' c d B J hd.le hcd hs
    hB hmom a κc ρ hρ hρ1 T A hA α β hab hα hβ
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne hσ0 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  set X : ℝ := 1 - (|c| + d) with hX
  have h1x : 0 < X := by rw [hX]; linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hκ2 : 0 < κc ^ 2 := by positivity
  have hXpow : X ^ (2 * J + 2) = (X ^ (J + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  have hdpow : d ^ (2 * J) = (d ^ J) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), hXpow, hdpow]
  have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ (1 - ρ) ^ 2 * (X ^ (J + 1)) ^ 2 by positivity)
  have h5 : Cf * T * (σ2 * (κc * (B * d ^ J / X ^ (J + 1))) ^ 2 / (1 - ρ) ^ 2) *
      ((1 - ρ) ^ 2 * (X ^ (J + 1)) ^ 2) = T * (d ^ J) ^ 2 * (Cf * σ2 * κc ^ 2 * B ^ 2) := by
    field_simp
  linarith

/-- The moments of the two members of the `τ` pair agree below order three, and their gaps are at most `τ`. -/
theorem tau_pair_moments (q τ : ℝ) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2) :
    (∀ k, |∑ i : Fin 2, ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] i * ![1 / 2 - τ / q, -(1 / 2 + τ / q)] i ^ k -
        ∑ i : Fin 2, ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)] i * ![1 / 2 + τ / q, -(1 / 2 - τ / q)] i ^ k| ≤
        τ) ∧
    (∀ j, j < 3 →
      ∑ i : Fin 2, ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] i * ![1 / 2 - τ / q, -(1 / 2 + τ / q)] i ^ j =
        ∑ i : Fin 2, ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)] i * ![1 / 2 + τ / q, -(1 / 2 - τ / q)] i ^ j) := by
  refine ⟨fun k => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := tau_pair_moment_gap_le q τ hq hτ hτq k
    exact h1.trans h2
  · interval_cases j <;> simp [Fin.sum_univ_two] <;> ring

/-- **The incidence pair of Theorem `prop:passive`(ii) under news `f`.** Two two-group populations with total
weight `q`, memories `c + d p₋, c - d p₊` and `c + d p₊, c - d p₋` (`p∓ = 1/2 ∓ τ/q`) and weights `q p₊, q p₋` and
`q p₋, q p₊`: every test from the passive record with errors `α, β` has
`2 (1 - α - β)² ≤ C_f T σ² κ² τ² d⁶ / ((1 - (c + d))⁸ (1 - ρ)²)`. -/
theorem nongauss_passive_tau_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (a κc c d q τ ρ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ)
    (hτq : τ < q / 2) (hρ : |a| + |κc| * (q / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)]
      ![1 / 2 - τ / q, -(1 / 2 + τ / q)] c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)]
      ![1 / 2 + τ / q, -(1 / 2 - τ / q)] c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * (σ2 * (κc * (τ * d ^ 3 / (1 - (c + d)) ^ 4)) ^ 2 / (1 - ρ) ^ 2) := by
  obtain ⟨hB, hmom⟩ := tau_pair_moments q τ hq hτ hτq
  have htq0 : 0 ≤ τ / q := div_nonneg hτ hq.le
  have htq : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
  have hs : ∀ i : Fin 2, |![1 / 2 - τ / q, -(1 / 2 + τ / q)] i| ≤ 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_le]; constructor <;> linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_le]; constructor <;> linarith
  have hsum : ∑ i : Fin 2, |![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] i| = q := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
    ring
  have hρ' : |a| + |κc| * ((∑ i : Fin 2, |![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] i|) /
      (1 - (|c| + d))) ≤ ρ := by
    rw [hsum, abs_of_nonneg hc]; exact hρ
  have h := nongauss_passive_moment_matched ν σ2 hσ hint h1 h2 Cf hCf hloc
    ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] ![1 / 2 - τ / q, -(1 / 2 + τ / q)]
    ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)] ![1 / 2 + τ / q, -(1 / 2 - τ / q)] c d τ 3 hd
    (by rw [abs_of_nonneg hc]; exact hcd) hs hB hmom a κc ρ hρ' hρ1 T A hA α β hab hα hβ
  rw [abs_of_nonneg hc] at h
  exact h

/-- **Record length on the incidence pair under news `f`**: `T ≥ c₀ τ⁻² (Δη)⁻⁶`, with
`c₀ = 2 (1 - α - β)² (1 - ρ)² (1 - (c + d))⁸ / (C_f σ² κ²)`, free of `τ` and of `d = Δη`. -/
theorem nongauss_passive_tau_pair_length (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 < Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (a κc c d q τ ρ : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 < τ)
    (hτq : τ < q / 2) (hκ : κc ≠ 0) (hρ : |a| + |κc| * (q / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)]
      ![1 / 2 - τ / q, -(1 / 2 + τ / q)] c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)]
      ![1 / 2 + τ / q, -(1 / 2 - τ / q)] c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * (1 - (c + d)) ^ 8 / (Cf * σ2 * κc ^ 2) / τ ^ 2 / d ^ 6 ≤ T := by
  have h := nongauss_passive_tau_pair ν σ2 hσ hint h1 h2 Cf hCf.le hloc a κc c d q τ ρ hc hd.le hcd hq hτ.le hτq
    hρ hρ1 T A hA α β hab hα hβ
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne hσ0 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  have h1x : 0 < 1 - (c + d) := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hκ2 : 0 < κc ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ (1 - ρ) ^ 2 * (1 - (c + d)) ^ 8 by positivity)
  have h5 : Cf * T * (σ2 * (κc * (τ * d ^ 3 / (1 - (c + d)) ^ 4)) ^ 2 / (1 - ρ) ^ 2) *
      ((1 - ρ) ^ 2 * (1 - (c + d)) ^ 8) = T * d ^ 6 * τ ^ 2 * (Cf * σ2 * κc ^ 2) := by
    field_simp
  linarith

end Paper1Revision71
