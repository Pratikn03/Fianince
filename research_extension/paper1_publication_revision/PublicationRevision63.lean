import PublicationRevision53c
import PublicationRevision52d

/-!
# Paper 1, revision 63: Lemma S7.2 (`lem:nongauss`), the passive bound under non-Gaussian news

Online Supplement, Lemma `lem:nongauss`: "`KL(P_1^T ‖ P_0^T) ≤ 2σ² C_f KL(Q_1^T ‖ Q_0^T)`, so every passive lower
bound proved here for Gaussian news holds for `f` with the constant multiplied by `2σ² C_f`."

Revision 53c proves the displayed inequality and its testing form with the Gaussian divergence left as it is. This
file bounds that divergence, in the setting of the lemma (initial state common and observed), and so proves the
passive lower bound itself under news `f`:

* `secMom_le`: for a stable record (`∑_s |b_{t,s}| ≤ ρ < 1`, `|c_t| ≤ c̄`),
  `E (γ + ∑_s β_s x_{s+1})² ≤ (|γ| + (σ + c̄)/(1 - ρ) ∑_s |β_s|)²`;
* `klDiv_linLaw_gaussian_le`: under Gaussian news, `KL(Q_1^T ‖ Q_0^T) ≤ T ((σ + c̄)/(1 - ρ))² E² / (2σ²)` when the
  predictor coefficients of the two economies differ by at most `E` in `ℓ¹`;
* `lemma_S7_2_passive`, `lemma_S7_2_passive_testing`: under news `f`, `KL(P_1^T ‖ P_0^T) ≤ C_f T ((σ + c̄)/(1 - ρ))² E²`
  and every test with errors `α, β` has `2 (1 - α - β)² ≤ C_f T ((σ + c̄)/(1 - ρ))² E²`. The Gaussian case is
  `C_f = 1/(2σ²)`, so the bound under `f` is the Gaussian bound with the constant multiplied by `2σ² C_f`;
* `closedLoopB_l1`, `closedLoopB_gap_l1`, `nongauss_passive_closed_loop`: the paper's closed loop
  `x_{t+1} = a x_t + κ ∑_m k_m x_{t-m} + ε_{t+1}` with common `(a, κ)`: `ρ = |a| + |κ| ‖k¹‖₁` and
  `E = |κ| ‖k¹ - k⁰‖₁`;
* `pair_taps_l1`, `nongauss_passive_hard_pair`, `nongauss_passive_hard_pair_length`: on the `K`-group hard pair
  (`K = L + 1`, spacing `d = Δη`), every test with errors `α + β < 1` from a passive record of `T` prices needs
  `T ≥ c₀ (Δη)^-(4K-2)`, with `c₀ = (1 - α - β)² (1 - ρ)² (1 - (c + d))^(4K) / (2 C_f σ² κ² W²)`;
* `nongauss_passive_hard_pair_gaussian`: the hypotheses on the news hold for Gaussian news.
-/

namespace Paper1Revision63

open MeasureTheory ProbabilityTheory InformationTheory Finset CurrentMM Paper1Revision53a Paper1Revision53c
  Paper1Revision52
open scoped ENNReal NNReal

/-- **Second moments of a stable record.** If `∑_s |b_{t,s}| ≤ ρ < 1` and `|c_t| ≤ c̄` for every date, then the closed
form `secMom` of `E (γ + ∑_s β_s x_{s+1})²` is at most `(|γ| + (σ + c̄)/(1 - ρ) ∑_s |β_s|)²`. -/
theorem secMom_le (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (σ2 cbar ρ : ℝ) (hσ : 0 ≤ σ2)
    (hc : ∀ t, |c t| ≤ cbar) (hρ : ∀ t, ∑ s, |b t s| ≤ ρ) (hρ1 : ρ < 1) (t : ℕ) :
    ∀ (β : Fin t → ℝ) (γ : ℝ),
      secMom b c σ2 t β γ ≤ (|γ| + (Real.sqrt σ2 + cbar) / (1 - ρ) * ∑ s, |β s|) ^ 2 := by
  have hρ0 : 0 ≤ ρ := by simpa using hρ 0
  have hcbar : 0 ≤ cbar := le_trans (abs_nonneg _) (hc 0)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsg : 0 ≤ Real.sqrt σ2 := Real.sqrt_nonneg _
  have hsg2 : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt hσ
  set R := (Real.sqrt σ2 + cbar) / (1 - ρ) with hR
  have hR0 : 0 ≤ R := div_nonneg (by linarith) h1ρ.le
  have hRρ : R * (1 - ρ) = Real.sqrt σ2 + cbar := by rw [hR]; field_simp
  induction t with
  | zero =>
      intro β γ
      show γ ^ 2 ≤ _
      simp
  | succ t ih =>
      intro β γ
      show secMom b c σ2 t (fun s => β s.castSucc + β (Fin.last t) * b t s) (γ + β (Fin.last t) * c t) +
          β (Fin.last t) ^ 2 * σ2 ≤ _
      rw [Fin.sum_univ_castSucc]
      set A := ∑ s : Fin t, |β s.castSucc| with hA
      set B := |β (Fin.last t)| with hB
      have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
      have hB0 : 0 ≤ B := abs_nonneg _
      have hih := ih (fun s => β s.castSucc + β (Fin.last t) * b t s) (γ + β (Fin.last t) * c t)
      have hγ : |γ + β (Fin.last t) * c t| ≤ |γ| + B * cbar := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc t) hB0)
      have hβ : ∑ s : Fin t, |β s.castSucc + β (Fin.last t) * b t s| ≤ A + B * ρ := by
        calc ∑ s : Fin t, |β s.castSucc + β (Fin.last t) * b t s|
            ≤ ∑ s : Fin t, (|β s.castSucc| + B * |b t s|) :=
              sum_le_sum fun s _ => (abs_add_le _ _).trans (by rw [abs_mul])
          _ = A + B * ∑ s : Fin t, |b t s| := by rw [sum_add_distrib, mul_sum]
          _ ≤ A + B * ρ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hρ t) hB0)
      have hX0 : 0 ≤ |γ + β (Fin.last t) * c t| +
          R * ∑ s : Fin t, |β s.castSucc + β (Fin.last t) * b t s| :=
        add_nonneg (abs_nonneg _) (mul_nonneg hR0 (sum_nonneg fun _ _ => abs_nonneg _))
      have hXY : |γ + β (Fin.last t) * c t| + R * ∑ s : Fin t, |β s.castSucc + β (Fin.last t) * b t s| ≤
          |γ| + B * cbar + R * (A + B * ρ) :=
        add_le_add hγ (mul_le_mul_of_nonneg_left hβ hR0)
      have hY0 : 0 ≤ |γ| + B * cbar + R * (A + B * ρ) := hX0.trans hXY
      have hsq : (|γ + β (Fin.last t) * c t| +
          R * ∑ s : Fin t, |β s.castSucc + β (Fin.last t) * b t s|) ^ 2 ≤
          (|γ| + B * cbar + R * (A + B * ρ)) ^ 2 := pow_le_pow_left₀ hX0 hXY 2
      have hlast : β (Fin.last t) ^ 2 = B ^ 2 := by rw [hB, sq_abs]
      have hfin : |γ| + R * (A + B) = (|γ| + B * cbar + R * (A + B * ρ)) + B * Real.sqrt σ2 := by
        have : R = R * ρ + (Real.sqrt σ2 + cbar) := by linarith
        calc |γ| + R * (A + B) = |γ| + R * A + R * B := by ring
          _ = |γ| + R * A + (R * ρ + (Real.sqrt σ2 + cbar)) * B := by rw [← this]
          _ = _ := by ring
      rw [hfin, hlast]
      have h2 : 0 ≤ (|γ| + B * cbar + R * (A + B * ρ)) * (B * Real.sqrt σ2) :=
        mul_nonneg hY0 (mul_nonneg hB0 hsg)
      nlinarith [hih, hsq, h2, hsg2]

/-- **The Gaussian divergence of a stable pair with common observed initial state.** If the predictor coefficients of
the two economies differ by at most `E` in `ℓ¹` at every date, then
`KL(Q_1^T ‖ Q_0^T) ≤ T ((σ + c̄)/(1 - ρ))² E² / (2σ²)`. -/
theorem klDiv_linLaw_gaussian_le (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ)
    (cbar ρ E : ℝ) (hc : ∀ t, |c t| ≤ cbar) (hρ : ∀ t, ∑ s, |b₁ t s| ≤ ρ) (hρ1 : ρ < 1)
    (hE : ∀ t, ∑ s, |b₁ t s - b₀ t s| ≤ E) (T : ℕ) :
    klDiv (linLaw (gaussianReal 0 σ2) b₁ c T) (linLaw (gaussianReal 0 σ2) b₀ c T) ≤
      ENNReal.ofReal (T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 / (2 * σ2)) := by
  obtain ⟨hG1, hG2, hG3⟩ := gaussian_news_moments σ2
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne hσ0 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  have hρ0 : 0 ≤ ρ := by simpa using hρ 0
  have hcbar : 0 ≤ cbar := le_trans (abs_nonneg _) (hc 0)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hR0 : 0 ≤ (Real.sqrt σ2 + cbar) / (1 - ρ) :=
    div_nonneg (add_nonneg (Real.sqrt_nonneg _) hcbar) h1ρ.le
  have hterm : ∀ t, ∫⁻ h, ENNReal.ofReal ((linMean b₁ c t h - linMean b₀ c t h) ^ 2 / (2 * (σ2 : ℝ)))
        ∂(linLaw (gaussianReal 0 σ2) b₁ c t) ≤
      ENNReal.ofReal (((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 / (2 * σ2)) := by
    intro t
    have hsplit : ∀ h, ENNReal.ofReal ((linMean b₁ c t h - linMean b₀ c t h) ^ 2 / (2 * (σ2 : ℝ)))
        = ENNReal.ofReal (1 / (2 * (σ2 : ℝ))) *
          ENNReal.ofReal ((linMean b₁ c t h - linMean b₀ c t h) ^ 2) := by
      intro h
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gap_sq (gaussianReal 0 σ2) σ2 hσ0 hG1 hG2 hG3 b₀ b₁ c c t,
      ← ENNReal.ofReal_mul (by positivity), sub_self (c t)]
    apply ENNReal.ofReal_le_ofReal
    have hs := secMom_le b₁ c σ2 cbar ρ hσ0 hc hρ hρ1 t (fun s => b₁ t s + (-1) * b₀ t s) 0
    have hsum : ∑ s, |b₁ t s + (-1) * b₀ t s| ≤ E := by
      have : ∀ s, b₁ t s + (-1) * b₀ t s = b₁ t s - b₀ t s := fun s => by ring
      simp_rw [this]
      exact hE t
    have hs0 : 0 ≤ ∑ s, |b₁ t s + (-1) * b₀ t s| := sum_nonneg fun _ _ => abs_nonneg _
    rw [abs_zero, zero_add] at hs
    have hle : secMom b₁ c σ2 t (fun s => b₁ t s + (-1) * b₀ t s) 0 ≤
        ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 :=
      hs.trans (pow_le_pow_left₀ (mul_nonneg hR0 hs0) (mul_le_mul_of_nonneg_left hsum hR0) 2)
    have hdiv : ∀ X : ℝ, 1 / (2 * (σ2 : ℝ)) * X = X / (2 * (σ2 : ℝ)) := fun X => by ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right hle (by positivity)
  rw [klDiv_linLaw_gaussian σ2 hσ]
  calc ∑ t ∈ range T, ∫⁻ h, ENNReal.ofReal ((linMean b₁ c t h - linMean b₀ c t h) ^ 2 / (2 * (σ2 : ℝ)))
          ∂(linLaw (gaussianReal 0 σ2) b₁ c t)
      ≤ ∑ _t ∈ range T, ENNReal.ofReal (((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 / (2 * σ2)) :=
        sum_le_sum fun t _ => hterm t
    _ = ENNReal.ofReal (T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 / (2 * σ2)) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast T,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
        congr 1
        ring

/-- **Lemma S7.2, the passive bound under news `f`.** News i.i.d. with law `ν`, mean zero, variance `σ² > 0` and
`KL(ν(· - u) ‖ ν) ≤ C_f u²`; two stable economies with common observed initial state whose predictor coefficients
differ by at most `E` in `ℓ¹`. Then `KL(P_1^T ‖ P_0^T) ≤ C_f T ((σ + c̄)/(1 - ρ))² E²`: the Gaussian bound
(`C_f = 1/(2σ²)`) with the constant multiplied by `2σ² C_f`. -/
theorem lemma_S7_2_passive (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (cbar ρ E : ℝ) (hc : ∀ t, |c t| ≤ cbar)
    (hρ : ∀ t, ∑ s, |b₁ t s| ≤ ρ) (hρ1 : ρ < 1) (hE : ∀ t, ∑ s, |b₁ t s - b₀ t s| ≤ E) (T : ℕ) :
    klDiv (linLaw ν b₁ c T) (linLaw ν b₀ c T) ≤
      ENNReal.ofReal (Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2) := by
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne hσ0 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  calc klDiv (linLaw ν b₁ c T) (linLaw ν b₀ c T)
      ≤ ENNReal.ofReal (2 * σ2 * Cf) *
          klDiv (linLaw (gaussianReal 0 σ2) b₁ c T) (linLaw (gaussianReal 0 σ2) b₀ c T) :=
        lemma_S7_2 ν σ2 hσ hint h1 h2 Cf hCf hloc b₀ b₁ c c T
    _ ≤ ENNReal.ofReal (2 * σ2 * Cf) *
          ENNReal.ofReal (T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 / (2 * σ2)) := by
        gcongr
        exact klDiv_linLaw_gaussian_le σ2 hσ b₀ b₁ c cbar ρ E hc hρ hρ1 hE T
    _ = ENNReal.ofReal (Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **Lemma S7.2, the passive bound under news `f`, testing form.** A test between the two economies from the record
`x_1, …, x_T` with error probabilities `α` and `β` has `2 (1 - α - β)² ≤ C_f T ((σ + c̄)/(1 - ρ))² E²`. -/
theorem lemma_S7_2_passive_testing (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (cbar ρ E : ℝ) (hc : ∀ t, |c t| ≤ cbar)
    (hρ : ∀ t, ∑ s, |b₁ t s| ≤ ρ) (hρ1 : ρ < 1) (hE : ∀ t, ∑ s, |b₁ t s - b₀ t s| ≤ E) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν b₁ c T).real A ≤ α) (hβ : (linLaw ν b₀ c T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 := by
  have h := (p1_test_error_kl_lower_bound_general _ _ hA α β hab hα hβ).trans
    (lemma_S7_2_passive ν σ2 hσ hint h1 h2 Cf hCf hloc b₀ b₁ c cbar ρ E hc hρ hρ1 hE T)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-! ### The paper's closed loop -/

/-- The closed loop's predictor coefficients have `ℓ¹` norm at most `|a| + |κ| ‖k‖₁`. -/
theorem closedLoopB_l1 (a κc : ℝ) (k : ℕ → ℝ) (K1 : ℝ) (hK1 : ∀ N, ∑ m ∈ range N, |k m| ≤ K1) (t : ℕ) :
    ∑ s : Fin t, |closedLoopB a κc k t s| ≤ |a| + |κc| * K1 := by
  have h1 : ∑ s : Fin t, |κc * k (t - 1 - s)| = |κc| * ∑ m ∈ range t, |k m| := by
    rw [Fin.sum_univ_eq_sum_range (fun s => |κc * k (t - 1 - s)|) t, mul_sum,
      ← sum_range_reflect (fun m => |κc| * |k m|) t]
    exact sum_congr rfl fun s _ => abs_mul _ _
  have h2 : ∑ s : Fin t, |if (s : ℕ) + 1 = t then a else 0| ≤ |a| := by
    rw [Fin.sum_univ_eq_sum_range (fun s => |if s + 1 = t then a else 0|) t]
    have hrw : ∀ s ∈ range t, |if s + 1 = t then a else 0| = if s = t - 1 then |a| else 0 := by
      intro s hs
      have hlt := mem_range.mp hs
      by_cases h : s + 1 = t
      · subst h
        simp
      · have h' : ¬ s = t - 1 := by omega
        simp [h, h']
    rw [sum_congr rfl hrw, sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact abs_nonneg a
  calc ∑ s : Fin t, |closedLoopB a κc k t s|
      ≤ ∑ s : Fin t, (|κc * k (t - 1 - s)| + |if (s : ℕ) + 1 = t then a else 0|) :=
        sum_le_sum fun s _ => abs_add_le _ _
    _ = |κc| * ∑ m ∈ range t, |k m| + ∑ s : Fin t, |if (s : ℕ) + 1 = t then a else 0| := by
        rw [sum_add_distrib, h1]
    _ ≤ |a| + |κc| * K1 := by
        have := mul_le_mul_of_nonneg_left (hK1 t) (abs_nonneg κc)
        linarith

/-- Two closed loops with common `(a, κ)`: the predictor coefficients differ by at most `|κ| ‖k¹ - k⁰‖₁`. -/
theorem closedLoopB_gap_l1 (a κc : ℝ) (k₀ k₁ : ℕ → ℝ) (E1 : ℝ) (hE1 : ∀ N, ∑ m ∈ range N, |k₁ m - k₀ m| ≤ E1)
    (t : ℕ) : ∑ s : Fin t, |closedLoopB a κc k₁ t s - closedLoopB a κc k₀ t s| ≤ |κc| * E1 := by
  have hrw : ∀ s : Fin t, |closedLoopB a κc k₁ t s - closedLoopB a κc k₀ t s| =
      |κc| * |k₁ (t - 1 - s) - k₀ (t - 1 - s)| := by
    intro s
    unfold closedLoopB
    rw [← abs_mul]
    congr 1
    ring
  simp_rw [hrw]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun s => |k₁ (t - 1 - s) - k₀ (t - 1 - s)|) t,
    sum_range_reflect (fun m => |k₁ m - k₀ m|) t]
  exact mul_le_mul_of_nonneg_left (hE1 t) (abs_nonneg κc)

/-- **The passive bound under news `f` for two closed-loop economies.** The economies share `(a, κ)` and the observed
initial state (contribution `c_t`, `|c_t| ≤ c̄`); the data come from kernel `k¹` with `|a| + |κ| ‖k¹‖₁ ≤ ρ < 1`, and
`‖k¹ - k⁰‖₁ ≤ E₁`. Every test from `x_1, …, x_T` with errors `α, β` has
`2 (1 - α - β)² ≤ C_f T ((σ + c̄)/(1 - ρ))² κ² E₁²`. -/
theorem nongauss_passive_closed_loop (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (a κc : ℝ) (k₀ k₁ : ℕ → ℝ) (c : ℕ → ℝ) (cbar K1 ρ E1 : ℝ) (hc : ∀ t, |c t| ≤ cbar)
    (hK1 : ∀ N, ∑ m ∈ range N, |k₁ m| ≤ K1) (hρ : |a| + |κc| * K1 ≤ ρ) (hρ1 : ρ < 1)
    (hE1 : ∀ N, ∑ m ∈ range N, |k₁ m - k₀ m| ≤ E1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc k₁) c T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc k₀) c T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * (|κc| * E1)) ^ 2 :=
  lemma_S7_2_passive_testing ν σ2 hσ hint h1 h2 Cf hCf hloc _ _ c cbar ρ (|κc| * E1) hc
    (fun t => (closedLoopB_l1 a κc k₁ K1 hK1 t).trans hρ) hρ1 (closedLoopB_gap_l1 a κc k₀ k₁ E1 hE1) T A hA α β hab
    hα hβ

/-! ### The `K`-group hard pair -/

/-- The taps of the first member of the hard pair have `ℓ¹` norm at most `W/(1 - (c + d))`. -/
theorem pair_taps_l1 (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1) (hW : 0 < W) (N : ℕ) :
    ∑ m ∈ range N, |pairTapsA L W c d m| ≤ W / (1 - (c + d)) := by
  obtain ⟨hA, -, hmA, -⟩ := pair_in_class L W c d hW hd
  have h1x : 0 < 1 - (c + d) := by linarith
  have hx0 : 0 ≤ c + d := by linarith
  have hnode : ∀ i, |c + d * pairNodeA L i| ≤ c + d := fun i =>
    abs_le.mpr ⟨by linarith [(hA i).2.1], (hA i).2.2⟩
  have hgeom : ∑ m ∈ range N, (c + d) ^ m ≤ 1 / (1 - (c + d)) := by
    rw [le_div_iff₀ h1x, geom_sum_mul_neg]
    linarith [pow_nonneg hx0 N]
  have hpt : ∀ m, |pairTapsA L W c d m| ≤ W * (c + d) ^ m := by
    intro m
    unfold pairTapsA mgKernel
    calc |∑ i, pairWeightA L W i * (c + d * pairNodeA L i) ^ m|
        ≤ ∑ i, |pairWeightA L W i * (c + d * pairNodeA L i) ^ m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, pairWeightA L W i * (c + d) ^ m := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (hA i).1, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hnode i) m) (hA i).1.le
      _ = W * (c + d) ^ m := by rw [← sum_mul, hmA]
  calc ∑ m ∈ range N, |pairTapsA L W c d m| ≤ ∑ m ∈ range N, W * (c + d) ^ m :=
        sum_le_sum fun m _ => hpt m
    _ = W * ∑ m ∈ range N, (c + d) ^ m := by rw [mul_sum]
    _ ≤ W * (1 / (1 - (c + d))) := mul_le_mul_of_nonneg_left hgeom hW.le
    _ = W / (1 - (c + d)) := by ring

/-- **The passive lower bound on the hard pair under news `f`.** The two `K`-group economies of the hard pair
(`K = L + 1`, memories `c + d·(grid nodes)`, total weight `W`), common `(a, κ)` with
`|a| + |κ| W/(1 - (c + d)) ≤ ρ < 1`, market at rest at date `0`. Every test from the passive record `x_1, …, x_T`
with errors `α, β` has `2 (1 - α - β)² ≤ C_f T σ² κ² E²/(1 - ρ)²`, `E = 2 W d^(2K-1)/(1 - (c + d))^(2K)`. -/
theorem nongauss_passive_hard_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (L : ℕ) (W c d a κc ρ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1) (hW : 0 < W)
    (hρ : |a| + |κc| * (W / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (pairTapsA L W c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (pairTapsB L W c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * (σ2 * (κc * pairGap L W c d) ^ 2 / (1 - ρ) ^ 2) := by
  have h := nongauss_passive_closed_loop ν σ2 hσ hint h1 h2 Cf hCf hloc a κc (pairTapsB L W c d)
    (pairTapsA L W c d) 0 0 (W / (1 - (c + d))) ρ (pairGap L W c d) (fun _ => by simp)
    (pair_taps_l1 L W c d hc hd hcd hW) hρ hρ1 (pair_taps_gap_l1 L W c d hc hd hcd0 hcd hW.le) T A hA α β hab hα hβ
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have heq : ((Real.sqrt σ2 + 0) / (1 - ρ) * (|κc| * pairGap L W c d)) ^ 2 =
      σ2 * (κc * pairGap L W c d) ^ 2 / (1 - ρ) ^ 2 := by
    rw [add_zero, mul_pow, div_pow, Real.sq_sqrt hσ0, mul_pow, mul_pow, sq_abs]
    field_simp
  rw [heq] at h
  exact h

/-- **Record length on the hard pair under news `f`.** With `α + β < 1`, `C_f > 0`, `κ ≠ 0` and `d = Δη > 0`:
`T ≥ c₀ (Δη)^-(4K-2)` with `c₀ = (1 - α - β)² (1 - ρ)² (1 - (c + d))^(4K) / (2 C_f σ² κ² W²)`, `K = L + 1`. -/
theorem nongauss_passive_hard_pair_length (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 < Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (L : ℕ) (W c d a κc ρ : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W) (hκ : κc ≠ 0)
    (hρ : |a| + |κc| * (W / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (pairTapsA L W c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (pairTapsB L W c d)) 0 T).real Aᶜ ≤ β) :
    (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * (1 - (c + d)) ^ (4 * L + 4) / (2 * Cf * σ2 * κc ^ 2 * W ^ 2) /
      d ^ (4 * L + 2) ≤ T := by
  have h := nongauss_passive_hard_pair ν σ2 hσ hint h1 h2 Cf hCf.le hloc L W c d a κc ρ hc hd.le (by linarith) hcd hW
    hρ hρ1 T A hA α β hab hα hβ
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne hσ0 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  have h1x : 0 < 1 - (c + d) := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hκ2 : 0 < κc ^ 2 := by positivity
  have hpow : (1 - (c + d)) ^ (4 * L + 4) = ((1 - (c + d)) ^ (2 * L + 1 + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  have hdpow : d ^ (4 * L + 2) = (d ^ (2 * L + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  unfold pairGap at h
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), hpow, hdpow]
  have hgap : (κc * (2 * W * d ^ (2 * L + 1) / (1 - (c + d)) ^ (2 * L + 1 + 1))) ^ 2 *
      ((1 - (c + d)) ^ (2 * L + 1 + 1)) ^ 2 = κc ^ 2 * (4 * W ^ 2 * (d ^ (2 * L + 1)) ^ 2) := by
    field_simp
    ring
  have h3 : 2 * (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * ((1 - (c + d)) ^ (2 * L + 1 + 1)) ^ 2 ≤
      Cf * T * σ2 * (κc ^ 2 * (4 * W ^ 2 * (d ^ (2 * L + 1)) ^ 2)) := by
    rw [← hgap]
    have h4 := mul_le_mul_of_nonneg_right h
      (show 0 ≤ (1 - ρ) ^ 2 * ((1 - (c + d)) ^ (2 * L + 1 + 1)) ^ 2 by positivity)
    have h5 : Cf * T * (σ2 * (κc * (2 * W * d ^ (2 * L + 1) / (1 - (c + d)) ^ (2 * L + 1 + 1))) ^ 2 /
        (1 - ρ) ^ 2) * ((1 - ρ) ^ 2 * ((1 - (c + d)) ^ (2 * L + 1 + 1)) ^ 2) =
        Cf * T * σ2 * ((κc * (2 * W * d ^ (2 * L + 1) / (1 - (c + d)) ^ (2 * L + 1 + 1))) ^ 2 *
          ((1 - (c + d)) ^ (2 * L + 1 + 1)) ^ 2) := by
      field_simp
    linarith
  nlinarith [h3]

/-- The hypotheses on the news are satisfiable: Gaussian news `N(0, σ²)` with `C_f = 1/(2σ²)`, for which the bound
is the Gaussian passive bound `2 (1 - α - β)² ≤ T κ² E² / (2 (1 - ρ)²)`. -/
theorem nongauss_passive_hard_pair_gaussian (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (L : ℕ) (W c d a κc ρ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1) (hW : 0 < W)
    (hρ : |a| + |κc| * (W / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw (gaussianReal 0 σ2) (closedLoopB a κc (pairTapsA L W c d)) 0 T).real A ≤ α)
    (hβ : (linLaw (gaussianReal 0 σ2) (closedLoopB a κc (pairTapsB L W c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ T * (κc * pairGap L W c d) ^ 2 / (2 * (1 - ρ) ^ 2) := by
  obtain ⟨hG1, hG2, hG3, hG4, hG5⟩ := lemma_S7_2_hyp_gaussian σ2 hσ
  have h := nongauss_passive_hard_pair (gaussianReal 0 σ2) σ2 hσ hG1 hG2 hG3 _ hG4 hG5 L W c d a κc ρ hc hd hcd0
    hcd hW hρ hρ1 T A hA α β hab hα hβ
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσne : (σ2 : ℝ) ≠ 0 := fun h => hσ (NNReal.coe_eq_zero.mp h)
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have heq : 1 / (2 * (σ2 : ℝ)) * T * (σ2 * (κc * pairGap L W c d) ^ 2 / (1 - ρ) ^ 2) =
      T * (κc * pairGap L W c d) ^ 2 / (2 * (1 - ρ) ^ 2) := by
    field_simp
  rw [heq] at h
  exact h

end Paper1Revision63
