import CurrentProofs.Paper1EquilibriumCut
import Mathlib.Probability.Moments.SubGaussian

/-!
# Paper 1, Theorem 7.1(iii): the budget from the summed impulse response of reset records

`N` independent reset experiments each record the closed loop's response to a unit probe at dates
`0, …, L − 1`, with independent noise at every date. The estimator sums the averaged response,
`Ĥ_L = Σ_{t<L} h̄_t`, and returns `Ŝ = 1 − κ/Ĥ_L`. `p1_thm_reset_budget` proves
`P(|Ŝ − S| > ε) ≤ β` once the depth makes the geometric tail at most `ε/8` and
`N ≥ 128 L v log(2/β)/(κ²ε²)`, with no dependence on the number of groups or the spacing of their memories.
The noise is sub-Gaussian with variance proxy `v`; Gaussian `N(0, v)` noise is a special case
(`p1_gaussian_hasSubgaussianMGF`).
-/

namespace CurrentMM

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Sub-Gaussian tail of the averaged lag sum.** With all `N L` noise terms independent and sub-Gaussian with
variance proxy `v > 0`, `P(|Σ_{n,t} ξ_{n,t}/N| ≥ u) ≤ 2 exp(−N u²/(2 L v))`. -/
theorem p1_reset_sum_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (ξ : Fin N × Fin L → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hind : iIndepFun ξ P) (hsub : ∀ p, HasSubgaussianMGF (ξ p) v P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |(∑ p, ξ p ω) / N|} ≤ 2 * Real.exp (-(N * u ^ 2) / (2 * (L * v))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => v) (s := univ)
    (fun p _ => hsub p) (ε := N * u) (by positivity)
  have hneg : iIndepFun (fun p => -ξ p) P := hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hlo := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hneg (c := fun _ => v) (s := univ)
    (fun p _ => (hsub p).neg) (ε := N * u) (by positivity)
  have hc : ((∑ _p ∈ (univ : Finset (Fin N × Fin L)), v : ℝ≥0) : ℝ) = N * L * v := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hexp : Real.exp (-(N * u) ^ 2 / (2 * ((∑ _p ∈ (univ : Finset (Fin N × Fin L)), v : ℝ≥0) : ℝ)))
      = Real.exp (-(N * u ^ 2) / (2 * (L * v))) := by
    rw [hc]
    congr 1
    field_simp
  rw [hexp] at hup hlo
  have hset : {ω | u ≤ |(∑ p, ξ p ω) / N|} ⊆
      {ω | N * u ≤ ∑ p ∈ univ, ξ p ω} ∪ {ω | N * u ≤ ∑ p ∈ univ, (fun p => -ξ p) p ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos] at hω
    rcases le_abs.mp hω with h | h
    · left
      simp only [Set.mem_ofPred_eq]
      linarith
    · right
      simp only [Set.mem_ofPred_eq, Pi.neg_apply, sum_neg_distrib]
      linarith
  calc P.real {ω | u ≤ |(∑ p, ξ p ω) / N|}
      ≤ P.real ({ω | N * u ≤ ∑ p ∈ univ, ξ p ω} ∪ {ω | N * u ≤ ∑ p ∈ univ, (fun p => -ξ p) p ω}) :=
        measureReal_mono hset
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-(N * u ^ 2) / (2 * (L * v))) + Real.exp (-(N * u ^ 2) / (2 * (L * v))) :=
        add_le_add hup hlo
    _ = 2 * Real.exp (-(N * u ^ 2) / (2 * (L * v))) := by ring

/-- **Theorem 7.1(iii).** A population with weights `w_i ≥ 0` (total at most `W̄ > 0`), memory rates
`0 ≤ r_i ≤ r̄ < 1`, persistence `a ≥ 0`, impact `κ > 0` and budget `S = a + κ Σ w_i/(1 − r_i) ≤ 1 − m`. The reset
response `h` (`h_0 = κ`, `h_{t+1} = a h_t + κ Σ_{j ≤ t} k_j h_{t−j}`, `k_j = Σ_i w_i r_i^j`) is recorded in `N`
independent reset experiments at dates `t < L`, with all noise terms independent and sub-Gaussian with variance
proxy `v > 0`. Let `ρ₀ = 1 + min{m/(2Λ), z₁ − 1}` with `Λ = a + 4κW̄/(1 − r̄)²` and `z₁ = (1 + 1/r̄)/2`. If
`ρ₀^{−L}/(1 − ρ₀^{−1}) ≤ ε/8` and `N ≥ 128 L v log(2/β)/(κ²ε²)` (`0 < ε ≤ 2`, `β > 0`), then the estimator
`Ŝ = 1 − κ/Ĥ_L` with `Ĥ_L = Σ_{t<L} (h_t + Σ_n ξ_{n,t}/N)` satisfies `P(|Ŝ − S| > ε) ≤ β`. -/
theorem p1_thm_reset_budget {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ rbar Wbar m ρ0 ε β : ℝ)
    (h : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N L : ℕ} (ξ : Fin N × Fin L → Ω → ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar) (hW0 : 0 < Wbar)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar : 0 < rbar) (hrbar1 : rbar < 1) (hm : 0 < m)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (h0 : h 0 = κ)
    (hrec : ∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∑ i ∈ s, w i * r i ^ j) * h (t - j))
    (hρ0 : ρ0 = 1 + min (m / (2 * (a + 4 * κ * Wbar / (1 - rbar) ^ 2))) ((1 + 1 / rbar) / 2 - 1))
    (hε : 0 < ε) (hε2 : ε ≤ 2) (hβ : 0 < β)
    (hLtail : (ρ0⁻¹) ^ L / (1 - ρ0⁻¹) ≤ ε / 8) (hL : 0 < L) (hNpos : 0 < N)
    (hN : 128 * L * v * Real.log (2 / β) / (κ ^ 2 * ε ^ 2) ≤ N)
    (hv : 0 < v) (hind : iIndepFun ξ P) (hsub : ∀ p, HasSubgaussianMGF (ξ p) v P) :
    P.real {ω | ε < |(1 - κ / (∑ t ∈ range L, h t + (∑ p, ξ p ω) / N)) -
        (a + κ * ∑ i ∈ s, w i / (1 - r i))|} ≤ β := by
  set S := a + κ * ∑ i ∈ s, w i / (1 - r i) with hSdef
  set φ := p1PhiCoef s w r a κ with hφdef
  have hφ0 : φ 0 = 0 := rfl
  have hr0 : ∀ i ∈ s, 0 ≤ r i := fun i hi => (hr i hi).1
  have hφnn : ∀ k, 0 ≤ φ k := p1_PhiCoef_nonneg s w r a κ ha hκ.le hw hr0
  -- Φ(1) = S
  have hS1 : HasSum φ S := by
    have h1 := p1_PhiCoef_hasSum s w r a κ 1 fun i hi => by
      rw [mul_one, abs_of_nonneg (hr i hi).1]
      linarith [(hr i hi).2]
    simp only [one_pow, mul_one] at h1
    exact h1
  have hSlt : S < 1 := by linarith
  -- the radius ρ₀
  have hΛ : 0 < a + 4 * κ * Wbar / (1 - rbar) ^ 2 := by
    have : 0 < 4 * κ * Wbar / (1 - rbar) ^ 2 := by
      have : 0 < 1 - rbar := by linarith
      positivity
    linarith
  obtain ⟨hρ1, hrρ, hΦρ⟩ := p1_Phi_at_rho0 s w r a κ rbar Wbar m ρ0 hκ.le hw hW hr hrbar hrbar1 hm hΛ hS hρ0
  have hHSρ := p1_PhiCoef_hasSum s w r a κ ρ0 hrρ
  have hpart : ∀ T, ∑ k ∈ range (T + 1), φ k * ρ0 ^ k ≤ 1 - m / 2 := by
    intro T
    have := sum_le_hasSum (range (T + 1)) (fun k _ => mul_nonneg (hφnn k) (pow_nonneg (by linarith) k)) hHSρ
    linarith
  have hren := p1_reset_renewal s w r a κ h hrec
  have hgeo := p1_renewal_geometric φ h κ ρ0 (1 - m / 2) hκ.le (by linarith) (by linarith) hφ0 hφnn hpart h0 hren
  have hH := p1_renewal_hasSum φ h κ S ρ0 hρ1 hφ0 hφnn hS1 hSlt hgeo h0 hren
  have htail := p1_renewal_tail h κ ρ0 (κ / (1 - S)) L hρ1 hgeo hH
  have htail' : |κ / (1 - S) - ∑ t ∈ range L, h t| ≤ κ * ε / 8 := by
    calc |κ / (1 - S) - ∑ t ∈ range L, h t| ≤ κ * (ρ0⁻¹) ^ L / (1 - ρ0⁻¹) := htail
      _ = κ * ((ρ0⁻¹) ^ L / (1 - ρ0⁻¹)) := by ring
      _ ≤ κ * (ε / 8) := mul_le_mul_of_nonneg_left hLtail hκ.le
      _ = κ * ε / 8 := by ring
  have hS0 : 0 ≤ S := by
    have : 0 ≤ ∑ i ∈ s, w i / (1 - r i) :=
      Finset.sum_nonneg fun i hi => div_nonneg (hw i hi) (by linarith [(hr i hi).2])
    positivity
  have h1S : 0 < 1 - S := by linarith
  have hHκ : κ ≤ κ / (1 - S) := by
    rw [le_div_iff₀ h1S]
    nlinarith
  have hSback : 1 - κ / (κ / (1 - S)) = S := by
    field_simp
    ring
  -- the event inclusion
  have hsub' : {ω | ε < |(1 - κ / (∑ t ∈ range L, h t + (∑ p, ξ p ω) / N)) - S|} ⊆
      {ω | κ * ε / 8 ≤ |(∑ p, ξ p ω) / N|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    have hlt : |(∑ p, ξ p ω) / N| < κ * ε / 8 := lt_of_not_ge hcon
    have herr : |(∑ t ∈ range L, h t + (∑ p, ξ p ω) / N) - κ / (1 - S)| ≤ κ * ε / 4 := by
      have e : (∑ t ∈ range L, h t + (∑ p, ξ p ω) / N) - κ / (1 - S)
          = (∑ p, ξ p ω) / N - (κ / (1 - S) - ∑ t ∈ range L, h t) := by ring
      rw [e]
      calc |(∑ p, ξ p ω) / N - (κ / (1 - S) - ∑ t ∈ range L, h t)|
          ≤ |(∑ p, ξ p ω) / N| + |κ / (1 - S) - ∑ t ∈ range L, h t| := abs_sub _ _
        _ ≤ κ * ε / 8 + κ * ε / 8 := add_le_add hlt.le htail'
        _ = κ * ε / 4 := by ring
    have hb := (p1_budget_from_summed_response κ (κ / (1 - S)) _ ε hκ hHκ hε.le hε2 herr).2
    rw [hSback] at hb
    linarith
  have hu : 0 ≤ κ * ε / 8 := by positivity
  have htailP := p1_reset_sum_tail P hNpos hL ξ v hv hind hsub hu
  have hbound : 2 * Real.exp (-(N * (κ * ε / 8) ^ 2) / (2 * (L * v))) ≤ β := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hvr : (0 : ℝ) < v := by exact_mod_cast hv
    have hlog : Real.log (2 / β) ≤ N * (κ * ε / 8) ^ 2 / (2 * (L * v)) := by
      rw [div_le_iff₀ (by positivity)] at hN
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp : Real.exp (-(N * (κ * ε / 8) ^ 2) / (2 * (L * v))) ≤ β / 2 := by
      have e1 : -(N * (κ * ε / 8) ^ 2) / (2 * (L * v)) = -(N * (κ * ε / 8) ^ 2 / (2 * (L * v))) := by ring
      rw [e1]
      calc Real.exp (-(N * (κ * ε / 8) ^ 2 / (2 * (L * v)))) ≤ Real.exp (-Real.log (2 / β)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = β / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  calc P.real {ω | ε < |(1 - κ / (∑ t ∈ range L, h t + (∑ p, ξ p ω) / N)) - S|}
      ≤ P.real {ω | κ * ε / 8 ≤ |(∑ p, ξ p ω) / N|} := measureReal_mono hsub'
    _ ≤ 2 * Real.exp (-(N * (κ * ε / 8) ^ 2) / (2 * (L * v))) := htailP
    _ ≤ β := hbound

end CurrentMM
