import PublicationRevision40
import PublicationRevision41d

/-!
# Revision 40d: Theorem 6.2 (i) and (ii) from `passive_record_rate`

* `geometric_depth` — an explicit logarithmic lag depth that makes `(A L + B) r̄^L ≤ y`.
* `passive_budget_accuracy` — Theorem 6.2(i): `|Ŝ - S| ≤ ε` with probability at least `1 - 2β`
  once `ρ_L (8L/m² + 1) ≤ ε/2` and `T ≥ max(128 L²/(m⁴β), 2048 L²/(m⁴βε²))`.
* `passive_budget_record_length` — the same with the explicit depth
  `L ≥ 2 log(2(2A/ℓ + B)/ε)/ℓ`, `ℓ = log(1/r̄)`, `A = 8κW̄/((1-r̄)m²)`, `B = κW̄/(1-r̄)`.
* `passive_prony_recovery` — Theorem 6.2(ii): Prony's method (Revision 41d's
  `kernel_prony_deterministic`) applied to the first `2K` least-squares kernel taps of one
  passive record recovers every memory offset and weight of a `K`-group population in a
  compact `γ`-separated class.
* `passive_prony_record_length` — the record length and depth for weight accuracy `ε`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision40d

open Paper1Revision31 Paper1Revision40 Paper1Revision41 CurrentMM

/-- An explicit logarithmic depth controls a linear-times-geometric term. With
`ℓ = log(1/r)`, every `L ≥ 2 log((2A/ℓ + B)/y)/ℓ` gives `(A L + B) r^L ≤ y`. -/
theorem geometric_depth (r A B y : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : 0 < y) (L : ℕ)
    (hL : 2 * Real.log ((2*A/Real.log (1/r) + B)/y) / Real.log (1/r) ≤ L) :
    (A*L + B) * r^L ≤ y := by
  set ℓ := Real.log (1/r) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hr0 |>.mpr hr1)
  set x := ℓ * L / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hrL : r^L = Real.exp (-(2*x)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, hx, hℓ, one_div, Real.log_inv]
    congr 1; ring
  have hLx : (L:ℝ) = 2*x/ℓ := by rw [hx]; field_simp
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have he2 : Real.exp (-(2*x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have hex : 0 < Real.exp (-x) := Real.exp_pos _
  have hxem : x * Real.exp (-x) ≤ 1 := by
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  set D := 2*A/ℓ + B with hD
  have hbound : (A*L + B) * r^L ≤ D * Real.exp (-x) := by
    rw [hrL, he2, hLx, hD]
    have hle1 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h1 : A*(2*x/ℓ) * (Real.exp (-x) * Real.exp (-x)) ≤ 2*A/ℓ * Real.exp (-x) := by
      have : A*(2*x/ℓ) * (Real.exp (-x) * Real.exp (-x)) =
          2*A/ℓ * Real.exp (-x) * (x * Real.exp (-x)) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hxem
    have h2 : B * (Real.exp (-x) * Real.exp (-x)) ≤ B * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hex.le hle1) hB
    nlinarith
  refine hbound.trans ?_
  rcases (show 0 ≤ D by positivity).eq_or_lt with hD0 | hD0
  · rw [← hD0]; simp [hy.le]
  · have hlog : Real.log (D/y) ≤ x := by
      rw [hx]
      have := (div_le_iff₀ hℓ0).1 hL
      linarith
    have : Real.exp (-x) ≤ y / D := by
      calc Real.exp (-x) ≤ Real.exp (-Real.log (D/y)) := Real.exp_le_exp.2 (by linarith)
        _ = y / D := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc D * Real.exp (-x) ≤ D * (y / D) := mul_le_mul_of_nonneg_left this hD0.le
      _ = y := by field_simp

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.2(i), budget accuracy.** In the setting of `passive_record_rate`, if the lag
depth makes `ρ_L (8L/m² + 1) ≤ ε/2` and `T ≥ max(128 L²/(m⁴β), 2048 L²/(m⁴βε²))`, then
`|Ŝ - S| ≤ ε` with probability at least `1 - 2β`. -/
theorem passive_budget_accuracy {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β ε : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ))
    (hTε : 2048*(L:ℝ)^2/(m^4*β*ε^2) ≤ ((n-L : ℕ) : ℝ))
    (hdepth : κ*Wbar*rbar^L/(1-rbar) * (8*L/m^2 + 1) ≤ ε/2)
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k * ψ (j-k)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ |a + ∑ j, passiveThetaFit n L hL a y j - (a + κ * ∑ i ∈ s, w i / (1 - r i))| ≤ ε}
        ≤ 2*β := by
  have h := passive_record_rate s w r a κ m rbar Wbar σ β n L ha hκ hm hrbar0 hrbar hσ hβ hw hr hW
    hS hL hLn hT ψ hψ0 hrec
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  obtain ⟨hk, hb⟩ := hgood
  set T : ℝ := ((n-L : ℕ) : ℝ)
  set ρL := κ*Wbar*rbar^L/(1-rbar)
  have hT0 : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hLn)
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  -- score part
  have hscore : 8*(L:ℝ)*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))) ≤ ε/2 := by
    have hTβ : 0 < Real.sqrt (T*β) := Real.sqrt_pos.2 (by positivity)
    have hkey : 32*Real.sqrt 2*L/(m^2*ε) ≤ Real.sqrt (T*β) := by
      rw [show 32*Real.sqrt 2*L/(m^2*ε) = Real.sqrt ((32*Real.sqrt 2*L/(m^2*ε))^2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_pow, mul_pow, mul_pow, h2]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < m^4*β*ε^2)).1 hTε
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hk' : 32*Real.sqrt 2*L ≤ Real.sqrt (T*β)*(m^2*ε) :=
      (div_le_iff₀ (by positivity)).1 hkey
    rw [show 8*(L:ℝ)*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))) =
      16*Real.sqrt 2*L/(m^2*Real.sqrt (T*β)) by ring, div_le_iff₀ (by positivity)]
    nlinarith [hk']
  have hρ0 : 0 ≤ ρL := by
    have : 0 < 1 - rbar := by linarith
    have : 0 ≤ Wbar := (Finset.sum_nonneg hw).trans hW
    positivity
  calc |a + ∑ j, passiveThetaFit n L hL a y j - (a + κ * ∑ i ∈ s, w i / (1 - r i))|
      ≤ κ*Real.sqrt L*‖κ⁻¹ • passiveThetaFit n L hL a y -
          WithLp.toLp 2 (fun j => kernelTap s w r j.val)‖ + ρL := hb
    _ ≤ κ*Real.sqrt L*(8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + ρL/m^2)) + ρL := by
        gcongr
    _ = 8*(Real.sqrt L*Real.sqrt L)*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))) +
          ρL*(8*(Real.sqrt L*Real.sqrt L)/m^2 + 1) := by
        field_simp
        ring
    _ = 8*(L:ℝ)*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))) + ρL*(8*L/m^2 + 1) := by rw [hsq]
    _ ≤ ε/2 + ε/2 := add_le_add hscore hdepth
    _ = ε := by ring


/-- **Theorem 6.2(i) with an explicit depth.** With `ℓ = log(1/r̄)`,
`A = 8κW̄/((1-r̄)m²)` and `B = κW̄/(1-r̄)`, any lag depth
`L ≥ 2 log(2(2A/ℓ + B)/ε)/ℓ` and record length
`T ≥ max(128 L²/(m⁴β), 2048 L²/(m⁴βε²))` give `|Ŝ - S| ≤ ε` with probability at least
`1 - 2β`, whatever the number of groups and the spacing of their memories. -/
theorem passive_budget_record_length {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β ε : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 < rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n)
    (hdepth : 2 * Real.log ((2*(8*κ*Wbar/((1-rbar)*m^2))/Real.log (1/rbar) +
      κ*Wbar/(1-rbar))/(ε/2)) / Real.log (1/rbar) ≤ L)
    (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ))
    (hTε : 2048*(L:ℝ)^2/(m^4*β*ε^2) ≤ ((n-L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k * ψ (j-k)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ |a + ∑ j, passiveThetaFit n L hL a y j - (a + κ * ∑ i ∈ s, w i / (1 - r i))| ≤ ε}
        ≤ 2*β := by
  have hW0 : 0 ≤ Wbar := (Finset.sum_nonneg hw).trans hW
  have h1r : 0 < 1 - rbar := by linarith
  have hg := geometric_depth rbar (8*κ*Wbar/((1-rbar)*m^2)) (κ*Wbar/(1-rbar)) (ε/2) hrbar0 hrbar
    (by positivity) (by positivity) (by positivity) L hdepth
  refine passive_budget_accuracy s w r a κ m rbar Wbar σ β ε n L ha hκ hm hrbar0.le hrbar hσ hβ hε
    hw hr hW hS hL hLn hT hTε ?_ ψ hψ0 hrec
  calc κ*Wbar*rbar^L/(1-rbar) * (8*L/m^2 + 1)
      = (8*κ*Wbar/((1-rbar)*m^2)*L + κ*Wbar/(1-rbar)) * rbar^L := by
        field_simp
    _ ≤ ε/2 := hg

/-- The estimated kernel taps `k̂ = θ̂/κ` of the passive record, as a sequence (zero beyond `L`). -/
noncomputable def passiveKernelSeq (n L : ℕ) (hL : 0 < L) (a κ : ℝ) (y : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < L then (κ⁻¹ • passiveThetaFit n L hL a y) ⟨j, h⟩ else 0

theorem prony_recovers_mono {K : ℕ} (rc Δ : ℝ) (khat : ℕ → ℝ) (sv ω : Fin K → ℝ) (e e' : ℝ)
    (h : PronyRecovers K rc Δ khat sv ω e) (he : e ≤ e') : PronyRecovers K rc Δ khat sv ω e' :=
  ⟨h.1, fun x hx hw hm i => ⟨(h.2 x hx hw hm i).1.trans he, (h.2 x hx hw hm i).2.trans he⟩⟩

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.2(ii), Prony from one passive record.** On a compact class of `γ`-separated
rescaled memories `s ∈ [-1,1]^K` and weights in `[ω_min, ω_max]` (`PronyClass`), with memories
`r_c + Δ s_i ∈ [0, r̄]`, Prony's method applied to the first `2K` least-squares kernel taps
`k̂_0, …, k̂_{2K-1}` of one stationary passive record (`L ≥ 2K` lags) succeeds with probability at
least `1 - 2β`: an ordered estimate with nonzero weights exists, and every such estimate is within
`L_P 2^{2K} E Δ^{-(2K-1)}` of every true memory offset and weight, where
`E = (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)` is the tap radius of `passive_record_rate`, provided
`2^{2K} E Δ^{-(2K-1)} ≤ c₁`. The constants `c₁, L_P` depend only on the class. -/
theorem passive_prony_recovery {K : ℕ} (C : PronyClass K) :
    ∃ c₁ > 0, ∃ LP > 0, ∀ (rc Δ : ℝ), |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
    ∀ sv ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc C.ωmin C.ωmax) →
    ∀ (a κ m rbar Wbar σ β : ℝ) (n L : ℕ) (hL : 0 < L),
      0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ → 0 < β →
      (∀ i, rc + Δ * sv i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
      a + κ * ∑ i, ω i / (1 - (rc + Δ * sv i)) ≤ 1 - m →
      2 * K ≤ L → L < n → 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ) →
      ∀ ψ : ℕ → ℝ, ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        passiveAR Finset.univ ω (fun i => rc + Δ * sv i) a κ k * ψ (j-k)) →
      let E := 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-L : ℕ) : ℝ)*β)) +
        κ*Wbar*rbar^L/(1-rbar)/m^2)
      2^(2*K) * E * (Δ^(2*K-1))⁻¹ ≤ c₁ →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ PronyRecovers K rc Δ (passiveKernelSeq n L hL a κ y) sv ω
          (LP * (2^(2*K) * E * (Δ^(2*K-1))⁻¹))} ≤ 2*β := by
  obtain ⟨c₁, hc₁, LP, hLP, hP⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box
    C.ωmin C.ωmax C.ωmin_pos C.ωle
  refine ⟨c₁, hc₁, LP, hLP, ?_⟩
  intro rc Δ hrc hΔ hΔ1 sv hsv ω hω a κ m rbar Wbar σ β n L hL ha hκ hm hrbar0 hrbar hσ hβ hr hW hS
    hKL hLn hT ψ hψ0 hrec E hsmall
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin K)), 0 ≤ ω i :=
    fun i _ => C.ωmin_pos.le.trans (hω i).1
  have h := passive_record_rate Finset.univ ω (fun i => rc + Δ * sv i) a κ m rbar Wbar σ β n L
    ha hκ hm hrbar0 hrbar hσ hβ hw (fun i _ => hr i) hW hS hL hLn hT ψ hψ0 hrec
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  have hk := hgood.1
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hk
  have hclose : ∀ j < 2 * K, |passiveKernelSeq n L hL a κ y j - atomTaps rc Δ sv ω j| ≤ E := by
    intro j hj
    have hjL : j < L := lt_of_lt_of_le hj hKL
    have hc := PiLp.norm_apply_le (κ⁻¹ • passiveThetaFit n L hL a y -
      WithLp.toLp 2 (fun j => kernelTap Finset.univ ω (fun i => rc + Δ * sv i) j.val)) ⟨j, hjL⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at hc
    simp only [passiveKernelSeq, hjL, dite_true]
    exact hc.trans hk
  obtain ⟨hex, huniq⟩ := hP rc Δ hrc hΔ hΔ1 sv hsv ω hω _ E hE0 hclose hsmall
  exact ⟨hex, huniq⟩


set_option maxHeartbeats 1000000 in
/-- **Theorem 6.2(ii), record length.** There are `ε₀ = L_P c₁ > 0` and `L_P > 0`, depending only on
the class, such that for `ε ∈ (0, ε₀]`, with `τ = ε Δ^{2K-1}/(L_P 2^{2K})`, `ℓ = log(1/r̄)`, any depth
`L ≥ max(2K, 2 log(2A/(ℓ τ/2))/ℓ)` with `A = 8W̄/((1-r̄)m²)` (written below as
`2 log((2A/ℓ + 0)/(τ/2))/ℓ`) and any record length
`T ≥ max(128 L²/(m⁴β), 2048 L/(κ² m⁴ β τ²))`, Prony's method on the passive record recovers every
memory offset and weight to within `ε` with probability at least `1 - 2β`. In terms of `ε` and `Δ`,
`T` is of order `ε^{-2} β^{-1} Δ^{-(4K-2)} L` with `L` of order `log(1/(εΔ))`. -/
theorem passive_prony_record_length {K : ℕ} (C : PronyClass K) :
    ∃ ε₀ > 0, ∃ LP > 0, ∀ (rc Δ : ℝ), |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
    ∀ sv ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc C.ωmin C.ωmax) →
    ∀ (a κ m rbar Wbar σ β ε : ℝ) (n L : ℕ) (hL : 0 < L),
      0 ≤ a → 0 < κ → 0 < m → 0 < rbar → rbar < 1 → 0 < σ → 0 < β → 0 < ε → ε ≤ ε₀ →
      (∀ i, rc + Δ * sv i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
      a + κ * ∑ i, ω i / (1 - (rc + Δ * sv i)) ≤ 1 - m →
      2 * K ≤ L → L < n →
      let τ := ε * Δ^(2*K-1) / (LP * 2^(2*K))
      2 * Real.log ((2*(8*Wbar/((1-rbar)*m^2))/Real.log (1/rbar) + 0)/(τ/2)) /
        Real.log (1/rbar) ≤ L →
      128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ) →
      2048*(L:ℝ)/(κ^2*m^4*β*τ^2) ≤ ((n-L : ℕ) : ℝ) →
      ∀ ψ : ℕ → ℝ, ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        passiveAR Finset.univ ω (fun i => rc + Δ * sv i) a κ k * ψ (j-k)) →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ PronyRecovers K rc Δ (passiveKernelSeq n L hL a κ y) sv ω ε} ≤ 2*β := by
  obtain ⟨c₁, hc₁, LP, hLP, hrec0⟩ := passive_prony_recovery C
  refine ⟨LP*c₁, by positivity, LP, hLP, ?_⟩
  intro rc Δ hrc hΔ hΔ1 sv hsv ω hω a κ m rbar Wbar σ β ε n L hL ha hκ hm hrbar0 hrbar hσ hβ hε hε₀
    hr hW hS hKL hLn τ hdepth hT hTτ ψ hψ0 hrec
  have hW0 : 0 ≤ Wbar :=
    (Finset.sum_nonneg fun i _ => C.ωmin_pos.le.trans (hω i).1).trans hW
  have h1r : 0 < 1 - rbar := by linarith
  have hτ : 0 < τ := by positivity
  set T : ℝ := ((n-L : ℕ) : ℝ)
  have hT0 : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hLn)
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hsqL : Real.sqrt L ≤ L := by
    have h1 : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL1
    nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ L by linarith)]
  set E := 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) +
        κ*Wbar*rbar^L/(1-rbar)/m^2) with hEdef
  -- tail half
  have hg := geometric_depth rbar (8*Wbar/((1-rbar)*m^2)) 0 (τ/2) hrbar0 hrbar (by positivity)
    le_rfl (by positivity) L hdepth
  have htail : 8*Real.sqrt L/κ*(κ*Wbar*rbar^L/(1-rbar)/m^2) ≤ τ/2 := by
    calc 8*Real.sqrt L/κ*(κ*Wbar*rbar^L/(1-rbar)/m^2)
        = Real.sqrt L * (8*Wbar/((1-rbar)*m^2) * rbar^L) := by field_simp
      _ ≤ L * (8*Wbar/((1-rbar)*m^2) * rbar^L) :=
          mul_le_mul_of_nonneg_right hsqL (by positivity)
      _ = (8*Wbar/((1-rbar)*m^2)*L + 0) * rbar^L := by ring
      _ ≤ τ/2 := hg
  -- score half
  have hscore : 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))) ≤ τ/2 := by
    have hTβ : 0 < Real.sqrt (T*β) := Real.sqrt_pos.2 (by positivity)
    have hkey : 32*Real.sqrt 2*Real.sqrt L/(κ*m^2*τ) ≤ Real.sqrt (T*β) := by
      rw [show 32*Real.sqrt 2*Real.sqrt L/(κ*m^2*τ) =
        Real.sqrt ((32*Real.sqrt 2*Real.sqrt L/(κ*m^2*τ))^2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hl2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
      rw [div_pow, mul_pow, mul_pow, h2, hl2]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < κ^2*m^4*β*τ^2)).1 hTτ
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hk' : 32*Real.sqrt 2*Real.sqrt L ≤ Real.sqrt (T*β)*(κ*m^2*τ) :=
      (div_le_iff₀ (by positivity)).1 hkey
    rw [show 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))) =
      16*Real.sqrt 2*Real.sqrt L/(κ*m^2*Real.sqrt (T*β)) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith [hk']
  have hEτ : E ≤ τ := by
    rw [hEdef, mul_add]; linarith
  have hδ : 2^(2*K) * E * (Δ^(2*K-1))⁻¹ ≤ ε / LP := by
    calc 2^(2*K) * E * (Δ^(2*K-1))⁻¹ ≤ 2^(2*K) * τ * (Δ^(2*K-1))⁻¹ := by gcongr
      _ = ε / LP := by
        simp only [τ]
        field_simp
  have hsmall : 2^(2*K) * E * (Δ^(2*K-1))⁻¹ ≤ c₁ :=
    hδ.trans ((div_le_iff₀ hLP).2 (by linarith))
  have h := hrec0 rc Δ hrc hΔ hΔ1 sv hsv ω hω a κ m rbar Wbar σ β n L hL ha hκ hm hrbar0.le hrbar
    hσ hβ hr hW hS hKL hLn hT ψ hψ0 hrec hsmall
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  refine prony_recovers_mono _ _ _ _ _ _ _ hgood ?_
  calc LP * (2^(2*K) * E * (Δ^(2*K-1))⁻¹) ≤ LP * (ε / LP) :=
        mul_le_mul_of_nonneg_left hδ hLP.le
    _ = ε := by field_simp

end Paper1Revision40d
