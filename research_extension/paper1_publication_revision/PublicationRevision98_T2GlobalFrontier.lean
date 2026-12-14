import Mathlib

/-!
# Paper 1, Revision 98 (Workstream T2): Global Pooling Frontier Theorem

Formal Lean 4 proofs of the deterministic, algebraic, analytic, and minimax
building blocks for Workstream T2 across all 6 regimes:

* **Part 1 (Equilibrium Framework & Deterministic Global Upper-Bound Assembly — Regime 3):**
  `kappaLow`, `stieltjesSum`, `postCutF`, `eqEffectiveBudget`,
  `global_two_stage_root_localization`, `global_stage2_budget_lipschitz`,
  `global_risk_l1_expectation_assembly`.

* **Part 2 (Fixed-`K` Interpolation & Growing-`K` Phase Transition — Regimes 1, 2, 4):**
  `stieltjes_newton_telescope`, `prod_linear_l1_coeff_bound`,
  `fixed_K_stieltjes_moment_bound`, `fixed_K_cancellation_scaling`,
  `growing_K_sublog_rate`, `growing_K_crossover_threshold`,
  `vanishing_weight_away_vs_pole`.

* **Part 3 (Near-Critical Memory Exponent Collapse & Stieltjes Blow-Up — Regime 5):**
  `truncGamma_collapse_bounds`, `ellipticH`, `near_critical_elliptic_sqrt_collapse`,
  `stieltjes_pole_blowup`, `vanishing_root_gap_no_polynomial_rate`.

* **Part 4 (Fold Discontinuity & Impossibility Boundary — Regime 6):**
  Exact Pythagorean rational fold economy (`a_bar = 1/20, A = 2/5, σ_F = 1, σ_ξ = 1/2`,
  `θ = 1/2, r₁ = 11/20, r₂ = 4/5, D_c = 9/10, w₁ = 49/10125, w₂ = 436/10125`):
  `fold_witness_eq_zero`, `fold_witness_deriv_zero`, `fold_witness_nonneg_above_r2`,
  `fold_perturbation_omega1_jump`, `two_point_l1_minimax_lower_bound`.
-/

namespace Paper1Revision98

open Finset Set Filter Topology MeasureTheory

/-! ## Shared Equilibrium Definitions -/

/-- Low-impact dealer root `κ_-(D) = D ((D - ā) - √((D - ā)² - (2 A σ_F σ_ξ)²)) / (2 A σ_ξ²)`. -/
noncomputable def kappaLow (a_bar A sF sX D : ℝ) : ℝ :=
  D * ((D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) / (2 * A * sX ^ 2)

/-- Rationalized form `κ_-(D) = 2 A σ_F² D / ((D - ā) + √((D - ā)² - (2 A σ_F σ_ξ)²))`. -/
theorem kappaLow_eq_rat (a_bar A sF sX D : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hD : a_bar + 2 * A * sF * sX ≤ D) :
    kappaLow a_bar A sF sX D =
      2 * A * sF ^ 2 * D / ((D - a_bar) + Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) := by
  have ht : 0 < 2 * A * sF * sX := by positivity
  set y := D - a_bar
  have hy : 2 * A * sF * sX ≤ y := by dsimp [y]; linarith
  have hdisc : 0 ≤ y ^ 2 - (2 * A * sF * sX) ^ 2 := by nlinarith only [ht, hy]
  set s := Real.sqrt (y ^ 2 - (2 * A * sF * sX) ^ 2)
  have hsq : s ^ 2 = y ^ 2 - (2 * A * sF * sX) ^ 2 := Real.sq_sqrt hdisc
  have hden : 0 < y + s := add_pos_of_pos_of_nonneg (ht.trans_le hy) (Real.sqrt_nonneg _)
  unfold kappaLow
  change D * (y - s) / (2 * A * sX ^ 2) = 2 * A * sF ^ 2 * D / (y + s)
  have hdiff : (y - s) * (y + s) = (2 * A * sF * sX) ^ 2 := by nlinarith only [hsq]
  rw [div_eq_div_iff (by positivity) hden.ne']
  linear_combination D * hdiff

theorem kappaLow_pos_and_le (a_bar A sF sX D : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (ha : 0 ≤ a_bar) (hD_lo : a_bar + 2 * A * sF * sX < D) (hD_hi : D ≤ 1) :
    0 < kappaLow a_bar A sF sX D ∧ kappaLow a_bar A sF sX D ≤ 1 / (2 * A * sX ^ 2) := by
  rw [kappaLow_eq_rat a_bar A sF sX D hA hsF hsX hD_lo.le]
  have ht : 0 < 2 * A * sF * sX := by positivity
  set y := D - a_bar
  have hy : 2 * A * sF * sX < y := by dsimp [y]; linarith
  have hDpos : 0 < D := by dsimp [y] at hy; linarith
  have hdisc : 0 ≤ y ^ 2 - (2 * A * sF * sX) ^ 2 := by nlinarith only [ht, hy]
  set s := Real.sqrt (y ^ 2 - (2 * A * sF * sX) ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hden_pos : 0 < y + s := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hsq : s ^ 2 = y ^ 2 - (2 * A * sF * sX) ^ 2 := Real.sq_sqrt hdisc
  have hrat : y - s ≤ y := by linarith
  have hy_le1 : y ≤ 1 := by dsimp [y]; linarith
  have hmul : (2 * A * sF * sX) ^ 2 = (y - s) * (y + s) := by nlinarith only [hsq]
  have h1 : (2 * A * sF * sX) ^ 2 ≤ y * (y + s) := by
    rw [hmul]; exact mul_le_mul_of_nonneg_right hrat hden_pos.le
  have h2 : y * (y + s) ≤ 1 * (y + s) := mul_le_mul_of_nonneg_right hy_le1 hden_pos.le
  have h3 : (2 * A * sF * sX) ^ 2 * D ≤ (2 * A * sF * sX) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hD_hi (by positivity)
  have h4 : 2 * A * sF ^ 2 * D * (2 * A * sX ^ 2) = (2 * A * sF * sX) ^ 2 * D := by ring
  linarith

/-- Finite-population Stieltjes transform `S_M(z) = ∑ i, w_i / (z - r_i)`. -/
noncomputable def stieltjesSum {K : ℕ} (w r : Fin K → ℝ) (z : ℝ) : ℝ :=
  ∑ i, w i / (z - r i)

/-- Post-cut equilibrium function `F(D; θ) = D - 1 + θ κ_-(D) S_M(D)`. -/
noncomputable def postCutF {K : ℕ} (a_bar A sF sX θ : ℝ) (w r : Fin K → ℝ) (D : ℝ) : ℝ :=
  D - 1 + θ * kappaLow a_bar A sF sX D * stieltjesSum w r D

/-- Effective post-cut budget `S*_θ = 1 - (1 - ā / D) S_M(1) / S_M(D)` of Theorem 7.3(i). -/
noncomputable def eqEffectiveBudget (a_bar D SM1 SMD : ℝ) : ℝ :=
  1 - (1 - a_bar / D) * (SM1 / SMD)

/-- Truncation exponent `γ(z) = log(z / b) / log(1 / b)`. -/
noncomputable def truncGamma (b z : ℝ) : ℝ :=
  Real.log (z / b) / Real.log (1 / b)

/-- Interpolation constant `C_int(K, b, μ) = ∑_{s < 2K} (1 + b)^s / μ^(s + 1)`. -/
noncomputable def C_interp (K : ℕ) (b μ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (2 * K), (1 + b) ^ s / μ ^ (s + 1)

/-! ## Part 1: Deterministic Global Upper-Bound Assembly (Regime 3) -/

section GlobalUpperAssembly

/-- **Stage-1 global root localization.** Under slope margin `ν > 0` on `(D_θ - δ₁, 1)`,
any uniform residual approximation `|F̂(z) - F(z)| ≤ e₁` with `2 e₁ / ν ≤ δ₁` and
`D_θ + 2 e₁ / ν ≤ 1` guarantees a root `D̂ ∈ [D_θ - 2 e₁ / ν, D_θ + 2 e₁ / ν]` of `F̂`
and forces every root of `F̂` in `[D_θ - δ₁, 1]` to lie within `2 e₁ / ν` of `D_θ`. -/
theorem global_two_stage_root_localization
    {F Fhat : ℝ → ℝ} {Dth δ1 ν e1 : ℝ}
    (hδ1 : 0 < δ1) (hν : 0 < ν) (he1 : 0 ≤ e1)
    (hsmall : 2 * e1 / ν ≤ δ1) (hDth_hi : Dth + 2 * e1 / ν ≤ 1)
    (hF_cont : ContinuousOn F (Icc (Dth - δ1) 1))
    (hF_diff : ∀ z ∈ Ioo (Dth - δ1) 1, DifferentiableAt ℝ F z)
    (hF_slope : ∀ z ∈ Ioo (Dth - δ1) 1, ν ≤ deriv F z)
    (hF_root : F Dth = 0)
    (hFhat_cont : ContinuousOn Fhat (Icc (Dth - δ1) 1))
    (hFhat_err : ∀ z ∈ Icc (Dth - δ1) 1, |Fhat z - F z| ≤ e1) :
    (∃ Dhat ∈ Icc (Dth - 2 * e1 / ν) (Dth + 2 * e1 / ν), Fhat Dhat = 0) ∧
    (∀ Dhat ∈ Icc (Dth - δ1) 1, Fhat Dhat = 0 → |Dhat - Dth| ≤ 2 * e1 / ν) := by
  have hrad_nonneg : 0 ≤ 2 * e1 / ν := by positivity
  have hDth_le : Dth ≤ 1 := by linarith
  have hDth_mem : Dth ∈ Icc (Dth - δ1) 1 := ⟨by linarith, hDth_le⟩
  have hsec (x y : ℝ) (hx : x ∈ Icc (Dth - δ1) 1) (hy : y ∈ Icc (Dth - δ1) 1) (hyx : y ≤ x) :
      ν * (x - y) ≤ F x - F y := by
    rcases hyx.eq_or_lt with rfl | hlt
    · simp
    have hcont_on : ContinuousOn F (Icc y x) := hF_cont.mono (Icc_subset_Icc hy.1 hx.2)
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt hcont_on fun z hz =>
      (hF_diff z ⟨hy.1.trans_lt hz.1, hz.2.trans_le hx.2⟩).hasDerivAt
    have hc_mem : c ∈ Ioo (Dth - δ1) 1 := ⟨hy.1.trans_lt hc.1, hc.2.trans_le hx.2⟩
    have hderiv_ge : ν ≤ deriv F c := hF_slope c hc_mem
    rw [hce, le_div_iff₀ (sub_pos.mpr hlt)] at hderiv_ge
    linarith
  have hloc : ∀ Dhat ∈ Icc (Dth - δ1) 1, Fhat Dhat = 0 → |Dhat - Dth| ≤ 2 * e1 / ν := by
    intro Dhat hDhat hDhat_root
    have hgap : |F Dhat - F Dth| ≤ e1 := by
      rw [hF_root, sub_zero]
      have h1 := abs_le.mp (hFhat_err Dhat hDhat)
      rw [hDhat_root, zero_sub] at h1
      exact abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
    rcases le_total Dth Dhat with hle | hle
    · have hs := hsec Dhat Dth hDhat hDth_mem hle
      rw [hF_root, sub_zero] at hs
      have hFpos : 0 ≤ F Dhat := by linarith [mul_nonneg hν.le (sub_nonneg.mpr hle)]
      have hle_e1 : ν * (Dhat - Dth) ≤ e1 := hs.trans (by
        rwa [hF_root, sub_zero, abs_of_nonneg hFpos] at hgap)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), le_div_iff₀ hν]
      linarith
    · have hs := hsec Dth Dhat hDth_mem hDhat hle
      rw [hF_root, zero_sub] at hs
      have hFneg : F Dhat ≤ 0 := by linarith [mul_nonneg hν.le (sub_nonneg.mpr hle)]
      have hle_e1 : ν * (Dth - Dhat) ≤ e1 := hs.trans (by
        rw [hF_root, sub_zero, abs_of_nonpos hFneg] at hgap; exact hgap)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, le_div_iff₀ hν]
      linarith
  refine ⟨?_, hloc⟩
  set lo := Dth - 2 * e1 / ν
  set hi := Dth + 2 * e1 / ν
  have hlo_mem : lo ∈ Icc (Dth - δ1) 1 := ⟨by dsimp [lo]; linarith, by dsimp [lo]; linarith⟩
  have hhi_mem : hi ∈ Icc (Dth - δ1) 1 := ⟨by dsimp [hi]; linarith, hDth_hi⟩
  have hlo_le_hi : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hmul : ν * (2 * e1 / ν) = 2 * e1 := by field_simp
  have hFlo : Fhat lo ≤ 0 := by
    have hs := hsec Dth lo hDth_mem hlo_mem (by dsimp [lo]; linarith)
    rw [hF_root, zero_sub, show Dth - lo = 2 * e1 / ν by dsimp [lo]; ring, hmul] at hs
    have h1 := (abs_le.mp (hFhat_err lo hlo_mem)).2
    linarith
  have hFhi : 0 ≤ Fhat hi := by
    have hs := hsec hi Dth hhi_mem hDth_mem (by dsimp [hi]; linarith)
    rw [hF_root, sub_zero, show hi - Dth = 2 * e1 / ν by dsimp [hi]; ring, hmul] at hs
    have h1 := (abs_le.mp (hFhat_err hi hhi_mem)).1
    linarith
  have hcont_sub : ContinuousOn Fhat (Icc lo hi) :=
    hFhat_cont.mono (Icc_subset_Icc hlo_mem.1 hhi_mem.2)
  obtain ⟨Dhat, hDhat_mem, hDhat_eq⟩ := intermediate_value_Icc hlo_le_hi hcont_sub ⟨hFlo, hFhi⟩
  exact ⟨Dhat, hDhat_mem, hDhat_eq⟩

/-- **Stage-2 global budget Lipschitz assembly.** On the global compact domain
`D, D̂ ∈ [d₀, 1]` with `S_M(1) ≥ 0`, `S_M(1) ≤ S_M(D)`, and `S_M(D), Ŝ_M(D̂) ≥ s₀ > 0`,
the post-cut effective budget error is bounded uniformly by class constants independent of `K`. -/
theorem global_stage2_budget_lipschitz
    {a_bar D Dhat SM1 SM1hat SMD SMDhat d0 s0 : ℝ}
    (ha : 0 ≤ a_bar) (hd0 : 0 < d0) (hs0 : 0 < s0)
    (hD_lo : d0 ≤ D) (hDhat_lo : d0 ≤ Dhat)
    (ha_le : a_bar ≤ Dhat)
    (hSM1_nonneg : 0 ≤ SM1) (hSM1_le : SM1 ≤ SMD)
    (hSMD_lo : s0 ≤ SMD) (hSMDhat_lo : s0 ≤ SMDhat) :
    |eqEffectiveBudget a_bar Dhat SM1hat SMDhat - eqEffectiveBudget a_bar D SM1 SMD| ≤
      (a_bar / d0 ^ 2) * |Dhat - D| + (|SM1hat - SM1| + |SMDhat - SMD|) / s0 := by
  have hD_pos : 0 < D := hd0.trans_le hD_lo
  have hDhat_pos : 0 < Dhat := hd0.trans_le hDhat_lo
  have hSMD_pos : 0 < SMD := hs0.trans_le hSMD_lo
  have hSMDhat_pos : 0 < SMDhat := hs0.trans_le hSMDhat_lo
  have hA_bound : |1 - a_bar / Dhat| ≤ 1 := by
    have h1 : 0 ≤ 1 - a_bar / Dhat := by
      rw [sub_nonneg, div_le_one hDhat_pos]; exact ha_le
    have h2 : 1 - a_bar / Dhat ≤ 1 := by
      linarith [div_nonneg ha hDhat_pos.le]
    rw [abs_of_nonneg h1]; exact h2
  have hB_bound : |SM1 / SMD| ≤ 1 := by
    have h1 : 0 ≤ SM1 / SMD := div_nonneg hSM1_nonneg hSMD_pos.le
    have h2 : SM1 / SMD ≤ 1 := (div_le_one hSMD_pos).mpr hSM1_le
    rw [abs_of_nonneg h1]; exact h2
  have hAdiff : |(1 - a_bar / Dhat) - (1 - a_bar / D)| ≤ (a_bar / d0 ^ 2) * |Dhat - D| := by
    have heq : (1 - a_bar / Dhat) - (1 - a_bar / D) = a_bar * (Dhat - D) / (Dhat * D) := by
      field_simp; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos (mul_pos hDhat_pos hD_pos)]
    have hdd : d0 ^ 2 ≤ Dhat * D := by nlinarith only [hd0, hD_lo, hDhat_lo]
    rw [div_eq_mul_inv, mul_assoc, mul_comm (|Dhat - D|), ← mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hdd) ha
  have hBdiff : |SM1hat / SMDhat - SM1 / SMD| ≤ (|SM1hat - SM1| + |SMDhat - SMD|) / s0 := by
    have heq : SM1hat / SMDhat - SM1 / SMD =
        ((SM1hat - SM1) + (SM1 / SMD) * (SMD - SMDhat)) / SMDhat := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos hSMDhat_pos]
    have hnum : |(SM1hat - SM1) + (SM1 / SMD) * (SMD - SMDhat)| ≤ |SM1hat - SM1| + |SMDhat - SMD| := by
      calc |(SM1hat - SM1) + (SM1 / SMD) * (SMD - SMDhat)|
          ≤ |SM1hat - SM1| + |(SM1 / SMD) * (SMD - SMDhat)| := abs_add_le _ _
        _ = |SM1hat - SM1| + |SM1 / SMD| * |SMD - SMDhat| := by rw [abs_mul]
        _ ≤ |SM1hat - SM1| + 1 * |SMD - SMDhat| :=
            add_le_add_right (mul_le_mul_of_nonneg_right hB_bound (abs_nonneg _)) _
        _ = |SM1hat - SM1| + |SMDhat - SMD| := by rw [one_mul, abs_sub_comm SMD SMDhat]
    exact div_le_div₀ (by positivity) hnum hs0 hSMDhat_lo
  have hsplit : eqEffectiveBudget a_bar Dhat SM1hat SMDhat - eqEffectiveBudget a_bar D SM1 SMD =
      -((1 - a_bar / Dhat) * (SM1hat / SMDhat - SM1 / SMD) +
        ((1 - a_bar / Dhat) - (1 - a_bar / D)) * (SM1 / SMD)) := by
    unfold eqEffectiveBudget; ring
  rw [hsplit, abs_neg]
  calc |(1 - a_bar / Dhat) * (SM1hat / SMDhat - SM1 / SMD) +
          ((1 - a_bar / Dhat) - (1 - a_bar / D)) * (SM1 / SMD)|
      ≤ |(1 - a_bar / Dhat) * (SM1hat / SMDhat - SM1 / SMD)| +
          |((1 - a_bar / Dhat) - (1 - a_bar / D)) * (SM1 / SMD)| := abs_add_le _ _
    _ = |1 - a_bar / Dhat| * |SM1hat / SMDhat - SM1 / SMD| +
          |(1 - a_bar / Dhat) - (1 - a_bar / D)| * |SM1 / SMD| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * ((|SM1hat - SM1| + |SMDhat - SMD|) / s0) + ((a_bar / d0 ^ 2) * |Dhat - D|) * 1 :=
        add_le_add
          (mul_le_mul hA_bound hBdiff (abs_nonneg _) zero_le_one)
          (mul_le_mul hAdiff hB_bound (abs_nonneg _) (by positivity))
    _ = (a_bar / d0 ^ 2) * |Dhat - D| + (|SM1hat - SM1| + |SMDhat - SMD|) / s0 := by ring

/-- **High-probability to `L¹` minimax risk conversion.** On any probability space `P`,
an estimator clipped to `[a_bar, 1]` that lies within `ε ≥ 0` of `S_true ∈ [a_bar, 1]` outside
an event of probability at most `β` satisfies `∫ |Ĝ - S_true| dP ≤ ε + (1 - a_bar) β`. -/
theorem global_risk_l1_expectation_assembly
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Ghat : Ω → ℝ} {a_bar S_true ε β : ℝ}
    (hmeas : Measurable Ghat) (hε : 0 ≤ ε)
    (hS_mem : S_true ∈ Icc a_bar 1)
    (hG_mem : ∀ ω, Ghat ω ∈ Icc a_bar 1)
    (htail : P.real {ω | ε < |Ghat ω - S_true|} ≤ β) :
    ∫ ω, |Ghat ω - S_true| ∂P ≤ ε + (1 - a_bar) * β := by
  let E : Set Ω := {ω | ε < |Ghat ω - S_true|}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const (hmeas.sub_const S_true).abs
  have hbd_all : ∀ ω, |Ghat ω - S_true| ≤ ε + (1 - a_bar) * E.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    have hG := hG_mem ω
    have hmax : |Ghat ω - S_true| ≤ 1 - a_bar := by
      rw [abs_le]
      constructor <;> linarith [hG.1, hG.2, hS_mem.1, hS_mem.2]
    by_cases hω : ω ∈ E
    · simp only [E, Set.indicator_of_mem hω, mul_one]
      linarith
    · have hle : |Ghat ω - S_true| ≤ ε := not_lt.mp hω
      simp only [E, Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact hle
  have h_int_err : Integrable (fun ω => |Ghat ω - S_true|) P := by
    refine Integrable.of_bound ((hmeas.sub_const S_true).abs.aestronglyMeasurable) (1 - a_bar) ?_
    filter_upwards with ω
    have hG := hG_mem ω
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hG.1, hG.2, hS_mem.1, hS_mem.2]
  have h_int_ind : Integrable (fun ω => ε + (1 - a_bar) * E.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const ε).add ((integrable_indicator_iff hE_meas).mpr integrableOn_const |>.const_mul (1 - a_bar))
  have h_mono := integral_mono h_int_err h_int_ind hbd_all
  have h_eval : ∫ ω, (ε + (1 - a_bar) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P =
      ε + (1 - a_bar) * P.real E := by
    rw [integral_add (integrable_const ε)
        (((integrable_indicator_iff hE_meas).mpr integrableOn_const).const_mul (1 - a_bar)),
      integral_const, smul_eq_mul, show P.real Set.univ = 1 by simp [Measure.real], one_mul,
      integral_const_mul]
    have hind : ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real E := by
      change ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = P.real E
      exact integral_indicator_one hE_meas
    rw [hind]
  rw [h_eval] at h_mono
  have ha1 : 0 ≤ 1 - a_bar := by linarith [hS_mem.1, hS_mem.2]
  linarith [mul_le_mul_of_nonneg_left htail ha1]

end GlobalUpperAssembly

/-! ## Part 2: Fixed-`K` Interpolation & Growing-`K` Phase Transition (Regimes 1, 2, 4) -/

section FixedAndGrowingK

/-- **Exact telescoping Newton identity for `(z - r)⁻¹`** on any finite node sequence `t : ℕ → ℝ`.
Valid even when nodes coalesce (`t_i = t_j`), requiring no derivatives. -/
theorem stieltjes_newton_telescope (m : ℕ) (t : ℕ → ℝ) (z r : ℝ)
    (hzr : z - r ≠ 0) (hzt : ∀ j < m, z - t j ≠ 0) :
    (z - r)⁻¹ =
      (∑ s ∈ Finset.range m,
        (∏ j ∈ Finset.range s, (r - t j)) / (∏ j ∈ Finset.range (s + 1), (z - t j))) +
      (∏ j ∈ Finset.range m, (r - t j)) / ((z - r) * ∏ j ∈ Finset.range m, (z - t j)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hzt_m : ∀ j < m, z - t j ≠ 0 := fun j hj => hzt j (Nat.lt_succ_of_lt hj)
    have hzt_last : z - t m ≠ 0 := hzt m (Nat.lt_succ_self m)
    have hprod_ne : ∏ j ∈ Finset.range m, (z - t j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hzt_m j (Finset.mem_range.mp hj)
    rw [ih hzt_m, Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    set P := ∏ j ∈ Finset.range m, (r - t j)
    set Q := ∏ j ∈ Finset.range m, (z - t j)
    have hstep : P / ((z - r) * Q) = P / (Q * (z - t m)) + (P * (r - t m)) / ((z - r) * (Q * (z - t m))) := by
      field_simp
      ring
    linarith

/-- Sum of absolute values of polynomial coefficients of `∏ j < s, (X - C (t j))` is at most `(1 + b)^s`
when `t j ∈ [0, b]`. -/
theorem prod_linear_l1_coeff_bound (s : ℕ) (t : ℕ → ℝ) (b : ℝ)
    (ht : ∀ j < s, t j ∈ Icc 0 b) :
    let P : Polynomial ℝ := ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (t j))
    (∀ r : ℝ, (∑ k ∈ Finset.range (s + 1), P.coeff k * r ^ k) = ∏ j ∈ Finset.range s, (r - t j)) ∧
    (∑ k ∈ Finset.range (s + 1), |P.coeff k|) ≤ (1 + b) ^ s := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    obtain ⟨ih_eval, ih_l1⟩ := ih fun j hj => ht j (Nat.lt_succ_of_lt hj)
    set P : Polynomial ℝ := ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (t j))
    set Q : Polynomial ℝ := P * (Polynomial.X - Polynomial.C (t s))
    have hQ_eq : (∏ j ∈ Finset.range (s + 1), (Polynomial.X - Polynomial.C (t j))) = Q := by
      rw [Finset.prod_range_succ]
    have hdegXsub : ∀ a : ℝ, (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := fun a =>
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdegP : P.natDegree ≤ s := by
      change (∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (t j))).natDegree ≤ s
      calc (∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (t j))).natDegree
          ≤ ∑ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (t j)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.range s, 1 :=
            Finset.sum_le_sum (f := fun j => (Polynomial.X - Polynomial.C (t j)).natDegree)
              fun j _ => hdegXsub (t j)
        _ = s := by simp
    have hdegQ : Q.natDegree ≤ s + 1 := by
      calc Q.natDegree
          ≤ P.natDegree + (Polynomial.X - Polynomial.C (t s)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ s + 1 := add_le_add hdegP (hdegXsub (t s))
    have hQ_eval : ∀ r : ℝ, (∑ k ∈ Finset.range (s + 2), Q.coeff k * r ^ k) =
        ∏ j ∈ Finset.range (s + 1), (r - t j) := by
      intro r
      have h1 : (∑ k ∈ Finset.range (s + 2), Q.coeff k * r ^ k) = Q.eval r := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegQ)]
      rw [h1, ← hQ_eq, Polynomial.eval_prod]
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hts := ht s (Nat.lt_succ_self s)
    have hb0 : 0 ≤ b := hts.1.trans hts.2
    have hQ_l1 : ∑ k ∈ Finset.range (s + 2), |Q.coeff k| ≤ (1 + b) ^ (s + 1) := by
      have hcoeff : ∀ k, Q.coeff k =
          (if 0 < k then P.coeff (k - 1) else 0) - t s * P.coeff k := by
        intro k
        simp only [Q, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, mul_comm _ (t s)]
        cases k with
        | zero => simp
        | succ k => simp
      have hterm : ∀ k ∈ Finset.range (s + 2), |Q.coeff k| ≤
          (if 0 < k then |P.coeff (k - 1)| else 0) + b * |P.coeff k| := by
        intro k _
        rw [hcoeff k]
        calc |(if 0 < k then P.coeff (k - 1) else 0) - t s * P.coeff k|
            ≤ |if 0 < k then P.coeff (k - 1) else 0| + |t s * P.coeff k| := abs_sub _ _
          _ ≤ (if 0 < k then |P.coeff (k - 1)| else 0) + b * |P.coeff k| := by
              refine add_le_add ?_ ?_
              · split_ifs <;> simp
              · rw [abs_mul, abs_of_nonneg hts.1]
                exact mul_le_mul_of_nonneg_right hts.2 (abs_nonneg _)
      calc ∑ k ∈ Finset.range (s + 2), |Q.coeff k|
          ≤ ∑ k ∈ Finset.range (s + 2),
              ((if 0 < k then |P.coeff (k - 1)| else 0) + b * |P.coeff k|) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range (s + 2), (if 0 < k then |P.coeff (k - 1)| else 0)) +
              b * ∑ k ∈ Finset.range (s + 2), |P.coeff k| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ k ∈ Finset.range (s + 1), |P.coeff k|) +
              b * ((∑ k ∈ Finset.range (s + 1), |P.coeff k|) + |P.coeff (s + 1)|) := by
            rw [Finset.sum_range_succ' (fun k => if 0 < k then |P.coeff (k - 1)| else 0) (s + 1)]
            simp [Finset.sum_range_succ]
        _ = (1 + b) * ∑ k ∈ Finset.range (s + 1), |P.coeff k| := by
            have hP_zero : P.coeff (s + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegP)
            rw [hP_zero, abs_zero, add_zero]; ring
        _ ≤ (1 + b) * (1 + b) ^ s :=
            mul_le_mul_of_nonneg_left ih_l1 (by linarith)
        _ = (1 + b) ^ (s + 1) := by ring
    dsimp only
    rw [hQ_eq]
    exact ⟨hQ_eval, hQ_l1⟩

/-- **Fixed-`K` spacing-free Stieltjes interpolation bound (Regime 1).**
For ANY two atomic measures `(w₁, r₁)` (`K` atoms) and `(w₂, r₂)` (`K` atoms) supported
in `[0, b]` (with **arbitrary** spacing `Δη → 0` and arbitrary weights, even zero or coalescing),
and any `z ≥ b + μ` with `μ > 0`,
`|S₁(z) - S₂(z)| ≤ C_int(K, b, μ) * sup_{k < 2K} |m₁(k) - m₂(k)|`. -/
theorem fixed_K_stieltjes_moment_bound {K : ℕ}
    (w1 r1 w2 r2 : Fin K → ℝ) (b μ z δ : ℝ)
    (hμ : 0 < μ) (hz : b + μ ≤ z)
    (hr1 : ∀ i, r1 i ∈ Icc 0 b) (hr2 : ∀ i, r2 i ∈ Icc 0 b)
    (hmom : ∀ k < 2 * K, |∑ i, w1 i * r1 i ^ k - ∑ i, w2 i * r2 i ^ k| ≤ δ) :
    |stieltjesSum w1 r1 z - stieltjesSum w2 r2 z| ≤ C_interp K b μ * δ := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [stieltjesSum, C_interp]
  have hb0 : 0 ≤ b := (hr1 ⟨0, hK⟩).1.trans (hr1 ⟨0, hK⟩).2
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hmom 0 (by omega))
  let t : ℕ → ℝ := fun j =>
    if hj : j < K then r1 ⟨j, hj⟩
    else if hj2 : j - K < K then r2 ⟨j - K, hj2⟩
    else 0
  have ht_mem : ∀ j < 2 * K, t j ∈ Icc 0 b := by
    intro j hj
    dsimp [t]
    split_ifs with h1 h2
    · exact hr1 ⟨j, h1⟩
    · exact hr2 ⟨j - K, h2⟩
    · omega
  have hzt : ∀ j < 2 * K, z - t j ≠ 0 := fun j hj => by
    have := (ht_mem j hj).2; linarith
  have hzr1 : ∀ i : Fin K, z - r1 i ≠ 0 := fun i => by linarith [(hr1 i).2]
  have hzr2 : ∀ i : Fin K, z - r2 i ≠ 0 := fun i => by linarith [(hr2 i).2]
  have hrem1 : ∀ i : Fin K, ∏ j ∈ Finset.range (2 * K), (r1 i - t j) = 0 := fun i => by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : i.val < 2 * K)) ?_
    simp [t, i.isLt]
  have hrem2 : ∀ i : Fin K, ∏ j ∈ Finset.range (2 * K), (r2 i - t j) = 0 := fun i => by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : K + i.val < 2 * K)) ?_
    have hn : ¬ (K + i.val < K) := by omega
    have hn2 : K + i.val - K < K := by omega
    have h_eq_t : t (K + i.val) = r2 i := by
      simp [t, hn]
    rw [h_eq_t, sub_self]
  have hS1 : stieltjesSum w1 r1 z = ∑ s ∈ Finset.range (2 * K),
      (∑ i, w1 i * ∏ j ∈ Finset.range s, (r1 i - t j)) / ∏ j ∈ Finset.range (s + 1), (z - t j) := by
    unfold stieltjesSum
    have hstep : ∀ i : Fin K, w1 i / (z - r1 i) = ∑ s ∈ Finset.range (2 * K),
        (w1 i * ∏ j ∈ Finset.range s, (r1 i - t j)) / ∏ j ∈ Finset.range (s + 1), (z - t j) := by
      intro i
      rw [div_eq_mul_inv, stieltjes_newton_telescope (2 * K) t z (r1 i) (hzr1 i) hzt, hrem1 i,
        zero_div, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_div]
  have hS2 : stieltjesSum w2 r2 z = ∑ s ∈ Finset.range (2 * K),
      (∑ i, w2 i * ∏ j ∈ Finset.range s, (r2 i - t j)) / ∏ j ∈ Finset.range (s + 1), (z - t j) := by
    unfold stieltjesSum
    have hstep : ∀ i : Fin K, w2 i / (z - r2 i) = ∑ s ∈ Finset.range (2 * K),
        (w2 i * ∏ j ∈ Finset.range s, (r2 i - t j)) / ∏ j ∈ Finset.range (s + 1), (z - t j) := by
      intro i
      rw [div_eq_mul_inv, stieltjes_newton_telescope (2 * K) t z (r2 i) (hzr2 i) hzt, hrem2 i,
        zero_div, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_div]
  rw [hS1, hS2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold C_interp
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs_lt : s < 2 * K := Finset.mem_range.mp hs
  obtain ⟨heval, hl1⟩ := prod_linear_l1_coeff_bound s t b fun j hj => ht_mem j (hj.trans hs_lt)
  set P : Polynomial ℝ := ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (t j))
  have hnum_eq : (∑ i, w1 i * ∏ j ∈ Finset.range s, (r1 i - t j)) -
      (∑ i, w2 i * ∏ j ∈ Finset.range s, (r2 i - t j)) =
      ∑ k ∈ Finset.range (s + 1), P.coeff k * (∑ i, w1 i * r1 i ^ k - ∑ i, w2 i * r2 i ^ k) := by
    have h1 : ∀ i, w1 i * ∏ j ∈ Finset.range s, (r1 i - t j) =
        ∑ k ∈ Finset.range (s + 1), P.coeff k * (w1 i * r1 i ^ k) := fun i => by
      rw [← heval (r1 i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∀ i, w2 i * ∏ j ∈ Finset.range s, (r2 i - t j) =
        ∑ k ∈ Finset.range (s + 1), P.coeff k * (w2 i * r2 i ^ k) := fun i => by
      rw [← heval (r2 i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1, h2]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range (s + 1)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
  have hnum_le : |(∑ i, w1 i * ∏ j ∈ Finset.range s, (r1 i - t j)) -
      (∑ i, w2 i * ∏ j ∈ Finset.range s, (r2 i - t j))| ≤ (1 + b) ^ s * δ := by
    rw [hnum_eq]
    calc |∑ k ∈ Finset.range (s + 1), P.coeff k * (∑ i, w1 i * r1 i ^ k - ∑ i, w2 i * r2 i ^ k)|
        ≤ ∑ k ∈ Finset.range (s + 1), |P.coeff k * (∑ i, w1 i * r1 i ^ k - ∑ i, w2 i * r2 i ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (s + 1), |P.coeff k| * δ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmom k (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
      _ = (∑ k ∈ Finset.range (s + 1), |P.coeff k|) * δ := by rw [← Finset.sum_mul]
      _ ≤ (1 + b) ^ s * δ := mul_le_mul_of_nonneg_right hl1 hδ
  have hden_ge : μ ^ (s + 1) ≤ ∏ j ∈ Finset.range (s + 1), (z - t j) := by
    have hprod_le : ∀ k ≤ 2 * K, μ ^ k ≤ ∏ j ∈ Finset.range k, (z - t j) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]
        refine mul_le_mul (ih (Nat.le_of_succ_le hk)) ?_ hμ.le
          ((pow_nonneg hμ.le k).trans (ih (Nat.le_of_succ_le hk)))
        have := (ht_mem k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)).2
        linarith
    exact hprod_le (s + 1) hs_lt
  have hden_pos : 0 < ∏ j ∈ Finset.range (s + 1), (z - t j) :=
    lt_of_lt_of_le (pow_pos hμ (s + 1)) hden_ge
  rw [← sub_div, abs_div, abs_of_pos hden_pos]
  calc |(∑ i, w1 i * ∏ j ∈ Finset.range s, (r1 i - t j)) -
          (∑ i, w2 i * ∏ j ∈ Finset.range s, (r2 i - t j))| / ∏ j ∈ Finset.range (s + 1), (z - t j)
      ≤ ((1 + b) ^ s * δ) / μ ^ (s + 1) :=
        div_le_div₀ (by positivity) hnum_le (pow_pos hμ (s + 1)) hden_ge
    _ = (1 + b) ^ s / μ ^ (s + 1) * δ := by ring

/-- **Exact fixed-`K` cancellation scaling.** At the statistical distinguishing threshold
`T = c (Δη)^{-(4K-2)}`, the moment-matched `S*_θ` gap `(Δη)^{2K-1}` equals `c^{1/2} T^{-1/2}`. -/
theorem fixed_K_cancellation_scaling (K : ℕ) (hK : 1 ≤ K) (Δη c : ℝ) (hΔ : 0 < Δη) (hc : 0 < c) :
    let T := c * Δη ^ (-(4 * (K : ℝ) - 2))
    Δη ^ (2 * K - 1) = Real.sqrt c * T ^ (-(1 / 2 : ℝ)) := by
  intro T
  have h2K : 1 ≤ 2 * K := by omega
  have hexp : ((2 * K - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
    rw [Nat.cast_sub h2K]; push_cast; ring
  have hpow1 : Δη ^ (2 * K - 1) = Δη ^ (2 * (K : ℝ) - 1) := by
    rw [← Real.rpow_natCast Δη (2 * K - 1), hexp]
  rw [hpow1]
  have hT_rpow : T ^ (-(1 / 2 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * Δη ^ (2 * (K : ℝ) - 1) := by
    dsimp [T]
    rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hΔ _).le, ← Real.rpow_mul hΔ.le]
    congr 2
    ring
  rw [hT_rpow, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hc]
  norm_num

/-- **Growth bound on `C_int(K, b, μ)` and sub-logarithmic `K_T` phase transition (Regime 4).**
With `A₀ = (1 + b)/μ` and `0 < μ < 1 + b`, `C_int(K, b, μ) ≤ (1 / (1 + b - μ)) A₀^{2K}`.
Hence whenever `2 K_T log((1+b)/μ) ≤ η log T`, the `K_T`-atomic rate `A₀^{2K_T} T^{-1/2}`
stays at `T^{-(1/2 - η)}`. -/
theorem growing_K_sublog_rate (K : ℕ) (b μ T η : ℝ)
    (hμ0 : 0 < μ) (hμ_lt : μ < 1 + b) (hT : 1 ≤ T)
    (hsub : 2 * (K : ℝ) * Real.log ((1 + b) / μ) ≤ η * Real.log T) :
    let A0 := (1 + b) / μ
    C_interp K b μ ≤ (1 / (1 + b - μ)) * A0 ^ (2 * K) ∧
      A0 ^ (2 * K) * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 - η)) := by
  intro A0
  have hA0_gt1 : 1 < A0 := by
    dsimp [A0]
    rw [one_lt_div hμ0]; exact hμ_lt
  have hA0_pos : 0 < A0 := zero_lt_one.trans hA0_gt1
  have hC : C_interp K b μ ≤ (1 / (1 + b - μ)) * A0 ^ (2 * K) := by
    have hgeom : C_interp K b μ = (1 / μ) * ∑ s ∈ Finset.range (2 * K), A0 ^ s := by
      unfold C_interp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp [A0]
      rw [div_pow, pow_succ']
      field_simp
    have hsum : ∑ s ∈ Finset.range (2 * K), A0 ^ s ≤ A0 ^ (2 * K) / (A0 - 1) := by
      have hmul : (A0 - 1) * ∑ s ∈ Finset.range (2 * K), A0 ^ s = A0 ^ (2 * K) - 1 := by
        induction (2 * K) with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, mul_add, ihn]
          ring
      rw [le_div_iff₀ (sub_pos.mpr hA0_gt1), mul_comm, hmul]
      linarith
    have hden_eq : (1 / μ) * (A0 ^ (2 * K) / (A0 - 1)) = (1 / (1 + b - μ)) * A0 ^ (2 * K) := by
      dsimp [A0]
      have hne : 1 + b - μ ≠ 0 := by linarith
      field_simp
    rw [hgeom, ← hden_eq]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine ⟨hC, ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hexp : A0 ^ (2 * K) ≤ T ^ η := by
    rw [← Real.rpow_natCast A0 (2 * K), Nat.cast_mul, Nat.cast_ofNat]
    rw [← Real.exp_log (Real.rpow_pos_of_pos hA0_pos _), ← Real.exp_log (Real.rpow_pos_of_pos hT_pos _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow hA0_pos, Real.log_rpow hT_pos]
    exact hsub
  calc A0 ^ (2 * K) * T ^ (-(1 / 2 : ℝ))
      ≤ T ^ η * T ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hT_pos.le _)
    _ = T ^ (η + -(1 / 2 : ℝ)) := (Real.rpow_add hT_pos _ _).symm
    _ = T ^ (-(1 / 2 - η)) := by ring_nf

/-- **Phase-transition crossover threshold.** When `K_T ≥ ((1 - h_*) / (4 log A₀)) log T`
with `A₀ = (1 + b) / μ > 1`, the fixed-`K` interpolation envelope `A₀^{2K_T} T^{-1/2}`
exceeds the global harmonic-measure envelope `T^{-h_*/2}`. -/
theorem growing_K_crossover_threshold (K : ℕ) (b μ T h_star : ℝ)
    (hμ : 0 < μ) (hμ_lt : μ < 1 + b) (hT : 1 ≤ T)
    (hcross : ((1 - h_star) / (4 * Real.log ((1 + b) / μ))) * Real.log T ≤ K) :
    let A0 := (1 + b) / μ
    T ^ (-h_star / 2) ≤ A0 ^ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
  intro A0
  have hA0_gt1 : 1 < A0 := by dsimp [A0]; rw [one_lt_div hμ]; exact hμ_lt
  have hlogA0 : 0 < Real.log A0 := Real.log_pos hA0_gt1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have h1 : (1 - h_star) / 2 * Real.log T ≤ 2 * (K : ℝ) * Real.log A0 := by
    have hmul := mul_le_mul_of_nonneg_right hcross (by positivity : 0 ≤ 2 * Real.log A0)
    have heq : (1 - h_star) / (4 * Real.log A0) * Real.log T * (2 * Real.log A0) =
        (1 - h_star) / 2 * Real.log T := by field_simp; ring
    linarith
  have hexp : T ^ ((1 - h_star) / 2) ≤ A0 ^ (2 * K) := by
    rw [← Real.rpow_natCast A0 (2 * K), Nat.cast_mul, Nat.cast_ofNat]
    rw [← Real.exp_log (Real.rpow_pos_of_pos hT_pos _), ← Real.exp_log (Real.rpow_pos_of_pos (zero_lt_one.trans hA0_gt1) _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow hT_pos, Real.log_rpow (zero_lt_one.trans hA0_gt1)]
    exact h1
  calc T ^ (-h_star / 2)
      = T ^ ((1 - h_star) / 2 + -(1 / 2 : ℝ)) := by ring_nf
    _ = T ^ ((1 - h_star) / 2) * T ^ (-(1 / 2 : ℝ)) := Real.rpow_add hT_pos _ _
    _ ≤ A0 ^ (2 * K) * T ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hT_pos.le _)

/-- **Regime 2 contrast (vanishing weights away from poles vs near a pole).** -/
theorem vanishing_weight_away_vs_pole (D wj r_away r_pole μ : ℝ)
    (hwj : 0 < wj) (hμ : 0 < μ) (haway : r_away ≤ D - μ) (hpole : r_pole = D - wj) :
    |wj / (D - r_away)| ≤ wj / μ ∧ wj / (D - r_pole) = 1 := by
  have hden_away : μ ≤ D - r_away := by linarith
  have h1 : |wj / (D - r_away)| ≤ wj / μ := by
    rw [abs_of_pos (div_pos hwj (hμ.trans_le hden_away))]
    exact div_le_div_of_nonneg_left hwj.le hμ hden_away
  have h2 : wj / (D - r_pole) = 1 := by
    rw [hpole, show D - (D - wj) = wj by ring, div_self hwj.ne']
  exact ⟨h1, h2⟩

end FixedAndGrowingK

/-! ## Part 3: Near-Critical Memory Exponent Collapse & Stieltjes Blow-Up (Regime 5) -/

section NearCriticalMemory

/-- **Linear collapse of the truncation exponent `γ(b + μ) ≍ μ → 0` as `μ ↓ 0`.** -/
theorem truncGamma_collapse_bounds (b μ : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hμ : 0 < μ) :
    μ / ((b + μ) * Real.log (1 / b)) ≤ truncGamma b (b + μ) ∧
      truncGamma b (b + μ) ≤ μ / (b * Real.log (1 / b)) := by
  have hlog_pos : 0 < Real.log (1 / b) := Real.log_pos (one_lt_div hb0 |>.mpr hb1)
  have hdiv_eq : (b + μ) / b = 1 + μ / b := by field_simp
  have hup_log : Real.log (1 + μ / b) ≤ μ / b :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlo_log : (μ / b) / (1 + μ / b) ≤ Real.log (1 + μ / b) := by
    have hpos : 0 < 1 + μ / b := by positivity
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hsimp : 1 - (1 + μ / b)⁻¹ = (μ / b) / (1 + μ / b) := by field_simp; ring
    linarith
  have hfrac_eq : (μ / b) / (1 + μ / b) = μ / (b + μ) := by field_simp
  unfold truncGamma
  rw [hdiv_eq]
  constructor
  · rw [hfrac_eq] at hlo_log
    rw [div_le_div_iff₀ (by positivity) hlog_pos]
    calc μ * Real.log (1 / b) = (μ / (b + μ)) * ((b + μ) * Real.log (1 / b)) := by field_simp
      _ ≤ Real.log (1 + μ / b) * ((b + μ) * Real.log (1 / b)) :=
          mul_le_mul_of_nonneg_right hlo_log (by positivity)
  · rw [div_le_div_iff₀ hlog_pos (by positivity)]
    calc Real.log (1 + μ / b) * (b * Real.log (1 / b))
        ≤ (μ / b) * (b * Real.log (1 / b)) := mul_le_mul_of_nonneg_right hup_log (by positivity)
      _ = μ * Real.log (1 / b) := by field_simp

/-- Elliptic-integral harmonic measure `h(z)` on `(b, 1)` from Paper 1 Section S18. -/
noncomputable def ellipticParamA (b : ℝ) : ℝ := b / (1 + Real.sqrt (1 - b ^ 2))
noncomputable def ellipticParamA0 (b : ℝ) : ℝ := ellipticParamA b + (ellipticParamA b)⁻¹
noncomputable def ellipticW (b z : ℝ) : ℝ := (z - ellipticParamA b) / (1 - ellipticParamA b * z)
noncomputable def ellipticX (b z : ℝ) : ℝ := ellipticW b z + (ellipticW b z)⁻¹

noncomputable def ellipticIntegrand (A0 t : ℝ) : ℝ :=
  ((t ^ 2 - 4) * (A0 ^ 2 - t ^ 2)) ^ (-(1 / 2 : ℝ))

noncomputable def ellipticH (b z : ℝ) : ℝ :=
  (∫ t in ellipticX b z..ellipticParamA0 b, ellipticIntegrand (ellipticParamA0 b) t) /
    (∫ t in (2 : ℝ)..ellipticParamA0 b, ellipticIntegrand (ellipticParamA0 b) t)

/-- Key algebraic identities for Paper 1's elliptic parameter `a₀ = b / (1 + √(1 - b²))`. -/
theorem elliptic_param_identities {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let a0 := ellipticParamA b
    0 < a0 ∧ a0 < b ∧ a0 < 1 ∧ a0 + a0⁻¹ = 2 / b ∧ b * a0 ^ 2 - 2 * a0 + b = 0 ∧
      ellipticW b b = a0 ∧ ellipticX b b = 2 / b ∧ 2 < ellipticParamA0 b := by
  set a0 := ellipticParamA b
  have h1mb2 : 0 < 1 - b ^ 2 := by nlinarith only [hb0, hb1]
  have hs : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr h1mb2
  have hsq : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1mb2.le
  have ha0_pos : 0 < a0 := div_pos hb0 (by linarith)
  have ha0_lt_b : a0 < b := div_lt_self hb0 (by linarith)
  have ha0_lt_1 : a0 < 1 := ha0_lt_b.trans hb1
  have hsum : a0 + a0⁻¹ = 2 / b := by
    have ha0_def : a0 = b / (1 + Real.sqrt (1 - b ^ 2)) := rfl
    rw [ha0_def]
    field_simp
    nlinarith only [hsq]
  have hquad : b * a0 ^ 2 - 2 * a0 + b = 0 := by
    have h := congrArg (fun u => b * a0 * u) hsum
    field_simp at h
    linarith
  have hWb : ellipticW b b = a0 := by
    unfold ellipticW
    change (b - a0) / (1 - a0 * b) = a0
    have hden : 0 < 1 - a0 * b := by nlinarith only [ha0_pos, ha0_lt_1, hb0, hb1]
    rw [div_eq_iff hden.ne']
    linarith [hquad]
  have hXb : ellipticX b b = 2 / b := by
    unfold ellipticX
    rw [hWb]
    exact hsum
  have hA0_gt2 : 2 < ellipticParamA0 b := by
    unfold ellipticParamA0
    change 2 < a0 + a0⁻¹
    rw [hsum, lt_div_iff₀ hb0]
    linarith
  exact ⟨ha0_pos, ha0_lt_b, ha0_lt_1, hsum, hquad, hWb, hXb, hA0_gt2⟩

/-- **Linear gap `A₀ - x(b + μ) ≍ μ` as `μ ↓ 0` on `(0, (1 - b)/2]`.** -/
theorem ellipticX_gap_linear_bounds {b μ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ (1 - b) / 2) :
    let A0 := ellipticParamA0 b
    let a0 := ellipticParamA b
    let w_hi := ellipticW b ((1 + b) / 2)
    a0 < ellipticW b (b + μ) ∧ ellipticW b (b + μ) ≤ w_hi ∧ w_hi < 1 ∧
      ellipticX b ((1 + b) / 2) ≤ ellipticX b (b + μ) ∧
      2 < ellipticX b ((1 + b) / 2) ∧ ellipticX b (b + μ) < A0 ∧
      ((1 - w_hi ^ 2) * (1 - a0 ^ 2)) * μ ≤ A0 - ellipticX b (b + μ) ∧
      A0 - ellipticX b (b + μ) ≤ ((1 - a0 ^ 2) ^ 2 / (a0 ^ 2 * (1 - a0 * ((1 + b) / 2)) ^ 2)) * μ := by
  obtain ⟨ha0_pos, _, ha0_lt_1, hsum, hquad, _, _, _⟩ := elliptic_param_identities hb0 hb1
  set a0 := ellipticParamA b
  set A0 := ellipticParamA0 b
  set z := b + μ
  have hz_hi : z ≤ (1 + b) / 2 := by dsimp [z]; linarith
  have hz_pos : 0 < z := by dsimp [z]; linarith
  have hz_lt1 : z < 1 := by dsimp [z]; linarith
  have hw_den_z : 0 < 1 - a0 * z := by nlinarith only [ha0_pos, ha0_lt_1, hz_pos, hz_lt1]
  have hw_den_b : 0 < 1 - a0 * b := by nlinarith only [ha0_pos, ha0_lt_1, hb0, hb1]
  have hw_den_hi : 0 < 1 - a0 * ((1 + b) / 2) := by nlinarith only [ha0_pos, ha0_lt_1, hb0, hb1]
  have hW_diff : ellipticW b z - a0 = (1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)) := by
    unfold ellipticW
    change (z - a0) / (1 - a0 * z) - a0 = _
    have hstep : (z - a0) / (1 - a0 * z) - a0 = (z - a0 - a0 * (1 - a0 * z)) / (1 - a0 * z) := by
      apply mul_right_cancel₀ hw_den_z.ne'
      rw [sub_mul, div_mul_cancel₀ _ hw_den_z.ne', div_mul_cancel₀ _ hw_den_z.ne']
    have hz_eq : z = b + μ := rfl
    have hnum_eq : (z - a0 - a0 * (1 - a0 * z)) * (1 - a0 * b) = (1 - a0 ^ 2) * μ := by
      rw [hz_eq]
      linear_combination (1 - a0 * b - a0 * μ) * hquad
    rw [hstep, div_eq_div_iff hw_den_z.ne' (mul_pos hw_den_b hw_den_z).ne']
    linear_combination (1 - a0 * z) * hnum_eq
  have h1a02 : 0 < 1 - a0 ^ 2 := by nlinarith only [ha0_pos, ha0_lt_1]
  have hW_gt : a0 < ellipticW b z := by
    have hnum : 0 < (1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)) := by positivity
    linarith
  have hW_le_hi : ellipticW b z ≤ ellipticW b ((1 + b) / 2) := by
    unfold ellipticW
    change (z - a0) / (1 - a0 * z) ≤ ((1 + b) / 2 - a0) / (1 - a0 * ((1 + b) / 2))
    rw [div_le_div_iff₀ hw_den_z hw_den_hi]
    nlinarith only [h1a02, hz_hi]
  have hW_hi_lt1 : ellipticW b ((1 + b) / 2) < 1 := by
    unfold ellipticW
    rw [div_lt_one hw_den_hi]
    have hhalf_lt1 : (1 + b) / 2 < 1 := by linarith
    nlinarith only [ha0_pos, ha0_lt_1, hhalf_lt1]
  have hW_pos : 0 < ellipticW b z := ha0_pos.trans hW_gt
  have hW_hi_pos : 0 < ellipticW b ((1 + b) / 2) := hW_pos.trans_le hW_le_hi
  have hW_lt1 : ellipticW b z < 1 := hW_le_hi.trans_lt hW_hi_lt1
  have hX_lo_gt2 : 2 < ellipticX b ((1 + b) / 2) := by
    unfold ellipticX
    have hsq : 0 < (1 - ellipticW b ((1 + b) / 2)) ^ 2 / ellipticW b ((1 + b) / 2) :=
      div_pos (sq_pos_of_pos (sub_pos.mpr hW_hi_lt1)) hW_hi_pos
    have hid : ellipticW b ((1 + b) / 2) + (ellipticW b ((1 + b) / 2))⁻¹ - 2 =
        (1 - ellipticW b ((1 + b) / 2)) ^ 2 / ellipticW b ((1 + b) / 2) := by
      field_simp; ring
    linarith
  have hX_mono : ellipticX b ((1 + b) / 2) ≤ ellipticX b z := by
    unfold ellipticX
    have heq : ellipticW b z + (ellipticW b z)⁻¹ - (ellipticW b ((1 + b) / 2) + (ellipticW b ((1 + b) / 2))⁻¹) =
        (ellipticW b ((1 + b) / 2) - ellipticW b z) * (1 - ellipticW b z * ellipticW b ((1 + b) / 2)) /
          (ellipticW b z * ellipticW b ((1 + b) / 2)) := by
      field_simp; ring
    have h1w2 : 0 ≤ 1 - ellipticW b z * ellipticW b ((1 + b) / 2) := by
      nlinarith only [hW_pos, hW_lt1, hW_hi_pos, hW_hi_lt1]
    have hnonneg : 0 ≤ (ellipticW b ((1 + b) / 2) - ellipticW b z) *
        (1 - ellipticW b z * ellipticW b ((1 + b) / 2)) /
          (ellipticW b z * ellipticW b ((1 + b) / 2)) :=
      div_nonneg (mul_nonneg (by linarith) h1w2) (mul_pos hW_pos hW_hi_pos).le
    linarith
  have hA0_sub_X : A0 - ellipticX b z =
      (ellipticW b z - a0) * (1 - a0 * ellipticW b z) / (a0 * ellipticW b z) := by
    dsimp [A0, a0]; unfold ellipticParamA0 ellipticX
    have ha0_ne : ellipticParamA b ≠ 0 := ha0_pos.ne'
    have hWz_ne : ellipticW b z ≠ 0 := hW_pos.ne'
    field_simp [ha0_ne, hWz_ne]; ring
  have h1a0w : 0 < 1 - a0 * ellipticW b z := by nlinarith only [ha0_pos, ha0_lt_1, hW_pos, hW_lt1]
  have hX_lt_A0 : ellipticX b z < A0 := by
    have h1 : 0 < (ellipticW b z - a0) * (1 - a0 * ellipticW b z) / (a0 * ellipticW b z) :=
      div_pos (mul_pos (sub_pos.mpr hW_gt) h1a0w) (mul_pos ha0_pos hW_pos)
    linarith
  have hgap_lo : (1 - ellipticW b ((1 + b) / 2) ^ 2) * (1 - a0 ^ 2) * μ ≤ A0 - ellipticX b z := by
    rw [hA0_sub_X, hW_diff]
    have h1 : 1 - ellipticW b ((1 + b) / 2) ^ 2 ≤ 1 - a0 * ellipticW b z := by
      have : a0 * ellipticW b z ≤ ellipticW b ((1 + b) / 2) ^ 2 := by
        nlinarith only [ha0_pos, hW_gt, hW_le_hi, hW_pos, hW_hi_pos]
      linarith
    have hden1 : (1 - a0 * b) * (1 - a0 * z) ≤ 1 := by
      have : 1 - a0 * b ≤ 1 := by nlinarith only [ha0_pos, hb0]
      have : 1 - a0 * z ≤ 1 := by nlinarith only [ha0_pos, hz_pos]
      nlinarith only [hw_den_b, hw_den_z, ‹1 - a0 * b ≤ 1›, ‹1 - a0 * z ≤ 1›]
    have hden2 : a0 * ellipticW b z ≤ 1 := by nlinarith only [ha0_pos, ha0_lt_1, hW_pos, hW_lt1]
    have hB : 0 ≤ (1 - a0 ^ 2) * μ := mul_nonneg h1a02.le hμ0.le
    have hfrac1 : (1 - a0 ^ 2) * μ ≤ (1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)) :=
      le_div_self hB (mul_pos hw_den_b hw_den_z) hden1
    have hwhi_nonneg : 0 ≤ 1 - ellipticW b ((1 + b) / 2) ^ 2 := by
      nlinarith only [hW_hi_pos, hW_hi_lt1]
    have hstep1 : (1 - ellipticW b ((1 + b) / 2) ^ 2) * ((1 - a0 ^ 2) * μ) ≤
        (1 - a0 * ellipticW b z) * ((1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z))) :=
      mul_le_mul h1 hfrac1 hB h1a0w.le
    have hstep2 : (1 - a0 * ellipticW b z) * ((1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z))) ≤
        ((1 - a0 * ellipticW b z) * ((1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)))) / (a0 * ellipticW b z) :=
      le_div_self (mul_nonneg h1a0w.le (div_nonneg hB (mul_pos hw_den_b hw_den_z).le))
        (mul_pos ha0_pos hW_pos) hden2
    calc (1 - ellipticW b ((1 + b) / 2) ^ 2) * (1 - a0 ^ 2) * μ
        = (1 - ellipticW b ((1 + b) / 2) ^ 2) * ((1 - a0 ^ 2) * μ) := by ring
      _ ≤ ((1 - a0 * ellipticW b z) * ((1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)))) / (a0 * ellipticW b z) :=
          hstep1.trans hstep2
      _ = (1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)) * (1 - a0 * ellipticW b z) / (a0 * ellipticW b z) := by
          ring
  have hgap_hi : A0 - ellipticX b z ≤
      ((1 - a0 ^ 2) ^ 2 / (a0 ^ 2 * (1 - a0 * ((1 + b) / 2)) ^ 2)) * μ := by
    rw [hA0_sub_X, hW_diff]
    have hnum_le : 1 - a0 * ellipticW b z ≤ 1 - a0 ^ 2 := by
      have : a0 ^ 2 ≤ a0 * ellipticW b z := by nlinarith only [ha0_pos, hW_gt]
      linarith
    have hden_ge1 : (1 - a0 * ((1 + b) / 2)) ^ 2 ≤ (1 - a0 * b) * (1 - a0 * z) := by
      have h1 : 1 - a0 * ((1 + b) / 2) ≤ 1 - a0 * b := by nlinarith only [ha0_pos, hb1]
      have h2 : 1 - a0 * ((1 + b) / 2) ≤ 1 - a0 * z := by nlinarith only [ha0_pos, hz_hi]
      exact mul_le_mul h1 h2 hw_den_hi.le hw_den_b.le |>.trans_eq' (by ring)
    have hden_ge2 : a0 ^ 2 ≤ a0 * ellipticW b z := by nlinarith only [ha0_pos, hW_gt]
    have hprod_ge : a0 ^ 2 * (1 - a0 * ((1 + b) / 2)) ^ 2 ≤
        ((1 - a0 * b) * (1 - a0 * z)) * (a0 * ellipticW b z) := by
      have hm := mul_le_mul hden_ge1 hden_ge2 (sq_nonneg a0) (mul_pos hw_den_b hw_den_z).le
      linarith
    have heq_lhs : (1 - a0 ^ 2) * μ / ((1 - a0 * b) * (1 - a0 * z)) * (1 - a0 * ellipticW b z) /
        (a0 * ellipticW b z) =
        ((1 - a0 ^ 2) * (1 - a0 * ellipticW b z) * μ) /
          (((1 - a0 * b) * (1 - a0 * z)) * (a0 * ellipticW b z)) := by
      rw [div_mul_eq_mul_div, div_div]; ring
    have heq_rhs : (1 - a0 ^ 2) ^ 2 / (a0 ^ 2 * (1 - a0 * ((1 + b) / 2)) ^ 2) * μ =
        ((1 - a0 ^ 2) * (1 - a0 ^ 2) * μ) / (a0 ^ 2 * (1 - a0 * ((1 + b) / 2)) ^ 2) := by
      rw [div_mul_eq_mul_div]; ring
    rw [heq_lhs, heq_rhs]
    refine div_le_div₀ (mul_nonneg (mul_nonneg h1a02.le h1a02.le) hμ0.le) ?_
      (mul_pos (sq_pos_of_pos ha0_pos) (sq_pos_of_pos hw_den_hi)) hprod_ge
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le h1a02.le) hμ0.le
  exact ⟨hW_gt, hW_le_hi, hW_hi_lt1, hX_mono, hX_lo_gt2, hX_lt_A0, hgap_lo, hgap_hi⟩

/-- Exact evaluation `∫ t in x..A, (A - t)^(-(1/2)) = 2 * √(A - x)` for `x ≤ A`. -/
theorem integral_inv_sqrt_sub {x A : ℝ} :
    ∫ t in x..A, (A - t) ^ (-(1 / 2 : ℝ)) = 2 * (A - x) ^ (1 / 2 : ℝ) := by
  have hcomp : ∫ t in x..A, (A - t) ^ (-(1 / 2 : ℝ)) = ∫ u in (0 : ℝ)..(A - x), u ^ (-(1 / 2 : ℝ)) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) A (a := x) (b := A)
    simpa [sub_self] using h
  rw [hcomp, integral_rpow (Or.inl (by norm_num : -(1 / 2 : ℝ) > -1))]
  rw [Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ) + 1) ≠ 0), sub_zero]
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num]
  ring

theorem integral_inv_sqrt_sub_eq_sqrt {x A : ℝ} (_hx : x ≤ A) :
    ∫ t in x..A, (A - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (A - x) := by
  rw [integral_inv_sqrt_sub, Real.sqrt_eq_rpow]

/-- **Square-root collapse of the harmonic measure exponent `h(b + μ) ≍ √μ → 0` (Regime 5).**
Using Paper 1's exact elliptic-integral formula `ellipticH b (b + μ)`, proves explicit positive
constants `0 < c₁ ≤ c₂` depending only on `b ∈ (0, 1)` such that for all `μ ∈ (0, (1 - b)/2]`,
`c₁ √μ ≤ ellipticH b (b + μ) ≤ c₂ √μ`. -/
theorem near_critical_elliptic_sqrt_collapse {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ c1 > 0, ∃ c2 > 0, ∀ μ ∈ Ioc (0 : ℝ) ((1 - b) / 2),
      c1 * Real.sqrt μ ≤ ellipticH b (b + μ) ∧ ellipticH b (b + μ) ≤ c2 * Real.sqrt μ := by
  obtain ⟨ha0_pos, _, ha0_lt_1, hsum, _, _, _, hA0_gt2⟩ := elliptic_param_identities hb0 hb1
  set a0 := ellipticParamA b
  set A0 := ellipticParamA0 b
  set x_lo := ellipticX b ((1 + b) / 2)
  set w_hi := ellipticW b ((1 + b) / 2)
  have hhalf_pos : (0 : ℝ) < (1 - b) / 2 := by linarith
  obtain ⟨_, _, hw_hi_lt1, _, hx_lo_gt2, hx_lo_lt_A0, _, _⟩ :=
    ellipticX_gap_linear_bounds hb0 hb1 hhalf_pos le_rfl
  have hx_lo_eq : ellipticX b (b + (1 - b) / 2) = x_lo := by congr 1; ring
  rw [hx_lo_eq] at hx_lo_lt_A0
  set mid := (2 + A0) / 2
  have h2_lt_mid : 2 < mid := by dsimp [mid]; linarith
  have hmid_lt_A0 : mid < A0 := by dsimp [mid]; linarith
  have hint_sub_A0 (x : ℝ) :
      IntervalIntegrable (fun t => (A0 - t) ^ (-(1 / 2 : ℝ))) volume x A0 := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) (A0 - x) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    have h2 := h1.comp_sub_left A0
    simpa [sub_sub_cancel] using h2.symm
  have hint_sub_2 : IntervalIntegrable (fun t => (t - 2) ^ (-(1 / 2 : ℝ))) volume (2 : ℝ) mid := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) (mid - 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    have h2 := h1.comp_sub_right (2 : ℝ)
    simpa using h2
  set K_L := (4 * ((A0 - mid) * (A0 + 2))) ^ (-(1 / 2 : ℝ))
  have hI_nonneg : ∀ t ∈ Icc (2 : ℝ) A0, 0 ≤ ellipticIntegrand A0 t := fun t ht => by
    unfold ellipticIntegrand
    exact Real.rpow_nonneg (mul_nonneg (by nlinarith only [ht.1]) (by nlinarith only [ht.1, ht.2])) _
  have hI_meas : Measurable (ellipticIntegrand A0) := by
    unfold ellipticIntegrand
    exact ((measurable_id.pow_const 2 |>.sub measurable_const).mul
      (measurable_const.sub (measurable_id.pow_const 2))).pow_const (-(1 / 2 : ℝ))
  have hint_left : IntervalIntegrable (ellipticIntegrand A0) volume (2 : ℝ) mid := by
    have hdom := hint_sub_2.const_mul K_L
    refine hdom.mono_fun hI_meas.aestronglyMeasurable ?_
    have hIoo_ae : ∀ᵐ t ∂(volume.restrict (uIoc (2 : ℝ) mid)), t ∈ Ioo (2 : ℝ) mid := by
      rw [uIoc_of_le h2_lt_mid.le, ae_restrict_iff' measurableSet_Ioc]
      have hne : ({mid} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton mid
      filter_upwards [hne] with t ht_ne ht_mem
      exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
    filter_upwards [hIoo_ae] with t ht
    have hnonneg : 0 ≤ ellipticIntegrand A0 t := hI_nonneg t ⟨ht.1.le, ht.2.le.trans hmid_lt_A0.le⟩
    have hAmid : 0 < A0 - mid := sub_pos.mpr hmid_lt_A0
    have hKL_nonneg : 0 ≤ K_L := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (mul_nonneg hKL_nonneg
      (Real.rpow_nonneg (by linarith [ht.1]) _))]
    have hAt : A0 - mid ≤ A0 - t := by linarith [ht.2]
    have hA2 : A0 + 2 ≤ A0 + t := by linarith [ht.1]
    have hprod : (A0 - mid) * (A0 + 2) ≤ (A0 - t) * (A0 + t) :=
      mul_le_mul hAt hA2 (by linarith) (by linarith [ht.2, hmid_lt_A0])
    have ht_sq : 0 < A0 ^ 2 - t ^ 2 := by nlinarith only [ht.1, ht.2, hmid_lt_A0, hA0_gt2]
    have h1 : 4 * ((A0 - mid) * (A0 + 2)) ≤ (t + 2) * (A0 ^ 2 - t ^ 2) := by
      have ht2 : 4 ≤ t + 2 := by linarith [ht.1]
      have hA2t2 : (A0 - t) * (A0 + t) = A0 ^ 2 - t ^ 2 := by ring
      calc 4 * ((A0 - mid) * (A0 + 2))
          ≤ 4 * (A0 ^ 2 - t ^ 2) := by linarith [hprod, hA2t2]
        _ ≤ (t + 2) * (A0 ^ 2 - t ^ 2) := mul_le_mul_of_nonneg_right ht2 ht_sq.le
    have hpos_L : 0 < 4 * ((A0 - mid) * (A0 + 2)) := by positivity
    have ht_sub : 0 < t - 2 := sub_pos.mpr ht.1
    have ht_plus : 0 < (t + 2) * (A0 ^ 2 - t ^ 2) := mul_pos (by linarith [ht.1]) ht_sq
    unfold ellipticIntegrand
    rw [show (t ^ 2 - 4) * (A0 ^ 2 - t ^ 2) = (t - 2) * ((t + 2) * (A0 ^ 2 - t ^ 2)) by ring]
    dsimp [K_L]
    rw [← Real.mul_rpow hpos_L.le ht_sub.le, mul_comm (4 * ((A0 - mid) * (A0 + 2))) (t - 2)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos ht_sub hpos_L)
      (mul_le_mul_of_nonneg_left h1 ht_sub.le) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hint_subinterval : ∀ x ∈ Ioo (2 : ℝ) A0,
      IntervalIntegrable (ellipticIntegrand A0) volume x A0 := fun x hx => by
    set K_x := ((x ^ 2 - 4) * (A0 + x)) ^ (-(1 / 2 : ℝ))
    have hdom := (hint_sub_A0 x).const_mul K_x
    refine hdom.mono_fun hI_meas.aestronglyMeasurable ?_
    have hIoo_ae : ∀ᵐ t ∂(volume.restrict (uIoc x A0)), t ∈ Ioo x A0 := by
      rw [uIoc_of_le hx.2.le, ae_restrict_iff' measurableSet_Ioc]
      have hne : ({A0} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton A0
      filter_upwards [hne] with t ht_ne ht_mem
      exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
    filter_upwards [hIoo_ae] with t ht
    have hnonneg : 0 ≤ ellipticIntegrand A0 t := hI_nonneg t ⟨hx.1.le.trans ht.1.le, ht.2.le⟩
    have hx2_4 : 0 < x ^ 2 - 4 := by nlinarith only [hx.1]
    have hAx : 0 < A0 + x := by linarith [hx.1]
    have hpos_x : 0 < (x ^ 2 - 4) * (A0 + x) := mul_pos hx2_4 hAx
    have hKx_nonneg : 0 ≤ K_x := Real.rpow_nonneg hpos_x.le _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (mul_nonneg hKx_nonneg
      (Real.rpow_nonneg (by linarith [ht.2]) _))]
    have h1 : (x ^ 2 - 4) * (A0 + x) ≤ (t ^ 2 - 4) * (A0 + t) :=
      mul_le_mul (by nlinarith only [hx.1, ht.1]) (by linarith [ht.1]) hAx.le (by nlinarith only [hx.1, ht.1])
    have htA : 0 < A0 - t := sub_pos.mpr ht.2
    have ht_prod : 0 < (t ^ 2 - 4) * (A0 + t) := hpos_x.trans_le h1
    unfold ellipticIntegrand
    rw [show (t ^ 2 - 4) * (A0 ^ 2 - t ^ 2) = (A0 - t) * ((t ^ 2 - 4) * (A0 + t)) by ring]
    dsimp [K_x]
    rw [← Real.mul_rpow hpos_x.le htA.le, mul_comm ((x ^ 2 - 4) * (A0 + x)) (A0 - t)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos htA hpos_x)
      (mul_le_mul_of_nonneg_left h1 htA.le) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  set D_ell := ∫ t in (2 : ℝ)..A0, ellipticIntegrand A0 t
  have hD_ell_pos : 0 < D_ell := by
    have hsplit : D_ell = (∫ t in (2 : ℝ)..mid, ellipticIntegrand A0 t) +
        (∫ t in mid..A0, ellipticIntegrand A0 t) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_left
        (hint_subinterval mid ⟨h2_lt_mid, hmid_lt_A0⟩)).symm
    have h1_nonneg : 0 ≤ ∫ t in (2 : ℝ)..mid, ellipticIntegrand A0 t :=
      intervalIntegral.integral_nonneg h2_lt_mid.le fun t ht =>
        hI_nonneg t ⟨ht.1, ht.2.trans hmid_lt_A0.le⟩
    set K_lo_mid := ((A0 ^ 2 - 4) * (2 * A0)) ^ (-(1 / 2 : ℝ))
    have hK_lo_mid_pos : 0 < K_lo_mid := by
      dsimp [K_lo_mid]
      exact Real.rpow_pos_of_pos (mul_pos (by nlinarith only [hA0_gt2]) (by linarith)) _
    have h2_ge : K_lo_mid * (2 * Real.sqrt (A0 - mid)) ≤ ∫ t in mid..A0, ellipticIntegrand A0 t := by
      rw [← integral_inv_sqrt_sub_eq_sqrt hmid_lt_A0.le, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hmid_lt_A0.le
        ((hint_sub_A0 mid).const_mul K_lo_mid)
        (hint_subinterval mid ⟨h2_lt_mid, hmid_lt_A0⟩) fun t ht => ?_
      rcases eq_or_lt_of_le ht.2 with rfl | htA
      · simp [ellipticIntegrand]
      have ht2 : 2 < t := h2_lt_mid.trans_le ht.1
      have h1 : (t ^ 2 - 4) * (A0 + t) ≤ (A0 ^ 2 - 4) * (2 * A0) :=
        mul_le_mul (by nlinarith only [ht2, ht.2]) (by linarith [ht.2]) (by linarith) (by nlinarith only [hA0_gt2])
      have htA_pos : 0 < A0 - t := sub_pos.mpr htA
      have ht_prod : 0 < (t ^ 2 - 4) * (A0 + t) := mul_pos (by nlinarith only [ht2]) (by linarith)
      unfold ellipticIntegrand
      rw [show (t ^ 2 - 4) * (A0 ^ 2 - t ^ 2) = (A0 - t) * ((t ^ 2 - 4) * (A0 + t)) by ring]
      dsimp [K_lo_mid]
      rw [← Real.mul_rpow (mul_pos (by nlinarith only [hA0_gt2]) (by linarith : 0 < 2 * A0)).le htA_pos.le,
        mul_comm ((A0 ^ 2 - 4) * (2 * A0)) (A0 - t)]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos htA_pos ht_prod)
        (mul_le_mul_of_nonneg_left h1 htA_pos.le) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have h2_pos : 0 < K_lo_mid * (2 * Real.sqrt (A0 - mid)) :=
      mul_pos hK_lo_mid_pos (mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hmid_lt_A0)))
    linarith
  set K_lo := ((A0 ^ 2 - 4) * (2 * A0)) ^ (-(1 / 2 : ℝ))
  set K_hi := ((x_lo ^ 2 - 4) * (A0 + x_lo)) ^ (-(1 / 2 : ℝ))
  set c_gap_lo := (1 - w_hi ^ 2) * (1 - a0 ^ 2)
  set c_gap_hi := (1 - a0 ^ 2) ^ 2 / (a0 ^ 2 * (1 - a0 * ((1 + b) / 2)) ^ 2)
  have hK_lo_pos : 0 < K_lo :=
    Real.rpow_pos_of_pos (mul_pos (by nlinarith only [hA0_gt2]) (by linarith)) _
  have hK_hi_pos : 0 < K_hi :=
    Real.rpow_pos_of_pos (mul_pos (by nlinarith only [hx_lo_gt2]) (by linarith)) _
  have hw_hi_pos : 0 < w_hi := by
    dsimp [w_hi]; unfold ellipticW
    exact div_pos (by linarith [‹a0 < b›]) (by nlinarith only [ha0_pos, ha0_lt_1, hb0, hb1])
  have h1a02 : 0 < 1 - a0 ^ 2 := by nlinarith only [ha0_pos, ha0_lt_1]
  have hc_gap_lo_pos : 0 < c_gap_lo := by
    dsimp [c_gap_lo]
    exact mul_pos (by nlinarith only [hw_hi_pos, hw_hi_lt1]) h1a02
  have hc_gap_hi_pos : 0 < c_gap_hi := by
    dsimp [c_gap_hi]; have hden : 0 < 1 - a0 * ((1 + b) / 2) := by nlinarith only [ha0_pos, ha0_lt_1, hb0, hb1]
    exact div_pos (sq_pos_of_pos h1a02) (mul_pos (sq_pos_of_pos ha0_pos) (sq_pos_of_pos hden))
  refine ⟨2 * K_lo * Real.sqrt c_gap_lo / D_ell, by positivity,
    2 * K_hi * Real.sqrt c_gap_hi / D_ell, by positivity, fun μ hμ => ?_⟩
  obtain ⟨_, _, _, hx_ge_lo, _, hx_lt_A0, hgap_lo, hgap_hi⟩ :=
    ellipticX_gap_linear_bounds hb0 hb1 hμ.1 hμ.2
  set x := ellipticX b (b + μ)
  have hx_gt2 : 2 < x := hx_lo_gt2.trans_le hx_ge_lo
  have hint_num := hint_subinterval x ⟨hx_gt2, hx_lt_A0⟩
  have hnum_lo : K_lo * (2 * Real.sqrt (A0 - x)) ≤ ∫ t in x..A0, ellipticIntegrand A0 t := by
    rw [← integral_inv_sqrt_sub_eq_sqrt hx_lt_A0.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx_lt_A0.le
      ((hint_sub_A0 x).const_mul K_lo) hint_num fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with rfl | htA
    · dsimp only [A0]
      simp only [ellipticIntegrand, sub_self, mul_zero, Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
      rfl
    have ht2 : 2 < t := hx_gt2.trans_le ht.1
    have h1 : (t ^ 2 - 4) * (A0 + t) ≤ (A0 ^ 2 - 4) * (2 * A0) :=
      mul_le_mul (by nlinarith only [ht2, ht.2]) (by linarith [ht.2]) (by linarith) (by nlinarith only [hA0_gt2])
    have htA_pos : 0 < A0 - t := sub_pos.mpr htA
    have ht_prod : 0 < (t ^ 2 - 4) * (A0 + t) := mul_pos (by nlinarith only [ht2]) (by linarith)
    unfold ellipticIntegrand
    rw [show (t ^ 2 - 4) * (A0 ^ 2 - t ^ 2) = (A0 - t) * ((t ^ 2 - 4) * (A0 + t)) by ring]
    dsimp [K_lo]
    rw [← Real.mul_rpow (mul_pos (by nlinarith only [hA0_gt2]) (by linarith : 0 < 2 * A0)).le htA_pos.le,
      mul_comm ((A0 ^ 2 - 4) * (2 * A0)) (A0 - t)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos htA_pos ht_prod)
      (mul_le_mul_of_nonneg_left h1 htA_pos.le) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hnum_hi : ∫ t in x..A0, ellipticIntegrand A0 t ≤ K_hi * (2 * Real.sqrt (A0 - x)) := by
    rw [← integral_inv_sqrt_sub_eq_sqrt hx_lt_A0.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx_lt_A0.le
      hint_num ((hint_sub_A0 x).const_mul K_hi) fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with rfl | htA
    · simp only [ellipticIntegrand]
      rw [sub_self, mul_zero, Real.zero_rpow (by norm_num)]
      exact mul_nonneg hK_hi_pos.le (Real.rpow_nonneg (by rw [show ellipticParamA0 b - A0 = 0 by dsimp [A0]; ring]) _)
    have hxt : x_lo ≤ t := hx_ge_lo.trans ht.1
    have h1 : (x_lo ^ 2 - 4) * (A0 + x_lo) ≤ (t ^ 2 - 4) * (A0 + t) :=
      mul_le_mul (by nlinarith only [hx_lo_gt2, hxt]) (by linarith) (by linarith)
        (by nlinarith only [hx_lo_gt2, hxt])
    have htA_pos : 0 < A0 - t := sub_pos.mpr htA
    have hxlo_prod : 0 < (x_lo ^ 2 - 4) * (A0 + x_lo) :=
      mul_pos (by nlinarith only [hx_lo_gt2]) (by linarith)
    have ht_prod : 0 < (t ^ 2 - 4) * (A0 + t) := hxlo_prod.trans_le h1
    unfold ellipticIntegrand
    rw [show (t ^ 2 - 4) * (A0 ^ 2 - t ^ 2) = (A0 - t) * ((t ^ 2 - 4) * (A0 + t)) by ring]
    dsimp [K_hi]
    rw [← Real.mul_rpow hxlo_prod.le htA_pos.le, mul_comm ((x_lo ^ 2 - 4) * (A0 + x_lo)) (A0 - t)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos htA_pos hxlo_prod)
      (mul_le_mul_of_nonneg_left h1 htA_pos.le) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hsqrt_lo : Real.sqrt c_gap_lo * Real.sqrt μ ≤ Real.sqrt (A0 - x) := by
    rw [← Real.sqrt_mul hc_gap_lo_pos.le]
    exact Real.sqrt_le_sqrt hgap_lo
  have hsqrt_hi : Real.sqrt (A0 - x) ≤ Real.sqrt c_gap_hi * Real.sqrt μ := by
    rw [← Real.sqrt_mul hc_gap_hi_pos.le]
    exact Real.sqrt_le_sqrt hgap_hi
  unfold ellipticH
  change _ ≤ (∫ t in x..A0, ellipticIntegrand A0 t) / D_ell ∧ (∫ t in x..A0, ellipticIntegrand A0 t) / D_ell ≤ _
  constructor
  · rw [show 2 * K_lo * Real.sqrt c_gap_lo / D_ell * Real.sqrt μ =
        (K_lo * (2 * (Real.sqrt c_gap_lo * Real.sqrt μ))) / D_ell by ring]
    refine div_le_div_of_nonneg_right ?_ hD_ell_pos.le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_lo two_pos.le) hK_lo_pos.le).trans hnum_lo
  · rw [show 2 * K_hi * Real.sqrt c_gap_hi / D_ell * Real.sqrt μ =
        (K_hi * (2 * (Real.sqrt c_gap_hi * Real.sqrt μ))) / D_ell by ring]
    refine div_le_div_of_nonneg_right ?_ hD_ell_pos.le
    exact hnum_hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_hi two_pos.le) hK_hi_pos.le)

/-- **Stieltjes pole blow-up as root gap `μ → 0`.** -/
theorem stieltjes_pole_blowup {K : ℕ} (w r : Fin K → ℝ) (i0 : Fin K) (D μ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hDr : ∀ i, r i < D) (hgap : D - r i0 ≤ μ) :
    w i0 / μ ≤ stieltjesSum w r D := by
  unfold stieltjesSum
  have hterm : w i0 / μ ≤ w i0 / (D - r i0) :=
    div_le_div_of_nonneg_left (hw i0) (sub_pos.mpr (hDr i0)) hgap
  have hsingle : w i0 / (D - r i0) ≤ ∑ i, w i / (D - r i) :=
    Finset.single_le_sum (fun i _ => div_nonneg (hw i) (sub_pos.mpr (hDr i)).le) (Finset.mem_univ i0)
  exact hterm.trans hsingle

/-- **Vanishing polynomial rate at `μ = 0`.** For any target exponent `α > 0`, whenever
`h ≤ 2 α` (guaranteed for small `μ > 0` by `near_critical_elliptic_sqrt_collapse`),
`T^{-α} ≤ T^{-h/2}` for all `T ≥ 1`. -/
theorem vanishing_root_gap_no_polynomial_rate {h α T : ℝ} (hT : 1 ≤ T) (h_le : h ≤ 2 * α) :
    T ^ (-α) ≤ T ^ (-h / 2) :=
  Real.rpow_le_rpow_of_exponent_le hT (by linarith)

end NearCriticalMemory

/-! ## Part 4: Fold Discontinuity & Impossibility Boundary (Regime 6) -/

section FoldDiscontinuity

/-- Exact Pythagorean rational fold witness parameters. -/
noncomputable def foldAbar : ℝ := 1 / 20
noncomputable def foldA : ℝ := 2 / 5
noncomputable def foldSF : ℝ := 1
noncomputable def foldSX : ℝ := 1 / 2
noncomputable def foldTheta : ℝ := 1 / 2
noncomputable def foldR1 : ℝ := 11 / 20
noncomputable def foldR2 : ℝ := 4 / 5
noncomputable def foldDc : ℝ := 9 / 10
noncomputable def foldW1 : ℝ := 49 / 10125
noncomputable def foldW2 : ℝ := 436 / 10125

noncomputable def foldF (w1 w2 D : ℝ) : ℝ :=
  postCutF foldAbar foldA foldSF foldSX foldTheta ![w1, w2] ![foldR1, foldR2] D

/-- Helper: exact evaluation of `kappaLow` at `foldDc = 9/10` (`= 9/20`) and at `foldR1 = 11/20` (`= 11/20`). -/
theorem fold_kappa_exact_values :
    kappaLow foldAbar foldA foldSF foldSX foldDc = 9 / 20 ∧
      kappaLow foldAbar foldA foldSF foldSX foldR1 = 11 / 20 := by
  unfold kappaLow foldAbar foldA foldSF foldSX foldDc foldR1
  have h1 : Real.sqrt (((9 / 10 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2) = 3 / 4 := by
    rw [show ((9 / 10 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2 = (3 / 4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt (((11 / 20 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2) = 3 / 10 := by
    rw [show ((11 / 20 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2 = (3 / 10 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h1, h2]
  constructor <;> norm_num

/-- **Exact fold equation `F(D_c; θ) = 0`.** -/
theorem fold_witness_eq_zero : foldF foldW1 foldW2 foldDc = 0 := by
  unfold foldF postCutF stieltjesSum
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fold_kappa_exact_values.1]
  unfold foldTheta foldW1 foldW2 foldR1 foldR2 foldDc
  norm_num

/-- Explicit derivative formula for `kappaLow` on `(a_bar + 2 A σ_F σ_ξ, ∞)`. -/
noncomputable def kappaLowDeriv (a_bar A sF sX D : ℝ) : ℝ :=
  let y := D - a_bar
  let s := Real.sqrt (y ^ 2 - (2 * A * sF * sX) ^ 2)
  ((y - s) + D * (1 - y / s)) / (2 * A * sX ^ 2)

theorem hasDerivAt_kappaLow {a_bar A sF sX D : ℝ} (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hD : a_bar + 2 * A * sF * sX < D) :
    HasDerivAt (kappaLow a_bar A sF sX) (kappaLowDeriv a_bar A sF sX D) D := by
  have ht : 0 < 2 * A * sF * sX := by positivity
  have hdisc : 0 < (D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2 := by nlinarith only [ht, hD]
  have hinner : HasDerivAt (fun x : ℝ => (x - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2) (2 * (D - a_bar)) D := by
    have h1 := ((hasDerivAt_id D).sub_const a_bar).pow 2
    simpa using h1.sub_const ((2 * A * sF * sX) ^ 2)
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt ((x - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2))
      ((2 * (D - a_bar)) / (2 * Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2))) D :=
    hinner.sqrt hdisc.ne'
  have hsqrt_simp : (2 * (D - a_bar)) / (2 * Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) =
      (D - a_bar) / Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2) := by
    field_simp
  rw [hsqrt_simp] at hsqrt
  have hsub : HasDerivAt (fun x : ℝ => (x - a_bar) - Real.sqrt ((x - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2))
      (1 - (D - a_bar) / Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) D :=
    ((hasDerivAt_id D).sub_const a_bar).sub hsqrt
  have hmul := (hasDerivAt_id D).mul hsub
  have hdiv := hmul.div_const (2 * A * sX ^ 2)
  have heq_f : (fun x : ℝ => ((id : ℝ → ℝ) * fun x => x - a_bar -
      Real.sqrt ((x - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) x / (2 * A * sX ^ 2)) =
      kappaLow a_bar A sF sX := by
    ext x; unfold kappaLow; simp [Pi.mul_apply]
  have heq_der : (1 * ((D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) +
      id D * (1 - (D - a_bar) / Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2))) /
      (2 * A * sX ^ 2) = kappaLowDeriv a_bar A sF sX D := by
    unfold kappaLowDeriv; dsimp only [id]; ring
  rw [heq_f, heq_der] at hdiv
  exact hdiv

theorem hasDerivAt_stieltjesSum {K : ℕ} (w r : Fin K → ℝ) {D : ℝ} (hDr : ∀ i, D - r i ≠ 0) :
    HasDerivAt (stieltjesSum w r) (-∑ i, w i / (D - r i) ^ 2) D := by
  unfold stieltjesSum
  have hterm : ∀ i, HasDerivAt (fun x => w i / (x - r i)) (-w i / (D - r i) ^ 2) D := fun i => by
    have h1 : HasDerivAt (fun x => x - r i) 1 D := (hasDerivAt_id D).sub_const (r i)
    have hinv := h1.inv (hDr i)
    simpa [div_eq_mul_inv, neg_div] using hinv.const_mul (w i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  simpa [Finset.sum_neg_distrib, neg_div] using hsum

/-- Explicit derivative of `foldF w1 w2` on `(foldR2, 1]`. -/
noncomputable def foldFDeriv (w1 w2 D : ℝ) : ℝ :=
  1 + foldTheta * (kappaLowDeriv foldAbar foldA foldSF foldSX D *
      stieltjesSum ![w1, w2] ![foldR1, foldR2] D +
    kappaLow foldAbar foldA foldSF foldSX D *
      (-∑ i : Fin 2, (![w1, w2] : Fin 2 → ℝ) i / (D - (![foldR1, foldR2] : Fin 2 → ℝ) i) ^ 2))

theorem hasDerivAt_foldF {w1 w2 D : ℝ} (hD : foldR2 < D) :
    HasDerivAt (foldF w1 w2) (foldFDeriv w1 w2 D) D := by
  have hDmin : foldAbar + 2 * foldA * foldSF * foldSX < D := by
    have : foldAbar + 2 * foldA * foldSF * foldSX < foldR2 := by
      unfold foldAbar foldA foldSF foldSX foldR2; norm_num
    exact this.trans hD
  have hk := hasDerivAt_kappaLow (by unfold foldA; norm_num) (by unfold foldSF; norm_num)
    (by unfold foldSX; norm_num) hDmin
  have hDr : ∀ i : Fin 2, D - (![foldR1, foldR2] : Fin 2 → ℝ) i ≠ 0 := fun i => by
    fin_cases i
    · have : foldR1 < foldR2 := by unfold foldR1 foldR2; norm_num
      dsimp; linarith
    · dsimp; linarith
  have hS := hasDerivAt_stieltjesSum ![w1, w2] ![foldR1, foldR2] hDr
  have hprod := (hk.const_mul foldTheta).mul hS
  have hF := ((hasDerivAt_id D).sub_const 1).add hprod
  have heq_fn : (fun x => id x - 1 + (foldTheta * kappaLow foldAbar foldA foldSF foldSX x) *
      stieltjesSum ![w1, w2] ![foldR1, foldR2] x) = foldF w1 w2 := rfl
  have heq_der : 1 + (foldTheta * kappaLowDeriv foldAbar foldA foldSF foldSX D *
      stieltjesSum ![w1, w2] ![foldR1, foldR2] D +
      foldTheta * kappaLow foldAbar foldA foldSF foldSX D *
      (-∑ i : Fin 2, (![w1, w2] : Fin 2 → ℝ) i / (D - (![foldR1, foldR2] : Fin 2 → ℝ) i) ^ 2)) =
      foldFDeriv w1 w2 D := by
    unfold foldFDeriv; ring
  change HasDerivAt (fun x => id x - 1 + (foldTheta * kappaLow foldAbar foldA foldSF foldSX x) *
      stieltjesSum ![w1, w2] ![foldR1, foldR2] x) _ D at hF
  rw [heq_fn, heq_der] at hF
  exact hF

theorem foldFDeriv_at_Dc : foldFDeriv foldW1 foldW2 foldDc = 0 := by
  unfold foldFDeriv
  rw [fold_kappa_exact_values.1]
  have hkd : kappaLowDeriv foldAbar foldA foldSF foldSX foldDc = -(1 / 10) := by
    unfold kappaLowDeriv foldAbar foldA foldSF foldSX foldDc
    dsimp only
    have hsq : Real.sqrt (((9 / 10 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2) = 3 / 4 := by
      rw [show ((9 / 10 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2 = (3 / 4 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq]; norm_num
  have hSM : stieltjesSum ![foldW1, foldW2] ![foldR1, foldR2] foldDc = 4 / 9 := by
    unfold stieltjesSum
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold foldW1 foldW2 foldR1 foldR2 foldDc
    norm_num
  have hdS : (-∑ i : Fin 2, (![foldW1, foldW2] : Fin 2 → ℝ) i /
      (foldDc - (![foldR1, foldR2] : Fin 2 → ℝ) i) ^ 2) = -(352 / 81) := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold foldW1 foldW2 foldR1 foldR2 foldDc
    norm_num
  rw [hkd, hSM, hdS]
  unfold foldTheta
  norm_num

/-- **Exact fold derivative condition `∂_D F(D_c; θ) = 0`.** -/
theorem fold_witness_deriv_zero : HasDerivAt (foldF foldW1 foldW2) 0 foldDc := by
  have h := hasDerivAt_foldF (w1 := foldW1) (w2 := foldW2) (D := foldDc)
    (by unfold foldR2 foldDc; norm_num)
  rwa [foldFDeriv_at_Dc] at h

/-- On `(a_bar + 2 A σ_F σ_ξ, ∞)`, `kappaLow` is strictly decreasing and `kappaLowDeriv`
is strictly negative and strictly increasing. -/
theorem kappaLow_decreasing_and_deriv_increasing
    {a_bar A sF sX D1 D2 : ℝ} (ha : 0 ≤ a_bar) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hD1 : a_bar + 2 * A * sF * sX < D1) (h12 : D1 < D2) :
    0 < kappaLow a_bar A sF sX D2 ∧
    kappaLow a_bar A sF sX D2 < kappaLow a_bar A sF sX D1 ∧
    kappaLowDeriv a_bar A sF sX D1 < kappaLowDeriv a_bar A sF sX D2 ∧
    kappaLowDeriv a_bar A sF sX D2 < 0 := by
  have ht : 0 < 2 * A * sF * sX := by positivity
  set t := 2 * A * sF * sX
  have hD2 : a_bar + t < D2 := hD1.trans h12
  set y1 := D1 - a_bar
  set y2 := D2 - a_bar
  have hy1 : t < y1 := by dsimp [y1]; linarith
  have hy12 : y1 < y2 := by dsimp [y1, y2]; linarith
  have hy2 : t < y2 := hy1.trans hy12
  have hdisc1 : 0 < y1 ^ 2 - t ^ 2 := by nlinarith only [ht, hy1]
  have hdisc2 : 0 < y2 ^ 2 - t ^ 2 := by nlinarith only [ht, hy2]
  set s1 := Real.sqrt (y1 ^ 2 - t ^ 2)
  set s2 := Real.sqrt (y2 ^ 2 - t ^ 2)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hdisc1
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hdisc2
  have hs1_lt_y1 : s1 < y1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ y1)]
    exact Real.sqrt_lt_sqrt hdisc1.le (by nlinarith only [ht])
  have hs2_lt_y2 : s2 < y2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ y2)]
    exact Real.sqrt_lt_sqrt hdisc2.le (by nlinarith only [ht])
  have hs1_lt_s2 : s1 < s2 := Real.sqrt_lt_sqrt hdisc1.le (by nlinarith only [ht, hy1, hy12])
  have hsq1 : s1 ^ 2 = y1 ^ 2 - t ^ 2 := Real.sq_sqrt hdisc1.le
  have hsq2 : s2 ^ 2 = y2 ^ 2 - t ^ 2 := Real.sq_sqrt hdisc2.le
  have hys1_pos : 0 < y1 - s1 := sub_pos.mpr hs1_lt_y1
  have hys2_pos : 0 < y2 - s2 := sub_pos.mpr hs2_lt_y2
  have hys_dec : y2 - s2 < y1 - s1 := by
    have h1 : (y1 - s1) * (y1 + s1) = t ^ 2 := by nlinarith only [hsq1]
    have h2 : (y2 - s2) * (y2 + s2) = t ^ 2 := by nlinarith only [hsq2]
    have hsum_lt : y1 + s1 < y2 + s2 := add_lt_add hy12 hs1_lt_s2
    have hprod_lt : (y2 - s2) * (y1 + s1) < (y2 - s2) * (y2 + s2) :=
      mul_lt_mul_of_pos_left hsum_lt hys2_pos
    have hys_prod : (y2 - s2) * (y1 + s1) < (y1 - s1) * (y1 + s1) := by linarith
    exact lt_of_mul_lt_mul_right hys_prod (add_pos (ht.trans hy1) hs1_pos).le
  have hDs2_gt1 : 1 < D2 / s2 := by
    rw [one_lt_div hs2_pos]; linarith [show y2 ≤ D2 by dsimp [y2]; linarith]
  have hDs_dec : D2 / s2 < D1 / s1 := by
    have hD1_pos : 0 < D1 := by linarith
    have hD2_pos : 0 < D2 := by linarith
    rw [div_lt_div_iff₀ hs2_pos hs1_pos]
    have hDy : D1 * y2 - D2 * y1 = a_bar * (D2 - D1) := by dsimp [y1, y2]; ring
    have hDy_nonneg : 0 ≤ D1 * y2 - D2 * y1 := by rw [hDy]; exact mul_nonneg ha (sub_pos.mpr h12).le
    have hD1y2_ge : D2 * y1 ≤ D1 * y2 := by linarith
    have hD2y1_nonneg : 0 ≤ D2 * y1 := mul_nonneg hD2_pos.le (ht.trans hy1).le
    have hsq_le : (D2 * y1) ^ 2 ≤ (D1 * y2) ^ 2 :=
      pow_le_pow_left₀ hD2y1_nonneg hD1y2_ge 2
    have hD_sq_lt : D1 ^ 2 < D2 ^ 2 := by nlinarith only [hD1_pos, h12]
    have hsq_diff : D2 ^ 2 * s1 ^ 2 < D1 ^ 2 * s2 ^ 2 := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      nlinarith only [hsq1, hsq2, hsq_le, hD_sq_lt, ht2]
    have hpos_sum : 0 < D2 * s1 + D1 * s2 := by positivity
    nlinarith only [hsq_diff, hpos_sum]
  have hkd_neg_eq : ∀ D y s : ℝ, s > 0 → (y - s) + D * (1 - y / s) = -(y - s) * (D / s - 1) := by
    intro D y s hs; field_simp; ring
  have hkd1 : kappaLowDeriv a_bar A sF sX D1 = -(y1 - s1) * (D1 / s1 - 1) / (2 * A * sX ^ 2) := by
    unfold kappaLowDeriv; dsimp only
    rw [hkd_neg_eq D1 y1 s1 hs1_pos]
  have hkd2 : kappaLowDeriv a_bar A sF sX D2 = -(y2 - s2) * (D2 / s2 - 1) / (2 * A * sX ^ 2) := by
    unfold kappaLowDeriv; dsimp only
    rw [hkd_neg_eq D2 y2 s2 hs2_pos]
  have hkd2_neg : kappaLowDeriv a_bar A sF sX D2 < 0 := by
    rw [hkd2]
    have hnum : 0 < (y2 - s2) * (D2 / s2 - 1) := mul_pos hys2_pos (sub_pos.mpr hDs2_gt1)
    have hden : 0 < 2 * A * sX ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hkd_inc : kappaLowDeriv a_bar A sF sX D1 < kappaLowDeriv a_bar A sF sX D2 := by
    rw [hkd1, hkd2]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hprod : (y2 - s2) * (D2 / s2 - 1) < (y1 - s1) * (D1 / s1 - 1) :=
      mul_lt_mul'' hys_dec (by linarith) hys2_pos.le (sub_pos.mpr hDs2_gt1).le
    linarith
  have hk2_pos : 0 < kappaLow a_bar A sF sX D2 := by
    unfold kappaLow
    have hD2_pos : 0 < D2 := by linarith
    exact div_pos (mul_pos hD2_pos hys2_pos) (by positivity)
  have hk_dec : kappaLow a_bar A sF sX D2 < kappaLow a_bar A sF sX D1 := by
    have hdiff : ∀ z ∈ Icc D1 D2, HasDerivAt (kappaLow a_bar A sF sX) (kappaLowDeriv a_bar A sF sX z) z :=
      fun z hz => hasDerivAt_kappaLow hA hsF hsX (hD1.trans_le hz.1)
    have hcont : ContinuousOn (kappaLow a_bar A sF sX) (Icc D1 D2) := fun z hz =>
      (hdiff z hz).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (kappaLow a_bar A sF sX)
      (kappaLowDeriv a_bar A sF sX) h12 hcont fun z hz => hdiff z (Ioo_subset_Icc_self hz)
    have hkd_c_neg : kappaLowDeriv a_bar A sF sX c < 0 := by
      have hc_gt : a_bar + t < c := hD1.trans hc.1
      set yc := c - a_bar
      have hyc : t < yc := by dsimp [yc]; linarith
      have hdiscc : 0 < yc ^ 2 - t ^ 2 := by nlinarith only [ht, hyc]
      set sc := Real.sqrt (yc ^ 2 - t ^ 2)
      have hsc_pos : 0 < sc := Real.sqrt_pos.mpr hdiscc
      have hsc_lt_yc : sc < yc := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ yc)]
        exact Real.sqrt_lt_sqrt hdiscc.le (by nlinarith only [ht])
      have hDc_gt1 : 1 < c / sc := by rw [one_lt_div hsc_pos]; linarith
      unfold kappaLowDeriv; dsimp only
      rw [hkd_neg_eq c yc sc hsc_pos]
      have hnum : 0 < (yc - sc) * (c / sc - 1) := mul_pos (sub_pos.mpr hsc_lt_yc) (sub_pos.mpr hDc_gt1)
      have hden : 0 < 2 * A * sX ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) hden
    have hslope : (kappaLow a_bar A sF sX D2 - kappaLow a_bar A sF sX D1) / (D2 - D1) < 0 := by
      rw [← hce]; exact hkd_c_neg
    have hD_sub : 0 < D2 - D1 := sub_pos.mpr h12
    rw [div_lt_iff₀ hD_sub, zero_mul] at hslope
    linarith
  exact ⟨hk2_pos, hk_dec, hkd_inc, hkd2_neg⟩

/-- **Unperturbed fold economy stays nonnegative everywhere above `r₂` (`∀ D ∈ (r₂, 1], F(D) ≥ 0`).** -/
theorem fold_witness_nonneg_above_r2 {D : ℝ} (hD : D ∈ Ioc foldR2 1) :
    0 ≤ foldF foldW1 foldW2 D := by
  have hDmin_r2 : foldAbar + 2 * foldA * foldSF * foldSX < foldR2 := by
    unfold foldAbar foldA foldSF foldSX foldR2; norm_num
  have hR1_lt_R2 : foldR1 < foldR2 := by unfold foldR1 foldR2; norm_num
  have hw1 : 0 < foldW1 := by unfold foldW1; norm_num
  have hw2 : 0 < foldW2 := by unfold foldW2; norm_num
  have hderiv_mono : ∀ x y : ℝ, foldR2 < x → x < y → foldFDeriv foldW1 foldW2 x < foldFDeriv foldW1 foldW2 y := by
    intro x y hx hxy
    have hxmin : foldAbar + 2 * foldA * foldSF * foldSX < x := hDmin_r2.trans hx
    obtain ⟨hky_pos, hk_dec, hkd_inc, hkd_neg⟩ :=
      kappaLow_decreasing_and_deriv_increasing (by unfold foldAbar; norm_num) (by unfold foldA; norm_num)
        (by unfold foldSF; norm_num) (by unfold foldSX; norm_num) hxmin hxy
    set Sx := stieltjesSum ![foldW1, foldW2] ![foldR1, foldR2] x
    set Sy := stieltjesSum ![foldW1, foldW2] ![foldR1, foldR2] y
    set dSx := ∑ i : Fin 2, (![foldW1, foldW2] : Fin 2 → ℝ) i / (x - (![foldR1, foldR2] : Fin 2 → ℝ) i) ^ 2
    set dSy := ∑ i : Fin 2, (![foldW1, foldW2] : Fin 2 → ℝ) i / (y - (![foldR1, foldR2] : Fin 2 → ℝ) i) ^ 2
    have hx1 : 0 < x - foldR1 := by linarith
    have hx2 : 0 < x - foldR2 := by linarith
    have hy1 : x - foldR1 < y - foldR1 := by linarith
    have hy2 : x - foldR2 < y - foldR2 := by linarith
    have hSy_pos : 0 < Sy := by
      dsimp [Sy, stieltjesSum]; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have : 0 < y - foldR1 := by linarith
      have : 0 < y - foldR2 := by linarith
      positivity
    have hS_dec : Sy < Sx := by
      dsimp [Sx, Sy, stieltjesSum]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact add_lt_add (div_lt_div_of_pos_left hw1 hx1 hy1) (div_lt_div_of_pos_left hw2 hx2 hy2)
    have hdSy_pos : 0 < dSy := by
      dsimp [dSy]; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have : 0 < y - foldR1 := by linarith
      have : 0 < y - foldR2 := by linarith
      positivity
    have hdS_dec : dSy < dSx := by
      dsimp [dSx, dSy]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact add_lt_add
        (div_lt_div_of_pos_left hw1 (sq_pos_of_pos hx1) (sq_lt_sq' (by linarith) hy1))
        (div_lt_div_of_pos_left hw2 (sq_pos_of_pos hx2) (sq_lt_sq' (by linarith) hy2))
    have hterm1 : kappaLowDeriv foldAbar foldA foldSF foldSX x * Sx <
        kappaLowDeriv foldAbar foldA foldSF foldSX y * Sy := by
      have hneg : (-kappaLowDeriv foldAbar foldA foldSF foldSX y) * Sy <
          (-kappaLowDeriv foldAbar foldA foldSF foldSX x) * Sx :=
        mul_lt_mul'' (by linarith) hS_dec (by linarith) hSy_pos.le
      linarith
    have hterm2 : kappaLow foldAbar foldA foldSF foldSX x * (-dSx) <
        kappaLow foldAbar foldA foldSF foldSX y * (-dSy) := by
      have hpos : kappaLow foldAbar foldA foldSF foldSX y * dSy <
          kappaLow foldAbar foldA foldSF foldSX x * dSx :=
        mul_lt_mul'' hk_dec hdS_dec hky_pos.le hdSy_pos.le
      linarith
    unfold foldFDeriv
    have hth : 0 < foldTheta := by unfold foldTheta; norm_num
    change 1 + foldTheta * (kappaLowDeriv foldAbar foldA foldSF foldSX x * Sx +
        kappaLow foldAbar foldA foldSF foldSX x * (-dSx)) <
      1 + foldTheta * (kappaLowDeriv foldAbar foldA foldSF foldSX y * Sy +
        kappaLow foldAbar foldA foldSF foldSX y * (-dSy))
    linarith [mul_lt_mul_of_pos_left (add_lt_add hterm1 hterm2) hth]
  have hDr2 : foldR2 < D := hD.1
  rcases lt_trichotomy D foldDc with hlt | rfl | hgt
  · have hcont : ContinuousOn (foldF foldW1 foldW2) (Icc D foldDc) := fun z hz =>
      (hasDerivAt_foldF (lt_of_lt_of_le hDr2 hz.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (foldF foldW1 foldW2)
      (foldFDeriv foldW1 foldW2) hlt hcont fun z hz => hasDerivAt_foldF (lt_trans hDr2 hz.1)
    have hfc_neg : foldFDeriv foldW1 foldW2 c ≤ 0 := by
      rw [← foldFDeriv_at_Dc]; exact (hderiv_mono c foldDc (lt_trans hDr2 hc.1) hc.2).le
    have hslope_le : (foldF foldW1 foldW2 foldDc - foldF foldW1 foldW2 D) / (foldDc - D) ≤ 0 := by
      rw [← hce]; exact hfc_neg
    have hnum_le : foldF foldW1 foldW2 foldDc - foldF foldW1 foldW2 D ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := div_pos hpos (sub_pos.mpr hlt)
      linarith
    linarith [fold_witness_eq_zero]
  · exact fold_witness_eq_zero.ge
  · have hDc_gt : foldR2 < foldDc := by unfold foldR2 foldDc; norm_num
    have hcont : ContinuousOn (foldF foldW1 foldW2) (Icc foldDc D) := fun z hz =>
      (hasDerivAt_foldF (lt_of_lt_of_le hDc_gt hz.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (foldF foldW1 foldW2)
      (foldFDeriv foldW1 foldW2) hgt hcont fun z hz => hasDerivAt_foldF (lt_trans hDc_gt hz.1)
    have hfc_pos : 0 ≤ foldFDeriv foldW1 foldW2 c := by
      rw [← foldFDeriv_at_Dc]; exact (hderiv_mono foldDc c hDc_gt hc.1).le
    have hslope_ge : 0 ≤ (foldF foldW1 foldW2 D - foldF foldW1 foldW2 foldDc) / (D - foldDc) := by
      rw [← hce]; exact hfc_pos
    have hnum_ge : 0 ≤ foldF foldW1 foldW2 D - foldF foldW1 foldW2 foldDc := by
      by_contra hneg
      push Not at hneg
      have := div_neg_of_neg_of_pos hneg (sub_pos.mpr hgt)
      linarith
    linarith [fold_witness_eq_zero]

/-- **Regime 6 Fold-Discontinuity & `Ω(1)` Jump Theorem.**
For EVERY perturbation `ε ∈ (0, 49/20250)`:
1. The pre-cut kernel taps of `M_{+ε}` and `M_{-ε}` differ by exactly `2 ε foldR1^m`
   at every lag `m` (`O(ε)` in `ℓ²`, hence `KL_T = O(T ε²) → 0` for `ε = o(T^{-1/2})`).
2. `M_{-ε}` has a post-cut equilibrium root `D_θ^- ∈ (9/10, 1)`.
3. `M_{+ε}` has NO post-cut root in `(4/5, 1]` (`∀ D ∈ (4/5, 1], F_{+ε}(D) > 0`), and HAS
   a post-cut root `D_θ^+ ∈ (11/20, 14/25)` (`< 4/5`).
4. Every such root pair satisfies `D_θ^- - D_θ^+ > 17/50 > 1/10` AND
   `S*_θ(M_{+ε}) - S*_θ(M_{-ε}) > 1/5` uniformly in `ε`. -/
theorem fold_perturbation_omega1_jump {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 49 / 20250) :
    let wP := ![foldW1 + ε, foldW2]
    let wM := ![foldW1 - ε, foldW2]
    let r := ![foldR1, foldR2]
    (∀ m : ℕ, |∑ i, wP i * r i ^ m - ∑ i, wM i * r i ^ m| = 2 * ε * foldR1 ^ m) ∧
    (∃ D_minus ∈ Ioo foldDc 1, foldF (foldW1 - ε) foldW2 D_minus = 0) ∧
    (∀ D ∈ Ioc foldR2 1, 0 < foldF (foldW1 + ε) foldW2 D) ∧
    (∃ D_plus ∈ Ioo foldR1 (14 / 25 : ℝ), foldF (foldW1 + ε) foldW2 D_plus = 0) ∧
    (∀ D_minus ∈ Ioo foldDc 1, ∀ D_plus ∈ Ioo foldR1 (14 / 25 : ℝ),
      foldF (foldW1 - ε) foldW2 D_minus = 0 → foldF (foldW1 + ε) foldW2 D_plus = 0 →
      (17 / 50 : ℝ) < D_minus - D_plus ∧
      (1 / 5 : ℝ) <
        eqEffectiveBudget foldAbar D_plus (stieltjesSum wP r 1) (stieltjesSum wP r D_plus) -
        eqEffectiveBudget foldAbar D_minus (stieltjesSum wM r 1) (stieltjesSum wM r D_minus)) := by
  intro wP wM r
  have h1 : ∀ m : ℕ, |∑ i, wP i * r i ^ m - ∑ i, wM i * r i ^ m| = 2 * ε * foldR1 ^ m := by
    intro m
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [wP, wM, r, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : ((foldW1 + ε) * foldR1 ^ m + foldW2 * foldR2 ^ m) -
        ((foldW1 - ε) * foldR1 ^ m + foldW2 * foldR2 ^ m) = 2 * ε * foldR1 ^ m := by ring
    rw [hdiff, abs_of_nonneg (by unfold foldR1; positivity)]
  have hDc_min : foldAbar + 2 * foldA * foldSF * foldSX < foldDc := by
    unfold foldAbar foldA foldSF foldSX foldDc; norm_num
  have hR1_min : foldAbar + 2 * foldA * foldSF * foldSX < foldR1 := by
    unfold foldAbar foldA foldSF foldSX foldR1; norm_num
  have h2 : ∃ D_minus ∈ Ioo foldDc 1, foldF (foldW1 - ε) foldW2 D_minus = 0 := by
    have hF_Dc : foldF (foldW1 - ε) foldW2 foldDc < 0 := by
      have heq : foldF (foldW1 - ε) foldW2 foldDc = foldF foldW1 foldW2 foldDc -
          foldTheta * kappaLow foldAbar foldA foldSF foldSX foldDc * (ε / (foldDc - foldR1)) := by
        unfold foldF postCutF stieltjesSum
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq, fold_witness_eq_zero, fold_kappa_exact_values.1]
      unfold foldTheta foldDc foldR1
      have hterm : 0 < (1 / 2 : ℝ) * (9 / 20) * (ε / (9 / 10 - 11 / 20)) := by positivity
      linarith
    have hF_1 : 0 < foldF (foldW1 - ε) foldW2 1 := by
      unfold foldF postCutF stieltjesSum
      have hk1 : 0 < kappaLow foldAbar foldA foldSF foldSX 1 :=
        (kappaLow_pos_and_le foldAbar foldA foldSF foldSX 1 (by unfold foldA; norm_num)
          (by unfold foldSF; norm_num) (by unfold foldSX; norm_num) (by unfold foldAbar; norm_num)
          (by unfold foldAbar foldA foldSF foldSX; norm_num) le_rfl).1
      have hS1 : 0 < ∑ i : Fin 2, (![foldW1 - ε, foldW2] : Fin 2 → ℝ) i /
          (1 - (![foldR1, foldR2] : Fin 2 → ℝ) i) := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        unfold foldW1 foldW2 foldR1 foldR2
        have hterm1 : 0 < (49 / 10125 - ε) / (1 - 11 / 20) := div_pos (by linarith) (by norm_num)
        have hterm2 : 0 < (436 / 10125 : ℝ) / (1 - 4 / 5) := by norm_num
        linarith
      have hth : 0 < foldTheta := by unfold foldTheta; norm_num
      have hpos : 0 < foldTheta * kappaLow foldAbar foldA foldSF foldSX 1 *
          ∑ i : Fin 2, (![foldW1 - ε, foldW2] : Fin 2 → ℝ) i /
            (1 - (![foldR1, foldR2] : Fin 2 → ℝ) i) := by positivity
      linarith
    have hDc_lt1 : foldDc < 1 := by unfold foldDc; norm_num
    have hcont : ContinuousOn (foldF (foldW1 - ε) foldW2) (Icc foldDc 1) := fun z hz =>
      (hasDerivAt_foldF (by have : foldR2 < foldDc := by unfold foldR2 foldDc; norm_num
                            exact this.trans_le hz.1)).continuousAt.continuousWithinAt
    obtain ⟨D_minus, hDm_mem, hDm_eq⟩ := intermediate_value_Ioo hDc_lt1.le hcont ⟨hF_Dc, hF_1⟩
    exact ⟨D_minus, hDm_mem, hDm_eq⟩
  have h3 : ∀ D ∈ Ioc foldR2 1, 0 < foldF (foldW1 + ε) foldW2 D := by
    intro D hD
    have hF0 := fold_witness_nonneg_above_r2 hD
    have heq : foldF (foldW1 + ε) foldW2 D = foldF foldW1 foldW2 D +
        foldTheta * kappaLow foldAbar foldA foldSF foldSX D * (ε / (D - foldR1)) := by
      unfold foldF postCutF stieltjesSum
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hk_pos : 0 < kappaLow foldAbar foldA foldSF foldSX D :=
      (kappaLow_pos_and_le foldAbar foldA foldSF foldSX D (by unfold foldA; norm_num)
        (by unfold foldSF; norm_num) (by unfold foldSX; norm_num) (by unfold foldAbar; norm_num)
        (by have : foldAbar + 2 * foldA * foldSF * foldSX < foldR2 := by
              unfold foldAbar foldA foldSF foldSX foldR2; norm_num
            exact this.trans hD.1) hD.2).1
    have hDr1 : 0 < D - foldR1 := by
      have : foldR1 < foldR2 := by unfold foldR1 foldR2; norm_num
      linarith [hD.1]
    have hth : 0 < foldTheta := by unfold foldTheta; norm_num
    have hadd : 0 < foldTheta * kappaLow foldAbar foldA foldSF foldSX D * (ε / (D - foldR1)) := by
      positivity
    linarith
  have hk_ge_1 : ∀ d, foldAbar + 2 * foldA * foldSF * foldSX < d → d ≤ 1 →
      (17 / 40 : ℝ) < kappaLow foldAbar foldA foldSF foldSX d := by
    intro d hd_lo hd_hi
    have hk1_gt : (17 / 40 : ℝ) < kappaLow foldAbar foldA foldSF foldSX 1 := by
      unfold kappaLow foldAbar foldA foldSF foldSX
      have hsqrt_lt : Real.sqrt (((1 : ℝ) - 1 / 20) ^ 2 - (2 * (2 / 5) * 1 * (1 / 2)) ^ 2) < 173 / 200 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 200)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hden : (2 : ℝ) * (2 / 5) * (1 / 2) ^ 2 = 1 / 5 := by norm_num
      rw [hden]
      linarith
    rcases hd_hi.eq_or_lt with rfl | hd_lt1
    · exact hk1_gt
    · have hdec := (kappaLow_decreasing_and_deriv_increasing (by unfold foldAbar; norm_num)
        (by unfold foldA; norm_num) (by unfold foldSF; norm_num) (by unfold foldSX; norm_num)
        hd_lo hd_lt1).2.1
      linarith
  have h4 : ∃ D_plus ∈ Ioo foldR1 (14 / 25 : ℝ), foldF (foldW1 + ε) foldW2 D_plus = 0 := by
    set dL : ℝ := 551 / 1000
    set dR : ℝ := 14 / 25
    have hdL_gt : foldR1 < dL := by unfold foldR1; dsimp [dL]; norm_num
    have hdL_lt_dR : dL < dR := by dsimp [dL, dR]; norm_num
    have hdR_lt_R2 : dR < foldR2 := by unfold foldR2; dsimp [dR]; norm_num
    have hF_dL : 0 < foldF (foldW1 + ε) foldW2 dL := by
      unfold foldF postCutF stieltjesSum
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hk_gt := hk_ge_1 dL (by unfold foldAbar foldA foldSF foldSX; dsimp [dL]; norm_num)
        (by dsimp [dL]; norm_num)
      have hS_pos : (4 : ℝ) < (foldW1 + ε) / (dL - foldR1) + foldW2 / (dL - foldR2) := by
        unfold foldW1 foldW2 foldR1 foldR2; dsimp [dL]
        have h1 : (49 / 10125 : ℝ) / (551 / 1000 - 11 / 20) ≤
            (49 / 10125 + ε) / (551 / 1000 - 11 / 20) :=
          div_le_div_of_nonneg_right (by linarith) (by norm_num)
        have hnum : (4 : ℝ) < (49 / 10125 : ℝ) / (551 / 1000 - 11 / 20) +
            (436 / 10125 : ℝ) / (551 / 1000 - 4 / 5) := by norm_num
        linarith
      have hth : foldTheta = 1 / 2 := rfl
      rw [hth]
      have hprod : (1 / 2 : ℝ) * (17 / 40) * 4 <
          1 / 2 * kappaLow foldAbar foldA foldSF foldSX dL *
            ((foldW1 + ε) / (dL - foldR1) + foldW2 / (dL - foldR2)) := by
        have h1 : (1 / 2 : ℝ) * (17 / 40) < 1 / 2 * kappaLow foldAbar foldA foldSF foldSX dL := by linarith
        exact mul_lt_mul'' h1 hS_pos (by norm_num) (by norm_num)
      have hnum_dL : (449 / 1000 : ℝ) < (1 / 2 : ℝ) * (17 / 40) * 4 := by norm_num
      have hdL_sub : dL - 1 = -(449 / 1000 : ℝ) := by dsimp [dL]; norm_num
      linarith
    have hF_dR : foldF (foldW1 + ε) foldW2 dR < 0 := by
      unfold foldF postCutF stieltjesSum
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hk_le : kappaLow foldAbar foldA foldSF foldSX dR ≤ 11 / 20 := by
        rw [← fold_kappa_exact_values.2]
        exact (kappaLow_decreasing_and_deriv_increasing (by unfold foldAbar; norm_num)
          (by unfold foldA; norm_num) (by unfold foldSF; norm_num) (by unfold foldSX; norm_num)
          hR1_min (by unfold foldR1; dsimp [dR]; norm_num)).2.1.le
      have hS_le : (foldW1 + ε) / (dR - foldR1) + foldW2 / (dR - foldR2) ≤ 3 / 5 := by
        unfold foldW1 foldW2 foldR1 foldR2; dsimp [dR]
        have h1 : (49 / 10125 + ε) / (14 / 25 - 11 / 20) ≤
            (49 / 10125 + 49 / 20250) / (14 / 25 - 11 / 20) :=
          div_le_div_of_nonneg_right (by linarith) (by norm_num)
        have h2 : (49 / 10125 + 49 / 20250 : ℝ) / (14 / 25 - 11 / 20) +
            (436 / 10125 : ℝ) / (14 / 25 - 4 / 5) ≤ 3 / 5 := by norm_num
        linarith
      have hk_pos : 0 < kappaLow foldAbar foldA foldSF foldSX dR :=
        (kappaLow_pos_and_le foldAbar foldA foldSF foldSX dR (by unfold foldA; norm_num)
          (by unfold foldSF; norm_num) (by unfold foldSX; norm_num) (by unfold foldAbar; norm_num)
          (by unfold foldAbar foldA foldSF foldSX; dsimp [dR]; norm_num)
          (by dsimp [dR]; norm_num)).1
      have hth : foldTheta = 1 / 2 := rfl
      rw [hth]
      have hprod : 1 / 2 * kappaLow foldAbar foldA foldSF foldSX dR *
          ((foldW1 + ε) / (dR - foldR1) + foldW2 / (dR - foldR2)) ≤ 1 / 2 * (11 / 20) * (3 / 5) := by
        rcases le_total 0 ((foldW1 + ε) / (dR - foldR1) + foldW2 / (dR - foldR2)) with hS0 | hS0
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hk_le (by norm_num)) hS_le hS0 (by norm_num)
        · have : 1 / 2 * kappaLow foldAbar foldA foldSF foldSX dR *
              ((foldW1 + ε) / (dR - foldR1) + foldW2 / (dR - foldR2)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hk_pos.le) hS0
          linarith
      linarith [show dR - 1 = -(11 / 25 : ℝ) by dsimp [dR]; norm_num]
    have hcont : ContinuousOn (foldF (foldW1 + ε) foldW2) (Icc dL dR) := by
      intro z hz
      have hz_min : foldAbar + 2 * foldA * foldSF * foldSX < z :=
        hR1_min.trans (hdL_gt.trans_le hz.1)
      have hk_c : ContinuousWithinAt (kappaLow foldAbar foldA foldSF foldSX) (Icc dL dR) z :=
        (hasDerivAt_kappaLow (by unfold foldA; norm_num) (by unfold foldSF; norm_num)
          (by unfold foldSX; norm_num) hz_min).continuousAt.continuousWithinAt
      have hDr_c : ∀ i : Fin 2, z - (![foldR1, foldR2] : Fin 2 → ℝ) i ≠ 0 := fun i => by
        fin_cases i
        · dsimp; linarith [hz.1]
        · dsimp; linarith [hz.2, hdR_lt_R2]
      have hS_c : ContinuousWithinAt (stieltjesSum ![foldW1 + ε, foldW2] ![foldR1, foldR2]) (Icc dL dR) z :=
        (hasDerivAt_stieltjesSum ![foldW1 + ε, foldW2] ![foldR1, foldR2] hDr_c).continuousAt.continuousWithinAt
      change ContinuousWithinAt (fun x => (x - 1) + (foldTheta * kappaLow foldAbar foldA foldSF foldSX x) *
          stieltjesSum ![foldW1 + ε, foldW2] ![foldR1, foldR2] x) (Icc dL dR) z
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).add
        ((hk_c.const_mul foldTheta).mul hS_c))
    obtain ⟨D_plus, hDp_mem, hDp_eq⟩ := intermediate_value_Ioo' hdL_lt_dR.le hcont ⟨hF_dR, hF_dL⟩
    exact ⟨D_plus, ⟨hdL_gt.trans hDp_mem.1, hDp_mem.2⟩, hDp_eq⟩
  refine ⟨h1, h2, h3, h4, fun D_minus hDm D_plus hDp hFm hFp => ?_⟩
  have hjumpD : (17 / 50 : ℝ) < D_minus - D_plus := by
    unfold foldDc at hDm; linarith [hDm.1, hDp.2]
  refine ⟨hjumpD, ?_⟩
  have hbud_at_root : ∀ (w1 D : ℝ), foldR1 < D → D < 1 → foldF w1 foldW2 D = 0 →
      eqEffectiveBudget foldAbar D (stieltjesSum ![w1, foldW2] r 1) (stieltjesSum ![w1, foldW2] r D) =
      1 - foldTheta * stieltjesSum ![w1, foldW2] r 1 *
        ((1 - foldAbar / D) * kappaLow foldAbar foldA foldSF foldSX D / (1 - D)) := by
    intro w1 D hDR1 hD1 hF0
    unfold foldF postCutF at hF0
    have hD_ne0 : D ≠ 0 := by unfold foldR1 at hDR1; linarith
    have h1D_ne0 : 1 - D ≠ 0 := sub_ne_zero.mpr hD1.ne'
    have hS_eq : foldTheta * kappaLow foldAbar foldA foldSF foldSX D *
        stieltjesSum ![w1, foldW2] ![foldR1, foldR2] D = 1 - D := by linarith
    have hS_ne0 : stieltjesSum ![w1, foldW2] ![foldR1, foldR2] D ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hS_eq; exact h1D_ne0 hS_eq.symm
    have hinv : (stieltjesSum ![w1, foldW2] ![foldR1, foldR2] D)⁻¹ =
        foldTheta * kappaLow foldAbar foldA foldSF foldSX D / (1 - D) := by
      rw [← one_div, div_eq_div_iff hS_ne0 h1D_ne0]; linarith
    unfold eqEffectiveBudget
    dsimp only [r]
    rw [div_eq_mul_inv (stieltjesSum ![w1, foldW2] ![foldR1, foldR2] 1), hinv]
    ring
  rw [hbud_at_root (foldW1 - ε) D_minus (by unfold foldR1 foldDc at *; linarith [hDm.1]) hDm.2 hFm,
    hbud_at_root (foldW1 + ε) D_plus hDp.1 (by linarith [hDp.2]) hFp]
  have hS1_P_le : stieltjesSum wP r 1 ≤ 1 / 4 := by
    unfold stieltjesSum wP r
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold foldW1 foldW2 foldR1 foldR2
    have h1 : (49 / 10125 + ε) / (1 - 11 / 20) ≤ (49 / 10125 + 49 / 20250) / (1 - 11 / 20) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (49 / 10125 + 49 / 20250 : ℝ) / (1 - 11 / 20) + (436 / 10125 : ℝ) / (1 - 4 / 5) ≤ 1 / 4 := by
      norm_num
    linarith
  have hDp_min : foldAbar + 2 * foldA * foldSF * foldSX < D_plus := hR1_min.trans hDp.1
  have hkP_le : kappaLow foldAbar foldA foldSF foldSX D_plus ≤ 11 / 20 := by
    rw [← fold_kappa_exact_values.2]
    exact (kappaLow_decreasing_and_deriv_increasing (by unfold foldAbar; norm_num)
      (by unfold foldA; norm_num) (by unfold foldSF; norm_num) (by unfold foldSX; norm_num)
      hR1_min hDp.1).2.1.le
  have hkP_pos : 0 < kappaLow foldAbar foldA foldSF foldSX D_plus :=
    (kappaLow_pos_and_le foldAbar foldA foldSF foldSX D_plus (by unfold foldA; norm_num)
      (by unfold foldSF; norm_num) (by unfold foldSX; norm_num) (by unfold foldAbar; norm_num)
      hDp_min (by linarith [hDp.2])).1
  have hA_P_le : 1 - foldAbar / D_plus ≤ 1 := by
    have : 0 ≤ foldAbar / D_plus := by unfold foldAbar foldR1 at *; exact div_nonneg (by norm_num) (by linarith [hDp.1])
    linarith
  have hA_P_nonneg : 0 ≤ 1 - foldAbar / D_plus := by
    unfold foldAbar foldR1 at *
    rw [sub_nonneg, div_le_one (by linarith [hDp.1])]
    linarith [hDp.1]
  have h1mDp : (11 / 25 : ℝ) < 1 - D_plus := by linarith [hDp.2]
  have hsub_P : foldTheta * stieltjesSum wP r 1 *
      ((1 - foldAbar / D_plus) * kappaLow foldAbar foldA foldSF foldSX D_plus / (1 - D_plus)) ≤ 5 / 32 := by
    have hfrac : (1 - foldAbar / D_plus) * kappaLow foldAbar foldA foldSF foldSX D_plus / (1 - D_plus) ≤
        (1 * (11 / 20)) / (11 / 25) :=
      div_le_div₀ (by positivity) (mul_le_mul hA_P_le hkP_le hkP_pos.le zero_le_one)
        (by norm_num) h1mDp.le
    have hth : foldTheta = 1 / 2 := rfl
    rw [hth]
    have h1 : 1 / 2 * stieltjesSum wP r 1 *
        ((1 - foldAbar / D_plus) * kappaLow foldAbar foldA foldSF foldSX D_plus / (1 - D_plus)) ≤
        1 / 2 * (1 / 4) * ((1 * (11 / 20)) / (11 / 25)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS1_P_le (by norm_num)) hfrac
        (div_nonneg (mul_nonneg hA_P_nonneg hkP_pos.le) (by linarith)) (by norm_num)
    linarith
  have hS1_M_ge : (1 / 5 : ℝ) ≤ stieltjesSum wM r 1 := by
    unfold stieltjesSum wM r
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold foldW1 foldW2 foldR1 foldR2
    have h1 : (49 / 10125 - 49 / 20250 : ℝ) / (1 - 11 / 20) ≤
        (49 / 10125 - ε) / (1 - 11 / 20) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (1 / 5 : ℝ) ≤ (49 / 10125 - 49 / 20250 : ℝ) / (1 - 11 / 20) +
        (436 / 10125 : ℝ) / (1 - 4 / 5) := by norm_num
    linarith
  have hkM_gt : (17 / 40 : ℝ) < kappaLow foldAbar foldA foldSF foldSX D_minus :=
    hk_ge_1 D_minus (hDc_min.trans hDm.1) hDm.2.le
  have hA_M_ge : (17 / 18 : ℝ) ≤ 1 - foldAbar / D_minus := by
    unfold foldAbar foldDc at *
    have hdiv : (1 / 20 : ℝ) / D_minus ≤ (1 / 20 : ℝ) / (9 / 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDm.1.le
    linarith
  have h1mDm : 1 - D_minus < 1 / 10 := by unfold foldDc at hDm; linarith [hDm.1]
  have h1mDm_pos : 0 < 1 - D_minus := sub_pos.mpr hDm.2
  have hsub_M : (289 / 720 : ℝ) ≤ foldTheta * stieltjesSum wM r 1 *
      ((1 - foldAbar / D_minus) * kappaLow foldAbar foldA foldSF foldSX D_minus / (1 - D_minus)) := by
    have hnum : (17 / 18 : ℝ) * (17 / 40) ≤
        (1 - foldAbar / D_minus) * kappaLow foldAbar foldA foldSF foldSX D_minus :=
      mul_le_mul hA_M_ge hkM_gt.le (by norm_num) (by linarith)
    have hnum_nonneg : 0 ≤ (1 - foldAbar / D_minus) * kappaLow foldAbar foldA foldSF foldSX D_minus :=
      le_trans (by norm_num) hnum
    have hfrac : ((17 / 18 : ℝ) * (17 / 40)) / (1 / 10) ≤
        (1 - foldAbar / D_minus) * kappaLow foldAbar foldA foldSF foldSX D_minus / (1 - D_minus) :=
      div_le_div₀ hnum_nonneg hnum h1mDm_pos h1mDm.le
    have hth : foldTheta = 1 / 2 := rfl
    rw [hth]
    have h1 : 1 / 2 * (1 / 5) * (((17 / 18 : ℝ) * (17 / 40)) / (1 / 10)) ≤
        1 / 2 * stieltjesSum wM r 1 *
          ((1 - foldAbar / D_minus) * kappaLow foldAbar foldA foldSF foldSX D_minus / (1 - D_minus)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS1_M_ge (by norm_num)) hfrac (by positivity) (by positivity)
    linarith
  linarith

/-- **Le Cam two-point `L¹` minimax risk lower bound.**
Given two probability laws `P₀, P₁` with total variation `|P₀.real A - P₁.real A| ≤ τ`
on all measurable sets `A`, and target separation `0 ≤ Δ ≤ |θ₀ - θ₁|`, any measurable
estimator `Ĝ` has worst-case `L¹` risk
`max(∫ |Ĝ - θ₀| dP₀, ∫ |Ĝ - θ₁| dP₁) ≥ (Δ / 4) * (1 - τ)`. -/
theorem two_point_l1_minimax_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    {Ghat : Ω → ℝ} {θ0 θ1 Δ τ : ℝ}
    (hmeas : Measurable Ghat) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ |θ0 - θ1|)
    (hTV : ∀ A : Set Ω, MeasurableSet A → |P0.real A - P1.real A| ≤ τ)
    (hInt0 : Integrable (fun ω => |Ghat ω - θ0|) P0)
    (hInt1 : Integrable (fun ω => |Ghat ω - θ1|) P1) :
    (Δ / 4) * (1 - τ) ≤ max (∫ ω, |Ghat ω - θ0| ∂P0) (∫ ω, |Ghat ω - θ1| ∂P1) := by
  let A0 : Set Ω := {ω | |Ghat ω - θ0| ≥ Δ / 2}
  let A1 : Set Ω := {ω | |Ghat ω - θ1| ≥ Δ / 2}
  have hA0_meas : MeasurableSet A0 := measurableSet_le measurable_const (hmeas.sub_const θ0).abs
  have hA1_meas : MeasurableSet A1 := measurableSet_le measurable_const (hmeas.sub_const θ1).abs
  have hM0 : (Δ / 2) * P0.real A0 ≤ ∫ ω, |Ghat ω - θ0| ∂P0 := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all P0 fun ω => abs_nonneg (Ghat ω - θ0)) hInt0 (Δ / 2)
    simpa [A0, Measure.real] using h
  have hM1 : (Δ / 2) * P1.real A1 ≤ ∫ ω, |Ghat ω - θ1| ∂P1 := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all P1 fun ω => abs_nonneg (Ghat ω - θ1)) hInt1 (Δ / 2)
    simpa [A1, Measure.real] using h
  have hcover : A0ᶜ ⊆ A1 := by
    intro ω hω
    change ¬ (Δ / 2 ≤ |Ghat ω - θ0|) at hω
    change Δ / 2 ≤ |Ghat ω - θ1|
    by_contra hlt
    have h1 : |Ghat ω - θ0| < Δ / 2 := not_le.mp hω
    have h2 : |Ghat ω - θ1| < Δ / 2 := not_le.mp hlt
    have htri : |θ0 - θ1| ≤ |Ghat ω - θ0| + |Ghat ω - θ1| := by
      have : θ0 - θ1 = -(Ghat ω - θ0) + (Ghat ω - θ1) := by ring
      rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith
  have hP0_comp : P0.real A0ᶜ = 1 - P0.real A0 := by
    rw [measureReal_compl hA0_meas, show P0.real Set.univ = 1 by simp [Measure.real]]
  have hP0_le_P1 : P0.real A0ᶜ ≤ P1.real A0ᶜ + τ := by
    have := (abs_le.mp (hTV A0ᶜ hA0_meas.compl)).2
    linarith
  have hP1_mono : P1.real A0ᶜ ≤ P1.real A1 :=
    measureReal_mono hcover (measure_ne_top P1 A1)
  have hsum : 1 - τ ≤ P0.real A0 + P1.real A1 := by linarith
  have havg : (Δ / 2) * (1 - τ) ≤ (Δ / 2) * (P0.real A0 + P1.real A1) :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have hmax : (Δ / 2) * P0.real A0 + (Δ / 2) * P1.real A1 ≤
      2 * max (∫ ω, |Ghat ω - θ0| ∂P0) (∫ ω, |Ghat ω - θ1| ∂P1) := by
    linarith [le_max_left (∫ ω, |Ghat ω - θ0| ∂P0) (∫ ω, |Ghat ω - θ1| ∂P1),
      le_max_right (∫ ω, |Ghat ω - θ0| ∂P0) (∫ ω, |Ghat ω - θ1| ∂P1)]
  linarith

end FoldDiscontinuity

end Paper1Revision98
