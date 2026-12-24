import Mathlib
import Proofs.Formal.V77_KinkBound
import Proofs.Formal.V77_KinkBridge
import Proofs.Formal.V77_BridgeProbFull

/-!
# Completion of `S-bridge_thm_wake (iii)` and `S-bridge_prop_test`

This module completes the two remaining items in `S-bridge_sec`:

1. **`S-bridge_thm_wake (iii)` (final Portmanteau step and small-rate dormancy):**
   * `Gτ`, `Fτ`, `Hτ`: the fee-regime dynamics with fixed convictions `βA, βF > 0` and
     dead zones `d(τ) = τ / βA`, `e(τ) = τ / βF`.
   * `Fτ_box`, `stationary_support_Fτ`, `stationary_exists_Fτ`: for `0 ≤ τ ≤ τ₀`, every
     stationary law of `stepOp (Fτ βA βF τ)` is supported on the common compact interval
     `[-B0, B0]` with `B0 = 4 + 2 * τ₀ / βA`, and such stationary laws exist.
   * `wake_iii_cluster_eq`: `ProbabilityMeasure (Icc (-B0) B0)` convergence of any sequence
     of stationary laws `μ_n` as `τ_n → 0` to the unique no-fee stationary law `μ₀`.
   * `portmanteau_finite_discont`: Portmanteau convergence `∫ ψ d(μ_n) → ∫ ψ dμ₀` for any
     bounded function `ψ : ℝ → ℝ` continuous outside a finite set `S` on which `μ₀` has
     zero mass (using `μ₀` atomless).
   * `wake_iii_portmanteau`: convergence of `∫ wakeSignal * Hτ dμ_n` and marginal net profit
     to the strictly negative no-fee value `∫ wakeSignal * (-(3/16) * x) dμ₀ < 0`.
   * `wake_iii_full`: for all sufficiently small `τ > 0` and every stationary law `μ` of
     `stepOp (Fτ βA βF τ)`, marginal net profit is strictly negative (so the rule stays out),
     while for `β < 1/64` it enters at `τ = 2 * β`.

2. **`S-bridge_prop_test` (i)–(ii) (full end-to-end readings under the fee):**
   * `hold_avg_err_le`: geometric contraction `|y_{i,n} - B| ≤ 2 B rbar^n` for individual
     memory rates `0 ≤ r_i ≤ rbar < 1`.
   * `prop_test_i`: full proposition `(i)` from the test setup, yielding
     `|Q + R_τ(B)| ≤ ρ`, `Dbar ≤ B` (and box invariance) when `-Q ≥ wbar + ρ`, and
     non-invariance of the box `[-B, B]` when `-Q < wbar - ρ`.
   * `prop_test_ii`: full proposition `(ii)` from letting go for one date with shock
     `|w'| ≤ wbar`, yielding `Dbar ≤ B` (and box invariance) when `(B - x') / κ ≥ 2 wbar + ρ`.

Differences from print:
* None in substance: `S-bridge_thm_wake (iii)` is proved for every stationary probability
  measure of `stepOp (Fτ βA βF τ)`, and `S-bridge_prop_test` is stated for single
  exponential averages per feedback unit as in `V77_KinkBound`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction
open V77KinkBound V77KinkBridge V77BridgeProbFull

namespace V77BridgeWakeFull

/-! ## 1. `S-bridge_thm_wake (iii)`: Portmanteau step and small-rate dormancy -/

section wake_iii

/-- Fee-regime drift `G_τ(x) = (1/4) σ_{τ/βF}(x) - (1/2) σ_{τ/βA}(x)` with fixed convictions. -/
noncomputable def Gτ (βA βF τ x : ℝ) : ℝ :=
  1 / 4 * soft (τ / βF) x - 1 / 2 * soft (τ / βA) x

/-- Fee-regime one-step map `F_τ(x) = x + G_τ(x)`. -/
noncomputable def Fτ (βA βF τ x : ℝ) : ℝ :=
  x + Gτ βA βF τ x

/-- Fee-regime expected next-step drift `H_τ(x) = (G_τ(F_τ(x)+1) + G_τ(F_τ(x)-1)) / 2`. -/
noncomputable def Hτ (βA βF τ x : ℝ) : ℝ :=
  (Gτ βA βF τ (Fτ βA βF τ x + 1) + Gτ βA βF τ (Fτ βA βF τ x - 1)) / 2

lemma Gτ_continuous {βA βF τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) :
    Continuous (Gτ βA βF τ) := by
  unfold Gτ
  have h1 := soft_continuous (div_nonneg hτ hF.le)
  have h2 := soft_continuous (div_nonneg hτ hA.le)
  fun_prop

lemma Fτ_continuous {βA βF τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) :
    Continuous (Fτ βA βF τ) := by
  unfold Fτ
  have h1 := Gτ_continuous hA hF hτ
  fun_prop

lemma Hτ_continuous {βA βF τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) :
    Continuous (Hτ βA βF τ) := by
  unfold Hτ
  have h1 := Gτ_continuous hA hF hτ
  have h2 := Fτ_continuous hA hF hτ
  fun_prop

lemma Fτ_odd (βA βF τ x : ℝ) : Fτ βA βF τ (-x) = -Fτ βA βF τ x := by
  simp only [Fτ, Gτ, soft_odd]
  ring

lemma Fτ_abs_bound {βA βF τ₀ τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) (hτ0 : τ ≤ τ₀)
    (x : ℝ) :
    |Fτ βA βF τ x| ≤ 3 / 4 * |x| + τ₀ / (2 * βA) := by
  have hmain : ∀ y : ℝ, 0 ≤ y → |Fτ βA βF τ y| ≤ 3 / 4 * y + τ₀ / (2 * βA) := by
    intro y hy
    have hdF : 0 ≤ τ / βF := div_nonneg hτ hF.le
    have hdA : 0 ≤ τ / βA := div_nonneg hτ hA.le
    have hsF_le : soft (τ / βF) y ≤ y := by
      have := abs_soft_le hdF y
      rw [abs_of_nonneg hy] at this
      exact (abs_le.mp this).2
    have hsF_nn : 0 ≤ soft (τ / βF) y := by
      rw [soft_of_nonneg hdF hy]
      exact le_max_right _ _
    have hsA_le : soft (τ / βA) y ≤ y := by
      have := abs_soft_le hdA y
      rw [abs_of_nonneg hy] at this
      exact (abs_le.mp this).2
    have hsA_ge : y - τ / βA ≤ soft (τ / βA) y := by
      rw [soft_of_nonneg hdA hy]
      exact le_max_left _ _
    have hF_nn : 0 ≤ Fτ βA βF τ y := by
      unfold Fτ Gτ; linarith
    have hF_le : Fτ βA βF τ y ≤ 3 / 4 * y + τ / (2 * βA) := by
      unfold Fτ Gτ
      linarith [show 1 / 2 * (τ / βA) = τ / (2 * βA) by ring]
    have hτ_div : τ / (2 * βA) ≤ τ₀ / (2 * βA) :=
      div_le_div_of_nonneg_right hτ0 (by positivity)
    rw [abs_of_nonneg hF_nn]
    linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hmain x hx
  · rw [abs_of_nonpos hx, ← abs_neg (Fτ βA βF τ x), ← Fτ_odd]
    exact hmain (-x) (by linarith)

lemma Fτ_box_contract {βA βF τ₀ τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) (hτ0 : τ ≤ τ₀)
    (x : ℝ) :
    let B0 := 4 + 2 * τ₀ / βA
    |Fτ βA βF τ x| + 1 - B0 ≤ 3 / 4 * (|x| - B0) := by
  intro B0
  have h1 := Fτ_abs_bound hA hF hτ hτ0 x
  have hB0 : B0 = 4 + 2 * τ₀ / βA := rfl
  linarith [show 3 / 4 * (4 + 2 * τ₀ / βA) + τ₀ / (2 * βA) + 1 = 4 + 2 * τ₀ / βA by ring]

lemma Fτ_box_stay {βA βF τ₀ τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) (hτ0 : τ ≤ τ₀)
    {x : ℝ} (hx : |x| ≤ 4 + 2 * τ₀ / βA) :
    |Fτ βA βF τ x| + 1 ≤ 4 + 2 * τ₀ / βA := by
  have h1 := Fτ_abs_bound hA hF hτ hτ0 x
  linarith [show 3 / 4 * (4 + 2 * τ₀ / βA) + τ₀ / (2 * βA) + 1 = 4 + 2 * τ₀ / βA by ring]

/-- Every stationary probability measure of `stepOp (Fτ βA βF τ)` for `0 ≤ τ ≤ τ₀` is supported
on `[-B0, B0]` where `B0 = 4 + 2 * τ₀ / βA`. -/
theorem stationary_support_Fτ {βA βF τ₀ τ : ℝ} (hA : 0 < βA) (hF : 0 < βF)
    (hτ : 0 ≤ τ) (hτ0 : τ ≤ τ₀) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hstat : stepOp (Fτ βA βF τ) μ = μ) :
    μ (Set.Icc (-(4 + 2 * τ₀ / βA)) (4 + 2 * τ₀ / βA))ᶜ = 0 := by
  have hB0 : 0 ≤ 4 + 2 * τ₀ / βA := by
    have : 0 ≤ τ₀ := hτ.trans hτ0
    positivity
  exact stationary_support_Icc hB0 (Fτ_continuous hA hF hτ)
    (fun x _ => Fτ_box_contract hA hF hτ hτ0 x)
    (fun x hx => Fτ_box_stay hA hF hτ hτ0 hx)
    hstat

/-- Existence of a stationary probability measure for `stepOp (Fτ βA βF τ)` on `[-B0, B0]`. -/
theorem stationary_exists_Fτ {βA βF τ₀ τ : ℝ} (hA : 0 < βA) (hF : 0 < βF)
    (hτ : 0 ≤ τ) (hτ0 : τ ≤ τ₀) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ (Set.Icc (-(4 + 2 * τ₀ / βA)) (4 + 2 * τ₀ / βA))ᶜ = 0 ∧
      stepOp (Fτ βA βF τ) μ = μ := by
  have hB0 : 0 ≤ 4 + 2 * τ₀ / βA := by
    have : 0 ≤ τ₀ := hτ.trans hτ0
    positivity
  refine krylov_bogoliubov_exists hB0 (Fτ_continuous hA hF hτ) fun x hx => ?_
  have hstay := Fτ_box_stay hA hF hτ hτ0 (abs_le.mpr hx)
  have h1 : |Fτ βA βF τ x + 1| ≤ 4 + 2 * τ₀ / βA :=
    (abs_add_le _ _).trans (by norm_num; exact hstay)
  have h2 : |Fτ βA βF τ x - 1| ≤ 4 + 2 * τ₀ / βA :=
    (abs_sub _ _).trans (by norm_num; exact hstay)
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- Uniform convergence bound for `Hτ βA βF τ x` to `-(3/16) * x`. -/
lemma Hτ_sub_noFee_le {βA βF τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) (x : ℝ) :
    |Hτ βA βF τ x - (-(3 / 16 : ℝ) * x)| ≤
      5 / 4 * (τ * (1 / (4 * βF) + 1 / (2 * βA))) := by
  have hsoft_err : ∀ {d : ℝ}, 0 ≤ d → ∀ z : ℝ, |soft d z - z| ≤ d := by
    intro d hd z
    rcases le_total 0 z with hz | hz
    · rw [soft_of_nonneg hd hz]
      rcases max_cases (z - d) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
    · have := soft_odd d (-z)
      rw [neg_neg] at this
      rw [this, soft_of_nonneg hd (by linarith)]
      rcases max_cases (-z - d) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  set C := τ * (1 / (4 * βF) + 1 / (2 * βA))
  have hG_err : ∀ z : ℝ, |Gτ βA βF τ z - (-(1 / 4 : ℝ) * z)| ≤ C := fun z => by
    have heq : Gτ βA βF τ z - (-(1 / 4 : ℝ) * z) =
        1 / 4 * (soft (τ / βF) z - z) - 1 / 2 * (soft (τ / βA) z - z) := by
      unfold Gτ; ring
    rw [heq]
    have e1 := hsoft_err (div_nonneg hτ hF.le) z
    have e2 := hsoft_err (div_nonneg hτ hA.le) z
    calc |1 / 4 * (soft (τ / βF) z - z) - 1 / 2 * (soft (τ / βA) z - z)|
        ≤ 1 / 4 * |soft (τ / βF) z - z| + 1 / 2 * |soft (τ / βA) z - z| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 / 4 * (τ / βF) + 1 / 2 * (τ / βA) := by linarith
      _ = C := by simp only [C]; ring
  have hF_err : |Fτ βA βF τ x - g0 x| ≤ C := by
    have heq : Fτ βA βF τ x - g0 x = Gτ βA βF τ x - (-(1 / 4 : ℝ) * x) := by
      unfold Fτ g0; ring
    rw [heq]
    exact hG_err x
  have hterm : ∀ w : ℝ,
      |Gτ βA βF τ (Fτ βA βF τ x + w) - (-(1 / 4 : ℝ) * (g0 x + w))| ≤ 5 / 4 * C := fun w => by
    calc |Gτ βA βF τ (Fτ βA βF τ x + w) - (-(1 / 4 : ℝ) * (g0 x + w))|
        ≤ |Gτ βA βF τ (Fτ βA βF τ x + w) - (-(1 / 4 : ℝ) * (Fτ βA βF τ x + w))| +
          |-(1 / 4 : ℝ) * (Fτ βA βF τ x + w) - (-(1 / 4 : ℝ) * (g0 x + w))| :=
          abs_sub_le _ _ _
      _ ≤ C + 1 / 4 * |Fτ βA βF τ x - g0 x| := by
          have h2 : |-(1 / 4 : ℝ) * (Fτ βA βF τ x + w) - (-(1 / 4 : ℝ) * (g0 x + w))| =
              1 / 4 * |Fτ βA βF τ x - g0 x| := by
            rw [show -(1 / 4 : ℝ) * (Fτ βA βF τ x + w) - (-(1 / 4 : ℝ) * (g0 x + w)) =
                -(1 / 4 : ℝ) * (Fτ βA βF τ x - g0 x) by ring, abs_mul,
              abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0)]
            norm_num
          linarith [hG_err (Fτ βA βF τ x + w)]
      _ ≤ C + 1 / 4 * C := by linarith
      _ = 5 / 4 * C := by ring
  have heqH : Hτ βA βF τ x - (-(3 / 16 : ℝ) * x) =
      ((Gτ βA βF τ (Fτ βA βF τ x + 1) - (-(1 / 4 : ℝ) * (g0 x + 1))) +
       (Gτ βA βF τ (Fτ βA βF τ x - 1) - (-(1 / 4 : ℝ) * (g0 x - 1)))) / 2 := by
    unfold Hτ g0; ring
  rw [heqH, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change (|Gτ βA βF τ (Fτ βA βF τ x + 1) - (-(1 / 4 : ℝ) * (g0 x + 1)) +
      (Gτ βA βF τ (Fτ βA βF τ x - 1) - (-(1 / 4 : ℝ) * (g0 x - 1)))|) / 2 ≤ 5 / 4 * C
  have h1 := hterm 1
  have h2 := hterm (-1)
  simp only [← sub_eq_add_neg] at h2
  have h3 := abs_add_le
    (Gτ βA βF τ (Fτ βA βF τ x + 1) - (-(1 / 4 : ℝ) * (g0 x + 1)))
    (Gτ βA βF τ (Fτ βA βF τ x - 1) - (-(1 / 4 : ℝ) * (g0 x - 1)))
  linarith

/-- Lift a probability measure on `ℝ` supported on `Icc (-B0) B0` to `ProbabilityMeasure (Icc (-B0) B0)`. -/
noncomputable def liftToIcc {B0 : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-B0) B0)ᶜ = 0) : ProbabilityMeasure (Set.Icc (-B0) B0) :=
  ⟨μ.comap Subtype.val, ⟨by
    have hme : MeasurableEmbedding (Subtype.val : Set.Icc (-B0) B0 → ℝ) :=
      MeasurableEmbedding.subtype_coe (isClosed_Icc (a := -B0) (b := B0)).measurableSet
    rw [hme.comap_apply, Set.image_univ, Subtype.range_coe]
    have hm := measure_add_measure_compl (isClosed_Icc (a := -B0) (b := B0)).measurableSet (μ := μ)
    rw [hsupp, add_zero, measure_univ] at hm
    exact hm⟩⟩

lemma liftToIcc_map {B0 : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-B0) B0)ᶜ = 0) :
    ((liftToIcc μ hsupp : ProbabilityMeasure (Set.Icc (-B0) B0)) : Measure (Set.Icc (-B0) B0)).map
      Subtype.val = μ := by
  ext s hs
  have hme : MeasurableEmbedding (Subtype.val : Set.Icc (-B0) B0 → ℝ) :=
    MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
  rw [Measure.map_apply measurable_subtype_coe hs, liftToIcc]
  change (μ.comap Subtype.val) (Subtype.val ⁻¹' s) = μ s
  rw [hme.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hcompl : μ (s ∩ (Set.Icc (-B0) B0)ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hsupp
  have hunion : s ∩ Set.Icc (-B0) B0 ∪ s ∩ (Set.Icc (-B0) B0)ᶜ = s :=
    Set.inter_union_compl s (Set.Icc (-B0) B0)
  have hdisj : Disjoint (s ∩ Set.Icc (-B0) B0) (s ∩ (Set.Icc (-B0) B0)ᶜ) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
  calc μ (s ∩ Set.Icc (-B0) B0)
      = μ (s ∩ Set.Icc (-B0) B0) + μ (s ∩ (Set.Icc (-B0) B0)ᶜ) := by rw [hcompl, add_zero]
    _ = μ (s ∩ Set.Icc (-B0) B0 ∪ s ∩ (Set.Icc (-B0) B0)ᶜ) :=
        (measure_union hdisj (hs.inter isClosed_Icc.measurableSet.compl)).symm
    _ = μ s := by rw [hunion]

/-- In a compact space, if every cluster point of `μ : ℕ → X` at `atTop` equals `ν₀`, then
`μ` converges to `ν₀`. -/
lemma tendsto_of_unique_clusterPt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {μ : ℕ → X} {ν₀ : X} (huniq : ∀ ν, MapClusterPt ν atTop μ → ν = ν₀) :
    Tendsto μ atTop (𝓝 ν₀) := by
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hU_open, hU_mem, hfreq⟩ := hnot
  have hcomp : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  have hfreq' : ∃ᶠ n in atTop, μ n ∈ Uᶜ := Filter.not_eventually.mp hfreq
  have : (Filter.map μ atTop ⊓ 𝓟 Uᶜ).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun V hV => by
      obtain ⟨n, hn1, hn2⟩ := (hfreq'.and_eventually hV).exists
      exact ⟨μ n, hn2, hn1⟩
  obtain ⟨ν, hνU, hcl⟩ := hcomp.exists_clusterPt (inf_le_right : Filter.map μ atTop ⊓ 𝓟 Uᶜ ≤ 𝓟 Uᶜ)
  have heq : ν = ν₀ := huniq ν (hcl.mono inf_le_left)
  exact hνU (heq ▸ hU_mem)

/-- Weak* convergence of stationary laws `μ_n` for `Fτ βA βF (τ n)` to the unique no-fee
stationary law `μ₀` on every bounded continuous function `f : ℝ → ℝ`. -/
theorem wake_iii_tendsto_bcf {βA βF τ₀ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ₀ : 0 ≤ τ₀)
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 ≤ τ n) (hτ_le : ∀ n, τ n ≤ τ₀) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
    (hstat : ∀ n, stepOp (Fτ βA βF (τ n)) (μ n) = μ n)
    {μ0 : Measure ℝ} [IsProbabilityMeasure μ0] (hμ0 : stepOp g0 μ0 = μ0)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂μ0)) := by
  set B0 : ℝ := 4 + 2 * τ₀ / βA
  have hB0 : 0 ≤ B0 := by positivity
  have hB0_4 : 4 ≤ B0 := by
    have : 0 ≤ 2 * τ₀ / βA := by positivity
    linarith
  have hsupp_n : ∀ n, (μ n) (Set.Icc (-B0) B0)ᶜ = 0 := fun n =>
    stationary_support_Fτ hA hF (hτ_pos n) (hτ_le n) (hstat n)
  have hsupp_0 : μ0 (Set.Icc (-B0) B0)ᶜ = 0 := by
    have h4 := noFee_stationary_support hμ0
    refine measure_mono_null (fun x hx => ?_) h4
    intro hx4
    exact hx ⟨by linarith [hx4.1], by linarith [hx4.2]⟩
  let μ_sub : ℕ → ProbabilityMeasure (Set.Icc (-B0) B0) :=
    fun n => liftToIcc (μ n) (hsupp_n n)
  let ν₀ : ProbabilityMeasure (Set.Icc (-B0) B0) := liftToIcc μ0 hsupp_0
  have hstat_sub : ∀ n,
      let F_n : ℝ → ℝ := fun x => x + 1 / 4 * soft (τ n / βF) x - 1 / 2 * soft (τ n / βA) x
      stepOp F_n ((μ_sub n : Measure (Set.Icc (-B0) B0)).map Subtype.val) =
        (μ_sub n : Measure (Set.Icc (-B0) B0)).map Subtype.val := fun n => by
    have heq : (μ_sub n : Measure (Set.Icc (-B0) B0)).map Subtype.val = μ n :=
      liftToIcc_map (μ n) (hsupp_n n)
    have hF_eq : (fun x => x + 1 / 4 * soft (τ n / βF) x - 1 / 2 * soft (τ n / βA) x) =
        Fτ βA βF (τ n) := funext fun x => by simp only [Fτ, Gτ]; ring
    rw [heq]
    dsimp only
    rw [hF_eq]
    exact hstat n
  have huniq : ∀ ν : ProbabilityMeasure (Set.Icc (-B0) B0),
      MapClusterPt ν atTop μ_sub → ν = ν₀ := fun ν hcl => by
    have hmap_eq : (ν : Measure (Set.Icc (-B0) B0)).map Subtype.val = μ0 :=
      wake_iii_cluster_eq_noFee hA hF hB0 hτ_pos hτ_lim hstat_sub hcl hμ0
    have hmap_0 : (ν₀ : Measure (Set.Icc (-B0) B0)).map Subtype.val = μ0 :=
      liftToIcc_map μ0 hsupp_0
    rcases ν with ⟨νm, νp⟩
    rcases ν₀ with ⟨ν₀m, ν₀p⟩
    congr 1
    ext s hs
    have hme : MeasurableEmbedding (Subtype.val : Set.Icc (-B0) B0 → ℝ) :=
      MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
    have h1 : νm s = (νm.map Subtype.val) (Subtype.val '' s) := by
      rw [Measure.map_apply measurable_subtype_coe (hme.measurableSet_image.mpr hs),
        Set.preimage_image_eq s Subtype.val_injective]
    have h2 : ν₀m s = (ν₀m.map Subtype.val) (Subtype.val '' s) := by
      rw [Measure.map_apply measurable_subtype_coe (hme.measurableSet_image.mpr hs),
        Set.preimage_image_eq s Subtype.val_injective]
    rw [h1, h2]
    exact congrArg (fun m : Measure ℝ => m (Subtype.val '' s)) (hmap_eq.trans hmap_0.symm)
  have htend_sub : Tendsto μ_sub atTop (𝓝 ν₀) := tendsto_of_unique_clusterPt huniq
  let f_sub : BoundedContinuousFunction (Set.Icc (-B0) B0) ℝ :=
    f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  have htend_int : Tendsto (fun n => ∫ x, f_sub x ∂(μ_sub n : Measure _)) atTop
      (𝓝 (∫ x, f_sub x ∂(ν₀ : Measure _))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend_sub) f_sub
  have heq_n : ∀ n, ∫ x, f_sub x ∂(μ_sub n : Measure _) = ∫ x, f x ∂(μ n) := fun n => by
    have h1 := integral_map (μ := (μ_sub n : Measure (Set.Icc (-B0) B0))) (φ := Subtype.val)
      measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
    rw [liftToIcc_map] at h1
    exact h1.symm
  have heq_0 : ∫ x, f_sub x ∂(ν₀ : Measure _) = ∫ x, f x ∂μ0 := by
    have h1 := integral_map (μ := (ν₀ : Measure (Set.Icc (-B0) B0))) (φ := Subtype.val)
      measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
    rw [liftToIcc_map] at h1
    exact h1.symm
  simpa [heq_n, heq_0] using htend_int

/-- Smooth-cutoff bump function equal to `0` on `[c - δ/2, c + δ/2]` and `1` outside
`(c - δ, c + δ)`. -/
noncomputable def bumpCutoff (c δ x : ℝ) : ℝ :=
  min 1 (max 0 (2 * |x - c| / δ - 1))

lemma bumpCutoff_continuous (c δ : ℝ) : Continuous (bumpCutoff c δ) := by
  unfold bumpCutoff; fun_prop

lemma bumpCutoff_bounds (c δ x : ℝ) : 0 ≤ bumpCutoff c δ x ∧ bumpCutoff c δ x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma bumpCutoff_zero_on (c : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x - c| ≤ δ / 2) :
    bumpCutoff c δ x = 0 := by
  unfold bumpCutoff
  have h1 : 2 * |x - c| / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]
    linarith
  rw [max_eq_left h1, min_eq_right (by norm_num)]

lemma bumpCutoff_one_off (c : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ |x - c|) :
    bumpCutoff c δ x = 1 := by
  unfold bumpCutoff
  have h1 : 1 ≤ 2 * |x - c| / δ - 1 := by
    rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hδ]
    linarith
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 * |x - c| / δ - 1)]
  exact min_eq_left h1

/-- Portmanteau convergence for any bounded measurable function `ψ : ℝ → ℝ` that is continuous
outside a finite set `S` on which `μ₀` has zero mass. -/
theorem portmanteau_finite_discont {βA βF τ₀ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ₀ : 0 ≤ τ₀)
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 ≤ τ n) (hτ_le : ∀ n, τ n ≤ τ₀) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
    (hstat : ∀ n, stepOp (Fτ βA βF (τ n)) (μ n) = μ n)
    {μ0 : Measure ℝ} [IsProbabilityMeasure μ0] (hμ0 : stepOp g0 μ0 = μ0)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {M : ℝ} (hM : 0 < M) (hψ_bd : ∀ x, |ψ x| ≤ M)
    {S : Finset ℝ} (hψ_cont : ∀ x, x ∉ S → ContinuousAt ψ x)
    (hμ0_atom : ∀ c ∈ S, μ0 {c} = 0) :
    Tendsto (fun n => ∫ x, ψ x ∂(μ n)) atTop (𝓝 (∫ x, ψ x ∂μ0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For each c ∈ S, μ₀(Icc (c - 1/(k+1)) (c + 1/(k+1))) → μ₀ {c} = 0
  have hsmall_δ : ∃ δ : ℝ, 0 < δ ∧
      μ0.real (⋃ c ∈ S, Set.Icc (c - δ) (c + δ)) < ε / (6 * M) := by
    have hlim_c : ∀ c ∈ S, Tendsto (fun k : ℕ =>
        μ0.real (Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      intro c hc
      let A : ℕ → Set ℝ := fun k => Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1))
      have hanti : Antitone A := fun m n hmn x hx => by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hInter : ⋂ k : ℕ, A k = {c} := by
        ext x
        simp only [Set.mem_iInter, A, Set.mem_Icc, Set.mem_singleton_iff]
        constructor
        · intro h
          by_contra hne
          have hpos : 0 < |x - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / |x - c|)
          have hk' : 1 / ((k : ℝ) + 1) < |x - c| := by
            rw [div_lt_iff₀ (by positivity)]
            have : 1 < (k : ℝ) * |x - c| := (div_lt_iff₀ hpos).mp hk
            nlinarith
          have hk1 := (h k).1
          have hk2 := (h k).2
          have hle : |x - c| ≤ 1 / ((k : ℝ) + 1) := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        · rintro rfl k
          have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨by linarith, by linarith⟩
      have htend : Tendsto (fun k => μ0 (A k)) atTop (𝓝 (μ0 {c})) := by
        rw [← hInter]
        exact tendsto_measure_iInter_atTop (fun k => isClosed_Icc.nullMeasurableSet) hanti
          ⟨0, measure_ne_top μ0 _⟩
      rw [hμ0_atom c hc] at htend
      have hreal : Tendsto (fun k => (μ0 (A k)).toReal) atTop (𝓝 (0 : ENNReal).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
      simp only [ENNReal.toReal_zero] at hreal
      exact hreal
    have hsum_lim : Tendsto (fun k : ℕ =>
        ∑ c ∈ S, μ0.real (Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have := tendsto_finsetSum S (fun c hc => hlim_c c hc)
      simpa using this
    obtain ⟨k, hk⟩ := (hsum_lim.eventually_lt_const (by positivity : 0 < ε / (6 * M))).exists
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    have hle_sum : μ0.real (⋃ c ∈ S, Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1))) ≤
        ∑ c ∈ S, μ0.real (Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1))) := by
      have hmeas_union : MeasurableSet (⋃ c ∈ S, Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1))) :=
        Finset.measurableSet_biUnion S fun _ _ => isClosed_Icc.measurableSet
      have hle_enn := measure_biUnion_finset_le (μ := μ0) S
        (fun c => Set.Icc (c - 1 / ((k : ℝ) + 1)) (c + 1 / ((k : ℝ) + 1)))
      have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ0 _) hle_enn
      simpa [Measure.real, ENNReal.toReal_sum] using htoReal
    exact hle_sum.trans_lt hk
  obtain ⟨δ, hδ, hμ0_small⟩ := hsmall_δ
  let χ : ℝ → ℝ := fun x => ∏ c ∈ S, bumpCutoff c δ x
  have hχ_cont : Continuous χ := continuous_finsetProd S fun c _ => bumpCutoff_continuous c δ
  have hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    have hprod_bd : ∀ T : Finset ℝ,
        0 ≤ (∏ c ∈ T, bumpCutoff c δ x) ∧ (∏ c ∈ T, bumpCutoff c δ x) ≤ 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have ha_bd := bumpCutoff_bounds a δ x
        exact ⟨mul_nonneg ha_bd.1 ih.1,
          (mul_le_mul_of_nonneg_right ha_bd.2 ih.1).trans (by linarith)⟩
    exact hprod_bd S
  have hψχ_cont : Continuous (fun x => ψ x * χ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ S
    · have hzero : ∀ y ∈ Metric.ball x (δ / 2), ψ y * χ y = 0 := fun y hy => by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hbc : bumpCutoff x δ y = 0 := bumpCutoff_zero_on x hδ hy.le
        have hχ0 : χ y = 0 := Finset.prod_eq_zero hx hbc
        rw [hχ0, mul_zero]
      have hev : (fun y => ψ y * χ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x (by positivity)) hzero
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    · exact (hψ_cont x hx).mul hχ_cont.continuousAt
  let f1 : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => ψ x * χ x, hψχ_cont⟩ (2 * M) fun x y => by
      have hpt : ∀ z, |ψ z * χ z| ≤ M := fun z => by
        rw [abs_mul, abs_of_nonneg (hχ_bd z).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hχ_bd z).2).trans (hψ_bd z)
      rw [dist_eq_norm, Real.norm_eq_abs]
      show |ψ x * χ x - ψ y * χ y| ≤ 2 * M
      exact (abs_sub _ _).trans (by linarith [hpt x, hpt y])
  let f2 : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => 1 - χ x, continuous_const.sub hχ_cont⟩ 1 fun x y => by
      rw [dist_eq_norm, Real.norm_eq_abs]
      simp only [ContinuousMap.coe_mk]
      have hx := hχ_bd x
      have hy := hχ_bd y
      rw [abs_le]
      constructor <;> linarith
  have ht1 := wake_iii_tendsto_bcf hA hF hτ₀ hτ_pos hτ_le hτ_lim hstat hμ0 f1
  have ht2 := wake_iii_tendsto_bcf hA hF hτ₀ hτ_pos hτ_le hτ_lim hstat hμ0 f2
  rw [Metric.tendsto_atTop] at ht1 ht2
  obtain ⟨N1, hN1⟩ := ht1 (ε / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := ht2 (ε / (6 * M)) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at h1 h2 ⊢
  -- Bound |∫ ψ dμ_n - ∫ f1 dμ_n| ≤ M * ∫ f2 dμ_n
  have hint_ψ : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable ψ ρ := fun ρ _ =>
    (integrable_const M).mono' hψ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψ_bd x)
  have hdiff_bd : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      |∫ x, ψ x ∂ρ - ∫ x, f1 x ∂ρ| ≤ M * ∫ x, f2 x ∂ρ := fun ρ _ => by
    have hi1 := hint_ψ ρ
    have hi2 := f1.integrable ρ
    rw [← integral_sub hi1 hi2]
    have hpt : ∀ x, |ψ x - f1 x| ≤ M * f2 x := fun x => by
      have heq : ψ x - f1 x = ψ x * (1 - χ x) := by
        show ψ x - ψ x * χ x = _; ring
      rw [heq, abs_mul]
      have hnn : 0 ≤ 1 - χ x := by linarith [(hχ_bd x).2]
      rw [abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hψ_bd x) hnn
    calc |∫ x, (ψ x - f1 x) ∂ρ|
        ≤ ∫ x, |ψ x - f1 x| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * f2 x ∂ρ :=
          integral_mono (hi1.sub hi2).abs ((f2.integrable ρ).const_mul M) hpt
      _ = M * ∫ x, f2 x ∂ρ := integral_const_mul M _
  have hf2_0 : ∫ x, f2 x ∂μ0 ≤ μ0.real (⋃ c ∈ S, Set.Icc (c - δ) (c + δ)) := by
    let U : Set ℝ := ⋃ c ∈ S, Set.Icc (c - δ) (c + δ)
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion S fun _ _ => isClosed_Icc.measurableSet
    have hpt : ∀ x, f2 x ≤ U.indicator (fun _ => (1 : ℝ)) x := fun x => by
      show 1 - χ x ≤ U.indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]; linarith [(hχ_bd x).1]
      · rw [Set.indicator_of_notMem hx]
        have hχ1 : χ x = 1 := Finset.prod_eq_one fun c hc => by
          apply bumpCutoff_one_off c hδ
          by_contra hlt
          push Not at hlt
          exact hx (Set.mem_biUnion hc ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
        linarith
    have hi_ind : Integrable (U.indicator (fun _ => (1 : ℝ))) μ0 :=
      (integrable_indicator_iff hU_meas).mpr (integrable_const 1)
    have hle := integral_mono (f2.integrable μ0) hi_ind hpt
    have hI : ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂μ0 = μ0.real U :=
      integral_indicator_one hU_meas
    exact hle.trans_eq hI
  have hf2_0_lt : ∫ x, f2 x ∂μ0 < ε / (6 * M) := hf2_0.trans_lt hμ0_small
  have hf2_n_lt : ∫ x, f2 x ∂(μ n) < ε / (3 * M) := by
    have h2' := (abs_lt.mp h2).2
    have h_eq : ε / (6 * M) + ε / (6 * M) = ε / (3 * M) := by field_simp [hM.ne']; ring
    linarith [hf2_0_lt, h2', h_eq]
  have hd_n : |∫ x, ψ x ∂(μ n) - ∫ x, f1 x ∂(μ n)| < ε / 3 := by
    have := (hdiff_bd (μ n)).trans_lt (mul_lt_mul_of_pos_left hf2_n_lt hM)
    have heq : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
    rwa [heq] at this
  have hd_0 : |∫ x, ψ x ∂μ0 - ∫ x, f1 x ∂μ0| < ε / 3 := by
    have := (hdiff_bd μ0).trans_lt (mul_lt_mul_of_pos_left hf2_0_lt hM)
    have heq : M * (ε / (6 * M)) = ε / 6 := by field_simp [hM.ne']
    rw [heq] at this
    linarith
  have htri : |∫ x, ψ x ∂(μ n) - ∫ x, ψ x ∂μ0| ≤
      |∫ x, ψ x ∂(μ n) - ∫ x, f1 x ∂(μ n)| +
      |∫ x, f1 x ∂(μ n) - ∫ x, f1 x ∂μ0| +
      |∫ x, ψ x ∂μ0 - ∫ x, f1 x ∂μ0| := by
    have h_eq : ∫ x, ψ x ∂(μ n) - ∫ x, ψ x ∂μ0 =
        (∫ x, ψ x ∂(μ n) - ∫ x, f1 x ∂(μ n)) +
        (∫ x, f1 x ∂(μ n) - ∫ x, f1 x ∂μ0) -
        (∫ x, ψ x ∂μ0 - ∫ x, f1 x ∂μ0) := by ring
    rw [h_eq]
    have h_t1 := abs_sub
      ((∫ x, ψ x ∂(μ n) - ∫ x, f1 x ∂(μ n)) + (∫ x, f1 x ∂(μ n) - ∫ x, f1 x ∂μ0))
      (∫ x, ψ x ∂μ0 - ∫ x, f1 x ∂μ0)
    have h_t2 := abs_add_le
      (∫ x, ψ x ∂(μ n) - ∫ x, f1 x ∂(μ n))
      (∫ x, f1 x ∂(μ n) - ∫ x, f1 x ∂μ0)
    linarith
  linarith

/-- Continuity of `wakeSignal` away from the 4 boundary points `{1/8, -1/8, 4/5, -4/5}`. -/
lemma wakeSignal_continuousAt {x : ℝ}
    (hx : x ∉ ({1 / 8, -1 / 8, 4 / 5, -4 / 5} : Finset ℝ)) :
    ContinuousAt wakeSignal x := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases hx with ⟨h1, h2, h3, h4⟩
  by_cases hb : 1 / 8 < |x| ∧ |x| < 4 / 5
  · have hne0 : x ≠ 0 := by
      intro hz; subst hz; norm_num at hb
    have hopen : IsOpen {y : ℝ | 1 / 8 < |y| ∧ |y| < 4 / 5} :=
      (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hopen' : IsOpen ({y : ℝ | 1 / 8 < |y| ∧ |y| < 4 / 5} ∩ {y : ℝ | y < 0}) :=
        hopen.inter (isOpen_lt continuous_id continuous_const)
      have hev : wakeSignal =ᶠ[𝓝 x] (fun _ => (-1 : ℝ)) := by
        refine Filter.eventually_of_mem (hopen'.mem_nhds ⟨hb, hlt⟩) fun y hy => ?_
        unfold wakeSignal
        rw [if_pos ⟨hy.1.1.le, hy.1.2.le⟩, sign_neg hy.2]; norm_num
      exact continuousAt_const.congr hev.symm
    · have hopen' : IsOpen ({y : ℝ | 1 / 8 < |y| ∧ |y| < 4 / 5} ∩ {y : ℝ | 0 < y}) :=
        hopen.inter (isOpen_lt continuous_const continuous_id)
      have hev : wakeSignal =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        refine Filter.eventually_of_mem (hopen'.mem_nhds ⟨hb, hgt⟩) fun y hy => ?_
        unfold wakeSignal
        rw [if_pos ⟨hy.1.1.le, hy.1.2.le⟩, sign_pos hy.2]; norm_num
      exact continuousAt_const.congr hev.symm
  · have hnot : |x| < 1 / 8 ∨ 4 / 5 < |x| := by
      have hne1 : |x| ≠ 1 / 8 := fun h => by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp h with heq | heq
        · exact h1 heq
        · exact h2 (by linarith)
      have hne2 : |x| ≠ 4 / 5 := fun h => by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4 / 5) |>.mp h with heq | heq
        · exact h3 heq
        · exact h4 (by linarith)
      by_contra hcon
      push Not at hcon
      exact hb ⟨lt_of_le_of_ne hcon.1 hne1.symm, lt_of_le_of_ne hcon.2 hne2⟩
    have hopen : IsOpen {y : ℝ | |y| < 1 / 8 ∨ 4 / 5 < |y|} :=
      (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
    have hev : wakeSignal =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hnot) fun y hy => ?_
      unfold wakeSignal
      have hneg : ¬ (1 / 8 ≤ |y| ∧ |y| ≤ 4 / 5) := fun ⟨a, b⟩ => by
        rcases hy with h | h <;> linarith
      rw [if_neg hneg]
    exact continuousAt_const.congr hev.symm

/-- **`S-bridge_thm_wake (iii)` (Portmanteau limit):**
For any sequence `τ_n ↓ 0` (`τ_n ≥ 0`) and stationary laws `μ_n` for `Fτ βA βF (τ_n)`,
both the gross marginal profit `∫ wakeSignal * Hτ dμ_n` and the net marginal profit
`∫ wakeSignal * Hτ dμ_n - τ_n * ∫ |wakeSignal| dμ_n` converge to the strictly negative
no-fee marginal profit `∫ wakeSignal * (-(3/16) * x) dμ₀ < 0`. -/
theorem wake_iii_portmanteau {βA βF τ₀ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ₀ : 0 ≤ τ₀)
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 ≤ τ n) (hτ_le : ∀ n, τ n ≤ τ₀) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
    (hstat : ∀ n, stepOp (Fτ βA βF (τ n)) (μ n) = μ n)
    {μ0 : Measure ℝ} [IsProbabilityMeasure μ0] (hμ0 : stepOp g0 μ0 = μ0) :
    Tendsto (fun n => ∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n)) atTop
      (𝓝 (∫ x, wakeSignal x * (-(3 / 16 : ℝ) * x) ∂μ0)) ∧
    Tendsto (fun n => ∫ x, |wakeSignal x| ∂(μ n)) atTop
      (𝓝 (∫ x, |wakeSignal x| ∂μ0)) ∧
    Tendsto (fun n =>
      ∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n) - τ n * ∫ x, |wakeSignal x| ∂(μ n)) atTop
      (𝓝 (∫ x, wakeSignal x * (-(3 / 16 : ℝ) * x) ∂μ0)) := by
  let ψ : ℝ → ℝ := fun x => wakeSignal x * (-(3 / 16 : ℝ) * x)
  have hψ_meas : Measurable ψ :=
    wakeSignal_measurable.mul (measurable_const.mul measurable_id)
  have hψ_bd : ∀ x, |ψ x| ≤ 3 / 20 := fun x => by
    unfold ψ wakeSignal
    by_cases hx : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5
    · rw [if_pos hx, abs_mul, abs_mul, abs_of_neg (by norm_num : -(3 / 16 : ℝ) < 0)]
      have hsig : |(SignType.sign x : ℝ)| ≤ 1 := by
        rcases lt_trichotomy x 0 with h | rfl | h
        · rw [sign_neg h]; norm_num
        · simp
        · rw [sign_pos h]; norm_num
      nlinarith [hx.2, abs_nonneg x]
    · rw [if_neg hx]; norm_num
  have hψ_cont : ∀ x, x ∉ ({1 / 8, -1 / 8, 4 / 5, -4 / 5} : Finset ℝ) → ContinuousAt ψ x :=
    fun x hx => (wakeSignal_continuousAt hx).mul (continuous_const.mul continuous_id).continuousAt
  have hμ0_atom : ∀ c ∈ ({1 / 8, -1 / 8, 4 / 5, -4 / 5} : Finset ℝ), μ0 {c} = 0 :=
    fun c _ => wake_iii_atomless_noFee hμ0 c
  have hlim_noFee : Tendsto (fun n => ∫ x, ψ x ∂(μ n)) atTop (𝓝 (∫ x, ψ x ∂μ0)) :=
    portmanteau_finite_discont hA hF hτ₀ hτ_pos hτ_le hτ_lim hstat hμ0 hψ_meas
      (by norm_num) hψ_bd hψ_cont hμ0_atom
  -- Difference ∫ wakeSignal * (Hτ (τ n) - (-(3/16)*id)) dμ_n → 0
  have hdiff_zero : Tendsto (fun n =>
      ∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n) - ∫ x, ψ x ∂(μ n)) atTop (𝓝 0) := by
    have hbd_n : ∀ n, |∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n) - ∫ x, ψ x ∂(μ n)| ≤
        5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA))) := fun n => by
      have hint1 : Integrable (fun x => wakeSignal x * Hτ βA βF (τ n) x) (μ n) := by
        have hH_cont := Hτ_continuous hA hF (hτ_pos n)
        refine (integrable_const (5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA))) + 3 / 20)).mono'
          (wakeSignal_measurable.mul hH_cont.measurable).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        have herr := Hτ_sub_noFee_le hA hF (hτ_pos n) x
        have hws : |wakeSignal x| ≤ 1 := by
          rw [wakeSignal_abs_eq]
          by_cases hx : x ∈ wakeBand <;> simp [hx]
        calc |wakeSignal x * Hτ βA βF (τ n) x|
            ≤ |wakeSignal x * (Hτ βA βF (τ n) x - (-(3 / 16 : ℝ) * x))| + |ψ x| := by
              have : wakeSignal x * Hτ βA βF (τ n) x =
                  wakeSignal x * (Hτ βA βF (τ n) x - (-(3 / 16 : ℝ) * x)) + ψ x := by
                simp only [ψ]; ring
              rw [this]; exact abs_add_le _ _
          _ ≤ 1 * (5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA)))) + 3 / 20 := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul hws herr (abs_nonneg _) zero_le_one) (hψ_bd x)
          _ = _ := by ring
      have hint2 : Integrable ψ (μ n) :=
        (integrable_const (3 / 20 : ℝ)).mono' hψ_meas.aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψ_bd x)
      rw [← integral_sub hint1 hint2]
      have hpt : ∀ x, |wakeSignal x * Hτ βA βF (τ n) x - ψ x| ≤
          5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA))) := fun x => by
        have heq : wakeSignal x * Hτ βA βF (τ n) x - ψ x =
            wakeSignal x * (Hτ βA βF (τ n) x - (-(3 / 16 : ℝ) * x)) := by
          simp only [ψ]; ring
        rw [heq, abs_mul]
        have hws : |wakeSignal x| ≤ 1 := by
          rw [wakeSignal_abs_eq]
          by_cases hx : x ∈ wakeBand <;> simp [hx]
        calc |wakeSignal x| * |Hτ βA βF (τ n) x - (-(3 / 16 : ℝ) * x)|
            ≤ 1 * (5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA)))) :=
              mul_le_mul hws (Hτ_sub_noFee_le hA hF (hτ_pos n) x) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc |∫ x, (wakeSignal x * Hτ βA βF (τ n) x - ψ x) ∂(μ n)|
          ≤ ∫ x, |wakeSignal x * Hτ βA βF (τ n) x - ψ x| ∂(μ n) := abs_integral_le_integral_abs
        _ ≤ ∫ _x, 5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA))) ∂(μ n) :=
            integral_mono (hint1.sub hint2).abs (integrable_const _) hpt
        _ = 5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA))) := by simp
    have htop_lim : Tendsto (fun n => 5 / 4 * (τ n * (1 / (4 * βF) + 1 / (2 * βA)))) atTop (𝓝 0) := by
      have := (hτ_lim.mul_const (1 / (4 * βF) + 1 / (2 * βA))).const_mul (5 / 4 : ℝ)
      simpa using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hbd_n htop_lim)
  have hlim_gross : Tendsto (fun n => ∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n)) atTop
      (𝓝 (∫ x, ψ x ∂μ0)) := by
    have heq : (fun n => ∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n)) =
        (fun n => (∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n) - ∫ x, ψ x ∂(μ n)) +
          ∫ x, ψ x ∂(μ n)) := funext fun n => by ring
    rw [heq]
    simpa using hdiff_zero.add hlim_noFee
  have hlim_abs : Tendsto (fun n => ∫ x, |wakeSignal x| ∂(μ n)) atTop
      (𝓝 (∫ x, |wakeSignal x| ∂μ0)) :=
    portmanteau_finite_discont hA hF hτ₀ hτ_pos hτ_le hτ_lim hstat hμ0
      wakeSignal_measurable.abs zero_lt_one
      (fun x => by
        rw [abs_abs, wakeSignal_abs_eq]
        by_cases hx : x ∈ wakeBand <;> simp [hx])
      (fun x hx => (wakeSignal_continuousAt hx).abs)
      hμ0_atom
  have hlim_net : Tendsto (fun n =>
      ∫ x, wakeSignal x * Hτ βA βF (τ n) x ∂(μ n) - τ n * ∫ x, |wakeSignal x| ∂(μ n)) atTop
      (𝓝 (∫ x, ψ x ∂μ0)) := by
    have hfee_zero : Tendsto (fun n => τ n * ∫ x, |wakeSignal x| ∂(μ n)) atTop (𝓝 0) := by
      simpa using hτ_lim.mul hlim_abs
    simpa using hlim_gross.sub hfee_zero
  exact ⟨hlim_gross, hlim_abs, hlim_net⟩

/-- **`S-bridge_thm_wake (iii)` (complete):**
Keep convictions `βA, βF > 0` fixed and let the rate `τ > 0` vary so that `d = τ/βA`, `e = τ/βF`.
1. Stationary laws exist for every `τ ≥ 0`, and there exists `τ₁ > 0` such that for every
   `τ ∈ (0, τ₁)` and every stationary law `μ` of `stepOp (Fτ βA βF τ)`, the marginal net
   profit of `wakeSignal` is strictly negative (so the rule stays out at all small rates `τ > 0`).
2. If `β < 1/64` (`β > 0`) and `βF ≥ 16 * β` (e.g., feedback does not pay or has conviction
   at least `16 * β`), then the rule stays out at all small rates `τ ∈ (0, τ₁)` and enters at
   the rate `τ = 2 * β`. -/
theorem wake_iii_full {βA βF : ℝ} (hA : 0 < βA) (hF : 0 < βF) :
    (∀ τ : ℝ, 0 ≤ τ → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ stepOp (Fτ βA βF τ) μ = μ) ∧
    (∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ, 0 < τ → τ < τ₁ →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], stepOp (Fτ βA βF τ) μ = μ →
        ∫ x, wakeSignal x * Hτ βA βF τ x ∂μ - τ * ∫ x, |wakeSignal x| ∂μ < 0) ∧
    (0 < βA → βA < 1 / 64 → 16 * βA ≤ βF →
      ∃ τ₁ : ℝ, 0 < τ₁ ∧
        (∀ τ, 0 < τ → τ < τ₁ →
          ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], stepOp (Fτ βA βF τ) μ = μ →
            ∫ x, wakeSignal x * Hτ βA βF τ x ∂μ - τ * ∫ x, |wakeSignal x| ∂μ < 0) ∧
        (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
          stepOp (Fτ βA βF (2 * βA)) μ = μ →
            0 < ∫ x, wakeSignal x * Hτ βA βF (2 * βA) x ∂μ -
              (2 * βA) * ∫ x, |wakeSignal x| ∂μ)) := by
  have hex : ∀ τ : ℝ, 0 ≤ τ →
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ stepOp (Fτ βA βF τ) μ = μ := fun τ hτ => by
    obtain ⟨μ, hP, _, hst⟩ := stationary_exists_Fτ hA hF hτ (le_refl τ)
    exact ⟨μ, hP, hst⟩
  have hsmall : ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ, 0 < τ → τ < τ₁ →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], stepOp (Fτ βA βF τ) μ = μ →
        ∫ x, wakeSignal x * Hτ βA βF τ x ∂μ - τ * ∫ x, |wakeSignal x| ∂μ < 0 := by
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ (τ : ℝ) (μ : Measure ℝ), 0 < τ ∧ τ < 1 / ((n : ℝ) + 1) ∧
        ∃ (_ : IsProbabilityMeasure μ), stepOp (Fτ βA βF τ) μ = μ ∧
          0 ≤ ∫ x, wakeSignal x * Hτ βA βF τ x ∂μ - τ * ∫ x, |wakeSignal x| ∂μ :=
      fun n => by
        obtain ⟨τ, hτ0, hτn, μ, hP, hst, hge⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨τ, μ, hτ0, hτn, hP, hst, hge⟩
    choose τ μ hτ_pos hτ_lt hP hstat hge using hseq
    haveI : ∀ n, IsProbabilityMeasure (μ n) := hP
    have hτ_le : ∀ n, τ n ≤ 1 := fun n =>
      (hτ_lt n).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    have hτ_lim : Tendsto τ atTop (𝓝 0) :=
      squeeze_zero (fun n => (hτ_pos n).le) (fun n => (hτ_lt n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨μ0, hP0, _, hμ0⟩ := noFee_stationary_exists
    haveI : IsProbabilityMeasure μ0 := hP0
    have hlim := (wake_iii_portmanteau hA hF zero_le_one (fun n => (hτ_pos n).le) hτ_le hτ_lim
      hstat hμ0).2.2
    have hnonneg : 0 ≤ ∫ x, wakeSignal x * (-(3 / 16 : ℝ) * x) ∂μ0 :=
      ge_of_tendsto hlim (Eventually.of_forall hge)
    have hneg := (wake_i_noFee hμ0).2.2
    linarith
  refine ⟨hex, hsmall, ?_⟩
  intro hA0 hAlt hFge
  obtain ⟨τ₁, hτ₁, hstay⟩ := hsmall
  refine ⟨τ₁, hτ₁, hstay, fun μ hP hst => ?_⟩
  have he0 : 0 ≤ (2 * βA) / βF := by positivity
  have he1 : (2 * βA) / βF ≤ 1 / 8 := by
    rw [div_le_iff₀ hF]
    linarith
  have hd_eq : (2 * βA) / βA = 2 := by field_simp [hA0.ne']
  have hF_eq : Fτ βA βF (2 * βA) = F ((2 * βA) / βF) := by
    ext x
    simp only [Fτ, Gτ, F, G, hd_eq]
  have hH_eq : Hτ βA βF (2 * βA) = H ((2 * βA) / βF) := by
    ext x
    simp only [Hτ, H, Gτ, G, Fτ, F, hd_eq]
  rw [hF_eq] at hst
  rw [hH_eq]
  exact (wake_ii_entry he0 he1 hst).2.2.2 hAlt

end wake_iii

/-! ## 2. `S-bridge_prop_test` (i)–(ii): full end-to-end readings under the fee -/

section prop_test

variable {J I : Type*} [Fintype J] [Fintype I]

/-- Geometric contraction for individual memory rates `0 ≤ r i ≤ rbar < 1`:
holding `x = B` for `n` dates from `|y0 i| ≤ B` gives `|y_n i - B| ≤ 2 * B * rbar ^ n`. -/
lemma hold_avg_err_le {r B y0 rbar : ℝ} (hr0 : 0 ≤ r) (hrr : r ≤ rbar) (hr1 : rbar < 1)
    (hy0 : |y0| ≤ B) (n : ℕ) :
    let y := fun m : ℕ => Nat.rec y0 (fun _ prev => r * prev + (1 - r) * B) m
    |y n - B| ≤ 2 * B * rbar ^ n := by
  have hB : 0 ≤ B := (abs_nonneg y0).trans hy0
  have h1 := hold_avg_err hr0 (hrr.trans_lt hr1) hy0 n
  have hpow : r ^ n ≤ rbar ^ n := pow_le_pow_left₀ hr0 hrr n
  exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **`S-bridge_prop_test` (i) (full):**
A supervisor holds `x = B ≥ D_0` for `n` dates from a state with `|y0 i| ≤ B`, with memory
rates `0 ≤ r i ≤ rbar < 1` and `Φ ≤ Φp`. Let `Q` be the active-unit flow at the last date
and `ρ = 2 * B * Φp * rbar^n`. Then:
1. `|Q + R_τ(B)| ≤ ρ`.
2. If `-Q ≥ wbar + ρ`, then `D̄_τ ≤ B` (and the box `[-B, B]` is invariant at all dates).
3. If `-Q < wbar - ρ`, then `R_τ(B) < wbar` and the box `[-B, B]` is not invariant under
   the fee: from the constant state `(B, fun _ => B)` in `[-B, B]`, the shock `wbar` raises
   `x` strictly above `B`. -/
theorem prop_test_i {κ : ℝ} {φ d : J → ℝ} {q e r : I → ℝ} {y0 : I → ℝ}
    {B rbar Φp wbar : ℝ} (n : ℕ)
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hwbar : 0 < wbar)
    (hr0 : ∀ i, 0 ≤ r i) (hrr : ∀ i, r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hΦp : ∑ i, q i ≤ Φp) (hB : D0 φ q wbar ≤ B) (hy0 : ∀ i, |y0 i| ≤ B) :
    let yn : I → ℝ := fun i => Nat.rec (y0 i) (fun _ prev => r i * prev + (1 - r i) * B) n
    let Q : ℝ := ∑ i, q i * soft (e i) (yn i) - ∑ j, φ j * soft (d j) B
    let ρ : ℝ := 2 * B * Φp * rbar ^ n
    |Q + R φ d q e B| ≤ ρ ∧
    (wbar + ρ ≤ -Q →
      Dbar φ d q e wbar ≤ B ∧
      ∀ {r' : ℕ → I → ℝ} {w : ℕ → ℝ} {S : ℝ × (I → ℝ)},
        (∀ t i, 0 ≤ r' t i ∧ r' t i < 1) → (∀ t, |w t| ≤ wbar) →
        |S.1| ≤ B → (∀ i, |S.2 i| ≤ B) →
        ∀ t, |(path κ φ d q e r' w S t).1| ≤ B ∧ ∀ i, |(path κ φ d q e r' w S t).2 i| ≤ B) ∧
    (-Q < wbar - ρ →
      R φ d q e B < wbar ∧ B < stepX κ φ d q e B (fun _ => B) wbar) := by
  intro yn Q ρ
  have hB_pos : 0 < B := (D0_pos hwbar h.hlt).trans_le hB
  have hy_err : ∀ i, |yn i - B| ≤ 2 * B * rbar ^ n := fun i =>
    hold_avg_err_le (hr0 i) (hrr i) hr1 (hy0 i) n
  have herr : |Q + R φ d q e B| ≤ ρ :=
    test_abs_err hB_pos.le hrbar0 hd he (fun i => (h.hq i).le) hΦp hy_err
  refine ⟨herr, ?_, ?_⟩
  · intro hQ
    have hR : wbar ≤ R φ d q e B := test_i_certify herr hQ
    refine ⟨Dbar_le hB hR, ?_⟩
    intro r' w S hr' hw hS1 hS2 t
    exact box_forever h hd he hB_pos.le hR hr' hw hS1 hS2 t
  · intro hQ
    exact test_i_not_invariant h.hκ hB_pos.le hd he herr hQ

/-- **`S-bridge_prop_test` (ii) (full):**
If only prices are observed, the supervisor lets go after date `n` with shock `|w'| ≤ wbar`,
so `x' = stepX κ φ d q e B yn w'`. If `(B - x') / κ ≥ 2 * wbar + ρ`, then `D̄_τ ≤ B`
and the box `[-B, B]` is invariant at all dates. -/
theorem prop_test_ii {κ : ℝ} {φ d : J → ℝ} {q e r : I → ℝ} {y0 : I → ℝ}
    {B rbar Φp wbar w' : ℝ} (n : ℕ)
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hwbar : 0 < wbar)
    (hr0 : ∀ i, 0 ≤ r i) (hrr : ∀ i, r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hΦp : ∑ i, q i ≤ Φp) (hB : D0 φ q wbar ≤ B) (hy0 : ∀ i, |y0 i| ≤ B)
    (hw' : |w'| ≤ wbar) :
    let yn : I → ℝ := fun i => Nat.rec (y0 i) (fun _ prev => r i * prev + (1 - r i) * B) n
    let x' : ℝ := stepX κ φ d q e B yn w'
    let ρ : ℝ := 2 * B * Φp * rbar ^ n
    2 * wbar + ρ ≤ (B - x') / κ →
    Dbar φ d q e wbar ≤ B ∧
    ∀ {r' : ℕ → I → ℝ} {w : ℕ → ℝ} {S : ℝ × (I → ℝ)},
      (∀ t i, 0 ≤ r' t i ∧ r' t i < 1) → (∀ t, |w t| ≤ wbar) →
      |S.1| ≤ B → (∀ i, |S.2 i| ≤ B) →
      ∀ t, |(path κ φ d q e r' w S t).1| ≤ B ∧ ∀ i, |(path κ φ d q e r' w S t).2 i| ≤ B := by
  intro yn x' ρ hobs
  have hB_pos : 0 < B := (D0_pos hwbar h.hlt).trans_le hB
  let Q : ℝ := ∑ i, q i * soft (e i) (yn i) - ∑ j, φ j * soft (d j) B
  have hx'_eq : x' = B + κ * Q + κ * w' := by
    simp only [x', stepX, Q]
    ring
  have hy_err : ∀ i, |yn i - B| ≤ 2 * B * rbar ^ n := fun i =>
    hold_avg_err_le (hr0 i) (hrr i) hr1 (hy0 i) n
  have herr : |Q + R φ d q e B| ≤ ρ :=
    test_abs_err hB_pos.le hrbar0 hd he (fun i => (h.hq i).le) hΦp hy_err
  have hR : wbar ≤ R φ d q e B := test_ii_certify h.hκ hx'_eq hw' herr hobs
  refine ⟨Dbar_le hB hR, ?_⟩
  intro r' w S hr' hw hS1 hS2 t
  exact box_forever h hd he hB_pos.le hR hr' hw hS1 hS2 t

end prop_test

end V77BridgeWakeFull
