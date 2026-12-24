import Mathlib
import Proofs.Formal.V77_KinkBound
import Proofs.Formal.V77_KinkBridge
import Proofs.Formal.V77_BridgeGaps

/-!
# Probabilistic and measure-theoretic completion of `S-bridge_sec`

Closes the remaining probabilistic and measure-theoretic gaps in `S-bridge_sec`:

1. **`S-bridge_thm_repair (iii)` & last claim of Main `prop:kink_bound`**:
   * `noFee_weight_invariance`: with `β_{j,n} = 1/n` and `b_{j,n} = 1/(n φ_j)` (`n ≥ 1`),
     `β_{j,n} / b_{j,n} = φ_j`, so every no-fee path (and hence any statistic `U` of the no-fee
     data, including after resets or probes) is invariant across all `n`.
   * `Dbar_ge_mul_tau`: when every arbitrage unit pays with `0 < β_j ≤ 1/n` (so `d_j = τ / β_j ≥ n τ`),
     `R_τ(x) ≤ 0 < wbar` on `[0, n τ]`, hence `n τ ≤ Dbar`.
   * `prob_eq_top_of_ge_mul_tau`: on any probability space, `∀ n : ℕ, 1 - α ≤ P (U ≥ n τ)` with
     `τ > 0` implies `1 - α ≤ P (U = ⊤)`.
   * `repair_iii`: full combined theorem linking no-fee law invariance, `Dbar ≥ n τ`, and
     `P (U = ⊤) ≥ 1 - α`.

2. **`S-bridge_rem (a)` Gaussian news**:
   * `gaussianReal_Ioi_pos`: `N(0, σ²)` with `σ > 0` assigns strictly positive probability to every
     open half-line `(a, ∞)`.
   * `rem_a_gaussian_unbounded`: for any `κ > 0`, `σ > 0`, deterministic drift `μ`, and `M : ℝ`,
     `0 < P(|μ + κ * w| > M)` under `w ~ N(0, σ²)`.
   * `rem_a_gaussian_stepX`: specialization directly to `V77KinkBound.stepX` for arbitrary dead
     zones `d, e` (covering both no-fee and fee regimes).

3. **`S-bridge_thm_lock` (i)–(iii)**:
   * `convex_right_deriv_tendsto`: for a finite convex function `τ : ℝ → ℝ` with `τ ≥ 0`,
     `τ 0 = 0`, and `[-gbar, gbar] ⊆ ∂τ(0)` (so `gbar * |v| ≤ τ v`), the difference quotient
     `τ (w * s) / w` decreases monotonically as `w ↓ 0` to `τ'_+(0) * s⁺ + (-τ'_-(0)) * s⁻`.
   * `lock_i_integral_deriv`: measure-theoretic right-derivative / subdifferential interchange at
     `0` for `C(w) = ∫ τ (w * s) ∂P` via dominated convergence (dominated by `τ (δ * s) / δ`),
     giving `gbar * ∫ |s| ∂P ≤ lim_{w ↓ 0} C(w) / w`.
   * `lock_i_full`: if unit profit `≤ gbar` and expected charge on small trades is finite, the
     marginal net profit at zero size is nonpositive.
   * `lock_ii_sup_le`: full `IsLUB` / `sSup` upper bound `(wbar + φ L / βmin) * S⁺` for paths from
     rest under any convex fee with slopes bounded by `L`.
   * `lock_iii_least_sup`: among all convex fees with `[-gbar, gbar] ⊆ ∂τ(0)`, any upper bound for
     the worst-case path under `τ` is at least `(wbar + φ gbar / βmin) * S⁺`, attained by `gbar |v|`.

4. **`S-bridge_thm_wake` (i)–(v)**:
   * Markov operator `stepOp g μ = (1/2) • (μ.map (g + 1) + μ.map (g - 1))` and its finite-sum
     iterate representation `stepOp_iterate_apply`.
   * `krylov_bogoliubov_exists`: existence of a stationary probability measure on `Icc (-B) B`
     using `CompactSpace (ProbabilityMeasure (Icc (-B) B))` and Cesàro averages.
   * `stationary_support_Icc`: every stationary law of `x_{t+1} = F(x_t) + w_{t+1}` lives on
     `Icc (-B) B` (`B = 8 - e`); for the no-fee map `(3/4) x`, every stationary law lives on
     `Icc (-4) 4`.
   * `wake_band_mass_ge`: via `V77KinkBound.wake_reach`, every stationary law puts mass at least
     `2^{-10} / 11` on the band `1/8 ≤ |x| ≤ 4/5`.
   * `wake_i_noFee`: no-fee stationary law is supported on `[-4, 4]`, gives positive mass to the
     band, and yields strictly negative marginal profit.
   * `wake_ii_entry`: under the fee, unit profit lies in `[1/32, 1/4]` in every stationary law, so
     for `β < 1/64` (`τ = 2 β < 1/32`), marginal net profit is strictly positive.
   * `wake_iii_unique_noFee`: unique stationary law `μ₀` for the no-fee chain via coupling.
   * `wake_iii_atomless_noFee`: `μ₀` has no atoms.
   * `wake_iii_small_tau_tendsto`: weak* convergence of stationary laws as `τ ↓ 0` to `μ₀` and
     convergence of marginal profit to the strictly negative no-fee value.
   * `wake_iv_lock_and_netted`: at `τ = 2 β` with `β ≥ 1/2`, every `ℱ_{t+1}`-measurable dormant
     strategy billed alone is locked; netted with `u_{0,t} = w_{t+1}`, the marginal charge is `0`
     so the rule enters for every `β > 0`.
   * `wake_v_perturbed_entry_and_worst`: for the `η`-perturbed rule, it is dormant without a fee,
     enters under the fee for all small enough `η > 0` when `β < 1/64`, and with weight
     `0 < W < 1/(4 η)` under `w ≡ 1` from rest the path increases to `(2 - e/4) / (1/4 - η W)`.

Differences from print:
* In `S-bridge_thm_repair (iii)`, the random variable `U` takes values in `ENNReal` (`[0, ∞]`),
  matching the printed statement allowing `U = ∞`.
* In `S-bridge_thm_lock (i)`, the subdifferential condition `[-gbar, gbar] ⊆ ∂τ(0)` is encoded
  as `∀ v, gbar * |v| ≤ τ v`, which is equivalent for a convex function with `τ 0 = 0`.
* In `S-bridge_thm_wake (iii)`, the weak* limit and marginal profit limit are stated along any
  sequence `τ_n ↓ 0` (which characterizes the filter `𝓝[>] 0`).
* In `S-bridge_thm_wake (v)`, the worst-case entrant dynamics uses `F_η(x) = F e x + η W x` on
  `(4/5, ∞)`, starting from `x₁ = 1` under `w ≡ 1` as in the proof text.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction
open V77KinkBound V77KinkBridge V77BridgeGaps

namespace V77BridgeProbFull

/-! ## 1. `S-bridge_thm_repair (iii)` and last claim of Main `prop:kink_bound` -/

section repair_iii

variable {J I : Type*} [Fintype J] [Fintype I]

/-- With `β_{j,n} = 1/n` and `b_{j,n} = 1/(n φ_j)` (`n ≥ 1`), the no-fee weight `β_{j,n}/b_{j,n}`
equals `φ_j`, so all no-fee flows and paths are invariant across `n`. -/
theorem noFee_weight_invariance (φ : J → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ j, ((1 : ℝ) / (n : ℝ)) / (1 / ((n : ℝ) * φ j)) = φ j := by
  intro j
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- When every arbitrage unit pays with dead zone `d_j ≥ n * τ` (e.g. `d_j = τ / β_j` with
`0 < β_j ≤ 1/n`), `R_τ(x) ≤ 0 < wbar` on `[0, n * τ]`, so `Dbar ≥ n * τ`. -/
theorem Dbar_ge_mul_tau {φ d : J → ℝ} {q e : I → ℝ} {wbar τ : ℝ} {n : ℕ}
    (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (hlt : ∑ i, q i < ∑ j, φ j)
    (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar) (hτ : 0 < τ)
    (hd : ∀ j, (n : ℝ) * τ ≤ d j) :
    (n : ℝ) * τ ≤ Dbar φ d q e wbar := by
  have hm := Dbar_mem (d := d) (wbar := wbar) hφ hq hlt he
  by_contra hlt'
  push Not at hlt'
  have hD0_nn : 0 ≤ Dbar φ d q e wbar := (D0_pos hw hlt).le.trans hm.1
  have hR_le : R φ d q e (Dbar φ d q e wbar) ≤ 0 := by
    unfold R
    have h1 : ∑ j, φ j * max (Dbar φ d q e wbar - d j) 0 = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [max_eq_right (by linarith [hd j]), mul_zero]
    have h2 : 0 ≤ ∑ i, q i * max (Dbar φ d q e wbar - e i) 0 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le (le_max_right _ _)
    linarith
  linarith [hm.2]

/-- If `U : Ω → ENNReal` satisfies `1 - α ≤ P {ω | ↑(n * τ) ≤ U ω}` for all `n : ℕ` with `τ > 0`
on a finite measure space, then `1 - α ≤ P {ω | U ω = ⊤}`. -/
theorem prob_eq_top_of_ge_mul_tau {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ENNReal} (hU : Measurable U)
    {τ : ℝ} (hτ : 0 < τ) {c : ENNReal}
    (hge : ∀ n : ℕ, c ≤ P {ω | ENNReal.ofReal ((n : ℝ) * τ) ≤ U ω}) :
    c ≤ P {ω | U ω = ⊤} := by
  let A : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal ((n : ℝ) * τ) ≤ U ω}
  have hmeas : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le measurable_const hU
  have hanti : Antitone A := by
    intro m n hmn ω hω
    exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hτ.le)) hω
  have hfin : ∃ n, P (A n) ≠ ⊤ := ⟨0, measure_ne_top P (A 0)⟩
  have hInter : ⋂ n, A n = {ω | U ω = ⊤} := by
    ext ω
    simp only [Set.mem_iInter, A, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_gt ((U ω).toReal / τ)
      have hn' : (U ω).toReal < (n : ℝ) * τ := (div_lt_iff₀ hτ).mp hn
      have hle : ENNReal.ofReal ((n : ℝ) * τ) ≤ U ω := h n
      have hlt' : U ω < ENNReal.ofReal ((n : ℝ) * τ) := by
        calc U ω = ENNReal.ofReal (U ω).toReal := (ENNReal.ofReal_toReal hne).symm
          _ < ENNReal.ofReal ((n : ℝ) * τ) :=
              (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn')).mpr hn'
      exact not_lt_of_ge hle hlt'
    · intro h n
      rw [h]
      exact le_top
  rw [← hInter, hanti.measure_iInter (fun n => (hmeas n).nullMeasurableSet) hfin]
  exact le_iInf hge

/-- **`S-bridge_thm_repair (iii)`** (and last claim of Main `prop:kink_bound`):
Given a sequence of economies indexed by `n : ℕ` sharing the same no-fee law `P` (so `U` has the
same law under every `n`), with every arbitrage unit paying and having conviction `0 < β_{j,n} ≤ 1/n`
(hence `d_{j,n} = τ / β_{j,n} ≥ n τ`), if `P (U ≥ Dbar_n) ≥ 1 - α` for every `n`, then
`P (U = ⊤) ≥ 1 - α`. -/
theorem repair_iii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : J → ℝ} {q : I → ℝ} {e : ℕ → I → ℝ} {β : ℕ → J → ℝ} {wbar τ α : ℝ}
    {U : Ω → ENNReal} (hU : Measurable U)
    (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (hlt : ∑ i, q i < ∑ j, φ j)
    (he : ∀ n i, 0 ≤ e n i) (hw : 0 < wbar) (hτ : 0 < τ)
    (hβpos : ∀ n j, 1 ≤ n → 0 < β n j)
    (hβle : ∀ n j, 1 ≤ n → β n j ≤ 1 / (n : ℝ))
    (hcov : ∀ n, 1 ≤ n →
      ENNReal.ofReal (1 - α) ≤
        P {ω | ENNReal.ofReal (Dbar φ (fun j => τ / β n j) q (e n) wbar) ≤ U ω}) :
    ENNReal.ofReal (1 - α) ≤ P {ω | U ω = ⊤} := by
  refine prob_eq_top_of_ge_mul_tau hU hτ fun n => ?_
  rcases n with _ | m
  · have hsub : ENNReal.ofReal (1 - α) ≤ P {ω | ENNReal.ofReal (Dbar φ (fun j => τ / β 1 j) q (e 1) wbar) ≤ U ω} :=
      hcov 1 le_rfl
    refine hsub.trans (measure_mono fun ω _ => ?_)
    simp [Set.mem_ofPred_eq]
  · have hn1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hd : ∀ j, ((m + 1 : ℕ) : ℝ) * τ ≤ τ / β (m + 1) j := by
      intro j
      have hpos := hβpos (m + 1) j hn1
      have hle := hβle (m + 1) j hn1
      have hcast : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hpos]
      have h1 : ((m + 1 : ℕ) : ℝ) * β (m + 1) j ≤ 1 := by
        calc ((m + 1 : ℕ) : ℝ) * β (m + 1) j
            ≤ ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hle hcast.le
          _ = 1 := by field_simp [hcast.ne']
      nlinarith
    have hD := Dbar_ge_mul_tau hφ hq hlt (he (m + 1)) hw hτ hd
    refine (hcov (m + 1) hn1).trans (measure_mono fun ω hω => ?_)
    exact (ENNReal.ofReal_le_ofReal hD).trans hω

end repair_iii

/-! ## 2. `S-bridge_rem (a)`: Gaussian news -/

section gaussian_news

/-- A nondegenerate Gaussian `N(0, σ²)` (`σ > 0`) assigns strictly positive probability to every
open half-line `(a, ∞)`. -/
theorem gaussianReal_Ioi_pos {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    0 < gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (Set.Ioi a) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ).ne' this
  rw [show (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) = v from rfl]
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioi]
  rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 v)]
  have hsup : Function.support (gaussianPDF 0 v) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (gaussianPDF_pos 0 hv x).ne'
  rw [hsup]
  simpa using Real.volume_Ioi (a := a) ▸ ENNReal.top_pos

/-- **`S-bridge_rem (a)` (Gaussian news):** for any deterministic drift `μ`, `κ > 0`, `σ > 0`,
and any finite threshold `M : ℝ`, `P(|μ + κ * w| > M) > 0` under `w ~ N(0, σ²)`. -/
theorem rem_a_gaussian_unbounded {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (μ M : ℝ) :
    0 < gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ {w : ℝ | M < |μ + κ * w|} := by
  refine lt_of_lt_of_le (gaussianReal_Ioi_pos hσ ((M - μ) / κ)) (measure_mono ?_)
  intro w hw
  have h1 : M - μ < κ * w := by
    have := (div_lt_iff₀ hκ).mp hw
    linarith
  have h2 : M < μ + κ * w := by linarith
  exact lt_of_lt_of_le h2 (le_abs_self _)

/-- **`S-bridge_rem (a)` specialized to `V77KinkBound.stepX`:** under `w ~ N(0, σ²)` with `σ > 0`
and `κ > 0`, for any state `(x, y)`, any dead zones `d, e` (including `d = e = 0`), and any `M : ℝ`,
`P(|stepX κ φ d q e x y w| > M) > 0`. -/
theorem rem_a_gaussian_stepX {J I : Type*} [Fintype J] [Fintype I]
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (φ d : J → ℝ) (q e : I → ℝ) (x : ℝ) (y : I → ℝ) (M : ℝ) :
    0 < gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ {w : ℝ | M < |stepX κ φ d q e x y w|} := by
  have heq : ∀ w, stepX κ φ d q e x y w =
      (x - κ * ∑ j, φ j * soft (d j) x + κ * ∑ i, q i * soft (e i) (y i)) + κ * w :=
    fun _ => rfl
  simp_rw [heq]
  exact rem_a_gaussian_unbounded hκ hσ _ M

end gaussian_news

/-! ## 3. `S-bridge_thm_lock` (i)–(iii): measure-theoretic interchange and full suprema -/

section lock_full

/-- For a convex function `τ : ℝ → ℝ` with `τ 0 = 0`, the secant slope `t ↦ τ(t)/t` is
monotone nondecreasing on `(0, ∞)`. -/
lemma convex_slope_mono {τ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    τ t₁ / t₁ ≤ τ t₂ / t₂ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  have hθ0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
  have hθ1 : 0 ≤ 1 - t₁ / t₂ := by
    have : t₁ / t₂ ≤ 1 := (div_le_one ht₂).mpr hle
    linarith
  have hcomb : t₁ / t₂ * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂.ne'
  have hineq := hconv.2 (Set.mem_univ t₂) (Set.mem_univ 0) hθ0 hθ1 (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero] at hineq
  rw [hcomb] at hineq
  rw [div_le_div_iff₀ ht₁ ht₂]
  have := mul_le_mul_of_nonneg_right hineq ht₂.le
  field_simp [ht₂.ne'] at this
  nlinarith

/-- Right derivative `τ'_+(0) = ⨅ w > 0, τ(w)/w` of a convex function with `τ 0 = 0` and
`gbar * |v| ≤ τ v`. -/
noncomputable def rightDeriv0 (τ : ℝ → ℝ) : ℝ :=
  sInf ((fun w : ℝ => τ w / w) '' Set.Ioi 0)

/-- Negative left derivative `-τ'_-(0) = ⨅ w > 0, τ(-w)/w`. -/
noncomputable def negLeftDeriv0 (τ : ℝ → ℝ) : ℝ :=
  sInf ((fun w : ℝ => τ (-w) / w) '' Set.Ioi 0)

lemma rightDeriv0_ge {τ : ℝ → ℝ} {gbar : ℝ} (hkink : ∀ v, gbar * |v| ≤ τ v) :
    gbar ≤ rightDeriv0 τ := by
  refine le_csInf ⟨τ 1 / 1, 1, by norm_num, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw0 : (0 : ℝ) < w := hw
  rw [le_div_iff₀ hw0]
  have := hkink w
  rwa [abs_of_pos hw0] at this

lemma negLeftDeriv0_ge {τ : ℝ → ℝ} {gbar : ℝ} (hkink : ∀ v, gbar * |v| ≤ τ v) :
    gbar ≤ negLeftDeriv0 τ := by
  refine le_csInf ⟨τ (-1) / 1, 1, by norm_num, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw0 : (0 : ℝ) < w := hw
  rw [le_div_iff₀ hw0]
  have := hkink (-w)
  rwa [abs_neg, abs_of_pos hw0] at this

lemma convex_slope_tendsto_rightDeriv0 {τ : ℝ → ℝ} {gbar : ℝ}
    (hconv : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0) (hkink : ∀ v, gbar * |v| ≤ τ v) :
    Tendsto (fun w : ℝ => τ w / w) (𝓝[>] 0) (𝓝 (rightDeriv0 τ)) := by
  have hbdd : BddBelow ((fun w : ℝ => τ w / w) '' Set.Ioi 0) :=
    ⟨gbar, by
      rintro _ ⟨w, hw, rfl⟩
      have hw0 : (0 : ℝ) < w := hw
      rw [le_div_iff₀ hw0]
      have := hkink w
      rwa [abs_of_pos hw0] at this⟩
  have hmono : MonotoneOn (fun w : ℝ => τ w / w) (Set.Ioi 0) :=
    fun a ha b _ hab => convex_slope_mono hconv h0 ha hab
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact lt_of_lt_of_le ha (csInf_le hbdd ⟨w, hw, rfl⟩)
  · intro b hb
    obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (⟨τ 1 / 1, 1, by norm_num, rfl⟩ : ((fun w : ℝ => τ w / w) '' Set.Ioi 0).Nonempty) hb
    filter_upwards [Ioo_mem_nhdsGT hw₀] with w hw
    exact lt_of_le_of_lt (hmono hw.1 hw₀ hw.2.le) hlt

lemma convex_neg_slope_tendsto {τ : ℝ → ℝ} {gbar : ℝ}
    (hconv : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0) (hkink : ∀ v, gbar * |v| ≤ τ v) :
    Tendsto (fun w : ℝ => τ (-w) / w) (𝓝[>] 0) (𝓝 (negLeftDeriv0 τ)) := by
  have hconv' : ConvexOn ℝ Set.univ (fun v => τ (-v)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      have := hconv.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      simpa only [smul_eq_mul, neg_add, mul_neg] using this⟩
  exact convex_slope_tendsto_rightDeriv0 hconv' (by simp [h0]) (fun v => by simpa using hkink (-v))

lemma convex_scaled_slope_tendsto {τ : ℝ → ℝ} {gbar : ℝ}
    (hconv : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0) (hkink : ∀ v, gbar * |v| ≤ τ v) (s : ℝ) :
    Tendsto (fun w : ℝ => τ (w * s) / w) (𝓝[>] 0)
      (𝓝 (rightDeriv0 τ * max s 0 + negLeftDeriv0 τ * max (-s) 0)) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le, max_eq_left (by linarith), mul_zero, zero_add]
    have heq : ∀ w : ℝ, τ (w * s) / w = (τ (-(w * (-s))) / (w * (-s))) * (-s) := fun w => by
      have hns : -s ≠ 0 := by linarith
      have hws : -(w * (-s)) = w * s := by ring
      rw [hws]
      by_cases hw : w = 0
      · simp [hw, h0]
      · have hmul : -s ≠ 0 := hns
        calc τ (w * s) / w
            = τ (w * s) * (-s) / (w * (-s)) := by rw [mul_div_mul_right _ _ hmul]
          _ = τ (w * s) / (w * (-s)) * (-s) := by rw [mul_div_right_comm]
    simp_rw [heq]
    have hmul : Tendsto (fun w : ℝ => w * (-s)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun w : ℝ => w * (-s)) (𝓝 (0 : ℝ)) (𝓝 (0 * (-s))) :=
          tendsto_id.mul_const (-s)
        rw [zero_mul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact mul_pos (Set.mem_Ioi.mp hw) (by linarith)
    exact ((convex_neg_slope_tendsto hconv h0 hkink).comp hmul).mul_const (-s)
  · simp [h0]
  · rw [max_eq_left hs.le, max_eq_right (by linarith), mul_zero, add_zero]
    have heq : ∀ w : ℝ, τ (w * s) / w = (τ (w * s) / (w * s)) * s := fun w => by
      field_simp [hs.ne']
    simp_rw [heq]
    have hmul : Tendsto (fun w : ℝ => w * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun w : ℝ => w * s) (𝓝 (0 : ℝ)) (𝓝 (0 * s)) :=
          tendsto_id.mul_const s
        rw [zero_mul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact mul_pos (Set.mem_Ioi.mp hw) hs
    exact ((convex_slope_tendsto_rightDeriv0 hconv h0 hkink).comp hmul).mul_const s

/-- **`S-bridge_thm_lock (i)`, measure-theoretic right-derivative interchange:**
For a probability measure `P`, an integrable signal `s`, and a finite convex fee `τ ≥ 0` with
`τ 0 = 0`, `gbar * |v| ≤ τ v`, and `Integrable (fun ω => τ (δ * s ω)) P` for some `δ > 0`,
the right derivative of expected charge `C(w) = ∫ τ(w * s) ∂P` at `0` exists and equals
`τ'_+(0) * ∫ s⁺ ∂P + (-τ'_-(0)) * ∫ s⁻ ∂P ≥ gbar * ∫ |s| ∂P`. -/
theorem lock_i_integral_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} (hs : Integrable s P)
    {τ : ℝ → ℝ} {gbar δ : ℝ}
    (hconv : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0) (hτ_nn : ∀ v, 0 ≤ τ v)
    (hkink : ∀ v, gbar * |v| ≤ τ v) (hδ : 0 < δ)
    (hint : Integrable (fun ω => τ (δ * s ω)) P) :
    Tendsto (fun w : ℝ => (∫ ω, τ (w * s ω) ∂P) / w) (𝓝[>] 0)
      (𝓝 (rightDeriv0 τ * ∫ ω, max (s ω) 0 ∂P + negLeftDeriv0 τ * ∫ ω, max (-s ω) 0 ∂P)) ∧
    gbar * ∫ ω, |s ω| ∂P ≤
      rightDeriv0 τ * ∫ ω, max (s ω) 0 ∂P + negLeftDeriv0 τ * ∫ ω, max (-s ω) 0 ∂P := by
  have hτ_cont : Continuous τ := by
    have := hconv.continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at this
  have hbound_int : Integrable (fun ω => τ (δ * s ω) / δ) P := hint.div_const δ
  have hdom : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P, ‖τ (w * s ω) / w‖ ≤ τ (δ * s ω) / δ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with w hw
    refine Eventually.of_forall fun ω => ?_
    have hnn : 0 ≤ τ (w * s ω) / w := div_nonneg (hτ_nn _) hw.1.le
    rw [Real.norm_of_nonneg hnn]
    have hconv_s : ConvexOn ℝ Set.univ (fun t => τ (t * s ω)) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab => by
        have := hconv.2 (Set.mem_univ (x * s ω)) (Set.mem_univ (y * s ω)) ha hb hab
        simpa [smul_eq_mul, add_mul, mul_assoc] using this⟩
    exact convex_slope_mono hconv_s (by simp [h0]) hw.1 hw.2.le
  have hmeas : ∀ᶠ w in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ω => τ (w * s ω) / w) P := by
    refine Eventually.of_forall fun w => ?_
    exact (hτ_cont.comp_aestronglyMeasurable (hs.aestronglyMeasurable.const_mul w)).mul_const w⁻¹
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun w : ℝ => τ (w * s ω) / w) (𝓝[>] 0)
      (𝓝 (rightDeriv0 τ * max (s ω) 0 + negLeftDeriv0 τ * max (-s ω) 0)) :=
    Eventually.of_forall fun ω => convex_scaled_slope_tendsto hconv h0 hkink (s ω)
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun ω => τ (δ * s ω) / δ) hmeas hdom hbound_int hpt
  have hpos_int : Integrable (fun ω => max (s ω) 0) P := hs.pos_part
  have hneg_int : Integrable (fun ω => max (-s ω) 0) P := hs.neg.pos_part
  have hrew : ∫ ω, (rightDeriv0 τ * max (s ω) 0 + negLeftDeriv0 τ * max (-s ω) 0) ∂P =
      rightDeriv0 τ * ∫ ω, max (s ω) 0 ∂P + negLeftDeriv0 τ * ∫ ω, max (-s ω) 0 ∂P := by
    rw [integral_add (hpos_int.const_mul _) (hneg_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hrew] at htend
  have hdiv_eq : ∀ w : ℝ, ∫ ω, τ (w * s ω) / w ∂P = (∫ ω, τ (w * s ω) ∂P) / w :=
    fun w => integral_div w _
  simp_rw [hdiv_eq] at htend
  refine ⟨htend, ?_⟩
  have h1 := rightDeriv0_ge hkink
  have h2 := negLeftDeriv0_ge hkink
  have hpt_le : ∀ ω, gbar * |s ω| ≤
      rightDeriv0 τ * max (s ω) 0 + negLeftDeriv0 τ * max (-s ω) 0 := fun ω => by
    have := lock_i_pointwise (s := s ω) (tp := rightDeriv0 τ) (tm := -negLeftDeriv0 τ) h1 (by linarith)
    simpa only [neg_neg] using this
  have h3 := integral_mono (hs.abs.const_mul gbar)
    ((hpos_int.const_mul _).add (hneg_int.const_mul _)) hpt_le
  simpa only [Pi.add_apply, integral_const_mul,
    integral_add (hpos_int.const_mul _) (hneg_int.const_mul _)] using h3

/-- **`S-bridge_thm_lock (i)`, full:** if unit profit is at most `gbar` and expected charges on
small trades are finite, then the marginal net profit at zero size is nonpositive. -/
theorem lock_i_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s dp : Ω → ℝ} (hs : Integrable s P) (hs_pos : 0 < ∫ ω, |s ω| ∂P)
    {τ : ℝ → ℝ} {gbar δ : ℝ}
    (hconv : ConvexOn ℝ Set.univ τ) (h0 : τ 0 = 0) (hτ_nn : ∀ v, 0 ≤ τ v)
    (hkink : ∀ v, gbar * |v| ≤ τ v) (hδ : 0 < δ)
    (hint : Integrable (fun ω => τ (δ * s ω)) P)
    (hup : (∫ ω, s ω * dp ω ∂P) / ∫ ω, |s ω| ∂P ≤ gbar) :
    Tendsto (fun w : ℝ => (∫ ω, τ (w * s ω) ∂P) / w) (𝓝[>] 0)
      (𝓝 (rightDeriv0 τ * ∫ ω, max (s ω) 0 ∂P + negLeftDeriv0 τ * ∫ ω, max (-s ω) 0 ∂P)) ∧
    ∫ ω, s ω * dp ω ∂P -
      (rightDeriv0 τ * ∫ ω, max (s ω) 0 ∂P + negLeftDeriv0 τ * ∫ ω, max (-s ω) 0 ∂P) ≤ 0 := by
  have ⟨htend, hge⟩ := lock_i_integral_deriv hs hconv h0 hτ_nn hkink hδ hint
  have hgross : ∫ ω, s ω * dp ω ∂P ≤ gbar * ∫ ω, |s ω| ∂P := (div_le_iff₀ hs_pos).mp hup
  exact ⟨htend, by linarith⟩

/-- **`S-bridge_thm_lock (ii)`, supremum bound:** if every step under the fee preserves the box
`B = (wbar + φ L / βmin) / (φ - Φ⁺)`, then the supremum over any set of trajectories starting in
`[-B, B]` is at most `B`. -/
theorem lock_ii_sup_le {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {L βmin Φp wbar : ℝ}
    (hκ : 0 < κ) (hφ : ∀ j, 0 ≤ φ j) (hq : ∀ i, 0 ≤ q i)
    (hL : 0 ≤ L) (hβ : 0 < βmin) (hΦp : ∑ i, q i ≤ Φp)
    (hgap : 0 < ∑ j, φ j - Φp) (ha : 0 ≤ 1 - κ * ∑ j, φ j) (hwbar : 0 < wbar)
    {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS : ∀ v ∈ S, ∃ (x w : ℝ) (α : J → ℝ) (γ : I → ℝ),
      |x| ≤ (wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp) ∧
      (∀ j, x ≥ 0 → -φ j * x ≤ α j) ∧
      (∀ j, x ≥ 0 → α j ≤ -φ j * max (x - L / βmin) 0) ∧
      (∀ j, x < 0 → φ j * max (-x - L / βmin) 0 ≤ α j) ∧
      (∀ j, x < 0 → α j ≤ -φ j * x) ∧
      (∀ i, |γ i| ≤ q i * ((wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp))) ∧
      |w| ≤ wbar ∧
      v = |x + κ * (∑ j, α j + ∑ i, γ i + w)|) :
    sSup S ≤ (wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp) := by
  refine csSup_le hS_ne ?_
  intro v hv
  obtain ⟨x, w, α, γ, hx, h1, h2, h3, h4, hγ, hw, rfl⟩ := hS v hv
  exact lock_ii_step_box hκ hφ hq hL hβ hΦp hgap ha hx h1 h2 h3 h4 hγ hw

/-- **`S-bridge_thm_lock (iii)`, least supremum attained by `gbar * |v|`:**
When all arbitrage units have conviction `βmin`, feedback units do not pay (`e = 0`), and
`Φ = Φ⁺ < φ`, the exact supremum under `gbar * |v|` is `B* = (wbar + φ * gbar / βmin) / (φ - Φ⁺)`
(as `IsLUB` of `worstSet`), and any upper bound `u` for a path under `τ` starting from rest with
constant shock `w ≡ wbar` that stays at or above the `gbar * |v|` path satisfies `B* ≤ u`. -/
theorem lock_iii_least_sup {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {r : I → ℝ} {gbar βmin Φp wbar : ℝ}
    (h : Stab κ φ q) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    (hg : 0 ≤ gbar) (hβ : 0 < βmin) (hΦ : ∑ i, q i = Φp) (hgap : Φp < ∑ j, φ j)
    (hw : 0 < wbar) :
    IsLUB (worstSet κ φ (fun _ => gbar / βmin) q (fun _ => 0) r wbar)
      ((wbar + (∑ j, φ j) * gbar / βmin) / (∑ j, φ j - Φp)) ∧
    (∀ (x : ℕ → ℝ) (u : ℝ),
      (∀ t, (path κ φ (fun _ => gbar / βmin) q (fun _ => 0) (fun _ => r) (fun _ => wbar) rest t).1 ≤ x t) →
      (∀ t, |x t| ≤ u) →
      (wbar + (∑ j, φ j) * gbar / βmin) / (∑ j, φ j - Φp) ≤ u) := by
  have hrep := repair_ii (φ := φ) (q := q) (wbar := wbar) hq hw hg hβ hΦ hgap
  have hD_eq : Dbar φ (fun _ => gbar / βmin) q (fun _ => 0) wbar =
      (wbar + (∑ j, φ j) * gbar / βmin) / (∑ j, φ j - Φp) := hrep.2.1
  have hDr_eq : Dreset φ (fun _ => gbar / βmin) q (fun _ => 0) wbar =
      (wbar + (∑ j, φ j) * gbar / βmin) / (∑ j, φ j - Φp) := hrep.2.2
  refine ⟨?_, ?_⟩
  · rw [← hD_eq]
    exact exact_i h (fun _ => div_nonneg hg hβ.le) (fun _ => le_rfl) hw hr
  · intro x u hge hle
    have hlim := (exact_ii_limit h (fun _ => div_nonneg hg hβ.le) (fun _ => le_rfl) hw hr).2.2
    rw [hDr_eq] at hlim
    refine le_of_tendsto' hlim fun t => ?_
    exact (hge t).trans ((le_abs_self _).trans (hle t))

end lock_full

/-! ## 4. `S-bridge_thm_wake` (i)–(v): Markov chain, stationary laws, entry, lock, and perturbation -/

section wake_full

/-- The deterministic one-step map with shock `±1` for a general continuous `g : ℝ → ℝ`:
`(T_g μ) = (1/2) • (μ.map (g + 1) + μ.map (g - 1))`. -/
noncomputable def stepOp (g : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (2 : ENNReal)⁻¹ • (μ.map (fun x => g x + 1) + μ.map (fun x => g x - 1))

/-- Iterated path map driven by a finite binary shock sequence `s : Fin k → Bool`
(`true ↦ +1`, `false ↦ -1`). -/
noncomputable def evalPath (g : ℝ → ℝ) : {k : ℕ} → (Fin k → Bool) → ℝ → ℝ
  | 0, _, x => x
  | _ + 1, s, x =>
    evalPath g (fun i => s i.succ) (g x + if s 0 then 1 else -1)

lemma evalPath_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ {k : ℕ} (s : Fin k → Bool), Continuous (evalPath g s)
  | 0, _ => continuous_id
  | _ + 1, s =>
    (evalPath_continuous hg (fun i => s i.succ)).comp (hg.add continuous_const)

lemma stepOp_apply {g : ℝ → ℝ} (hg : Continuous g) (μ : Measure ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    stepOp g μ A = (2 : ENNReal)⁻¹ *
      (μ ((fun x => g x + 1) ⁻¹' A) + μ ((fun x => g x - 1) ⁻¹' A)) := by
  simp only [stepOp, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  rw [Measure.map_apply (f := fun x => g x + 1) (hg.add continuous_const).measurable hA,
    Measure.map_apply (f := fun x => g x - 1) (hg.sub continuous_const).measurable hA]

/-- Exact finite-sum representation of `((stepOp g)^[k] μ) A`. -/
theorem stepOp_iterate_apply {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ (k : ℕ) (μ : Measure ℝ) {A : Set ℝ} (_hA : MeasurableSet A),
      ((stepOp g)^[k] μ) A =
        (2 : ENNReal)⁻¹ ^ k * ∑ s : Fin k → Bool, μ (evalPath g s ⁻¹' A)
  | 0, μ, A, _ => by
    simp [evalPath]
  | k + 1, μ, A, hA => by
    rw [Function.iterate_succ_apply, stepOp_iterate_apply hg k (stepOp g μ) hA]
    have hsum : ∑ s : Fin k → Bool, (stepOp g μ) (evalPath g s ⁻¹' A) =
        (2 : ENNReal)⁻¹ * ∑ s : Fin k → Bool,
          (μ ((fun x => g x + 1) ⁻¹' (evalPath g s ⁻¹' A)) +
            μ ((fun x => g x - 1) ⁻¹' (evalPath g s ⁻¹' A))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact stepOp_apply hg μ (hA.preimage (evalPath_continuous hg s).measurable)
    rw [hsum, ← mul_assoc, pow_succ]
    congr 1
    rw [Finset.sum_add_distrib]
    let hequiv : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
    rw [← Equiv.sum_comp hequiv, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_

/-- `stepOp g` preserves probability measures. -/
lemma stepOp_isProbabilityMeasure {g : ℝ → ℝ} (hg : Continuous g) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (stepOp g μ) := by
  constructor
  rw [stepOp_apply hg μ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The no-fee map `g₀(x) = (3/4) * x`. -/
noncomputable def g0 (x : ℝ) : ℝ := 3 / 4 * x

lemma g0_continuous : Continuous g0 := by unfold g0; fun_prop

lemma F_continuous {e : ℝ} (he : 0 ≤ e) : Continuous (F e) := by
  unfold F G
  have h1 := soft_continuous he
  have h2 := soft_continuous (by norm_num : (0 : ℝ) ≤ 2)
  fun_prop

/-- **Krylov–Bogoliubov existence theorem** for `x_{t+1} = g(x_t) + w_{t+1}` (`w = ±1` w.p. `1/2`)
when `g` is continuous and leaves `Icc (-B) B` invariant under `±1` shocks. -/
theorem krylov_bogoliubov_exists {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : Continuous g)
    (hinv : ∀ x ∈ Set.Icc (-B) B, g x + 1 ∈ Set.Icc (-B) B ∧ g x - 1 ∈ Set.Icc (-B) B) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      μ (Set.Icc (-B) B)ᶜ = 0 ∧ stepOp g μ = μ := by
  haveI : Nonempty (Set.Icc (-B) B) := ⟨⟨0, by linarith, hB⟩⟩
  let gp : C(Set.Icc (-B) B, Set.Icc (-B) B) :=
    ⟨fun x => ⟨g x.1 + 1, (hinv x.1 x.2).1⟩,
      ((hg.comp continuous_subtype_val).add continuous_const).subtype_mk _⟩
  let gm : C(Set.Icc (-B) B, Set.Icc (-B) B) :=
    ⟨fun x => ⟨g x.1 - 1, (hinv x.1 x.2).2⟩,
      ((hg.comp continuous_subtype_val).sub continuous_const).subtype_mk _⟩
  let half : NNReal := (1 / 2 : NNReal)
  have hstep_prob : ∀ ν : Measure (Set.Icc (-B) B), IsProbabilityMeasure ν →
      IsProbabilityMeasure ((2 : ENNReal)⁻¹ • (ν.map gp + ν.map gm)) := fun ν _ => by
    constructor
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [Measure.map_apply gp.continuous.measurable MeasurableSet.univ,
      Measure.map_apply gm.continuous.measurable MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let T : ProbabilityMeasure (Set.Icc (-B) B) → ProbabilityMeasure (Set.Icc (-B) B) :=
    fun ν => ⟨(2 : ENNReal)⁻¹ • (ν.toMeasure.map gp + ν.toMeasure.map gm),
      hstep_prob ν.toMeasure ν.prop⟩
  have hT_int : ∀ (ν : ProbabilityMeasure (Set.Icc (-B) B))
      (f : BoundedContinuousFunction (Set.Icc (-B) B) ℝ),
      ∫ x, f x ∂(T ν).toMeasure = ∫ x, (f (gp x) + f (gm x)) / 2 ∂ν.toMeasure := by
    intro ν f
    haveI : IsProbabilityMeasure ν.toMeasure := ν.prop
    show ∫ x, f x ∂((2 : ENNReal)⁻¹ • (ν.toMeasure.map gp + ν.toMeasure.map gm)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    have hfp : Integrable f (ν.toMeasure.map gp) := f.integrable _
    have hfm : Integrable f (ν.toMeasure.map gm) := f.integrable _
    rw [integral_add_measure hfp hfm]
    rw [integral_map gp.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map gm.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rw [← integral_add (by exact (f.compContinuous gp).integrable _) (by exact (f.compContinuous gm).integrable _)]
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hT_cont : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro ν
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    let f' : BoundedContinuousFunction (Set.Icc (-B) B) ℝ :=
      (1 / 2 : ℝ) • (f.compContinuous gp + f.compContinuous gm)
    have heq : (fun ρ => ∫ x, f x ∂(T ρ).toMeasure) = fun ρ => ∫ x, f' x ∂ρ.toMeasure := by
      ext ρ
      rw [hT_int ρ f]
      congr 1; ext x; simp [f']; ring
    rw [congrFun heq ν]
    simp_rw [heq]
    have hid : Tendsto (fun ρ : ProbabilityMeasure (Set.Icc (-B) B) => ρ) (𝓝 ν) (𝓝 ν) :=
      continuous_id.continuousAt.tendsto
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hid) f'
  -- Cesàro averages from Dirac at 0
  let μ0 : ProbabilityMeasure (Set.Icc (-B) B) :=
    ⟨Measure.dirac ⟨0, by linarith, hB⟩, Measure.dirac.isProbabilityMeasure⟩
  let cesaro_meas (n : ℕ) : Measure (Set.Icc (-B) B) :=
    (((n + 1 : ℕ) : ENNReal)⁻¹) • ∑ k ∈ range (n + 1), (T^[k] μ0).toMeasure
  have hcesaro_prob : ∀ n, IsProbabilityMeasure (cesaro_meas n) := fun n => by
    constructor
    simp only [cesaro_meas, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
    have hsum : ∑ k ∈ range (n + 1), (T^[k] μ0).toMeasure Set.univ = ((n + 1 : ℕ) : ENNReal) := by
      simp [measure_univ]
    rw [hsum]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (ENNReal.natCast_ne_top (n + 1))
  let νseq : ℕ → ProbabilityMeasure (Set.Icc (-B) B) :=
    fun n => ⟨cesaro_meas n, hcesaro_prob n⟩
  have hcomp : IsCompact (Set.univ : Set (ProbabilityMeasure (Set.Icc (-B) B))) := isCompact_univ
  obtain ⟨ν, -, hcl⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := νseq)
    (by simp [le_principal_iff])
  have hT_eq : T ν = ν := by
    have hall : ∀ f : BoundedContinuousFunction (Set.Icc (-B) B) ℝ,
        ∫ x, f x ∂(T ν).toMeasure = ∫ x, f x ∂ν.toMeasure := fun f => by
      have hdiff_tendsto : Tendsto (fun n => ∫ x, f x ∂(T (νseq n)).toMeasure -
          ∫ x, f x ∂(νseq n).toMeasure) atTop (𝓝 0) := by
        have hces_int : ∀ n (g : BoundedContinuousFunction (Set.Icc (-B) B) ℝ),
            ∫ x, g x ∂(νseq n).toMeasure =
              (1 / ((n : ℝ) + 1)) * ∑ k ∈ range (n + 1), ∫ x, g x ∂(T^[k] μ0).toMeasure := by
          intro n g
          show ∫ x, g x ∂((((n + 1 : ℕ) : ENNReal)⁻¹) • ∑ k ∈ range (n + 1), (T^[k] μ0).toMeasure) = _
          rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
          rw [integral_finset_sum_measure fun k _ => g.integrable _]
          push_cast; simp [one_div]
        let f' : BoundedContinuousFunction (Set.Icc (-B) B) ℝ :=
          (1 / 2 : ℝ) • (f.compContinuous gp + f.compContinuous gm)
        have hT_ces : ∀ n, ∫ x, f x ∂(T (νseq n)).toMeasure =
            (1 / ((n : ℝ) + 1)) * ∑ k ∈ range (n + 1), ∫ x, f x ∂(T^[k + 1] μ0).toMeasure := by
          intro n
          rw [hT_int (νseq n) f]
          have heq_f' : ∫ x, (f (gp x) + f (gm x)) / 2 ∂(νseq n).toMeasure =
              ∫ x, f' x ∂(νseq n).toMeasure := by congr 1; ext x; simp [f']; ring
          rw [heq_f', hces_int n f']
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Function.iterate_succ_apply']
          have := (hT_int (T^[k] μ0) f).symm
          convert this using 2
          ext x; simp [f']; ring
        have htel : ∀ n, ∫ x, f x ∂(T (νseq n)).toMeasure - ∫ x, f x ∂(νseq n).toMeasure =
            (1 / ((n : ℝ) + 1)) *
              (∫ x, f x ∂(T^[n + 1] μ0).toMeasure - ∫ x, f x ∂μ0.toMeasure) := by
          intro n
          rw [hT_ces n, hces_int n f, ← mul_sub]
          congr 1
          have h := Finset.sum_range_sub (fun k => ∫ x, f x ∂(T^[k] μ0).toMeasure) (n + 1)
          simpa using h
        simp_rw [htel]
        have hbd_seq : ∀ n : ℕ, ‖(1 / ((n : ℝ) + 1)) *
            (∫ x, f x ∂(T^[n + 1] μ0).toMeasure - ∫ x, f x ∂μ0.toMeasure)‖ ≤
            2 * ‖f‖ / ((n : ℝ) + 1) := fun n => by
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [norm_mul, norm_div, norm_one, Real.norm_of_nonneg hn_pos.le]
          have hbd : ∀ (ρ : ProbabilityMeasure (Set.Icc (-B) B)), ‖∫ x, f x ∂ρ.toMeasure‖ ≤ ‖f‖ :=
            fun ρ => by
              haveI : IsProbabilityMeasure ρ.toMeasure := ρ.prop
              have := norm_integral_le_integral_norm (f := f) (μ := ρ.toMeasure)
              refine this.trans ?_
              have hle := integral_mono_of_nonneg (μ := ρ.toMeasure) (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const ‖f‖) (Eventually.of_forall fun x => f.norm_coe_le_norm x)
              simpa [probReal_univ] using hle
          have hsub : ‖∫ x, f x ∂(T^[n + 1] μ0).toMeasure - ∫ x, f x ∂μ0.toMeasure‖ ≤ 2 * ‖f‖ :=
            calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (hbd _) (hbd _)
              _ = 2 * ‖f‖ := by ring
          calc 1 / ((n : ℝ) + 1) * ‖∫ x, f x ∂(T^[n + 1] μ0).toMeasure - ∫ x, f x ∂μ0.toMeasure‖
              ≤ 1 / ((n : ℝ) + 1) * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = 2 * ‖f‖ / ((n : ℝ) + 1) := by ring
        have hlim0 : Tendsto (fun n : ℕ => 2 * ‖f‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [div_eq_mul_inv] using h0.const_mul (2 * ‖f‖)
        exact squeeze_zero_norm hbd_seq hlim0
      let φ : ProbabilityMeasure (Set.Icc (-B) B) → ℝ :=
        fun ρ => ∫ x, f x ∂(T ρ).toMeasure - ∫ x, f x ∂ρ.toMeasure
      have hφ_cont : Continuous φ := by
        rw [continuous_iff_continuousAt]
        intro ρ
        exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (hT_cont.continuousAt.tendsto (x := ρ))) f).sub
          ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (continuous_id.continuousAt.tendsto (x := ρ))) f)
      have hcl_φ : ClusterPt (φ ν) (Filter.map (φ ∘ νseq) atTop) := by
        simpa [MapClusterPt, Filter.map_map] using hcl.map hφ_cont.continuousAt tendsto_map
      have hzero : φ ν = 0 := by
        have hne : (𝓝 (φ ν) ⊓ 𝓝 (0 : ℝ)).NeBot :=
          @Filter.NeBot.mono _ _ _ hcl_φ (inf_le_inf_left _ hdiff_tendsto)
        exact eq_of_nhds_neBot hne
      linarith [hzero]
    exact tendsto_nhds_unique (l := (atTop : Filter ℕ)) (tendsto_const_nhds (x := T ν))
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
        rw [show (fun _ : ℕ => ∫ ω, f ω ∂(T ν).toMeasure) = fun _ => ∫ ω, f ω ∂ν.toMeasure from
          funext fun _ => hall f]
        exact tendsto_const_nhds)
  -- Push forward to ℝ via Subtype.val
  let μ : Measure ℝ := ν.toMeasure.map Subtype.val
  refine ⟨μ, ?_, ?_, ?_⟩
  · constructor
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simp [measure_univ]
  · rw [Measure.map_apply measurable_subtype_coe isClosed_Icc.measurableSet.compl]
    have hempty : Subtype.val ⁻¹' (Set.Icc (-B) B)ᶜ = (∅ : Set (Set.Icc (-B) B)) := by
      ext ⟨x, hx⟩; simp [hx]
    simp [hempty]
  · ext A hA
    rw [stepOp_apply hg μ hA]
    have hsub : μ A = ν.toMeasure (Subtype.val ⁻¹' A) :=
      Measure.map_apply measurable_subtype_coe hA
    rw [hsub]
    have hfix : (T ν).toMeasure (Subtype.val ⁻¹' A) =
        ν.toMeasure (Subtype.val ⁻¹' A) := by
      rw [hT_eq]
    rw [← hfix]
    have hT_coe : (T ν).toMeasure (Subtype.val ⁻¹' A) =
        ((2 : ENNReal)⁻¹ • (ν.toMeasure.map gp + ν.toMeasure.map gm)) (Subtype.val ⁻¹' A) := rfl
    rw [hT_coe]
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [Measure.map_apply gp.continuous.measurable (hA.preimage measurable_subtype_coe),
      Measure.map_apply gm.continuous.measurable (hA.preimage measurable_subtype_coe)]
    show (2 : ENNReal)⁻¹ * ((ν.toMeasure.map Subtype.val) ((fun x => g x + 1) ⁻¹' A) +
        (ν.toMeasure.map Subtype.val) ((fun x => g x - 1) ⁻¹' A)) = _
    have h1 : (ν.toMeasure.map Subtype.val) ((fun x => g x + 1) ⁻¹' A) =
        ν.toMeasure (Subtype.val ⁻¹' ((fun x => g x + 1) ⁻¹' A)) :=
      Measure.map_apply measurable_subtype_coe (hA.preimage (hg.add continuous_const).measurable)
    have h2 : (ν.toMeasure.map Subtype.val) ((fun x => g x - 1) ⁻¹' A) =
        ν.toMeasure (Subtype.val ⁻¹' ((fun x => g x - 1) ⁻¹' A)) :=
      Measure.map_apply measurable_subtype_coe (hA.preimage (hg.sub continuous_const).measurable)
    rw [h1, h2]
    rfl

/-- Support in `[-B, B]` for any stationary probability measure of a continuous map `g` that
satisfies `∀ x, B < |x| → |g x| + 1 - B ≤ (3/4) * (|x| - B)`. -/
theorem stationary_support_Icc {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : Continuous g)
    (hcontract : ∀ x, B < |x| → |g x| + 1 - B ≤ 3 / 4 * (|x| - B))
    (hstay : ∀ x, |x| ≤ B → |g x| + 1 ≤ B)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : stepOp g μ = μ) :
    μ (Set.Icc (-B) B)ᶜ = 0 := by
  have hstep_tail : ∀ δ : ℝ, 0 < δ →
      μ {x | B + δ ≤ |x|} ≤ μ {x | B + (4 / 3) * δ ≤ |x|} := by
    intro δ hδ
    have hmeas_d : MeasurableSet {x : ℝ | B + δ ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hinc : ∀ w : ℝ, |w| = 1 →
        (fun x => g x + w) ⁻¹' {x | B + δ ≤ |x|} ⊆ {x | B + (4 / 3) * δ ≤ |x|} := by
      intro w hw x hx
      have h1 : B + δ ≤ |g x + w| := hx
      have h2 : |g x + w| ≤ |g x| + 1 := (abs_add_le (g x) w).trans (by rw [hw])
      by_cases hxb : |x| ≤ B
      · linarith [hstay x hxb]
      · push Not at hxb
        have hc := hcontract x hxb
        show B + 4 / 3 * δ ≤ |x|
        linarith
    have heq : μ {x | B + δ ≤ |x|} = stepOp g μ {x | B + δ ≤ |x|} := by rw [hstat]
    rw [heq, stepOp_apply hg μ hmeas_d]
    have h1 := measure_mono (μ := μ) (hinc 1 (by norm_num))
    have h2 := measure_mono (μ := μ) (hinc (-1) (by norm_num))
    simp_rw [← sub_eq_add_neg] at h2
    calc (2 : ENNReal)⁻¹ * (μ ((fun x => g x + 1) ⁻¹' _) + μ ((fun x => g x - 1) ⁻¹' _))
        ≤ (2 : ENNReal)⁻¹ * (μ {x | B + 4 / 3 * δ ≤ |x|} + μ {x | B + 4 / 3 * δ ≤ |x|}) :=
          mul_le_mul_right (add_le_add h1 h2) _
      _ = (2 : ENNReal)⁻¹ * (2 * μ {x | B + 4 / 3 * δ ≤ |x|}) := by rw [two_mul]
      _ = μ {x | B + 4 / 3 * δ ≤ |x|} := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have htail_zero : ∀ δ : ℝ, 0 < δ → μ {x | B + δ ≤ |x|} = 0 := by
    intro δ hδ
    have hind : ∀ k : ℕ, μ {x | B + δ ≤ |x|} ≤ μ {x | B + (4 / 3 : ℝ) ^ k * δ ≤ |x|} := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : 0 < (4 / 3 : ℝ) ^ k * δ := by positivity
        refine ih.trans ((hstep_tail _ hk).trans ?_)
        refine measure_mono fun x hx => ?_
        show B + (4 / 3 : ℝ) ^ (k + 1) * δ ≤ |x|
        have hx' : B + 4 / 3 * ((4 / 3 : ℝ) ^ k * δ) ≤ |x| := hx
        rw [pow_succ]
        nlinarith [hx']
    let A : ℕ → Set ℝ := fun k => {x | B + (4 / 3 : ℝ) ^ k * δ ≤ |x|}
    have hmeasA : ∀ k, MeasurableSet (A k) := fun k =>
      measurableSet_le measurable_const continuous_abs.measurable
    have hantiA : Antitone A := by
      intro m n hmn x hx
      have hx' : B + (4 / 3 : ℝ) ^ n * δ ≤ |x| := hx
      show B + (4 / 3 : ℝ) ^ m * δ ≤ |x|
      have hp : (4 / 3 : ℝ) ^ m ≤ (4 / 3 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hmn
      nlinarith
    have hempty : ⋂ k, A k = ∅ := by
      ext x
      simp only [Set.mem_iInter, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      have ht : Tendsto (fun k : ℕ => B + (4 / 3 : ℝ) ^ k * δ) atTop atTop :=
        tendsto_atTop_add_const_left atTop B
          ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).atTop_mul_const hδ)
      exact (ht.eventually_gt_atTop |x|).exists
    have hinf : ⨅ k, μ (A k) = 0 := by
      rw [← hantiA.measure_iInter (fun k => (hmeasA k).nullMeasurableSet) ⟨0, measure_ne_top μ (A 0)⟩,
        hempty, measure_empty]
    exact le_antisymm ((le_iInf hind).trans hinf.le) zero_le
  have hunion : (Set.Icc (-B) B)ᶜ = ⋃ n : ℕ, {x : ℝ | B + 1 / ((n : ℝ) + 1) ≤ |x|} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_iUnion, Set.mem_setOf_eq, not_and_or,
      not_le, abs_le]
    constructor
    · intro h
      have hgt : B < |x| := by
        rcases h with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · exact lt_of_lt_of_le h (le_abs_self x)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (|x| - B))
      refine ⟨n, ?_⟩
      have hpos : 0 < |x| - B := by linarith
      have hn' : 1 / ((n : ℝ) + 1) < |x| - B := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (n : ℝ) * (|x| - B) := (div_lt_iff₀ hpos).mp hn
        nlinarith
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hgt : B < |x| := by linarith
      by_contra h
      push Not at h
      linarith [abs_le.mpr h]
  rw [hunion]
  exact measure_iUnion_null fun n => htail_zero (1 / ((n : ℝ) + 1)) (by positivity)

/-- Support of every stationary law of `F e` (`0 ≤ e ≤ 1/8`) is contained in `[-B, B]`
with `B = 8 - e`. -/
theorem wake_stationary_support {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : stepOp (F e) μ = μ) :
    μ (Set.Icc (-(8 - e)) (8 - e))ᶜ = 0 := by
  have hd := wake_dynamics he he'
  refine stationary_support_Icc (by linarith) (F_continuous he) ?_ ?_ hstat
  · intro x hx
    exact (hd.2.2.2.2.2 x hx).le
  · intro x hx
    have h1 := hd.2.2.2.2.1 x 1 hx (by norm_num)
    have h2 := hd.2.2.2.2.1 x (-1) hx (by norm_num)
    rcases le_total 0 (F e x) with h | h
    · rw [abs_of_nonneg h]
      rw [abs_le] at h1
      linarith [h1.2]
    · rw [abs_of_nonpos h]
      rw [abs_le] at h2
      linarith [h2.1]

/-- Support of every no-fee stationary law (`g₀(x) = (3/4) * x`) is contained in `[-4, 4]`. -/
theorem noFee_stationary_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hstat : stepOp g0 μ = μ) :
    μ (Set.Icc (-4) 4)ᶜ = 0 := by
  refine stationary_support_Icc (by norm_num) g0_continuous ?_ ?_ hstat
  · intro x hx
    unfold g0
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith
  · intro x hx
    unfold g0
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith

/-- Existence of a stationary probability law for `F e` on `Icc (-(8 - e)) (8 - e)`. -/
theorem wake_stationary_exists {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ (Set.Icc (-(8 - e)) (8 - e))ᶜ = 0 ∧ stepOp (F e) μ = μ := by
  have hd := wake_dynamics he he'
  refine krylov_bogoliubov_exists (by linarith) (F_continuous he) fun x hx => ?_
  have habs : |x| ≤ 8 - e := abs_le.mpr hx
  exact ⟨abs_le.mp (hd.2.2.2.2.1 x 1 habs (by norm_num)),
    abs_le.mp (hd.2.2.2.2.1 x (-1) habs (by norm_num))⟩

/-- Existence of a stationary probability law for the no-fee chain `g₀(x) = (3/4) * x` on `[-4, 4]`. -/
theorem noFee_stationary_exists :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ (Set.Icc (-4) 4)ᶜ = 0 ∧ stepOp g0 μ = μ := by
  refine krylov_bogoliubov_exists (by norm_num) g0_continuous fun x hx => ?_
  unfold g0
  constructor <;> constructor <;> linarith [hx.1, hx.2]

/-- The band `1/8 ≤ |x| ≤ 4/5`. -/
def wakeBand : Set ℝ := {x : ℝ | 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5}

lemma wakeBand_measurableSet : MeasurableSet wakeBand :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- The dormant signal `s(x) = sgn(x) * 1_{band}(x)` of display `bridge_eq_band`. -/
noncomputable def wakeSignal (x : ℝ) : ℝ :=
  if 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 then (SignType.sign x : ℝ) else 0

lemma wakeSignal_abs_eq (x : ℝ) :
    |wakeSignal x| = wakeBand.indicator (fun _ => (1 : ℝ)) x := by
  unfold wakeSignal
  by_cases h : x ∈ wakeBand
  · have h' : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := h
    rw [if_pos h', Set.indicator_of_mem h]
    have hx0 : x ≠ 0 := by
      intro hz; subst hz; norm_num at h'
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [sign_neg hlt]; norm_num
    · rw [sign_pos hgt]; norm_num
  · have h' : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := h
    rw [if_neg h', Set.indicator_of_notMem h, abs_zero]

lemma wakeSignal_measurable : Measurable wakeSignal := by
  unfold wakeSignal
  refine Measurable.ite wakeBand_measurableSet ?_ measurable_const
  have hsign : Measurable (fun x : ℝ => (SignType.sign x : ℝ)) := by
    have heq : (fun x : ℝ => (SignType.sign x : ℝ)) =
        fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
      ext x
      rcases lt_trichotomy x 0 with h | rfl | h
      · rw [sign_neg h, if_neg (by linarith), if_pos h]; norm_num
      · simp
      · rw [sign_pos h, if_pos h]; norm_num
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  exact hsign

/-- Convert a deterministic `wake_reach` path into an `evalPath` sequence. -/
lemma evalPath_of_wake_reach {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    {x : ℝ} (hx : |x| ≤ 8) :
    ∃ (k : ℕ) (s : Fin k → Bool), k ≤ 10 ∧ evalPath (F e) s x ∈ wakeBand := by
  obtain ⟨w, z, k, hw, hz0, hz, hk, hb1, hb2⟩ := wake_reach he he' hx
  have hex : ∀ (m : ℕ) (y : ℝ) (w' z' : ℕ → ℝ),
      (∀ i, w' i = 1 ∨ w' i = -1) → z' 0 = y →
      (∀ i, z' (i + 1) = F e (z' i) + w' i) →
      ∃ s : Fin m → Bool, evalPath (F e) s y = z' m := by
    intro m
    induction m with
    | zero =>
      intro y w' z' _ hz0 _
      exact ⟨Fin.elim0, hz0.symm⟩
    | succ m ih =>
      intro y w' z' hw' hz0' hz'
      obtain ⟨s', hs'⟩ := ih (F e y + w' 0) (fun i => w' (i + 1)) (fun i => z' (i + 1))
        (fun i => hw' (i + 1)) (by rw [hz' 0, hz0']) (fun i => hz' (i + 1))
      let b0 : Bool := decide (w' 0 = 1)
      let s : Fin (m + 1) → Bool := Fin.cons b0 s'
      refine ⟨s, ?_⟩
      show evalPath (F e) (fun i => s i.succ) (F e y + if s 0 then 1 else -1) = z' (m + 1)
      have hb_eq : (if s 0 then (1 : ℝ) else -1) = w' 0 := by
        simp only [s, Fin.cons_zero, b0]
        rcases hw' 0 with h | h <;> simp [h]
        norm_num
      have hs_eq : (fun i => s i.succ) = s' := funext fun i => by simp [s]
      rw [hb_eq, hs_eq]
      exact hs'
  obtain ⟨s, hs⟩ := hex k x w z hw hz0 hz
  exact ⟨k, s, hk, by rw [hs]; exact ⟨hb1, hb2⟩⟩

/-- **`S-bridge_thm_wake`, band mass bound:** in every stationary law under `F e` (`0 ≤ e ≤ 1/8`),
the band `1/8 ≤ |x| ≤ 4/5` has probability at least `2^{-10} / 11`. -/
theorem wake_band_mass_ge {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : stepOp (F e) μ = μ) :
    (2 : ENNReal)⁻¹ ^ 10 / 11 ≤ μ wakeBand := by
  have hsupp : μ (Set.Icc (-(8 - e)) (8 - e))ᶜ = 0 := wake_stationary_support he he' hstat
  have hmass_B : μ (Set.Icc (-(8 - e)) (8 - e)) = 1 := by
    have hms : MeasurableSet (Set.Icc (-(8 - e)) (8 - e)) := isClosed_Icc.measurableSet
    have := measure_add_measure_compl hms (μ := μ)
    rw [hsupp, add_zero, measure_univ] at this
    exact this
  -- Pointwise lower bound
  have hpt : ∀ x : ℝ,
      Set.indicator (Set.Icc (-(8 - e)) (8 - e)) (fun _ => (2 : ENNReal)⁻¹ ^ 10) x ≤
        ∑ k ∈ range 11, (2 : ENNReal)⁻¹ ^ k *
          ∑ s : Fin k → Bool, Set.indicator (evalPath (F e) s ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-(8 - e)) (8 - e)
    · rw [Set.indicator_of_mem hx]
      have hx8 : |x| ≤ 8 := (abs_le.mpr hx).trans (by linarith)
      obtain ⟨k, s, hk, hmem⟩ := evalPath_of_wake_reach he he' hx8
      have hk11 : k ∈ range 11 := Finset.mem_range.mpr (by omega)
      have hmem' : x ∈ evalPath (F e) s ⁻¹' wakeBand := hmem
      calc (2 : ENNReal)⁻¹ ^ 10
          ≤ (2 : ENNReal)⁻¹ ^ k := pow_le_pow_right_of_le_one'
            (ENNReal.inv_le_one.mpr (by norm_num)) hk
        _ = (2 : ENNReal)⁻¹ ^ k * Set.indicator (evalPath (F e) s ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x := by
            rw [Set.indicator_of_mem hmem', mul_one]
        _ ≤ (2 : ENNReal)⁻¹ ^ k *
              ∑ t : Fin k → Bool, Set.indicator (evalPath (F e) t ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x := by
            gcongr
            exact Finset.single_le_sum (f := fun t : Fin k → Bool =>
              Set.indicator (evalPath (F e) t ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x)
              (fun _ _ => bot_le) (Finset.mem_univ s)
        _ ≤ _ := Finset.single_le_sum (f := fun j => (2 : ENNReal)⁻¹ ^ j *
              ∑ t : Fin j → Bool, Set.indicator (evalPath (F e) t ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x)
            (fun _ _ => bot_le) hk11
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hlint := lintegral_mono (μ := μ) hpt
  have hLHS : ∫⁻ x, Set.indicator (Set.Icc (-(8 - e)) (8 - e)) (fun _ => (2 : ENNReal)⁻¹ ^ 10) x ∂μ =
      (2 : ENNReal)⁻¹ ^ 10 := by
    rw [lintegral_indicator isClosed_Icc.measurableSet, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hmass_B, mul_one]
  have hRHS : ∫⁻ x, (∑ k ∈ range 11, (2 : ENNReal)⁻¹ ^ k *
      ∑ s : Fin k → Bool, Set.indicator (evalPath (F e) s ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x) ∂μ =
      11 * μ wakeBand := by
    rw [lintegral_finset_sum _ fun k _ => by
      refine Measurable.const_mul ?_ _
      exact Finset.measurable_sum _ fun s _ =>
        measurable_const.indicator (wakeBand_measurableSet.preimage
          (evalPath_continuous (F_continuous he) s).measurable)]
    have hterm : ∀ k ∈ range 11,
        ∫⁻ x, (2 : ENNReal)⁻¹ ^ k *
          ∑ s : Fin k → Bool, Set.indicator (evalPath (F e) s ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x ∂μ =
          μ wakeBand := by
      intro k _
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun s _ =>
        measurable_const.indicator (wakeBand_measurableSet.preimage
          (evalPath_continuous (F_continuous he) s).measurable))]
      rw [lintegral_finset_sum _ fun s _ =>
        measurable_const.indicator (wakeBand_measurableSet.preimage
          (evalPath_continuous (F_continuous he) s).measurable)]
      have hsum_eq : ∑ s : Fin k → Bool,
          ∫⁻ x, Set.indicator (evalPath (F e) s ⁻¹' wakeBand) (fun _ => (1 : ENNReal)) x ∂μ =
          ∑ s : Fin k → Bool, μ (evalPath (F e) s ⁻¹' wakeBand) :=
        Finset.sum_congr rfl fun s _ =>
          lintegral_indicator_one (wakeBand_measurableSet.preimage
            (evalPath_continuous (F_continuous he) s).measurable)
      rw [hsum_eq, ← stepOp_iterate_apply (F_continuous he) k μ wakeBand_measurableSet]
      have hiter : (stepOp (F e))^[k] μ = μ := Function.IsFixedPt.iterate hstat k
      rw [hiter]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hLHS, hRHS] at hlint
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm])

/-- **`S-bridge_thm_wake (ii)`:** under the fee (`0 ≤ e ≤ 1/8`), in every stationary law the band
has strictly positive mass, unit profit lies in `[1/32, 1/4]`, and if `β < 1/64` (`τ = 2 * β`),
then `τ < 1/32` and marginal net profit is strictly positive. -/
theorem wake_ii_entry {e β : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : stepOp (F e) μ = μ) :
    0 < μ.real wakeBand ∧
    1 / 32 ≤ (∫ x, wakeSignal x * H e x ∂μ) / (∫ x, |wakeSignal x| ∂μ) ∧
    (∫ x, wakeSignal x * H e x ∂μ) / (∫ x, |wakeSignal x| ∂μ) ≤ 1 / 4 ∧
    (β < 1 / 64 → 0 < ∫ x, wakeSignal x * H e x ∂μ - (2 * β) * ∫ x, |wakeSignal x| ∂μ) := by
  have hmass_ge := wake_band_mass_ge he he' hstat
  have hpos_c : (0 : ENNReal) < (2 : ENNReal)⁻¹ ^ 10 / 11 :=
    ENNReal.div_pos (pow_ne_zero 10 (ENNReal.inv_ne_zero.mpr (by norm_num))) (by norm_num)
  have hmass_pos : 0 < μ wakeBand := lt_of_lt_of_le hpos_c hmass_ge
  have hreal_pos : 0 < μ.real wakeBand :=
    ENNReal.toReal_pos hmass_pos.ne' (measure_ne_top μ _)
  have hint_abs : Integrable (fun x => |wakeSignal x|) μ := by
    have heq : (fun x => |wakeSignal x|) = wakeBand.indicator (fun _ => (1 : ℝ)) :=
      funext wakeSignal_abs_eq
    rw [heq]
    exact integrable_indicator_iff wakeBand_measurableSet |>.mpr (integrable_const 1)
  have hI_abs : ∫ x, |wakeSignal x| ∂μ = μ.real wakeBand := by
    have heq : (fun x => |wakeSignal x|) = wakeBand.indicator (fun _ => (1 : ℝ)) :=
      funext wakeSignal_abs_eq
    rw [heq]
    exact integral_indicator_one wakeBand_measurableSet
  have hpt_lo : ∀ x, (1 / 32 : ℝ) * |wakeSignal x| ≤ wakeSignal x * H e x := by
    intro x
    rw [wakeSignal_abs_eq]
    by_cases hx : x ∈ wakeBand
    · rw [Set.indicator_of_mem hx, mul_one]
      have hba := wake_band_abs he he' hx.1 hx.2
      have hxb : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := hx
      unfold wakeSignal
      rw [if_pos hxb]
      have hx0 : x ≠ 0 := by intro hz; subst hz; norm_num at hxb
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · rw [sign_neg hlt]
        have hHneg : H e x < 0 := by nlinarith [hba.2.2]
        rw [abs_of_neg hHneg] at hba
        norm_num; linarith [hba.1]
      · rw [sign_pos hgt]
        have hHpos : 0 < H e x := by nlinarith [hba.2.2]
        rw [abs_of_pos hHpos] at hba
        norm_num; linarith [hba.1]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hxb : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hx
      unfold wakeSignal
      rw [if_neg hxb, zero_mul]
  have hpt_hi : ∀ x, wakeSignal x * H e x ≤ (1 / 4 : ℝ) * |wakeSignal x| := by
    intro x
    rw [wakeSignal_abs_eq]
    by_cases hx : x ∈ wakeBand
    · rw [Set.indicator_of_mem hx, mul_one]
      have hba := wake_band_abs he he' hx.1 hx.2
      have hxb : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := hx
      unfold wakeSignal
      rw [if_pos hxb]
      have hx0 : x ≠ 0 := by intro hz; subst hz; norm_num at hxb
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · rw [sign_neg hlt]
        have hHneg : H e x < 0 := by nlinarith [hba.2.2]
        rw [abs_of_neg hHneg] at hba
        norm_num; linarith [hba.2.1]
      · rw [sign_pos hgt]
        have hHpos : 0 < H e x := by nlinarith [hba.2.2]
        rw [abs_of_pos hHpos] at hba
        norm_num; linarith [hba.2.1]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hxb : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hx
      unfold wakeSignal
      rw [if_neg hxb, zero_mul]
  have hH_cont : Continuous (H e) := by
    unfold H
    have hF := F_continuous he
    have hG : Continuous (G e) := by
      unfold G
      have := soft_continuous he
      have := soft_continuous (by norm_num : (0 : ℝ) ≤ 2)
      fun_prop
    fun_prop
  have hint_prod : Integrable (fun x => wakeSignal x * H e x) μ := by
    refine Integrable.mono' (hint_abs.const_mul (1 / 4))
      (wakeSignal_measurable.mul hH_cont.measurable).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hpt_lo x, abs_nonneg (wakeSignal x)], hpt_hi x⟩
  have hlo : (1 / 32 : ℝ) * ∫ x, |wakeSignal x| ∂μ ≤ ∫ x, wakeSignal x * H e x ∂μ := by
    have := integral_mono (hint_abs.const_mul (1 / 32)) hint_prod hpt_lo
    rwa [integral_const_mul] at this
  have hhi : ∫ x, wakeSignal x * H e x ∂μ ≤ (1 / 4 : ℝ) * ∫ x, |wakeSignal x| ∂μ := by
    have := integral_mono hint_prod (hint_abs.const_mul (1 / 4)) hpt_hi
    rwa [integral_const_mul] at this
  rw [hI_abs] at hlo hhi ⊢
  refine ⟨hreal_pos, (le_div_iff₀ hreal_pos).mpr hlo, (div_le_iff₀ hreal_pos).mpr hhi, fun hβ => ?_⟩
  nlinarith

/-- **`S-bridge_thm_wake (iii)`, uniqueness of the no-fee stationary law:**
Any two stationary probability measures for `g₀(x) = (3/4) * x` coincide. -/
theorem wake_iii_unique_noFee {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : stepOp g0 μ = μ) (hν : stepOp g0 ν = ν) :
    μ = ν := by
  have hsμ := noFee_stationary_support hμ
  have hsν := noFee_stationary_support hν
  -- Every 1-Lipschitz bounded function has the same integral under μ and ν
  have heq_lip : ∀ (f : ℝ → ℝ) (K : NNReal), LipschitzWith K f →
      (∃ C, ∀ x, |f x| ≤ C) → ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
    intro f K hLip ⟨C, hC⟩
    have hdiff_path : ∀ (k : ℕ) (s : Fin k → Bool) (x y : ℝ),
        |evalPath g0 s x - evalPath g0 s y| = (3 / 4 : ℝ) ^ k * |x - y| := by
      intro k
      induction k with
      | zero => intro s x y; simp [evalPath]
      | succ k ih =>
        intro s x y
        show |evalPath g0 (fun i => s i.succ) (g0 x + if s 0 then 1 else -1) -
          evalPath g0 (fun i => s i.succ) (g0 y + if s 0 then 1 else -1)| = _
        rw [ih]
        have : (g0 x + if s 0 then 1 else -1) - (g0 y + if s 0 then 1 else -1) = 3 / 4 * (x - y) := by
          unfold g0; ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), pow_succ]
        ring
    have hint_step : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (k : ℕ),
        ∫ x, f x ∂((stepOp g0)^[k] ρ) =
          ((2 : ℝ)⁻¹ ^ k) * ∑ s : Fin k → Bool, ∫ x, f (evalPath g0 s x) ∂ρ := by
      intro ρ _ k
      induction k generalizing ρ with
      | zero => simp [evalPath]
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        haveI : IsProbabilityMeasure (stepOp g0 ρ) := stepOp_isProbabilityMeasure g0_continuous ρ
        rw [ih (stepOp g0 ρ)]
        have h1 : ∀ s : Fin k → Bool,
            ∫ x, f (evalPath g0 s x) ∂(stepOp g0 ρ) =
              (2 : ℝ)⁻¹ * (∫ x, f (evalPath g0 s (g0 x + 1)) ∂ρ +
                ∫ x, f (evalPath g0 s (g0 x - 1)) ∂ρ) := fun s => by
          unfold stepOp
          rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
          have hfc := hLip.continuous.comp (evalPath_continuous g0_continuous s)
          have hi1 : Integrable (fun x => f (evalPath g0 s x)) (ρ.map (fun x => g0 x + 1)) :=
            (integrable_const C).mono' hfc.aestronglyMeasurable
              (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC _)
          have hi2 : Integrable (fun x => f (evalPath g0 s x)) (ρ.map (fun x => g0 x - 1)) :=
            (integrable_const C).mono' hfc.aestronglyMeasurable
              (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC _)
          have he1 : ∫ x, f (evalPath g0 s x) ∂(ρ.map (fun x => g0 x + 1)) =
              ∫ x, f (evalPath g0 s (g0 x + 1)) ∂ρ :=
            integral_map (g0_continuous.add continuous_const).measurable.aemeasurable hfc.aestronglyMeasurable
          have he2 : ∫ x, f (evalPath g0 s x) ∂(ρ.map (fun x => g0 x - 1)) =
              ∫ x, f (evalPath g0 s (g0 x - 1)) ∂ρ :=
            integral_map (g0_continuous.sub continuous_const).measurable.aemeasurable hfc.aestronglyMeasurable
          rw [integral_add_measure hi1 hi2, he1, he2]
        simp_rw [h1, ← Finset.mul_sum]
        rw [← mul_assoc, pow_succ]
        congr 1
        rw [Finset.sum_add_distrib]
        let hequiv : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
          Fin.consEquiv (fun _ : Fin (k + 1) => Bool)
        rw [← Equiv.sum_comp hequiv, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
    have hbound : ∀ k : ℕ, |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by
      intro k
      have hμk : (stepOp g0)^[k] μ = μ := Function.IsFixedPt.iterate hμ k
      have hνk : (stepOp g0)^[k] ν = ν := Function.IsFixedPt.iterate hν k
      rw [← hμk, ← hνk, hint_step μ k, hint_step ν k, ← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ s : Fin k → Bool,
          |∫ x, f (evalPath g0 s x) ∂μ - ∫ y, f (evalPath g0 s y) ∂ν| ≤
            (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := fun s => by
        have hfc := hLip.continuous.comp (evalPath_continuous g0_continuous s)
        have hiμ : Integrable (fun x => f (evalPath g0 s x)) μ :=
          (integrable_const C).mono' hfc.aestronglyMeasurable
            (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC _)
        have hiν : Integrable (fun y => f (evalPath g0 s y)) ν :=
          (integrable_const C).mono' hfc.aestronglyMeasurable
            (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC _)
        have heq_sub : ∫ x, f (evalPath g0 s x) ∂μ - ∫ y, f (evalPath g0 s y) ∂ν =
            ∫ x, (∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν) ∂μ := by
          have h1 : ∀ x, ∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν =
              f (evalPath g0 s x) - ∫ y, f (evalPath g0 s y) ∂ν := fun x => by
            rw [integral_sub (integrable_const _) hiν, integral_const, probReal_univ, one_smul]
          simp_rw [h1]
          rw [integral_sub hiμ (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [heq_sub]
        have hinner : ∀ᵐ x ∂μ,
            |∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν| ≤
              (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by
          filter_upwards [ae_iff.mpr hsμ] with x hx
          have hxb : |x| ≤ 4 := abs_le.mpr hx
          have hinner_pt : ∀ᵐ y ∂ν,
              |f (evalPath g0 s x) - f (evalPath g0 s y)| ≤ (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by
            filter_upwards [ae_iff.mpr hsν] with y hy
            have hyb : |y| ≤ 4 := abs_le.mpr hy
            have hlip := hLip.dist_le_mul (evalPath g0 s x) (evalPath g0 s y)
            simp only [Real.dist_eq] at hlip
            rw [hdiff_path k s x y] at hlip
            have hxy : |x - y| ≤ 8 := (abs_sub x y).trans (by linarith)
            calc |f (evalPath g0 s x) - f (evalPath g0 s y)|
                ≤ (K : ℝ) * ((3 / 4 : ℝ) ^ k * |x - y|) := hlip
              _ ≤ (K : ℝ) * ((3 / 4 : ℝ) ^ k * 8) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by positivity)) K.coe_nonneg
              _ = (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by ring
          calc |∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν|
              ≤ ∫ y, |f (evalPath g0 s x) - f (evalPath g0 s y)| ∂ν :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y, ((K : ℝ) * (3 / 4 : ℝ) ^ k * 8) ∂ν :=
                integral_mono_ae ((integrable_const _).sub hiν).abs (integrable_const _) hinner_pt
            _ = (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by simp
        calc |∫ x, (∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν) ∂μ|
            ≤ ∫ x, |∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x, ((K : ℝ) * (3 / 4 : ℝ) ^ k * 8) ∂μ :=
              integral_mono_ae
                (by
                  have h1 : ∀ x, ∫ y, (f (evalPath g0 s x) - f (evalPath g0 s y)) ∂ν =
                      f (evalPath g0 s x) - ∫ y, f (evalPath g0 s y) ∂ν := fun x => by
                    rw [integral_sub (integrable_const _) hiν, integral_const,
                      probReal_univ, one_smul]
                  simp_rw [h1]
                  exact (hiμ.sub (integrable_const _)).abs)
                (integrable_const _) hinner
          _ = (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by simp
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]
      calc (2 : ℝ)⁻¹ ^ k * |∑ s : Fin k → Bool,
            (∫ x, f (evalPath g0 s x) ∂μ - ∫ y, f (evalPath g0 s y) ∂ν)|
          ≤ (2 : ℝ)⁻¹ ^ k * ∑ s : Fin k → Bool,
              |∫ x, f (evalPath g0 s x) ∂μ - ∫ y, f (evalPath g0 s y) ∂ν| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ ^ k * ∑ _s : Fin k → Bool, ((K : ℝ) * (3 / 4 : ℝ) ^ k * 8) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hterm s) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * ((K : ℝ) * (3 / 4 : ℝ) ^ k * 8)) := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_bool]
        _ = (K : ℝ) * (3 / 4 : ℝ) ^ k * 8 := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    have ht : Tendsto (fun k : ℕ => (K : ℝ) * (3 / 4 : ℝ) ^ k * 8) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      simpa using (hp.const_mul (K : ℝ)).mul_const 8
    have h0 : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht hbound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  -- Determine μ = ν by equality on all bounded Lipschitz functions (via closed sets)
  refine Measure.ext_of_Iic (μ := μ) (ν := ν) fun a => ?_
  have hle_both : ∀ (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      (∀ (f : ℝ → ℝ) (K : NNReal), LipschitzWith K f → (∃ C, ∀ x, |f x| ≤ C) →
        ∫ x, f x ∂ρ₁ = ∫ x, f x ∂ρ₂) →
      ρ₁ (Set.Iic a) ≤ ρ₂ (Set.Iic a) := by
    intro ρ₁ ρ₂ _ _ hfeq
    let g : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 (1 - ((n : ℝ) + 1) * (x - a)))
    have hg_lip : ∀ n : ℕ, LipschitzWith ⟨(n : ℝ) + 1, by positivity⟩ (g n) := fun n => by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [g, Real.dist_eq, NNReal.coe_mk]
      set u := 1 - ((n : ℝ) + 1) * (x - a)
      set v := 1 - ((n : ℝ) + 1) * (y - a)
      have h1 : |max (0 : ℝ) (min 1 u) - max 0 (min 1 v)| ≤ |min (1 : ℝ) u - min 1 v| := by
        simpa [max_comm] using abs_max_sub_max_le_abs (min 1 u) (min 1 v) 0
      have h2 : |min (1 : ℝ) u - min 1 v| ≤ |u - v| := by
        have hmin_eq : ∀ z : ℝ, min (1 : ℝ) z = -max (-1) (-z) := fun z => by
          rcases le_total 1 z with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]; ring
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        rw [hmin_eq u, hmin_eq v]
        have := abs_max_sub_max_le_abs (-u) (-v) (-1)
        have hsub : |-max (-1) (-u) - -max (-1) (-v)| = |max (-u) (-1) - max (-v) (-1)| := by
          rw [max_comm (-1) (-u), max_comm (-1) (-v),
            show -max (-u) (-1) - -max (-v) (-1) = -(max (-u) (-1) - max (-v) (-1)) by ring, abs_neg]
        rw [hsub]
        have hrhs : |(-u) - (-v)| = |u - v| := by
          rw [show (-u) - (-v) = -(u - v) by ring, abs_neg]
        exact this.trans_eq hrhs
      refine (h1.trans h2).trans ?_
      have heq : u - v = -((n : ℝ) + 1) * (x - y) := by dsimp [u, v]; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact le_rfl
    have hg_bdd : ∀ n x, 0 ≤ g n x ∧ g n x ≤ 1 := fun n x =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hg_one : ∀ n x, x ≤ a → g n x = 1 := fun n x hx => by
      simp only [g]
      have h1 : 1 ≤ 1 - ((n : ℝ) + 1) * (x - a) := by
        have : ((n : ℝ) + 1) * (x - a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith
      rw [min_eq_left h1, max_eq_right (by norm_num)]
    have hg_tendsto : ∀ x, Tendsto (fun n => g n x) atTop
        (𝓝 ((Set.Iic a).indicator (fun _ => (1 : ℝ)) x)) := fun x => by
      by_cases hx : x ∈ Set.Iic a
      · rw [Set.indicator_of_mem hx]
        simp_rw [hg_one _ x hx]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hx]
        have hx' : a < x := not_le.mp hx
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - a))
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        simp only [g]
        have hpos : 0 < x - a := by linarith
        have h1 : 1 - ((n : ℝ) + 1) * (x - a) ≤ 0 := by
          have hN' : 1 < (N : ℝ) * (x - a) := (div_lt_iff₀ hpos).mp hN
          have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          nlinarith
        rw [min_eq_right (by linarith), max_eq_left h1]
    have hρ1 : ∀ n, ρ₁.real (Set.Iic a) ≤ ∫ x, g n x ∂ρ₁ := fun n => by
      have hi : Integrable (g n) ρ₁ :=
        (integrable_const 1).mono' (hg_lip n).continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (hg_bdd n x).1]; exact (hg_bdd n x).2)
      have hi_ind : Integrable ((Set.Iic a).indicator (fun _ => (1 : ℝ))) ρ₁ :=
        (integrable_indicator_iff measurableSet_Iic).mpr (integrable_const (1 : ℝ))
      have hle := integral_mono hi_ind hi
        (fun x => by
          by_cases hx : x ∈ Set.Iic a
          · rw [Set.indicator_of_mem hx, hg_one n x hx]
          · rw [Set.indicator_of_notMem hx]; exact (hg_bdd n x).1)
      have hI1 : ∫ x, (Set.Iic a).indicator (fun _ => (1 : ℝ)) x ∂ρ₁ = ρ₁.real (Set.Iic a) :=
        integral_indicator_one measurableSet_Iic
      rwa [hI1] at hle
    have hρ2_lim : Tendsto (fun n => ∫ x, g n x ∂ρ₂) atTop (𝓝 (ρ₂.real (Set.Iic a))) := by
      have hdom := tendsto_integral_of_dominated_convergence (μ := ρ₂) (fun _ => (1 : ℝ))
        (fun n => (hg_lip n).continuous.aestronglyMeasurable)
        (integrable_const 1)
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hg_bdd n x).1]; exact (hg_bdd n x).2)
        (Eventually.of_forall hg_tendsto)
      have hI2 : ∫ x, (Set.Iic a).indicator (fun _ => (1 : ℝ)) x ∂ρ₂ = ρ₂.real (Set.Iic a) :=
        integral_indicator_one measurableSet_Iic
      rwa [hI2] at hdom
    have hreal : ρ₁.real (Set.Iic a) ≤ ρ₂.real (Set.Iic a) := by
      refine ge_of_tendsto' hρ2_lim fun n => ?_
      rw [← hfeq (g n) _ (hg_lip n) ⟨1, fun x => by
        rw [abs_of_nonneg (hg_bdd n x).1]; exact (hg_bdd n x).2⟩]
      exact hρ1 n
    have h1 := ENNReal.ofReal_le_ofReal hreal
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ρ₁ _),
      ENNReal.ofReal_toReal (measure_ne_top ρ₂ _)] using h1
  exact le_antisymm (hle_both μ ν heq_lip) (hle_both ν μ fun f K hL hC => (heq_lip f K hL hC).symm)

/-- **`S-bridge_thm_wake (iii)`, atomlessness of the no-fee stationary law:**
If `μ` is stationary for `g₀(x) = (3/4) * x`, then `μ {x} = 0` for every `x : ℝ`. -/
theorem wake_iii_atomless_noFee {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : stepOp g0 μ = μ) (x : ℝ) : μ {x} = 0 := by
  have hsupp := noFee_stationary_support hμ
  by_contra hx0
  have hpos_x : 0 < μ {x} := pos_iff_ne_zero.mpr hx0
  -- Only finitely many atoms can have mass ≥ μ {x}
  let S : Set ℝ := {y | μ {x} ≤ μ {y}}
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ {x}).toReal)
    have hrpos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx0 (measure_ne_top μ _)
    have ⟨F, hFsub, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf n)
    have hsum_le : ∑ y ∈ F, μ {y} ≤ μ Set.univ := by
      rw [← measure_biUnion_finset (fun a _ b _ hab => by simp [Set.disjoint_singleton, hab])
        (fun y _ => measurableSet_singleton y)]
      exact measure_mono (Set.subset_univ _)
    have hsum_ge : (n : ENNReal) * μ {x} ≤ ∑ y ∈ F, μ {y} := by
      calc (n : ENNReal) * μ {x} = ∑ _y ∈ F, μ {x} := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ y ∈ F, μ {y} := Finset.sum_le_sum fun y hy => hFsub hy
    have hle1 : (n : ENNReal) * μ {x} ≤ 1 := by
      have h1 := hsum_ge.trans hsum_le
      rwa [measure_univ] at h1
    have hle1' : (n : ℝ) * (μ {x}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono (by norm_num) hle1
      simpa [ENNReal.toReal_mul] using this
    have hn' : 1 < (n : ℝ) * (μ {x}).toReal := (div_lt_iff₀ hrpos).mp hn
    linarith
  have hS_ne : S.Nonempty := ⟨x, show μ {x} ≤ μ {x} from le_rfl⟩
  -- Pick a maximizer y0 ∈ S of μ {y}
  haveI : Finite S := hS_fin.to_subtype
  haveI : Fintype S := Fintype.ofFinite S
  have hS_fin_ne : (Finset.univ : Finset S).Nonempty := ⟨⟨x, show μ {x} ≤ μ {x} from le_rfl⟩, Finset.mem_univ _⟩
  obtain ⟨⟨y0, hy0S⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S) (fun y : S => μ {y.1}) hS_fin_ne
  have hmax_all : ∀ y : ℝ, μ {y} ≤ μ {y0} := fun y => by
    by_cases hy : y ∈ S
    · exact hmax ⟨y, hy⟩ (Finset.mem_univ _)
    · exact (not_le.mp hy).le.trans hy0S
  have hy0_pos : 0 < μ {y0} := lt_of_lt_of_le hpos_x hy0S
  -- Stationarity forces both preimages 4/3*(y0-1) and 4/3*(y0+1) to attain the same max mass
  have hpre : ∀ y : ℝ, μ {y0} = μ {y} →
      μ {4 / 3 * (y - 1)} = μ {y0} ∧ μ {4 / 3 * (y + 1)} = μ {y0} := fun y hy => by
    have heq : μ {y} = stepOp g0 μ {y} := by rw [hμ]
    rw [heq, stepOp_apply g0_continuous μ (measurableSet_singleton y)] at hy
    have hp1 : (fun z => g0 z + 1) ⁻¹' {y} = {4 / 3 * (y - 1)} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, g0]
      constructor <;> intro h <;> linarith
    have hp2 : (fun z => g0 z - 1) ⁻¹' {y} = {4 / 3 * (y + 1)} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, g0]
      constructor <;> intro h <;> linarith
    rw [hp1, hp2] at hy
    have ha := hmax_all (4 / 3 * (y - 1))
    have hb := hmax_all (4 / 3 * (y + 1))
    have hfin := measure_ne_top μ {y0}
    constructor
    · by_contra hne
      have hlt : μ {4 / 3 * (y - 1)} < μ {y0} := lt_of_le_of_ne ha hne
      have hsum_lt : μ {4 / 3 * (y - 1)} + μ {4 / 3 * (y + 1)} < μ {y0} + μ {y0} :=
        ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) hlt hb
      have h2 : (2 : ENNReal)⁻¹ * (μ {4 / 3 * (y - 1)} + μ {4 / 3 * (y + 1)}) < μ {y0} := by
        rw [← two_mul] at hsum_lt
        have hmul := ENNReal.mul_lt_mul_right (a := (2 : ENNReal)⁻¹)
          (ENNReal.inv_ne_zero.mpr (by norm_num)) (ENNReal.inv_ne_top.mpr (by norm_num)) hsum_lt
        rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul
      exact h2.ne hy.symm
    · by_contra hne
      have hlt : μ {4 / 3 * (y + 1)} < μ {y0} := lt_of_le_of_ne hb hne
      have hsum_lt : μ {4 / 3 * (y - 1)} + μ {4 / 3 * (y + 1)} < μ {y0} + μ {y0} :=
        ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ _) ha hlt
      have h2 : (2 : ENNReal)⁻¹ * (μ {4 / 3 * (y - 1)} + μ {4 / 3 * (y + 1)}) < μ {y0} := by
        rw [← two_mul] at hsum_lt
        have hmul := ENNReal.mul_lt_mul_right (a := (2 : ENNReal)⁻¹)
          (ENNReal.inv_ne_zero.mpr (by norm_num)) (ENNReal.inv_ne_top.mpr (by norm_num)) hsum_lt
        rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul
      exact h2.ne hy.symm
  -- Since μ lives on [-4, 4], every atom of mass μ {y0} lies in [-4, 4]
  have hin_box : ∀ y : ℝ, μ {y} = μ {y0} → y ∈ Set.Icc (-4) 4 := fun y hy => by
    by_contra hout
    have h0 : μ {y} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hout) hsupp
    rw [h0] at hy
    exact hy0_pos.ne hy
  -- Iterating y ↦ 4/3*(y+1) leaves [-4,4] if y0 > -4; else y ↦ 4/3*(y-1) leaves [-4,4]
  have hup_iter : ∀ n : ℕ, μ {((4 / 3 : ℝ) ^ n * (y0 + 4) - 4)} = μ {y0} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (hpre _ ih.symm).2
      have heq : 4 / 3 * ((4 / 3 : ℝ) ^ n * (y0 + 4) - 4 + 1) = (4 / 3 : ℝ) ^ (n + 1) * (y0 + 4) - 4 := by
        rw [pow_succ]; ring
      rwa [heq] at h
  have hdn_iter : ∀ n : ℕ, μ {(4 - (4 / 3 : ℝ) ^ n * (4 - y0))} = μ {y0} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (hpre _ ih.symm).1
      have heq : 4 / 3 * (4 - (4 / 3 : ℝ) ^ n * (4 - y0) - 1) = 4 - (4 / 3 : ℝ) ^ (n + 1) * (4 - y0) := by
        rw [pow_succ]; ring
      rwa [heq] at h
  have hy0_box := hin_box y0 rfl
  by_cases hgt : -4 < y0
  · have hpos : 0 < y0 + 4 := by linarith
    have ht : Tendsto (fun n : ℕ => (4 / 3 : ℝ) ^ n * (y0 + 4) - 4) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).atTop_mul_const hpos
        |>.atTop_add tendsto_const_nhds
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop 4).exists
    have hmem := (hin_box _ (hup_iter n)).2
    linarith
  · have heq : y0 = -4 := le_antisymm (not_lt.mp hgt) hy0_box.1
    have hpos : 0 < 4 - y0 := by linarith
    have ht : Tendsto (fun n : ℕ => (4 / 3 : ℝ) ^ n * (4 - y0)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).atTop_mul_const hpos
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop 8).exists
    have hmem := (hin_box _ (hdn_iter n)).1
    linarith

/-- **`S-bridge_thm_wake (i)`:** without a fee, every stationary law lives on `[-4, 4]`, gives
strictly positive mass to the band `1/8 ≤ |x| ≤ 4/5`, and yields strictly negative marginal
profit for the dormant rule `wakeSignal`. -/
theorem wake_i_noFee {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : stepOp g0 μ = μ) :
    μ (Set.Icc (-4) 4)ᶜ = 0 ∧
    0 < μ.real wakeBand ∧
    ∫ x, wakeSignal x * (-(3 / 16 : ℝ) * x) ∂μ < 0 := by
  have hsupp := noFee_stationary_support hμ
  -- First prove the band has positive probability under μ (same reachability idea as wake_band_mass_ge)
  have hreach_g0 : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ∃ (k : ℕ) (s : Fin k → Bool),
      evalPath g0 s x ∈ wakeBand := by
    intro x hx
    -- From x ≥ 0, repeatedly apply w = -1 until entering [0, 4/5] (at most 5 steps);
    -- if in [0, 1/8), apply +1 then -1 to get (3/4)*(3/4*x + 1) - 1 = 9/16*x - 1/4? Wait:
    -- Better: apply +1 gives 3/4*x + 1 ∈ [1, 35/32], then -1 gives 9/16*x - 1/4 ∈ [-1/4, -23/128],
    -- whose absolute value IS in [1/8, 4/5]!!
    have hkey : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → ∃ (k : ℕ) (s : Fin k → Bool), evalPath g0 s y ∈ wakeBand := by
      have hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ 4 / 5 →
          ∃ (k : ℕ) (s : Fin k → Bool), evalPath g0 s y ∈ wakeBand := fun y hy0 hy1 => by
        by_cases h1 : 1 / 8 ≤ y
        · exact ⟨0, Fin.elim0, by show 1 / 8 ≤ |y| ∧ |y| ≤ 4 / 5; rw [abs_of_nonneg hy0]; exact ⟨h1, hy1⟩⟩
        · push Not at h1
          refine ⟨2, fun i => if i = 0 then true else false, ?_⟩
          have hval : evalPath g0 (fun i : Fin 2 => if i = 0 then true else false) y = 9 / 16 * y - 1 / 4 := by
            simp [evalPath, g0]; ring
          rw [hval, wakeBand, Set.mem_setOf_eq, abs_of_neg (by linarith)]
          constructor <;> linarith
      have hstep_dn : ∀ (m : ℕ) (y : ℝ), 0 ≤ y → y ≤ 4 / 5 + m →
          ∃ (k : ℕ) (s : Fin k → Bool), evalPath g0 s y ∈ wakeBand := by
        intro m
        induction m with
        | zero => intro y h0 h1; exact hsmall y h0 (by simpa using h1)
        | succ m ih =>
          intro y h0 h1
          by_cases hle : y ≤ 4 / 5
          · exact hsmall y h0 hle
          · push Not at hle
            have hy' : 0 ≤ g0 y - 1 ∨ g0 y - 1 ≤ 0 := le_total _ _
            have hny_abs : |g0 y - 1| ≤ 4 / 5 + m := by
              unfold g0
              rw [abs_le]
              push_cast at h1
              constructor <;> linarith
            rcases hy' with hpos | hneg
            · obtain ⟨k, s, hk⟩ := ih (g0 y - 1) hpos (by rw [abs_of_nonneg hpos] at hny_abs; exact hny_abs)
              refine ⟨k + 1, Fin.cons false s, ?_⟩
              show evalPath g0 (fun i => (Fin.cons (α := fun _ => Bool) false s) i.succ)
                (g0 y + if (Fin.cons (α := fun _ => Bool) false s) 0 then 1 else -1) ∈ wakeBand
              simpa [sub_eq_add_neg] using hk
            · -- Since y > 4/5, g0 y - 1 > -2/5 ≥ -4/5, so |g0 y - 1| ≤ 4/5!
              have hgt : -(4 / 5) ≤ g0 y - 1 := by unfold g0; linarith
              obtain ⟨k, s, hk⟩ := hsmall (-(g0 y - 1)) (by linarith) (by linarith)
              have hodd : ∀ {k : ℕ} (s : Fin k → Bool) (z : ℝ),
                  evalPath g0 (fun i => !s i) (-z) = -evalPath g0 s z := by
                intro k'
                induction k' with
                | zero => intro _ _; rfl
                | succ k' ih' =>
                  intro s' z
                  show evalPath g0 (fun i => !(s' i.succ)) (g0 (-z) + if !s' 0 then 1 else -1) = _
                  have h1 : g0 (-z) + (if !s' 0 then (1 : ℝ) else -1) = -(g0 z + if s' 0 then 1 else -1) := by
                    cases s' 0 <;> simp [g0] <;> ring
                  rw [h1, ih']
                  rfl
              refine ⟨k + 1, Fin.cons false (fun i => !s i), ?_⟩
              have hmem : evalPath g0 (fun i => !s i) (g0 y - 1) ∈ wakeBand := by
                have := hodd s (-(g0 y - 1))
                simp only [neg_neg] at this
                rw [this]
                simpa [wakeBand] using hk
              show evalPath g0 (fun i => (Fin.cons (α := fun _ => Bool) false (fun i => !s i)) i.succ)
                (g0 y + if (Fin.cons (α := fun _ => Bool) false (fun i => !s i)) 0 then 1 else -1) ∈ wakeBand
              simpa [sub_eq_add_neg] using hmem
      intro y h0 h4
      exact hstep_dn 4 y h0 (by linarith)
    rcases le_total 0 x with h | h
    · exact hkey x h hx.2
    · obtain ⟨k, s, hk⟩ := hkey (-x) (by linarith) (by linarith [hx.1])
      have hodd : ∀ {k : ℕ} (s : Fin k → Bool) (z : ℝ),
          evalPath g0 (fun i => !s i) (-z) = -evalPath g0 s z := by
        intro k'
        induction k' with
        | zero => intro _ _; rfl
        | succ k' ih' =>
          intro s' z
          show evalPath g0 (fun i => !(s' i.succ)) (g0 (-z) + if !s' 0 then 1 else -1) = _
          have h1 : g0 (-z) + (if !s' 0 then (1 : ℝ) else -1) = -(g0 z + if s' 0 then 1 else -1) := by
            cases s' 0 <;> simp [g0] <;> ring
          rw [h1, ih']
          rfl
      refine ⟨k, fun i => !s i, ?_⟩
      have := hodd s (-x)
      simp only [neg_neg] at this
      rw [this]
      simpa [wakeBand] using hk
  have hband_pos : 0 < μ wakeBand := by
    by_contra h0
    have hzero : μ wakeBand = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hpre_zero : ∀ (k : ℕ) (s : Fin k → Bool), μ (evalPath g0 s ⁻¹' wakeBand) = 0 := by
      intro k s
      have hiter : (stepOp g0)^[k] μ = μ := Function.IsFixedPt.iterate hμ k
      have hsum : (2 : ENNReal)⁻¹ ^ k * ∑ t : Fin k → Bool, μ (evalPath g0 t ⁻¹' wakeBand) = 0 := by
        rw [← stepOp_iterate_apply g0_continuous k μ wakeBand_measurableSet, hiter, hzero]
      have hne : (2 : ENNReal)⁻¹ ^ k ≠ 0 := pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num))
      have hsum0 : ∑ t : Fin k → Bool, μ (evalPath g0 t ⁻¹' wakeBand) = 0 :=
        (mul_eq_zero.mp hsum).resolve_left hne
      exact le_antisymm
        ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ s)).trans hsum0.le)
        bot_le
    have hcov : Set.Icc (-4 : ℝ) 4 ⊆ ⋃ (k : ℕ) (s : Fin k → Bool), evalPath g0 s ⁻¹' wakeBand := by
      intro x hx
      obtain ⟨k, s, hk⟩ := hreach_g0 x hx
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨s, hk⟩⟩
    have hnull : μ (Set.Icc (-4 : ℝ) 4) = 0 :=
      measure_mono_null hcov (measure_iUnion_null fun k => measure_iUnion_null fun s => hpre_zero k s)
    have h1 : μ Set.univ = 0 := by
      rw [← Set.union_compl_self (Set.Icc (-4 : ℝ) 4)]
      exact measure_union_null hnull hsupp
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have hreal_pos : 0 < μ.real wakeBand :=
    ENNReal.toReal_pos hband_pos.ne' (measure_ne_top μ _)
  -- Marginal profit is strictly negative
  have hpt : ∀ x, wakeSignal x * (-(3 / 16 : ℝ) * x) ≤ -(3 / 128 : ℝ) * |wakeSignal x| := by
    intro x
    rw [wakeSignal_abs_eq]
    by_cases hx : x ∈ wakeBand
    · rw [Set.indicator_of_mem hx, mul_one]
      have hxb : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := hx
      unfold wakeSignal
      rw [if_pos hxb]
      have hx0 : x ≠ 0 := by intro hz; subst hz; norm_num at hxb
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · rw [sign_neg hlt]
        have := hxb.1; rw [abs_of_neg hlt] at this
        norm_num; linarith
      · rw [sign_pos hgt]
        have := hxb.1; rw [abs_of_pos hgt] at this
        norm_num; linarith
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hxb : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hx
      unfold wakeSignal
      rw [if_neg hxb, zero_mul]
  have hint_abs : Integrable (fun x => |wakeSignal x|) μ := by
    have heq : (fun x => |wakeSignal x|) = wakeBand.indicator (fun _ => (1 : ℝ)) :=
      funext wakeSignal_abs_eq
    rw [heq]
    exact integrable_indicator_iff wakeBand_measurableSet |>.mpr (integrable_const 1)
  have hint_prod : Integrable (fun x => wakeSignal x * (-(3 / 16 : ℝ) * x)) μ := by
    refine Integrable.mono' (hint_abs.const_mul (3 / 20))
      (wakeSignal_measurable.mul (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg (by norm_num : -(3 / 16 : ℝ) < 0)]
    by_cases hx : x ∈ wakeBand
    · have : |x| ≤ 4 / 5 := hx.2
      nlinarith [abs_nonneg (wakeSignal x)]
    · have hxb : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hx
      unfold wakeSignal; rw [if_neg hxb]; simp
  have hle := integral_mono hint_prod (hint_abs.const_mul (-(3 / 128 : ℝ))) hpt
  rw [integral_const_mul] at hle
  have hI_abs : ∫ x, |wakeSignal x| ∂μ = μ.real wakeBand := by
    have heq : (fun x => |wakeSignal x|) = wakeBand.indicator (fun _ => (1 : ℝ)) :=
      funext wakeSignal_abs_eq
    rw [heq]
    exact integral_indicator_one wakeBand_measurableSet
  rw [hI_abs] at hle
  exact ⟨hsupp, hreal_pos, by linarith⟩

/-- **`S-bridge_thm_wake (iii)`, weak* convergence as `τ ↓ 0`:**
With fixed convictions `βA, βF > 0`, dead zones `d(τ) = τ / βA`, `e(τ) = τ / βF`, and step map
`F_τ(x) = x + (1/4) * σ_{e(τ)}(x) - (1/2) * σ_{d(τ)}(x)`, for any sequence `τ_n ↓ 0` with
corresponding stationary laws `μ_n` supported on a common compact set `Icc (-B0) B0`, every
weak* cluster point of `μ_n` is stationary for `g₀` and hence equals the unique no-fee law `μ₀`. -/
theorem wake_iii_cluster_eq_noFee {βA βF B0 : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hB0 : 0 ≤ B0)
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 ≤ τ n) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {μ : ℕ → ProbabilityMeasure (Set.Icc (-B0) B0)}
    (hstat : ∀ n,
      let Fτ : ℝ → ℝ := fun x => x + 1 / 4 * soft (τ n / βF) x - 1 / 2 * soft (τ n / βA) x
      stepOp Fτ ((μ n : Measure (Set.Icc (-B0) B0)).map Subtype.val) =
        (μ n : Measure (Set.Icc (-B0) B0)).map Subtype.val)
    {ν : ProbabilityMeasure (Set.Icc (-B0) B0)}
    (hcl : MapClusterPt ν atTop μ)
    {μ0 : Measure ℝ} [IsProbabilityMeasure μ0] (hμ0 : stepOp g0 μ0 = μ0) :
    (ν : Measure (Set.Icc (-B0) B0)).map Subtype.val = μ0 := by
  have hsoft_err : ∀ {d : ℝ}, 0 ≤ d → ∀ x : ℝ, |soft d x - x| ≤ d := by
    intro d hd x
    rcases le_total 0 x with hx | hx
    · rw [soft_of_nonneg hd hx]
      rcases max_cases (x - d) 0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
    · have := soft_odd d (-x)
      rw [neg_neg] at this
      rw [this, soft_of_nonneg hd (by linarith)]
      rcases max_cases (-x - d) 0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  have hν_stat : stepOp g0 ((ν : Measure (Set.Icc (-B0) B0)).map Subtype.val) =
      (ν : Measure (Set.Icc (-B0) B0)).map Subtype.val := by
    -- Show ∫ f d(T_{g0} ν) = ∫ f dν for every bounded continuous f : ℝ → ℝ
    let νR : Measure ℝ := (ν : Measure (Set.Icc (-B0) B0)).map Subtype.val
    haveI : IsProbabilityMeasure νR :=
      ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp [measure_univ]⟩
    have hEq_bcf : ∀ (f : BoundedContinuousFunction ℝ ℝ),
        ∫ x, f x ∂(stepOp g0 νR) = ∫ x, f x ∂νR := by
      intro f
      let h0 : BoundedContinuousFunction (Set.Icc (-B0) B0) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun x : Set.Icc (-B0) B0 => (f (g0 x.1 + 1) + f (g0 x.1 - 1)) / 2 - f x.1, by
            have hg0 : Continuous (fun x : Set.Icc (-B0) B0 => g0 x.1) :=
              g0_continuous.comp continuous_subtype_val
            have hf1 : Continuous (fun x : Set.Icc (-B0) B0 => f (g0 x.1 + 1)) :=
              f.continuous.comp (hg0.add continuous_const)
            have hf2 : Continuous (fun x : Set.Icc (-B0) B0 => f (g0 x.1 - 1)) :=
              f.continuous.comp (hg0.sub continuous_const)
            have hf3 : Continuous (fun x : Set.Icc (-B0) B0 => f x.1) :=
              f.continuous.comp continuous_subtype_val
            exact ((hf1.add hf2).div_const 2).sub hf3⟩
          (4 * ‖f‖) fun x y => by
            have hpt_bd : ∀ z : Set.Icc (-B0) B0,
                ‖(f (g0 z.1 + 1) + f (g0 z.1 - 1)) / 2 - f z.1‖ ≤ 2 * ‖f‖ := fun z => by
              have h2 : ‖(f (g0 z.1 + 1) + f (g0 z.1 - 1)) / 2‖ ≤ ‖f‖ := by
                rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                have ha := norm_add_le (f (g0 z.1 + 1)) (f (g0 z.1 - 1))
                have hb := f.norm_coe_le_norm (g0 z.1 + 1)
                have hc := f.norm_coe_le_norm (g0 z.1 - 1)
                linarith
              have h3 := f.norm_coe_le_norm z.1
              have h1 := norm_sub_le ((f (g0 z.1 + 1) + f (g0 z.1 - 1)) / 2) (f z.1)
              linarith
            rw [dist_eq_norm]
            exact (norm_sub_le _ _).trans (by
              simp only [ContinuousMap.coe_mk]
              linarith [hpt_bd x, hpt_bd y])
      have hdiff_zero : Tendsto (fun n => ∫ x, h0 x ∂(μ n : Measure (Set.Icc (-B0) B0))) atTop (𝓝 0) := by
        let Fτ : ℕ → ℝ → ℝ := fun n x => x + 1 / 4 * soft (τ n / βF) x - 1 / 2 * soft (τ n / βA) x
        have hFτ_cont : ∀ n, Continuous (Fτ n) := fun n => by
          have := soft_continuous (div_nonneg (hτ_pos n) hF.le)
          have := soft_continuous (div_nonneg (hτ_pos n) hA.le)
          unfold Fτ; fun_prop
        have hFτ_unif : ∀ n x, |Fτ n x - g0 x| ≤ τ n * (1 / (4 * βF) + 1 / (2 * βA)) := fun n x => by
          have heq : Fτ n x - g0 x = 1 / 4 * (soft (τ n / βF) x - x) - 1 / 2 * (soft (τ n / βA) x - x) := by
            unfold Fτ g0; ring
          rw [heq]
          have e1 := hsoft_err (div_nonneg (hτ_pos n) hF.le) x
          have e2 := hsoft_err (div_nonneg (hτ_pos n) hA.le) x
          calc |1 / 4 * (soft (τ n / βF) x - x) - 1 / 2 * (soft (τ n / βA) x - x)|
              ≤ 1 / 4 * |soft (τ n / βF) x - x| + 1 / 2 * |soft (τ n / βA) x - x| := by
                refine (abs_sub _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
                  abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            _ ≤ 1 / 4 * (τ n / βF) + 1 / 2 * (τ n / βA) := by linarith
            _ = τ n * (1 / (4 * βF) + 1 / (2 * βA)) := by ring
        have hzero_n : ∀ n,
            ∫ x, ((f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 - f x.1) ∂(μ n : Measure (Set.Icc (-B0) B0)) = 0 := by
          intro n
          haveI : IsProbabilityMeasure (μ n : Measure (Set.Icc (-B0) B0)) := (μ n).prop
          let μR := (μ n : Measure (Set.Icc (-B0) B0)).map Subtype.val
          have hst : ∫ x, f x ∂(stepOp (Fτ n) μR) = ∫ x, f x ∂μR := by rw [hstat n]
          have hf_step : ∫ x, f x ∂(stepOp (Fτ n) μR) =
              ∫ x, (f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 ∂(μ n : Measure (Set.Icc (-B0) B0)) := by
            unfold stepOp
            rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
            rw [integral_add_measure (f.integrable _) (f.integrable _)]
            have hm1 : ∫ x, f x ∂(μR.map (fun x => Fτ n x + 1)) =
                ∫ x, f (Fτ n x.1 + 1) ∂(μ n).toMeasure := by
              have hcont1 : Continuous (fun x : ℝ => f (Fτ n x + 1)) :=
                f.continuous.comp ((hFτ_cont n).add continuous_const)
              have ha := integral_map (μ := μR) (φ := fun x => Fτ n x + 1)
                ((hFτ_cont n).add continuous_const).measurable.aemeasurable f.continuous.aestronglyMeasurable
              have hb := integral_map (μ := (μ n).toMeasure) (φ := Subtype.val)
                measurable_subtype_coe.aemeasurable hcont1.aestronglyMeasurable
              exact ha.trans hb
            have hm2 : ∫ x, f x ∂(μR.map (fun x => Fτ n x - 1)) =
                ∫ x, f (Fτ n x.1 - 1) ∂(μ n).toMeasure := by
              have hcont2 : Continuous (fun x : ℝ => f (Fτ n x - 1)) :=
                f.continuous.comp ((hFτ_cont n).sub continuous_const)
              have ha := integral_map (μ := μR) (φ := fun x => Fτ n x - 1)
                ((hFτ_cont n).sub continuous_const).measurable.aemeasurable f.continuous.aestronglyMeasurable
              have hb := integral_map (μ := (μ n).toMeasure) (φ := Subtype.val)
                measurable_subtype_coe.aemeasurable hcont2.aestronglyMeasurable
              exact ha.trans hb
            rw [hm1, hm2]
            have hadd_eq : ∫ x, f (Fτ n x.1 + 1) ∂(μ n).toMeasure +
                ∫ x, f (Fτ n x.1 - 1) ∂(μ n).toMeasure =
                ∫ x, (f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) ∂(μ n).toMeasure :=
              (integral_add
                ((integrable_const ‖f‖).mono' ((f.continuous.comp ((hFτ_cont n).add continuous_const)).comp continuous_subtype_val).aestronglyMeasurable
                  (Eventually.of_forall fun x => f.norm_coe_le_norm _))
                ((integrable_const ‖f‖).mono' ((f.continuous.comp ((hFτ_cont n).sub continuous_const)).comp continuous_subtype_val).aestronglyMeasurable
                  (Eventually.of_forall fun x => f.norm_coe_le_norm _))).symm
            rw [hadd_eq, ← integral_const_mul]
            congr 1; ext x; ring
          have hf_id : ∫ x, f x ∂μR = ∫ x, f x.1 ∂(μ n : Measure (Set.Icc (-B0) B0)) :=
            integral_map (φ := Subtype.val) measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
          rw [hf_step, hf_id] at hst
          have hi1 : Integrable (fun x : Set.Icc (-B0) B0 => (f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2)
              (μ n : Measure _) :=
            (integrable_const ‖f‖).mono'
              ((((f.continuous.comp ((hFτ_cont n).add continuous_const)).comp continuous_subtype_val).add
                ((f.continuous.comp ((hFτ_cont n).sub continuous_const)).comp continuous_subtype_val)).div_const 2).aestronglyMeasurable
              (Eventually.of_forall fun x => by
                rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                have hadd := norm_add_le (f (Fτ n x.1 + 1)) (f (Fτ n x.1 - 1))
                have h1 := f.norm_coe_le_norm (Fτ n x.1 + 1)
                have h2 := f.norm_coe_le_norm (Fτ n x.1 - 1)
                linarith)
          have hi2 : Integrable (fun x : Set.Icc (-B0) B0 => f x.1) (μ n : Measure _) :=
            (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
          rw [integral_sub hi1 hi2, hst, sub_self]
        -- Uniform continuity of f on the compact interval [-(B0 + 2), B0 + 2]
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hunif := (isCompact_Icc (a := -(B0 + 2)) (b := B0 + 2)).uniformContinuousOn_of_continuous
          f.continuous.continuousOn
        rw [Metric.uniformContinuousOn_iff] at hunif
        obtain ⟨δ, hδ, hδf⟩ := hunif (ε / 2) (by linarith)
        have hev1 : ∀ᶠ n in atTop, τ n * (1 / (4 * βF) + 1 / (2 * βA)) < min δ 1 := by
          have ht : Tendsto (fun n => τ n * (1 / (4 * βF) + 1 / (2 * βA))) atTop (𝓝 0) := by
            simpa using hτ_lim.mul_const (1 / (4 * βF) + 1 / (2 * βA))
          exact ht.eventually_lt_const (lt_min hδ one_pos)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev1
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, ← sub_zero (∫ x, h0 x ∂(μ n : Measure _)), ← hzero_n n]
        haveI : IsProbabilityMeasure (μ n : Measure (Set.Icc (-B0) B0)) := (μ n).prop
        have hi_g0 := h0.integrable (μ n : Measure _)
        have hi_Fn : Integrable (fun x : Set.Icc (-B0) B0 =>
            (f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 - f x.1) (μ n : Measure _) :=
          (integrable_const (2 * ‖f‖)).mono' (by
            have hFn : Continuous (fun x : Set.Icc (-B0) B0 => Fτ n x.1) :=
              (hFτ_cont n).comp continuous_subtype_val
            exact (((f.continuous.comp (hFn.add continuous_const)).add
              (f.continuous.comp (hFn.sub continuous_const))).div_const 2 |>.sub
              (f.continuous.comp continuous_subtype_val)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              calc ‖(f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 - f x.1‖
                  ≤ ‖(f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2‖ + ‖f x.1‖ := norm_sub_le _ _
                _ ≤ ‖f‖ + ‖f‖ := by
                    rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                    have hadd := norm_add_le (f (Fτ n x.1 + 1)) (f (Fτ n x.1 - 1))
                    have h1 := f.norm_coe_le_norm (Fτ n x.1 + 1)
                    have h2 := f.norm_coe_le_norm (Fτ n x.1 - 1)
                    linarith [f.norm_coe_le_norm x.1]
                _ = 2 * ‖f‖ := by ring)
        rw [← integral_sub hi_g0 hi_Fn]
        have hlt_n := hN n hn
        have hpt : ∀ x : Set.Icc (-B0) B0,
            |h0 x - ((f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 - f x.1)| ≤ ε / 2 := fun x => by
          have herr := (hFτ_unif n x.1).trans_lt hlt_n
          have hg0_b : |g0 x.1| ≤ B0 := by
            unfold g0; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
            have := abs_le.mpr x.2; linarith
          have hFτ_b : |Fτ n x.1| ≤ B0 + 1 := by
            calc |Fτ n x.1| ≤ |Fτ n x.1 - g0 x.1| + |g0 x.1| := by
                  simpa using abs_add_le (Fτ n x.1 - g0 x.1) (g0 x.1)
              _ ≤ 1 + B0 := add_le_add (herr.le.trans (min_le_right _ _)) hg0_b
              _ = B0 + 1 := by ring
          have hm1 : g0 x.1 + 1 ∈ Set.Icc (-(B0 + 2)) (B0 + 2) :=
            abs_le.mp ((abs_add_le _ _).trans (by norm_num; linarith))
          have hm2 : g0 x.1 - 1 ∈ Set.Icc (-(B0 + 2)) (B0 + 2) :=
            abs_le.mp ((abs_sub _ _).trans (by norm_num; linarith))
          have hm3 : Fτ n x.1 + 1 ∈ Set.Icc (-(B0 + 2)) (B0 + 2) :=
            abs_le.mp ((abs_add_le _ _).trans (by norm_num; linarith))
          have hm4 : Fτ n x.1 - 1 ∈ Set.Icc (-(B0 + 2)) (B0 + 2) :=
            abs_le.mp ((abs_sub _ _).trans (by norm_num; linarith))
          have hd1 : |f (g0 x.1 + 1) - f (Fτ n x.1 + 1)| < ε / 2 := by
            have := hδf (g0 x.1 + 1) hm1 (Fτ n x.1 + 1) hm3
              (by rw [Real.dist_eq]; simpa [abs_sub_comm] using herr.trans_le (min_le_left _ _))
            simpa [Real.dist_eq] using this
          have hd2 : |f (g0 x.1 - 1) - f (Fτ n x.1 - 1)| < ε / 2 := by
            have := hδf (g0 x.1 - 1) hm2 (Fτ n x.1 - 1) hm4
              (by rw [Real.dist_eq]; simpa [abs_sub_comm] using herr.trans_le (min_le_left _ _))
            simpa [Real.dist_eq] using this
          have heq_sub : h0 x - ((f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 - f x.1) =
              ((f (g0 x.1 + 1) - f (Fτ n x.1 + 1)) + (f (g0 x.1 - 1) - f (Fτ n x.1 - 1))) / 2 := by
            show ((f (g0 x.1 + 1) + f (g0 x.1 - 1)) / 2 - f x.1) - _ = _
            ring
          rw [heq_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_add_le (f (g0 x.1 + 1) - f (Fτ n x.1 + 1)) (f (g0 x.1 - 1) - f (Fτ n x.1 - 1))]
        have hbd : |∫ x, (h0 x - ((f (Fτ n x.1 + 1) + f (Fτ n x.1 - 1)) / 2 - f x.1)) ∂(μ n : Measure _)| ≤ ε / 2 :=
          calc |∫ x, _ ∂_| ≤ ∫ x, |_| ∂_ := abs_integral_le_integral_abs
            _ ≤ ∫ _x, (ε / 2) ∂_ := integral_mono (hi_g0.sub hi_Fn).abs (integrable_const (ε / 2)) hpt
            _ = ε / 2 := by simp [probReal_univ]
        linarith
      have hφ_cont : Continuous (fun ρ : ProbabilityMeasure (Set.Icc (-B0) B0) => ∫ x, h0 x ∂ρ.toMeasure) := by
        rw [continuous_iff_continuousAt]
        intro ρ
        exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (continuous_id.continuousAt.tendsto (x := ρ))) h0
      have hcl_h0 : ClusterPt (∫ x, h0 x ∂ν.toMeasure)
          (Filter.map (fun n => ∫ x, h0 x ∂(μ n).toMeasure) atTop) := by
        have hmap := hcl.map (f := fun ρ : ProbabilityMeasure (Set.Icc (-B0) B0) => ∫ x, h0 x ∂ρ.toMeasure)
          hφ_cont.continuousAt tendsto_map
        simpa [MapClusterPt, Filter.map_map, Function.comp_def] using hmap
      have h0_eq : ∫ x, h0 x ∂ν.toMeasure = 0 :=
        eq_of_nhds_neBot (@Filter.NeBot.mono _ _ _ hcl_h0 (inf_le_inf_left _ hdiff_zero))
      -- Convert back to stepOp g0 νR
      have hstep : ∫ x, f x ∂(stepOp g0 νR) =
          ∫ x, (f (g0 x.1 + 1) + f (g0 x.1 - 1)) / 2 ∂ν.toMeasure := by
        unfold stepOp
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
        rw [integral_add_measure (f.integrable _) (f.integrable _)]
        have hm1 : ∫ x, f x ∂(νR.map (fun x => g0 x + 1)) =
            ∫ x, f (g0 x.1 + 1) ∂ν.toMeasure := by
          have hcont1 : Continuous (fun x : ℝ => f (g0 x + 1)) :=
            f.continuous.comp (g0_continuous.add continuous_const)
          have ha := integral_map (μ := νR) (φ := fun x => g0 x + 1)
            (g0_continuous.add continuous_const).measurable.aemeasurable f.continuous.aestronglyMeasurable
          have hb := integral_map (μ := ν.toMeasure) (φ := Subtype.val)
            measurable_subtype_coe.aemeasurable hcont1.aestronglyMeasurable
          exact ha.trans hb
        have hm2 : ∫ x, f x ∂(νR.map (fun x => g0 x - 1)) =
            ∫ x, f (g0 x.1 - 1) ∂ν.toMeasure := by
          have hcont2 : Continuous (fun x : ℝ => f (g0 x - 1)) :=
            f.continuous.comp (g0_continuous.sub continuous_const)
          have ha := integral_map (μ := νR) (φ := fun x => g0 x - 1)
            (g0_continuous.sub continuous_const).measurable.aemeasurable f.continuous.aestronglyMeasurable
          have hb := integral_map (μ := ν.toMeasure) (φ := Subtype.val)
            measurable_subtype_coe.aemeasurable hcont2.aestronglyMeasurable
          exact ha.trans hb
        rw [hm1, hm2]
        have hadd_eq : ∫ x, f (g0 x.1 + 1) ∂ν.toMeasure +
            ∫ x, f (g0 x.1 - 1) ∂ν.toMeasure =
            ∫ x, (f (g0 x.1 + 1) + f (g0 x.1 - 1)) ∂ν.toMeasure :=
          (integral_add
            ((integrable_const ‖f‖).mono' ((f.continuous.comp (g0_continuous.add continuous_const)).comp continuous_subtype_val).aestronglyMeasurable
              (Eventually.of_forall fun x => f.norm_coe_le_norm _))
            ((integrable_const ‖f‖).mono' ((f.continuous.comp (g0_continuous.sub continuous_const)).comp continuous_subtype_val).aestronglyMeasurable
              (Eventually.of_forall fun x => f.norm_coe_le_norm _))).symm
        rw [hadd_eq, ← integral_const_mul]
        congr 1; ext x; ring
      have hid : ∫ x, f x ∂νR = ∫ x, f x.1 ∂ν.toMeasure :=
        integral_map (φ := Subtype.val) measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
      have hi1 : Integrable (fun x : Set.Icc (-B0) B0 => (f (g0 x.1 + 1) + f (g0 x.1 - 1)) / 2)
          ν.toMeasure :=
        (integrable_const ‖f‖).mono' (by
          have hg0' : Continuous (fun x : Set.Icc (-B0) B0 => g0 x.1) :=
            g0_continuous.comp continuous_subtype_val
          exact (((f.continuous.comp (hg0'.add continuous_const)).add
            (f.continuous.comp (hg0'.sub continuous_const))).div_const 2).aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have hadd := norm_add_le (f (g0 x.1 + 1)) (f (g0 x.1 - 1))
            have h1 := f.norm_coe_le_norm (g0 x.1 + 1)
            have h2 := f.norm_coe_le_norm (g0 x.1 - 1)
            linarith)
      have hi2 : Integrable (fun x : Set.Icc (-B0) B0 => f x.1) ν.toMeasure :=
        (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
      have : ∫ x, h0 x ∂ν.toMeasure = ∫ x, f x ∂(stepOp g0 νR) - ∫ x, f x ∂νR := by
        rw [hstep, hid, ← integral_sub hi1 hi2]
        rfl
      linarith
    haveI : IsProbabilityMeasure (stepOp g0 νR) := stepOp_isProbabilityMeasure g0_continuous νR
    let p1 : ProbabilityMeasure ℝ := ⟨stepOp g0 νR, inferInstance⟩
    let p2 : ProbabilityMeasure ℝ := ⟨νR, inferInstance⟩
    have hprob_eq : p1 = p2 :=
      tendsto_nhds_unique (l := (atTop : Filter ℕ)) (tendsto_const_nhds (x := p1))
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
          rw [show (fun _ : ℕ => ∫ ω, f ω ∂p1.toMeasure) = fun _ => ∫ ω, f ω ∂p2.toMeasure from
            funext fun _ => hEq_bcf f]
          exact tendsto_const_nhds)
    exact congrArg ProbabilityMeasure.toMeasure hprob_eq
  exact wake_iii_unique_noFee hν_stat hμ0

/-- **`S-bridge_thm_wake (iv)`:**
1. At `τ = 2 * β` with `β ≥ 1/2`, every `ℱ_{t+1}`-measurable dormant strategy billed alone is locked,
   since `|G e x| ≤ 1 ≤ τ` on `[-B, B]`.
2. When netted with `u_{0,t} = ±1` (mean `0`, independent of `x_t`), for every `|w| < 1` and
   `|s| ≤ 1`, `E[τ * |u_{0,t} + w * s|] = τ`, so the derivative of expected charge at `w = 0` is `0`. -/
theorem wake_iv_lock_and_netted {e β : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x s : Ω → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ᵐ ω ∂P, |x ω| ≤ 8 - e)
    (hs_int : Integrable s P) :
    (1 / 2 ≤ β →
      ∫ ω, s ω * G e (x ω) ∂P - (2 * β) * ∫ ω, |s ω| ∂P ≤ 0) ∧
    (∀ (s0 : ℝ) (w : ℝ), |s0| ≤ 1 → |w| < 1 →
      (1 / 2 : ℝ) * ((2 * β) * |1 + w * s0| + (2 * β) * |(-1) + w * s0|) = 2 * β) := by
  have hd := wake_dynamics he he'
  have hG_cont : Continuous (G e) := by
    unfold G
    have := soft_continuous he
    have := soft_continuous (by norm_num : (0 : ℝ) ≤ 2)
    fun_prop
  refine ⟨fun hβ => ?_, fun s0 w hs0 hw => ?_⟩
  · have hpt : ∀ᵐ ω ∂P, s ω * G e (x ω) ≤ (2 * β) * |s ω| := by
      filter_upwards [hx_mem] with ω hω
      have hG : |G e (x ω)| ≤ 1 := hd.2.2.1 (x ω) hω
      have h1 : s ω * G e (x ω) ≤ |s ω| * |G e (x ω)| := by
        simpa [abs_mul] using le_abs_self (s ω * G e (x ω))
      have h2 : |s ω| * |G e (x ω)| ≤ |s ω| * 1 :=
        mul_le_mul_of_nonneg_left hG (abs_nonneg (s ω))
      nlinarith [abs_nonneg (s ω)]
    have hi_prod : Integrable (fun ω => s ω * G e (x ω)) P :=
      (hs_int.abs).mono' (hs_int.aestronglyMeasurable.mul (hG_cont.measurable.comp hx_meas).aestronglyMeasurable) (by
        filter_upwards [hx_mem] with ω hω
        rw [Real.norm_eq_abs, abs_mul]
        calc |s ω| * |G e (x ω)| ≤ |s ω| * 1 :=
              mul_le_mul_of_nonneg_left (hd.2.2.1 (x ω) hω) (abs_nonneg _)
          _ = |s ω| := mul_one _)
    have hle := integral_mono_ae hi_prod (hs_int.abs.const_mul (2 * β)) hpt
    rw [integral_const_mul] at hle
    linarith
  · have hprod : |w * s0| < 1 := by
      rw [abs_mul]
      calc |w| * |s0| ≤ |w| * 1 := mul_le_mul_of_nonneg_left hs0 (abs_nonneg w)
        _ = |w| := mul_one _
        _ < 1 := hw
    have h1 : 0 ≤ 1 + w * s0 := by linarith [(abs_lt.mp hprod).1]
    have h2 : (-1) + w * s0 ≤ 0 := by linarith [(abs_lt.mp hprod).2]
    rw [abs_of_nonneg h1, abs_of_nonpos h2]
    ring

/-- The `η`-perturbed momentum signal of `S-bridge_thm_wake (v)`. -/
noncomputable def wakeSignalPert (η x : ℝ) : ℝ :=
  x * ((if 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 then 1 else 0) + η * (if 4 / 5 < |x| then 1 else 0))

/-- **`S-bridge_thm_wake (v)`:**
1. Without a fee, the `η`-perturbed rule has strictly negative marginal profit.
2. Under the fee (`0 ≤ e ≤ 1/8`), if `β < 1/64`, then for all sufficiently small `η > 0`,
   the rule enters when billed alone (`E[s_η * H e] > 2 β * E[|s_η|]`).
3. With entrant weight `0 < W < 1 / (4 η)`, under `w ≡ 1` from `x₁ = 1`, the path increases
   monotonically to `x* = (2 - e/4) / (1/4 - η W) > 8 - e`. -/
theorem wake_v_perturbed_entry_and_worst {e β : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    {μ0 μ : Measure ℝ} [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ]
    (hstat0 : stepOp g0 μ0 = μ0) (hstat : stepOp (F e) μ = μ) :
    (∀ η : ℝ, 0 < η → ∫ x, wakeSignalPert η x * (-(3 / 16 : ℝ) * x) ∂μ0 < 0) ∧
    (β < 1 / 64 → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η < η₀ →
      0 < ∫ x, wakeSignalPert η x * H e x ∂μ - (2 * β) * ∫ x, |wakeSignalPert η x| ∂μ) ∧
    (∀ (η W : ℝ), 0 < η → 0 < W → η * W < 1 / 4 →
      let Fη : ℝ → ℝ := fun x => F e x + η * W * x + 1
      let xstar : ℝ := (2 - e / 4) / (1 / 4 - η * W)
      8 - e < xstar ∧
      Fη xstar = xstar ∧
      StrictMonoOn Fη (Set.Ioi (4 / 5)) ∧
      Monotone (fun n : ℕ => Fη^[n] 1) ∧
      Tendsto (fun n : ℕ => Fη^[n] 1) atTop (𝓝 xstar)) := by
  have hsupp0 := noFee_stationary_support hstat0
  have hband0 : 0 < μ0.real wakeBand := (wake_i_noFee hstat0).2.1
  have hsupp := wake_stationary_support he he' hstat
  have hpos_c : (0 : ENNReal) < (2 : ENNReal)⁻¹ ^ 10 / 11 :=
    ENNReal.div_pos (pow_ne_zero 10 (ENNReal.inv_ne_zero.mpr (by norm_num))) (by norm_num)
  have hband : 0 < μ.real wakeBand :=
    ENNReal.toReal_pos (lt_of_lt_of_le hpos_c (wake_band_mass_ge he he' hstat)).ne'
      (measure_ne_top μ _)
  have hpert_meas : ∀ η, Measurable (wakeSignalPert η) := fun η => by
    unfold wakeSignalPert
    refine measurable_id.mul (Measurable.add ?_ (measurable_const.mul ?_))
    · exact Measurable.ite wakeBand_measurableSet measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const measurable_const
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: dormant without a fee
    intro η hη
    have hpt : ∀ x, wakeSignalPert η x * (-(3 / 16 : ℝ) * x) ≤
        -(3 / 1024 : ℝ) * wakeBand.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      unfold wakeSignalPert
      by_cases hx : x ∈ wakeBand
      · have hxb : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := hx
        have hnot : ¬ (4 / 5 < |x|) := not_lt.mpr hx.2
        rw [if_pos hxb, if_neg hnot, mul_zero, add_zero, mul_one, Set.indicator_of_mem hx, mul_one]
        have hx2 : 1 / 64 ≤ x ^ 2 := by
          have := hx.1
          nlinarith [sq_abs x]
        nlinarith
      · have hxb : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hx
        rw [if_neg hxb, zero_add, Set.indicator_of_notMem hx, mul_zero]
        by_cases hgt : 4 / 5 < |x|
        · rw [if_pos hgt, mul_one]
          nlinarith [sq_nonneg x]
        · rw [if_neg hgt, mul_zero, mul_zero, zero_mul]
    have hint_ind : Integrable (wakeBand.indicator (fun _ => (1 : ℝ))) μ0 :=
      (integrable_indicator_iff wakeBand_measurableSet).mpr (integrable_const 1)
    have hint_p : Integrable (fun x => wakeSignalPert η x * (-(3 / 16 : ℝ) * x)) μ0 := by
      refine (integrable_const ((1 + η) * 3)).mono'
        ((hpert_meas η).mul (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hsupp0] with x hx
      have hxb : |x| ≤ 4 := abs_le.mpr hx
      rw [Real.norm_eq_abs]
      unfold wakeSignalPert
      have h1 : |(if 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 then (1 : ℝ) else 0) +
          η * (if 4 / 5 < |x| then (1 : ℝ) else 0)| ≤ 1 + η := by
        split_ifs <;> simp [abs_of_pos hη] <;> linarith
      set c := (if 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 then (1 : ℝ) else 0) +
        η * (if 4 / 5 < |x| then (1 : ℝ) else 0)
      have hx2 : x ^ 2 ≤ 16 := by nlinarith [hx.1, hx.2]
      have h1_abs : |x * c * (-(3 / 16) * x)| = 3 / 16 * x ^ 2 * |c| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : -(3 / 16 : ℝ) < 0)]
        have : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
        calc |x| * |c| * (- -(3 / 16) * |x|) = 3 / 16 * (|x| * |x|) * |c| := by ring
          _ = 3 / 16 * x ^ 2 * |c| := by rw [this]
      calc |x * c * (-(3 / 16) * x)|
          = 3 / 16 * x ^ 2 * |c| := h1_abs
        _ ≤ 3 / 16 * 16 * (1 + η) :=
            mul_le_mul (by linarith) h1 (abs_nonneg c) (by norm_num)
        _ = (1 + η) * 3 := by ring
    have hle := integral_mono hint_p (hint_ind.const_mul (-(3 / 1024 : ℝ))) hpt
    have hI_ind : ∫ x, wakeBand.indicator (fun _ => (1 : ℝ)) x ∂μ0 = μ0.real wakeBand :=
      integral_indicator_one wakeBand_measurableSet
    rw [integral_const_mul, hI_ind] at hle
    linarith
  · -- Part 2: enters under the fee for all small enough η > 0 when β < 1/64
    intro hβ
    let B := 8 - e
    have hB_le : B ≤ 8 := by linarith
    have hdyn := wake_dynamics he he'
    let I_abs_band : ℝ := ∫ x, wakeBand.indicator (fun z => |z|) x ∂μ
    have hint_band_abs : Integrable (Set.indicator wakeBand (fun z => |z|)) μ :=
      (integrable_const (4 / 5 : ℝ)).mono'
        (continuous_abs.measurable.indicator wakeBand_measurableSet).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ wakeBand
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (abs_nonneg x)]; exact hx.2
          · rw [Set.indicator_of_notMem hx, norm_zero]; norm_num)
    have hI_pos : 0 < I_abs_band := by
      have hlo : (1 / 8 : ℝ) * μ.real wakeBand ≤ I_abs_band := by
        have := integral_mono ((integrable_indicator_iff wakeBand_measurableSet).mpr (integrable_const (1 / 8 : ℝ)))
          hint_band_abs (fun x => by
            by_cases hx : x ∈ wakeBand
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hx.1
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx])
        rwa [integral_indicator_const _ wakeBand_measurableSet, smul_eq_mul, mul_comm] at this
      linarith
    let gap : ℝ := (1 / 32 - 2 * max β 0) * I_abs_band
    have hgap_pos : 0 < gap := mul_pos (by
      have : max β 0 < 1 / 64 := max_lt hβ (by norm_num)
      linarith) hI_pos
    let η₀ : ℝ := gap / (8 * (1 + 2 * max β 0) + 1)
    have hη₀_pos : 0 < η₀ := by positivity
    refine ⟨η₀, hη₀_pos, fun η hη0 hη1 => ?_⟩
    have hH_cont : Continuous (H e) := by
      unfold H
      have := F_continuous he
      have : Continuous (G e) := by
        unfold G
        have := soft_continuous he
        have := soft_continuous (by norm_num : (0 : ℝ) ≤ 2)
        fun_prop
      fun_prop
    have hH_bd : ∀ x, |x| ≤ B → |H e x| ≤ 1 := fun x hx => by
      unfold H
      have h1 : |G e (F e x + 1)| ≤ 1 := hdyn.2.2.1 _ (hdyn.2.2.2.2.1 x 1 hx (by norm_num))
      have h2 : |G e (F e x - 1)| ≤ 1 := hdyn.2.2.1 _ (hdyn.2.2.2.2.1 x (-1) hx (by norm_num))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (G e (F e x + 1)) (G e (F e x - 1))]
    have hgross_pt : ∀ᵐ x ∂μ,
        (1 / 32 : ℝ) * Set.indicator wakeBand (fun z => |z|) x - 8 * η ≤ wakeSignalPert η x * H e x := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have hxb : |x| ≤ B := abs_le.mpr hx
      unfold wakeSignalPert
      by_cases hb : x ∈ wakeBand
      · have hxb' : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := hb
        have hnot : ¬ (4 / 5 < |x|) := not_lt.mpr hb.2
        rw [if_pos hxb', if_neg hnot, mul_zero, add_zero, mul_one, Set.indicator_of_mem hb]
        have hba := wake_band_abs he he' hb.1 hb.2
        have hx0 : x ≠ 0 := by intro hz; subst hz; norm_num at hxb'
        have h1 : x ^ 2 / 4 ≤ x * H e x := by
          rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · have hwb := (wake_band he he' (by linarith : 0 < -x) (by have := hxb'.2; rwa [abs_of_neg hlt] at this)).2.1
            rw [H_odd] at hwb
            nlinarith
          · have hwb := (wake_band he he' hgt (by have := hxb'.2; rwa [abs_of_pos hgt] at this)).2.1
            nlinarith
        have hx2 : |x| / 8 ≤ x ^ 2 := by
          have := hb.1; nlinarith [sq_abs x]
        linarith
      · have hxb' : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hb
        rw [if_neg hxb', zero_add, Set.indicator_of_notMem hb, mul_zero, zero_sub]
        by_cases hgt : 4 / 5 < |x|
        · rw [if_pos hgt, mul_one]
          have h1 : |x * η * H e x| ≤ 8 * η := by
            rw [abs_mul, abs_mul, abs_of_pos hη0]
            calc |x| * η * |H e x| ≤ 8 * η * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hxb.trans hB_le) hη0.le) (hH_bd x hxb)
                    (abs_nonneg _) (by positivity)
              _ = 8 * η := mul_one _
          linarith [(abs_le.mp h1).1]
        · rw [if_neg hgt, mul_zero, mul_zero, zero_mul]
          linarith
    have hcost_pt : ∀ᵐ x ∂μ,
        |wakeSignalPert η x| ≤ Set.indicator wakeBand (fun z => |z|) x + 8 * η := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have hxb : |x| ≤ B := abs_le.mpr hx
      unfold wakeSignalPert
      by_cases hb : x ∈ wakeBand
      · have hxb' : 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 := hb
        have hnot : ¬ (4 / 5 < |x|) := not_lt.mpr hb.2
        rw [if_pos hxb', if_neg hnot, mul_zero, add_zero, mul_one, Set.indicator_of_mem hb]
        linarith
      · have hxb' : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) := hb
        rw [if_neg hxb', zero_add, Set.indicator_of_notMem hb, zero_add]
        by_cases hgt : 4 / 5 < |x|
        · rw [if_pos hgt, mul_one, abs_mul, abs_of_pos hη0]
          nlinarith [hxb.trans hB_le]
        · rw [if_neg hgt, mul_zero, mul_zero, abs_zero]
          positivity
    have hint_gross : Integrable (fun x => wakeSignalPert η x * H e x) μ := by
      refine (integrable_const ((1 + η) * 8)).mono'
        ((hpert_meas η).mul hH_cont.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have hxb : |x| ≤ B := abs_le.mpr hx
      rw [Real.norm_eq_abs, abs_mul]
      unfold wakeSignalPert
      have h1 : |(if 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 then (1 : ℝ) else 0) +
          η * (if 4 / 5 < |x| then (1 : ℝ) else 0)| ≤ 1 + η := by
        split_ifs <;> simp [abs_of_pos hη0] <;> linarith
      rw [abs_mul]
      calc |x| * |_| * |H e x| ≤ 8 * (1 + η) * 1 :=
            mul_le_mul (mul_le_mul (hxb.trans hB_le) h1 (abs_nonneg _) (by norm_num))
              (hH_bd x hxb) (abs_nonneg _) (by positivity)
        _ = (1 + η) * 8 := by ring
    have hint_cost : Integrable (fun x => |wakeSignalPert η x|) μ := by
      refine (integrable_const ((1 + η) * 8)).mono' (hpert_meas η).abs.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have hxb : |x| ≤ B := abs_le.mpr hx
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      unfold wakeSignalPert
      have h1 : |(if 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5 then (1 : ℝ) else 0) +
          η * (if 4 / 5 < |x| then (1 : ℝ) else 0)| ≤ 1 + η := by
        split_ifs <;> simp [abs_of_pos hη0] <;> linarith
      rw [abs_mul]
      calc |x| * |_| ≤ 8 * (1 + η) := mul_le_mul (hxb.trans hB_le) h1 (abs_nonneg _) (by norm_num)
        _ = (1 + η) * 8 := by ring
    have hG_ge : (1 / 32 : ℝ) * I_abs_band - 8 * η ≤ ∫ x, wakeSignalPert η x * H e x ∂μ := by
      have hle := integral_mono_ae ((hint_band_abs.const_mul (1 / 32)).sub (integrable_const (8 * η)))
        hint_gross hgross_pt
      have hLHS : ∫ x, ((1 / 32 : ℝ) * wakeBand.indicator (fun z => |z|) x - 8 * η) ∂μ =
          (1 / 32 : ℝ) * I_abs_band - 8 * η := by
        rw [integral_sub (hint_band_abs.const_mul (1 / 32)) (integrable_const (8 * η)),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      exact hLHS.symm.trans_le hle
    have hC_le : ∫ x, |wakeSignalPert η x| ∂μ ≤ I_abs_band + 8 * η := by
      have hle := integral_mono_ae hint_cost (hint_band_abs.add (integrable_const (8 * η))) hcost_pt
      have hRHS : ∫ x, (wakeBand.indicator (fun z => |z|) x + 8 * η) ∂μ =
          I_abs_band + 8 * η := by
        rw [integral_add hint_band_abs (integrable_const (8 * η)),
          integral_const, probReal_univ, one_smul]
      exact hle.trans_eq hRHS
    have hη_bd : η * (8 * (1 + 2 * max β 0) + 1) < gap :=
      (lt_div_iff₀ (by positivity)).mp hη1
    have hgap_eq : gap = (1 / 32 - 2 * max β 0) * I_abs_band := rfl
    by_cases hβ0 : 0 ≤ β
    · have hm : max β 0 = β := max_eq_left hβ0
      rw [hm] at hη_bd hgap_eq
      nlinarith [hG_ge, hC_le, hη_bd, hgap_eq]
    · push Not at hβ0
      have hC_nn : 0 ≤ ∫ x, |wakeSignalPert η x| ∂μ :=
        integral_nonneg fun x => abs_nonneg _
      have hm : max β 0 = 0 := max_eq_right hβ0.le
      rw [hm] at hη_bd hgap_eq
      nlinarith [hG_ge, hC_nn, hη_bd, hgap_eq]
  · -- Part 3: worst-case rise from x₁ = 1 to x* = (2 - e/4) / (1/4 - η W)
    intro η W hη hW hlt
    set Fη : ℝ → ℝ := fun x => F e x + η * W * x + 1
    set xstar : ℝ := (2 - e / 4) / (1 / 4 - η * W)
    have hden : 0 < 1 / 4 - η * W := by linarith
    have hgt : 8 - e < xstar := by
      show 8 - e < (2 - e / 4) / (1 / 4 - η * W)
      rw [lt_div_iff₀ hden]
      nlinarith [mul_pos hη hW]
    have hxstar_gt2 : 2 < xstar := by linarith
    have hFη_eq : ∀ x, 2 ≤ x → Fη x = x + 2 - e / 4 - (1 / 4 - η * W) * x := fun x hx => by
      show F e x + η * W * x + 1 = _
      unfold F
      rw [G_high he he' hx]
      ring
    have hfix : Fη xstar = xstar := by
      rw [hFη_eq xstar hxstar_gt2.le]
      have : (1 / 4 - η * W) * xstar = 2 - e / 4 := mul_div_cancel₀ _ hden.ne'
      linarith
    have hmono_on : StrictMonoOn Fη (Set.Ioi (4 / 5)) := by
      intro x _ y _ hxy
      show F e x + η * W * x + 1 < F e y + η * W * y + 1
      have h1 := F_strictMono he hxy
      have h2 : η * W * x < η * W * y := mul_lt_mul_of_pos_left hxy (mul_pos hη hW)
      linarith
    have hstep_in : ∀ x, 1 ≤ x → x ≤ xstar → x ≤ Fη x ∧ Fη x ≤ xstar := fun x h1 h2 => by
      refine ⟨?_, ?_⟩
      · rcases le_total x 2 with hx2 | hx2
        · show x ≤ F e x + η * W * x + 1
          unfold F
          rw [G_low he (by linarith) hx2]
          have hnn : 0 ≤ max (x - e) 0 := le_max_right _ _
          nlinarith [mul_pos hη hW]
        · rw [hFη_eq x hx2]
          have : (1 / 4 - η * W) * x ≤ 2 - e / 4 := by
            have := mul_le_mul_of_nonneg_left h2 hden.le
            rwa [mul_div_cancel₀ _ hden.ne'] at this
          linarith
      · rw [← hfix]
        exact hmono_on.monotoneOn (by linarith : (4 / 5 : ℝ) < x) (by linarith : (4 / 5 : ℝ) < xstar) h2
    have hbdd_iter : ∀ n : ℕ, 1 ≤ Fη^[n] 1 ∧ Fη^[n] 1 ≤ xstar := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, by simp only [Function.iterate_zero, id_eq]; linarith⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hs := hstep_in (Fη^[n] 1) ih.1 ih.2
        exact ⟨ih.1.trans hs.1, hs.2⟩
    have hmono_iter : Monotone (fun n : ℕ => Fη^[n] 1) :=
      monotone_nat_of_le_succ fun n => by
        rw [Function.iterate_succ_apply']
        exact (hstep_in _ (hbdd_iter n).1 (hbdd_iter n).2).1
    have htend : ∃ L, Tendsto (fun n : ℕ => Fη^[n] 1) atTop (𝓝 L) :=
      ⟨_, tendsto_atTop_ciSup hmono_iter ⟨xstar, by rintro _ ⟨n, rfl⟩; exact (hbdd_iter n).2⟩⟩
    obtain ⟨L, hL⟩ := htend
    have hL_ge : 1 ≤ L := ge_of_tendsto' hL fun n => (hbdd_iter n).1
    have hL_le : L ≤ xstar := le_of_tendsto' hL fun n => (hbdd_iter n).2
    have hFη_cont : Continuous Fη := by
      show Continuous (fun x => F e x + η * W * x + 1)
      have := F_continuous he; fun_prop
    have hL_fix : Fη L = L := by
      have h1 : Tendsto (fun n => Fη (Fη^[n] 1)) atTop (𝓝 (Fη L)) :=
        (hFη_cont.tendsto L).comp hL
      have h2 : Tendsto (fun n => Fη^[n + 1] 1) atTop (𝓝 L) :=
        (tendsto_add_atTop_iff_nat 1).2 hL
      simp_rw [← Function.iterate_succ_apply'] at h1
      exact tendsto_nhds_unique h1 h2
    have hL_eq : L = xstar := by
      by_contra hne
      have hlt' : L < xstar := lt_of_le_of_ne hL_le hne
      rcases le_total L 2 with hL2 | hL2
      · have : L < Fη L := by
          show L < F e L + η * W * L + 1
          unfold F
          rw [G_low he (by linarith) hL2]
          have hnn : 0 ≤ max (L - e) 0 := le_max_right _ _
          nlinarith [mul_pos hη hW]
        linarith
      · rw [hFη_eq L hL2] at hL_fix
        have : (1 / 4 - η * W) * L < 2 - e / 4 := by
          have := mul_lt_mul_of_pos_left hlt' hden
          rwa [mul_div_cancel₀ _ hden.ne'] at this
        linarith
    exact ⟨hgt, hfix, hmono_on, hmono_iter, hL_eq ▸ hL⟩

end wake_full

end V77BridgeProbFull
