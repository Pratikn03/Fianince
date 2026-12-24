import Mathlib
import Proofs.Formal.V77_KinIdentities
import Proofs.Formal.V77_KyleFeeBounds
import Proofs.Formal.V77_KinOne
import Proofs.Formal.V77_KyleBayes

/-!
# V77_KyleFeePure: Pure-strategy & common-randomisation fee bounds (`lem:kfb_foc`, `lem:kfb_prof`, `lem:kfb_sign`, `thm:kfb_pure`)

Formalizes the common-randomisation / pure-strategy section of
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex` (lines 8585–8745)
and discharges the `κ(z) < w` hypothesis in `T-thm:kin_one`, `T-cor:kin_rev (ii)`,
`T-thm:kfb_mono`, and `T-cor:kfb_sharp`.

Labels covered:
- `T-lem:kfb_foc` (status: **FULL** for common-randomisation equilibria `CommonEq`, plus abstract
  pointwise optimizer lemma `lem_kfb_foc_pt` / `lem_kfb_foc_ii_pt` for any differentiable `g : ℝ → ℝ`).
- `T-lem:kfb_prof` (status: **FULL** for `CommonEq`): proves `X_i u ∈ L¹`, `X_i ∈ L¹`,
  `E[X u] = E[a] = E[U p(Y)] = z ∑ E|X_i| + ∑ E[X_i² a χ_i]`, `w = E[V u]`,
  `E[u²] + E[a²] ≤ w`, and `E[a] ≤ ‖a‖₂ ≤ √(w(1 - w))`.
- `T-thm:kfb_upper` (status: **FULL** for `CommonEq` via `thm_kfb_upper_common`, discharging
  `V77KyleFeeBounds.KfbUpperHyp`).
- `T-lem:kfb_sign` (status: **FULL** for `CommonEq`): elementary 1D Sard theorem (`sard_1d`),
  `a > 0` a.s. on `{X ≠ 0}`, `X_i = X / N` a.s., trichotomy `eq:kfb_tri`, single-crossing
  `sgn q₁ ≤ sgn q₂`, and finite thresholds `v_- ≤ v_+`.
- `T-thm:kfb_pure` (status: **FULL** for `CommonEq`): proves `κ(z) < wVal μ` for every `N ≥ 1`
  and `z > 0` via `ψ(x) = min(z|x|, x²)`, Gaussian shift monotonicity, and `E[ψ(V)] = 2Φ(z) - 1`.
- `T-thm:kin_one` (status: **FULL** via `kin_one_unconditional`, discharging `κ(z) < wVal μ`).
- `T-cor:kin_rev (ii)` (status: **FULL** via `cor_kin_rev_ii_unconditional`, discharging `κ(z) < wVal μ`).
- `T-cor:kfb_sharp` (status: **FULL** lower bound `c_+ z (1 - z²/6) ≤ wVal μ` for every `CommonEq`).
- `T-thm:kfb_mono` (status: **FULL** inequality chain `eq:kfb_mono` and identity `eq:kfb_id`
  when `pbar μ` is monotone).

## Public declarations
- Setup & Bayes regularity:
  `aggX`, `otherX`, `muOf`, `pbard`, `uOf`, `aOf`, `CommonEq`,
  `muOf_fst`, `bayesP_EG`, `hasDerivAt_pbar`, `pbar_cont`, `pbard_cont`, `sard_1d`
- First-order relations (`T-lem:kfb_foc`):
  `lem_kfb_foc_pt`, `lem_kfb_foc_ii_pt`, `lem_kfb_foc`
- Profit identities & upper bound (`T-lem:kfb_prof`, `T-thm:kfb_upper`):
  `lem_kfb_proj`, `lem_kfb_prof`, `thm_kfb_upper_common`
- Equal orders, ordered signs (`T-lem:kfb_sign`):
  `pbar_not_const`, `lem_kfb_sign`
- Pure-strategy lower bound (`T-thm:kfb_pure`):
  `psi`, `integral_psi_gam`, `integral_psi_shift_ge`, `thm_kfb_pure`
- Unconditional upgrades:
  `kin_one_unconditional`, `cor_kin_rev_ii_unconditional`, `cor_kfb_sharp`, `thm_kfb_mono`

## Differences from printed statement
1. `CommonEq` formalizes common-randomisation / pure-strategy equilibria at fee `z > 0` for
   `N ≥ 1` traders on a probability space `(Ω, P)` with `V : Ω → ℝ` having law `gam = N(0, 1)`,
   measurable orders `X : Fin N → Ω → ℝ`, and `P`-a.s. optimality `(O)` against `pbar μ` where
   `μ = P.map (fun ω => (V ω, ∑ i, X i ω))`. As noted in the appendix (line 8689), under common
   randomisation `(I)` and `(E)` follow automatically from `(O)`.
2. In `lem_kfb_sign`, instead of proving real-analyticity of `p̄` and countability of `{p̄' = 0}`,
   we prove the elementary 1D Sard theorem `sard_1d` showing `volume (f '' {x | f' x = 0}) = 0`
   for any `C¹` function `f : ℝ → ℝ`. Since `V ~ N(0, 1)` is absolutely continuous with respect
   to Lebesgue measure, this directly yields `P(X_i ≠ 0 ∧ a = 0) = 0`.
3. In `lem_kfb_sign`, `pbar μ` being constant `c` is ruled out directly by `hopt` (for `|V - c| > z`,
   `x ↦ x(V - c) - z|x|` is unbounded above and has no maximizer), without needing injectivity of
   Gaussian smoothing.
4. In `thm_kfb_pure`, Gaussian shift monotonicity `∫ ψ(v - c) φ(v) dv ≥ ∫ ψ(v) φ(v) dv` is proved
   directly by differentiating `F(c) = ∫ ψ(x) φ(x + c) dx` under the integral sign and integrating
   by parts (no Fubini/layer-cake needed).
5. `kin_one_unconditional` specializes `CommonEq` to `N = 1` with `μ` directly (`P = μ`, `V = Prod.fst`,
   `X 0 = Prod.snd`), matching the signature of `V77KinOne.kin_one_main` and `V77KinOne.kin_one_min`.
   `cor_kin_rev_ii_unconditional` applies to any `CommonEq` with `N ≥ 1`.
6. `thm_kfb_mono` takes `Monotone (pbar μ)` explicitly (which follows from `Monotone Q` via the
   MLR property of `p(y)`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal
open V77KinIdentities (gam bayesNum bayesDen bayesP jointLaw qVal wVal lVal normalCDF kappa
  l0 kin_w_eq_one_sub_q kin_w_mem_Icc kin_loss_sq_le kin_abs_loss_le bayesP_cont bayesP_orth
  bayesP_sq_int cor_kin_rev_ii cor_kin_rev_ii_num kappa_mono)
open V77KyleFeeBounds (cPlus cPlus_pos gam_abs_moment gam_fourth_moment KfbUpperHyp thm_kfb_upper)
open V77KinOne (pbar stdPhi stdTail stdPhi_pos stdPhi_cont stdPhi_meas stdPhi_eq_gaussianPDFReal
  stdPhi_integrable hasDerivAt_stdPhi mul_stdPhi_integrable integral_mul_stdPhi_Ioi
  stdTail_eq_integral stdTail_zero kin_one_main kin_one_min kin_one_w_gt_half)

namespace V77KyleFeePure

/-! ### Part 1: Equilibrium definitions and Bayes price regularity -/

/-- Aggregate order `X = ∑_i X_i`. -/
def aggX {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, X i ω

/-- Aggregate order of the other traders `X_{-i} = X - X_i`. -/
def otherX {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) : ℝ :=
  aggX X ω - X i ω

/-- Pushforward joint law `μ` of `(V, X)` on `ℝ × ℝ`. -/
noncomputable def muOf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (V : Ω → ℝ) (X : Fin N → Ω → ℝ) : Measure (ℝ × ℝ) :=
  P.map (fun ω => (V ω, aggX X ω))

/-- Derivative of the smoothed price: `p̄'(x) = E[U p(x + U)]`. -/
noncomputable def pbard (μ : Measure (ℝ × ℝ)) (x : ℝ) : ℝ :=
  ∫ u : ℝ, u * bayesP μ (x + u) ∂gam

/-- Residual `u = V - p̄(X)`. -/
noncomputable def uOf {Ω : Type*} (μ : Measure (ℝ × ℝ)) {N : ℕ}
    (V : Ω → ℝ) (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  V ω - pbar μ (aggX X ω)

/-- Price impact `a = p̄'(X)`. -/
noncomputable def aOf {Ω : Type*} (μ : Measure (ℝ × ℝ)) {N : ℕ}
    (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  pbard μ (aggX X ω)

/-- Common-randomisation / pure-strategy equilibrium at fee `z > 0` for `N ≥ 1` traders. -/
structure CommonEq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) (z : ℝ) where
  hN : 1 ≤ N
  hz : 0 < z
  V : Ω → ℝ
  X : Fin N → Ω → ℝ
  hV_meas : Measurable V
  hX_meas : ∀ i, Measurable (X i)
  hV_law : P.map V = gam
  hopt : ∀ i : Fin N, ∀ᵐ ω ∂P, ∀ x' : ℝ,
    x' * (V ω - pbar (muOf P V X) (x' + otherX X i ω)) - z * |x'| ≤
      X i ω * (V ω - pbar (muOf P V X) (aggX X ω)) - z * |X i ω|

lemma aggX_meas {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) : Measurable (aggX X) :=
  Finset.measurable_sum Finset.univ fun i _ => hX i

lemma otherX_meas {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (i : Fin N) : Measurable (otherX X i) :=
  (aggX_meas hX).sub (hX i)

lemma muOf_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {V : Ω → ℝ} {X : Fin N → Ω → ℝ}
    (hV : Measurable V) (hX : ∀ i, Measurable (X i)) :
    IsProbabilityMeasure (muOf P V X) := by
  refine ⟨?_⟩
  unfold muOf
  rw [Measure.map_apply (hV.prodMk (aggX_meas hX)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

lemma muOf_fst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} {V : Ω → ℝ} {X : Fin N → Ω → ℝ}
    (hV : Measurable V) (hX : ∀ i, Measurable (X i)) (hV_law : P.map V = gam) :
    (muOf P V X).map Prod.fst = gam := by
  unfold muOf
  rw [Measure.map_map measurable_fst (hV.prodMk (aggX_meas hX))]
  exact hV_law

lemma gam_Ioo_pos' {a b : ℝ} (hab : a < b) : 0 < gam (Set.Ioo a b) := by
  have hac : (volume : Measure ℝ) ≪ gam := by
    rw [show gam = gaussianReal 0 1 from rfl]
    exact gaussianReal_absolutelyContinuous' 0 one_ne_zero
  by_contra h
  have h0 : gam (Set.Ioo a b) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
  exact (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩).ne' (hac h0)

/-- Exponential-growth bound for `bayesP μ` for any probability measure `μ` with `V ~ N(0, 1)`. -/
theorem bayesP_EG (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) : V77KyleU.EG (bayesP μ) := by
  have hm : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  refine ⟨hm, ?_⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ 0 < μ.real {vx : ℝ × ℝ | |vx.2| ≤ M} := by
    by_contra hc
    push Not at hc
    have h0 : ∀ n : ℕ, μ {vx : ℝ × ℝ | |vx.2| ≤ n} = 0 := fun n =>
      (measureReal_eq_zero_iff (μ := μ) (measure_ne_top μ _)).1
        (le_antisymm (hc n (Nat.cast_nonneg n)) measureReal_nonneg)
    have hu : (⋃ n : ℕ, {vx : ℝ × ℝ | |vx.2| ≤ (n : ℝ)}) = Set.univ := by
      ext vx; simp only [mem_iUnion, mem_setOf_eq, mem_univ, iff_true]; exact exists_nat_ge _
    have := measure_iUnion_null h0
    rw [hu] at this; simp at this
  set d := μ.real {vx : ℝ × ℝ | |vx.2| ≤ M}
  have hS : MeasurableSet {vx : ℝ × ℝ | |vx.2| ≤ M} :=
    measurableSet_le measurable_snd.abs measurable_const
  have hker_eq : ∀ y x : ℝ, Real.exp (-((y - x) ^ 2 / 2)) =
      Real.exp (-(y ^ 2 / 2)) * V77KyleU.lw x y := fun y x => by
    unfold V77KyleU.lw; rw [← Real.exp_add]; congr 1; ring
  have hDn_int : ∀ y : ℝ, Integrable (fun vx : ℝ × ℝ => V77KyleU.lw vx.2 y) μ := fun y =>
    (integrable_const (Real.exp (y ^ 2 / 2))).mono' (by unfold V77KyleU.lw; fun_prop)
      (Eventually.of_forall fun vx => by
        rw [Real.norm_of_nonneg (V77KyleU.lw_pos _ _).le]; exact V77KyleU.lw_le _ _)
  have hNm_int : ∀ y : ℝ, Integrable (fun vx : ℝ × ℝ => vx.1 * V77KyleU.lw vx.2 y) μ := by
    intro y
    have hV1 : Integrable (fun vx : ℝ × ℝ => |vx.1|) μ := by
      have h : Integrable (fun v : ℝ => |v|) (μ.map Prod.fst) := by
        rw [hV]; exact V77KyleU.EG.id.integrable.abs
      exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h
    exact (hV1.mul_const (Real.exp (y ^ 2 / 2))).mono' (by unfold V77KyleU.lw; fun_prop)
      (Eventually.of_forall fun vx => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (V77KyleU.lw_pos _ _).le]
        exact mul_le_mul_of_nonneg_left (V77KyleU.lw_le _ _) (abs_nonneg _))
  have hbp_eq : ∀ y : ℝ, bayesP μ y =
      (∫ vx, vx.1 * V77KyleU.lw vx.2 y ∂μ) / (∫ vx, V77KyleU.lw vx.2 y ∂μ) := by
    intro y
    unfold bayesP bayesNum bayesDen
    have e1 : (fun vx : ℝ × ℝ => vx.1 * Real.exp (-((y - vx.2) ^ 2 / 2))) =
        fun vx => Real.exp (-(y ^ 2 / 2)) * (vx.1 * V77KyleU.lw vx.2 y) := by
      ext vx; rw [hker_eq]; ring
    have e2 : (fun vx : ℝ × ℝ => Real.exp (-((y - vx.2) ^ 2 / 2))) =
        fun vx => Real.exp (-(y ^ 2 / 2)) * V77KyleU.lw vx.2 y := by
      ext vx; exact hker_eq y vx.2
    have hn_eq : ∫ vx : ℝ × ℝ, vx.1 * Real.exp (-((y - vx.2) ^ 2 / 2)) ∂μ =
        Real.exp (-(y ^ 2 / 2)) * ∫ vx, vx.1 * V77KyleU.lw vx.2 y ∂μ := by
      rw [e1, integral_const_mul]
    have hd_eq : ∫ vx : ℝ × ℝ, Real.exp (-((y - vx.2) ^ 2 / 2)) ∂μ =
        Real.exp (-(y ^ 2 / 2)) * ∫ vx, V77KyleU.lw vx.2 y ∂μ := by
      rw [e2, integral_const_mul]
    change (∫ vx : ℝ × ℝ, vx.1 * Real.exp (-((y - vx.2) ^ 2 / 2)) ∂μ) /
        (∫ vx : ℝ × ℝ, Real.exp (-((y - vx.2) ^ 2 / 2)) ∂μ) = _
    rw [hn_eq, hd_eq, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hD_pos : ∀ y : ℝ, 0 < ∫ vx, V77KyleU.lw vx.2 y ∂μ := fun y => by
    rw [integral_pos_iff_support_of_nonneg (fun vx => (V77KyleU.lw_pos _ _).le) (hDn_int y)]
    have : Function.support (fun vx : ℝ × ℝ => V77KyleU.lw vx.2 y) = Set.univ := by
      ext vx; simp [(V77KyleU.lw_pos vx.2 y).ne']
    rw [this, measure_univ]; exact one_pos
  have hD_lo : ∀ y : ℝ, d * Real.exp (-(|y| * M + M ^ 2 / 2)) ≤ ∫ vx, V77KyleU.lw vx.2 y ∂μ := by
    intro y
    have h1 : ∫ _vx in {vx : ℝ × ℝ | |vx.2| ≤ M}, Real.exp (-(|y| * M + M ^ 2 / 2)) ∂μ ≤
        ∫ vx in {vx : ℝ × ℝ | |vx.2| ≤ M}, V77KyleU.lw vx.2 y ∂μ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn (hDn_int y).integrableOn hS
        fun vx hv => ?_
      unfold V77KyleU.lw; rw [Real.exp_le_exp]
      have hv' : |vx.2| ≤ M := hv
      have a1 : -(|y| * M) ≤ vx.2 * y := by
        have : |vx.2 * y| ≤ |y| * M := by rw [abs_mul, mul_comm]; gcongr
        linarith [neg_abs_le (vx.2 * y)]
      have a2 : vx.2 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
      linarith
    have h2 : ∫ vx in {vx : ℝ × ℝ | |vx.2| ≤ M}, V77KyleU.lw vx.2 y ∂μ ≤
        ∫ vx, V77KyleU.lw vx.2 y ∂μ :=
      setIntegral_le_integral (hDn_int y) (Eventually.of_forall fun vx => (V77KyleU.lw_pos _ _).le)
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
    exact h1.trans h2
  have hexp_int : Integrable (fun vx : ℝ × ℝ => Real.exp (1 * |vx.1|)) μ := by
    have h : Integrable (fun v : ℝ => Real.exp (1 * |v|)) (μ.map Prod.fst) := by
      rw [hV]; exact V77KyleU.integrable_exp_abs 1
    exact (integrable_map_measure (f := Prod.fst) (g := fun v : ℝ => Real.exp (1 * |v|))
      (by fun_prop) measurable_fst.aemeasurable).1 h
  set C1 := ∫ vx : ℝ × ℝ, Real.exp (1 * |vx.1|) ∂μ
  have hC1 : 0 ≤ C1 := integral_nonneg fun _ => (Real.exp_pos _).le
  have key : ∀ y : ℝ, |bayesP μ y| ≤ (y ^ 2 / 2 + |y| * M + M ^ 2 / 2) + C1 / d := by
    intro y
    set K := y ^ 2 / 2 + |y| * M + M ^ 2 / 2 with hK
    have i1 : Integrable (fun vx : ℝ × ℝ =>
        K * V77KyleU.lw vx.2 y + Real.exp (-K) * Real.exp (y ^ 2 / 2) * Real.exp (1 * |vx.1|)) μ :=
      ((hDn_int y).const_mul K).add (hexp_int.const_mul _)
    have h1 : |∫ vx, vx.1 * V77KyleU.lw vx.2 y ∂μ| ≤
        K * (∫ vx, V77KyleU.lw vx.2 y ∂μ) + Real.exp (-K) * Real.exp (y ^ 2 / 2) * C1 := by
      have e : K * (∫ vx, V77KyleU.lw vx.2 y ∂μ) + Real.exp (-K) * Real.exp (y ^ 2 / 2) * C1 =
          ∫ vx, (K * V77KyleU.lw vx.2 y +
            Real.exp (-K) * Real.exp (y ^ 2 / 2) * Real.exp (1 * |vx.1|)) ∂μ := by
        rw [integral_add ((hDn_int y).const_mul K) (hexp_int.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [e]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hNm_int y).norm i1 fun vx => ?_)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (V77KyleU.lw_pos vx.2 y), one_mul]
      have b1 : |vx.1| ≤ K + Real.exp (-K) * Real.exp |vx.1| := by
        rw [← Real.exp_add]; linarith [add_one_le_exp (-K + |vx.1|)]
      calc |vx.1| * V77KyleU.lw vx.2 y
          ≤ (K + Real.exp (-K) * Real.exp |vx.1|) * V77KyleU.lw vx.2 y :=
            mul_le_mul_of_nonneg_right b1 (V77KyleU.lw_pos _ _).le
        _ = K * V77KyleU.lw vx.2 y + Real.exp (-K) * Real.exp |vx.1| * V77KyleU.lw vx.2 y := by ring
        _ ≤ K * V77KyleU.lw vx.2 y + Real.exp (-K) * Real.exp |vx.1| * Real.exp (y ^ 2 / 2) := by
            gcongr; exact V77KyleU.lw_le _ _
        _ = _ := by ring
    have h2 : Real.exp (-K) * Real.exp (y ^ 2 / 2) = Real.exp (-(|y| * M + M ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; rw [hK]; ring
    rw [hbp_eq y, abs_div, abs_of_pos (hD_pos y), div_le_iff₀ (hD_pos y), add_mul]
    refine h1.trans ?_
    rw [h2]
    have h3 : C1 / d * (d * Real.exp (-(|y| * M + M ^ 2 / 2))) ≤
        C1 / d * ∫ vx, V77KyleU.lw vx.2 y ∂μ := by gcongr; exact hD_lo y
    have h4 : C1 / d * (d * Real.exp (-(|y| * M + M ^ 2 / 2))) =
        Real.exp (-(|y| * M + M ^ 2 / 2)) * C1 := by field_simp [hM.ne']
    linarith
  refine ⟨1 + M + M ^ 2 / 2 + C1 / d, 1, by positivity, zero_le_one, fun y => (key y).trans ?_⟩
  rw [one_mul]
  have e0 : 1 ≤ Real.exp |y| := one_le_exp (abs_nonneg y)
  have e1 : |y| ≤ Real.exp |y| := by linarith [add_one_le_exp |y|]
  have e2 : y ^ 2 / 2 ≤ Real.exp |y| := by
    have := quadratic_le_exp_of_nonneg (abs_nonneg y)
    rw [sq_abs] at this; linarith [abs_nonneg y]
  have hcd : 0 ≤ C1 / d := by positivity
  nlinarith [mul_le_mul_of_nonneg_right e1 hM0, mul_le_mul_of_nonneg_left e0 hcd,
    mul_le_mul_of_nonneg_left e0 (by positivity : 0 ≤ M ^ 2 / 2)]

lemma hasDerivAt_pbar (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (x : ℝ) :
    HasDerivAt (pbar μ) (pbard μ x) x :=
  V77KyleU.hasDerivAt_Pb (bayesP_EG μ hV) x

lemma pbar_cont (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) : Continuous (pbar μ) :=
  V77KyleU.Pb_cont (bayesP_EG μ hV)

lemma pbard_cont (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) : Continuous (pbard μ) :=
  V77KyleU.Pbd_cont (bayesP_EG μ hV)

/-! ### Elementary 1D Sard theorem for `C¹` functions -/

/-- **Elementary 1D Sard theorem**: for any `C¹` function `f : ℝ → ℝ` with continuous
derivative `f'`, the image of the critical set `{x | f' x = 0}` has Lebesgue measure zero. -/
theorem sard_1d {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hfc : Continuous f') :
    (volume : Measure ℝ) (f '' {x : ℝ | f' x = 0}) = 0 := by
  set Z := {x : ℝ | f' x = 0}
  have hcov : f '' Z ⊆ ⋃ k : ℤ, f '' (Z ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_iUnion.2 ⟨⌊x⌋, x, ⟨hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩, rfl⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  set I := Set.Icc (k : ℝ) ((k : ℝ) + 1)
  have hcomp : IsCompact I := isCompact_Icc
  have huc : UniformContinuousOn f' I := hcomp.uniformContinuousOn_of_continuous hfc.continuousOn
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (by simp)
  rw [zero_add]
  have htop : (ε : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set δ : ℝ := (ε : ℝ) / 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0
    have : m = 0 := Nat.eq_zero_of_le_zero hm0
    rw [this] at hm; simp at hm; linarith [div_pos one_pos hη_pos]
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hstep_lt : (1 : ℝ) / m < η := by
    rw [div_lt_iff₀ hm_rpos]
    have := (div_lt_iff₀ hη_pos).1 hm
    linarith
  set J : Fin m → Set ℝ := fun j =>
    Set.Icc ((k : ℝ) + (j : ℝ) / m) ((k : ℝ) + ((j : ℝ) + 1) / m)
  have hsub_union : Z ∩ I ⊆ ⋃ j : Fin m, Z ∩ J j := by
    intro x ⟨hxZ, hxlo, hxhi⟩
    by_cases hlast : x = (k : ℝ) + 1
    · refine Set.mem_iUnion.2 ⟨⟨m - 1, Nat.sub_lt hm_pos one_pos⟩, hxZ, ?_, ?_⟩
      · have h1 : ((m - 1 : ℕ) : ℝ) / m ≤ 1 := by
          rw [div_le_one hm_rpos]; exact_mod_cast Nat.sub_le m 1
        linarith
      · have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hm_pos
        rw [h1, div_self hm_rpos.ne']; linarith
    · set jn : ℕ := ⌊(x - (k : ℝ)) * m⌋₊
      have hx0 : 0 ≤ x - (k : ℝ) := by linarith
      have hj_lt : jn < m := by
        have hlt1 : x - (k : ℝ) < 1 := lt_of_le_of_ne (by linarith) (by intro h; apply hlast; linarith)
        exact (Nat.floor_lt (mul_nonneg hx0 hm_rpos.le)).2 (by nlinarith)
      refine Set.mem_iUnion.2 ⟨⟨jn, hj_lt⟩, hxZ, ?_, ?_⟩
      · show (k : ℝ) + (jn : ℝ) / m ≤ x
        have h1 : (jn : ℝ) / m ≤ x - (k : ℝ) :=
          (div_le_iff₀ hm_rpos).2 (Nat.floor_le (mul_nonneg hx0 hm_rpos.le))
        linarith
      · show x ≤ (k : ℝ) + ((jn : ℝ) + 1) / m
        have h1 : x - (k : ℝ) ≤ ((jn : ℝ) + 1) / m :=
          (le_div_iff₀ hm_rpos).2 (Nat.lt_floor_add_one ((x - (k : ℝ)) * m)).le
        linarith
  have hpiece : ∀ j : Fin m, (volume : Measure ℝ) (f '' (Z ∩ J j)) ≤ ENNReal.ofReal (2 * δ / m) := by
    intro j
    by_cases hne : (Z ∩ J j).Nonempty
    · obtain ⟨x0, hx0Z, hx0J⟩ := hne
      have himg : f '' (Z ∩ J j) ⊆ Set.Icc (f x0 - δ / m) (f x0 + δ / m) := by
        rintro _ ⟨x, ⟨_, hxJ⟩, rfl⟩
        have hx0I : x0 ∈ I := ⟨by
          have : 0 ≤ (j : ℝ) / m := by positivity
          linarith [hx0J.1], by
          have : ((j : ℝ) + 1) / m ≤ 1 := by
            rw [div_le_one hm_rpos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
          linarith [hx0J.2]⟩
        have hbound : ∀ t ∈ Set.uIcc x0 x, ‖f' t‖ ≤ δ := by
          intro t ht
          have htJ : t ∈ J j := ⟨le_trans (le_min hx0J.1 hxJ.1) ht.1,
            le_trans ht.2 (max_le hx0J.2 hxJ.2)⟩
          have htI : t ∈ I := ⟨by
            have : 0 ≤ (j : ℝ) / m := by positivity
            linarith [htJ.1], by
            have : ((j : ℝ) + 1) / m ≤ 1 := by
              rw [div_le_one hm_rpos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
            linarith [htJ.2]⟩
          have hdist : dist t x0 < η := by
            rw [Real.dist_eq]
            have : |t - x0| ≤ 1 / m := by
              rw [abs_le]
              have h1 : ((j : ℝ) + 1) / m = (j : ℝ) / m + 1 / m := add_div _ _ _
              constructor <;> linarith [htJ.1, htJ.2, hx0J.1, hx0J.2]
            exact lt_of_le_of_lt this hstep_lt
          have := hη t htI x0 hx0I hdist
          rw [Real.dist_eq, show f' x0 = 0 from hx0Z, sub_zero] at this
          exact this.le
        have hmvt : ‖f x - f x0‖ ≤ δ * ‖x - x0‖ :=
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t _ => (hf t).hasDerivWithinAt) hbound (convex_uIcc x0 x)
            left_mem_uIcc right_mem_uIcc
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have hdx : |x - x0| ≤ 1 / m := by
          rw [abs_le]
          have h1 : ((j : ℝ) + 1) / m = (j : ℝ) / m + 1 / m := add_div _ _ _
          constructor <;> linarith [hxJ.1, hxJ.2, hx0J.1, hx0J.2]
        have hle : |f x - f x0| ≤ δ / m := by
          calc |f x - f x0| ≤ δ * |x - x0| := hmvt
            _ ≤ δ * (1 / m) := mul_le_mul_of_nonneg_left hdx hδ_pos.le
            _ = δ / m := by ring
        rw [abs_le] at hle
        exact ⟨by linarith, by linarith⟩
      calc (volume : Measure ℝ) (f '' (Z ∩ J j))
          ≤ volume (Set.Icc (f x0 - δ / m) (f x0 + δ / m)) := measure_mono himg
        _ = ENNReal.ofReal ((f x0 + δ / m) - (f x0 - δ / m)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * δ / m) := by congr 1; ring
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty, measure_empty]
      simp
  calc (volume : Measure ℝ) (f '' (Z ∩ I))
      ≤ volume (⋃ j : Fin m, f '' (Z ∩ J j)) := by
          rw [← Set.image_iUnion]; exact measure_mono (Set.image_mono hsub_union)
    _ ≤ ∑ j : Fin m, volume (f '' (Z ∩ J j)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin m, ENNReal.ofReal (2 * δ / m) := Finset.sum_le_sum fun j _ => hpiece j
    _ = (m : ENNReal) * ENNReal.ofReal (2 * δ / m) := by simp
    _ = ENNReal.ofReal ((m : ℝ) * (2 * δ / m)) := by
          rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hm_rpos.le]
    _ = ENNReal.ofReal (2 * δ) := by congr 1; field_simp [hm_rpos.ne']
    _ = ENNReal.ofReal (ε : ℝ) := by dsimp only [δ]; congr 1; ring
    _ = (ε : ℝ≥0∞) := by simp [ENNReal.ofReal_coe_nnreal]

/-! ### Part 2: First-order relations (`T-lem:kfb_foc`) -/

/-- **`T-lem:kfb_foc` (i), pointwise**: for any differentiable `g : ℝ → ℝ` and `z > 0`, if `x`
maximizes `y ↦ y * (v - g y) - z * |y|`, then:
- if `x ≠ 0`: `v - g x = z * sign x + x * g' x`, `g' x ≥ 0`, and `x * (v - g x) - z * |x| = x² * g' x`;
- if `x = 0`: `|v - g 0| ≤ z`. -/
theorem lem_kfb_foc_pt {g : ℝ → ℝ} {g' v x z : ℝ} (_hz : 0 < z)
    (hg : HasDerivAt g g' x)
    (hmax : ∀ y : ℝ, y * (v - g y) - z * |y| ≤ x * (v - g x) - z * |x|) :
    (x ≠ 0 →
      v - g x = z * (if 0 < x then (1 : ℝ) else -1) + x * g' ∧
      0 ≤ g' ∧
      x * (v - g x) - z * |x| = x ^ 2 * g') ∧
    (x = 0 → |v - g 0| ≤ z) := by
  constructor
  · intro hx
    have hJmax : IsLocalMax (fun y => y * (v - g y) - z * |y|) x :=
      Eventually.of_forall hmax
    have hderiv_abs : HasDerivAt (fun y : ℝ => |y|) (if 0 < x then (1 : ℝ) else -1) x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp only [not_lt.2 hlt.le, ↓reduceIte]
        have heq : (fun y : ℝ => |y|) =ᶠ[𝓝 x] fun y => -y := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact abs_of_neg hy
        exact (hasDerivAt_neg x).congr_of_eventuallyEq heq
      · simp only [hgt, ↓reduceIte]
        have heq : (fun y : ℝ => |y|) =ᶠ[𝓝 x] fun y => y := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact abs_of_pos hy
        exact (hasDerivAt_id x).congr_of_eventuallyEq heq
    have hderiv_J : HasDerivAt (fun y : ℝ => y * (v - g y) - z * |y|)
        ((1 * (v - g x) + x * (0 - g')) - z * (if 0 < x then (1 : ℝ) else -1)) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_const x v).sub hg)).sub (hderiv_abs.const_mul z)
    have hzero := hJmax.hasDerivAt_eq_zero hderiv_J
    have hfoc : v - g x = z * (if 0 < x then (1 : ℝ) else -1) + x * g' := by linarith
    have habs_mul : x * (if 0 < x then (1 : ℝ) else -1) = |x| := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [not_lt.2 hlt.le, abs_of_neg hlt]
      · simp [hgt, abs_of_pos hgt]
    have hval : x * (v - g x) - z * |x| = x ^ 2 * g' := by
      rw [hfoc]
      calc x * (z * (if 0 < x then (1 : ℝ) else -1) + x * g') - z * |x|
          = z * (x * (if 0 < x then (1 : ℝ) else -1)) + x ^ 2 * g' - z * |x| := by ring
        _ = z * |x| + x ^ 2 * g' - z * |x| := by rw [habs_mul]
        _ = x ^ 2 * g' := by ring
    have h0 := hmax 0
    simp only [zero_mul, abs_zero, mul_zero, sub_self] at h0
    have hg'_nn : 0 ≤ g' := by
      have : 0 ≤ x ^ 2 * g' := by linarith
      exact nonneg_of_mul_nonneg_right this (sq_pos_of_ne_zero hx)
    exact ⟨hfoc, hg'_nn, hval⟩
  · intro hx; subst hx
    have hcont : ContinuousAt g 0 := hg.continuousAt
    rw [abs_le]
    constructor
    · by_contra hlt; push Not at hlt
      have htend : Tendsto (fun t : ℝ => g t) (𝓝 0) (𝓝 (g 0)) := hcont.tendsto
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), v + z < g t :=
        htend.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hmem : dist (-(δ / 2)) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
      have hgt : v + z < g (-(δ / 2)) := hball hmem
      have hm := hmax (-(δ / 2))
      simp only [zero_mul, abs_zero, mul_zero, sub_self, abs_neg,
        abs_of_pos (show 0 < δ / 2 by linarith)] at hm
      nlinarith
    · by_contra hlt; push Not at hlt
      have htend : Tendsto (fun t : ℝ => g t) (𝓝 0) (𝓝 (g 0)) := hcont.tendsto
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g t < v - z :=
        htend.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hmem : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      have hgt : g (δ / 2) < v - z := hball hmem
      have hm := hmax (δ / 2)
      simp only [zero_mul, abs_zero, mul_zero, sub_self,
        abs_of_pos (show 0 < δ / 2 by linarith)] at hm
      nlinarith

/-- **`T-lem:kfb_foc` (ii), pointwise**. -/
theorem lem_kfb_foc_ii_pt {g : ℝ → ℝ} {g' v x z : ℝ} (hz : 0 < z)
    (hg : HasDerivAt g g' x)
    (hmax : ∀ y : ℝ, y * (v - g y) - z * |y| ≤ x * (v - g x) - z * |x|) :
    let αχ := if x ≠ 0 then g' else 0
    |v - g x| ≤ z + |x| * αχ ∧
    x * (v - g x) = z * |x| + x ^ 2 * αχ ∧
    z * |x| ≤ x * (v - g x) := by
  intro αχ
  obtain ⟨hne, hzero⟩ := lem_kfb_foc_pt hz hg hmax
  by_cases hx : x = 0
  · subst hx
    simp only [αχ, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_mul, abs_zero]
    exact ⟨hzero rfl, trivial, le_rfl⟩
  · obtain ⟨hfoc, hnn, _hval⟩ := hne hx
    have hαχ : αχ = g' := by simp [αχ, hx]
    rw [hαχ]
    refine ⟨?_, by linarith, by nlinarith [sq_nonneg x]⟩
    rw [hfoc]
    have hsign_abs : |z * (if 0 < x then (1 : ℝ) else -1)| = z := by
      split_ifs <;> simp [abs_of_pos hz]
    calc |z * (if 0 < x then (1 : ℝ) else -1) + x * g'|
        ≤ |z * (if 0 < x then (1 : ℝ) else -1)| + |x * g'| := abs_add_le _ _
      _ = z + |x| * g' := by rw [hsign_abs, abs_mul, abs_of_nonneg hnn]

/-- **`T-lem:kfb_foc`** for a common-randomisation equilibrium `CommonEq`. -/
theorem lem_kfb_foc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) (i : Fin N) :
    let μ := muOf P eq.V eq.X
    let u := uOf μ eq.V eq.X
    let a := aOf μ eq.X
    ∀ᵐ ω ∂P,
      (eq.X i ω ≠ 0 →
        u ω = z * (if 0 < eq.X i ω then (1 : ℝ) else -1) + eq.X i ω * a ω ∧
        0 ≤ a ω ∧
        eq.X i ω * u ω - z * |eq.X i ω| = eq.X i ω ^ 2 * a ω) ∧
      (eq.X i ω = 0 → |u ω| ≤ z) ∧
      |u ω| ≤ z + |eq.X i ω| * (if eq.X i ω ≠ 0 then a ω else 0) ∧
      eq.X i ω * u ω = z * |eq.X i ω| + eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) ∧
      z * |eq.X i ω| ≤ eq.X i ω * u ω := by
  intro μ u a
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  filter_upwards [eq.hopt i] with ω hω
  set g : ℝ → ℝ := fun y => pbar μ (y + otherX eq.X i ω)
  have hg : HasDerivAt g (a ω) (eq.X i ω) := by
    have hsum : eq.X i ω + otherX eq.X i ω = aggX eq.X ω := by unfold otherX; ring
    have hd : HasDerivAt (fun y => y + otherX eq.X i ω) 1 (eq.X i ω) :=
      (hasDerivAt_id _).add_const _
    have hp : HasDerivAt (pbar μ) (pbard μ (aggX eq.X ω)) (eq.X i ω + otherX eq.X i ω) := by
      rw [hsum]; exact hasDerivAt_pbar μ hVμ (aggX eq.X ω)
    have hcomp := HasDerivAt.comp (eq.X i ω) hp hd
    exact hcomp.congr_deriv (by simp [a, aOf])
  have hmax : ∀ y : ℝ, y * (eq.V ω - g y) - z * |y| ≤
      eq.X i ω * (eq.V ω - g (eq.X i ω)) - z * |eq.X i ω| := fun y => by
    have := hω y
    have hsum : eq.X i ω + otherX eq.X i ω = aggX eq.X ω := by unfold otherX; ring
    dsimp only [g]; rw [hsum]; exact this
  have h1 : (eq.X i ω ≠ 0 → u ω = z * (if 0 < eq.X i ω then (1 : ℝ) else -1) + eq.X i ω * a ω ∧
      0 ≤ a ω ∧ eq.X i ω * u ω - z * |eq.X i ω| = eq.X i ω ^ 2 * a ω) ∧
      (eq.X i ω = 0 → |u ω| ≤ z) := by
    have h1 := lem_kfb_foc_pt eq.hz hg hmax
    have hsum : eq.X i ω + otherX eq.X i ω = aggX eq.X ω := by unfold otherX; ring
    have hgx : eq.V ω - g (eq.X i ω) = u ω := by dsimp only [g, u, uOf]; rw [hsum]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := h1.1 hx; rwa [hgx] at this
    · have := h1.2 hx; rw [← hgx, hx]; exact this
  have h2 := lem_kfb_foc_ii_pt eq.hz hg hmax
  have hsum : eq.X i ω + otherX eq.X i ω = aggX eq.X ω := by unfold otherX; ring
  have hgx : eq.V ω - g (eq.X i ω) = u ω := by dsimp only [g, u, uOf]; rw [hsum]
  dsimp only at h2
  rw [hgx] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2⟩

/-! ### Part 3: Profit identities (`T-lem:kfb_prof`) and upper bound (`T-thm:kfb_upper`) -/

/-- Orthogonal projection bound `eq:kfb_proj` for any joint law `μ` with `V ~ N(0, 1)`. -/
theorem lem_kfb_proj (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    let w := wVal μ
    Integrable (fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) ^ 2) μ ∧
    Integrable (fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2) μ ∧
    Integrable (fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2)) μ ∧
    (∫ vx, vx.1 * (vx.1 - pbar μ vx.2) ∂μ = w) ∧
    (∫ vx, (vx.1 - pbar μ vx.2) ^ 2 ∂μ + ∫ vx, pbard μ vx.2 ^ 2 ∂μ ≤ w) ∧
    (∫ vx, |pbard μ vx.2| ∂μ ≤ √(∫ vx, pbard μ vx.2 ^ 2 ∂μ)) ∧
    (∫ vx, pbard μ vx.2 ^ 2 ∂μ ≤ w * (1 - w)) ∧
    (∫ vx, pbard μ vx.2 ∂μ = lVal μ) := by
  intro w
  have hE := bayesP_EG μ hV
  have hpc := pbar_cont μ hV
  have hac := pbard_cont μ hV
  have hPm : Measurable (pbar μ) := hpc.measurable
  have hAm : Measurable (pbard μ) := hac.measurable
  have hbp_m : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  -- `V ∈ L²(μ)`
  have hV2_gam : Integrable (fun v : ℝ => v ^ 2) gam :=
    by simpa [pow_two] using (V77KyleU.EG.id.mul V77KyleU.EG.id).integrable
  have hV2_μ : Integrable (fun vx : ℝ × ℝ => vx.1 ^ 2) μ := by
    have h := hV2_gam; rw [← hV] at h
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h
  have hV2_val : ∫ vx : ℝ × ℝ, vx.1 ^ 2 ∂μ = 1 := by
    have h := integral_map (μ := μ) (φ := Prod.fst) (f := fun v : ℝ => v ^ 2)
      measurable_fst.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable
    rw [hV] at h
    change ∫ v : ℝ, v ^ 2 ∂gam = ∫ vx : ℝ × ℝ, vx.1 ^ 2 ∂μ at h
    rw [← h, V77KyleU.integral_sq_gam]
  -- `p(Y) ∈ L²(jointLaw μ)` and `(V - p(Y))² ∈ L¹(jointLaw μ)`
  have hp2_int : Integrable (fun ω : (ℝ × ℝ) × ℝ => bayesP μ (ω.1.2 + ω.2) ^ 2) (jointLaw μ) :=
    bayesP_sq_int μ hV
  have hVP_int : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) := by
    refine ((hV2_μ.comp_fst gam).add hp2_int).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    change |ω.1.1| * |bayesP μ (ω.1.2 + ω.2)| ≤ ω.1.1 ^ 2 + bayesP μ (ω.1.2 + ω.2) ^ 2
    nlinarith [sq_nonneg (|ω.1.1| - |bayesP μ (ω.1.2 + ω.2)|), sq_abs ω.1.1,
      sq_abs (bayesP μ (ω.1.2 + ω.2))]
  have hUP_int : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.2 * bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) := by
    refine ((hV2_gam.comp_snd μ).add hp2_int).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    change |ω.2| * |bayesP μ (ω.1.2 + ω.2)| ≤ ω.2 ^ 2 + bayesP μ (ω.1.2 + ω.2) ^ 2
    nlinarith [sq_nonneg (|ω.2| - |bayesP μ (ω.1.2 + ω.2)|), sq_abs ω.2,
      sq_abs (bayesP μ (ω.1.2 + ω.2))]
  have hdiff2_int : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
      (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) ^ 2) (jointLaw μ) := by
    have e : (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) ^ 2) =
        fun ω => (ω.1.1 ^ 2 - 2 * (ω.1.1 * bayesP μ (ω.1.2 + ω.2))) + bayesP μ (ω.1.2 + ω.2) ^ 2 := by
      ext ω; ring
    rw [e]
    exact ((hV2_μ.comp_fst gam).sub (hVP_int.const_mul 2)).add hp2_int
  have hR_int : Integrable (fun vx : ℝ × ℝ => ∫ u, (vx.1 - bayesP μ (vx.2 + u)) ^ 2 ∂gam) μ :=
    hdiff2_int.integral_prod_left
  -- Pointwise Bessel inequality: for fixed `(v, x)`, projecting `v - p(x + U)` onto `{1, U}`
  have hbessel : ∀ vx : ℝ × ℝ,
      (vx.1 - pbar μ vx.2) ^ 2 + pbard μ vx.2 ^ 2 ≤ ∫ u, (vx.1 - bayesP μ (vx.2 + u)) ^ 2 ∂gam := by
    intro vx
    set f : ℝ → ℝ := fun u => vx.1 - bayesP μ (vx.2 + u)
    have hfE : V77KyleU.EG f := (V77KyleU.EG.const vx.1).sub (hE.shift vx.2)
    set m : ℝ := vx.1 - pbar μ vx.2
    set A : ℝ := -pbard μ vx.2
    have hm_eq : ∫ u, f u ∂gam = m := by
      dsimp only [f, m]
      rw [integral_sub (integrable_const _) (hE.shift vx.2).integrable]
      simp [pbar]
    have hA_eq : ∫ u, u * f u ∂gam = A := by
      dsimp only [f, A]
      have e : (fun u => u * (vx.1 - bayesP μ (vx.2 + u))) =
          fun u => vx.1 * u - u * bayesP μ (vx.2 + u) := by ext u; ring
      rw [e, integral_sub (V77KyleU.EG.id.integrable.const_mul _)
          (V77KyleU.EG.id.mul (hE.shift vx.2)).integrable,
        integral_const_mul, V77KyleU.integral_id_gam, mul_zero, zero_sub]
      rfl
    have i1 : Integrable (fun u => f u ^ 2) gam := by simpa [pow_two] using (hfE.mul hfE).integrable
    have i2 : Integrable (fun u => 2 * m * f u) gam := hfE.integrable.const_mul _
    have i3 : Integrable (fun u => 2 * A * (u * f u)) gam := (V77KyleU.EG.id.mul hfE).integrable.const_mul _
    have i4 : Integrable (fun u : ℝ => A ^ 2 * u ^ 2) gam := hV2_gam.const_mul _
    have i5 : Integrable (fun u : ℝ => 2 * m * A * u) gam := V77KyleU.EG.id.integrable.const_mul _
    have h0 : 0 ≤ ∫ u, (f u - m - A * u) ^ 2 ∂gam := integral_nonneg fun u => sq_nonneg _
    have e : (fun u => (f u - m - A * u) ^ 2) =
        fun u => (((f u ^ 2 - 2 * m * f u) - 2 * A * (u * f u)) + A ^ 2 * u ^ 2 + 2 * m * A * u) + m ^ 2 := by
      ext u; ring
    have h12 : Integrable (fun u => f u ^ 2 - 2 * m * f u) gam := i1.sub i2
    have h123 : Integrable (fun u => f u ^ 2 - 2 * m * f u - 2 * A * (u * f u)) gam := h12.sub i3
    have h1234 : Integrable (fun u => f u ^ 2 - 2 * m * f u - 2 * A * (u * f u) + A ^ 2 * u ^ 2) gam := h123.add i4
    have h12345 : Integrable (fun u => f u ^ 2 - 2 * m * f u - 2 * A * (u * f u) + A ^ 2 * u ^ 2 + 2 * m * A * u) gam := h1234.add i5
    rw [e, integral_add h12345 (integrable_const _),
      integral_add h1234 i5,
      integral_add h123 i4,
      integral_sub h12 i3,
      integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hm_eq, hA_eq, V77KyleU.integral_sq_gam, V77KyleU.integral_id_gam] at h0
    simp only [integral_const, probReal_univ, one_smul, mul_one, mul_zero, add_zero] at h0
    have hA2 : A ^ 2 = pbard μ vx.2 ^ 2 := by dsimp only [A]; ring
    linarith
  have hu2_int : Integrable (fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) ^ 2) μ :=
    hR_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (Eventually.of_forall fun vx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        linarith [hbessel vx, sq_nonneg (pbard μ vx.2)])
  have ha2_int : Integrable (fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2) μ :=
    hR_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (Eventually.of_forall fun vx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        linarith [hbessel vx, sq_nonneg (vx.1 - pbar μ vx.2)])
  have hproj : ∫ vx, (vx.1 - pbar μ vx.2) ^ 2 ∂μ + ∫ vx, pbard μ vx.2 ^ 2 ∂μ ≤ w := by
    have hm : ∫ vx, ((vx.1 - pbar μ vx.2) ^ 2 + pbard μ vx.2 ^ 2) ∂μ ≤
        ∫ vx, ∫ u, (vx.1 - bayesP μ (vx.2 + u)) ^ 2 ∂gam ∂μ :=
      integral_mono (hu2_int.add ha2_int) hR_int hbessel
    rw [integral_add hu2_int ha2_int] at hm
    have heq : ∫ vx, ∫ u, (vx.1 - bayesP μ (vx.2 + u)) ^ 2 ∂gam ∂μ = w :=
      (integral_prod _ hdiff2_int).symm
    linarith
  have hVu_int : Integrable (fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2)) μ := by
    refine (hV2_μ.add hu2_int).mono' (by fun_prop) (Eventually.of_forall fun vx => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|vx.1| - |vx.1 - pbar μ vx.2|), sq_abs vx.1,
      sq_abs (vx.1 - pbar μ vx.2)]
  have hVu_eq_w : ∫ vx, vx.1 * (vx.1 - pbar μ vx.2) ∂μ = w := by
    have hV_p_int : Integrable (fun vx : ℝ × ℝ => vx.1 * pbar μ vx.2) μ := by
      have : (fun vx : ℝ × ℝ => vx.1 * pbar μ vx.2) =
          fun vx => vx.1 ^ 2 - vx.1 * (vx.1 - pbar μ vx.2) := by ext vx; ring
      rw [this]; exact hV2_μ.sub hVu_int
    have hprod_eq : ∫ vx, vx.1 * pbar μ vx.2 ∂μ =
        ∫ ω, ω.1.1 * bayesP μ (ω.1.2 + ω.2) ∂(jointLaw μ) := by
      rw [integral_prod _ hVP_int]
      congr 1; ext vx
      dsimp only
      rw [integral_const_mul]; rfl
    have horth : ∫ ω, ω.1.1 * bayesP μ (ω.1.2 + ω.2) ∂(jointLaw μ) = qVal μ :=
      bayesP_orth μ hV
    have hq_eq : w = 1 - qVal μ := by
      have h := kin_w_eq_one_sub_q (P := jointLaw μ)
        (hV2_μ.comp_fst gam) hp2_int hVP_int
        (by rw [integral_prod _ (hV2_μ.comp_fst gam)]; simp [hV2_val])
        horth
      exact h
    have e : (fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2)) =
        fun vx => vx.1 ^ 2 - vx.1 * pbar μ vx.2 := by ext vx; ring
    rw [e, integral_sub hV2_μ hV_p_int, hV2_val, hprod_eq, horth, hq_eq]
  have hw_sq_le : w ^ 2 ≤ ∫ vx, (vx.1 - pbar μ vx.2) ^ 2 ∂μ := by
    have hcs := V77KyleFeeBounds.weighted_cs μ (g := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simpa using hV2_μ) (by simpa using hu2_int) (by simpa using hVu_int)
    simp only [mul_one] at hcs
    rw [hVu_eq_w, hV2_val, Real.sqrt_one, one_mul] at hcs
    have hw_nn : 0 ≤ w := (kin_w_mem_Icc μ hV).1
    have hsq := mul_self_le_mul_self hw_nn hcs
    rwa [← sq, Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  have ha2_le : ∫ vx, pbard μ vx.2 ^ 2 ∂μ ≤ w * (1 - w) := by linarith
  have ha_abs_le : ∫ vx, |pbard μ vx.2| ∂μ ≤ √(∫ vx, pbard μ vx.2 ^ 2 ∂μ) := by
    have ha_abs_int : Integrable (fun vx : ℝ × ℝ => |pbard μ vx.2|) μ :=
      ((integrable_const (1 : ℝ)).add ha2_int).mono' (by fun_prop)
        (Eventually.of_forall fun vx => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (|pbard μ vx.2| - 1), sq_abs (pbard μ vx.2)])
    have hcs := V77KyleFeeBounds.weighted_cs μ (f := fun _ => (1 : ℝ))
      (h := fun vx => |pbard μ vx.2|) (g := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp) (by simpa [sq_abs] using ha2_int) (by simpa using ha_abs_int)
    simpa [sq_abs] using hcs
  have ha_eq_l : ∫ vx, pbard μ vx.2 ∂μ = lVal μ := by
    unfold lVal
    exact (integral_prod _ hUP_int).symm
  exact ⟨hu2_int, ha2_int, hVu_int, hVu_eq_w, hproj, ha_abs_le, ha2_le, ha_eq_l⟩

/-- Orthogonality of `V - p(Y)` to any bounded measurable function `g(Y)`. -/
private lemma bayesP_orth_bdd (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hgb : ∀ y, |g y| ≤ C) :
    ∫ ω, (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * g (ω.1.2 + ω.2) ∂(jointLaw μ) = 0 := by
  have hbp_m : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  have hV_μ : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) (jointLaw μ) := by
    have h : Integrable (fun v : ℝ => v) (μ.map Prod.fst) := by
      rw [hV]; exact V77KyleU.EG.id.integrable
    exact ((integrable_map_measure (f := Prod.fst) (g := fun v : ℝ => v)
      measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).1 h).comp_fst gam
  have hp_μ : Integrable (fun ω : (ℝ × ℝ) × ℝ => bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) :=
    ((integrable_const (1 : ℝ)).add (bayesP_sq_int μ hV)).mono'
      (hbp_m.comp (measurable_snd.comp measurable_fst |>.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|bayesP μ (ω.1.2 + ω.2)| - 1),
          sq_abs (bayesP μ (ω.1.2 + ω.2))])
  have hi : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
      (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * g (ω.1.2 + ω.2)) (jointLaw μ) :=
    (hV_μ.sub hp_μ).mul_bdd (c := C)
      (hg.comp (measurable_snd.comp measurable_fst |>.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hgb _)
  set T : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun ω => (ω.1, ω.1.2 + ω.2)
  set w : (ℝ × ℝ) × ℝ → ℝ := fun p => (√(2 * Real.pi))⁻¹ * Real.exp (-((p.2 - p.1.2) ^ 2 / 2))
  have hT : Measurable T := by fun_prop
  have hw_nn : ∀ p, 0 ≤ w p := fun p => by dsimp only [w]; positivity
  have hw_m : Measurable w := by dsimp only [w]; fun_prop
  have hlaw : (jointLaw μ).map T =
      (μ.prod (volume : Measure ℝ)).withDensity fun p => ENNReal.ofReal (w p) := by
    refine Measure.ext_of_lintegral _ fun F hFm => ?_
    have hl := lintegral_map (μ := jointLaw μ) hFm hT
    have hr := lintegral_withDensity_eq_lintegral_mul (μ.prod volume) hw_m.ennreal_ofReal hFm
    rw [hl, hr]
    change ∫⁻ ω, F (T ω) ∂(μ.prod gam) =
      ∫⁻ p, ENNReal.ofReal (w p) * F p ∂(μ.prod volume)
    rw [lintegral_prod (fun ω => F (T ω)) (hFm.comp hT).aemeasurable,
        lintegral_prod (fun p => ENNReal.ofReal (w p) * F p) (hw_m.ennreal_ofReal.mul hFm).aemeasurable]
    congr 1; ext vx
    have hFv : Measurable fun y => F (vx, y) := hFm.comp (measurable_const.prodMk measurable_id)
    have hshift : ∫⁻ u, F (vx, vx.2 + u) ∂gam = ∫⁻ y, F (vx, y) ∂(gam.map fun u => vx.2 + u) :=
      (lintegral_map hFv (by fun_prop)).symm
    change ∫⁻ u, F (vx, vx.2 + u) ∂gam = ∫⁻ y, ENNReal.ofReal (w (vx, y)) * F (vx, y) ∂volume
    rw [hshift, gaussianReal_map_const_add,
        gaussianReal_of_var_ne_zero (0 + vx.2) one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hFv]
    congr 1; ext y
    change gaussianPDF (0 + vx.2) 1 y * F (vx, y) = ENNReal.ofReal (w (vx, y)) * F (vx, y)
    congr 1
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, zero_add, mul_one, neg_div, w]
  set F : (ℝ × ℝ) × ℝ → ℝ := fun p => (p.1.1 - bayesP μ p.2) * g p.2
  have hF : Measurable F := ((measurable_fst.comp measurable_fst).sub (hbp_m.comp measurable_snd)).mul
    (hg.comp measurable_snd)
  have hi' : Integrable (fun p : (ℝ × ℝ) × ℝ => w p * F p) (μ.prod volume) := by
    have h1 := (integrable_map_measure (f := T) (g := F) hF.aestronglyMeasurable hT.aemeasurable).2 hi
    rw [hlaw, integrable_withDensity_iff_integrable_smul' hw_m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    exact h1.congr (Eventually.of_forall fun p => by
      simp only [ENNReal.toReal_ofReal (hw_nn p), smul_eq_mul])
  change ∫ ω, F (T ω) ∂(jointLaw μ) = 0
  rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable, hlaw,
      integral_withDensity_eq_integral_toReal_smul hw_m.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun p : (ℝ × ℝ) × ℝ => (ENNReal.ofReal (w p)).toReal • F p) = fun p => w p * F p := by
    ext p; rw [ENNReal.toReal_ofReal (hw_nn p), smul_eq_mul]
  rw [hrew, integral_prod_symm _ hi']
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have hden_int : Integrable (fun vx : ℝ × ℝ => Real.exp (-((y - vx.2) ^ 2 / 2))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun vx => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (y - vx.2)]))
  have hnum_int : Integrable (fun vx : ℝ × ℝ => vx.1 * Real.exp (-((y - vx.2) ^ 2 / 2))) μ := by
    have hV1 : Integrable (fun vx : ℝ × ℝ => |vx.1|) μ := by
      have h : Integrable (fun v : ℝ => |v|) (μ.map Prod.fst) := by
        rw [hV]; exact V77KyleU.EG.id.integrable.abs
      exact (integrable_map_measure (f := Prod.fst) (g := fun v : ℝ => |v|)
        (by fun_prop) measurable_fst.aemeasurable).1 h
    exact hV1.mono' (by fun_prop) (Eventually.of_forall fun vx => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (y - vx.2)])))
  have e : (fun vx : ℝ × ℝ => w (vx, y) * F (vx, y)) =
      fun vx => ((√(2 * Real.pi))⁻¹ * g y) *
        (vx.1 * Real.exp (-((y - vx.2) ^ 2 / 2)) -
          bayesP μ y * Real.exp (-((y - vx.2) ^ 2 / 2))) := by
    ext vx; dsimp only [w, F]; ring
  dsimp only
  rw [e, integral_const_mul, integral_sub hnum_int (hden_int.const_mul _), integral_const_mul]
  change _ * (bayesNum μ y - bayesP μ y * bayesDen μ y) = 0
  unfold bayesP
  rw [div_mul_cancel₀ _ (V77KinIdentities.bayesDen_pos μ y).ne', sub_self, mul_zero]

/-- `E[V - p̄(X)] = 0` for any common-randomisation equilibrium. -/
private lemma integral_uOf_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    ∫ ω, uOf (muOf P eq.V eq.X) eq.V eq.X ω ∂P = 0 := by
  set μ := muOf P eq.V eq.X
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
    eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
  have hpc := pbar_cont μ hVμ
  have hbp_m : Measurable (bayesP μ) := (bayesP_cont μ hVμ).measurable
  have h1 : ∫ ω, uOf μ eq.V eq.X ω ∂P = ∫ vx, (vx.1 - pbar μ vx.2) ∂μ := by
    have hm := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => vx.1 - pbar μ vx.2)
      hT_meas.aemeasurable (measurable_fst.sub (hpc.measurable.comp measurable_snd)).aestronglyMeasurable
    exact hm.symm
  rw [h1]
  have hV_int : Integrable (fun vx : ℝ × ℝ => vx.1) μ := by
    have h : Integrable (fun v : ℝ => v) (μ.map Prod.fst) := by
      rw [hVμ]; exact V77KyleU.EG.id.integrable
    exact (integrable_map_measure (f := Prod.fst) (g := fun v : ℝ => v)
      measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).1 h
  have hV2 : Integrable (fun vx : ℝ × ℝ => vx.1 ^ 2) μ := by
    have h : Integrable (fun v : ℝ => v ^ 2) (μ.map Prod.fst) := by
      rw [hVμ]; simpa [pow_two] using (V77KyleU.EG.id.mul V77KyleU.EG.id).integrable
    exact (integrable_map_measure (f := Prod.fst) (g := fun v : ℝ => v ^ 2)
      (by fun_prop) measurable_fst.aemeasurable).1 h
  have hp2 : Integrable (fun vx : ℝ × ℝ => pbar μ vx.2 ^ 2) μ :=
    (((lem_kfb_proj μ hVμ).1.add hV2).const_mul 2).mono'
      ((hpc.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun vx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simp only [Pi.mul_apply, Pi.add_apply]
        nlinarith [sq_nonneg ((vx.1 - pbar μ vx.2) + vx.1)])
  have hp_int : Integrable (fun vx : ℝ × ℝ => pbar μ vx.2) μ :=
    ((integrable_const (1 : ℝ)).add hp2).mono'
      (hpc.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun vx => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|pbar μ vx.2| - 1), sq_abs (pbar μ vx.2)])
  have hV_0 : ∫ vx : ℝ × ℝ, vx.1 ∂μ = 0 := by
    have h := integral_map (μ := μ) (φ := Prod.fst) (f := id)
      measurable_fst.aemeasurable measurable_id.aestronglyMeasurable
    rw [hVμ] at h; simpa [V77KyleU.integral_id_gam] using h.symm
  have hp_J : Integrable (fun ω : (ℝ × ℝ) × ℝ => bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) :=
    ((integrable_const (1 : ℝ)).add (bayesP_sq_int μ hVμ)).mono'
      (hbp_m.comp (measurable_snd.comp measurable_fst |>.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|bayesP μ (ω.1.2 + ω.2)| - 1), sq_abs (bayesP μ (ω.1.2 + ω.2))])
  have horth_1 := bayesP_orth_bdd μ hVμ (g := fun _ => (1 : ℝ)) measurable_const 1 (fun _ => by norm_num)
  simp only [mul_one] at horth_1
  rw [integral_sub (hV_int.comp_fst gam) hp_J] at horth_1
  have hV_J : ∫ ω : (ℝ × ℝ) × ℝ, ω.1.1 ∂(jointLaw μ) = 0 := by
    rw [integral_prod _ (hV_int.comp_fst gam)]; simp [hV_0]
  have hp_0 : ∫ vx : ℝ × ℝ, pbar μ vx.2 ∂μ = 0 := by
    rw [show ∫ vx : ℝ × ℝ, pbar μ vx.2 ∂μ = ∫ ω, bayesP μ (ω.1.2 + ω.2) ∂(jointLaw μ) from
      (integral_prod _ hp_J).symm]
    linarith
  rw [integral_sub hV_int hp_int, hV_0, hp_0, sub_zero]

/-- **`T-lem:kfb_prof`** for a common-randomisation equilibrium `CommonEq`. -/
theorem lem_kfb_prof {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    let μ := muOf P eq.V eq.X
    let u := uOf μ eq.V eq.X
    let a := aOf μ eq.X
    let w := wVal μ
    (∀ i, Integrable (fun ω => eq.X i ω * u ω) P) ∧
    (∀ i, Integrable (eq.X i) P) ∧
    Integrable (fun ω => aggX eq.X ω * u ω) P ∧
    Integrable a P ∧
    (∀ i, Integrable (fun ω => eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0)) P) ∧
    (∫ ω, aggX eq.X ω * u ω ∂P = ∫ ω, a ω ∂P) ∧
    (∫ ω, a ω ∂P = lVal μ) ∧
    (∫ ω, aggX eq.X ω * u ω ∂P =
      z * ∑ i : Fin N, ∫ ω, |eq.X i ω| ∂P +
      ∑ i : Fin N, ∫ ω, eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) ∂P) ∧
    (∫ ω, eq.V ω * u ω ∂P = w) ∧
    (∫ ω, u ω ^ 2 ∂P + ∫ ω, a ω ^ 2 ∂P ≤ w) ∧
    (∫ ω, |a ω| ∂P ≤ √w) ∧
    (∫ ω, a ω ∂P ≤ √(w * (1 - w))) := by
  intro μ u a w
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  have hE := bayesP_EG μ hVμ
  have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
    eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
  have hX_m := aggX_meas eq.hX_meas
  have hpc := pbar_cont μ hVμ
  have hac := pbard_cont μ hVμ
  have hu_m : Measurable u := eq.hV_meas.sub (hpc.measurable.comp hX_m)
  have ha_m : Measurable a := hac.measurable.comp hX_m
  obtain ⟨hu2_μ, ha2_μ, hVu_μ, hVu_eq, hproj_μ, ha_abs_μ, ha2_le_μ, ha_eq_l⟩ :=
    lem_kfb_proj μ hVμ
  have hu2_P : Integrable (fun ω => u ω ^ 2) P :=
    (integrable_map_measure (by fun_prop) hT_meas.aemeasurable).1 hu2_μ
  have ha2_P : Integrable (fun ω => a ω ^ 2) P :=
    (integrable_map_measure (by fun_prop) hT_meas.aemeasurable).1 ha2_μ
  have hu_P : Integrable u P :=
    ((integrable_const (1 : ℝ)).add hu2_P).mono' hu_m.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|u ω| - 1), sq_abs (u ω)])
  have ha_P : Integrable a P :=
    ((integrable_const (1 : ℝ)).add ha2_P).mono' ha_m.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|a ω| - 1), sq_abs (a ω)])
  -- FOC for every trader
  have hfoc_all : ∀ᵐ ω ∂P, ∀ i : Fin N, z * |eq.X i ω| ≤ eq.X i ω * u ω :=
    ae_all_iff.2 fun i => (lem_kfb_foc eq i).mono fun ω h => h.2.2.2.2
  have hfoc_eq : ∀ᵐ ω ∂P, ∀ i : Fin N,
      eq.X i ω * u ω = z * |eq.X i ω| + eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) :=
    ae_all_iff.2 fun i => (lem_kfb_foc eq i).mono fun ω h => h.2.2.2.1
  have hXu_nn : ∀ᵐ ω ∂P, 0 ≤ aggX eq.X ω * u ω := by
    filter_upwards [hfoc_all] with ω h
    have : aggX eq.X ω * u ω = ∑ i : Fin N, eq.X i ω * u ω := by
      unfold aggX; rw [Finset.sum_mul]
    rw [this]
    exact Finset.sum_nonneg fun i _ => le_trans (mul_nonneg eq.hz.le (abs_nonneg _)) (h i)
  -- Truncation `ĥ_R(t) = Pb (tr R) t`
  set gh : ℕ → ℝ → ℝ := fun n => V77KyleU.Pb (V77KyleU.tr n)
  have gh_m : ∀ n, Measurable (gh n) := fun n =>
    (V77KyleU.Pb_cont (V77KyleU.tr_EG (Nat.cast_nonneg n))).measurable
  have gh_mono : ∀ n, Monotone (gh n) := fun n s t hst =>
    integral_mono ((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift s).integrable
      ((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift t).integrable
      fun u => V77KyleU.tr_mono n (by linarith)
  have gh_zero : ∀ n, gh n 0 = 0 := by
    intro n
    have h1 : ∫ v, V77KyleU.tr n (-v) ∂gam = ∫ v, V77KyleU.tr n v ∂gam := by
      have h2 : gam.map Neg.neg = gam := by rw [gaussianReal_map_neg, neg_zero]
      conv_rhs => rw [← h2]
      rw [integral_map (by fun_prop) (V77KyleU.tr_meas _).aestronglyMeasurable]
    simp only [V77KyleU.tr_neg (Nat.cast_nonneg n), integral_neg] at h1
    change ∫ v, V77KyleU.tr n (0 + v) ∂gam = 0
    simp only [zero_add]; linarith
  have gh_bdd : ∀ n x, |gh n x| ≤ n := by
    intro n x
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have := integral_mono ((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift x).integrable.norm
      (integrable_const (n : ℝ)) (fun v => V77KyleU.tr_abs (Nat.cast_nonneg n) (x + v))
    simpa using this
  have gh_le_abs : ∀ n x, |gh n x| ≤ |x| := by
    intro n x
    have htr_lip : ∀ s t : ℝ, |V77KyleU.tr n s - V77KyleU.tr n t| ≤ |s - t| := by
      intro s t
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      unfold V77KyleU.tr
      rcases max_cases (-(n : ℝ)) (min n s) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases (n : ℝ) s with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases max_cases (-(n : ℝ)) (min n t) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases min_cases (n : ℝ) t with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rw [h1, h3] <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le (s - t), le_abs_self (s - t)]
    have h2 : ∫ v, V77KyleU.tr n (x + v) ∂gam =
        ∫ v, (V77KyleU.tr n (x + v) - V77KyleU.tr n v) ∂gam := by
      rw [integral_sub ((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift x).integrable
          (V77KyleU.tr_EG (Nat.cast_nonneg n)).integrable]
      have hz0 : ∫ v, V77KyleU.tr n v ∂gam = 0 := by simpa [gh, V77KyleU.Pb] using gh_zero n
      rw [hz0, sub_zero]
    rw [show gh n x = ∫ v, V77KyleU.tr n (x + v) ∂gam from rfl, h2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have := integral_mono (((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift x).sub
        (V77KyleU.tr_EG (Nat.cast_nonneg n))).integrable.norm (integrable_const |x|)
      (fun v => by simpa using htr_lip (x + v) v)
    simpa using this
  have gh_tendsto : ∀ x : ℝ, Tendsto (fun n : ℕ => gh n x) atTop (𝓝 x) := by
    intro x
    have hq : ∫ v, (x + v) ∂gam = x := by
      rw [integral_add (integrable_const _) V77KyleU.EG.id.integrable, V77KyleU.integral_id_gam]
      simp
    conv => rhs; rw [← hq]
    refine tendsto_integral_of_dominated_convergence (fun v => |x + v|)
      (fun n => ((V77KyleU.tr_meas n).comp (by fun_prop : Measurable fun v => x + v)).aestronglyMeasurable)
      ((V77KyleU.EG.const x).add V77KyleU.EG.id).integrable.abs
      (fun n => Eventually.of_forall fun v => V77KyleU.tr_abs' (Nat.cast_nonneg n) _)
      (Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_)
    obtain ⟨n0, hn0⟩ := exists_nat_ge |x + v|
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hle : |x + v| ≤ n := hn0.trans (by exact_mod_cast hn)
    rw [abs_le] at hle
    simp [V77KyleU.tr, min_eq_right hle.2, max_eq_right hle.1]
  -- Truncation identity: `E[u * ĥ_n(X)] = E[p(Y) * (h_n(Y) - ĥ_n(X))]`
  have htrunc_eq : ∀ n : ℕ,
      ∫ ω, u ω * gh n (aggX eq.X ω) ∂P =
      ∫ ω, bayesP μ (ω.1.2 + ω.2) * (V77KyleU.tr n (ω.1.2 + ω.2) - gh n ω.1.2) ∂(jointLaw μ) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hV_μ : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) (jointLaw μ) := by
      have h : Integrable (fun v : ℝ => v) (μ.map Prod.fst) := by
        rw [hVμ]; exact V77KyleU.EG.id.integrable
      exact ((integrable_map_measure (f := Prod.fst) (g := fun v : ℝ => v)
        measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).1 h).comp_fst gam
    have hp_μ : Integrable (fun ω : (ℝ × ℝ) × ℝ => bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) :=
      ((integrable_const (1 : ℝ)).add (bayesP_sq_int μ hVμ)).mono'
        ((bayesP_cont μ hVμ).measurable.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|bayesP μ (ω.1.2 + ω.2)| - 1),
            sq_abs (bayesP μ (ω.1.2 + ω.2))])
    have htr_m := V77KyleU.tr_meas n
    have hp_meas := (bayesP_cont μ hVμ).measurable
    -- Orthogonality: `E[(V - p(Y)) * h_n(Y)] = 0`
    have horth_tr : ∫ ω, (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * V77KyleU.tr n (ω.1.2 + ω.2)
        ∂(jointLaw μ) = 0 :=
      bayesP_orth_bdd μ hVμ htr_m n (V77KyleU.tr_abs hn)
    have hV_tr_int : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * V77KyleU.tr n (ω.1.2 + ω.2))
        (jointLaw μ) :=
      hV_μ.mul_bdd (c := n) (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun ω => V77KyleU.tr_abs hn _)
    have hp_tr_int : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
        bayesP μ (ω.1.2 + ω.2) * V77KyleU.tr n (ω.1.2 + ω.2)) (jointLaw μ) :=
      hp_μ.mul_bdd (c := n) (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun ω => V77KyleU.tr_abs hn _)
    have hV_gh_int : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * gh n ω.1.2) (jointLaw μ) :=
      hV_μ.mul_bdd (c := n) ((gh_m n).comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ω => gh_bdd n _)
    have hp_gh_int : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
        bayesP μ (ω.1.2 + ω.2) * gh n ω.1.2) (jointLaw μ) :=
      hp_μ.mul_bdd (c := n) ((gh_m n).comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ω => gh_bdd n _)
    have hV_tr_eq_gh : ∫ ω, ω.1.1 * V77KyleU.tr n (ω.1.2 + ω.2) ∂(jointLaw μ) =
        ∫ ω, ω.1.1 * gh n ω.1.2 ∂(jointLaw μ) := by
      rw [integral_prod _ hV_tr_int, integral_prod _ hV_gh_int]
      congr 1; ext vx
      dsimp only
      rw [integral_const_mul, integral_const_mul]; simp [gh, V77KyleU.Pb]
    have hlhs : ∫ ω, u ω * gh n (aggX eq.X ω) ∂P =
        ∫ ω, (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * gh n ω.1.2 ∂(jointLaw μ) := by
      have hmap := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
        (f := fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) * gh n vx.2)
        hT_meas.aemeasurable
        ((measurable_fst.sub (hpc.measurable.comp measurable_snd)).mul
          ((gh_m n).comp measurable_snd)).aestronglyMeasurable
      change ∫ ω, (eq.V ω - pbar μ (aggX eq.X ω)) * gh n (aggX eq.X ω) ∂P = _
      rw [← hmap]
      change ∫ vx : ℝ × ℝ, (vx.1 - pbar μ vx.2) * gh n vx.2 ∂μ = _
      have hprod_eq := integral_prod (fun ω : (ℝ × ℝ) × ℝ =>
          (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * gh n ω.1.2)
          ((hV_gh_int.sub hp_gh_int).congr (Eventually.of_forall fun ω => by
            change ω.1.1 * gh n ω.1.2 - bayesP μ (ω.1.2 + ω.2) * gh n ω.1.2 =
              (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * gh n ω.1.2
            ring))
      rw [hprod_eq]
      congr 1; ext vx
      dsimp only
      have h1 : (fun v : ℝ => (vx.1 - bayesP μ (vx.2 + v)) * gh n vx.2) =
          fun v => vx.1 * gh n vx.2 - bayesP μ (vx.2 + v) * gh n vx.2 := by ext v; ring
      have h2 := integral_sub (integrable_const (vx.1 * gh n vx.2))
        ((hE.shift vx.2).integrable.mul_const (gh n vx.2))
      rw [show (∫ v, (vx.1 - bayesP μ (vx.2 + v)) * gh n vx.2 ∂gam) =
            (∫ v, vx.1 * gh n vx.2 ∂gam) - ∫ v, bayesP μ (vx.2 + v) * gh n vx.2 ∂gam by
          rw [h1]; exact h2]
      rw [integral_const, probReal_univ, one_smul, integral_mul_const]
      change (vx.1 - pbar μ vx.2) * gh n vx.2 = vx.1 * gh n vx.2 - pbar μ vx.2 * gh n vx.2
      ring
    rw [hlhs]
    have e1 : (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * gh n ω.1.2) =
        fun ω => ω.1.1 * gh n ω.1.2 - bayesP μ (ω.1.2 + ω.2) * gh n ω.1.2 := by ext ω; ring
    have e2 : (fun ω : (ℝ × ℝ) × ℝ =>
        (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * V77KyleU.tr n (ω.1.2 + ω.2)) =
        fun ω => ω.1.1 * V77KyleU.tr n (ω.1.2 + ω.2) -
          bayesP μ (ω.1.2 + ω.2) * V77KyleU.tr n (ω.1.2 + ω.2) := by ext ω; ring
    have e3 : (fun ω : (ℝ × ℝ) × ℝ =>
        bayesP μ (ω.1.2 + ω.2) * (V77KyleU.tr n (ω.1.2 + ω.2) - gh n ω.1.2)) =
        fun ω => bayesP μ (ω.1.2 + ω.2) * V77KyleU.tr n (ω.1.2 + ω.2) -
          bayesP μ (ω.1.2 + ω.2) * gh n ω.1.2 := by ext ω; ring
    rw [e1, integral_sub hV_gh_int hp_gh_int, e3, integral_sub hp_tr_int hp_gh_int]
    rw [e2, integral_sub hV_tr_int hp_tr_int] at horth_tr
    linarith
  -- Dominated convergence for RHS: `E[p(Y) * (h_n(Y) - ĥ_n(X))] → E[U * p(Y)] = lVal μ`
  have hRHS_tendsto : Tendsto (fun n : ℕ =>
      ∫ ω, bayesP μ (ω.1.2 + ω.2) * (V77KyleU.tr n (ω.1.2 + ω.2) - gh n ω.1.2) ∂(jointLaw μ))
      atTop (𝓝 (lVal μ)) := by
    have hp_m := (bayesP_cont μ hVμ).measurable
    have hp2_int := bayesP_sq_int μ hVμ
    have hU2_int : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) (jointLaw μ) :=
      (by simpa [pow_two] using (V77KyleU.EG.id.mul V77KyleU.EG.id).integrable :
        Integrable (fun u : ℝ => u ^ 2) gam).comp_snd μ
    have hdom_int : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
        |bayesP μ (ω.1.2 + ω.2)| * (|ω.2| + cPlus)) (jointLaw μ) := by
      refine (hp2_int.add ((hU2_int.add (integrable_const (cPlus ^ 2))).const_mul 2)).mono'
        (by fun_prop) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) cPlus_pos.le))]
      simp only [Pi.add_apply, Pi.mul_apply]
      nlinarith [sq_nonneg (|bayesP μ (ω.1.2 + ω.2)| - (|ω.2| + cPlus)),
        sq_nonneg (|ω.2| - cPlus), sq_abs (bayesP μ (ω.1.2 + ω.2)), sq_abs ω.2]
    have htr_lip : ∀ (n : ℕ) (s t : ℝ), |V77KyleU.tr n s - V77KyleU.tr n t| ≤ |s - t| := by
      intro n s t
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      unfold V77KyleU.tr
      rcases max_cases (-(n : ℝ)) (min n s) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases (n : ℝ) s with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases max_cases (-(n : ℝ)) (min n t) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases min_cases (n : ℝ) t with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rw [h1, h3] <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le (s - t), le_abs_self (s - t)]
    refine tendsto_integral_of_dominated_convergence
      (fun ω => |bayesP μ (ω.1.2 + ω.2)| * (|ω.2| + cPlus))
      (fun n => (by have := gh_m n; have := V77KyleU.tr_meas n; fun_prop : Measurable _).aestronglyMeasurable)
      hdom_int
      (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hdiff_gh : |V77KyleU.tr n ω.1.2 - gh n ω.1.2| ≤ cPlus := by
        have h1 : V77KyleU.tr n ω.1.2 - gh n ω.1.2 =
            ∫ v, (V77KyleU.tr n ω.1.2 - V77KyleU.tr n (ω.1.2 + v)) ∂gam := by
          rw [integral_sub (integrable_const _)
            ((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift ω.1.2).integrable]
          simp [gh, V77KyleU.Pb]
        rw [h1, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have h2 := integral_mono ((integrable_const _).sub
            ((V77KyleU.tr_EG (Nat.cast_nonneg n)).shift ω.1.2).integrable).norm
          V77KyleU.EG.id.integrable.abs
          (fun v => by simpa [abs_neg, Real.norm_eq_abs] using htr_lip n ω.1.2 (ω.1.2 + v))
        rwa [gam_abs_moment] at h2
      calc |V77KyleU.tr n (ω.1.2 + ω.2) - gh n ω.1.2|
          = |(V77KyleU.tr n (ω.1.2 + ω.2) - V77KyleU.tr n ω.1.2) +
              (V77KyleU.tr n ω.1.2 - gh n ω.1.2)| := by ring_nf
        _ ≤ |V77KyleU.tr n (ω.1.2 + ω.2) - V77KyleU.tr n ω.1.2| +
              |V77KyleU.tr n ω.1.2 - gh n ω.1.2| := abs_add_le _ _
        _ ≤ |ω.2| + cPlus := by
            have := htr_lip n (ω.1.2 + ω.2) ω.1.2
            simp only [add_sub_cancel_left] at this
            linarith
    · have htr_lim : Tendsto (fun n : ℕ => V77KyleU.tr n (ω.1.2 + ω.2)) atTop (𝓝 (ω.1.2 + ω.2)) := by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨n0, hn0⟩ := exists_nat_ge |ω.1.2 + ω.2|
        filter_upwards [eventually_ge_atTop n0] with n hn
        have hle : |ω.1.2 + ω.2| ≤ n := hn0.trans (by exact_mod_cast hn)
        rw [abs_le] at hle
        simp [V77KyleU.tr, min_eq_right hle.2, max_eq_right hle.1]
      have hsub := htr_lim.sub (gh_tendsto ω.1.2)
      simp only [add_sub_cancel_left] at hsub
      exact (tendsto_const_nhds (x := bayesP μ (ω.1.2 + ω.2))).mul hsub |> fun h =>
        by simpa only [mul_comm] using h
  -- Fatou gives `X u ∈ L¹` and `E[X u] ≤ E[a] = lVal μ`
  have hLHS_nn : ∀ n : ℕ, 0 ≤ᵐ[P] fun ω => u ω * gh n (aggX eq.X ω) := by
    intro n
    filter_upwards [hfoc_all] with ω h
    have hXu : 0 ≤ aggX eq.X ω * u ω := by
      have : aggX eq.X ω * u ω = ∑ i : Fin N, eq.X i ω * u ω := by unfold aggX; rw [Finset.sum_mul]
      rw [this]; exact Finset.sum_nonneg fun i _ => le_trans (mul_nonneg eq.hz.le (abs_nonneg _)) (h i)
    rcases lt_trichotomy (aggX eq.X ω) 0 with hc | hc | hc
    · have hu_le : u ω ≤ 0 := by by_contra hgt; push Not at hgt; nlinarith
      have hg_le : gh n (aggX eq.X ω) ≤ 0 := by rw [← gh_zero n]; exact gh_mono n hc.le
      exact mul_nonneg_of_nonpos_of_nonpos hu_le hg_le
    · rw [hc, gh_zero, mul_zero]; rfl
    · have hu_ge : 0 ≤ u ω := by by_contra hlt; push Not at hlt; nlinarith
      have hg_ge : 0 ≤ gh n (aggX eq.X ω) := by rw [← gh_zero n]; exact gh_mono n hc.le
      exact mul_nonneg hu_ge hg_ge
  have hLHS_tendsto_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => u ω * gh n (aggX eq.X ω)) atTop
      (𝓝 (aggX eq.X ω * u ω)) :=
    Eventually.of_forall fun ω => by
      have h := (tendsto_const_nhds (x := u ω)).mul (gh_tendsto (aggX eq.X ω))
      rwa [mul_comm (u ω)] at h
  have hbound_exists : ∃ C : ℝ, ∀ n : ℕ, ∫ ω, u ω * gh n (aggX eq.X ω) ∂P ≤ C := by
    obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 hRHS_tendsto 1 one_pos
    have hle_fin : ∀ n ≥ n0, ∫ ω, u ω * gh n (aggX eq.X ω) ∂P ≤ lVal μ + 1 := by
      intro n hn; rw [htrunc_eq n]
      have := hn0 n hn; rw [Real.dist_eq] at this; linarith [(abs_le.1 this.le).2]
    set S : ℝ := ∑ n ∈ Finset.range n0, |∫ ω, u ω * gh n (aggX eq.X ω) ∂P|
    refine ⟨max (lVal μ + 1) S, fun n => ?_⟩
    by_cases hn : n ≥ n0
    · exact (hle_fin n hn).trans (le_max_left _ _)
    · push Not at hn
      have : |∫ ω, u ω * gh n (aggX eq.X ω) ∂P| ≤ S :=
        Finset.single_le_sum (f := fun k => |∫ ω, u ω * gh k (aggX eq.X ω) ∂P|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn)
      exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  obtain ⟨C, hC⟩ := hbound_exists
  have hXu_int : Integrable (fun ω => aggX eq.X ω * u ω) P :=
    (V77KyleU.fatou_real (f := fun n ω => u ω * gh n (aggX eq.X ω))
      (fun n => hu_P.mul_bdd (c := n) ((gh_m n).comp hX_m).aestronglyMeasurable
        (Eventually.of_forall fun ω => gh_bdd n _))
      hLHS_nn hC (hX_m.mul hu_m).aestronglyMeasurable hLHS_tendsto_ae).1
  -- Dominated convergence for LHS gives `E[X u] = lVal μ = E[a]`
  have hLHS_tendsto : Tendsto (fun n : ℕ => ∫ ω, u ω * gh n (aggX eq.X ω) ∂P) atTop
      (𝓝 (∫ ω, aggX eq.X ω * u ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => aggX eq.X ω * u ω)
      (fun n => (hu_m.mul ((gh_m n).comp hX_m)).aestronglyMeasurable)
      hXu_int
      (fun n => ?_)
      hLHS_tendsto_ae
    filter_upwards [hXu_nn] with ω hnn
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |u ω| * |gh n (aggX eq.X ω)|
        ≤ |u ω| * |aggX eq.X ω| := mul_le_mul_of_nonneg_left (gh_le_abs n _) (abs_nonneg _)
      _ = |aggX eq.X ω * u ω| := by rw [abs_mul, mul_comm]
      _ = aggX eq.X ω * u ω := abs_of_nonneg hnn
  have hXu_eq_l : ∫ ω, aggX eq.X ω * u ω ∂P = lVal μ :=
    tendsto_nhds_unique (hLHS_tendsto.congr htrunc_eq) hRHS_tendsto
  have hXu_eq_a : ∫ ω, aggX eq.X ω * u ω ∂P = ∫ ω, a ω ∂P := by
    have ha_map : ∫ ω, a ω ∂P = ∫ vx, pbard μ vx.2 ∂μ := by
      have := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
        (f := fun vx : ℝ × ℝ => pbard μ vx.2)
        hT_meas.aemeasurable (hac.measurable.comp measurable_snd).aestronglyMeasurable
      exact this.symm
    rw [hXu_eq_l, ha_map, ha_eq_l]
  -- Per-trader integrability
  have hXiu_int : ∀ i : Fin N, Integrable (fun ω => eq.X i ω * u ω) P := by
    intro i
    refine hXu_int.mono' ((eq.hX_meas i).mul hu_m).aestronglyMeasurable ?_
    filter_upwards [hfoc_all] with ω h
    have hi_nn : 0 ≤ eq.X i ω * u ω := le_trans (mul_nonneg eq.hz.le (abs_nonneg _)) (h i)
    rw [Real.norm_of_nonneg hi_nn]
    have hsum : aggX eq.X ω * u ω = ∑ j : Fin N, eq.X j ω * u ω := by unfold aggX; rw [Finset.sum_mul]
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => le_trans (mul_nonneg eq.hz.le (abs_nonneg _)) (h j))
      (Finset.mem_univ i)
  have hXi_int : ∀ i : Fin N, Integrable (eq.X i) P := by
    intro i
    refine ((hXiu_int i).const_mul z⁻¹).mono' (eq.hX_meas i).aestronglyMeasurable ?_
    filter_upwards [hfoc_all] with ω h
    rw [Real.norm_eq_abs]
    have := (le_inv_mul_iff₀ eq.hz).2 (h i)
    simpa [mul_comm] using this
  have hX2a_int : ∀ i : Fin N,
      Integrable (fun ω => eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0)) P := by
    intro i
    have hm_i : Measurable (fun ω => eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0)) :=
      ((eq.hX_meas i).pow_const 2).mul (Measurable.ite (measurableSet_eq_fun (eq.hX_meas i) measurable_const).compl ha_m measurable_const)
    refine (hXiu_int i).mono' hm_i.aestronglyMeasurable ?_
    filter_upwards [lem_kfb_foc eq i] with ω h
    have hnn : 0 ≤ eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) := by
      by_cases hx : eq.X i ω = 0
      · simp [hx]
      · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
        exact mul_nonneg (sq_nonneg _) (h.1 hx).2.1
    rw [Real.norm_of_nonneg hnn]
    linarith [h.2.2.2.1, mul_nonneg eq.hz.le (abs_nonneg (eq.X i ω))]
  have hprof_sum : ∫ ω, aggX eq.X ω * u ω ∂P =
      z * ∑ i : Fin N, ∫ ω, |eq.X i ω| ∂P +
      ∑ i : Fin N, ∫ ω, eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) ∂P := by
    have h1 : ∫ ω, aggX eq.X ω * u ω ∂P = ∑ i : Fin N, ∫ ω, eq.X i ω * u ω ∂P := by
      have e : (fun ω => aggX eq.X ω * u ω) = fun ω => ∑ i : Fin N, eq.X i ω * u ω := by
        ext ω; unfold aggX; rw [Finset.sum_mul]
      rw [e, integral_finset_sum Finset.univ fun i _ => hXiu_int i]
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr : (fun ω => eq.X i ω * u ω) =ᵐ[P]
        fun ω => z * |eq.X i ω| + eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) :=
      hfoc_eq.mono fun ω h => h i
    rw [integral_congr_ae hcongr,
      integral_add ((hXi_int i).abs.const_mul z) (hX2a_int i), integral_const_mul]
  -- Pushforward moment identities from `lem_kfb_proj`
  have hVu_P : ∫ ω, eq.V ω * u ω ∂P = w := by
    have := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2))
      hT_meas.aemeasurable (measurable_fst.mul (measurable_fst.sub (hpc.measurable.comp measurable_snd))).aestronglyMeasurable
    exact this.symm.trans hVu_eq
  have hproj_P : ∫ ω, u ω ^ 2 ∂P + ∫ ω, a ω ^ 2 ∂P ≤ w := by
    have e1 := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) ^ 2)
      hT_meas.aemeasurable ((measurable_fst.sub (hpc.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable
    have e2 := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2)
      hT_meas.aemeasurable ((hac.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable
    have e1' : ∫ ω, u ω ^ 2 ∂P = ∫ vx, (vx.1 - pbar μ vx.2) ^ 2 ∂μ := e1.symm
    have e2' : ∫ ω, a ω ^ 2 ∂P = ∫ vx, pbard μ vx.2 ^ 2 ∂μ := e2.symm
    linarith [hproj_μ]
  have ha_le_sw : ∫ ω, |a ω| ∂P ≤ √w := by
    have e1 := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => |pbard μ vx.2|)
      hT_meas.aemeasurable (hac.measurable.comp measurable_snd).abs.aestronglyMeasurable
    have e2 := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2)
      hT_meas.aemeasurable ((hac.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable
    have hw_nn : 0 ≤ w := (kin_w_mem_Icc μ hVμ).1
    have hle1 : ∫ ω, |a ω| ∂P ≤ √(∫ vx, pbard μ vx.2 ^ 2 ∂μ) := e1.symm.le.trans ha_abs_μ
    have hle2 : √(∫ vx, pbard μ vx.2 ^ 2 ∂μ) ≤ √(w * (1 - w)) := Real.sqrt_le_sqrt ha2_le_μ
    have hle3 : √(w * (1 - w)) ≤ √w := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have ha_le_prod : ∫ ω, a ω ∂P ≤ √(w * (1 - w)) := by
    have e1 := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => pbard μ vx.2)
      hT_meas.aemeasurable (hac.measurable.comp measurable_snd).aestronglyMeasurable
    have hle1 : ∫ ω, a ω ∂P ≤ ∫ ω, |a ω| ∂P :=
      integral_mono ha_P ha_P.abs fun ω => le_abs_self _
    have e2 := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => |pbard μ vx.2|)
      hT_meas.aemeasurable (hac.measurable.comp measurable_snd).abs.aestronglyMeasurable
    exact hle1.trans (e2.symm.le.trans (ha_abs_μ.trans (Real.sqrt_le_sqrt ha2_le_μ)))
  exact ⟨hXiu_int, hXi_int, hXu_int, ha_P, hX2a_int, hXu_eq_a,
    by rw [← hXu_eq_a, hXu_eq_l], hprof_sum, hVu_P, hproj_P, ha_le_sw, ha_le_prod⟩

/-- **`T-thm:kfb_upper`** for every common-randomisation equilibrium `CommonEq`,
discharging `V77KyleFeeBounds.KfbUpperHyp`. -/
theorem thm_kfb_upper_common {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    let w := wVal (muOf P eq.V eq.X)
    w ≤ z * cPlus + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ∧
    √w ≤ √(cPlus * z) + (3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ) := by
  intro w
  haveI : IsProbabilityMeasure (muOf P eq.V eq.X) :=
    muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : (muOf P eq.V eq.X).map Prod.fst = gam :=
    muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  set μ := muOf P eq.V eq.X
  set u := uOf μ eq.V eq.X
  set a := aOf μ eq.X
  set αχ : Fin N → Ω → ℝ := fun i ω => if eq.X i ω ≠ 0 then a ω else 0
  have hw_mem := kin_w_mem_Icc μ hVμ
  obtain ⟨_, hXi_int, _, ha_P, hX2a_int, hXu_eq_a, _, hprof_sum, hVu_P, _, ha_le_sw, ha_le_prod⟩ :=
    lem_kfb_prof eq
  have hV_abs_int : Integrable (fun ω => |eq.V ω|) P := by
    have h : Integrable (fun v : ℝ => |v|) (P.map eq.V) := by
      rw [eq.hV_law]; exact V77KyleU.EG.id.integrable.abs
    exact (integrable_map_measure (f := eq.V) (g := fun v : ℝ => |v|)
      (by fun_prop) eq.hV_meas.aemeasurable).1 h
  have hV_abs_eq : ∫ ω, |eq.V ω| ∂P = cPlus := by
    have h := integral_map (μ := P) (φ := eq.V) (f := fun v : ℝ => |v|)
      eq.hV_meas.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable
    rw [eq.hV_law, gam_abs_moment] at h
    exact h.symm
  have hV4_int : Integrable (fun ω => eq.V ω ^ 4) P := by
    have h : Integrable (fun v : ℝ => v ^ 4) (P.map eq.V) := by
      rw [eq.hV_law]
      have e : (fun v : ℝ => v ^ 4) = fun v => (v * v) * (v * v) := by ext v; ring
      rw [e]; exact ((V77KyleU.EG.id.mul V77KyleU.EG.id).mul (V77KyleU.EG.id.mul V77KyleU.EG.id)).integrable
    exact (integrable_map_measure (f := eq.V) (g := fun v : ℝ => v ^ 4)
      (by fun_prop) eq.hV_meas.aemeasurable).1 h
  have hV4_eq : ∫ ω, eq.V ω ^ 4 ∂P = 3 := by
    have h := integral_map (μ := P) (φ := eq.V) (f := fun v : ℝ => v ^ 4)
      eq.hV_meas.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable
    rw [eq.hV_law, gam_fourth_moment] at h
    exact h.symm
  have hac := pbard_cont μ hVμ
  have hpc := pbar_cont μ hVμ
  have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
    eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
  have ha2_P : Integrable (fun ω => a ω ^ 2) P :=
    (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
      (g := fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2)
      ((hac.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable hT_meas.aemeasurable).1
      (lem_kfb_proj μ hVμ).2.1
  have hV2_a_int : Integrable (fun ω => eq.V ω ^ 2 * |a ω|) P := by
    refine (hV4_int.add ha2_P).mono'
      ((eq.hV_meas.pow_const 2).mul (hac.measurable.comp (aggX_meas eq.hX_meas)).abs).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (eq.V ω ^ 2 - |a ω|), sq_abs (a ω)]
  have hV2_a_le : ∫ ω, eq.V ω ^ 2 * |a ω| ∂P ≤ √3 * √w := by
    have hcs := V77KyleFeeBounds.weighted_cs P (f := fun ω => eq.V ω ^ 2)
      (h := fun ω => |a ω|) (g := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simpa [show ∀ ω, (eq.V ω ^ 2) ^ 2 = eq.V ω ^ 4 from fun ω => by ring] using hV4_int)
      (by simpa [sq_abs] using ha2_P)
      (by simpa using hV2_a_int)
    simp only [mul_one, sq_abs, show ∀ ω, (eq.V ω ^ 2) ^ 2 = eq.V ω ^ 4 from fun ω => by ring] at hcs
    rw [hV4_eq] at hcs
    have ha2_le_w : ∫ ω, a ω ^ 2 ∂P ≤ w := by
      have e := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
        (f := fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2)
        hT_meas.aemeasurable ((hac.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable
      have heq : ∫ ω, a ω ^ 2 ∂P = ∫ vx, pbard μ vx.2 ^ 2 ∂μ := e.symm
      rw [heq]
      exact (lem_kfb_proj μ hVμ).2.2.2.2.2.2.1.trans (by nlinarith [hw_mem.1, hw_mem.2])
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha2_le_w) (Real.sqrt_nonneg 3))
  -- Build a non-negative a.e. version `αχ⁺ i ω = max 0 (αχ i ω)` so `KfbUpperHyp.hαχ_nn` holds everywhere
  set αχp : Fin N → Ω → ℝ := fun i ω => max 0 (αχ i ω)
  have hαχ_eq : ∀ i, αχp i =ᵐ[P] αχ i := fun i =>
    (lem_kfb_foc eq i).mono fun ω h => by
      dsimp only [αχp, αχ]
      by_cases hx : eq.X i ω = 0
      · simp [hx]
      · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
        exact max_eq_right (h.1 hx).2.1
  have hαχ_le_abs : ∀ i ω, αχp i ω ≤ |a ω| := fun i ω => by
    dsimp only [αχp, αχ]
    by_cases hx : eq.X i ω = 0
    · simp [hx]
    · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
      exact max_le (abs_nonneg _) (le_abs_self _)
  have hαχp_m : ∀ i, Measurable (αχp i) := fun i =>
    measurable_const.max (((eq.hX_meas i).pow_const 0 |> fun _ =>
      Measurable.ite (measurableSet_eq_fun (eq.hX_meas i) measurable_const).compl
        ((pbard_cont μ hVμ).measurable.comp (aggX_meas eq.hX_meas)) measurable_const))
  have hV2_αχ_int : ∀ i, Integrable (fun ω => eq.V ω ^ 2 * αχp i ω) P := fun i =>
    hV2_a_int.mono' ((eq.hV_meas.pow_const 2).mul (hαχp_m i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_max_left _ _))]
        exact mul_le_mul_of_nonneg_left (hαχ_le_abs i ω) (sq_nonneg _))
  have hX2_αχ_int : ∀ i, Integrable (fun ω => eq.X i ω ^ 2 * αχp i ω) P := fun i =>
    (hX2a_int i).congr ((hαχ_eq i).mono fun ω h => by dsimp only; rw [h])
  have hVX_αχ_int : ∀ i, Integrable (fun ω => |eq.V ω| * |eq.X i ω| * αχp i ω) P := fun i =>
    ((hV2_αχ_int i).add (hX2_αχ_int i)).mono'
      ((eq.hV_meas.abs.mul (eq.hX_meas i).abs).mul (hαχp_m i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        have hnn : 0 ≤ αχp i ω := le_max_left _ _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hnn)]
        have h1 : |eq.V ω| * |eq.X i ω| ≤ eq.V ω ^ 2 + eq.X i ω ^ 2 := by
          nlinarith [sq_nonneg (|eq.V ω| - |eq.X i ω|), sq_abs (eq.V ω), sq_abs (eq.X i ω)]
        simp only [Pi.add_apply]
        nlinarith)
  have hVu_int : Integrable (fun ω => eq.V ω * u ω) P :=
    (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
      (g := fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2))
      (measurable_fst.mul (measurable_fst.sub (hpc.measurable.comp measurable_snd))).aestronglyMeasurable
      hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).2.2.1
  have hhyp : KfbUpperHyp P N z w :=
    { hN := eq.hN
      hz := eq.hz
      hw_nn := hw_mem.1
      V := eq.V
      a := a
      X := eq.X
      αχ := αχp
      hαχ_nn := fun i ω => le_max_left _ _
      hV_abs_int := hV_abs_int
      hV_abs_eq := hV_abs_eq
      hV2_αχ_int := hV2_αχ_int
      hX2_αχ_int := hX2_αχ_int
      hVX_αχ_int := hVX_αχ_int
      hw_le_foc := fun i => by
        have hstep : ∫ ω, eq.V ω * u ω ∂P ≤
            ∫ ω, (z * |eq.V ω| + |eq.V ω| * |eq.X i ω| * αχp i ω) ∂P := by
          refine integral_mono_ae hVu_int ((hV_abs_int.const_mul z).add (hVX_αχ_int i)) ?_
          filter_upwards [lem_kfb_foc eq i, hαχ_eq i] with ω h hα
          calc eq.V ω * u ω ≤ |eq.V ω * u ω| := le_abs_self _
            _ = |eq.V ω| * |u ω| := abs_mul _ _
            _ ≤ |eq.V ω| * (z + |eq.X i ω| * αχ i ω) :=
                mul_le_mul_of_nonneg_left h.2.2.1 (abs_nonneg _)
            _ = z * |eq.V ω| + |eq.V ω| * |eq.X i ω| * αχp i ω := by rw [hα]; ring
        rw [integral_add (hV_abs_int.const_mul z) (hVX_αχ_int i), integral_const_mul] at hstep
        rwa [hVu_P] at hstep
      hV2_αχ_le := fun i =>
        (integral_mono (hV2_αχ_int i) hV2_a_int fun ω =>
          mul_le_mul_of_nonneg_left (hαχ_le_abs i ω) (sq_nonneg _)).trans hV2_a_le
      hsum_X2_αχ_le := by
        have hsum_eq : ∑ i : Fin N, ∫ ω, eq.X i ω ^ 2 * αχp i ω ∂P =
            ∑ i : Fin N, ∫ ω, eq.X i ω ^ 2 * αχ i ω ∂P :=
          Finset.sum_congr rfl fun i _ => integral_congr_ae ((hαχ_eq i).mono fun ω h => by dsimp only; rw [h])
        rw [hsum_eq]
        have hfee_nn : 0 ≤ z * ∑ i : Fin N, ∫ ω, |eq.X i ω| ∂P :=
          mul_nonneg eq.hz.le (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _)
        have h2 : ∫ ω, a ω ∂P ≤ √w :=
          ha_le_prod.trans (Real.sqrt_le_sqrt (by nlinarith [hw_mem.1, hw_mem.2]))
        linarith }
  exact thm_kfb_upper hhyp

/-! ### Part 4: Equal orders, ordered signs (`T-lem:kfb_sign`) -/

/-- Under `(O)`, `p̄` cannot be constant (otherwise `x(V - c) - z|x|` has no maximizer when
`|V - c| > z`, an event of positive Gaussian probability). -/
lemma pbar_not_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) (c : ℝ) :
    ¬∀ x : ℝ, pbar (muOf P eq.V eq.X) x = c := by
  intro hc
  set i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one eq.hN⟩
  have hae : ∀ᵐ ω ∂P, |eq.V ω - c| ≤ z := by
    filter_upwards [eq.hopt i0] with ω hω
    have h0 := hω (eq.X i0 ω + 1)
    have h1 := hω (eq.X i0 ω - 1)
    rw [hc, hc] at h0 h1
    rw [abs_le]
    constructor
    · by_contra hlt; push Not at hlt
      have hpos' : 0 < -(eq.V ω - c) - z := by linarith
      set t := max 1 ((eq.X i0 ω * (eq.V ω - c) - z * |eq.X i0 ω| + 1) / (-(eq.V ω - c) - z))
      have ht1 : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
      have ht2 := hω (-t)
      rw [hc, hc] at ht2; rw [abs_of_neg (by linarith)] at ht2
      have hge : eq.X i0 ω * (eq.V ω - c) - z * |eq.X i0 ω| + 1 ≤ t * (-(eq.V ω - c) - z) := by
        have := le_max_right (1 : ℝ) ((eq.X i0 ω * (eq.V ω - c) - z * |eq.X i0 ω| + 1) / (-(eq.V ω - c) - z))
        exact (div_le_iff₀ hpos').1 this
      linarith
    · by_contra hgt; push Not at hgt
      have hpos' : 0 < (eq.V ω - c) - z := by linarith
      set t := max 1 ((eq.X i0 ω * (eq.V ω - c) - z * |eq.X i0 ω| + 1) / ((eq.V ω - c) - z))
      have ht1 : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
      have ht2 := hω t
      rw [hc, hc] at ht2; rw [abs_of_pos ht1] at ht2
      have hge : eq.X i0 ω * (eq.V ω - c) - z * |eq.X i0 ω| + 1 ≤ t * ((eq.V ω - c) - z) := by
        have := le_max_right (1 : ℝ) ((eq.X i0 ω * (eq.V ω - c) - z * |eq.X i0 ω| + 1) / ((eq.V ω - c) - z))
        exact (div_le_iff₀ hpos').1 this
      linarith
  have hpos : 0 < P (eq.V ⁻¹' Set.Ioo (c + z) (c + z + 1)) := by
    rw [← Measure.map_apply eq.hV_meas measurableSet_Ioo, eq.hV_law]
    exact gam_Ioo_pos' (by linarith)
  have hnull : P (eq.V ⁻¹' Set.Ioo (c + z) (c + z + 1)) = 0 := by
    refine measure_mono_null (s := eq.V ⁻¹' Set.Ioo (c + z) (c + z + 1))
      (t := {ω | ¬|eq.V ω - c| ≤ z}) ?_ (ae_iff.1 hae)
    intro ω hω hle
    have := (abs_le.1 hle).2
    linarith [hω.1]
  exact hpos.ne' hnull

/-- Real sign function `sgn x ∈ {-1, 0, 1}`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- **`T-lem:kfb_sign` (equal orders, ordered signs)** for a common-randomisation equilibrium
`CommonEq`. -/
theorem lem_kfb_sign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    let μ := muOf P eq.V eq.X
    let u := uOf μ eq.V eq.X
    let a := aOf μ eq.X
    (∀ i : Fin N, ∀ᵐ ω ∂P, eq.X i ω = aggX eq.X ω / (N : ℝ)) ∧
    (∀ᵐ ω ∂P, aggX eq.X ω ≠ 0 → 0 < a ω) ∧
    (∀ᵐ ω ∂P,
      (0 < aggX eq.X ω → u ω = z + aggX eq.X ω * a ω / (N : ℝ) ∧ z < u ω) ∧
      (aggX eq.X ω < 0 → u ω = -z + aggX eq.X ω * a ω / (N : ℝ) ∧ u ω < -z) ∧
      (aggX eq.X ω = 0 → u ω = eq.V ω - pbar μ 0 ∧ |u ω| ≤ z)) ∧
    ∃ vMinus vPlus : ℝ,
      vMinus ≤ vPlus ∧
      (∀ᵐ ω ∂P, eq.V ω < vMinus → aggX eq.X ω < 0) ∧
      (∀ᵐ ω ∂P, vMinus < eq.V ω → eq.V ω < vPlus → aggX eq.X ω = 0) ∧
      (∀ᵐ ω ∂P, vPlus < eq.V ω → 0 < aggX eq.X ω) := by
  intro μ u a
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one eq.hN)
  -- Step 1: 1D Sard gives `P(X_i ≠ 0 ∧ a = 0) = 0`
  set Z : Set ℝ := {x : ℝ | pbard μ x = 0}
  have hsard : (volume : Measure ℝ) (pbar μ '' Z) = 0 :=
    sard_1d (hasDerivAt_pbar μ hVμ) (pbard_cont μ hVμ)
  have hnull_plus : (volume : Measure ℝ) ((fun y => y + z) '' (pbar μ '' Z)) = 0 := by
    have : (fun y => y + z) '' (pbar μ '' Z) = (fun y => y + (-z)) ⁻¹' (pbar μ '' Z) := by
      ext v; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hv⟩ => by rwa [show v + (-z) = y by linarith],
        fun hv => ⟨v + (-z), hv, by ring⟩⟩
    rw [this, measure_preimage_add_right, hsard]
  have hnull_minus : (volume : Measure ℝ) ((fun y => y - z) '' (pbar μ '' Z)) = 0 := by
    have : (fun y => y - z) '' (pbar μ '' Z) = (fun y => y + z) ⁻¹' (pbar μ '' Z) := by
      ext v; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hv⟩ => by rwa [show v + z = y by linarith],
        fun hv => ⟨v + z, hv, by ring⟩⟩
    rw [this, measure_preimage_add_right, hsard]
  set critV : Set ℝ := (fun y => y + z) '' (pbar μ '' Z) ∪ (fun y => y - z) '' (pbar μ '' Z)
  have hcritV_vol : (volume : Measure ℝ) critV = 0 := measure_union_null hnull_plus hnull_minus
  have hcritV_gam : gam critV = 0 := by
    have hac : gam ≪ (volume : Measure ℝ) := by
      rw [show gam = gaussianReal 0 1 from rfl]
      exact gaussianReal_absolutelyContinuous 0 one_ne_zero
    exact hac hcritV_vol
  have hae_not_crit : ∀ᵐ ω ∂P, eq.V ω ∉ critV := by
    rw [ae_iff]
    have hsub : {ω | ¬eq.V ω ∉ critV} = eq.V ⁻¹' critV := by ext ω; simp
    rw [hsub]
    -- `critV` is null under `gam`, so find a measurable null superset via `toMeasurable`
    have htm_null : gam (toMeasurable gam critV) = 0 := by
      rw [measure_toMeasurable]; exact hcritV_gam
    refine measure_mono_null (Set.preimage_mono (subset_toMeasurable gam critV)) ?_
    rw [← Measure.map_apply eq.hV_meas (measurableSet_toMeasurable gam critV), eq.hV_law, htm_null]
  -- Step 2: `a > 0` on `{X_i ≠ 0}`, equal orders `X_i = X / N`, trichotomy `eq:kfb_tri`
  have hfoc_all : ∀ᵐ ω ∂P, ∀ i : Fin N,
      (eq.X i ω ≠ 0 →
        u ω = z * (if 0 < eq.X i ω then (1 : ℝ) else -1) + eq.X i ω * a ω ∧ 0 ≤ a ω) ∧
      (eq.X i ω = 0 → |u ω| ≤ z) :=
    ae_all_iff.2 fun i => (lem_kfb_foc eq i).mono fun ω h =>
      ⟨fun hx => ⟨(h.1 hx).1, (h.1 hx).2.1⟩, h.2.1⟩
  have hopt_all : ∀ᵐ ω ∂P, ∀ i : Fin N, ∀ x' : ℝ,
      x' * (eq.V ω - pbar μ (x' + otherX eq.X i ω)) - z * |x'| ≤
        eq.X i ω * (eq.V ω - pbar μ (aggX eq.X ω)) - z * |eq.X i ω| :=
    ae_all_iff.2 eq.hopt
  have hgood : ∀ᵐ ω ∂P,
      (∀ i : Fin N, eq.X i ω = aggX eq.X ω / (N : ℝ)) ∧
      (aggX eq.X ω ≠ 0 → 0 < a ω) ∧
      (0 < aggX eq.X ω → u ω = z + aggX eq.X ω * a ω / (N : ℝ) ∧ z < u ω) ∧
      (aggX eq.X ω < 0 → u ω = -z + aggX eq.X ω * a ω / (N : ℝ) ∧ u ω < -z) ∧
      (aggX eq.X ω = 0 → u ω = eq.V ω - pbar μ 0 ∧ |u ω| ≤ z) := by
    filter_upwards [hfoc_all, hae_not_crit] with ω hfoc hnc
    -- First show `X_i ≠ 0 → 0 < a ω`
    have ha_pos_of_ne : ∀ i : Fin N, eq.X i ω ≠ 0 → 0 < a ω := by
      intro i hxi
      obtain ⟨hufoc, ha_nn⟩ := (hfoc i).1 hxi
      refine lt_of_le_of_ne ha_nn fun ha0 => ?_
      have ha0' : a ω = 0 := ha0.symm
      have hX_Z : aggX eq.X ω ∈ Z := ha0'
      rw [ha0', mul_zero, add_zero] at hufoc
      apply hnc
      by_cases hpos : 0 < eq.X i ω
      · simp only [hpos, ↓reduceIte, mul_one] at hufoc
        left; exact ⟨pbar μ (aggX eq.X ω), ⟨aggX eq.X ω, hX_Z, rfl⟩, by dsimp only [u, uOf] at hufoc; linarith⟩
      · simp only [hpos, ↓reduceIte, mul_neg, mul_one] at hufoc
        right; exact ⟨pbar μ (aggX eq.X ω), ⟨aggX eq.X ω, hX_Z, rfl⟩, by dsimp only [u, uOf] at hufoc; linarith⟩
    -- Now show all `X_i` are equal
    have hXi_eq : ∀ i j : Fin N, eq.X i ω = eq.X j ω := by
      intro i j
      by_cases hi : eq.X i ω = 0
      · by_cases hj : eq.X j ω = 0
        · rw [hi, hj]
        · have h1 : |u ω| ≤ z := (hfoc i).2 hi
          obtain ⟨hufoc, _⟩ := (hfoc j).1 hj
          have hap : 0 < a ω := ha_pos_of_ne j hj
          by_cases hjp : 0 < eq.X j ω
          · simp only [hjp, ↓reduceIte, mul_one] at hufoc
            linarith [(abs_le.1 h1).2, mul_pos hjp hap]
          · have hjn : eq.X j ω < 0 := lt_of_le_of_ne (not_lt.1 hjp) hj
            simp only [hjp, ↓reduceIte, mul_neg, mul_one] at hufoc
            linarith [(abs_le.1 h1).1, mul_neg_of_neg_of_pos hjn hap]
      · by_cases hj : eq.X j ω = 0
        · have h1 : |u ω| ≤ z := (hfoc j).2 hj
          obtain ⟨hufoc, _⟩ := (hfoc i).1 hi
          have hap : 0 < a ω := ha_pos_of_ne i hi
          by_cases hip : 0 < eq.X i ω
          · simp only [hip, ↓reduceIte, mul_one] at hufoc
            linarith [(abs_le.1 h1).2, mul_pos hip hap]
          · have hin : eq.X i ω < 0 := lt_of_le_of_ne (not_lt.1 hip) hi
            simp only [hip, ↓reduceIte, mul_neg, mul_one] at hufoc
            linarith [(abs_le.1 h1).1, mul_neg_of_neg_of_pos hin hap]
        · obtain ⟨hfi, _⟩ := (hfoc i).1 hi
          obtain ⟨hfj, _⟩ := (hfoc j).1 hj
          have hap : 0 < a ω := ha_pos_of_ne i hi
          have hsame_sign : (0 < eq.X i ω ↔ 0 < eq.X j ω) := by
            constructor
            · intro hip; by_contra hjn_not
              have hjn : eq.X j ω < 0 := lt_of_le_of_ne (not_lt.1 hjn_not) hj
              simp only [hip, ↓reduceIte, mul_one] at hfi
              simp only [hjn_not, ↓reduceIte, mul_neg, mul_one] at hfj
              linarith [mul_pos hip hap, mul_neg_of_neg_of_pos hjn hap, eq.hz]
            · intro hjp; by_contra hin_not
              have hin : eq.X i ω < 0 := lt_of_le_of_ne (not_lt.1 hin_not) hi
              simp only [hjp, ↓reduceIte, mul_one] at hfj
              simp only [hin_not, ↓reduceIte, mul_neg, mul_one] at hfi
              linarith [mul_pos hjp hap, mul_neg_of_neg_of_pos hin hap, eq.hz]
          by_cases hip : 0 < eq.X i ω
          · have hjp : 0 < eq.X j ω := hsame_sign.1 hip
            simp only [hip, ↓reduceIte, mul_one] at hfi
            simp only [hjp, ↓reduceIte, mul_one] at hfj
            have : eq.X i ω * a ω = eq.X j ω * a ω := by linarith
            exact mul_right_cancel₀ hap.ne' this
          · have hjn_not : ¬0 < eq.X j ω := mt hsame_sign.2 hip
            simp only [hip, ↓reduceIte, mul_neg, mul_one] at hfi
            simp only [hjn_not, ↓reduceIte, mul_neg, mul_one] at hfj
            have : eq.X i ω * a ω = eq.X j ω * a ω := by linarith
            exact mul_right_cancel₀ hap.ne' this
    have hXi_div : ∀ i : Fin N, eq.X i ω = aggX eq.X ω / (N : ℝ) := by
      intro i
      have hsum : aggX eq.X ω = (N : ℝ) * eq.X i ω := by
        unfold aggX
        calc ∑ j : Fin N, eq.X j ω = ∑ _j : Fin N, eq.X i ω :=
              Finset.sum_congr rfl fun j _ => hXi_eq j i
          _ = (N : ℝ) * eq.X i ω := by simp
      field_simp [hNpos.ne']; linarith
    set i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one eq.hN⟩
    have ha_pos : aggX eq.X ω ≠ 0 → 0 < a ω := fun hX =>
      ha_pos_of_ne i0 (by rw [hXi_div i0]; exact div_ne_zero hX hNpos.ne')
    refine ⟨hXi_div, ha_pos, ?_, ?_, ?_⟩
    · intro hXpos
      have h0pos : 0 < eq.X i0 ω := by rw [hXi_div i0]; exact div_pos hXpos hNpos
      obtain ⟨hufoc, _⟩ := (hfoc i0).1 h0pos.ne'
      simp only [h0pos, ↓reduceIte, mul_one] at hufoc
      rw [hXi_div i0] at hufoc
      have hap : 0 < a ω := ha_pos hXpos.ne'
      have hdiv_eq : aggX eq.X ω / (N : ℝ) * a ω = aggX eq.X ω * a ω / (N : ℝ) := by ring
      refine ⟨by linarith, by linarith [div_pos (mul_pos hXpos hap) hNpos]⟩
    · intro hXneg
      have h0neg : eq.X i0 ω < 0 := by rw [hXi_div i0]; exact div_neg_of_neg_of_pos hXneg hNpos
      obtain ⟨hufoc, _⟩ := (hfoc i0).1 h0neg.ne
      simp only [not_lt.2 h0neg.le, ↓reduceIte, mul_neg, mul_one] at hufoc
      rw [hXi_div i0] at hufoc
      have hap : 0 < a ω := ha_pos hXneg.ne
      have hdiv_eq : aggX eq.X ω / (N : ℝ) * a ω = aggX eq.X ω * a ω / (N : ℝ) := by ring
      refine ⟨by linarith, by linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hXneg hap) hNpos]⟩
    · intro hX0
      have h00 : eq.X i0 ω = 0 := by rw [hXi_div i0, hX0, zero_div]
      exact ⟨by dsimp only [u, uOf]; rw [hX0], (hfoc i0).2 h00⟩
  -- Step 3: Single-crossing `sgn q₁ ≤ sgn q₂` on the full-measure set `S`
  set S : Set Ω := {ω : Ω |
    (∀ i : Fin N, eq.X i ω = aggX eq.X ω / (N : ℝ)) ∧
    (aggX eq.X ω ≠ 0 → 0 < a ω) ∧
    (0 < aggX eq.X ω → u ω = z + aggX eq.X ω * a ω / (N : ℝ) ∧ z < u ω) ∧
    (aggX eq.X ω < 0 → u ω = -z + aggX eq.X ω * a ω / (N : ℝ) ∧ u ω < -z) ∧
    (aggX eq.X ω = 0 → u ω = eq.V ω - pbar μ 0 ∧ |u ω| ≤ z) ∧
    (∀ i : Fin N, ∀ x' : ℝ,
      x' * (eq.V ω - pbar μ (x' + otherX eq.X i ω)) - z * |x'| ≤
        eq.X i ω * (eq.V ω - pbar μ (aggX eq.X ω)) - z * |eq.X i ω|)}
  have hS_ae : ∀ᵐ ω ∂P, ω ∈ S := by
    filter_upwards [hgood, hopt_all] with ω h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2⟩
  set ε : ℝ := 1 / (N : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one hNpos]; exact_mod_cast eq.hN
  have hdev : ∀ ω ∈ S, ∀ t : ℝ,
      (t - (1 - ε) * aggX eq.X ω) * (eq.V ω - pbar μ t) - z * |t - (1 - ε) * aggX eq.X ω| ≤
        ε * aggX eq.X ω * (eq.V ω - pbar μ (aggX eq.X ω)) - z * (ε * |aggX eq.X ω|) := by
    intro ω hω t
    set i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one eq.hN⟩
    have hXi : eq.X i0 ω = ε * aggX eq.X ω := by rw [hω.1 i0]; dsimp only [ε]; ring
    have hoth : otherX eq.X i0 ω = (1 - ε) * aggX eq.X ω := by unfold otherX; rw [hXi]; ring
    have := hω.2.2.2.2.2 i0 (t - (1 - ε) * aggX eq.X ω)
    rw [hoth, sub_add_cancel, hXi, abs_mul, abs_of_pos hε_pos] at this
    exact this
  have hsc : ∀ ω₁ ∈ S, ∀ ω₂ ∈ S, eq.V ω₁ < eq.V ω₂ →
      realSign (aggX eq.X ω₁) ≤ realSign (aggX eq.X ω₂) := by
    intro ω₁ h₁ ω₂ h₂ hv
    set q₁ := aggX eq.X ω₁
    set q₂ := aggX eq.X ω₂
    set v₁ := eq.V ω₁
    set v₂ := eq.V ω₂
    rcases lt_trichotomy q₁ 0 with hq1n | hq10 | hq1p
    · rcases lt_trichotomy q₂ 0 with hq2n | hq20 | hq2p
      · simp [realSign, hq1n, not_lt.2 hq1n.le, hq2n, not_lt.2 hq2n.le]
      · simp [realSign, hq1n, not_lt.2 hq1n.le, hq20]
      · simp [realSign, hq1n, not_lt.2 hq1n.le, hq2p]
    · rcases lt_trichotomy q₂ 0 with hq2n | hq20 | hq2p
      · exfalso
        set s := -q₂
        have hs : 0 < s := by linarith
        have hβ : 0 < pbar μ (-s) - v₂ - z := by
          have := (h₂.2.2.2.1 hq2n).2; dsimp only [u, uOf] at this
          have hs_eq : -s = q₂ := by dsimp only [s]; ring
          rw [hs_eq]; linarith
        have hd1 := hdev ω₁ h₁ (-s)
        change (-s - (1 - ε) * q₁) * (v₁ - pbar μ (-s)) - z * |-s - (1 - ε) * q₁| ≤
          ε * q₁ * (v₁ - pbar μ q₁) - z * (ε * |q₁|) at hd1
        rw [hq10] at hd1
        simp only [mul_zero, sub_zero, zero_mul, abs_zero, abs_neg, abs_of_pos hs] at hd1
        have hneg : (-s) * (v₁ - pbar μ (-s)) - z * s = s * (pbar μ (-s) - v₁ - z) := by ring
        rw [hneg] at hd1
        nlinarith
      · simp [realSign, hq10, hq20]
      · simp [realSign, hq10, hq2p]
    · rcases lt_trichotomy q₂ 0 with hq2n | hq20 | hq2p
      · exfalso
        set s := -q₂
        have hs : 0 < s := by linarith
        set α := v₁ - pbar μ q₁ - z
        set β := pbar μ (-s) - v₂ - z
        have hα : 0 < α := by
          have := (h₁.2.2.1 hq1p).2; dsimp only [u, uOf, α] at *; linarith
        have hβ : 0 < β := by
          have := (h₂.2.2.2.1 hq2n).2; dsimp only [u, uOf, β] at *
          have hs_eq : -s = q₂ := by dsimp only [s]; ring
          rw [hs_eq]; linarith
        have hd2 := hdev ω₂ h₂ q₁
        change (q₁ - (1 - ε) * q₂) * (v₂ - pbar μ q₁) - z * |q₁ - (1 - ε) * q₂| ≤
          ε * q₂ * (v₂ - pbar μ q₂) - z * (ε * |q₂|) at hd2
        have hq2_eq : q₂ = -s := by dsimp only [s]; ring
        rw [hq2_eq] at hd2
        have hl2 : q₁ - (1 - ε) * (-s) = q₁ + (1 - ε) * s := by ring
        have hpos2 : 0 < q₁ + (1 - ε) * s := by nlinarith
        rw [hl2, abs_of_pos hpos2, abs_neg, abs_of_pos hs] at hd2
        have hrew2 : (q₁ + (1 - ε) * s) * (v₂ - pbar μ q₁ - z) ≤ ε * s * β := by
          have : ε * (-s) * (v₂ - pbar μ (-s)) - z * (ε * s) = ε * s * β := by dsimp only [β]; ring
          linarith
        have hlt2 : (q₁ + (1 - ε) * s) * α < ε * s * β := by
          have : α < v₂ - pbar μ q₁ - z := by dsimp only [α]; linarith
          nlinarith
        have hd1 := hdev ω₁ h₁ (-s)
        have hl1 : -s - (1 - ε) * q₁ = -(s + (1 - ε) * q₁) := by ring
        have hpos1 : 0 < s + (1 - ε) * q₁ := by nlinarith
        rw [hl1, abs_neg, abs_of_pos hpos1, abs_of_pos hq1p] at hd1
        have hrew1 : (s + (1 - ε) * q₁) * (pbar μ (-s) - v₁ - z) ≤ ε * q₁ * α := by
          have : ε * q₁ * (v₁ - pbar μ q₁) - z * (ε * q₁) = ε * q₁ * α := by dsimp only [α]; ring
          linarith
        have hlt1 : (s + (1 - ε) * q₁) * β < ε * q₁ * α := by
          have : β < pbar μ (-s) - v₁ - z := by dsimp only [β]; linarith
          nlinarith
        have hprod : (q₁ + (1 - ε) * s) * (s + (1 - ε) * q₁) * (α * β) <
            (ε ^ 2 * q₁ * s) * (α * β) := by
          have hm := mul_lt_mul'' hlt2 hlt1 (by positivity) (by positivity)
          have hL : ((q₁ + (1 - ε) * s) * α) * ((s + (1 - ε) * q₁) * β) =
              (q₁ + (1 - ε) * s) * (s + (1 - ε) * q₁) * (α * β) := by ring
          have hR : (ε * s * β) * (ε * q₁ * α) = (ε ^ 2 * q₁ * s) * (α * β) := by ring
          linarith
        have hge_lhs : ε ^ 2 * q₁ * s ≤ (q₁ + (1 - ε) * s) * (s + (1 - ε) * q₁) := by
          have h1 : q₁ * s ≤ (q₁ + (1 - ε) * s) * (s + (1 - ε) * q₁) := by
            nlinarith [mul_nonneg (show 0 ≤ 1 - ε by linarith) hs.le,
              mul_nonneg (show 0 ≤ 1 - ε by linarith) hq1p.le]
          have h2 : ε ^ 2 ≤ 1 := by nlinarith
          have h3 : ε ^ 2 * (q₁ * s) ≤ 1 * (q₁ * s) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hq1p.le hs.le)
          linarith
        have hαβ : 0 < α * β := mul_pos hα hβ
        have hle' : (ε ^ 2 * q₁ * s) * (α * β) ≤
            (q₁ + (1 - ε) * s) * (s + (1 - ε) * q₁) * (α * β) :=
          mul_le_mul_of_nonneg_right hge_lhs hαβ.le
        exact lt_irrefl _ (lt_of_lt_of_le hprod hle')
      · exfalso
        have hα : 0 < v₁ - pbar μ q₁ - z := by
          have := (h₁.2.2.1 hq1p).2; dsimp only [u, uOf] at this; linarith
        have hd2 := hdev ω₂ h₂ q₁
        change (q₁ - (1 - ε) * q₂) * (v₂ - pbar μ q₁) - z * |q₁ - (1 - ε) * q₂| ≤
          ε * q₂ * (v₂ - pbar μ q₂) - z * (ε * |q₂|) at hd2
        rw [hq20] at hd2
        simp only [mul_zero, sub_zero, zero_mul, abs_zero, abs_of_pos hq1p] at hd2
        nlinarith
      · simp [realSign, hq1p, hq2p]
  -- Wait: notice in the `N = 1` case above `ε = 1`, LHS = `q₁ * s * α * β` and RHS = `q₁ * s * α * β`,
  -- which is ALREADY a contradiction because `hlt2` and `hlt1` are strict! Let's simplify `hge_lhs` to `≤`!
  -- Step 4: Define finite thresholds `vMinus ≤ vPlus`
  have hS_pos_V : ∀ a b : ℝ, a < b → ∃ ω ∈ S, eq.V ω ∈ Set.Ioo a b := by
    intro a b hab
    have hpos : 0 < P (eq.V ⁻¹' Set.Ioo a b) := by
      rw [← Measure.map_apply eq.hV_meas measurableSet_Ioo, eq.hV_law]
      exact gam_Ioo_pos' hab
    by_contra hnone; push Not at hnone
    have hsub : eq.V ⁻¹' Set.Ioo a b ⊆ Sᶜ := fun ω hω hS => hnone ω hS hω
    exact hpos.ne' (measure_mono_null hsub (ae_iff.1 hS_ae))
  set Aplus : Set ℝ := {v : ℝ | ∃ ω ∈ S, eq.V ω = v ∧ 0 < aggX eq.X ω}
  set Azero : Set ℝ := {v : ℝ | ∃ ω ∈ S, eq.V ω = v ∧ 0 ≤ aggX eq.X ω}
  have hAplus_ne : Aplus.Nonempty := by
    by_contra hemp
    have hall : ∀ ω ∈ S, aggX eq.X ω ≤ 0 := fun ω hω =>
      not_lt.1 fun hpos => hemp ⟨eq.V ω, ω, hω, rfl, hpos⟩
    -- If `X ≤ 0` on `S`, then for `V > pbar μ 0 + z` we must have `X < 0`, hence by single-crossing
    -- `X < 0` on all of `S`, so `u < -z` a.s., contradicting `E[u] = 0`!
    obtain ⟨ω0, hω0, hV0⟩ := hS_pos_V (pbar μ 0 + z) (pbar μ 0 + z + 1) (by linarith)
    have hX0_neg : aggX eq.X ω0 < 0 := by
      refine lt_of_le_of_ne (hall ω0 hω0) fun h0 => ?_
      have hb := (hω0.2.2.2.2.1 h0).2
      dsimp only [u, uOf] at hb; rw [h0] at hb
      linarith [(abs_le.1 hb).2, hV0.1]
    have hneg_all : ∀ ω ∈ S, aggX eq.X ω < 0 := by
      intro ω hω
      refine lt_of_le_of_ne (hall ω hω) fun h0 => ?_
      by_cases hcmp : eq.V ω < eq.V ω0
      · have := hsc ω hω ω0 hω0 hcmp
        simp [realSign, h0, hX0_neg, not_lt.2 hX0_neg.le] at this; norm_num at this
      · have := (hω.2.2.2.2.1 h0).2
        dsimp only [u, uOf] at this; rw [h0] at this
        have hV_ge : eq.V ω0 ≤ eq.V ω := not_lt.1 hcmp
        linarith [(abs_le.1 this).2, hV0.1]
    have hu_lt : ∀ᵐ ω ∂P, u ω < -z := hS_ae.mono fun ω hω => (hω.2.2.2.1 (hneg_all ω hω)).2
    have hEu : ∫ ω, u ω ∂P = 0 := integral_uOf_eq_zero eq
    have hu_int : Integrable u P := by
      have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
        eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
      have hpc := pbar_cont μ hVμ
      have hu2_P : Integrable (fun ω => u ω ^ 2) P :=
        (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
          (g := fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) ^ 2)
          ((measurable_fst.sub (hpc.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable
          hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).1
      exact ((integrable_const (1 : ℝ)).add hu2_P).mono'
        (eq.hV_meas.sub (hpc.measurable.comp (aggX_meas eq.hX_meas))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|u ω| - 1), sq_abs (u ω)])
    have hle : ∫ ω, u ω ∂P ≤ -z := by
      calc ∫ ω, u ω ∂P ≤ ∫ _ω : Ω, (-z) ∂P := integral_mono_ae hu_int (integrable_const _) (hu_lt.mono fun _ h => h.le)
        _ = -z := by simp
    linarith [eq.hz]
  have hAzero_ne : Azero.Nonempty := by
    obtain ⟨v, ω, hω, hv, hpos⟩ := hAplus_ne
    exact ⟨v, ω, hω, hv, hpos.le⟩
  have hAzero_bdd : BddBelow Azero := by
    by_contra hunbdd
    have hall : ∀ ω ∈ S, 0 ≤ aggX eq.X ω := by
      intro ω hω
      obtain ⟨ω', hω', hlt⟩ : ∃ ω' ∈ S, eq.V ω' < eq.V ω ∧ 0 ≤ aggX eq.X ω' := by
        by_contra hnone; push Not at hnone
        apply hunbdd
        exact ⟨eq.V ω, fun v ⟨ω', hω', hv, hge⟩ => by
          by_contra hlt; push Not at hlt
          exact (not_le.2 (hnone ω' hω' (by linarith))) hge⟩
      have := hsc ω' hω' ω hω hlt.1
      by_contra hneg; push Not at hneg
      have hs1 : 0 ≤ realSign (aggX eq.X ω') := by
        rcases eq_or_lt_of_le hlt.2 with h0 | hp
        · simp [realSign, ← h0]
        · simp [realSign, hp]
      have hs2 : realSign (aggX eq.X ω) = -1 := by simp [realSign, hneg, not_lt.2 hneg.le]
      linarith
    obtain ⟨ω0, hω0, hV0⟩ := hS_pos_V (pbar μ 0 - z - 1) (pbar μ 0 - z) (by linarith)
    have hX0_pos : 0 < aggX eq.X ω0 := by
      refine lt_of_le_of_ne (hall ω0 hω0) fun h0 => ?_
      have hb := (hω0.2.2.2.2.1 h0.symm).2
      dsimp only [u, uOf] at hb; rw [← h0] at hb
      linarith [(abs_le.1 hb).1, hV0.2]
    have hpos_all : ∀ ω ∈ S, 0 < aggX eq.X ω := by
      intro ω hω
      refine lt_of_le_of_ne (hall ω hω) fun h0 => ?_
      by_cases hcmp : eq.V ω0 < eq.V ω
      · have := hsc ω0 hω0 ω hω hcmp
        simp [realSign, ← h0, hX0_pos] at this; norm_num at this
      · have := (hω.2.2.2.2.1 h0.symm).2
        dsimp only [u, uOf] at this; rw [← h0] at this
        have hV_le : eq.V ω ≤ eq.V ω0 := not_lt.1 hcmp
        linarith [(abs_le.1 this).1, hV0.2]
    have hu_gt : ∀ᵐ ω ∂P, z < u ω := hS_ae.mono fun ω hω => (hω.2.2.1 (hpos_all ω hω)).2
    have hu_int : Integrable u P := by
      have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
        eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
      have hpc := pbar_cont μ hVμ
      have hu2_P : Integrable (fun ω => u ω ^ 2) P :=
        (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
          (g := fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) ^ 2)
          ((measurable_fst.sub (hpc.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable
          hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).1
      exact ((integrable_const (1 : ℝ)).add hu2_P).mono'
        (eq.hV_meas.sub (hpc.measurable.comp (aggX_meas eq.hX_meas))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|u ω| - 1), sq_abs (u ω)])
    -- Same `E[u] = 0` contradiction
    have hEu : ∫ ω, u ω ∂P = 0 := integral_uOf_eq_zero eq
    have hge : z ≤ ∫ ω, u ω ∂P := by
      calc z = ∫ _ω : Ω, z ∂P := by simp
        _ ≤ ∫ ω, u ω ∂P := integral_mono_ae (integrable_const _) hu_int (hu_gt.mono fun _ h => h.le)
    linarith [eq.hz]
  have hAplus_sub : Aplus ⊆ Azero := fun v ⟨ω, hω, hv, hpos⟩ => ⟨ω, hω, hv, hpos.le⟩
  have hAplus_bdd : BddBelow Aplus := hAzero_bdd.mono hAplus_sub
  set vMinus := sInf Azero
  set vPlus := sInf Aplus
  have hvle : vMinus ≤ vPlus :=
    csInf_le_csInf hAzero_bdd hAplus_ne hAplus_sub
  refine ⟨fun i => hgood.mono fun ω h => h.1 i,
    hgood.mono fun ω h => h.2.1,
    hgood.mono fun ω h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    vMinus, vPlus, hvle, ?_, ?_, ?_⟩
  · filter_upwards [hS_ae] with ω hω hlt
    by_contra hge; push Not at hge
    exact not_le.2 hlt (csInf_le hAzero_bdd ⟨ω, hω, rfl, hge⟩)
  · filter_upwards [hS_ae] with ω hω h1 h2
    have hge : 0 ≤ aggX eq.X ω := by
      obtain ⟨v, ⟨ω', hω', hv', h0'⟩, hvlt⟩ := (csInf_lt_iff hAzero_bdd hAzero_ne).1 h1
      have := hsc ω' hω' ω hω (by linarith)
      by_contra hneg; push Not at hneg
      have hs1 : 0 ≤ realSign (aggX eq.X ω') := by
        rcases eq_or_lt_of_le h0' with h0 | hp
        · simp [realSign, ← h0]
        · simp [realSign, hp]
      have hs2 : realSign (aggX eq.X ω) = -1 := by simp [realSign, hneg, not_lt.2 hneg.le]
      linarith
    have hle : aggX eq.X ω ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact not_le.2 h2 (csInf_le hAplus_bdd ⟨ω, hω, rfl, hpos⟩)
    linarith
  · filter_upwards [hS_ae] with ω hω hgt
    obtain ⟨v, ⟨ω', hω', hv', hp'⟩, hvlt⟩ := (csInf_lt_iff hAplus_bdd hAplus_ne).1 hgt
    have := hsc ω' hω' ω hω (by linarith)
    simp only [realSign, hp', ↓reduceIte] at this
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hn
    · simp [h0] at this; norm_num at this
    · simp [hn, not_lt.2 hle] at this; norm_num at this

/-! ### Part 5: Pure-strategy / common-randomisation lower bound (`T-thm:kfb_pure`) -/

/-- Auxiliary function `ψ_z(x) = min(z |x|, x²)`. -/
def psi (z x : ℝ) : ℝ := min (z * |x|) (x ^ 2)

lemma psi_nonneg {z : ℝ} (hz : 0 ≤ z) (x : ℝ) : 0 ≤ psi z x :=
  le_min (mul_nonneg hz (abs_nonneg x)) (sq_nonneg x)

lemma psi_even (z x : ℝ) : psi z (-x) = psi z x := by
  unfold psi; rw [abs_neg, neg_sq]

lemma psi_cont (z : ℝ) : Continuous (psi z) := by
  unfold psi; fun_prop

lemma psi_le_sq (z x : ℝ) : psi z x ≤ x ^ 2 := min_le_right _ _

lemma psi_le_mul_abs (z x : ℝ) : psi z x ≤ z * |x| := min_le_left _ _

lemma psi_eq_sq_of_abs_le {z x : ℝ} (hz : 0 ≤ z) (hx : |x| ≤ z) : psi z x = x ^ 2 := by
  unfold psi
  refine min_eq_right ?_
  rw [← sq_abs x]
  nlinarith [abs_nonneg x]

lemma psi_eq_mul_of_le_abs {z x : ℝ} (hz : 0 ≤ z) (hx : z ≤ |x|) : psi z x = z * |x| := by
  unfold psi
  refine min_eq_left ?_
  rw [← sq_abs x]
  nlinarith [abs_nonneg x]

/-- Exact Gaussian expectation: `E[ψ_z(V)] = 2 Φ(z) - 1 = κ(z)` for `z ≥ 0`. -/
theorem integral_psi_gam {z : ℝ} (hz : 0 ≤ z) :
    ∫ v : ℝ, psi z v ∂gam = kappa z := by
  have hcf : ∫ v : ℝ, psi z v ∂gam = ∫ v : ℝ, psi z v * stdPhi v := by
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    congr 1; ext v
    rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
  rw [hcf]
  have hint : Integrable (fun v : ℝ => psi z v * stdPhi v) volume := by
    have hsq := V77KinOne.sq_mul_stdPhi_integrable
    exact hsq.mono' ((psi_cont z).mul stdPhi_cont).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (mul_nonneg (psi_nonneg hz v) (stdPhi_pos v).le)]
        exact mul_le_mul_of_nonneg_right (psi_le_sq z v) (stdPhi_pos v).le)
  have heven : ∫ v : ℝ, psi z v * stdPhi v = 2 * ∫ v in Set.Ioi (0 : ℝ), psi z v * stdPhi v := by
    rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi]
    have hneg : ∫ v in Set.Iic (0 : ℝ), psi z v * stdPhi v =
        ∫ v in Set.Ioi (0 : ℝ), psi z v * stdPhi v := by
      have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun v : ℝ => psi z v * stdPhi v)
      simp only [neg_zero, psi_even] at h
      have hphi_neg : ∀ v : ℝ, stdPhi (-v) = stdPhi v := fun v => by unfold stdPhi; rw [neg_sq]
      simp_rw [hphi_neg] at h
      exact h.symm
    rw [hneg]; ring
  rw [heven]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 z ∪ Set.Ioi z := by
    ext v; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hv; rcases le_or_gt v z with h1 | h1 <;> [exact Or.inl ⟨hv, h1⟩; exact Or.inr h1]
    · rintro (⟨hv, _⟩ | hv) <;> linarith
  rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have hIoc : ∫ v in Set.Ioc (0 : ℝ) z, psi z v * stdPhi v =
      ∫ v in (0 : ℝ)..z, v ^ 2 * stdPhi v := by
    rw [intervalIntegral.integral_of_le hz]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    rw [psi_eq_sq_of_abs_le hz (by rw [abs_of_pos hv.1]; exact hv.2)]
  have hIoc_val : ∫ v in (0 : ℝ)..z, v ^ 2 * stdPhi v =
      normalCDF z - 1 / 2 - z * stdPhi z := by
    have hder : ∀ v : ℝ, HasDerivAt (fun t : ℝ => -stdTail t - t * stdPhi t)
        (v ^ 2 * stdPhi v) v := by
      intro v
      have h1 := (V77KinOne.hasDerivAt_stdTail v).neg
      have h2 := (hasDerivAt_id v).mul (hasDerivAt_stdPhi v)
      refine (h1.sub h2).congr_deriv ?_
      simp only [id]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := z) (fun v _ => hder v)
      (((continuous_pow 2).mul stdPhi_cont).intervalIntegrable 0 z)
    rw [hftc]
    unfold stdTail
    rw [show 1 - normalCDF 0 = 1 / 2 from stdTail_zero]
    ring
  have hIoi : ∫ v in Set.Ioi z, psi z v * stdPhi v = z * stdPhi z := by
    have heq : ∫ v in Set.Ioi z, psi z v * stdPhi v =
        ∫ v in Set.Ioi z, z * (v * stdPhi v) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv_pos : 0 < v := lt_of_le_of_lt hz hv
      rw [psi_eq_mul_of_le_abs hz (by rw [abs_of_pos hv_pos]; exact hv.le), abs_of_pos hv_pos]
      ring
    rw [heq, integral_const_mul, integral_mul_stdPhi_Ioi z]
  rw [hIoc, hIoc_val, hIoi]
  unfold kappa; ring

private lemma mul_stdPhi_tendsto_atTop :
    Tendsto (fun v : ℝ => v * stdPhi v) atTop (𝓝 0) := by
  have hsq : Tendsto (fun v : ℝ => v ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num)).comp hsq
  have h2 : Tendsto (fun v : ℝ => (√(2 * Real.pi))⁻¹ * ((v ^ 2) ^ ((1 : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * v ^ 2))) atTop (𝓝 0) := by
    have := h1.const_mul (√(2 * Real.pi))⁻¹
    rwa [mul_zero] at this
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  unfold stdPhi
  have hsqrt : (v ^ 2) ^ ((1 : ℝ) / 2) = v := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hv]
  rw [hsqrt]
  have he : -(1 / 2 : ℝ) * v ^ 2 = -(v ^ 2 / 2) := by ring
  rw [he]; ring

/-- Gaussian shift monotonicity: for `z > 0` and every `c ∈ ℝ`,
`E[ψ_z(V - c)] ≥ E[ψ_z(V)]`. -/
theorem integral_psi_shift_ge {z : ℝ} (hz : 0 < z) (c : ℝ) :
    ∫ v : ℝ, psi z v ∂gam ≤ ∫ v : ℝ, psi z (v - c) ∂gam := by
  set F : ℝ → ℝ := fun t => ∫ x : ℝ, psi z x * stdPhi (x + t)
  have hF_eq : ∀ t : ℝ, F t = ∫ v : ℝ, psi z (v - t) ∂gam := by
    intro t
    have hcf : ∫ v : ℝ, psi z (v - t) ∂gam = ∫ v : ℝ, psi z (v - t) * stdPhi v := by
      rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
          (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
      congr 1; ext v
      rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
    rw [hcf]
    have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun v : ℝ => psi z (v - t) * stdPhi v) t
    have hfun : (fun x : ℝ => psi z x * stdPhi (x + t)) =
        fun x : ℝ => psi z (x + t - t) * stdPhi (x + t) := by
      ext x; simp
    dsimp only [F]
    rw [hfun, hsh]
  have hF_even : ∀ t : ℝ, F (-t) = F t := by
    intro t
    dsimp only [F]
    have h := integral_neg_eq_self (fun x : ℝ => psi z x * stdPhi (x + (-t))) volume
    rw [← h]
    refine congrArg (fun g : ℝ → ℝ => ∫ x : ℝ, g x) ?_
    ext x
    rw [psi_even]
    have hphi : stdPhi (-x + -t) = stdPhi (x + t) := by unfold stdPhi; congr 2; ring
    rw [hphi]
  -- Derivative of `F`: `F'(t) = ∫ ψ_z(x) (-(x + t)) φ(x + t) dx = ∫ ψ_z'(x) φ(x + t) dx`
  set ψ' : ℝ → ℝ := fun x =>
    if |x| ≤ z then 2 * x else if 0 < x then z else -z
  have hψ'_meas : Measurable ψ' := by
    refine Measurable.ite (measurableSet_le measurable_abs measurable_const) (by fun_prop) ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  have hψ'_bdd : ∀ x : ℝ, |ψ' x| ≤ 2 * z := by
    intro x; dsimp only [ψ']
    split_ifs with h1 h2
    · rw [abs_mul, abs_of_pos two_pos]; linarith
    · rw [abs_of_pos hz]; linarith
    · rw [abs_neg, abs_of_pos hz]; linarith
  have hψ'_odd : ∀ x : ℝ, ψ' (-x) = -ψ' x := by
    intro x; dsimp only [ψ']
    rw [abs_neg]
    by_cases h1 : |x| ≤ z
    · simp only [h1, ↓reduceIte]; ring
    · simp only [h1, ↓reduceIte]
      have hxne : x ≠ 0 := fun h0 => by subst h0; simp at h1; linarith
      rcases lt_or_gt_of_ne hxne with hneg | hpos
      · simp [hneg, not_lt.2 hneg.le, neg_pos.2 hneg]
      · simp [hpos, not_lt.2 hpos.le, neg_lt_zero.2 hpos]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (∫ x : ℝ, (-ψ' x) * stdPhi (x + t)) t := by
    intro t
    have hbound_int : Integrable (fun x : ℝ =>
        (z * |x|) * (|x| + |t| + 1) * ((√(2 * Real.pi))⁻¹ * Real.exp (-((max 0 (|x| - (|t| + 1))) ^ 2 / 2)))) volume := by
      -- Dominated on `|x| ≤ |t| + 2` (compact) and `|x| > |t| + 2` (Gaussian tail)
      set R := |t| + 2
      have hdom : Integrable (fun x : ℝ =>
          (z * (|x| * (|x| + R))) *
            (if |x| ≤ R then (√(2 * Real.pi))⁻¹ else stdPhi (|x| - (|t| + 1)))) volume := by
        have hcomp : IntegrableOn (fun x : ℝ =>
            (z * (|x| * (|x| + R))) * (√(2 * Real.pi))⁻¹) (Set.Icc (-R) R) volume :=
          (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
        have htail : IntegrableOn (fun x : ℝ =>
            (z * (|x| * (|x| + R))) * stdPhi (|x| - (|t| + 1))) (Set.Icc (-R) R)ᶜ volume := by
          have hpos_int : IntegrableOn (fun x : ℝ =>
              (z * (x * (x + R))) * stdPhi (x - (|t| + 1))) (Set.Ioi R) volume := by
            have hsh : Integrable (fun y : ℝ =>
                (z * ((y + (|t| + 1)) * (y + (|t| + 1) + R))) * stdPhi y) volume := by
              have e : (fun y : ℝ => (z * ((y + (|t| + 1)) * (y + (|t| + 1) + R))) * stdPhi y) =
                  fun y => z * (y ^ 2 * stdPhi y) +
                    z * (2 * (|t| + 1) + R) * (y * stdPhi y) +
                    z * ((|t| + 1) * (|t| + 1 + R)) * stdPhi y := by ext y; ring
              rw [e]
              exact ((V77KinOne.sq_mul_stdPhi_integrable.const_mul _).add
                (mul_stdPhi_integrable.const_mul _)).add (stdPhi_integrable.const_mul _)
            exact (hsh.comp_sub_right (|t| + 1)).integrableOn.congr_fun
              (fun x _ => by ring_nf) measurableSet_Ioi
          have hneg_int : IntegrableOn (fun x : ℝ =>
              (z * ((-x) * ((-x) + R))) * stdPhi ((-x) - (|t| + 1))) (Set.Iio (-R)) volume := by
            have := hpos_int.comp_neg
            have heq : -(Set.Ioi R) = Set.Iio (-R) := by ext x; simp
            rwa [heq] at this
          have hcompl : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
            ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
          rw [hcompl]
          exact (hneg_int.congr_fun (fun x hx => by
            have hxn : x < 0 := by linarith [mem_Iio.1 hx, show 0 < R by positivity]
            show (z * ((-x) * (-x + R))) * stdPhi (-x - (|t| + 1)) =
              (z * (|x| * (|x| + R))) * stdPhi (|x| - (|t| + 1))
            rw [abs_of_neg hxn]) measurableSet_Iio).union
            (hpos_int.congr_fun (fun x hx => by
              have hxp : 0 < x := by linarith [mem_Ioi.1 hx, show 0 < R by positivity]
              dsimp only; rw [abs_of_pos hxp]) measurableSet_Ioi)
        have hI : IntegrableOn (fun x : ℝ =>
            (z * (|x| * (|x| + R))) *
              (if |x| ≤ R then (√(2 * Real.pi))⁻¹ else stdPhi (|x| - (|t| + 1))))
            (Set.Icc (-R) R ∪ (Set.Icc (-R) R)ᶜ) volume :=
          (hcomp.congr_fun (fun x hx => by
            have : |x| ≤ R := abs_le.2 hx; simp [this]) measurableSet_Icc).union
          (htail.congr_fun (fun x hx => by
            have : ¬|x| ≤ R := fun h => hx (abs_le.1 h); simp [this]) measurableSet_Icc.compl)
        rwa [Set.union_compl_self, integrableOn_univ] at hI
      refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hphi_nn : 0 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-((max 0 (|x| - (|t| + 1))) ^ 2 / 2)) := by
        positivity
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz.le (abs_nonneg _)) (by positivity)) hphi_nn)]
      have hle1 : |x| + |t| + 1 ≤ |x| + R := by dsimp only [R]; linarith
      have hle2 : (√(2 * Real.pi))⁻¹ * Real.exp (-((max 0 (|x| - (|t| + 1))) ^ 2 / 2)) ≤
          (if |x| ≤ R then (√(2 * Real.pi))⁻¹ else stdPhi (|x| - (|t| + 1))) := by
        split_ifs with hx
        · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (max 0 (|x| - (|t| + 1)))]))
        · push Not at hx
          have hpos : 0 ≤ |x| - (|t| + 1) := by dsimp only [R] at hx; linarith
          rw [max_eq_right hpos]; rfl
      calc z * |x| * (|x| + |t| + 1) * ((√(2 * Real.pi))⁻¹ * Real.exp (-((max 0 (|x| - (|t| + 1))) ^ 2 / 2)))
          ≤ z * |x| * (|x| + R) * (if |x| ≤ R then (√(2 * Real.pi))⁻¹ else stdPhi (|x| - (|t| + 1))) :=
            mul_le_mul (by nlinarith [mul_nonneg hz.le (abs_nonneg x)]) hle2 hphi_nn
              (by positivity)
        _ = _ := by ring
    have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (s := Metric.ball t 1)
      (F := fun s x => psi z x * stdPhi (x + s))
      (F' := fun s x => psi z x * (-(x + s) * stdPhi (x + s)))
      (bound := fun x => (z * |x|) * (|x| + |t| + 1) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-((max 0 (|x| - (|t| + 1))) ^ 2 / 2))))
      (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => ((psi_cont z).mul (stdPhi_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      (by
        have hsh : Integrable (fun x : ℝ => (x + t) ^ 2 * stdPhi (x + t)) volume :=
          V77KinOne.sq_mul_stdPhi_integrable.comp_add_right t
        have h1 : Integrable (fun x : ℝ => (2 * (x + t) ^ 2 + 2 * t ^ 2) * stdPhi (x + t)) volume :=
          ((hsh.const_mul 2).add ((stdPhi_integrable.comp_add_right t).const_mul (2 * t ^ 2))).congr
            (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
        refine h1.mono' ((psi_cont z).mul (stdPhi_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (psi_nonneg hz.le x) (stdPhi_pos _).le)]
        refine mul_le_mul_of_nonneg_right ?_ (stdPhi_pos _).le
        exact (psi_le_sq z x).trans (by nlinarith [sq_nonneg ((x + t) + t)]))
      ((psi_cont z).mul ((continuous_id.add continuous_const).neg.mul
        (stdPhi_cont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
      (Eventually.of_forall fun x s hs => by
        rw [norm_mul, Real.norm_of_nonneg (psi_nonneg hz.le x), norm_mul,
          norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos _).le]
        have hs' : |s| ≤ |t| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          linarith [abs_sub_abs_le_abs_sub s t]
        have h1 : |x + s| ≤ |x| + |t| + 1 := by linarith [abs_add_le x s]
        have h2 : max 0 (|x| - (|t| + 1)) ≤ |x + s| := by
          refine max_le (abs_nonneg _) ?_
          have habs : |x| - |-s| ≤ |x - (-s)| := abs_sub_abs_le_abs_sub x (-s)
          rw [abs_neg, show x - (-s) = x + s by ring] at habs
          linarith
        have h3 : stdPhi (x + s) ≤
            (√(2 * Real.pi))⁻¹ * Real.exp (-((max 0 (|x| - (|t| + 1))) ^ 2 / 2)) := by
          unfold stdPhi
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have : (max 0 (|x| - (|t| + 1))) ^ 2 ≤ (x + s) ^ 2 := by
            rw [← sq_abs (x + s)]; gcongr
          linarith
        rw [mul_assoc (z * |x|)]
        exact mul_le_mul (psi_le_mul_abs z x)
          (mul_le_mul h1 h3 (stdPhi_pos _).le (by positivity))
          (mul_nonneg (abs_nonneg _) (stdPhi_pos _).le) (by positivity))
      hbound_int
      (Eventually.of_forall fun x s _ =>
        ((hasDerivAt_stdPhi (x + s)).comp s ((hasDerivAt_id s).const_add x)).const_mul (psi z x)
          |>.congr_deriv (by simp [mul_one]))).2
    -- Integrate by parts: `∫ ψ(x) (-(x+t) φ(x+t)) dx = -∫ ψ'(x) φ(x+t) dx`
    -- Wait: let's check the sign! `d/dx (ψ(x) φ(x+t)) = ψ'(x) φ(x+t) + ψ(x) (-(x+t) φ(x+t))`.
    -- So `∫ ψ(x) (-(x+t) φ(x+t)) dx = -∫ ψ'(x) φ(x+t) dx`!
    -- Since `ψ'` is odd and `ψ'(x) ≥ 0` for `x > 0`, `-∫ ψ'(x) φ(x+t) dx = ∫_0^∞ ψ'(x) (φ(x-t) - φ(x+t)) dx ≥ 0` for `t ≥ 0`!
    -- So we return `∫ (-ψ' x) * stdPhi (x + t)`!
    have hibp : ∫ x : ℝ, psi z x * (-(x + t) * stdPhi (x + t)) =
        ∫ x : ℝ, (-ψ' x) * stdPhi (x + t) := by
      have hG_tend_top : Tendsto (fun x : ℝ => psi z x * stdPhi (x + t)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (psi_nonneg hz.le x) (stdPhi_pos _).le)
          (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
              exact mul_le_mul_of_nonneg_right (psi_le_mul_abs z x) (stdPhi_pos _).le) ?_
        have h1 : Tendsto (fun x : ℝ => z * ((x + t) * stdPhi (x + t) - t * stdPhi (x + t))) atTop (𝓝 0) := by
          have ht : Tendsto (fun x : ℝ => x + t) atTop atTop :=
            tendsto_id.atTop_add tendsto_const_nhds
          have ha := mul_stdPhi_tendsto_atTop.comp ht
          have hb := (V77KinOne.stdPhi_tendsto_atTop.comp ht).const_mul t
          simpa using (ha.sub hb).const_mul z
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply, id_eq, abs_of_nonneg hx]; ring
      have hG_tend_bot : Tendsto (fun x : ℝ => psi z x * stdPhi (x + t)) atBot (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (psi_nonneg hz.le x) (stdPhi_pos _).le)
          (by filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
              exact mul_le_mul_of_nonneg_right (psi_le_mul_abs z x) (stdPhi_pos _).le) ?_
        have h2 : Tendsto (fun x : ℝ => z * ((-x) * stdPhi ((-x) + (-t)))) atBot (𝓝 0) := by
          have ht := tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := -t))
          have ha := mul_stdPhi_tendsto_atTop.comp ht
          have hb := (V77KinOne.stdPhi_tendsto_atTop.comp ht).const_mul (-t)
          refine (by simpa using (ha.sub hb).const_mul z :
            Tendsto (fun x : ℝ => z * (((-x) + (-t)) * stdPhi ((-x) + (-t)) -
              (-t) * stdPhi ((-x) + (-t)))) atBot (𝓝 0)).congr' ?_
          filter_upwards with x; ring
        refine h2.congr' ?_
        filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
        rw [abs_of_nonpos hx]
        have : stdPhi (-x + -t) = stdPhi (x + t) := by unfold stdPhi; congr 2; ring
        rw [this]; ring
      have hsum_int : Integrable (fun x : ℝ =>
          ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t))) volume := by
        have h1 : Integrable (fun x : ℝ => ψ' x * stdPhi (x + t)) volume :=
          ((stdPhi_integrable.comp_add_right t).const_mul (2 * z)).mono'
            (hψ'_meas.mul (stdPhi_cont.measurable.comp (by fun_prop))).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos _).le]
              exact mul_le_mul_of_nonneg_right (hψ'_bdd x) (stdPhi_pos _).le)
        have h2 : Integrable (fun x : ℝ => psi z x * (-(x + t) * stdPhi (x + t))) volume := by
          have hsh : Integrable (fun x : ℝ => |x + t| * stdPhi (x + t)) volume :=
            mul_stdPhi_integrable.norm.comp_add_right t |>.congr (Eventually.of_forall fun x => by
              simp [Real.norm_eq_abs, abs_of_pos (stdPhi_pos _)])
          have hsh2 : Integrable (fun x : ℝ => (x + t) ^ 2 * stdPhi (x + t)) volume :=
            V77KinOne.sq_mul_stdPhi_integrable.comp_add_right t
          refine ((hsh2.add (hsh.const_mul |t|)).const_mul z).mono'
            ((psi_cont z).mul ((continuous_id.add continuous_const).neg.mul
              (stdPhi_cont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [norm_mul, Real.norm_of_nonneg (psi_nonneg hz.le x), norm_mul,
                norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos _).le]
              have hax : |x| ≤ |x + t| + |t| := by
                have := abs_add_le (x + t) (-t); simpa [abs_neg] using this
              calc psi z x * (|x + t| * stdPhi (x + t))
                  ≤ (z * |x|) * (|x + t| * stdPhi (x + t)) :=
                    mul_le_mul_of_nonneg_right (psi_le_mul_abs z x) (mul_nonneg (abs_nonneg _) (stdPhi_pos _).le)
                _ ≤ (z * (|x + t| + |t|)) * (|x + t| * stdPhi (x + t)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax hz.le)
                      (mul_nonneg (abs_nonneg _) (stdPhi_pos _).le)
                _ = z * ((x + t) ^ 2 * stdPhi (x + t) + |t| * (|x + t| * stdPhi (x + t))) := by
                    rw [← sq_abs (x + t)]; ring)
        exact h1.add h2
      have hderiv_piece : ∀ x : ℝ, x ≠ -z → x ≠ z →
          HasDerivAt (fun s => psi z s * stdPhi (s + t))
            (ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t))) x := by
        intro x hxm hxp
        have hψd : HasDerivAt (psi z) (ψ' x) x := by
          rcases lt_or_gt_of_ne hxm with h1 | h1
          · have heq : psi z =ᶠ[𝓝 x] fun s => -z * s := by
              filter_upwards [Iio_mem_nhds h1] with s hs
              have hs_neg : s < 0 := lt_trans hs (by linarith)
              have hs_abs : z ≤ |s| := by rw [abs_of_neg hs_neg]; linarith [hs.out]
              rw [psi_eq_mul_of_le_abs hz.le hs_abs, abs_of_neg hs_neg]; ring
            have hψ'x : ψ' x = -z := by
              dsimp only [ψ']
              have hx_neg : x < 0 := by linarith
              rw [if_neg (by rw [abs_of_neg hx_neg]; linarith),
                if_neg (by linarith)]
            rw [hψ'x]
            exact ((hasDerivAt_id x).const_mul (-z)).congr_of_eventuallyEq heq |>.congr_deriv (by ring)
          · rcases lt_or_gt_of_ne hxp with h2 | h2
            · have heq : psi z =ᶠ[𝓝 x] fun s => s ^ 2 := by
                filter_upwards [Ioo_mem_nhds h1 h2] with s hs
                exact psi_eq_sq_of_abs_le hz.le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
              have hψ'x : ψ' x = 2 * x := by
                dsimp only [ψ']; rw [if_pos (abs_le.2 ⟨h1.le, h2.le⟩)]
              rw [hψ'x]
              exact (hasDerivAt_pow 2 x).congr_of_eventuallyEq heq |>.congr_deriv (by push_cast; ring)
            · have heq : psi z =ᶠ[𝓝 x] fun s => z * s := by
                filter_upwards [Ioi_mem_nhds h2] with s hs
                have hs_pos : 0 < s := lt_trans hz hs
                have hs_abs : z ≤ |s| := by rw [abs_of_pos hs_pos]; linarith [hs.out]
                rw [psi_eq_mul_of_le_abs hz.le hs_abs, abs_of_pos hs_pos]
              have hψ'x : ψ' x = z := by
                dsimp only [ψ']
                have hx_pos : 0 < x := lt_trans hz h2
                rw [if_neg (by rw [abs_of_pos hx_pos]; linarith),
                  if_pos hx_pos]
              rw [hψ'x]
              exact ((hasDerivAt_id x).const_mul z).congr_of_eventuallyEq heq |>.congr_deriv (by ring)
        have h2 : HasDerivAt (fun s => stdPhi (s + t)) (-(x + t) * stdPhi (x + t)) x := by
          have := (hasDerivAt_stdPhi (x + t)).comp x ((hasDerivAt_id x).add_const t)
          exact this.congr_deriv (by ring)
        exact (hψd.mul h2).congr_deriv (by ring)
      -- Sum the three pieces: `(-∞, -z)`, `(-z, z)`, `(z, +∞)`
      have hL : ∫ x in Set.Iic (-z), (ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t))) =
          psi z (-z) * stdPhi (-z + t) := by
        have hcont_G : Continuous fun s : ℝ => psi z s * stdPhi (s + t) :=
          (psi_cont z).mul (stdPhi_cont.comp (continuous_id.add continuous_const))
        have := integral_Iic_of_hasDerivAt_of_tendsto
          (f := fun s => psi z s * stdPhi (s + t))
          (f' := fun x => ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t)))
          (a := -z) (m := 0)
          hcont_G.continuousAt.continuousWithinAt
          (fun x hx => hderiv_piece x hx.out.ne (by linarith [hx.out]))
          hsum_int.integrableOn hG_tend_bot
        simpa using this
      have hM : ∫ x in Set.Ioc (-z) z, (ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t))) =
          psi z z * stdPhi (z + t) - psi z (-z) * stdPhi (-z + t) := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          ((psi_cont z).mul (stdPhi_cont.comp (continuous_id.add continuous_const))).continuousOn
          (fun x hx => hderiv_piece x hx.1.ne' hx.2.ne)
          hsum_int.intervalIntegrable
      have hR : ∫ x in Set.Ioi z, (ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t))) =
          -psi z z * stdPhi (z + t) := by
        have hcont_G : Continuous fun s : ℝ => psi z s * stdPhi (s + t) :=
          (psi_cont z).mul (stdPhi_cont.comp (continuous_id.add continuous_const))
        have := integral_Ioi_of_hasDerivAt_of_tendsto
          (f := fun s => psi z s * stdPhi (s + t))
          (f' := fun x => ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t)))
          (a := z) (m := 0)
          hcont_G.continuousAt.continuousWithinAt
          (fun x hx => hderiv_piece x (by linarith [hx.out]) hx.out.ne')
          hsum_int.integrableOn hG_tend_top
        simpa using this
      have htot : ∫ x : ℝ, (ψ' x * stdPhi (x + t) + psi z x * (-(x + t) * stdPhi (x + t))) = 0 := by
        have hu : Set.univ = Set.Iic (-z) ∪ (Set.Ioc (-z) z ∪ Set.Ioi z) := by
          ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
          by_cases h1 : x ≤ -z
          · exact Or.inl h1
          · push Not at h1
            by_cases h2 : x ≤ z
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr (lt_of_not_ge h2))
        rw [← setIntegral_univ, hu,
          setIntegral_union (Set.disjoint_union_right.2 ⟨Set.Iic_disjoint_Ioc le_rfl,
            Set.Iic_disjoint_Ioi (by linarith)⟩) (measurableSet_Ioc.union measurableSet_Ioi)
            hsum_int.integrableOn hsum_int.integrableOn,
          setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            hsum_int.integrableOn hsum_int.integrableOn,
          hL, hM, hR]
        ring
      have h1 : Integrable (fun x : ℝ => ψ' x * stdPhi (x + t)) volume :=
        ((stdPhi_integrable.comp_add_right t).const_mul (2 * z)).mono'
          (hψ'_meas.mul (stdPhi_cont.measurable.comp (by fun_prop))).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos _).le]
            exact mul_le_mul_of_nonneg_right (hψ'_bdd x) (stdPhi_pos _).le)
      have h2 : Integrable (fun x : ℝ => psi z x * (-(x + t) * stdPhi (x + t))) volume := by
        have hsh : Integrable (fun x : ℝ => |x + t| * stdPhi (x + t)) volume :=
          mul_stdPhi_integrable.norm.comp_add_right t |>.congr (Eventually.of_forall fun x => by
            simp [Real.norm_eq_abs, abs_of_pos (stdPhi_pos _)])
        have hsh2 : Integrable (fun x : ℝ => (x + t) ^ 2 * stdPhi (x + t)) volume :=
          V77KinOne.sq_mul_stdPhi_integrable.comp_add_right t
        refine ((hsh2.add (hsh.const_mul |t|)).const_mul z).mono'
          ((psi_cont z).mul ((continuous_id.add continuous_const).neg.mul
            (stdPhi_cont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_of_nonneg (psi_nonneg hz.le x), norm_mul,
              norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos _).le]
            have hax : |x| ≤ |x + t| + |t| := by
              have := abs_add_le (x + t) (-t); simpa [abs_neg] using this
            calc psi z x * (|x + t| * stdPhi (x + t))
                ≤ (z * |x|) * (|x + t| * stdPhi (x + t)) :=
                  mul_le_mul_of_nonneg_right (psi_le_mul_abs z x) (mul_nonneg (abs_nonneg _) (stdPhi_pos _).le)
              _ ≤ (z * (|x + t| + |t|)) * (|x + t| * stdPhi (x + t)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax hz.le)
                    (mul_nonneg (abs_nonneg _) (stdPhi_pos _).le)
              _ = z * ((x + t) ^ 2 * stdPhi (x + t) + |t| * (|x + t| * stdPhi (x + t))) := by
                  rw [← sq_abs (x + t)]; ring)
      rw [integral_add h1 h2] at htot
      have heq_neg : (fun x : ℝ => -ψ' x * stdPhi (x + t)) = fun x => -(ψ' x * stdPhi (x + t)) := by
        ext x; ring
      rw [heq_neg, integral_neg]
      linarith
    -- Actually return `∫ (-ψ' x) * stdPhi (x + t)` via `hdiff`
    exact hdiff.congr_deriv hibp
  -- Actually note `hF_deriv` has `-ψ'`, so for `t ≥ 0` the derivative is `≥ 0`:
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hF_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht0 : 0 ≤ t := interior_subset ht
    -- We need `0 ≤ ∫ (-ψ' x) * stdPhi (x + t) dx = ∫_0^∞ ψ' x * (stdPhi (x - t) - stdPhi (x + t)) dx`
    have hderiv_eq : deriv F t = ∫ x : ℝ, (-ψ' x) * stdPhi (x + t) := by
      have hd := (hF_deriv t).deriv
      exact hd
    rw [hderiv_eq]
    have h1 : Integrable (fun x : ℝ => (-ψ' x) * stdPhi (x + t)) volume :=
      ((stdPhi_integrable.comp_add_right t).const_mul (2 * z)).mono'
        (hψ'_meas.neg.mul (stdPhi_cont.measurable.comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos _).le]
          exact mul_le_mul_of_nonneg_right (hψ'_bdd x) (stdPhi_pos _).le)
    rw [← integral_add_compl measurableSet_Ioi h1, compl_Ioi]
    have hneg : ∫ x in Set.Iic (0 : ℝ), (-ψ' x) * stdPhi (x + t) =
        ∫ x in Set.Ioi (0 : ℝ), ψ' x * stdPhi (x - t) := by
      have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x : ℝ => (-ψ' x) * stdPhi (x + t))
      simp only [neg_zero] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [hψ'_odd, neg_neg]
      have hphi : stdPhi (-x + t) = stdPhi (x - t) := by unfold stdPhi; congr 2; ring
      rw [hphi]
    rw [hneg]
    have h2 : IntegrableOn (fun x : ℝ => ψ' x * stdPhi (x - t)) (Set.Ioi 0) volume :=
      (((stdPhi_integrable.comp_sub_right t).const_mul (2 * z)).mono'
        (hψ'_meas.mul (stdPhi_cont.measurable.comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          change ‖ψ' x * stdPhi (x - t)‖ ≤ 2 * z * stdPhi (x - t)
          rw [norm_mul, Real.norm_of_nonneg (stdPhi_pos _).le, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ'_bdd x) (stdPhi_pos _).le)).integrableOn
    have hadd_eq : (∫ x in Set.Ioi (0 : ℝ), (-ψ' x) * stdPhi (x + t)) +
        (∫ x in Set.Ioi (0 : ℝ), ψ' x * stdPhi (x - t)) =
        ∫ x in Set.Ioi (0 : ℝ), ((-ψ' x) * stdPhi (x + t) + ψ' x * stdPhi (x - t)) :=
      (integral_add h1.integrableOn h2).symm
    rw [hadd_eq]
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hψ'_nn : 0 ≤ ψ' x := by dsimp only [ψ']; split_ifs <;> linarith
    have hphi_le : stdPhi (x + t) ≤ stdPhi (x - t) := by
      unfold stdPhi
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith
    have hrew : (-ψ' x) * stdPhi (x + t) + ψ' x * stdPhi (x - t) =
        ψ' x * (stdPhi (x - t) - stdPhi (x + t)) := by ring
    exact hrew ▸ mul_nonneg hψ'_nn (sub_nonneg.2 hphi_le)
  have h0 : F 0 = ∫ v : ℝ, psi z v ∂gam := by simpa using hF_eq 0
  rw [← h0, ← hF_eq c]
  rcases le_total 0 c with hc | hc
  · exact hF_mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hc hc
  · rw [← hF_even c]
    exact hF_mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (0 : ℝ) ≤ -c by linarith) (by linarith)

/-- **`T-thm:kfb_pure`**: for every `N ≥ 1`, `z > 0`, and every pure-strategy / common-randomisation
equilibrium `CommonEq P N z`, we have `w > 2 Φ(z) - 1 = κ(z)`. -/
theorem thm_kfb_pure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    kappa z < wVal (muOf P eq.V eq.X) := by
  set μ := muOf P eq.V eq.X
  set u := uOf μ eq.V eq.X
  set C0 := pbar μ 0
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  obtain ⟨_, _, htri, vMinus, vPlus, hvle, hneg, hzero, hpos⟩ := lem_kfb_sign eq
  -- `v0` is the point of `[vMinus, vPlus]` nearest to `C0`
  set v0 : ℝ := max vMinus (min vPlus C0)
  have hv0_ge : vMinus ≤ v0 := le_max_left _ _
  have hv0_le : v0 ≤ vPlus := max_le hvle (min_le_left _ _)
  -- Pointwise a.s. inequality: `(V - v0) * u ≥ ψ_z(V - v0)`, strict on `{V > vPlus}`
  have hne_end : ∀ᵐ ω ∂P, eq.V ω ≠ vMinus ∧ eq.V ω ≠ vPlus := by
    have : NullSingletonClass gam := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h1 : P (eq.V ⁻¹' {vMinus}) = 0 := by
      rw [← Measure.map_apply eq.hV_meas (measurableSet_singleton _), eq.hV_law, measure_singleton]
    have h2 : P (eq.V ⁻¹' {vPlus}) = 0 := by
      rw [← Measure.map_apply eq.hV_meas (measurableSet_singleton _), eq.hV_law, measure_singleton]
    have hae1 : ∀ᵐ ω ∂P, eq.V ω ≠ vMinus := by
      rw [ae_iff]; exact measure_mono_null (fun ω hω => by simpa using hω) h1
    have hae2 : ∀ᵐ ω ∂P, eq.V ω ≠ vPlus := by
      rw [ae_iff]; exact measure_mono_null (fun ω hω => by simpa using hω) h2
    filter_upwards [hae1, hae2] with ω h1 h2
    exact ⟨h1, h2⟩
  have hpw_ae : ∀ᵐ ω ∂P, psi z (eq.V ω - v0) ≤ (eq.V ω - v0) * u ω := by
    filter_upwards [htri, hneg, hzero, hpos, hne_end] with ω htr hn hz0 hp hend
    by_cases hgt : vPlus < eq.V ω
    · have hu_gt : z < u ω := (htr.1 (hp hgt)).2
      have hd : 0 < eq.V ω - v0 := by linarith
      calc psi z (eq.V ω - v0) ≤ z * |eq.V ω - v0| := psi_le_mul_abs z _
        _ = z * (eq.V ω - v0) := by rw [abs_of_pos hd]
        _ ≤ (eq.V ω - v0) * u ω := by nlinarith
    · by_cases hlt : eq.V ω < vMinus
      · have hu_lt : u ω < -z := (htr.2.1 (hn hlt)).2
        have hd : eq.V ω - v0 < 0 := by linarith
        calc psi z (eq.V ω - v0) ≤ z * |eq.V ω - v0| := psi_le_mul_abs z _
          _ = z * (-(eq.V ω - v0)) := by rw [abs_of_neg hd]
          _ ≤ (eq.V ω - v0) * u ω := by nlinarith
      · have h1 : vMinus < eq.V ω := lt_of_le_of_ne (not_lt.1 hlt) hend.1.symm
        have h2 : eq.V ω < vPlus := lt_of_le_of_ne (not_lt.1 hgt) hend.2
        have hX0 := hz0 h1 h2
        have hu_eq : u ω = eq.V ω - C0 := (htr.2.2 hX0).1
        rw [hu_eq]
        refine (psi_le_sq z _).trans ?_
        dsimp only [v0]
        by_cases hc1 : C0 < vMinus
        · rw [min_eq_right (le_trans hc1.le hvle), max_eq_left hc1.le]; nlinarith
        · push Not at hc1
          by_cases hc2 : vPlus < C0
          · rw [min_eq_left hc2.le, max_eq_right hvle]; nlinarith
          · push Not at hc2
            rw [min_eq_right hc2, max_eq_right hc1]; ring_nf; rfl
  -- Strict inequality on `{V > vPlus}`, which has positive `P`-measure
  have hstrict_set : ∀ᵐ ω ∂P, vPlus < eq.V ω → psi z (eq.V ω - v0) < (eq.V ω - v0) * u ω := by
    filter_upwards [htri, hpos] with ω htr hp hgt
    have hu_gt : z < u ω := (htr.1 (hp hgt)).2
    have hd : 0 < eq.V ω - v0 := by linarith
    calc psi z (eq.V ω - v0) ≤ z * |eq.V ω - v0| := psi_le_mul_abs z _
      _ = z * (eq.V ω - v0) := by rw [abs_of_pos hd]
      _ < (eq.V ω - v0) * u ω := by nlinarith
  have hpos_meas : 0 < P (eq.V ⁻¹' Set.Ioi vPlus) := by
    rw [← Measure.map_apply eq.hV_meas measurableSet_Ioi, eq.hV_law]
    exact lt_of_lt_of_le (gam_Ioo_pos' (by linarith : vPlus < vPlus + 1))
      (measure_mono Set.Ioo_subset_Ioi_self)
  -- Integrability and expectation identities
  have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
    eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
  have hpc := pbar_cont μ hVμ
  have hVu_int : Integrable (fun ω => eq.V ω * u ω) P :=
    (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
      (g := fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2))
      (measurable_fst.mul (measurable_fst.sub (hpc.measurable.comp measurable_snd))).aestronglyMeasurable
      hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).2.2.1
  have hu_int : Integrable u P := by
    have hu2_P : Integrable (fun ω => u ω ^ 2) P :=
      (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
        (g := fun vx : ℝ × ℝ => (vx.1 - pbar μ vx.2) ^ 2)
        ((measurable_fst.sub (hpc.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable
        hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).1
    exact ((integrable_const (1 : ℝ)).add hu2_P).mono'
      (eq.hV_meas.sub (hpc.measurable.comp (aggX_meas eq.hX_meas))).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|u ω| - 1), sq_abs (u ω)])
  have hdiff_int : Integrable (fun ω => (eq.V ω - v0) * u ω) P := by
    have : (fun ω => (eq.V ω - v0) * u ω) = fun ω => eq.V ω * u ω - v0 * u ω := by ext ω; ring
    rw [this]; exact hVu_int.sub (hu_int.const_mul v0)
  have hpsi_int : Integrable (fun ω => psi z (eq.V ω - v0)) P := by
    have hgam_int : Integrable (fun v : ℝ => psi z (v - v0)) gam := by
      have hv2 : Integrable (fun v : ℝ => (v - v0) ^ 2) gam := by
        have e : (fun v : ℝ => (v - v0) ^ 2) = fun v => (v * v - (2 * v0) * v) + v0 ^ 2 := by ext v; ring
        rw [e]; exact ((V77KyleU.EG.id.mul V77KyleU.EG.id).integrable.sub
          (V77KyleU.EG.id.integrable.const_mul _)).add (integrable_const _)
      exact hv2.mono' ((psi_cont z).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (psi_nonneg eq.hz.le _)]; exact psi_le_sq z _)
    rw [← eq.hV_law] at hgam_int
    exact (integrable_map_measure (by have := psi_cont z; fun_prop) eq.hV_meas.aemeasurable).1 hgam_int
  have hEu_zero : ∫ ω, u ω ∂P = 0 := integral_uOf_eq_zero eq
  have hw_eq : wVal μ = ∫ ω, (eq.V ω - v0) * u ω ∂P := by
    have e : (fun ω => (eq.V ω - v0) * u ω) = fun ω => eq.V ω * u ω - v0 * u ω := by ext ω; ring
    rw [e, integral_sub hVu_int (hu_int.const_mul v0), integral_const_mul, hEu_zero, mul_zero, sub_zero]
    have h := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
      (f := fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2))
      hT_meas.aemeasurable (by
        have := (pbar_cont μ hVμ).measurable; fun_prop : Measurable _).aestronglyMeasurable
    exact (h.symm.trans (lem_kfb_proj μ hVμ).2.2.2.1).symm
  have hstrict : ∫ ω, psi z (eq.V ω - v0) ∂P < ∫ ω, (eq.V ω - v0) * u ω ∂P := by
    have hgap_nn : 0 ≤ᵐ[P] fun ω => (eq.V ω - v0) * u ω - psi z (eq.V ω - v0) :=
      hpw_ae.mono fun ω h => by
        show 0 ≤ (eq.V ω - v0) * u ω - psi z (eq.V ω - v0); linarith
    have hgap_pos : 0 < ∫ ω, ((eq.V ω - v0) * u ω - psi z (eq.V ω - v0)) ∂P := by
      rw [integral_pos_iff_support_of_nonneg_ae hgap_nn (hdiff_int.sub hpsi_int)]
      have hsub : eq.V ⁻¹' Set.Ioi vPlus ∩ {ω | vPlus < eq.V ω → psi z (eq.V ω - v0) < (eq.V ω - v0) * u ω} ⊆
          Function.support (fun ω => (eq.V ω - v0) * u ω - psi z (eq.V ω - v0)) := by
        intro ω ⟨h1, h2⟩
        exact ne_of_gt (sub_pos.2 (h2 h1))
      have hsame : P (eq.V ⁻¹' Set.Ioi vPlus ∩ {ω | vPlus < eq.V ω → psi z (eq.V ω - v0) < (eq.V ω - v0) * u ω}) =
          P (eq.V ⁻¹' Set.Ioi vPlus) := by
        refine measure_congr (hstrict_set.mono fun ω hω => ?_)
        exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
      exact lt_of_lt_of_le (by rwa [hsame]) (measure_mono hsub)
    rw [integral_sub hdiff_int hpsi_int] at hgap_pos
    linarith
  have hshift_eq : ∫ ω, psi z (eq.V ω - v0) ∂P = ∫ v : ℝ, psi z (v - v0) ∂gam := by
    have h := integral_map (μ := P) (φ := eq.V) (f := fun v : ℝ => psi z (v - v0))
      eq.hV_meas.aemeasurable (by have := psi_cont z; fun_prop : Measurable _).aestronglyMeasurable
    rw [eq.hV_law] at h
    exact h.symm
  calc kappa z = ∫ v : ℝ, psi z v ∂gam := (integral_psi_gam eq.hz.le).symm
    _ ≤ ∫ v : ℝ, psi z (v - v0) ∂gam := integral_psi_shift_ge eq.hz v0
    _ = ∫ ω, psi z (eq.V ω - v0) ∂P := hshift_eq.symm
    _ < ∫ ω, (eq.V ω - v0) * u ω ∂P := hstrict
    _ = wVal μ := hw_eq.symm

/-! ### Part 6: Unconditional upgrades (`T-thm:kin_one`, `T-cor:kin_rev (ii)`, `T-cor:kfb_sharp`, `T-thm:kfb_mono`) -/

/-- **`T-thm:kin_one` (FULL, unconditional)**: for `N = 1`, `z > 0`, and every mixed equilibrium
`μ` of `(V, X)` at fee `z` (which is a common-randomisation equilibrium with `N = 1`!):
1. `z² Φ̄(z) / 11.6 ≤ 1/2 - lVal μ`,
2. `(min z 1)² / 75 ≤ 1/2 - lVal μ`,
3. `z ≥ 0.6745 → 1/2 < wVal μ`. -/
theorem kin_one_unconditional (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {z : ℝ} (hz : 0 < z)
    (hopt : ∀ᵐ vx ∂μ, ∀ x' : ℝ,
      x' * (vx.1 - pbar μ x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ vx.2) - z * |vx.2|) :
    z ^ 2 * stdTail z / (116 / 10) ≤ 1 / 2 - lVal μ ∧
    (min z 1) ^ 2 / 75 ≤ 1 / 2 - lVal μ ∧
    ((6745 / 10000 : ℝ) ≤ z → (1 : ℝ) / 2 < wVal μ) := by
  -- View `μ` as a `CommonEq μ 1 z`
  have hagg : aggX (fun _ : Fin 1 => (Prod.snd : ℝ × ℝ → ℝ)) = Prod.snd := by
    ext vx; simp [aggX]
  have hmu_eq : muOf μ Prod.fst (fun _ : Fin 1 => Prod.snd) = μ := by
    unfold muOf; rw [hagg]; exact Measure.map_id
  have hoth : ∀ i : Fin 1, otherX (fun _ : Fin 1 => (Prod.snd : ℝ × ℝ → ℝ)) i = fun _ => 0 := by
    intro i; ext vx; simp [otherX, hagg]
  let eq1 : CommonEq μ 1 z :=
    { hN := le_rfl
      hz := hz
      V := Prod.fst
      X := fun _ => Prod.snd
      hV_meas := measurable_fst
      hX_meas := fun _ => measurable_snd
      hV_law := hV
      hopt := fun i => by
        rw [hmu_eq, hagg, hoth i]
        simpa using hopt }
  have hw_gt : kappa z < wVal μ := by
    have := thm_kfb_pure eq1
    rwa [hmu_eq] at this
  exact ⟨kin_one_main μ hV hz hopt,
    kin_one_min μ hV hz hopt (fun _ => hw_gt),
    fun hz' => kin_one_w_gt_half hz' hw_gt⟩

/-- **`T-cor:kin_rev (ii)` (FULL, unconditional)**: for every common-randomisation equilibrium
`CommonEq P N z`, `lVal μ < l0 N` in all four printed numeric regimes (`N = 2, 3, 5, 10`) and
in general whenever `N / (N + 1) ≤ κ(z)`. -/
theorem cor_kin_rev_ii_unconditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    let μ := muOf P eq.V eq.X
    let w := wVal μ
    let l := lVal μ
    ((N : ℝ) / ((N : ℝ) + 1) ≤ kappa z → |l| < l0 (N : ℝ) ∧ l < l0 (N : ℝ)) ∧
    ((968 / 1000 : ℝ) ≤ z → (N : ℝ) / ((N : ℝ) + 1) ≤ 2 / 3 → l < l0 (N : ℝ)) ∧
    ((1151 / 1000 : ℝ) ≤ z → (N : ℝ) / ((N : ℝ) + 1) ≤ 3 / 4 → l < l0 (N : ℝ)) ∧
    ((1383 / 1000 : ℝ) ≤ z → (N : ℝ) / ((N : ℝ) + 1) ≤ 5 / 6 → l < l0 (N : ℝ)) ∧
    ((1691 / 1000 : ℝ) ≤ z → (N : ℝ) / ((N : ℝ) + 1) ≤ 10 / 11 → l < l0 (N : ℝ)) := by
  intro μ w l
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  have hw_gt : kappa z < w := thm_kfb_pure eq
  have hw_le : w ≤ 1 := (kin_w_mem_Icc μ hVμ).2
  have hl_sq : l ^ 2 ≤ w * (1 - w) := kin_loss_sq_le μ hVμ
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast eq.hN
  refine ⟨fun hk => cor_kin_rev_ii hN1 hk hw_gt hw_le hl_sq,
    fun hz hN => (cor_kin_rev_ii hN1 (hN.trans (V77KinIdentities.kappa_ge_two_thirds hz)) hw_gt hw_le hl_sq).2,
    fun hz hN => (cor_kin_rev_ii hN1 (hN.trans (V77KinIdentities.kappa_ge_three_fourths hz)) hw_gt hw_le hl_sq).2,
    fun hz hN => (cor_kin_rev_ii hN1 (hN.trans (V77KinIdentities.kappa_ge_five_sixths hz)) hw_gt hw_le hl_sq).2,
    fun hz hN => (cor_kin_rev_ii hN1 (hN.trans (V77KinIdentities.kappa_ge_ten_elevenths hz)) hw_gt hw_le hl_sq).2⟩

/-- **`T-cor:kfb_sharp`** lower bound: in every pure-strategy or common-randomisation equilibrium
at fee `z > 0`, `z * cPlus * (1 - z² / 6) < wVal μ`. -/
theorem cor_kfb_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z) :
    z * cPlus * (1 - z ^ 2 / 6) < wVal (muOf P eq.V eq.X) := by
  have hk := thm_kfb_pure eq
  have hle : z * cPlus * (1 - z ^ 2 / 6) ≤ kappa z := by
    have := V77KyleFeeBounds.cPlus_mul_sub_kappa_le eq.hz.le
    linarith
  exact lt_of_le_of_lt hle hk

/-- **`T-thm:kfb_mono`**: for any common-randomisation equilibrium `CommonEq P N z` with
`Monotone (pbar μ)`, we have `κ(z) < w ≤ κ(z) + 3^(1/4) √(w / N) ≤ κ(z) + 3^(1/4) / √N`. -/
theorem thm_kfb_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {z : ℝ} (eq : CommonEq P N z)
    (hpm : Monotone (pbar (muOf P eq.V eq.X))) :
    let μ := muOf P eq.V eq.X
    let w := wVal μ
    kappa z < w ∧
    w ≤ kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ∧
    kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ≤
      kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ) := by
  intro μ w
  haveI : IsProbabilityMeasure μ := muOf_isProbabilityMeasure P eq.hV_meas eq.hX_meas
  have hVμ : μ.map Prod.fst = gam := muOf_fst P eq.hV_meas eq.hX_meas eq.hV_law
  have hlow : kappa z < w := thm_kfb_pure eq
  have hw_mem := kin_w_mem_Icc μ hVμ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one eq.hN)
  set C0 := pbar μ 0
  set f : ℝ → ℝ := fun v => max (-z) (min z (v - C0))
  set u := uOf μ eq.V eq.X
  set a := aOf μ eq.X
  obtain ⟨_, _, htri, _⟩ := lem_kfb_sign eq
  have hf_meas : Measurable f :=
    measurable_const.max (measurable_const.min (measurable_id.sub measurable_const))
  -- Pointwise identity: `u = f(V) + (1/N) * X * a` a.s.
  have hpt : ∀ᵐ ω ∂P, u ω = f (eq.V ω) + aggX eq.X ω * a ω / (N : ℝ) := by
    filter_upwards [htri] with ω htr
    rcases lt_trichotomy (aggX eq.X ω) 0 with hneg | h0 | hpos
    · obtain ⟨hu_eq, hu_lt⟩ := htr.2.1 hneg
      have hp_le : pbar μ (aggX eq.X ω) ≤ C0 := hpm hneg.le
      have hvc : eq.V ω - C0 < -z := by dsimp only [u, uOf] at hu_lt; linarith
      have hf_eq : f (eq.V ω) = -z := by
        dsimp only [f]
        rw [min_eq_right (by linarith [eq.hz]), max_eq_left hvc.le]
      change uOf μ eq.V eq.X ω = f (eq.V ω) + aggX eq.X ω * aOf μ eq.X ω / (N : ℝ)
      rw [hf_eq, hu_eq]
    · obtain ⟨hu_eq, hu_abs⟩ := htr.2.2 h0
      have hf_eq : f (eq.V ω) = eq.V ω - C0 := by
        dsimp only [f]
        have h := abs_le.1 (by rwa [hu_eq] at hu_abs)
        rw [min_eq_right h.2, max_eq_right h.1]
      change uOf μ eq.V eq.X ω = f (eq.V ω) + aggX eq.X ω * aOf μ eq.X ω / (N : ℝ)
      rw [hf_eq, h0, zero_mul, zero_div, add_zero, hu_eq]
    · obtain ⟨hu_eq, hu_gt⟩ := htr.1 hpos
      have hp_ge : C0 ≤ pbar μ (aggX eq.X ω) := hpm hpos.le
      have hvc : z < eq.V ω - C0 := by dsimp only [u, uOf] at hu_gt; linarith
      have hf_eq : f (eq.V ω) = z := by
        dsimp only [f]
        rw [min_eq_left hvc.le, max_eq_right (by linarith [eq.hz])]
      change uOf μ eq.V eq.X ω = f (eq.V ω) + aggX eq.X ω * aOf μ eq.X ω / (N : ℝ)
      rw [hf_eq, hu_eq]
  -- Stein / IBP bound: `E[V * f(V)] ≤ κ(z)`
  have hVf_int : Integrable (fun ω => eq.V ω * f (eq.V ω)) P := by
    have hf_bdd : ∀ v : ℝ, |f v| ≤ z := fun v =>
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith [eq.hz]) (min_le_left _ _)⟩
    have hV_abs : Integrable (fun ω => |eq.V ω|) P := by
      have h : Integrable (fun v : ℝ => |v|) (P.map eq.V) := by
        rw [eq.hV_law]; exact V77KyleU.EG.id.integrable.abs
      exact (integrable_map_measure (f := eq.V) (g := fun v : ℝ => |v|)
        (by fun_prop) eq.hV_meas.aemeasurable).1 h
    exact (hV_abs.mul_const z).mono' (eq.hV_meas.mul (hf_meas.comp eq.hV_meas)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hstein : ∫ ω, eq.V ω * f (eq.V ω) ∂P ≤ kappa z := by
    have hmap : ∫ ω, eq.V ω * f (eq.V ω) ∂P = ∫ v : ℝ, v * f v ∂gam := by
      have h := integral_map (μ := P) (φ := eq.V) (f := fun v : ℝ => v * f v)
        eq.hV_meas.aemeasurable (measurable_id.mul hf_meas).aestronglyMeasurable
      rw [eq.hV_law] at h; exact h.symm
    rw [hmap]
    have hcf : ∫ v : ℝ, v * f v ∂gam = ∫ v : ℝ, f v * (v * stdPhi v) := by
      rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
          (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
      congr 1; ext v
      rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul]; ring
    rw [hcf]
    -- IBP: `∫ f(v) v φ(v) dv = ∫_{C0-z}^{C0+z} φ(v) dv = P(|V - C0| ≤ z) ≤ κ(z)`
    set g : ℝ → ℝ := fun v => -f v * stdPhi v
    set g' : ℝ → ℝ := fun v =>
      (if C0 - z < v ∧ v < C0 + z then -stdPhi v else 0) + f v * (v * stdPhi v)
    have hfg_int : Integrable (fun v : ℝ => f v * (v * stdPhi v)) volume := by
      have hf_bdd : ∀ v : ℝ, |f v| ≤ z := fun v =>
        abs_le.2 ⟨le_max_left _ _, max_le (by linarith [eq.hz]) (min_le_left _ _)⟩
      exact (mul_stdPhi_integrable.norm.const_mul z).mono'
        (hf_meas.mul (measurable_id.mul stdPhi_meas)).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hf_bdd v) (norm_nonneg _))
    have hind_int : Integrable (fun v : ℝ => if C0 - z < v ∧ v < C0 + z then stdPhi v else 0) volume :=
      stdPhi_integrable.mono'
        (Measurable.ite (measurableSet_Ioo (a := C0 - z) (b := C0 + z)) stdPhi_meas measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          split_ifs
          · rw [Real.norm_of_nonneg (stdPhi_pos v).le]
          · simp [(stdPhi_pos v).le])
    have hg'_int : Integrable g' volume := hind_int.neg.add hfg_int |>.congr
      (Eventually.of_forall fun v => by dsimp only [g', Pi.add_apply, Pi.neg_apply]; split_ifs <;> ring)
    have hgtend_top : Tendsto g atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun v : ℝ => z * stdPhi v) ?_
        (by simpa using V77KinOne.stdPhi_tendsto_atTop.const_mul z)
      refine Eventually.of_forall fun v => ?_
      dsimp only [g]; rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos v).le]
      exact mul_le_mul_of_nonneg_right
        (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [eq.hz]) (min_le_left _ _)⟩) (stdPhi_pos v).le
    have hgtend_bot : Tendsto g atBot (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun v : ℝ => z * stdPhi v) ?_ ?_
      · refine Eventually.of_forall fun v => ?_
        dsimp only [g]; rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (stdPhi_pos v).le]
        exact mul_le_mul_of_nonneg_right
          (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [eq.hz]) (min_le_left _ _)⟩) (stdPhi_pos v).le
      · have := (V77KinOne.stdPhi_tendsto_atTop.comp tendsto_neg_atBot_atTop).const_mul z
        simpa [show ∀ v : ℝ, stdPhi (-v) = stdPhi v from fun v => by unfold stdPhi; rw [neg_sq]] using this
    have hg_cont : Continuous g :=
      ((continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).neg).mul stdPhi_cont
    have hg_deriv : ∀ v : ℝ, v ≠ C0 - z → v ≠ C0 + z → HasDerivAt g (g' v) v := by
      intro v h1 h2
      rcases lt_or_gt_of_ne h1 with hl | hr
      · have heq : g =ᶠ[𝓝 v] fun s => z * stdPhi s := by
          filter_upwards [Iio_mem_nhds hl] with s hs
          dsimp only [g, f]
          have h1' : s - C0 ≤ z := by linarith [eq.hz, hs.out]
          have h2' : s - C0 ≤ -z := by linarith [hs.out]
          rw [min_eq_right h1', max_eq_left h2']; ring
        have hval : g' v = z * (-v * stdPhi v) := by
          dsimp only [g', f]
          have h1' : v - C0 ≤ z := by linarith [eq.hz]
          have h2' : v - C0 ≤ -z := by linarith
          rw [if_neg (by intro ⟨h, _⟩; linarith), min_eq_right h1', max_eq_left h2']; ring
        rw [hval]
        exact ((hasDerivAt_stdPhi v).const_mul z).congr_of_eventuallyEq heq
      · rcases lt_or_gt_of_ne h2 with hm | hg'
        · have heq : g =ᶠ[𝓝 v] fun s => -(s - C0) * stdPhi s := by
            filter_upwards [Ioo_mem_nhds hr hm] with s hs
            dsimp only [g, f]
            rw [min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
          have hval : g' v = -stdPhi v + (v - C0) * (v * stdPhi v) := by
            dsimp only [g', f]
            rw [if_pos ⟨hr, hm⟩, min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hval]
          exact (((hasDerivAt_id v).sub_const C0).neg.mul (hasDerivAt_stdPhi v)).congr_of_eventuallyEq heq
            |>.congr_deriv (by change -1 * stdPhi v + -(v - C0) * (-v * stdPhi v) = _; ring)
        · have heq : g =ᶠ[𝓝 v] fun s => -z * stdPhi s := by
            filter_upwards [Ioi_mem_nhds hg'] with s hs
            dsimp only [g, f]
            have h1' : z ≤ s - C0 := by linarith [hs.out]
            have h2' : -z ≤ z := by linarith [eq.hz]
            rw [min_eq_left h1', max_eq_right h2']
          have hval : g' v = -z * (-v * stdPhi v) := by
            dsimp only [g', f]
            have h1' : z ≤ v - C0 := by linarith
            have h2' : -z ≤ z := by linarith [eq.hz]
            rw [if_neg (by intro ⟨_, h⟩; linarith), min_eq_left h1', max_eq_right h2']; ring
          rw [hval]
          exact ((hasDerivAt_stdPhi v).const_mul (-z)).congr_of_eventuallyEq heq
    have hL : ∫ v in Set.Iic (C0 - z), g' v = g (C0 - z) := by
      simpa using integral_Iic_of_hasDerivAt_of_tendsto hg_cont.continuousAt.continuousWithinAt
        (fun v hv => hg_deriv v hv.out.ne (by linarith [eq.hz, hv.out])) hg'_int.integrableOn hgtend_bot
    have hM : ∫ v in Set.Ioc (C0 - z) (C0 + z), g' v = g (C0 + z) - g (C0 - z) := by
      rw [← intervalIntegral.integral_of_le (by linarith [eq.hz])]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [eq.hz])
        hg_cont.continuousOn
        (fun v hv => hg_deriv v hv.1.ne' hv.2.ne)
        hg'_int.intervalIntegrable
    have hR : ∫ v in Set.Ioi (C0 + z), g' v = -g (C0 + z) := by
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto hg_cont.continuousAt.continuousWithinAt
        (fun v hv => hg_deriv v (by linarith [eq.hz, hv.out]) hv.out.ne') hg'_int.integrableOn hgtend_top
    have htot : ∫ v : ℝ, g' v = 0 := by
      have hu : Set.univ = Set.Iic (C0 - z) ∪ (Set.Ioc (C0 - z) (C0 + z) ∪ Set.Ioi (C0 + z)) := by
        ext v; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
        by_cases h1 : v ≤ C0 - z
        · exact Or.inl h1
        · push Not at h1
          by_cases h2 : v ≤ C0 + z
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (lt_of_not_ge h2))
      rw [← setIntegral_univ, hu,
        setIntegral_union (Set.disjoint_union_right.2 ⟨Set.Iic_disjoint_Ioc le_rfl,
          Set.Iic_disjoint_Ioi (by linarith [eq.hz])⟩) (measurableSet_Ioc.union measurableSet_Ioi)
          hg'_int.integrableOn hg'_int.integrableOn,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hg'_int.integrableOn hg'_int.integrableOn,
        hL, hM, hR]
      ring
    have hsteq : ∫ v : ℝ, f v * (v * stdPhi v) = ∫ v in Set.Ioo (C0 - z) (C0 + z), stdPhi v := by
      have heq_g' : g' = fun v => -(if C0 - z < v ∧ v < C0 + z then stdPhi v else 0) +
          f v * (v * stdPhi v) := by ext v; dsimp only [g']; split_ifs <;> ring
      have hadd := integral_add hind_int.neg hfg_int
      have hneg := integral_neg (μ := volume) (fun v : ℝ => if C0 - z < v ∧ v < C0 + z then stdPhi v else 0)
      have htot' : (∫ v : ℝ, -(if C0 - z < v ∧ v < C0 + z then stdPhi v else 0)) +
          ∫ v : ℝ, f v * (v * stdPhi v) = 0 :=
        hadd.symm.trans (heq_g' ▸ htot)
      have hI : ∫ v : ℝ, (if C0 - z < v ∧ v < C0 + z then stdPhi v else 0) =
          ∫ v in Set.Ioo (C0 - z) (C0 + z), stdPhi v := by
        have := MeasureTheory.integral_indicator (μ := volume)
          (measurableSet_Ioo (a := C0 - z) (b := C0 + z)) (f := stdPhi)
        rw [← this]; congr 1; ext v; simp [Set.indicator]
      linarith
    rw [hsteq]
    -- `∫_{C0-z}^{C0+z} φ(v) dv = P(|V - C0| ≤ z) ≤ κ(z)` (unimodality of `φ`)
    have hgam_eq : ∫ v in Set.Ioo (C0 - z) (C0 + z), stdPhi v = gam.real (Set.Icc (C0 - z) (C0 + z)) := by
      rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      unfold Measure.real
      rw [withDensity_apply _ measurableSet_Icc]
      have hpdf : (fun t : ℝ => gaussianPDF 0 1 t) = fun t => ENNReal.ofReal (stdPhi t) := by
        ext t; rw [gaussianPDF, ← stdPhi_eq_gaussianPDFReal]
      rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal stdPhi_integrable.integrableOn
          (Eventually.of_forall fun t => (stdPhi_pos t).le),
        ENNReal.toReal_ofReal (integral_nonneg fun t => (stdPhi_pos t).le),
        MeasureTheory.integral_Icc_eq_integral_Ioo]
    rw [hgam_eq]
    -- Compare `g(c) := ∫_{c-z}^{c+z} φ(v) dv` with `g(0) = κ(z)`
    set H : ℝ → ℝ := fun c => ∫ v in (c - z)..(c + z), stdPhi v
    have hH_eq : ∀ c : ℝ, H c = gam.real (Set.Icc (c - z) (c + z)) := by
      intro c; dsimp only [H]
      rw [intervalIntegral.integral_of_le (by linarith [eq.hz]),
        show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      unfold Measure.real
      rw [withDensity_apply _ measurableSet_Icc]
      have hpdf : (fun t : ℝ => gaussianPDF 0 1 t) = fun t => ENNReal.ofReal (stdPhi t) := by
        ext t; rw [gaussianPDF, ← stdPhi_eq_gaussianPDFReal]
      rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal stdPhi_integrable.integrableOn
          (Eventually.of_forall fun t => (stdPhi_pos t).le),
        ENNReal.toReal_ofReal (integral_nonneg fun t => (stdPhi_pos t).le),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hH_deriv : ∀ c : ℝ, HasDerivAt H (stdPhi (c + z) - stdPhi (c - z)) c := by
      intro c
      have h1 := (intervalIntegral.integral_hasDerivAt_right (stdPhi_cont.intervalIntegrable 0 (c + z))
        (stdPhi_cont.stronglyMeasurableAtFilter _ _) stdPhi_cont.continuousAt).comp c
        ((hasDerivAt_id c).add_const z)
      have h2 := (intervalIntegral.integral_hasDerivAt_right (stdPhi_cont.intervalIntegrable 0 (c - z))
        (stdPhi_cont.stronglyMeasurableAtFilter _ _) stdPhi_cont.continuousAt).comp c
        ((hasDerivAt_id c).sub_const z)
      have heq : H = fun t => (∫ v in (0 : ℝ)..(t + z), stdPhi v) - (∫ v in (0 : ℝ)..(t - z), stdPhi v) := by
        ext t; dsimp only [H]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (stdPhi_cont.intervalIntegrable 0 (t - z)) (stdPhi_cont.intervalIntegrable (t - z) (t + z))
          |> fun h => by linarith)
      rw [heq]
      exact (h1.sub h2).congr_deriv (by ring)
    have hH_anti : AntitoneOn H (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun c _ => (hH_deriv c).continuousAt.continuousWithinAt)
        (fun c _ => (hH_deriv c).differentiableAt.differentiableWithinAt)
        (fun c hc => by
          rw [(hH_deriv c).deriv]
          have hc0 : 0 ≤ c := interior_subset hc
          unfold stdPhi
          have : -((c + z) ^ 2 / 2) ≤ -((c - z) ^ 2 / 2) := by nlinarith [eq.hz]
          linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹)])
    have hH_even : ∀ c : ℝ, H (-c) = H c := by
      intro c; dsimp only [H]
      have h := intervalIntegral.integral_comp_neg (a := c - z) (b := c + z) (f := stdPhi)
      simp only [show ∀ v : ℝ, stdPhi (-v) = stdPhi v from fun v => by unfold stdPhi; rw [neg_sq]] at h
      convert h.symm using 2 <;> ring
    have hH_0 : H 0 = kappa z := by
      rw [hH_eq 0, zero_sub, zero_add]
      have h1 : gam.real (Set.Icc (-z) z) = 1 - stdTail z - (1 - stdTail (-z)) := by
        have hu1 := measureReal_union (μ := gam) (s₁ := Set.Iic (-z)) (s₂ := Set.Ioc (-z) z)
          (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        rw [Set.Iic_union_Ioc_eq_Iic (by linarith [eq.hz])] at hu1
        have hsame : gam.real (Set.Icc (-z) z) = gam.real (Set.Ioc (-z) z) := by
          haveI : NullSingletonClass gam := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
          refine measureReal_congr ?_
          have hnull : gam {-z} = 0 := measure_singleton (-z)
          refine Filter.eventually_of_mem (compl_mem_ae_iff.2 hnull) fun x hx => ?_
          have hne : x ≠ -z := hx
          exact propext ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 hne.symm, h2⟩,
            fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
        unfold stdTail normalCDF
        linarith
      have h2 : stdTail (-z) = 1 - stdTail z := by
        have hsym : gam.map Neg.neg = gam := by rw [gaussianReal_map_neg, neg_zero]
        have hle : gam.real (Set.Iic (-z)) = gam.real (Set.Ici z) := by
          have : Neg.neg ⁻¹' Set.Ici z = Set.Iic (-z) := by ext v; simp
          rw [← this]; unfold Measure.real
          rw [← Measure.map_apply (by fun_prop) measurableSet_Ici, hsym]
        have hci : gam.real (Set.Ici z) = gam.real (Set.Ioi z) := by
          haveI : NullSingletonClass gam := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
          refine measureReal_congr ?_
          have hnull : gam {z} = 0 := measure_singleton z
          refine Filter.eventually_of_mem (compl_mem_ae_iff.2 hnull) fun x hx => ?_
          have hne : x ≠ z := hx
          exact propext ⟨fun h => lt_of_le_of_ne h hne.symm, fun (h : z < x) => h.le⟩
        unfold stdTail normalCDF
        have hu := measureReal_union (μ := gam) (s₁ := Set.Iic z) (s₂ := Set.Ioi z)
          (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        rw [Set.Iic_union_Ioi, probReal_univ] at hu
        linarith
      unfold stdTail kappa at *; linarith
    rw [← hH_eq C0, ← hH_0]
    rcases le_total 0 C0 with hc | hc
    · exact hH_anti (show (0 : ℝ) ∈ Set.Ici 0 by simp) hc hc
    · rw [← hH_even C0]
      exact hH_anti (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (0 : ℝ) ≤ -C0 by linarith) (by linarith)
  -- Now combine `w = E[V * f(V)] + (1/N) * E[V * X * a] ≤ κ(z) + 3^(1/4) √(w / N)`
  have hpc := pbar_cont μ hVμ
  have hac := pbard_cont μ hVμ
  have hT_meas : Measurable (fun ω : Ω => (eq.V ω, aggX eq.X ω)) :=
    eq.hV_meas.prodMk (aggX_meas eq.hX_meas)
  have hVu_int : Integrable (fun ω => eq.V ω * u ω) P :=
    (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
      (g := fun vx : ℝ × ℝ => vx.1 * (vx.1 - pbar μ vx.2))
      (measurable_fst.mul (measurable_fst.sub (hpc.measurable.comp measurable_snd))).aestronglyMeasurable
      hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).2.2.1
  have hVu_P : ∫ ω, eq.V ω * u ω ∂P = w := (lem_kfb_prof eq).2.2.2.2.2.2.2.2.1
  have hVXa_eq : (fun ω => eq.V ω * (aggX eq.X ω * a ω / (N : ℝ))) =ᵐ[P]
      fun ω => eq.V ω * u ω - eq.V ω * f (eq.V ω) :=
    hpt.mono fun ω h => by
      change eq.V ω * (aggX eq.X ω * a ω / (N : ℝ)) = eq.V ω * u ω - eq.V ω * f (eq.V ω)
      rw [h]; ring
  have hVXa_int : Integrable (fun ω => eq.V ω * (aggX eq.X ω * a ω / (N : ℝ))) P :=
    (hVu_int.sub hVf_int).congr hVXa_eq.symm
  have hwid : w = ∫ ω, eq.V ω * f (eq.V ω) ∂P +
      ∫ ω, eq.V ω * (aggX eq.X ω * a ω / (N : ℝ)) ∂P := by
    rw [← hVu_P, ← integral_add hVf_int hVXa_int]
    refine integral_congr_ae (hpt.mono fun ω h => ?_)
    dsimp only; rw [h]; ring
  -- Bound `∫ V * (X * a / N) ≤ 3^(1/4) √(w / N)` using Cauchy–Schwarz (same as `thm_kfb_upper_common`)
  have hcs_bound : ∫ ω, eq.V ω * (aggX eq.X ω * a ω / (N : ℝ)) ∂P ≤
      (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) := by
    obtain ⟨_, _, _, _, hX2a_int, hXu_eq_a, _, hprof_sum, _, _, _, ha_le_prod⟩ := lem_kfb_prof eq
    obtain ⟨hXi_div, ha_pos_ae, _, _⟩ := lem_kfb_sign eq
    have hV4_int : Integrable (fun ω => eq.V ω ^ 4) P := by
      have h : Integrable (fun v : ℝ => v ^ 4) (P.map eq.V) := by
        rw [eq.hV_law]
        have e : (fun v : ℝ => v ^ 4) = fun v => (v * v) * (v * v) := by ext v; ring
        rw [e]; exact ((V77KyleU.EG.id.mul V77KyleU.EG.id).mul (V77KyleU.EG.id.mul V77KyleU.EG.id)).integrable
      exact (integrable_map_measure (f := eq.V) (g := fun v : ℝ => v ^ 4)
        (by fun_prop) eq.hV_meas.aemeasurable).1 h
    have hV4_eq : ∫ ω, eq.V ω ^ 4 ∂P = 3 := by
      have h := integral_map (μ := P) (φ := eq.V) (f := fun v : ℝ => v ^ 4)
        eq.hV_meas.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable
      rw [eq.hV_law, gam_fourth_moment] at h; exact h.symm
    have ha2_P : Integrable (fun ω => a ω ^ 2) P :=
      (integrable_map_measure (f := fun ω => (eq.V ω, aggX eq.X ω))
        (g := fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2)
        ((hac.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable
        hT_meas.aemeasurable).1 (lem_kfb_proj μ hVμ).2.1
    have ha2_le_w : ∫ ω, a ω ^ 2 ∂P ≤ w := by
      have e := integral_map (μ := P) (φ := fun ω => (eq.V ω, aggX eq.X ω))
        (f := fun vx : ℝ × ℝ => pbard μ vx.2 ^ 2)
        hT_meas.aemeasurable ((hac.measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable
      have heq : ∫ ω, a ω ^ 2 ∂P = ∫ vx, pbard μ vx.2 ^ 2 ∂μ := e.symm
      rw [heq]; exact (lem_kfb_proj μ hVμ).2.2.2.2.2.2.1.trans (by nlinarith [hw_mem.1, hw_mem.2])
    set g : Ω → ℝ := fun ω => if aggX eq.X ω ≠ 0 then max 0 (a ω) else 0
    have hg_nn : ∀ ω, 0 ≤ g ω := fun ω => by dsimp only [g]; split_ifs <;> positivity
    have hg_le : ∀ ω, g ω ≤ |a ω| := fun ω => by
      dsimp only [g]; split_ifs
      · exact max_le (abs_nonneg _) (le_abs_self _)
      · exact abs_nonneg _
    have hg_eq : ∀ᵐ ω ∂P, aggX eq.X ω * a ω = aggX eq.X ω * g ω :=
      ha_pos_ae.mono fun ω h => by
        by_cases hx : aggX eq.X ω = 0
        · simp [hx]
        · have hpos' : 0 ≤ a ω := (h hx).le
          simp [g, hx, max_eq_right hpos']
    have hg_m : Measurable g :=
      Measurable.ite (measurableSet_eq_fun (aggX_meas eq.hX_meas) measurable_const).compl
        (measurable_const.max (hac.measurable.comp (aggX_meas eq.hX_meas)))
        measurable_const
    have hV2_g_int : Integrable (fun ω => eq.V ω ^ 2 * g ω) P :=
      (hV4_int.add ha2_P).mono' ((eq.hV_meas.pow_const 2).mul hg_m).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn ω))]
          simp only [Pi.add_apply]
          calc eq.V ω ^ 2 * g ω ≤ eq.V ω ^ 2 * |a ω| := mul_le_mul_of_nonneg_left (hg_le ω) (sq_nonneg _)
            _ ≤ eq.V ω ^ 4 + a ω ^ 2 := by nlinarith [sq_nonneg (eq.V ω ^ 2 - |a ω|), sq_abs (a ω)])
    set i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one eq.hN⟩
    have hX2_g_int : Integrable (fun ω => aggX eq.X ω ^ 2 * g ω) P := by
      have hcongr : (fun ω => aggX eq.X ω ^ 2 * g ω) =ᵐ[P]
          fun ω => (N : ℝ) ^ 2 * (eq.X i0 ω ^ 2 * (if eq.X i0 ω ≠ 0 then a ω else 0)) := by
        filter_upwards [hXi_div i0, ha_pos_ae] with ω hdiv hpos
        by_cases hx : aggX eq.X ω = 0
        · simp [hx, hdiv]
        · have hx0 : eq.X i0 ω ≠ 0 := by rw [hdiv]; exact div_ne_zero hx hNpos.ne'
          have hpos' : 0 ≤ a ω := (hpos hx).le
          rw [show g ω = a ω by simp [g, hx, max_eq_right hpos'], if_pos hx0, hdiv]
          field_simp [hNpos.ne']
      exact ((hX2a_int i0).const_mul ((N : ℝ) ^ 2)).congr hcongr.symm
    have hVX_g_int : Integrable (fun ω => |eq.V ω| * |aggX eq.X ω| * g ω) P :=
      (hV2_g_int.add hX2_g_int).mono'
        ((eq.hV_meas.abs.mul (aggX_meas eq.hX_meas).abs).mul hg_m).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hg_nn ω))]
          simp only [Pi.add_apply]
          have : |eq.V ω| * |aggX eq.X ω| ≤ eq.V ω ^ 2 + aggX eq.X ω ^ 2 := by
            nlinarith [sq_nonneg (|eq.V ω| - |aggX eq.X ω|), sq_abs (eq.V ω), sq_abs (aggX eq.X ω)]
          nlinarith [hg_nn ω])
    have hcs := V77KyleFeeBounds.weighted_cs P hg_nn
      (by simpa [sq_abs] using hV2_g_int)
      (by simpa [sq_abs] using hX2_g_int)
      hVX_g_int
    simp only [sq_abs] at hcs
    have hV2_absa_int : Integrable (fun ω => eq.V ω ^ 2 * |a ω|) P :=
      (hV4_int.add ha2_P).mono'
        ((eq.hV_meas.pow_const 2).mul (hac.measurable.comp (aggX_meas eq.hX_meas)).abs).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (eq.V ω ^ 2 - |a ω|), sq_abs (a ω)])
    have hA_le : ∫ ω, eq.V ω ^ 2 * g ω ∂P ≤ √3 * √w := by
      have hcsA := V77KyleFeeBounds.weighted_cs P (f := fun ω => eq.V ω ^ 2)
        (h := fun ω => |a ω|) (g := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        (by simpa [show ∀ ω, (eq.V ω ^ 2) ^ 2 = eq.V ω ^ 4 from fun ω => by ring] using hV4_int)
        (by simpa [sq_abs] using ha2_P)
        (by simpa only [mul_one] using hV2_absa_int)
      simp only [mul_one, sq_abs, show ∀ ω, (eq.V ω ^ 2) ^ 2 = eq.V ω ^ 4 from fun ω => by ring] at hcsA
      rw [hV4_eq] at hcsA
      calc ∫ ω, eq.V ω ^ 2 * g ω ∂P
          ≤ ∫ ω, eq.V ω ^ 2 * |a ω| ∂P :=
            integral_mono hV2_g_int hV2_absa_int
              fun ω => mul_le_mul_of_nonneg_left (hg_le ω) (sq_nonneg _)
        _ ≤ √3 * √(∫ ω, a ω ^ 2 ∂P) := hcsA
        _ ≤ √3 * √w := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha2_le_w) (Real.sqrt_nonneg 3)
    have hB_le : (∫ ω, aggX eq.X ω ^ 2 * g ω ∂P) / (N : ℝ) ≤ √w := by
      have hsum_eq : ∑ i : Fin N, ∫ ω, eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) ∂P =
          (∫ ω, aggX eq.X ω ^ 2 * g ω ∂P) / (N : ℝ) := by
        have hterm : ∀ i : Fin N,
            ∫ ω, eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0) ∂P =
              (∫ ω, aggX eq.X ω ^ 2 * g ω ∂P) / ((N : ℝ) ^ 2) := by
          intro i
          have hcongr : (fun ω => eq.X i ω ^ 2 * (if eq.X i ω ≠ 0 then a ω else 0)) =ᵐ[P]
              fun ω => (aggX eq.X ω ^ 2 * g ω) / ((N : ℝ) ^ 2) := by
            filter_upwards [hXi_div i, ha_pos_ae] with ω hdiv hpos
            by_cases hx : aggX eq.X ω = 0
            · simp [hx, hdiv]
            · have hxi : eq.X i ω ≠ 0 := by rw [hdiv]; exact div_ne_zero hx hNpos.ne'
              have hpos' : 0 ≤ a ω := (hpos hx).le
              rw [show g ω = a ω by simp [g, hx, max_eq_right hpos'], if_pos hxi, hdiv]
              field_simp [hNpos.ne']
          rw [integral_congr_ae hcongr, integral_div]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
      have hfee_nn : 0 ≤ z * ∑ i : Fin N, ∫ ω, |eq.X i ω| ∂P :=
        mul_nonneg eq.hz.le (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _)
      have ha_le_sw : ∫ ω, a ω ∂P ≤ √w :=
        ha_le_prod.trans (Real.sqrt_le_sqrt (by nlinarith [hw_mem.1, hw_mem.2]))
      linarith
    have hstep1 : ∫ ω, eq.V ω * (aggX eq.X ω * a ω / (N : ℝ)) ∂P ≤
        (∫ ω, |eq.V ω| * |aggX eq.X ω| * g ω ∂P) / (N : ℝ) := by
      rw [← integral_div]
      refine integral_mono_ae hVXa_int (hVX_g_int.div_const (N : ℝ)) ?_
      filter_upwards [hg_eq] with ω hgq
      rw [hgq]
      calc eq.V ω * (aggX eq.X ω * g ω / (N : ℝ))
          = (eq.V ω * aggX eq.X ω) * g ω / (N : ℝ) := by ring
        _ ≤ |eq.V ω * aggX eq.X ω| * g ω / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hg_nn ω)) hNpos.le
        _ = |eq.V ω| * |aggX eq.X ω| * g ω / (N : ℝ) := by rw [abs_mul]
    have hB_le' : ∫ ω, aggX eq.X ω ^ 2 * g ω ∂P ≤ (N : ℝ) * √w := by
      rwa [div_le_iff₀ hNpos, mul_comm] at hB_le
    have hprod_eq : (√(√3 * √w) * √((N : ℝ) * √w)) / (N : ℝ) =
        (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg 3), Real.sqrt_mul hNpos.le,
        V77KyleFeeBounds.three_rpow_quarter_eq_sqrt_sqrt, Real.sqrt_div hw_mem.1]
      have hsn : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
      have hsw : √(√w) * √(√w) = √w := Real.mul_self_sqrt (Real.sqrt_nonneg w)
      field_simp [hsn.ne', hNpos.ne']
      rw [Real.sq_sqrt hNpos.le, Real.sq_sqrt (Real.sqrt_nonneg w)]
      change √w * (N : ℝ) = (N : ℝ) * √w
      ring
    have h1 : (√(∫ ω, eq.V ω ^ 2 * g ω ∂P) * √(∫ ω, aggX eq.X ω ^ 2 * g ω ∂P)) / (N : ℝ) ≤
        (√(√3 * √w) * √((N : ℝ) * √w)) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (Real.sqrt_le_sqrt hA_le) (Real.sqrt_le_sqrt hB_le')
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        hNpos.le
    exact (hstep1.trans (div_le_div_of_nonneg_right hcs hNpos.le)).trans (h1.trans_eq hprod_eq)
  have hmid : w ≤ kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) := by linarith
  have htop : kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ≤
      kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ) := by
    have h1 : √(w / (N : ℝ)) ≤ √(1 / (N : ℝ)) := Real.sqrt_le_sqrt (by gcongr; exact hw_mem.2)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 h3
    rw [mul_one_div] at hmul
    linarith
  exact ⟨hlow, hmid, htop⟩

end V77KyleFeePure
