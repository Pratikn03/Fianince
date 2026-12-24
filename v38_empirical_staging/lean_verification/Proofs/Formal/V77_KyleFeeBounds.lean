import Mathlib
import Proofs.Formal.V77_KinIdentities

/-!
# V77_KyleFeeBounds: Pricing error bounds with a proportional fee

Formalizes Tier 2 results from `elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex`:

Labels covered:
- `T-thm:kfb_upper` (status: **FULL** relative to the FOC/profit hypotheses of `lem:kfb_foc(ii)` and
  `lem:kfb_prof`, which are stated explicitly in `KfbUpperHyp`; the Gaussian moments `E|V| = √(2/π)`
  and `E[V^4] = 3` are proved directly for `gaussianReal 0 1`):
  - `thm_kfb_upper`: for `N ≥ 1` and `z > 0`,
    `w ≤ z * cPlus + 3^(1/4) * √(w / N)` and `√w ≤ √(cPlus * z) + 3^(1/4) / √N`.
  - `kfb_upper_of_cs`: pure algebraic derivation from the Cauchy–Schwarz bound.
  - `quad_upper_bound`: quadratic implication `x^2 ≤ a + b x → x ≤ √a + b`.
- `T-thm:kfb_lower` (status: **CORE** / **FULL** relative to the entropy bound `lem:kfb_ent` and
  the profit bound `lem:kfb_prof`):
  - `lem_kfb_ent_of_kl`: proves `√w * m ≥ cMinus` from the four entropy inequalities in the proof
    of `lem:kfb_ent` (1)–(4).
  - `laplace_gibbs_ineq`: proves (3)'s Laplace relative-entropy upper bound
    `∫ -ρ log ρ ≤ log(2 e m)` for a density `ρ > 0` with `∫ |y| ρ(y) dy = m`.
  - `thm_kfb_lower_core`: proves all four inequalities of `thm:kfb_lower`:
    1. `cMinus ≤ √w * (√(w * (1 - w)) / z + cPlus)`
    2. `0.313 * min z 1 ≤ w`
    3. `cMinus * z - cPlus * √cMinus * z^(3/2) ≤ w`
    4. `0.760 * z - 0.696 * z^(3/2) ≤ w`.
  - `thm_kfb_lower`: connects `KfbLowerHyp` (profit bound `z ∑ E|X_i| ≤ E[a] ≤ √(w(1-w))`, triangle
    inequality for `Y = X + U`, `E|U| = cPlus`, and `lem:kfb_ent`) to all four inequalities.
- `T-thm:kfn_w` (status: **CORE**):
  - `cPlus_mul_sub_kappa_le`: proves `cPlus * z - κ(z) ≤ cPlus * z^3 / 6` for all `z ≥ 0`
    (reusing `V77KinIdentities.kappa`).
  - `kfn_w_c1_bound`: proves `w ≤ κ(z) + (1.3161 + D) * N^(-1/2)` from `eq:kfn_w` using
    `3^(1/4) < 1.3161`.

## Public declarations
- Constants & numeric bounds:
  `cPlus`, `cMinus`, `cPlus_pos`, `cMinus_pos`,
  `cPlus_lt_0798`, `cPlus_gt_0797`, `cMinus_gt_0760`, `cMinus_lt_0761`,
  `cPlus_mul_sqrt_cMinus_lt_0696`, `lower_const_gt_0313`, `three_rpow_quarter_lt`
- Standard normal moments:
  `gam_abs_moment`, `gam_fourth_moment`
- Quadratic & Cauchy–Schwarz helpers:
  `quad_upper_bound`, `weighted_cs`, `kfb_upper_of_cs`
- Upper bound (`T-thm:kfb_upper`):
  `KfbUpperHyp`, `thm_kfb_upper`
- Entropy & Gibbs inequalities (`lem:kfb_ent`):
  `gibbs_pointwise`, `laplace_gibbs_ineq`, `lem_kfb_ent_of_kl`
- Lower bound (`T-thm:kfb_lower`):
  `KfbLowerHyp`, `thm_kfb_lower_core`, `thm_kfb_lower`
- Finite-`N` non-monotone core (`T-thm:kfn_w`):
  `cPlus_mul_sub_kappa_le`, `kfn_w_c1_bound`

## Differences from printed statement
1. `T-thm:kfb_upper`: The paper defines an equilibrium by conditions (I), (O), (E) and derives
   `lem:kfb_foc(ii)` (`|w_i| ≤ z + |X_i| α_i χ_i`), `lem:kfb_prof` (`∑ E[X_i^2 α_i χ_i] ≤ E[a] ≤ √(w(1-w))`,
   `w = E[V w_i]`, `‖a‖_2 ≤ √w`), and `0 ≤ α_i χ_i ≤ E[|a| | V, Z_i]`. These consequences are bundled
   into `KfbUpperHyp`; the proof of `thm_kfb_upper` executes every step from there (weighted CS,
   sum CS, `E[V^4] = 3`, `E|V| = √(2/π)`, `3^(1/4)` factor, and the quadratic implication).
2. `T-thm:kfb_lower`: The paper invokes `lem:kfb_prof` and `lem:kfb_ent` (`√w E|Y| ≥ c_-`).
   `lem_kfb_ent_of_kl` proves the deduction of `√w * m ≥ c_-` from the four entropy steps (1)–(4),
   and `laplace_gibbs_ineq` proves the Laplace Gibbs upper bound directly. The full conditional-density construction of `ρ`, `ℓ`, `h`
   is taken as the hypothesis `ent : cMinus ≤ √w * (∫ ω, |X ω + U ω| ∂P)` in `KfbLowerHyp`.
   All four printed inequalities (including the decimal constants `0.313`, `0.760`, `0.696`) are
   proved rigorously using Mathlib's `pi_gt_d6`/`pi_lt_d6` and `exp_one_gt_d9`/`exp_one_lt_d9`.
3. `T-thm:kfn_w`: Only the exact calculus bound `c_+ z - κ(z) ≤ c_+ z^3 / 6` and the `c_1(z)`
   algebraic deduction (`3^(1/4) < 1.3161`) are formalized; the full finite-`N` non-monotone
   error bound `D(z) / N^(3/2)` and the uniform bound `1.54 N^(-0.33)` are not formalized here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open V77KinIdentities (gam kappa)

namespace V77KyleFeeBounds

/-! ### Part 1: Constants and rigorous numeric bounds -/

/-- `c_+ = E|V| = √(2 / π)`. -/
noncomputable def cPlus : ℝ := √(2 / Real.pi)

/-- `c_- = √(π / (2 e))`. -/
noncomputable def cMinus : ℝ := √(Real.pi / (2 * Real.exp 1))

lemma cPlus_pos : 0 < cPlus := by
  unfold cPlus; exact Real.sqrt_pos.2 (by positivity)

lemma cMinus_pos : 0 < cMinus := by
  unfold cMinus; exact Real.sqrt_pos.2 (by positivity)

lemma cPlus_sq : cPlus ^ 2 = 2 / Real.pi :=
  Real.sq_sqrt (by positivity)

lemma cMinus_sq : cMinus ^ 2 = Real.pi / (2 * Real.exp 1) :=
  Real.sq_sqrt (by positivity)

lemma cPlus_lt_0798 : cPlus < 0.798 := by
  unfold cPlus
  rw [Real.sqrt_lt' (by norm_num)]
  have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpos : 0 < Real.pi := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

lemma cPlus_gt_0797 : 0.797 < cPlus := by
  unfold cPlus
  rw [Real.lt_sqrt (by norm_num)]
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpos : 0 < Real.pi := Real.pi_pos
  rw [lt_div_iff₀ hpos]
  nlinarith

lemma cMinus_gt_0760 : 0.760 < cMinus := by
  unfold cMinus
  rw [Real.lt_sqrt (by norm_num)]
  have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpos : 0 < 2 * Real.exp 1 := by positivity
  rw [lt_div_iff₀ hpos]
  nlinarith

lemma cMinus_lt_0761 : cMinus < 0.761 := by
  unfold cMinus
  rw [Real.sqrt_lt' (by norm_num)]
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : 0 < 2 * Real.exp 1 := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith

lemma cPlus_mul_sqrt_cMinus_lt_0696 : cPlus * √cMinus < 0.696 := by
  have hcp : cPlus < 0.798 := cPlus_lt_0798
  have hcm : cMinus < 0.7602 := by
    unfold cMinus
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
    have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hscm : √cMinus < 0.872 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have h2 : 0 ≤ √cMinus := Real.sqrt_nonneg _
  calc cPlus * √cMinus ≤ 0.798 * 0.872 := mul_le_mul hcp.le hscm.le h2 (by norm_num)
    _ < 0.696 := by norm_num

lemma lower_const_gt_0313 :
    (0.313 : ℝ) < ((√(cPlus ^ 2 + 4 * cMinus) - cPlus) / 2) ^ 2 := by
  have hcp_lo : 0.797 < cPlus := cPlus_gt_0797
  have hcp_hi : cPlus < 0.798 := cPlus_lt_0798
  have hcm_lo : 0.760 < cMinus := cMinus_gt_0760
  have hrad_lo : (1.917 : ℝ) ^ 2 < cPlus ^ 2 + 4 * cMinus := by nlinarith
  have hsqrt_lo : 1.917 < √(cPlus ^ 2 + 4 * cMinus) := by
    rw [Real.lt_sqrt (by norm_num)]; exact hrad_lo
  nlinarith

lemma three_rpow_quarter_lt : (3 : ℝ) ^ ((1 : ℝ) / 4) < 1.3161 := by
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have h4 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra h
  push Not at h
  have hsq : (1.3161 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
  have hpow : (1.3161 : ℝ) ^ 4 ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by nlinarith
  norm_num [h4] at hpow

lemma three_rpow_quarter_eq_sqrt_sqrt : (3 : ℝ) ^ ((1 : ℝ) / 4) = √(√3) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### Part 2: Standard normal moments `E|V| = √(2/π)` and `E[V^4] = 3` -/

lemma gam_abs_moment : ∫ v : ℝ, |v| ∂gam = cPlus := by
  rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hrew : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • |v|) =
      fun v : ℝ => (√(2 * Real.pi))⁻¹ * (|v| * Real.exp (-(v ^ 2 / 2))) := by
    ext v
    simp only [smul_eq_mul, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring_nf
  rw [hrew, integral_const_mul]
  have heven : ∫ v : ℝ, |v| * Real.exp (-(v ^ 2 / 2)) =
      2 * ∫ v in Ioi (0 : ℝ), v * Real.exp (-(v ^ 2 / 2)) := by
    rw [← integral_add_compl measurableSet_Ioi]
    · have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
      rw [hcompl]
      have hneg : ∫ v in Iic (0 : ℝ), |v| * Real.exp (-(v ^ 2 / 2)) =
          ∫ v in Ioi (0 : ℝ), |v| * Real.exp (-(v ^ 2 / 2)) := by
        have h := integral_comp_neg_Ioi (c := (0 : ℝ))
          (f := fun v : ℝ => |v| * Real.exp (-(v ^ 2 / 2)))
        simp only [neg_zero, abs_neg, neg_sq] at h
        rw [h]
      have hpos : ∫ v in Ioi (0 : ℝ), |v| * Real.exp (-(v ^ 2 / 2)) =
          ∫ v in Ioi (0 : ℝ), v * Real.exp (-(v ^ 2 / 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        rw [abs_of_pos hv]
      rw [hneg, hpos]; ring
    · have h1 : Integrable (fun v : ℝ => |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) volume := by
        have hpos_int : IntegrableOn (fun v : ℝ => v ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
            (Ioi 0) volume :=
          (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (-1 : ℝ) < 1)).integrableOn
        have hneg_int : IntegrableOn (fun v : ℝ => (-v) ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
            (Iic 0) volume := by
          have := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (-1 : ℝ) < 1)).comp_neg.integrableOn (s := Iic 0)
          refine this.congr_fun (fun v _ => by simp [Real.rpow_one]) measurableSet_Iic
        have hU : IntegrableOn (fun v : ℝ => |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
            (Ioi 0 ∪ Iic 0) volume :=
          (hpos_int.congr_fun (fun v hv => by simp [Real.rpow_one, abs_of_pos (mem_Ioi.1 hv)]) measurableSet_Ioi).union
            (hneg_int.congr_fun (fun v hv => by simp [Real.rpow_one, abs_of_nonpos (mem_Iic.1 hv)]) measurableSet_Iic)
        rwa [Ioi_union_Iic, integrableOn_univ] at hU
      have h2 : (fun v : ℝ => |v| * Real.exp (-(v ^ 2 / 2))) =
          fun v : ℝ => |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
        ext v; ring_nf
      rw [h2]; exact h1
  rw [heven]
  have hIoi : ∫ v in Ioi (0 : ℝ), v * Real.exp (-(v ^ 2 / 2)) = 1 := by
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -Real.exp (-(x ^ 2 / 2)))
        (v * Real.exp (-(v ^ 2 / 2))) v := by
      intro v _
      have hd : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-v) v := by
        refine (((hasDerivAt_pow 2 v).div_const 2).neg).congr_deriv ?_
        push_cast; ring
      refine hd.exp.neg.congr_deriv ?_; ring
    have htend : Tendsto (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot := by
        refine tendsto_neg_atTop_atBot.comp ?_
        refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ?_
        exact tendsto_pow_atTop (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have hcont : ContinuousOn (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) (Ici 0) := by fun_prop
    have hint : IntegrableOn (fun v : ℝ => v * Real.exp (-(v ^ 2 / 2))) (Ioi 0) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 1)
      have h' : IntegrableOn (fun v : ℝ => v ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
          (Ioi 0) volume := h.integrableOn
      refine h'.congr_fun (fun v _ => by dsimp only; rw [Real.rpow_one]; ring_nf) measurableSet_Ioi
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont.continuousWithinAt (show (0 : ℝ) ∈ Ici 0 by simp))
      hderiv hint htend
    simpa using hftc
  rw [hIoi, mul_one]
  unfold cPlus
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (√(2 * Real.pi))⁻¹ * 2 = √(2 / Real.pi) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have hsp : 0 < √Real.pi := Real.sqrt_pos.2 hpi
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact h1

/-- Fourth moment of the standard normal distribution: `E[V^4] = 3`.
Proved by Gaussian integration by parts `∫ v^4 φ = 3 ∫ v^2 φ = 3`. -/
lemma gam_fourth_moment : ∫ v : ℝ, v ^ 4 ∂gam = 3 := by
  have hcf : ∀ (f : ℝ → ℝ),
      ∫ v : ℝ, f v ∂gam = (√(2 * Real.pi))⁻¹ * ∫ v : ℝ, f v * Real.exp (-(v ^ 2 / 2)) := by
    intro f
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have hrew : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • f v) =
        fun v : ℝ => (√(2 * Real.pi))⁻¹ * (f v * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      simp only [smul_eq_mul, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring_nf
    rw [hrew, integral_const_mul]
  have hv2 : ∫ v : ℝ, v ^ 2 ∂gam = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hv
    simpa [integral_id_gaussianReal] using hv
  have hIBP : ∫ v : ℝ, v ^ 4 * Real.exp (-(v ^ 2 / 2)) =
      3 * ∫ v : ℝ, v ^ 2 * Real.exp (-(v ^ 2 / 2)) := by
    have hderiv : ∀ v : ℝ,
        HasDerivAt (fun x : ℝ => -(x ^ 3 * Real.exp (-(x ^ 2 / 2))))
          (v ^ 4 * Real.exp (-(v ^ 2 / 2)) - 3 * (v ^ 2 * Real.exp (-(v ^ 2 / 2)))) v := by
      intro v
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * v ^ 2) v := by
        simpa using hasDerivAt_pow 3 v
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (-v * Real.exp (-(v ^ 2 / 2))) v := by
        have hd : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-v) v := by
          refine (((hasDerivAt_pow 2 v).div_const 2).neg).congr_deriv ?_; push_cast; ring
        exact hd.exp.congr_deriv (by ring)
      exact (h1.mul h2).neg.congr_deriv (by ring)
    have hInt : ∀ (k : ℕ), Integrable (fun v : ℝ => v ^ k * Real.exp (-(v ^ 2 / 2))) volume := by
      intro k
      have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hbase : Integrable (fun v : ℝ => v ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) volume :=
        integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hk
      have hpos_int : IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
          (Ioi 0) volume :=
        (hbase.integrableOn (s := Ioi 0)).congr_fun
          (fun v _ => by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
      have hneg_int : IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
          (Iic 0) volume := by
        have hneg_eq : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
        have h1 : IntegrableOn (fun v : ℝ => (-v) ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * (-v) ^ 2))
            (Iio 0) volume := by
          have := (hbase.integrableOn (s := Ioi 0)).comp_neg
          rwa [hneg_eq] at this
        have h2 : IntegrableOn (fun v : ℝ => (-v) ^ k * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
            (Iio 0) volume :=
          h1.congr_fun (fun v _ => by dsimp only; rw [Real.rpow_natCast, neg_sq]) measurableSet_Iio
        have h3 : IntegrableOn (fun v : ℝ => (-v) ^ k * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
            (Iic 0) volume := (integrableOn_Iic_iff_integrableOn_Iio).2 h2
        have h4 : IntegrableOn (fun v : ℝ => (-1 : ℝ) ^ k * ((-v) ^ k * Real.exp (-(1 / 2 : ℝ) * v ^ 2)))
            (Iic 0) volume := h3.const_mul ((-1 : ℝ) ^ k)
        exact h4.congr_fun (fun v _ => by
          dsimp only; rw [← mul_assoc, ← mul_pow]; norm_num) measurableSet_Iic
      have hU : IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-(v ^ 2 / 2)))
          (Ioi 0 ∪ Iic 0) volume :=
        (hpos_int.congr_fun (fun v _ => by ring_nf) measurableSet_Ioi).union
          (hneg_int.congr_fun (fun v _ => by ring_nf) measurableSet_Iic)
      rwa [Ioi_union_Iic, integrableOn_univ] at hU
    have hzero : ∫ v : ℝ,
        (v ^ 4 * Real.exp (-(v ^ 2 / 2)) - 3 * (v ^ 2 * Real.exp (-(v ^ 2 / 2)))) = 0 := by
      have htend_top : Tendsto (fun x : ℝ => -(x ^ 3 * Real.exp (-(x ^ 2 / 2)))) atTop (𝓝 0) := by
        have h' : Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
          have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
          have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) (1 / 2 : ℝ)
            (by norm_num)).comp hsq
          refine this.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
          simp only [Function.comp_apply]
          have : (x ^ 2) ^ ((3 : ℝ) / 2) = x ^ 3 := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
            norm_num
          rw [this]; congr 2; ring
        simpa using h'.neg
      have htend_bot : Tendsto (fun x : ℝ => -(x ^ 3 * Real.exp (-(x ^ 2 / 2)))) atBot (𝓝 0) := by
        have h := htend_top.comp tendsto_neg_atBot_atTop
        have h' : (fun x : ℝ => -(x ^ 3 * Real.exp (-(x ^ 2 / 2)))) =
            fun x : ℝ => -((fun y : ℝ => -(y ^ 3 * Real.exp (-(y ^ 2 / 2)))) (-x)) := by
          ext x; ring_nf
        rw [h']; simpa using h.neg
      simpa using integral_of_hasDerivAt_of_tendsto hderiv
        ((hInt 4).sub ((hInt 2).const_mul 3)) htend_bot htend_top
    rw [integral_sub (hInt 4) ((hInt 2).const_mul 3), integral_const_mul] at hzero
    linarith
  rw [hcf (fun v => v ^ 4), hIBP, ← mul_assoc, mul_comm (√(2 * Real.pi))⁻¹ 3, mul_assoc,
    ← hcf (fun v => v ^ 2), hv2, mul_one]

/-! ### Part 3: Quadratic and Cauchy–Schwarz helpers -/

/-- If `x^2 ≤ a + b * x` with `0 ≤ x, a, b`, then `x ≤ (b + √(b^2 + 4a)) / 2 ≤ √a + b`. -/
theorem quad_upper_bound {x a b : ℝ} (_hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ a + b * x) :
    x ≤ (b + √(b ^ 2 + 4 * a)) / 2 ∧ x ≤ √a + b := by
  have hsq : (2 * x - b) ^ 2 ≤ b ^ 2 + 4 * a := by nlinarith
  have h1 : 2 * x - b ≤ √(b ^ 2 + 4 * a) := by
    calc 2 * x - b ≤ |2 * x - b| := le_abs_self _
      _ = √((2 * x - b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(b ^ 2 + 4 * a) := Real.sqrt_le_sqrt hsq
  have h2 : x ≤ (b + √(b ^ 2 + 4 * a)) / 2 := by linarith
  have h3 : √(b ^ 2 + 4 * a) ≤ b + 2 * √a := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsa : 0 ≤ √a := Real.sqrt_nonneg a
    have hsqa : √a ^ 2 = a := Real.sq_sqrt ha
    nlinarith
  exact ⟨h2, by linarith⟩

/-- Weighted Cauchy–Schwarz for nonnegative weight `g ≥ 0`. -/
theorem weighted_cs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f h g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω)
    (hf : Integrable (fun ω => f ω ^ 2 * g ω) P)
    (hh : Integrable (fun ω => h ω ^ 2 * g ω) P)
    (hfh : Integrable (fun ω => f ω * h ω * g ω) P) :
    (∫ ω, f ω * h ω * g ω ∂P) ≤
      √(∫ ω, f ω ^ 2 * g ω ∂P) * √(∫ ω, h ω ^ 2 * g ω ∂P) := by
  set A := ∫ ω, f ω ^ 2 * g ω ∂P
  set B := ∫ ω, h ω ^ 2 * g ω ∂P
  set C := ∫ ω, f ω * h ω * g ω ∂P
  have hA : 0 ≤ A := integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (hg ω)
  have hB : 0 ≤ B := integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (hg ω)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ ω, (f ω - t * h ω) ^ 2 * g ω ∂P :=
      integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (hg ω)
    have hrew : (fun ω => (f ω - t * h ω) ^ 2 * g ω) =
        fun ω => (f ω ^ 2 * g ω + (-2 * t) * (f ω * h ω * g ω)) + t ^ 2 * (h ω ^ 2 * g ω) := by
      ext ω; ring
    rw [hrew] at hnn
    have h1 := integral_add (hf.add (hfh.const_mul (-2 * t))) (hh.const_mul (t ^ 2))
    have h2 := integral_add hf (hfh.const_mul (-2 * t))
    have h3 : ∫ ω, (-2 * t) * (f ω * h ω * g ω) ∂P = (-2 * t) * C := integral_const_mul _ _
    have h4 : ∫ ω, t ^ 2 * (h ω ^ 2 * g ω) ∂P = t ^ 2 * B := integral_const_mul _ _
    change 0 ≤ ∫ ω, ((fun ω => f ω ^ 2 * g ω) + fun x => -2 * t * (f x * h x * g x)) ω +
      t ^ 2 * (h ω ^ 2 * g ω) ∂P at hnn
    rw [h1] at hnn
    change 0 ≤ (∫ ω, f ω ^ 2 * g ω + -2 * t * (f ω * h ω * g ω) ∂P) +
      ∫ ω, t ^ 2 * (h ω ^ 2 * g ω) ∂P at hnn
    rw [h2, h3, h4] at hnn
    dsimp only [A, B, C] at hnn ⊢
    linarith
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · have hC0 : C = 0 := by
        by_contra hC
        have := hquad ((A + 1) / (2 * C))
        rw [hB0] at this
        have : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp
        linarith
      simp [hC0, hB0]
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have := hquad (C / B)
      have hcalc : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by field_simp; ring
      rw [hcalc] at this
      have : C ^ 2 / B ≤ A := by linarith
      exact (div_le_iff₀ hBpos).1 this
  calc C ≤ |C| := le_abs_self C
    _ = √(C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ √(A * B) := Real.sqrt_le_sqrt hsq
    _ = √A * √B := Real.sqrt_mul hA B

/-- Pure algebraic derivation of `T-thm:kfb_upper` from the Cauchy–Schwarz inequality. -/
theorem kfb_upper_of_cs {N : ℕ} (hN : 1 ≤ N) {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hcs : w ≤ z * cPlus + √(√3 * √w) * √(√w / (N : ℝ))) :
    w ≤ z * cPlus + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ∧
    √w ≤ √(cPlus * z) + (3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hprod : √(√3 * √w) * √(√w / (N : ℝ)) = (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg 3), Real.sqrt_div (Real.sqrt_nonneg w),
      three_rpow_quarter_eq_sqrt_sqrt, Real.sqrt_div hw]
    have hsw : √(√w) * √(√w) = √w := Real.mul_self_sqrt (Real.sqrt_nonneg w)
    calc √(√3) * √(√w) * (√(√w) / √(N : ℝ))
        = √(√3) * ((√(√w) * √(√w)) / √(N : ℝ)) := by ring
      _ = √(√3) * (√w / √(N : ℝ)) := by rw [hsw]
  rw [hprod] at hcs
  have hquad : (√w) ^ 2 ≤ cPlus * z + ((3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ)) * √w := by
    rw [Real.sq_sqrt hw, Real.sqrt_div hw] at *
    linarith [show z * cPlus = cPlus * z by ring,
      show (3 : ℝ) ^ ((1 : ℝ) / 4) * (√w / √(N : ℝ)) =
        ((3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ)) * √w by ring]
  have hq := (quad_upper_bound (Real.sqrt_nonneg w)
    (mul_nonneg cPlus_pos.le hz.le) (by positivity) hquad).2
  exact ⟨hcs, hq⟩

/-! ### Part 4: `T-thm:kfb_upper` on a probability space -/

/-- Hypotheses for `thm:kfb_upper`, matching the conclusions of `lem:kfb_foc(ii)` and
`lem:kfb_prof` for an `N`-trader equilibrium at fee `z > 0`. -/
structure KfbUpperHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (z w : ℝ) where
  hN : 1 ≤ N
  hz : 0 < z
  hw_nn : 0 ≤ w
  V : Ω → ℝ
  a : Ω → ℝ
  X : Fin N → Ω → ℝ
  αχ : Fin N → Ω → ℝ
  hαχ_nn : ∀ i ω, 0 ≤ αχ i ω
  hV_abs_int : Integrable (fun ω => |V ω|) P
  hV_abs_eq : ∫ ω, |V ω| ∂P = cPlus
  hV2_αχ_int : ∀ i, Integrable (fun ω => V ω ^ 2 * αχ i ω) P
  hX2_αχ_int : ∀ i, Integrable (fun ω => X i ω ^ 2 * αχ i ω) P
  hVX_αχ_int : ∀ i, Integrable (fun ω => |V ω| * |X i ω| * αχ i ω) P
  hw_le_foc : ∀ i, w ≤ z * (∫ ω, |V ω| ∂P) + ∫ ω, |V ω| * |X i ω| * αχ i ω ∂P
  hV2_αχ_le : ∀ i, ∫ ω, V ω ^ 2 * αχ i ω ∂P ≤ √3 * √w
  hsum_X2_αχ_le : ∑ i : Fin N, ∫ ω, X i ω ^ 2 * αχ i ω ∂P ≤ √w

/-- **Theorem `thm:kfb_upper` (`T-thm:kfb_upper`)**:
For every `N ≥ 1` and `z > 0`, in every equilibrium satisfying `KfbUpperHyp`,
`w ≤ z √(2/π) + 3^(1/4) √(w / N)` and `√w ≤ √(c_+ z) + 3^(1/4) / √N`. -/
theorem thm_kfb_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {z w : ℝ} (h : KfbUpperHyp P N z w) :
    w ≤ z * cPlus + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ∧
    √w ≤ √(cPlus * z) + (3 : ℝ) ^ ((1 : ℝ) / 4) / √(N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hN)
  set A : Fin N → ℝ := fun i => ∫ ω, h.V ω ^ 2 * h.αχ i ω ∂P
  set B : Fin N → ℝ := fun i => ∫ ω, h.X i ω ^ 2 * h.αχ i ω ∂P
  have hAnn : ∀ i, 0 ≤ A i := fun i =>
    integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (h.hαχ_nn i ω)
  have hBnn : ∀ i, 0 ≤ B i := fun i =>
    integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (h.hαχ_nn i ω)
  -- Per-trader weighted Cauchy–Schwarz
  have hterm : ∀ i : Fin N,
      ∫ ω, |h.V ω| * |h.X i ω| * h.αχ i ω ∂P ≤ √(A i) * √(B i) := by
    intro i
    have := weighted_cs P (h.hαχ_nn i)
      (by simpa [sq_abs] using h.hV2_αχ_int i)
      (by simpa [sq_abs] using h.hX2_αχ_int i)
      (h.hVX_αχ_int i)
    simpa [A, B, sq_abs] using this
  -- Average over i = 1..N
  have hsum_foc : (N : ℝ) * w ≤ (N : ℝ) * (z * cPlus) + ∑ i : Fin N, √(A i) * √(B i) := by
    calc (N : ℝ) * w = ∑ _i : Fin N, w := by simp
      _ ≤ ∑ i : Fin N, (z * cPlus + ∫ ω, |h.V ω| * |h.X i ω| * h.αχ i ω ∂P) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := h.hw_le_foc i
            rwa [h.hV_abs_eq] at this
      _ = (N : ℝ) * (z * cPlus) + ∑ i : Fin N, ∫ ω, |h.V ω| * |h.X i ω| * h.αχ i ω ∂P := by
            rw [Finset.sum_add_distrib]; simp
      _ ≤ (N : ℝ) * (z * cPlus) + ∑ i : Fin N, √(A i) * √(B i) := by
            gcongr; exact hterm _
  -- Sum Cauchy–Schwarz: (∑ √A_i √B_i)^2 ≤ (∑ A_i)(∑ B_i)
  have hsum_cs : ∑ i : Fin N, √(A i) * √(B i) ≤ √(∑ i : Fin N, A i) * √(∑ i : Fin N, B i) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(A i)) (fun i => √(B i))
    have hA_sq : ∑ i : Fin N, √(A i) ^ 2 = ∑ i : Fin N, A i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hAnn i)
    have hB_sq : ∑ i : Fin N, √(B i) ^ 2 = ∑ i : Fin N, B i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hBnn i)
    rw [hA_sq, hB_sq] at hsq
    have hsAnn : 0 ≤ ∑ i : Fin N, A i := Finset.sum_nonneg fun i _ => hAnn i
    calc ∑ i : Fin N, √(A i) * √(B i)
        ≤ √((∑ i : Fin N, √(A i) * √(B i)) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      _ ≤ √((∑ i : Fin N, A i) * (∑ i : Fin N, B i)) := Real.sqrt_le_sqrt hsq
      _ = √(∑ i : Fin N, A i) * √(∑ i : Fin N, B i) := Real.sqrt_mul hsAnn _
  -- Bound both sums
  have hsum_A : ∑ i : Fin N, A i ≤ (N : ℝ) * (√3 * √w) := by
    calc ∑ i : Fin N, A i ≤ ∑ _i : Fin N, (√3 * √w) :=
          Finset.sum_le_sum fun i _ => h.hV2_αχ_le i
      _ = (N : ℝ) * (√3 * √w) := by simp
  have havg_cs : w ≤ z * cPlus + √(√3 * √w) * √(√w / (N : ℝ)) := by
    have h1 : (∑ i : Fin N, √(A i) * √(B i)) / (N : ℝ) ≤
        √(√3 * √w) * √(√w / (N : ℝ)) := by
      calc (∑ i : Fin N, √(A i) * √(B i)) / (N : ℝ)
          ≤ (√(∑ i : Fin N, A i) * √(∑ i : Fin N, B i)) / (N : ℝ) := by
            gcongr
        _ ≤ (√((N : ℝ) * (√3 * √w)) * √(√w)) / (N : ℝ) := by
            gcongr
            exact h.hsum_X2_αχ_le
        _ = √(√3 * √w) * √(√w / (N : ℝ)) := by
            rw [Real.sqrt_mul hNpos.le, Real.sqrt_div (Real.sqrt_nonneg w)]
            have hsn : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
            have hsqn : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
            field_simp [hsn.ne', hNpos.ne']
            rw [Real.sq_sqrt hNpos.le]; ring
    have h2 : w ≤ z * cPlus + (∑ i : Fin N, √(A i) * √(B i)) / (N : ℝ) := by
      have := (div_le_div_iff_of_pos_right hNpos).2 hsum_foc
      field_simp [hNpos.ne'] at this ⊢
      linarith
    linarith
  exact kfb_upper_of_cs h.hN h.hz h.hw_nn havg_cs

/-! ### Part 5: Entropy bound `lem:kfb_ent` and Gibbs inequalities -/

/-- Pointwise Gibbs inequality: for `p, q > 0`, `log (q / p) ≤ q / p - 1`. -/
lemma gibbs_pointwise {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log (q / p) ≤ q / p - 1 :=
  Real.log_le_sub_one_of_pos (div_pos hq hp)

/-- Step (3) of `lem:kfb_ent`: Laplace Gibbs inequality. For a probability density `ρ > 0`
with `∫ |y| ρ(y) dy = m > 0`, we have `∫ -ρ(y) log ρ(y) dy ≤ log(2 e m)`. -/
theorem laplace_gibbs_ineq {ρ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hρ_pos : ∀ y, 0 < ρ y)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ y, ρ y = 1)
    (hm_int : Integrable (fun y => |y| * ρ y) volume)
    (hm_eq : ∫ y, |y| * ρ y = m)
    (hent_int : Integrable (fun y => -ρ y * Real.log (ρ y)) volume) :
    ∫ y, -ρ y * Real.log (ρ y) ≤ Real.log (2 * Real.exp 1 * m) := by
  set q : ℝ → ℝ := fun y => (2 * m)⁻¹ * Real.exp (-(|y| / m))
  have hq_pos : ∀ y, 0 < q y := fun y => by positivity
  have hlog_q : ∀ y, Real.log (q y) = -Real.log (2 * m) - |y| / m := by
    intro y
    change Real.log ((2 * m)⁻¹ * Real.exp (-(|y| / m))) = _
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  have hq_int : Integrable q volume := by
    have h1 : Integrable (fun y : ℝ => Real.exp (-(|y| / m))) volume := by
      have hpos_int : IntegrableOn (fun y : ℝ => Real.exp (-m⁻¹ * y)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith [inv_pos.2 hm]) 0
      have hneg_int : IntegrableOn (fun y : ℝ => Real.exp (m⁻¹ * y)) (Iic 0) volume :=
        integrableOn_exp_mul_Iic (inv_pos.2 hm) 0
      have hU : IntegrableOn (fun y : ℝ => Real.exp (-(|y| / m))) (Ioi 0 ∪ Iic 0) volume := by
        refine (hpos_int.congr_fun ?_ measurableSet_Ioi).union
          (hneg_int.congr_fun ?_ measurableSet_Iic)
        · intro y hy; dsimp only; rw [abs_of_pos hy]; ring_nf
        · intro y hy; dsimp only; rw [abs_of_nonpos (mem_Iic.1 hy)]; ring_nf
      rwa [Ioi_union_Iic, integrableOn_univ] at hU
    exact h1.const_mul (2 * m)⁻¹
  have hq_one : ∫ y, q y = 1 := by
    change ∫ y, (2 * m)⁻¹ * Real.exp (-(|y| / m)) = 1
    rw [integral_const_mul]
    have hsplit : ∫ y : ℝ, Real.exp (-(|y| / m)) = 2 * ∫ y in Ioi (0 : ℝ), Real.exp (-m⁻¹ * y) := by
      have h1 : Integrable (fun y : ℝ => Real.exp (-(|y| / m))) volume := by
        have hp : IntegrableOn (fun y : ℝ => Real.exp (-m⁻¹ * y)) (Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (by linarith [inv_pos.2 hm]) 0
        have hn : IntegrableOn (fun y : ℝ => Real.exp (m⁻¹ * y)) (Iic 0) volume :=
          integrableOn_exp_mul_Iic (inv_pos.2 hm) 0
        have hU : IntegrableOn (fun y : ℝ => Real.exp (-(|y| / m))) (Ioi 0 ∪ Iic 0) volume :=
          (hp.congr_fun (fun y hy => by simp [abs_of_pos (mem_Ioi.1 hy)]; ring_nf) measurableSet_Ioi).union
            (hn.congr_fun (fun y hy => by simp [abs_of_nonpos (mem_Iic.1 hy)]; ring_nf) measurableSet_Iic)
        rwa [Ioi_union_Iic, integrableOn_univ] at hU
      rw [← integral_add_compl measurableSet_Ioi h1, compl_Ioi]
      have hpos : ∫ y in Ioi (0 : ℝ), Real.exp (-(|y| / m)) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-m⁻¹ * y) :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [abs_of_pos hy]; ring_nf
      have hneg : ∫ y in Iic (0 : ℝ), Real.exp (-(|y| / m)) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-m⁻¹ * y) := by
        have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun y : ℝ => Real.exp (-(|y| / m)))
        simp only [neg_zero, abs_neg] at h
        rw [← h, hpos]
      rw [hpos, hneg]; ring
    rw [hsplit, integral_exp_mul_Ioi (by linarith [inv_pos.2 hm] : -m⁻¹ < 0) 0]
    field_simp [hm.ne']
    simp
  have hlogq_int : Integrable (fun y => -ρ y * Real.log (q y)) volume := by
    have hrew : (fun y => -ρ y * Real.log (q y)) =
        fun y => Real.log (2 * m) * ρ y + m⁻¹ * (|y| * ρ y) := by
      ext y; rw [hlog_q]; ring
    rw [hrew]
    exact (hρ_int.const_mul _).add (hm_int.const_mul _)
  have hlogq_val : ∫ y, -ρ y * Real.log (q y) = Real.log (2 * Real.exp 1 * m) := by
    have hrew : (fun y => -ρ y * Real.log (q y)) =
        fun y => Real.log (2 * m) * ρ y + m⁻¹ * (|y| * ρ y) := by
      ext y; rw [hlog_q]; ring
    rw [hrew, integral_add (hρ_int.const_mul _) (hm_int.const_mul _),
      integral_const_mul, integral_const_mul, hρ_one, hm_eq]
    rw [show 2 * Real.exp 1 * m = (2 * m) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp [hm.ne']
  have hkl : ∫ y, (-ρ y * Real.log (ρ y)) ≤ ∫ y, (-ρ y * Real.log (q y)) := by
    have hdiff_le : ∀ y, -ρ y * Real.log (ρ y) - (-ρ y * Real.log (q y)) ≤ q y - ρ y := by
      intro y
      have hg := gibbs_pointwise (hρ_pos y) (hq_pos y)
      have hlog_div : Real.log (q y / ρ y) = Real.log (q y) - Real.log (ρ y) :=
        Real.log_div (hq_pos y).ne' (hρ_pos y).ne'
      rw [hlog_div] at hg
      have hm := mul_le_mul_of_nonneg_left hg (hρ_pos y).le
      have hsimp : ρ y * (q y / ρ y - 1) = q y - ρ y := by field_simp [(hρ_pos y).ne']
      linarith
    have hsub := integral_mono (hent_int.sub hlogq_int) (hq_int.sub hρ_int) hdiff_le
    have h1 := integral_sub hent_int hlogq_int
    have h2 := integral_sub hq_int hρ_int
    change (∫ y, (-ρ y * Real.log (ρ y) - -ρ y * Real.log (q y))) ≤ ∫ y, (q y - ρ y) at hsub
    linarith [hsub, h1, h2, hq_one, hρ_one]
  linarith [hkl, hlogq_val]

/-- Deduction of `lem:kfb_ent` (`√w * m ≥ c_-`) from the four entropy inequalities (1)–(4). -/
theorem lem_kfb_ent_of_kl {w m H_V H_Y_given_V H_Y H_V_given_Y : ℝ}
    (hw : 0 < w) (hm : 0 < m)
    (h_chain : H_V_given_Y = H_V + H_Y_given_V - H_Y)
    (h1 : H_V = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1))
    (h2 : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) ≤ H_Y_given_V)
    (h3 : H_Y ≤ Real.log (2 * Real.exp 1 * m))
    (h4 : H_V_given_Y ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * w)) :
    cMinus ≤ √w * m := by
  have hlog : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - Real.log (2 * Real.exp 1 * m) ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * w) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) := by linarith
  have hlog_simp : Real.log (Real.pi / (2 * Real.exp 1)) ≤ Real.log (w * m ^ 2) := by
    have hL : Real.log (2 * Real.pi * Real.exp 1) - 2 * Real.log (2 * Real.exp 1 * m) =
        Real.log (Real.pi / (2 * Real.exp 1 * m ^ 2)) := by
      have h1' : 2 * Real.log (2 * Real.exp 1 * m) = Real.log ((2 * Real.exp 1 * m) ^ 2) := by
        rw [Real.log_pow]; ring
      rw [h1', ← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have hR : Real.log (2 * Real.pi * Real.exp 1 * w) - Real.log (2 * Real.pi * Real.exp 1) =
        Real.log w := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h2' : Real.log (Real.pi / (2 * Real.exp 1 * m ^ 2)) ≤ Real.log w := by
      rw [← hL, ← hR]; linarith
    have hexp : Real.pi / (2 * Real.exp 1 * m ^ 2) ≤ w :=
      (Real.log_le_log_iff (by positivity) hw).1 h2'
    have hmul : Real.pi / (2 * Real.exp 1) ≤ w * m ^ 2 := by
      have : Real.pi / (2 * Real.exp 1 * m ^ 2) = (Real.pi / (2 * Real.exp 1)) / m ^ 2 := by
        field_simp
      rw [this, div_le_iff₀ (by positivity)] at hexp
      exact hexp
    exact (Real.log_le_log_iff (by positivity) (by positivity)).2 hmul
  have hsq : Real.pi / (2 * Real.exp 1) ≤ w * m ^ 2 :=
    (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog_simp
  unfold cMinus
  calc √(Real.pi / (2 * Real.exp 1))
      ≤ √(w * m ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √w * m := by rw [Real.sqrt_mul hw.le, Real.sqrt_sq hm.le]

/-! ### Part 6: `T-thm:kfb_lower` -/

/-- Pure algebraic/numeric core of `T-thm:kfb_lower`: all four printed inequalities. -/
theorem thm_kfb_lower_core {z w m : ℝ} (hz : 0 < z) (hw_pos : 0 < w) (_hw_le : w ≤ 1)
    (h_ent : cMinus ≤ √w * m)
    (hm : m ≤ √(w * (1 - w)) / z + cPlus) :
    cMinus ≤ √w * (√(w * (1 - w)) / z + cPlus) ∧
    0.313 * min z 1 ≤ w ∧
    cMinus * z - cPlus * √cMinus * z ^ ((3 : ℝ) / 2) ≤ w ∧
    0.760 * z - 0.696 * z ^ ((3 : ℝ) / 2) ≤ w := by
  have h1 : cMinus ≤ √w * (√(w * (1 - w)) / z + cPlus) := by
    calc cMinus ≤ √w * m := h_ent
      _ ≤ √w * (√(w * (1 - w)) / z + cPlus) :=
          mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg w)
  have h_simp : cMinus ≤ w / z + cPlus * √w := by
    have hle : √(w * (1 - w)) ≤ √w := Real.sqrt_le_sqrt (by nlinarith)
    calc cMinus ≤ √w * (√(w * (1 - w)) / z + cPlus) := h1
      _ ≤ √w * (√w / z + cPlus) := by gcongr
      _ = w / z + cPlus * √w := by
          have : √w * √w = w := Real.mul_self_sqrt hw_pos.le
          field_simp [hz.ne']; nlinarith
  have hquad_pos : ∀ {θ : ℝ}, 0 ≤ θ → cMinus ≤ θ + cPlus * √θ → 0.313 ≤ θ := by
    intro θ hθ h
    set s := √θ
    have hs : 0 ≤ s := Real.sqrt_nonneg θ
    have hssq : s ^ 2 = θ := Real.sq_sqrt hθ
    have h2 : cMinus ≤ s ^ 2 + cPlus * s := by linarith
    have hdisc : (√(cPlus ^ 2 + 4 * cMinus) - cPlus) / 2 ≤ s := by
      have hsq : cPlus ^ 2 + 4 * cMinus ≤ (2 * s + cPlus) ^ 2 := by nlinarith
      have hrt : √(cPlus ^ 2 + 4 * cMinus) ≤ 2 * s + cPlus := by
        rw [Real.sqrt_le_left (by linarith [cPlus_pos])]; exact hsq
      linarith
    have hlow : (0.313 : ℝ) < ((√(cPlus ^ 2 + 4 * cMinus) - cPlus) / 2) ^ 2 :=
      lower_const_gt_0313
    have hnn : 0 ≤ (√(cPlus ^ 2 + 4 * cMinus) - cPlus) / 2 := by
      have : cPlus ≤ √(cPlus ^ 2 + 4 * cMinus) := by
        rw [Real.le_sqrt cPlus_pos.le (by nlinarith [cMinus_pos, sq_nonneg cPlus])]
        nlinarith [cMinus_pos]
      linarith
    nlinarith
  have h2 : 0.313 * min z 1 ≤ w := by
    by_cases hz1 : z ≤ 1
    · rw [min_eq_left hz1]
      have hθ : cMinus ≤ w / z + cPlus * √(w / z) := by
        have hsq : √w ≤ √(w / z) := Real.sqrt_le_sqrt (by
          rw [le_div_iff₀ hz]; nlinarith)
        calc cMinus ≤ w / z + cPlus * √w := h_simp
          _ ≤ w / z + cPlus * √(w / z) := by
              have := mul_le_mul_of_nonneg_left hsq cPlus_pos.le; linarith
      have := hquad_pos (div_nonneg hw_pos.le hz.le) hθ
      rwa [le_div_iff₀ hz] at this
    · push Not at hz1
      rw [min_eq_right hz1.le, mul_one]
      have hw1 : cMinus ≤ w + cPlus * √w := by
        have : w / z ≤ w := by rw [div_le_iff₀ hz]; nlinarith
        linarith
      exact hquad_pos hw_pos.le hw1
  have hz32 : z * √z = z ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    calc z * z ^ ((1 : ℝ) / 2) = z ^ (1 : ℝ) * z ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = z ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hz 1 (1 / 2)).symm
      _ = z ^ ((3 : ℝ) / 2) := by norm_num
  have h3 : cMinus * z - cPlus * √cMinus * z ^ ((3 : ℝ) / 2) ≤ w := by
    by_cases hcmp : w < cMinus * z
    · have hsw : √w ≤ √(cMinus * z) := Real.sqrt_le_sqrt hcmp.le
      have hstep : cMinus - cPlus * √(cMinus * z) ≤ w / z := by
        calc cMinus - cPlus * √(cMinus * z) ≤ cMinus - cPlus * √w := by
              nlinarith [cPlus_pos]
          _ ≤ w / z := by linarith
      have hmul := (le_div_iff₀ hz).1 hstep
      have hrew : √(cMinus * z) * z = √cMinus * z ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_mul cMinus_pos.le, mul_assoc, mul_comm (√z) z, hz32]
      have hexp : (cMinus - cPlus * √(cMinus * z)) * z =
          cMinus * z - cPlus * (√(cMinus * z) * z) := by ring
      rw [hexp, hrew, ← mul_assoc] at hmul
      exact hmul
    · push Not at hcmp
      have hnn : 0 ≤ cPlus * √cMinus * z ^ ((3 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg cPlus_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hz.le _)
      linarith
  have h4 : 0.760 * z - 0.696 * z ^ ((3 : ℝ) / 2) ≤ w := by
    have hcm := cMinus_gt_0760
    have hprod := cPlus_mul_sqrt_cMinus_lt_0696
    have hz32_nn : 0 ≤ z ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-- Hypotheses for `thm:kfb_lower`, matching `lem:kfb_prof` (`z E|X| ≤ E[a] ≤ √(w(1-w))`),
triangle inequality `E|Y| ≤ E|X| + E|U|`, `E|U| = c_+`, and `lem:kfb_ent`. -/
structure KfbLowerHyp (z w mX mY mU : ℝ) : Prop where
  hz : 0 < z
  hw_pos : 0 < w
  hw_le : w ≤ 1
  prof_bound : z * mX ≤ √(w * (1 - w))
  triangle : mY ≤ mX + mU
  noise_abs : mU = cPlus
  ent : cMinus ≤ √w * mY

/-- **Theorem `thm:kfb_lower` (`T-thm:kfb_lower`)**:
All four lower bounds on the pricing error `w` for every `N ≥ 1` and `z > 0`. -/
theorem thm_kfb_lower {z w mX mY mU : ℝ} (h : KfbLowerHyp z w mX mY mU) :
    cMinus ≤ √w * (√(w * (1 - w)) / z + cPlus) ∧
    0.313 * min z 1 ≤ w ∧
    cMinus * z - cPlus * √cMinus * z ^ ((3 : ℝ) / 2) ≤ w ∧
    0.760 * z - 0.696 * z ^ ((3 : ℝ) / 2) ≤ w := by
  have hmX : mX ≤ √(w * (1 - w)) / z := (le_div_iff₀ h.hz).2 (by linarith [h.prof_bound])
  have hmY : mY ≤ √(w * (1 - w)) / z + cPlus := by linarith [h.triangle, h.noise_abs, hmX]
  exact thm_kfb_lower_core h.hz h.hw_pos h.hw_le h.ent hmY

/-! ### Part 7: Core steps of `T-thm:kfn_w` -/

/-- For every `z ≥ 0`, `c_+ * z - κ(z) ≤ c_+ * z^3 / 6` (used in `eq:kfn_w`). -/
theorem cPlus_mul_sub_kappa_le {z : ℝ} (hz : 0 ≤ z) :
    cPlus * z - kappa z ≤ cPlus * z ^ 3 / 6 := by
  have h1 : kappa z = √(2 / Real.pi) * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) :=
    V77KinIdentities.kappa_eq_integral hz
  have h2 : z - z ^ 3 / 6 ≤ ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
    have hlo : ∀ t : ℝ, 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2 / 2)) := by
      intro t
      have := Real.add_one_le_exp (-(t ^ 2 / 2))
      linarith
    have hint_lhs : IntervalIntegrable (fun t : ℝ => 1 - t ^ 2 / 2) volume 0 z :=
      (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2 / 2).intervalIntegrable 0 z
    have hint_rhs : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) volume 0 z :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2 / 2))).intervalIntegrable 0 z
    have hmono := intervalIntegral.integral_mono_on hz hint_lhs hint_rhs (fun t _ => hlo t)
    have hval : ∫ t in (0 : ℝ)..z, (1 - t ^ 2 / 2) = z - z ^ 3 / 6 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable 0 z |>.div_const 2),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
      simp; ring
    linarith
  have h3 : cPlus * (z - z ^ 3 / 6) ≤ kappa z := by
    rw [h1]; unfold cPlus
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  linarith

/-- Algebraic deduction of `w ≤ κ(z) + (1.3161 + D) N^(-1/2)` in `T-thm:kfn_w`. -/
theorem kfn_w_c1_bound {N : ℕ} (hN : 1 ≤ N) {z w D : ℝ}
    (_hw_nn : 0 ≤ w) (hw_le : w ≤ 1) (hD : 0 ≤ D)
    (h_eq : w ≤ kappa z + (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) +
      min (D / (N : ℝ) ^ ((3 : ℝ) / 2)) (cPlus * z - kappa z)) :
    w ≤ kappa z + (1.3161 + D) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hterm1 : (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ)) ≤
      1.3161 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hsw : √(w / (N : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc √(w / (N : ℝ)) ≤ √(1 / (N : ℝ)) := Real.sqrt_le_sqrt (by gcongr)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hNpos.le,
              ← Real.rpow_neg hNpos.le]
            congr 1; ring
    have h3 := three_rpow_quarter_lt
    calc (3 : ℝ) ^ ((1 : ℝ) / 4) * √(w / (N : ℝ))
        ≤ 1.3161 * √(w / (N : ℝ)) := by gcongr
      _ ≤ 1.3161 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by gcongr
  have hterm2 : min (D / (N : ℝ) ^ ((3 : ℝ) / 2)) (cPlus * z - kappa z) ≤
      D * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc min (D / (N : ℝ) ^ ((3 : ℝ) / 2)) (cPlus * z - kappa z)
        ≤ D / (N : ℝ) ^ ((3 : ℝ) / 2) := min_le_left _ _
      _ ≤ D * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
          refine mul_le_mul_of_nonneg_left ?_ hD
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  linarith

end V77KyleFeeBounds
