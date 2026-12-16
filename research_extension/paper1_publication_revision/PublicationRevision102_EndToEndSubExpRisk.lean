import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import CurrentProofs.Paper1Pinsker
import CurrentProofs.Paper1PronyUpper
import CurrentProofs.Paper1GeneralMemoryRate
import CurrentProofs.Paper1GeneralMemoryUpper
import CurrentProofs.Paper1LowerBound
import CurrentProofs.Paper1GeneralMemoryLower

/-!
# Paper 1, Revision 102 (Workstream L4 / Bucket 3b):
# End-to-End Sub-Exponential Concentration & Unconditional Expected L¹ Minimax Risk

Formalizes across Regimes 1–6 (all strictly standard axioms, zero shortcuts):

* **Part 1 (Measure-Theoretic Tail-to-Expected-L¹ Risk Conversion):**
  - `clampVal`, `clamped_l1_risk_ae`, `clamped_l1_risk`: unconditional L¹ risk bound
    `∫ ω, |clampVal lo hi (ghat ω) - g| ∂P ≤ ε + (hi - lo) * β` for any clamped estimator;
  - `subexp_tail_integrable_and_integral_le`, `subexp_tail_shifted_prefactor_le`: layer-cake
    integration (`lintegral_eq_lintegral_meas_le`) giving `Integrable Y P` and `∫ Y dP ≤ a + C * κ`;
  - `mixed_tail_integrable_and_integral_le`, `mixed_tail_union_expectation_le`: two-parameter mixed
    sub-Gaussian + sub-exponential layer-cake bound `∫ Y dP ≤ C * (√(π * v) / 2 + κ) ≤ C * (√(π * v) + κ)`.

* **Part 2 (Sub-Exponential Gaussian Second-Moment / Autocovariance Concentration):**
  - `chiSq_centered_mgf_integrable_and_eq`, `chiSq_centered_log_mgf_le`, `chiSq_centered_mgf_le`:
    exact MGF of `Z^2 - 1` for `Z ~ gaussianReal 0 1`, and quadratic sub-exponential bound
    `∫ exp(t * (x^2 - 1)) dN(0,1) ≤ exp(2 * t^2)` for `|t| ≤ 1/4`;
  - `HasSubexponentialMGF`, `chiSq_centered_hasSubexponentialMGF`, closure properties (`neg`, `const_mul`,
    `add`, `add_of_indepFun`, `of_map`, `mono`, `zero`), and `subexp_iIndepFun_mean_abs_tail`:
    Chernoff–Bernstein tail `2 * exp(-N * min(ε^2/(2ν^2), ε/(2α)))`;
  - Instantiations on `Measure.pi`: `sample_second_moment_pi_tail`,
    `gaussian_bilinear_cross_product_hasSubexponentialMGF`, `blocked_gaussian_autocovariance_union_tail`,
    `blocked_gaussian_autocovariance_expected_max_l1`, `toeplitz_autocovariance_max_entry_tail`.

* **Part 3 (End-to-End Unconditional Expected L¹ Minimax Upper & Lower Bounds):**
  - Fixed-`K` Prony unconditional L¹ risk (`pronyInvert`, `pronyClampedEstimator`,
    `fixedK_prony_expected_l1_risk_explicit`, `fixedK_prony_expected_l1_risk`,
    `fixedK_prony_expected_l1_risk_unit`);
  - Nonatomic general-memory `1 / log(N/v)` unconditional L¹ functional recovery
    (`gmDiscreteEstimator`, `nonat_general_memory_expected_l1_risk`,
    `nonat_general_memory_expected_l1_risk_fixed_beta`);
  - Matched Pinsker / Le Cam expected-L¹ minimax lower bounds (`pinsker_leCam_l1_lower_bound`,
    `klDiv_prod`, `klDiv_pi`, `gaussian_pi_klDiv`, `gaussian_repeated_pi_klDiv`,
    `leCam_gaussian_two_point_l1_lower_bound`, `fixedK_matched_pair_leCam_l1_lower_bound`,
    `nonat_general_memory_leCam_l1_lower_bound`).
-/

namespace Paper1Revision102

open MeasureTheory ProbabilityTheory InformationTheory Finset Real Set
open scoped ENNReal NNReal BigOperators

/-! ## Part 1: Exact Measure-Theoretic Tail-to-Expected-L¹ Risk Conversion -/

section TailToL1

/-- Clamp a real value to the interval `[lo, hi]`. -/
def clampVal (lo hi x : ℝ) : ℝ := min hi (max lo x)

theorem continuous_clampVal (lo hi : ℝ) : Continuous (clampVal lo hi) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem measurable_clampVal (lo hi : ℝ) : Measurable (clampVal lo hi) :=
  (continuous_clampVal lo hi).measurable

theorem clampVal_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clampVal lo hi x ∈ Icc lo hi := by
  unfold clampVal
  refine ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

theorem abs_clampVal_sub_le {lo hi g : ℝ} (hg : g ∈ Icc lo hi) (x : ℝ) :
    |clampVal lo hi x - g| ≤ |x - g| := by
  unfold clampVal
  rcases le_total x lo with hxlo | hxlo
  · have hmax : max lo x = lo := max_eq_left hxlo
    have hmin : min hi (max lo x) = lo := by rw [hmax]; exact min_eq_right (hg.1.trans hg.2)
    rw [hmin, abs_of_nonpos (by linarith [hg.1]), abs_of_nonpos (by linarith [hg.1])]
    linarith
  · have hmax : max lo x = x := max_eq_right hxlo
    rw [hmax]
    rcases le_total x hi with hxhi | hxhi
    · rw [min_eq_right hxhi]
    · rw [min_eq_left hxhi, abs_of_nonneg (by linarith [hg.2]), abs_of_nonneg (by linarith [hg.2])]
      linarith

theorem abs_clampVal_sub_le_width {lo hi g : ℝ} (hg : g ∈ Icc lo hi) (x : ℝ) :
    |clampVal lo hi x - g| ≤ hi - lo := by
  have hmem := clampVal_mem_Icc (hg.1.trans hg.2) x
  rw [abs_le]
  constructor <;> linarith [hmem.1, hmem.2, hg.1, hg.2]

/-- **Part 1(a) — Clamped Estimator Unconditional L¹ Risk (a.e.-strongly measurable version).**
For any probability space `(Ω, P)`, target `g ∈ [lo, hi]`, `AEStronglyMeasurable` raw estimator
`ghat`, and confidence pair `(ε, β)` (`0 ≤ ε`, `0 ≤ β`) with
`P.real {ω | ¬ |ghat ω - g| ≤ ε} ≤ β`, the clamped estimator `gclamp := fun ω => clampVal lo hi (ghat ω)`
has integrable error satisfying `∫ ω, |gclamp ω - g| ∂P ≤ ε + (hi - lo) * β`. -/
theorem clamped_l1_risk_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ghat : Ω → ℝ} (hmeas : AEStronglyMeasurable ghat P)
    {lo hi g ε β : ℝ} (hg : g ∈ Icc lo hi) (hε : 0 ≤ ε) (_hβ : 0 ≤ β)
    (htail : P.real {ω | ¬ |ghat ω - g| ≤ ε} ≤ β) :
    let gclamp : Ω → ℝ := fun ω => clampVal lo hi (ghat ω)
    Integrable (fun ω => |gclamp ω - g|) P ∧
      ∫ ω, |gclamp ω - g| ∂P ≤ ε + (hi - lo) * β := by
  dsimp only
  set f : Ω → ℝ := hmeas.mk ghat
  have hf_meas : Measurable f := hmeas.measurable_mk
  have hae : ghat =ᵐ[P] f := hmeas.ae_eq_mk
  set gclamp : Ω → ℝ := fun ω => clampVal lo hi (ghat ω)
  set fclamp : Ω → ℝ := fun ω => clampVal lo hi (f ω)
  have hclamp_ae : (fun ω => |gclamp ω - g|) =ᵐ[P] (fun ω => |fclamp ω - g|) := by
    filter_upwards [hae] with ω hω
    simp [gclamp, fclamp, hω]
  have hfclamp_meas : Measurable fclamp := (measurable_clampVal lo hi).comp hf_meas
  have hwidth : 0 ≤ hi - lo := sub_nonneg.mpr (hg.1.trans hg.2)
  have hf_int : Integrable (fun ω => |fclamp ω - g|) P := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp (hfclamp_meas.sub_const g)).aestronglyMeasurable) (hi - lo) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_clampVal_sub_le_width hg (f ω)
  have hg_int : Integrable (fun ω => |gclamp ω - g|) P := hf_int.congr hclamp_ae.symm
  refine ⟨hg_int, ?_⟩
  rw [integral_congr_ae hclamp_ae]
  set E : Set Ω := {ω | ¬ |f ω - g| ≤ ε}
  set E₀ : Set Ω := {ω | ¬ |ghat ω - g| ≤ ε}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le (continuous_abs.measurable.comp (hf_meas.sub_const g)) measurable_const).compl
  have hE_ae : (E : Set Ω) =ᵐ[P] E₀ := by
    change ∀ᵐ ω ∂P, (ω ∈ E) = (ω ∈ E₀)
    filter_upwards [hae] with ω hω
    simp [E, E₀, hω]
  have hPE_le : P.real E ≤ β := by
    have hmeq : P E = P E₀ := measure_congr hE_ae
    simpa [Measure.real, hmeq] using htail
  have hpt : ∀ ω, |fclamp ω - g| ≤ ε + (hi - lo) * E.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [E, Set.indicator_of_mem hω, mul_one]
      exact (abs_clampVal_sub_le_width hg (f ω)).trans (le_add_of_nonneg_left hε)
    · have hle : |f ω - g| ≤ ε := by simpa [E] using hω
      simp only [E, Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact (abs_clampVal_sub_le hg (f ω)).trans hle
  have hint_rhs : Integrable (fun ω => ε + (hi - lo) * E.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const ε).add
      (((integrable_indicator_iff hE_meas).mpr integrableOn_const).const_mul (hi - lo))
  have hmono := integral_mono hf_int hint_rhs hpt
  have heval : ∫ ω, (ε + (hi - lo) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P =
      ε + (hi - lo) * P.real E := by
    rw [integral_add (integrable_const ε)
        (((integrable_indicator_iff hE_meas).mpr integrableOn_const).const_mul (hi - lo)),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    have hind : ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real E := by
      change ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = P.real E
      exact integral_indicator_one hE_meas
    rw [hind]
  rw [heval] at hmono
  have hβ' : (hi - lo) * P.real E ≤ (hi - lo) * β := mul_le_mul_of_nonneg_left hPE_le hwidth
  linarith

/-- **Part 1(a) — Clamped Estimator Unconditional L¹ Risk (measurable version).** -/
theorem clamped_l1_risk
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ghat : Ω → ℝ} (hmeas : Measurable ghat)
    {lo hi g ε β : ℝ} (hg : g ∈ Icc lo hi) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (htail : P.real {ω | ¬ |ghat ω - g| ≤ ε} ≤ β) :
    let gclamp : Ω → ℝ := fun ω => min hi (max lo (ghat ω))
    Integrable (fun ω => |gclamp ω - g|) P ∧
      ∫ ω, |gclamp ω - g| ∂P ≤ ε + (hi - lo) * β :=
  clamped_l1_risk_ae P hmeas.aestronglyMeasurable hg hε hβ htail

/-- Helper: `∫⁻ t in Ioi 0, ENNReal.ofReal (C * exp (-t / κ)) = ENNReal.ofReal (C * κ)`. -/
private lemma lintegral_Ioi_ofReal_mul_exp_neg_div
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-t / κ)) = ENNReal.ofReal (C * κ) := by
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-κ⁻¹ * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by simpa using neg_lt_zero.mpr (inv_pos.mpr hκ)) 0
  have heq : (fun t : ℝ => C * Real.exp (-t / κ)) = (fun t : ℝ => C * Real.exp (-κ⁻¹ * t)) := by
    ext t; ring_nf
  have hint : IntegrableOn (fun t : ℝ => C * Real.exp (-t / κ)) (Ioi 0) := by
    rw [heq]; exact hint_exp.const_mul C
  have hval : ∫ t in Ioi (0 : ℝ), C * Real.exp (-t / κ) = C * κ := by
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hκ)) 0]
    simp only [mul_zero, Real.exp_zero, neg_div]
    field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun t => mul_nonneg hC (Real.exp_pos _).le)),
    hval]

/-- Helper: translation of `∫⁻ u in Ioi a, g u = ∫⁻ t in Ioi 0, g (a + t)`. -/
private lemma setLIntegral_Ioi_eq_add_left (a : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi a, g u = ∫⁻ t in Ioi (0 : ℝ), g (a + t) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_add_left_eq_self (fun u => (Ioi a).indicator g u) a]
  congr 1 with t
  by_cases ht : 0 < t
  · have htmem : t ∈ Ioi (0 : ℝ) := ht
    have hat : a + t ∈ Ioi a := by simp [Set.mem_Ioi, ht]
    rw [Set.indicator_of_mem htmem, Set.indicator_of_mem hat]
  · have htmem : t ∉ Ioi (0 : ℝ) := ht
    have hat : a + t ∉ Ioi a := by simp [Set.mem_Ioi]; linarith [not_lt.mp ht]
    rw [Set.indicator_of_notMem htmem, Set.indicator_of_notMem hat]

/-- Helper: `P s = ENNReal.ofReal (P.real s)` for finite measures. -/
private lemma measure_eq_ofReal_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : Set Ω) :
    P s = ENNReal.ofReal (P.real s) := by
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P s)]

/-- **Part 1(b) — Sub-Exponential Tail Layer-Cake Integration.**
If `Y : Ω → ℝ` is nonnegative (`0 ≤ᵐ[P] Y`) and `AEMeasurable` on probability space `(Ω, P)`,
and satisfies `∀ t ≥ 0, P.real {ω | a + t ≤ Y ω} ≤ C * Real.exp (-t / κ)` with `a ≥ 0`, `κ > 0`,
`C ≥ 0`, then `Y` is integrable and `∫ ω, Y ω ∂P ≤ a + C * κ`. -/
theorem subexp_tail_integrable_and_integral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_meas : AEMeasurable Y P)
    {a C κ : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hκ : 0 < κ)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | a + t ≤ Y ω} ≤ C * Real.exp (-t / κ)) :
    Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ a + C * κ := by
  have hlayer := lintegral_eq_lintegral_meas_le P hY_nn hY_meas
  have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      rcases le_or_gt u a with hua | hua
      · exact Or.inl ⟨hu, hua⟩
      · exact Or.inr hua
    · rintro (⟨hu, _⟩ | hua)
      · exact hu
      · exact lt_of_le_of_lt ha hua
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := by
    rw [Set.disjoint_iff]
    intro u ⟨hu1, hu2⟩
    simp only [Set.mem_Ioc, Set.mem_Ioi] at hu1 hu2
    linarith
  have hle_lintegral : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (a + C * κ) := by
    rw [hlayer, hsplit, lintegral_union measurableSet_Ioi hdisj]
    have h1 : (∫⁻ u in Ioc (0 : ℝ) a, P {ω | u ≤ Y ω}) ≤ ENNReal.ofReal a := by
      calc (∫⁻ u in Ioc (0 : ℝ) a, P {ω | u ≤ Y ω})
          ≤ ∫⁻ _ in Ioc (0 : ℝ) a, (1 : ℝ≥0∞) :=
            setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ (fun u _ => prob_le_one))
        _ = volume (Ioc (0 : ℝ) a) := setLIntegral_one _
        _ = ENNReal.ofReal a := by rw [Real.volume_Ioc, sub_zero]
    have h2 : (∫⁻ u in Ioi a, P {ω | u ≤ Y ω}) ≤ ENNReal.ofReal (C * κ) := by
      rw [setLIntegral_Ioi_eq_add_left a (fun u => P {ω | u ≤ Y ω})]
      calc (∫⁻ t in Ioi (0 : ℝ), P {ω | a + t ≤ Y ω})
          ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-t / κ)) := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
            rw [measure_eq_ofReal_measureReal P {ω | a + t ≤ Y ω}]
            exact ENNReal.ofReal_le_ofReal (htail t (le_of_lt ht))
        _ = ENNReal.ofReal (C * κ) := lintegral_Ioi_ofReal_mul_exp_neg_div hC hκ
    calc (∫⁻ u in Ioc (0 : ℝ) a, P {ω | u ≤ Y ω}) + (∫⁻ u in Ioi a, P {ω | u ≤ Y ω})
        ≤ ENNReal.ofReal a + ENNReal.ofReal (C * κ) := add_le_add h1 h2
      _ = ENNReal.ofReal (a + C * κ) := (ENNReal.ofReal_add ha (mul_nonneg hC hκ.le)).symm
  have hlt_top : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ⊤ :=
    hle_lintegral.trans_lt ENNReal.ofReal_lt_top
  have hY_int : Integrable Y P :=
    (lintegral_ofReal_ne_top_iff_integrable hY_meas.aestronglyMeasurable hY_nn).mp hlt_top.ne
  refine ⟨hY_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hY_nn hY_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_lintegral

/-- Shifted-threshold sub-exponential bound with prefactor `C ≥ 1`:
`∀ t ≥ 0, P.real {ω | t ≤ Y ω} ≤ C * exp (-t / κ)` implies `∫ Y dP ≤ κ * (log C + 1)`. -/
theorem subexp_tail_shifted_prefactor_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_meas : AEMeasurable Y P)
    {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ Y ω} ≤ C * Real.exp (-t / κ)) :
    Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ κ * (Real.log C + 1) := by
  set a := κ * Real.log C
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have ha : 0 ≤ a := mul_nonneg hκ.le hlog
  have hCpos : 0 < C := by linarith
  have hshift : ∀ t : ℝ, 0 ≤ t → P.real {ω | a + t ≤ Y ω} ≤ 1 * Real.exp (-t / κ) := by
    intro t ht
    have h1 := htail (a + t) (add_nonneg ha ht)
    have hexp : C * Real.exp (-(a + t) / κ) = 1 * Real.exp (-t / κ) := by
      have hdiv : -(a + t) / κ = -Real.log C + -t / κ := by
        dsimp [a]; field_simp; ring
      rw [hdiv, Real.exp_add, Real.exp_neg, Real.exp_log hCpos]
      field_simp
    linarith
  obtain ⟨hInt, hle⟩ :=
    subexp_tail_integrable_and_integral_le P hY_nn hY_meas ha zero_le_one hκ hshift
  refine ⟨hInt, hle.trans_eq (by dsimp [a]; ring)⟩

/-- Helper: `∫⁻ t in Ioi 0, ENNReal.ofReal (C * exp (-t^2 / v)) = ENNReal.ofReal (C * √(π * v) / 2)`. -/
private lemma lintegral_Ioi_ofReal_mul_exp_neg_sq_div
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-(t ^ 2 / v))) =
      ENNReal.ofReal (C * Real.sqrt (π * v) / 2) := by
  have heq : (fun t : ℝ => C * Real.exp (-(t ^ 2 / v))) =
      (fun t : ℝ => C * Real.exp (-v⁻¹ * t ^ 2)) := by
    ext t; ring_nf
  have hint_sq : IntegrableOn (fun t : ℝ => Real.exp (-v⁻¹ * t ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (inv_pos.mpr hv)
  have hint : IntegrableOn (fun t : ℝ => C * Real.exp (-(t ^ 2 / v))) (Ioi 0) := by
    rw [heq]; exact hint_sq.const_mul C
  have hval : ∫ t in Ioi (0 : ℝ), C * Real.exp (-(t ^ 2 / v)) = C * Real.sqrt (π * v) / 2 := by
    rw [heq, integral_const_mul, integral_gaussian_Ioi v⁻¹]
    rw [div_inv_eq_mul]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun t => mul_nonneg hC (Real.exp_pos _).le)),
    hval]

/-- **Part 1(c) — Two-Parameter Mixed Sub-Gaussian + Sub-Exponential Tail Expectation Bound.**
If `Y ≥ 0` a.e. is `AEMeasurable` and satisfies
`∀ t ≥ 0, P.real {ω | t ≤ Y ω} ≤ C * Real.exp (-min (t^2 / v) (t / κ))` (`v > 0`, `κ > 0`, `C ≥ 0`),
then `Y` is integrable and satisfies the sharp bound
`∫ ω, Y ω ∂P ≤ C * (√(π * v) / 2 + κ) ≤ C * (√(π * v) + κ)`. -/
theorem mixed_tail_integrable_and_integral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_meas : AEMeasurable Y P)
    {C v κ : ℝ} (hC : 0 ≤ C) (hv : 0 < v) (hκ : 0 < κ)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ Y ω} ≤ C * Real.exp (-min (t ^ 2 / v) (t / κ))) :
    Integrable Y P ∧
      ∫ ω, Y ω ∂P ≤ C * (Real.sqrt (π * v) / 2 + κ) ∧
      ∫ ω, Y ω ∂P ≤ C * (Real.sqrt (π * v) + κ) := by
  have hlayer := lintegral_eq_lintegral_meas_le P hY_nn hY_meas
  have hpt : ∀ t : ℝ, Real.exp (-min (t ^ 2 / v) (t / κ)) ≤
      Real.exp (-(t ^ 2 / v)) + Real.exp (-t / κ) := by
    intro t
    rcases le_total (t ^ 2 / v) (t / κ) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right h, neg_div]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hle_lintegral : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤
      ENNReal.ofReal (C * (Real.sqrt (π * v) / 2 + κ)) := by
    rw [hlayer]
    have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (C * Real.exp (-(t ^ 2 / v)))) :=
      Measurable.ennreal_ofReal (by fun_prop)
    calc ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ Y ω}
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal (C * Real.exp (-(t ^ 2 / v))) +
              ENNReal.ofReal (C * Real.exp (-t / κ))) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
          rw [measure_eq_ofReal_measureReal P {ω | t ≤ Y ω},
            ← ENNReal.ofReal_add (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg hC (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ((htail t ht.le).trans ?_)
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpt t) hC
      _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-(t ^ 2 / v)))) +
            (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-t / κ))) :=
          lintegral_add_left hm1 _
      _ = ENNReal.ofReal (C * Real.sqrt (π * v) / 2) + ENNReal.ofReal (C * κ) := by
          rw [lintegral_Ioi_ofReal_mul_exp_neg_sq_div hC hv,
            lintegral_Ioi_ofReal_mul_exp_neg_div hC hκ]
      _ = ENNReal.ofReal (C * (Real.sqrt (π * v) / 2 + κ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hlt_top : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ⊤ :=
    hle_lintegral.trans_lt ENNReal.ofReal_lt_top
  have hY_int : Integrable Y P :=
    (lintegral_ofReal_ne_top_iff_integrable hY_meas.aestronglyMeasurable hY_nn).mp hlt_top.ne
  have hbd1 : ∫ ω, Y ω ∂P ≤ C * (Real.sqrt (π * v) / 2 + κ) := by
    rw [integral_eq_lintegral_of_nonneg_ae hY_nn hY_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_lintegral
  have hbd2 : ∫ ω, Y ω ∂P ≤ C * (Real.sqrt (π * v) + κ) := by
    refine hbd1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hs : 0 ≤ Real.sqrt (π * v) := Real.sqrt_nonneg _
    linarith
  exact ⟨hY_int, hbd1, hbd2⟩

/-- **Union-prefactor mixed-tail L¹ expectation bound (`C ≥ 1`).**
Splitting the layer-cake integral at `a := max (√(v * log C)) (κ * log C)` converts the prefactor `C`
into an additive `√(v * log C) + κ * log C` shift rather than a multiplicative factor `C`. -/
theorem mixed_tail_union_expectation_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_meas : AEMeasurable Y P)
    {C v κ : ℝ} (hC : 1 ≤ C) (hv : 0 < v) (hκ : 0 < κ)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ Y ω} ≤ C * Real.exp (-min (t ^ 2 / v) (t / κ))) :
    Integrable Y P ∧
      ∫ ω, Y ω ∂P ≤ Real.sqrt (v * Real.log C) + κ * Real.log C + (Real.sqrt (π * v) / 2 + κ) := by
  set lg := Real.log C
  have hlg : 0 ≤ lg := Real.log_nonneg hC
  have hCpos : 0 < C := by linarith
  set a1 := Real.sqrt (v * lg)
  set a2 := κ * lg
  set a := max a1 a2
  have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
  have ha2 : 0 ≤ a2 := mul_nonneg hκ.le hlg
  have ha : 0 ≤ a := le_max_of_le_left ha1
  have hlayer := lintegral_eq_lintegral_meas_le P hY_nn hY_meas
  have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      rcases le_or_gt u a with hua | hua
      · exact Or.inl ⟨hu, hua⟩
      · exact Or.inr hua
    · rintro (⟨hu, _⟩ | hua)
      · exact hu
      · exact lt_of_le_of_lt ha hua
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := by
    rw [Set.disjoint_iff]
    intro u ⟨hu1, hu2⟩
    simp only [Set.mem_Ioc, Set.mem_Ioi] at hu1 hu2
    linarith
  have hshift_bd : ∀ t : ℝ, 0 ≤ t →
      C * Real.exp (-min ((a + t) ^ 2 / v) ((a + t) / κ)) ≤
        Real.exp (-(t ^ 2 / v)) + Real.exp (-t / κ) := by
    intro t ht
    have hsq : lg ≤ a ^ 2 / v := by
      have ha_ge : a1 ≤ a := le_max_left _ _
      have h1 : v * lg = a1 ^ 2 := (Real.sq_sqrt (mul_nonneg hv.le hlg)).symm
      have h2 : a1 ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) ha_ge
      rw [le_div_iff₀ hv]
      linarith
    have hlin : lg ≤ a / κ := by
      have ha_ge : a2 ≤ a := le_max_right _ _
      rw [le_div_iff₀ hκ]
      linarith [show a2 = κ * lg by rfl]
    have h1 : lg + t ^ 2 / v ≤ (a + t) ^ 2 / v := by
      have hcross : 0 ≤ 2 * a * t / v := by positivity
      have hexp : (a + t) ^ 2 / v = a ^ 2 / v + t ^ 2 / v + 2 * a * t / v := by ring
      linarith
    have h2 : lg + t / κ ≤ (a + t) / κ := by
      have hexp : (a + t) / κ = a / κ + t / κ := by ring
      linarith
    have hmin : lg + min (t ^ 2 / v) (t / κ) ≤ min ((a + t) ^ 2 / v) ((a + t) / κ) := by
      refine le_min ?_ ?_
      · exact (add_le_add_right (min_le_left _ _) lg).trans h1
      · exact (add_le_add_right (min_le_right _ _) lg).trans h2
    have hexp_le : Real.exp (-min ((a + t) ^ 2 / v) ((a + t) / κ)) ≤
        Real.exp (-lg) * Real.exp (-min (t ^ 2 / v) (t / κ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hCinv : C * Real.exp (-lg) = 1 := by
      rw [Real.exp_neg, Real.exp_log hCpos, mul_inv_cancel₀ hCpos.ne']
    have hsum : Real.exp (-min (t ^ 2 / v) (t / κ)) ≤
        Real.exp (-(t ^ 2 / v)) + Real.exp (-t / κ) := by
      rcases le_total (t ^ 2 / v) (t / κ) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right h, neg_div]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    calc C * Real.exp (-min ((a + t) ^ 2 / v) ((a + t) / κ))
        ≤ C * (Real.exp (-lg) * Real.exp (-min (t ^ 2 / v) (t / κ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = Real.exp (-min (t ^ 2 / v) (t / κ)) := by rw [← mul_assoc, hCinv, one_mul]
      _ ≤ Real.exp (-(t ^ 2 / v)) + Real.exp (-t / κ) := hsum
  have hle_lintegral : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤
      ENNReal.ofReal (a + (Real.sqrt (π * v) / 2 + κ)) := by
    rw [hlayer, hsplit, lintegral_union measurableSet_Ioi hdisj]
    have h1 : (∫⁻ u in Ioc (0 : ℝ) a, P {ω | u ≤ Y ω}) ≤ ENNReal.ofReal a := by
      calc (∫⁻ u in Ioc (0 : ℝ) a, P {ω | u ≤ Y ω})
          ≤ ∫⁻ _ in Ioc (0 : ℝ) a, (1 : ℝ≥0∞) :=
            setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ (fun u _ => prob_le_one))
        _ = ENNReal.ofReal a := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
    have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (1 * Real.exp (-(t ^ 2 / v)))) :=
      Measurable.ennreal_ofReal (by fun_prop)
    have h2 : (∫⁻ u in Ioi a, P {ω | u ≤ Y ω}) ≤ ENNReal.ofReal (Real.sqrt (π * v) / 2 + κ) := by
      rw [setLIntegral_Ioi_eq_add_left a (fun u => P {ω | u ≤ Y ω})]
      calc (∫⁻ t in Ioi (0 : ℝ), P {ω | a + t ≤ Y ω})
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal (1 * Real.exp (-(t ^ 2 / v))) +
                ENNReal.ofReal (1 * Real.exp (-t / κ))) := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
            rw [measure_eq_ofReal_measureReal P {ω | a + t ≤ Y ω},
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ((htail (a + t) (add_nonneg ha ht.le)).trans ?_)
            simpa only [one_mul] using hshift_bd t ht.le
        _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 * Real.exp (-(t ^ 2 / v)))) +
              (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 * Real.exp (-t / κ))) :=
            lintegral_add_left hm1 _
        _ = ENNReal.ofReal (1 * Real.sqrt (π * v) / 2) + ENNReal.ofReal (1 * κ) := by
            rw [lintegral_Ioi_ofReal_mul_exp_neg_sq_div zero_le_one hv,
              lintegral_Ioi_ofReal_mul_exp_neg_div zero_le_one hκ]
        _ = ENNReal.ofReal (Real.sqrt (π * v) / 2 + κ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            simp
    calc (∫⁻ u in Ioc (0 : ℝ) a, P {ω | u ≤ Y ω}) + (∫⁻ u in Ioi a, P {ω | u ≤ Y ω})
        ≤ ENNReal.ofReal a + ENNReal.ofReal (Real.sqrt (π * v) / 2 + κ) := add_le_add h1 h2
      _ = ENNReal.ofReal (a + (Real.sqrt (π * v) / 2 + κ)) :=
          (ENNReal.ofReal_add ha (by positivity)).symm
  have hlt_top : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ⊤ :=
    hle_lintegral.trans_lt ENNReal.ofReal_lt_top
  have hY_int : Integrable Y P :=
    (lintegral_ofReal_ne_top_iff_integrable hY_meas.aestronglyMeasurable hY_nn).mp hlt_top.ne
  refine ⟨hY_int, ?_⟩
  have hbd : ∫ ω, Y ω ∂P ≤ a + (Real.sqrt (π * v) / 2 + κ) := by
    rw [integral_eq_lintegral_of_nonneg_ae hY_nn hY_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_lintegral
  have ha_le : a ≤ a1 + a2 := max_le (le_add_of_nonneg_right ha2) (le_add_of_nonneg_left ha1)
  linarith

end TailToL1

/-! ## Part 2: Sub-Exponential Gaussian Second-Moment & Autocovariance Concentration -/

section SubexponentialConcentration

/-- **Exact MGF of centered chi-square `Z² - 1` (`Z ~ N(0, 1)`).**
For any `t < 1 / 2`, `exp(t * (x^2 - 1))` is integrable against `gaussianReal 0 1` and its integral
equals `exp(-t) / √(1 - 2 * t)`. -/
theorem chiSq_centered_mgf_integrable_and_eq (t : ℝ) (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * (x ^ 2 - 1)) ∂(gaussianReal 0 1) =
        Real.exp (-t) / Real.sqrt (1 - 2 * t) := by
  set b : ℝ := (1 - 2 * t) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have h12t : 0 < 1 - 2 * t := by linarith
  have hdens : ∀ x : ℝ, Real.exp (t * (x ^ 2 - 1)) * gaussianPDFReal 0 1 x =
      ((Real.sqrt (2 * π))⁻¹ * Real.exp (-t)) * Real.exp (-b * x ^ 2) := by
    intro x
    unfold gaussianPDFReal
    simp only [sub_zero, NNReal.coe_one, mul_one]
    calc Real.exp (t * (x ^ 2 - 1)) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 * π))⁻¹ * (Real.exp (t * (x ^ 2 - 1)) * Real.exp (-x ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (t * (x ^ 2 - 1) + -x ^ 2 / 2) := by
          rw [← Real.exp_add]
      _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (-t + -b * x ^ 2) := by
          congr 2; dsimp [b]; ring
      _ = ((Real.sqrt (2 * π))⁻¹ * Real.exp (-t)) * Real.exp (-b * x ^ 2) := by
          rw [Real.exp_add]; ring
  have hint_vol : Integrable (fun x : ℝ => Real.exp (t * (x ^ 2 - 1)) * gaussianPDFReal 0 1 x) volume := by
    simp_rw [hdens]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hint : Integrable (fun x : ℝ => Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianPDF_def]
    rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hint_vol
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hmul : (fun x : ℝ => gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - 1))) =
      fun x : ℝ => ((Real.sqrt (2 * π))⁻¹ * Real.exp (-t)) * Real.exp (-b * x ^ 2) := by
    ext x
    rw [mul_comm, hdens x]
  rw [hmul, integral_const_mul, integral_gaussian b]
  have hsqrt : Real.sqrt (π / b) = Real.sqrt (2 * π) / Real.sqrt (1 - 2 * t) := by
    have hpi : π / b = (2 * π) / (1 - 2 * t) := by dsimp [b]; field_simp
    rw [hpi, Real.sqrt_div (by positivity)]
  rw [hsqrt]
  have h2pi : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- **Elementary log-MGF bound for centered chi-square:**
For `|t| ≤ 1 / 4`, `-(1 / 2) * log (1 - 2 * t) - t ≤ 2 * t ^ 2`. -/
theorem chiSq_centered_log_mgf_le (t : ℝ) (ht : |t| ≤ 1 / 4) :
    -(1 / 2) * Real.log (1 - 2 * t) - t ≤ 2 * t ^ 2 := by
  let φ : ℝ → ℝ := fun u => 2 * u ^ 2 + u + (1 / 2) * Real.log (1 - 2 * u)
  let φ' : ℝ → ℝ := fun u => 4 * u + 1 - 1 / (1 - 2 * u)
  have hderiv : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt φ (φ' u) u := by
    intro u hu
    have hu_lt : 1 - 2 * u ≠ 0 := by linarith [hu.1, hu.2]
    have hsq : HasDerivAt (fun x : ℝ => 2 * x ^ 2 + x) (4 * u + 1) u := by
      have ha := ((hasDerivAt_pow 2 u).const_mul (2 : ℝ)).fun_add (hasDerivAt_id u)
      refine ha.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hlin : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) u := by
      have ha := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul (2 : ℝ))
      refine ha.congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 - 2 * x))
        ((1 / 2 : ℝ) * (-2 / (1 - 2 * u))) u :=
      (hlin.log hu_lt).const_mul (1 / 2 : ℝ)
    have hsum := hsq.fun_add hlog
    refine hsum.congr_deriv ?_
    dsimp [φ']
    field_simp [hu_lt]
    ring
  have hcont : ContinuousOn φ (Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
    intro u hu
    exact (hderiv u hu).continuousAt.continuousWithinAt
  have hmono : MonotoneOn φ (Icc (0 : ℝ) (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)) ?_ ?_
    · intro u hu
      have hu' : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := by
        rw [interior_Icc] at hu
        exact ⟨by linarith [hu.1], hu.2.le⟩
      exact (hderiv u hu').differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨by linarith [hu.1], hu.2.le⟩
      rw [(hderiv u hu').deriv]
      dsimp [φ']
      have hden : 0 < 1 - 2 * u := by linarith [hu.2]
      have hne : 1 - 2 * u ≠ 0 := hden.ne'
      have hid : 4 * u + 1 - 1 / (1 - 2 * u) = 2 * u * (1 - 4 * u) / (1 - 2 * u) := by
        rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])) hden.le
  have hanti : AntitoneOn φ (Icc (-(1 / 4 : ℝ)) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 4 : ℝ)) 0)
      (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      have hu' : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨hu.1.le, by linarith [hu.2]⟩
      exact (hderiv u hu').differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨hu.1.le, by linarith [hu.2]⟩
      rw [(hderiv u hu').deriv]
      dsimp [φ']
      have hden : 0 < 1 - 2 * u := by linarith [hu.2]
      have hne : 1 - 2 * u ≠ 0 := hden.ne'
      have hid : 4 * u + 1 - 1 / (1 - 2 * u) = 2 * u * (1 - 4 * u) / (1 - 2 * u) := by
        rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
      rw [hid]
      have hnum : 2 * u * (1 - 4 * u) ≤ 0 := by
        have h1 : 2 * u ≤ 0 := by linarith [hu.2]
        have h2 : 0 ≤ 1 - 4 * u := by linarith [hu.2]
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_nonneg : 0 ≤ φ t := by
    rcases abs_le.mp ht with ⟨htlo, hthi⟩
    rcases le_total 0 t with ht0 | ht0
    · rw [← hφ0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, hthi⟩ ht0
    · rw [← hφ0]
      exact hanti ⟨htlo, ht0⟩ ⟨by norm_num, le_rfl⟩ ht0
  dsimp [φ] at hφ_nonneg
  linarith

/-- **Quadratic sub-exponential MGF bound for `Z² - 1` (`Z ~ N(0, 1)`):**
For `|t| ≤ 1 / 4`, `∫ x, exp(t * (x^2 - 1)) dN(0,1) ≤ exp(2 * t^2)`. -/
theorem chiSq_centered_mgf_le (t : ℝ) (ht : |t| ≤ 1 / 4) :
    Integrable (fun x : ℝ => Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * (x ^ 2 - 1)) ∂(gaussianReal 0 1) ≤ Real.exp (2 * t ^ 2) := by
  have ht_lt : t < 1 / 2 := lt_of_le_of_lt (abs_le.mp ht).2 (by norm_num)
  obtain ⟨hint, heq⟩ := chiSq_centered_mgf_integrable_and_eq t ht_lt
  refine ⟨hint, ?_⟩
  rw [heq]
  have h12t : 0 < 1 - 2 * t := by linarith [(abs_le.mp ht).2]
  have hsqrt : (Real.sqrt (1 - 2 * t))⁻¹ = Real.exp (-(1 / 2) * Real.log (1 - 2 * t)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h12t.le, Real.rpow_def_of_pos h12t]
    congr 1; ring
  rw [div_eq_mul_inv, hsqrt, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [chiSq_centered_log_mgf_le t ht])

/-- Sub-exponential moment-generating function predicate `(ν, α)`:
for all `|t| ≤ α⁻¹`, `exp(t * X)` is `P`-integrable and `mgf X P t ≤ exp(ν^2 * t^2 / 2)`. -/
structure HasSubexponentialMGF {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (ν α : ℝ) (P : Measure Ω) : Prop where
  hν : 0 ≤ ν
  hα : 0 < α
  integrable_exp_mul : ∀ t : ℝ, |t| ≤ α⁻¹ → Integrable (fun ω => Real.exp (t * X ω)) P
  mgf_le : ∀ t : ℝ, |t| ≤ α⁻¹ → mgf X P t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)

namespace HasSubexponentialMGF

theorem aemeasurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {ν α : ℝ} {P : Measure Ω}
    (h : HasSubexponentialMGF X ν α P) : AEMeasurable X P := by
  have hi := h.integrable_exp_mul α⁻¹ (by rw [abs_of_pos (inv_pos.mpr h.hα)])
  have h1 : AEMeasurable (fun ω => Real.exp (α⁻¹ * X ω)) P := hi.1.aemeasurable
  have h2 : AEMeasurable (fun ω => α * Real.log (Real.exp (α⁻¹ * X ω))) P :=
    (h1.log).const_mul α
  refine h2.congr (ae_of_all _ (fun ω => ?_))
  dsimp only
  rw [Real.log_exp, ← mul_assoc, mul_inv_cancel₀ h.hα.ne', one_mul]

theorem aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {ν α : ℝ} {P : Measure Ω}
    (h : HasSubexponentialMGF X ν α P) : AEStronglyMeasurable X P :=
  h.aemeasurable.aestronglyMeasurable

theorem congr {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {ν α : ℝ} {P : Measure Ω}
    (h : HasSubexponentialMGF X ν α P) (hxy : X =ᵐ[P] Y) :
    HasSubexponentialMGF Y ν α P where
  hν := h.hν
  hα := h.hα
  integrable_exp_mul t ht := by
    refine (h.integrable_exp_mul t ht).congr ?_
    filter_upwards [hxy] with ω hω using by rw [hω]
  mgf_le t ht := by
    rw [mgf_congr hxy.symm]
    exact h.mgf_le t ht

theorem mono {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {ν ν' α α' : ℝ} {P : Measure Ω}
    (h : HasSubexponentialMGF X ν α P) (hν : ν ≤ ν') (hα : α ≤ α') :
    HasSubexponentialMGF X ν' α' P where
  hν := h.hν.trans hν
  hα := h.hα.trans_le hα
  integrable_exp_mul t ht := h.integrable_exp_mul t (ht.trans (inv_anti₀ h.hα hα))
  mgf_le t ht := by
    refine (h.mgf_le t (ht.trans (inv_anti₀ h.hα hα))).trans (Real.exp_le_exp.mpr ?_)
    have hsq : ν ^ 2 ≤ ν' ^ 2 := sq_le_sq' (by linarith [h.hν]) hν
    gcongr

theorem neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {ν α : ℝ} {P : Measure Ω}
    (h : HasSubexponentialMGF X ν α P) : HasSubexponentialMGF (-X) ν α P where
  hν := h.hν
  hα := h.hα
  integrable_exp_mul t ht := by
    simpa [mul_neg, neg_mul] using h.integrable_exp_mul (-t) (by simpa [abs_neg] using ht)
  mgf_le t ht := by
    simpa [mgf, mul_neg, neg_mul, neg_sq] using h.mgf_le (-t) (by simpa [abs_neg] using ht)

theorem const_mul {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {ν α : ℝ} {P : Measure Ω}
    (h : HasSubexponentialMGF X ν α P) {c : ℝ} (hc : c ≠ 0) :
    HasSubexponentialMGF (fun ω => c * X ω) (|c| * ν) (|c| * α) P where
  hν := mul_nonneg (abs_nonneg c) h.hν
  hα := mul_pos (abs_pos.mpr hc) h.hα
  integrable_exp_mul t ht := by
    have htc : |t * c| ≤ α⁻¹ := by
      rw [abs_mul, ← le_div_iff₀ (abs_pos.mpr hc)]
      refine ht.trans_eq ?_
      rw [mul_inv, div_eq_mul_inv, mul_comm]
    simpa [mul_assoc, mul_left_comm t c] using h.integrable_exp_mul (t * c) htc
  mgf_le t ht := by
    have htc : |t * c| ≤ α⁻¹ := by
      rw [abs_mul, ← le_div_iff₀ (abs_pos.mpr hc)]
      refine ht.trans_eq ?_
      rw [mul_inv, div_eq_mul_inv, mul_comm]
    have hm := h.mgf_le (t * c) htc
    have heq : mgf (fun ω => c * X ω) P t = mgf X P (t * c) := by
      simp only [mgf]
      congr 1 with ω
      ring_nf
    rw [heq]
    refine hm.trans_eq ?_
    congr 1
    rw [mul_pow, mul_pow, sq_abs]
    ring

theorem zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsZeroOrProbabilityMeasure P]
    {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 < α) :
    HasSubexponentialMGF (fun _ => (0 : ℝ)) ν α P where
  hν := hν
  hα := hα
  integrable_exp_mul _ _ := by simp
  mgf_le t _ := by
    simp only [mgf, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
    exact MeasureTheory.measureReal_le_one.trans (Real.one_le_exp (by positivity))

theorem of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Y : Ω → Ω'} {X : Ω' → ℝ} {ν α : ℝ}
    (hY : AEMeasurable Y P) (h : HasSubexponentialMGF X ν α (P.map Y)) :
    HasSubexponentialMGF (X ∘ Y) ν α P where
  hν := h.hν
  hα := h.hα
  integrable_exp_mul t ht := by
    have hi := h.integrable_exp_mul t ht
    rwa [integrable_map_measure hi.aestronglyMeasurable (by fun_prop)] at hi
  mgf_le t ht := by
    have hi := h.integrable_exp_mul t ht
    rw [← mgf_map hY hi.1] at *
    exact h.mgf_le t ht

/-- Sum of two (possibly dependent) sub-exponential variables via Cauchy–Schwarz (`p = q = 2`). -/
theorem add {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {ν₁ α₁ ν₂ α₂ : ℝ} {P : Measure Ω}
    (hX : HasSubexponentialMGF X ν₁ α₁ P) (hY : HasSubexponentialMGF Y ν₂ α₂ P) :
    HasSubexponentialMGF (fun ω => X ω + Y ω)
      (Real.sqrt (2 * (ν₁ ^ 2 + ν₂ ^ 2))) (2 * max α₁ α₂) P where
  hν := Real.sqrt_nonneg _
  hα := by have := lt_of_lt_of_le hX.hα (le_max_left α₁ α₂); positivity
  integrable_exp_mul t ht := by
    have hαmax : 0 < max α₁ α₂ := lt_of_lt_of_le hX.hα (le_max_left α₁ α₂)
    have ht1 : |2 * t| ≤ α₁⁻¹ := by
      rw [abs_mul, abs_of_pos two_pos]
      have h2 : (2 * max α₁ α₂)⁻¹ = 2⁻¹ * (max α₁ α₂)⁻¹ := by rw [mul_inv]
      have h3 : (max α₁ α₂)⁻¹ ≤ α₁⁻¹ := inv_anti₀ hX.hα (le_max_left α₁ α₂)
      linarith
    have ht2 : |2 * t| ≤ α₂⁻¹ := by
      rw [abs_mul, abs_of_pos two_pos]
      have h2 : (2 * max α₁ α₂)⁻¹ = 2⁻¹ * (max α₁ α₂)⁻¹ := by rw [mul_inv]
      have h3 : (max α₁ α₂)⁻¹ ≤ α₂⁻¹ := inv_anti₀ hY.hα (le_max_right α₁ α₂)
      linarith
    have hX2 : MemLp (fun ω => Real.exp (t * X ω)) 2 P := by
      rw [memLp_two_iff_integrable_sq ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
      simpa [← Real.exp_nat_mul, ← mul_assoc, mul_comm 2 t] using hX.integrable_exp_mul (2 * t) ht1
    have hY2 : MemLp (fun ω => Real.exp (t * Y ω)) 2 P := by
      rw [memLp_two_iff_integrable_sq ((hY.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
      simpa [← Real.exp_nat_mul, ← mul_assoc, mul_comm 2 t] using hY.integrable_exp_mul (2 * t) ht2
    have hmul := hX2.integrable_mul hY2
    convert hmul using 1
    ext ω
    simp [mul_add, Real.exp_add]
  mgf_le t ht := by
    have hαmax : 0 < max α₁ α₂ := lt_of_lt_of_le hX.hα (le_max_left α₁ α₂)
    have ht1 : |2 * t| ≤ α₁⁻¹ := by
      rw [abs_mul, abs_of_pos two_pos]
      have h2 : (2 * max α₁ α₂)⁻¹ = 2⁻¹ * (max α₁ α₂)⁻¹ := by rw [mul_inv]
      have h3 : (max α₁ α₂)⁻¹ ≤ α₁⁻¹ := inv_anti₀ hX.hα (le_max_left α₁ α₂)
      linarith
    have ht2 : |2 * t| ≤ α₂⁻¹ := by
      rw [abs_mul, abs_of_pos two_pos]
      have h2 : (2 * max α₁ α₂)⁻¹ = 2⁻¹ * (max α₁ α₂)⁻¹ := by rw [mul_inv]
      have h3 : (max α₁ α₂)⁻¹ ≤ α₂⁻¹ := inv_anti₀ hY.hα (le_max_right α₁ α₂)
      linarith
    have hX2 : MemLp (fun ω => Real.exp (t * X ω)) (ENNReal.ofReal 2) P := by
      have h2' : MemLp (fun ω => Real.exp (t * X ω)) 2 P := by
        rw [memLp_two_iff_integrable_sq ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
        simpa [← Real.exp_nat_mul, ← mul_assoc, mul_comm 2 t] using hX.integrable_exp_mul (2 * t) ht1
      simpa using h2'
    have hY2 : MemLp (fun ω => Real.exp (t * Y ω)) (ENNReal.ofReal 2) P := by
      have h2' : MemLp (fun ω => Real.exp (t * Y ω)) 2 P := by
        rw [memLp_two_iff_integrable_sq ((hY.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
        simpa [← Real.exp_nat_mul, ← mul_assoc, mul_comm 2 t] using hY.integrable_exp_mul (2 * t) ht2
      simpa using h2'
    have hcs : mgf (fun ω => X ω + Y ω) P t ≤
        (∫ ω, Real.exp (t * X ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
          (∫ ω, Real.exp (t * Y ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
      simp only [mgf, mul_add, Real.exp_add]
      exact integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))
        (ae_of_all _ (fun _ => (Real.exp_pos _).le)) hX2 hY2
    have h1 : (∫ ω, Real.exp (t * X ω) ^ (2 : ℝ) ∂P) = mgf X P (2 * t) := by
      simp only [mgf]
      congr 1 with ω
      rw [← Real.exp_mul]
      congr 1; ring
    have h2 : (∫ ω, Real.exp (t * Y ω) ^ (2 : ℝ) ∂P) = mgf Y P (2 * t) := by
      simp only [mgf]
      congr 1 with ω
      rw [← Real.exp_mul]
      congr 1; ring
    rw [h1, h2] at hcs
    have hm1 := hX.mgf_le (2 * t) ht1
    have hm2 := hY.mgf_le (2 * t) ht2
    have hnn1 : 0 ≤ mgf X P (2 * t) := mgf_nonneg
    have hnn2 : 0 ≤ mgf Y P (2 * t) := mgf_nonneg
    have hrhs : mgf X P (2 * t) ^ (1 / (2 : ℝ)) * mgf Y P (2 * t) ^ (1 / (2 : ℝ)) ≤
        Real.exp (ν₁ ^ 2 * (2 * t) ^ 2 / 2) ^ (1 / (2 : ℝ)) *
          Real.exp (ν₂ ^ 2 * (2 * t) ^ 2 / 2) ^ (1 / (2 : ℝ)) :=
      mul_le_mul (Real.rpow_le_rpow hnn1 hm1 (by norm_num))
        (Real.rpow_le_rpow hnn2 hm2 (by norm_num))
        (Real.rpow_nonneg hnn2 _) (Real.rpow_nonneg (Real.exp_pos _).le _)
    refine hcs.trans (hrhs.trans_eq ?_)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (ν₁ ^ 2 + ν₂ ^ 2))]
    congr 1; ring

theorem add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {ν₁ α₁ ν₂ α₂ : ℝ}
    {P : Measure Ω} (hX : HasSubexponentialMGF X ν₁ α₁ P) (hY : HasSubexponentialMGF Y ν₂ α₂ P)
    (hind : X ⟂ᵢ[P] Y) :
    HasSubexponentialMGF (fun ω => X ω + Y ω)
      (Real.sqrt (ν₁ ^ 2 + ν₂ ^ 2)) (max α₁ α₂) P where
  hν := Real.sqrt_nonneg _
  hα := lt_of_lt_of_le hX.hα (le_max_left α₁ α₂)
  integrable_exp_mul t ht := by
    have ht1 : |t| ≤ α₁⁻¹ := ht.trans (inv_anti₀ hX.hα (le_max_left α₁ α₂))
    have ht2 : |t| ≤ α₂⁻¹ := ht.trans (inv_anti₀ hY.hα (le_max_right α₁ α₂))
    exact hind.integrable_exp_mul_add (hX.integrable_exp_mul t ht1) (hY.integrable_exp_mul t ht2)
  mgf_le t ht := by
    have ht1 : |t| ≤ α₁⁻¹ := ht.trans (inv_anti₀ hX.hα (le_max_left α₁ α₂))
    have ht2 : |t| ≤ α₂⁻¹ := ht.trans (inv_anti₀ hY.hα (le_max_right α₁ α₂))
    have hm := hind.mgf_add (hX.integrable_exp_mul t ht1).1 (hY.integrable_exp_mul t ht2).1
    change mgf (X + Y) P t ≤ _
    rw [hm]
    refine (mul_le_mul (hX.mgf_le t ht1) (hY.mgf_le t ht2) mgf_nonneg (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, Real.sq_sqrt (by positivity)]
    congr 1; ring

end HasSubexponentialMGF

/-- `Z² - 1` has `HasSubexponentialMGF _ 2 4 (gaussianReal 0 1)`. -/
theorem chiSq_centered_hasSubexponentialMGF :
    HasSubexponentialMGF (fun x : ℝ => x ^ 2 - 1) 2 4 (gaussianReal 0 1) where
  hν := by norm_num
  hα := by norm_num
  integrable_exp_mul t ht := (chiSq_centered_mgf_le t (by simpa using ht)).1
  mgf_le t ht := by
    have h := (chiSq_centered_mgf_le t (by simpa using ht)).2
    simpa [mgf, show (2 : ℝ) ^ 2 * t ^ 2 / 2 = 2 * t ^ 2 by ring] using h

/-- `x² - v` has `HasSubexponentialMGF _ (2 * v) (4 * v) (gaussianReal 0 v)` for `0 < v`. -/
theorem gaussianReal_sq_centered_hasSubexponentialMGF (v : ℝ≥0) (hv : 0 < v) :
    HasSubexponentialMGF (fun x : ℝ => x ^ 2 - v) (2 * v) (4 * v) (gaussianReal 0 v) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hlaw : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ => Real.sqrt v * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hvpos.le]
  have heq : (fun z : ℝ => ((fun x : ℝ => x ^ 2 - (v : ℝ)) ∘ fun z => Real.sqrt v * z) z) =
      fun z : ℝ => (v : ℝ) * (z ^ 2 - 1) := by
    ext z
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt hvpos.le]
    ring
  have h1 : HasSubexponentialMGF (fun z : ℝ => (v : ℝ) * (z ^ 2 - 1))
      (|(v : ℝ)| * 2) (|(v : ℝ)| * 4) (gaussianReal 0 1) :=
    chiSq_centered_hasSubexponentialMGF.const_mul hvpos.ne'
  rw [← heq] at h1
  have h1' : HasSubexponentialMGF ((fun x : ℝ => x ^ 2 - v) ∘ fun z : ℝ => Real.sqrt v * z)
      (2 * v) (4 * v) (gaussianReal 0 1) := by
    rwa [abs_of_pos hvpos, mul_comm (v : ℝ) 2, mul_comm (v : ℝ) 4] at h1
  refine ⟨by positivity, by positivity, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← hlaw, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact h1'.integrable_exp_mul t ht
  · rw [← hlaw, mgf_map (by fun_prop) (by fun_prop)]
    exact h1'.mgf_le t ht

private lemma iIndepFun_integrable_exp_mul_sum₀ {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P) {t : ℝ}
    (s : Finset ι) (hint : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * X i ω)) P) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i ω))) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s his ih =>
    have h_indep' := (hind.indepFun_finsetSum_of_notMem₀ hmeas his).symm
    have h_rec : Integrable (fun ω => Real.exp (t * (∑ j ∈ s, X j) ω)) P := by
      simpa only [Finset.sum_apply] using ih (fun j hj => hint j (mem_insert_of_mem hj))
    have hi := hint i (mem_insert_self _ _)
    have hsum : (fun ω => Real.exp (t * (∑ j ∈ insert i s, X j ω))) =
        (fun ω => Real.exp (t * (X i ω + (∑ j ∈ s, X j) ω))) := by
      ext ω; simp [sum_insert his]
    rw [hsum]
    simpa [Pi.add_apply] using h_indep'.integrable_exp_mul_add hi h_rec

/-- **Independent sum Chernoff–Bernstein tail for sub-exponential variables.**
For `iIndepFun` variables `X₀, …, X_{N-1}` each satisfying `HasSubexponentialMGF (X n) ν α P`
(`N > 0`, `ν > 0`, `α > 0`), for all `ε ≥ 0`:
`P.real {ω | ε ≤ |(∑ n, X n ω) / N|} ≤ 2 * Real.exp (-N * min (ε^2 / (2 * ν^2)) (ε / (2 * α)))`. -/
theorem subexp_iIndepFun_mean_abs_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → ℝ) (ν α : ℝ) (hν : 0 < ν) (hα : 0 < α)
    (hind : iIndepFun X P) (hsub : ∀ n, HasSubexponentialMGF (X n) ν α P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(∑ n : Fin N, X n ω) / N|} ≤
      2 * Real.exp (-(N : ℝ) * min (ε ^ 2 / (2 * ν ^ 2)) (ε / (2 * α))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have honesided : ∀ (Y : Fin N → Ω → ℝ), iIndepFun Y P →
      (∀ n, HasSubexponentialMGF (Y n) ν α P) →
      P.real {ω | (N : ℝ) * ε ≤ ∑ n : Fin N, Y n ω} ≤
        Real.exp (-(N : ℝ) * min (ε ^ 2 / (2 * ν ^ 2)) (ε / (2 * α))) := by
    intro Y hindY hsubY
    set t : ℝ := min (ε / ν ^ 2) (1 / α)
    have ht0 : 0 ≤ t := le_min (div_nonneg hε (sq_nonneg ν)) (one_div_nonneg.mpr hα.le)
    have htα : |t| ≤ α⁻¹ := by
      rw [abs_of_nonneg ht0]
      exact (min_le_right _ _).trans_eq (one_div α)
    have htν : ν ^ 2 * t ≤ ε := by
      have h1 : t ≤ ε / ν ^ 2 := min_le_left _ _
      rw [le_div_iff₀ (sq_pos_of_pos hν)] at h1
      linarith
    have hmeasY : ∀ n, AEMeasurable (Y n) P := fun n => (hsubY n).aemeasurable
    have hint_sum : Integrable (fun ω => Real.exp (t * (∑ n : Fin N, Y n ω))) P :=
      iIndepFun_integrable_exp_mul_sum₀ hindY hmeasY univ
        (fun n _ => (hsubY n).integrable_exp_mul t htα)
    have hchern := measure_ge_le_exp_mul_mgf ((N : ℝ) * ε) ht0 hint_sum
    have hmgf_sum : mgf (fun ω => ∑ n : Fin N, Y n ω) P t =
        ∏ n : Fin N, mgf (Y n) P t := by
      have hfun : (fun ω => ∑ n : Fin N, Y n ω) = ∑ n : Fin N, Y n := by
        ext ω; simp
      rw [hfun]
      exact hindY.mgf_sum₀ hmeasY univ (t := t)
    have hmgf_le : ∏ n : Fin N, mgf (Y n) P t ≤ Real.exp ((N : ℝ) * (ν ^ 2 * t ^ 2 / 2)) := by
      calc ∏ n : Fin N, mgf (Y n) P t
          ≤ ∏ _n : Fin N, Real.exp (ν ^ 2 * t ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun n _ => (hsubY n).mgf_le t htα)
        _ = Real.exp (ν ^ 2 * t ^ 2 / 2) ^ N := by simp
        _ = Real.exp ((N : ℝ) * (ν ^ 2 * t ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
    have hbound1 : P.real {ω | (N : ℝ) * ε ≤ ∑ n : Fin N, Y n ω} ≤
        Real.exp ((N : ℝ) * (-t * ε + ν ^ 2 * t ^ 2 / 2)) := by
      refine hchern.trans ?_
      rw [hmgf_sum]
      calc Real.exp (-t * ((N : ℝ) * ε)) * ∏ n : Fin N, mgf (Y n) P t
          ≤ Real.exp (-t * ((N : ℝ) * ε)) * Real.exp ((N : ℝ) * (ν ^ 2 * t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
        _ = Real.exp ((N : ℝ) * (-t * ε + ν ^ 2 * t ^ 2 / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
    refine hbound1.trans (Real.exp_le_exp.mpr ?_)
    have halg1 : -t * ε + ν ^ 2 * t ^ 2 / 2 ≤ -(t * (ε / 2)) := by
      have : t * (ν ^ 2 * t / 2 - ε) ≤ t * (-(ε / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0
      linarith
    have halg2 : t * (ε / 2) = min (ε ^ 2 / (2 * ν ^ 2)) (ε / (2 * α)) := by
      dsimp [t]
      rw [min_mul_of_nonneg _ _ (by positivity)]
      congr 1 <;> ring
    rw [halg2] at halg1
    nlinarith
  have hup := honesided X hind hsub
  have hneg_ind : iIndepFun (fun n => -X n) P :=
    hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hlo := honesided (fun n => -X n) hneg_ind (fun n => (hsub n).neg)
  have hset : {ω | ε ≤ |(∑ n : Fin N, X n ω) / N|} ⊆
      {ω | (N : ℝ) * ε ≤ ∑ n : Fin N, X n ω} ∪
        {ω | (N : ℝ) * ε ≤ ∑ n : Fin N, (-X n) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos] at hω
    rcases le_abs.mp hω with h | h
    · left; simp only [Set.mem_ofPred_eq]; linarith
    · right
      simp only [Set.mem_ofPred_eq, Pi.neg_apply, sum_neg_distrib]
      linarith
  calc P.real {ω | ε ≤ |(∑ n : Fin N, X n ω) / N|}
      ≤ P.real ({ω | (N : ℝ) * ε ≤ ∑ n : Fin N, X n ω} ∪
          {ω | (N : ℝ) * ε ≤ ∑ n : Fin N, (-X n) ω}) := measureReal_mono hset
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-(N : ℝ) * min (ε ^ 2 / (2 * ν ^ 2)) (ε / (2 * α))) +
          Real.exp (-(N : ℝ) * min (ε ^ 2 / (2 * ν ^ 2)) (ε / (2 * α))) := add_le_add hup hlo
    _ = 2 * Real.exp (-(N : ℝ) * min (ε ^ 2 / (2 * ν ^ 2)) (ε / (2 * α))) := by ring

/-- **Sample second-moment concentration on `Measure.pi`:**
For i.i.d. `Z_n ~ gaussianReal 0 v` (`0 < N`, `0 < v`),
`P.real {ω | ε ≤ |(∑ n, ω n ^ 2) / N - v|} ≤ 2 * exp(-N * min(ε^2 / (8 * v^2), ε / (8 * v)))`. -/
theorem sample_second_moment_pi_tail
    {N : ℕ} (hN : 0 < N) (v : ℝ≥0) (hv : 0 < v) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin N => gaussianReal 0 v)).real
        {ω | ε ≤ |(∑ n : Fin N, ω n ^ 2) / N - v|} ≤
      2 * Real.exp (-(N : ℝ) * min (ε ^ 2 / (8 * (v : ℝ) ^ 2)) (ε / (8 * (v : ℝ)))) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set P : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => gaussianReal 0 v)
  set X : Fin N → (Fin N → ℝ) → ℝ := fun n ω => ω n ^ 2 - v
  have hind : iIndepFun X P :=
    iIndepFun_pi (X := fun _ (x : ℝ) => x ^ 2 - (v : ℝ)) (fun _ => by fun_prop)
  have hsub : ∀ n, HasSubexponentialMGF (X n) (2 * v) (4 * v) P := by
    intro n
    have hmp := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 v) n
    have hsq := gaussianReal_sq_centered_hasSubexponentialMGF v hv
    have hcomp : X n = (fun x : ℝ => x ^ 2 - (v : ℝ)) ∘ Function.eval n := rfl
    rw [hcomp]
    refine HasSubexponentialMGF.of_map (measurable_pi_apply n).aemeasurable ?_
    rwa [hmp.map_eq]
  have htail := subexp_iIndepFun_mean_abs_tail P hN X (2 * v) (4 * v) (by positivity) (by positivity)
    hind hsub hε
  have heq_set : {ω : Fin N → ℝ | ε ≤ |(∑ n : Fin N, ω n ^ 2) / N - v|} =
      {ω : Fin N → ℝ | ε ≤ |(∑ n : Fin N, X n ω) / N|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [sub_div, mul_div_cancel_left₀ _ hNpos.ne']
  have heq_exp : 2 * (2 * (v : ℝ)) ^ 2 = 8 * (v : ℝ) ^ 2 := by ring
  have heq_exp2 : 2 * (4 * (v : ℝ)) = 8 * (v : ℝ) := by ring
  rw [heq_set]
  refine htail.trans_eq ?_
  rw [heq_exp, heq_exp2]

/-- **Linear combination of i.i.d. standard Gaussians has exact `gaussianReal` law.** -/
theorem gaussian_linear_combination_hasLaw {T : ℕ} (c : Fin T → ℝ) :
    HasLaw (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t)
      (gaussianReal 0 (⟨∑ t : Fin T, c t ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ : ℝ≥0))
      (Measure.pi (fun _ : Fin T => gaussianReal 0 1)) := by
  set P : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T => gaussianReal 0 1)
  have hcoord : ∀ t : Fin T,
      HasLaw (fun z : Fin T → ℝ => c t * z t)
        (gaussianReal 0 (⟨c t ^ 2, sq_nonneg _⟩ : ℝ≥0)) P := by
    intro t
    have hmp := measurePreserving_eval (fun _ : Fin T => gaussianReal (0 : ℝ) 1) t
    have hlaw_eval : HasLaw (fun z : Fin T → ℝ => z t) (gaussianReal 0 1) P :=
      ⟨(measurable_pi_apply t).aemeasurable, hmp.map_eq⟩
    have hlaw_mul := gaussianReal_const_mul hlaw_eval (c t)
    convert hlaw_mul using 1
    congr 1
    · ring
    · exact Subtype.ext (mul_one (c t ^ 2)).symm
  have hind : iIndepFun (fun t (z : Fin T → ℝ) => c t * z t) P :=
    iIndepFun_pi (X := fun t (x : ℝ) => c t * x) (fun _ => by fun_prop)
  have hsum_law : ∀ s : Finset (Fin T),
      HasLaw (fun z : Fin T → ℝ => ∑ t ∈ s, c t * z t)
        (gaussianReal 0 (⟨∑ t ∈ s, c t ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ : ℝ≥0)) P := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨aemeasurable_const, ?_⟩
      have hv0 : (⟨∑ t ∈ (∅ : Finset (Fin T)), c t ^ 2,
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ : ℝ≥0) = (0 : ℝ≥0) := by
        ext
        simp
      rw [hv0, gaussianReal_zero_var]
      change Measure.map (fun _ : Fin T → ℝ => (0 : ℝ)) P = Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
    | insert t s hts ih =>
      have hind_ts : IndepFun (fun z : Fin T → ℝ => c t * z t)
          (∑ j ∈ s, fun z : Fin T → ℝ => c j * z j) P :=
        (hind.indepFun_finsetSum_of_notMem (fun j => by fun_prop) hts).symm
      have hind_ts' : IndepFun (fun z : Fin T → ℝ => c t * z t)
          (fun z : Fin T → ℝ => ∑ j ∈ s, c j * z j) P := by
        convert hind_ts using 1
        ext z; simp
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_ts' (hcoord t) ih
      have hfun : (fun z : Fin T → ℝ => ∑ j ∈ insert t s, c j * z j) =
          (fun z => c t * z t) + (fun z => ∑ j ∈ s, c j * z j) := by
        ext z; simp [sum_insert hts]
      have hmeas_sum : Measurable (fun z : Fin T → ℝ => ∑ j ∈ insert t s, c j * z j) :=
        Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))
      refine ⟨hmeas_sum.aemeasurable, ?_⟩
      rw [hfun, hmap]
      congr 1
      · ring
      · apply Subtype.ext
        change c t ^ 2 + ∑ j ∈ s, c j ^ 2 = ∑ j ∈ insert t s, c j ^ 2
        exact (Finset.sum_insert (f := fun j => c j ^ 2) hts).symm
  exact hsum_law univ

/-- Centered squared linear combination `(∑ c_t z_t)^2 - ∑ c_t^2` is sub-exponential with
uniform proxy `(2 * R, 4 * R)` whenever `∑ c_t^2 ≤ R` (`0 < R`). -/
theorem gaussian_sq_linear_combination_hasSubexponentialMGF {T : ℕ} (c : Fin T → ℝ)
    {R : ℝ} (hR : 0 < R) (hc : ∑ t : Fin T, c t ^ 2 ≤ R) :
    HasSubexponentialMGF
      (fun z : Fin T → ℝ => (∑ t : Fin T, c t * z t) ^ 2 - ∑ t : Fin T, c t ^ 2)
      (2 * R) (4 * R) (Measure.pi (fun _ : Fin T => gaussianReal 0 1)) := by
  set P := Measure.pi (fun _ : Fin T => gaussianReal 0 1)
  set v : ℝ≥0 := ⟨∑ t : Fin T, c t ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩
  have hlaw := gaussian_linear_combination_hasLaw c
  have hv_coe : (v : ℝ) = ∑ t : Fin T, c t ^ 2 := rfl
  rcases eq_or_ne v 0 with hv0 | hv0
  · have hv0_real : (v : ℝ) = 0 := by exact_mod_cast hv0
    have hmap0 : P.map (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) = Measure.dirac 0 := by
      have hmp := hlaw.map_eq
      change Measure.map (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) P = gaussianReal 0 v at hmp
      rw [hmp, hv0, gaussianReal_zero_var]
    have hae0 : (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) =ᵐ[P] (fun _ => (0 : ℝ)) := by
      refine ae_iff.mpr ?_
      have hset : {z : Fin T → ℝ | ∑ t : Fin T, c t * z t ≠ 0} =
          (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) ⁻¹' ({0}ᶜ) := rfl
      have hmeas_sum : Measurable (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) :=
        Finset.measurable_sum _ (fun t _ => measurable_const.mul (measurable_pi_apply t))
      rw [hset, ← Measure.map_apply hmeas_sum (measurableSet_singleton (0 : ℝ)).compl, hmap0]
      simp
    have hae_sq : (fun z : Fin T → ℝ => (∑ t : Fin T, c t * z t) ^ 2 - (v : ℝ)) =ᵐ[P]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hae0] with z hz
      simp [hz, hv0_real]
    exact (HasSubexponentialMGF.zero P (by positivity) (by positivity)).congr hae_sq.symm
  · have hvpos : 0 < v := pos_iff_ne_zero.mpr hv0
    have hsq : HasSubexponentialMGF (fun x : ℝ => x ^ 2 - (v : ℝ)) (2 * v) (4 * v)
        (P.map (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t)) := by
      have hmp := hlaw.map_eq
      change Measure.map (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) P = gaussianReal 0 v at hmp
      rw [hmp]
      exact gaussianReal_sq_centered_hasSubexponentialMGF v hvpos
    have hmeas_sum : Measurable (fun z : Fin T → ℝ => ∑ t : Fin T, c t * z t) :=
      Finset.measurable_sum _ (fun t _ => measurable_const.mul (measurable_pi_apply t))
    have hcomp := HasSubexponentialMGF.of_map hmeas_sum.aemeasurable hsq
    exact hcomp.mono (by rw [hv_coe]; linarith) (by rw [hv_coe]; linarith)

/-- **Centered bilinear Gaussian cross-product is sub-exponential** via polarization + Cauchy–Schwarz.
If `∑ u_t^2 ≤ R` and `∑ v_t^2 ≤ R` (`0 < R`), then
`(∑ u_t z_t) * (∑ v_t z_t) - ∑ u_t v_t` has `HasSubexponentialMGF` with `(4 * R, 8 * R)`. -/
theorem gaussian_bilinear_cross_product_hasSubexponentialMGF {T : ℕ} (u v : Fin T → ℝ)
    {R : ℝ} (hR : 0 < R) (hu : ∑ t : Fin T, u t ^ 2 ≤ R) (hv : ∑ t : Fin T, v t ^ 2 ≤ R) :
    HasSubexponentialMGF
      (fun z : Fin T → ℝ => (∑ t : Fin T, u t * z t) * (∑ t : Fin T, v t * z t) - ∑ t : Fin T, u t * v t)
      (4 * R) (8 * R) (Measure.pi (fun _ : Fin T => gaussianReal 0 1)) := by
  have hadd_norm : ∑ t : Fin T, (u t + v t) ^ 2 ≤ 4 * R := by
    calc ∑ t : Fin T, (u t + v t) ^ 2
        ≤ ∑ t : Fin T, (2 * u t ^ 2 + 2 * v t ^ 2) :=
          sum_le_sum (fun t _ => by nlinarith [sq_nonneg (u t - v t)])
      _ = 2 * (∑ t : Fin T, u t ^ 2) + 2 * (∑ t : Fin T, v t ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * R := by linarith
  have hsub_norm : ∑ t : Fin T, (u t - v t) ^ 2 ≤ 4 * R := by
    calc ∑ t : Fin T, (u t - v t) ^ 2
        ≤ ∑ t : Fin T, (2 * u t ^ 2 + 2 * v t ^ 2) :=
          sum_le_sum (fun t _ => by nlinarith [sq_nonneg (u t + v t)])
      _ = 2 * (∑ t : Fin T, u t ^ 2) + 2 * (∑ t : Fin T, v t ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * R := by linarith
  have hP1 := gaussian_sq_linear_combination_hasSubexponentialMGF (fun t => u t + v t)
    (by positivity : 0 < 4 * R) hadd_norm
  have hP2 := gaussian_sq_linear_combination_hasSubexponentialMGF (fun t => u t - v t)
    (by positivity : 0 < 4 * R) hsub_norm
  have hP1s := hP1.const_mul (c := (1 / 4 : ℝ)) (by norm_num)
  have hP2s := (hP2.const_mul (c := (1 / 4 : ℝ)) (by norm_num)).neg
  have hcomb := hP1s.add hP2s
  have hpol : (fun z : Fin T → ℝ =>
      (1 / 4 : ℝ) * ((∑ t : Fin T, (u t + v t) * z t) ^ 2 - ∑ t : Fin T, (u t + v t) ^ 2) +
      (-(fun z : Fin T → ℝ =>
        (1 / 4 : ℝ) * ((∑ t : Fin T, (u t - v t) * z t) ^ 2 - ∑ t : Fin T, (u t - v t) ^ 2))) z) =
      fun z : Fin T → ℝ =>
        (∑ t : Fin T, u t * z t) * (∑ t : Fin T, v t * z t) - ∑ t : Fin T, u t * v t := by
    ext z
    have e1 : ∑ t : Fin T, (u t + v t) * z t =
        (∑ t : Fin T, u t * z t) + (∑ t : Fin T, v t * z t) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun t _ => by ring)
    have e2 : ∑ t : Fin T, (u t - v t) * z t =
        (∑ t : Fin T, u t * z t) - (∑ t : Fin T, v t * z t) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl (fun t _ => by ring)
    have e3 : ∑ t : Fin T, (u t + v t) ^ 2 - ∑ t : Fin T, (u t - v t) ^ 2 =
        4 * ∑ t : Fin T, u t * v t := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl (fun t _ => by ring)
    simp only [Pi.neg_apply]
    rw [e1, e2]
    linarith [e3]
  rw [hpol] at hcomb
  have hν_eq : Real.sqrt (2 * ((|(1 / 4 : ℝ)| * (2 * (4 * R))) ^ 2 +
      (|(1 / 4 : ℝ)| * (2 * (4 * R))) ^ 2)) = 4 * R := by
    have hnorm : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
    rw [hnorm]
    have hsq : 2 * (((1 / 4 : ℝ) * (2 * (4 * R))) ^ 2 + ((1 / 4 : ℝ) * (2 * (4 * R))) ^ 2) =
        (4 * R) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hα_eq : 2 * max (|(1 / 4 : ℝ)| * (4 * (4 * R))) (|(1 / 4 : ℝ)| * (4 * (4 * R))) = 8 * R := by
    have hnorm : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
    rw [hnorm, max_self]
    ring
  rwa [hν_eq, hα_eq] at hcomb

/-- **Balanced-norm centered bilinear Gaussian cross-product:**
If `∑ u_t^2 ≤ R_u` and `∑ v_t^2 ≤ R_v` with `0 < R_u`, `0 < R_v`, then
`(∑ u_t z_t) * (∑ v_t z_t) - ∑ u_t v_t` has `HasSubexponentialMGF` with `(4 * √(R_u * R_v), 8 * √(R_u * R_v))`. -/
theorem gaussian_bilinear_cross_product_balanced_hasSubexponentialMGF
    {T : ℕ} (u v : Fin T → ℝ) {Ru Rv : ℝ} (hRu : 0 < Ru) (hRv : 0 < Rv)
    (hu : ∑ t : Fin T, u t ^ 2 ≤ Ru) (hv : ∑ t : Fin T, v t ^ 2 ≤ Rv) :
    HasSubexponentialMGF
      (fun z : Fin T → ℝ => (∑ t : Fin T, u t * z t) * (∑ t : Fin T, v t * z t) - ∑ t : Fin T, u t * v t)
      (4 * Real.sqrt (Ru * Rv)) (8 * Real.sqrt (Ru * Rv))
      (Measure.pi (fun _ : Fin T => gaussianReal 0 1)) := by
  set s := Real.sqrt (Real.sqrt (Rv / Ru))
  have hs : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hRv hRu))
  have hs2 : s ^ 2 = Real.sqrt (Rv / Ru) := Real.sq_sqrt (Real.sqrt_nonneg _)
  set u' : Fin T → ℝ := fun t => s * u t
  set v' : Fin T → ℝ := fun t => s⁻¹ * v t
  have hR : 0 < Real.sqrt (Ru * Rv) := Real.sqrt_pos.mpr (mul_pos hRu hRv)
  have hu' : ∑ t : Fin T, u' t ^ 2 ≤ Real.sqrt (Ru * Rv) := by
    calc ∑ t : Fin T, (s * u t) ^ 2 = s ^ 2 * ∑ t : Fin T, u t ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
      _ ≤ s ^ 2 * Ru := mul_le_mul_of_nonneg_left hu (sq_nonneg s)
      _ = Real.sqrt (Ru * Rv) := by
          rw [hs2, Real.sqrt_div hRv.le]
          have hRu_sq : Ru = Real.sqrt Ru * Real.sqrt Ru := (Real.mul_self_sqrt hRu.le).symm
          rw [Real.sqrt_mul hRu.le]
          conv_lhs => rhs; rw [hRu_sq]
          have hne : Real.sqrt Ru ≠ 0 := (Real.sqrt_pos.mpr hRu).ne'
          field_simp
  have hv' : ∑ t : Fin T, v' t ^ 2 ≤ Real.sqrt (Ru * Rv) := by
    calc ∑ t : Fin T, (s⁻¹ * v t) ^ 2 = (s ^ 2)⁻¹ * ∑ t : Fin T, v t ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
      _ ≤ (s ^ 2)⁻¹ * Rv := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = Real.sqrt (Ru * Rv) := by
          rw [hs2, Real.sqrt_div hRv.le, inv_div, Real.sqrt_mul hRu.le]
          have hRv_sq : Rv = Real.sqrt Rv * Real.sqrt Rv := (Real.mul_self_sqrt hRv.le).symm
          conv_lhs => rhs; rw [hRv_sq]
          have hne : Real.sqrt Rv ≠ 0 := (Real.sqrt_pos.mpr hRv).ne'
          field_simp
  have hbase := gaussian_bilinear_cross_product_hasSubexponentialMGF u' v' hR hu' hv'
  have heq : (fun z : Fin T → ℝ =>
      (∑ t : Fin T, u' t * z t) * (∑ t : Fin T, v' t * z t) - ∑ t : Fin T, u' t * v' t) =
      (fun z : Fin T → ℝ =>
        (∑ t : Fin T, u t * z t) * (∑ t : Fin T, v t * z t) - ∑ t : Fin T, u t * v t) := by
    ext z
    have e1 : ∑ t : Fin T, u' t * z t = s * ∑ t : Fin T, u t * z t := by
      dsimp [u']; rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
    have e2 : ∑ t : Fin T, v' t * z t = s⁻¹ * ∑ t : Fin T, v t * z t := by
      dsimp [v']; rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
    have e3 : ∑ t : Fin T, u' t * v' t = ∑ t : Fin T, u t * v t := by
      refine sum_congr rfl (fun t _ => ?_)
      dsimp [u', v']
      field_simp [hs.ne']
    rw [e1, e2, e3]
    field_simp [hs.ne']
  rwa [heq] at hbase

/-- **Blocked / Lagged Gaussian Linear-Filter Autocovariance Union Bound on `Measure.pi`.** -/
theorem blocked_gaussian_autocovariance_union_tail
    {M T : ℕ} (hM : 0 < M) (L t₀ : ℕ) (htL : t₀ + L < T)
    (ψ : ℕ → Fin T → ℝ) {R : ℝ} (hR : 0 < R)
    (hψ : ∀ h ≤ L, ∑ j : Fin T, ψ (t₀ + h) j ^ 2 ≤ R) {ε : ℝ} (hε : 0 ≤ ε) :
    let P : Measure (Fin M → Fin T → ℝ) :=
      Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin T => gaussianReal 0 1))
    let gammahat : ℕ → (Fin M → Fin T → ℝ) → ℝ := fun h ω =>
      (∑ m : Fin M, (∑ j : Fin T, ψ t₀ j * ω m j) *
        (∑ j : Fin T, ψ (t₀ + h) j * ω m j)) / M
    let gamma : ℕ → ℝ := fun h => ∑ j : Fin T, ψ t₀ j * ψ (t₀ + h) j
    P.real {ω | ∃ h ≤ L, ε ≤ |gammahat h ω - gamma h|} ≤
      2 * (L + 1) * Real.exp (-(M : ℝ) * min (ε ^ 2 / (32 * R ^ 2)) (ε / (16 * R))) := by
  dsimp only
  set P₀ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T => gaussianReal 0 1)
  set P : Measure (Fin M → Fin T → ℝ) := Measure.pi (fun _ : Fin M => P₀)
  set gammahat : ℕ → (Fin M → Fin T → ℝ) → ℝ := fun h ω =>
    (∑ m : Fin M, (∑ j : Fin T, ψ t₀ j * ω m j) *
      (∑ j : Fin T, ψ (t₀ + h) j * ω m j)) / M
  set gamma : ℕ → ℝ := fun h => ∑ j : Fin T, ψ t₀ j * ψ (t₀ + h) j
  have _htL := htL
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hψ0 : ∑ j : Fin T, ψ t₀ j ^ 2 ≤ R := by simpa using hψ 0 (Nat.zero_le L)
  have hlag : ∀ h ≤ L,
      P.real {ω | ε ≤ |gammahat h ω - gamma h|} ≤
        2 * Real.exp (-(M : ℝ) * min (ε ^ 2 / (32 * R ^ 2)) (ε / (16 * R))) := by
    intro h hh
    set X : Fin M → (Fin M → Fin T → ℝ) → ℝ := fun m ω =>
      (∑ j : Fin T, ψ t₀ j * ω m j) * (∑ j : Fin T, ψ (t₀ + h) j * ω m j) - gamma h
    have hind : iIndepFun X P :=
      iIndepFun_pi (X := fun _ (z : Fin T → ℝ) =>
        (∑ j : Fin T, ψ t₀ j * z j) * (∑ j : Fin T, ψ (t₀ + h) j * z j) - gamma h)
        (fun _ => by fun_prop)
    have hsub : ∀ m, HasSubexponentialMGF (X m) (4 * R) (8 * R) P := by
      intro m
      have hmp := measurePreserving_eval (fun _ : Fin M => P₀) m
      have hbase := gaussian_bilinear_cross_product_hasSubexponentialMGF
        (ψ t₀) (ψ (t₀ + h)) hR hψ0 (hψ h hh)
      have hcomp : X m = (fun z : Fin T → ℝ =>
          (∑ j : Fin T, ψ t₀ j * z j) * (∑ j : Fin T, ψ (t₀ + h) j * z j) - gamma h) ∘
          Function.eval m := rfl
      rw [hcomp]
      refine HasSubexponentialMGF.of_map (measurable_pi_apply m).aemeasurable ?_
      rwa [hmp.map_eq]
    have htail := subexp_iIndepFun_mean_abs_tail P hM X (4 * R) (8 * R)
      (by positivity) (by positivity) hind hsub hε
    have heq_set : {ω : Fin M → Fin T → ℝ | ε ≤ |gammahat h ω - gamma h|} =
        {ω : Fin M → Fin T → ℝ | ε ≤ |(∑ m : Fin M, X m ω) / M|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, gammahat, gamma, X, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [sub_div, mul_div_cancel_left₀ _ hMpos.ne']
    have h1 : 2 * (4 * R) ^ 2 = 32 * R ^ 2 := by ring
    have h2 : 2 * (8 * R) = 16 * R := by ring
    rw [heq_set]
    refine htail.trans_eq ?_
    rw [h1, h2]
  have hunion : {ω : Fin M → Fin T → ℝ | ∃ h ≤ L, ε ≤ |gammahat h ω - gamma h|} =
      ⋃ h ∈ range (L + 1), {ω : Fin M → Fin T → ℝ | ε ≤ |gammahat h ω - gamma h|} := by
    ext ω
    simp
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ h ∈ range (L + 1), P.real {ω | ε ≤ |gammahat h ω - gamma h|}
      ≤ ∑ _h ∈ range (L + 1),
          2 * Real.exp (-(M : ℝ) * min (ε ^ 2 / (32 * R ^ 2)) (ε / (16 * R))) :=
        sum_le_sum (fun h hh => hlag h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)))
    _ = 2 * (L + 1) * Real.exp (-(M : ℝ) * min (ε ^ 2 / (32 * R ^ 2)) (ε / (16 * R))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Unconditional Expected L¹ Max-Lag Autocovariance Concentration (Part 1(c) + Part 2).** -/
theorem blocked_gaussian_autocovariance_expected_max_l1
    {M T : ℕ} (hM : 0 < M) (L t₀ : ℕ) (htL : t₀ + L < T)
    (ψ : ℕ → Fin T → ℝ) {R : ℝ} (hR : 0 < R)
    (hψ : ∀ h ≤ L, ∑ j : Fin T, ψ (t₀ + h) j ^ 2 ≤ R) :
    let P : Measure (Fin M → Fin T → ℝ) :=
      Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin T => gaussianReal 0 1))
    let gammahat : ℕ → (Fin M → Fin T → ℝ) → ℝ := fun h ω =>
      (∑ m : Fin M, (∑ j : Fin T, ψ t₀ j * ω m j) *
        (∑ j : Fin T, ψ (t₀ + h) j * ω m j)) / M
    let gamma : ℕ → ℝ := fun h => ∑ j : Fin T, ψ t₀ j * ψ (t₀ + h) j
    let Y : (Fin M → Fin T → ℝ) → ℝ := fun ω =>
      (range (L + 1)).sup' nonempty_range_add_one (fun h => |gammahat h ω - gamma h|)
    Integrable Y P ∧
      ∫ ω, Y ω ∂P ≤
        Real.sqrt (32 * R ^ 2 / M * Real.log (2 * (L + 1))) +
          16 * R / M * Real.log (2 * (L + 1)) +
          (Real.sqrt (π * (32 * R ^ 2 / M)) / 2 + 16 * R / M) := by
  dsimp only
  set P : Measure (Fin M → Fin T → ℝ) :=
    Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin T => gaussianReal 0 1))
  set gammahat : ℕ → (Fin M → Fin T → ℝ) → ℝ := fun h ω =>
    (∑ m : Fin M, (∑ j : Fin T, ψ t₀ j * ω m j) *
      (∑ j : Fin T, ψ (t₀ + h) j * ω m j)) / M
  set gamma : ℕ → ℝ := fun h => ∑ j : Fin T, ψ t₀ j * ψ (t₀ + h) j
  set Y : (Fin M → Fin T → ℝ) → ℝ := fun ω =>
    (range (L + 1)).sup' nonempty_range_add_one (fun h => |gammahat h ω - gamma h|)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hY_nn : (0 : (Fin M → Fin T → ℝ) → ℝ) ≤ᵐ[P] Y := ae_of_all _ (fun ω =>
    le_trans (abs_nonneg (gammahat 0 ω - gamma 0))
      (le_sup' (fun h => |gammahat h ω - gamma h|) (Finset.mem_range.mpr (Nat.zero_lt_succ L))))
  have hY_meas : Measurable Y := by
    refine Finset.measurable_range_sup'' (fun h _ => ?_)
    dsimp [gammahat, gamma]
    fun_prop
  have htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Y ω} ≤
        2 * (L + 1) * Real.exp (-min (t ^ 2 / (32 * R ^ 2 / M)) (t / (16 * R / M))) := by
    intro t ht
    have h1 := blocked_gaussian_autocovariance_union_tail hM L t₀ htL ψ hR hψ ht
    have hset : {ω : Fin M → Fin T → ℝ | t ≤ Y ω} =
        {ω : Fin M → Fin T → ℝ | ∃ h ≤ L, t ≤ |gammahat h ω - gamma h|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Y, le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
    have hexp : -(M : ℝ) * min (t ^ 2 / (32 * R ^ 2)) (t / (16 * R)) =
        -min (t ^ 2 / (32 * R ^ 2 / M)) (t / (16 * R / M)) := by
      rw [neg_mul, neg_inj, mul_min_of_nonneg _ _ hMpos.le]
      congr 1 <;> field_simp
    rw [hset]
    simpa only [hexp] using h1
  have hC1 : (1 : ℝ) ≤ 2 * ((L : ℝ) + 1) := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  exact mixed_tail_union_expectation_le P hY_nn hY_meas.aemeasurable hC1
    (by positivity) (by positivity) htail

/-- **Toeplitz empirical autocovariance matrix concentration (`Fin (L + 1) × Fin (L + 1)`):**
With `T̂(ω)_{i, j} := γ̂_{|i - j|}(ω)` and `T_{i, j} := γ_{|i - j|}`, every matrix entry satisfies
`|T̂(ω)_{i, j} - T_{i, j}| ≤ ε` and every row sum satisfies `∑ j, |T̂(ω)_{i, j} - T_{i, j}| ≤ (L + 1) * ε`
outside probability `≤ 2 * (L + 1) * exp(-M * min(ε^2 / (32 * R^2), ε / (16 * R)))`. -/
theorem toeplitz_autocovariance_max_entry_tail
    {M T : ℕ} (hM : 0 < M) (L t₀ : ℕ) (htL : t₀ + L < T)
    (ψ : ℕ → Fin T → ℝ) {R : ℝ} (hR : 0 < R)
    (hψ : ∀ h ≤ L, ∑ j : Fin T, ψ (t₀ + h) j ^ 2 ≤ R) {ε : ℝ} (hε : 0 ≤ ε) :
    let P : Measure (Fin M → Fin T → ℝ) :=
      Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin T => gaussianReal 0 1))
    let gammahat : ℕ → (Fin M → Fin T → ℝ) → ℝ := fun h ω =>
      (∑ m : Fin M, (∑ k : Fin T, ψ t₀ k * ω m k) *
        (∑ k : Fin T, ψ (t₀ + h) k * ω m k)) / M
    let gamma : ℕ → ℝ := fun h => ∑ k : Fin T, ψ t₀ k * ψ (t₀ + h) k
    let That : (Fin M → Fin T → ℝ) → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := fun ω i j =>
      gammahat (Int.natAbs ((i : ℤ) - (j : ℤ))) ω
    let Tmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := fun i j =>
      gamma (Int.natAbs ((i : ℤ) - (j : ℤ)))
    P.real {ω | ¬ ((∀ i j : Fin (L + 1), |That ω i j - Tmat i j| ≤ ε) ∧
        (∀ i : Fin (L + 1), ∑ j : Fin (L + 1), |That ω i j - Tmat i j| ≤ (L + 1 : ℝ) * ε))} ≤
      2 * (L + 1) * Real.exp (-(M : ℝ) * min (ε ^ 2 / (32 * R ^ 2)) (ε / (16 * R))) := by
  dsimp only
  set P : Measure (Fin M → Fin T → ℝ) :=
    Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin T => gaussianReal 0 1))
  set gammahat : ℕ → (Fin M → Fin T → ℝ) → ℝ := fun h ω =>
    (∑ m : Fin M, (∑ k : Fin T, ψ t₀ k * ω m k) *
      (∑ k : Fin T, ψ (t₀ + h) k * ω m k)) / M
  set gamma : ℕ → ℝ := fun h => ∑ k : Fin T, ψ t₀ k * ψ (t₀ + h) k
  set That : (Fin M → Fin T → ℝ) → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := fun ω i j =>
    gammahat (Int.natAbs ((i : ℤ) - (j : ℤ))) ω
  set Tmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := fun i j =>
    gamma (Int.natAbs ((i : ℤ) - (j : ℤ)))
  have hbase := blocked_gaussian_autocovariance_union_tail hM L t₀ htL ψ hR hψ hε
  refine le_trans (measureReal_mono ?_) hbase
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hgood
  push Not at hgood
  apply hω
  have hlag : ∀ i j : Fin (L + 1), Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ L := by
    intro i j
    have hi : (i : ℕ) ≤ L := Nat.lt_succ_iff.mp i.isLt
    have hj : (j : ℕ) ≤ L := Nat.lt_succ_iff.mp j.isLt
    omega
  have hentry : ∀ i j : Fin (L + 1), |That ω i j - Tmat i j| ≤ ε := by
    intro i j
    exact (hgood (Int.natAbs ((i : ℤ) - (j : ℤ))) (hlag i j)).le
  refine ⟨hentry, fun i => ?_⟩
  calc ∑ j : Fin (L + 1), |That ω i j - Tmat i j|
      ≤ ∑ _j : Fin (L + 1), ε := sum_le_sum (fun j _ => hentry i j)
    _ = (L + 1 : ℝ) * ε := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end SubexponentialConcentration

/-! ## Part 3: End-to-End Unconditional Expected L¹ Minimax Upper & Lower Bounds -/

section FixedKPronyL1

/-- Compact exhaustion box in `PronyParam K` of ordered nodes with `≥ 1/(n+1)` separation
and nonzero weights bounded away from `0` and `∞`. -/
def pronyCompactBox (K n : ℕ) : Set (CurrentMM.PronyParam K) :=
  {x | (∀ i j : Fin K, i < j → (1 : ℝ) / (n + 1) ≤ x.1 j - x.1 i) ∧
       (∀ i : Fin K, |x.1 i| ≤ (n : ℝ) + 1) ∧
       (∀ i : Fin K, (1 : ℝ) / (n + 1) ≤ |x.2 i| ∧ |x.2 i| ≤ (n : ℝ) + 1)}

theorem isCompact_pronyCompactBox (K n : ℕ) : IsCompact (pronyCompactBox K n) := by
  let R : ℝ := (n : ℝ) + 1
  let B : Set (CurrentMM.PronyParam K) :=
    Set.pi Set.univ (fun _ => Icc (-R) R) ×ˢ Set.pi Set.univ (fun _ => Icc (-R) R)
  have hB : IsCompact B :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hsub : pronyCompactBox K n ⊆ B := by
    intro x hx
    refine ⟨fun i _ => abs_le.mp (hx.2.1 i), fun i _ => abs_le.mp (hx.2.2 i).2⟩
  have hcl : IsClosed (pronyCompactBox K n) := by
    have h1 : IsClosed {x : CurrentMM.PronyParam K |
        ∀ i j : Fin K, i < j → (1 : ℝ) / (n + 1) ≤ x.1 j - x.1 i} := by
      have heq : {x : CurrentMM.PronyParam K |
          ∀ i j : Fin K, i < j → (1 : ℝ) / (n + 1) ≤ x.1 j - x.1 i} =
          ⋂ (i : Fin K) (j : Fin K) (_ : i < j),
            {x : CurrentMM.PronyParam K | (1 : ℝ) / (n + 1) ≤ x.1 j - x.1 i} := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ => ?_)))
      exact isClosed_le continuous_const
        (((continuous_apply j).comp continuous_fst).sub ((continuous_apply i).comp continuous_fst))
    have h2 : IsClosed {x : CurrentMM.PronyParam K | ∀ i : Fin K, |x.1 i| ≤ (n : ℝ) + 1} := by
      have heq : {x : CurrentMM.PronyParam K | ∀ i : Fin K, |x.1 i| ≤ (n : ℝ) + 1} =
          ⋂ i : Fin K, {x : CurrentMM.PronyParam K | |x.1 i| ≤ (n : ℝ) + 1} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter (fun i =>
        isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_fst)) continuous_const)
    have h3 : IsClosed {x : CurrentMM.PronyParam K |
        ∀ i : Fin K, (1 : ℝ) / (n + 1) ≤ |x.2 i| ∧ |x.2 i| ≤ (n : ℝ) + 1} := by
      have heq : {x : CurrentMM.PronyParam K |
          ∀ i : Fin K, (1 : ℝ) / (n + 1) ≤ |x.2 i| ∧ |x.2 i| ≤ (n : ℝ) + 1} =
          ⋂ i : Fin K, ({x : CurrentMM.PronyParam K | (1 : ℝ) / (n + 1) ≤ |x.2 i|} ∩
            {x : CurrentMM.PronyParam K | |x.2 i| ≤ (n : ℝ) + 1}) := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter (fun i => IsClosed.inter ?_ ?_)
      · exact isClosed_le continuous_const
          (continuous_abs.comp ((continuous_apply i).comp continuous_snd))
      · exact isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_snd))
          continuous_const
    exact h1.inter (h2.inter h3)
  exact hB.of_isClosed_subset hcl hsub

theorem pronyCompactBox_ordered_nonzero {K n : ℕ} {x : CurrentMM.PronyParam K}
    (hx : x ∈ pronyCompactBox K n) :
    StrictMono x.1 ∧ ∀ i : Fin K, x.2 i ≠ 0 := by
  refine ⟨fun i j hij => ?_, fun i h0 => ?_⟩
  · have hsep := hx.1 i j hij
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  · have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have := (hx.2.2 i).1
    rw [h0, abs_zero] at this
    linarith

theorem exists_mem_pronyCompactBox {K : ℕ} {x : CurrentMM.PronyParam K}
    (hmono : StrictMono x.1) (hw : ∀ i : Fin K, x.2 i ≠ 0) :
    ∃ n : ℕ, x ∈ pronyCompactBox K n := by
  classical
  let s1 : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1 < p.2)
  -- Construct an explicit uniform upper bound `M ≥ 0` over all pairs and coordinates
  let M_sep : ℝ := ∑ p ∈ s1, (x.1 p.2 - x.1 p.1)⁻¹
  let M_node : ℝ := ∑ i : Fin K, |x.1 i|
  let M_wlo : ℝ := ∑ i : Fin K, |x.2 i|⁻¹
  let M_whi : ℝ := ∑ i : Fin K, |x.2 i|
  let M : ℝ := M_sep + M_node + M_wlo + M_whi
  have hM_sep : 0 ≤ M_sep := Finset.sum_nonneg (fun p hp => by
    have hlt : x.1 p.1 < x.1 p.2 := hmono (Finset.mem_filter.mp hp).2
    exact inv_nonneg.mpr (sub_pos.mpr hlt).le)
  have hM_node : 0 ≤ M_node := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM_wlo : 0 ≤ M_wlo := Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (abs_nonneg _))
  have hM_whi : 0 ≤ M_whi := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge M
  refine ⟨n, fun i j hij => ?_, fun i => ?_, fun i => ⟨?_, ?_⟩⟩
  · have hp : (i, j) ∈ s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hpos : 0 < x.1 j - x.1 i := sub_pos.mpr (hmono hij)
    have hinv_le : (x.1 j - x.1 i)⁻¹ ≤ M_sep :=
      Finset.single_le_sum (fun q hq => inv_nonneg.mpr (sub_pos.mpr (hmono (Finset.mem_filter.mp hq).2)).le) hp
    have hn1 : (x.1 j - x.1 i)⁻¹ ≤ (n : ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have := mul_le_mul_of_nonneg_left hn1 hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  · have hi_le : |x.1 i| ≤ M_node :=
      Finset.single_le_sum (f := fun k : Fin K => |x.1 k|) (fun k _ => abs_nonneg (x.1 k))
        (Finset.mem_univ i)
    linarith
  · have hpos : 0 < |x.2 i| := abs_pos.mpr (hw i)
    have hinv_le : |x.2 i|⁻¹ ≤ M_wlo :=
      Finset.single_le_sum (f := fun k : Fin K => |x.2 k|⁻¹)
        (fun k _ => inv_nonneg.mpr (abs_nonneg (x.2 k))) (Finset.mem_univ i)
    have hn1 : |x.2 i|⁻¹ ≤ (n : ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have := mul_le_mul_of_nonneg_left hn1 hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  · have hi_le : |x.2 i| ≤ M_whi :=
      Finset.single_le_sum (f := fun k : Fin K => |x.2 k|) (fun k _ => abs_nonneg (x.2 k))
        (Finset.mem_univ i)
    linarith

/-- Measurable inverse of `momentMap K` on the compact box `pronyCompactBox K n`. -/
noncomputable def pronyBoxInv (K n : ℕ) (m : Fin (2 * K) → ℝ) : CurrentMM.PronyParam K :=
  letI := Classical.propDecidable
  if h : m ∈ CurrentMM.momentMap K '' pronyCompactBox K n then Classical.choose h else 0

theorem measurable_pronyBoxInv (K n : ℕ) : Measurable (pronyBoxInv K n) := by
  classical
  refine measurable_of_isClosed (fun E hE => ?_)
  set F : Set (Fin (2 * K) → ℝ) := CurrentMM.momentMap K '' pronyCompactBox K n
  have hcont : Continuous (CurrentMM.momentMap K) :=
    (CurrentMM.p1_momentMap_contDiff K).continuous
  have hF_compact : IsCompact F :=
    (isCompact_pronyCompactBox K n).image hcont
  have hF_closed : IsClosed F := hF_compact.isClosed
  have hKE_compact : IsCompact (pronyCompactBox K n ∩ E) :=
    (isCompact_pronyCompactBox K n).inter_right hE
  have hKE_closed : IsClosed (CurrentMM.momentMap K '' (pronyCompactBox K n ∩ E)) :=
    (hKE_compact.image hcont).isClosed
  have hpre : pronyBoxInv K n ⁻¹' E =
      (CurrentMM.momentMap K '' (pronyCompactBox K n ∩ E)) ∪
        (if (0 : CurrentMM.PronyParam K) ∈ E then Fᶜ else ∅) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff]
    constructor
    · intro hm
      by_cases hF : m ∈ F
      · left
        have hch := Classical.choose_spec hF
        have hinv : pronyBoxInv K n m = Classical.choose hF := by
          unfold pronyBoxInv
          exact dite_eq_left hF
        rw [hinv] at hm
        exact ⟨Classical.choose hF, ⟨hch.1, hm⟩, hch.2⟩
      · right
        have hinv : pronyBoxInv K n m = 0 := by
          unfold pronyBoxInv
          exact dite_eq_right hF
        rw [hinv] at hm
        rw [ite_eq_left hm]
        exact hF
    · rintro (⟨x, ⟨hxB, hxE⟩, rfl⟩ | h0)
      · have hmF : CurrentMM.momentMap K x ∈ F := ⟨x, hxB, rfl⟩
        have hinv : pronyBoxInv K n (CurrentMM.momentMap K x) = Classical.choose hmF := by
          unfold pronyBoxInv
          exact dite_eq_left hmF
        have hch := Classical.choose_spec hmF
        have hord1 := pronyCompactBox_ordered_nonzero hch.1
        have hord2 := pronyCompactBox_ordered_nonzero hxB
        have heq : Classical.choose hmF = x :=
          CurrentMM.p1_ordered_representation_unique _ _ hord1.1 hord2.1 hord1.2 hord2.2 hch.2
        rw [hinv, heq]
        exact hxE
      · by_cases h0E : (0 : CurrentMM.PronyParam K) ∈ E
        · rw [ite_eq_left h0E] at h0
          have hinv : pronyBoxInv K n m = 0 := by
            unfold pronyBoxInv
            exact dite_eq_right h0
          rw [hinv]
          exact h0E
        · rw [ite_eq_right h0E] at h0
          exact False.elim h0
  rw [hpre]
  refine hKE_closed.measurableSet.union ?_
  split_ifs
  · exact hF_closed.measurableSet.compl
  · exact MeasurableSet.empty

/-- Globally measurable inverse of `momentMap K` over all strictly-ordered nonzero-weight
`K`-atom representations. -/
noncomputable def pronyInvert (K : ℕ) (m : Fin (2 * K) → ℝ) : CurrentMM.PronyParam K :=
  letI := Classical.propDecidable
  if h : ∃ n : ℕ, m ∈ CurrentMM.momentMap K '' pronyCompactBox K n then
    pronyBoxInv K (Nat.find h) m
  else 0

theorem measurable_pronyInvert (K : ℕ) : Measurable (pronyInvert K) := by
  classical
  refine measurable_of_isClosed (fun E hE => ?_)
  set F : ℕ → Set (Fin (2 * K) → ℝ) := fun n => CurrentMM.momentMap K '' pronyCompactBox K n
  have hcont : Continuous (CurrentMM.momentMap K) :=
    (CurrentMM.p1_momentMap_contDiff K).continuous
  have hF_meas : ∀ n : ℕ, MeasurableSet (F n) := fun n =>
    ((isCompact_pronyCompactBox K n).image hcont).isClosed.measurableSet
  set A : ℕ → Set (Fin (2 * K) → ℝ) := fun n => F n \ ⋃ k ∈ range n, F k
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
    (hF_meas n).diff (MeasurableSet.biUnion (Finset.countable_toSet _) (fun k _ => hF_meas k))
  have hpre : pronyInvert K ⁻¹' E =
      (⋃ n : ℕ, A n ∩ (pronyBoxInv K n ⁻¹' E)) ∪
        (if (0 : CurrentMM.PronyParam K) ∈ E then (⋃ n : ℕ, F n)ᶜ else ∅) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hm
      by_cases hex : ∃ n : ℕ, m ∈ F n
      · left
        set n := Nat.find hex
        have hnF : m ∈ F n := Nat.find_spec hex
        have hmin : ∀ k < n, m ∉ F k := fun k hk => Nat.find_min hex hk
        have hmA : m ∈ A n := by
          refine ⟨hnF, ?_⟩
          simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
          exact fun k hk => hmin k hk
        have hinv : pronyInvert K m = pronyBoxInv K n m := by
          unfold pronyInvert
          exact dite_eq_left hex
        rw [hinv] at hm
        exact ⟨n, hmA, hm⟩
      · right
        have hinv : pronyInvert K m = 0 := by
          unfold pronyInvert
          exact dite_eq_right hex
        rw [hinv] at hm
        rw [ite_eq_left hm]
        simpa [Set.mem_iUnion] using hex
    · rintro (⟨n, ⟨hnF, hmin⟩, hmE⟩ | h0)
      · have hex : ∃ k : ℕ, m ∈ F k := ⟨n, hnF⟩
        have hfind : Nat.find hex = n := by
          refine le_antisymm (Nat.find_min' hex hnF) ?_
          by_contra hlt
          push Not at hlt
          have hmem : m ∈ ⋃ k ∈ range n, F k :=
            Set.mem_biUnion (Finset.mem_range.mpr hlt) (Nat.find_spec hex)
          exact hmin hmem
        have hinv : pronyInvert K m = pronyBoxInv K n m := by
          unfold pronyInvert
          rw [dite_eq_left hex, hfind]
        rw [hinv]
        exact hmE
      · by_cases h0E : (0 : CurrentMM.PronyParam K) ∈ E
        · rw [ite_eq_left h0E] at h0
          have hex : ¬ ∃ n : ℕ, m ∈ F n := by simpa [Set.mem_iUnion] using h0
          have hinv : pronyInvert K m = 0 := by
            unfold pronyInvert
            exact dite_eq_right hex
          rw [hinv]
          exact h0E
        · rw [ite_eq_right h0E] at h0
          exact False.elim h0
  rw [hpre]
  refine (MeasurableSet.iUnion (fun n => (hA_meas n).inter ((measurable_pronyBoxInv K n) hE.measurableSet))).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hF_meas).compl
  · exact MeasurableSet.empty

theorem pronyInvert_spec {K : ℕ} {x : CurrentMM.PronyParam K}
    (hmono : StrictMono x.1) (hw : ∀ i : Fin K, x.2 i ≠ 0) :
    pronyInvert K (CurrentMM.momentMap K x) = x := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_mem_pronyCompactBox hmono hw
  have hex : ∃ n : ℕ, CurrentMM.momentMap K x ∈ CurrentMM.momentMap K '' pronyCompactBox K n :=
    ⟨n₀, x, hn₀, rfl⟩
  have hinv : pronyInvert K (CurrentMM.momentMap K x) =
      pronyBoxInv K (Nat.find hex) (CurrentMM.momentMap K x) := by
    unfold pronyInvert
    exact dite_eq_left hex
  have hmF : CurrentMM.momentMap K x ∈ CurrentMM.momentMap K '' pronyCompactBox K (Nat.find hex) :=
    Nat.find_spec hex
  have hbox : pronyBoxInv K (Nat.find hex) (CurrentMM.momentMap K x) = Classical.choose hmF := by
    unfold pronyBoxInv
    exact dite_eq_left hmF
  have hch := Classical.choose_spec hmF
  have hord := pronyCompactBox_ordered_nonzero hch.1
  rw [hinv, hbox]
  exact CurrentMM.p1_ordered_representation_unique _ _ hord.1 hmono hord.2 hw hch.2

theorem measurable_deconv (a κ : ℝ) (t : ℕ) :
    Measurable (fun y : ℕ → ℝ => CurrentMM.deconv a κ y t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have heq : (fun y : ℕ → ℝ => CurrentMM.deconv a κ y t) =
        fun y : ℕ → ℝ => (y (t + 1) - a * y t -
          κ * ∑ j ∈ range t, CurrentMM.deconv a κ y j * y (t - j)) / κ ^ 2 := by
      ext y; exact CurrentMM.p1_deconv_eq a κ y t
    rw [heq]
    refine Measurable.div_const ?_ _
    refine ((measurable_pi_apply (t + 1)).sub (measurable_const.mul (measurable_pi_apply t))).sub ?_
    refine measurable_const.mul (Finset.measurable_sum _ (fun j hj => ?_))
    exact (ih j (Finset.mem_range.mp hj)).mul (measurable_pi_apply (t - j))

theorem measurable_pronyMomentEstimate (K : ℕ) (a κ rc Δ : ℝ) :
    Measurable (CurrentMM.pronyMomentEstimate K a κ rc Δ) := by
  refine measurable_pi_iff.mpr (fun m => ?_)
  unfold CurrentMM.pronyMomentEstimate
  refine measurable_const.mul (Finset.measurable_sum _ (fun j _ => ?_))
  exact measurable_const.mul (measurable_deconv a κ j)

/-- **Bona fide measurable clamped Prony estimator** for cohort weight `i`, taking only
`(K, a, κ, rc, Δ, lo, hi, i)` and the observed tap sequence `y : ℕ → ℝ`. -/
noncomputable def pronyClampedEstimator (K : ℕ) (a κ rc Δ lo hi : ℝ) (i : Fin K)
    (y : ℕ → ℝ) : ℝ :=
  clampVal lo hi ((pronyInvert K (CurrentMM.pronyMomentEstimate K a κ rc Δ y)).2 i)

theorem measurable_pronyClampedEstimator (K : ℕ) (a κ rc Δ lo hi : ℝ) (i : Fin K) :
    Measurable (pronyClampedEstimator K a κ rc Δ lo hi i) := by
  unfold pronyClampedEstimator
  exact (measurable_clampVal lo hi).comp
    ((measurable_pi_apply i).comp (measurable_snd.comp
      ((measurable_pronyInvert K).comp (measurable_pronyMomentEstimate K a κ rc Δ))))

private lemma aemeasurable_observedTaps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (κ : ℝ) (h : ℕ → ℝ) (ξ : Fin N → ℕ → Ω → ℝ)
    (hmeas : ∀ n t, AEMeasurable (ξ n t) P) :
    AEMeasurable (fun ω t => CurrentMM.observedTaps κ h (fun u => (∑ n : Fin N, ξ n u ω) / N) t) P := by
  rw [aemeasurable_pi_iff]
  intro t
  unfold CurrentMM.observedTaps
  split_ifs
  · exact aemeasurable_const
  · refine aemeasurable_const.add (AEMeasurable.div_const ?_ _)
    have hsum_ae : AEMeasurable (∑ n : Fin N, ξ n t) P :=
      Finset.aemeasurable_sum univ (fun n _ => hmeas n t)
    convert hsum_ae using 1
    ext ω
    simp [Finset.sum_apply]

/-- **Part 3(a) — Explicit-condition Fixed-`K` Prony Unconditional Expected L¹ Risk (`ψ_{fixed-K}`).**
Combines `CurrentMM.p1_thm_prony_upper_bound` with Part 1(a) (`clamped_l1_risk_ae`) at `β = 1 / N`. -/
theorem fixedK_prony_expected_l1_risk_explicit
    {K : ℕ} (hK : 1 ≤ K) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin K → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax lo hi : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax)
    (hlo : lo ≤ ωmin) (hhi : ωmax ≤ hi) (rc : ℝ) (hrc : |rc| < 1) :
    ∃ c₀ > 0, ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - |rc| →
      ∀ s ∈ S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc ωmin ωmax) →
      ∀ h : ℕ → ℝ, h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∑ i, ω i * (rc + Δ * s i) ^ j) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ} (_hN : 2 ≤ N) (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        1 ≤ (v : ℝ) * N →
        Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹ ≤
          c₀ / Real.sqrt (Real.log (4 * K * N)) →
        ∀ i : Fin K,
          let Ghat : Ω → ℝ := fun ω' =>
            pronyClampedEstimator K a κ rc Δ lo hi i
              (CurrentMM.observedTaps κ h (fun t => (∑ n, ξ n t ω') / N))
          Integrable (fun ω' => |Ghat ω' - ω i|) P ∧
            ∫ ω', |Ghat ω' - ω i| ∂P ≤
              C * Real.sqrt (Real.log (4 * K * N)) *
                (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
  obtain ⟨c₀, hc₀, Cst, hCst, hprony⟩ :=
    CurrentMM.p1_thm_prony_upper_bound hK a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax hωmin hωle rc hrc
  refine ⟨c₀, hc₀, Cst + (hi - lo), by linarith, ?_⟩
  intro Δ hΔ0 hΔ1 s hs ω hω h h0 hrec Ω _ P _ N hN2 ξ v hv hind hsub hvN hsmall i
  have hNpos : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  set β : ℝ := 1 / (N : ℝ)
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by
    dsimp [β]
    rw [div_lt_one (by positivity : (0 : ℝ) < N)]
    linarith
  have hlog_eq : 4 * (K : ℝ) / β = 4 * K * N := by
    dsimp [β]; field_simp
  have hsmall' : Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹ ≤
      c₀ / Real.sqrt (Real.log (4 * K / β)) := by
    rwa [hlog_eq]
  have hprob := hprony Δ hΔ0 hΔ1 s hs ω hω h h0 hrec P hNpos ξ v hv hind hsub β hβ0 hβ1 hsmall'
  set ybar : Ω → ℕ → ℝ := fun ω' =>
    CurrentMM.observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)
  set ghat : Ω → ℝ := fun ω' =>
    (pronyInvert K (CurrentMM.pronyMomentEstimate K a κ rc Δ (ybar ω'))).2 i
  have hybar_ae : AEMeasurable ybar P :=
    aemeasurable_observedTaps P κ h ξ (fun n t => (hsub n t).aemeasurable)
  have hghat_ae : AEStronglyMeasurable ghat P :=
    (((measurable_pi_apply i).comp (measurable_snd.comp
      ((measurable_pronyInvert K).comp (measurable_pronyMomentEstimate K a κ rc Δ)))).comp_aemeasurable
      hybar_ae).aestronglyMeasurable
  set ε : ℝ := Cst * Real.sqrt (Real.log (4 * K * N)) *
    (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹)
  have hε0 : 0 ≤ ε := by positivity
  have htail : P.real {ω' | ¬ |ghat ω' - ω i| ≤ ε} ≤ β := by
    refine le_trans (measureReal_mono ?_) hprob
    intro ω' hω'
    simp only [Set.mem_ofPred_eq] at hω' ⊢
    intro ⟨⟨x, hxm, hxw, hxf⟩, huniq⟩
    apply hω'
    have hinv : pronyInvert K (CurrentMM.pronyMomentEstimate K a κ rc Δ (ybar ω')) = x := by
      rw [← hxf]
      exact pronyInvert_spec hxm hxw
    have hghat_eq : ghat ω' = x.2 i := by
      dsimp [ghat]; rw [hinv]
    rw [hghat_eq]
    dsimp only [ε]
    rw [← hlog_eq]
    exact huniq x hxm hxw hxf i
  have hω_mem : ω i ∈ Icc lo hi := ⟨hlo.trans (hω i).1, (hω i).2.trans hhi⟩
  obtain ⟨hInt, hrisk⟩ := clamped_l1_risk_ae P hghat_ae hω_mem hε0 hβ0.le htail
  have hclamp_eq : (fun ω' => clampVal lo hi (ghat ω')) =
      (fun ω' => pronyClampedEstimator K a κ rc Δ lo hi i (ybar ω')) := rfl
  rw [hclamp_eq] at hInt hrisk
  refine ⟨hInt, hrisk.trans ?_⟩
  have hΔle1 : Δ ≤ 1 := hΔ1.trans (by linarith [abs_nonneg rc])
  have hDinv : 1 ≤ (Δ ^ (2 * K - 1))⁻¹ :=
    one_le_inv₀ (pow_pos hΔ0 _) |>.mpr (pow_le_one₀ hΔ0.le hΔle1)
  have hβ_le_epsN : β ≤ Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹ := by
    have h1 : β ≤ Real.sqrt v / Real.sqrt N := by
      dsimp [β]
      have hsq : (1 / (N : ℝ)) ^ 2 ≤ (Real.sqrt v / Real.sqrt N) ^ 2 := by
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt hvpos.le, Real.sq_sqrt (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hvN]
      exact le_of_sq_le_sq hsq (by positivity)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hDinv)
  have hlg_ge1 : 1 ≤ Real.sqrt (Real.log (4 * K * N)) := by
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h8 : Real.exp 1 ≤ 4 * (K : ℝ) * N := by
      have hexp3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      nlinarith
    have hlg1 : 1 ≤ Real.log (4 * K * N) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h8
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (Real.log (4 * K * N)) := Real.sqrt_le_sqrt hlg1
  have hβ_le_lg : β ≤ Real.sqrt (Real.log (4 * K * N)) *
      (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
    calc β ≤ 1 * (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
          rw [one_mul]; exact hβ_le_epsN
      _ ≤ Real.sqrt (Real.log (4 * K * N)) *
            (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
          gcongr
  have hwidth : 0 ≤ hi - lo := by linarith [hωle]
  calc ε + (hi - lo) * β
      ≤ ε + (hi - lo) * (Real.sqrt (Real.log (4 * K * N)) *
          (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹)) := by gcongr
    _ = (Cst + (hi - lo)) * Real.sqrt (Real.log (4 * K * N)) *
          (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
        dsimp [ε]; ring

/-- **Part 3(a) — Threshold Fixed-`K` Prony Unconditional Expected L¹ Risk (`ψ_{fixed-K}`).**
For any `(Δ, v)` there exists an explicit threshold `N₀` such that for all `N ≥ N₀`, the measurable
clamped Prony estimator `pronyClampedEstimator` satisfies
`∫ ω', |Ghat ω' - ω i| ∂P ≤ C * √(log (4 * K * N)) * √v * N^{-1/2} * Δ^{-(2K - 1)}`. -/
theorem fixedK_prony_expected_l1_risk
    {K : ℕ} (hK : 1 ≤ K) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin K → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax lo hi : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax)
    (hlo : lo ≤ ωmin) (hhi : ωmax ≤ hi) (rc : ℝ) (hrc : |rc| < 1) :
    ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - |rc| → ∀ v : ℝ≥0, 0 < v →
      ∃ N₀ : ℕ, ∀ s ∈ S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc ωmin ωmax) →
      ∀ h : ℕ → ℝ, h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∑ i, ω i * (rc + Δ * s i) ^ j) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ}, N₀ ≤ N → ∀ (ξ : Fin N → ℕ → Ω → ℝ),
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ i : Fin K,
          let Ghat : Ω → ℝ := fun ω' =>
            pronyClampedEstimator K a κ rc Δ lo hi i
              (CurrentMM.observedTaps κ h (fun t => (∑ n, ξ n t ω') / N))
          Integrable (fun ω' => |Ghat ω' - ω i|) P ∧
            ∫ ω', |Ghat ω' - ω i| ∂P ≤
              C * Real.sqrt (Real.log (4 * K * N)) *
                (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
  obtain ⟨c₀, hc₀, C, hC, hmain⟩ :=
    fixedK_prony_expected_l1_risk_explicit hK a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax lo hi
      hωmin hωle hlo hhi rc hrc
  refine ⟨C, hC, fun Δ hΔ0 hΔ1 v hv => ?_⟩
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  set D : ℝ := Δ ^ (2 * K - 1)
  have hDpos : 0 < D := pow_pos hΔ0 _
  set A : ℝ := 4 * Real.sqrt K * v / (c₀ ^ 2 * D ^ 2)
  set N₀ : ℕ := max 2 (max (Nat.ceil (1 / (v : ℝ))) (Nat.ceil (A ^ 2)))
  refine ⟨N₀, fun s hs ω hω h h0 hrec Ω _ P _ N hN ξ hind hsub i => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : Nat.ceil (1 / (v : ℝ)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : Nat.ceil (A ^ 2) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hvN : 1 ≤ (v : ℝ) * N := by
    have h1 : 1 / (v : ℝ) ≤ N := (Nat.ceil_le).mp hN1
    rw [div_le_iff₀ hvpos] at h1
    linarith
  have hsmall : Real.sqrt v / Real.sqrt N * D⁻¹ ≤ c₀ / Real.sqrt (Real.log (4 * K * N)) := by
    have hA2 : A ^ 2 ≤ N := (Nat.ceil_le).mp hN3
    have hA0 : 0 ≤ A := by positivity
    have hA_le : A ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq hA0]
      exact Real.sqrt_le_sqrt hA2
    have hNpos : (0 : ℝ) < N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hlog_le : Real.log (4 * K * N) ≤ 4 * Real.sqrt K * Real.sqrt N := by
      have harg_pos : 0 < Real.sqrt (4 * K * N) := Real.sqrt_pos.mpr (by positivity)
      have h1 : Real.log (4 * K * N) = 2 * Real.log (Real.sqrt (4 * K * N)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h2 : Real.log (Real.sqrt (4 * K * N)) ≤ Real.sqrt (4 * K * N) :=
        (Real.log_le_sub_one_of_pos harg_pos).trans (by linarith)
      have h3 : Real.sqrt (4 * K * N) = 2 * Real.sqrt K * Real.sqrt N := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hlg_pos : 0 < Real.log (4 * K * N) := by
      refine Real.log_pos ?_
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      nlinarith
    have hsq : (Real.sqrt v / Real.sqrt N * D⁻¹) ^ 2 ≤ (c₀ / Real.sqrt (Real.log (4 * K * N))) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hvpos.le, Real.sq_sqrt hNpos.le,
        Real.sq_sqrt hlg_pos.le]
      rw [le_div_iff₀ hlg_pos]
      have hprod : v * (D⁻¹) ^ 2 * Real.log (4 * K * N) ≤
          v * (D⁻¹) ^ 2 * (4 * Real.sqrt K * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hA_mul : 4 * Real.sqrt K * v ≤ c₀ ^ 2 * D ^ 2 * Real.sqrt N := by
        have := mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ c₀ ^ 2 * D ^ 2)
        dsimp [A] at this
        have hcd : c₀ ^ 2 * D ^ 2 ≠ 0 := by positivity
        rwa [mul_div_cancel₀ _ hcd] at this
      have hinv2 : (D⁻¹) ^ 2 * D ^ 2 = 1 := by field_simp [hDpos.ne']
      calc (v / N * (D⁻¹) ^ 2) * Real.log (4 * K * N)
          = (v * (D⁻¹) ^ 2 * Real.log (4 * K * N)) / N := by ring
        _ ≤ (v * (D⁻¹) ^ 2 * (4 * Real.sqrt K * Real.sqrt N)) / N := by
            exact div_le_div_of_nonneg_right hprod hNpos.le
        _ = ((4 * Real.sqrt K * v) * (D⁻¹) ^ 2 * Real.sqrt N) / N := by ring
        _ ≤ ((c₀ ^ 2 * D ^ 2 * Real.sqrt N) * (D⁻¹) ^ 2 * Real.sqrt N) / N := by gcongr
        _ = (c₀ ^ 2 * ((D⁻¹) ^ 2 * D ^ 2) * (Real.sqrt N * Real.sqrt N)) / N := by ring
        _ = c₀ ^ 2 := by rw [hinv2, Real.mul_self_sqrt hNpos.le]; field_simp [hNpos.ne']
    exact le_of_sq_le_sq hsq (by positivity)
  exact hmain Δ hΔ0 hΔ1 s hs ω hω h h0 hrec P hN2 ξ v hv hind hsub hvN hsmall i

/-- **Part 3(a) — `[0, 1]`-Clamped Specialization (`ωmax ≤ 1`).** -/
theorem fixedK_prony_expected_l1_risk_unit
    {K : ℕ} (hK : 1 ≤ K) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin K → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (hωmax1 : ωmax ≤ 1)
    (rc : ℝ) (hrc : |rc| < 1) :
    ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - |rc| → ∀ v : ℝ≥0, 0 < v →
      ∃ N₀ : ℕ, ∀ s ∈ S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc ωmin ωmax) →
      ∀ h : ℕ → ℝ, h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∑ i, ω i * (rc + Δ * s i) ^ j) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ}, N₀ ≤ N → ∀ (ξ : Fin N → ℕ → Ω → ℝ),
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ i : Fin K,
          let Ghat : Ω → ℝ := fun ω' =>
            pronyClampedEstimator K a κ rc Δ 0 1 i
              (CurrentMM.observedTaps κ h (fun t => (∑ n, ξ n t ω') / N))
          (∀ ω', Ghat ω' ∈ Icc (0 : ℝ) 1) ∧
            Integrable (fun ω' => |Ghat ω' - ω i|) P ∧
            ∫ ω', |Ghat ω' - ω i| ∂P ≤
              C * Real.sqrt (Real.log (4 * K * N)) *
                (Real.sqrt v / Real.sqrt N * (Δ ^ (2 * K - 1))⁻¹) := by
  obtain ⟨C, hC, hmain⟩ :=
    fixedK_prony_expected_l1_risk hK a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax 0 1
      hωmin hωle hωmin.le hωmax1 rc hrc
  refine ⟨C, hC, fun Δ hΔ0 hΔ1 v hv => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain Δ hΔ0 hΔ1 v hv
  refine ⟨N₀, fun s hs ω hω h h0 hrec Ω _ P _ N hN ξ hind hsub i => ?_⟩
  obtain ⟨hInt, hrisk⟩ := hN₀ s hs ω hω h h0 hrec P hN ξ hind hsub i
  exact ⟨fun ω' => clampVal_mem_Icc zero_le_one _, hInt, hrisk⟩

end FixedKPronyL1

section NonatGeneralMemoryL1

/-- Grid point `j * ρ / G` in `[0, ρ]`. -/
noncomputable def gmGridPoint (ρ : ℝ) (G : ℕ) (j : Fin G) : ℝ :=
  (j : ℝ) / G * ρ

theorem gmGridPoint_mem_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) {G : ℕ} (hG : 0 < G) (j : Fin G) :
    gmGridPoint ρ G j ∈ Icc 0 ρ := by
  have hGp : (0 : ℝ) < G := by exact_mod_cast hG
  have hj : (j : ℝ) ≤ G := by exact_mod_cast j.isLt.le
  unfold gmGridPoint
  refine ⟨by positivity, ?_⟩
  calc (j : ℝ) / G * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right ((div_le_one hGp).mpr hj) hρ
    _ = ρ := one_mul ρ

/-- Disjoint measurable partition of `[0, ρ]` into `G` grid cells. -/
def gmCell (ρ : ℝ) (G : ℕ) (j : Fin G) : Set ℝ :=
  if (j : ℕ) + 1 = G then Icc ((j : ℝ) / G * ρ) ρ
  else Ico ((j : ℝ) / G * ρ) (((j : ℝ) + 1) / G * ρ)

theorem measurableSet_gmCell (ρ : ℝ) (G : ℕ) (j : Fin G) : MeasurableSet (gmCell ρ G j) := by
  unfold gmCell
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

theorem gmCell_subset_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) {G : ℕ} (hG : 0 < G) (j : Fin G) :
    gmCell ρ G j ⊆ Icc 0 ρ := by
  have hGp : (0 : ℝ) < G := by exact_mod_cast hG
  intro r hr
  unfold gmCell at hr
  split_ifs at hr with hlast
  · exact ⟨le_trans (by positivity) hr.1, hr.2⟩
  · have hj1 : (j : ℕ) + 1 ≤ G := j.isLt
    have hj1r : (j : ℝ) + 1 ≤ G := by exact_mod_cast hj1
    refine ⟨le_trans (by positivity) hr.1, le_trans hr.2.le ?_⟩
    calc ((j : ℝ) + 1) / G * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right ((div_le_one hGp).mpr hj1r) hρ
      _ = ρ := one_mul ρ

private lemma gmCell_disjoint_lt {ρ : ℝ} (hρ : 0 < ρ) (G : ℕ) {i j : Fin G} (hlt : (i : ℕ) < j) :
    Disjoint (gmCell ρ G i) (gmCell ρ G j) := by
  have hGp : (0 : ℝ) < G := by
    have : 0 < (j : ℕ) := by omega
    exact_mod_cast lt_trans this j.isLt
  have hi_not_last : (i : ℕ) + 1 ≠ G := by have := j.isLt; omega
  have hij1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
  have hbd : ((i : ℝ) + 1) / G * ρ ≤ (j : ℝ) / G * ρ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hij1 hGp.le) hρ.le
  rw [Set.disjoint_iff]
  intro r ⟨hri, hrj⟩
  unfold gmCell at hri hrj
  rw [ite_eq_right hi_not_last] at hri
  split_ifs at hrj
  · linarith [hri.2, hrj.1]
  · linarith [hri.2, hrj.1]

theorem gmCell_pairwiseDisjoint (ρ : ℝ) (hρ : 0 < ρ) (G : ℕ) :
    Set.Pairwise (Set.univ : Set (Fin G)) (fun i j => Disjoint (gmCell ρ G i) (gmCell ρ G j)) := by
  intro i _ j _ hij
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact gmCell_disjoint_lt hρ G hlt
  · exact (gmCell_disjoint_lt hρ G hgt).symm

theorem iUnion_gmCell_eq_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) {G : ℕ} (hG : 0 < G) :
    (⋃ j : Fin G, gmCell ρ G j) = Icc 0 ρ := by
  refine subset_antisymm (Set.iUnion_subset (fun j => gmCell_subset_Icc hρ hG j)) ?_
  intro r hr
  rcases hρ.eq_or_lt with rfl | hρpos
  · have h0 : r = 0 := by linarith [hr.1, hr.2]
    subst h0
    refine Set.mem_iUnion.mpr ⟨⟨G - 1, Nat.sub_lt hG zero_lt_one⟩, ?_⟩
    unfold gmCell
    have hlast : G - 1 + 1 = G := Nat.sub_add_cancel hG
    rw [ite_eq_left hlast]
    simp
  · by_cases htop : r = ρ
    · subst htop
      refine Set.mem_iUnion.mpr ⟨⟨G - 1, Nat.sub_lt hG zero_lt_one⟩, ?_⟩
      unfold gmCell
      have hlast : G - 1 + 1 = G := Nat.sub_add_cancel hG
      rw [ite_eq_left hlast]
      refine ⟨?_, le_rfl⟩
      have hGp : (0 : ℝ) < G := by exact_mod_cast hG
      have hle : ((G - 1 : ℕ) : ℝ) ≤ G := by exact_mod_cast Nat.sub_le G 1
      exact mul_le_of_le_one_left hρpos.le ((div_le_one hGp).mpr hle)
    · have hrlt : r < ρ := lt_of_le_of_ne hr.2 htop
      have hr0 : 0 ≤ r := hr.1
      have hGp : (0 : ℝ) < G := by exact_mod_cast hG
      set x : ℝ := r / ρ * G
      have hx0 : 0 ≤ x := by dsimp [x]; positivity
      have hxlt : x < G := by
        dsimp [x]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hρpos]
        nlinarith [hrlt]
      set k : ℕ := Nat.floor x
      have hk_lt : k < G := by
        by_contra hge
        have hle : (G : ℝ) ≤ k := by exact_mod_cast not_lt.mp hge
        have : (k : ℝ) ≤ x := Nat.floor_le hx0
        linarith
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
      unfold gmCell
      have hlo : (k : ℝ) / G * ρ ≤ r := by
        have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
        have : (k : ℝ) / G * ρ ≤ x / G * ρ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk1 hGp.le) hρpos.le
        refine this.trans_eq ?_
        dsimp [x]; field_simp
      split_ifs with hlast
      · exact ⟨hlo, hr.2⟩
      · refine ⟨hlo, ?_⟩
        have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
        have : x / G * ρ < ((k : ℝ) + 1) / G * ρ :=
          mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hk2 hGp) hρpos
        have hxid : x / G * ρ = r := by dsimp [x]; field_simp
        rwa [hxid] at this

/-- Finite discrete measure supported on the grid `gmGridPoint ρ G` with weights `(k j) * (W / Q)`. -/
noncomputable def gmGridMeasure (ρ W : ℝ) (G Q : ℕ) (k : Fin G → Fin (Q + 1)) : Measure ℝ :=
  ∑ j : Fin G, ENNReal.ofReal ((k j : ℝ) * (W / Q)) • Measure.dirac (gmGridPoint ρ G j)

instance instIsFiniteMeasure_gmGridMeasure (ρ W : ℝ) (G Q : ℕ) (k : Fin G → Fin (Q + 1)) :
    IsFiniteMeasure (gmGridMeasure ρ W G Q k) := by
  refine ⟨?_⟩
  unfold gmGridMeasure
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

theorem gmGridMeasure_support {ρ W : ℝ} (hρ : 0 ≤ ρ) {G Q : ℕ} (hG : 0 < G)
    (k : Fin G → Fin (Q + 1)) :
    (gmGridMeasure ρ W G Q k) (Icc 0 ρ)ᶜ = 0 := by
  unfold gmGridMeasure
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hmem : gmGridPoint ρ G j ∉ (Icc 0 ρ)ᶜ := fun h => h (gmGridPoint_mem_Icc hρ hG j)
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem hmem, mul_zero]

theorem gmGridMeasure_integral {ρ W : ℝ} (hW : 0 ≤ W) {G Q : ℕ}
    (k : Fin G → Fin (Q + 1)) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ r, f r ∂(gmGridMeasure ρ W G Q k) =
      ∑ j : Fin G, ((k j : ℝ) * (W / Q)) * f (gmGridPoint ρ G j) := by
  unfold gmGridMeasure
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin G)),
      Integrable f (ENNReal.ofReal ((k j : ℝ) * (W / Q)) • Measure.dirac (gmGridPoint ρ G j)) := by
    intro j _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine sum_congr rfl (fun j _ => ?_)
  rw [integral_smul_measure, integral_dirac' f (gmGridPoint ρ G j) hf, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : ℕ) :
    |a ^ i - b ^ i| ≤ i * |a - b| := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : a ^ (i + 1) - b ^ (i + 1) = a * (a ^ i - b ^ i) + (a - b) * b ^ i := by ring
    rw [e]
    have ha1 : |a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
    have hb1 : |b ^ i| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg hb.1]
      exact pow_le_one₀ hb.1 hb.2
    calc |a * (a ^ i - b ^ i) + (a - b) * b ^ i|
        ≤ |a * (a ^ i - b ^ i)| + |(a - b) * b ^ i| := abs_add_le _ _
      _ = |a| * |a ^ i - b ^ i| + |a - b| * |b ^ i| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (i * |a - b|) + |a - b| * 1 := by gcongr
      _ = ((i + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- **Moment approximation of any finite measure on `[0, ρ]` by a discrete grid measure.** -/
theorem gm_measure_approx_moments (ρ W : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hW : 0 < W)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Icc 0 ρ)ᶜ = 0) (hμW : μ.real Set.univ ≤ W)
    (L : ℕ) (η : ℝ) (hη : 0 < η) :
    let G := Nat.ceil (2 * L * ρ * W / η) + 1
    let Q := Nat.ceil (2 * G * W / η) + 1
    ∃ k : Fin G → Fin (Q + 1),
      ∀ i < L + 1, |∫ r, r ^ i ∂(gmGridMeasure ρ W G Q k) - ∫ r, r ^ i ∂μ| ≤ η := by
  dsimp only
  set G := Nat.ceil (2 * L * ρ * W / η) + 1
  set Q := Nat.ceil (2 * G * W / η) + 1
  have hG : 0 < G := Nat.succ_pos _
  have hQ : 0 < Q := Nat.succ_pos _
  have hGp : (0 : ℝ) < G := by exact_mod_cast hG
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  let m : Fin G → ℝ := fun j => μ.real (gmCell ρ G j)
  have hm_nonneg : ∀ j, 0 ≤ m j := fun _ => measureReal_nonneg
  have hm_sum : ∑ j : Fin G, m j = μ.real Set.univ := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin G))) (gmCell ρ G) := by
      intro i _ j _ hij
      exact gmCell_pairwiseDisjoint ρ hρ0 G (Set.mem_univ i) (Set.mem_univ j) hij
    have hu : μ.real (⋃ j ∈ (Finset.univ : Finset (Fin G)), gmCell ρ G j) = ∑ j : Fin G, m j := by
      rw [measureReal_biUnion_finset hdisj (fun j _ => measurableSet_gmCell ρ G j)]
    have hset : (⋃ j ∈ (Finset.univ : Finset (Fin G)), gmCell ρ G j) = Icc 0 ρ := by
      simpa using iUnion_gmCell_eq_Icc hρ0.le hG
    rw [← hu, hset]
    have hcompl : μ (Icc 0 ρ)ᶜ = 0 := hμ
    have h1 := measureReal_add_measureReal_compl (s := Icc 0 ρ) measurableSet_Icc (μ := μ)
    have h2 : μ.real (Icc 0 ρ)ᶜ = 0 := by simp [Measure.real, hcompl]
    linarith
  have hm_le_W : ∀ j, m j ≤ W := fun j =>
    (Finset.single_le_sum (fun k _ => hm_nonneg k) (Finset.mem_univ j)).trans
      (hm_sum.symm ▸ hμW)
  let k : Fin G → Fin (Q + 1) := fun j =>
    ⟨Nat.floor (Q * m j / W), Nat.lt_succ_of_le (by
      have h1 : Q * m j / W ≤ (Q : ℝ) := by
        rw [div_le_iff₀ hW]
        exact mul_le_mul_of_nonneg_left (hm_le_W j) hQp.le
      exact Nat.floor_le_of_le h1)⟩
  refine ⟨k, fun i hi => ?_⟩
  have hgi := gmGridMeasure_integral (ρ := ρ) hW.le k ((continuous_pow i).stronglyMeasurable)
  rw [hgi]
  have hsplit_μ : ∫ r, r ^ i ∂μ = ∑ j : Fin G, ∫ r in gmCell ρ G j, r ^ i ∂μ := by
    have hint_pow : Integrable (fun r : ℝ => r ^ i) μ := by
      have hae : ∀ᵐ r ∂μ, r ∈ Icc 0 ρ := by rw [ae_iff]; exact hμ
      refine Integrable.of_bound ((continuous_pow i).aestronglyMeasurable) (ρ ^ i) ?_
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr.1]
      exact pow_le_pow_left₀ hr.1 hr.2 i
    have hdisj : Pairwise (fun a b => Disjoint (gmCell ρ G a) (gmCell ρ G b)) := fun a b hab =>
      gmCell_pairwiseDisjoint ρ hρ0 G (Set.mem_univ a) (Set.mem_univ b) hab
    have hIcc : ∫ r in Set.Icc 0 ρ, r ^ i ∂μ = ∫ r, r ^ i ∂μ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ r ∂μ, r ∈ Set.Icc 0 ρ := by rw [ae_iff]; exact hμ
      filter_upwards [hae] with r hr
      simp [Set.indicator_of_mem hr]
    rw [← hIcc, ← iUnion_gmCell_eq_Icc hρ0.le hG]
    exact integral_iUnion_fintype (fun j => measurableSet_gmCell ρ G j) hdisj
      (fun _ => hint_pow.integrableOn)
  rw [hsplit_μ, ← sum_sub_distrib]
  have hcell_err : ∀ j : Fin G,
      |((k j : ℝ) * (W / Q)) * gmGridPoint ρ G j ^ i - ∫ r in gmCell ρ G j, r ^ i ∂μ| ≤
        m j * (i * (ρ / G)) + W / Q := by
    intro j
    set rj := gmGridPoint ρ G j
    set wj : ℝ := (k j : ℝ) * (W / Q)
    have hrj_mem : rj ∈ Set.Icc 0 1 :=
      ⟨(gmGridPoint_mem_Icc hρ0.le hG j).1, (gmGridPoint_mem_Icc hρ0.le hG j).2.trans hρ1⟩
    have hcell_mem : ∀ r ∈ gmCell ρ G j, r ∈ Set.Icc 0 1 ∧ |r - rj| ≤ ρ / G := by
      intro r hr
      have hrIcc := gmCell_subset_Icc hρ0.le hG j hr
      have hrj_eq : rj = (j : ℝ) / G * ρ := rfl
      refine ⟨⟨hrIcc.1, hrIcc.2.trans hρ1⟩, ?_⟩
      unfold gmCell at hr
      split_ifs at hr with hlast
      · have hhi : r ≤ ((j : ℝ) + 1) / G * ρ := by
          have hg1 : ((j : ℝ) + 1) = G := by exact_mod_cast hlast
          rw [hg1, div_self hGp.ne', one_mul]
          exact hr.2
        have hlo : rj ≤ r := by rw [hrj_eq]; exact hr.1
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        calc r - rj ≤ ((j : ℝ) + 1) / G * ρ - (j : ℝ) / G * ρ := by linarith [hrj_eq]
          _ = ρ / G := by ring
      · have hlo : rj ≤ r := by rw [hrj_eq]; exact hr.1
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        calc r - rj ≤ ((j : ℝ) + 1) / G * ρ - (j : ℝ) / G * ρ := by linarith [hr.2, hrj_eq]
          _ = ρ / G := by ring
    have hw_diff : 0 ≤ m j - wj ∧ m j - wj ≤ W / Q := by
      have hk_def : (k j : ℝ) = Nat.floor (Q * m j / W) := rfl
      have hk_le : (k j : ℝ) ≤ Q * m j / W := by
        rw [hk_def]
        exact Nat.floor_le (by positivity)
      have hk_gt : Q * m j / W < (k j : ℝ) + 1 := by
        rw [hk_def]
        exact Nat.lt_floor_add_one _
      constructor
      · dsimp [wj]
        have := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ W / Q)
        have heq : (Q * m j / W) * (W / Q) = m j := by field_simp [hQp.ne', hW.ne']
        linarith
      · dsimp [wj]
        have := mul_lt_mul_of_pos_right hk_gt (by positivity : 0 < W / Q)
        have heq : (Q * m j / W) * (W / Q) = m j := by field_simp [hQp.ne', hW.ne']
        linarith
    have hconst : ∫ _r in gmCell ρ G j, rj ^ i ∂μ = m j * rj ^ i := by
      rw [setIntegral_const, smul_eq_mul]
    have hint_diff : IntegrableOn (fun r => rj ^ i - r ^ i) (gmCell ρ G j) μ := by
      refine (integrableOn_const (hs := measure_ne_top μ _)).sub ?_
      have hae : ∀ᵐ r ∂(μ.restrict (gmCell ρ G j)), r ∈ Set.Icc 0 1 := by
        rw [ae_restrict_iff' (measurableSet_gmCell ρ G j)]
        exact ae_of_all _ (fun r hr => (hcell_mem r hr).1)
      refine Integrable.of_bound ((continuous_pow i).aestronglyMeasurable) 1 ?_
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr.1]
      exact pow_le_one₀ hr.1 hr.2
    have hsplit_int : wj * rj ^ i - ∫ r in gmCell ρ G j, r ^ i ∂μ =
        (wj - m j) * rj ^ i + ∫ r in gmCell ρ G j, (rj ^ i - r ^ i) ∂μ := by
      have hint_rj : IntegrableOn (fun _ : ℝ => rj ^ i) (gmCell ρ G j) μ :=
        integrableOn_const (hs := measure_ne_top μ _)
      have hint_r : IntegrableOn (fun r : ℝ => r ^ i) (gmCell ρ G j) μ := by
        have hae : ∀ᵐ r ∂(μ.restrict (gmCell ρ G j)), r ∈ Set.Icc 0 1 := by
          rw [ae_restrict_iff' (measurableSet_gmCell ρ G j)]
          exact ae_of_all _ (fun r hr => (hcell_mem r hr).1)
        refine Integrable.of_bound ((continuous_pow i).aestronglyMeasurable) 1 ?_
        filter_upwards [hae] with r hr
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr.1]
        exact pow_le_one₀ hr.1 hr.2
      rw [integral_sub hint_rj hint_r, hconst]
      ring
    have hint_bd : |∫ r in gmCell ρ G j, (rj ^ i - r ^ i) ∂μ| ≤ m j * (i * (ρ / G)) := by
      have hnorm : ∀ᵐ r ∂(μ.restrict (gmCell ρ G j)), ‖rj ^ i - r ^ i‖ ≤ i * (ρ / G) := by
        rw [ae_restrict_iff' (measurableSet_gmCell ρ G j)]
        refine ae_of_all _ (fun r hr => ?_)
        rw [Real.norm_eq_abs]
        have h1 := abs_pow_sub_pow_le hrj_mem (hcell_mem r hr).1 i
        have h2 := (hcell_mem r hr).2
        calc |rj ^ i - r ^ i| ≤ i * |rj - r| := h1
          _ = i * |r - rj| := by rw [abs_sub_comm]
          _ ≤ i * (ρ / G) := by gcongr
      have := norm_integral_le_of_norm_le_const hnorm
      rw [Real.norm_eq_abs, measureReal_restrict_apply_univ] at this
      exact this.trans_eq (mul_comm _ _)
    have hrj_le1 : |rj ^ i| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg hrj_mem.1]
      exact pow_le_one₀ hrj_mem.1 hrj_mem.2
    rw [hsplit_int]
    calc |(wj - m j) * rj ^ i + ∫ r in gmCell ρ G j, (rj ^ i - r ^ i) ∂μ|
        ≤ |(wj - m j) * rj ^ i| + |∫ r in gmCell ρ G j, (rj ^ i - r ^ i) ∂μ| := abs_add_le _ _
      _ = |m j - wj| * |rj ^ i| + |∫ r in gmCell ρ G j, (rj ^ i - r ^ i) ∂μ| := by
          rw [abs_mul, abs_sub_comm]
      _ ≤ (W / Q) * 1 + m j * (i * (ρ / G)) := by
          gcongr
          rw [abs_of_nonneg hw_diff.1]
          exact hw_diff.2
      _ = m j * (i * (ρ / G)) + W / Q := by ring
  have hiL : (i : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hi
  have hsum1 : (∑ j : Fin G, m j * (i * (ρ / G))) ≤ L * ρ * W / G := by
    rw [← sum_mul, hm_sum]
    have h1 : μ.real Set.univ * ((i : ℝ) * (ρ / G)) ≤ W * (L * (ρ / G)) := by
      gcongr
    linarith [show W * ((L : ℝ) * (ρ / G)) = L * ρ * W / G by ring]
  have hsum2 : (∑ _j : Fin G, W / Q) = G * W / Q := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hG_bd : (L : ℝ) * ρ * W / G ≤ η / 2 := by
    have h1 : 2 * (L : ℝ) * ρ * W / η ≤ G := by
      have : (Nat.ceil (2 * (L : ℝ) * ρ * W / η) : ℝ) ≤ G := by
        dsimp [G]; exact_mod_cast Nat.le_succ (Nat.ceil (2 * (L : ℝ) * ρ * W / η))
      exact (Nat.le_ceil _).trans this
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ hGp]
    linarith
  have hQ_bd : (G : ℝ) * W / Q ≤ η / 2 := by
    have h1 : 2 * (G : ℝ) * W / η ≤ Q := by
      have : (Nat.ceil (2 * (G : ℝ) * W / η) : ℝ) ≤ Q := by
        dsimp [Q]; exact_mod_cast Nat.le_succ (Nat.ceil (2 * (G : ℝ) * W / η))
      exact (Nat.le_ceil _).trans this
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ hQp]
    linarith
  calc |∑ j : Fin G, (((k j : ℝ) * (W / Q)) * gmGridPoint ρ G j ^ i - ∫ r in gmCell ρ G j, r ^ i ∂μ)|
      ≤ ∑ j : Fin G, |((k j : ℝ) * (W / Q)) * gmGridPoint ρ G j ^ i - ∫ r in gmCell ρ G j, r ^ i ∂μ| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin G, (m j * (i * (ρ / G)) + W / Q) := sum_le_sum (fun j _ => hcell_err j)
    _ = (∑ j : Fin G, m j * (i * (ρ / G))) + ∑ _j : Fin G, W / Q := sum_add_distrib
    _ ≤ L * ρ * W / G + G * W / Q := add_le_add hsum1 hsum2.le
    _ ≤ η / 2 + η / 2 := add_le_add hG_bd hQ_bd
    _ = η := by ring

/-- Measurable argmin over a nonempty finite index type `ι` minimizing a family of measurable
real-valued score functions `score : ι → Ω → ℝ`. -/
noncomputable def finiteArgmin {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (score : ι → Ω → ℝ) (y : Ω) : ι :=
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n : ℕ := Fintype.card ι - 1
  have hn : n < Fintype.card ι := Nat.sub_lt Fintype.card_pos zero_lt_one
  Fin.foldl n (fun best j =>
    let cand := e ⟨j.1 + 1, by omega⟩
    if score cand y < score best y then cand else best) (e ⟨0, Fintype.card_pos⟩)

theorem measurable_finiteArgmin {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
    (score : ι → Ω → ℝ) (hscore : ∀ k, Measurable (score k)) :
    Measurable (finiteArgmin score) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n : ℕ := Fintype.card ι - 1
  have hn : n < Fintype.card ι := Nat.sub_lt Fintype.card_pos zero_lt_one
  have hfold : ∀ (m : ℕ) (hm : m ≤ n),
      Measurable (fun y => Fin.foldl m (fun best (j : Fin m) =>
        let cand := e ⟨j.1 + 1, by omega⟩
        if score cand y < score best y then cand else best) (e ⟨0, Fintype.card_pos⟩)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Fin.foldl_zero]
      exact measurable_const
    | succ m ih =>
      simp_rw [Fin.foldl_succ_last]
      set prev : Ω → ι := fun y =>
        Fin.foldl m (fun best (j : Fin m) =>
          let cand := e ⟨j.1 + 1, by omega⟩
          if score cand y < score best y then cand else best) (e ⟨0, Fintype.card_pos⟩)
      have hprev : Measurable prev := ih (Nat.le_of_succ_le hm)
      set cand : ι := e ⟨m + 1, by omega⟩
      have hcond : MeasurableSet {y : Ω | score cand y < score (prev y) y} := by
        -- Use finite union over `k : ι` for `{y | prev y = k ∧ score cand y < score k y}`
        have heq : {y : Ω | score cand y < score (prev y) y} =
            ⋃ k : ι, ({y : Ω | prev y = k} ∩ {y : Ω | score cand y < score k y}) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun h => ⟨prev y, rfl, h⟩, fun ⟨k, hk, hlt⟩ => by rwa [hk]⟩
        rw [heq]
        exact MeasurableSet.iUnion (fun k =>
          (hprev (measurableSet_singleton k)).inter (measurableSet_lt (hscore cand) (hscore k)))
      exact Measurable.ite hcond measurable_const hprev
  exact hfold n le_rfl

theorem finiteArgmin_spec {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (score : ι → Ω → ℝ) (y : Ω) (k : ι) :
    score (finiteArgmin score y) y ≤ score k y := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n : ℕ := Fintype.card ι - 1
  have hn : n < Fintype.card ι := Nat.sub_lt Fintype.card_pos zero_lt_one
  have hinv : ∀ (m : ℕ) (hm : m ≤ n),
      ∀ i : Fin (m + 1),
        score (Fin.foldl m (fun best (j : Fin m) =>
          let cand := e ⟨j.1 + 1, by omega⟩
          if score cand y < score best y then cand else best) (e ⟨0, Fintype.card_pos⟩)) y ≤
        score (e ⟨i.1, by omega⟩) y := by
    intro m hm
    induction m with
    | zero =>
      intro i
      have hi : i.1 = 0 := by omega
      have hi' : (⟨i.1, by omega⟩ : Fin (Fintype.card ι)) = ⟨0, Fintype.card_pos⟩ := by
        ext; exact hi
      simp only [Fin.foldl_zero, hi', le_rfl]
    | succ m ih =>
      intro i
      simp_rw [Fin.foldl_succ_last]
      set prev := Fin.foldl m (fun best (j : Fin m) =>
        let cand := e ⟨j.1 + 1, by omega⟩
        if score cand y < score best y then cand else best) (e ⟨0, Fintype.card_pos⟩)
      set cand := e ⟨m + 1, by omega⟩
      have hprev : ∀ j : Fin (m + 1), score prev y ≤ score (e ⟨j.1, by omega⟩) y :=
        ih (Nat.le_of_succ_le hm)
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.isLt) with hilt | hilt
      · have hi_eq : (⟨i.1, by omega⟩ : Fin (Fintype.card ι)) = ⟨m + 1, by omega⟩ := by
          ext; exact hilt
        rw [hi_eq]
        split_ifs with hlt
        · exact le_rfl
        · exact not_lt.mp hlt
      · have hle := hprev ⟨i.1, hilt⟩
        split_ifs with hlt
        · exact hlt.le.trans hle
        · exact hle
  obtain ⟨idx, rfl⟩ := e.surjective k
  have hidx : idx.1 < n + 1 := by omega
  simpa [finiteArgmin] using hinv n le_rfl ⟨idx.1, hidx⟩

/-- **Concrete measurable discrete-Radon moment estimator** for `1`-Lipschitz functionals
vanishing at `0`, using the finite moment-minimizing grid measure on `[0, ρ]`. -/
noncomputable def gmDiscreteMeasureEst (a κ ρ s W : ℝ) (N : ℕ) (v : ℝ≥0)
    (y : ℕ → ℝ) : Measure ℝ :=
  let D : ℝ := (2 / ρ + 1) * (1 + Real.sqrt 2) * (1 + |κ| * (|κ| / (1 - s) + 1) / κ ^ 2)
  let L : ℕ := Nat.floor (Real.log ((N : ℝ) / v) / (8 * Real.log D))
  let β : ℝ := 1 / Real.log ((N : ℝ) / v)
  let η : ℝ := (1 + |a|) / κ ^ 2 * CurrentMM.gmNoise L β v N
  let G : ℕ := Nat.ceil (2 * L * ρ * W / η) + 1
  let Q : ℕ := Nat.ceil (2 * G * W / η) + 1
  let score : (Fin G → Fin (Q + 1)) → (ℕ → ℝ) → ℝ := fun k y' =>
    (range (L + 1)).sup' nonempty_range_add_one (fun i =>
      |∑ j : Fin G, ((k j : ℝ) * (W / Q)) * (gmGridPoint ρ G j) ^ i -
        CurrentMM.deconv a κ y' i|)
  gmGridMeasure ρ W G Q (finiteArgmin score y)

/-- Clamped functional estimator `Ĝ_f(y) = clamp(-(ρ * W), ρ * W, ∫ f dν̂(y))`. -/
noncomputable def gmDiscreteEstimator (a κ ρ s W : ℝ) (N : ℕ) (v : ℝ≥0)
    (f : ℝ → ℝ) (y : ℕ → ℝ) : ℝ :=
  let D : ℝ := (2 / ρ + 1) * (1 + Real.sqrt 2) * (1 + |κ| * (|κ| / (1 - s) + 1) / κ ^ 2)
  let L : ℕ := Nat.floor (Real.log ((N : ℝ) / v) / (8 * Real.log D))
  let β : ℝ := 1 / Real.log ((N : ℝ) / v)
  let η : ℝ := (1 + |a|) / κ ^ 2 * CurrentMM.gmNoise L β v N
  let G : ℕ := Nat.ceil (2 * L * ρ * W / η) + 1
  let Q : ℕ := Nat.ceil (2 * G * W / η) + 1
  let score : (Fin G → Fin (Q + 1)) → (ℕ → ℝ) → ℝ := fun k y' =>
    (range (L + 1)).sup' nonempty_range_add_one (fun i =>
      |∑ j : Fin G, ((k j : ℝ) * (W / Q)) * (gmGridPoint ρ G j) ^ i -
        CurrentMM.deconv a κ y' i|)
  let k_hat := finiteArgmin score y
  clampVal (-(ρ * W)) (ρ * W)
    (∑ j : Fin G, ((k_hat j : ℝ) * (W / Q)) * f (gmGridPoint ρ G j))

theorem measurable_gmDiscreteEstimator (a κ ρ s W : ℝ) (N : ℕ) (v : ℝ≥0) (f : ℝ → ℝ) :
    Measurable (gmDiscreteEstimator a κ ρ s W N v f) := by
  unfold gmDiscreteEstimator
  set D : ℝ := (2 / ρ + 1) * (1 + Real.sqrt 2) * (1 + |κ| * (|κ| / (1 - s) + 1) / κ ^ 2)
  set L : ℕ := Nat.floor (Real.log ((N : ℝ) / v) / (8 * Real.log D))
  set β : ℝ := 1 / Real.log ((N : ℝ) / v)
  set η : ℝ := (1 + |a|) / κ ^ 2 * CurrentMM.gmNoise L β v N
  set G : ℕ := Nat.ceil (2 * L * ρ * W / η) + 1
  set Q : ℕ := Nat.ceil (2 * G * W / η) + 1
  let score : (Fin G → Fin (Q + 1)) → (ℕ → ℝ) → ℝ := fun k y' =>
    (range (L + 1)).sup' nonempty_range_add_one (fun i =>
      |∑ j : Fin G, ((k j : ℝ) * (W / Q)) * (gmGridPoint ρ G j) ^ i -
        CurrentMM.deconv a κ y' i|)
  have hscore : ∀ k, Measurable (score k) := by
    intro k
    refine Finset.measurable_range_sup'' (fun i _ => ?_)
    exact continuous_abs.measurable.comp (measurable_const.sub (measurable_deconv a κ i))
  have hargmin : Measurable (finiteArgmin score) :=
    measurable_finiteArgmin score hscore
  have hpost : Measurable (fun k : Fin G → Fin (Q + 1) =>
      clampVal (-(ρ * W)) (ρ * W) (∑ j : Fin G, ((k j : ℝ) * (W / Q)) * f (gmGridPoint ρ G j))) :=
    measurable_of_countable _
  exact hpost.comp hargmin

/-- **Dynamic-`β = 1 / log(x)` Rate Core for General Memory.**
Produces a single threshold `x₀ ≥ exp 2` depending ONLY on `(A, b, B, W, ρ)` (not on `β`) such that
for all `x ≥ x₀`, `β = 1 / log x ∈ (0, 1)`, `e ≤ 1`, and the finite-sample `gmBound` is at most
`16 * π * ρ * W * log (B * (1 + b)) / log x`. -/
theorem p1_gm_rate_core_dynamic_beta (A b B W ρ : ℝ)
    (hA : 0 < A) (hb : 0 ≤ b) (hB : 1 ≤ B) (hW : 0 < W) (hρ : 0 < ρ)
    (hℓ : 1 / 8 ≤ Real.log (B * (1 + b))) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, ∀ L : ℕ,
      L = Nat.floor (Real.log x / (8 * Real.log (B * (1 + b)))) →
      ∀ η : ℝ, 0 ≤ η →
      let β := 1 / Real.log x
      let e := Real.sqrt 2 * Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) / Real.sqrt x
      0 < β ∧ β < 1 ∧
      (η ≤ A * e →
        e ≤ 1 ∧
        ρ * π / (2 * (L + 2)) * (2 * W + 2 * (A * e * (1 + b) ^ L) + η) +
          ρ * (L + 1) * B ^ L * (2 * (A * e * (1 + b) ^ L) + η) ≤
        16 * π * ρ * W * Real.log (B * (1 + b)) / Real.log x) := by
  set D := B * (1 + b)
  set ℓ := Real.log D
  have hℓ0 : 0 < ℓ := by linarith
  have hD1 : 1 ≤ D := by dsimp [D]; exact one_le_mul_of_one_le_of_one_le hB (by linarith)
  have hπ : 0 < π := pi_pos
  set c2 := 9 * Real.sqrt 2
  have hc20 : 0 < c2 := by positivity
  set K := max (max (3 * A * c2 / W) (6 * A * c2 / (4 * π * W * ℓ))) c2
  have ev0 : ∀ᶠ x in Filter.atTop, (0 : ℝ) < x := Filter.eventually_gt_atTop 0
  have ev1 : ∀ᶠ x in Filter.atTop, (2 : ℝ) ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 2
  have ev2 : ∀ᶠ x in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 16 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).bound one_pos
  have ev3 : ∀ᶠ x in Filter.atTop, K + 1 ≤ x ^ (1 / 16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop _
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (ev0.and (ev1.and (ev2.and ev3)))
  refine ⟨max x₀ 1, by positivity, fun x hx L hL η hη => ?_⟩
  have hxx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨hxpos, hlog2_ge, hlog_rpow, hy⟩ := hx₀ x hxx0
  set y := x ^ (1 / 16 : ℝ)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hxpos _
  have hy1 : 1 ≤ y := by
    have : 0 ≤ K := le_trans hc20.le (le_max_right _ _)
    linarith
  have hlx : Real.log x ≤ y := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0, one_mul] at hlog_rpow
    exact (le_abs_self _).trans hlog_rpow
  have hlogpos : 0 < Real.log x := by linarith
  have hy2 : K ≤ y ^ 2 := by
    have : y ≤ y ^ 2 := le_self_pow₀ hy1 (by norm_num)
    linarith
  have hsqrt : Real.sqrt x = y ^ 8 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
  set β := 1 / Real.log x
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by
    dsimp [β]; rw [div_lt_one hlogpos]; linarith
  refine ⟨hβ0, hβ1, fun hη_le => ?_⟩
  have harg : 0 ≤ Real.log x / (8 * ℓ) := by positivity
  have hLle : (L : ℝ) ≤ Real.log x / (8 * ℓ) := by rw [hL]; exact Nat.floor_le harg
  have hLgt : Real.log x / (8 * ℓ) < L + 1 := by rw [hL]; exact Nat.lt_floor_add_one _
  have hL1 : (L : ℝ) + 1 ≤ 2 * Real.log x := by
    have : Real.log x / (8 * ℓ) ≤ Real.log x := div_le_self hlogpos.le (by linarith)
    linarith
  have hDL : D ^ L ≤ y ^ 2 := by
    have hlogy : Real.log y = Real.log x / 16 := by rw [Real.log_rpow hxpos]; ring
    have e1 : D ^ L = Real.exp (L * ℓ) := by
      rw [show ℓ = Real.log D from rfl, ← Real.log_pow, Real.exp_log (by positivity)]
    have e2 : y ^ 2 = Real.exp (2 * Real.log y) := by
      rw [show (2 : ℝ) * Real.log y = Real.log (y ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [e1, e2, Real.exp_le_exp, hlogy]
    have hL8 : (L : ℝ) * (8 * ℓ) ≤ Real.log x :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ℓ)).mp hLle
    have hL8' : 8 * ((L : ℝ) * ℓ) = (L : ℝ) * (8 * ℓ) := by ring
    linarith
  have hDL1 : 1 ≤ D ^ L := one_le_pow₀ hD1
  set e := Real.sqrt 2 * Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) / Real.sqrt x
  have hz : 0 < 4 * ((L + 1 : ℕ) : ℝ) / β := by positivity
  have hsl : Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) ≤ 9 * Real.log x ^ 2 := by
    refine (CurrentMM.p1_sqrt_log_le _ hz).trans ?_
    have hzb : 4 * ((L + 1 : ℕ) : ℝ) / β ≤ 8 * Real.log x ^ 2 := by
      have hL1' : ((L + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by push_cast; exact hL1
      calc 4 * ((L + 1 : ℕ) : ℝ) / β = 4 * ((L + 1 : ℕ) : ℝ) * Real.log x := by
            dsimp [β]; field_simp
        _ ≤ 4 * (2 * Real.log x) * Real.log x := by gcongr
        _ = 8 * Real.log x ^ 2 := by ring
    have h1_le : 1 ≤ Real.log x ^ 2 := by
      calc (1 : ℝ) ≤ 2 ^ 2 := by norm_num
        _ ≤ Real.log x ^ 2 := pow_le_pow_left₀ (by norm_num) hlog2_ge 2
    linarith
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have heb : e ≤ c2 * Real.log x ^ 2 / y ^ 8 := by
    dsimp [e, c2]
    rw [hsqrt]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc Real.sqrt 2 * Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β))
        ≤ Real.sqrt 2 * (9 * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_left hsl (Real.sqrt_nonneg 2)
      _ = 9 * Real.sqrt 2 * Real.log x ^ 2 := by ring
  set Q := e * D ^ L
  have hQ0 : 0 ≤ Q := by positivity
  have hQb : Q ≤ c2 / y ^ 2 := by
    calc Q ≤ c2 * Real.log x ^ 2 / y ^ 8 * y ^ 2 := mul_le_mul heb hDL (by positivity) (by positivity)
      _ ≤ c2 * y ^ 2 / y ^ 8 * y ^ 2 := by gcongr
      _ = c2 / y ^ 4 := by field_simp
      _ ≤ c2 / y ^ 2 := by
          apply div_le_div_of_nonneg_left hc20.le (by positivity)
          exact pow_le_pow_right₀ hy1 (by norm_num)
  have hQ2 : Real.log x ^ 2 * Q ≤ c2 / y ^ 2 := by
    calc Real.log x ^ 2 * Q ≤ Real.log x ^ 2 * (c2 * Real.log x ^ 2 / y ^ 8 * y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul heb hDL (by positivity) (by positivity)) (by positivity)
      _ ≤ y ^ 2 * (c2 * y ^ 2 / y ^ 8 * y ^ 2) := by gcongr
      _ = c2 / y ^ 2 := by field_simp
  have hy2pos : 0 < y ^ 2 := by positivity
  have hcy : c2 / y ^ 2 ≤ 1 := by
    rw [div_le_one hy2pos]
    exact le_trans (le_max_right _ _) hy2
  have h3AQ : 3 * A * Q ≤ W := by
    have h1 : 3 * A * c2 / W ≤ y ^ 2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy2
    have : 3 * A * Q ≤ 3 * A * (c2 / y ^ 2) := by gcongr
    rw [div_le_iff₀ hW] at h1
    have h2 : 3 * A * (c2 / y ^ 2) ≤ W := by rw [mul_div_assoc', div_le_iff₀ hy2pos]; linarith
    linarith
  have h6AQ : 6 * A * (Real.log x ^ 2 * Q) ≤ 4 * π * W * ℓ := by
    have h1 : 6 * A * c2 / (4 * π * W * ℓ) ≤ y ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy2
    rw [div_le_iff₀ (by positivity)] at h1
    have : 6 * A * (Real.log x ^ 2 * Q) ≤ 6 * A * (c2 / y ^ 2) := by gcongr
    have h2 : 6 * A * (c2 / y ^ 2) ≤ 4 * π * W * ℓ := by
      rw [mul_div_assoc', div_le_iff₀ hy2pos]; linarith
    linarith
  have he1 : e ≤ 1 := by
    have : e ≤ Q := le_mul_of_one_le_right he0 hDL1
    linarith
  refine ⟨he1, ?_⟩
  have hbL : (1 + b) ^ L ≤ D ^ L :=
    pow_le_pow_left₀ (by linarith) (by dsimp [D]; exact le_mul_of_one_le_left (by linarith) hB) L
  have hbL1 : 1 ≤ (1 + b) ^ L := one_le_pow₀ (by linarith)
  set δ := A * e * (1 + b) ^ L
  have hδQ : δ ≤ A * Q := by
    dsimp [δ, Q]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbL he0) hA.le
  have hηQ : η ≤ A * e * (1 + b) ^ L := by
    have : A * e ≤ A * e * (1 + b) ^ L := le_mul_of_one_le_right (by positivity) hbL1
    linarith
  have hsum : 2 * δ + η ≤ 3 * (A * e * (1 + b) ^ L) := by dsimp [δ]; linarith
  have hBDQ : B ^ L * (3 * (A * e * (1 + b) ^ L)) = 3 * A * Q := by
    dsimp [Q, D]; rw [mul_pow]; ring
  have hL2 : Real.log x / (8 * ℓ) ≤ (L : ℝ) + 2 := by linarith
  have hT1 : ρ * π / (2 * (L + 2)) * (2 * W + 2 * δ + η) ≤ 12 * π * ρ * W * ℓ / Real.log x := by
    have h1 : 2 * W + 2 * δ + η ≤ 3 * W := by
      have : 2 * δ + η ≤ 3 * A * Q := by linarith [hsum, hδQ]
      linarith
    have h2 : ρ * π / (2 * ((L : ℝ) + 2)) ≤ ρ * π * (8 * ℓ) / (2 * Real.log x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL2' : Real.log x ≤ ((L : ℝ) + 2) * (8 * ℓ) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * ℓ)).mp hL2
      calc ρ * π * (2 * Real.log x)
          = 2 * (ρ * π) * Real.log x := by ring
        _ ≤ 2 * (ρ * π) * (((L : ℝ) + 2) * (8 * ℓ)) :=
            mul_le_mul_of_nonneg_left hL2' (by positivity)
        _ = ρ * π * (8 * ℓ) * (2 * ((L : ℝ) + 2)) := by ring
    calc ρ * π / (2 * ((L : ℝ) + 2)) * (2 * W + 2 * δ + η) ≤ ρ * π * (8 * ℓ) / (2 * Real.log x) * (3 * W) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 12 * π * ρ * W * ℓ / Real.log x := by field_simp; ring
  have hT2 : ρ * (L + 1) * B ^ L * (2 * δ + η) ≤ 4 * π * ρ * W * ℓ / Real.log x := by
    have hBL0 : 0 ≤ B ^ L := by positivity
    have h1 : ρ * (L + 1) * B ^ L * (2 * δ + η) ≤ ρ * (L + 1) * (3 * A * Q) := by
      rw [← hBDQ, mul_assoc (ρ * ((L : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hBL0) (by positivity)
    have h2 : ρ * ((L : ℝ) + 1) * (3 * A * Q) ≤ ρ * (2 * Real.log x) * (3 * A * Q) := by gcongr
    have h3 : ρ * (2 * Real.log x) * (3 * A * Q) ≤ 4 * π * ρ * W * ℓ / Real.log x := by
      rw [le_div_iff₀ hlogpos]
      calc ρ * (2 * Real.log x) * (3 * A * Q) * Real.log x
          = ρ * (6 * A * (Real.log x ^ 2 * Q)) := by ring
        _ ≤ ρ * (4 * π * W * ℓ) := mul_le_mul_of_nonneg_left h6AQ hρ.le
        _ = 4 * π * ρ * W * ℓ := by ring
    linarith
  have hsum_eq : 16 * π * ρ * W * ℓ / Real.log x =
      12 * π * ρ * W * ℓ / Real.log x + 4 * π * ρ * W * ℓ / Real.log x := by
    field_simp; ring
  rw [hsum_eq]
  exact add_le_add hT1 hT2

/-- **Part 3(b) — Nonatomic General-Measure Logarithmic Rate Unconditional Expected L¹ Risk (`ψ_{nonat}`).**
Combines `CurrentMM.p1_thm_general_memory_upper`, `p1_gm_rate_core_dynamic_beta`, `gmDiscreteEstimator`,
and `clamped_l1_risk_ae` with dynamic `β = 1 / log (N / v)`, achieving unconditional expected L¹
functional recovery at rate `O(1 / log (N / v))` **uniformly** over the entire finite-measure Radon
class `{μ | μ (Icc 0 ρ)ᶜ = 0 ∧ μ.real Set.univ ≤ W}` and every `1`-Lipschitz `f` with `f 0 = 0`. -/
theorem nonat_general_memory_expected_l1_risk
    (a κ ρ s W : ℝ) (hκ : κ ≠ 0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hW : 0 < W)
    (hs : |a| + |κ| * (W / (1 - ρ)) ≤ s) (hs1 : s < 1) :
    let D := (2 / ρ + 1) * (1 + Real.sqrt 2) * (1 + |κ| * (|κ| / (1 - s) + 1) / κ ^ 2)
    ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Icc 0 ρ)ᶜ = 0 → μ.real Set.univ ≤ W →
      ∀ (h : ℕ → ℝ), h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∫ r, r ^ j ∂μ) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ} (_hN : 0 < N) (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        x₀ ≤ (N : ℝ) / v →
        ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 ρ) → f 0 = 0 →
          let Ghat : Ω → ℝ := fun ω =>
            gmDiscreteEstimator a κ ρ s W N v f
              (CurrentMM.observedTaps κ h (fun t => (∑ n, ξ n t ω) / N))
          Integrable (fun ω => |Ghat ω - ∫ r, f r ∂μ|) P ∧
            ∫ ω, |Ghat ω - ∫ r, f r ∂μ| ∂P ≤
              (16 * π * ρ * W * Real.log D + 2 * ρ * W) / Real.log ((N : ℝ) / v) := by
  dsimp only
  set A : ℝ := (1 + |a| + |κ| * (W / (1 - ρ))) / κ ^ 2
  set b : ℝ := |κ| * (|κ| / (1 - s) + 1) / κ ^ 2
  set B : ℝ := (2 / ρ + 1) * (1 + Real.sqrt 2)
  set D : ℝ := B * (1 + b)
  have h1s : 0 < 1 - s := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hB2 : 2 ≤ B := by
    dsimp [B]
    have h0' : 0 < 2 / ρ := by positivity
    have h1 : 1 ≤ 2 / ρ + 1 := by linarith
    have h2 : 2 ≤ 1 + Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    nlinarith
  have hB : 1 ≤ B := by linarith
  have hℓ : 1 / 8 ≤ Real.log (B * (1 + b)) := by
    have hD2 : 2 ≤ B * (1 + b) := by nlinarith
    have := Real.log_le_log (by norm_num) hD2
    have := Real.log_two_gt_d9
    linarith
  obtain ⟨x₀, hx₀pos, hcore⟩ := p1_gm_rate_core_dynamic_beta A b B W ρ hA hb hB hW hρ0 hℓ
  refine ⟨x₀, hx₀pos, fun μ _ hμ hμW h h0 hrec Ω _ P _ {N} hN ξ v hv hind hsub hx f hf hf0 => ?_⟩
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set L : ℕ := Nat.floor (Real.log ((N : ℝ) / v) / (8 * Real.log D))
  set β : ℝ := 1 / Real.log ((N : ℝ) / v)
  set η : ℝ := (1 + |a|) / κ ^ 2 * CurrentMM.gmNoise L β v N
  have hnoise : CurrentMM.gmNoise L β v N =
      Real.sqrt 2 * Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) /
        Real.sqrt ((N : ℝ) / v) := by
    rw [CurrentMM.gmNoise, Real.sqrt_div hNpos.le]
    have h1 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
    have h2 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    field_simp
  have hη0 : 0 ≤ η := by dsimp [η, CurrentMM.gmNoise]; positivity
  have hη_le_Ae : η ≤ A * (Real.sqrt 2 * Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) /
      Real.sqrt ((N : ℝ) / v)) := by
    rw [← hnoise]
    have h1 : (1 + |a|) / κ ^ 2 ≤ A := by
      dsimp [A]
      apply div_le_div_of_nonneg_right _ (sq_nonneg κ)
      have : 0 ≤ |κ| * (W / (1 - ρ)) := by positivity
      linarith
    have hn0 : 0 ≤ CurrentMM.gmNoise L β v N := by rw [CurrentMM.gmNoise]; positivity
    exact mul_le_mul_of_nonneg_right h1 hn0
  obtain ⟨hβ0, hβ1, hcore'⟩ := hcore ((N : ℝ) / v) hx L rfl η hη0
  obtain ⟨he1', hbound⟩ := hcore' hη_le_Ae
  have he1 : CurrentMM.gmNoise L β v N ≤ 1 := by rwa [hnoise]
  have hsμ : |a| + |κ| * (μ.real Set.univ / (1 - ρ)) ≤ s := by
    have : |κ| * (μ.real Set.univ / (1 - ρ)) ≤ |κ| * (W / (1 - ρ)) := by gcongr
    linarith
  have hup := CurrentMM.p1_thm_general_memory_upper a κ ρ s hκ hρ0 hρ1 μ hμ hsμ hs1 h h0 hrec
    L η hη0 P hN ξ v hv hind hsub β hβ0 hβ1 he1
  have hηpos : 0 < η := by
    dsimp [η, CurrentMM.gmNoise]
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le L)
    have harg1 : 1 < 4 * ((L + 1 : ℕ) : ℝ) / β := by
      rw [lt_div_iff₀ hβ0]; nlinarith
    have hlg : 0 < Real.log (4 * ((L + 1 : ℕ) : ℝ) / β) := Real.log_pos harg1
    have h1a : 0 < 1 + |a| := by positivity
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
    positivity
  set G : ℕ := Nat.ceil (2 * L * ρ * W / η) + 1
  set Q : ℕ := Nat.ceil (2 * G * W / η) + 1
  have hG : 0 < G := Nat.succ_pos _
  obtain ⟨k₀, hk₀⟩ := gm_measure_approx_moments ρ W hρ0 hρ1.le hW μ hμ hμW L η hηpos
  let score : (Fin G → Fin (Q + 1)) → (ℕ → ℝ) → ℝ := fun k y' =>
    (range (L + 1)).sup' nonempty_range_add_one (fun i =>
      |∑ j : Fin G, ((k j : ℝ) * (W / Q)) * (gmGridPoint ρ G j) ^ i -
        CurrentMM.deconv a κ y' i|)
  set ybar : Ω → ℕ → ℝ := fun ω =>
    CurrentMM.observedTaps κ h (fun t => (∑ n, ξ n t ω) / N)
  have hscore_eq : ∀ k (ω : Ω) i,
      (∫ r, r ^ i ∂(gmGridMeasure ρ W G Q k)) =
        ∑ j : Fin G, ((k j : ℝ) * (W / Q)) * (gmGridPoint ρ G j) ^ i := fun k ω i =>
    gmGridMeasure_integral hW.le k (continuous_pow i).stronglyMeasurable
  set ghat : Ω → ℝ := fun ω =>
    ∑ j : Fin G, ((finiteArgmin score (ybar ω) j : ℝ) * (W / Q)) * f (gmGridPoint ρ G j)
  have hghat_meas : AEStronglyMeasurable ghat P := by
    have hybar_ae : AEMeasurable ybar P :=
      aemeasurable_observedTaps P κ h ξ (fun n t => (hsub n t).aemeasurable)
    have hsc_m : ∀ k, Measurable (score k) := fun k =>
      Finset.measurable_range_sup'' (fun i _ =>
        continuous_abs.measurable.comp (measurable_const.sub (measurable_deconv a κ i)))
    have hpost : Measurable (fun k : Fin G → Fin (Q + 1) =>
        ∑ j : Fin G, ((k j : ℝ) * (W / Q)) * f (gmGridPoint ρ G j)) :=
      measurable_of_countable _
    exact ((hpost.comp (measurable_finiteArgmin score hsc_m)).comp_aemeasurable hybar_ae).aestronglyMeasurable
  set ε : ℝ := 16 * π * ρ * W * Real.log D / Real.log ((N : ℝ) / v)
  have hlg_nv : 0 < Real.log ((N : ℝ) / v) := by
    have h1 : 1 < 1 / β := (one_lt_div hβ0).mpr hβ1
    dsimp [β] at h1
    rw [one_div_one_div] at h1
    linarith
  have hε0 : 0 ≤ ε := by
    have hD_ge2 : 2 ≤ D := by
      have h1 : 1 ≤ B := hB
      have h2 : 2 ≤ B := hB2
      nlinarith
    have hlgD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    positivity
  have htail : P.real {ω | ¬ |ghat ω - ∫ r, f r ∂μ| ≤ ε} ≤ β := by
    refine le_trans (measureReal_mono ?_) hup
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hall
    apply hω
    set νhat := gmGridMeasure ρ W G Q (finiteArgmin score (ybar ω))
    have hfit : ∀ i < L + 1,
        |∫ r, r ^ i ∂νhat - CurrentMM.deconv a κ (ybar ω) i| ≤
          (range (L + 1)).sup' nonempty_range_add_one
            (fun i => |∫ r, r ^ i ∂μ - CurrentMM.deconv a κ (ybar ω) i|) + η := by
      intro i hi
      have h1 : |∫ r, r ^ i ∂νhat - CurrentMM.deconv a κ (ybar ω) i| ≤
          score (finiteArgmin score (ybar ω)) (ybar ω) := by
        rw [hscore_eq _ ω i]
        exact Finset.le_sup' (fun i' =>
          |∑ j : Fin G, ((finiteArgmin score (ybar ω) j : ℝ) * (W / Q)) * (gmGridPoint ρ G j) ^ i' -
            CurrentMM.deconv a κ (ybar ω) i'|) (Finset.mem_range.mpr hi)
      have h2 : score (finiteArgmin score (ybar ω)) (ybar ω) ≤ score k₀ (ybar ω) :=
        finiteArgmin_spec score (ybar ω) k₀
      have h3 : score k₀ (ybar ω) ≤
          (range (L + 1)).sup' nonempty_range_add_one
            (fun i => |∫ r, r ^ i ∂μ - CurrentMM.deconv a κ (ybar ω) i|) + η := by
        refine Finset.sup'_le _ _ (fun i' hi' => ?_)
        have hi'' := Finset.mem_range.mp hi'
        rw [← hscore_eq k₀ ω i']
        have htri : |∫ r, r ^ i' ∂(gmGridMeasure ρ W G Q k₀) - CurrentMM.deconv a κ (ybar ω) i'| ≤
            |∫ r, r ^ i' ∂(gmGridMeasure ρ W G Q k₀) - ∫ r, r ^ i' ∂μ| +
              |∫ r, r ^ i' ∂μ - CurrentMM.deconv a κ (ybar ω) i'| := by
          have := abs_add_le
            (∫ r, r ^ i' ∂(gmGridMeasure ρ W G Q k₀) - ∫ r, r ^ i' ∂μ)
            (∫ r, r ^ i' ∂μ - CurrentMM.deconv a κ (ybar ω) i')
          simpa using this
        have hsup : |∫ r, r ^ i' ∂μ - CurrentMM.deconv a κ (ybar ω) i'| ≤
            (range (L + 1)).sup' nonempty_range_add_one
              (fun j => |∫ r, r ^ j ∂μ - CurrentMM.deconv a κ (ybar ω) j|) :=
          Finset.le_sup' (fun j => |∫ r, r ^ j ∂μ - CurrentMM.deconv a κ (ybar ω) j|) hi'
        linarith [hk₀ i' hi'']
      exact h1.trans (h2.trans h3)
    let f_ext : ℝ → ℝ := fun r => f (clampVal 0 ρ r)
    have hf_ext_eq : ∀ r ∈ Icc 0 ρ, f_ext r = f r := fun r hr => by
      dsimp [f_ext, clampVal]
      rw [max_eq_right hr.1, min_eq_right hr.2]
    have hf_ext_meas : StronglyMeasurable f_ext :=
      (hf.continuousOn.comp_continuous (continuous_clampVal 0 ρ)
        (clampVal_mem_Icc hρ0.le)).stronglyMeasurable
    have hf_ext_lip : LipschitzOnWith 1 f_ext (Icc 0 ρ) := fun x hx y hy => by
      rw [hf_ext_eq x hx, hf_ext_eq y hy]
      exact hf hx hy
    have hf_ext0 : f_ext 0 = 0 := (hf_ext_eq 0 ⟨le_rfl, hρ0.le⟩).trans hf0
    have hnu_int : ∫ r, f_ext r ∂νhat = ghat ω := by
      rw [gmGridMeasure_integral hW.le _ hf_ext_meas]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [hf_ext_eq _ (gmGridPoint_mem_Icc hρ0.le hG j)])
    have hmu_int : ∫ r, f_ext r ∂μ = ∫ r, f r ∂μ := by
      refine integral_congr_ae ?_
      have hae : ∀ᵐ r ∂μ, r ∈ Icc 0 ρ := by rw [ae_iff]; exact hμ
      filter_upwards [hae] with r hr using hf_ext_eq r hr
    have hbound_μ := hall νhat inferInstance (gmGridMeasure_support hρ0.le hG _)
      hfit f_ext hf_ext_lip hf_ext0
    have hmono_W : CurrentMM.gmBound ρ (μ.real Set.univ) L
        (CurrentMM.gmDelta a κ ρ s (μ.real Set.univ) L (CurrentMM.gmNoise L β v N)) η ≤
        CurrentMM.gmBound ρ W L
          (CurrentMM.gmDelta a κ ρ s W L (CurrentMM.gmNoise L β v N)) η := by
      have hδ : CurrentMM.gmDelta a κ ρ s (μ.real Set.univ) L (CurrentMM.gmNoise L β v N) ≤
          CurrentMM.gmDelta a κ ρ s W L (CurrentMM.gmNoise L β v N) := by
        dsimp [CurrentMM.gmDelta]
        have hn0 : 0 ≤ CurrentMM.gmNoise L β v N := by rw [CurrentMM.gmNoise]; positivity
        have hpow0 : 0 ≤ (1 + |κ| * (|κ| / (1 - s) + 1) / κ ^ 2) ^ L := by positivity
        gcongr
      dsimp [CurrentMM.gmBound]
      have h1 : 0 ≤ ρ * π / (2 * (L + 2)) := by positivity
      have h2 : 0 ≤ ρ * (L + 1) * ((2 / ρ + 1) * (1 + Real.sqrt 2)) ^ L := by positivity
      gcongr
    have hgm_eq : CurrentMM.gmBound ρ W L
        (CurrentMM.gmDelta a κ ρ s W L (CurrentMM.gmNoise L β v N)) η =
        ρ * π / (2 * (L + 2)) * (2 * W + 2 * (A * (Real.sqrt 2 *
          Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) / Real.sqrt ((N : ℝ) / v)) *
          (1 + b) ^ L) + η) +
          ρ * (L + 1) * B ^ L * (2 * (A * (Real.sqrt 2 *
            Real.sqrt (Real.log (4 * ((L + 1 : ℕ) : ℝ) / β)) / Real.sqrt ((N : ℝ) / v)) *
            (1 + b) ^ L) + η) := by
      rw [CurrentMM.gmBound, CurrentMM.gmDelta, ← hnoise]
    rw [hnu_int, hmu_int] at hbound_μ
    exact (hbound_μ.trans hmono_W).trans (hgm_eq.trans_le hbound)
  -- True target lies in `[-(ρ * W), ρ * W]`
  have htarget_mem : ∫ r, f r ∂μ ∈ Icc (-(ρ * W)) (ρ * W) := by
    have hae : ∀ᵐ r ∂μ, r ∈ Icc 0 ρ := by rw [ae_iff]; exact hμ
    have hnorm : ∀ᵐ r ∂μ, ‖f r‖ ≤ ρ := by
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs]
      have hdist := hf.dist_le_mul r hr 0 ⟨le_rfl, hρ0.le⟩
      simp only [Real.dist_eq, hf0, sub_zero, NNReal.coe_one, one_mul] at hdist
      exact hdist.trans (by rw [abs_of_nonneg hr.1]; exact hr.2)
    have hbd := norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs] at hbd
    have hW_bd : ρ * μ.real Set.univ ≤ ρ * W := mul_le_mul_of_nonneg_left hμW hρ0.le
    exact abs_le.mp (hbd.trans hW_bd)
  obtain ⟨hInt, hrisk⟩ := clamped_l1_risk_ae P hghat_meas htarget_mem hε0 hβ0.le htail
  have hclamp_eq : (fun ω => clampVal (-(ρ * W)) (ρ * W) (ghat ω)) =
      (fun ω => gmDiscreteEstimator a κ ρ s W N v f (ybar ω)) := rfl
  rw [hclamp_eq] at hInt hrisk
  refine ⟨hInt, hrisk.trans_eq ?_⟩
  dsimp [ε, β, D, B, b]
  ring

end NonatGeneralMemoryL1

/-! ## Part 3(c): Matched Pinsker / Le Cam Expected L¹ Minimax Lower Bounds -/

section PinskerLeCamLower

/-- **Pinsker / Le Cam two-point expected-L¹ minimax lower bound.**
For any two probability laws `P₀, P₁` on `Ω` satisfying `KL(P₀ ‖ P₁) ≤ c` (`c ≥ 0`), any real
functionals `G₀, G₁ : ℝ`, and any measurable estimator `ghat : Ω → ℝ` whose absolute errors are
integrable under `P₀` and `P₁`,
`(|G₁ - G₀| / 4) * (1 - √(c / 2)) ≤ max (∫ ω, |ghat ω - G₀| ∂P₀) (∫ ω, |ghat ω - G₁| ∂P₁)`. -/
theorem pinsker_leCam_l1_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (G₀ G₁ c : ℝ) (hc : 0 ≤ c) (hkl : klDiv P₀ P₁ ≤ ENNReal.ofReal c)
    (ghat : Ω → ℝ) (hmeas : Measurable ghat)
    (hint₀ : Integrable (fun ω => |ghat ω - G₀|) P₀)
    (hint₁ : Integrable (fun ω => |ghat ω - G₁|) P₁) :
    (|G₁ - G₀| / 4) * (1 - Real.sqrt (c / 2)) ≤
      max (∫ ω, |ghat ω - G₀| ∂P₀) (∫ ω, |ghat ω - G₁| ∂P₁) := by
  let Δ : ℝ := |G₁ - G₀| / 2
  have hΔ0 : 0 ≤ Δ := by positivity
  let A : Set Ω := {ω | Δ ≤ |ghat ω - G₀|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hmeas.sub_const G₀))
  have hm₀ : Δ * P₀.real A ≤ ∫ ω, |ghat ω - G₀| ∂P₀ := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg (ghat ω - G₀))
      hint₀ Δ
    simpa [A, Measure.real] using hmul
  have hm₁ : Δ * P₁.real Aᶜ ≤ ∫ ω, |ghat ω - G₁| ∂P₁ := by
    have hsub : Aᶜ ⊆ {ω | Δ ≤ |ghat ω - G₁|} := by
      intro ω hω
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      simp only [Set.mem_ofPred_eq]
      have htri : |G₁ - G₀| ≤ |ghat ω - G₀| + |ghat ω - G₁| := by
        calc |G₁ - G₀| = |(ghat ω - G₀) - (ghat ω - G₁)| := by ring_nf
          _ ≤ |ghat ω - G₀| + |ghat ω - G₁| := abs_sub _ _
      have hΔ_eq : 2 * Δ = |G₁ - G₀| := by dsimp [Δ]; ring
      linarith
    have hmono : P₁.real Aᶜ ≤ P₁.real {ω | Δ ≤ |ghat ω - G₁|} := measureReal_mono hsub
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg (ghat ω - G₁))
      hint₁ Δ
    have hmul' : Δ * P₁.real {ω | Δ ≤ |ghat ω - G₁|} ≤ ∫ ω, |ghat ω - G₁| ∂P₁ := by
      simpa [Measure.real] using hmul
    exact (mul_le_mul_of_nonneg_left hmono hΔ0).trans hmul'
  have hmax : Δ * max (P₀.real A) (P₁.real Aᶜ) ≤
      max (∫ ω, |ghat ω - G₀| ∂P₀) (∫ ω, |ghat ω - G₁| ∂P₁) := by
    rcases max_cases (P₀.real A) (P₁.real Aᶜ) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hm₀.trans (le_max_left _ _)
    · rw [hm]; exact hm₁.trans (le_max_right _ _)
  have hworst := CurrentMM.p1_worst_error_ge P₀ P₁ hA_meas c hc hkl
  have hstep := mul_le_mul_of_nonneg_left hworst hΔ0
  refine le_trans (le_of_eq ?_) (hstep.trans hmax)
  dsimp [Δ]
  ring

/-- **Repeated Gaussian observation L¹ Le Cam lower bound.** -/
theorem pinsker_leCam_repeated_gaussian_l1_lower_bound
    (N T : ℕ) (h h' : ℕ → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0)
    (G₀ G₁ : ℝ) (ghat : CurrentMM.ObservationRecord (N * T) → ℝ) (hmeas : Measurable ghat)
    (hint₀ : Integrable (fun y => |ghat y - G₀|)
      (CurrentMM.gaussianRecordLaw (N * T) (CurrentMM.p1RepeatedMean N T h) variance))
    (hint₁ : Integrable (fun y => |ghat y - G₁|)
      (CurrentMM.gaussianRecordLaw (N * T) (CurrentMM.p1RepeatedMean N T h') variance)) :
    (|G₁ - G₀| / 4) * (1 - Real.sqrt ((N : ℝ) * (∑ t ∈ range T, (h t - h' t) ^ 2) /
        (4 * (variance : ℝ)))) ≤
      max (∫ y, |ghat y - G₀| ∂(CurrentMM.gaussianRecordLaw (N * T) (CurrentMM.p1RepeatedMean N T h) variance))
        (∫ y, |ghat y - G₁| ∂(CurrentMM.gaussianRecordLaw (N * T) (CurrentMM.p1RepeatedMean N T h') variance)) := by
  let P₀ := CurrentMM.gaussianRecordLaw (N * T) (CurrentMM.p1RepeatedMean N T h) variance
  let P₁ := CurrentMM.gaussianRecordLaw (N * T) (CurrentMM.p1RepeatedMean N T h') variance
  let c : ℝ := (N : ℝ) * (∑ t ∈ range T, (h t - h' t) ^ 2) / (2 * (variance : ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hkl : klDiv P₀ P₁ ≤ ENNReal.ofReal c := by
    rw [show klDiv P₀ P₁ = ENNReal.ofReal c from CurrentMM.p1_repeated_record_kl N T h h' variance hv]
  have hdiv : c / 2 = (N : ℝ) * (∑ t ∈ range T, (h t - h' t) ^ 2) / (4 * (variance : ℝ)) := by
    dsimp [c]; ring
  rw [← hdiv]
  exact pinsker_leCam_l1_lower_bound P₀ P₁ G₀ G₁ c hc hkl ghat hmeas hint₀ hint₁

/-- **Moment-matched K-cohort L¹ Le Cam minimax lower bound (`(Δη)^{2K-1}` divergence barrier).**
Two cohort populations matching all kernel moments `< nmatch` with spacing `d` have impulse-response
KL bounded by `N T (2 W 2^T d^nmatch C_T)^2 / (2 σ^2)`, yielding an explicit non-asymptotic
expected-L¹ lower bound `(|G₁ - G₀|/4)(1 - √(KL/2))` for every measurable estimator `ghat`. -/
theorem kcohort_matched_l1_leCam_lower_bound
    {n0 n1 : ℕ} (a κ c d W H : ℝ) (nmatch N T : ℕ)
    (q rate s : Fin n0 → ℝ) (q' rate' s' : Fin n1 → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ 1) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hr : ∀ i, 1 - rate i = c + d * s i) (hr' : ∀ i, 1 - rate' i = c + d * s' i)
    (hs : ∀ i, |s i| ≤ 1) (hs' : ∀ i, |s' i| ≤ 1)
    (hw : ∀ i, 0 ≤ q i * rate i) (hw' : ∀ i, 0 ≤ q' i * rate' i)
    (hW0 : ∑ i, q i * rate i ≤ W) (hW1 : ∑ i, q' i * rate' i ≤ W)
    (hmom : ∀ j < nmatch, CurrentMM.mgMoment univ (fun i => q i * rate i) s j =
      CurrentMM.mgMoment univ (fun i => q' i * rate' i) s' j)
    (hh' : ∀ t, t < T → |CurrentMM.actualCohortImpulse a κ q' rate' t| ≤ H)
    (G₀ G₁ : ℝ) (ghat : CurrentMM.ObservationRecord (N * T) → ℝ) (hmeas : Measurable ghat)
    (hint₀ : Integrable (fun y => |ghat y - G₀|)
      (CurrentMM.gaussianRecordLaw (N * T)
        (CurrentMM.p1RepeatedMean N T (CurrentMM.actualCohortImpulse a κ q rate)) variance))
    (hint₁ : Integrable (fun y => |ghat y - G₁|)
      (CurrentMM.gaussianRecordLaw (N * T)
        (CurrentMM.p1RepeatedMean N T (CurrentMM.actualCohortImpulse a κ q' rate')) variance)) :
    (|G₁ - G₀| / 4) *
        (1 - Real.sqrt ((N : ℝ) * T * ((2 * W * 2 ^ T * d ^ nmatch) *
          CurrentMM.p1GapConst a |κ| W H T) ^ 2 / (4 * (variance : ℝ)))) ≤
      max
        (∫ y, |ghat y - G₀| ∂(CurrentMM.gaussianRecordLaw (N * T)
          (CurrentMM.p1RepeatedMean N T (CurrentMM.actualCohortImpulse a κ q rate)) variance))
        (∫ y, |ghat y - G₁| ∂(CurrentMM.gaussianRecordLaw (N * T)
          (CurrentMM.p1RepeatedMean N T (CurrentMM.actualCohortImpulse a κ q' rate')) variance)) := by
  let h := CurrentMM.actualCohortImpulse a κ q rate
  let h' := CurrentMM.actualCohortImpulse a κ q' rate'
  let eps : ℝ := 2 * W * 2 ^ T * d ^ nmatch
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hK0 : 0 ≤ |κ| := abs_nonneg κ
  have hgapT := CurrentMM.p1_impulse_gap_finite_horizon a κ W H eps
    (CurrentMM.cohortKernel q rate) (CurrentMM.cohortKernel q' rate') h h' T hW hH heps
    (CurrentMM.p1_impulse_zero a κ q rate) (CurrentMM.p1_impulse_zero a κ q' rate')
    (CurrentMM.p1_impulse_closed_loop_recursion a κ q rate)
    (CurrentMM.p1_impulse_closed_loop_recursion a κ q' rate')
    (fun j => by
      rw [CurrentMM.p1_cohortKernel_eq_mgKernel q rate s c d hr]
      exact CurrentMM.p1_mg_kernel_abs_le univ _ s c d W j hc hd hcd (fun i _ => hw i)
        (fun i _ => hs i) hW0)
    hh'
    (fun j hj => by
      rw [CurrentMM.p1_cohortKernel_eq_mgKernel q rate s c d hr,
        CurrentMM.p1_cohortKernel_eq_mgKernel q' rate' s' c d hr']
      exact CurrentMM.p1_mg_kernel_gap_uniform univ univ _ s _ s' c d W nmatch T hc hd hcd
        (fun i _ => hw i) (fun i _ => hw' i) (fun i _ => hs i) (fun i _ => hs' i) hW0 hW1 hmom j hj)
  have hCT : ∀ t, t < T → |h t - h' t| ≤ eps * CurrentMM.p1GapConst a |κ| W H T := by
    intro t ht
    have hmono : ∀ u v, u ≤ v → CurrentMM.p1GapConst a |κ| W H u ≤
        CurrentMM.p1GapConst a |κ| W H v := by
      intro u v huv
      induction v with
      | zero => have : u = 0 := by omega
                subst this; exact le_rfl
      | succ v ihv =>
        rcases Nat.lt_or_ge u (v + 1) with h1 | h1
        · exact le_trans (ihv (by omega)) (CurrentMM.p1GapConst_mono a |κ| W H hK0 hW hH v)
        · have : u = v + 1 := by omega
          subst this; exact le_rfl
    exact le_trans (hgapT t ht) (mul_le_mul_of_nonneg_left (hmono t T ht.le) heps)
  have hsq : ∑ t ∈ range T, (h t - h' t) ^ 2 ≤
      T * (eps * CurrentMM.p1GapConst a |κ| W H T) ^ 2 := by
    calc ∑ t ∈ range T, (h t - h' t) ^ 2
        ≤ ∑ _t ∈ range T, (eps * CurrentMM.p1GapConst a |κ| W H T) ^ 2 := by
          refine sum_le_sum (fun t ht => ?_)
          have := hCT t (mem_range.mp ht)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = T * (eps * CurrentMM.p1GapConst a |κ| W H T) ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]
  have hbase := pinsker_leCam_repeated_gaussian_l1_lower_bound N T h h' variance hv G₀ G₁ ghat hmeas
    hint₀ hint₁
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hvpos : 0 < (variance : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_le : Real.sqrt ((N : ℝ) * (∑ t ∈ range T, (h t - h' t) ^ 2) / (4 * (variance : ℝ))) ≤
      Real.sqrt ((N : ℝ) * T * (eps * CurrentMM.p1GapConst a |κ| W H T) ^ 2 /
        (4 * (variance : ℝ))) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hN0]
  have hG01 : 0 ≤ |G₁ - G₀| / 4 := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hsqrt_le 1) hG01) hbase

end PinskerLeCamLower

end Paper1Revision102
