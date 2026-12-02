import PublicationRevision53a
import CurrentProofs.Paper1Pinsker

/-!
# Paper 1, revision 53b: Supplement Theorem S15.1 (`n:dual`) end to end

Item 2 of round 53. The three probability inputs that `Paper1Revision4.dual_end_to_end` took as hypotheses (the
one-step Gaussian divergence, the chain rule over the record, and Pinsker's inequality) are now proved:
the chain rule and the one-step divergence come from `PublicationRevision53a` (built on Mathlib's
`klDiv_compProd_eq_add` and the integral form `klDiv_compProd_right_eq_lintegral` proved there), the
Gaussian divergence from `CurrentMM.gaussian_equal_variance_kl`, and Pinsker from
`CurrentMM.p1_test_error_kl_lower_bound_general` (`CurrentProofs.Paper1Pinsker`).

The model. The record is the observed initial information (law `μ0`, common to both models) followed by
(probe, price) pairs. Given the history `h_t`, the probe `v_{t+1}` is drawn from a common predictable policy
`ρ_t(h_t)` (any Markov kernel; a deterministic policy is `Kernel.deterministic`), and the price is
`x_{t+1} = b_t(h_t) + κ (F_t(h_t) + v_{t+1}) + ε_{t+1}` with `ε` i.i.d. `N(0, σ²)`. Here `b_t` is the common known part
of the mean (in the paper `a x_t`) and `F_t`, `F'_t` are the two causal aggregate flow maps (any measurable
functions of the history).

* `klDiv_probeStep`, `klDiv_probeLaw`, `klDiv_probeLaw_gaussian`: the chain rule with probes.
* `probeLaw_forecast_error(_true)`: excess forecast error, for any news with mean zero and variance `σ²`.
* `mixture_regret`: the Bayesian-mixture regret bound for any (countable) family.
* `kl_lower_bound_randomized_test`: Pinsker's bound for randomized tests (by adjoining an independent uniform
  randomization, which leaves the divergence unchanged: `klDiv_compProd_left`).
* `excessV_eq_full_record`: `V_t` is an expectation under the law of the whole record (`integral_trunc`).
* **`thm_S15_1`**: the theorem as stated (finite `V_t`); `thm_S15_1_ennreal`: parts (i)--(iii) in `ℝ≥0∞` with no
  finiteness assumption; `thm_S15_1_bounded`: the KL identity when the flow gaps are bounded.
-/

namespace Paper1Revision53b

open MeasureTheory ProbabilityTheory InformationTheory Paper1Revision53a
open scoped ENNReal NNReal

noncomputable section

variable {I : Type} [MeasurableSpace I]

/-- The price kernel: given the history `h` and the current probe `v`, the price is
`b h + κ (F h + v) + ε`, `ε ∼ ν`. -/
def priceKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ) {t : ℕ}
    (b F : Hist I (ℝ × ℝ) t → ℝ) (hb : Measurable b) (hF : Measurable F) :
    Kernel (Hist I (ℝ × ℝ) t × ℝ) ℝ :=
  locKernel ν (fun p => b p.1 + κc * (F p.1 + p.2))
    ((hb.comp measurable_fst).add (measurable_const.mul ((hF.comp measurable_fst).add measurable_snd)))

/-- Evaluation of the price kernel. -/
theorem priceKernel_apply (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ) {t : ℕ}
    (b F : Hist I (ℝ × ℝ) t → ℝ) (hb : Measurable b) (hF : Measurable F) (h : Hist I (ℝ × ℝ) t)
    (v : ℝ) : priceKernel ν κc b F hb hF (h, v) = ν.map (fun e => (b h + κc * (F h + v)) + e) := rfl

instance priceKernel_isMarkovKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ) {t : ℕ}
    (b F : Hist I (ℝ × ℝ) t → ℝ) (hb : Measurable b) (hF : Measurable F) :
    IsMarkovKernel (priceKernel ν κc b F hb hF) := by
  unfold priceKernel
  infer_instance

/-- The law of the record of probes and prices. -/
def probeLaw (μ0 : Measure I) (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ)
    (b F : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) :
    (t : ℕ) → Measure (Hist I (ℝ × ℝ) t) :=
  recLaw μ0 (fun t => ρ t ⊗ₖ priceKernel ν κc (b t) (F t) (hb t) (hF t))

instance probeLaw_isProbabilityMeasure (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (κc : ℝ) (b F : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ)
    (hb : ∀ t, Measurable (b t)) (hF : ∀ t, Measurable (F t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (t : ℕ) :
    IsProbabilityMeasure (probeLaw μ0 ν κc b F hb hF ρ t) := by
  unfold probeLaw
  infer_instance

/-- One more period of the record: probe, then price. -/
theorem probeLaw_succ (μ0 : Measure I) (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ)
    (b F : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) (t : ℕ) :
    probeLaw μ0 ν κc b F hb hF ρ (t + 1) =
      probeLaw μ0 ν κc b F hb hF ρ t ⊗ₘ (ρ t ⊗ₖ priceKernel ν κc (b t) (F t) (hb t) (hF t)) :=
  rfl

/-- **One-step divergence with a common probe policy.** Given the history `h`, the joint laws of
(probe, price) under `F` and `F'` differ by `D(κ (F h - F' h))`: the common probe law contributes nothing. -/
theorem klDiv_probeStep (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ) {t : ℕ}
    (b F F' : Hist I (ℝ × ℝ) t → ℝ) (hb : Measurable b) (hF : Measurable F)
    (hF' : Measurable F') (ρ : Kernel (Hist I (ℝ × ℝ) t) ℝ) [IsMarkovKernel ρ]
    (h : Hist I (ℝ × ℝ) t) :
    klDiv ((ρ ⊗ₖ priceKernel ν κc b F hb hF) h) ((ρ ⊗ₖ priceKernel ν κc b F' hb hF') h) =
      locDiv ν (κc * (F h - F' h)) := by
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR,
    klDiv_compProd_right_eq_lintegral]
  have hc : ∀ v, klDiv ((priceKernel ν κc b F hb hF).sectR h v)
      ((priceKernel ν κc b F' hb hF').sectR h v) = locDiv ν (κc * (F h - F' h)) := by
    intro v
    rw [Kernel.sectR_apply, Kernel.sectR_apply, priceKernel_apply, priceKernel_apply, klDiv_shift]
    congr 1
    ring
  simp_rw [hc]
  rw [lintegral_const, measure_univ, mul_one]

/-- **Chain rule with probes** (any news law): `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t} D(κ (F_t - F'_t))`. -/
theorem klDiv_probeLaw (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ)
    (hb : ∀ t, Measurable (b t)) (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) :
    klDiv (probeLaw μ0 ν κc b F hb hF ρ T) (probeLaw μ0 ν κc b F' hb hF' ρ T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, locDiv ν (κc * (F t h - F' t h)) ∂(probeLaw μ0 ν κc b F hb hF ρ t) := by
  unfold probeLaw
  rw [klDiv_recLaw, klDiv_self, zero_add]
  refine Finset.sum_congr rfl fun t _ => lintegral_congr fun h => ?_
  exact klDiv_probeStep ν κc (b t) (F t) (F' t) (hb t) (hF t) (hF' t) (ρ t) h

/-- **Chain rule with probes, Gaussian news**: `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t}[κ² (F_t - F'_t)²/(2σ²)]`. -/
theorem klDiv_probeLaw_gaussian (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ)
    (hb : ∀ t, Measurable (b t)) (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) :
    klDiv (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T)
        (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2 / (2 * (σ2 : ℝ)))
        ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t) := by
  rw [klDiv_probeLaw]
  refine Finset.sum_congr rfl fun t _ => lintegral_congr fun h => ?_
  exact locDiv_gaussian σ2 hσ _

/-- **Excess forecast error with probes.** Under the true law, forecasting `x_{t+1}` by the alternative
conditional mean `b_t + κ (F' + v_{t+1})` has expected squared error `σ² + E (κ (F_t - F'))²`. -/
theorem probeLaw_forecast_error (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (σ2 : ℝ) (hint : Integrable (fun e : ℝ => e ^ 2) ν)
    (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2) (hσ : 0 ≤ σ2) (κc : ℝ)
    (b F : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (t : ℕ) (F' : Hist I (ℝ × ℝ) t → ℝ) (hF' : Measurable F') :
    ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F' p.1 + p.2.1))) ^ 2)
        ∂(probeLaw μ0 ν κc b F hb hF ρ (t + 1)) =
      ENNReal.ofReal σ2 + ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' h)) ^ 2)
        ∂(probeLaw μ0 ν κc b F hb hF ρ t) := by
  have hbt := hb t
  have hFt := hF t
  rw [probeLaw_succ, Measure.lintegral_compProd (by fun_prop)]
  have hinner : ∀ h : Hist I (ℝ × ℝ) t,
      ∫⁻ q, ENNReal.ofReal ((q.2 - (b t h + κc * (F' h + q.1))) ^ 2)
        ∂((ρ t ⊗ₖ priceKernel ν κc (b t) (F t) (hb t) (hF t)) h) =
      ENNReal.ofReal ((κc * (F t h - F' h)) ^ 2) + ENNReal.ofReal σ2 := by
    intro h
    rw [Kernel.compProd_apply_eq_compProd_sectR, Measure.lintegral_compProd (by fun_prop)]
    have hv : ∀ v : ℝ, ∫⁻ x, ENNReal.ofReal ((x - (b t h + κc * (F' h + v))) ^ 2)
        ∂((priceKernel ν κc (b t) (F t) (hb t) (hF t)).sectR h v) =
        ENNReal.ofReal ((κc * (F t h - F' h)) ^ 2) + ENNReal.ofReal σ2 := by
      intro v
      rw [Kernel.sectR_apply, priceKernel_apply, lintegral_map (by fun_prop) (measurable_const_add _)]
      refine (lintegral_congr fun e => ?_).trans
        ((lintegral_sq_affine_news ν σ2 hint h1 h2 (κc * (F t h - F' h)) 1).trans ?_)
      · congr 1
        ring
      · rw [one_pow, one_mul, ENNReal.ofReal_add (sq_nonneg _) hσ]
    simp_rw [hv]
    rw [lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, add_comm]

/-- The true conditional mean has expected squared error `σ²`. -/
theorem probeLaw_forecast_error_true (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (σ2 : ℝ) (hint : Integrable (fun e : ℝ => e ^ 2) ν)
    (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2) (hσ : 0 ≤ σ2) (κc : ℝ)
    (b F : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (t : ℕ) :
    ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2)
        ∂(probeLaw μ0 ν κc b F hb hF ρ (t + 1)) = ENNReal.ofReal σ2 := by
  rw [probeLaw_forecast_error μ0 ν σ2 hint h1 h2 hσ κc b F hb hF ρ t (F t) (hF t)]
  simp

/-- **Bayesian mixture regret.** For any family of candidate densities `p_i` (evaluated on the observed path)
with prior weights `π_i ≥ 0`, if the mixture `q = ∑' π_i p_i` converges and the true candidate `j` has `π_j > 0` and
`p_j > 0`, then `log p_j - log q ≤ log (1/π_j)`. -/
theorem mixture_regret {ι : Type*} (π p : ι → ℝ) (j : ι) (hπ : ∀ i, 0 ≤ π i)
    (hp : ∀ i, 0 ≤ p i) (hsum : Summable fun i => π i * p i) (hπj : 0 < π j) (hpj : 0 < p j) :
    Real.log (p j) - Real.log (∑' i, π i * p i) ≤ Real.log (1 / π j) := by
  have hle : π j * p j ≤ ∑' i, π i * p i :=
    hsum.le_tsum j (fun i _ => mul_nonneg (hπ i) (hp i))
  have hpos : 0 < π j * p j := mul_pos hπj hpj
  have hlog : Real.log (π j * p j) ≤ Real.log (∑' i, π i * p i) := Real.log_le_log hpos hle
  rw [Real.log_mul hπj.ne' hpj.ne'] at hlog
  rw [one_div, Real.log_inv]
  linarith

/-- `V_t = κ² E_P[(F(h_t) - F'(h_t))²]`, the expectation taken under the law `P t` of the history `h_t`. -/
def excessV (P : (t : ℕ) → Measure (Hist I (ℝ × ℝ) t)) (κc : ℝ)
    (F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (t : ℕ) : ℝ :=
  κc ^ 2 * ∫ h, (F t h - F' t h) ^ 2 ∂(P t)

/-- `Λ_T = σ^{-2} ∑_{t<T} V_t`. -/
def snr (σ2 : ℝ) (V : ℕ → ℝ) (T : ℕ) : ℝ := σ2⁻¹ * ∑ t ∈ Finset.range T, V t

/-- `V_t ≥ 0`. -/
theorem excessV_nonneg (P : (t : ℕ) → Measure (Hist I (ℝ × ℝ) t)) (κc : ℝ)
    (F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (t : ℕ) : 0 ≤ excessV P κc F F' t :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- With a finite `V_t`, the expected squared mean gap `E (κ (F - F'))²` equals `V_t`. -/
theorem lintegral_gap_eq_excessV (P : (t : ℕ) → Measure (Hist I (ℝ × ℝ) t)) (κc : ℝ)
    (F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (t : ℕ)
    (hint : Integrable (fun h => (F t h - F' t h) ^ 2) (P t)) :
    ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2) ∂(P t) =
      ENNReal.ofReal (excessV P κc F F' t) := by
  have hi : Integrable (fun h => (κc * (F t h - F' t h)) ^ 2) (P t) := by
    refine (hint.const_mul (κc ^ 2)).congr (ae_of_all _ fun h => ?_)
    simp only
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun h => sq_nonneg _)]
  congr 1
  unfold excessV
  rw [← integral_const_mul]
  congr 1
  funext h
  ring

/-- `V_t` is an expectation under the law of the whole record: for any later horizon `t + k`,
`V_t = κ² E_{P_{t+k}}[(F_t(h_t) - F'_t(h_t))²]`, with `h_t` the first `t` periods of the record. -/
theorem excessV_eq_full_record (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ)
    (hb : ∀ t, Measurable (b t)) (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (t k : ℕ) :
    excessV (probeLaw μ0 ν κc b F hb hF ρ) κc F F' t =
      κc ^ 2 * ∫ h, (F t (trunc t k h) - F' t (trunc t k h)) ^ 2
        ∂(probeLaw μ0 ν κc b F hb hF ρ (t + k)) := by
  unfold excessV
  congr 1
  exact (integral_trunc μ0 _ t k (fun h => (F t h - F' t h) ^ 2)
    (((hF t).sub (hF' t)).pow_const 2)).symm

/-- Part (i) of S15.1: `V_t` is the exact excess mean squared error of forecasting `x_{t+1}` with the
alternative conditional mean under the true law, and the true conditional mean has error `σ²`. -/
theorem S15_1_excess (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (κc : ℝ)
    (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (t : ℕ)
    (hint : Integrable (fun h => (F t h - F' t h) ^ 2)
      (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t)) :
    ∫ p, (p.2.2 - (b t p.1 + κc * (F' t p.1 + p.2.1))) ^ 2
        ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ (t + 1)) =
      ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2
        ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ (t + 1)) +
      excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F' t ∧
    ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2
        ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ (t + 1)) = σ2 := by
  obtain ⟨hG1, hG2, hG3⟩ := gaussian_news_moments σ2
  have hbt := hb t
  have hFt := hF t
  have hF't := hF' t
  have htrue : ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2
      ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ (t + 1)) = σ2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
      (Measurable.aestronglyMeasurable (by fun_prop)),
      probeLaw_forecast_error_true μ0 (gaussianReal 0 σ2) σ2 hG1 hG2 hG3 σ2.2 κc b F hb hF ρ t,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg σ2)]
  refine ⟨?_, htrue⟩
  rw [htrue, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
      (Measurable.aestronglyMeasurable (by fun_prop)),
    probeLaw_forecast_error μ0 (gaussianReal 0 σ2) σ2 hG1 hG2 hG3 σ2.2 κc b F hb hF ρ t (F' t)
      (hF' t),
    lintegral_gap_eq_excessV _ κc F F' t hint,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (NNReal.coe_nonneg σ2),
    ENNReal.toReal_ofReal (excessV_nonneg _ κc F F' t)]

/-- Part (ii) of S15.1: `KL(P_T ‖ P'_T) = Λ_T / 2`. -/
theorem S15_1_kl (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ)
    (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (F t h - F' t h) ^ 2)
      (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t)) :
    klDiv (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T)
        (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) =
      ENNReal.ofReal (snr σ2 (excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F') T / 2) := by
  rw [klDiv_probeLaw_gaussian μ0 σ2 hσ κc b F F' hb hF hF' ρ T]
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne σ2.2 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  have hterm : ∀ t ∈ Finset.range T,
      ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2 / (2 * (σ2 : ℝ)))
        ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t) =
      ENNReal.ofReal (excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F' t /
        (2 * (σ2 : ℝ))) := by
    intro t ht
    have hsplit : ∀ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2 / (2 * (σ2 : ℝ))) =
        ENNReal.ofReal ((2 * (σ2 : ℝ))⁻¹) * ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2) := by
      intro h
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gap_eq_excessV _ κc F F' t (hint t (Finset.mem_range.mp ht)),
      ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    div_nonneg (excessV_nonneg _ κc F F' t) (by positivity))]
  congr 1
  unfold snr
  rw [← Finset.sum_div]
  field_simp

/-- Part (iii) of S15.1: both testing errors below `1/4` force `Λ_T > 1`. -/
theorem S15_1_test (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ)
    (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (F t h - F' t h) ^ 2)
      (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t))
    (A : Set (Hist I (ℝ × ℝ) T)) (hA : MeasurableSet A)
    (hα : (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T).real A < 1 / 4)
    (hβ : (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T).real Aᶜ < 1 / 4) :
    1 < snr σ2 (excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F') T := by
  set α := (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T).real A with hαdef
  set β := (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T).real Aᶜ with hβdef
  have hα0 : 0 ≤ α := measureReal_nonneg
  have hβ0 : 0 ≤ β := measureReal_nonneg
  have hpin := CurrentMM.p1_test_error_kl_lower_bound_general
    (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T)
    (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) hA α β (by linarith) le_rfl le_rfl
  rw [S15_1_kl μ0 σ2 hσ κc b F F' hb hF hF' ρ T hint, ENNReal.ofReal_le_ofReal_iff'] at hpin
  have h1 : (1 : ℝ) / 2 < 1 - α - β := by linarith
  have h2 : (1 : ℝ) / 2 < 2 * (1 - α - β) ^ 2 := by nlinarith
  rcases hpin with hpin | hpin
  · linarith
  · linarith

/-- The uniform law on `(0, 1]`, used to randomize a test. -/
def unifU : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance unifU_isProbabilityMeasure : IsProbabilityMeasure unifU :=
  ⟨by simp [unifU, Real.volume_Ioc]⟩

theorem unifU_Iio (c : ℝ) (h1 : c ≤ 1) : unifU (Set.Iio c) = ENNReal.ofReal c := by
  rw [unifU, Measure.restrict_apply measurableSet_Iio]
  have hset : Set.Iio c ∩ Set.Ioc 0 1 = Set.Ioo 0 c := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨hu, hu0, _⟩
      exact ⟨hu0, hu⟩
    · rintro ⟨hu0, hu⟩
      exact ⟨hu, hu0, by linarith⟩
  rw [hset, Real.volume_Ioo, sub_zero]

theorem integrable_of_unit {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω) [IsFiniteMeasure R]
    (φ : Ω → ℝ) (hφ : Measurable φ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1) :
    Integrable φ R :=
  (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 ω)]
    exact hφ1 ω)

/-- **Pinsker for randomized tests.** If a randomized test `φ` (values in `[0, 1]`, the probability of rejecting)
has errors `∫ φ dP ≤ a` and `∫ (1 - φ) dQ ≤ b` with `a + b ≤ 1`, then `KL(P ‖ Q) ≥ 2 (1 - a - b)²`. -/
theorem kl_lower_bound_randomized_test {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (φ : Ω → ℝ) (hφ : Measurable φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1) (a b : ℝ) (hab : a + b ≤ 1)
    (ha : ∫ ω, φ ω ∂P ≤ a) (hb : ∫ ω, (1 - φ ω) ∂Q ≤ b) :
    ENNReal.ofReal (2 * (1 - a - b) ^ 2) ≤ klDiv P Q := by
  have hA : MeasurableSet {p : Ω × ℝ | p.2 < φ p.1} :=
    measurableSet_lt measurable_snd (hφ.comp measurable_fst)
  have hprob : ∀ (R : Measure Ω) [IsProbabilityMeasure R],
      (R.prod unifU).real {p : Ω × ℝ | p.2 < φ p.1} = ∫ ω, φ ω ∂R := by
    intro R _
    rw [measureReal_def, Measure.prod_apply hA]
    have hsec : ∀ ω, unifU (Prod.mk ω ⁻¹' {p : Ω × ℝ | p.2 < φ p.1}) = ENNReal.ofReal (φ ω) :=
      fun ω => unifU_Iio _ (hφ1 ω)
    simp_rw [hsec]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_unit R φ hφ hφ0 hφ1)
      (ae_of_all _ hφ0), ENNReal.toReal_ofReal (integral_nonneg hφ0)]
  have hKL : klDiv (P.prod unifU) (Q.prod unifU) = klDiv P Q := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  have hPA : (P.prod unifU).real {p : Ω × ℝ | p.2 < φ p.1} ≤ a := by
    rw [hprob P]
    exact ha
  have hQA : (Q.prod unifU).real {p : Ω × ℝ | p.2 < φ p.1}ᶜ ≤ b := by
    rw [measureReal_compl hA, hprob Q, probReal_univ]
    have h1 : ∫ ω, (1 - φ ω) ∂Q = 1 - ∫ ω, φ ω ∂Q := by
      rw [integral_sub (integrable_const _) (integrable_of_unit Q φ hφ hφ0 hφ1), integral_const]
      simp
    linarith
  rw [← hKL]
  exact CurrentMM.p1_test_error_kl_lower_bound_general _ _ hA a b hab hPA hQA

/-- Part (iii) of S15.1 for randomized tests: a test that rejects with probability `φ(x) ∈ [0, 1]` and has both
error probabilities below `1/4` forces `Λ_T > 1`. -/
theorem S15_1_test_randomized (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (F t h - F' t h) ^ 2)
      (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t))
    (φ : Hist I (ℝ × ℝ) T → ℝ) (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hα : ∫ x, φ x ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T) < 1 / 4)
    (hβ : ∫ x, (1 - φ x) ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) < 1 / 4) :
    1 < snr σ2 (excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F') T := by
  have hα0 : 0 ≤ ∫ x, φ x ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T) :=
    integral_nonneg hφ0
  have hβ0 : 0 ≤ ∫ x, (1 - φ x) ∂(probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) :=
    integral_nonneg fun x => sub_nonneg.mpr (hφ1 x)
  have hpin := kl_lower_bound_randomized_test
    (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T)
    (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) φ hφ hφ0 hφ1 _ _ (by linarith) le_rfl le_rfl
  rw [S15_1_kl μ0 σ2 hσ κc b F F' hb hF hF' ρ T hint, ENNReal.ofReal_le_ofReal_iff'] at hpin
  rcases hpin with hpin | hpin
  · nlinarith
  · nlinarith

/-- **Supplement Theorem S15.1 (`n:dual`), end to end.** Two causal aggregate flow maps `F, F'` (a measurable
function of the history at each date), common known `κ` and common known part `b` of the mean (in the paper
`b_t(h_t) = a x_t`), common initial law `μ0` of the observed initial information, independent `N(0, σ²)` news
and a common predictable (possibly randomized) probe policy `ρ`. Given the history `h_t` and the probe `v_{t+1}`,
the price is `x_{t+1} = b_t(h_t) + κ (F(h_t) + v_{t+1}) + ε_{t+1}`. With `V_t = κ² E_P[(F(h_t) - F'(h_t))²]` and
`Λ_T = σ^{-2} ∑_{t<T} V_t`:
(i) `V_t` is the exact excess mean squared error of forecasting `x_{t+1}` with the alternative conditional mean
under the true law, the true conditional mean having error `σ²`;
(ii) `KL(P_T ‖ P'_T) = Λ_T / 2`;
(iii) a test with both error probabilities below `1/4` exists only if `Λ_T > 1`, for tests given by a
rejection region `A` and for randomized tests `φ` with values in `[0, 1]`;
(iv) for any family of candidate densities with prior mass `π_* > 0` on the truth, the Bayesian mixture `q` has
`log p_*(x) - log q(x) ≤ log (1/π_*)` on every path `x` with `p_*(x) > 0`.
The `V_t` are assumed finite (`hint`), as in the paper, where `Λ_T` is a real number; `thm_S15_1_ennreal` states
(i)--(iii) without that assumption. -/
theorem thm_S15_1 (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ)
    (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (F t h - F' t h) ^ 2)
      (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t)) :
    let P := probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ
    let P' := probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ
    let V := excessV P κc F F'
    let Λ := snr σ2 V T
    (∀ t < T,
      ∫ p, (p.2.2 - (b t p.1 + κc * (F' t p.1 + p.2.1))) ^ 2 ∂(P (t + 1)) =
        ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2 ∂(P (t + 1)) + V t ∧
      ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2 ∂(P (t + 1)) = σ2) ∧
    klDiv (P T) (P' T) = ENNReal.ofReal (Λ / 2) ∧
    (∀ A : Set (Hist I (ℝ × ℝ) T), MeasurableSet A →
      (P T).real A < 1 / 4 → (P' T).real Aᶜ < 1 / 4 → 1 < Λ) ∧
    (∀ φ : Hist I (ℝ × ℝ) T → ℝ, Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      ∫ x, φ x ∂(P T) < 1 / 4 → ∫ x, (1 - φ x) ∂(P' T) < 1 / 4 → 1 < Λ) ∧
    (∀ (ι : Type) (π : ι → ℝ) (q : ι → Hist I (ℝ × ℝ) T → ℝ) (j : ι), (∀ i, 0 ≤ π i) →
      (∀ i x, 0 ≤ q i x) → 0 < π j → ∀ x, Summable (fun i => π i * q i x) → 0 < q j x →
      Real.log (q j x) - Real.log (∑' i, π i * q i x) ≤ Real.log (1 / π j)) := by
  intro P P' V Λ
  exact ⟨fun t ht => S15_1_excess μ0 σ2 κc b F F' hb hF hF' ρ t (hint t ht),
    S15_1_kl μ0 σ2 hσ κc b F F' hb hF hF' ρ T hint,
    fun A hA hα hβ => S15_1_test μ0 σ2 hσ κc b F F' hb hF hF' ρ T hint A hA hα hβ,
    fun φ hφ hφ0 hφ1 hα hβ =>
      S15_1_test_randomized μ0 σ2 hσ κc b F F' hb hF hF' ρ T hint φ hφ hφ0 hφ1 hα hβ,
    fun ι π q j hπ hq hπj x hsum hqj =>
      mixture_regret π (fun i => q i x) j hπ (fun i => hq i x) hsum hπj hqj⟩

/-- **S15.1 without the finiteness assumption**, in `ℝ≥0∞`: (i) the alternative mean's expected squared error
is the true one plus `E (κ (F - F'))²`; (ii) `KL(P_T ‖ P'_T) = ∑_{t<T} E (κ (F - F'))²/(2σ²)`; (iii) both errors
below `1/4` force `KL(P_T ‖ P'_T) > 1/2`, i.e. `Λ_T > 1`. -/
theorem thm_S15_1_ennreal (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) :
    let P := probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ
    let P' := probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ
    (∀ t,
      ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F' t p.1 + p.2.1))) ^ 2) ∂(P (t + 1)) =
        ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2) ∂(P (t + 1)) +
          ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2) ∂(P t) ∧
      ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2) ∂(P (t + 1)) =
        ENNReal.ofReal σ2) ∧
    klDiv (P T) (P' T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2 / (2 * (σ2 : ℝ))) ∂(P t) ∧
    (∀ A : Set (Hist I (ℝ × ℝ) T), MeasurableSet A →
      (P T).real A < 1 / 4 → (P' T).real Aᶜ < 1 / 4 → ENNReal.ofReal (1 / 2) < klDiv (P T) (P' T)) := by
  intro P P'
  obtain ⟨hG1, hG2, hG3⟩ := gaussian_news_moments σ2
  refine ⟨fun t => ?_, klDiv_probeLaw_gaussian μ0 σ2 hσ κc b F F' hb hF hF' ρ T, ?_⟩
  · have htrue := probeLaw_forecast_error_true μ0 (gaussianReal 0 σ2) σ2 hG1 hG2 hG3
      (NNReal.coe_nonneg σ2) κc b F hb hF ρ t
    refine ⟨?_, htrue⟩
    rw [htrue]
    exact probeLaw_forecast_error μ0 (gaussianReal 0 σ2) σ2 hG1 hG2 hG3 (NNReal.coe_nonneg σ2) κc
      b F hb hF ρ t (F' t) (hF' t)
  · intro A hA hα hβ
    have hα0 : 0 ≤ (P T).real A := measureReal_nonneg
    have hβ0 : 0 ≤ (P' T).real Aᶜ := measureReal_nonneg
    have hpin := CurrentMM.p1_test_error_kl_lower_bound_general (P T) (P' T) hA
      ((P T).real A) ((P' T).real Aᶜ) (by linarith) le_rfl le_rfl
    refine lt_of_lt_of_le ?_ hpin
    rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]
    nlinarith

/-- Bounded flow gaps have finite `V_t`, so the hypothesis `hint` of `thm_S15_1` holds. -/
theorem integrable_gap_of_bounded {t : ℕ} (P : Measure (Hist I (ℝ × ℝ) t)) [IsFiniteMeasure P]
    (F F' : Hist I (ℝ × ℝ) t → ℝ) (hF : Measurable F) (hF' : Measurable F') (M : ℝ)
    (hM : ∀ h, |F h - F' h| ≤ M) : Integrable (fun h => (F h - F' h) ^ 2) P := by
  refine (integrable_const (M ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun h => ?_)
  have h1 := hM h
  have h0 := abs_nonneg (F h - F' h)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs (F h - F' h)]

/-- **S15.1 with bounded flow gaps** (no separate finiteness hypothesis). -/
theorem thm_S15_1_bounded (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) (M : ℝ)
    (hM : ∀ t h, |F t h - F' t h| ≤ M) :
    klDiv (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T)
        (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) =
      ENNReal.ofReal (snr σ2 (excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F') T / 2) :=
  S15_1_kl μ0 σ2 hσ κc b F F' hb hF hF' ρ T fun t _ =>
    integrable_gap_of_bounded _ (F t) (F' t) (hF t) (hF' t) M (hM t)

/-- **Non-vacuity check.** Constant flow gap `F - F' = 1`, no probes (`ρ = δ_0`), no initial information: then
`V_t = κ²` and `KL(P_T ‖ P'_T) = T κ² / (2σ²)`, the divergence of two Gaussian records whose means differ by `κ`
in each of `T` periods. -/
theorem S15_1_constant_gap (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ) (T : ℕ) :
    klDiv (probeLaw (Measure.dirac ()) (gaussianReal 0 σ2) κc (fun _ _ => 0) (fun _ _ => 1)
        (fun _ => measurable_const) (fun _ => measurable_const)
        (fun _ => Kernel.const _ (Measure.dirac 0)) T)
      (probeLaw (Measure.dirac ()) (gaussianReal 0 σ2) κc (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => measurable_const) (fun _ => measurable_const)
        (fun _ => Kernel.const _ (Measure.dirac 0)) T) =
      ENNReal.ofReal (T * κc ^ 2 / (2 * (σ2 : ℝ))) := by
  rw [thm_S15_1_bounded (Measure.dirac ()) σ2 hσ κc _ _ _ _ _ _ _ T 1 (fun t h => by norm_num)]
  congr 1
  unfold snr excessV
  simp only [sub_zero, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end

end Paper1Revision53b
