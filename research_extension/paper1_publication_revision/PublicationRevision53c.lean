import PublicationRevision53a
import CurrentProofs.Paper1Pinsker

/-!
# Paper 1, revision 53c: Supplement Lemma S7.2 (`lem:nongauss`) end to end

Item 3 of round 53. Until now only the comparison step was machine-checked (`CurrentMM.p1_newslaw_kl_compare`);
the chain-rule identity and the equality of second moments under the two news laws were on paper. Both are
proved here, from the chain rule of `PublicationRevision53a`.

The model. Two economies `j = 0, 1` of the linear model with common observed initial state: the one-step predictor
of `x_{t+1}` under economy `j` is the affine function `m^j_t(h) = c^j_t + ∑_{s<t} b^j_{t,s} x_{s+1}` of the record
`h = (x_1, …, x_t)` (`linMean`), and `x_{t+1} = m^j_t(h_t) + ε_{t+1}`, `ε` i.i.d. with law `ν` (`linLaw ν b c`). The
paper's closed-loop recursion `x_{t+1} = a x_t + κ ∑_m k_m x_{t-m} + ε_{t+1}` is the instance `closedLoopB`
(`linMean_closedLoop`); the constants `c_t` carry the known contribution of the common observed initial state.

* `lintegral_sq_linLaw`: `E (γ + ∑ β_s x_{s+1})² = secMom …`, a closed form that depends on the news law only
  through its mean `0` and variance `σ²`; hence `lintegral_gap_sq`: `E_{P_1}(m¹_t - m⁰_t)²` is the same for every
  news law with mean zero and variance `σ²`, in particular for `f` and for `N(0, σ²)`.
* **`lemma_S7_2`**: `KL(P_1^T ‖ P_0^T) ≤ 2σ² C_f · KL(Q_1^T ‖ Q_0^T)`, in `ℝ≥0∞`.
* `lemma_S7_2_testing`: the Pinsker consequence (Gaussian-news lower bounds carry over with the constant
  multiplied by `2σ² C_f`); `lemma_S7_2_hyp_gaussian`: the hypotheses are satisfiable.
-/

namespace Paper1Revision53c

open MeasureTheory ProbabilityTheory InformationTheory Paper1Revision53a
open scoped ENNReal NNReal

noncomputable section

/-- `linEval t β h = ∑_{s<t} β_s x_{s+1}` for the price record `h = (x_1, …, x_t)` (defined recursively). -/
def linEval : (t : ℕ) → (Fin t → ℝ) → Hist Unit ℝ t → ℝ
  | 0, _, _ => 0
  | t + 1, β, h => linEval t (fun s => β s.castSucc) h.1 + β (Fin.last t) * h.2

/-- `linEval t β` is measurable. -/
theorem measurable_linEval : ∀ (t : ℕ) (β : Fin t → ℝ), Measurable (linEval t β)
  | 0, _ => measurable_const
  | t + 1, β => by
      show Measurable fun h : Hist Unit ℝ t × ℝ =>
        linEval t (fun s => β s.castSucc) h.1 + β (Fin.last t) * h.2
      exact ((measurable_linEval t _).comp measurable_fst).add (measurable_const.mul measurable_snd)

/-- `linEval` is linear in the coefficients. -/
theorem linEval_add_mul (t : ℕ) : ∀ (β₁ β₂ : Fin t → ℝ) (r : ℝ) (h : Hist Unit ℝ t),
    linEval t (fun s => β₁ s + r * β₂ s) h = linEval t β₁ h + r * linEval t β₂ h := by
  induction t with
  | zero =>
      intro β₁ β₂ r h
      show (0 : ℝ) = 0 + r * 0
      ring
  | succ t ih =>
      intro β₁ β₂ r h
      show linEval t (fun s => β₁ s.castSucc + r * β₂ s.castSucc) h.1 +
          (β₁ (Fin.last t) + r * β₂ (Fin.last t)) * h.2 =
        (linEval t (fun s => β₁ s.castSucc) h.1 + β₁ (Fin.last t) * h.2) +
          r * (linEval t (fun s => β₂ s.castSucc) h.1 + β₂ (Fin.last t) * h.2)
      rw [ih (fun s => β₁ s.castSucc) (fun s => β₂ s.castSucc) r h.1]
      ring

/-- Coordinates of a price record: `toVec t h s = x_{s+1}`. -/
def toVec : (t : ℕ) → Hist Unit ℝ t → Fin t → ℝ
  | 0, _ => Fin.elim0
  | t + 1, h => Fin.snoc (toVec t h.1) h.2

/-- `linEval t β h = ∑_s β_s x_{s+1}` in coordinates. -/
theorem linEval_eq_sum (t : ℕ) : ∀ (β : Fin t → ℝ) (h : Hist Unit ℝ t),
    linEval t β h = ∑ s, β s * toVec t h s := by
  induction t with
  | zero =>
      intro β h
      show (0 : ℝ) = _
      simp
  | succ t ih =>
      intro β h
      rw [Fin.sum_univ_castSucc]
      show linEval t (fun s => β s.castSucc) h.1 + β (Fin.last t) * h.2 = _
      rw [ih]
      simp [toVec, Fin.snoc_castSucc, Fin.snoc_last]

/-- The affine predictable mean `m_t(h) = c_t + ∑_{s<t} b_{t,s} x_{s+1}`. -/
def linMean (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (t : ℕ) (h : Hist Unit ℝ t) : ℝ :=
  c t + linEval t (b t) h

/-- The predictor is measurable. -/
theorem measurable_linMean (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (t : ℕ) :
    Measurable (linMean b c t) :=
  measurable_const.add (measurable_linEval t (b t))

/-- The paper's closed-loop linear model `x_{t+1} = a x_t + κ ∑_{m ≤ t-1} k_m x_{t-m} + c_t + ε_{t+1}`: coefficient
`b_{t,s}` of `x_{s+1}` in the one-step predictor (`c_t` is the known contribution of the common observed initial
state). -/
def closedLoopB (a κc : ℝ) (k : ℕ → ℝ) (t : ℕ) (s : Fin t) : ℝ :=
  κc * k (t - 1 - s) + if (s : ℕ) + 1 = t then a else 0

/-- The closed-loop model is an instance: its predictor is `c_{t+1} + a x_{t+1} + κ ∑_{s ≤ t} k_{t-s} x_{s+1}`. -/
theorem linMean_closedLoop (a κc : ℝ) (k c : ℕ → ℝ) (t : ℕ) (h : Hist Unit ℝ (t + 1)) :
    linMean (closedLoopB a κc k) c (t + 1) h =
      c (t + 1) + a * toVec (t + 1) h (Fin.last t) +
        κc * ∑ s : Fin (t + 1), k (t - s) * toVec (t + 1) h s := by
  unfold linMean closedLoopB
  rw [linEval_eq_sum]
  have hite : ∀ s : Fin (t + 1), ((s : ℕ) + 1 = t + 1) ↔ s = Fin.last t := by
    intro s
    rw [Fin.ext_iff, Fin.val_last]
    omega
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, hite, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Nat.add_sub_cancel, Finset.mul_sum, mul_assoc]
  ring

/-- The law of `x_1, …, x_t` in the linear model with news law `ν`. -/
def linLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) :
    (t : ℕ) → Measure (Hist Unit ℝ t) :=
  newsLaw (Measure.dirac ()) ν (linMean b c) (measurable_linMean b c)

instance linLaw_isProbabilityMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (t : ℕ) : IsProbabilityMeasure (linLaw ν b c t) := by
  unfold linLaw
  infer_instance

/-- One more step of the linear-model record. -/
theorem linLaw_succ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : (t : ℕ) → Fin t → ℝ)
    (c : ℕ → ℝ) (t : ℕ) :
    linLaw ν b c (t + 1) = linLaw ν b c t ⊗ₘ locKernel ν (linMean b c t) (measurable_linMean b c t) :=
  rfl

/-- The closed-form second moment of `γ + ∑ β_s x_{s+1}`. -/
def secMom (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (σ2 : ℝ) : (t : ℕ) → (Fin t → ℝ) → ℝ → ℝ
  | 0, _, γ => γ ^ 2
  | t + 1, β, γ => secMom b c σ2 t (fun s => β s.castSucc + β (Fin.last t) * b t s)
      (γ + β (Fin.last t) * c t) + β (Fin.last t) ^ 2 * σ2

/-- The closed-form second moment is nonnegative. -/
theorem secMom_nonneg (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (σ2 : ℝ) (hσ : 0 ≤ σ2) (t : ℕ) :
    ∀ (β : Fin t → ℝ) (γ : ℝ), 0 ≤ secMom b c σ2 t β γ := by
  induction t with
  | zero =>
      intro β γ
      exact sq_nonneg γ
  | succ t ih =>
      intro β γ
      exact add_nonneg (ih _ _) (mul_nonneg (sq_nonneg _) hσ)

/-- **Second moments of the record.** For news with mean zero and variance `σ²`,
`E (γ + ∑_s β_s x_{s+1})² = secMom b c σ² t β γ`, whatever the rest of the news law. -/
theorem lintegral_sq_linLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (t : ℕ) : ∀ (β : Fin t → ℝ) (γ : ℝ),
    ∫⁻ h, ENNReal.ofReal ((γ + linEval t β h) ^ 2) ∂(linLaw ν b c t) =
      ENNReal.ofReal (secMom b c σ2 t β γ) := by
  induction t with
  | zero =>
      intro β γ
      show ∫⁻ h, ENNReal.ofReal ((γ + 0) ^ 2) ∂(Measure.dirac ()) = ENNReal.ofReal (γ ^ 2)
      rw [lintegral_const, measure_univ, mul_one, add_zero]
  | succ t ih =>
      intro β γ
      have hmeas : Measurable fun p : Hist Unit ℝ t × ℝ =>
          ENNReal.ofReal ((γ + linEval (t + 1) β p) ^ 2) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_const.add (measurable_linEval (t + 1) β)).pow_const 2)
      rw [linLaw_succ, Measure.lintegral_compProd hmeas]
      have hinner : ∀ h : Hist Unit ℝ t,
          ∫⁻ x, ENNReal.ofReal ((γ + linEval (t + 1) β (h, x)) ^ 2)
            ∂(locKernel ν (linMean b c t) (measurable_linMean b c t) h) =
          ENNReal.ofReal (((γ + β (Fin.last t) * c t) +
              linEval t (fun s => β s.castSucc + β (Fin.last t) * b t s) h) ^ 2) +
            ENNReal.ofReal (β (Fin.last t) ^ 2 * σ2) := by
        intro h
        have hmx : Measurable fun x : ℝ => ENNReal.ofReal ((γ + linEval (t + 1) β (h, x)) ^ 2) :=
          hmeas.comp measurable_prodMk_left
        rw [locKernel_apply, lintegral_map hmx (measurable_const_add _)]
        refine (lintegral_congr fun e => ?_).trans
          ((lintegral_sq_affine_news ν σ2 hint h1 h2 ((γ + β (Fin.last t) * c t) +
              linEval t (fun s => β s.castSucc + β (Fin.last t) * b t s) h) (β (Fin.last t))).trans ?_)
        · congr 1
          show (γ + (linEval t (fun s => β s.castSucc) h + β (Fin.last t) * (linMean b c t h + e))) ^ 2
            = _
          rw [linEval_add_mul t (fun s => β s.castSucc) (b t) (β (Fin.last t)) h]
          unfold linMean
          ring
        · rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) hσ)]
      simp_rw [hinner]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ih,
        ← ENNReal.ofReal_add (secMom_nonneg b c σ2 hσ t _ _) (mul_nonneg (sq_nonneg _) hσ)]
      rfl

/-- Chain rule for the linear model (any news law). -/
theorem klDiv_linLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (b₀ b₁ : (t : ℕ) → Fin t → ℝ)
    (c₀ c₁ : ℕ → ℝ) (T : ℕ) :
    klDiv (linLaw ν b₁ c₁ T) (linLaw ν b₀ c₀ T) =
      ∑ t ∈ Finset.range T,
        ∫⁻ h, locDiv ν (linMean b₁ c₁ t h - linMean b₀ c₀ t h) ∂(linLaw ν b₁ c₁ t) :=
  klDiv_newsLaw _ ν _ _ _ _ T

/-- Chain rule for the linear model with Gaussian news. -/
theorem klDiv_linLaw_gaussian (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (b₀ b₁ : (t : ℕ) → Fin t → ℝ)
    (c₀ c₁ : ℕ → ℝ) (T : ℕ) :
    klDiv (linLaw (gaussianReal 0 σ2) b₁ c₁ T) (linLaw (gaussianReal 0 σ2) b₀ c₀ T) =
      ∑ t ∈ Finset.range T,
        ∫⁻ h, ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2 / (2 * (σ2 : ℝ)))
          ∂(linLaw (gaussianReal 0 σ2) b₁ c₁ t) :=
  klDiv_newsLaw_gaussian _ σ2 hσ _ _ _ _ T

/-- The predictor gap is again affine in the record. -/
theorem linMean_gap (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (t : ℕ) (h : Hist Unit ℝ t) :
    linMean b₁ c₁ t h - linMean b₀ c₀ t h =
      (c₁ t - c₀ t) + linEval t (fun s => b₁ t s + (-1) * b₀ t s) h := by
  unfold linMean
  rw [linEval_add_mul]
  ring

/-- The expected squared gap of the one-step predictors is the same under any news law with mean zero and
variance `σ²`. -/
theorem lintegral_gap_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (t : ℕ) :
    ∫⁻ h, ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2) ∂(linLaw ν b₁ c₁ t) =
      ENNReal.ofReal (secMom b₁ c₁ σ2 t (fun s => b₁ t s + (-1) * b₀ t s) (c₁ t - c₀ t)) := by
  simp_rw [linMean_gap b₀ b₁ c₀ c₁ t]
  exact lintegral_sq_linLaw ν σ2 hσ hint h1 h2 b₁ c₁ t _ _

/-- **Supplement Lemma S7.2 (`lem:nongauss`).** Let the news be i.i.d. with law `ν`, mean zero, variance `σ² > 0`,
and location divergence quadratically bounded, `KL(ν(· - u) ‖ ν) ≤ C_f u²` for all `u`. For two economies of the
linear model with common observed initial state, let `P_j^T` and `Q_j^T` be the laws of `x_1, …, x_T` under economy
`j` with news `ν` and with Gaussian news `N(0, σ²)`. Then `KL(P_1^T ‖ P_0^T) ≤ 2σ² C_f KL(Q_1^T ‖ Q_0^T)`. -/
theorem lemma_S7_2 (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (T : ℕ) :
    klDiv (linLaw ν b₁ c₁ T) (linLaw ν b₀ c₀ T) ≤
      ENNReal.ofReal (2 * σ2 * Cf) *
        klDiv (linLaw (gaussianReal 0 σ2) b₁ c₁ T) (linLaw (gaussianReal 0 σ2) b₀ c₀ T) := by
  obtain ⟨hG1, hG2, hG3⟩ := gaussian_news_moments σ2
  have hσ0 : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg σ2
  have hσpos : (0 : ℝ) < σ2 := lt_of_le_of_ne hσ0 (fun h => hσ (NNReal.coe_eq_zero.mp h.symm))
  have hL : klDiv (linLaw ν b₁ c₁ T) (linLaw ν b₀ c₀ T) ≤
      ∑ t ∈ Finset.range T, ENNReal.ofReal Cf *
        ENNReal.ofReal (secMom b₁ c₁ σ2 t (fun s => b₁ t s + (-1) * b₀ t s) (c₁ t - c₀ t)) := by
    rw [klDiv_linLaw]
    refine Finset.sum_le_sum fun t _ => ?_
    calc ∫⁻ h, locDiv ν (linMean b₁ c₁ t h - linMean b₀ c₀ t h) ∂(linLaw ν b₁ c₁ t)
        ≤ ∫⁻ h, ENNReal.ofReal Cf * ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2)
            ∂(linLaw ν b₁ c₁ t) := by
          refine lintegral_mono fun h => ?_
          rw [← ENNReal.ofReal_mul hCf]
          exact hloc _
      _ = ENNReal.ofReal Cf * ∫⁻ h, ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2)
            ∂(linLaw ν b₁ c₁ t) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [lintegral_gap_sq ν σ2 hσ0 hint h1 h2 b₀ b₁ c₀ c₁ t]
  have hR : klDiv (linLaw (gaussianReal 0 σ2) b₁ c₁ T) (linLaw (gaussianReal 0 σ2) b₀ c₀ T) =
      ∑ t ∈ Finset.range T, ENNReal.ofReal (1 / (2 * (σ2 : ℝ))) *
        ENNReal.ofReal (secMom b₁ c₁ σ2 t (fun s => b₁ t s + (-1) * b₀ t s) (c₁ t - c₀ t)) := by
    rw [klDiv_linLaw_gaussian σ2 hσ]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsplit : ∀ h, ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2 / (2 * (σ2 : ℝ)))
        = ENNReal.ofReal (1 / (2 * (σ2 : ℝ))) *
          ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2) := by
      intro h
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gap_sq (gaussianReal 0 σ2) σ2 hσ0 hG1 hG2 hG3 b₀ b₁ c₀ c₁ t]
  have hσne : (σ2 : ℝ) ≠ 0 := hσpos.ne'
  have hc : ENNReal.ofReal (2 * (σ2 : ℝ) * Cf) * ENNReal.ofReal (1 / (2 * (σ2 : ℝ))) =
      ENNReal.ofReal Cf := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hR, Finset.mul_sum]
  refine hL.trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
  rw [← mul_assoc, hc]

/-- **S7.2, testing form.** Under news `f`, a test with errors `α, β` (`α + β ≤ 1`) between the two economies needs
`2 (1 - α - β)² ≤ 2σ² C_f · KL(Q_1^T ‖ Q_0^T)`: every Gaussian-news lower bound carries over with the constant
multiplied by `2σ² C_f`. -/
theorem lemma_S7_2_testing (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (T : ℕ) (A : Set (Hist Unit ℝ T))
    (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1) (hα : (linLaw ν b₁ c₁ T).real A ≤ α)
    (hβ : (linLaw ν b₀ c₀ T).real Aᶜ ≤ β) :
    ENNReal.ofReal (2 * (1 - α - β) ^ 2) ≤
      ENNReal.ofReal (2 * σ2 * Cf) *
        klDiv (linLaw (gaussianReal 0 σ2) b₁ c₁ T) (linLaw (gaussianReal 0 σ2) b₀ c₀ T) :=
  (CurrentMM.p1_test_error_kl_lower_bound_general _ _ hA α β hab hα hβ).trans
    (lemma_S7_2 ν σ2 hσ hint h1 h2 Cf hCf hloc b₀ b₁ c₀ c₁ T)

/-- The hypotheses of `lemma_S7_2` are satisfiable: Gaussian news `N(0, σ²)` has mean zero, variance `σ²` and
location divergence `u²/(2σ²)`, so `C_f = 1/(2σ²)` (and then `2σ² C_f = 1`). -/
theorem lemma_S7_2_hyp_gaussian (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) :
    Integrable (fun e : ℝ => e ^ 2) (gaussianReal 0 σ2) ∧ ∫ e, e ∂(gaussianReal 0 σ2) = 0 ∧
      ∫ e, e ^ 2 ∂(gaussianReal 0 σ2) = σ2 ∧ 0 ≤ 1 / (2 * (σ2 : ℝ)) ∧
      ∀ u, locDiv (gaussianReal 0 σ2) u ≤ ENNReal.ofReal (1 / (2 * (σ2 : ℝ)) * u ^ 2) := by
  obtain ⟨hG1, hG2, hG3⟩ := gaussian_news_moments σ2
  refine ⟨hG1, hG2, hG3, by positivity, fun u => ?_⟩
  rw [locDiv_gaussian σ2 hσ u]
  apply le_of_eq
  congr 1
  ring

end

end Paper1Revision53c
