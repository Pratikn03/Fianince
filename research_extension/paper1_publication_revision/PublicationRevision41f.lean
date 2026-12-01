import PublicationRevision41d
import PublicationRevision40

/-!
# Paper 1: the passive-record parts of Theorems 7.1(ii) and 7.5, using W5's Theorem 6.2 (Revision 40)

`Paper1Revision40.passive_record_rate` (Theorem 6.2, finite-sample form) controls, on the exact stationary Gaussian
law of one pricing-error record, the least-squares taps `k̂` and the budget estimate `Ŝ = a + Σ_{j<L} θ̂_j`.
`Paper1Revision40.equilibrium_tap_error_rate` controls the least-squares taps of an equilibrium record.

* `passive_budget_failure`: the scalar budget event of one record, at radius `passiveRadius`;
* `pilot_passive_effect` — **Theorem 7.5(ii), one passive record in each regime**: the difference of the two
  budget estimates estimates the restriction's budget effect `κ ∫(1 − r)⁻¹ dM_R`, under any joint law of the two
  records whose marginals are the two stationary laws;
* `passive_prony_recovery` — **Theorem 7.1(ii), upper bound** (and Theorem 6.2(ii) on the compact classes): from one
  stationary record, Prony applied to the fitted taps recovers nodes and weights at error
  `L_c 2^{2K} η Δ^{-(2K-1)}`, `η = (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)`, so `T ≍ L Δ^{-(4K−2)}` (up to the logarithmic
  depth `L` and the Chebyshev factor `1/β`) suffices;
* `pilot_equilibrium_budget_rate` — **Theorem 7.5(iv), first claim**: the pilot's equilibrium record estimates the
  post-restriction effective budget (the sum of its autoregressive coefficients) with error
  `(C l + A/(1 − b)) n^{-1/2}` at the fit order `l = ⌈log n/(2 log(1/b))⌉`.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision41

/-- The budget estimate `Ŝ = a + Σ_{j<L} θ̂_j` of one passive record. -/
noncomputable def passiveBudgetFit (n L : ℕ) (hL : 0 < L) (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  a + ∑ j, Paper1Revision40.passiveThetaFit n L hL a y j

/-- The radius of Theorem 6.2's budget event: `κ√L (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²) + ρ_L`. -/
noncomputable def passiveRadius (κ m rbar Wbar β : ℝ) (L : ℕ) (T : ℝ) : ℝ :=
  κ * Real.sqrt L * (8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β)) +
    κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2)) + κ * Wbar * rbar ^ L / (1 - rbar)

/-- The exact stationary record law with causal filter `ψ` and news variance `σ`. -/
noncomputable def recordLaw (n : ℕ) (ψ : ℕ → ℝ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Paper1Revision27.covarianceSection n (Paper1Revision31.innovationCovariance ψ σ))

instance (n : ℕ) (ψ : ℕ → ℝ) (σ : ℝ) : IsProbabilityMeasure (recordLaw n ψ σ) := by
  unfold recordLaw; infer_instance

/-- **Marginal failure bound of one passive record** (from `Paper1Revision40.passive_record_rate`). -/
theorem passive_budget_failure {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n - L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1), Paper1Revision40.passiveAR s w r a κ k * ψ (j - k)) :
    (recordLaw n ψ σ).real {y | passiveRadius κ m rbar Wbar β L ((n - L : ℕ) : ℝ) <
      |passiveBudgetFit n L hL a y - (a + κ * ∑ i ∈ s, w i / (1 - r i))|} ≤ 2 * β := by
  have h := Paper1Revision40.passive_record_rate s w r a κ m rbar Wbar σ β n L ha hκ hm hrbar0 hrbar hσ hβ
    hw hr hW hS hL hLn hT ψ hψ0 hrec
  dsimp only at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rintro ⟨h1, h2⟩
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ * Real.sqrt L)
  unfold passiveRadius passiveBudgetFit at hy
  linarith

theorem marginal_fst_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β))
    [IsFiniteMeasure P] (Q : Measure α) [IsFiniteMeasure Q] (hP : P.map Prod.fst = Q) (A : Set α) :
    P.real {y | y.1 ∈ A} ≤ Q.real A := by
  have h := Measure.le_map_apply (μ := P) measurable_fst.aemeasurable A
  rw [hP] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

theorem marginal_snd_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β))
    [IsFiniteMeasure P] (Q : Measure β) [IsFiniteMeasure Q] (hP : P.map Prod.snd = Q) (A : Set β) :
    P.real {y | y.2 ∈ A} ≤ Q.real A := by
  have h := Measure.le_map_apply (μ := P) measurable_snd.aemeasurable A
  rw [hP] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- **Theorem 7.5(ii), one passive record in each regime.** A positive finite population with budget at most
`1 − m`; the restriction removes the groups with `p`. One stationary pricing-error record `y₀` of the baseline regime
(length `n₀`, news variance `σ₀`) and one `y₁` of the pilot regime (length `n₁`, variance `σ₁`), with **any joint law**
`P` whose marginals are the two exact stationary record laws. Then
`Ŝ(y₀) − Ŝ(y₁)` estimates the budget effect `κ ∫ (1 − r)⁻¹ dM_R` within `R₀ + R₁` except with probability `4β`,
where `R_k = passiveRadius … (n_k − L)`. -/
theorem pilot_passive_effect {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (a κ m rbar Wbar σ₀ σ₁ β : ℝ) (n₀ n₁ L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn₀ : L < n₀) (hLn₁ : L < n₁)
    (hT₀ : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₀ - L : ℕ) : ℝ))
    (hT₁ : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₁ - L : ℕ) : ℝ))
    (ψ₀ ψ₁ : ℕ → ℝ) (hψ₀ : ψ₀ 0 = 1) (hψ₁ : ψ₁ 0 = 1)
    (hrec₀ : ∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
      Paper1Revision40.passiveAR s w r a κ k * ψ₀ (j - k))
    (hrec₁ : ∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
      Paper1Revision40.passiveAR (s.filter fun i => ¬ p i) w r a κ k * ψ₁ (j - k))
    (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P]
    (hP₀ : P.map Prod.fst = recordLaw n₀ ψ₀ σ₀) (hP₁ : P.map Prod.snd = recordLaw n₁ ψ₁ σ₁) :
    P.real {y | passiveRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ) +
        passiveRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ) <
      |(passiveBudgetFit n₀ L hL a y.1 - passiveBudgetFit n₁ L hL a y.2) - budgetEffect s p w r κ|} ≤
      4 * β := by
  set t := s.filter fun i => ¬ p i
  have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (mem_filter.1 hi).1
  have hrt : ∀ i ∈ t, r i ∈ Icc 0 rbar := fun i hi => hr i (mem_filter.1 hi).1
  have hWt : ∑ i ∈ t, w i ≤ Wbar :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i hi _ => hw i hi).trans hW
  have hnn : ∀ i ∈ s, 0 ≤ w i / (1 - r i) := fun i hi =>
    div_nonneg (hw i hi) (by linarith [(hr i hi).2])
  have hsub : ∑ i ∈ t, w i / (1 - r i) ≤ ∑ i ∈ s, w i / (1 - r i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i hi _ => hnn i hi
  have hSt : a + κ * ∑ i ∈ t, w i / (1 - r i) ≤ 1 - m := by
    have := mul_le_mul_of_nonneg_left hsub hκ.le; linarith
  have h₀ := passive_budget_failure s w r a κ m rbar Wbar σ₀ β n₀ L ha hκ hm hrbar0 hrbar hσ₀ hβ hw hr hW hS
    hL hLn₀ hT₀ ψ₀ hψ₀ hrec₀
  have h₁ := passive_budget_failure t w r a κ m rbar Wbar σ₁ β n₁ L ha hκ hm hrbar0 hrbar hσ₁ hβ hwt hrt
    hWt hSt hL hLn₁ hT₁ ψ₁ hψ₁ hrec₁
  have hpre := (marginal_fst_le P _ hP₀ _).trans h₀
  have hpost := (marginal_snd_le P _ hP₁ _).trans h₁
  have hjoint := Paper1Revision30.joint_pilot_budget_failure P
    (fun y => passiveBudgetFit n₀ L hL a y.1) (fun y => passiveBudgetFit n₁ L hL a y.2)
    (a + κ * ∑ i ∈ s, w i / (1 - r i)) (a + κ * ∑ i ∈ t, w i / (1 - r i))
    _ _ _ _ hpre hpost
  have hE : budgetEffect s p w r κ = (a + κ * ∑ i ∈ s, w i / (1 - r i)) - (a + κ * ∑ i ∈ t, w i / (1 - r i)) := by
    unfold budgetEffect
    rw [← sum_filter_add_sum_filter_not s p]
    ring
  refine le_trans (measureReal_mono fun y hy => ?_) (hjoint.trans (by linarith))
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [hE] at hy
  rw [show (passiveBudgetFit n₁ L hL a y.2 - passiveBudgetFit n₀ L hL a y.1) -
      ((a + κ * ∑ i ∈ t, w i / (1 - r i)) - (a + κ * ∑ i ∈ s, w i / (1 - r i))) =
      -((passiveBudgetFit n₀ L hL a y.1 - passiveBudgetFit n₁ L hL a y.2) -
      ((a + κ * ∑ i ∈ s, w i / (1 - r i)) - (a + κ * ∑ i ∈ t, w i / (1 - r i)))) by ring, abs_neg]
  exact hy

/-- The fitted taps of a passive record as a sequence (zero beyond the depth). -/
noncomputable def passiveTapSeq (n L : ℕ) (hL : 0 < L) (a κ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  if h : j < L then (κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y) ⟨j, h⟩ else 0

/-- **Theorem 7.1(ii), upper bound: composition from one stationary record on the compact classes.** On a compact
class of Theorem 6.1(iii) (`PronyClass`), a `K`-group economy at memories `r_c + Δ s_i ∈ [0, r̄]` with merged
weights `ω` and budget at most `1 − m` is observed through one stationary record of length `n`. With fit depth
`2K ≤ L < n` and `T = n − L ≥ 128 L²/(m⁴β)`, put `η = (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)`. If the Prony smallness
condition `2^{2K} η Δ^{-(2K−1)} ≤ c₁` holds, then except with probability `2β` the Prony estimate computed from the
fitted taps exists, is unique, and recovers every node and merged weight within `L_c 2^{2K} η Δ^{-(2K−1)}`. -/
theorem passive_prony_recovery {K : ℕ} (C : PronyClass K) :
    ∃ c₁ > 0, ∃ Lc > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a κ m rbar Wbar σ β : ℝ) (n L : ℕ) (hL : 0 < L),
        0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ → 0 < β →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
        2 * K ≤ L → L < n → 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n - L : ℕ) : ℝ) →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      let η := 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (((n - L : ℕ) : ℝ) * β)) +
        κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2)
      2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹ ≤ c₁ →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω
        (Lc * (2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹))} ≤ 2 * β := by
  obtain ⟨c₁, hc₁, Lc, hLc, hdet⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box
    C.ωmin C.ωmax C.ωmin_pos C.ωle
  refine ⟨c₁, hc₁, Lc, hLc, ?_⟩
  intro rc Δ hrc hΔ hΔ1 sn hsn ω hω a κ m rbar Wbar σ β n L hL ha hκ hm hrbar0 hrbar hσ hβ hr hW hS hKL
    hLn hT ψ hψ0 hrec η hsmall
  have hwpos : ∀ i ∈ (univ : Finset (Fin K)), 0 ≤ ω i := fun i _ => C.ωmin_pos.le.trans (hω i).1
  have h := Paper1Revision40.passive_record_rate univ ω (fun i => rc + Δ * sn i) a κ m rbar Wbar σ β n L
    ha hκ hm hrbar0 hrbar hσ hβ hwpos (fun i _ => hr i) hW hS hL hLn hT ψ hψ0 hrec
  dsimp only at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rintro ⟨h1, -⟩
  apply hy
  have hη0 : 0 ≤ η := by
    have : 0 ≤ ‖κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y -
        WithLp.toLp 2 (fun j : Fin L => Paper1Revision40.kernelTap univ ω (fun i => rc + Δ * sn i) j.val)‖ :=
      norm_nonneg _
    exact this.trans h1
  refine hdet rc Δ hrc hΔ hΔ1 sn hsn ω hω _ η hη0 (fun j hj => ?_) hsmall
  have hjL : j < L := by omega
  have hcomp := PiLp.norm_apply_le (κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y -
      WithLp.toLp 2 (fun j : Fin L => Paper1Revision40.kernelTap univ ω (fun i => rc + Δ * sn i) j.val))
    ⟨j, hjL⟩
  simp only [passiveTapSeq, hjL, ↓reduceDIte]
  refine le_trans ?_ (hcomp.trans h1)
  rw [Real.norm_eq_abs]
  simp [Paper1Revision40.kernelTap, atomTaps]

/-- **Theorem 7.5(iv), first claim.** The pilot record is a stationary record of the post-restriction equilibrium
(retained population, principal root `D'`). At the fit order `l = ⌈log n/(2 log(1/b))⌉` the sum of its fitted
autoregressive coefficients estimates the post-restriction effective budget `Σ_j φ'_j` within
`(C l + A/(1 − b)) n^{-1/2}`, with probability at least `1 − β`, where `C` comes from
`Paper1Revision40.equilibrium_tap_error_rate` (uniform over finite populations meeting the bounds) and
`A = a/D' + (κ_{D'}/D')(U (D' − a)/μ)` bounds the taps geometrically. -/
theorem pilot_equilibrium_budget_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a + t < f) (hfμ : b + μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, 0 < Paper1Revision34.fitOrder b n ∧ Paper1Revision34.fitOrder b n < n ∧
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      ψ 0 = 1 →
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        Paper1Revision33.populationTap s w r D a (Paper1Revision33.dealerImpact a t c D) k * ψ (j - k)) →
      a / D + (Paper1Revision33.dealerImpact a t c D / D) *
        Paper1Revision33.finiteStieltjes s (Paper1Revision33.effectiveMass w r D a) r 1 ≤ 1 - m →
      let l := Paper1Revision34.fitOrder b n
      let A := a / D + (Paper1Revision33.dealerImpact a t c D / D) * ((∑ i ∈ s, w i) * (D - a) / μ)
      (recordLaw n ψ σ).real {y | ¬ |∑ j : Fin l, Paper1Revision40b.olsFit n l y j -
          ∑' j, Paper1Revision33.populationTap s w r D a (Paper1Revision33.dealerImpact a t c D) j| ≤
          (C * l + A / (1 - b)) * (n : ℝ) ^ (-(1 / 2 : ℝ))} ≤ β := by
  obtain ⟨C, hC, hev⟩ := Paper1Revision40.equilibrium_tap_error_rate a t c b μ f U m β ha ht hc hb hf1 hf hfμ hμ
    hU hm hβ hβ1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hn2
  obtain ⟨hl, hln, hrate⟩ := hn
  refine ⟨hl, hln, ?_⟩
  intro ι s w r D σ ψ hσ hD hUW hw hr h0 hrec hbudget l A
  have hrl := hrate s w r D σ ψ hσ hD hUW hw hr h0 hrec hbudget
  dsimp only at hrl
  refine (measureReal_mono ?_).trans hrl
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rintro ⟨-, hfit⟩
  apply hy
  have hb1 : b < 1 := by linarith
  have hD0 : 0 < D := by linarith [hD.1, hb]
  have hDa : a ≤ D := by linarith [hD.1]
  have hden : 0 < Paper1Revision33.dealerDen a t D := by
    unfold Paper1Revision33.dealerDen
    have := Real.sqrt_nonneg ((D - a) ^ 2 - t ^ 2)
    linarith [hD.1]
  have hk0 : 0 ≤ Paper1Revision33.dealerImpact a t c D :=
    mul_nonneg hD0.le (div_nonneg hc.le hden.le)
  set φ := Paper1Revision33.populationTap s w r D a (Paper1Revision33.dealerImpact a t c D)
  have hgeo : ∀ j, |φ j| ≤ A * b ^ j := fun j =>
    Paper1Revision33.population_tap_geometric s w r D a _ b μ hD0 hDa ha hk0 (by linarith [hD.1]) hμ hb.le
      hw hr j
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ((hgeo 0).trans (by simp))
  have hsumm : Summable φ := by
    refine Summable.of_norm_bounded (g := fun j => A * b ^ j)
      ((summable_geometric_of_lt_one hb.le hb1).mul_left A) fun j => ?_
    rw [Real.norm_eq_abs]; exact hgeo j
  have htail := Paper1Revision40.tap_tail_mass_le φ A b l hb.le hb1 hgeo
  have hsplit : ∑' j, φ j = ∑ j ∈ Finset.range l, φ j + ∑' j, φ (j + l) := (hsumm.sum_add_tsum_nat_add l).symm
  have htail' : |∑' j, φ (j + l)| ≤ A * b ^ l / (1 - b) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (hsumm.comp_injective (add_left_injective l)).norm
    · simpa only [add_comm] using htail
  set taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
  have hcs := Paper1Revision40.abs_sum_le_sqrt_card_norm (Paper1Revision40b.olsFit n l y - taps)
  have htapsum : ∑ j : Fin l, taps j = ∑ j ∈ Finset.range l, φ j := Fin.sum_univ_eq_sum_range (fun j => φ j) l
  have hdiff : ∑ j : Fin l, Paper1Revision40b.olsFit n l y j - ∑' j, φ j =
      ∑ j, (Paper1Revision40b.olsFit n l y - taps) j - ∑' j, φ (j + l) := by
    rw [hsplit, ← htapsum]
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
    ring
  -- `b^l ≤ n^{-1/2}`
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbl : b ^ l ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlogb : Real.log b < 0 := Real.log_neg hb hb1
    have hceil : Real.log n / (-2 * Real.log b) ≤ (l : ℝ) := Nat.le_ceil _
    have hmul : Real.log n ≤ (l : ℝ) * (-2 * Real.log b) := by
      rwa [div_le_iff₀ (by linarith)] at hceil
    rw [← Real.exp_log (pow_pos hb l), Real.rpow_def_of_pos hnpos, Real.log_pow]
    apply Real.exp_le_exp.2
    nlinarith
  have hsl : Real.sqrt l * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2 : ℝ))) = C * l * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc _ = C * (Real.sqrt l * Real.sqrt l) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ = _ := by rw [this]
  rw [hdiff]
  have h1 : |∑ j, (Paper1Revision40b.olsFit n l y - taps) j| ≤ C * l * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine hcs.trans ?_
    rw [← hsl]
    exact mul_le_mul_of_nonneg_left hfit (Real.sqrt_nonneg _)
  have h2 : |∑' j, φ (j + l)| ≤ A / (1 - b) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h3 : A * b ^ l / (1 - b) ≤ A * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 - b) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbl hA0) (by linarith)
    calc |∑' j, φ (j + l)| ≤ A * b ^ l / (1 - b) := htail'
      _ ≤ A * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 - b) := h3
      _ = A / (1 - b) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  calc |∑ j, (Paper1Revision40b.olsFit n l y - taps) j - ∑' j, φ (j + l)|
      ≤ |∑ j, (Paper1Revision40b.olsFit n l y - taps) j| + |∑' j, φ (j + l)| := abs_sub _ _
    _ ≤ C * l * (n : ℝ) ^ (-(1 / 2 : ℝ)) + A / (1 - b) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := add_le_add h1 h2
    _ = (C * l + A / (1 - b)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

end Paper1Revision41
