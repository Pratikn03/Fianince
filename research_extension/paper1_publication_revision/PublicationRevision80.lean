import PublicationRevision50
import PublicationRevision78

/-!
# Paper 1, Revision 80: Gap Closure for Theorem 7.4(ii) (`G01`) and S9.5 Real Exponents (`G03`)

This module closes two formalization gaps identified in the audit:

1. **S9.5 real exponents `n > 2` (`G03`):**
   Extends the group's optimal-distance problem (`groupCostR`, `IsOptimalDistanceR`),
   crowding bound (`crowding_of_optimal_real`), and record-value / record-choice theorems
   (`recordvalue_ii_real`, `recordvalue_iii_real_strict`, `recordvalue_iii_real_choice`)
   from integer `n ≥ 3` (`PublicationRevision54d`, `PublicationRevision78`) to every real
   exponent `n > 2`.

2. **Main Theorem 7.4(ii) with exact weight band, `(0, b]` positive-weight supports, and
   measure-theoretic total variation (`G01`):**
   - `refPush` pushes the reference population onto `ℝ` so that alternatives live directly
     on `(0, b]` (`TP`, `TM : Finset ℝ` with `∀ x ∈ TP, 0 < wP x ∧ x ∈ Ioc 0 b`), and
     `∑ x ∈ Uset, |w± x - refPush s0 w0 r0 x|` is the true total-variation distance to `M₀`.
   - `shift_and_balance_measure` shifts any `r = 0` mass of Lemma A's signed measure to an
     interior atom `ε ∈ (0, rM/2]` and matches both zeroth and first moments at two fixed
     interior atoms `rM < μ₀ < rP` in `(0, b)`.
   - Because `k₀ = 0` and `k₁ = 0` are matched simultaneously, the alternatives preserve
     BOTH the pre-cut root `D` AND the exact total primitive weight `∑ w± = ∑ w₀ ∈ [Wmin, Wmax]`
     (`InCutClassBand`).
   - Both post-cut roots `RP` and `RM` remain within `O(B)` of `z₀`, and
     `cauchy_stieltjes_diff_bound` uses Lemma B (`lemmaB_upper_modulus_annulus`), Lipschitz
     continuity of `annularCoord C ∘ invMap C` near `z₀`, and Cauchy's integral difference on
     shrinking circles `r_T = r₀ / log(B/δ)` to bound `|G_ν(RM) - G_ν(z₀)|`.
   - `main_theorem_7_4_ii_band`, `main_theorem_7_4_ii_band_unconditional`,
     `main_theorem_7_4_ii_harmonic_band`, and `main_theorem_7_4_ii_band_example` conclude the
     sharp `T^{-h(z₀)/2} / (log T)^5` minimax lower bound without item (f)'s omissions.
-/

namespace Paper1Revision80

open scoped ENNReal NNReal Topology BigOperators
open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory Real

/-! ## Part 1: Section S9.5 for arbitrary real exponent `n > 2` (`G03`) -/

section RealExponent

open Paper1Revision42 Paper1Revision52 Paper1Revision54

/-- Group's total cost under real testing divergence exponent `n > 2`. -/
noncomputable def groupCostR (P : ℝ → ℝ) (k L δ0 c N : ℝ) (n : ℝ) (δ : ℝ) : ℝ :=
  k * (δ0 - δ) ^ 2 + L * P (c * N * δ ^ n)

/-- Optimal spacing `δ ∈ [0, δ0]` minimizing `groupCostR`. -/
def IsOptimalDistanceR (P : ℝ → ℝ) (k L δ0 c N : ℝ) (n : ℝ) (δ : ℝ) : Prop :=
  δ ∈ Icc 0 δ0 ∧ ∀ δ' ∈ Icc 0 δ0, groupCostR P k L δ0 c N n δ ≤ groupCostR P k L δ0 c N n δ'

theorem groupCostR_zero {P : ℝ → ℝ} {k L δ0 c N : ℝ} {n : ℝ} (hn : 0 < n) :
    groupCostR P k L δ0 c N n 0 = k * δ0 ^ 2 + L * P 0 := by
  simp [groupCostR, Real.zero_rpow hn.ne']

/-- Existence of an optimal spacing for continuous power `P` and real `n > 2`. -/
theorem exists_optimal_real {P : ℝ → ℝ} (hP : Continuous P) (k L δ0 c N : ℝ) {n : ℝ}
    (hn : 2 < n) (hδ0 : 0 ≤ δ0) : ∃ δ, IsOptimalDistanceR P k L δ0 c N n δ := by
  have hn0 : 0 < n := by linarith
  have hrpow : Continuous (fun δ : ℝ => δ ^ n) :=
    continuous_iff_continuousAt.2 fun _ =>
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr hn0)
  have hcont : Continuous (groupCostR P k L δ0 c N n) := by
    unfold groupCostR
    exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
      (continuous_const.mul (hP.comp (continuous_const.mul hrpow)))
  obtain ⟨δ, hδ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hδ0) hcont.continuousOn
  exact ⟨δ, hδ, fun _ hδ' => hmin hδ'⟩

/-- **Theorem `n:paradox`(ii) for real exponent `n > 2`**: optimal crowding against
the one-sided power envelope under high stakes implies `δ^{n-2} ≤ 4 k² δ₀² / (L² β² c N)`. -/
theorem crowding_of_optimal_real {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℝ}
    (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c)
    (hN : 0 < N) (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistanceR P k L δ0 c N n δ) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N) := by
  have hn0 : 0 < n := by linarith
  have hnm2 : 0 < n - 2 := by linarith
  rcases hopt.1.1.lt_or_eq with hδ | hδ
  · have hcmp := hopt.2 0 ⟨le_rfl, hδ0.le⟩
    rw [groupCostR_zero hn0, hP0] at hcmp
    unfold groupCostR at hcmp
    set J := c * N * δ ^ n with hJdef
    have hJ0 : 0 ≤ J := mul_nonneg (mul_nonneg hc.le hN.le) (Real.rpow_nonneg hδ.le n)
    have hPdiff : L * (P J - α) ≤ k * δ0 ^ 2 := by
      have hk0 : 0 ≤ k * (δ0 - δ) ^ 2 := by positivity
      linarith
    have hJlt : J < Jbar := by
      by_contra hge
      push Not at hge
      have hmin : min (Real.sqrt J) (Real.sqrt Jbar) = Real.sqrt Jbar :=
        min_eq_right (Real.sqrt_le_sqrt hge)
      have h1 := henv J hJ0
      rw [hmin] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hL.le
      linarith
    have henv' := henv J hJ0
    rw [min_eq_left (Real.sqrt_le_sqrt hJlt.le)] at henv'
    have hcostdiff : L * (P J - α) ≤ 2 * k * δ0 * δ := by
      have hsq : k * δ0 ^ 2 - k * (δ0 - δ) ^ 2 = k * δ * (2 * δ0 - δ) := by ring
      have h3 : 2 * δ0 - δ ≤ 2 * δ0 := by linarith [hδ]
      have h4 : k * δ * (2 * δ0 - δ) ≤ k * δ * (2 * δ0) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hk.le hδ.le)
      linarith [hsq, h4, hPdiff, show k * δ * (2 * δ0) = 2 * k * δ0 * δ by ring]
    have hLβ : L * (β * Real.sqrt J) ≤ 2 * k * δ0 * δ :=
      (mul_le_mul_of_nonneg_left henv' hL.le).trans hcostdiff
    have hsq2 : L ^ 2 * β ^ 2 * J ≤ 4 * k ^ 2 * δ0 ^ 2 * δ ^ 2 := by
      have h1 : (L * β * Real.sqrt J) ^ 2 ≤ (2 * k * δ0 * δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e : (L * β * Real.sqrt J) ^ 2 = L ^ 2 * β ^ 2 * J := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hJ0]
      linarith [e, h1, show (2 * k * δ0 * δ) ^ 2 = 4 * k ^ 2 * δ0 ^ 2 * δ ^ 2 by ring]
    have hrpow : δ ^ n = δ ^ (n - 2) * δ ^ 2 := by
      conv_lhs => rw [show n = (n - 2) + 2 by ring]
      rw [Real.rpow_add hδ, Real.rpow_two]
    rw [hJdef, hrpow] at hsq2
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hfac : L ^ 2 * β ^ 2 * c * N * δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 := by
      nlinarith [show (L ^ 2 * β ^ 2 * (c * N * (δ ^ (n - 2) * δ ^ 2))) =
        (L ^ 2 * β ^ 2 * c * N * δ ^ (n - 2)) * δ ^ 2 by ring,
        show 4 * k ^ 2 * δ0 ^ 2 * δ ^ 2 = (4 * k ^ 2 * δ0 ^ 2) * δ ^ 2 by ring]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  · rw [← hδ, Real.zero_rpow hnm2.ne']
    positivity

theorem divergence_le_rpow_real {c N δ B n : ℝ} (hn : 2 < n) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (hcr : δ ^ (n - 2) ≤ B) :
    c * N * δ ^ n ≤ c * N * B ^ (n / (n - 2)) := by
  have hnm2 : 0 < n - 2 := by linarith
  have hexp : 0 ≤ n / (n - 2) := div_nonneg (by linarith) hnm2.le
  have h1 : (δ ^ (n - 2)) ^ (n / (n - 2)) = δ ^ n := by
    rw [← Real.rpow_mul hδ, show (n - 2) * (n / (n - 2)) = n by field_simp [hnm2.ne']]
  rw [← h1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hδ _) hcr hexp)
    (mul_nonneg hc hN)

theorem bound_tendsto_zero_real {a d c n : ℝ} (hn : 2 < n) (ha : 0 ≤ a) (hd : 0 < d)
    (hc : 0 < c) :
    Tendsto (fun N : ℝ => Real.sqrt (c * N * (a / (d * c * N)) ^ (n / (n - 2)) / 2))
      atTop (𝓝 0) := by
  set m : ℝ := n / (n - 2) with hm
  have hden : 0 < n - 2 := by linarith
  have hm1 : 0 < m - 1 := by rw [hm, sub_pos, one_lt_div hden]; linarith
  set q : ℝ := a / (d * c) with hq
  have hq0 : 0 ≤ q := div_nonneg ha (mul_pos hd hc).le
  have heq : ∀ᶠ N : ℝ in atTop,
      c * q ^ m * N ^ (-(m - 1)) / 2 = c * N * (a / (d * c * N)) ^ m / 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 : a / (d * c * N) = q / N := by rw [hq, div_div]
    rw [h1, Real.div_rpow hq0 hN.le, Real.rpow_neg hN.le, Real.rpow_sub hN, Real.rpow_one]
    field_simp
  have hlim : Tendsto (fun N : ℝ => c * q ^ m * N ^ (-(m - 1)) / 2) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hm1).const_mul (c * q ^ m)
    rw [mul_zero] at h
    simpa using h.div_const 2
  have hs := (Real.continuous_sqrt.tendsto 0).comp (hlim.congr' heq)
  simpa [Function.comp_def, Real.sqrt_zero] using hs

section GainReal

variable {X : Type*} [MeasurableSpace X] {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
  [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- **Theorem `n:recordvalue`(ii) for real exponent `n > 2`**. -/
theorem recordvalue_ii_real {P : ℝ → ℝ} {α β Jbar k L δ0 c N n : ℝ} (hn : 2 < n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistanceR P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N) ∧
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N)) ^ (n / (n - 2)) / 2) := by
  have hcr := crowding_of_optimal_real hn hk hδ0 hL hβ hc hN hP0 henv hstakes hopt
  exact ⟨hcr, policyGain_le_of_kl W0 W1 hW0 hW1 P0 P1 pol hpol hKL
    (divergence_le_rpow_real hn hc.le hN.le hopt.1.1 hcr)⟩

/-- **Theorem `n:crowding`(iv), strict bound, at every real exponent `n > 2`**. -/
theorem recordvalue_iii_real_strict {P : ℝ → ℝ} {α β Jbar k L δ0 c N n : ℝ} (hn : 2 < n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistanceR P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol)
    (hV : 0 < valueOfState W0 W1) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 ∧
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N)) ^ (n / (n - 2)) / 2) :=
  ⟨policyGain_lt_valueOfState W0 W1 hW0 hW1 P0 P1 pol hpol hV (ac_of_klDiv_le hKL),
    (recordvalue_ii_real hn hk hδ0 hL hβ hc hN hP0 henv hstakes hopt W0 W1 hW0 hW1 P0 P1 hKL pol hpol).2⟩

/-- **Theorem `n:crowding`(iv), record choice, at every real exponent `n > 2`**. -/
theorem recordvalue_iii_real_choice {P : ℝ → ℝ} {α β Jbar k L δ0 c FA n : ℝ} (hn : 2 < n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ →
      ∀ (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1],
      klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n) →
      ∀ pol : X → Θ, Measurable pol → policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 - FA := by
  have hlim := (bound_tendsto_zero_real hn (a := 4 * k ^ 2 * δ0 ^ 2) (d := L ^ 2 * β ^ 2)
    (by positivity) (by positivity) hc).const_mul (valueOfState W0 W1)
  rw [mul_zero] at hlim
  have hev := (hlim.eventually (gt_mem_nhds (sub_pos.mpr hFA))).and (eventually_gt_atTop (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨max N₀ 1, by positivity, fun N hN δ hopt P0 P1 _ _ hKL pol hpol => ?_⟩
  have hN' := hN₀ N ((le_max_left _ _).trans hN)
  have hb := (recordvalue_iii_real_strict hn hk hδ0 hL hβ hc hN'.2 hP0 henv hstakes hopt W0 W1 hW0 hW1
    P0 P1 hKL pol hpol hV).2
  exact hb.trans_lt hN'.1

end GainReal

end RealExponent

/-! ## Part 2: Reference pushforward, weight band, and 2-moment pairs (`G01`) -/

section TwoMomentAlternatives

open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
open Paper1Revision38

/-- Push forward the weights `w0` of a reference population onto `ℝ` along memory rates `r0`. -/
noncomputable def refPush {ι : Type*} (s0 : Finset ι) (w0 r0 : ι → ℝ) (x : ℝ) : ℝ :=
  letI := Classical.decEq ℝ
  ∑ i ∈ s0.filter (fun i => r0 i = x), w0 i

theorem refPush_sum {ι : Type*} (s0 : Finset ι) (w0 r0 : ι → ℝ) (f : ℝ → ℝ) :
    letI := Classical.decEq ℝ
    (∑ x ∈ s0.image r0, refPush s0 w0 r0 x * f x) = ∑ i ∈ s0, w0 i * f (r0 i) := by
  classical
  have h1 : ∀ x ∈ s0.image r0,
      refPush s0 w0 r0 x * f x = ∑ i ∈ s0.filter (fun i => r0 i = x), w0 i * f (r0 i) := by
    intro x _
    unfold refPush
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (s := s0) (t := s0.image r0) (g := r0)
    (fun i hi => Finset.mem_image_of_mem r0 hi) (fun i => w0 i * f (r0 i))

theorem refPush_eq_zero_of_notMem {ι : Type*} (s0 : Finset ι) (w0 r0 : ι → ℝ) {x : ℝ}
    (hx : x ∉ s0.image r0) : refPush s0 w0 r0 x = 0 := by
  classical
  unfold refPush
  refine Finset.sum_eq_zero fun i hi => ?_
  exfalso
  exact hx (Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩)

theorem refPush_pos_of_mem {ι : Type*} (s0 : Finset ι) (w0 r0 : ι → ℝ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) {x : ℝ} (hx : x ∈ s0.image r0) : 0 < refPush s0 w0 r0 x := by
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  unfold refPush
  exact Finset.sum_pos (fun j hj => hw0 j (Finset.mem_filter.1 hj).1) ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩

theorem refPush_mem_Ioc {ι : Type*} (s0 : Finset ι) (r0 : ι → ℝ) (b : ℝ)
    (hr0 : ∀ i ∈ s0, r0 i ∈ Ioc 0 b) {x : ℝ} (hx : x ∈ s0.image r0) : x ∈ Ioc 0 b := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  exact hr0 i hi

theorem refPush_effectiveMass {ι : Type*} (s0 : Finset ι) (w0 r0 : ι → ℝ) (D a x : ℝ) :
    refPush s0 (effectiveMass w0 r0 D a) r0 x = effectiveMass (refPush s0 w0 r0) id D a x := by
  classical
  unfold refPush effectiveMass
  simp only [id_eq]
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- `InCutClassBand` strengthens `InCutClass` with strictly positive weights, memories in `(0, b]`,
and the explicit primitive weight band `[Wmin, Wmax]`. -/
def InCutClassBand (a t c θ b f Wmin Wmax : ℝ) {κ : Type*} (s : Finset κ) (w r : κ → ℝ)
    (D R δ1 ν κp m : ℝ) : Prop :=
  InCutClass a t c θ b f s w r D R δ1 ν κp m ∧
  (∀ i ∈ s, 0 < w i ∧ r i ∈ Ioc 0 b) ∧
  Wmin ≤ (∑ i ∈ s, w i) ∧ (∑ i ∈ s, w i) ≤ Wmax

/-- Transfer `InCutClass` onto a subset `TP ⊆ Uset` when every omitted weight in `Uset \ TP` is zero. -/
theorem inCutClass_of_subset_zero {a t c θ b f D R δ1 ν κp m : ℝ}
    {Uset TP : Finset ℝ} {w : ℝ → ℝ}
    (hsub : TP ⊆ Uset) (hzero : ∀ x ∈ Uset, x ∉ TP → w x = 0)
    (hcls : InCutClass a t c θ b f Uset w id D R δ1 ν κp m) :
    InCutClass a t c θ b f TP w id D R δ1 ν κp m := by
  obtain ⟨hw, hr, hD, hpre0, hpre, hR, hRf, hpost0, hslope, habove, hbud⟩ := hcls
  have hst : ∀ z : ℝ, finiteStieltjes TP w id z = finiteStieltjes Uset w id z := fun z => by
    unfold finiteStieltjes
    refine Finset.sum_subset hsub fun x hxU hxT => ?_
    simp [hzero x hxU hxT]
  have heff : ∑ x ∈ TP, effectiveMass w id D a x / (1 - x) =
      ∑ x ∈ Uset, effectiveMass w id D a x / (1 - x) := by
    refine Finset.sum_subset hsub fun x hxU hxT => ?_
    simp [effectiveMass, hzero x hxU hxT]
  refine ⟨fun x hx => hw x (hsub hx), fun x hx => hr x (hsub hx), hD, ?_, ?_, hR, hRf, ?_, ?_, ?_, ?_⟩
  · simpa only [hst D] using hpre0
  · intro x hx; simpa only [hst x] using hpre x hx
  · simpa only [hst R] using hpost0
  · intro x hx
    have hfn : (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes TP w id u) =
        (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes Uset w id u) := by
      ext u; rw [hst u]
    rw [hfn]
    exact hslope x hx
  · intro x hx; simpa only [hst x] using habove x hx
  · dsimp only [finiteStieltjes] at hbud ⊢
    simp only [id_eq] at hbud ⊢
    rw [heff]
    exact hbud

theorem populationTap_subset_zero {Uset TP : Finset ℝ} {w : ℝ → ℝ} (D a k : ℝ) (j : ℕ)
    (hsub : TP ⊆ Uset) (hzero : ∀ x ∈ Uset, x ∉ TP → w x = 0) :
    populationTap TP w id D a k j = populationTap Uset w id D a k j := by
  unfold populationTap effectiveMass
  simp only [id_eq]
  have hs : (∑ x ∈ TP, (w x * (D - a) / (D - x)) * x ^ j) =
      ∑ x ∈ Uset, (w x * (D - a) / (D - x)) * x ^ j :=
    Finset.sum_subset hsub fun x hxU hxT => by simp [hzero x hxU hxT]
  rw [hs]

/-- Given `hcls`, if `|F z0|` is small relative to `ν * εr`, then `F` has a unique root
`R ∈ (z0 - εr, z0 + εr)` satisfying `|R - z0| ≤ 2 * |F z0| / ν`. -/
theorem near_root_exists (F : ℝ → ℝ) (z0 δ1 ν εr : ℝ)
    (hν : 0 < ν) (hεr : 0 < εr) (hεδ : εr ≤ δ1 / 2) (hε1 : z0 + εr < 1)
    (hc : ContinuousOn F (Icc (z0 - δ1) 1))
    (hslope : ∀ x ∈ Ioo (z0 - δ1) 1, ν / 2 ≤ deriv F x)
    (hFz : |F z0| < (ν / 2) * εr) :
    ∃ R ∈ Ioo (z0 - εr) (z0 + εr), F R = 0 ∧ |R - z0| ≤ 2 * |F z0| / ν ∧
      ∀ x ∈ Icc (z0 - δ1) 1, F x = 0 → x = R := by
  have hd : DifferentiableOn ℝ F (interior (Icc (z0 - δ1) 1)) := by
    rw [interior_Icc]
    intro x hx
    by_contra hnd
    have := hslope x hx
    rw [deriv_zero_of_not_differentiableAt (fun hd => hnd hd.differentiableWithinAt)] at this
    linarith
  have hmono : StrictMonoOn F (Icc (z0 - δ1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
      rw [interior_Icc]; intro x hx; linarith [hslope x hx])
  have hsec := residual_secant_of_derivative F (z0 - δ1) 1 (ν / 2) hc hd
    (by rw [interior_Icc]; exact hslope)
  have hzlo : z0 - δ1 ≤ z0 - εr := by linarith
  have hzmid1 : z0 - εr ≤ z0 := by linarith
  have hzmid2 : z0 ≤ z0 + εr := by linarith
  have hzhi : z0 + εr ≤ 1 := hε1.le
  have h1 : (ν / 2) * εr ≤ F z0 - F (z0 - εr) := by
    have := hsec (z0 - εr) ⟨hzlo, by linarith⟩ z0 ⟨by linarith, by linarith⟩ hzmid1
    linarith
  have h2 : (ν / 2) * εr ≤ F (z0 + εr) - F z0 := by
    have := hsec z0 ⟨by linarith, by linarith⟩ (z0 + εr) ⟨by linarith, hzhi⟩ hzmid2
    linarith
  have hFneg : F (z0 - εr) < 0 := by linarith [(abs_lt.1 hFz).2]
  have hFpos : 0 < F (z0 + εr) := by linarith [(abs_lt.1 hFz).1]
  have hsub : Icc (z0 - εr) (z0 + εr) ⊆ Icc (z0 - δ1) 1 := Icc_subset_Icc hzlo hzhi
  obtain ⟨R, hR, hFR⟩ := intermediate_value_Icc (by linarith : z0 - εr ≤ z0 + εr)
    (hc.mono hsub) (show (0 : ℝ) ∈ Icc (F (z0 - εr)) (F (z0 + εr)) from ⟨hFneg.le, hFpos.le⟩)
  have hRlo : z0 - εr < R := lt_of_le_of_ne hR.1 (by rintro rfl; linarith)
  have hRhi : R < z0 + εr := lt_of_le_of_ne hR.2 (by rintro rfl; linarith)
  refine ⟨R, ⟨hRlo, hRhi⟩, hFR, ?_, ?_⟩
  · have hbound : (ν / 2) * |R - z0| ≤ |F z0| := by
      rcases le_total R z0 with h | h
      · have hs := hsec R (hsub hR) z0 ⟨by linarith, by linarith⟩ h
        rw [hFR, sub_zero] at hs
        rw [abs_of_nonpos (sub_nonpos.2 h)]
        exact (by linarith : ν / 2 * -(R - z0) ≤ F z0).trans (le_abs_self _)
      · have hs := hsec z0 ⟨by linarith, by linarith⟩ R (hsub hR) h
        rw [hFR, zero_sub] at hs
        rw [abs_of_nonneg (sub_nonneg.2 h)]
        exact (by linarith : ν / 2 * (R - z0) ≤ -F z0).trans (neg_le_abs _)
    rw [le_div_iff₀ hν]
    linarith
  · intro x hx hFx
    exact hmono.injOn hx (hsub hR) (hFx.trans hFR.symm)

/-- **Two-moment shift and balance of Lemma A's signed measure** onto `(0, b]`,
preserving `k₀(ν) = 0` and `k₁(ν) = 0` simultaneously while changing `G_ν(z₀)` by at most `O(δ)`. -/
theorem shift_and_balance_measure (b z0 rM rP : ℝ)
    (hb1 : b < 1) (hz0 : b < z0)
    (hrM : 0 < rM) (hrMP : rM < rP) (hrPb : rP < b)
    (S : Finset ℝ) (νraw : ℝ → ℝ) (B δ : ℝ)
    (hB : 0 < B) (hδ : 0 < δ) (_hδB : δ ≤ B)
    (hS : ∀ r ∈ S, r ∈ Icc 0 b) (hν0 : ∀ r ∉ S, νraw r = 0)
    (hTV : ∑ r ∈ S, |νraw r| ≤ B)
    (hsum : Summable fun j : ℕ => (∑ r ∈ S, νraw r * r ^ j) ^ 2)
    (hK : ∑' j : ℕ, (∑ r ∈ S, νraw r * r ^ j) ^ 2 ≤ 2 * δ ^ 2) :
    let K_G := 1 / (4 * b * (z0 - b)) + (6 + 8 / (rP - rM)) / (z0 - b)
    let K_Bv := 6 + 8 / (rP - rM)
    let K_K := 4 * (2 + 1 / 3 + (2 + 4 / (rP - rM)) ^ 2 / (1 - rM ^ 2) +
      (4 / (rP - rM)) ^ 2 / (1 - rP ^ 2))
    ∃ (S_corr : Finset ℝ) (ν_corr : ℝ → ℝ),
      (∀ x ∈ S_corr, x ∈ Ioc 0 b) ∧
      (∀ x ∉ S_corr, ν_corr x = 0) ∧
      (∑ x ∈ S_corr, ν_corr x) = 0 ∧
      (∑ x ∈ S_corr, x * ν_corr x) = 0 ∧
      (∑ x ∈ S_corr, |ν_corr x|) ≤ B + K_Bv * δ ∧
      (Summable fun j : ℕ => (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2) ∧
      (∑' j : ℕ, (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2) ≤ K_K * δ ^ 2 ∧
      |(∑ x ∈ S_corr, ν_corr x / (z0 - x)) - (∑ r ∈ S, νraw r / (z0 - r))| ≤ K_G * δ := by
  classical
  set ε : ℝ := min (min (rM / 2) (1 / 2)) (δ / (4 * B))
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hεrM : ε ≤ rM / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεhalf : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / (4 * B) := min_le_right _ _
  have hεb : ε ≤ b := hεrM.trans (by linarith)
  set S1 : Finset ℝ := (S.erase 0) ∪ {ε}
  let ν1 : ℝ → ℝ := fun x => (if x ∈ S.erase 0 then νraw x else 0) + (if x = ε then νraw 0 else 0)
  have hS1_Ioc : ∀ x ∈ S1, x ∈ Ioc 0 b := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · have hmem := Finset.mem_of_mem_erase h
      exact ⟨lt_of_le_of_ne (hS x hmem).1 (Finset.ne_of_mem_erase h).symm, (hS x hmem).2⟩
    · rw [Finset.mem_singleton.1 h]
      exact ⟨hε0, hεb⟩
  have hS1_sum : ∀ g : ℝ → ℝ,
      (∑ x ∈ S1, ν1 x * g x) = (∑ r ∈ S.erase 0, νraw r * g r) + νraw 0 * g ε := by
    intro g
    have hsplit : ∀ x ∈ S1, ν1 x * g x =
        (if x ∈ S.erase 0 then νraw x * g x else 0) +
        (if x = ε then νraw 0 * g x else 0) := by
      intro x _; simp only [ν1]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
    · rw [Finset.sum_ite_eq']
      simp [S1]
  have hS1_orig : ∀ g : ℝ → ℝ,
      (∑ x ∈ S1, ν1 x * g x) = (∑ r ∈ S, νraw r * g r) + νraw 0 * (g ε - g 0) := by
    intro g
    rw [hS1_sum g]
    by_cases h0 : (0 : ℝ) ∈ S
    · have hadd := Finset.add_sum_erase S (fun r => νraw r * g r) h0
      linarith
    · have hz0' : νraw 0 = 0 := hν0 0 h0
      have her : S.erase 0 = S := Finset.erase_eq_of_notMem h0
      rw [her, hz0']; ring
  have h0B : |νraw 0| ≤ B := by
    by_cases h0 : (0 : ℝ) ∈ S
    · exact (Finset.single_le_sum (fun x _ => abs_nonneg (νraw x)) h0).trans hTV
    · simp [hν0 0 h0, hB.le]
  have hTV1 : (∑ x ∈ S1, |ν1 x|) ≤ B := by
    have hsplit : ∀ x ∈ S1, |ν1 x| ≤
        (if x ∈ S.erase 0 then |νraw x| else 0) + (if x = ε then |νraw 0| else 0) := by
      intro x _
      exact (abs_add_le _ _).trans (by
        refine add_le_add ?_ ?_ <;> split_ifs <;> simp)
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr Finset.subset_union_left, Finset.sum_ite_eq']
    simp only [Finset.mem_union, Finset.mem_singleton, or_true, ↓reduceIte, S1]
    by_cases h0 : (0 : ℝ) ∈ S
    · rw [add_comm, Finset.add_sum_erase S (fun x => |νraw x|) h0]; exact hTV
    · rw [hν0 0 h0, abs_zero, Finset.erase_eq_of_notMem h0, add_zero]; exact hTV
  set k0 : ℝ := ∑ x ∈ S1, ν1 x
  set k1 : ℝ := ∑ x ∈ S1, x * ν1 x
  have hk0_eq : k0 = ∑ r ∈ S, νraw r := by
    have := hS1_orig (fun _ => 1)
    simp only [mul_one, sub_self, mul_zero, add_zero] at this
    exact this
  have hk1_eq : k1 = (∑ r ∈ S, νraw r * r) + νraw 0 * ε := by
    have h := hS1_orig (fun x => x)
    have hl : (∑ x ∈ S1, x * ν1 x) = ∑ x ∈ S1, ν1 x * x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    dsimp only [k1]
    rw [hl]; simpa only [sub_zero] using h
  have hk_term (j : ℕ) : (∑ r ∈ S, νraw r * r ^ j) ^ 2 ≤ 2 * δ ^ 2 :=
    (hsum.le_tsum j (fun i _ => sq_nonneg _)).trans hK
  have hk0_abs : |k0| ≤ 2 * δ := by
    rw [hk0_eq]
    have hsq : (∑ r ∈ S, νraw r) ^ 2 ≤ (2 * δ) ^ 2 := by
      have h0 := hk_term 0
      simp only [pow_zero, mul_one] at h0
      linarith [sq_nonneg δ]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  have hνε : |νraw 0 * ε| ≤ δ / 4 := by
    rw [abs_mul, abs_of_pos hε0]
    calc |νraw 0| * ε ≤ B * (δ / (4 * B)) := mul_le_mul h0B hεδ hε0.le hB.le
      _ = δ / 4 := by field_simp [hB.ne']
  have hk1_raw_abs : |∑ r ∈ S, νraw r * r| ≤ (3 / 2 : ℝ) * δ := by
    have h1 := hk_term 1
    simp only [pow_one] at h1
    have hsq : (∑ r ∈ S, νraw r * r) ^ 2 ≤ ((3 / 2 : ℝ) * δ) ^ 2 := by linarith [sq_nonneg δ]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  have hk1_abs : |k1| ≤ 2 * δ := by
    rw [hk1_eq]
    refine (abs_add_le _ _).trans ?_
    linarith
  set γ : ℝ := (k1 - rM * k0) / (rP - rM)
  set α : ℝ := k0 - γ
  have hrPM : 0 < rP - rM := sub_pos.2 hrMP
  have hrMb : rM < 1 := hrMP.trans (hrPb.trans hb1)
  have hγ_abs : |γ| ≤ 4 / (rP - rM) * δ := by
    rw [abs_div, abs_of_pos hrPM]
    have hnum : |k1 - rM * k0| ≤ 4 * δ := by
      calc |k1 - rM * k0| ≤ |k1| + |rM * k0| := abs_sub _ _
        _ = |k1| + rM * |k0| := by rw [abs_mul, abs_of_pos hrM]
        _ ≤ 2 * δ + 1 * (2 * δ) := add_le_add hk1_abs (mul_le_mul hrMb.le hk0_abs (abs_nonneg _) zero_le_one)
        _ = 4 * δ := by ring
    calc |k1 - rM * k0| / (rP - rM) ≤ 4 * δ / (rP - rM) := div_le_div_of_nonneg_right hnum hrPM.le
      _ = 4 / (rP - rM) * δ := by ring
  have hα_abs : |α| ≤ (2 + 4 / (rP - rM)) * δ := by
    calc |α| = |k0 - γ| := rfl
      _ ≤ |k0| + |γ| := abs_sub _ _
      _ ≤ 2 * δ + 4 / (rP - rM) * δ := add_le_add hk0_abs hγ_abs
      _ = (2 + 4 / (rP - rM)) * δ := by ring
  set S_corr : Finset ℝ := S1 ∪ {rM, rP}
  let ν_corr : ℝ → ℝ := fun x =>
    (if x ∈ S1 then ν1 x else 0) - (if x = rM then α else 0) - (if x = rP then γ else 0)
  have hScorr_Ioc : ∀ x ∈ S_corr, x ∈ Ioc 0 b := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hS1_Ioc x h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨hrM, (hrMP.trans hrPb).le⟩
      · rw [Finset.mem_singleton.1 h]
        exact ⟨hrM.trans hrMP, hrPb.le⟩
  have hScorr_zero : ∀ x ∉ S_corr, ν_corr x = 0 := by
    intro x hx
    have hx1 : x ∉ S1 := fun h => hx (Finset.mem_union.2 (Or.inl h))
    have hxrM : x ≠ rM := fun h => hx (Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inl h))))
    have hxrP : x ≠ rP := fun h => hx (Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))))
    simp [ν_corr, hx1, hxrM, hxrP]
  have hScorr_eval : ∀ g : ℝ → ℝ,
      (∑ x ∈ S_corr, ν_corr x * g x) = (∑ x ∈ S1, ν1 x * g x) - α * g rM - γ * g rP := by
    intro g
    have hsplit : ∀ x ∈ S_corr, ν_corr x * g x =
        (if x ∈ S1 then ν1 x * g x else 0) -
        ((if x = rM then α * g x else 0) + (if x = rP then γ * g x else 0)) := by
      intro x _; simp only [ν_corr]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hrM_mem : rM ∈ S_corr := Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inl rfl)))
    have hrP_mem : rP ∈ S_corr := Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))))
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
    simp only [Finset.sum_ite_eq', hrM_mem, hrP_mem, ↓reduceIte]
    ring
  have hmoment0 : (∑ x ∈ S_corr, ν_corr x) = 0 := by
    have h := hScorr_eval (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    simp only [k0, α]; ring
  have hmoment1 : (∑ x ∈ S_corr, x * ν_corr x) = 0 := by
    have h := hScorr_eval (fun x => x)
    have hl : (∑ x ∈ S_corr, x * ν_corr x) = ∑ x ∈ S_corr, ν_corr x * x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hl1 : (∑ x ∈ S1, ν1 x * x) = k1 := by
      simp only [k1]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hl, h, hl1]
    simp only [α, γ]
    field_simp [hrPM.ne']; ring
  have hTVcorr : (∑ x ∈ S_corr, |ν_corr x|) ≤ B + (6 + 8 / (rP - rM)) * δ := by
    have hsplit : ∀ x ∈ S_corr, |ν_corr x| ≤
        (if x ∈ S1 then |ν1 x| else 0) + ((if x = rM then |α| else 0) + (if x = rP then |γ| else 0)) := by
      intro x _
      have hsub1 := abs_sub (if x ∈ S1 then ν1 x else 0) (if x = rM then α else 0)
      have hsub2 := abs_sub ((if x ∈ S1 then ν1 x else 0) - (if x = rM then α else 0)) (if x = rP then γ else 0)
      have hn1 : |(if x ∈ S1 then ν1 x else 0)| = if x ∈ S1 then |ν1 x| else 0 := by split_ifs <;> simp
      have hn2 : |(if x = rM then α else 0)| = if x = rM then |α| else 0 := by split_ifs <;> simp
      have hn3 : |(if x = rP then γ else 0)| = if x = rP then |γ| else 0 := by split_ifs <;> simp
      dsimp only [ν_corr]; linarith
    refine (Finset.sum_le_sum hsplit).trans ?_
    have hrM_mem : rM ∈ S_corr := Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inl rfl)))
    have hrP_mem : rP ∈ S_corr := Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr Finset.subset_union_left]
    simp only [Finset.sum_ite_eq', hrM_mem, hrP_mem, ↓reduceIte]
    have hsum_αγ : |α| + |γ| ≤ (6 + 8 / (rP - rM)) * δ := by
      have h26 : (2 + 4 / (rP - rM)) * δ + 4 / (rP - rM) * δ ≤ (6 + 8 / (rP - rM)) * δ := by
        linarith [hδ, show (6 + 8 / (rP - rM)) * δ =
          (2 + 4 / (rP - rM)) * δ + 4 / (rP - rM) * δ + 4 * δ by ring]
      linarith [hα_abs, hγ_abs]
    linarith [hTV1, hsum_αγ]
  have hrP1 : rP < 1 := hrPb.trans hb1
  have hrMsq : rM ^ 2 < 1 := by nlinarith [hrM, hrMb]
  have hrPsq : rP ^ 2 < 1 := by nlinarith [hrM.trans hrMP, hrP1]
  let g1 : ℕ → ℝ := fun j => (∑ r ∈ S, νraw r * r ^ j) ^ 2
  let g2 : ℕ → ℝ := fun j => (δ / 2) ^ 2 * ((1 / 4 : ℝ) ^ j)
  let g3 : ℕ → ℝ := fun j => α ^ 2 * (rM ^ 2) ^ j
  let g4 : ℕ → ℝ := fun j => γ ^ 2 * (rP ^ 2) ^ j
  let maj : ℕ → ℝ := fun j => 4 * (g1 j + g2 j + g3 j + g4 j)
  have hmaj_sum : Summable maj := by
    refine (((hsum.add ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).add
      ((summable_geometric_of_lt_one (sq_nonneg _) hrMsq).mul_left _)).add
      ((summable_geometric_of_lt_one (sq_nonneg _) hrPsq).mul_left _)).mul_left 4
  have hpt : ∀ j : ℕ, (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2 ≤ maj j := by
    intro j
    rcases j with _ | j
    · simp only [pow_zero, mul_one] at *
      rw [hmoment0, zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (by positivity))
        (by positivity)) (by positivity))
    · have hkj := hScorr_eval (fun x => x ^ (j + 1))
      rw [hS1_orig (fun x => x ^ (j + 1))] at hkj
      simp only [zero_pow (Nat.succ_ne_zero j), sub_zero] at hkj
      have hνε' : |νraw 0| * ε ≤ δ / 4 := by rwa [abs_mul, abs_of_pos hε0] at hνε
      have he1 : |νraw 0 * ε ^ (j + 1)| ≤ (δ / 2) * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [abs_mul, abs_pow, abs_of_pos hε0, pow_succ', ← mul_assoc]
        calc |νraw 0| * ε * ε ^ j ≤ (δ / 4) * (1 / 2 : ℝ) ^ j :=
              mul_le_mul hνε' (pow_le_pow_left₀ hε0.le hεhalf j) (by positivity) (by positivity)
          _ = (δ / 2) * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ']; ring
      have ha_eq : (∑ x ∈ S_corr, ν_corr x * x ^ (j + 1)) ^ 2 ≤
          4 * ((∑ r ∈ S, νraw r * r ^ (j + 1)) ^ 2 + (νraw 0 * ε ^ (j + 1)) ^ 2 +
            (α * rM ^ (j + 1)) ^ 2 + (γ * rP ^ (j + 1)) ^ 2) := by
        rw [hkj]
        set Ssum := ∑ r ∈ S, νraw r * r ^ (j + 1)
        set Bterm := νraw 0 * ε ^ (j + 1)
        set Cterm := α * rM ^ (j + 1)
        set Dterm := γ * rP ^ (j + 1)
        linarith [sq_nonneg (Ssum - Bterm), sq_nonneg (Ssum + Cterm), sq_nonneg (Ssum + Dterm),
          sq_nonneg (Bterm + Cterm), sq_nonneg (Bterm + Dterm), sq_nonneg (Cterm - Dterm),
          show (Ssum + Bterm - Cterm - Dterm) ^ 2 +
              ((Ssum - Bterm) ^ 2 + (Ssum + Cterm) ^ 2 + (Ssum + Dterm) ^ 2 +
              (Bterm + Cterm) ^ 2 + (Bterm + Dterm) ^ 2 + (Cterm - Dterm) ^ 2) =
            4 * (Ssum ^ 2 + Bterm ^ 2 + Cterm ^ 2 + Dterm ^ 2) by ring]
      have hhe1 : (νraw 0 * ε ^ (j + 1)) ^ 2 ≤ g2 (j + 1) := by
        have h1 : (νraw 0 * ε ^ (j + 1)) ^ 2 ≤ ((δ / 2) * (1 / 2 : ℝ) ^ (j + 1)) ^ 2 := by
          rw [← sq_abs (νraw 0 * ε ^ (j + 1))]
          exact pow_le_pow_left₀ (abs_nonneg _) he1 2
        have h2 : ((δ / 2) * (1 / 2 : ℝ) ^ (j + 1)) ^ 2 = (δ / 2) ^ 2 * ((1 / 4 : ℝ) ^ (j + 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
        exact h1.trans_eq h2
      have hhe3 : (α * rM ^ (j + 1)) ^ 2 = g3 (j + 1) := by
        dsimp only [g3]
        rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
      have hhe4 : (γ * rP ^ (j + 1)) ^ 2 = g4 (j + 1) := by
        dsimp only [g4]
        rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
      have hsum4 : (∑ r ∈ S, νraw r * r ^ (j + 1)) ^ 2 + (νraw 0 * ε ^ (j + 1)) ^ 2 +
            (α * rM ^ (j + 1)) ^ 2 + (γ * rP ^ (j + 1)) ^ 2 ≤
          g1 (j + 1) + g2 (j + 1) + g3 (j + 1) + g4 (j + 1) := by
        rw [hhe3, hhe4]
        linarith [hhe1]
      exact ha_eq.trans (mul_le_mul_of_nonneg_left hsum4 (by norm_num))
  have hsum_corr : Summable fun j : ℕ => (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2 :=
    hmaj_sum.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  have hK_corr : ∑' j : ℕ, (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2 ≤
      4 * (2 + 1 / 3 + (2 + 4 / (rP - rM)) ^ 2 / (1 - rM ^ 2) +
        (4 / (rP - rM)) ^ 2 / (1 - rP ^ 2)) * δ ^ 2 := by
    have hts1 := hsum_corr.tsum_le_tsum hpt hmaj_sum
    have hg2 : ∑' j : ℕ, g2 j = (δ / 2) ^ 2 / (1 - (1 / 4 : ℝ)) := by
      simp only [g2]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hg3 : ∑' j : ℕ, g3 j = α ^ 2 / (1 - rM ^ 2) := by
      simp only [g3]; rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hrMsq]; ring
    have hg4 : ∑' j : ℕ, g4 j = γ ^ 2 / (1 - rP ^ 2) := by
      simp only [g4]; rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hrPsq]; ring
    have hg12 : Summable fun j => g1 j + g2 j :=
      hsum.add ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have hg3s : Summable g3 := (summable_geometric_of_lt_one (sq_nonneg _) hrMsq).mul_left _
    have hg4s : Summable g4 := (summable_geometric_of_lt_one (sq_nonneg _) hrPsq).mul_left _
    have hmaj_eq : ∑' j : ℕ, maj j = 4 * ((∑' j, g1 j) + (∑' j, g2 j) + (∑' j, g3 j) + (∑' j, g4 j)) := by
      simp only [maj]
      rw [tsum_mul_left, Summable.tsum_add (hg12.add hg3s) hg4s, Summable.tsum_add hg12 hg3s,
        Summable.tsum_add hsum ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    have hαsq : α ^ 2 ≤ ((2 + 4 / (rP - rM)) * δ) ^ 2 := by
      rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg _) hα_abs 2
    have hγsq : γ ^ 2 ≤ (4 / (rP - rM) * δ) ^ 2 := by
      rw [← sq_abs γ]; exact pow_le_pow_left₀ (abs_nonneg _) hγ_abs 2
    have hg2b : ∑' j : ℕ, g2 j = 1 / 3 * δ ^ 2 := by rw [hg2]; ring
    have hg3b : ∑' j : ℕ, g3 j ≤ (2 + 4 / (rP - rM)) ^ 2 / (1 - rM ^ 2) * δ ^ 2 := by
      rw [hg3]
      calc α ^ 2 / (1 - rM ^ 2) ≤ ((2 + 4 / (rP - rM)) * δ) ^ 2 / (1 - rM ^ 2) :=
            div_le_div_of_nonneg_right hαsq (sub_pos.2 hrMsq).le
        _ = (2 + 4 / (rP - rM)) ^ 2 / (1 - rM ^ 2) * δ ^ 2 := by ring
    have hg4b : ∑' j : ℕ, g4 j ≤ (4 / (rP - rM)) ^ 2 / (1 - rP ^ 2) * δ ^ 2 := by
      rw [hg4]
      calc γ ^ 2 / (1 - rP ^ 2) ≤ (4 / (rP - rM) * δ) ^ 2 / (1 - rP ^ 2) :=
            div_le_div_of_nonneg_right hγsq (sub_pos.2 hrPsq).le
        _ = (4 / (rP - rM)) ^ 2 / (1 - rP ^ 2) * δ ^ 2 := by ring
    linarith [hts1, hmaj_eq, hK, hg2b, hg3b, hg4b]
  -- Stieltjes shift at `z0`
  have hGdiff : |(∑ x ∈ S_corr, ν_corr x / (z0 - x)) - (∑ r ∈ S, νraw r / (z0 - r))| ≤
      (1 / (4 * b * (z0 - b)) + (6 + 8 / (rP - rM)) / (z0 - b)) * δ := by
    have hG := hScorr_eval (fun x => 1 / (z0 - x))
    rw [hS1_orig (fun x => 1 / (z0 - x))] at hG
    simp only [mul_one_div] at hG
    have hz00 : z0 ≠ 0 := by linarith [hrM.trans hrMP, hrPb, hz0]
    have hzε : 0 < z0 - ε := by linarith [hεb]
    have hzb : 0 < z0 - b := sub_pos.2 hz0
    have hzrM : 0 < z0 - rM := by linarith [hrMP.trans hrPb]
    have hzrP : 0 < z0 - rP := by linarith [hrPb]
    have hid : 1 / (z0 - ε) - 1 / (z0 - 0) = ε / (z0 * (z0 - ε)) := by
      field_simp [hz00, hzε.ne']; ring
    have hsub_eq : (∑ x ∈ S_corr, ν_corr x / (z0 - x)) - (∑ r ∈ S, νraw r / (z0 - r)) =
        νraw 0 * (ε / (z0 * (z0 - ε))) - α / (z0 - rM) - γ / (z0 - rP) := by
      rw [hG, hid]; ring
    have hbpos : 0 < b := hrM.trans (hrMP.trans hrPb)
    have h1 : |νraw 0 * (ε / (z0 * (z0 - ε)))| ≤ (1 / (4 * b * (z0 - b))) * δ := by
      have hνε' : |νraw 0| * ε ≤ δ / 4 := by rwa [abs_mul, abs_of_pos hε0] at hνε
      rw [abs_mul, abs_div, abs_of_pos hε0, abs_of_pos (mul_pos (by linarith) hzε)]
      have hden : b * (z0 - b) ≤ z0 * (z0 - ε) :=
        mul_le_mul hz0.le (by linarith [hεb]) hzb.le (by linarith)
      calc |νraw 0| * (ε / (z0 * (z0 - ε)))
          ≤ |νraw 0| * (ε / (b * (z0 - b))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε0.le (mul_pos hbpos hzb) hden)
              (abs_nonneg _)
        _ = (|νraw 0| * ε) / (b * (z0 - b)) := by ring
        _ ≤ (δ / 4) / (b * (z0 - b)) := div_le_div_of_nonneg_right hνε' (mul_pos hbpos hzb).le
        _ = 1 / (4 * b * (z0 - b)) * δ := by field_simp [hbpos.ne', hzb.ne']
    have h2 : |α / (z0 - rM)| ≤ (2 + 4 / (rP - rM)) / (z0 - b) * δ := by
      rw [abs_div, abs_of_pos hzrM]
      calc |α| / (z0 - rM) ≤ |α| / (z0 - b) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hzb (by linarith [hrMP.trans hrPb])
        _ ≤ ((2 + 4 / (rP - rM)) * δ) / (z0 - b) := div_le_div_of_nonneg_right hα_abs hzb.le
        _ = (2 + 4 / (rP - rM)) / (z0 - b) * δ := by ring
    have h3 : |γ / (z0 - rP)| ≤ (4 / (rP - rM)) / (z0 - b) * δ := by
      rw [abs_div, abs_of_pos hzrP]
      calc |γ| / (z0 - rP) ≤ |γ| / (z0 - b) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hzb (by linarith [hrPb])
        _ ≤ (4 / (rP - rM) * δ) / (z0 - b) := div_le_div_of_nonneg_right hγ_abs hzb.le
        _ = (4 / (rP - rM)) / (z0 - b) * δ := by ring
    calc |(∑ x ∈ S_corr, ν_corr x / (z0 - x)) - (∑ r ∈ S, νraw r / (z0 - r))|
        = |νraw 0 * (ε / (z0 * (z0 - ε))) - α / (z0 - rM) - γ / (z0 - rP)| := by rw [hsub_eq]
      _ ≤ |νraw 0 * (ε / (z0 * (z0 - ε))) - α / (z0 - rM)| + |γ / (z0 - rP)| := abs_sub _ _
      _ ≤ |νraw 0 * (ε / (z0 * (z0 - ε)))| + |α / (z0 - rM)| + |γ / (z0 - rP)| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ 1 / (4 * b * (z0 - b)) * δ + (2 + 4 / (rP - rM)) / (z0 - b) * δ +
            (4 / (rP - rM)) / (z0 - b) * δ := add_le_add (add_le_add h1 h2) h3
      _ = (1 / (4 * b * (z0 - b)) + (2 + 8 / (rP - rM)) / (z0 - b)) * δ := by ring
      _ ≤ (1 / (4 * b * (z0 - b)) + (6 + 8 / (rP - rM)) / (z0 - b)) * δ :=
          mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) + 8 / (rP - rM) ≤ 6 + 8 / (rP - rM)) hzb.le))
            hδ.le
  exact ⟨S_corr, ν_corr, hScorr_Ioc, hScorr_zero, hmoment0, hmoment1, hTVcorr,
    hsum_corr, hK_corr, hGdiff⟩

/-- From a reference population in `InCutClassBand` with an interior or `< b` memory `r0 j1 < b`,
construct two effective mass profiles `(mP, mM)` on `(0, b]` preserving zeroth AND first moments
identically, differentiating by `ν_corr`. -/
theorem effective_pair_two_moment {ι : Type*} [DecidableEq ι] (s0 : Finset ι) (m0 r0 : ι → ℝ)
    (b : ℝ) (hm0 : ∀ i ∈ s0, 0 < m0 i) (hr0 : ∀ i ∈ s0, r0 i ∈ Ioc 0 b)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b) :
    let R0 := s0.image r0
    let m0r := refPush s0 m0 r0
    let M0_tot := ∑ x ∈ R0, m0r x
    let μ0 := (∑ x ∈ R0, x * m0r x) / M0_tot
    let rM := μ0 / 2
    let rP := (μ0 + b) / 2
    let Clam := 2 * b / (M0_tot * min (μ0 / 2) ((b - μ0) / 2))
    0 < M0_tot ∧ 0 < rM ∧ rM < μ0 ∧ μ0 < rP ∧ rP < b ∧ 0 < Clam ∧
    ∀ (S : Finset ℝ) (ν : ℝ → ℝ) (Bv : ℝ),
      (∀ x ∈ S, x ∈ Ioc 0 b) → (∀ x ∉ S, ν x = 0) →
      (∑ x ∈ S, ν x) = 0 → (∑ x ∈ S, x * ν x) = 0 →
      (∑ x ∈ S, |ν x|) ≤ Bv → Clam * Bv ≤ 1 / 2 →
      ∃ (Uset TP TM : Finset ℝ) (mP mM : ℝ → ℝ),
        R0 ⊆ TP ∧ R0 ⊆ TM ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∈ Uset, x ∈ Ioc 0 b) ∧
        (∀ x ∈ TP, 0 < mP x ∧ x ∈ Ioc 0 b) ∧
        (∀ x ∈ TM, 0 < mM x ∧ x ∈ Ioc 0 b) ∧
        (∀ x ∈ Uset, x ∉ TP → mP x = 0) ∧
        (∀ x ∈ Uset, x ∉ TM → mM x = 0) ∧
        (∀ x ∉ Uset, mP x = 0 ∧ mM x = 0) ∧
        (∀ f : ℝ → ℝ, (∑ x ∈ Uset, mP x * f x) - (∑ x ∈ Uset, mM x * f x) = ∑ x ∈ S, ν x * f x) ∧
        (∑ x ∈ Uset, mP x) = ∑ i ∈ s0, m0 i ∧
        (∑ x ∈ Uset, mM x) = ∑ i ∈ s0, m0 i ∧
        (∑ x ∈ Uset, x * mP x) = ∑ i ∈ s0, r0 i * m0 i ∧
        (∑ x ∈ Uset, x * mM x) = ∑ i ∈ s0, r0 i * m0 i ∧
        (∀ f : ℝ → ℝ, (∑ x ∈ Uset, (if x ∈ R0 then m0r x else 0) * f x) = ∑ i ∈ s0, m0 i * f (r0 i)) ∧
        (∑ x ∈ Uset, |mP x - (if x ∈ R0 then m0r x else 0)|) ≤ 2 * Clam * M0_tot * Bv ∧
        (∑ x ∈ Uset, |mM x - (if x ∈ R0 then m0r x else 0)|) ≤ 2 * Clam * M0_tot * Bv := by
  classical
  set R0 := s0.image r0
  set m0r := refPush s0 m0 r0
  set M0_tot := ∑ x ∈ R0, m0r x
  set M1_tot := ∑ x ∈ R0, x * m0r x
  have hm0r_pos : ∀ x ∈ R0, 0 < m0r x := fun x hx => refPush_pos_of_mem s0 m0 r0 hm0 hx
  have hR0_Ioc : ∀ x ∈ R0, x ∈ Ioc 0 b := fun x hx => refPush_mem_Ioc s0 r0 b hr0 hx
  have hrj_mem : r0 j1 ∈ R0 := Finset.mem_image_of_mem r0 hj1
  have hM0_pos : 0 < M0_tot := (hm0r_pos _ hrj_mem).trans_le
    (Finset.single_le_sum (fun x hx => (hm0r_pos x hx).le) hrj_mem)
  have hM1_pos : 0 < M1_tot := by
    have ht : 0 < r0 j1 * m0r (r0 j1) := mul_pos (hr0 j1 hj1).1 (hm0r_pos _ hrj_mem)
    exact ht.trans_le (Finset.single_le_sum (fun x hx =>
      mul_nonneg (hR0_Ioc x hx).1.le (hm0r_pos x hx).le) hrj_mem)
  have hM1_lt : M1_tot < b * M0_tot := by
    have hbdiff : 0 < ∑ x ∈ R0, (b - x) * m0r x := by
      have ht : 0 < (b - r0 j1) * m0r (r0 j1) := mul_pos (sub_pos.2 hrj) (hm0r_pos _ hrj_mem)
      exact ht.trans_le (Finset.single_le_sum (fun x hx =>
        mul_nonneg (sub_nonneg.2 (hR0_Ioc x hx).2) (hm0r_pos x hx).le) hrj_mem)
    have hsplit : ∑ x ∈ R0, (b - x) * m0r x = b * M0_tot - M1_tot := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    linarith
  set μ0 := M1_tot / M0_tot
  have hμ0_pos : 0 < μ0 := div_pos hM1_pos hM0_pos
  have hμ0_lt : μ0 < b := (div_lt_iff₀ hM0_pos).2 hM1_lt
  set rM := μ0 / 2
  set rP := (μ0 + b) / 2
  have hb_pos : 0 < b := hμ0_pos.trans hμ0_lt
  have hrM_pos : 0 < rM := by positivity
  have hrM_lt : rM < μ0 := by dsimp only [rM]; linarith
  have hμ0_ltP : μ0 < rP := by dsimp only [rP]; linarith
  have hrP_lt : rP < b := by dsimp only [rP]; linarith
  have hrPM : 0 < rP - rM := by linarith
  have hm_pos : 0 < min (μ0 / 2) ((b - μ0) / 2) := lt_min (by positivity) (by linarith)
  set Clam := 2 * b / (M0_tot * min (μ0 / 2) ((b - μ0) / 2))
  have hClam_pos : 0 < Clam := by positivity
  refine ⟨hM0_pos, hrM_pos, hrM_lt, hμ0_ltP, hrP_lt, hClam_pos, ?_⟩
  intro S ν Bv hS hν0 hsum0 hsum1 hTV hlam
  have hBv0 : 0 ≤ Bv := (Finset.sum_nonneg fun x _ => abs_nonneg (ν x)).trans hTV
  let p : ℝ → ℝ := fun x => max (ν x) 0
  let n : ℝ → ℝ := fun x => max (-ν x) 0
  have hp0 (x : ℝ) : 0 ≤ p x := le_max_right _ _
  have hn0 (x : ℝ) : 0 ≤ n x := le_max_right _ _
  have hpn (x : ℝ) : p x - n x = ν x ∧ p x + n x = |ν x| := by
    by_cases h : 0 ≤ ν x
    · simp only [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      exact ⟨sub_zero _, add_zero _⟩
    · have h' := le_of_not_ge h
      simp only [p, n, max_eq_right h', max_eq_left (neg_nonneg.mpr h'), abs_of_nonpos h']
      exact ⟨by ring, zero_add _⟩
  have hpn_zero : ∀ x ∉ S, p x = 0 ∧ n x = 0 := fun x hx => by
    have := hν0 x hx; simp [p, n, this]
  set V0 := ∑ x ∈ S, n x
  set V1 := ∑ x ∈ S, x * n x
  have hV0_pos : 0 ≤ V0 := Finset.sum_nonneg fun x _ => hn0 x
  have hV0_eq : (∑ x ∈ S, p x) = V0 := by
    have : (∑ x ∈ S, p x) - V0 = ∑ x ∈ S, ν x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => (hpn x).1
    linarith [hsum0]
  have hV1_eq : (∑ x ∈ S, x * p x) = V1 := by
    have : (∑ x ∈ S, x * p x) - V1 = ∑ x ∈ S, x * ν x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := (hpn x).1; rw [← this]; ring
    linarith [hsum1]
  have hV0_bd : V0 ≤ Bv / 2 := by
    have hsum_abs : (∑ x ∈ S, p x) + V0 = ∑ x ∈ S, |ν x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => (hpn x).2
    linarith [hV0_eq, hTV]
  have hV1_nn : 0 ≤ V1 := Finset.sum_nonneg fun x hx => mul_nonneg (hS x hx).1.le (hn0 x)
  have hV1_bd : V1 ≤ b * V0 := by
    calc V1 = ∑ x ∈ S, x * n x := rfl
      _ ≤ ∑ x ∈ S, b * n x := Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_right (hS x hx).2 (hn0 x)
      _ = b * V0 := (Finset.mul_sum _ _ _).symm
  set lamv := Clam * Bv
  have hlamv0 : 0 ≤ lamv := by positivity
  set ζP := (lamv * (M1_tot - rM * M0_tot) - (V1 - rM * V0)) / (rP - rM)
  set ζM := (lamv * (rP * M0_tot - M1_tot) - (rP * V0 - V1)) / (rP - rM)
  have hζP_nn : 0 ≤ ζP := by
    have h1 : lamv * (M1_tot - rM * M0_tot) ≥ b * Bv := by
      have hm1 : min (μ0 / 2) ((b - μ0) / 2) ≤ μ0 / 2 := min_le_left _ _
      have heq : M1_tot - rM * M0_tot = M0_tot * (μ0 / 2) := by
        simp only [μ0, rM]; field_simp [hM0_pos.ne']; ring
      rw [heq]
      calc b * Bv ≤ (2 * b) * Bv := by nlinarith
        _ = (2 * b / (M0_tot * (μ0 / 2))) * Bv * (M0_tot * (μ0 / 2)) := by
            field_simp [hM0_pos.ne', hμ0_pos.ne']
        _ ≤ Clam * Bv * (M0_tot * (μ0 / 2)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hBv0) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hm1 hM0_pos.le)
    have h2 : V1 - rM * V0 ≤ b * Bv := by
      have : 0 ≤ rM * V0 := mul_nonneg hrM_pos.le hV0_pos
      linarith [hV1_bd, show b * V0 ≤ b * Bv by nlinarith [hb_pos, hV0_bd]]
    exact div_nonneg (by linarith) hrPM.le
  have hζM_nn : 0 ≤ ζM := by
    have h1 : lamv * (rP * M0_tot - M1_tot) ≥ b * Bv := by
      have hm2 : min (μ0 / 2) ((b - μ0) / 2) ≤ (b - μ0) / 2 := min_le_right _ _
      have hbμ : 0 < (b - μ0) / 2 := by linarith
      have heq : rP * M0_tot - M1_tot = M0_tot * ((b - μ0) / 2) := by
        simp only [μ0, rP]; field_simp [hM0_pos.ne']; ring
      rw [heq]
      calc b * Bv ≤ (2 * b) * Bv := by nlinarith
        _ = (2 * b / (M0_tot * ((b - μ0) / 2))) * Bv * (M0_tot * ((b - μ0) / 2)) := by
            rw [mul_right_comm _ Bv _, div_mul_cancel₀ _ (mul_pos hM0_pos hbμ).ne']
        _ ≤ Clam * Bv * (M0_tot * ((b - μ0) / 2)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hBv0) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hm2 hM0_pos.le)
    have h2 : rP * V0 - V1 ≤ b * Bv := by
      have : rP * V0 ≤ b * V0 := mul_le_mul_of_nonneg_right hrP_lt.le hV0_pos
      linarith [hV1_nn, show b * V0 ≤ b * Bv by nlinarith [hb_pos, hV0_bd]]
    exact div_nonneg (by linarith) hrPM.le
  have hζ_sum : ζM + ζP = lamv * M0_tot - V0 := by
    simp only [ζM, ζP]; field_simp [hrPM.ne']; ring
  have hζ_mom : rM * ζM + rP * ζP = lamv * M1_tot - V1 := by
    simp only [ζM, ζP]; field_simp [hrPM.ne']; ring
  set Uset : Finset ℝ := R0 ∪ S ∪ {rM, rP}
  let zeta : ℝ → ℝ := fun x => (if x = rM then ζM else 0) + (if x = rP then ζP else 0)
  let mP : ℝ → ℝ := fun x =>
    (1 - lamv) * (if x ∈ R0 then m0r x else 0) + zeta x + (if x ∈ S then p x else 0)
  let mM : ℝ → ℝ := fun x =>
    (1 - lamv) * (if x ∈ R0 then m0r x else 0) + zeta x + (if x ∈ S then n x else 0)
  have hzeta_nn (x : ℝ) : 0 ≤ zeta x := by
    dsimp only [zeta]; split_ifs <;> linarith
  have hmP_nn (x : ℝ) : 0 ≤ mP x := by
    dsimp only [mP]
    have h1 : 0 ≤ (1 - lamv) * (if x ∈ R0 then m0r x else 0) := by
      split_ifs with h
      · exact mul_nonneg (by linarith) (hm0r_pos x h).le
      · rw [mul_zero]
    have h2 : 0 ≤ (if x ∈ S then p x else 0) := by split_ifs <;> [exact hp0 x; exact le_rfl]
    linarith [hzeta_nn x]
  have hmM_nn (x : ℝ) : 0 ≤ mM x := by
    dsimp only [mM]
    have h1 : 0 ≤ (1 - lamv) * (if x ∈ R0 then m0r x else 0) := by
      split_ifs with h
      · exact mul_nonneg (by linarith) (hm0r_pos x h).le
      · rw [mul_zero]
    have h2 : 0 ≤ (if x ∈ S then n x else 0) := by split_ifs <;> [exact hn0 x; exact le_rfl]
    linarith [hzeta_nn x]
  set TP : Finset ℝ := Uset.filter (fun x => 0 < mP x)
  set TM : Finset ℝ := Uset.filter (fun x => 0 < mM x)
  have hU_Ioc : ∀ x ∈ Uset, x ∈ Ioc 0 b := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rcases Finset.mem_union.1 h with h' | h'
      · exact hR0_Ioc x h'
      · exact hS x h'
    · rcases Finset.mem_insert.1 h with rfl | h'
      · exact ⟨hrM_pos, (hrM_lt.trans (hμ0_ltP.trans hrP_lt)).le⟩
      · rw [Finset.mem_singleton.1 h']
        exact ⟨hrM_pos.trans (hrM_lt.trans hμ0_ltP), hrP_lt.le⟩
  have hR0_TP : R0 ⊆ TP := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hx))), by
    dsimp only [mP]; simp only [hx, ↓reduceIte]
    have : 0 < (1 - lamv) * m0r x := mul_pos (by linarith) (hm0r_pos x hx)
    have h2 : 0 ≤ (if x ∈ S then p x else 0) := by split_ifs <;> [exact hp0 x; exact le_rfl]
    linarith [hzeta_nn x]⟩
  have hR0_TM : R0 ⊆ TM := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hx))), by
    dsimp only [mM]; simp only [hx, ↓reduceIte]
    have : 0 < (1 - lamv) * m0r x := mul_pos (by linarith) (hm0r_pos x hx)
    have h2 : 0 ≤ (if x ∈ S then n x else 0) := by split_ifs <;> [exact hn0 x; exact le_rfl]
    linarith [hzeta_nn x]⟩
  have hTP_sub : TP ⊆ Uset := Finset.filter_subset _ _
  have hTM_sub : TM ⊆ Uset := Finset.filter_subset _ _
  have hzero_out : ∀ x ∉ Uset, mP x = 0 ∧ mM x = 0 := by
    intro x hx
    have hxR0 : x ∉ R0 := fun h => hx (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl h))))
    have hxS : x ∉ S := fun h => hx (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr h))))
    have hxrM : x ≠ rM := fun h => hx (Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inl h))))
    have hxrP : x ≠ rP := fun h => hx (Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))))
    simp [mP, mM, zeta, hxR0, hxS, hxrM, hxrP]
  have hTP_zero : ∀ x ∈ Uset, x ∉ TP → mP x = 0 := fun x hx hxT => by
    have hnot : ¬ (0 < mP x) := fun h => hxT (Finset.mem_filter.2 ⟨hx, h⟩)
    linarith [hmP_nn x]
  have hTM_zero : ∀ x ∈ Uset, x ∉ TM → mM x = 0 := fun x hx hxT => by
    have hnot : ¬ (0 < mM x) := fun h => hxT (Finset.mem_filter.2 ⟨hx, h⟩)
    linarith [hmM_nn x]
  have hrM_mem : rM ∈ Uset := Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inl rfl)))
  have hrP_mem : rP ∈ Uset := Finset.mem_union.2 (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))))
  have hzeta_sum : ∀ f : ℝ → ℝ, (∑ x ∈ Uset, zeta x * f x) = ζM * f rM + ζP * f rP := by
    intro f
    have hsplit : ∀ x ∈ Uset, zeta x * f x = (if x = rM then ζM * f x else 0) + (if x = rP then ζP * f x else 0) := by
      intro x _; simp only [zeta]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hrM_mem, hrP_mem, ↓reduceIte]
  have href_sum : ∀ f : ℝ → ℝ, (∑ x ∈ Uset, (if x ∈ R0 then m0r x else 0) * f x) = ∑ i ∈ s0, m0 i * f (r0 i) := by
    intro f
    have hsplit : ∀ x ∈ Uset, (if x ∈ R0 then m0r x else 0) * f x = if x ∈ R0 then m0r x * f x else 0 := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.subset_union_left.trans Finset.subset_union_left)]
    exact refPush_sum s0 m0 r0 f
  have hR0_sum : ∀ g : ℝ → ℝ, (∑ x ∈ Uset, (if x ∈ R0 then m0r x else 0) * g x) = ∑ x ∈ R0, m0r x * g x := by
    intro g
    have hsplit : ∀ x ∈ Uset, (if x ∈ R0 then m0r x else 0) * g x = if x ∈ R0 then m0r x * g x else 0 := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.subset_union_left.trans Finset.subset_union_left)]
  have hp_sum : ∀ g : ℝ → ℝ, (∑ x ∈ Uset, (if x ∈ S then p x else 0) * g x) = ∑ x ∈ S, p x * g x := by
    intro g
    have hsplit : ∀ x ∈ Uset, (if x ∈ S then p x else 0) * g x = if x ∈ S then p x * g x else 0 := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.subset_union_right.trans Finset.subset_union_left)]
  have hn_sum : ∀ g : ℝ → ℝ, (∑ x ∈ Uset, (if x ∈ S then n x else 0) * g x) = ∑ x ∈ S, n x * g x := by
    intro g
    have hsplit : ∀ x ∈ Uset, (if x ∈ S then n x else 0) * g x = if x ∈ S then n x * g x else 0 := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.subset_union_right.trans Finset.subset_union_left)]
  have hmP_eval : ∀ g : ℝ → ℝ, (∑ x ∈ Uset, mP x * g x) =
      (1 - lamv) * (∑ x ∈ R0, m0r x * g x) + (ζM * g rM + ζP * g rP) + ∑ x ∈ S, p x * g x := by
    intro g
    have hsplit : ∀ x ∈ Uset, mP x * g x =
        ((1 - lamv) * ((if x ∈ R0 then m0r x else 0) * g x) + zeta x * g x) + (if x ∈ S then p x else 0) * g x := by
      intro x _; simp only [mP]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hR0_sum g, hzeta_sum g, hp_sum g]
  have hmM_eval : ∀ g : ℝ → ℝ, (∑ x ∈ Uset, mM x * g x) =
      (1 - lamv) * (∑ x ∈ R0, m0r x * g x) + (ζM * g rM + ζP * g rP) + ∑ x ∈ S, n x * g x := by
    intro g
    have hsplit : ∀ x ∈ Uset, mM x * g x =
        ((1 - lamv) * ((if x ∈ R0 then m0r x else 0) * g x) + zeta x * g x) + (if x ∈ S then n x else 0) * g x := by
      intro x _; simp only [mM]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hR0_sum g, hzeta_sum g, hn_sum g]
  have hdiff : ∀ f : ℝ → ℝ, (∑ x ∈ Uset, mP x * f x) - (∑ x ∈ Uset, mM x * f x) = ∑ x ∈ S, ν x * f x := by
    intro f
    rw [hmP_eval f, hmM_eval f]
    have : (∑ x ∈ S, p x * f x) - ∑ x ∈ S, n x * f x = ∑ x ∈ S, ν x * f x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← (hpn x).1]; ring
    linarith
  have hmP_mass : (∑ x ∈ Uset, mP x) = ∑ i ∈ s0, m0 i := by
    have h1 := hmP_eval (fun _ => 1)
    have h2 := href_sum (fun _ => 1)
    have hR01 : (∑ x ∈ R0, m0r x) = M0_tot := rfl
    have hM0eq : M0_tot = ∑ i ∈ s0, m0 i := by
      rw [hR0_sum (fun _ => 1)] at h2
      simpa only [mul_one] using h2
    simp only [mul_one] at h1
    rw [h1, hR01, hζ_sum, hV0_eq, ← hM0eq]; ring
  have hmM_mass : (∑ x ∈ Uset, mM x) = ∑ i ∈ s0, m0 i := by
    have h1 := hmM_eval (fun _ => 1)
    have h2 := href_sum (fun _ => 1)
    have hM0eq : M0_tot = ∑ i ∈ s0, m0 i := by
      rw [hR0_sum (fun _ => 1)] at h2
      simpa only [mul_one] using h2
    simp only [mul_one] at h1
    rw [h1, show (∑ x ∈ R0, m0r x) = M0_tot from rfl, hζ_sum,
      show (∑ x ∈ S, n x) = V0 from rfl, ← hM0eq]; ring
  have hmP_mom1 : (∑ x ∈ Uset, x * mP x) = ∑ i ∈ s0, r0 i * m0 i := by
    have h1 := hmP_eval (fun x => x)
    have h2 := href_sum (fun x => x)
    have hl : (∑ x ∈ Uset, x * mP x) = ∑ x ∈ Uset, mP x * x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hR : (∑ x ∈ R0, m0r x * x) = M1_tot := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hM1eq : M1_tot = ∑ i ∈ s0, r0 i * m0 i := by
      rw [← hR, ← hR0_sum (fun x => x), h2]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hp1 : (∑ x ∈ S, p x * x) = V1 := by
      rw [← hV1_eq]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hl, h1, hR, show ζM * rM + ζP * rP = rM * ζM + rP * ζP by ring, hζ_mom, hp1, ← hM1eq]; ring
  have hmM_mom1 : (∑ x ∈ Uset, x * mM x) = ∑ i ∈ s0, r0 i * m0 i := by
    have h1 := hmM_eval (fun x => x)
    have h2 := href_sum (fun x => x)
    have hl : (∑ x ∈ Uset, x * mM x) = ∑ x ∈ Uset, mM x * x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hR : (∑ x ∈ R0, m0r x * x) = M1_tot := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hM1eq : M1_tot = ∑ i ∈ s0, r0 i * m0 i := by
      rw [← hR, ← hR0_sum (fun x => x), h2]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hn1 : (∑ x ∈ S, n x * x) = V1 := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hl, h1, hR, show ζM * rM + ζP * rP = rM * ζM + rP * ζP by ring, hζ_mom, hn1, ← hM1eq]; ring
  have htvP : (∑ x ∈ Uset, |mP x - (if x ∈ R0 then m0r x else 0)|) ≤ 2 * Clam * M0_tot * Bv := by
    have htri : ∀ x ∈ Uset, |mP x - (if x ∈ R0 then m0r x else 0)| ≤
        lamv * (if x ∈ R0 then m0r x else 0) + zeta x + (if x ∈ S then p x else 0) := by
      intro x _
      have heq : mP x - (if x ∈ R0 then m0r x else 0) =
          -(lamv * (if x ∈ R0 then m0r x else 0)) + (zeta x + (if x ∈ S then p x else 0)) := by
        simp only [mP]; ring
      have ha1 : |-(lamv * (if x ∈ R0 then m0r x else 0))| = lamv * (if x ∈ R0 then m0r x else 0) := by
        rw [abs_neg, abs_of_nonneg]
        split_ifs with h
        · exact mul_nonneg hlamv0 (hm0r_pos x h).le
        · rw [mul_zero]
      have ha2 : |zeta x + (if x ∈ S then p x else 0)| = zeta x + (if x ∈ S then p x else 0) := by
        rw [abs_of_nonneg]
        have : 0 ≤ (if x ∈ S then p x else 0) := by split_ifs <;> [exact hp0 x; exact le_rfl]
        linarith [hzeta_nn x]
      rw [heq]; linarith [abs_add_le (-(lamv * (if x ∈ R0 then m0r x else 0))) (zeta x + (if x ∈ S then p x else 0))]
    refine (Finset.sum_le_sum htri).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hr1 : ∑ x ∈ Uset, (if x ∈ R0 then m0r x else 0) = M0_tot := by
      simpa only [mul_one] using hR0_sum (fun _ => 1)
    have hz1 : ∑ x ∈ Uset, zeta x = ζM + ζP := by
      simpa only [mul_one] using hzeta_sum (fun _ => 1)
    have hp1 : ∑ x ∈ Uset, (if x ∈ S then p x else 0) = V0 := by
      simpa only [mul_one, hV0_eq] using hp_sum (fun _ => 1)
    rw [hr1, hz1, hp1, hζ_sum]
    linarith [show lamv * M0_tot + (lamv * M0_tot - V0) + V0 = 2 * Clam * M0_tot * Bv by simp only [lamv]; ring]
  have htvM : (∑ x ∈ Uset, |mM x - (if x ∈ R0 then m0r x else 0)|) ≤ 2 * Clam * M0_tot * Bv := by
    have htri : ∀ x ∈ Uset, |mM x - (if x ∈ R0 then m0r x else 0)| ≤
        lamv * (if x ∈ R0 then m0r x else 0) + zeta x + (if x ∈ S then n x else 0) := by
      intro x _
      have heq : mM x - (if x ∈ R0 then m0r x else 0) =
          -(lamv * (if x ∈ R0 then m0r x else 0)) + (zeta x + (if x ∈ S then n x else 0)) := by
        simp only [mM]; ring
      have ha1 : |-(lamv * (if x ∈ R0 then m0r x else 0))| = lamv * (if x ∈ R0 then m0r x else 0) := by
        rw [abs_neg, abs_of_nonneg]
        split_ifs with h
        · exact mul_nonneg hlamv0 (hm0r_pos x h).le
        · rw [mul_zero]
      have ha2 : |zeta x + (if x ∈ S then n x else 0)| = zeta x + (if x ∈ S then n x else 0) := by
        rw [abs_of_nonneg]
        have : 0 ≤ (if x ∈ S then n x else 0) := by split_ifs <;> [exact hn0 x; exact le_rfl]
        linarith [hzeta_nn x]
      rw [heq]; linarith [abs_add_le (-(lamv * (if x ∈ R0 then m0r x else 0))) (zeta x + (if x ∈ S then n x else 0))]
    refine (Finset.sum_le_sum htri).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hr1 : ∑ x ∈ Uset, (if x ∈ R0 then m0r x else 0) = M0_tot := by
      simpa only [mul_one] using hR0_sum (fun _ => 1)
    have hz1 : ∑ x ∈ Uset, zeta x = ζM + ζP := by
      simpa only [mul_one] using hzeta_sum (fun _ => 1)
    have hn1 : ∑ x ∈ Uset, (if x ∈ S then n x else 0) = V0 := by
      simpa only [mul_one] using hn_sum (fun _ => 1)
    rw [hr1, hz1, hn1, hζ_sum]
    linarith [show lamv * M0_tot + (lamv * M0_tot - V0) + V0 = 2 * Clam * M0_tot * Bv by simp only [lamv]; ring]
  exact ⟨Uset, TP, TM, mP, mM, hR0_TP, hR0_TM, hTP_sub, hTM_sub, hU_Ioc,
    fun x hx => ⟨(Finset.mem_filter.1 hx).2, hU_Ioc x (hTP_sub hx)⟩,
    fun x hx => ⟨(Finset.mem_filter.1 hx).2, hU_Ioc x (hTM_sub hx)⟩,
    hTP_zero, hTM_zero, hzero_out, hdiff, hmP_mass, hmM_mass, hmP_mom1, hmM_mom1, href_sum, htvP, htvM⟩

set_option maxHeartbeats 1600000 in
/-- **Main Theorem 7.4(ii), deterministic two-moment band version.**
Given any reference population `M₀` in `InCutClassBand` with some `r0 j1 < b` and `Q'(z0) ≠ 0`,
for any two-moment-balanced perturbation `ν_corr` on `(0, b]` of small TV norm `Bv ≤ τs`,
there exist two populations `M_+` (`TP, wP`) and `M_-` (`TM, wM`) on `(0, b]` with strictly positive
weights and **exact** primitive weight `∑ w± = ∑ w₀ ∈ [Wmin, Wmax]`, genuine TV distance at most
`Ctv * Bv` to `M₀`, matching tap difference, post-cut roots `RP, RM` within `C_R * Bv` of `z0`, and
post-cut budget gap `≥ Cg |G_ν(RM)| - Ce (√N √Kk + Bv b^N)`. -/
theorem band_pair_alternatives {ι : Type*} [DecidableEq ι] (s0 : Finset ι) (w0 r0 : ι → ℝ)
    (a t c θ b μ f Wmin Wmax D z0 δ1 ν κp m : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hb1 : b < 1)
    (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClassBand a t c θ b f Wmin Wmax s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ τs > 0, ∃ Ctv > 0, ∃ C_R > 0, ∃ Cg > 0, ∃ Ce ≥ 0, ∀ (S : Finset ℝ) (νd : ℝ → ℝ) (Bv Kk : ℝ) (N : ℕ),
      (∀ x ∈ S, x ∈ Ioc 0 b) → (∀ x ∉ S, νd x = 0) →
      (∑ x ∈ S, νd x) = 0 → (∑ x ∈ S, x * νd x) = 0 →
      (∑ x ∈ S, |νd x|) ≤ Bv → Bv ≤ τs →
      Summable (fun j : ℕ => (∑ x ∈ S, νd x * x ^ j) ^ 2) →
      (∑' j : ℕ, (∑ x ∈ S, νd x * x ^ j) ^ 2) ≤ Kk →
      ∃ (Uset TP TM : Finset ℝ) (wP wM : ℝ → ℝ) (RP RM : ℝ),
        (s0.image r0) ⊆ Uset ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∉ TP, wP x = 0) ∧ (∀ x ∉ TM, wM x = 0) ∧
        InCutClassBand a t c θ b f Wmin Wmax TP wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClassBand a t c θ b f Wmin Wmax TM wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ x ∈ TP, wP x) = ∑ i ∈ s0, w0 i ∧
        (∑ x ∈ TM, wM x) = ∑ i ∈ s0, w0 i ∧
        (∑ x ∈ Uset, |wP x - refPush s0 w0 r0 x|) ≤ Ctv * Bv ∧
        (∑ x ∈ Uset, |wM x - refPush s0 w0 r0 x|) ≤ Ctv * Bv ∧
        |RP - z0| ≤ C_R * Bv ∧ |RM - z0| ≤ C_R * Bv ∧
        (∀ j, populationTap TP wP id D a (dealerImpact a t c D) j -
            populationTap TM wM id D a (dealerImpact a t c D) j =
            (dealerImpact a t c D / D) * ∑ x ∈ S, νd x * x ^ j) ∧
        Cg * |∑ x ∈ S, νd x / (RM - x)| - Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) ≤
          |priceCutBudget a RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP) -
            priceCutBudget a RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)| := by
  classical
  obtain ⟨hcls0, hstrict0, hWmin0, hWmax0⟩ := hcls
  obtain ⟨_, hr0, hD, hpre0, hpre, hz0, hzf, hpost0, hslope0, habove0, hbud0⟩ := hcls0
  have hw0 : ∀ i ∈ s0, 0 < w0 i := fun i hi => (hstrict0 i hi).1
  have hr0Ioc : ∀ i ∈ s0, r0 i ∈ Ioc 0 b := fun i hi => (hstrict0 i hi).2
  have hb0 : 0 < b := lt_of_lt_of_le (hr0Ioc j1 hj1).1 hrj.le
  set I := dealerImpact a t c
  set S0 := finiteStieltjes s0 w0 r0
  set m0 := effectiveMass w0 r0 D a
  have hDa : 0 < D - a := by linarith [hD.1]
  have hbf : b < f := by linarith
  have hzb : b < z0 := hbf.trans_le hz0.1
  have hw0n : ∀ i ∈ s0, 0 ≤ w0 i := fun i hi => (hw0 i hi).le
  have hWpos : 0 < ∑ i ∈ s0, w0 i :=
    (hw0 j1 hj1).trans_le (Finset.single_le_sum (fun i hi => (hw0 i hi).le) hj1)
  have hSpos (x : ℝ) (hx : x ∈ Icc f 1) : 0 < S0 x :=
    hWpos.trans_le (finite_stieltjes_mass_bounds s0 w0 r0 b μ x hμ (hfμ.trans hx.1) hx.2 hw0n hr0).1
  have hf1 : f ≤ 1 := hD.1.trans hD.2
  have h1mem : (1 : ℝ) ∈ Icc f 1 := ⟨hf1, le_rfl⟩
  have hIpos (x : ℝ) (hx : x ∈ Icc f 1) := dealerImpact_pos a t c f x ha ht hc hf hx
  have hz1 : z0 < 1 := by
    rcases lt_or_eq_of_le hz0.2 with h | h
    · exact h
    · exfalso; rw [h] at hpost0
      have := mul_pos (mul_pos hθ (hIpos 1 h1mem).1) (hSpos 1 h1mem); linarith
  have hDz : D < z0 := by
    have hD1 : D < 1 := by
      have := hIpos D hD
      have := hSpos D hD
      nlinarith [hpre0]
    have hval : D - 1 + θ * I D * S0 D < 0 := by
      have hIS : I D * S0 D = 1 - D := by linarith
      rw [mul_assoc, hIS]
      nlinarith [hD1, hθ1]
    by_contra hcon; push Not at hcon
    rcases lt_or_eq_of_le hcon with h | h
    · have := habove0 D ⟨h, hD.2⟩; linarith
    · rw [← h] at hval; linarith
  obtain ⟨rq, hrq, hqloc⟩ := strictDeriv_local_lower (cutQ a t c) _ z0
    (cutQ_hasStrictDerivAt a t c z0 ht ha (hf.trans_le hz0.1) hz1) hQ
  have hm0p : ∀ i ∈ s0, 0 < m0 i := fun i hi => by
    simp only [m0, effectiveMass]
    exact div_pos (mul_pos (hw0 i hi) hDa) (by linarith [(hr0 i hi).2, hD.1])
  have hm0n : ∀ i ∈ s0, 0 ≤ m0 i := fun i hi => (hm0p i hi).le
  have heff := effective_pair_two_moment s0 m0 r0 b hm0p hr0Ioc j1 hj1 hrj
  obtain ⟨hM0_pos, _, _, _, _, hClam_pos, heff_fn⟩ := heff
  set R0 := s0.image r0
  set m0r := refPush s0 m0 r0
  set M0_tot := ∑ x ∈ R0, m0r x
  set μ0 := (∑ x ∈ R0, x * m0r x) / M0_tot
  set rM := μ0 / 2
  set rP := (μ0 + b) / 2
  set Clam := 2 * b / (M0_tot * min (μ0 / 2) ((b - μ0) / 2))
  set Cm := 2 * Clam * M0_tot
  have hCm0 : 0 < Cm := by positivity
  set U := (∑ i ∈ s0, w0 i) + 1
  set LI := c / t + c * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / t ^ 2
  have hLI0 : 0 ≤ LI := by positivity
  set K := 1 + θ * ((c / t) * (U / μ ^ 2) + LI * (U / μ))
  have hK0 : 0 < K := by
    have hU0 : 0 ≤ U := by positivity
    positivity
  set Q' := deriv (cutQ a t c) z0
  set εr := min (min (δ1 / 2) ((1 - z0) / 2)) (min rq ((z0 - D) / 2))
  have hεr_pos : 0 < εr := lt_min (lt_min (by positivity) (by linarith)) (lt_min hrq (by linarith))
  have hεδ : εr ≤ δ1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : z0 + εr < 1 := by
    have : εr ≤ (1 - z0) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hεrq : εr ≤ rq := (min_le_right _ _).trans (min_le_left _ _)
  have hεDz : εr ≤ (z0 - D) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set C_F := θ * (c / t) / ((D - a) * μ) * Cm
  have hCF_pos : 0 < C_F := by positivity
  set C_R := 2 * C_F / ν
  have hCR_pos : 0 < C_R := by positivity
  set τ1 := κp * μ * (D - a) * t / (2 * c)
  set τ2 := (ν / 2) * (D - a) / (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)))
  set τ3 := m * μ * t / (2 * c)
  set τ4 := D - a
  set τ5 := S0 1 * μ * (D - a) / 2
  set τlam := 1 / (2 * Clam)
  set τroot := (ν / 2) * εr / (C_F + 1)
  have hS01 := hSpos 1 h1mem
  have hτ1p : 0 < τ1 := by positivity
  have hτ2p : 0 < τ2 := by
    have : 0 < θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)) := by positivity
    positivity
  have hτ3p : 0 < τ3 := by positivity
  have hτ5p : 0 < τ5 := by positivity
  have hτlamp : 0 < τlam := by positivity
  have hτrootp : 0 < τroot := by positivity
  set τm := min (min τ1 τ2) (min (min τ3 τ4) τ5)
  have hτmp : 0 < τm := lt_min (lt_min hτ1p hτ2p) (lt_min (lt_min hτ3p hDa) hτ5p)
  set τs := min (min τlam τroot) (τm / Cm)
  have hτsp : 0 < τs := lt_min (lt_min hτlamp hτrootp) (div_pos hτmp hCm0)
  set Lq := 2 * c / (t * (1 - z0))
  have hLq0 : 0 ≤ Lq := by have : 0 < 1 - z0 := sub_pos.2 hz1; positivity
  set Cg := θ * (S0 1 / 2) * (|Q'| / 2) * (θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) / K
  have hf_pos : 0 < f := by linarith [hb0]
  have hCgp : 0 < Cg := by
    have : 0 < |Q'| := abs_pos.2 hQ
    have : 0 < (z0 - D) / 2 := by linarith
    positivity
  set Ce := θ * Lq / (D - a) * (1 + 1 / (1 - b))
  have hCe0 : 0 ≤ Ce := by have := sub_pos.2 hb1; positivity
  refine ⟨τs, hτsp, Cm / (D - a), by positivity, C_R, hCR_pos, Cg, hCgp, Ce, hCe0, ?_⟩
  intro S νd Bv Kk N hS hν0 hsum0 hsum1 hTV hBv hks hK
  have hBv0 : 0 ≤ Bv := (Finset.sum_nonneg fun x _ => abs_nonneg (νd x)).trans hTV
  set τ := Cm * Bv
  have hτ0 : 0 ≤ τ := by positivity
  have hτle : τ ≤ τm := by
    have := hBv.trans (min_le_right _ _)
    rw [le_div_iff₀ hCm0] at this; rw [show τ = Cm * Bv from rfl]; linarith
  have hτ1' : τ ≤ τ1 := hτle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2' : τ ≤ τ2 := hτle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3' : τ ≤ τ3 := hτle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτ4' : τ ≤ τ4 := hτle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hτ5' : τ ≤ τ5 := hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB_lam : Clam * Bv ≤ 1 / 2 := by
    have h1 := hBv.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [show τlam = 1 / (2 * Clam) from rfl, le_div_iff₀ (by positivity)] at h1
    linarith
  have hB_root : C_F * Bv < (ν / 2) * εr := by
    have h1 := hBv.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [show τroot = (ν / 2) * εr / (C_F + 1) from rfl, le_div_iff₀ (by positivity)] at h1
    nlinarith [hBv0]
  obtain ⟨Uset, TP, TM, mP, mM, hR0P, hR0M, hTPsub, hTMsub, hUIoc, hTPpos, hTMpos, hTP0, hTM0,
    hm_out, hdiff, hmP_mass, hmM_mass, hmP_mom1, hmM_mom1, href_sum, htvP, htvM⟩ :=
    heff_fn S νd Bv hS hν0 hsum0 hsum1 hTV hB_lam
  have hUIcc : ∀ x ∈ Uset, id x ∈ Icc 0 b := fun x hx => ⟨(hUIoc x hx).1.le, (hUIoc x hx).2⟩
  have hmP_nn : ∀ x ∈ Uset, 0 ≤ mP x := fun x hx => by
    by_cases hT : x ∈ TP
    · exact (hTPpos x hT).1.le
    · rw [hTP0 x hx hT]
  have hmM_nn : ∀ x ∈ Uset, 0 ≤ mM x := fun x hx => by
    by_cases hT : x ∈ TM
    · exact (hTMpos x hT).1.le
    · rw [hTM0 x hx hT]
  have hsp : (c / t) * (τ / μ) / (D - a) ≤ κp / 2 := by
    rw [show τ1 = κp * μ * (D - a) * t / (2 * c) from rfl, le_div_iff₀ (by positivity)] at hτ1'
    rw [div_le_iff₀ hDa]
    have : c / t * (τ / μ) = τ * c / (t * μ) := by ring
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have hsq : θ * ((LI * (τ / μ) + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) ≤ ν / 2 := by
    have hden : 0 < θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)) := by positivity
    rw [show τ2 = (ν / 2) * (D - a) / (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2))) from rfl,
      le_div_iff₀ hden] at hτ2'
    have : θ * ((LI * (τ / μ) + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) =
        τ * (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2))) / (D - a) := by ring
    rw [this, div_le_iff₀ hDa]; linarith
  have hclassP := alternative_class s0 w0 r0 Uset mP id (fun x => if x ∈ R0 then m0r x else 0)
    a t c θ b μ f D z0 δ1 ν κp τ ha ht hc hθ hμ hf hfμ hD hzf hν hτ0 hr0 hUIcc hmP_nn
    href_sum hmP_mass htvP hpre0 hpre hslope0 hsp hsq
  have hclassM := alternative_class s0 w0 r0 Uset mM id (fun x => if x ∈ R0 then m0r x else 0)
    a t c θ b μ f D z0 δ1 ν κp τ ha ht hc hθ hμ hf hfμ hD hzf hν hτ0 hr0 hUIcc hmM_nn
    href_sum hmM_mass htvM hpre0 hpre hslope0 hsp hsq
  obtain ⟨relP, ΔbP, wnnP, preP, premP, slopeP, massP, budP⟩ := hclassP
  obtain ⟨relM, ΔbM, wnnM, preM, premM, slopeM, massM, budM⟩ := hclassM
  set wP := fun x => if x ∈ Uset then popWeight mP id D a x else 0
  set wM := fun x => if x ∈ Uset then popWeight mM id D a x else 0
  have hwP_eq : ∀ x ∈ Uset, wP x = popWeight mP id D a x := fun x hx => by simp only [wP, hx, ↓reduceIte]
  have hwM_eq : ∀ x ∈ Uset, wM x = popWeight mM id D a x := fun x hx => by simp only [wM, hx, ↓reduceIte]
  have hwP_sub : ∀ x ∈ Uset, x ∉ TP → wP x = 0 := fun x hx hxT => by
    rw [hwP_eq x hx]; simp [popWeight, hTP0 x hx hxT]
  have hwM_sub : ∀ x ∈ Uset, x ∉ TM → wM x = 0 := fun x hx hxT => by
    rw [hwM_eq x hx]; simp [popWeight, hTM0 x hx hxT]
  have hwP_out : ∀ x ∉ TP, wP x = 0 := fun x hxT => by
    by_cases hxU : x ∈ Uset
    · exact hwP_sub x hxU hxT
    · simp [wP, hxU]
  have hwM_out : ∀ x ∉ TM, wM x = 0 := fun x hxT => by
    by_cases hxU : x ∈ Uset
    · exact hwM_sub x hxU hxT
    · simp [wM, hxU]
  -- Stieltjes & effective mass congruences between `popWeight` and `wP`, `wM`
  have hSP_eq : finiteStieltjes Uset wP id = finiteStieltjes Uset (popWeight mP id D a) id := by
    ext z; unfold finiteStieltjes
    exact Finset.sum_congr rfl fun x hx => by rw [hwP_eq x hx]
  have hSM_eq : finiteStieltjes Uset wM id = finiteStieltjes Uset (popWeight mM id D a) id := by
    ext z; unfold finiteStieltjes
    exact Finset.sum_congr rfl fun x hx => by rw [hwM_eq x hx]
  have heffP_eq : ∀ x ∈ Uset, effectiveMass wP id D a x = effectiveMass (popWeight mP id D a) id D a x :=
    fun x hx => by simp only [effectiveMass, hwP_eq x hx]
  have heffM_eq : ∀ x ∈ Uset, effectiveMass wM id D a x = effectiveMass (popWeight mM id D a) id D a x :=
    fun x hx => by simp only [effectiveMass, hwM_eq x hx]
  set SP := finiteStieltjes Uset wP id
  set SM := finiteStieltjes Uset wM id
  set ΔP := fun x => ∑ k ∈ Uset, (mP k - (if k ∈ R0 then m0r k else 0)) / (x - k)
  set ΔM := fun x => ∑ k ∈ Uset, (mM k - (if k ∈ R0 then m0r k else 0)) / (x - k)
  have hrelP : ∀ x, f ≤ x → SP x = S0 x + (D - x) * ΔP x / (D - a) := fun x hx => by
    rw [show SP x = finiteStieltjes Uset (popWeight mP id D a) id x from by rw [hSP_eq]]
    exact relP x hx
  have hrelM : ∀ x, f ≤ x → SM x = S0 x + (D - x) * ΔM x / (D - a) := fun x hx => by
    rw [show SM x = finiteStieltjes Uset (popWeight mM id D a) id x from by rw [hSM_eq]]
    exact relM x hx
  have hcontP := postRes_continuousOn Uset (popWeight mP id D a) id a t c θ b f ht hf hbf
    (fun k hk => (hUIcc k hk).2)
  have hcontM := postRes_continuousOn Uset (popWeight mM id D a) id a t c θ b f ht hf hbf
    (fun k hk => (hUIcc k hk).2)
  have hz0f := hz0.1
  have hIz := hIpos z0 hz0
  have hFPz_bd : |z0 - 1 + θ * I z0 * SP z0| ≤ C_F * Bv := by
    have hSPz : SP z0 = S0 z0 + (D - z0) * ΔP z0 / (D - a) := hrelP z0 hz0f
    have hFPz : z0 - 1 + θ * I z0 * SP z0 = θ * I z0 * (D - z0) * ΔP z0 / (D - a) := by
      rw [hSPz]; linear_combination hpost0
    rw [hFPz, abs_div, abs_of_pos hDa, abs_mul, abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos hIz.1]
    have hzD : |D - z0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hz0.2, hD.1, hbf, hb0, hDz]
    have hI1 : I z0 ≤ c / t := (dealerImpact_bounds a t c f z0 ha ht hc hf hz0).2
    have hΔPbd : |ΔP z0| ≤ τ / μ := by simpa only [ΔP, id_eq] using ΔbP z0 hz0f
    calc θ * I z0 * |D - z0| * |ΔP z0| / (D - a)
        ≤ θ * (c / t) * 1 * (τ / μ) / (D - a) := by gcongr
      _ = C_F * Bv := by simp only [C_F, τ]; field_simp [ht.ne', hμ.ne', hDa.ne']
  have hFMz_bd : |z0 - 1 + θ * I z0 * SM z0| ≤ C_F * Bv := by
    have hSMz : SM z0 = S0 z0 + (D - z0) * ΔM z0 / (D - a) := hrelM z0 hz0f
    have hFMz : z0 - 1 + θ * I z0 * SM z0 = θ * I z0 * (D - z0) * ΔM z0 / (D - a) := by
      rw [hSMz]; linear_combination hpost0
    rw [hFMz, abs_div, abs_of_pos hDa, abs_mul, abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos hIz.1]
    have hzD : |D - z0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hz0.2, hD.1, hbf, hb0, hDz]
    have hI1 : I z0 ≤ c / t := (dealerImpact_bounds a t c f z0 ha ht hc hf hz0).2
    have hΔMbd : |ΔM z0| ≤ τ / μ := by simpa only [ΔM, id_eq] using ΔbM z0 hz0f
    calc θ * I z0 * |D - z0| * |ΔM z0| / (D - a)
        ≤ θ * (c / t) * 1 * (τ / μ) / (D - a) := by gcongr
      _ = C_F * Bv := by simp only [C_F, τ]; field_simp [ht.ne', hμ.ne', hDa.ne']
  -- Near roots `RP` and `RM`
  have hFPr_eq : (fun u => u - 1 + θ * I u * SP u) =
      (fun u => u - 1 + θ * I u * finiteStieltjes Uset (popWeight mP id D a) id u) := by
    ext u; rw [show SP u = finiteStieltjes Uset (popWeight mP id D a) id u from by rw [hSP_eq]]
  have hFMr_eq : (fun u => u - 1 + θ * I u * SM u) =
      (fun u => u - 1 + θ * I u * finiteStieltjes Uset (popWeight mM id D a) id u) := by
    ext u; rw [show SM u = finiteStieltjes Uset (popWeight mM id D a) id u from by rw [hSM_eq]]
  obtain ⟨RP, hRP, hFR, hRPz, _⟩ := near_root_exists (fun u => u - 1 + θ * I u * SP u) z0 δ1 ν εr
    hν hεr_pos hεδ hε1 (by rw [hFPr_eq]; exact hcontP.mono (Icc_subset_Icc (by linarith) le_rfl))
    (fun x hx => by rw [hFPr_eq]; exact slopeP x hx) (hFPz_bd.trans_lt hB_root)
  obtain ⟨RM, hRM, hFM, hRMz, _⟩ := near_root_exists (fun u => u - 1 + θ * I u * SM u) z0 δ1 ν εr
    hν hεr_pos hεδ hε1 (by rw [hFMr_eq]; exact hcontM.mono (Icc_subset_Icc (by linarith) le_rfl))
    (fun x hx => by rw [hFMr_eq]; exact slopeM x hx) (hFMz_bd.trans_lt hB_root)
  have hRP_CR : |RP - z0| ≤ C_R * Bv := by
    calc |RP - z0| ≤ 2 * |z0 - 1 + θ * I z0 * SP z0| / ν := hRPz
      _ ≤ 2 * (C_F * Bv) / ν := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFPz_bd (by norm_num)) hν.le
      _ = C_R * Bv := by simp only [C_R]; ring
  have hRM_CR : |RM - z0| ≤ C_R * Bv := by
    calc |RM - z0| ≤ 2 * |z0 - 1 + θ * I z0 * SM z0| / ν := hRMz
      _ ≤ 2 * (C_F * Bv) / ν := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFMz_bd (by norm_num)) hν.le
      _ = C_R * Bv := by simp only [C_R]; ring
  have hRPf : RP ∈ Icc f 1 := ⟨by linarith [hzf, hRP.1, hεδ], (hRP.2.trans hε1).le⟩
  have hRMf : RM ∈ Icc f 1 := ⟨by linarith [hzf, hRM.1, hεδ], (hRM.2.trans hε1).le⟩
  have hRPrq : RP ∈ Icc (z0 - rq) (z0 + rq) := ⟨by linarith [hRP.1, hεrq], by linarith [hRP.2, hεrq]⟩
  have hRMrq : RM ∈ Icc (z0 - rq) (z0 + rq) := ⟨by linarith [hRM.1, hεrq], by linarith [hRM.2, hεrq]⟩
  have hIDD := hIpos D hD
  have hIDD0 : 0 ≤ I D / D := div_nonneg hIDD.1.le (by linarith [hD.1, hbf, hb0])
  have hbudX (Δ1 : ℝ) (hΔ1 : |Δ1| ≤ τ / μ) :
      a / D + (I D / D) * (finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ1) ≤ 1 - m / 2 := by
    have h1 : (I D / D) * Δ1 ≤ (c / t) * (τ / μ) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hIDD0]
        exact mul_le_mul hIDD.2.2 hΔ1 (abs_nonneg _) (by positivity))
    have h2 : (c / t) * (τ / μ) ≤ m / 2 := by
      have := hτ3'
      rw [show τ3 = m * μ * t / (2 * c) from rfl, le_div_iff₀ (by positivity)] at this
      rw [show c / t * (τ / μ) = τ * c / (t * μ) by ring, div_le_iff₀ (by positivity)]
      linarith only [this]
    have h3 : a / D + (I D / D) * (finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ1) =
        (a / D + (I D / D) * finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1) + (I D / D) * Δ1 := by
      ring
    rw [h3]; linarith only [hbud0, h1, h2]
  have hDr : ∀ x ∈ Uset, D - x ≠ 0 := fun x hx => by
    have hxI : x ≤ b := (hUIcc x hx).2
    intro h; linarith only [hxI, h, hD.1, hbf]
  -- Exact total weights equal `∑ i ∈ s0, w0 i`
  have hw_tot_eq : ∀ (mX : ℝ → ℝ) (wX : ℝ → ℝ), (∀ x ∈ Uset, wX x = popWeight mX id D a x) →
      (∑ x ∈ Uset, mX x) = ∑ i ∈ s0, m0 i →
      (∑ x ∈ Uset, x * mX x) = ∑ i ∈ s0, r0 i * m0 i →
      (∑ x ∈ Uset, wX x) = ∑ i ∈ s0, w0 i := by
    intro mX wX hwX hmM_0 hmM_1
    have hsplit : ∀ x ∈ Uset, wX x = (D * mX x - x * mX x) / (D - a) := fun x hx => by
      rw [hwX x hx]; unfold popWeight; simp only [id_eq]; ring
    have hsplit0 : ∀ i ∈ s0, w0 i = (D * m0 i - r0 i * m0 i) / (D - a) := fun i hi => by
      have := popWeight_effectiveMass w0 r0 D a i hDa.ne' (by
        have := (hr0 i hi).2; intro h; linarith only [this, h, hD.1, hbf])
      rw [← this]; unfold popWeight; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_congr rfl hsplit0, ← Finset.sum_div, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmM_0, hmM_1]
  have hwP_sum_U : (∑ x ∈ Uset, wP x) = ∑ i ∈ s0, w0 i := hw_tot_eq mP wP hwP_eq hmP_mass hmP_mom1
  have hwM_sum_U : (∑ x ∈ Uset, wM x) = ∑ i ∈ s0, w0 i := hw_tot_eq mM wM hwM_eq hmM_mass hmM_mom1
  have hwP_sum_TP : (∑ x ∈ TP, wP x) = ∑ i ∈ s0, w0 i := by
    rw [Finset.sum_subset hTPsub hwP_sub, hwP_sum_U]
  have hwM_sum_TM : (∑ x ∈ TM, wM x) = ∑ i ∈ s0, w0 i := by
    rw [Finset.sum_subset hTMsub hwM_sub, hwM_sum_U]
  -- `InCutClass` on `Uset`, transferred to `TP` and `TM`
  have hSP_pt : ∀ u, finiteStieltjes Uset wP id u = finiteStieltjes Uset (popWeight mP id D a) id u := fun u => by
    unfold finiteStieltjes
    exact Finset.sum_congr rfl fun x hx => by rw [hwP_eq x hx]
  have hSM_pt : ∀ u, finiteStieltjes Uset wM id u = finiteStieltjes Uset (popWeight mM id D a) id u := fun u => by
    unfold finiteStieltjes
    exact Finset.sum_congr rfl fun x hx => by rw [hwM_eq x hx]
  have hclsU_P : InCutClass a t c θ b f Uset wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) := by
    refine ⟨fun x hx => by rw [hwP_eq x hx]; exact wnnP x hx, hUIcc, hD, ?_, ?_, hRPf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSP_pt D]; exact preP
    · intro x hx; rw [hSP_pt x]; exact premP x hx
    · linarith [hRP.1, hεδ]
    · exact hFR
    · intro x hx
      have hderiv_eq : (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes Uset wP id u) =
          (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes Uset (popWeight mP id D a) id u) := by
        ext u; rw [hSP_pt u]
      rw [hderiv_eq]
      exact slopeP x ⟨by linarith [hx.1, hRP.1, hεδ], hx.2⟩
    · have hcontP' : ContinuousOn (fun u => u - 1 + θ * dealerImpact a t c u *
          finiteStieltjes Uset (popWeight mP id D a) id u) (Icc (RP - δ1 / 2) 1) :=
        hcontP.mono (Icc_subset_Icc (by linarith [hzf, hRP.1, hεδ]) le_rfl)
      have hFR_pop : RP - 1 + θ * dealerImpact a t c RP * finiteStieltjes Uset (popWeight mP id D a) id RP = 0 := by
        rw [← hSP_pt RP]; exact hFR
      have hposP := positive_above_root _ RP (δ1 / 2) (ν / 2) (by positivity) (by positivity)
        hcontP' (fun x hx => slopeP x ⟨by linarith [hx.1, hRP.1, hεδ], hx.2⟩) hFR_pop
      intro x hx; rw [hSP_pt x]; exact hposP x hx
    · have hsum_eff : finiteStieltjes Uset (effectiveMass wP id D a) id 1 =
          finiteStieltjes Uset (effectiveMass (popWeight mP id D a) id D a) id 1 := by
        unfold finiteStieltjes
        exact Finset.sum_congr rfl fun x hx => by rw [heffP_eq x hx]
      rw [hsum_eff, budP]
      exact hbudX _ (ΔbP 1 hf1)
  have hclsU_M : InCutClass a t c θ b f Uset wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) := by
    refine ⟨fun x hx => by rw [hwM_eq x hx]; exact wnnM x hx, hUIcc, hD, ?_, ?_, hRMf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSM_pt D]; exact preM
    · intro x hx; rw [hSM_pt x]; exact premM x hx
    · linarith [hRM.1, hεδ]
    · exact hFM
    · intro x hx
      have hderiv_eq : (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes Uset wM id u) =
          (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes Uset (popWeight mM id D a) id u) := by
        ext u; rw [hSM_pt u]
      rw [hderiv_eq]
      exact slopeM x ⟨by linarith [hx.1, hRM.1, hεδ], hx.2⟩
    · have hcontM' : ContinuousOn (fun u => u - 1 + θ * dealerImpact a t c u *
          finiteStieltjes Uset (popWeight mM id D a) id u) (Icc (RM - δ1 / 2) 1) :=
        hcontM.mono (Icc_subset_Icc (by linarith [hzf, hRM.1, hεδ]) le_rfl)
      have hFM_pop : RM - 1 + θ * dealerImpact a t c RM * finiteStieltjes Uset (popWeight mM id D a) id RM = 0 := by
        rw [← hSM_pt RM]; exact hFM
      have hposM := positive_above_root _ RM (δ1 / 2) (ν / 2) (by positivity) (by positivity)
        hcontM' (fun x hx => slopeM x ⟨by linarith [hx.1, hRM.1, hεδ], hx.2⟩) hFM_pop
      intro x hx; rw [hSM_pt x]; exact hposM x hx
    · have hsum_eff : finiteStieltjes Uset (effectiveMass wM id D a) id 1 =
          finiteStieltjes Uset (effectiveMass (popWeight mM id D a) id D a) id 1 := by
        unfold finiteStieltjes
        exact Finset.sum_congr rfl fun x hx => by rw [heffM_eq x hx]
      rw [hsum_eff, budM]
      exact hbudX _ (ΔbM 1 hf1)
  have hclsBand_P : InCutClassBand a t c θ b f Wmin Wmax TP wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) :=
    ⟨inCutClass_of_subset_zero hTPsub hwP_sub hclsU_P,
     fun x hx => by
       have hmPx := (hTPpos x hx).1
       have hDx : 0 < D - x := by linarith [(hTPpos x hx).2.2, hD.1, hbf]
       rw [hwP_eq x (hTPsub hx)]
       exact ⟨by unfold popWeight; exact div_pos (mul_pos hmPx hDx) hDa, (hTPpos x hx).2⟩,
     hwP_sum_TP ▸ hWmin0, hwP_sum_TP ▸ hWmax0⟩
  have hclsBand_M : InCutClassBand a t c θ b f Wmin Wmax TM wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) :=
    ⟨inCutClass_of_subset_zero hTMsub hwM_sub hclsU_M,
     fun x hx => by
       have hmMx := (hTMpos x hx).1
       have hDx : 0 < D - x := by linarith [(hTMpos x hx).2.2, hD.1, hbf]
       rw [hwM_eq x (hTMsub hx)]
       exact ⟨by unfold popWeight; exact div_pos (mul_pos hmMx hDx) hDa, (hTMpos x hx).2⟩,
     hwM_sum_TM ▸ hWmin0, hwM_sum_TM ▸ hWmax0⟩
  -- Genuine TV distance to pushed-forward `M_0` on `Uset`
  have htvw : ∀ (mX : ℝ → ℝ) (wX : ℝ → ℝ), (∀ x ∈ Uset, wX x = popWeight mX id D a x) →
      (∑ x ∈ Uset, |mX x - (if x ∈ R0 then m0r x else 0)|) ≤ τ →
      (∑ x ∈ Uset, |wX x - refPush s0 w0 r0 x|) ≤ Cm / (D - a) * Bv := by
    intro mX wX hwX hX
    have hk : ∀ x ∈ Uset, |wX x - refPush s0 w0 r0 x| ≤
        |mX x - (if x ∈ R0 then m0r x else 0)| / (D - a) := by
      intro x hx
      have hrk0 : 0 ≤ x := (hUIcc x hx).1
      have hrkb : x ≤ b := (hUIcc x hx).2
      have hDk : |D - x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hrk0, hrkb, hD.1, hD.2, hbf]
      have heq : wX x - refPush s0 w0 r0 x = (mX x - (if x ∈ R0 then m0r x else 0)) * (D - x) / (D - a) := by
        rw [hwX x hx]
        by_cases hxR0 : x ∈ R0
        · simp only [hxR0, ↓reduceIte]
          have hDx : D - x ≠ 0 := hDr x hx
          have heff0 := refPush_effectiveMass s0 w0 r0 D a x
          have hpw := popWeight_effectiveMass (refPush s0 w0 r0) id D a x hDa.ne' (by simpa using hDx)
          simp only [popWeight, id_eq] at hpw ⊢
          rw [← hpw, ← heff0]; ring
        · simp only [hxR0, ↓reduceIte, refPush_eq_zero_of_notMem s0 w0 r0 hxR0]
          simp only [popWeight, id_eq, sub_zero]
      rw [heq, abs_div, abs_mul, abs_of_pos hDa]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hDk (abs_nonneg _)).trans_eq (mul_one _)) hDa.le
    calc (∑ x ∈ Uset, |wX x - refPush s0 w0 r0 x|)
        ≤ ∑ x ∈ Uset, |mX x - (if x ∈ R0 then m0r x else 0)| / (D - a) := Finset.sum_le_sum hk
      _ = (∑ x ∈ Uset, |mX x - (if x ∈ R0 then m0r x else 0)|) / (D - a) := (Finset.sum_div _ _ _).symm
      _ ≤ τ / (D - a) := div_le_div_of_nonneg_right hX hDa.le
      _ = Cm / (D - a) * Bv := by simp only [τ]; ring
  have htv_wP := htvw mP wP hwP_eq htvP
  have htv_wM := htvw mM wM hwM_eq htvM
  -- Tap difference
  have htaps : ∀ j, populationTap TP wP id D a (I D) j - populationTap TM wM id D a (I D) j =
      (I D / D) * ∑ x ∈ S, νd x * x ^ j := by
    intro j
    rw [populationTap_subset_zero D a (I D) j hTPsub hwP_sub,
      populationTap_subset_zero D a (I D) j hTMsub hwM_sub]
    have hP' : populationTap Uset wP id D a (I D) j = populationTap Uset (popWeight mP id D a) id D a (I D) j := by
      unfold populationTap
      rw [Finset.sum_congr rfl fun x hx => by rw [heffP_eq x hx]]
    have hM' : populationTap Uset wM id D a (I D) j = populationTap Uset (popWeight mM id D a) id D a (I D) j := by
      unfold populationTap
      rw [Finset.sum_congr rfl fun x hx => by rw [heffM_eq x hx]]
    rw [hP', hM', populationTap_popWeight Uset mP id D a (I D) j hDa.ne' hDr,
      populationTap_popWeight Uset mM id D a (I D) j hDa.ne' hDr, ← hdiff (fun y => y ^ j)]
    simp only [id_eq]; ring
  -- Budget gap via `alternative_budget_gap_of_transform` evaluated at `(RP, RM)`
  have hbud_gap : Cg * |∑ x ∈ S, νd x / (RM - x)| - Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) ≤
      |priceCutBudget a RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP) -
        priceCutBudget a RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)| := by
    have hst_P : ∀ z, finiteStieltjes TP wP id z = SP z := fun z => by
      unfold finiteStieltjes SP; exact Finset.sum_subset hTPsub fun x hx hxT => by simp [hwP_sub x hx hxT]
    have hst_M : ∀ z, finiteStieltjes TM wM id z = SM z := fun z => by
      unfold finiteStieltjes SM; exact Finset.sum_subset hTMsub fun x hx hxT => by simp [hwM_sub x hx hxT]
    rw [hst_P 1, hst_P RP, hst_M 1, hst_M RM]
    have hSP1 : S0 1 / 2 ≤ SP 1 := by
      rw [hrelP 1 hf1]
      have hb := ΔbP 1 hf1
      have h1 : |(D - 1) * ΔP 1 / (D - a)| ≤ (τ / μ) / (D - a) := by
        rw [abs_div, abs_mul, abs_of_pos hDa]
        apply div_le_div_of_nonneg_right _ hDa.le
        have : |D - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hD.1, hD.2, hbf, hb0]
        calc |D - 1| * |ΔP 1| ≤ 1 * (τ / μ) := mul_le_mul this hb (abs_nonneg _) zero_le_one
          _ = τ / μ := one_mul _
      have h2 : (τ / μ) / (D - a) ≤ S0 1 / 2 := by
        rw [div_div, div_le_iff₀ (by positivity)]
        have := hτ5'
        rw [show τ5 = S0 1 * μ * (D - a) / 2 from rfl] at this
        have : S0 1 / 2 * (μ * (D - a)) = S0 1 * μ * (D - a) / 2 := by ring
        linarith
      have := neg_abs_le ((D - 1) * ΔP 1 / (D - a))
      linarith
    have hUP : (∑ x ∈ Uset, popWeight mP id D a x) ≤ U := by
      have : (∑ x ∈ Uset, popWeight mP id D a x) = ∑ i ∈ s0, w0 i := by
        rw [← Finset.sum_congr rfl fun x hx => hwP_eq x hx]; exact hwP_sum_U
      rw [this]; simp only [U]; linarith
    have hLip := finite_cut_residual_lipschitz Uset (popWeight mP id D a) id a t c θ b μ f U RM RP
      ha ht hc hθ.le hf hfμ hμ hRMf hRPf hUP (fun x hx => wnnP x hx) hUIcc
    have hqv := hqloc RM hRMrq RP hRPrq
    have hIRM := hIpos RM hRMf
    have hRM_D : (z0 - D) / 2 ≤ RM - D := by linarith [hRM.1, hεDz]
    have hRM_Dz : 0 < RM - D := by linarith [hDz]
    have hsep_RM : (θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) * |∑ x ∈ S, νd x / (RM - x)| ≤
        |(RM - 1 + θ * I RM * SP RM) - (RM - 1 + θ * I RM * SM RM)| := by
      have hΔdiff : ΔP RM - ΔM RM = ∑ x ∈ S, νd x / (RM - x) := by
        have hsub := hdiff (fun y => 1 / (RM - y))
        simp only [mul_one_div] at hsub
        rw [← hsub]
        simp only [ΔP, ΔM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hFdiff : (RM - 1 + θ * I RM * SP RM) - (RM - 1 + θ * I RM * SM RM) =
          θ * I RM * (D - RM) * (∑ x ∈ S, νd x / (RM - x)) / (D - a) := by
        rw [hrelP RM hRMf.1, hrelM RM hRMf.1, ← hΔdiff]; ring
      rw [hFdiff, abs_div, abs_of_pos hDa, abs_mul, abs_mul, abs_mul, abs_of_pos hθ,
        abs_of_pos hIRM.1, show |D - RM| = RM - D by rw [abs_sub_comm, abs_of_pos hRM_Dz]]
      have hIlo : f * c / 2 ≤ I RM :=
        (show f * c / 2 = c / 2 * f by ring).trans_le
          ((mul_le_mul_of_nonneg_left hRMf.1 (by positivity)).trans hIRM.2.1)
      have hfac : f * c / 2 * ((z0 - D) / 2) ≤ I RM * (RM - D) :=
        mul_le_mul hIlo hRM_D (by positivity) hIRM.1.le
      calc θ * (f * c / 2) * ((z0 - D) / 2) / (D - a) * |∑ x ∈ S, νd x / (RM - x)|
          = θ * (f * c / 2 * ((z0 - D) / 2)) * |∑ x ∈ S, νd x / (RM - x)| / (D - a) := by ring
        _ ≤ θ * (I RM * (RM - D)) * |∑ x ∈ S, νd x / (RM - x)| / (D - a) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hθ.le) (abs_nonneg _)) hDa.le
        _ = θ * dealerImpact a t c RM * (RM - D) * |∑ x ∈ S, νd x / (RM - x)| / τ4 := by
            dsimp only [I, τ4]; ring
    set E := 1 / (D - a) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b))
    have hunit : |SM 1 - SP 1| ≤ E := by
      rw [hrelP 1 hf1, hrelM 1 hf1]
      have hΔdiff1 : ΔP 1 - ΔM 1 = ∑ x ∈ S, νd x / (1 - x) := by
        have hsub := hdiff (fun y => 1 / (1 - y))
        simp only [mul_one_div] at hsub
        rw [← hsub]
        simp only [ΔP, ΔM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have h2 := stieltjes_one_bound S νd b Bv Kk N hb0.le hb1 (fun x hx => ⟨(hS x hx).1.le, (hS x hx).2⟩)
        hTV hks hK
      have h3 : S0 1 + (D - 1) * ΔM 1 / (D - a) - (S0 1 + (D - 1) * ΔP 1 / (D - a)) =
          (1 - D) / (D - a) * (ΔP 1 - ΔM 1) := by field_simp [hDa.ne']; ring
      rw [h3, hΔdiff1, abs_mul, abs_div, abs_of_pos hDa]
      have hD0 : 0 ≤ 1 - D := by linarith [hD.2]
      rw [abs_of_nonneg hD0]
      have h4 : (1 - D) / (D - a) ≤ 1 / (D - a) :=
        div_le_div_of_nonneg_right (by linarith [hD.1, hbf, hb0]) hDa.le
      exact mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    have hqmax : |cutQ a t c RM| ≤ Lq := by
      have hdenRM : 0 < 1 - RM := by linarith [hRM.2, hε1]
      have h1a : 0 ≤ 1 - a / RM := sub_nonneg.2 ((div_le_one (by linarith [hRMf.1])).2 (by linarith [hRMf.1]))
      have h1a1 : 1 - a / RM ≤ 1 := sub_le_self _ (div_nonneg ha (by linarith [hRMf.1]))
      have hRM_hi : 1 - z0 ≤ 2 * (1 - RM) := by
        have : RM - z0 ≤ (1 - z0) / 2 := by linarith [hRM.2, show εr ≤ (1 - z0) / 2 from (min_le_left _ _).trans (min_le_right _ _)]
        linarith
      unfold cutQ
      rw [abs_div, abs_mul, abs_of_nonneg h1a, abs_of_pos hIRM.1, abs_of_pos hdenRM]
      calc (1 - a / RM) * I RM / (1 - RM) ≤ 1 * (c / t) / ((1 - z0) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul h1a1 (dealerImpact_bounds a t c f RM ha ht hc hf hRMf).2 hIRM.1.le zero_le_one)
              (by linarith [hz1]) (by linarith)
        _ = Lq := by simp only [Lq]; field_simp [ht.ne', (sub_pos.2 hz1).ne']
    have hgap := alternative_budget_gap_of_transform (fun u => u - 1 + θ * I u * SP u)
      (fun u => u - 1 + θ * I u * SM u) (cutQ a t c) RP RM θ (SP 1) (SM 1) K (|Q'| / 2)
      ((θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) * |∑ x ∈ S, νd x / (RM - x)|) E Lq
      hθ ((half_pos hS01).le.trans hSP1) hK0 (by positivity) hFR hFM hsep_RM
      (by rw [← hFPr_eq] at hLip; exact hLip) hqv hunit hqmax
    have hRP0 : RP ≠ 0 := by linarith [hRPf.1]
    have hRM0 : RM ≠ 0 := by linarith [hRMf.1]
    have hRP1' : RP ≠ 1 := (hRP.2.trans hε1).ne
    have hRM1' : RM ≠ 1 := (hRM.2.trans hε1).ne
    rw [priceCutBudget_eq_cutQ a t c θ RP (SP 1) (SP RP) hθ.ne' hRP0 hRP1' (hIpos RP hRPf).1.ne' hFR,
      priceCutBudget_eq_cutQ a t c θ RM (SM 1) (SM RM) hθ.ne' hRM0 hRM1' hIRM.1.ne' hFM,
      abs_sub_comm]
    refine le_trans ?_ hgap
    have hmain_A : Cg * |∑ x ∈ S, νd x / (RM - x)| ≤
        θ * (SP 1 * (|Q'| / 2) * ((θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) *
          |∑ x ∈ S, νd x / (RM - x)| / K)) := by
      have heq : Cg * |∑ x ∈ S, νd x / (RM - x)| =
          θ * (S0 1 / 2 * (|Q'| / 2) * ((θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) *
            |∑ x ∈ S, νd x / (RM - x)| / K)) := by
        simp only [Cg]; ring
      rw [heq]
      gcongr
    have hmain_B : θ * (E * Lq) ≤ Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by
      have hb1' : 0 < 1 - b := sub_pos.2 hb1
      have hx : 0 ≤ Real.sqrt N * Real.sqrt Kk := by positivity
      have hy : 0 ≤ Bv * b ^ N := by positivity
      have h1 : Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b) ≤
          (1 + 1 / (1 - b)) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by
        have h2 : 0 ≤ 1 / (1 - b) * (Real.sqrt N * Real.sqrt Kk) := by positivity
        have h3 : Bv * b ^ N / (1 - b) = 1 / (1 - b) * (Bv * b ^ N) := by ring
        rw [h3]; nlinarith only [h2, hx, hy]
      have hq0 : 0 ≤ θ * Lq / (D - a) := by positivity
      calc θ * (E * Lq) = θ * Lq / (D - a) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) := by
            simp only [E]; ring
        _ ≤ θ * Lq / (D - a) * ((1 + 1 / (1 - b)) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N)) :=
            mul_le_mul_of_nonneg_left h1 hq0
        _ = Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by simp only [Ce]; ring
    linarith [hmain_A, hmain_B, show θ * (SP 1 * (|Q'| / 2) * ((θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) *
      |∑ x ∈ S, νd x / (RM - x)| / K) - E * Lq) =
      θ * (SP 1 * (|Q'| / 2) * ((θ * (f * c / 2) * ((z0 - D) / 2) / (D - a)) *
      |∑ x ∈ S, νd x / (RM - x)| / K)) - θ * (E * Lq) by ring]
  exact ⟨Uset, TP, TM, wP, wM, RP, RM, hR0P.trans hTPsub,
    hTPsub, hTMsub, hwP_out, hwM_out, hclsBand_P, hclsBand_M, hwP_sum_TP, hwM_sum_TM,
    htv_wP, htv_wM, hRP_CR, hRM_CR, htaps, hbud_gap⟩

end TwoMomentAlternatives

/-! ## Part 3: Cauchy integral difference bound on shrinking discs (`G01`) -/

section CauchyStieltjesDiff

open Paper1Revision35 Paper1Revision37 Paper1Revision46

/-- On any closed ball around `z0 ∈ (b, 1)` inside `slitDisk b`, `annularCoord C ∘ invMap C` is
bounded in `(0, 1)`, maps into a compact sub-annulus `[tlo, thi] ⊂ (C.R, 1)`, and is Lipschitz. -/
theorem cauchy_stieltjes_diff_bound {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b)
    {z0 : ℝ} (hz0 : z0 ∈ Ioo b 1) (K_bv K_k : ℝ) (hKb0 : 0 < K_bv) (hKk0 : 0 < K_k) :
    ∃ (r0 C_C : ℝ), 0 < r0 ∧ 0 < C_C ∧ Metric.closedBall (z0 : ℂ) r0 ⊆ slitDisk b ∧
      ∀ (B δ : ℝ) (w : ℝ) (S : Finset ℝ) (νd : ℝ → ℝ),
        0 < B → 0 < δ → δ ≤ B / 2 →
        let r_T := r0 / max 1 (Real.log (B / δ))
        |w - z0| ≤ r_T / 2 →
        (∀ x ∈ S, x ∈ Icc 0 b) →
        (∑ x ∈ S, |νd x|) ≤ K_bv * B →
        (Summable fun j : ℕ => (∑ x ∈ S, νd x * x ^ j) ^ 2) →
        (∑' j : ℕ, (∑ x ∈ S, νd x * x ^ j) ^ 2) ≤ K_k * δ ^ 2 →
        |(∑ x ∈ S, νd x / (w - x)) - (∑ x ∈ S, νd x / (z0 - x))| ≤
          C_C * (|w - z0| / r_T) * B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) *
            (max 1 (Real.log (B / δ))) ^ 2 := by
  have hz0_mem : (z0 : ℂ) ∈ slitDisk b := real_mem_slitDisk hz0 hb0
  obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp (isOpen_slitDisk b) (z0 : ℂ) hz0_mem
  set r0 := r2 / 2
  have hr0_pos : 0 < r0 := by positivity
  have hr0_sub : Metric.closedBall (z0 : ℂ) r0 ⊆ slitDisk b :=
    (Metric.closedBall_subset_ball (half_lt_self hr2_pos)).trans hr2_sub
  have hcomp : IsCompact (Metric.closedBall (z0 : ℂ) r0) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (z0 : ℂ) r0).Nonempty := ⟨(z0 : ℂ), Metric.mem_closedBall_self hr0_pos.le⟩
  have hcont_inv : ContinuousOn (invMap C) (Metric.closedBall (z0 : ℂ) r0) :=
    (invMap_differentiableOn hb0 hb1 C).continuousOn.mono hr0_sub
  have hcont_norm : ContinuousOn (fun z : ℂ => ‖invMap C z‖) (Metric.closedBall (z0 : ℂ) r0) :=
    hcont_inv.norm
  obtain ⟨z_min, hz_min, hmin_le⟩ := hcomp.exists_isMinOn hne hcont_norm
  obtain ⟨z_max, hz_max, hmax_le⟩ := hcomp.exists_isMaxOn hne hcont_norm
  set tlo := ‖invMap C z_min‖
  set thi := ‖invMap C z_max‖
  have htlo_lt : C.R < tlo := (invMap_mem hb0 hb1 C (hr0_sub hz_min)).1
  have hthi_lt : thi < 1 := (invMap_mem hb0 hb1 C (hr0_sub hz_max)).2
  have htlo_pos : 0 < tlo := (Paper1Revision46.cert_R_pos C).trans htlo_lt
  obtain ⟨K_B, hKB_pos, hB⟩ := lemmaB_upper_modulus_annulus C hb0.le hb1 htlo_lt hthi_lt
  -- Lipschitz bound for `annularCoord C (invMap C z)` on `closedBall z0 r0`
  have hderiv_cont : ContinuousOn (deriv (invMap C)) (Metric.closedBall (z0 : ℂ) r0) :=
    ((invMap_differentiableOn hb0 hb1 C).deriv (isOpen_slitDisk b)).continuousOn.mono hr0_sub
  obtain ⟨z_d, _, hzd_max⟩ := hcomp.exists_isMaxOn hne hderiv_cont.norm
  set Dmax := ‖deriv (invMap C) z_d‖
  have hDmax0 : 0 ≤ Dmax := norm_nonneg _
  have hInv_lip : ∀ u ∈ Metric.closedBall (z0 : ℂ) r0, ∀ v ∈ Metric.closedBall (z0 : ℂ) r0,
      ‖invMap C u - invMap C v‖ ≤ Dmax * ‖u - v‖ := by
    intro u hu v hv
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (invMap_differentiableOn hb0 hb1 C).differentiableAt ((isOpen_slitDisk b).mem_nhds (hr0_sub hx)))
      (fun x hx => hzd_max hx) (convex_closedBall _ _) hv hu
  have hlog_lip : ∀ x ∈ Ici tlo, ∀ y ∈ Ici tlo, |Real.log x - Real.log y| ≤ tlo⁻¹ * |x - y| := by
    intro x hx y hy
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => Real.differentiableAt_log (lt_of_lt_of_le htlo_pos hu).ne')
      (fun u hu => ?_) (convex_Ici tlo) hy hx
    rw [Real.deriv_log, Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_lt_of_le htlo_pos hu)]
    exact inv_anti₀ htlo_pos hu
  set den := Real.log 1 - Real.log C.R
  have hden_pos : 0 < den := Paper1Revision46.annularCoord_den_pos C
  set Lh := Dmax / (tlo * den)
  have hLh0 : 0 ≤ Lh := by positivity
  have h_lip : ∀ z ∈ Metric.closedBall (z0 : ℂ) r0,
      |Paper1Revision37.annularCoord C (invMap C z) -
        Paper1Revision37.annularCoord C (invMap C (z0 : ℂ))| ≤ Lh * ‖z - (z0 : ℂ)‖ := by
    intro z hz
    have hnorm_diff : |‖invMap C z‖ - ‖invMap C (z0 : ℂ)‖| ≤ Dmax * ‖z - (z0 : ℂ)‖ :=
      (abs_norm_sub_norm_le _ _).trans (hInv_lip z hz (z0 : ℂ) (Metric.mem_closedBall_self hr0_pos.le))
    have hlog_diff := hlog_lip ‖invMap C z‖ (hmin_le hz)
      ‖invMap C (z0 : ℂ)‖ (hmin_le (Metric.mem_closedBall_self hr0_pos.le))
    have hcoord_eq : Paper1Revision37.annularCoord C (invMap C z) -
        Paper1Revision37.annularCoord C (invMap C (z0 : ℂ)) =
        (Real.log ‖invMap C z‖ - Real.log ‖invMap C (z0 : ℂ)‖) / den := by
      simp only [Paper1Revision37.annularCoord, den]; ring
    rw [hcoord_eq, abs_div, abs_of_pos hden_pos]
    calc |Real.log ‖invMap C z‖ - Real.log ‖invMap C (z0 : ℂ)‖| / den
        ≤ (tlo⁻¹ * |‖invMap C z‖ - ‖invMap C (z0 : ℂ)‖|) / den :=
          div_le_div_of_nonneg_right hlog_diff hden_pos.le
      _ ≤ (tlo⁻¹ * (Dmax * ‖z - (z0 : ℂ)‖)) / den :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.2 htlo_pos.le))
            hden_pos.le
      _ = Lh * ‖z - (z0 : ℂ)‖ := by simp only [Lh]; ring
  set h_ref := Paper1Revision37.annularCoord C (invMap C (z0 : ℂ))
  have href_eq : h_ref = hSlit b z0 := by
    have hnorm_eq : ‖invMap C (z0 : ℂ)‖ = C.R ^ (1 - hSlit b z0) := by
      rw [invMap_real C hz0]; exact C.ζ₀_norm z0 hz0
    have hlog_R := Real.log_neg (Paper1Revision46.cert_R_pos C) C.hR1
    simp only [h_ref, Paper1Revision37.annularCoord, hnorm_eq, Real.log_one, Real.log_rpow (Paper1Revision46.cert_R_pos C)]
    field_simp [hlog_R.ne]; ring
  set M_fac := max K_bv (Real.sqrt K_k)
  have hMfac_pos : 0 < M_fac := lt_of_lt_of_le hKb0 (le_max_left _ _)
  set C_C := 2 * (M_fac * K_B * Real.exp (Lh * r0))
  have hCC_pos : 0 < C_C := by positivity
  refine ⟨r0, C_C, hr0_pos, hCC_pos, hr0_sub, ?_⟩
  intro B δ w S νd hB0 hδ0 hδB r_T hwz hS hTV hsum hKk
  set Lbd := max 1 (Real.log (B / δ))
  have hLbd_pos : 0 < Lbd := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog2 : 0 < Real.log (B / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith [hδB])
  have hrT_pos : 0 < r_T := div_pos hr0_pos hLbd_pos
  have hrT_le : r_T ≤ r0 := div_le_self hr0_pos.le (le_max_left _ _)
  have hrT_sub : Metric.closedBall (z0 : ℂ) r_T ⊆ slitDisk b :=
    (Metric.closedBall_subset_closedBall hrT_le).trans hr0_sub
  let g : ℂ → ℂ := fun z => ∑ x ∈ S, (νd x : ℂ) / (z - (x : ℂ))
  have hg_cont : ContinuousOn g (Metric.closedBall (z0 : ℂ) r_T) := by
    refine continuousOn_finsetSum _ fun x hx => ?_
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_
    intro hzero
    have hmem := hrT_sub hz
    have hx_slit : (x : ℂ) ∈ slitSet b := ⟨by simp, by simpa using (hS x hx).1, by simpa using (hS x hx).2⟩
    have hzx : z = (x : ℂ) := sub_eq_zero.1 hzero
    exact hmem.2 (hzx ▸ hx_slit)
  have hg_diff : ∀ z ∈ Metric.ball (z0 : ℂ) r_T \ (∅ : Set ℂ), DifferentiableAt ℂ g z := by
    intro z hz
    have hmem := hrT_sub (Metric.ball_subset_closedBall hz.1)
    refine DifferentiableAt.fun_sum fun x hx => ?_
    refine (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) ?_
    intro hzero
    have hx_slit : (x : ℂ) ∈ slitSet b := ⟨by simp, by simpa using (hS x hx).1, by simpa using (hS x hx).2⟩
    exact hmem.2 ((sub_eq_zero.1 hzero) ▸ hx_slit)
  have hwc_mem : (w : ℂ) ∈ Metric.ball (z0 : ℂ) r_T := by
    rw [Metric.mem_ball, Complex.dist_eq, show (w : ℂ) - (z0 : ℂ) = ((w - z0 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    linarith [hwz, hrT_pos]
  have hz0_ball : (z0 : ℂ) ∈ Metric.ball (z0 : ℂ) r_T := Metric.mem_ball_self hrT_pos
  have hcauchy_w := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hwc_mem hg_cont hg_diff
  have hcauchy_z := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hz0_ball hg_cont hg_diff
  have hci_w : CircleIntegrable (fun z => (z - (w : ℂ))⁻¹ • g z) (z0 : ℂ) r_T := by
    have hsub_s : Metric.sphere (z0 : ℂ) r_T ⊆ Metric.closedBall (z0 : ℂ) r_T := Metric.sphere_subset_closedBall
    have hci : ContinuousOn (fun z => (z - (w : ℂ))⁻¹ • g z) (Metric.sphere (z0 : ℂ) r_T) := by
      refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).smul (hg_cont.mono hsub_s)
      intro hzero
      have h1 : ‖z - (z0 : ℂ)‖ = r_T := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have h2 : ‖(w : ℂ) - (z0 : ℂ)‖ ≤ r_T / 2 := by
        rw [show (w : ℂ) - (z0 : ℂ) = ((w - z0 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        exact hwz
      have : z = (w : ℂ) := sub_eq_zero.1 hzero
      subst this; linarith [h1, h2, hrT_pos]
    exact (hci.comp_continuous (continuous_circleMap (z0 : ℂ) r_T)
      (fun θ => circleMap_mem_sphere (z0 : ℂ) hrT_pos.le θ)).intervalIntegrable 0 (2 * π)
  have hci_z : CircleIntegrable (fun z => (z - (z0 : ℂ))⁻¹ • g z) (z0 : ℂ) r_T := by
    have hsub_s : Metric.sphere (z0 : ℂ) r_T ⊆ Metric.closedBall (z0 : ℂ) r_T := Metric.sphere_subset_closedBall
    have hci : ContinuousOn (fun z => (z - (z0 : ℂ))⁻¹ • g z) (Metric.sphere (z0 : ℂ) r_T) := by
      refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).smul (hg_cont.mono hsub_s)
      intro hzero
      have h1 : ‖z - (z0 : ℂ)‖ = r_T := by rw [← dist_eq_norm]; exact Metric.mem_sphere.1 hz
      rw [show z - (z0 : ℂ) = 0 from hzero, norm_zero] at h1; linarith [hrT_pos]
    exact (hci.comp_continuous (continuous_circleMap (z0 : ℂ) r_T)
      (fun θ => circleMap_mem_sphere (z0 : ℂ) hrT_pos.le θ)).intervalIntegrable 0 (2 * π)
  -- Pointwise Lemma B bound on the circle `sphere (z0 : ℂ) r_T`
  have hg_circle : ∀ z ∈ Metric.sphere (z0 : ℂ) r_T,
      ‖g z‖ ≤ (M_fac * K_B * Real.exp (Lh * r0)) * B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Lbd ^ 2 := by
    intro z hz
    have hzm_r0 : z ∈ Metric.closedBall (z0 : ℂ) r0 :=
      Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrT_le) hz
    have hz_Omega : z ∈ slitDisk b := hr0_sub hzm_r0
    set ζ := invMap C z
    have hζ_mem : C.R < ‖ζ‖ ∧ ‖ζ‖ < 1 := invMap_mem hb0 hb1 C hz_Omega
    have hζ_lo : tlo ≤ ‖ζ‖ := hmin_le hzm_r0
    have hζ_hi : ‖ζ‖ ≤ thi := hmax_le hzm_r0
    have hΨζ : C.Ψ ζ = z := Psi_invMap hb0 hb1 C hz_Omega
    obtain ⟨N, c, A, ε, hA0, hcA, happrox, hBbound⟩ := hB ζ hζ_lo hζ_hi B δ hδ0 hδB
    have hε0 : 0 ≤ ε := by
      have h0 := happrox 0 ⟨le_rfl, hb0.le⟩
      exact (norm_nonneg _).trans h0
    have hg_split : g z = (∑ x ∈ S, (νd x : ℂ) * ((z - (x : ℂ))⁻¹ - ∑ j ∈ Finset.range N, c j * (x : ℂ) ^ j)) +
        ∑ j ∈ Finset.range N, c j * ((∑ x ∈ S, νd x * x ^ j : ℝ) : ℂ) := by
      have h1 : ∀ x ∈ S, (νd x : ℂ) / (z - (x : ℂ)) =
          (νd x : ℂ) * ((z - (x : ℂ))⁻¹ - ∑ j ∈ Finset.range N, c j * (x : ℂ) ^ j) +
          ∑ j ∈ Finset.range N, c j * ((νd x * x ^ j : ℝ) : ℂ) := by
        intro x _
        simp only [div_eq_mul_inv, mul_sub, Finset.mul_sum]
        push_cast
        have : ∑ j ∈ Finset.range N, (νd x : ℂ) * (c j * (x : ℂ) ^ j) =
            ∑ j ∈ Finset.range N, c j * ((νd x : ℂ) * (x : ℂ) ^ j) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      rw [show g z = ∑ x ∈ S, (νd x : ℂ) / (z - (x : ℂ)) from rfl, Finset.sum_congr rfl h1,
        Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; push_cast; rfl
    have hterm1 : ‖∑ x ∈ S, (νd x : ℂ) * ((z - (x : ℂ))⁻¹ - ∑ j ∈ Finset.range N, c j * (x : ℂ) ^ j)‖ ≤
        (K_bv * B) * ε := by
      refine (norm_sum_le _ _).trans ?_
      have hpt1 : ∀ x ∈ S, ‖(νd x : ℂ) * ((z - (x : ℂ))⁻¹ - ∑ j ∈ Finset.range N, c j * (x : ℂ) ^ j)‖ ≤
          |νd x| * ε := by
        intro x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hΨζ]
        exact mul_le_mul_of_nonneg_left (happrox x (hS x hx)) (abs_nonneg _)
      refine (Finset.sum_le_sum hpt1).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hTV hε0
    have hterm2 : ‖∑ j ∈ Finset.range N, c j * ((∑ x ∈ S, νd x * x ^ j : ℝ) : ℂ)‖ ≤
        (Real.sqrt K_k * δ) * A := by
      refine (norm_sum_le _ _).trans ?_
      have hpt2 : ∑ j ∈ Finset.range N, ‖c j * ((∑ x ∈ S, νd x * x ^ j : ℝ) : ℂ)‖ =
          ∑ j ∈ Finset.range N, ‖c j‖ * |∑ x ∈ S, νd x * x ^ j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hpt2]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun j => ‖c j‖)
        (fun j => |∑ x ∈ S, νd x * x ^ j|)
      simp only [sq_abs] at hcs
      have hpart : ∑ j ∈ Finset.range N, (∑ x ∈ S, νd x * x ^ j) ^ 2 ≤ K_k * δ ^ 2 :=
        (hsum.sum_le_tsum _ fun j _ => sq_nonneg _).trans hKk
      have hsq_le : (∑ j ∈ Finset.range N, ‖c j‖ * |∑ x ∈ S, νd x * x ^ j|) ^ 2 ≤
          (Real.sqrt K_k * δ * A) ^ 2 := by
        calc (∑ j ∈ Finset.range N, ‖c j‖ * |∑ x ∈ S, νd x * x ^ j|) ^ 2
            ≤ A ^ 2 * (K_k * δ ^ 2) := hcs.trans (mul_le_mul hcA hpart (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (sq_nonneg A))
          _ = (Real.sqrt K_k * δ * A) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hKk0.le]; ring
      exact Real.le_sqrt_of_sq_le hsq_le |>.trans_eq (Real.sqrt_sq (by positivity))
    have htot1 : ‖g z‖ ≤ M_fac * (δ * A + B * ε) := by
      have : ‖g z‖ ≤ (K_bv * B) * ε + (Real.sqrt K_k * δ) * A := by
        rw [hg_split]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      have h1 : K_bv * (B * ε) ≤ M_fac * (B * ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB0.le hε0)
      have h2 : Real.sqrt K_k * (δ * A) ≤ M_fac * (δ * A) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ0.le hA0)
      linarith
    have hhz : |Paper1Revision37.annularCoord C ζ - hSlit b z0| ≤ Lh * r_T := by
      rw [← href_eq]
      have hsp : ‖z - (z0 : ℂ)‖ = r_T := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [← hsp]
      exact h_lip z hzm_r0
    have hexp_shift : B ^ (1 - Paper1Revision37.annularCoord C ζ) * δ ^ (Paper1Revision37.annularCoord C ζ) ≤
        B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Real.exp (Lh * r0) := by
      set hz' := Paper1Revision37.annularCoord C ζ
      have heq_pow : B ^ (1 - hz') * δ ^ hz' = B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * (B / δ) ^ (hSlit b z0 - hz') := by
        rw [Real.div_rpow hB0.le hδ0.le,
          show B ^ (1 - hSlit b z0) * δ ^ hSlit b z0 * (B ^ (hSlit b z0 - hz') / δ ^ (hSlit b z0 - hz')) =
            (B ^ (1 - hSlit b z0) * B ^ (hSlit b z0 - hz')) * (δ ^ hSlit b z0 / δ ^ (hSlit b z0 - hz')) by ring,
          ← Real.rpow_add hB0, ← Real.rpow_sub hδ0]
        ring_nf
      have hle_exp : (B / δ) ^ (hSlit b z0 - hz') ≤ Real.exp (Lh * r0) := by
        rw [Real.rpow_def_of_pos (div_pos hB0 hδ0)]
        apply Real.exp_le_exp.2
        have hdif_le : |hSlit b z0 - hz'| ≤ Lh * r_T := by rwa [abs_sub_comm] at hhz
        have hlog_le : Real.log (B / δ) ≤ Lbd := le_max_right _ _
        calc Real.log (B / δ) * (hSlit b z0 - hz') ≤ Real.log (B / δ) * |hSlit b z0 - hz'| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hlog2.le
          _ ≤ Lbd * (Lh * r_T) := mul_le_mul hlog_le hdif_le (abs_nonneg _) hLbd_pos.le
          _ = Lh * (r_T * Lbd) := by ring
          _ = Lh * r0 := by rw [div_mul_cancel₀ _ hLbd_pos.ne']
      rw [heq_pow]
      exact mul_le_mul_of_nonneg_left hle_exp (by positivity)
    have hlog_le : Real.log (B / δ) ^ 2 ≤ Lbd ^ 2 :=
      pow_le_pow_left₀ hlog2.le (le_max_right _ _) 2
    have hB_shift : B ^ (1 - Paper1Revision37.annularCoord C ζ) * δ ^ (Paper1Revision37.annularCoord C ζ) *
          (Real.log (B / δ)) ^ 2 ≤
        B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Real.exp (Lh * r0) * Lbd ^ 2 :=
      mul_le_mul hexp_shift hlog_le (by positivity) (by positivity)
    calc ‖g z‖ ≤ M_fac * (δ * A + B * ε) := htot1
      _ ≤ M_fac * (K_B * B ^ (1 - Paper1Revision37.annularCoord C ζ) *
            δ ^ (Paper1Revision37.annularCoord C ζ) * (Real.log (B / δ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hBbound hMfac_pos.le
      _ ≤ M_fac * (K_B * (B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Real.exp (Lh * r0) * Lbd ^ 2)) := by
          rw [mul_assoc K_B, mul_assoc K_B]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_shift hKB_pos.le) hMfac_pos.le
      _ = (M_fac * K_B * Real.exp (Lh * r0)) * B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Lbd ^ 2 := by ring
  -- Combine Cauchy integrals and bound by `norm_integral_le_of_norm_le_const`
  have hreal_diff : ((∑ x ∈ S, νd x / (w - x)) - (∑ x ∈ S, νd x / (z0 - x)) : ℂ) = g w - g z0 := by
    push_cast; simp [g]
  have h_int_sub : g (w : ℂ) - g (z0 : ℂ) = (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ z in C((z0 : ℂ), r_T), (((z - (w : ℂ))⁻¹ - (z - (z0 : ℂ))⁻¹) • g z) := by
    rw [← hcauchy_w, ← hcauchy_z, ← smul_sub, ← circleIntegral.integral_sub hci_w hci_z]
    congr 2; ext z; simp only [sub_smul]
  have hnorm_gdiff : ‖g (w : ℂ) - g (z0 : ℂ)‖ ≤
      C_C * (|w - z0| / r_T) * B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Lbd ^ 2 := by
    set Mg := (M_fac * K_B * Real.exp (Lh * r0)) * B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Lbd ^ 2
    have hpt_circle : ∀ z ∈ Metric.sphere (z0 : ℂ) r_T,
        ‖((z - (w : ℂ))⁻¹ - (z - (z0 : ℂ))⁻¹) • g z‖ ≤ (2 * |w - z0| / r_T ^ 2) * Mg := by
      intro z hz
      have hz0r : ‖z - (z0 : ℂ)‖ = r_T := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hw0_le : ‖(w : ℂ) - (z0 : ℂ)‖ = |w - z0| := by
        rw [show (w : ℂ) - (z0 : ℂ) = ((w - z0 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      have hzw_ge : r_T / 2 ≤ ‖z - (w : ℂ)‖ := by
        have htri : ‖z - (z0 : ℂ)‖ ≤ ‖z - (w : ℂ)‖ + ‖(w : ℂ) - (z0 : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - (w : ℂ)) ((w : ℂ) - (z0 : ℂ))
        linarith
      have hzw_ne : z - (w : ℂ) ≠ 0 := by
        intro h; rw [h, norm_zero] at hzw_ge; linarith [hrT_pos]
      have hz0_ne : z - (z0 : ℂ) ≠ 0 := by
        intro h; rw [h, norm_zero] at hz0r; linarith [hrT_pos]
      have heq_alg : (z - (w : ℂ))⁻¹ - (z - (z0 : ℂ))⁻¹ = ((w : ℂ) - (z0 : ℂ)) / ((z - (w : ℂ)) * (z - (z0 : ℂ))) := by
        field_simp [hzw_ne, hz0_ne]; ring
      rw [smul_eq_mul, norm_mul, heq_alg, norm_div, norm_mul, hw0_le, hz0r]
      have hfrac : |w - z0| / (‖z - (w : ℂ)‖ * r_T) ≤ 2 * |w - z0| / r_T ^ 2 := by
        have hden : r_T / 2 * r_T ≤ ‖z - (w : ℂ)‖ * r_T := mul_le_mul_of_nonneg_right hzw_ge hrT_pos.le
        calc |w - z0| / (‖z - (w : ℂ)‖ * r_T) ≤ |w - z0| / (r_T / 2 * r_T) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
          _ = 2 * |w - z0| / r_T ^ 2 := by ring
      exact mul_le_mul hfrac (hg_circle z hz) (norm_nonneg _) (by positivity)
    have hint := circleIntegral.norm_integral_le_of_norm_le_const hrT_pos.le hpt_circle
    have h2piI : ‖((2 * π * Complex.I : ℂ)⁻¹)‖ = (2 * π)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [h_int_sub, norm_smul, h2piI]
    calc (2 * π)⁻¹ * ‖∮ z in C((z0 : ℂ), r_T), ((z - (w : ℂ))⁻¹ - (z - (z0 : ℂ))⁻¹) • g z‖
        ≤ (2 * π)⁻¹ * (2 * π * r_T * ((2 * |w - z0| / r_T ^ 2) * Mg)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 2 * (|w - z0| / r_T) * Mg := by
          field_simp [Real.two_pi_pos.ne', hrT_pos.ne']
      _ = C_C * (|w - z0| / r_T) * B ^ (1 - hSlit b z0) * δ ^ (hSlit b z0) * Lbd ^ 2 := by
          simp only [C_C, Mg]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  simpa only [← hreal_diff] using hnorm_gdiff

end CauchyStieltjesDiff

/-! ## Part 4: Main Theorem 7.4(ii) with exact weight band (`G01`) -/

section Theorem74Band

open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
open Paper1Revision35 Paper1Revision36 Paper1Revision38 Paper1Revision46 Paper1Revision50

set_option maxHeartbeats 800000 in
/-- Auxiliary record-length schedule for the 2-moment `InCutClassBand` proof:
gives all asymptotic inequalities for `B = (log T)⁻⁴`, `δ = c0 / √T`, `N = Nat.ceil (C_N * log T)`. -/
theorem band_record_scales (b hb : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hh0 : 0 < hb) (hh1 : hb < 1)
    (c0 x0 τs c_A C_gdelta C_C C_R r0 : ℝ)
    (hc0 : 0 < c0) (hx0 : 0 < x0) (hτs : 0 < τs) (hcA : 0 < c_A) (_hCgδ : 0 ≤ C_gdelta)
    (hCC : 0 ≤ C_C) (hCR : 0 ≤ C_R) (hr0 : 0 < r0) :
    ∃ K_rate : ℝ, 0 < K_rate ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      let B := (1 : ℝ) / Real.log T ^ 4
      let δ := c0 / Real.sqrt T
      let N := Nat.ceil ((2 / Real.log (1 / b)) * Real.log T)
      let Lbd := max 1 (Real.log (B / δ))
      let r_T := r0 / Lbd
      1 ≤ Real.log T ∧
      0 < B ∧ 0 < δ ∧
      δ ≤ B / 2 ∧ δ ≤ x0 * B ∧
      B + (C_R + 1) * δ ≤ τs ∧
      (B + (C_R + 1) * δ) * C_R ≤ r_T / 2 ∧
      K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5 ≤
        B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb ∧
      C_gdelta * δ ≤ (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) ∧
      C_C * (C_R * (B + (C_R + 1) * δ) / r_T) * B ^ (1 - hb) * δ ^ hb * Lbd ^ 2 ≤
        (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) ∧
      (Real.sqrt N * δ + B * b ^ N) ≤ (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := by
  have hl1b : 0 < Real.log (1 / b) := Real.log_pos ((one_lt_div hb0).2 hb1)
  have hlog := Real.tendsto_log_atTop
  have e_log2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ Real.log x := hlog.eventually_ge_atTop 2
  have e_sqrt1 : ∀ᶠ x : ℝ in atTop, 1 ≤ c0 * Real.sqrt x :=
    (Real.tendsto_sqrt_atTop.const_mul_atTop hc0).eventually_ge_atTop 1
  have e_invx : ∀ᶠ x : ℝ in atTop, c0 * Real.log x ^ 4 ≤ min (1 / 2) x0 * Real.sqrt x := by
    have hlo := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by positivity : (0 : ℝ) < min (1 / 2) x0 / c0)
    filter_upwards [hlo, e_log2, eventually_gt_atTop (0 : ℝ)] with x hx _ _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow] at hx
    calc c0 * Real.log x ^ 4 ≤ c0 * (min (1 / 2) x0 / c0 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hx hc0.le
      _ = min (1 / 2) x0 * Real.sqrt x := by field_simp [hc0.ne']
  have e_τs : ∀ᶠ x : ℝ in atTop, 1 / Real.log x ^ 4 + (C_R + 1) * (c0 / Real.sqrt x) ≤ τs := by
    have h1 : Tendsto (fun x : ℝ => 1 / Real.log x ^ 4 + (C_R + 1) * (c0 / Real.sqrt x)) atTop
        (𝓝 (0 + (C_R + 1) * 0)) :=
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp hlog)).add
        ((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_mul (C_R + 1))
    rw [mul_zero, add_zero] at h1
    exact (h1.eventually (gt_mem_nhds hτs)).mono fun _ h => h.le
  -- `B / δ ≥ exp 1` and `B / δ ≤ x` eventually
  have e_ge_e : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ 1 / Real.log x ^ 4 / (c0 / Real.sqrt x) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by positivity : (0 : ℝ) < 1 / (c0 * Real.exp 1))
    filter_upwards [hlo, e_log2, eventually_gt_atTop (1 : ℝ)] with x hx _ hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_natCast] at hx
    have hsq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
    have h1 : (c0 * Real.exp 1) * Real.log x ^ 4 ≤ x ^ (1 / 4 : ℝ) := by
      calc (c0 * Real.exp 1) * Real.log x ^ 4
          ≤ (c0 * Real.exp 1) * (1 / (c0 * Real.exp 1) * x ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = x ^ (1 / 4 : ℝ) := by field_simp [hc0.ne']
    have hx4 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
    have h2 : c0 * Real.exp 1 * Real.log x ^ 4 ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      nlinarith [mul_pos (zero_lt_one.trans_le hx4) (by norm_num : (0 : ℝ) < 1)]
    rw [show 1 / Real.log x ^ 4 / (c0 / Real.sqrt x) = Real.sqrt x / (c0 * Real.log x ^ 4) by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      le_div_iff₀ (by positivity), hsq]
    linarith [show Real.exp 1 * (c0 * Real.log x ^ 4) = c0 * Real.exp 1 * Real.log x ^ 4 by ring]
  have e_c0log : ∀ᶠ x : ℝ in atTop, 1 ≤ c0 * Real.log x ^ 4 :=
    (((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp hlog).const_mul_atTop hc0).eventually_ge_atTop 1
  have e_le_x2 : ∀ᶠ x : ℝ in atTop, 1 / Real.log x ^ 4 / (c0 / Real.sqrt x) ≤ x := by
    filter_upwards [e_log2, e_c0log, eventually_gt_atTop (1 : ℝ)] with x _ hc0l hx1
    rw [show 1 / Real.log x ^ 4 / (c0 / Real.sqrt x) = Real.sqrt x / (c0 * Real.log x ^ 4) by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      div_le_iff₀ (by positivity)]
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith [hx1])
        _ = x := Real.sqrt_mul_self (zero_le_one.trans hx1.le)
    calc Real.sqrt x ≤ x := hsq
      _ = x * 1 := (mul_one x).symm
      _ ≤ x * (c0 * Real.log x ^ 4) := mul_le_mul_of_nonneg_left hc0l (zero_le_one.trans hx1.le)
  -- Radius containment: `(1 / log^4 + (C_R+1) * c0 / sqrt) * C_R ≤ r0 / (2 * log)`
  have e_circle : ∀ᶠ x : ℝ in atTop,
      (1 / Real.log x ^ 4 + (C_R + 1) * (c0 / Real.sqrt x)) * C_R ≤ r0 / (2 * Real.log x) := by
    have hlim : Tendsto (fun x : ℝ => (1 / Real.log x ^ 3 + (C_R + 1) * (c0 * Real.log x / Real.sqrt x)) * C_R)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 / Real.log x ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hlog)
      have h2 : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
        have := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      have h3 := (h1.add ((h2.const_mul c0).const_mul (C_R + 1))).mul_const C_R
      simp only [mul_zero, add_zero, zero_mul] at h3
      refine h3.congr' (Eventually.of_forall fun x => by ring)
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < r0 / 2)), e_log2,
      eventually_gt_atTop (0 : ℝ)] with x hx hl _
    have hlog0 : 0 < Real.log x := by linarith
    calc (1 / Real.log x ^ 4 + (C_R + 1) * (c0 / Real.sqrt x)) * C_R
        = ((1 / Real.log x ^ 3 + (C_R + 1) * (c0 * Real.log x / Real.sqrt x)) * C_R) / Real.log x := by
          field_simp [hlog0.ne']
      _ ≤ (r0 / 2) / Real.log x := div_le_div_of_nonneg_right hx.le hlog0.le
      _ = r0 / (2 * Real.log x) := by ring
  -- Cauchy ratio: `(C_C * C_R / r0) * (B + (C_R+1) δ) * (log x)^3 * √(log x) → 0`
  have e_cauchy : ∀ᶠ x : ℝ in atTop,
      (C_C * C_R / r0) * (1 / Real.log x ^ 4 + (C_R + 1) * (c0 / Real.sqrt x)) *
        Real.log x ^ 3 * Real.sqrt (Real.log x) ≤ c_A / 4 := by
    have h1 : Tendsto (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have h1l : Tendsto (fun x : ℝ => (1 / Real.log x ^ 4) * Real.log x ^ 3 * Real.sqrt (Real.log x)) atTop (𝓝 0) := by
      refine (h1.comp hlog).congr' ?_
      filter_upwards [e_log2] with x hl
      have hp : 0 < Real.log x := by linarith
      rw [Function.comp_apply]
      calc (Real.log x) ^ (-(1 / 2 : ℝ))
          = (Real.log x) ^ (-((4 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) + (1 / 2 : ℝ)) := by congr 1; norm_num
        _ = (Real.log x) ^ (-((4 : ℕ) : ℝ)) * (Real.log x) ^ ((3 : ℕ) : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_add hp, Real.rpow_add hp]
        _ = (1 / Real.log x ^ 4) * Real.log x ^ 3 * Real.sqrt (Real.log x) := by
            rw [Real.rpow_neg hp.le, Real.rpow_natCast, Real.rpow_natCast, Real.sqrt_eq_rpow]
            simp only [one_div]
    have h2l : Tendsto (fun x : ℝ => (c0 / Real.sqrt x) * Real.log x ^ 3 * Real.sqrt (Real.log x)) atTop (𝓝 0) := by
      have h2l0 := ((isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).const_mul c0
      rw [mul_zero] at h2l0
      have hev : ∀ᶠ x : ℝ in atTop, (c0 / Real.sqrt x) * Real.log x ^ 3 * Real.sqrt (Real.log x) ≤
          c0 * (Real.log x ^ ((4 : ℕ) : ℝ) / x ^ (1 / 2 : ℝ)) ∧
          0 ≤ (c0 / Real.sqrt x) * Real.log x ^ 3 * Real.sqrt (Real.log x) := by
        filter_upwards [e_log2, eventually_gt_atTop (0 : ℝ)] with x hl _
        have hp : 0 < Real.log x := by linarith
        refine ⟨?_, by positivity⟩
        rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
          calc Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x * Real.log x) :=
                Real.sqrt_le_sqrt (by nlinarith [hl])
            _ = Real.log x := Real.sqrt_mul_self hp.le
        calc (c0 / Real.sqrt x) * Real.log x ^ 3 * Real.sqrt (Real.log x)
            ≤ (c0 / Real.sqrt x) * Real.log x ^ 3 * Real.log x := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = c0 * (Real.log x ^ 4 / Real.sqrt x) := by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2l0
        (hev.mono fun _ h => h.2) (hev.mono fun _ h => h.1)
    have hsum : Tendsto (fun x : ℝ => (C_C * C_R / r0) *
        ((1 / Real.log x ^ 4) * Real.log x ^ 3 * Real.sqrt (Real.log x) +
         (C_R + 1) * ((c0 / Real.sqrt x) * Real.log x ^ 3 * Real.sqrt (Real.log x)))) atTop (𝓝 0) := by
      simpa using ((h1l.add (h2l.const_mul (C_R + 1))).const_mul (C_C * C_R / r0))
    filter_upwards [hsum.eventually (gt_mem_nhds (by positivity : 0 < c_A / 4))] with x hx
    linarith [show (C_C * C_R / r0) * (1 / Real.log x ^ 4 + (C_R + 1) * (c0 / Real.sqrt x)) *
      Real.log x ^ 3 * Real.sqrt (Real.log x) = (C_C * C_R / r0) *
      ((1 / Real.log x ^ 4) * Real.log x ^ 3 * Real.sqrt (Real.log x) +
       (C_R + 1) * ((c0 / Real.sqrt x) * Real.log x ^ 3 * Real.sqrt (Real.log x))) by ring]
  -- Power comparison for shift error & tail error
  set K_rate := c0 ^ hb
  have hKrate_pos : 0 < K_rate := by positivity
  have hgap_pos : 0 < (1 - hb) / 2 := by linarith
  have e_shift : ∀ᶠ x : ℝ in atTop,
      C_gdelta * (c0 / Real.sqrt x) ≤ (1 / 4 : ℝ) * (c_A * K_rate * x ^ (-(hb / 2)) / Real.log x ^ 5) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) hgap_pos).tendsto_div_nhds_zero
    have hrhs_pos : 0 < (1 / 4 : ℝ) * (c_A * K_rate) := mul_pos (by norm_num) (mul_pos hcA hKrate_pos)
    have hlim0 := hlo.const_mul (C_gdelta * c0)
    rw [mul_zero] at hlim0
    have hbound := hlim0.eventually (gt_mem_nhds hrhs_pos)
    filter_upwards [hbound, e_log2, eventually_gt_atTop (1 : ℝ)] with x hx hl hx1
    rw [Real.rpow_natCast] at hx
    have hl0 : 0 < Real.log x ^ 5 := by positivity
    have hx0 : 0 < x := by linarith
    have hmul : C_gdelta * c0 * (Real.log x ^ 5 / x ^ ((1 - hb) / 2)) ≤ (1 / 4 : ℝ) * (c_A * K_rate) := hx.le
    have hdiv : C_gdelta * c0 * x ^ (-((1 - hb) / 2)) ≤ (1 / 4 : ℝ) * (c_A * K_rate) / Real.log x ^ 5 := by
      rw [Real.rpow_neg hx0.le, le_div_iff₀ hl0]
      linarith [show C_gdelta * c0 * (x ^ ((1 - hb) / 2))⁻¹ * Real.log x ^ 5 =
        C_gdelta * c0 * (Real.log x ^ 5 / x ^ ((1 - hb) / 2)) by ring]
    have hx_split : x ^ (-(1 / 2 : ℝ)) = x ^ (-((1 - hb) / 2)) * x ^ (-(hb / 2)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h1 : C_gdelta * (c0 / Real.sqrt x) = C_gdelta * c0 * x ^ (-((1 - hb) / 2)) * x ^ (-(hb / 2)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx0.le, hx_split]; ring
    have h2 : (1 / 4 : ℝ) * (c_A * K_rate * x ^ (-(hb / 2)) / Real.log x ^ 5) =
        ((1 / 4 : ℝ) * (c_A * K_rate) / Real.log x ^ 5) * x ^ (-(hb / 2)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hx0.le _)
  have e_tail : ∀ᶠ x : ℝ in atTop,
      Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * (c0 / Real.sqrt x) +
        (1 / Real.log x ^ 4) * x ^ (-(2 : ℝ)) ≤
      (1 / 4 : ℝ) * (c_A * K_rate * x ^ (-(hb / 2)) / Real.log x ^ 5) := by
    have hlo1 := ((isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) hgap_pos).tendsto_div_nhds_zero).const_mul
      (max 1 (2 / Real.log (1 / b) + 1) * c0)
    rw [mul_zero] at hlo1
    have hlo2 := (isLittleO_log_rpow_rpow_atTop ((1 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 3 / 2)).tendsto_div_nhds_zero
    have hsum_lim : Tendsto (fun x : ℝ =>
        (Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * (c0 / Real.sqrt x) +
          (1 / Real.log x ^ 4) * x ^ (-(2 : ℝ))) * Real.log x ^ 5 / x ^ (-(hb / 2))) atTop (𝓝 0) := by
      have hmaj_lim : Tendsto (fun x : ℝ =>
          max 1 (2 / Real.log (1 / b) + 1) * c0 * (Real.log x ^ 6 / x ^ ((1 - hb) / 2)) +
          Real.log x / x ^ (3 / 2 : ℝ)) atTop (𝓝 (0 + 0)) := by
        refine (hlo1.add hlo2).congr' (Eventually.of_forall fun x => ?_)
        simp only [Real.rpow_natCast, pow_one]
      rw [add_zero] at hmaj_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim ?_ ?_
      · filter_upwards [e_log2, eventually_gt_atTop (0 : ℝ)] with x _ hx
        positivity
      · filter_upwards [e_log2, eventually_gt_atTop (1 : ℝ)] with x hl hx
        have hp : 0 < Real.log x := by linarith
        have hpos : 0 < x := by linarith
        have hbd1 : Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) ≤
            max 1 (2 / Real.log (1 / b) + 1) * Real.log x := by
          have hge1 : 1 ≤ (2 / Real.log (1 / b)) * Real.log x + 1 := by
            have : 0 ≤ (2 / Real.log (1 / b)) * Real.log x := by positivity
            linarith
          have hs1 : Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) ≤
              (2 / Real.log (1 / b)) * Real.log x + 1 := by
            calc Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1)
                ≤ Real.sqrt (((2 / Real.log (1 / b)) * Real.log x + 1) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith [hge1])
              _ = (2 / Real.log (1 / b)) * Real.log x + 1 := Real.sqrt_sq (by linarith [hge1])
          have hlin : (2 / Real.log (1 / b)) * Real.log x + 1 ≤ (2 / Real.log (1 / b) + 1) * Real.log x := by
            nlinarith [hp, hl]
          exact hs1.trans (hlin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le))
        have h_eq1 : Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * (c0 / Real.sqrt x) *
            Real.log x ^ 5 / x ^ (-(hb / 2)) ≤
            max 1 (2 / Real.log (1 / b) + 1) * c0 * (Real.log x ^ 6 / x ^ ((1 - hb) / 2)) := by
          have hxs : (Real.sqrt x)⁻¹ / x ^ (-(hb / 2)) = (x ^ ((1 - hb) / 2))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, div_eq_mul_inv, ← Real.rpow_neg hpos.le,
              neg_neg, ← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
            congr 1; ring
          have hcalc : Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * (c0 / Real.sqrt x) *
              Real.log x ^ 5 / x ^ (-(hb / 2)) =
              (Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * c0 * Real.log x ^ 5) *
              ((x ^ ((1 - hb) / 2))⁻¹) := by
            rw [div_eq_mul_inv (a := c0), mul_assoc, div_eq_mul_inv (b := x ^ (-(hb / 2))),
              ← hxs]; ring
          rw [hcalc]
          calc (Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * c0 * Real.log x ^ 5) *
                (x ^ ((1 - hb) / 2))⁻¹
              ≤ ((max 1 (2 / Real.log (1 / b) + 1) * Real.log x) * c0 * Real.log x ^ 5) *
                  (x ^ ((1 - hb) / 2))⁻¹ := by
                gcongr
            _ = max 1 (2 / Real.log (1 / b) + 1) * c0 * (Real.log x ^ 6 / x ^ ((1 - hb) / 2)) := by
                rw [div_eq_mul_inv]; ring
        have h_eq2 : (1 / Real.log x ^ 4) * x ^ (-(2 : ℝ)) * Real.log x ^ 5 / x ^ (-(hb / 2)) ≤
            Real.log x / x ^ (3 / 2 : ℝ) := by
          have hl_eq : (1 / Real.log x ^ 4) * Real.log x ^ 5 = Real.log x := by
            field_simp [hp.ne']
          have hx_eq : x ^ (-(2 : ℝ)) / x ^ (-(hb / 2)) ≤ (x ^ (3 / 2 : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, neg_neg, ← Real.rpow_add hpos,
              ← Real.rpow_neg hpos.le]
            refine Real.rpow_le_rpow_of_exponent_le hx.le ?_
            linarith
          calc (1 / Real.log x ^ 4) * x ^ (-(2 : ℝ)) * Real.log x ^ 5 / x ^ (-(hb / 2))
              = ((1 / Real.log x ^ 4) * Real.log x ^ 5) * (x ^ (-(2 : ℝ)) / x ^ (-(hb / 2))) := by ring
            _ ≤ Real.log x * (x ^ (3 / 2 : ℝ))⁻¹ := by rw [hl_eq]; exact mul_le_mul_of_nonneg_left hx_eq hp.le
            _ = Real.log x / x ^ (3 / 2 : ℝ) := (div_eq_mul_inv _ _).symm
        linarith [show (Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * (c0 / Real.sqrt x) +
          (1 / Real.log x ^ 4) * x ^ (-(2 : ℝ))) * Real.log x ^ 5 / x ^ (-(hb / 2)) =
          Real.sqrt ((2 / Real.log (1 / b)) * Real.log x + 1) * (c0 / Real.sqrt x) *
            Real.log x ^ 5 / x ^ (-(hb / 2)) +
          (1 / Real.log x ^ 4) * x ^ (-(2 : ℝ)) * Real.log x ^ 5 / x ^ (-(hb / 2)) by ring]
    have h_rhs2 : 0 < (1 / 4 : ℝ) * (c_A * K_rate) := mul_pos (by norm_num) (mul_pos hcA hKrate_pos)
    filter_upwards [hsum_lim.eventually (gt_mem_nhds h_rhs2),
      e_log2, eventually_gt_atTop (1 : ℝ)] with x hx hl hx1
    have hp : 0 < Real.log x := by linarith
    have hx0 : 0 < x := by linarith
    have hl5 : 0 < Real.log x ^ 5 := by positivity
    have hxhb : 0 < x ^ (-(hb / 2)) := Real.rpow_pos_of_pos hx0 _
    rw [div_lt_iff₀ hxhb] at hx
    rw [show (1 / 4 : ℝ) * (c_A * K_rate * x ^ (-(hb / 2)) / Real.log x ^ 5) =
        ((1 / 4 : ℝ) * (c_A * K_rate) * x ^ (-(hb / 2))) / Real.log x ^ 5 by ring,
      le_div_iff₀ hl5]
    exact hx.le
  have hall := tendsto_natCast_atTop_atTop.eventually
    (e_log2.and (e_invx.and (e_τs.and (e_ge_e.and (e_le_x2.and (e_circle.and
      (e_cauchy.and (e_shift.and e_tail))))))))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hall
  refine ⟨K_rate, hKrate_pos, max T0 3, fun T hT => ?_⟩
  have hT_big : T0 ≤ T := (le_max_left _ _).trans hT
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_right _ _).trans hT
  obtain ⟨hl, hinvx, hτs', hge_e, hle_x, hcirc, hcauchy, hshift, htail⟩ := hT0 T hT_big
  have hTpos : (0 : ℝ) < T := by linarith
  have hl0 : 0 < Real.log T := by linarith
  set B := (1 : ℝ) / Real.log T ^ 4
  set δ := c0 / Real.sqrt T
  set N := Nat.ceil ((2 / Real.log (1 / b)) * Real.log T)
  set Lbd := max 1 (Real.log (B / δ))
  set r_T := r0 / Lbd
  have hB_pos : 0 < B := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδB_half : δ ≤ B / 2 := by
    have h1 : c0 * Real.log T ^ 4 ≤ (1 / 2) * Real.sqrt T := hinvx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
    rw [show δ = c0 / Real.sqrt T from rfl, show B / 2 = 1 / (2 * Real.log T ^ 4) by simp [B]; ring,
      div_le_div_iff₀ (Real.sqrt_pos.2 hTpos) (by positivity)]
    linarith
  have hδB_x0 : δ ≤ x0 * B := by
    have h1 : c0 * Real.log T ^ 4 ≤ x0 * Real.sqrt T := hinvx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    rw [show δ = c0 / Real.sqrt T from rfl, show x0 * B = x0 / Real.log T ^ 4 by simp [B]; ring,
      div_le_div_iff₀ (Real.sqrt_pos.2 hTpos) (by positivity)]
    exact h1
  have hδB : δ ≤ B := hδB_half.trans (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (B / δ) := by
    have : 1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [this]
    exact Real.log_le_log (Real.exp_pos 1) hge_e
  have hlog_leT : Real.log (B / δ) ≤ Real.log T :=
    Real.log_le_log (div_pos hB_pos hδ_pos) hle_x
  have hLbd_eq : Lbd = Real.log (B / δ) := max_eq_right hlog_ge1
  have hLbd_le : Lbd ≤ Real.log T := hLbd_eq ▸ hlog_leT
  have hLbd_pos : 0 < Lbd := by linarith [hlog_ge1]
  have h_rate_bd : K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5 ≤
      B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb := by
    have hB1 : B ≤ 1 := by
      have : 1 ≤ Real.log T ^ 4 := one_le_pow₀ (by linarith [hl])
      exact div_le_one_of_le₀ this (by positivity)
    have hBpow : B ≤ B ^ (1 - hb) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hB_pos hB1 (by linarith : 1 - hb ≤ 1)
    have hδpow : (δ / Real.sqrt (Real.log (B / δ))) ^ hb =
        c0 ^ hb * (T : ℝ) ^ (-(hb / 2)) / (Real.sqrt (Real.log (B / δ))) ^ hb := by
      rw [Real.div_rpow hδ_pos.le (Real.sqrt_nonneg _), Real.div_rpow hc0.le (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow (T : ℝ), ← Real.rpow_mul hTpos.le,
        show (1 / 2 : ℝ) * hb = hb / 2 by ring, div_eq_mul_inv (b := (T : ℝ) ^ (hb / 2)),
        ← Real.rpow_neg hTpos.le]
    have hsq_le : (Real.sqrt (Real.log (B / δ))) ^ hb ≤ Real.log T := by
      have hsq1 : 1 ≤ Real.sqrt (Real.log (B / δ)) := Real.one_le_sqrt.2 hlog_ge1
      have hsqT : Real.sqrt (Real.log (B / δ)) ≤ Real.log T := by
        have h1 : Real.log (B / δ) ≤ (Real.log T) ^ 2 := hlog_leT.trans (by nlinarith)
        calc Real.sqrt (Real.log (B / δ)) ≤ Real.sqrt ((Real.log T) ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.log T := Real.sqrt_sq hl0.le
      calc (Real.sqrt (Real.log (B / δ))) ^ hb ≤ (Real.sqrt (Real.log (B / δ))) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hsq1 hh1.le
        _ = Real.sqrt (Real.log (B / δ)) := Real.rpow_one _
        _ ≤ Real.log T := hsqT
    rw [hδpow]
    calc K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5
        = (1 / Real.log T ^ 4) * (c0 ^ hb * (T : ℝ) ^ (-(hb / 2)) / Real.log T) := by
          simp only [K_rate]; ring
      _ ≤ B ^ (1 - hb) * (c0 ^ hb * (T : ℝ) ^ (-(hb / 2)) / (Real.sqrt (Real.log (B / δ))) ^ hb) := by
          gcongr
  have hB_circle : (B + (C_R + 1) * δ) * C_R ≤ r_T / 2 := by
    have hrT_ge : r0 / (2 * Real.log T) ≤ r_T / 2 := by
      rw [show r_T / 2 = r0 / (2 * Lbd) by simp only [r_T]; ring]
      exact div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith [hLbd_le])
    exact hcirc.trans hrT_ge
  have hCauchy_full : C_C * (C_R * (B + (C_R + 1) * δ) / r_T) * B ^ (1 - hb) * δ ^ hb * Lbd ^ 2 ≤
      (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := by
    have hpow_split : (δ / Real.sqrt (Real.log (B / δ))) ^ hb =
        δ ^ hb / (Real.sqrt (Real.log (B / δ))) ^ hb := Real.div_rpow hδ_pos.le (Real.sqrt_nonneg _) hb
    have hsq_bd : (Real.sqrt (Real.log (B / δ))) ^ hb ≤ Real.sqrt (Real.log T) := by
      have hsq1 : 1 ≤ Real.sqrt (Real.log (B / δ)) := Real.one_le_sqrt.2 hlog_ge1
      calc (Real.sqrt (Real.log (B / δ))) ^ hb ≤ (Real.sqrt (Real.log (B / δ))) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hsq1 hh1.le
        _ = Real.sqrt (Real.log (B / δ)) := Real.rpow_one _
        _ ≤ Real.sqrt (Real.log T) := Real.sqrt_le_sqrt hlog_leT
    have hcoeff : C_C * (C_R * (B + (C_R + 1) * δ) / r_T) * Lbd ^ 2 * (Real.sqrt (Real.log (B / δ))) ^ hb ≤ c_A / 4 := by
      calc C_C * (C_R * (B + (C_R + 1) * δ) / r_T) * Lbd ^ 2 * (Real.sqrt (Real.log (B / δ))) ^ hb
          = (C_C * C_R / r0) * (B + (C_R + 1) * δ) * Lbd ^ 3 * (Real.sqrt (Real.log (B / δ))) ^ hb := by
            simp only [r_T]; field_simp [hr0.ne', hLbd_pos.ne']
        _ ≤ (C_C * C_R / r0) * (B + (C_R + 1) * δ) * Real.log T ^ 3 * Real.sqrt (Real.log T) := by
            have h1 : Lbd ^ 3 ≤ Real.log T ^ 3 := pow_le_pow_left₀ hLbd_pos.le hLbd_le 3
            gcongr
        _ ≤ c_A / 4 := hcauchy
    have hsp_pos : 0 < (Real.sqrt (Real.log (B / δ))) ^ hb :=
      Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by linarith [hlog_ge1])) _
    rw [hpow_split]
    calc C_C * (C_R * (B + (C_R + 1) * δ) / r_T) * B ^ (1 - hb) * δ ^ hb * Lbd ^ 2
        = (C_C * (C_R * (B + (C_R + 1) * δ) / r_T) * Lbd ^ 2 * (Real.sqrt (Real.log (B / δ))) ^ hb) *
            (B ^ (1 - hb) * (δ ^ hb / (Real.sqrt (Real.log (B / δ))) ^ hb)) := by
          field_simp [hsp_pos.ne']
      _ ≤ (c_A / 4) * (B ^ (1 - hb) * (δ ^ hb / (Real.sqrt (Real.log (B / δ))) ^ hb)) := by gcongr
      _ = (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ ^ hb / (Real.sqrt (Real.log (B / δ))) ^ hb)) := by
          set S1 := B ^ (1 - hb)
          set S2 := δ ^ hb / (Real.sqrt (Real.log (B / δ))) ^ hb
          ring
  have hN_bound : Real.sqrt N * δ + B * b ^ N ≤
      (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := by
    have hN_le : (N : ℝ) ≤ (2 / Real.log (1 / b)) * Real.log T + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hN_ge : (2 / Real.log (1 / b)) * Real.log T ≤ (N : ℝ) := Nat.le_ceil _
    have hbN_le : b ^ N ≤ (T : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast b N, Real.rpow_def_of_pos hb0, show (T : ℝ) ^ (-(2 : ℝ)) =
        Real.exp (-2 * Real.log T) from (Real.rpow_def_of_pos hTpos (-(2 : ℝ))).trans (by congr 1; ring)]
      apply Real.exp_le_exp.2
      have hlb : Real.log b = -Real.log (1 / b) := by rw [one_div, Real.log_inv, neg_neg]
      rw [hlb]
      have h1 : 2 * Real.log T ≤ (N : ℝ) * Real.log (1 / b) := by
        calc 2 * Real.log T = ((2 / Real.log (1 / b)) * Real.log T) * Real.log (1 / b) := by field_simp [hl1b.ne']
          _ ≤ (N : ℝ) * Real.log (1 / b) := mul_le_mul_of_nonneg_right hN_ge hl1b.le
      calc -Real.log (1 / b) * (N : ℝ) = -((N : ℝ) * Real.log (1 / b)) := by ring
        _ ≤ -(2 * Real.log T) := neg_le_neg h1
        _ = -2 * Real.log T := by ring
    have hsqN : Real.sqrt N ≤ Real.sqrt ((2 / Real.log (1 / b)) * Real.log T + 1) :=
      Real.sqrt_le_sqrt hN_le
    have h1 : Real.sqrt N * δ + B * b ^ N ≤
        Real.sqrt ((2 / Real.log (1 / b)) * Real.log T + 1) * (c0 / Real.sqrt T) +
          (1 / Real.log T ^ 4) * (T : ℝ) ^ (-(2 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right hsqN hδ_pos.le) (mul_le_mul_of_nonneg_left hbN_le hB_pos.le)
    have h2 : (1 / 4 : ℝ) * (c_A * (K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5)) ≤
        (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := by
      have : (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) =
          (1 / 4 : ℝ) * c_A * (B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := by ring
      rw [this, show (1 / 4 : ℝ) * (c_A * (K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5)) =
        (1 / 4 : ℝ) * c_A * (K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5) by ring]
      exact mul_le_mul_of_nonneg_left h_rate_bd (by positivity)
    calc Real.sqrt N * δ + B * b ^ N
        ≤ Real.sqrt ((2 / Real.log (1 / b)) * Real.log T + 1) * (c0 / Real.sqrt T) +
            (1 / Real.log T ^ 4) * (T : ℝ) ^ (-(2 : ℝ)) := h1
      _ ≤ (1 / 4 : ℝ) * (c_A * K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5) := htail
      _ = (1 / 4 : ℝ) * (c_A * (K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5)) := by ring
      _ ≤ (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := h2
  refine ⟨by linarith, hB_pos, hδ_pos, hδB_half, hδB_x0, hτs', hB_circle, h_rate_bd, ?_, hCauchy_full, hN_bound⟩
  calc C_gdelta * δ ≤ (1 / 4 : ℝ) * (c_A * K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5) := hshift
    _ ≤ (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) := by
        rw [show (1 / 4 : ℝ) * (c_A * K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5) =
          (1 / 4 : ℝ) * c_A * (K_rate * (T : ℝ) ^ (-(hb / 2)) / Real.log T ^ 5) by ring,
          show (1 / 4 : ℝ) * (c_A * B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) =
          (1 / 4 : ℝ) * c_A * (B ^ (1 - hb) * (δ / Real.sqrt (Real.log (B / δ))) ^ hb) by ring]
        exact mul_le_mul_of_nonneg_left h_rate_bd (by positivity)

set_option maxHeartbeats 1600000 in
/-- **Main Theorem 7.4(ii), with explicit weight band `[Wmin, Wmax]`, strictly positive weights on
`(0, b]`, genuine TV distance, and slit-annulus certificate `Cert`.** -/
theorem main_theorem_7_4_ii_band {b : ℝ} (Cert : SlitAnnulusCert b) {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f Wmin Wmax D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hb1 : b < 1)
    (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClassBand a t c θ b f Wmin Wmax s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Uset TP TM : Finset ℝ) (wP wM : ℝ → ℝ) (RP RM : ℝ),
        (s0.image r0) ⊆ Uset ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∉ TP, wP x = 0) ∧ (∀ x ∉ TM, wM x = 0) ∧
        InCutClassBand a t c θ b f Wmin Wmax TP wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClassBand a t c θ b f Wmin Wmax TM wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ x ∈ Uset, |wP x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ x ∈ Uset, |wM x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TP wP id D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TM wM id D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP)
        let SM := priceCutBudget a RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)
        let rad := c' * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hcls0 := hcls.1
  obtain ⟨hw0, hr0, hD, _, _, hz0, hzf, hpost0, _, _, _⟩ := hcls0
  have hb0 : 0 < b := lt_of_lt_of_le (hcls.2.1 j1 hj1).2.1 hrj.le
  have hWpos : 0 < ∑ i ∈ s0, w0 i :=
    (hcls.2.1 j1 hj1).1.trans_le (Finset.single_le_sum (fun i hi => hw0 i hi) hj1)
  have hz0I : z0 ∈ Ioo b 1 :=
    postcut_root_mem_Ioo s0 w0 r0 a t c θ b μ f δ1 z0 ha ht hc hθ hf hfμ hμ hδ1 hz0 hzf hWpos
      hw0 hr0 hpost0
  have hhI : hSlit b z0 ∈ Ioo 0 1 := hSlit_mem_Ioo hb0 hb1 hz0I
  obtain ⟨c_A, hcA, x0, hx0, hx01, hlemA⟩ := lemmaA_signed_measure Cert hz0I
  obtain ⟨τs, hτs, Ctv0, _, C_R, hCR, Cg, hCg, Ce, hCe0, halt⟩ :=
    band_pair_alternatives s0 w0 r0 a t c θ b μ f Wmin Wmax D z0 δ1 ν κp m ha ht hc hθ hθ1 hb1
      hμ hf hfμ j1 hj1 hrj hδ1 hν hκp hm hcls hQ
  have hDa : 0 < D - a := by linarith [hD.1]
  set m0 := effectiveMass w0 r0 D a
  have hm0p : ∀ i ∈ s0, 0 < m0 i := fun i hi => by
    simp only [m0, effectiveMass]
    exact div_pos (mul_pos (hcls.2.1 i hi).1 hDa) (by linarith [(hr0 i hi).2, hD.1])
  set R0 := s0.image r0
  set m0r := refPush s0 m0 r0
  set M0_tot := ∑ x ∈ R0, m0r x
  set μ0 := (∑ x ∈ R0, x * m0r x) / M0_tot
  set rM := μ0 / 2
  set rP := (μ0 + b) / 2
  have hrMp : 0 < rM ∧ rM < μ0 ∧ μ0 < rP ∧ rP < b := by
    obtain ⟨_, hrM, hrMμ, hμrP, hrPb, _⟩ := effective_pair_two_moment s0 m0 r0 b hm0p (fun i hi => (hcls.2.1 i hi).2) j1 hj1 hrj
    exact ⟨hrM, hrMμ, hμrP, hrPb⟩
  obtain ⟨hrM0, hrMμ, hμrP, hrPb⟩ := hrMp
  set K_G := 1 / (4 * b * (z0 - b)) + (6 + 8 / (rP - rM)) / (z0 - b)
  set K_Bv := 6 + 8 / (rP - rM)
  set K_K := 4 * (2 + 1 / 3 + (2 + 4 / (rP - rM)) ^ 2 / (1 - rM ^ 2) +
    (4 / (rP - rM)) ^ 2 / (1 - rP ^ 2))
  have hKG0 : 0 ≤ K_G := by have := sub_pos.2 hz0I.1; have := sub_pos.2 (hrMμ.trans hμrP); positivity
  have hKBv_ge1 : 1 ≤ K_Bv := by have := sub_pos.2 (hrMμ.trans hμrP); linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sub_pos.2 (hrMμ.trans hμrP)).le]
  have hKK_pos : 0 < K_K := by
    have hrM1 : rM < 1 := hrMμ.trans (hμrP.trans (hrPb.trans hb1))
    have hrP1 : rP < 1 := hrPb.trans hb1
    have h1 : 0 < 1 - rM ^ 2 := by nlinarith [hrM0, hrM1]
    have h2 : 0 < 1 - rP ^ 2 := by nlinarith [hrM0.trans (hrMμ.trans hμrP), hrP1]
    positivity
  obtain ⟨r0_c, C_C, hr0c, hCC, _, hCauchy⟩ :=
    cauchy_stieltjes_diff_bound hb0 hb1 Cert hz0I (1 + K_Bv) K_K (by positivity) hKK_pos
  -- Choose `c0` small enough for `KL(PP || PM) ≤ 1` (`stable_records_kl`)
  set I := dealerImpact a t c
  have hIDD := dealerImpact_pos a t c f D ha ht hc hf hD
  set c_kl_rhs := 2 * ((σ / 4) / (σ / (m / 2) ^ 2)) * (σ / 4) ^ 2
  have hckl_pos : 0 < c_kl_rhs := by positivity
  set fac_kl := (4 * σ / (m / 2) ^ 4) ^ 2 * ((c / (t * D)) ^ 2 * K_K)
  have hD_pos : 0 < D := by linarith [hD.1, hb0]
  have hfac_pos : 0 < fac_kl := by positivity
  set c0 := min (1 : ℝ) (Real.sqrt (c_kl_rhs / (2 * fac_kl)))
  have hc0_pos : 0 < c0 := lt_min zero_lt_one (by positivity)
  have hc0_kl : 2 * fac_kl * c0 ^ 2 ≤ c_kl_rhs := by
    have h1 : c0 ≤ Real.sqrt (c_kl_rhs / (2 * fac_kl)) := min_le_right _ _
    have h2 : c0 ^ 2 ≤ c_kl_rhs / (2 * fac_kl) := by
      calc c0 ^ 2 ≤ (Real.sqrt (c_kl_rhs / (2 * fac_kl))) ^ 2 := pow_le_pow_left₀ hc0_pos.le h1 2
        _ = c_kl_rhs / (2 * fac_kl) := Real.sq_sqrt (by positivity)
    exact (le_div_iff₀' (by positivity)).1 h2
  -- Scale `c_A_eff ≤ c_A` so all error budgets (shift, Cauchy, and truncation tail) stay below `Cg * mainM / 8`
  set M_err := max 1 (Ce * max (Real.sqrt K_K) (1 + K_Bv))
  have hMerr_pos : 0 < M_err := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c_A_eff := min c_A (c_A * Cg / (2 * M_err))
  have hcAeff_pos : 0 < c_A_eff := lt_min hcA (by positivity)
  have hcAeff_le : c_A_eff ≤ c_A := min_le_left _ _
  obtain ⟨K_rate, hKrate_pos, T0, hscales⟩ :=
    band_record_scales b (hSlit b z0) hb0 hb1 hhI.1 hhI.2 c0 x0 τs c_A_eff
      K_G C_C (max C_R (K_Bv + 1)) r0_c hc0_pos hx0 hτs hcAeff_pos hKG0 hCC.le (by positivity) hr0c
  refine ⟨Ctv0 * (1 + K_Bv), Cg * c_A * K_rate / 16, by positivity, max T0 3, fun T hT => ?_⟩
  have hT_big : T0 ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_right _ _).trans hT
  have hTpos : (0 : ℝ) < T := by linarith
  obtain ⟨hl1, hB_pos, hδ_pos, hδB2, hδBx0, hτs_bd, hcirc_bd, hrate_bd, hshift_bd, hcauchy_bd, htail_bd⟩ :=
    hscales T hT_big
  set B := (1 : ℝ) / Real.log T ^ 4
  set δ := c0 / Real.sqrt T
  set N := Nat.ceil ((2 / Real.log (1 / b)) * Real.log T)
  set Lbd := max 1 (Real.log (B / δ))
  set r_T := r0_c / Lbd
  obtain ⟨Sraw, νraw, hSraw, hνraw0, hTVraw, hsumraw, hKraw, hGraw⟩ := hlemA B δ hB_pos hδ_pos hδBx0
  have hδB1 : δ ≤ B := hδB2.trans (by linarith)
  obtain ⟨S_corr, ν_corr, hScorr, hνcorr0, hm0_c, hm1_c, hTVcorr, hsumcorr, hKcorr, hGdiff⟩ :=
    shift_and_balance_measure b z0 rM rP hb1 hz0I.1 hrM0 (hrMμ.trans hμrP)
      hrPb Sraw νraw B δ hB_pos hδ_pos hδB1 hSraw hνraw0 hTVraw hsumraw hKraw
  set Bv := B + K_Bv * δ
  have hBv_le : Bv ≤ B + (max C_R (K_Bv + 1) + 1) * δ := by
    have : K_Bv ≤ max C_R (K_Bv + 1) + 1 := by linarith [le_max_right C_R (K_Bv + 1)]
    dsimp only [Bv]; gcongr
  have hBv_τs : Bv ≤ τs := hBv_le.trans hτs_bd
  have hBv_prod : Bv ≤ (1 + K_Bv) * B := by
    calc Bv = B + K_Bv * δ := rfl
      _ ≤ B + K_Bv * B := by gcongr
      _ = (1 + K_Bv) * B := by ring
  obtain ⟨Uset, TP, TM, wP, wM, RP, RM, hR0U, hTPU, hTMU, hwP0, hwM0, hclsP, hclsM, _, _,
    htvP, htvM, _, hRM_bd, htaps, hbud_gap⟩ :=
    halt S_corr ν_corr Bv (K_K * δ ^ 2) N hScorr hνcorr0 hm0_c hm1_c hTVcorr hBv_τs hsumcorr hKcorr
  -- Apply `cauchy_stieltjes_diff_bound` at `(B, δ, RM)`
  have hRM_circle : |RM - z0| ≤ r_T / 2 := by
    calc |RM - z0| ≤ C_R * Bv := hRM_bd
      _ ≤ max C_R (K_Bv + 1) * (B + (max C_R (K_Bv + 1) + 1) * δ) :=
          mul_le_mul (le_max_left _ _) hBv_le (by positivity) (by positivity)
      _ = (B + (max C_R (K_Bv + 1) + 1) * δ) * max C_R (K_Bv + 1) := by ring
      _ ≤ r_T / 2 := hcirc_bd
  have hRM_shift : |(∑ x ∈ S_corr, ν_corr x / (RM - x)) - (∑ x ∈ S_corr, ν_corr x / (z0 - x))| ≤
      C_C * (|RM - z0| / r_T) * B ^ (1 - hSlit b z0) * δ ^ hSlit b z0 * Lbd ^ 2 :=
    hCauchy B δ RM S_corr ν_corr hB_pos hδ_pos hδB2 hRM_circle
      (fun x hx => ⟨(hScorr x hx).1.le, (hScorr x hx).2⟩) (hTVcorr.trans hBv_prod) hsumcorr hKcorr
  set baseM := B ^ (1 - hSlit b z0) * (δ / Real.sqrt (Real.log (B / δ))) ^ hSlit b z0
  have hbaseM_pos : 0 < baseM := by
    have : 0 < Real.log (B / δ) := Real.log_pos (by rw [one_lt_div hδ_pos]; linarith [hδB2])
    positivity
  set mainM := c_A * baseM
  have hcauchy_ratio : C_C * (|RM - z0| / r_T) * B ^ (1 - hSlit b z0) * δ ^ hSlit b z0 * Lbd ^ 2 ≤
      (1 / 4 : ℝ) * mainM := by
    have hLbd_pos : 0 < Lbd := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hrT_pos : 0 < r_T := div_pos hr0c hLbd_pos
    have h1 : |RM - z0| ≤ max C_R (K_Bv + 1) * (B + (max C_R (K_Bv + 1) + 1) * δ) :=
      hRM_bd.trans (mul_le_mul (le_max_left _ _) hBv_le (by positivity) (by positivity))
    calc C_C * (|RM - z0| / r_T) * B ^ (1 - hSlit b z0) * δ ^ hSlit b z0 * Lbd ^ 2
        ≤ C_C * (max C_R (K_Bv + 1) * (B + (max C_R (K_Bv + 1) + 1) * δ) / r_T) *
            B ^ (1 - hSlit b z0) * δ ^ hSlit b z0 * Lbd ^ 2 := by gcongr
      _ ≤ (1 / 4 : ℝ) * (c_A_eff * baseM) := by simpa only [baseM, mul_assoc] using hcauchy_bd
      _ ≤ (1 / 4 : ℝ) * (c_A * baseM) := by gcongr
  have hGz0_lo : (3 / 4 : ℝ) * mainM ≤ ∑ x ∈ S_corr, ν_corr x / (z0 - x) := by
    have hG1 : K_G * δ ≤ (1 / 4 : ℝ) * mainM := by
      have hcA_bd : (1 / 4 : ℝ) * (c_A_eff * baseM) ≤ (1 / 4 : ℝ) * mainM := by
        dsimp only [mainM]; gcongr
      exact hshift_bd.trans (by simpa only [baseM, mul_assoc] using hcA_bd)
    have hG2 := (abs_le.1 hGdiff).1
    linarith
  have hGRM_lo : (1 / 2 : ℝ) * mainM ≤ |∑ x ∈ S_corr, ν_corr x / (RM - x)| := by
    have h1 := (abs_le.1 (hRM_shift.trans hcauchy_ratio)).1
    have h2 : (1 / 2 : ℝ) * mainM ≤ ∑ x ∈ S_corr, ν_corr x / (RM - x) := by linarith
    exact h2.trans (le_abs_self _)
  have htail_err : Ce * (Real.sqrt N * Real.sqrt (K_K * δ ^ 2) + Bv * b ^ N) ≤
      (1 / 8 : ℝ) * Cg * mainM := by
    have hsqK : Real.sqrt (K_K * δ ^ 2) = Real.sqrt K_K * δ := by
      rw [Real.sqrt_mul hKK_pos.le, Real.sqrt_sq hδ_pos.le]
    have hbN0 : 0 ≤ b ^ N := pow_nonneg hb0.le N
    have h1 : Bv * b ^ N ≤ (1 + K_Bv) * (B * b ^ N) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hBv_prod hbN0
    have h2 : Real.sqrt N * Real.sqrt (K_K * δ ^ 2) + Bv * b ^ N ≤
        max (Real.sqrt K_K) (1 + K_Bv) * (Real.sqrt N * δ + B * b ^ N) := by
      rw [hsqK, show Real.sqrt N * (Real.sqrt K_K * δ) = Real.sqrt K_K * (Real.sqrt N * δ) by ring]
      have ha1 : Real.sqrt K_K * (Real.sqrt N * δ) ≤ max (Real.sqrt K_K) (1 + K_Bv) * (Real.sqrt N * δ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have ha2 : Bv * b ^ N ≤ max (Real.sqrt K_K) (1 + K_Bv) * (B * b ^ N) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      exact (add_le_add ha1 ha2).trans_eq (by ring)
    have h3 : Ce * max (Real.sqrt K_K) (1 + K_Bv) * c_A_eff ≤ Cg * c_A / 2 := by
      have hCeM : Ce * max (Real.sqrt K_K) (1 + K_Bv) ≤ M_err := le_max_right _ _
      have hcA_bd : c_A_eff ≤ c_A * Cg / (2 * M_err) := min_le_right _ _
      calc Ce * max (Real.sqrt K_K) (1 + K_Bv) * c_A_eff
          ≤ M_err * (c_A * Cg / (2 * M_err)) :=
            mul_le_mul hCeM hcA_bd hcAeff_pos.le hMerr_pos.le
        _ = Cg * c_A / 2 := by field_simp [hMerr_pos.ne']
    have htail_bd' : Real.sqrt N * δ + B * b ^ N ≤ (1 / 4 : ℝ) * (c_A_eff * baseM) := by
      simpa only [baseM, mul_assoc] using htail_bd
    calc Ce * (Real.sqrt N * Real.sqrt (K_K * δ ^ 2) + Bv * b ^ N)
        ≤ Ce * max (Real.sqrt K_K) (1 + K_Bv) * (Real.sqrt N * δ + B * b ^ N) :=
          (mul_le_mul_of_nonneg_left h2 hCe0).trans_eq (by ring)
      _ ≤ Ce * max (Real.sqrt K_K) (1 + K_Bv) * ((1 / 4 : ℝ) * (c_A_eff * baseM)) :=
          mul_le_mul_of_nonneg_left htail_bd' (mul_nonneg hCe0 (by positivity))
      _ = (1 / 4 : ℝ) * ((Ce * max (Real.sqrt K_K) (1 + K_Bv) * c_A_eff) * baseM) := by ring
      _ ≤ (1 / 4 : ℝ) * ((Cg * c_A / 2) * baseM) := by gcongr
      _ = (1 / 8 : ℝ) * Cg * mainM := by simp only [mainM]; ring
  set SP := priceCutBudget a RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP)
  set SM := priceCutBudget a RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)
  set rad := (Cg * c_A * K_rate / 16) * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
  have hsep_budget : 2 * rad ≤ |SP - SM| := by
    have h1 : Cg * ((1 / 2 : ℝ) * mainM) - (1 / 8 : ℝ) * Cg * mainM ≤ |SP - SM| := by
      have ha := mul_le_mul_of_nonneg_left hGRM_lo hCg.le
      linarith [hbud_gap, htail_err]
    have h2 : (3 / 8 : ℝ) * Cg * mainM ≤ |SP - SM| := by linarith
    have h3 : 2 * rad ≤ (1 / 8 : ℝ) * Cg * mainM := by
      calc 2 * rad
          = (1 / 8 : ℝ) * Cg * (c_A * (K_rate * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5)) := by
            simp only [rad]; ring
        _ ≤ (1 / 8 : ℝ) * Cg * (c_A * baseM) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrate_bd hcA.le) (by positivity)
        _ = (1 / 8 : ℝ) * Cg * mainM := rfl
    have : 0 ≤ Cg * mainM := mul_nonneg hCg.le (mul_pos hcA hbaseM_pos).le
    linarith
  have htv_P' : (∑ x ∈ Uset, |wP x - refPush s0 w0 r0 x|) ≤ Ctv0 * (1 + K_Bv) / Real.log T ^ 4 :=
    htvP.trans (calc Ctv0 * Bv ≤ Ctv0 * ((1 + K_Bv) * B) := mul_le_mul_of_nonneg_left hBv_prod (by positivity)
      _ = Ctv0 * (1 + K_Bv) / Real.log T ^ 4 := by simp only [B]; ring)
  have htv_M' : (∑ x ∈ Uset, |wM x - refPush s0 w0 r0 x|) ≤ Ctv0 * (1 + K_Bv) / Real.log T ^ 4 :=
    htvM.trans (calc Ctv0 * Bv ≤ Ctv0 * ((1 + K_Bv) * B) := mul_le_mul_of_nonneg_left hBv_prod (by positivity)
      _ = Ctv0 * (1 + K_Bv) / Real.log T ^ 4 := by simp only [B]; ring)
  set φP := populationTap TP wP id D a (I D)
  set φM := populationTap TM wM id D a (I D)
  set ψP := causalInverse φP
  set ψM := causalInverse φM
  have hm2 : 0 < m / 2 := by positivity
  obtain ⟨hφPs, hφPb, hψPs, hψP0, hψPrec⟩ :=
    class_record_filter TP wP id a t c θ b μ f D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2)
      ha ht hc hb0.le hb1 hμ hf hfμ hm2 hclsP.1
  obtain ⟨hφMs, hφMb, hψMs, hψM0, hψMrec⟩ :=
    class_record_filter TM wM id a t c θ b μ f D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2)
      ha ht hc hb0.le hb1 hμ hf hfμ hm2 hclsM.1
  have hφ_diff_sq : ∑' j, (φP j - φM j) ^ 2 ≤ (c / (t * D)) ^ 2 * K_K * δ ^ 2 := by
    have hcoeff : ∀ j, (φP j - φM j) ^ 2 = (I D / D) ^ 2 * (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2 := fun j => by
      rw [htaps j, mul_pow]
    have hIb : (I D / D) ^ 2 ≤ (c / (t * D)) ^ 2 := by
      have hI1 : 0 ≤ I D / D := div_nonneg hIDD.1.le hD_pos.le
      have hI2 : I D / D ≤ c / (t * D) := by
        calc I D / D ≤ (c / t) / D := div_le_div_of_nonneg_right (dealerImpact_bounds a t c f D ha ht hc hf hD).2 hD_pos.le
          _ = c / (t * D) := by ring
      exact pow_le_pow_left₀ hI1 hI2 2
    have hsum_eq : ∑' j, (φP j - φM j) ^ 2 =
        (I D / D) ^ 2 * ∑' j, (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2 := by
      simp_rw [hcoeff]; rw [tsum_mul_left]
    rw [hsum_eq]
    calc (I D / D) ^ 2 * ∑' j, (∑ x ∈ S_corr, ν_corr x * x ^ j) ^ 2
        ≤ (c / (t * D)) ^ 2 * (K_K * δ ^ 2) :=
          mul_le_mul hIb hKcorr (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = (c / (t * D)) ^ 2 * K_K * δ ^ 2 := by ring
  have hkl_gap : ((T + 1 : ℕ) : ℝ) * ((4 * σ / (m / 2) ^ 4) ^ 2 * ∑' j, (φP j - φM j) ^ 2) ≤
      c_kl_rhs := by
    have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by push_cast; linarith
    have hTδ : ((T + 1 : ℕ) : ℝ) * δ ^ 2 ≤ 2 * c0 ^ 2 := by
      have : δ ^ 2 = c0 ^ 2 / T := by simp only [δ, div_pow, Real.sq_sqrt hTpos.le]
      rw [this]
      calc ((T + 1 : ℕ) : ℝ) * (c0 ^ 2 / T) ≤ (2 * (T : ℝ)) * (c0 ^ 2 / T) :=
            mul_le_mul_of_nonneg_right hT1 (by positivity)
        _ = 2 * c0 ^ 2 := by field_simp [hTpos.ne']
    calc ((T + 1 : ℕ) : ℝ) * ((4 * σ / (m / 2) ^ 4) ^ 2 * ∑' j, (φP j - φM j) ^ 2)
        ≤ ((T + 1 : ℕ) : ℝ) * ((4 * σ / (m / 2) ^ 4) ^ 2 * ((c / (t * D)) ^ 2 * K_K * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_diff_sq (by positivity)) (Nat.cast_nonneg _)
      _ = fac_kl * (((T + 1 : ℕ) : ℝ) * δ ^ 2) := by simp only [fac_kl]; ring
      _ ≤ fac_kl * (2 * c0 ^ 2) := mul_le_mul_of_nonneg_left hTδ hfac_pos.le
      _ = 2 * fac_kl * c0 ^ 2 := by ring
      _ ≤ c_kl_rhs := hc0_kl
  have hKL_PM : klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
        (covarianceSection (T + 1) (innovationCovariance ψP σ)))
      (multivariateGaussian 0 (covarianceSection (T + 1) (innovationCovariance ψM σ))) ≤ 1 :=
    stable_records_kl (T + 1) φP φM ψP ψM (m / 2) σ hm2 hσ hφPs hφMs hψPs hψMs
      hφPb hφMb hψP0 hψM0 hψPrec hψMrec hkl_gap
  have hkl_gap' : ((T + 1 : ℕ) : ℝ) * ((4 * σ / (m / 2) ^ 4) ^ 2 * ∑' j, (φM j - φP j) ^ 2) ≤
      c_kl_rhs := by
    simpa only [show ∀ j, (φM j - φP j) ^ 2 = (φP j - φM j) ^ 2 from fun j => by ring] using hkl_gap
  have hKL_MP : klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
        (covarianceSection (T + 1) (innovationCovariance ψM σ)))
      (multivariateGaussian 0 (covarianceSection (T + 1) (innovationCovariance ψP σ))) ≤ 1 :=
    stable_records_kl (T + 1) φM φP ψM ψP (m / 2) σ hm2 hσ hφMs hφPs hψMs hψPs
      hφMb hφPb hψM0 hψP0 hψMrec hψPrec hkl_gap'
  refine ⟨Uset, TP, TM, wP, wM, RP, RM, hR0U, hTPU, hTMU, hwP0, hwM0, hclsP, hclsM, htv_P', htv_M', ?_, ?_⟩
  · intro est hest
    rcases le_total SP SM with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hsep_budget
      exact two_point_minimax_probability _ _ est hest SP SM rad hsep_budget hKL_PM
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hsep_budget
      rw [max_comm]
      exact two_point_minimax_probability _ _ est hest SM SP rad hsep_budget hKL_MP
  · intro F Y _ _ R _ obs hobs est hest
    rcases le_total SP SM with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hsep_budget
      exact common_fundamental_price_minimax _ _ R obs hobs est hest SP SM rad hKL_PM hsep_budget
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hsep_budget
      rw [max_comm]
      exact common_fundamental_price_minimax _ _ R obs hobs est hest SM SP rad hKL_MP hsep_budget

/-- Unconditional version of `main_theorem_7_4_ii_band` supplying the slit-annulus certificate
via `Paper1Revision36.slitAnnulusCert_exists`. -/
theorem main_theorem_7_4_ii_band_unconditional {b : ℝ} {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f Wmin Wmax D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClassBand a t c θ b f Wmin Wmax s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Uset TP TM : Finset ℝ) (wP wM : ℝ → ℝ) (RP RM : ℝ),
        (s0.image r0) ⊆ Uset ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∉ TP, wP x = 0) ∧ (∀ x ∉ TM, wM x = 0) ∧
        InCutClassBand a t c θ b f Wmin Wmax TP wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClassBand a t c θ b f Wmin Wmax TM wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ x ∈ Uset, |wP x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ x ∈ Uset, |wM x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TP wP id D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TM wM id D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP)
        let SM := priceCutBudget a RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)
        let rad := c' * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hb0 : 0 < b := lt_of_lt_of_le (hcls.2.1 j1 hj1).2.1 hrj.le
  obtain ⟨hw0, hr0, _, _, _, hz0, hzf, hpost0, _, _, _⟩ := hcls.1
  have hWpos : 0 < ∑ i ∈ s0, w0 i :=
    (hcls.2.1 j1 hj1).1.trans_le (Finset.single_le_sum (fun i hi => hw0 i hi) hj1)
  have hz0I : z0 ∈ Ioo b 1 :=
    postcut_root_mem_Ioo s0 w0 r0 a t c θ b μ f δ1 z0 ha ht hc hθ hf hfμ hμ hδ1 hz0 hzf hWpos
      hw0 hr0 hpost0
  have hb1 : b < 1 := hz0I.1.trans hz0I.2
  obtain ⟨Cert⟩ := slitAnnulusCert_exists b hb0 hb1
  exact main_theorem_7_4_ii_band Cert s0 w0 r0 a t c θ μ f Wmin Wmax D z0 δ1 ν κp m σ
    ha ht hc hθ hθ1 hb1 hμ hf hfμ hσ j1 hj1 hrj hδ1 hν hκp hm hcls hQ

/-- **Main Theorem 7.4(ii), with the harmonic measure `slitHarmonicMeasure` and `InCutClassBand`**. -/
theorem main_theorem_7_4_ii_harmonic_band {b : ℝ} {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f Wmin Wmax D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClassBand a t c θ b f Wmin Wmax s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Uset TP TM : Finset ℝ) (wP wM : ℝ → ℝ) (RP RM : ℝ),
        (s0.image r0) ⊆ Uset ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∉ TP, wP x = 0) ∧ (∀ x ∉ TM, wM x = 0) ∧
        InCutClassBand a t c θ b f Wmin Wmax TP wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClassBand a t c θ b f Wmin Wmax TM wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ x ∈ Uset, |wP x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ x ∈ Uset, |wM x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TP wP id D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TM wM id D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP)
        let SM := priceCutBudget a RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)
        let rad := c' * (T : ℝ) ^ (-(slitHarmonicMeasure b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hb0 : 0 < b := lt_of_lt_of_le (hcls.2.1 j1 hj1).2.1 hrj.le
  obtain ⟨hw0, hr0, _, _, _, hz0, hzf, hpost0, _, _, _⟩ := hcls.1
  have hWpos : 0 < ∑ i ∈ s0, w0 i :=
    (hcls.2.1 j1 hj1).1.trans_le (Finset.single_le_sum (fun i hi => hw0 i hi) hj1)
  have hz0I : z0 ∈ Ioo b 1 :=
    postcut_root_mem_Ioo s0 w0 r0 a t c θ b μ f δ1 z0 ha ht hc hθ hf hfμ hμ hδ1 hz0 hzf hWpos
      hw0 hr0 hpost0
  rw [slitHarmonicMeasure_eq_hSlit hb0 (hz0I.1.trans hz0I.2) hz0I]
  exact main_theorem_7_4_ii_band_unconditional s0 w0 r0 a t c θ μ f Wmin Wmax D z0 δ1 ν κp m σ
    ha ht hc hθ hθ1 hμ hf hfμ hσ j1 hj1 hrj hδ1 hν hκp hm hcls hQ

/-- **Non-vacuity witness for `main_theorem_7_4_ii_harmonic_band`**: `exW`, `exR` with `Wmin = Wmax = 18/85`. -/
theorem main_theorem_7_4_ii_band_example :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Uset TP TM : Finset ℝ) (wP wM : ℝ → ℝ) (RP RM : ℝ),
        ((Finset.univ : Finset Unit).image exR) ⊆ Uset ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∉ TP, wP x = 0) ∧ (∀ x ∉ TM, wM x = 0) ∧
        InCutClassBand 0 (2/5) 1 (19/45) (1/5) (3/4) (18/85) (18/85) TP wP id (17/20) RP
          (7/36 / 2) (3/4 / 2) (1/2 / 2) (1/2 / 2) ∧
        InCutClassBand 0 (2/5) 1 (19/45) (1/5) (3/4) (18/85) (18/85) TM wM id (17/20) RM
          (7/36 / 2) (3/4 / 2) (1/2 / 2) (1/2 / 2) ∧
        (∑ x ∈ Uset, |wP x - refPush (Finset.univ : Finset Unit) exW exR x|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ x ∈ Uset, |wM x - refPush (Finset.univ : Finset Unit) exW exR x|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance (causalInverse
            (populationTap TP wP id (17/20) 0 (dealerImpact 0 (2/5) 1 (17/20)))) 1))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance (causalInverse
            (populationTap TM wM id (17/20) 0 (dealerImpact 0 (2/5) 1 (17/20)))) 1))
        let SP := priceCutBudget 0 RP (finiteStieltjes TP wP id 1) (finiteStieltjes TP wP id RP)
        let SM := priceCutBudget 0 RM (finiteStieltjes TM wM id 1) (finiteStieltjes TM wM id RM)
        let rad := c' * (T : ℝ) ^ (-(slitHarmonicMeasure (1/5) (17/18) / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hex_band : InCutClassBand 0 (2/5) 1 (19/45) (1/5) (3/4) (18/85) (18/85)
      (Finset.univ : Finset Unit) exW exR (17/20) (17/18) (7/36) (3/4) (1/2) (1/2) := by
    refine ⟨ex_class, fun _ _ => ⟨by simp [exW], by simp only [exR, mem_Ioc]; constructor <;> norm_num⟩, ?_, ?_⟩
    · simp [exW]
    · simp [exW]
  obtain ⟨Ctv, c', hc', T0, h⟩ :=
    main_theorem_7_4_ii_harmonic_band (b := (1/5 : ℝ)) (Finset.univ : Finset Unit) exW exR 0 (2/5) 1 (19/45)
      (11/20) (3/4) (18/85) (18/85) (17/20) (17/18) (7/36) (3/4) (1/2) (1/2) 1 le_rfl (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos ()
      (Finset.mem_univ _) (by simp [exR]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hex_band ex_cutQ_deriv
  refine ⟨Ctv, c', hc', T0, fun T hT => ?_⟩
  obtain ⟨Uset, TP, TM, wP, wM, RP, RM, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h T hT
  refine ⟨Uset, TP, TM, wP, wM, RP, RM, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_⟩
  · first
    | exact h10
    | intro est hest; refine le_trans (h10 est hest) (le_of_eq ?_); congr! 12 <;> norm_num
  · first
    | exact h11
    | intro F Y _ _ R _ obs hobs est hest; refine le_trans (h11 F Y R obs hobs est hest) (le_of_eq ?_); congr! 12 <;> norm_num

end Theorem74Band

end Paper1Revision80


