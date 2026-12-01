import PublicationRevision41f

/-!
# Paper 1, Theorem 7.5(iv): the removed groups' effective moments from two equilibrium records

Before the restriction the dealer root is `D` and the effective taps are `k̃_m = ∫ r^m h_D dM`; during the pilot the
root is `D'` and the effective taps are `k̃'_m = ∫ r^m h_{D'} dM_{R̄}`. The removed groups' effective moments are
`∫ r^m h_D dM_R = k̃_m − ((D − ā)/(D' − ā)) {k̃'_m + (D' − D) Σ_n k̃'_{m+n}/D^{n+1}}`
(`CurrentMM.p1_pilot_equilibrium_correction`).

The estimator (`removedMomentEstimate`): least squares on `l` own lags of each record; the roots
`d = 1 + ā − φ̂_0`, `d' = 1 + ā − φ̂'_0` (projected to `[f, 1]`); effective taps
`k̂_j = (φ̂_j − [j = 0] ā/d) · dealerDen(d)/c`; the correction truncated at `N` terms
(`Paper1Revision31.removedPilotMoment`).

* `removed_moment_on_event`: if all fitted autoregressive coefficients of both records are within `e` of the truth
  and `N f^{-N} e ≤ 1`, the estimate is within `J (N f^{-N} e + (b/f)^N)` of the removed groups' effective moment,
  with `J = pilotJ` explicit in the primitives `(ā, t, c, μ, f, U)` — no dependence on the number of groups or
  their spacing;
* `thm_7_5_iv_removed_moment_rate`: with `e = C √l n^{-1/2}` from `Paper1Revision40.equilibrium_tap_error_rate` at
  the fit order `l = ⌈log n/(2 log(1/b))⌉`, the bound holds except with probability `2β`, under any joint law of the
  two records with the two stationary marginals. With `N` of order `l` the weights `f^{-N}` grow like a power of
  `n` below `1/2`: `f^{-l} n^{-1/2} ≍ n^{-γ/2}` and `(b/f)^l ≍ n^{-γ/2}`, `γ = log(f/b)/log(1/b)`, the rate of Theorem
  7.3(iv).
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision41

open Paper1Revision31 Paper1Revision33 CurrentMM

/-- Effective taps reconstructed from fitted autoregressive coefficients `θ` and a fitted root `d`. -/
noncomputable def effTapFit (a t c : ℝ) (θ : ℕ → ℝ) (d : ℝ) (j : ℕ) : ℝ :=
  (θ j - (if j = 0 then a / d else 0)) * dealerDen a t d / c

/-- A fitted coefficient vector as a sequence (zero beyond the fit order). -/
noncomputable def fitSeq {l : ℕ} (v : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  if h : k < l then v ⟨k, h⟩ else 0

/-- The Lipschitz and reconstruction constant of the effective taps. -/
noncomputable def pilotE1 (a t c μ f U : ℝ) : ℝ :=
  2 * (1 + a / f ^ 2) / c + U * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / (μ * t)

/-- Bound constant of the correction error. -/
noncomputable def pilotC1 (a t c μ f U : ℝ) : ℝ := pilotE1 a t c μ f U + U / μ ^ 2 + U / μ ^ 3

/-- Bound constant of the fitted correction. -/
noncomputable def pilotBC (a t c μ f U : ℝ) : ℝ := 2 * pilotC1 a t c μ f U + U / μ ^ 2

/-- The constant of Theorem 7.5(iv)'s correction. -/
noncomputable def pilotJ (a t c μ f U : ℝ) : ℝ :=
  pilotE1 a t c μ f U +
    (1 / (f - a) + 1 / (f - a) ^ 2) * (pilotE1 a t c μ f U + U / μ + pilotBC a t c μ f U) +
    (pilotE1 a t c μ f U + 2 * pilotBC a t c μ f U + pilotC1 a t c μ f U) / (f - a)

theorem effTap_eq_population {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a t c D : ℝ) (j : ℕ)
    (hD : D ≠ 0) (hden : dealerDen a t D ≠ 0) (hc : c ≠ 0) :
    p1EffTap s w r a D j =
      (populationTap s w r D a (dealerImpact a t c D) j - (if j = 0 then a / D else 0)) *
        dealerDen a t D / c := by
  unfold populationTap p1EffTap dealerImpact effectiveMass
  rw [add_sub_cancel_left]
  set S := ∑ i ∈ s, w i * (D - a) / (D - r i) * r i ^ j with hS
  have h1 : D * (c / dealerDen a t D) / D * S * dealerDen a t D / c = S := by field_simp
  rw [h1, hS]
  exact sum_congr rfl fun i _ => by ring

theorem effTap_term_le {w r a D b μ : ℝ} (j : ℕ) (ha : 0 ≤ a) (haD : a ≤ D) (hD1 : D ≤ 1)
    (hDb : b + μ ≤ D) (hμ : 0 < μ) (hb1 : b ≤ 1) (hw : 0 ≤ w) (hr : r ∈ Icc 0 b) :
    0 ≤ w * r ^ j * ((D - a) / (D - r)) ∧ w * r ^ j * ((D - a) / (D - r)) ≤ w / μ := by
  have hsep : μ ≤ D - r := by linarith [hr.2]
  have hq0 : 0 ≤ (D - a) / (D - r) := div_nonneg (by linarith) (hμ.le.trans hsep)
  have hq1 : (D - a) / (D - r) ≤ 1 / μ := div_le_div₀ zero_le_one (by linarith) hμ hsep
  have hp0 : 0 ≤ r ^ j := pow_nonneg hr.1 j
  have hp1 : r ^ j ≤ 1 := pow_le_one₀ hr.1 (hr.2.trans hb1)
  refine ⟨mul_nonneg (mul_nonneg hw hp0) hq0, ?_⟩
  calc w * r ^ j * ((D - a) / (D - r)) ≤ w * 1 * (1 / μ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1 hw) hq1 hq0 (by linarith)
    _ = w / μ := by ring

theorem effTap_bounds {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a D b μ U : ℝ) (j : ℕ)
    (ha : 0 ≤ a) (haD : a ≤ D) (hD1 : D ≤ 1) (hDb : b + μ ≤ D) (hμ : 0 < μ) (hb1 : b ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hU : ∑ i ∈ s, w i ≤ U) :
    0 ≤ p1EffTap s w r a D j ∧ p1EffTap s w r a D j ≤ U / μ := by
  unfold p1EffTap
  refine ⟨sum_nonneg fun i hi => (effTap_term_le j ha haD hD1 hDb hμ hb1 (hw i hi) (hr i hi)).1, ?_⟩
  calc ∑ i ∈ s, w i * r i ^ j * ((D - a) / (D - r i)) ≤ ∑ i ∈ s, w i / μ :=
        sum_le_sum fun i hi => (effTap_term_le j ha haD hD1 hDb hμ hb1 (hw i hi) (hr i hi)).2
    _ = (∑ i ∈ s, w i) / μ := by rw [sum_div]
    _ ≤ U / μ := div_le_div_of_nonneg_right hU hμ.le

/-- **Effective taps from fitted coefficients.** If the fitted coefficient and the fitted root are within `e`, the
reconstructed effective tap is within `pilotE1 · e`. -/
theorem eff_tap_fit_error {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a t c b μ f U D d e θj : ℝ) (j : ℕ)
    (θ : ℕ → ℝ) (hθj : θ j = θj)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f)
    (hf1 : f < 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hU : ∑ i ∈ s, w i ≤ U)
    (hD : D ∈ Icc f 1) (hd : d ∈ Icc f 1) (hdD : |d - D| ≤ e)
    (hfit : |θj - populationTap s w r D a (dealerImpact a t c D) j| ≤ e) :
    |effTapFit a t c θ d j - p1EffTap s w r a D j| ≤ pilotE1 a t c μ f U * e := by
  have hf0 : 0 < f := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans hdD
  have hU0 : 0 ≤ U := (sum_nonneg hw).trans hU
  obtain ⟨hbd1, hbd2⟩ := dealer_den_band a t f d ha ht hf hd
  obtain ⟨hbD1, hbD2⟩ := dealer_den_band a t f D ha ht hf hD
  have hdenD : 0 < dealerDen a t D := ht.trans_le hbD1
  have hdend : 0 < dealerDen a t d := ht.trans_le hbd1
  have hLip := (dealer_den_lipschitz a t f d D ha ht hf hd hD).trans
    (mul_le_mul_of_nonneg_left hdD (by positivity))
  set Λ := 1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2) with hΛ
  set φ := populationTap s w r D a (dealerImpact a t c D) j with hφ
  set kt := p1EffTap s w r a D j with hkt
  have hkeq : kt = (φ - (if j = 0 then a / D else 0)) * dealerDen a t D / c :=
    effTap_eq_population s w r a t c D j (by linarith [hD.1]) hdenD.ne' hc.ne'
  obtain ⟨hk0, hkU⟩ := effTap_bounds s w r a D b μ U j ha (by linarith [hD.1]) hD.2 (by linarith [hD.1]) hμ
    (by linarith) hw hr hU
  have hδ : |(if j = 0 then a / d else 0) - (if j = 0 then a / D else 0)| ≤ a * e / f ^ 2 := by
    split_ifs
    · have hdpos : 0 < d := hf0.trans_le hd.1
      have hDpos : 0 < D := hf0.trans_le hD.1
      rw [show a / d - a / D = a * (D - d) / (d * D) by field_simp, abs_div, abs_mul, abs_of_nonneg ha,
        abs_of_pos (mul_pos hdpos hDpos), abs_sub_comm]
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdD ha) (by positivity)
      rw [pow_two]; exact mul_le_mul hd.1 hD.1 hf0.le hdpos.le
    · rw [sub_self, abs_zero]; positivity
  have hsplit : effTapFit a t c θ d j - kt =
      ((θj - φ) - ((if j = 0 then a / d else 0) - (if j = 0 then a / D else 0))) * dealerDen a t d / c +
        kt * (dealerDen a t d - dealerDen a t D) / dealerDen a t D := by
    unfold effTapFit
    rw [hθj, hkeq]
    field_simp
    ring
  rw [hsplit]
  have h1 : |((θj - φ) - ((if j = 0 then a / d else 0) - (if j = 0 then a / D else 0))) *
      dealerDen a t d / c| ≤ (e + a * e / f ^ 2) * 2 / c := by
    rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos hdend]
    apply div_le_div_of_nonneg_right _ hc.le
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hfit hδ)) hbd2 hdend.le (by positivity)
  have h2 : |kt * (dealerDen a t d - dealerDen a t D) / dealerDen a t D| ≤ U / μ * (Λ * e) / t := by
    rw [abs_div, abs_mul, abs_of_nonneg hk0, abs_of_pos hdenD]
    exact div_le_div₀ (by positivity) (mul_le_mul hkU hLip (abs_nonneg _) (by positivity)) ht hbD1
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold pilotE1
  rw [← hΛ]
  field_simp

/-- The truncated correction on the true effective taps, at any root `d ∈ [f, 1]`. -/
theorem eff_correction_tail {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a D' d b μ f U : ℝ) (j N : ℕ)
    (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hμ : 0 < μ) (hfμ : b + μ ≤ f) (hf1 : f < 1) (haf : a ≤ f)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hU : ∑ i ∈ s, w i ≤ U)
    (hD' : D' ∈ Icc f 1) (hd : d ∈ Icc f 1) :
    |fittedPilotCorrection (p1EffTap s w r a D') j N d -
      ∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i)| ≤ U / μ * ((b / f) ^ N / μ) := by
  have hf0 : 0 < f := by linarith
  have hd0 : 0 < d := hf0.trans_le hd.1
  have hb1 : b ≤ 1 := by linarith
  have hrew : fittedPilotCorrection (p1EffTap s w r a D') j N d =
      ∑ i ∈ s, w i * ((D' - a) / (D' - r i)) * ∑ k ∈ Finset.range N, r i ^ (j + k) / d ^ (k + 1) := by
    unfold fittedPilotCorrection p1EffTap
    simp_rw [sum_div, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hdiff : fittedPilotCorrection (p1EffTap s w r a D') j N d -
      ∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i) =
      -∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) * ((r i / d) ^ N / (d - r i)) := by
    rw [hrew, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hsep : d - r i ≠ 0 := by linarith [(hr i hi).2, hd.1]
    have htr := pilot_kernel_truncation (r i) d hd0.ne' hsep j N
    have : ∑ k ∈ Finset.range N, r i ^ (j + k) / d ^ (k + 1) =
        r i ^ j / (d - r i) - (r i / d) ^ N * (r i ^ j / (d - r i)) := by linarith
    rw [this]
    ring
  rw [hdiff, abs_neg]
  have hterm : ∀ i ∈ s, |w i * r i ^ j * ((D' - a) / (D' - r i)) * ((r i / d) ^ N / (d - r i))| ≤
      w i / μ * ((b / f) ^ N / μ) := by
    intro i hi
    obtain ⟨h0, h1⟩ := effTap_term_le j ha (by linarith [hD'.1]) hD'.2 (by linarith [hD'.1]) hμ hb1
      (hw i hi) (hr i hi)
    have hsep : μ ≤ d - r i := by linarith [(hr i hi).2, hd.1]
    have hx0 : 0 ≤ r i / d := div_nonneg (hr i hi).1 hd0.le
    have hx1 : r i / d ≤ b / f := div_le_div₀ hb0 (hr i hi).2 hf0 hd.1
    have hq : (r i / d) ^ N / (d - r i) ≤ (b / f) ^ N / μ :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hx0 hx1 N) hμ hsep
    have hq0 : 0 ≤ (r i / d) ^ N / (d - r i) := div_nonneg (by positivity) (hμ.le.trans hsep)
    rw [abs_of_nonneg (mul_nonneg h0 hq0)]
    exact mul_le_mul h1 hq hq0 (div_nonneg (hw i hi) hμ.le)
  calc |∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) * ((r i / d) ^ N / (d - r i))|
      ≤ ∑ i ∈ s, |w i * r i ^ j * ((D' - a) / (D' - r i)) * ((r i / d) ^ N / (d - r i))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i / μ * ((b / f) ^ N / μ) := sum_le_sum hterm
    _ = (∑ i ∈ s, w i) / μ * ((b / f) ^ N / μ) := by rw [sum_div, sum_mul]
    _ ≤ U / μ * ((b / f) ^ N / μ) := by
        apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hU hμ.le)
        have : 0 ≤ b / f := div_nonneg hb0 hf0.le
        positivity

/-- The correction target is Lipschitz in the root, and bounded. -/
theorem eff_correction_root {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a D' d D b μ f U : ℝ) (j : ℕ)
    (ha : 0 ≤ a) (hμ : 0 < μ) (hfμ : b + μ ≤ f) (hf1 : f < 1) (haf : a ≤ f)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hU : ∑ i ∈ s, w i ≤ U)
    (hD' : D' ∈ Icc f 1) (hd : d ∈ Icc f 1) (hD : D ∈ Icc f 1) :
    |∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i) -
      ∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i)| ≤ U / μ * (|d - D| / μ ^ 2) ∧
    |∑ i ∈ s, w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i)| ≤ U / μ ^ 2 := by
  have hb1 : b ≤ 1 := by linarith
  have hT : ∀ i ∈ s, 0 ≤ w i * r i ^ j * ((D' - a) / (D' - r i)) ∧
      w i * r i ^ j * ((D' - a) / (D' - r i)) ≤ w i / μ := fun i hi =>
    effTap_term_le j ha (by linarith [hD'.1]) hD'.2 (by linarith [hD'.1]) hμ hb1 (hw i hi) (hr i hi)
  constructor
  · rw [← sum_sub_distrib]
    have hterm : ∀ i ∈ s, |w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i) -
        w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i)| ≤ w i / μ * (|d - D| / μ ^ 2) := by
      intro i hi
      have hs1 : μ ≤ d - r i := by linarith [(hr i hi).2, hd.1]
      have hs2 : μ ≤ D - r i := by linarith [(hr i hi).2, hD.1]
      have hp1 := hμ.trans_le hs1
      have hp2 := hμ.trans_le hs2
      rw [show w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i) -
          w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i) =
          w i * r i ^ j * ((D' - a) / (D' - r i)) * ((D - d) / ((d - r i) * (D - r i))) by
        field_simp; ring, abs_mul, abs_of_nonneg (hT i hi).1, abs_div, abs_sub_comm D d,
        abs_of_pos (mul_pos hp1 hp2)]
      apply mul_le_mul (hT i hi).2 _ (by positivity) (div_nonneg (hw i hi) hμ.le)
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      rw [pow_two]; exact mul_le_mul hs1 hs2 hμ.le hp1.le
    calc _ ≤ ∑ i ∈ s, |w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i) -
          w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, w i / μ * (|d - D| / μ ^ 2) := sum_le_sum hterm
      _ = (∑ i ∈ s, w i) / μ * (|d - D| / μ ^ 2) := by rw [sum_div, sum_mul]
      _ ≤ U / μ * (|d - D| / μ ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hU hμ.le) (by positivity)
  · have hterm : ∀ i ∈ s, |w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i)| ≤ w i / μ ^ 2 := by
      intro i hi
      have hs2 : μ ≤ D - r i := by linarith [(hr i hi).2, hD.1]
      rw [abs_div, abs_of_nonneg (hT i hi).1, abs_of_pos (hμ.trans_le hs2)]
      calc w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i) ≤ (w i / μ) / μ :=
            div_le_div₀ (div_nonneg (hw i hi) hμ.le) (hT i hi).2 hμ hs2
        _ = w i / μ ^ 2 := by rw [div_div, pow_two]
    calc _ ≤ ∑ i ∈ s, |w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, w i / μ ^ 2 := sum_le_sum hterm
      _ = (∑ i ∈ s, w i) / μ ^ 2 := by rw [sum_div]
      _ ≤ U / μ ^ 2 := div_le_div_of_nonneg_right hU (by positivity)

/-- Arithmetic of the correction error. -/
theorem pilot_arith_correction (E x y e U μ S corr tgt Cc δ : ℝ) (hU : 0 ≤ U) (hμ : 0 < μ)
    (h1 : S * (E * e) ≤ E * x) (hδ : δ ≤ e)
    (hc1 : |corr - tgt| ≤ S * (E * e) + U / μ * (y / μ))
    (hlip : |tgt - Cc| ≤ U / μ * (δ / μ ^ 2)) :
    |corr - Cc| ≤ E * x + U / μ ^ 2 * y + U / μ ^ 3 * e := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h2 : U / μ * (δ / μ ^ 2) ≤ U / μ ^ 3 * e := by
    calc U / μ * (δ / μ ^ 2) ≤ U / μ * (e / μ ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ hμ2.le) (div_nonneg hU hμ.le)
      _ = U / μ ^ 3 * e := by field_simp
  have h3 : U / μ * (y / μ) = U / μ ^ 2 * y := by field_simp
  have h4 := abs_sub_le corr tgt Cc
  linarith

/-- Arithmetic of the final bound. -/
theorem pilot_arith_final (E x y e U μ g c1 bC : ℝ) (hE : 0 ≤ E) (hU : 0 ≤ U) (hμ : 0 < μ) (hg : 0 < g)
    (he : 0 ≤ e) (hex : e ≤ x) (hy0 : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hc1 : c1 = E + U / μ ^ 2 + U / μ ^ 3) (hbC : bC = 2 * c1 + U / μ ^ 2) :
    E * x + U / μ ^ 2 * y + U / μ ^ 3 * e ≤ 2 * c1 ∧
    E * e + ((e / g + 1 * e / g ^ 2) * (E + U / μ + bC) +
        1 / g * (E * e + ((e + e) * bC + 1 * (E * x + U / μ ^ 2 * y + U / μ ^ 3 * e)))) ≤
      (E + (1 / g + 1 / g ^ 2) * (E + U / μ + bC) + (E + 2 * bC + c1) / g) * (x + y) := by
  have hA2 : 0 ≤ U / μ ^ 2 := by positivity
  have hA3 : 0 ≤ U / μ ^ 3 := by positivity
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hbC0 : 0 ≤ bC := by rw [hbC]; positivity
  have hx0 : 0 ≤ x := he.trans hex
  have hEx : E * x ≤ E * (x + y) := mul_le_mul_of_nonneg_left (by linarith) hE
  have hA2y : U / μ ^ 2 * y ≤ U / μ ^ 2 * (x + y) := mul_le_mul_of_nonneg_left (by linarith) hA2
  have hA3e : U / μ ^ 3 * e ≤ U / μ ^ 3 * (x + y) := mul_le_mul_of_nonneg_left (by linarith) hA3
  have heCG : E * x + U / μ ^ 2 * y + U / μ ^ 3 * e ≤ c1 * (x + y) := by rw [hc1]; linarith
  have hG2 : c1 * (x + y) ≤ c1 * 2 := mul_le_mul_of_nonneg_left (by linarith) hc10
  refine ⟨by linarith, ?_⟩
  have hρ0 : 0 ≤ 1 / g + 1 / g ^ 2 := by positivity
  have hc30 : 0 ≤ E + U / μ + bC := by positivity
  have hinva : 0 ≤ 1 / g := by positivity
  have t1 : E * e ≤ E * (x + y) := mul_le_mul_of_nonneg_left (by linarith) hE
  have t2 : (e / g + 1 * e / g ^ 2) * (E + U / μ + bC) ≤
      (1 / g + 1 / g ^ 2) * (E + U / μ + bC) * (x + y) := by
    have e1 : e / g + 1 * e / g ^ 2 = (1 / g + 1 / g ^ 2) * e := by ring
    rw [e1, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ0 hc30)
  have t3 : E * e + ((e + e) * bC + 1 * (E * x + U / μ ^ 2 * y + U / μ ^ 3 * e)) ≤
      (E + 2 * bC + c1) * (x + y) := by
    have h := mul_le_mul_of_nonneg_left (show e ≤ x + y by linarith) hbC0
    linarith
  have t4 := mul_le_mul_of_nonneg_left t3 hinva
  calc E * e + ((e / g + 1 * e / g ^ 2) * (E + U / μ + bC) +
        1 / g * (E * e + ((e + e) * bC + 1 * (E * x + U / μ ^ 2 * y + U / μ ^ 3 * e))))
      ≤ E * (x + y) + ((1 / g + 1 / g ^ 2) * (E + U / μ + bC) * (x + y) +
        1 / g * ((E + 2 * bC + c1) * (x + y))) := by linarith
    _ = (E + (1 / g + 1 / g ^ 2) * (E + U / μ + bC) + (E + 2 * bC + c1) / g) * (x + y) := by ring

/-- **Theorem 7.5(iv), deterministic step.** If every fitted autoregressive coefficient `k < l` of the baseline
record and of the pilot record is within `e` of the truth, `j + N ≤ l`, and `N f^{-N} e ≤ 1`, then the estimate of
the removed groups' effective moment `∫ r^j h_D dM_R` built from the two fits (roots from the first coefficients,
effective taps, correction truncated at `N` terms) is within `pilotJ · (N f^{-N} e + (b/f)^N)`. -/
theorem removed_moment_on_event {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (a t c b μ f U D D' e : ℝ) (l j N : ℕ) (θ θ' : ℕ → ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f)
    (hf1 : f < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hU : ∑ i ∈ s, w i ≤ U)
    (hD : D ∈ Icc f 1) (hD' : D' ∈ Icc f 1)
    (hroot : D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0)
    (hroot' : D' - 1 + dealerImpact a t c D' * finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0)
    (hl : 0 < l) (hN : 1 ≤ N) (hjN : j + N ≤ l) (he : 0 ≤ e)
    (hθ : ∀ k < l, |θ k - populationTap s w r D a (dealerImpact a t c D) k| ≤ e)
    (hθ' : ∀ k < l, |θ' k -
      populationTap (s.filter fun i => ¬ p i) w r D' a (dealerImpact a t c D') k| ≤ e)
    (hsmall : N * (f ^ N)⁻¹ * e ≤ 1) :
    |removedPilotMoment (effTapFit a t c θ (fittedDealerRoot a f 1 (θ 0)))
        (effTapFit a t c θ' (fittedDealerRoot a f 1 (θ' 0))) j N a
        (fittedDealerRoot a f 1 (θ 0)) (fittedDealerRoot a f 1 (θ' 0)) -
      ∑ i ∈ s.filter p, w i * r i ^ j * ((D - a) / (D - r i))| ≤
      pilotJ a t c μ f U * (N * (f ^ N)⁻¹ * e + (b / f) ^ N) := by
  have hf0 : 0 < f := by linarith only [ha, ht, hf]
  have hfa : 0 < f - a := by linarith only [ht, hf]
  have haf : a ≤ f := by linarith only [ht, hf]
  have hb1 : b ≤ 1 := by linarith only [hfμ, hμ, hf1]
  have hbf : b < f := by linarith only [hfμ, hμ]
  have hbD : b < D := hbf.trans_le hD.1
  have hbD' : b < D' := hbf.trans_le hD'.1
  have haD : a < D := lt_of_lt_of_le (by linarith only [ht, hf]) hD.1
  have haD' : a < D' := lt_of_lt_of_le (by linarith only [ht, hf]) hD'.1
  have hD0 : 0 < D := hf0.trans_le hD.1
  have hD0' : 0 < D' := hf0.trans_le hD'.1
  have hU0 : 0 ≤ U := (sum_nonneg hw).trans hU
  -- the exact identity for the removed groups
  obtain ⟨hHS, hid⟩ := p1_pilot_equilibrium_correction s p w r a D D' j hD0
    (fun i hi => by rw [abs_of_nonneg (hr i hi).1]; exact lt_of_le_of_lt (hr i hi).2 hbD)
    (fun i hi h => absurd (h ▸ (hr i hi).2) (not_le.2 hbD'))
    (ne_of_gt haD')
  rw [hHS.tsum_eq] at hid
  rw [hid]
  clear hid hHS
  -- fresh names for the retained population and the fitted roots
  obtain ⟨sB, hsB⟩ : ∃ sB, sB = s.filter fun i => ¬ p i := ⟨_, rfl⟩
  rw [← hsB] at hroot' hθ' ⊢
  have hwB : ∀ i ∈ sB, 0 ≤ w i := fun i hi => hw i (by rw [hsB] at hi; exact (mem_filter.1 hi).1)
  have hrB : ∀ i ∈ sB, r i ∈ Icc 0 b := fun i hi => hr i (by rw [hsB] at hi; exact (mem_filter.1 hi).1)
  have hUB : ∑ i ∈ sB, w i ≤ U := by
    rw [hsB]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i hi _ => hw i hi).trans hU
  have hφ0 := population_first_tap_from_root s w r D a _ hD0.ne' hroot
  have hφ0' := population_first_tap_from_root sB w r D' a _ hD0'.ne' hroot'
  have hdD0 : |fittedDealerRoot a f 1 (θ 0) - D| ≤ e :=
    fitted_dealer_root_error a f 1 (θ 0) _ D e (by rw [hφ0]; ring) hD.1 hD.2 (hθ 0 hl)
  have hdD0' : |fittedDealerRoot a f 1 (θ' 0) - D'| ≤ e :=
    fitted_dealer_root_error a f 1 (θ' 0) _ D' e (by rw [hφ0']; ring) hD'.1 hD'.2 (hθ' 0 hl)
  have hdm0 : fittedDealerRoot a f 1 (θ 0) ∈ Icc f 1 :=
    ⟨le_max_left _ _, max_le hf1.le (min_le_left _ _)⟩
  have hdm0' : fittedDealerRoot a f 1 (θ' 0) ∈ Icc f 1 :=
    ⟨le_max_left _ _, max_le hf1.le (min_le_left _ _)⟩
  obtain ⟨d, hd⟩ : ∃ d, d = fittedDealerRoot a f 1 (θ 0) := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = fittedDealerRoot a f 1 (θ' 0) := ⟨_, rfl⟩
  rw [← hd] at hdD0 hdm0 ⊢
  rw [← hd'] at hdD0' hdm0' ⊢
  clear hd hd' hφ0 hφ0' hroot hroot' hsB
  obtain ⟨E, hE⟩ : ∃ E, E = pilotE1 a t c μ f U := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]; unfold pilotE1
    have : 0 ≤ Real.sqrt ((f - a) ^ 2 - t ^ 2) := Real.sqrt_nonneg _
    positivity
  have hk : ∀ k < l, |effTapFit a t c θ d k - p1EffTap s w r a D k| ≤ E * e := fun k hk => by
    rw [hE]
    exact eff_tap_fit_error s w r a t c b μ f U D d e (θ k) k θ rfl ha ht hc hμ hf hfμ hf1 hw hr hU hD hdm0
      hdD0 (hθ k hk)
  have hk' : ∀ k < l, |effTapFit a t c θ' d' k - p1EffTap sB w r a D' k| ≤ E * e := fun k hk => by
    rw [hE]
    exact eff_tap_fit_error sB w r a t c b μ f U D' d' e (θ' k) k θ' rfl ha ht hc hμ hf hfμ hf1 hwB hrB hUB
      hD' hdm0' hdD0' (hθ' k hk)
  clear hθ hθ'
  -- sizes
  have hfN : 0 < f ^ N := pow_pos hf0 N
  have hinv1 : 1 ≤ (f ^ N)⁻¹ := (one_le_inv₀ hfN).2 (pow_le_one₀ hf0.le hf1.le)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x, hx⟩ : ∃ x, x = N * (f ^ N)⁻¹ * e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (b / f) ^ N := ⟨_, rfl⟩
  rw [← hx] at hsmall ⊢
  rw [← hy]
  have hex : e ≤ x := by
    have h1 : 1 ≤ (N : ℝ) * (f ^ N)⁻¹ := one_le_mul_of_one_le_of_one_le hNr hinv1
    calc e = 1 * e := (one_mul e).symm
      _ ≤ N * (f ^ N)⁻¹ * e := mul_le_mul_of_nonneg_right h1 he
      _ = x := hx.symm
  have he1 : e ≤ 1 := hex.trans hsmall
  have hbf0 : 0 ≤ b / f := div_nonneg hb hf0.le
  have hbf1 : b / f ≤ 1 := (div_le_one hf0).2 hbf.le
  have hy0 : 0 ≤ y := by rw [hy]; exact pow_nonneg hbf0 N
  have hy1 : y ≤ 1 := by rw [hy]; exact pow_le_one₀ hbf0 hbf1
  -- the correction
  have htail : |fittedPilotCorrection (p1EffTap sB w r a D') j N d -
      ∑ i ∈ sB, w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i)| ≤ U / μ * (y / μ) := by
    rw [hy]
    exact eff_correction_tail sB w r a D' d b μ f U j N ha hb hμ hfμ hf1 haf hwB hrB hUB hD' hdm0
  have hc1 := fitted_pilot_correction_error (effTapFit a t c θ' d') (p1EffTap sB w r a D') j N d
    (∑ i ∈ sB, w i * r i ^ j * ((D' - a) / (D' - r i)) / (d - r i)) (E * e) (U / μ * (y / μ))
    (hf0.trans_le hdm0.1) (fun k hk => hk' (j + k) (lt_of_lt_of_le (Nat.add_lt_add_left hk j) hjN)) htail
  obtain ⟨hlip, hCb⟩ := eff_correction_root sB w r a D' d D b μ f U j ha hμ hfμ hf1 haf
    hwB hrB hUB hD' hdm0 hD
  have hsumd : ∑ k ∈ Finset.range N, (d ^ (k + 1))⁻¹ ≤ N * (f ^ N)⁻¹ := by
    calc ∑ k ∈ Finset.range N, (d ^ (k + 1))⁻¹ ≤ ∑ _k ∈ Finset.range N, (f ^ N)⁻¹ := by
          refine sum_le_sum fun k hk => ?_
          have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
          apply inv_anti₀ hfN
          calc f ^ N ≤ f ^ (k + 1) := pow_le_pow_of_le_one hf0.le hf1.le hkN
            _ ≤ d ^ (k + 1) := pow_le_pow_left₀ hf0.le hdm0.1 _
      _ = N * (f ^ N)⁻¹ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hS1 : (∑ k ∈ Finset.range N, (d ^ (k + 1))⁻¹) * (E * e) ≤ E * x := by
    calc _ ≤ N * (f ^ N)⁻¹ * (E * e) := mul_le_mul_of_nonneg_right hsumd (mul_nonneg hE0 he)
      _ = E * x := by rw [hx]; ring
  have hCerr := pilot_arith_correction E x y e U μ _ _ _ _ _ hU0 hμ hS1 hdD0 hc1 hlip
  clear hc1 hlip htail hS1 hsumd
  -- constants
  obtain ⟨c1, hc1def⟩ : ∃ c1, c1 = pilotC1 a t c μ f U := ⟨_, rfl⟩
  have hc1e : c1 = E + U / μ ^ 2 + U / μ ^ 3 := by rw [hc1def, hE]; rfl
  obtain ⟨bC, hbCdef⟩ : ∃ bC, bC = pilotBC a t c μ f U := ⟨_, rfl⟩
  have hbCe : bC = 2 * c1 + U / μ ^ 2 := by rw [hbCdef, hc1def]; rfl
  have hJ : pilotJ a t c μ f U =
      E + (1 / (f - a) + 1 / (f - a) ^ 2) * (E + U / μ + bC) + (E + 2 * bC + c1) / (f - a) := by
    rw [hE, hbCdef, hc1def]; rfl
  obtain ⟨heC2, hfinal⟩ := pilot_arith_final E x y e U μ (f - a) c1 bC hE0 hU0 hμ hfa he hex hy0 hsmall hy1
    hc1e hbCe
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = ∑ i ∈ sB, w i * r i ^ j * ((D' - a) / (D' - r i)) / (D - r i) := ⟨_, rfl⟩
  rw [← hCc] at hCerr hCb ⊢
  obtain ⟨corr, hcorr⟩ : ∃ corr, corr = fittedPilotCorrection (effTapFit a t c θ' d') j N d := ⟨_, rfl⟩
  rw [← hcorr] at hCerr
  have hbC : |corr| ≤ bC := by
    have h1 := abs_sub_abs_le_abs_sub corr Cc
    rw [hbCe]; linarith only [h1, hCerr, hCb, heC2]
  have hjl : j < l := lt_of_lt_of_le (Nat.lt_add_of_pos_right hN) hjN
  obtain ⟨hp0, hpU⟩ := effTap_bounds sB w r a D' b μ U j ha haD'.le hD'.2 (hfμ.trans hD'.1) hμ hb1
    hwB hrB hUB
  have hpostfit : |effTapFit a t c θ' d' j| ≤ E + U / μ := by
    have h1 := hk' j hjl
    have h2 := abs_sub_abs_le_abs_sub (effTapFit a t c θ' d' j) (p1EffTap sB w r a D' j)
    rw [abs_of_nonneg hp0] at h2
    have h3 : E * e ≤ E := mul_le_of_le_one_right hE0 he1
    linarith only [h1, h2, h3, hpU]
  have hdd : |d' - d| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hdm0.2, hdm0'.1, hf0], by linarith only [hdm0.1, hdm0'.2, hf0]⟩
  have hret : |effTapFit a t c θ' d' j + (d' - d) * corr| ≤ E + U / μ + bC := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h4 : |d' - d| * |corr| ≤ 1 * bC := mul_le_mul hdd hbC (abs_nonneg _) zero_le_one
    linarith only [h4, hpostfit]
  have hratio : |(d - a) / (d' - a) - (D - a) / (D' - a)| ≤ e / (f - a) + 1 * e / (f - a) ^ 2 :=
    fitted_budget_ratio_error (d - a) (D - a) (d' - a) (D' - a) (f - a) 1 e e hfa
      (by linarith only [hdm0'.1]) (by linarith only [hD'.1])
      (by rw [abs_of_nonneg (sub_nonneg.2 haD.le)]; linarith only [hD.2, ha])
      (by rw [show d - a - (D - a) = d - D by ring]; exact hdD0)
      (by rw [show d' - a - (D' - a) = d' - D' by ring]; exact hdD0')
  have hbRatio : |(D - a) / (D' - a)| ≤ 1 / (f - a) := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 haD.le) (sub_nonneg.2 haD'.le))]
    exact div_le_div₀ zero_le_one (by linarith only [hD.2, ha]) hfa (by linarith only [hD'.1])
  have hslope : |D' - D| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hD.2, hD'.1, hf0], by linarith only [hD.1, hD'.2, hf0]⟩
  have hmain := removed_pilot_moment_error (effTapFit a t c θ d) (effTapFit a t c θ' d') j N a d d' D D'
    (p1EffTap s w r a D j) (p1EffTap sB w r a D' j) Cc (E * e) (E * e) e e
    (E * x + U / μ ^ 2 * y + U / μ ^ 3 * e) (e / (f - a) + 1 * e / (f - a) ^ 2) bC 1 (1 / (f - a))
    (E + U / μ + bC) (hk j hjl) (hk' j hjl) hdD0 hdD0' (by rw [← hcorr]; exact hCerr)
    (by rw [← hcorr]; exact hbC) hslope hratio hbRatio (by rw [← hcorr]; exact hret)
  rw [hJ]
  exact hmain.trans hfinal

/-- The estimate of the removed groups' effective moment `j` from the baseline record `y₀` and the pilot record
`y₁` (least squares on `l` lags each, correction truncated at `N` terms). -/
noncomputable def removedMomentEstimate (a t c f : ℝ) (n l j N : ℕ)
    (y₀ y₁ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  removedPilotMoment
    (effTapFit a t c (fitSeq (Paper1Revision40b.olsFit n l y₀))
      (fittedDealerRoot a f 1 (fitSeq (Paper1Revision40b.olsFit n l y₀) 0)))
    (effTapFit a t c (fitSeq (Paper1Revision40b.olsFit n l y₁))
      (fittedDealerRoot a f 1 (fitSeq (Paper1Revision40b.olsFit n l y₁) 0)))
    j N a (fittedDealerRoot a f 1 (fitSeq (Paper1Revision40b.olsFit n l y₀) 0))
    (fittedDealerRoot a f 1 (fitSeq (Paper1Revision40b.olsFit n l y₁) 0))

theorem fitSeq_error {l : ℕ} (v taps : EuclideanSpace ℝ (Fin l)) (φ : ℕ → ℝ)
    (htaps : ∀ i : Fin l, taps i = φ i) (e : ℝ) (h : ‖v - taps‖ ≤ e) :
    ∀ k < l, |fitSeq v k - φ k| ≤ e := by
  intro k hk
  have hc := PiLp.norm_apply_le (v - taps) ⟨k, hk⟩
  have e1 : φ k = taps ⟨k, hk⟩ := (htaps ⟨k, hk⟩).symm
  simp only [fitSeq, hk, ↓reduceDIte]
  rw [e1, ← Real.norm_eq_abs]
  exact (by simpa using hc : ‖v ⟨k, hk⟩ - taps ⟨k, hk⟩‖ ≤ ‖v - taps‖).trans h

/-- **Theorem 7.5(iv) (`n:pilot`), the removed groups' effective moments, end to end.** One stationary record of
the pre-restriction equilibrium (root `D`, all groups) and one of the pilot equilibrium (root `D'`, retained
groups), each of length `n`, with **any joint law** `P` having the two exact stationary record laws as marginals.
There is `C` (from Theorem 7.3(iv), Step 1; uniform over finite populations with weights of total at most `U`,
memories in `[0, b]`, roots in `[f, 1]`, effective budgets at most `1 − m`) such that for all large `n`, with
`l = ⌈log n/(2 log(1/b))⌉` lags and `e = C √l n^{-1/2}`: for every moment order `j` and truncation `N` with
`j + N ≤ l` and `N f^{-N} e ≤ 1`, the estimate is within `pilotJ · (N f^{-N} e + (b/f)^N)` of
`∫ r^j h_D dM_R = Σ_{i ∈ R} w_i r_i^j (D − ā)/(D − r_i)`, except with probability `2β`. The constants do not depend
on the number of groups or the spacing of their memories. -/
theorem thm_7_5_iv_removed_moment_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a + t < f) (hfμ : b + μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      0 < Paper1Revision34.fitOrder b n ∧ Paper1Revision34.fitOrder b n < n ∧
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (D D' σ σ' : ℝ)
        (ψ ψ' : ℕ → ℝ),
      0 < σ → 0 < σ' → D ∈ Icc f 1 → D' ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 →
      D' - 1 + dealerImpact a t c D' * finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0 →
      ψ 0 = 1 →
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap s w r D a (dealerImpact a t c D) k * ψ (j - k)) →
      ψ' 0 = 1 →
      (∀ j, ψ' (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap (s.filter fun i => ¬ p i) w r D' a (dealerImpact a t c D') k * ψ' (j - k)) →
      a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m →
      a / D' + (dealerImpact a t c D' / D') *
        finiteStieltjes (s.filter fun i => ¬ p i) (effectiveMass w r D' a) r 1 ≤ 1 - m →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n ψ σ → P.map Prod.snd = recordLaw n ψ' σ' →
      ∀ (j N : ℕ), 1 ≤ N → j + N ≤ Paper1Revision34.fitOrder b n →
        N * (f ^ N)⁻¹ * (C * Real.sqrt (Paper1Revision34.fitOrder b n) * (n : ℝ) ^ (-(1 / 2) : ℝ)) ≤ 1 →
        P.real {y | ¬ |removedMomentEstimate a t c f n (Paper1Revision34.fitOrder b n) j N y.1 y.2 -
            ∑ i ∈ s.filter p, w i * r i ^ j * ((D - a) / (D - r i))| ≤
          pilotJ a t c μ f U * (N * (f ^ N)⁻¹ *
            (C * Real.sqrt (Paper1Revision34.fitOrder b n) * (n : ℝ) ^ (-(1 / 2) : ℝ)) + (b / f) ^ N)} ≤
          2 * β := by
  obtain ⟨C, hC, hev⟩ := Paper1Revision40.equilibrium_tap_error_rate a t c b μ f U m β ha ht hc hb hf1 hf hfμ hμ
    hU hm hβ hβ1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨hl, hln, hrate⟩ := hn
  refine ⟨hl, hln, ?_⟩
  intro ι s p _ w r D D' σ σ' ψ ψ' hσ hσ' hD hD' hUW hw hr hroot hroot' h0 hrec h0' hrec' hbud hbud'
    P _ hP0 hP1 j N hN hjN hsmall
  have hwB : ∀ i ∈ s.filter (fun i => ¬ p i), 0 ≤ w i := fun i hi => hw i (mem_filter.1 hi).1
  have hrB : ∀ i ∈ s.filter (fun i => ¬ p i), r i ∈ Icc 0 b := fun i hi => hr i (mem_filter.1 hi).1
  have hUB : ∑ i ∈ s.filter (fun i => ¬ p i), w i ≤ U :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i hi _ => hw i hi).trans hUW
  have h₀ := hrate s w r D σ ψ hσ hD hUW hw hr h0 hrec hbud
  have h₁ := hrate (s.filter fun i => ¬ p i) w r D' σ' ψ' hσ' hD' hUB hwB hrB h0' hrec' hbud'
  dsimp only at h₀ h₁
  have hpre := (marginal_fst_le P (recordLaw n ψ σ) hP0 _).trans h₀
  have hpost := (marginal_snd_le P (recordLaw n ψ' σ') hP1 _).trans h₁
  have hsqrt0 : 0 ≤ C * Real.sqrt (Paper1Revision34.fitOrder b n) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    positivity
  refine le_trans (measureReal_mono (fun y hy => ?_) (measure_ne_top P _))
    ((measureReal_union_le _ _).trans ((add_le_add hpre hpost).trans_eq (by ring)))
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨g0, g1⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_not] at g0 g1
  apply hy
  unfold removedMomentEstimate
  exact removed_moment_on_event s p w r a t c b μ f U D D' _ _ j N _ _ ha ht hc hb.le hμ hf hfμ hf1 hw hr hUW
    hD hD' hroot hroot' hl hN hjN hsqrt0
    (fitSeq_error _ _ _ (fun i => rfl) _ g0.2) (fitSeq_error _ _ _ (fun i => rfl) _ g1.2) hsmall

end Paper1Revision41
