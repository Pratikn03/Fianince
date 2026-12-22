import Mathlib

/-!
# thm:kinked_level2_bridge — when a kink adds no information

* `bridge_i`  — all cohorts inside the deadband along the path: zero flow and `D_KL = 0`.
* `bridge_ii` — open-loop deterministic probes with all cohorts beyond the deadband on one side:
  `D_KL` of the path laws equals its value without the kink.
* `bridge_iii` — pooled flow, jointly Gaussian: the per-period conditional divergence is at most
  `√(3 min(1, 4 Φ̄(θ/σ_max)))` times its value without the kink.

Divergences are Mathlib's `InformationTheory.klDiv`; path laws are laws of the whole history up to
the horizon.  Part (i) allows arbitrary feedback flows, hence covers the moving-average flows of
the baseline economy.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Real

namespace V77Bridge

/-- `𝒮_θ(z) = sgn(z)(|z| - θ)₊`. -/
noncomputable def S (θ z : ℝ) : ℝ := Real.sign z * max (|z| - θ) 0

lemma S_inside {θ z : ℝ} (h : |z| ≤ θ) : S θ z = 0 := by
  unfold S; rw [max_eq_right (by linarith), mul_zero]

lemma S_above {θ z : ℝ} (hθ : 0 ≤ θ) (h : θ < z) : S θ z = z - θ := by
  have hz : 0 < z := by linarith
  unfold S; rw [Real.sign_of_pos hz, abs_of_pos hz, max_eq_left (by linarith), one_mul]

lemma S_below {θ z : ℝ} (hθ : 0 ≤ θ) (h : z < -θ) : S θ z = z + θ := by
  have hz : z < 0 := by linarith
  unfold S; rw [Real.sign_of_neg hz, abs_of_neg hz, max_eq_left (by linarith)]; ring

lemma S_zero (z : ℝ) : S 0 z = z := by
  unfold S; rw [sub_zero, max_eq_left (abs_nonneg z)]
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

lemma S_eq {θ : ℝ} (hθ : 0 ≤ θ) (z : ℝ) : S θ z = max (z - θ) 0 - max (-z - θ) 0 := by
  rcases le_or_gt |z| θ with h | h
  · have := abs_le.1 h
    rw [S_inside h, max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  · rcases lt_abs.1 h with h1 | h1
    · rw [S_above hθ h1, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
    · rw [S_below hθ (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma S_continuous {θ : ℝ} (hθ : 0 ≤ θ) : Continuous (S θ) := by
  have : S θ = fun z => max (z - θ) 0 - max (-z - θ) 0 := funext (S_eq hθ)
  rw [this]; fun_prop

/-- `𝒮_θ` is 1-Lipschitz. -/
lemma S_lipschitz {θ : ℝ} (hθ : 0 ≤ θ) (u v : ℝ) : |S θ u - S θ v| ≤ |u - v| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this v u (le_of_not_ge huv)
  rw [S_eq hθ, S_eq hθ, abs_of_nonneg (sub_nonneg.2 huv), abs_le]
  constructor <;>
  · rcases max_cases (u - θ) 0 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases max_cases (-u - θ) 0 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases max_cases (v - θ) 0 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases max_cases (-v - θ) 0 with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rw [h1, h2, h3, h4] <;> linarith

/-- Pointwise bound: the thresholded gap is zero unless one flow leaves the deadband. -/
lemma S_pointwise {θ : ℝ} (hθ : 0 ≤ θ) (u v : ℝ) :
    (S θ u - S θ v) ^ 2 ≤ (u - v) ^ 2 * (if θ < max |u| |v| then 1 else 0) := by
  split_ifs with h
  · rw [mul_one, ← sq_abs, ← sq_abs (u - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) (S_lipschitz hθ u v) 2
  · push Not at h
    rw [S_inside ((le_max_left _ _).trans h), S_inside ((le_max_right _ _).trans h)]; simp

/-! ## Path laws -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- History of the pricing error up to `t` (zero afterwards) in the economy
`x_{t+1} = a x_t + κ Σ_i 𝒮_θ(q_i) + ε_t`, where the flow `q i t` may depend on the history. -/
noncomputable def hist (a κ θ : ℝ) (x0 : Ω → ℝ) (ε : ℕ → Ω → ℝ) (q : ι → ℕ → (ℕ → ℝ) → ℝ) :
    ℕ → Ω → ℕ → ℝ
  | 0, ω => Function.update 0 0 (x0 ω)
  | t + 1, ω => Function.update (hist a κ θ x0 ε q t ω) (t + 1)
      (a * hist a κ θ x0 ε q t ω t + κ * ∑ i, S θ (q i t (hist a κ θ x0 ε q t ω)) + ε t ω)

lemma klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- **(i) All cohorts inside the deadband.**  If along almost every path, up to the horizon `T`,
every cohort flow of both populations lies in `[-θ, θ]`, then every thresholded flow is zero and
the divergence between the two path laws is zero.  Flows may be arbitrary feedback rules and the
noise arbitrary. -/
theorem bridge_i [IsProbabilityMeasure P] (a κ θ : ℝ) (x0 : Ω → ℝ) (ε : ℕ → Ω → ℝ)
    (q₁ q₂ : ι → ℕ → (ℕ → ℝ) → ℝ) (T : ℕ)
    (h1 : ∀ᵐ ω ∂P, ∀ i, ∀ t < T, |q₁ i t (hist a κ θ x0 ε q₁ t ω)| ≤ θ)
    (h2 : ∀ᵐ ω ∂P, ∀ i, ∀ t < T, |q₂ i t (hist a κ θ x0 ε q₂ t ω)| ≤ θ) :
    (∀ᵐ ω ∂P, ∀ i, ∀ t < T, S θ (q₁ i t (hist a κ θ x0 ε q₁ t ω)) = 0 ∧
      S θ (q₂ i t (hist a κ θ x0 ε q₂ t ω)) = 0) ∧
    klDiv (P.map (hist a κ θ x0 ε q₁ T)) (P.map (hist a κ θ x0 ε q₂ T)) = 0 := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, h2] with ω a1 a2 i t ht
    exact ⟨S_inside (a1 i t ht), S_inside (a2 i t ht)⟩
  · have hae : hist a κ θ x0 ε q₁ T =ᵐ[P] hist a κ θ x0 ε q₂ T := by
      filter_upwards [h1, h2] with ω a1 a2
      have : ∀ t ≤ T, hist a κ θ x0 ε q₁ t ω = hist a κ θ x0 ε q₂ t ω := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have e := ih (by omega)
          simp only [hist]
          rw [Finset.sum_eq_zero fun i _ => S_inside (a1 i t (by omega)),
            Finset.sum_eq_zero fun i _ => S_inside (a2 i t (by omega)), e]
      exact this T le_rfl
    rw [Measure.map_congr hae, klDiv_self]

/-- Common shift of the whole path when each of the `K` flows is lowered by `σθ`, `σ = ±1`. -/
noncomputable def shift (a κ c : ℝ) : ℕ → ℕ → ℝ
  | 0 => 0
  | t + 1 => Function.update (shift a κ c t) (t + 1) (a * shift a κ c t t - κ * c)

lemma hist_shift (a κ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (x0 : Ω → ℝ) (ε : ℕ → Ω → ℝ) (p : ι → ℕ → ℝ)
    (σ : ℝ) (T : ℕ) (hp : ∀ i, ∀ t < T, S θ (p i t) = p i t - σ * θ) (ω : Ω) :
    ∀ t ≤ T, hist a κ θ x0 ε (fun i t _ => p i t) t ω =
      hist a κ 0 x0 ε (fun i t _ => p i t) t ω + shift a κ (Fintype.card ι * (σ * θ)) t := by
  intro t
  induction t with
  | zero => intro _; simp [hist, shift]
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    simp only [hist, shift]
    rw [e]
    simp only [S_zero]
    rw [Finset.sum_congr rfl fun i _ => hp i t (by omega), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    funext n
    rcases eq_or_ne n (t + 1) with rfl | hn
    · simp only [Function.update_self, Pi.add_apply]; ring
    · simp only [Function.update_of_ne hn, Pi.add_apply]

lemma hist_measurable (a κ θ : ℝ) {x0 : Ω → ℝ} (hx : Measurable x0) {ε : ℕ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (p : ι → ℕ → ℝ) (t : ℕ) :
    Measurable (hist a κ θ x0 ε (fun i t _ => p i t) t) := by
  induction t with
  | zero =>
    rw [measurable_pi_iff]; intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [hist] using hx
    · simp [hist, Function.update_of_ne hn]
  | succ t ih =>
    rw [measurable_pi_iff] at ih ⊢; intro n
    rcases eq_or_ne n (t + 1) with rfl | hn
    · simp only [hist, Function.update_self]
      exact (((ih t).const_mul a).add_const _).add (hε t)
    · simp only [hist, Function.update_of_ne hn]; exact ih n

/-- **(ii) All cohorts beyond the deadband, open loop.**  Deterministic probe flows with either
`p > θ` for all cohorts, dates and both populations, or `p < -θ` for all: the kink shifts both
path laws by the same vector, so the divergence equals its value at `θ = 0`. -/
theorem bridge_ii [IsProbabilityMeasure P] (a κ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) {x0 : Ω → ℝ}
    (hx : Measurable x0) {ε : ℕ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (p₁ p₂ : ι → ℕ → ℝ) (T : ℕ)
    (h : (∀ i, ∀ t < T, θ < p₁ i t ∧ θ < p₂ i t) ∨ (∀ i, ∀ t < T, p₁ i t < -θ ∧ p₂ i t < -θ)) :
    klDiv (P.map (hist a κ θ x0 ε (fun i t _ => p₁ i t) T))
        (P.map (hist a κ θ x0 ε (fun i t _ => p₂ i t) T)) =
      klDiv (P.map (hist a κ 0 x0 ε (fun i t _ => p₁ i t) T))
        (P.map (hist a κ 0 x0 ε (fun i t _ => p₂ i t) T)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ i, ∀ t < T, S θ (p₁ i t) = p₁ i t - σ * θ ∧
      S θ (p₂ i t) = p₂ i t - σ * θ := by
    rcases h with h | h
    · exact ⟨1, fun i t ht => ⟨by rw [S_above hθ (h i t ht).1, one_mul],
        by rw [S_above hθ (h i t ht).2, one_mul]⟩⟩
    · exact ⟨-1, fun i t ht => ⟨by rw [S_below hθ (h i t ht).1]; ring,
        by rw [S_below hθ (h i t ht).2]; ring⟩⟩
  set d := shift a κ (Fintype.card ι * (σ * θ)) T
  have key : ∀ p : ι → ℕ → ℝ, (∀ i, ∀ t < T, S θ (p i t) = p i t - σ * θ) →
      P.map (hist a κ θ x0 ε (fun i t _ => p i t) T) =
        (P.map (hist a κ 0 x0 ε (fun i t _ => p i t) T)).map (MeasurableEquiv.addRight d) := by
    intro p hp
    rw [Measure.map_map (MeasurableEquiv.addRight d).measurable (hist_measurable a κ 0 hx hε p T)]
    congr 1; funext ω
    exact hist_shift a κ hθ x0 ε p σ T hp ω T le_rfl
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := P)
    (hist_measurable a κ 0 hx hε p₁ T).aemeasurable).2 inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := P)
    (hist_measurable a κ 0 hx hε p₂ T).aemeasurable).2 inferInstance
  rw [key p₁ fun i t ht => (hσ i t ht).1, key p₂ fun i t ht => (hσ i t ht).2, klDiv_map_equiv]

/-! ## Gaussian facts -/

/-- `D(N(m₁,v) ‖ N(m₂,v)) = (m₁-m₂)²/(2v)`. -/
theorem klDiv_gaussian (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (klDiv (gaussianReal m₁ v) (gaussianReal m₂ v)).toReal = (m₁ - m₂) ^ 2 / (2 * v) := by
  set G1 := gaussianReal m₁ v
  set G2 := gaussianReal m₂ v
  have h1 : G1 ≪ volume := gaussianReal_absolutelyContinuous _ hv
  have h2 : (volume : Measure ℝ) ≪ G2 := gaussianReal_absolutelyContinuous' _ hv
  have h12 : G1 ≪ G2 := h1.trans h2
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hr : ∀ᵐ x ∂G1, llr G1 G2 x = (m₁ - m₂) / v * x + (m₂ ^ 2 - m₁ ^ 2) / (2 * v) := by
    have a1 := h1.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume) h12)
    have a2 := h1.ae_le (rnDeriv_gaussianReal m₁ v)
    have a3 := h1.ae_le (rnDeriv_gaussianReal m₂ v)
    filter_upwards [a1, a2, a3] with x b1 b2 b3
    rw [Pi.mul_apply, b2, b3] at b1
    unfold llr
    have hp1 : 0 < gaussianPDFReal m₁ v x := gaussianPDFReal_pos _ _ _ hv
    have hp2 : 0 < gaussianPDFReal m₂ v x := gaussianPDFReal_pos _ _ _ hv
    have b4 : (G1.rnDeriv G2 x).toReal * gaussianPDFReal m₂ v x = gaussianPDFReal m₁ v x := by
      have := congrArg ENNReal.toReal b1
      rw [ENNReal.toReal_mul] at this
      simpa [gaussianPDF, ENNReal.toReal_ofReal hp1.le, ENNReal.toReal_ofReal hp2.le] using this
    rw [eq_div_of_mul_eq hp2.ne' b4, Real.log_div hp1.ne' hp2.ne']
    unfold gaussianPDFReal
    have hs : (√(2 * π * v))⁻¹ ≠ 0 := by positivity
    rw [Real.log_mul hs (Real.exp_ne_zero _), Real.log_mul hs (Real.exp_ne_zero _), Real.log_exp,
      Real.log_exp]
    field_simp; ring
  rw [toReal_klDiv_of_measure_eq h12 (by simp [G1, G2]), integral_congr_ae hr]
  have hid : Integrable (fun x : ℝ => x) G1 := by
    have := (memLp_id_gaussianReal (μ := m₁) (v := v) 1).integrable le_rfl
    exact this
  rw [integral_add (hid.const_mul _) (integrable_const _), integral_const_mul]
  have : ∫ x, x ∂G1 = m₁ := integral_id_gaussianReal
  rw [this]; simp; field_simp; ring

/-- Fourth moment of a centred Gaussian: `3v²`. -/
theorem fourth_moment (v : ℝ≥0) : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have std : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    have h1 : ∀ x : ℝ, (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ 4 =
        (√(2 * π))⁻¹ * (|x| ^ (4 : ℝ) * Real.exp (-(1 / 2) * |x| ^ (2 : ℝ))) := fun x => by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, sq_abs, show |x| ^ 4 = x ^ 4 from Even.pow_abs ⟨2, rfl⟩ x]
      push_cast
      rw [show -(1 / 2) * x ^ 2 = -x ^ 2 / 2 by ring]; ring
    simp only [h1]
    rw [integral_const_mul, integral_comp_abs (f := fun y => y ^ (4 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))),
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
    have hG : Real.Gamma ((4 + 1) / 2) = 3 / 4 * √π := by
      rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have hP : ((1 : ℝ) / 2) ^ (-(4 + 1) / 2 : ℝ) = 4 * √2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(4 + 1) / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        ← Real.sqrt_eq_rpow]
      norm_num
    rw [hG, hP, Real.sqrt_mul (by norm_num)]
    have : 0 < √2 := by positivity
    have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have e : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [h]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.2]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, std]
  have : √(v : ℝ) ^ 4 = (v : ℝ) ^ 2 := by
    have h2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.2
    calc √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [h2]
  rw [this]; ring

/-- Upper tail of the standard normal, `Φ̄(z)`. -/
noncomputable def Phibar (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi z)

/-- `P(|X| > θ) ≤ 2 Φ̄(θ/σ_max)` for `X ~ N(0, v)`, `√v ≤ σ_max`. -/
lemma tail_le {v : ℝ≥0} {θ σm : ℝ} (hθ : 0 ≤ θ) (hσ : 0 < σm) (hv : √(v : ℝ) ≤ σm) :
    (gaussianReal 0 v).real {x | θ < |x|} ≤ 2 * Phibar (θ / σm) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have e : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [h]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.2]
  have hm : MeasurableSet {x : ℝ | θ < |x|} := measurableSet_lt measurable_const measurable_abs
  rw [e, map_measureReal_apply (by fun_prop) hm]
  have hsub : (√(v : ℝ) * ·) ⁻¹' {x : ℝ | θ < |x|} ⊆ Ioi (θ / σm) ∪ Iio (-(θ / σm)) := by
    intro x hx
    have hx' : θ < |√(v : ℝ) * x| := hx
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hx'
    have h1 : θ / σm < |x| := by
      rw [div_lt_iff₀ hσ]
      calc θ < √(v : ℝ) * |x| := hx'
        _ ≤ σm * |x| := by gcongr
        _ = _ := mul_comm _ _
    rcases lt_abs.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (by show x < _; linarith)
  have hneg : (gaussianReal 0 1).real (Iio (-(θ / σm))) = Phibar (θ / σm) := by
    have h3 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg]; simp
    unfold Phibar
    conv_rhs => rw [← h3]
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1; ext x; simp [neg_lt]
  calc _ ≤ (gaussianReal 0 1).real (Ioi (θ / σm) ∪ Iio (-(θ / σm))) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ = _ := by rw [hneg]; unfold Phibar; ring

/-! ## (iii) -/

/-- Per-period conditional divergence of the transitions
`N(m + κ 𝒮_θ(Q⁽ʲ⁾), σ²)`, averaged over the state; `m = a x_{t-1}` is common. -/
noncomputable def dKL (P : Measure Ω) (κ : ℝ) (v : ℝ≥0) (m Q₁ Q₂ : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, (klDiv (gaussianReal (m ω + κ * S θ (Q₁ ω)) v)
    (gaussianReal (m ω + κ * S θ (Q₂ ω)) v)).toReal ∂P

/-- **(iii) Pooled flow.** -/
theorem bridge_iii [IsProbabilityMeasure P] {Q₁ Q₂ : Ω → ℝ} (m : Ω → ℝ) (κ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hG : HasGaussianLaw (fun ω => (Q₁ ω, Q₂ ω)) P)
    (h1 : ∫ ω, Q₁ ω ∂P = 0) (h2 : ∫ ω, Q₂ ω ∂P = 0) {σm : ℝ}
    (hσm : σm = max (√Var[Q₁; P]) (√Var[Q₂; P])) (hσ : 0 < σm) {θ : ℝ} (hθ : 0 ≤ θ) :
    dKL P κ v m Q₁ Q₂ θ ≤
      √(3 * min 1 (4 * Phibar (θ / σm))) * dKL P κ v m Q₁ Q₂ 0 := by
  have g1 : HasGaussianLaw Q₁ P := hG.fst
  have g2 : HasGaussianLaw Q₂ P := hG.snd
  have gd : HasGaussianLaw (fun ω => Q₁ ω - Q₂ ω) P := hG.sub
  have a1 := g1.aemeasurable
  have a2 := g2.aemeasurable
  have e1 : P.map Q₁ = gaussianReal 0 Var[Q₁; P].toNNReal := by rw [g1.map_eq_gaussianReal, h1]
  have e2 : P.map Q₂ = gaussianReal 0 Var[Q₂; P].toNNReal := by rw [g2.map_eq_gaussianReal, h2]
  have i1 : Integrable Q₁ P := g1.memLp_two.integrable (by norm_num)
  have i2 : Integrable Q₂ P := g2.memLp_two.integrable (by norm_num)
  have hdm : ∫ ω, (Q₁ ω - Q₂ ω) ∂P = 0 := by rw [integral_sub i1 i2, h1, h2, sub_zero]
  set V := Var[fun ω => Q₁ ω - Q₂ ω; P]
  have hV : 0 ≤ V := variance_nonneg _ _
  have ed : P.map (fun ω => Q₁ ω - Q₂ ω) = gaussianReal 0 V.toNNReal := by
    rw [gd.map_eq_gaussianReal, hdm]
  have hd2 : ∫ ω, (Q₁ ω - Q₂ ω) ^ 2 ∂P = V :=
    (variance_of_integral_eq_zero gd.aemeasurable hdm).symm
  have hd4 : ∫ ω, (Q₁ ω - Q₂ ω) ^ 4 ∂P = 3 * V ^ 2 := by
    have := fourth_moment V.toNNReal
    rw [← ed, integral_map gd.aemeasurable (by fun_prop), Real.coe_toNNReal _ hV] at this
    exact this
  have hdL4 : MemLp (fun ω => Q₁ ω - Q₂ ω) 4 P := gd.memLp (by norm_num)
  have hdL2 : MemLp (fun ω => Q₁ ω - Q₂ ω) 2 P := gd.memLp_two
  have hI2 : Integrable (fun ω => (Q₁ ω - Q₂ ω) ^ 2) P := hdL2.integrable_sq
  have hI4 : Integrable (fun ω => (Q₁ ω - Q₂ ω) ^ 4) P := by
    have := hdL4.integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    show |Q₁ ω - Q₂ ω| ^ 4 = _
    exact Even.pow_abs ⟨2, rfl⟩ _
  -- the exit event
  have mθ : ∀ Q : Ω → ℝ, AEMeasurable Q P → NullMeasurableSet {ω | θ < |Q ω|} P := fun Q hQ =>
    nullMeasurableSet_lt aemeasurable_const hQ.abs
  set E : Set Ω := {ω | θ < max |Q₁ ω| |Q₂ ω|}
  have hE : NullMeasurableSet E P := nullMeasurableSet_lt aemeasurable_const (a1.abs.max a2.abs)
  have htail : ∀ (Q : Ω → ℝ), AEMeasurable Q P → P.map Q = gaussianReal 0 Var[Q; P].toNNReal →
      √Var[Q; P] ≤ σm → P.real {ω | θ < |Q ω|} ≤ 2 * Phibar (θ / σm) := by
    intro Q hQ hlaw hle
    have hm : MeasurableSet {x : ℝ | θ < |x|} := measurableSet_lt measurable_const measurable_abs
    have := tail_le (v := Var[Q; P].toNNReal) hθ hσ
      (by rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; exact hle)
    rw [← hlaw, measureReal_def, Measure.map_apply_of_aemeasurable hQ hm] at this
    exact this
  have hPE : P.real E ≤ min 1 (4 * Phibar (θ / σm)) := by
    refine le_min measureReal_le_one ?_
    have hsub : E ⊆ {ω | θ < |Q₁ ω|} ∪ {ω | θ < |Q₂ ω|} := fun ω hω => by
      have h : θ < max |Q₁ ω| |Q₂ ω| := hω
      exact lt_max_iff.1 h
    calc _ ≤ P.real ({ω | θ < |Q₁ ω|} ∪ {ω | θ < |Q₂ ω|}) := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * Phibar (θ / σm) + 2 * Phibar (θ / σm) :=
          add_le_add (htail _ a1 e1 (hσm ▸ le_max_left _ _)) (htail _ a2 e2 (hσm ▸ le_max_right _ _))
      _ = _ := by ring
  -- Cauchy–Schwarz
  have hiE : Integrable (E.indicator fun _ => (1 : ℝ)) P := (integrable_const _).indicator₀ hE
  have hCS : ∫ ω, (Q₁ ω - Q₂ ω) ^ 2 * E.indicator (fun _ => 1) ω ∂P ≤ √(3 * P.real E) * V := by
    have hf : MemLp (fun ω => (Q₁ ω - Q₂ ω) ^ 2) 2 P := by
      rw [memLp_two_iff_integrable_sq hI2.aestronglyMeasurable]
      exact hI4.congr (Eventually.of_forall fun ω => by ring)
    have hg : MemLp (E.indicator fun _ => (1 : ℝ)) 2 P := by
      rw [memLp_two_iff_integrable_sq hiE.aestronglyMeasurable]
      refine hiE.congr (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ E <;> simp [h]
    have hfn : 0 ≤ᵐ[P] fun ω => (Q₁ ω - Q₂ ω) ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
    have hgn : 0 ≤ᵐ[P] E.indicator fun _ => (1 : ℝ) :=
      Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two) hfn hgn
      (by simpa using hf) (by simpa using hg)
    refine this.trans (le_of_eq ?_)
    have c1 : ∫ ω, ((Q₁ ω - Q₂ ω) ^ 2) ^ (2 : ℝ) ∂P = 3 * V ^ 2 := by
      rw [← hd4]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Real.rpow_two]; ring
    have c2 : ∫ ω, (E.indicator (fun _ => (1 : ℝ)) ω) ^ (2 : ℝ) ∂P = P.real E := by
      rw [integral_congr_ae (g := E.indicator fun _ => (1 : ℝ)) (Eventually.of_forall fun ω => by
        by_cases h : ω ∈ E <;> simp [h]), integral_indicator₀ hE]; simp
    rw [c1, c2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hV, Real.sqrt_mul (by norm_num)]
    ring
  -- assemble
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hform : ∀ θ', dKL P κ v m Q₁ Q₂ θ' =
      κ ^ 2 / (2 * v) * ∫ ω, (S θ' (Q₁ ω) - S θ' (Q₂ ω)) ^ 2 ∂P := fun θ' => by
    unfold dKL
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [klDiv_gaussian _ _ hv]; ring
  rw [hform θ, hform 0]
  simp only [S_zero]
  rw [hd2]
  have hstep : ∫ ω, (S θ (Q₁ ω) - S θ (Q₂ ω)) ^ 2 ∂P ≤
      ∫ ω, (Q₁ ω - Q₂ ω) ^ 2 * E.indicator (fun _ => 1) ω ∂P := by
    have hbd : ∀ ω, (Q₁ ω - Q₂ ω) ^ 2 * E.indicator (fun _ => 1) ω ≤ (Q₁ ω - Q₂ ω) ^ 2 := fun ω => by
      by_cases h : ω ∈ E
      · simp [h]
      · simp only [h, not_false_eq_true, indicator_of_notMem, mul_zero]; positivity
    have hint : Integrable (fun ω => (Q₁ ω - Q₂ ω) ^ 2 * E.indicator (fun _ => 1) ω) P := by
      have := hI2.indicator₀ hE
      refine this.congr (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ E <;> simp [h]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hint
      (Eventually.of_forall fun ω => ?_)
    have := S_pointwise hθ (Q₁ ω) (Q₂ ω)
    refine this.trans (le_of_eq ?_)
    show _ = (Q₁ ω - Q₂ ω) ^ 2 * E.indicator (fun _ => 1) ω
    by_cases h : θ < max |Q₁ ω| |Q₂ ω|
    · rw [indicator_of_mem (show ω ∈ E from h)]; simp [h]
    · rw [indicator_of_notMem (show ω ∉ E from h)]; simp [h]
  calc _ ≤ κ ^ 2 / (2 * v) * (√(3 * P.real E) * V) := by gcongr; exact hstep.trans hCS
    _ ≤ κ ^ 2 / (2 * v) * (√(3 * min 1 (4 * Phibar (θ / σm))) * V) := by gcongr
    _ = _ := by ring

end V77Bridge
