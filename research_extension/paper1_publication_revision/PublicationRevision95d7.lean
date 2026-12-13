import PublicationRevision95d6

/-!
# Paper 1, Revision 95D, part 7: Proposition T15.1, rules that respond to a charge or a tax

The moments `V_i`, `D_i` are those of the stationary law of the loop with scales `q` (`momV`, `momD`, tied to the
process by `moments_of_law`). A self-consistent equilibrium solves the fixed-point problem of Section T15. Its
existence is proved without Brouwer's theorem: raising feedback lowers `D_i/V_i` (`elasticity_antitone`), so the map
of scales is monotone and has a fixed point by Tarski's argument.

* `appendix_T15_1_i_exists`, `appendix_T15_1_i`: existence; retentions in `(0,1)` and `a < S_ν < S_0`.
* `appendix_T15_1_ii_*`: the response is not identified, for a charge and for a tax, in both readings.
* `appendix_T15_1_iii`, `appendix_T15_1_iv`, `appendix_T15_1_iv_limit`, `appendix_T15_1_v`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)
open Paper1Revision40 (passiveAR kernelTap)
open Paper1Revision41 (passiveBudgetFit)
open Paper1Revision84 (GaussianShocks errorRecord)
open Paper1Revision85 (StationaryLoop LoopPath)
open Paper1Revision86 (PassiveProcess)

universe u v

/-! ### The moments of the stationary law -/

section Moments

variable {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}

/-- `V_i`, the stationary variance of the signal of class `i`, at news variance `v`. -/
noncomputable def momV (a κ : ℝ) (q r : ι → ℝ) (v : ℝ) (i : ι) : ℝ := v*acov (smoothResponse a κ q r (r i)) 0

/-- `D_i`, the stationary variance of the one-period change of the signal of class `i`. -/
noncomputable def momD (a κ : ℝ) (q r : ι → ℝ) (v : ℝ) (i : ι) : ℝ :=
  2*v*(acov (smoothResponse a κ q r (r i)) 0-acov (smoothResponse a κ q r (r i)) 1)

/-- The defined moments are the variances of the signals in every stationary solution of the loop. -/
theorem moments_of_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ}
    {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (h : PositiveLoop a κ q r) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (i : ι) (t : ℤ) :
    Var[y i t; P] = momV a κ q r v i ∧ Var[fun ω => y i t ω-y i (t-1) ω; P] = momD a κ q r v i := by
  have hw := he.whiteNoise
  set g := smoothResponse a κ q r (r i)
  have hg : Summable fun m => ‖g m‖ := h.smooth_summable i
  have hY (t : ℤ) := (stationary_filters h he hp t).2 i
  have hmem (t : ℤ) : MemLp (y i t) 2 P := StationaryLoop.memy' hp i t
  have hmean (t : ℤ) : ∫ ω, y i t ω ∂P = 0 := by
    have h1 : inner ℝ ((memLp_const (1:ℝ)).toLp fun _ : Ω => (1:ℝ) : Lp ℝ 2 P) ((hmem t).toLp (y i t)) = 0 := by
      rw [hY t]; unfold filt
      rw [inner_tsum_right _ (filt_summable hw.norm_le hg t)]
      refine (tsum_congr fun m => ?_).trans tsum_zero
      rw [inner_smul_right, inner_toLp]; simp [he.mean]
    rw [inner_toLp] at h1; simpa using h1
  have hin (s t : ℤ) : ∫ ω, y i s ω*y i t ω ∂P = v*acov g (t-s).natAbs := by
    rw [← inner_toLp (hmem s) (hmem t), hY s, hY t]; exact inner_filt_natAbs hw hg s t
  have hint (s t : ℤ) : Integrable (fun ω => y i s ω*y i t ω) P := (hmem s).integrable_mul (hmem t)
  constructor
  · rw [variance_eq_integral (hmem t).aestronglyMeasurable.aemeasurable, hmean]
    have := hin t t
    simp only [sub_self, Int.natAbs_zero] at this
    unfold momV
    rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => by simp only [sub_zero, pow_two])
  · rw [variance_eq_integral (X := fun ω => y i t ω-y i (t-1) ω)
        ((hmem t).sub (hmem (t-1))).aestronglyMeasurable.aemeasurable,
      integral_sub ((hmem t).integrable one_le_two) ((hmem (t-1)).integrable one_le_two), hmean, hmean]
    have e1 : (fun ω => (y i t ω-y i (t-1) ω-(0-0))^2) =
        fun ω => y i t ω*y i t ω+y i (t-1) ω*y i (t-1) ω-2*(y i t ω*y i (t-1) ω) := by funext ω; ring
    have i1 : Integrable (fun ω => y i t ω*y i t ω+y i (t-1) ω*y i (t-1) ω) P := (hint _ _).add (hint _ _)
    rw [e1, integral_sub i1 ((hint _ _).const_mul 2), integral_add (hint _ _) (hint _ _),
      integral_const_mul, hin, hin, hin, sub_self, sub_self, show t-1-t = -1 by ring]
    unfold momD
    simp only [Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_one]; ring

theorem PositiveLoop.mom_bounds (h : PositiveLoop a κ q r) {v : ℝ} (hv : 0 < v) (i : ι) :
    0 < momV a κ q r v i ∧ 0 < momD a κ q r v i ∧ momD a κ q r v i ≤ 4*momV a κ q r v i := by
  set g := smoothResponse a κ q r (r i)
  have hg : Summable fun m => ‖g m‖ := h.smooth_summable i
  have hr : 0 < 1-r i := by linarith [(h.memory i).2]
  have g0 : g 0 = 1-r i := by
    change conv (expWeights (r i)) (minuteResponse a κ q r) 0 = _
    rw [expSmooth_zero]; unfold minuteResponse; rw [causalInverse_zero, mul_one]
  have hsq : Summable fun m => g m*g m := by simpa using summable_shift_mul hg hg 0
  have hA0 : (1-r i)^2 ≤ acov g 0 := by
    unfold acov; simp only [add_zero]
    have := hsq.le_tsum 0 fun m _ => mul_self_nonneg _
    rwa [g0, ← pow_two] at this
  have hD : (1-r i)^2 ≤ 2*(acov g 0-acov g 1) := by
    obtain ⟨e, he⟩ := whiteNoise_exists
    have h1 : inner ℝ (e 0) (filt e g 0-filt e g (-1)) = 1-r i := by
      rw [inner_sub_right, filter_orth he hg 0 (-1) (by norm_num), sub_zero]
      unfold filt
      rw [inner_tsum_right _ (filt_summable he.norm_le hg 0), tsum_eq_single 0]
      · rw [inner_smul_right, he, ite_eq_left (by simp), mul_one, g0]
      · intro m hm; rw [inner_smul_right, he, ite_eq_right (by omega), mul_zero]
    have h2 : ‖filt e g 0-filt e g (-1)‖^2 = 2*(acov g 0-acov g 1) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_filt_natAbs he hg]
      simp only [sub_self, Int.natAbs_zero, sub_zero, Int.natAbs_neg, Int.natAbs_one, sub_neg_eq_add, zero_add]; ring
    have h3 : ‖e 0‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, he]; simp
    have h4 := abs_real_inner_le_norm (e 0) (filt e g 0-filt e g (-1))
    rw [h1, abs_of_pos hr] at h4
    calc (1-r i)^2 ≤ (‖e 0‖*‖filt e g 0-filt e g (-1)‖)^2 := pow_le_pow_left₀ hr.le h4 2
      _ = _ := by rw [mul_pow, h3, one_mul, h2]
  have hA1 := abs_le.mp (acov_le_zero hg 1)
  have hp : 0 < (1-r i)^2 := by positivity
  unfold momV momD
  refine ⟨mul_pos hv (by linarith), ?_, ?_⟩
  · rw [show 2*v*(acov g 0-acov g 1) = v*(2*(acov g 0-acov g 1)) by ring]; exact mul_pos hv (by linarith)
  · nlinarith [hA1.1]

/-- The response after nonnegative feedback has been added is a nonnegative average of the old response. -/
theorem response_factor {φ φ' : ℕ → ℝ} (hφ : ∀ j, 0 ≤ φ j) (hle : ∀ j, φ j ≤ φ' j)
    (hs : Summable fun m => ‖causalInverse φ' m‖) :
    ∃ p : ℕ → ℝ, (∀ m, 0 ≤ p m) ∧ (Summable fun m => ‖p m‖) ∧ causalInverse φ' = conv p (causalInverse φ) := by
  have hcpos {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (m : ℕ) : 0 ≤ causalInverse f m := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero => rw [causalInverse_zero]; exact zero_le_one
      | succ m =>
        rw [causalInverse_rec]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (ih (m-k) (by omega))
  set ψ := causalInverse φ
  set δ : ℕ → ℝ := fun j => φ' j-φ j
  set p := causalInverse (conv δ ψ)
  have hp : ∀ m, 0 ≤ p m := hcpos (conv_nonneg (fun j => sub_nonneg.mpr (hle j)) (hcpos hφ))
  have hfac : causalInverse φ' = conv p ψ := by
    apply mk_injective
    rw [mk_conv]
    have e1 := mk_causalInverse φ
    have e2 := mk_causalInverse φ'
    have e3 := mk_causalInverse (conv δ ψ)
    rw [mk_conv] at e3
    have e4 : PowerSeries.mk φ' = PowerSeries.mk φ+PowerSeries.mk δ := by ext n; simp [δ]
    have e5 : (1-PowerSeries.X*PowerSeries.mk φ')*(PowerSeries.mk p*PowerSeries.mk ψ) = 1 := by
      rw [e4]
      calc _ = PowerSeries.mk p*((1-PowerSeries.X*PowerSeries.mk φ)*PowerSeries.mk ψ)-
            PowerSeries.X*(PowerSeries.mk δ*PowerSeries.mk ψ)*PowerSeries.mk p := by ring
        _ = (1-PowerSeries.X*(PowerSeries.mk δ*PowerSeries.mk ψ))*PowerSeries.mk p := by rw [e1]; ring
        _ = 1 := e3
    calc PowerSeries.mk (causalInverse φ') = PowerSeries.mk (causalInverse φ')*
            ((1-PowerSeries.X*PowerSeries.mk φ')*(PowerSeries.mk p*PowerSeries.mk ψ)) := by rw [e5, mul_one]
      _ = ((1-PowerSeries.X*PowerSeries.mk φ')*PowerSeries.mk (causalInverse φ'))*
            (PowerSeries.mk p*PowerSeries.mk ψ) := by ring
      _ = _ := by rw [e2, one_mul]
  refine ⟨p, hp, hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_, hfac⟩
  rw [hfac, Real.norm_of_nonneg (hp m), Real.norm_of_nonneg (conv_nonneg hp (hcpos hφ) m)]
  unfold conv
  have h1 : p m*ψ (m-m) ≤ ∑ k ∈ Finset.range (m+1), p k*ψ (m-k) :=
    Finset.single_le_sum (f := fun k => p k*ψ (m-k)) (fun k _ => mul_nonneg (hp k) (hcpos hφ _)) (by simp)
  rwa [Nat.sub_self, show ψ 0 = 1 from causalInverse_zero _, mul_one] at h1

/-- **More feedback, smaller relative adjustment.** `D_i/V_i` does not rise when the contributions of the classes
rise. -/
theorem elasticity_antitone {q' : ι → ℝ} (h : PositiveLoop a κ q r) (h' : PositiveLoop a κ q' r)
    (hle : ∀ i, κ*q i ≤ κ*q' i) {v : ℝ} (hv : 0 < v) (i : ι) :
    momD a κ q' r v i/momV a κ q' r v i ≤ momD a κ q r v i/momV a κ q r v i := by
  have hφ (j : ℕ) : 0 ≤ minuteTap a κ q r j := by
    rw [minuteTap_eq_unit]
    exact Paper1Revision40.passive_ar_nonneg _ _ _ _ _ h.carry zero_le_one
      (fun i _ => mul_nonneg (h.weight i) (by linarith [(h.memory i).2])) (fun i _ => (h.memory i).1) j
  have hφle (j : ℕ) : minuteTap a κ q r j ≤ minuteTap a κ q' r j := by
    rw [minuteTap_eq_unit, minuteTap_eq_unit]
    unfold passiveAR kernelTap
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) zero_le_one)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle i) (by linarith [(h.memory i).2]))
      (pow_nonneg (h.memory i).1 _)
  obtain ⟨p, hp0, hp, hfac⟩ := response_factor hφ hφle h'.response_summable
  have h1 := autocorrelation_mono (h.memory i).1 (h.memory i).2 h.response_summable h.response_nonneg h.response_convex
    hp hp0
  have h2 : conv (expWeights (r i)) (conv p (minuteResponse a κ q r)) = smoothResponse a κ q' r (r i) := by
    unfold smoothResponse; congr 1; exact hfac.symm
  rw [h2] at h1
  have hV := (h.mom_bounds hv i).1
  have hV' := (h'.mom_bounds hv i).1
  rw [div_le_div_iff₀ hV' hV]
  unfold momD momV
  unfold smoothResponse at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*v*v)]

end Moments

/-! ### The desk -/

section Desk

/-- Perceived surplus per date at scale `q`, with `T = √(2 D/π)`. -/
noncomputable def deskSurplus (β b τ ν V D q : ℝ) : ℝ := (β*V-τ*Real.sqrt (2*D/Real.pi))*q-1/2*(b*V+ν*D)*q^2

/-- The scale the desk chooses. -/
noncomputable def deskScale (β b τ ν V D : ℝ) : ℝ := max (β*V-τ*Real.sqrt (2*D/Real.pi)) 0/(b*V+ν*D)

/-- The scale is the only maximizer of the perceived surplus on `q ≥ 0`. -/
theorem deskScale_optimal (β b τ ν V D : ℝ) (hden : 0 < b*V+ν*D) :
    0 ≤ deskScale β b τ ν V D ∧
      ∀ q, 0 ≤ q → deskSurplus β b τ ν V D q ≤ deskSurplus β b τ ν V D (deskScale β b τ ν V D) ∧
      (deskSurplus β b τ ν V D q = deskSurplus β b τ ν V D (deskScale β b τ ν V D) → q = deskScale β b τ ν V D) := by
  unfold deskSurplus deskScale
  set A := β*V-τ*Real.sqrt (2*D/Real.pi)
  set B := b*V+ν*D
  have hs0 : 0 ≤ max A 0/B := div_nonneg (le_max_right _ _) hden.le
  refine ⟨hs0, fun q hq => ?_⟩
  have key : A*(max A 0/B)-1/2*B*(max A 0/B)^2-(A*q-1/2*B*q^2) =
      1/2*B*(q-max A 0/B)^2+(max A 0-A)*q := by
    rcases le_total 0 A with h | h
    · rw [max_eq_left h]; field_simp; ring
    · rw [max_eq_right h]; ring
  have h1 : 0 ≤ (max A 0-A)*q := mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) hq
  have h2 : 0 ≤ 1/2*B*(q-max A 0/B)^2 := by positivity
  refine ⟨by linarith, fun h => ?_⟩
  have h3 : 1/2*B*(q-max A 0/B)^2 = 0 := by linarith
  have h4 : (q-max A 0/B)^2 = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exfalso; linarith
    · exact h
  linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h4]

theorem deskScale_prepolicy (β b V D : ℝ) (hβ : 0 ≤ β) (hV : 0 < V) : deskScale β b 0 0 V D = β/b := by
  unfold deskScale
  rw [zero_mul, zero_mul, sub_zero, add_zero, max_eq_left (by positivity), mul_div_mul_right _ _ hV.ne']

/-- The retention under a charge is `1/(1 + ν e)` with `e = D/(b V)`. -/
theorem deskScale_charge (β b ν V D : ℝ) (hβ : 0 < β) (hb : 0 < b) (hν : 0 ≤ ν) (hV : 0 < V) (hD : 0 < D) :
    deskScale β b 0 ν V D = 1/(1+ν*(D/(b*V)))*(β/b) := by
  unfold deskScale
  rw [zero_mul, sub_zero, max_eq_left (by positivity)]
  field_simp

/-- The retention under a tax is `(1 - τ T/(β V))₊`. -/
theorem deskScale_tax (β b τ V D : ℝ) (hβ : 0 < β) (hb : 0 < b) (hV : 0 < V) :
    deskScale β b τ 0 V D = max (1-τ*Real.sqrt (2*D/Real.pi)/(β*V)) 0*(β/b) := by
  unfold deskScale
  have h1 : 1-τ*Real.sqrt (2*D/Real.pi)/(β*V) = (β*V-τ*Real.sqrt (2*D/Real.pi))/(β*V) := by field_simp
  rw [h1, zero_mul, add_zero]
  have hβV : 0 < β*V := by positivity
  rcases le_total 0 (β*V-τ*Real.sqrt (2*D/Real.pi)) with h | h
  · rw [max_eq_left h, max_eq_left (div_nonneg h hβV.le)]; field_simp
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hβV.le)]; simp

end Desk

/-! ### Proposition T15.1 -/

section Lucas

variable {ι : Type*} [Fintype ι]

/-- The setting: fixed `(a, κ, σ²)`, memory rates and pre-policy scales with budget `S₀ < 1`. -/
structure LucasSetting (a κ v : ℝ) (q0 r : ι → ℝ) : Prop where
  carry : a ∈ Ico (0:ℝ) 1
  impact : 0 < κ
  news : 0 < v
  memory : ∀ i, r i ∈ Ioo (0:ℝ) 1
  scale : ∀ i, 0 < q0 i
  budget : a+κ*∑ i, q0 i < 1

/-- How the moments that a desk faces depend on the scales: the partial reading uses the pre-policy moments, the
self-consistent reading those of the law that the scales produce. -/
noncomputable def readingMoments (selfConsistent : Bool) (a κ v : ℝ) (q0 r q : ι → ℝ) (i : ι) : ℝ × ℝ :=
  if selfConsistent then (momV a κ q r v i, momD a κ q r v i) else (momV a κ q0 r v i, momD a κ q0 r v i)

/-- The scales `q` under a tax `τ` and a charge `ν`: each class chooses its best scale at the moments of the reading,
and the scales `q` have a stationary law. -/
structure PolicyOutcome (selfConsistent : Bool) (a κ v : ℝ) (q0 r β b : ι → ℝ) (τ ν : ℝ) (q : ι → ℝ) : Prop where
  loop : PositiveLoop a κ q r
  choice : ∀ i, q i = deskScale (β i) (b i) τ ν (readingMoments selfConsistent a κ v q0 r q i).1
    (readingMoments selfConsistent a κ v q0 r q i).2

variable {a κ v : ℝ} {q0 r : ι → ℝ}

theorem LucasSetting.loop (h : LucasSetting a κ v q0 r) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : ∀ i, q i ≤ q0 i) :
    PositiveLoop a κ q r where
  carry := h.carry.1
  weight i := mul_nonneg h.impact.le (hq0 i)
  memory i := ⟨(h.memory i).1.le, (h.memory i).2⟩
  budget := lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hq i)
    h.impact.le)) h.budget

theorem LucasSetting.reading_bounds (h : LucasSetting a κ v q0 r) (sc : Bool) {q : ι → ℝ} (hl : PositiveLoop a κ q r)
    (i : ι) : 0 < (readingMoments sc a κ v q0 r q i).1 ∧ 0 < (readingMoments sc a κ v q0 r q i).2 ∧
      (readingMoments sc a κ v q0 r q i).2 ≤ 4*(readingMoments sc a κ v q0 r q i).1 := by
  cases sc
  · exact (h.loop (fun i => (h.scale i).le) fun _ => le_rfl).mom_bounds h.news i
  · exact hl.mom_bounds h.news i

/-- The elasticity `e_i = D_i/(b_i V_i)` at the moments of the outcome. -/
noncomputable def elasticity (sc : Bool) (a κ v : ℝ) (q0 r b q : ι → ℝ) (i : ι) : ℝ :=
  (readingMoments sc a κ v q0 r q i).2/(b i*(readingMoments sc a κ v q0 r q i).1)

theorem charge_outcome_scale (h : LucasSetting a κ v q0 r) {sc : Bool} {β b q : ι → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, β i = q0 i*b i) (ho : PolicyOutcome sc a κ v q0 r β b 0 ν q) (i : ι) :
    0 < elasticity sc a κ v q0 r b q i ∧ q i = 1/(1+ν*elasticity sc a κ v q0 r b q i)*q0 i := by
  obtain ⟨h1, h2, -⟩ := h.reading_bounds sc ho.loop i
  refine ⟨div_pos h2 (mul_pos (hb i) h1), ?_⟩
  rw [ho.choice i, deskScale_charge _ _ _ _ _ (by rw [hβ]; exact mul_pos (h.scale i) (hb i)) (hb i) hν.le h1 h2, hβ,
    mul_div_assoc, div_self (hb i).ne', mul_one]
  rfl

/-- **Proposition T15.1(i), existence.** For every `(b_i) ∈ (0,∞)^K` and charge `ν > 0` a self-consistent equilibrium
exists, with scales between zero and the pre-policy scales. -/
theorem appendix_T15_1_i_exists (h : LucasSetting a κ v q0 r) (ν : ℝ) (hν : 0 < ν) (b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ q0 i) ∧ PolicyOutcome true a κ v q0 r (fun i => q0 i*b i) b 0 ν q := by
  let F : (ι → ℝ) → ι → ℝ := fun q i => q0 i/(1+ν*(momD a κ q r v i/momV a κ q r v i)/b i)
  let B : Set (ι → ℝ) := {q | ∀ i, 0 ≤ q i ∧ q i ≤ q0 i}
  have hloop {q : ι → ℝ} (hq : q ∈ B) : PositiveLoop a κ q r := h.loop (fun i => (hq i).1) fun i => (hq i).2
  have hratio {q : ι → ℝ} (hq : q ∈ B) (i : ι) : 0 < momD a κ q r v i/momV a κ q r v i := by
    have := (hloop hq).mom_bounds h.news i; exact div_pos this.2.1 this.1
  have hden {q : ι → ℝ} (hq : q ∈ B) (i : ι) : 0 < ν*(momD a κ q r v i/momV a κ q r v i)/b i :=
    div_pos (mul_pos hν (hratio hq i)) (hb i)
  have hFB {q : ι → ℝ} (hq : q ∈ B) : F q ∈ B := fun i => by
    have h1 := hden hq i
    exact ⟨div_nonneg (h.scale i).le (by linarith), div_le_self (h.scale i).le (by linarith)⟩
  have hmono {q q' : ι → ℝ} (hq : q ∈ B) (hq' : q' ∈ B) (hle : ∀ i, q i ≤ q' i) (i : ι) : F q i ≤ F q' i := by
    have h1 := elasticity_antitone (hloop hq) (hloop hq') (fun i => mul_le_mul_of_nonneg_left (hle i) h.impact.le)
      h.news i
    have h2 := hden hq' i
    refine div_le_div_of_nonneg_left (h.scale i).le (by linarith) (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hν.le) (hb i).le
  -- the largest fixed point, as a supremum
  let s : Set (ι → ℝ) := {q | q ∈ B ∧ ∀ i, q i ≤ F q i}
  have h0 : (0 : ι → ℝ) ∈ s := by
    have hB : (0 : ι → ℝ) ∈ B := fun i => ⟨le_rfl, (h.scale i).le⟩
    exact ⟨hB, fun i => (hFB hB i).1⟩
  let q : ι → ℝ := fun i => sSup ((fun q : ι → ℝ => q i) '' s)
  have hbdd (i : ι) : BddAbove ((fun q : ι → ℝ => q i) '' s) := ⟨q0 i, by rintro _ ⟨z, hz, rfl⟩; exact (hz.1 i).2⟩
  have hleq {z : ι → ℝ} (hz : z ∈ s) (i : ι) : z i ≤ q i := le_csSup (hbdd i) ⟨z, hz, rfl⟩
  have hqB : q ∈ B := fun i => ⟨hleq h0 i, csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ (by rintro _ ⟨z, hz, rfl⟩; exact (hz.1 i).2)⟩
  have h1 (i : ι) : q i ≤ F q i := csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ (by
    rintro _ ⟨z, hz, rfl⟩
    exact (hz.2 i).trans (hmono hz.1 hqB (hleq hz) i))
  have h2 : F q ∈ s := ⟨hFB hqB, fun i => hmono hqB (hFB hqB) h1 i⟩
  have h3 (i : ι) : q i = F q i := le_antisymm (h1 i) (hleq h2 i)
  refine ⟨q, hqB, hloop hqB, fun i => ?_⟩
  obtain ⟨m1, m2, -⟩ := (hloop hqB).mom_bounds h.news i
  change q i = deskScale (q0 i*b i) (b i) 0 ν (momV a κ q r v i) (momD a κ q r v i)
  rw [deskScale_charge _ _ _ _ _ (mul_pos (h.scale i) (hb i)) (hb i) hν.le m1 m2, h3 i]
  simp only [F]
  have := (hb i).ne'
  field_simp

/-- **Proposition T15.1(i).** In the partial reading and in every self-consistent equilibrium the retentions
`φ_i = q_i/q_i⁰` lie in `(0, 1)` and the budget in `(a, S₀)`. -/
theorem appendix_T15_1_i [Nonempty ι] (h : LucasSetting a κ v q0 r) (ν : ℝ) (hν : 0 < ν) (b β : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, β i = q0 i*b i) (sc : Bool) (q : ι → ℝ)
    (ho : PolicyOutcome sc a κ v q0 r β b 0 ν q) :
    (∀ i, q i/q0 i ∈ Ioo (0:ℝ) 1 ∧ q i/q0 i = 1/(1+ν*elasticity sc a κ v q0 r b q i)) ∧
      a < a+κ*∑ i, q i ∧ a+κ*∑ i, q i < a+κ*∑ i, q0 i := by
  have key (i : ι) := charge_outcome_scale h hν hb hβ ho i
  have hφ (i : ι) : 1/(1+ν*elasticity sc a κ v q0 r b q i) ∈ Ioo (0:ℝ) 1 := by
    have h1 := mul_pos hν (key i).1
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hq (i : ι) : 0 < q i ∧ q i < q0 i := by
    rw [(key i).2]
    exact ⟨mul_pos (hφ i).1 (h.scale i), mul_lt_of_lt_one_left (h.scale i) (hφ i).2⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have : q i/q0 i = 1/(1+ν*elasticity sc a κ v q0 r b q i) := by
      rw [div_eq_iff (h.scale i).ne']; exact (key i).2
    exact ⟨by rw [this]; exact hφ i, this⟩
  · have := mul_pos h.impact (Finset.sum_pos (fun i _ => (hq i).1) Finset.univ_nonempty); linarith
  · have := mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (hq i).2) h.impact
    linarith

/-- The outcome of the charge exists in the partial reading too. -/
theorem partial_outcome_exists (h : LucasSetting a κ v q0 r) (ν : ℝ) (hν : 0 < ν) (b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ q : ι → ℝ, PolicyOutcome false a κ v q0 r (fun i => q0 i*b i) b 0 ν q := by
  have hl := h.loop (fun i => (h.scale i).le) fun _ => le_rfl
  let q : ι → ℝ := fun i => deskScale (q0 i*b i) (b i) 0 ν (momV a κ q0 r v i) (momD a κ q0 r v i)
  have hq (i : ι) : 0 ≤ q i ∧ q i ≤ q0 i := by
    obtain ⟨m1, m2, -⟩ := hl.mom_bounds h.news i
    have : q i = 1/(1+ν*(momD a κ q0 r v i/(b i*momV a κ q0 r v i)))*q0 i := by
      simp only [q]
      rw [deskScale_charge _ _ _ _ _ (mul_pos (h.scale i) (hb i)) (hb i) hν.le m1 m2, mul_div_assoc,
        div_self (hb i).ne', mul_one]
    rw [this]
    have h1 : 0 < ν*(momD a κ q0 r v i/(b i*momV a κ q0 r v i)) := mul_pos hν (div_pos m2 (mul_pos (hb i) m1))
    exact ⟨mul_nonneg (by positivity) (h.scale i).le, mul_le_of_le_one_left (h.scale i).le
      ((div_le_one (by linarith)).mpr (by linarith))⟩
  exact ⟨q, h.loop (fun i => (hq i).1) fun i => (hq i).2, fun i => rfl⟩

/-- **Proposition T15.1(ii), the pre-policy scales.** Without a policy the chosen scale is `β_i/b_i` at any positive
moments. Two profiles of parameters with the same ratios choose the same scales, so they give the same economy, and
with it the same law of prices and of every class's flow. -/
theorem appendix_T15_1_ii_prepolicy (h : LucasSetting a κ v q0 r) (β b β' b' : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (hq : ∀ i, β i/b i = q0 i) (hq' : ∀ i, β' i/b' i = q0 i) (sc : Bool) :
    (∀ V D, 0 < V → ∀ i, deskScale (β i) (b i) 0 0 V D = q0 i ∧ deskScale (β' i) (b' i) 0 0 V D = q0 i) ∧
      PolicyOutcome sc a κ v q0 r β b 0 0 q0 ∧ PolicyOutcome sc a κ v q0 r β' b' 0 0 q0 := by
  have hl := h.loop (fun i => (h.scale i).le) fun _ => le_rfl
  refine ⟨fun V D hV i => ⟨by rw [deskScale_prepolicy _ _ _ _ (hβ i).le hV, hq], by
    rw [deskScale_prepolicy _ _ _ _ (hβ' i).le hV, hq']⟩, ⟨hl, fun i => ?_⟩, ⟨hl, fun i => ?_⟩⟩
  · rw [deskScale_prepolicy _ _ _ _ (hβ i).le (h.reading_bounds sc hl i).1, hq]
  · rw [deskScale_prepolicy _ _ _ _ (hβ' i).le (h.reading_bounds sc hl i).1, hq']

/-- **Proposition T15.1(ii), every response is possible.** For every `φ ∈ (0,1)^K` there are parameters with the given
pre-policy ratios under which the charge `ν` has retentions `φ`, and parameters under which the tax `τ` does, in the
partial reading and in a self-consistent equilibrium. -/
theorem appendix_T15_1_ii_any (h : LucasSetting a κ v q0 r) (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (φ : ι → ℝ)
    (hφ : ∀ i, φ i ∈ Ioo (0:ℝ) 1) (sc : Bool) :
    (∃ β b : ι → ℝ, (∀ i, 0 < β i ∧ 0 < b i ∧ β i/b i = q0 i) ∧
        PolicyOutcome sc a κ v q0 r β b 0 ν (fun i => φ i*q0 i)) ∧
      ∃ β b : ι → ℝ, (∀ i, 0 < β i ∧ 0 < b i ∧ β i/b i = q0 i) ∧
        PolicyOutcome sc a κ v q0 r β b τ 0 (fun i => φ i*q0 i) := by
  have hl : PositiveLoop a κ (fun i => φ i*q0 i) r := h.loop (fun i => (mul_pos (hφ i).1 (h.scale i)).le) fun i =>
    mul_le_of_le_one_left (h.scale i).le (hφ i).2.le
  set M := readingMoments sc a κ v q0 r (fun i => φ i*q0 i)
  have hM (i : ι) := h.reading_bounds sc hl i
  constructor
  · let b : ι → ℝ := fun i => ν*(M i).2*φ i/((M i).1*(1-φ i))
    have hb (i : ι) : 0 < b i := div_pos (mul_pos (mul_pos hν (hM i).2.1) (hφ i).1)
      (mul_pos (hM i).1 (by linarith [(hφ i).2]))
    refine ⟨fun i => q0 i*b i, b, fun i => ⟨mul_pos (h.scale i) (hb i), hb i, by field_simp [(hb i).ne']⟩, hl,
      fun i => ?_⟩
    change φ i*q0 i = deskScale (q0 i*b i) (b i) 0 ν (M i).1 (M i).2
    rw [deskScale_charge _ _ _ _ _ (mul_pos (h.scale i) (hb i)) (hb i) hν.le (hM i).1 (hM i).2.1, mul_div_assoc,
      div_self (hb i).ne', mul_one]
    congr 1
    have h1 : ν*((M i).2/(b i*(M i).1)) = (1-φ i)/φ i := by
      simp only [b]
      have e1 : (M i).1 ≠ 0 := (hM i).1.ne'; have e2 : (M i).2 ≠ 0 := (hM i).2.1.ne'
      have e3 := (hφ i).1.ne'
      have e4 : 1-φ i ≠ 0 := by linarith [(hφ i).2]
      have e5 := hν.ne'
      field_simp
    rw [h1]
    have e3 := (hφ i).1.ne'
    field_simp; ring
  · let T : ι → ℝ := fun i => Real.sqrt (2*(M i).2/Real.pi)
    have hT (i : ι) : 0 < T i := Real.sqrt_pos.mpr (div_pos (by linarith [(hM i).2.1]) Real.pi_pos)
    let β : ι → ℝ := fun i => τ*T i/((M i).1*(1-φ i))
    have hβ (i : ι) : 0 < β i := div_pos (mul_pos hτ (hT i)) (mul_pos (hM i).1 (by linarith [(hφ i).2]))
    refine ⟨β, fun i => β i/q0 i, fun i => ⟨hβ i, div_pos (hβ i) (h.scale i), by
      have := (hβ i).ne'; have := (h.scale i).ne'; field_simp⟩, hl, fun i => ?_⟩
    change φ i*q0 i = deskScale (β i) (β i/q0 i) τ 0 (M i).1 (M i).2
    rw [deskScale_tax _ _ _ _ _ (hβ i) (div_pos (hβ i) (h.scale i)) (hM i).1]
    have h1 : 1-τ*Real.sqrt (2*(M i).2/Real.pi)/(β i*(M i).1) = φ i := by
      change 1-τ*T i/(β i*(M i).1) = φ i
      simp only [β]
      have e1 : (M i).1 ≠ 0 := (hM i).1.ne'; have e2 := (hT i).ne'; have e5 := hτ.ne'
      have e4 : 1-φ i ≠ 0 := by linarith [(hφ i).2]
      field_simp; ring
    rw [h1, max_eq_left (hφ i).1.le]
    have := (hβ i).ne'; have := (h.scale i).ne'
    field_simp

/-- **Proposition T15.1(ii), budgets.** Every number in `(a, S₀)` is the budget under some retentions in `(0,1)^K` (one
common retention suffices), and the budgets of two retention profiles differ by `κ ∑_i (φ_i - φ'_i) q_i⁰`. With
`appendix_T15_1_ii_any` each is the budget under the charge, and under the tax, of an economy with the given pre-policy
law. -/
theorem appendix_T15_1_ii_budgets [Nonempty ι] (h : LucasSetting a κ v q0 r) :
    (∀ S ∈ Ioo a (a+κ*∑ i, q0 i), ∃ φ : ι → ℝ, (∀ i, φ i ∈ Ioo (0:ℝ) 1) ∧ a+κ*∑ i, φ i*q0 i = S) ∧
      ∀ φ φ' : ι → ℝ, (a+κ*∑ i, φ i*q0 i)-(a+κ*∑ i, φ' i*q0 i) = κ*∑ i, (φ i-φ' i)*q0 i := by
  have hQ : 0 < κ*∑ i, q0 i := mul_pos h.impact (Finset.sum_pos (fun i _ => h.scale i) Finset.univ_nonempty)
  refine ⟨fun S hS => ⟨fun _ => (S-a)/(κ*∑ i, q0 i), fun _ => ⟨div_pos (by linarith [hS.1]) hQ,
    (div_lt_one hQ).mpr (by linarith [hS.2])⟩, ?_⟩, fun φ φ' => ?_⟩
  · rw [← Finset.mul_sum]
    rw [show κ*((S-a)/(κ*∑ i, q0 i)*∑ i, q0 i) = (S-a)/(κ*∑ i, q0 i)*(κ*∑ i, q0 i) by ring, div_mul_cancel₀ _ hQ.ne']
    ring
  · simp only [sub_mul, Finset.sum_sub_distrib]; ring

/-- The kernel tap under scales `q`. -/
noncomputable def scaleKernel (q r : ι → ℝ) (m : ℕ) : ℝ := ∑ i, q i*(1-r i)*r i^m

/-- **Proposition T15.1(iii), the knife-edge.** The charge is a uniform cut if and only if the elasticities are equal.
With the common value `e` the retention is `θ = 1/(1 + ν e)`, every kernel tap is scaled by `θ`, and
`S_ν = a + θ (S₀ - a)`. With equal risk parameters the elasticities are equal only if `D_i/V_i` is the same for every
class. -/
theorem appendix_T15_1_iii (h : LucasSetting a κ v q0 r) (ν : ℝ) (hν : 0 < ν) (b β : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, β i = q0 i*b i) (sc : Bool) (q : ι → ℝ)
    (ho : PolicyOutcome sc a κ v q0 r β b 0 ν q) :
    let e := elasticity sc a κ v q0 r b q
    let M := readingMoments sc a κ v q0 r q
    ((∃ θ, ∀ i, q i/q0 i = θ) ↔ ∀ i j, e i = e j) ∧
      (∀ e0, (∀ i, e i = e0) → let θ := 1/(1+ν*e0)
        (∀ i, q i/q0 i = θ) ∧ (∀ m, scaleKernel q r m = θ*scaleKernel q0 r m) ∧
          a+κ*∑ i, q i = a+θ*((a+κ*∑ i, q0 i)-a)) ∧
      ∀ b0, (∀ i, b i = b0) → (∀ i j, e i = e j) → ∀ i j, (M i).2/(M i).1 = (M j).2/(M j).1 := by
  intro e M
  have key (i : ι) := charge_outcome_scale h hν hb hβ ho i
  have hφ (i : ι) : q i/q0 i = 1/(1+ν*e i) := by rw [div_eq_iff (h.scale i).ne']; exact (key i).2
  refine ⟨⟨fun ⟨θ, hθ⟩ i j => ?_, fun he => ?_⟩, fun e0 he0 => ?_, fun b0 hb0 he i j => ?_⟩
  · have h1 : 1/(1+ν*e i) = 1/(1+ν*e j) := by rw [← hφ, ← hφ, hθ, hθ]
    have p1 : 0 < 1+ν*e i := by have := mul_pos hν (key i).1; change 0 < 1+ν*elasticity sc a κ v q0 r b q i; linarith
    have p2 : 0 < 1+ν*e j := by have := mul_pos hν (key j).1; change 0 < 1+ν*elasticity sc a κ v q0 r b q j; linarith
    rw [div_eq_div_iff p1.ne' p2.ne'] at h1
    exact mul_left_cancel₀ hν.ne' (by linarith)
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
    · exact ⟨0, fun i => hι.elim i⟩
    · exact ⟨1/(1+ν*e i0), fun i => by rw [hφ, he i i0]⟩
  · intro θ
    have hθ (i : ι) : q i/q0 i = θ := by rw [hφ, he0]
    have hq (i : ι) : q i = θ*q0 i := by rw [← hθ i, div_mul_cancel₀ _ (h.scale i).ne']
    refine ⟨hθ, fun m => ?_, ?_⟩
    · unfold scaleKernel; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hq]; ring
    · rw [Finset.sum_congr rfl fun i _ => hq i, ← Finset.mul_sum]; ring
  · have h1 := he i j
    change (M i).2/(b i*(M i).1) = (M j).2/(b j*(M j).1) at h1
    rw [hb0, hb0] at h1
    have hb' : b0 ≠ 0 := by rw [← hb0 i]; exact (hb i).ne'
    have e1 := (h.reading_bounds sc ho.loop i).1.ne'
    have e2 := (h.reading_bounds sc ho.loop j).1.ne'
    change (M i).1 ≠ 0 at e1; change (M j).1 ≠ 0 at e2
    field_simp at h1 ⊢
    linarith

/-- **Proposition T15.1(iv), the rigid limit.** -/
theorem appendix_T15_1_iv [Nonempty ι] (h : LucasSetting a κ v q0 r) (ν : ℝ) (hν : 0 < ν) (b β : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, β i = q0 i*b i) (sc : Bool) (q : ι → ℝ)
    (ho : PolicyOutcome sc a κ v q0 r β b 0 ν q) :
    (∀ i, 0 < 1-q i/q0 i ∧ 1-q i/q0 i ≤ ν*elasticity sc a κ v q0 r b q i ∧
        ν*elasticity sc a κ v q0 r b q i ≤ 4*ν/b i) ∧
      (∀ m, |scaleKernel q r m-scaleKernel q0 r m| ≤ 4*ν*∑ i, q0 i/b i*(1-r i)*r i^m) ∧
      0 < (a+κ*∑ i, q0 i)-(a+κ*∑ i, q i) ∧ (a+κ*∑ i, q0 i)-(a+κ*∑ i, q i) ≤ 4*ν*κ*∑ i, q0 i/b i := by
  have hi := appendix_T15_1_i h ν hν b β hb hβ sc q ho
  have key (i : ι) := charge_outcome_scale h hν hb hβ ho i
  have h1 (i : ι) : 1-q i/q0 i ≤ ν*elasticity sc a κ v q0 r b q i := by
    rw [(hi.1 i).2]
    have hp := mul_pos hν (key i).1
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
    nlinarith
  have h2 (i : ι) : ν*elasticity sc a κ v q0 r b q i ≤ 4*ν/b i := by
    obtain ⟨m1, -, m3⟩ := h.reading_bounds sc ho.loop i
    unfold elasticity
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (hb i) m1) (hb i)]
    nlinarith [mul_le_mul_of_nonneg_left m3 (mul_pos hν (hb i)).le]
  have h3 (i : ι) : 0 ≤ q0 i-q i ∧ q0 i-q i ≤ 4*ν*(q0 i/b i) := by
    have e1 : q0 i-q i = (1-q i/q0 i)*q0 i := by have := (h.scale i).ne'; field_simp
    rw [e1]
    refine ⟨mul_nonneg (by linarith [(hi.1 i).1.2]) (h.scale i).le, ?_⟩
    calc _ ≤ 4*ν/b i*q0 i := mul_le_mul_of_nonneg_right ((h1 i).trans (h2 i)) (h.scale i).le
      _ = _ := by ring
  refine ⟨fun i => ⟨by linarith [(hi.1 i).1.2], h1 i, h2 i⟩, fun m => ?_, by linarith [hi.2.2], ?_⟩
  · have hr (i : ι) : 0 ≤ (1-r i)*r i^m :=
      mul_nonneg (by linarith [(h.memory i).2]) (pow_nonneg (h.memory i).1.le _)
    have e1 : scaleKernel q0 r m-scaleKernel q r m = ∑ i, (q0 i-q i)*((1-r i)*r i^m) := by
      unfold scaleKernel; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [abs_sub_comm, e1, abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h3 i).1 (hr i)), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ ≤ 4*ν*(q0 i/b i)*((1-r i)*r i^m) := mul_le_mul_of_nonneg_right (h3 i).2 (hr i)
      _ = _ := by ring
  · have e1 : (a+κ*∑ i, q0 i)-(a+κ*∑ i, q i) = κ*∑ i, (q0 i-q i) := by rw [Finset.sum_sub_distrib]; ring
    rw [e1, show 4*ν*κ*∑ i, q0 i/b i = κ*∑ i, 4*ν*(q0 i/b i) by rw [← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h3 i).2) h.impact.le

/-- **Proposition T15.1(iv), the limit.** As `min_i b_i → ∞` at the fixed ratios `β_i/b_i = q_i⁰`, every class keeps its
pre-policy scale: for every `ε > 0` there is a level of risk parameters beyond which, in either reading and in every
equilibrium, all scales and the budget are within `ε` of the pre-policy ones. -/
theorem appendix_T15_1_iv_limit [Nonempty ι] (h : LucasSetting a κ v q0 r) (ν : ℝ) (hν : 0 < ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ B > 0, ∀ b : ι → ℝ, (∀ i, B ≤ b i) → ∀ (sc : Bool) (q : ι → ℝ),
      PolicyOutcome sc a κ v q0 r (fun i => q0 i*b i) b 0 ν q →
        (∀ i, |q i-q0 i| ≤ ε) ∧ |(a+κ*∑ i, q i)-(a+κ*∑ i, q0 i)| ≤ ε := by
  set Q := ∑ i, q0 i
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => h.scale i) Finset.univ_nonempty
  have hκ := h.impact
  refine ⟨4*ν*(1+κ)*Q/ε, by positivity, fun b hbB sc q ho => ?_⟩
  set B := 4*ν*(1+κ)*Q/ε
  have hB : 0 < B := by positivity
  have hb (i : ι) : 0 < b i := hB.trans_le (hbB i)
  obtain ⟨h1, -, h2, h3⟩ := appendix_T15_1_iv h ν hν b _ hb (fun i => rfl) sc q ho
  have h4 : 4*ν*Q/B = ε/(1+κ) := by simp only [B]; field_simp
  have h5 : ε/(1+κ) ≤ ε := div_le_self hε.le (by linarith)
  constructor
  · intro i
    have e1 : q0 i-q i = (1-q i/q0 i)*q0 i := by have := (h.scale i).ne'; field_simp
    have e2 : 1-q i/q0 i ≤ 4*ν/B := ((h1 i).2.1.trans (h1 i).2.2).trans
      (div_le_div_of_nonneg_left (by positivity) hB (hbB i))
    have e3 : q0 i ≤ Q := Finset.single_le_sum (fun j _ => (h.scale j).le) (Finset.mem_univ i)
    rw [abs_sub_comm, e1, abs_of_nonneg (mul_nonneg (h1 i).1.le (h.scale i).le)]
    calc _ ≤ 4*ν/B*Q := mul_le_mul e2 e3 (h.scale i).le (by positivity)
      _ = 4*ν*Q/B := by ring
      _ ≤ ε := by rw [h4]; exact h5
  · rw [abs_sub_comm, abs_of_pos h2]
    refine h3.trans ?_
    calc _ ≤ 4*ν*κ*∑ i, q0 i/B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          exact div_le_div_of_nonneg_left (h.scale i).le hB (hbB i)
      _ = κ*(4*ν*Q/B) := by rw [← Finset.sum_div]; ring
      _ = κ/(1+κ)*ε := by rw [h4]; ring
      _ ≤ ε := mul_le_of_le_one_left hε.le ((div_le_one (by linarith)).mpr (by linarith))

end Lucas

/-- **Proposition T15.1(v).** The economy under the charge is the loop of main-text (1) with the constant scales
`φ_i q_i⁰`. Constants as in Main Theorem 6.2(i) and 7.1(i) are fixed first. If the pre-policy economy satisfies the
hypotheses there (nonnegative weights of total at most `W̄`, memory rates at most `r̄`, budget at most `1 - m`), then
for every policy outcome under a charge, in either reading and whatever the elasticities, one passive pricing-error
record of the economy under the charge estimates `S_ν` within `ε` with probability `1 - 2β'`, at the length of that
theorem. -/
theorem appendix_T15_1_v (κ m rbar Wbar : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β' : ℝ, 0 < β' → β' ≤ 1 →
      ∀ T : ℕ, C*(ε^2)⁻¹*β'⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} [Fintype ι]
        (a ν : ℝ) (σ : ℝ≥0) (q0 r b q : ι → ℝ) (sc : Bool) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (o : ℤ),
      LucasSetting a κ σ q0 r → 0 < ν → (∀ i, 0 < b i) →
      (∀ i, r i ≤ rbar) → ∑ i, q0 i*(1-r i) ≤ Wbar → a+κ*∑ i, q0 i ≤ 1-m →
      PolicyOutcome sc a κ σ q0 r (fun i => q0 i*b i) b 0 ν q →
      StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y → GaussianShocks P e σ →
      P.real {ω | ε < |passiveBudgetFit (T+L) L hL a (errorRecord x (T+L) o ω)-(a+κ*∑ i, q i)|} ≤ 2*β' := by
  obtain ⟨C, hC, hmain⟩ := Paper1Revision86.main_7_1_i_rate.{u, v} κ m rbar Wbar hκ hm hr0 hr1 hW
  refine ⟨C, hC, fun ε h1 h2 => ?_⟩
  obtain ⟨L, hL, hLm⟩ := hmain ε h1 h2
  refine ⟨L, hL, fun β' h3 h4 T hT Ω _ P _ ι _ a ν σ q0 r b q sc e x y o hset hν hb hr hWt hS ho hp he => ?_⟩
  have key (i : ι) := charge_outcome_scale hset hν hb (fun i => rfl) ho i
  have hq (i : ι) : 0 ≤ q i ∧ q i ≤ q0 i := by
    rw [(key i).2]
    have hp := mul_pos hν (key i).1
    exact ⟨mul_nonneg (by positivity) (hset.scale i).le, mul_le_of_le_one_left (hset.scale i).le
      ((div_le_one (by linarith)).mpr (by linarith))⟩
  have hri (i : ι) : 0 < 1-r i := by linarith [(hset.memory i).2]
  have hbud : ∑ i, q i*(1-r i)/(1-r i) = ∑ i, q i := Finset.sum_congr rfl fun i _ =>
    mul_div_cancel_right₀ _ (hri i).ne'
  have hproc : PassiveProcess P Finset.univ (fun i => q i*(1-r i)) r a κ e x := by
    refine ⟨y, ?_⟩
    have : (fun i => q i*(1-r i)/(1-r i)) = q := funext fun i => mul_div_cancel_right₀ _ (hri i).ne'
    simpa only [this] using hp
  have hfin := hLm β' h3 h4 T hT P Finset.univ (fun i => q i*(1-r i)) r a σ e x o hset.carry.1
    (by exact_mod_cast hset.news) (fun i _ => mul_nonneg (hq i).1 (hri i).le)
    (fun i _ => ⟨(hset.memory i).1.le, hr i⟩)
    ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq i).2 (hri i).le).trans hWt)
    (by rw [hbud]; exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hq i).2)
      hκ.le)).trans hS) hproc he
  rwa [hbud] at hfin

end Paper1Revision95D
