import Proofs.Formal.V77_BillingUnits
import Proofs.Formal.V77_ClassL

/-!
# thm:duality_bahadur (i) — distribution-free locking without richness: `J ≥ min{2ḡ, osc(ρ)}`

`ζ` is the law of the public state `z`, `ρ` the post-rule predicted return of `𝒫_A` (mean zero,
square-integrable: `ρ ∈ L`).  A twin is a bounded mean-zero signal `s`, not a.s. zero, whose
normalized profitability is within the class bound, `|E[sρ]| ≤ ḡ E|s|`; at an efficient baseline
(`ρ₀ = 0`) every such signal is dormant.  The fee locks it when the right derivative at zero of
`w ↦ w E[sρ] - E[τ(ws)]` is nonpositive.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped InnerProductSpace

namespace V77Oscillation
open V77BillingUnits V77ClassL
open MFSmoothClarke (lim0 tendsto_convex_fee_quotient)

variable {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} [IsProbabilityMeasure ζ]

/-- Bounded mean-zero twins of the `ḡ`-bounded class. -/
structure Twin (ζ : Measure Z) (ρ : Z → ℝ) (gbar : ℝ) (s : Z → ℝ) : Prop where
  meas : AEStronglyMeasurable s ζ
  bdd : ∃ K : ℝ, ∀ᵐ z ∂ζ, |s z| ≤ K
  mean : ∫ z, s z ∂ζ = 0
  ne : ¬ s =ᵐ[ζ] 0
  bound : |∫ z, s z * ρ z ∂ζ| ≤ gbar * ∫ z, |s z| ∂ζ

/-- The net objective of the twin under the gross fee `τ`. -/
noncomputable def obj (ζ : Measure Z) (ρ : Z → ℝ) (τ : ℝ → ℝ) (s : Z → ℝ) (w : ℝ) : ℝ :=
  w * ∫ z, s z * ρ z ∂ζ - ∫ z, τ (w * s z) ∂ζ

/-- `τ` locks every twin: no positive marginal profit at zero exposure. -/
def Locks (ζ : Measure Z) (ρ : Z → ℝ) (gbar : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∀ s, Twin ζ ρ gbar s → ∀ D, HasDerivWithinAt (obj ζ ρ τ s) D (Ioi 0) 0 → D ≤ 0

/-- Total jump of the fee's subdifferential at zero. -/
noncomputable def jump (τ : ℝ → ℝ) : ℝ := derivWithin τ (Ioi 0) 0 - derivWithin τ (Iio 0) 0

/-- Essential oscillation, in `[0, ∞]`. -/
noncomputable def osc (ζ : Measure Z) (ρ : Z → ℝ) : EReal :=
  essSup (fun z => (ρ z : EReal)) ζ - essInf (fun z => (ρ z : EReal)) ζ

lemma parts {s : Z → ℝ} (hs : Integrable s ζ) (h0 : ∫ z, s z ∂ζ = 0) :
    ∫ z, max (s z) 0 ∂ζ = (∫ z, |s z| ∂ζ) / 2 ∧ ∫ z, max (-s z) 0 ∂ζ = (∫ z, |s z| ∂ζ) / 2 := by
  have h1 : ∫ z, max (s z) 0 ∂ζ - ∫ z, max (-s z) 0 ∂ζ = 0 := by
    rw [← integral_sub hs.pos_part hs.neg_part]
    refine Eq.trans ?_ h0
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rcases le_total (s z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h2 : ∫ z, max (s z) 0 ∂ζ + ∫ z, max (-s z) 0 ∂ζ = ∫ z, |s z| ∂ζ := by
    rw [← integral_add hs.pos_part hs.neg_part]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rcases le_total (s z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  constructor <;> linarith

lemma bdd_integrable {s : Z → ℝ} (hm : AEStronglyMeasurable s ζ)
    (hb : ∃ K : ℝ, ∀ᵐ z ∂ζ, |s z| ≤ K) : Integrable s ζ := by
  obtain ⟨K, hK⟩ := hb
  exact Integrable.of_bound hm K hK

lemma fee_int {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) {s : Z → ℝ} (hm : AEStronglyMeasurable s ζ)
    (hb : ∃ K : ℝ, ∀ᵐ z ∂ζ, |s z| ≤ K) : Integrable (fun z => τ (1 * s z)) ζ := by
  have hc : Continuous τ := continuousOn_univ.1 (hτ.continuousOn isOpen_univ)
  obtain ⟨K, hK⟩ := hb
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound (by simpa using hc.comp_aestronglyMeasurable hm) C ?_
  filter_upwards [hK] with z hz
  rw [one_mul]; exact hC _ (abs_le.1 hz)

/-- `D₊Π(0) = E[sρ] - (J/2) E|s|` for a bounded mean-zero signal. -/
theorem obj_deriv {ρ : Z → ℝ} {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {s : Z → ℝ}
    (hm : AEStronglyMeasurable s ζ) (hb : ∃ K : ℝ, ∀ᵐ z ∂ζ, |s z| ≤ K) (hmean : ∫ z, s z ∂ζ = 0) :
    HasDerivWithinAt (obj ζ ρ τ s) ((∫ z, s z * ρ z ∂ζ) - jump τ / 2 * ∫ z, |s z| ∂ζ) (Ioi 0) 0 := by
  have hs := bdd_integrable hm hb
  have hfee := deriv_of_tendsto (F := fun w => ∫ z, τ (w * s z) ∂ζ) (by simp [h0])
    (tendsto_convex_fee_quotient hτ h0 hs one_pos (fee_int hτ hm hb))
  have hL : MFSmoothClarke.marginalFee ζ τ s = jump τ / 2 * ∫ z, |s z| ∂ζ := by
    unfold MFSmoothClarke.marginalFee
    rw [(parts hs hmean).1, (parts hs hmean).2]
    unfold jump; ring
  rw [hL] at hfee
  have h1 : HasDerivWithinAt (fun w : ℝ => w * ∫ z, s z * ρ z ∂ζ) (∫ z, s z * ρ z ∂ζ) (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ z, s z * ρ z ∂ζ)).hasDerivWithinAt
  exact h1.sub hfee

lemma orth_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b u : V) :
    ⟪b, u - (⟪b, u⟫_ℝ / ⟪b, b⟫_ℝ) • b⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right]
  rcases eq_or_ne b 0 with h | h
  · simp [h]
  · have : ⟪b, b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 h
    field_simp; ring

/-- If `dim L ≥ 2` there is a nonzero bounded mean-zero signal orthogonal to `ρ`. -/
theorem exists_orthogonal (hdim : 2 ≤ Module.rank ℝ (meanZeroL2 ζ)) {ρ : Z → ℝ}
    (hρ : MemLp ρ 2 ζ) :
    ∃ e : Z → ℝ, AEStronglyMeasurable e ζ ∧ (∃ K : ℝ, ∀ᵐ z ∂ζ, |e z| ≤ K) ∧
      ∫ z, e z ∂ζ = 0 ∧ ¬ e =ᵐ[ζ] 0 ∧ ∫ z, e z * ρ z ∂ζ = 0 := by
  let B : Submodule ℝ (meanZeroL2 ζ) :=
    { carrier := {u | ∃ K : ℝ, ∀ᵐ z ∂ζ, |(u : Lp ℝ 2 ζ) z| ≤ K}
      zero_mem' := ⟨0, by
        filter_upwards [Lp.coeFn_zero ℝ 2 ζ] with z hz
        show |((0 : Lp ℝ 2 ζ)) z| ≤ 0
        rw [hz]; simp⟩
      add_mem' := by
        rintro u v ⟨K, hK⟩ ⟨K', hK'⟩
        refine ⟨K + K', ?_⟩
        filter_upwards [hK, hK', Lp.coeFn_add (u : Lp ℝ 2 ζ) (v : Lp ℝ 2 ζ)] with z h1 h2 h3
        show |((u : Lp ℝ 2 ζ) + (v : Lp ℝ 2 ζ) : Lp ℝ 2 ζ) z| ≤ K + K'
        rw [h3]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
      smul_mem' := by
        rintro c u ⟨K, hK⟩
        refine ⟨|c| * K, ?_⟩
        filter_upwards [hK, Lp.coeFn_smul c (u : Lp ℝ 2 ζ)] with z h1 h3
        show |(c • (u : Lp ℝ 2 ζ) : Lp ℝ 2 ζ) z| ≤ |c| * K
        rw [h3, Pi.smul_apply, smul_eq_mul, abs_mul]; gcongr }
  -- bounded signals are not contained in any line
  have key : ∀ b1 ∈ B, ∃ b2 ∈ B, b2 ∉ Submodule.span ℝ {b1} := by
    intro b1 _
    by_contra hno
    push Not at hno
    have hall : ∀ u : meanZeroL2 ζ, ∃ r : ℝ, r • b1 = u := by
      intro u
      set c := ⟪b1, u⟫_ℝ / ⟪b1, b1⟫_ℝ
      set v := u - c • b1 with hv
      have horth : ⟪b1, v⟫_ℝ = 0 := by
        exact orth_aux b1 u
      -- truncated `v`, recentred
      set f : Z → ℝ := fun z => max (-1) (min ((v : Lp ℝ 2 ζ) z) 1) with hf
      have hvm : AEStronglyMeasurable ((v : Lp ℝ 2 ζ) : Z → ℝ) ζ := Lp.aestronglyMeasurable _
      have hfm : AEStronglyMeasurable f ζ :=
        (by fun_prop : Continuous fun x : ℝ => max (-1) (min x 1)).comp_aestronglyMeasurable hvm
      have hfb : ∀ z, |f z| ≤ 1 := fun z =>
        abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
      have hfi : Integrable f ζ := Integrable.of_bound hfm 1 (Eventually.of_forall hfb)
      set a := ∫ z, f z ∂ζ
      have hgL : MemLp (fun z => f z - a) 2 ζ :=
        MemLp.of_bound (hfm.sub aestronglyMeasurable_const) (1 + |a|)
          (Eventually.of_forall fun z => (norm_sub_le _ _).trans (add_le_add (hfb z) le_rfl))
      have hgmean : ∫ z, (hgL.toLp _ : Lp ℝ 2 ζ) z ∂ζ = 0 := by
        rw [integral_congr_ae hgL.coeFn_toLp, integral_sub hfi (integrable_const _)]; simp [a]
      set b : meanZeroL2 ζ := ⟨hgL.toLp _, hgmean⟩
      have hbB : b ∈ B := ⟨1 + |a|, by
        filter_upwards [hgL.coeFn_toLp] with z hz
        show |(hgL.toLp _ : Lp ℝ 2 ζ) z| ≤ 1 + |a|
        rw [hz]; exact (abs_sub _ _).trans (add_le_add (hfb z) le_rfl)⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hno b hbB)
      have hbv : ⟪b, v⟫_ℝ = 0 := by rw [← hr, real_inner_smul_left, horth, mul_zero]
      rw [inner_eq_expectation] at hbv
      have hvi : Integrable ((v : Lp ℝ 2 ζ) : Z → ℝ) ζ := (Lp.memLp _).integrable (by norm_num)
      have hfv : Integrable (fun z => f z * (v : Lp ℝ 2 ζ) z) ζ :=
        hvi.bdd_mul (c := 1) hfm (Eventually.of_forall hfb)
      have h1 : ∫ z, f z * (v : Lp ℝ 2 ζ) z ∂ζ = 0 := by
        rw [integral_congr_ae (g := fun z => f z * (v : Lp ℝ 2 ζ) z - a * (v : Lp ℝ 2 ζ) z)
          (by filter_upwards [hgL.coeFn_toLp] with z hz
              show (hgL.toLp _ : Lp ℝ 2 ζ) z * (v : Lp ℝ 2 ζ) z = _
              rw [hz]; ring), integral_sub hfv (hvi.const_mul a), integral_const_mul] at hbv
        have : ∫ z, (v : Lp ℝ 2 ζ) z ∂ζ = 0 := v.2
        rw [this] at hbv; linarith
      have hpos : ∀ x : ℝ, 0 ≤ max (-1) (min x 1) * x ∧ (max (-1) (min x 1) * x = 0 → x = 0) := by
        intro x
        rcases le_total x 0 with h | h
        · have e : max (-1) (min x 1) ≤ 0 := max_le (by norm_num) ((min_le_left _ _).trans h)
          refine ⟨mul_nonneg_of_nonpos_of_nonpos e h, fun h0 => ?_⟩
          rcases mul_eq_zero.1 h0 with h1 | h1
          · rw [min_eq_left (h.trans zero_le_one)] at h1
            rcases max_choice (-1) x with h2 | h2 <;> rw [h2] at h1 <;> linarith
          · exact h1
        · have e : 0 ≤ min x 1 := le_min h zero_le_one
          rw [max_eq_right (by linarith)]
          refine ⟨mul_nonneg e h, fun h0 => ?_⟩
          rcases mul_eq_zero.1 h0 with h1 | h1
          · rcases min_choice x 1 with h2 | h2 <;> rw [h2] at h1 <;> linarith
          · exact h1
      have h2 := (integral_eq_zero_iff_of_nonneg (fun z => (hpos _).1) hfv).1 h1
      have h3 : (v : Lp ℝ 2 ζ) = 0 := by
        rw [Lp.eq_zero_iff_ae_eq_zero]
        filter_upwards [h2] with z hz
        exact (hpos _).2 hz
      have h4 : v = 0 := Subtype.ext h3
      exact ⟨c, (sub_eq_zero.1 h4).symm⟩
    have hr : Module.rank ℝ (meanZeroL2 ζ) ≤ 1 := rank_le_one_iff.2 ⟨b1, hall⟩
    exact absurd (hdim.trans hr) (by norm_num)
  obtain ⟨b1, h1B, h1⟩ := key 0 B.zero_mem
  obtain ⟨b2, h2B, h2⟩ := key b1 h1B
  have hb1 : b1 ≠ 0 := fun h => h1 (by rw [h]; exact Submodule.zero_mem _)
  set I : meanZeroL2 ζ → ℝ := fun u => ∫ z, (u : Lp ℝ 2 ζ) z * ρ z ∂ζ with hI
  have hIint : ∀ u : meanZeroL2 ζ, Integrable (fun z => (u : Lp ℝ 2 ζ) z * ρ z) ζ := fun u =>
    (Lp.memLp (u : Lp ℝ 2 ζ)).integrable_mul hρ
  have hIlin : ∀ (x y : ℝ) (u v : meanZeroL2 ζ), I (x • u - y • v) = x * I u - y * I v := by
    intro x y u v
    simp only [hI]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hIint u).const_mul x) ((hIint v).const_mul y)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (x • (u : Lp ℝ 2 ζ)) (y • (v : Lp ℝ 2 ζ)),
      Lp.coeFn_smul x (u : Lp ℝ 2 ζ), Lp.coeFn_smul y (v : Lp ℝ 2 ζ)] with z a1 a2 a3
    show (x • (u : Lp ℝ 2 ζ) - y • (v : Lp ℝ 2 ζ) : Lp ℝ 2 ζ) z * ρ z = _
    rw [a1, Pi.sub_apply, a2, a3]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨e, heB, he0, heI⟩ : ∃ e ∈ B, e ≠ 0 ∧ I e = 0 := by
    by_cases hz : I b1 = 0
    · exact ⟨b1, h1B, hb1, hz⟩
    · refine ⟨I b1 • b2 - I b2 • b1, B.sub_mem (B.smul_mem _ h2B) (B.smul_mem _ h1B), fun h => ?_,
        by rw [hIlin]; ring⟩
      apply h2
      rw [Submodule.mem_span_singleton]
      refine ⟨(I b1)⁻¹ * I b2, ?_⟩
      rw [mul_smul, ← sub_eq_zero.1 h, smul_smul, inv_mul_cancel₀ hz, one_smul]
  refine ⟨(e : Lp ℝ 2 ζ), Lp.aestronglyMeasurable _, heB, e.2, fun h => he0 ?_, heI⟩
  exact Subtype.ext ((Lp.eq_zero_iff_ae_eq_zero).2 h)

/-- A bounded signal with normalized profitability above `J/2` whenever `J < osc(ρ)`. -/
theorem exists_good {ρ : Z → ℝ} (hρm : Measurable ρ) (hρi : Integrable ρ ζ) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : (J : EReal) < osc ζ ρ) :
    ∃ s : Z → ℝ, AEStronglyMeasurable s ζ ∧ (∃ K : ℝ, ∀ᵐ z ∂ζ, |s z| ≤ K) ∧ ∫ z, s z ∂ζ = 0 ∧
      0 < ∫ z, |s z| ∂ζ ∧ J / 2 * ∫ z, |s z| ∂ζ < ∫ z, s z * ρ z ∂ζ := by
  set S := essSup (fun z => (ρ z : EReal)) ζ with hS
  set I := essInf (fun z => (ρ z : EReal)) ζ with hI
  have hne : (ae ζ).NeBot := inferInstance
  have hSb : S ≠ ⊥ := by
    intro h
    have h1 : ∀ᵐ z ∂ζ, (ρ z : EReal) ≤ S := ae_le_essSup
    obtain ⟨z, hz⟩ := h1.exists
    rw [h] at hz; exact EReal.coe_ne_bot _ (le_bot_iff.1 hz)
  have hIt : I ≠ ⊤ := by
    intro h
    have h1 : ∀ᵐ z ∂ζ, I ≤ (ρ z : EReal) := ae_essInf_le
    obtain ⟨z, hz⟩ := h1.exists
    rw [h] at hz; exact EReal.coe_ne_top _ (top_le_iff.1 hz)
  obtain ⟨m, M, hm, hM, hmM⟩ : ∃ m M : ℝ, I < m ∧ (M : EReal) < S ∧ J < M - m := by
    by_cases hSt : S = ⊤
    · obtain ⟨m, hm, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hIt)
      exact ⟨m, m + J + 1, hm, by rw [hSt]; exact EReal.coe_lt_top _, by linarith⟩
    · by_cases hIb : I = ⊥
      · obtain ⟨M, -, hM⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 hSb)
        exact ⟨M - J - 1, M, by rw [hIb]; exact EReal.bot_lt_coe _, hM, by linarith⟩
      · lift S to ℝ using ⟨hSt, hSb⟩ with S'
        lift I to ℝ using ⟨hIt, hIb⟩ with I'
        have h : J < S' - I' := by
          have : (J : EReal) < (S' : EReal) - (I' : EReal) := by rw [hS, hI]; exact hJ
          rw [← EReal.coe_sub] at this; exact_mod_cast this
        refine ⟨I' + (S' - I' - J) / 3, S' - (S' - I' - J) / 3, ?_, ?_, by linarith⟩
        · exact_mod_cast (by linarith : I' < I' + (S' - I' - J) / 3)
        · exact_mod_cast (by linarith : S' - (S' - I' - J) / 3 < S')
  set A : Set Z := {z | M < ρ z}
  set B : Set Z := {z | ρ z < m}
  have hA0 : ζ A ≠ 0 := by
    intro h
    apply absurd hM; rw [not_lt]
    refine essSup_le_of_ae_le _ ?_
    have : ∀ᵐ z ∂ζ, ¬ M < ρ z := by rw [ae_iff]; simpa using h
    filter_upwards [this] with z hz
    exact_mod_cast not_lt.1 hz
  have hB0 : ζ B ≠ 0 := by
    intro h
    apply absurd hm; rw [not_lt]
    refine le_essInf_of_ae_le _ ?_
    have : ∀ᵐ z ∂ζ, ¬ ρ z < m := by rw [ae_iff]; simpa using h
    filter_upwards [this] with z hz
    exact_mod_cast not_lt.1 hz
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hρm
  have hBm : MeasurableSet B := measurableSet_lt hρm measurable_const
  set pA := ζ.real A with hpAd
  set pB := ζ.real B with hpBd
  have hpA : 0 < pA := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  have hpB : 0 < pB := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
  have hdisj : ∀ z, z ∈ A → z ∉ B := fun z h1 h2 => by
    have h1' : M < ρ z := h1
    have h2' : ρ z < m := h2
    linarith
  set s : Z → ℝ := fun z => A.indicator (fun _ => pA⁻¹) z - B.indicator (fun _ => pB⁻¹) z with hs
  have iA : Integrable (A.indicator fun _ => pA⁻¹) ζ := (integrable_const _).indicator hAm
  have iB : Integrable (B.indicator fun _ => pB⁻¹) ζ := (integrable_const _).indicator hBm
  have eA : ∫ z, A.indicator (fun _ => pA⁻¹) z ∂ζ = 1 := by
    rw [integral_indicator_const _ hAm, smul_eq_mul, ← hpAd]; field_simp
  have eB : ∫ z, B.indicator (fun _ => pB⁻¹) z ∂ζ = 1 := by
    rw [integral_indicator_const _ hBm, smul_eq_mul, ← hpBd]; field_simp
  have habs : ∀ z, |s z| = A.indicator (fun _ => pA⁻¹) z + B.indicator (fun _ => pB⁻¹) z := by
    intro z
    simp only [hs]
    by_cases h1 : z ∈ A
    · rw [indicator_of_mem h1, indicator_of_notMem (hdisj z h1)]
      simp [abs_of_pos hpA]
    · rw [indicator_of_notMem h1]
      by_cases h2 : z ∈ B
      · rw [indicator_of_mem h2]; simp [abs_of_pos hpB]
      · rw [indicator_of_notMem h2]; simp
  have hE : ∫ z, |s z| ∂ζ = 2 := by
    simp only [habs]; rw [integral_add iA iB, eA, eB]; norm_num
  have jA : Integrable (fun z => A.indicator (fun _ => pA⁻¹) z * ρ z) ζ := by
    have := (hρi.indicator hAm).const_mul pA⁻¹
    refine this.congr (Eventually.of_forall fun z => ?_)
    by_cases h : z ∈ A <;> simp [h]
  have jB : Integrable (fun z => B.indicator (fun _ => pB⁻¹) z * ρ z) ζ := by
    have := (hρi.indicator hBm).const_mul pB⁻¹
    refine this.congr (Eventually.of_forall fun z => ?_)
    by_cases h : z ∈ B <;> simp [h]
  have gA : M ≤ ∫ z, A.indicator (fun _ => pA⁻¹) z * ρ z ∂ζ := by
    calc M = ∫ z, A.indicator (fun _ => pA⁻¹) z * M ∂ζ := by rw [integral_mul_const, eA, one_mul]
      _ ≤ _ := integral_mono (iA.mul_const M) jA fun z => by
        simp only
        by_cases h : z ∈ A
        · have h' : M < ρ z := h
          rw [indicator_of_mem h]; gcongr
        · rw [indicator_of_notMem h]; simp
  have gB : ∫ z, B.indicator (fun _ => pB⁻¹) z * ρ z ∂ζ ≤ m := by
    calc _ ≤ ∫ z, B.indicator (fun _ => pB⁻¹) z * m ∂ζ :=
          integral_mono jB (iB.mul_const m) fun z => by
            simp only
            by_cases h : z ∈ B
            · have h' : ρ z < m := h
              rw [indicator_of_mem h]; gcongr
            · rw [indicator_of_notMem h]; simp
      _ = m := by rw [integral_mul_const, eB, one_mul]
  refine ⟨s, (iA.sub iB).aestronglyMeasurable, ⟨pA⁻¹ + pB⁻¹, Eventually.of_forall fun z => ?_⟩,
    ?_, by rw [hE]; norm_num, ?_⟩
  · rw [habs]
    have a1 : A.indicator (fun _ => pA⁻¹) z ≤ pA⁻¹ :=
      indicator_le_self' (fun _ _ => by positivity) z
    have a2 : B.indicator (fun _ => pB⁻¹) z ≤ pB⁻¹ :=
      indicator_le_self' (fun _ _ => by positivity) z
    linarith
  · simp only [hs]; rw [integral_sub iA iB, eA, eB, sub_self]
  · rw [hE]
    have : ∫ z, s z * ρ z ∂ζ = ∫ z, A.indicator (fun _ => pA⁻¹) z * ρ z ∂ζ
        - ∫ z, B.indicator (fun _ => pB⁻¹) z * ρ z ∂ζ := by
      rw [← integral_sub jA jB]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hs]; ring)
    rw [this]; linarith

lemma jump_nonneg {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) : 0 ≤ jump τ := by
  unfold jump
  have := hτ.leftDeriv_le_rightDeriv_of_mem_interior (x := 0) (by simp)
  linarith

/-- **thm:duality_bahadur (i), locking without richness.**  With an efficient baseline and
`dim L ≥ 2`, a convex gross fee with `τ(0) = 0` locks every bounded mean-zero twin of the
`ḡ`-bounded class if and only if `J ≥ min{2ḡ, osc(ρ_A)}`. -/
theorem locks_iff (hdim : 2 ≤ Module.rank ℝ (meanZeroL2 ζ)) {ρ : Z → ℝ} (hρm : Measurable ρ)
    (hρ : MemLp ρ 2 ζ) {gbar : ℝ} (hg : 0 < gbar) {τ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) :
    Locks ζ ρ gbar τ ↔ min ((2 * gbar : ℝ) : EReal) (osc ζ ρ) ≤ (jump τ : EReal) := by
  have hρi : Integrable ρ ζ := hρ.integrable (by norm_num)
  have hJ0 := jump_nonneg hτ
  constructor
  · intro hL
    by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    have hJg : jump τ < 2 * gbar := by exact_mod_cast hlt.1
    obtain ⟨s1, m1, b1, z1, p1, q1⟩ := exists_good hρm hρi hJ0 hlt.2
    set c := ∫ z, |s1 z| ∂ζ
    by_cases hin : ∫ z, s1 z * ρ z ∂ζ ≤ gbar * c
    · have hpos : 0 ≤ ∫ z, s1 z * ρ z ∂ζ := le_trans (by positivity) q1.le
      have := hL s1 ⟨m1, b1, z1, fun h => by
          have : c = 0 := by
            simp only [c]
            rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h.mono fun z hz => by simp [hz])]; simp
          linarith, by rw [abs_of_nonneg hpos]; exact hin⟩ _ (obj_deriv hτ h0 m1 b1 z1)
      linarith
    · push Not at hin
      obtain ⟨e, me, ⟨Ke, hKe⟩, ze, ne, oe⟩ := exists_orthogonal hdim hρ
      obtain ⟨K1, hK1⟩ := b1
      have ie := bdd_integrable me ⟨Ke, hKe⟩
      have is1 := bdd_integrable m1 ⟨K1, hK1⟩
      have hee : 0 < ∫ z, |e z| ∂ζ := by
        refine lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) fun h => ne ?_
        have := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg (e z)) ie.abs).1 h.symm
        filter_upwards [this] with z hz
        exact abs_eq_zero.1 hz
      have bmul : ∀ (f : Z → ℝ) (K : ℝ), AEStronglyMeasurable f ζ → (∀ᵐ z ∂ζ, |f z| ≤ K) →
          Integrable (fun z => f z * ρ z) ζ := fun f K hf hK => hρi.bdd_mul hf hK
      set f : ℝ → Z → ℝ := fun t z => (1 - t) * e z + t * s1 z with hf
      have hfm : ∀ t, AEStronglyMeasurable (f t) ζ := fun t =>
        (me.const_mul _).add (m1.const_mul _)
      have hfr : ∀ t, ∫ z, f t z * ρ z ∂ζ = t * ∫ z, s1 z * ρ z ∂ζ := fun t => by
        have : ∀ z, f t z * ρ z = (1 - t) * (e z * ρ z) + t * (s1 z * ρ z) := fun z => by
          simp only [hf]; ring
        simp only [this]
        rw [integral_add ((bmul e Ke me hKe).const_mul _) ((bmul s1 K1 m1 hK1).const_mul _),
          integral_const_mul, integral_const_mul, oe]; ring
      have hN : ContinuousOn (fun t => ∫ z, |f t z| ∂ζ) (Icc 0 1) := by
        refine continuousOn_of_dominated (bound := fun z => |e z| + |s1 z|)
          (fun t _ => (hfm t).norm) (fun t ht => Eventually.of_forall fun z => ?_)
          (ie.abs.add is1.abs) (Eventually.of_forall fun z => by
            simp only [hf]; fun_prop)
        rw [Real.norm_eq_abs, abs_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
        have := abs_nonneg (e z); have := abs_nonneg (s1 z)
        nlinarith [ht.1, ht.2]
      have hH : ContinuousOn (fun t => t * ∫ z, s1 z * ρ z ∂ζ - gbar * ∫ z, |f t z| ∂ζ) (Icc 0 1) :=
        (continuousOn_id.mul continuousOn_const).sub (continuousOn_const.mul hN)
      have hiv := intermediate_value_Icc zero_le_one hH
      have h00 : (0 : ℝ) * ∫ z, s1 z * ρ z ∂ζ - gbar * ∫ z, |f 0 z| ∂ζ < 0 := by
        simp only [hf, sub_zero, one_mul, zero_mul, add_zero, zero_sub, neg_lt_zero]; positivity
      have h11 : 0 < (1 : ℝ) * ∫ z, s1 z * ρ z ∂ζ - gbar * ∫ z, |f 1 z| ∂ζ := by
        simp only [hf, sub_self, zero_mul, one_mul, zero_add]; linarith
      obtain ⟨t, ht, hroot⟩ := hiv ⟨h00.le, h11.le⟩
      simp only at hroot
      have ht0 : 0 < t := by
        rcases ht.1.lt_or_eq with h | h
        · exact h
        · rw [← h] at hroot; linarith
      have hr : 0 < ∫ z, s1 z * ρ z ∂ζ := lt_of_le_of_lt (by positivity) hin
      have hbd : ∃ K : ℝ, ∀ᵐ z ∂ζ, |f t z| ≤ K := by
        refine ⟨|1 - t| * Ke + |t| * K1, ?_⟩
        filter_upwards [hKe, hK1] with z h1 h2
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]; gcongr
      have hzm : ∫ z, f t z ∂ζ = 0 := by
        simp only [hf]
        rw [integral_add (ie.const_mul _) (is1.const_mul _), integral_const_mul, integral_const_mul,
          ze, z1]; ring
      have hNpos : 0 < ∫ z, |f t z| ∂ζ := by
        have : 0 < t * ∫ z, s1 z * ρ z ∂ζ := by positivity
        by_contra h; push Not at h; nlinarith
      have := hL (f t) ⟨hfm t, hbd, hzm, fun h => by
          rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h.mono fun z hz => by simp [hz])] at hNpos
          simp at hNpos, by
            rw [hfr, abs_of_nonneg (by positivity)]; linarith⟩ _ (obj_deriv hτ h0 (hfm t) hbd hzm)
      rw [hfr] at this
      nlinarith
  · intro hJ s hs D hD
    have huniq := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hD
      (obj_deriv hτ h0 hs.meas hs.bdd hs.mean)
    rw [huniq]
    have hsi := bdd_integrable hs.meas hs.bdd
    have hN : 0 ≤ ∫ z, |s z| ∂ζ := integral_nonneg fun _ => abs_nonneg _
    rcases min_le_iff.1 hJ with h | h
    · have h' : 2 * gbar ≤ jump τ := by exact_mod_cast h
      have := (abs_le.1 hs.bound).2
      nlinarith
    · obtain ⟨K, hK⟩ := hs.bdd
      have hSae : ∀ᵐ z ∂ζ, (ρ z : EReal) ≤ essSup (fun z => (ρ z : EReal)) ζ := ae_le_essSup
      have hIae : ∀ᵐ z ∂ζ, essInf (fun z => (ρ z : EReal)) ζ ≤ (ρ z : EReal) := ae_essInf_le
      unfold osc at h
      generalize essSup (fun z => (ρ z : EReal)) ζ = S at h hSae
      generalize essInf (fun z => (ρ z : EReal)) ζ = I at h hIae
      have hne : (ae ζ).NeBot := inferInstance
      have hSb : S ≠ ⊥ := by
        rintro rfl; obtain ⟨z, hz⟩ := hSae.exists; exact EReal.coe_ne_bot _ (le_bot_iff.1 hz)
      have hIt : I ≠ ⊤ := by
        rintro rfl; obtain ⟨z, hz⟩ := hIae.exists; exact EReal.coe_ne_top _ (top_le_iff.1 hz)
      have hSt : S ≠ ⊤ := by
        rintro rfl
        rw [EReal.top_sub hIt] at h; exact EReal.coe_ne_top _ (top_le_iff.1 h)
      have hIb : I ≠ ⊥ := by
        rintro rfl
        rw [EReal.sub_bot hSb] at h; exact EReal.coe_ne_top _ (top_le_iff.1 h)
      lift S to ℝ using ⟨hSt, hSb⟩
      lift I to ℝ using ⟨hIt, hIb⟩
      have h' : S - I ≤ jump τ := by rw [← EReal.coe_sub] at h; exact_mod_cast h
      have hsr : Integrable (fun z => s z * ρ z) ζ := hρi.bdd_mul hs.meas hK
      have hle : ∫ z, s z * ρ z ∂ζ ≤ ∫ z, (S * max (s z) 0 - I * max (-s z) 0) ∂ζ := by
        refine integral_mono_ae hsr ((hsi.pos_part.const_mul _).sub (hsi.neg_part.const_mul _)) ?_
        filter_upwards [hSae, hIae] with z h1 h2
        have h1' : ρ z ≤ S := by exact_mod_cast h1
        have h2' : I ≤ ρ z := by exact_mod_cast h2
        rcases le_total (s z) 0 with hz | hz
        · rw [max_eq_right hz, max_eq_left (by linarith)]; nlinarith
        · rw [max_eq_left hz, max_eq_right (by linarith)]; nlinarith
      rw [integral_sub (hsi.pos_part.const_mul _) (hsi.neg_part.const_mul _), integral_const_mul,
        integral_const_mul, (parts hsi hs.mean).1, (parts hsi hs.mean).2] at hle
      nlinarith

/-- **Separate execution: intrinsic kinks add.**  With a convex intrinsic cost `κ`, `κ(0) = 0`, on
the same own flow, the twins are locked iff `J + c₊ + c₋ ≥ min{2ḡ, osc(ρ_A)}`, where
`c₊ + c₋ = jump κ`. -/
theorem locks_with_spread_iff (hdim : 2 ≤ Module.rank ℝ (meanZeroL2 ζ)) {ρ : Z → ℝ}
    (hρm : Measurable ρ) (hρ : MemLp ρ 2 ζ) {gbar : ℝ} (hg : 0 < gbar) {τ κ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hκ : ConvexOn ℝ univ κ) (hκ0 : κ 0 = 0) :
    Locks ζ ρ gbar (fun x => τ x + κ x) ↔
      min ((2 * gbar : ℝ) : EReal) (osc ζ ρ) ≤ ((jump τ + jump κ : ℝ) : EReal) := by
  have hL := locks_iff (τ := fun x => τ x + κ x) hdim hρm hρ hg (hτ.add hκ) (by simp [h0, hκ0])
  rw [hL]
  have hj : jump (fun x => τ x + κ x) = jump τ + jump κ := by
    have a := fun (f : ℝ → ℝ) (hf : ConvexOn ℝ univ f) =>
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) (by simp))
    have b := fun (f : ℝ → ℝ) (hf : ConvexOn ℝ univ f) =>
      (hf.hasDerivWithinAt_leftDeriv_of_mem_interior (x := 0) (by simp))
    unfold jump
    have e1 : derivWithin (fun x => τ x + κ x) (Ioi 0) 0 = _ :=
      ((a τ hτ).add (a κ hκ)).derivWithin (uniqueDiffWithinAt_Ioi 0)
    have e2 : derivWithin (fun x => τ x + κ x) (Iio 0) 0 = _ :=
      ((b τ hτ).add (b κ hκ)).derivWithin (uniqueDiffWithinAt_Iio 0)
    rw [e1, e2]
    ring
  rw [hj]

end V77Oscillation
