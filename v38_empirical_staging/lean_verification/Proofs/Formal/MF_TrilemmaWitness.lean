import Mathlib
import Proofs.Formal.MF_Trilemma

/-!
# Re-check probes for Section 2 (after the `MF_Trilemma` re-encoding of 18 Dec 2026)

Written by the re-checker.  Nothing here changes an audited file.

1. `nontrivial_market_hyp` / `trilemma_nontrivial_witness` : a variant of the fixer's
   `Bool × ℕ` instance in which the observed population `𝒫_A` is SAFE under every non-zero fee
   (`𝒲(𝒫_A; R) ≤ 𝒲̄`).  In the fixer's instance `𝒲(𝒫_A; R) = 1{τ_lin < ḡ}`, so (C) fails for
   every rule with `τ_lin < ḡ` because `𝒫_A` itself is unsafe, and the (A)/(B) branches are
   exercised without needing the awakening twin.  Here (C) fails for the smooth gross rule and
   for the netted `L₁` rule ONLY because the dormant twin awakens, so the trilemma's mechanism
   (H1)+(H2)+marginal-fee analysis is what carries the conclusion.

2. `paper_bounded_s2_remark_false` : the paper's remark in (H2), "`E[τ(u0 ± δ₀ s₂)] < ∞` holds
   automatically for bounded `s₂` by the finite-expected-fee condition", is FALSE for
   asymmetric fees in the paper's class.  Counterexample: `τ(u) = (min u 0)²` (convex, `C¹`,
   `τ(0) = τ'(0) = 0`, dominance with `q = 1`), netted, `Ω = ℕ` with law `Geom(3/4)`,
   `u0(n) = -2ⁿ` (integrable, no atom at `0`), `s ≡ 1`.  Then `E[τ(|u0| + c)] = 0 < ∞` for every
   `c ≥ 0`, but `E[τ(u0 - δ s)] = ∞` for every `δ > 0`.
   (The Lean (H2) keeps this integrability as an explicit hypothesis, so `thm_2_8_trilemma` is
   unaffected; only the paper's parenthetical remark is wrong.)
-/

open MeasureTheory Filter Topology Set
open MFSmoothClarke MFNettingAtom MFTrilemma

namespace RecheckSection2

/-! ## 1. A non-trivial instance: `𝒫_A` safe under every non-zero fee -/

/-- The instance's single appended sleeve (same as in `instSetting`). -/
noncomputable abbrev k2 : Sleeve (Bool × ℕ) := instSleeve P0inst Pτinst u0Inst sInst gInst

open Classical in
/-- Same market as `instSetting.M`, but `𝒲(𝒫; R) = 1{τ ≡ 0} + 1{𝒫 = twin ∧ sleeve awake}`. -/
noncomputable def M2 : Market (Bool × ℕ) Bool :=
  { instSetting.M with
    W := fun B R => (if R.IsZero then 1 else 0) + (if B = true ∧ 0 < k2.w R then 1 else 0) }

lemma M2_app (B : Bool) (k : Sleeve (Bool × ℕ)) (hk : k ∈ M2.app B) : B = true ∧ k = k2 := by
  cases B
  · simp [M2, instSetting, instMarket] at hk
  · simp [M2, instSetting, instMarket] at hk; exact ⟨rfl, hk⟩

lemma safeRule_notZero : ¬ safeRule.IsZero := fun h => by
  have := h 1; simp [Rule.fee, safeRule] at this

lemma inClass_iff {R : Rule} : M2.InClass R ↔ instSetting.M.InClass R :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

lemma adm_iff {R : Rule} {k : Sleeve (Bool × ℕ)} :
    M2.Admissible R k ↔ instSetting.M.Admissible R k :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

theorem nontrivial_market_hyp : M2.Hyp where
  w_nonneg := fun R hR => instSetting.hyp.w_nonneg R (inClass_iff.1 hR)
  profitSeeking := fun R hR => instSetting.hyp.profitSeeking R (inClass_iff.1 hR)
  W0 := by
    intro R _ hz
    simp [M2, instSetting, instMarket, hz]
    norm_num
  H1 := by
    intro R _ B _ ⟨k, hk, hw⟩
    obtain ⟨rfl, rfl⟩ := M2_app B k hk
    simp only [M2, instSetting, instMarket, hw, and_self, ite_true]
    split_ifs <;> norm_num
  H2 := by
    intro R hR hz
    obtain ⟨B, hB, k, hk, rest⟩ := instSetting.hyp.H2 R (inClass_iff.1 hR) hz
    exact ⟨B, fun k hk => adm_iff.2 (hB k hk), k, hk, rest⟩
  H3 := by
    refine ⟨safeRule, ⟨safeRule_feeClass, fun h => by simp [safeRule] at h,
      fun h => by simp [safeRule] at h, fun h => by simp [safeRule] at h⟩, rfl, le_rfl, ?_⟩
    simp [M2, instSetting, instMarket, safeRule_notZero]
  lock := by
    intro R _ _ _ B _ hlocked
    cases B
    · rfl
    · have hw : k2.w R = 0 := hlocked _ (by simp [M2, instSetting, instMarket])
      simp [M2, instSetting, instMarket, hw]

noncomputable def S2 : Setting (Bool × ℕ) Bool := ⟨M2, nontrivial_market_hyp⟩

lemma smoothRule_inClass2 : S2.M.InClass smoothRule :=
  ⟨smoothRule_feeClass, fun h => by simp [smoothRule] at h, fun h => by simp [smoothRule] at h,
    fun h => by simp [smoothRule] at h⟩

lemma nettedRule_inClass2 : S2.M.InClass nettedRule := inClass_iff.2 nettedRule_inClass

/-- **Non-triviality.** In `S2` the observed population is safe under every non-zero fee, yet the
smooth gross fee (A) and the netted `L₁` fee (B) both fail (C); the only population that can
breach is the dormant twin, so the failure of (C) is produced by the awakening argument.  The
gross kink attains (C). -/
theorem trilemma_nontrivial_witness :
    (∀ R, ¬ R.IsZero → S2.M.W S2.M.PA R ≤ S2.M.Wbar) ∧
    ¬ PropC S2.M smoothRule ∧ ¬ PropC S2.M nettedRule ∧
    (∃ R, S2.M.InClass R ∧ ¬ PropA R ∧ ¬ PropB R ∧ PropC S2.M R) := by
  refine ⟨?_, trilemma_A_excludes_C S2 smoothRule_inClass2 rfl,
    trilemma_B_excludes_C S2 nettedRule_inClass2 rfl, ?_⟩
  · intro R hz
    simp [S2, M2, instSetting, instMarket, hz]
  · obtain ⟨Rs, hR, -, -, hA, hB, hC⟩ := trilemma_H3_attains_C S2
    exact ⟨Rs, hR, hA, hB, hC⟩

/-! ## 2. The paper's "automatic for bounded `s₂`" remark fails for asymmetric fees -/

/-- `τ_smooth(u) = (min u 0)²`. -/
noncomputable def phiA (u : ℝ) : ℝ := (min u 0) ^ 2

lemma phiA_hasDerivAt (u : ℝ) : HasDerivAt phiA (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · have hev : phiA =ᶠ[𝓝 u] fun x => x ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [phiA, min_eq_left (le_of_lt (show x < 0 from hx))]
    have := (hasDerivAt_pow 2 u).congr_of_eventuallyEq hev
    rw [min_eq_left h.le]; simpa using this
  · subst h
    simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Tendsto (fun t : ℝ => min t 0) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => min t 0) (𝓝 0) (𝓝 (min 0 0)) :=
        (continuous_id.min continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [phiA, zero_add, min_self, smul_eq_mul]
    rcases lt_or_gt_of_ne ht' with h1 | h1
    · rw [min_eq_left h1.le]; field_simp; ring
    · rw [min_eq_right h1.le]; simp
  · have hev : phiA =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp [phiA, min_eq_right (le_of_lt (show 0 < x from hx))]
    have := (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    rw [min_eq_right h.le]; simpa using this

lemma phiA_deriv : deriv phiA = fun u => 2 * min u 0 :=
  funext fun u => (phiA_hasDerivAt u).deriv

lemma phiA_differentiable : Differentiable ℝ phiA :=
  fun u => (phiA_hasDerivAt u).differentiableAt

/-- The netted asymmetric rule `τ(u) = (min u 0)²` (`τ_lin = 0`). -/
noncomputable def asymRule : Rule := ⟨0, phiA, true⟩

lemma asymRule_feeClass : asymRule.FeeClass where
  τlin_nonneg := le_rfl
  φ_convex := by
    show ConvexOn ℝ univ phiA
    refine MonotoneOn.convexOn_of_deriv convex_univ phiA_differentiable.continuous.continuousOn
      (phiA_differentiable.differentiableOn) ?_
    rw [phiA_deriv]
    intro x _ y _ hxy
    show 2 * min x 0 ≤ 2 * min y 0
    have := min_le_min_right 0 hxy
    linarith
  φ_C1 := by
    show ContDiff ℝ 1 phiA
    rw [contDiff_one_iff_deriv, phiA_deriv]
    exact ⟨phiA_differentiable, continuous_const.mul (continuous_id.min continuous_const)⟩
  φ_zero := by simp [asymRule, phiA]
  φ_deriv_zero := by show deriv phiA 0 = 0; rw [phiA_deriv]; simp
  dominance := ⟨1, 1, one_pos, zero_le_one, fun u hu => by
    show |phiA u / u| ≤ 1 * (1 + |u| ^ (1 : ℝ))
    rw [Real.rpow_one]
    rcases lt_or_gt_of_ne hu with h | h
    · rw [phiA, min_eq_left h.le, show u ^ 2 / u = u by field_simp]
      linarith [abs_nonneg u]
    · rw [phiA, min_eq_right h.le]; simp; positivity⟩

/-- `Geom(3/4)` on `ℕ`. -/
noncomputable abbrev PG : Measure ℕ := ProbabilityTheory.geometricMeasure qThreeQ

/-- Heavy-left-tailed background flow `u0(n) = -2ⁿ`: integrable, `E[u0²] = ∞`. -/
noncomputable def u0A (n : ℕ) : ℝ := -(2 : ℝ) ^ n

lemma qThreeQ_val : ((qThreeQ : unitInterval) : ℝ) = 3 / 4 := rfl

lemma integrable_u0A : Integrable u0A PG := by
  rw [ProbabilityTheory.integrable_geometricMeasure_iff qThreeQ_ne]
  have h : Summable (fun n : ℕ => (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine h.congr fun n => ?_
  rw [qThreeQ_val, u0A, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
  rw [show (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) ^ n * 2 ^ n by
    rw [← mul_pow]; norm_num]
  ring

lemma pAtom_u0A : pAtom PG u0A = 0 := by
  have : {n : ℕ | u0A n = 0} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
    have h : u0A n = 0 := hn
    have : (0 : ℝ) < 2 ^ n := by positivity
    simp [u0A] at h
  simp [pAtom, this]

/-- **The paper's remark fails.** All of the paper's netted conditions hold (fee class,
`E|u0| < ∞`, `p_atom = 0`, `E[τ(|u0| + c)] < ∞` for every `c ≥ 0`), `s ≡ 1` is bounded, yet
`E[τ(u0 - δ s)] = ∞` for every `δ > 0`. -/
theorem paper_bounded_s2_remark_false :
    asymRule.FeeClass ∧ asymRule.netted = true ∧ Integrable u0A PG ∧ pAtom PG u0A = 0 ∧
    (∀ c : ℝ, 0 ≤ c → Integrable (fun n => asymRule.fee (|u0A n| + c)) PG) ∧
    (∀ n : ℕ, |(fun _ : ℕ => (1 : ℝ)) n| ≤ 1) ∧
    (∀ δ : ℝ, 0 < δ → ¬ Integrable (fun n => asymRule.fee (u0A n - δ * 1)) PG) := by
  refine ⟨asymRule_feeClass, rfl, integrable_u0A, pAtom_u0A, ?_, fun _ => by simp, ?_⟩
  · intro c hc
    refine (integrable_zero ℕ ℝ PG).congr (Eventually.of_forall fun n => ?_)
    have : 0 ≤ |u0A n| + c := by positivity
    simp [Rule.fee, asymRule, phiA, min_eq_right this]
  · intro δ hδ hint
    rw [ProbabilityTheory.integrable_geometricMeasure_iff qThreeQ_ne] at hint
    have ht := hint.tendsto_atTop_zero
    have hge : ∀ n : ℕ, (3 / 4 : ℝ) ≤
        (1 - ((qThreeQ : unitInterval) : ℝ)) ^ n * (qThreeQ : ℝ) *
          ‖asymRule.fee (u0A n - δ * 1)‖ := by
      intro n
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hneg : u0A n - δ * 1 ≤ 0 := by simp only [u0A]; linarith
      have hfee : asymRule.fee (u0A n - δ * 1) = (2 ^ n + δ) ^ 2 := by
        have e : asymRule.fee (u0A n - δ * 1) = phiA (u0A n - δ * 1) := by
          simp [Rule.fee, asymRule]
        rw [e, phiA, min_eq_left hneg, u0A]; ring
      rw [hfee, qThreeQ_val, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : (4 : ℝ) ^ n ≤ (2 ^ n + δ) ^ 2 := by
        rw [show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        nlinarith
      have h14 : (1 - 3 / 4 : ℝ) ^ n * 4 ^ n = 1 := by
        rw [← mul_pow]; norm_num
      have hpos : (0 : ℝ) ≤ (1 - 3 / 4 : ℝ) ^ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hpos]
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    linarith [hN N le_rfl, hge N]

end RecheckSection2

#print axioms RecheckSection2.nontrivial_market_hyp
#print axioms RecheckSection2.trilemma_nontrivial_witness
#print axioms RecheckSection2.paper_bounded_s2_remark_false
