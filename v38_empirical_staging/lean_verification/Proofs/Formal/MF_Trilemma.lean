import Mathlib
import Proofs.Formal.MF_SmoothClarke
import Proofs.Formal.MF_NettingAtom

/-!
# Theorem 2.8 (`thm:mf_trilemma`): the model-free certification trilemma

Paper: `Paper1_Elevated_Adaptive_AI_Main.tex`, Section 2, Theorem 2.8 (version of 18 Dec 2026,
with the finite-expected-netted-fee condition `E[τ(|u0| + c)] < ∞` for every `c ≥ 0`).

## Encoding (revised: the market primitives are FIXED data of the setting)

* A **rule** `R : Rule` is only the fee and its assessment mode:
  `τ(u) = τ_lin |u| + τ_smooth(u)` (`R.τlin`, `R.φ`) and `R.netted : Bool` (gross if `false`).
  `Rule.FeeClass` is the paper's fee-shape class: `τ_lin ≥ 0`; `τ_smooth` convex, `C¹`,
  `τ_smooth(0) = τ_smooth'(0) = 0`, local dominance bound of Theorem 2.5.
* A **market** `M : Market Ω Pop` fixes, once and for all,
  - the baseline public law `ℙ_0 = M.P0` and the **law map** `R ↦ ℙ_τ = M.law R` (the
    equilibrium law induced by the rule; a probability for every rule; `ℙ_τ = ℙ_0` when
    `τ ≡ 0`);
  - the firm's **background flow** `u0 = M.u0` (measurable);
  - the populations: the observed `𝒫_A = M.PA`, the appended sleeves `M.app B` of each
    population `B` (`𝒫_B = 𝒫_A ∪ M.app B`, `M.app 𝒫_A = ∅`), the welfare functional
    `𝒲 = M.W`, the bound `𝒲̄ = M.Wbar` and `ḡ = M.gbar > 0`.
  A rule therefore no longer chooses its own law or background flow.
* `M.InClass R` is the trilemma's rule class **relative to the market**: the fee shape is in
  `FeeClass`, and if `R` is netted then, under `ℙ_τ = M.law R`, `u0` is integrable
  (`E|u0| < ∞`, the standing assumption of Theorem 2.7, whose part (ii) the paper's proof
  invokes), `p_atom = ℙ_τ(u0 = 0) = 0`, and the **expected netted fee is finite**:
  `E_{ℙ_τ}[τ(|u0| + c)] < ∞` for every `c ≥ 0`.
* An **appended sleeve** `k : Sleeve Ω` is a fixed object across rules: its signal `s`, its gross
  profit `Π^gross(·; ℙ)` as a function of the public law (`k.Pig ℙ`), its marginal
  profitability `g_k(ℙ)` (`k.g ℙ`), and the exposure `k.w R` it chooses under each rule.
* `M.Admissible R k` is membership of a sleeve in `𝔓_dorm(𝒫_A; ḡ)` of Theorem 2.6 at
  `ℙ_τ = M.law R`: `Π^gross(·;ℙ_0)` differentiable at `0` with `g_k(ℙ_0) ≤ 0` (dormant at
  `τ ≡ 0`, by Assumption 2.4 with zero fee), `E|s| < ∞`, `μ_k = E|s| > 0`,
  `E[τ(±δ₀ s)] < ∞` for some `δ₀ > 0`, `Π^gross(·;ℙ_τ)` differentiable at `0`, and
  `|g_k(ℙ_τ)|/μ_k ≤ ḡ`.  The class `𝔓_R = M.cls R` is **defined** as the populations all of
  whose appended sleeves are admissible, so `𝒫_A ∈ 𝔓_R` is a theorem.
* `M.Hyp` collects the hypotheses of Theorem 2.8, all quantified only over rules in
  `M.InClass` (hence only over the fixed law map and background flow):
  nonnegative exposures and **Assumption 2.4** (`ProfitSeeking`, Stage 1) for every sleeve
  under every class rule; `W0` (`𝒲(𝒫_A;0) > 𝒲̄`); `H1`, `H2`, `H3` as in the paper; and
  `lock` (see below).

## Clarke subdifferential
As in Stage 1, `∂_C τ(0)` is replaced by `[τ'_-(0), τ'_+(0)]`; for the convex fees here the two
coincide (Clarke 1990, Prop. 2.2.7), which is not proved in Lean.
`τ'_±(0) = ±τ_lin` is proved (`MFSmoothClarke.thm_2_6_L1_kink`).

## Where the analytic facts come from (no hypothesis assumes a marginal fee)
* gross marginal fee `lim E[τ(ws)]/w = τ_lin E|s|`: `MFSmoothClarke.tendsto_convex_fee_quotient`
  + `thm_2_6_L1_kink` + `integral_pos_add_neg` (`gross_objective_rightDeriv`);
* netted marginal fee `d/dw E[τ(u0 + w s)]|₀ = E[(τ_lin sgn u0 + τ_smooth'(u0)) s]` when
  `p_atom = 0`: `MFNettingAtom.totalNetFee_awakens` (`netted_awakens`).

## The `lock` hypothesis (needed for the converse only)
`lock`: for a gross class rule with `τ_lin ≥ ḡ`, a twin `𝒫_B ∈ 𝔓_R` all of whose appended
sleeves stay at `w = 0` has `𝒲(𝒫_B; R) = 𝒲(𝒫_A; R)`.  It encodes exactly the paper's step
"every appended sleeve stays at `w_k = 0`, so `𝒫_B` behaves as `𝒫_A` under `τ` and
`𝒲(𝒫_B;τ) = 𝒲(𝒫_A;τ)`" (proof of Theorem 2.6, sufficiency, invoked verbatim in the proof of
Theorem 2.8, "the gross kink attains (C)").  The paper uses this step implicitly: it holds
whenever `𝒲(𝒫; R)` depends on the population only through its realised post-intervention
behaviour (the flows it submits), which the paper's Definition 2.3 does not state.  It cannot be
derived from the other hypotheses, because `𝒲` is an arbitrary functional of `(𝒫, R)`.  It is
used only by `trilemma_H3_attains_C`, and only at the (H3) rule; it is stated for gross class
rules with `τ_lin ≥ ḡ` only (the rules to which Theorem 2.6's sufficiency applies).
-/

open MeasureTheory Filter Topology Set

namespace MFTrilemma

open MFSmoothClarke MFNettingAtom

/-! ## Rules and the fee class -/

/-- A static fee rule: `τ(u) = τ_lin|u| + τ_smooth(u)` and its assessment mode. -/
structure Rule where
  τlin : ℝ
  φ : ℝ → ℝ
  netted : Bool

namespace Rule

/-- The fee `τ(u) = τ_lin |u| + τ_smooth(u)`. -/
def fee (R : Rule) (u : ℝ) : ℝ := R.τlin * |u| + R.φ u

/-- Fee is identically zero (`τ ≡ 0`). -/
def IsZero (R : Rule) : Prop := ∀ u, R.fee u = 0

/-- The fee-shape class of Theorem 2.8. -/
structure FeeClass (R : Rule) : Prop where
  τlin_nonneg : 0 ≤ R.τlin
  φ_convex : ConvexOn ℝ univ R.φ
  φ_C1 : ContDiff ℝ 1 R.φ
  φ_zero : R.φ 0 = 0
  φ_deriv_zero : deriv R.φ 0 = 0
  dominance : ∃ C q : ℝ, 0 < C ∧ 0 ≤ q ∧ ∀ u : ℝ, u ≠ 0 → |R.φ u / u| ≤ C * (1 + |u| ^ q)

variable {R : Rule}

lemma fee_zero (hR : R.FeeClass) : R.fee 0 = 0 := by
  simp [fee, hR.φ_zero]

lemma φ_differentiable (hR : R.FeeClass) : Differentiable ℝ R.φ :=
  hR.φ_C1.differentiable (by norm_num)

lemma φ_hasDerivAt (hR : R.FeeClass) : HasDerivAt R.φ 0 0 := by
  have h := ((φ_differentiable hR) 0).hasDerivAt
  rwa [hR.φ_deriv_zero] at h

lemma fee_convex (hR : R.FeeClass) : ConvexOn ℝ univ R.fee := by
  have h1 : ConvexOn ℝ univ (fun u : ℝ => R.τlin • ‖u‖) :=
    (convexOn_univ_norm (E := ℝ)).smul hR.τlin_nonneg
  refine (h1.add hR.φ_convex).congr ?_
  intro u _
  simp [fee, Real.norm_eq_abs, smul_eq_mul]

/-- One-sided derivatives of the fee at `0`: `τ'_+(0) = τ_lin`, `τ'_-(0) = -τ_lin`. -/
lemma fee_oneSided (hR : R.FeeClass) :
    derivWithin R.fee (Ioi 0) 0 = R.τlin ∧ derivWithin R.fee (Iio 0) 0 = -R.τlin :=
  thm_2_6_L1_kink R.τlin (φ_hasDerivAt hR)

lemma φ_nonneg (hR : R.FeeClass) (x : ℝ) : 0 ≤ R.φ x := by
  have := tangent_le hR.φ_convex (φ_differentiable hR) x
  rw [hR.φ_zero, hR.φ_deriv_zero] at this
  linarith

lemma fee_nonneg (hR : R.FeeClass) (x : ℝ) : 0 ≤ R.fee x := by
  have := φ_nonneg hR x
  have := hR.τlin_nonneg
  unfold fee; positivity

/-- The fee is nondecreasing on `[0, ∞)`. -/
lemma fee_mono (hR : R.FeeClass) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : R.fee x ≤ R.fee y := by
  have hφ : R.φ x ≤ R.φ y := by
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · have hd := φ_differentiable hR
      have hmono := hR.φ_convex.monotoneOn_deriv (fun z _ => hd z)
      have h0 : deriv R.φ 0 ≤ deriv R.φ x := hmono (mem_univ _) (mem_univ _) hx
      have hs := hR.φ_convex.deriv_le_slope (mem_univ x) (mem_univ y) h (hd x)
      rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
      rw [hR.φ_deriv_zero] at h0
      nlinarith
  have := hR.τlin_nonneg
  unfold fee
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  nlinarith

lemma fee_continuous (hR : R.FeeClass) : Continuous R.fee :=
  (continuous_const.mul continuous_abs).add (φ_differentiable hR).continuous

/-- In the class, `τ ≡ 0` forces `τ_lin = 0`. -/
lemma τlin_eq_zero_of_isZero (hR : R.FeeClass) (hz : R.IsZero) : R.τlin = 0 := by
  have h := hz 1
  have := φ_nonneg hR 1
  have := hR.τlin_nonneg
  simp only [fee, abs_one, mul_one] at h
  linarith

end Rule

/-! ## Sleeves, objectives and the market -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An appended sleeve, fixed across rules: signal `s`, gross profit `Π^gross(·; ℙ)` and
marginal profitability `g(ℙ)` as functions of the public law, and the exposure `w R` it
chooses under each rule. -/
structure Sleeve (Ω : Type*) [MeasurableSpace Ω] where
  s : Ω → ℝ
  Pig : Measure Ω → ℝ → ℝ
  g : Measure Ω → ℝ
  w : Rule → ℝ

/-- The sleeve's net objective, eq. (mf_sleeve_obj), under law `P` and background flow `u0`:
gross: `Π(w) = Π^gross(w) - E[τ(w s)]`; netted: `Π(w) = Π^gross(w) - E[τ(u0 + w s)]`
(the constant `E[τ(u0)]` does not affect `D_+Π(0)`). -/
noncomputable def objectiveOf (P : Measure Ω) (u0 : Ω → ℝ) (R : Rule) (s : Ω → ℝ)
    (Pig : ℝ → ℝ) : ℝ → ℝ :=
  if R.netted then fun w => Pig w - totalNetFee P u0 s R.τlin R.φ w
  else netObjective P Pig R.fee s

/-- **The market of Theorem 2.8**: fixed law map, background flow, populations and welfare. -/
structure Market (Ω : Type*) [MeasurableSpace Ω] (Pop : Type*) where
  /-- baseline public law `ℙ_0` -/
  P0 : Measure Ω
  /-- the equilibrium law map `τ ↦ ℙ_τ` -/
  law : Rule → Measure Ω
  law_prob : ∀ R, IsProbabilityMeasure (law R)
  law_zero : ∀ R, R.IsZero → law R = P0
  /-- the firm's background flow -/
  u0 : Ω → ℝ
  u0_meas : Measurable u0
  PA : Pop
  app : Pop → Set (Sleeve Ω)
  app_PA : app PA = ∅
  W : Pop → Rule → ℝ
  Wbar : ℝ
  gbar : ℝ
  gbar_pos : 0 < gbar

variable {Pop : Type*}

namespace Market

variable (M : Market Ω Pop)

/-- `μ_k = E_{ℙ_τ}|s|`. -/
noncomputable def mu (R : Rule) (k : Sleeve Ω) : ℝ := ∫ ω, |k.s ω| ∂(M.law R)

/-- The sleeve's net objective under rule `R` in this market. -/
noncomputable def objective (R : Rule) (k : Sleeve Ω) : ℝ → ℝ :=
  objectiveOf (M.law R) M.u0 R k.s (k.Pig (M.law R))

/-- The rule class of Theorem 2.8 relative to the market's law map and background flow. -/
structure InClass (R : Rule) : Prop where
  fee : R.FeeClass
  u0_int : R.netted = true → Integrable M.u0 (M.law R)
  noAtom : R.netted = true → pAtom (M.law R) M.u0 = 0
  finiteFee : R.netted = true → ∀ c : ℝ, 0 ≤ c →
    Integrable (fun ω => R.fee (|M.u0 ω| + c)) (M.law R)

/-- Membership of an appended sleeve in `𝔓_dorm(𝒫_A; ḡ)` (Theorem 2.6) at `ℙ_τ = M.law R`. -/
structure Admissible (R : Rule) (k : Sleeve Ω) : Prop where
  baseline_deriv : HasDerivAt (k.Pig M.P0) (k.g M.P0) 0
  dormant0 : k.g M.P0 ≤ 0
  int_s : Integrable k.s (M.law R)
  mu_pos : 0 < M.mu R k
  int_fee : ∃ δ0 > 0, Integrable (fun ω => R.fee (δ0 * k.s ω)) (M.law R) ∧
    Integrable (fun ω => R.fee (-δ0 * k.s ω)) (M.law R)
  hasDeriv : HasDerivAt (k.Pig (M.law R)) (k.g (M.law R)) 0
  gbound : |k.g (M.law R)| / M.mu R k ≤ M.gbar

/-- The class `𝔓_R = 𝔓_dorm(𝒫_A; ḡ)` at the law of `R`: the populations all of whose appended
sleeves are admissible (this includes `𝒫_A`, which has none). -/
def cls (R : Rule) : Set Pop := {B | ∀ k ∈ M.app B, M.Admissible R k}

lemma PA_mem (R : Rule) : M.PA ∈ M.cls R := by
  intro k hk
  rw [M.app_PA] at hk
  exact absurd hk (notMem_empty k)

/-- **Hypotheses of Theorem 2.8**, all quantified only over class rules of this market. -/
structure Hyp : Prop where
  /-- nonnegative-exposure convention -/
  w_nonneg : ∀ R, M.InClass R → ∀ B, ∀ k ∈ M.app B, 0 ≤ k.w R
  /-- Assumption 2.4 for every sleeve under every class rule -/
  profitSeeking : ∀ R, M.InClass R → ∀ B, ∀ k ∈ M.app B,
    ProfitSeeking (M.objective R k) (k.w R)
  /-- `𝒲(𝒫_A; 0) > 𝒲̄` -/
  W0 : ∀ R, M.InClass R → R.IsZero → M.Wbar < M.W M.PA R
  /-- (H1) awakening breaches -/
  H1 : ∀ R, M.InClass R → ∀ B ∈ M.cls R, (∃ k ∈ M.app B, 0 < k.w R) → M.Wbar < M.W B R
  /-- (H2) richness -/
  H2 : ∀ R, M.InClass R → ¬ R.IsZero → ∃ B ∈ M.cls R, ∃ k ∈ M.app B,
    k.g M.P0 ≤ 0 ∧ 0 < k.g (M.law R) ∧
    (R.netted = true →
      (∫ ω, (R.τlin * Real.sign (M.u0 ω) + deriv R.φ (M.u0 ω)) * k.s ω ∂(M.law R)
          < k.g (M.law R) ∧
        ∃ δ > 0, Integrable (fun ω => R.fee (M.u0 ω + δ * k.s ω)) (M.law R) ∧
          Integrable (fun ω => R.fee (M.u0 ω - δ * k.s ω)) (M.law R)))
  /-- (H3) a gross kink makes the observed population safe -/
  H3 : ∃ Rs, M.InClass Rs ∧ Rs.netted = false ∧ M.gbar ≤ Rs.τlin ∧ M.W M.PA Rs ≤ M.Wbar
  /-- the paper's implicit step "locked twins behave as `𝒫_A`" (see the module docstring) -/
  lock : ∀ R, M.InClass R → R.netted = false → M.gbar ≤ R.τlin →
    ∀ B ∈ M.cls R, (∀ k ∈ M.app B, k.w R = 0) → M.W B R = M.W M.PA R

end Market

/-- **The setting of Theorem 2.8**: a market together with the hypotheses. -/
structure Setting (Ω : Type*) [MeasurableSpace Ω] (Pop : Type*) where
  M : Market Ω Pop
  hyp : M.Hyp

/-! ## Analytic lemmas -/

section Analytic

variable (M : Market Ω Pop)

/-- **Gross marginal fee.** Under gross assessment, for an admissible sleeve,
`D_+Π(0) = g(ℙ_τ) - τ_lin μ` (proved from Stage 1's monotone/dominated convergence lemma). -/
theorem gross_objective_rightDeriv {R : Rule} (hR : M.InClass R) (hgross : R.netted = false)
    {k : Sleeve Ω} (hk : M.Admissible R k) :
    HasRightDerivZero (M.objective R k) (k.g (M.law R) - R.τlin * M.mu R k) := by
  have := M.law_prob R
  obtain ⟨δ0, hδ0, hplus, -⟩ := hk.int_fee
  have hF := tendsto_convex_fee_quotient (Rule.fee_convex hR.fee) (Rule.fee_zero hR.fee)
    hk.int_s hδ0 hplus
  have hD := netObjective_rightDeriv (Rule.fee_zero hR.fee)
    (HasRightDerivZero.of_hasDerivAt hk.hasDeriv) hF
  have hmf : marginalFee (M.law R) R.fee k.s = R.τlin * M.mu R k := by
    obtain ⟨hp, hm⟩ := Rule.fee_oneSided hR.fee
    unfold marginalFee Market.mu
    rw [hp, hm, ← integral_pos_add_neg hk.int_s]
    ring
  rw [hmf] at hD
  simpa [Market.objective, objectiveOf, hgross] using hD

/-- **Gross awakening under (A).** -/
theorem gross_awakens_of_A (hH : M.Hyp) {R : Rule} (hR : M.InClass R)
    (hgross : R.netted = false) (hA : R.τlin = 0) {B : Pop} {k : Sleeve Ω} (hk : k ∈ M.app B)
    (hadm : M.Admissible R k) (hg : 0 < k.g (M.law R)) : 0 < k.w R := by
  have hD := gross_objective_rightDeriv M hR hgross hadm
  rw [hA, zero_mul, sub_zero] at hD
  exact (hH.profitSeeking R hR B k hk _ hD).awaken hg

/-- **Gross lock under a kink `τ_lin ≥ ḡ`** (sufficiency half of Theorem 2.6 for this class). -/
theorem gross_locked_of_kink (hH : M.Hyp) {R : Rule} (hR : M.InClass R)
    (hgross : R.netted = false) (hkink : M.gbar ≤ R.τlin) {B : Pop} {k : Sleeve Ω}
    (hk : k ∈ M.app B) (hadm : M.Admissible R k) : k.w R = 0 := by
  have hD := gross_objective_rightDeriv M hR hgross hadm
  have hmu : 0 < M.mu R k := hadm.mu_pos
  have hg : k.g (M.law R) ≤ M.gbar * M.mu R k := by
    have := (div_le_iff₀ hmu).mp hadm.gbound
    linarith [le_abs_self (k.g (M.law R))]
  have hle : k.g (M.law R) - R.τlin * M.mu R k ≤ 0 := by nlinarith
  exact (hH.profitSeeking R hR B k hk _ hD).stay hle

/-- **Netted awakening** (`p_atom = 0`): if `g(ℙ_τ) > E[τ'(u0) s]` and `E[τ(u0 ± δ s)] < ∞`,
then `D_+Π(0) = g(ℙ_τ) - E[τ'(u0) s] > 0` and the sleeve awakens. -/
theorem netted_awakens (hH : M.Hyp) {R : Rule} (hR : M.InClass R) (hnet : R.netted = true)
    {B : Pop} {k : Sleeve Ω} (hk : k ∈ M.app B) (hadm : M.Admissible R k) {δ : ℝ} (hδ : 0 < δ)
    (hplus : Integrable (fun ω => R.fee (M.u0 ω + δ * k.s ω)) (M.law R))
    (hminus : Integrable (fun ω => R.fee (M.u0 ω - δ * k.s ω)) (M.law R))
    (hg : ∫ ω, (R.τlin * Real.sign (M.u0 ω) + deriv R.φ (M.u0 ω)) * k.s ω ∂(M.law R)
      < k.g (M.law R)) :
    0 < k.w R := by
  have := M.law_prob R
  have hu0 := hR.u0_int hnet
  have hφp : Integrable (fun ω => R.φ (M.u0 ω + δ * k.s ω)) (M.law R) := by
    refine (hplus.sub ((integrable_abs_add hu0 hadm.int_s δ).const_mul R.τlin)).congr
      (Eventually.of_forall fun ω => ?_)
    simp [Rule.fee]
  have hφm : Integrable (fun ω => R.φ (M.u0 ω - δ * k.s ω)) (M.law R) := by
    have ha : Integrable (fun ω => |M.u0 ω - δ * k.s ω|) (M.law R) :=
      (hu0.sub (hadm.int_s.const_mul δ)).abs
    refine (hminus.sub (ha.const_mul R.τlin)).congr (Eventually.of_forall fun ω => ?_)
    simp [Rule.fee]
  obtain ⟨hd, hpos⟩ := totalNetFee_awakens hR.fee.φ_convex (Rule.φ_differentiable hR.fee)
    M.u0_meas hu0 hadm.int_s δ hδ hφp hφm R.τlin (hR.noAtom hnet) (k.g (M.law R))
    (k.Pig (M.law R)) hadm.hasDeriv hg
  have hD : HasRightDerivZero (M.objective R k) (k.g (M.law R) -
      ∫ ω, (R.τlin * Real.sign (M.u0 ω) + deriv R.φ (M.u0 ω)) * k.s ω ∂(M.law R)) := by
    have := HasRightDerivZero.of_hasDerivAt hd
    simpa [Market.objective, objectiveOf, hnet] using this
  exact (hH.profitSeeking R hR B k hk _ hD).awaken hpos

/-- Two-sided version of the paper's "automatic for bounded `s₂`" remark: if `|s| ≤ K`,
`δ > 0`, and the expected fee is finite at `±(|u0| + δK)`, then `E[τ(u0 ± δ s)] < ∞`.
(The paper's finite-expected-fee condition controls only `τ(+(|u0| + c))`; for an even fee, or
whenever `u0 ≥ δK`, that side suffices — see `fee_shift_integrable_of_pos`.) -/
theorem fee_shift_integrable {P : Measure Ω} {R : Rule} (hR : R.FeeClass) {u0 s : Ω → ℝ}
    (hu0 : Measurable u0) (hs : Measurable s) {K δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ ω, |s ω| ≤ K) (σ : ℝ) (hσ : |σ| = 1)
    (hpos : Integrable (fun ω => R.fee (|u0 ω| + δ * K)) P)
    (hneg : Integrable (fun ω => R.fee (-(|u0 ω| + δ * K))) P) :
    Integrable (fun ω => R.fee (u0 ω + σ * δ * s ω)) P := by
  refine Integrable.mono' (hpos.add hneg)
    ((Rule.fee_continuous hR).measurable.comp
      (hu0.add ((hs.const_mul (σ * δ))))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Rule.fee_nonneg hR _)]
  show R.fee (u0 ω + σ * δ * s ω) ≤ R.fee (|u0 ω| + δ * K) + R.fee (-(|u0 ω| + δ * K))
  set a := |u0 ω| + δ * K
  have hx : |u0 ω + σ * δ * s ω| ≤ a := by
    calc |u0 ω + σ * δ * s ω| ≤ |u0 ω| + |σ * δ * s ω| := abs_add_le _ _
      _ = |u0 ω| + δ * |s ω| := by rw [abs_mul, abs_mul, hσ, abs_of_pos hδ, one_mul]
      _ ≤ a := by have := hK ω; nlinarith
  have hn1 := Rule.fee_nonneg hR (-a)
  -- convexity: on `[-a, a]` the fee is below the larger endpoint value
  set x := u0 ω + σ * δ * s ω
  rcases le_total 0 x with h | h
  · have := Rule.fee_mono hR h (le_trans (le_abs_self x) hx); linarith
  · -- `τ(x) ≤ τ(-a)` for `-a ≤ x ≤ 0`, via `τ(x) ≤ max(τ(-a), τ(0)) = τ(-a)`
    have hxa : -a ≤ x := by linarith [neg_abs_le x]
    have ha0 : 0 ≤ a := le_trans (abs_nonneg _) hx
    rcases eq_or_lt_of_le ha0 with ha | ha
    · have : x = 0 := by linarith
      rw [this, Rule.fee_zero hR]; linarith [Rule.fee_nonneg hR (|u0 ω| + δ * K)]
    · have hconv := (Rule.fee_convex hR).2 (mem_univ (-a)) (mem_univ 0)
        (show (0:ℝ) ≤ -x / a by apply div_nonneg <;> linarith)
        (show (0:ℝ) ≤ 1 + x / a by
          rw [show 1 + x / a = (a + x) / a by field_simp]; apply div_nonneg <;> linarith)
        (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Rule.fee_zero hR] at hconv
      have hxeq : -x / a * -a = x := by field_simp
      rw [hxeq] at hconv
      have : -x / a * R.fee (-a) ≤ R.fee (-a) := by
        have h1 : -x / a ≤ 1 := by rw [div_le_one ha]; linarith
        nlinarith
      linarith [Rule.fee_nonneg hR (|u0 ω| + δ * K)]

/-- One-sided version: if `u0 ≥ δK` everywhere and `|s| ≤ K`, the paper's finite-expected-fee
condition at `c = δK` alone gives `E[τ(u0 ± δ s)] < ∞`. -/
theorem fee_shift_integrable_of_pos {P : Measure Ω} {R : Rule} (hR : R.FeeClass)
    {u0 s : Ω → ℝ} (hu0 : Measurable u0) (hs : Measurable s) {K δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ ω, |s ω| ≤ K) (hu0K : ∀ ω, δ * K ≤ u0 ω) (σ : ℝ) (hσ : |σ| = 1)
    (hpos : Integrable (fun ω => R.fee (|u0 ω| + δ * K)) P) :
    Integrable (fun ω => R.fee (u0 ω + σ * δ * s ω)) P := by
  refine Integrable.mono' hpos
    ((Rule.fee_continuous hR).measurable.comp
      (hu0.add ((hs.const_mul (σ * δ))))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Rule.fee_nonneg hR _)]
  have hb : |σ * δ * s ω| ≤ δ * K := by
    rw [abs_mul, abs_mul, hσ, abs_of_pos hδ, one_mul]
    have := hK ω; nlinarith
  have h1 := neg_abs_le (σ * δ * s ω)
  have h2 := le_abs_self (σ * δ * s ω)
  have hu := hu0K ω
  apply Rule.fee_mono hR (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith

end Analytic

/-! ## Properties (A), (B), (C) and the trilemma -/

/-- Property (A): zero first-order flow distortion, `τ_lin = 0` (i.e. `τ'(0) = 0`). -/
def PropA (R : Rule) : Prop := R.τlin = 0

/-- Property (B): the fee is assessed on firm-level netted flow. -/
def PropB (R : Rule) : Prop := R.netted = true

/-- Property (C): price-certifiable safety against dormant twins,
`𝒲(𝒫_B; R) ≤ 𝒲̄` for every `𝒫_B ∈ 𝔓_R`. -/
def PropC (M : Market Ω Pop) (R : Rule) : Prop := ∀ B ∈ M.cls R, M.W B R ≤ M.Wbar

/-- Core step: under (A) or (B), (C) fails. -/
theorem not_C_of_A_or_B (S : Setting Ω Pop) {R : Rule} (hR : S.M.InClass R)
    (hAB : PropA R ∨ PropB R) : ¬ PropC S.M R := by
  intro hC
  by_cases hz : R.IsZero
  · have h1 := hC S.M.PA (S.M.PA_mem R)
    have h2 := S.hyp.W0 R hR hz
    linarith
  · obtain ⟨B, hB, k, hk, _hg0, hg, hnet⟩ := S.hyp.H2 R hR hz
    have hadm := hB k hk
    have hw : 0 < k.w R := by
      cases hn : R.netted with
      | false =>
        have hA : R.τlin = 0 := by
          rcases hAB with h | h
          · exact h
          · simp [PropB, hn] at h
        exact gross_awakens_of_A S.M S.hyp hR hn hA hk hadm hg
      | true =>
        obtain ⟨hlt, δ, hδ, hp, hm⟩ := hnet hn
        exact netted_awakens S.M S.hyp hR hn hk hadm hδ hp hm hlt
    have h1 := S.hyp.H1 R hR B hB ⟨k, hk, hw⟩
    have h2 := hC B hB
    linarith

/-- **Theorem 2.8, "(A) excludes (C)".** -/
theorem trilemma_A_excludes_C (S : Setting Ω Pop) {R : Rule} (hR : S.M.InClass R)
    (hA : PropA R) : ¬ PropC S.M R :=
  not_C_of_A_or_B S hR (Or.inl hA)

/-- **Theorem 2.8, "(B) excludes (C)"** (netted, `p_atom = 0`, `τ_lin = 0` or `τ_lin > 0`). -/
theorem trilemma_B_excludes_C (S : Setting Ω Pop) {R : Rule} (hR : S.M.InClass R)
    (hB : PropB R) : ¬ PropC S.M R :=
  not_C_of_A_or_B S hR (Or.inr hB)

/-- **Theorem 2.8, "in particular".**  No class rule satisfies (A), (B) and (C). -/
theorem trilemma_no_ABC (S : Setting Ω Pop) {R : Rule} (hR : S.M.InClass R) :
    ¬ (PropA R ∧ PropB R ∧ PropC S.M R) :=
  fun ⟨hA, _, hC⟩ => trilemma_A_excludes_C S hR hA hC

/-- **Theorem 2.8, converse: the (H3) gross fee attains (C)** (uses `lock` at `τ*` only). -/
theorem trilemma_H3_attains_C (S : Setting Ω Pop) :
    ∃ Rs : Rule, S.M.InClass Rs ∧ Rs.netted = false ∧ S.M.gbar ≤ Rs.τlin ∧
      ¬ PropA Rs ∧ ¬ PropB Rs ∧ PropC S.M Rs := by
  obtain ⟨Rs, hR, hgross, hkink, hsafe⟩ := S.hyp.H3
  refine ⟨Rs, hR, hgross, hkink, ?_, ?_, ?_⟩
  · intro hA; unfold PropA at hA; linarith [S.M.gbar_pos]
  · intro hB; unfold PropB at hB; simp [hgross] at hB
  · intro B hB
    have hlocked : ∀ k ∈ S.M.app B, k.w Rs = 0 := fun k hk =>
      gross_locked_of_kink S.M S.hyp hR hgross hkink hk (hB k hk)
    rw [S.hyp.lock Rs hR hgross hkink B hB hlocked]
    exact hsafe

/-- **Theorem 2.8, "(C) can hold only when both (A) and (B) are dropped".** -/
theorem trilemma_C_needs_notA_notB (S : Setting Ω Pop) {R : Rule} (hR : S.M.InClass R)
    (hC : PropC S.M R) : ¬ PropA R ∧ ¬ PropB R :=
  ⟨fun hA => trilemma_A_excludes_C S hR hA hC, fun hB => trilemma_B_excludes_C S hR hB hC⟩

/-- **Theorem 2.8 (`thm:mf_trilemma`), full statement bundled.** -/
theorem thm_2_8_trilemma (S : Setting Ω Pop) :
    (∀ R : Rule, S.M.InClass R → PropA R → ¬ PropC S.M R) ∧
    (∀ R : Rule, S.M.InClass R → PropB R → ¬ PropC S.M R) ∧
    (∀ R : Rule, S.M.InClass R → ¬ (PropA R ∧ PropB R ∧ PropC S.M R)) ∧
    (∀ R : Rule, S.M.InClass R → PropC S.M R → ¬ PropA R ∧ ¬ PropB R) ∧
    (∃ Rs : Rule, S.M.InClass Rs ∧ Rs.netted = false ∧ S.M.gbar ≤ Rs.τlin ∧
      ¬ PropA Rs ∧ ¬ PropB Rs ∧ PropC S.M Rs) :=
  ⟨fun _ hR hA => trilemma_A_excludes_C S hR hA,
   fun _ hR hB => trilemma_B_excludes_C S hR hB,
   fun _ hR => trilemma_no_ABC S hR,
   fun _ hR hC => trilemma_C_needs_notA_notB S hR hC,
   trilemma_H3_attains_C S⟩

/-! ## Non-vacuity: a non-degenerate instance

`instMarket` builds a market from primitives `(ℙ_0, ℙ_τ, u0, s, g)`; `instMarket_hyp` proves all
hypotheses of Theorem 2.8 for it from explicit conditions (`|s| = 1`, `u0 ≥ 1`, `s` orthogonal to
every function of `u0` under `ℙ_τ`, `g(ℙ_0) ≤ 0 < g(ℙ_τ) ≤ ḡ = 1`).  `instSetting` instantiates
it on `Ω = Bool × ℕ`. -/

section Instance

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- Exposure `1` if the net objective has a strictly positive right derivative at `0`, else `0`
(an Assumption-2.4-compliant learner). -/
noncomputable def chooseW (obj : ℝ → ℝ) : ℝ :=
  if ∃ D, HasRightDerivZero obj D ∧ 0 < D then 1 else 0

lemma profitSeeking_chooseW (obj : ℝ → ℝ) : ProfitSeeking obj (chooseW obj) := by
  intro D hD
  constructor
  · intro hpos
    unfold chooseW
    split_ifs with h
    · norm_num
    · exact absurd ⟨D, hD, hpos⟩ h
  · intro hle
    unfold chooseW
    split_ifs with h
    · obtain ⟨D', hD', hp⟩ := h
      have := tendsto_nhds_unique hD hD'
      linarith
    · rfl

lemma chooseW_nonneg (obj : ℝ → ℝ) : 0 ≤ chooseW obj := by
  unfold chooseW; split_ifs <;> norm_num

open Classical in
/-- Law map of the instance: `ℙ_0` at `τ ≡ 0`, `ℙ_τ` otherwise. -/
noncomputable def lawMap (P0 Pτ : Measure Ω) (R : Rule) : Measure Ω :=
  if R.IsZero then P0 else Pτ

/-- The single appended sleeve of the instance: signal `s`, linear gross profit
`Π^gross(w; ℙ) = g(ℙ) w`, exposure chosen by `chooseW` under each rule. -/
noncomputable def instSleeve (P0 Pτ : Measure Ω) (u0 s : Ω → ℝ) (g : Measure Ω → ℝ) :
    Sleeve Ω where
  s := s
  Pig := fun P w => g P * w
  g := g
  w := fun R => chooseW (objectiveOf (lawMap P0 Pτ R) u0 R s (fun w => g (lawMap P0 Pτ R) * w))

open Classical in
/-- The market of the instance (`Pop = Bool`, `𝒫_A = false`, `true` = the twin with one appended
sleeve), `ḡ = 1`, `𝒲̄ = 1/2`, and `𝒲(𝒫; R) = 1{τ_lin < ḡ} + 1{𝒫 = twin ∧ sleeve awake}`. -/
noncomputable def instMarket (P0 Pτ : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure Pτ] (u0 : Ω → ℝ) (hu0 : Measurable u0) (s : Ω → ℝ)
    (g : Measure Ω → ℝ) : Market Ω Bool where
  P0 := P0
  law := lawMap P0 Pτ
  law_prob := fun R => by unfold lawMap; split_ifs <;> infer_instance
  law_zero := fun R h => by simp [lawMap, h]
  u0 := u0
  u0_meas := hu0
  PA := false
  app := fun B => if B then {instSleeve P0 Pτ u0 s g} else ∅
  app_PA := by simp
  W := fun B R => (if R.τlin < 1 then 1 else 0) +
    (if B = true ∧ 0 < (instSleeve P0 Pτ u0 s g).w R then 1 else 0)
  Wbar := 1 / 2
  gbar := 1
  gbar_pos := one_pos

/-- The (H3) rule: gross `τ*(u) = |u|`. -/
def safeRule : Rule := ⟨1, fun _ => 0, false⟩

lemma safeRule_feeClass : safeRule.FeeClass where
  τlin_nonneg := zero_le_one
  φ_convex := convexOn_const _ convex_univ
  φ_C1 := contDiff_const
  φ_zero := rfl
  φ_deriv_zero := by simp [safeRule]
  dominance := ⟨1, 1, one_pos, zero_le_one, fun u _ => by
    simp only [safeRule, zero_div, abs_zero]; positivity⟩

section Hyp

variable {P0 Pτ : Measure Ω} [IsProbabilityMeasure P0] [IsProbabilityMeasure Pτ]
  {u0 : Ω → ℝ} {hu0 : Measurable u0} {s : Ω → ℝ} {g : Measure Ω → ℝ}

omit [IsProbabilityMeasure P0] [IsProbabilityMeasure Pτ] in
lemma lawMap_of_not_zero {R : Rule} (hz : ¬ R.IsZero) : lawMap P0 Pτ R = Pτ := by
  simp [lawMap, hz]

lemma instSleeve_adm (hs : Measurable s) (hs1 : ∀ ω, |s ω| = 1) (hg0 : g P0 ≤ 0)
    (hgτ : 0 ≤ g Pτ) (hgτ1 : g Pτ ≤ 1) {R : Rule} (hR : R.FeeClass) (hz : ¬ R.IsZero) :
    (instMarket P0 Pτ u0 hu0 s g).Admissible R (instSleeve P0 Pτ u0 s g) := by
  have hlaw : (instMarket P0 Pτ u0 hu0 s g).law R = Pτ := lawMap_of_not_zero hz
  have hmu : (instMarket P0 Pτ u0 hu0 s g).mu R (instSleeve P0 Pτ u0 s g) = 1 := by
    simp [Market.mu, hlaw, instSleeve, hs1]
  have hbdd : ∀ c : ℝ, Integrable (fun ω => R.fee (c * s ω)) Pτ := fun c =>
    Integrable.mono' (integrable_const (|R.fee c| + |R.fee (-c)|))
      ((Rule.fee_continuous hR).measurable.comp (hs.const_mul c)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rcases (abs_eq zero_le_one).mp (hs1 ω) with h | h <;>
          simp [h, abs_nonneg])
  refine
    { baseline_deriv := ?_
      dormant0 := hg0
      int_s := ?_
      mu_pos := by rw [hmu]; norm_num
      int_fee := ⟨1, one_pos, ?_, ?_⟩
      hasDeriv := ?_
      gbound := ?_ }
  · show HasDerivAt (fun w => g P0 * w) (g P0) 0
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (g P0)
  · rw [hlaw]
    exact Integrable.mono' (integrable_const 1) hs.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simp [instSleeve, hs1])
  · rw [hlaw]; exact hbdd 1
  · rw [hlaw]; exact hbdd (-1)
  · rw [hlaw]
    show HasDerivAt (fun w => g Pτ * w) (g Pτ) 0
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (g Pτ)
  · rw [hmu, div_one]
    show |g ((instMarket P0 Pτ u0 hu0 s g).law R)| ≤ 1
    rw [hlaw, abs_of_nonneg hgτ]; exact hgτ1

/-- The instance hypotheses hold under explicit, checkable conditions on the primitives. -/
theorem instMarket_hyp (hs : Measurable s) (hs1 : ∀ ω, |s ω| = 1) (hu1 : ∀ ω, 1 ≤ u0 ω)
    (hindep : ∀ h : ℝ → ℝ, ∫ ω, h (u0 ω) * s ω ∂Pτ = 0)
    (hg0 : g P0 ≤ 0) (hgτ : 0 < g Pτ) (hgτ1 : g Pτ ≤ 1) :
    (instMarket P0 Pτ u0 hu0 s g).Hyp := by
  set M := instMarket P0 Pτ u0 hu0 s g with hM
  have happ : ∀ B k, k ∈ M.app B → B = true ∧ k = instSleeve P0 Pτ u0 s g := by
    intro B k hk
    cases B
    · simp [M, instMarket] at hk
    · simp [M, instMarket] at hk; exact ⟨rfl, hk⟩
  refine
    { w_nonneg := ?_
      profitSeeking := ?_
      W0 := ?_
      H1 := ?_
      H2 := ?_
      H3 := ?_
      lock := ?_ }
  · intro R _ B k hk
    obtain ⟨-, rfl⟩ := happ B k hk
    exact chooseW_nonneg _
  · intro R _ B k hk
    obtain ⟨-, rfl⟩ := happ B k hk
    exact profitSeeking_chooseW _
  · intro R hR hz
    have h0 := Rule.τlin_eq_zero_of_isZero hR.fee hz
    simp [M, instMarket, h0]; norm_num
  · intro R _ B _ ⟨k, hk, hw⟩
    obtain ⟨rfl, rfl⟩ := happ B k hk
    simp only [M, instMarket, hw, and_self, ite_true]
    split_ifs <;> norm_num
  · intro R hR hz
    have hlaw : M.law R = Pτ := lawMap_of_not_zero hz
    have hadm := instSleeve_adm (u0 := u0) (hu0 := hu0) hs hs1 hg0 hgτ.le hgτ1 hR.fee hz
    refine ⟨true, ?_, instSleeve P0 Pτ u0 s g, by simp [M, instMarket], hg0, ?_, ?_⟩
    · intro k hk
      obtain ⟨-, rfl⟩ := happ true k hk
      exact hadm
    · show 0 < g (M.law R); rw [hlaw]; exact hgτ
    · intro hnet
      refine ⟨?_, 1 / 2, by norm_num, ?_, ?_⟩
      · show ∫ ω, (R.τlin * Real.sign (u0 ω) + deriv R.φ (u0 ω)) * s ω ∂(M.law R) < g (M.law R)
        rw [hlaw, hindep (fun x => R.τlin * Real.sign x + deriv R.φ x)]
        exact hgτ
      · have hfin := hR.finiteFee hnet (1 / 2 * 1) (by norm_num)
        have := fee_shift_integrable_of_pos (P := M.law R) hR.fee hu0 hs (K := 1)
          (δ := 1 / 2) (by norm_num) (fun ω => (hs1 ω).le) (fun ω => by linarith [hu1 ω])
          1 (by norm_num) hfin
        refine this.congr (Eventually.of_forall fun ω => ?_)
        show R.fee (u0 ω + 1 * (1 / 2) * s ω) = R.fee (u0 ω + 1 / 2 * s ω)
        ring_nf
      · have hfin := hR.finiteFee hnet (1 / 2 * 1) (by norm_num)
        have := fee_shift_integrable_of_pos (P := M.law R) hR.fee hu0 hs (K := 1)
          (δ := 1 / 2) (by norm_num) (fun ω => (hs1 ω).le) (fun ω => by linarith [hu1 ω])
          (-1) (by norm_num) hfin
        refine this.congr (Eventually.of_forall fun ω => ?_)
        show R.fee (u0 ω + -1 * (1 / 2) * s ω) = R.fee (u0 ω - 1 / 2 * s ω)
        ring_nf
  · refine ⟨safeRule, ⟨safeRule_feeClass, fun h => by simp [safeRule] at h,
      fun h => by simp [safeRule] at h, fun h => by simp [safeRule] at h⟩, rfl, le_rfl, ?_⟩
    simp [M, instMarket, safeRule]
  · intro R _ _ _ B _ hlocked
    cases B
    · rfl
    · have hw : (instSleeve P0 Pτ u0 s g).w R = 0 :=
        hlocked _ (by simp [M, instMarket])
      simp [M, instMarket, hw]

end Hyp

/-! ### The concrete non-degenerate instance on `Ω = Bool × ℕ` -/

/-- Fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Success probabilities `1/2` (baseline) and `3/4` (post-intervention). -/
noncomputable def qHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
noncomputable def qThreeQ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Baseline law `ℙ_0 = coin ⊗ Geom(1/2)` and post-intervention law `ℙ_τ = coin ⊗ Geom(3/4)`. -/
noncomputable def P0inst : Measure (Bool × ℕ) := coin.prod (ProbabilityTheory.geometricMeasure qHalf)
noncomputable def Pτinst : Measure (Bool × ℕ) :=
  coin.prod (ProbabilityTheory.geometricMeasure qThreeQ)

/-- Signal: `s(b, n) = ±1` according to the coin. -/
def sInst (z : Bool × ℕ) : ℝ := if z.1 then 1 else -1

/-- Background flow `u0(b, n) = n + 1` (unbounded, no atom at `0`). -/
def u0Inst (z : Bool × ℕ) : ℝ := (z.2 : ℝ) + 1

/-- Return-predictability indicator `v(n) = 1` if `n = 0`, else `-1`. -/
def vInst (n : ℕ) : ℝ := if n = 0 then 1 else -1

/-- Marginal gross profitability `g(ℙ) = E_ℙ[s · m]` with predicted unit return
`m(b, n) = s(b) v(n) / 2`. -/
noncomputable def gInst (P : Measure (Bool × ℕ)) : ℝ :=
  ∫ z, sInst z * (sInst z * vInst z.2 / 2) ∂P

lemma integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp; ring

lemma integral_vInst (q : unitInterval) (hq : q ≠ 0) :
    ∫ n, vInst n ∂(ProbabilityTheory.geometricMeasure q) = 2 * (q : ℝ) - 1 := by
  have hv : vInst = fun n => 2 * ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) n - 1 := by
    funext n; by_cases h : n = 0 <;> norm_num [vInst, h]
  rw [hv, integral_sub ((integrable_const _).indicator (measurableSet_singleton 0) |>.const_mul 2)
    (integrable_const _), integral_const_mul,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton 0),
    ProbabilityTheory.geometricMeasure_real_singleton hq]
  simp

lemma gInst_prod (q : unitInterval) (hq : q ≠ 0) :
    gInst (coin.prod (ProbabilityTheory.geometricMeasure q)) = (2 * (q : ℝ) - 1) / 2 := by
  have h : (fun z : Bool × ℕ => sInst z * (sInst z * vInst z.2 / 2))
      = fun z => (fun _ : Bool => (1 : ℝ)) z.1 * (fun n => vInst n / 2) z.2 := by
    funext z; simp only [sInst]; split_ifs <;> ring
  unfold gInst
  rw [h]
  refine (integral_prod_mul (fun _ : Bool => (1 : ℝ)) (fun n : ℕ => vInst n / 2)).trans ?_
  rw [integral_div, integral_vInst q hq]
  rw [integral_const, probReal_univ, one_smul, one_mul]

lemma qHalf_ne : qHalf ≠ 0 := fun h => by
  have := congrArg Subtype.val h; simp [qHalf] at this
lemma qThreeQ_ne : qThreeQ ≠ 0 := fun h => by
  have := congrArg Subtype.val h; simp [qThreeQ] at this

lemma gInst_P0 : gInst P0inst = 0 := by
  rw [P0inst, gInst_prod qHalf qHalf_ne]; simp [qHalf]
lemma gInst_Pτ : gInst Pτinst = 1 / 4 := by
  rw [Pτinst, gInst_prod qThreeQ qThreeQ_ne]; simp [qThreeQ]; norm_num

lemma indep_inst (h : ℝ → ℝ) : ∫ z, h (u0Inst z) * sInst z ∂Pτinst = 0 := by
  have e : (fun z : Bool × ℕ => h (u0Inst z) * sInst z)
      = fun z => (fun b : Bool => if b then (1 : ℝ) else -1) z.1 *
          (fun n : ℕ => h ((n : ℝ) + 1)) z.2 := by
    funext z; simp only [u0Inst, sInst]; ring
  rw [Pτinst, e]
  refine (integral_prod_mul (fun b : Bool => if b then (1 : ℝ) else -1)
    (fun n : ℕ => h ((n : ℝ) + 1))).trans ?_
  rw [integral_coin]
  simp


lemma u0Inst_meas : Measurable u0Inst := measurable_of_countable _
lemma sInst_meas : Measurable sInst := measurable_of_countable _
lemma sInst_abs (z : Bool × ℕ) : |sInst z| = 1 := by unfold sInst; split_ifs <;> simp
lemma u0Inst_ge (z : Bool × ℕ) : 1 ≤ u0Inst z := by
  simp only [u0Inst]; have : (0:ℝ) ≤ z.2 := Nat.cast_nonneg _; linarith

instance : IsProbabilityMeasure P0inst := by unfold P0inst; infer_instance
instance : IsProbabilityMeasure Pτinst := by unfold Pτinst; infer_instance

/-- **The non-degenerate setting** on `Ω = Bool × ℕ`. -/
noncomputable def instSetting : Setting (Bool × ℕ) Bool where
  M := instMarket P0inst Pτinst u0Inst u0Inst_meas sInst gInst
  hyp := instMarket_hyp sInst_meas sInst_abs u0Inst_ge indep_inst (by rw [gInst_P0])
    (by rw [gInst_Pτ]; norm_num) (by rw [gInst_Pτ]; norm_num)

lemma coin_singleton_ne (b : Bool) : coin {b} ≠ 0 := by
  cases b <;> simp [coin]

lemma prod_singleton_ne (q : unitInterval) (h0 : q ≠ 0) (h1 : q ≠ 1) (ω : Bool × ℕ) :
    coin.prod (ProbabilityTheory.geometricMeasure q) {ω} ≠ 0 := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    ProbabilityTheory.geometricMeasure_singleton h0]
  exact mul_ne_zero (coin_singleton_ne _)
    (ENNReal.ofReal_pos.mpr (ProbabilityTheory.geometricMeasure_pos h0 h1 _)).ne'

lemma qHalf_ne_one : qHalf ≠ 1 := fun h => by
  have := congrArg Subtype.val h; norm_num [qHalf] at this
lemma qThreeQ_ne_one : qThreeQ ≠ 1 := fun h => by
  have := congrArg Subtype.val h; norm_num [qThreeQ] at this

lemma P0inst_ne_Pτinst : P0inst ≠ Pτinst := by
  intro h
  have := congrArg gInst h
  rw [gInst_P0, gInst_Pτ] at this
  norm_num at this

lemma integrable_natSucc :
    Integrable (fun n : ℕ => (n : ℝ) + 1) (ProbabilityTheory.geometricMeasure qThreeQ) := by
  rw [ProbabilityTheory.integrable_geometricMeasure_iff qThreeQ_ne]
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 1 * (1 / 4 : ℝ) ^ n)) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
  have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ((h1.add h2).mul_left (3 / 4)).congr (fun n => ?_)
  show 3 / 4 * ((n : ℝ) ^ 1 * (1 / 4) ^ n + (1 / 4) ^ n)
    = (1 - (3 / 4 : ℝ)) ^ n * (3 / 4) * ‖(n : ℝ) + 1‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  norm_num; ring

lemma integrable_u0Inst : Integrable u0Inst Pτinst :=
  integrable_natSucc.comp_snd coin

/-- A smooth gross fee `τ(u) = u²` (property (A)). -/
noncomputable def smoothRule : Rule := ⟨0, fun u => u ^ 2, false⟩

lemma smoothRule_feeClass : smoothRule.FeeClass where
  τlin_nonneg := le_rfl
  φ_convex := by show ConvexOn ℝ univ (fun u : ℝ => u ^ 2); exact (even_two).convexOn_pow
  φ_C1 := by show ContDiff ℝ 1 (fun u : ℝ => u ^ 2); exact contDiff_id.pow 2
  φ_zero := by simp [smoothRule]
  φ_deriv_zero := by simp [smoothRule]
  dominance := ⟨1, 1, one_pos, zero_le_one, fun u hu => by
    show |u ^ 2 / u| ≤ 1 * (1 + |u| ^ (1 : ℝ))
    rw [show u ^ 2 / u = u by field_simp, Real.rpow_one]
    linarith [abs_nonneg u]⟩

/-- The netted linear fee `τ(u) = |u|` on firm-level netted flow (property (B), `τ_lin > 0`). -/
def nettedRule : Rule := ⟨1, fun _ => 0, true⟩

lemma nettedRule_feeClass : nettedRule.FeeClass where
  τlin_nonneg := zero_le_one
  φ_convex := convexOn_const _ convex_univ
  φ_C1 := contDiff_const
  φ_zero := rfl
  φ_deriv_zero := by simp [nettedRule]
  dominance := ⟨1, 1, one_pos, zero_le_one, fun u _ => by
    simp only [nettedRule, zero_div, abs_zero]; positivity⟩

lemma nettedRule_notZero : ¬ nettedRule.IsZero := fun h => by
  have := h 1; simp [Rule.fee, nettedRule] at this

lemma smoothRule_notZero : ¬ smoothRule.IsZero := fun h => by
  have := h 1; simp [Rule.fee, smoothRule] at this

lemma nettedRule_inClass : instSetting.M.InClass nettedRule := by
  have hlaw : instSetting.M.law nettedRule = Pτinst := lawMap_of_not_zero nettedRule_notZero
  refine ⟨nettedRule_feeClass, fun _ => ?_, fun _ => ?_, fun _ c _ => ?_⟩
  · rw [hlaw]; exact integrable_u0Inst
  · have : {ω : Bool × ℕ | instSetting.M.u0 ω = 0} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have h0 : u0Inst z = 0 := hz
      have := u0Inst_ge z; linarith
    simp [pAtom, this]
  · rw [hlaw]
    refine ((integrable_u0Inst.abs.add (integrable_const c)).abs).congr
      (Eventually.of_forall fun z => ?_)
    simp [Rule.fee, nettedRule, instSetting, instMarket]

/-- **Non-vacuity of Theorem 2.8 on a non-degenerate sample space.**  `instSetting` is a
`Setting` on the infinite space `Ω = Bool × ℕ` (fair coin ⊗ geometric law), satisfying every
hypothesis of `thm_2_8_trilemma`, in which
* every point has positive mass under every law in the law map;
* the background flow `u0(b, n) = n + 1` is unbounded and never `0` (`p_atom = 0`);
* every non-zero fee moves the public law (`ℙ_τ = coin ⊗ Geom(3/4) ≠ ℙ_0 = coin ⊗ Geom(1/2)`),
  and the twin's marginal profitability is the law-dependent `g(ℙ) = E_ℙ[s m]`, with
  `g(ℙ_0) = 0 ≤ 0 < 1/4 = g(ℙ_τ)`;
* each branch of the theorem is exercised by a class rule: a smooth gross fee (A), a netted
  linear fee with `τ_lin > 0` (B), both failing (C), and a gross kink attaining (C). -/
theorem trilemma_setting_nondegenerate :
    ∃ S : Setting (Bool × ℕ) Bool,
      Infinite (Bool × ℕ) ∧ (∀ R ω, S.M.law R {ω} ≠ 0) ∧
      (∀ C : ℝ, ∃ ω, C < S.M.u0 ω) ∧ (∀ ω, S.M.u0 ω ≠ 0) ∧
      (∀ R, ¬ R.IsZero → S.M.law R ≠ S.M.P0) ∧
      (∃ R, S.M.InClass R ∧ PropA R ∧ ¬ R.IsZero ∧ ¬ PropC S.M R) ∧
      (∃ R, S.M.InClass R ∧ PropB R ∧ 0 < R.τlin ∧ ¬ PropC S.M R) ∧
      (∃ R, S.M.InClass R ∧ ¬ PropA R ∧ ¬ PropB R ∧ PropC S.M R) := by
  refine ⟨instSetting, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R ω
    show lawMap P0inst Pτinst R {ω} ≠ 0
    unfold lawMap
    split_ifs
    · exact prod_singleton_ne qHalf qHalf_ne qHalf_ne_one ω
    · exact prod_singleton_ne qThreeQ qThreeQ_ne qThreeQ_ne_one ω
  · intro C
    refine ⟨(true, ⌈C⌉₊), ?_⟩
    show C < (⌈C⌉₊ : ℝ) + 1
    linarith [Nat.le_ceil C]
  · intro ω; have := u0Inst_ge ω; show u0Inst ω ≠ 0; linarith
  · intro R hz
    show lawMap P0inst Pτinst R ≠ P0inst
    rw [lawMap_of_not_zero hz]; exact P0inst_ne_Pτinst.symm
  · have hR : instSetting.M.InClass smoothRule := ⟨smoothRule_feeClass,
      fun h => by simp [smoothRule] at h, fun h => by simp [smoothRule] at h,
      fun h => by simp [smoothRule] at h⟩
    exact ⟨smoothRule, hR, rfl, smoothRule_notZero, trilemma_A_excludes_C instSetting hR rfl⟩
  · refine ⟨nettedRule, nettedRule_inClass, rfl, one_pos, ?_⟩
    exact trilemma_B_excludes_C instSetting nettedRule_inClass rfl
  · obtain ⟨Rs, hR, -, -, hA, hB, hC⟩ := trilemma_H3_attains_C instSetting
    exact ⟨Rs, hR, hA, hB, hC⟩

end Instance

end MFTrilemma

#print axioms MFTrilemma.gross_objective_rightDeriv
#print axioms MFTrilemma.gross_awakens_of_A
#print axioms MFTrilemma.gross_locked_of_kink
#print axioms MFTrilemma.netted_awakens
#print axioms MFTrilemma.fee_shift_integrable
#print axioms MFTrilemma.fee_shift_integrable_of_pos
#print axioms MFTrilemma.not_C_of_A_or_B
#print axioms MFTrilemma.trilemma_A_excludes_C
#print axioms MFTrilemma.trilemma_B_excludes_C
#print axioms MFTrilemma.trilemma_no_ABC
#print axioms MFTrilemma.trilemma_H3_attains_C
#print axioms MFTrilemma.trilemma_C_needs_notA_notB
#print axioms MFTrilemma.thm_2_8_trilemma
#print axioms MFTrilemma.instMarket_hyp
#print axioms MFTrilemma.instSetting
#print axioms MFTrilemma.trilemma_setting_nondegenerate
