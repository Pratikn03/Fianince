import Proofs.Formal.V77_KinIdentities
import Proofs.Formal.V77_KyleUniqueFinal

/-!
# V77_KinOne: Formalization of `thm:kmx_one` and `thm:kin_one`

Labels covered:
- `T-thm:kmx_one` (status: **FULL**):
  With one informed trader (`N = 1`) and no fee, in every mixed equilibrium (any joint law
  `μ` of `(V, X)` with `V ~ N(0, 1)` such that `X` a.s. maximizes `x' ↦ x' (V - p̄(x'))`),
  we have `X = V` a.s., `l = 1/2`, and `w = 1/2`.
- `T-thm:kin_one` (status: **PARTIAL**):
  With one informed trader (`N = 1`) and fee `z > 0`, in every mixed equilibrium:
  1. **Unconditional (FULL)**: `z² Φ̄(z) / 11.6 ≤ 1/2 - l` for every `z > 0` (`kin_one_main`).
  2. **Unconditional (FULL)**: `z² / 75 ≤ 1/2 - l` for every `0 < z ≤ 1` (`kin_one_min_le_one`).
  3. **Conditional on `κ(z) < w` from `thm:kfb_pure`**: `1/75 ≤ 1/2 - l` for `z ≥ 1`
     (`kin_one_min_ge_one`), and `1/2 < w` for `z ≥ 0.6745` (`kin_one_w_gt_half`).
  4. Combined: `(min z 1)² / 75 ≤ 1/2 - l` given `1 ≤ z → κ(z) < w` (`kin_one_min`).
  5. Unconditional no-fee comparison: `l = w = 1/2` in every no-fee equilibrium (`kmx_one`).

## Public declarations
- Section 1 (`optSet` / single-crossing reduction):
  `optSet`, `single_crossing`, `countable_multi_sections`, `monotone_selector_of_optSet`
- Section 2 (Bayes price bridge & `thm:kmx_one`):
  `pbar`, `bayesP_eq_kp`, `pbar_eq_Pb`, `kmx_one`
- Section 3 (algebraic & Gaussian tail bounds):
  `stdPhi`, `stdTail`, `stdTail_eq_integral`, `stdTail_le_sqrt_pi_div_two_mul_stdPhi`,
  `mul_stdTail_le_stdPhi`, `integral_sub_sq_stdPhi`, `integral_sub_stdTail`,
  `kappa_gt_half_of_ge_06745`, `kappa_one_gt_half`, `kappa_one_lt`, `stdTail_one_ge`,
  `sqrt_kappa_one_lt`
- Section 4 (`thm:kin_one`):
  `four_mul_K_const_le`, `kin_one_main`, `kin_one_min_le_one`, `kin_one_min_ge_one`,
  `kin_one_min`, `kin_one_w_gt_half`

## Differences from printed statement
1. The underlying probability space for `(V, X)` is modeled concretely as a probability measure
   `μ : Measure (ℝ × ℝ)` with first marginal `μ.map Prod.fst = gaussianReal 0 1`, independent of
   `U ~ gaussianReal 0 1` via `jointLaw μ = μ.prod (gaussianReal 0 1)`, and posterior price
   `bayesP μ`, matching `V77_KinIdentities.lean`.
2. In `T-thm:kmx_one`, the single-crossing argument constructs a globally monotone selector
   `Q : ℝ → ℝ` without invoking regular conditional probability disintegration, and applies
   `V77KyleU.kyle_unique_P` at `N = 1` (since `1 ≤ 18`, the computer-assisted box certificate
   `V77KyleU.kyleBox` is already kernel-checked in `V77_KyleCertificate.lean`).
3. In `T-thm:kin_one`, the main bound `z² Φ̄(z) / 11.6 ≤ 1/2 - l` (for all `z > 0`) and the
   small-fee bound `z² / 75 ≤ 1/2 - l` (for `0 < z ≤ 1`) are proved unconditionally.
   Theorem `thm:kfb_pure` (which gives `w > κ(z)` for pure/common-signal equilibria at fee `z`)
   is not formalized in this file, so `κ(z) < wVal μ` is taken as a hypothesis in
   `kin_one_min_ge_one` (`z ≥ 1`), `kin_one_min` (only when `z ≥ 1`), and `kin_one_w_gt_half`
   (`z ≥ 0.6745`), mirroring `V77_KinIdentities.cor_kin_rev_ii`.
4. The numeric tail/CDF bounds `κ(0.6745) > 1/2`, `κ(1) > 1/2`, `Φ̄(1) ≥ 11.6/75`, and
   `√(κ(1)(1 - κ(1))) < 1/2 - 1/75` are proved rigorously using alternating Taylor polynomials
   for `exp(-t²/2)` and rational bounds on `π` (`Real.pi_gt_d6`, `Real.pi_lt_d6`), with no
   computational reflection or extra axioms.
5. In Step 2 of `T-thm:kin_one`, the integral lower bound `j(v) - j(t) ≥ ∫_t^v 1/(2√a(s)) ds`
   is proved directly via dyadic Riemann sums and dominated convergence (avoiding any external
   Lebesgue FTC lemma for Lipschitz functions).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace V77KinOne

open V77KinIdentities

/-! ### Section 1: Single-crossing reduction for mixed one-trader equilibria -/

/-- The optimality set for a single trader with total cost function `c : ℝ → ℝ`:
`(v, x) ∈ optSet c` iff `x` maximizes `x' ↦ x' * v - c x'`. -/
def optSet (c : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {vx | ∀ x' : ℝ, x' * vx.1 - c x' ≤ vx.2 * vx.1 - c vx.2}

/-- Single-crossing: if `(v, x), (v', x') ∈ optSet c` and `v < v'`, then `x ≤ x'`. -/
lemma single_crossing {c : ℝ → ℝ} {v v' x x' : ℝ}
    (h1 : (v, x) ∈ optSet c) (h2 : (v', x') ∈ optSet c) (hlt : v < v') :
    x ≤ x' := by
  have i1 := h1 x'
  have i2 := h2 x
  have hprod : 0 ≤ (v' - v) * (x' - x) := by linarith
  have : 0 ≤ x' - x := nonneg_of_mul_nonneg_right hprod (by linarith)
  linarith

/-- All but countably many `v`-sections of `optSet c` contain at most one point. -/
lemma countable_multi_sections (c : ℝ → ℝ) :
    {v : ℝ | ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ (v, x₁) ∈ optSet c ∧ (v, x₂) ∈ optSet c}.Countable := by
  set S : Set ℝ := {v : ℝ | ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ (v, x₁) ∈ optSet c ∧ (v, x₂) ∈ optSet c}
  have hchoice : ∀ v : S, ∃ q : ℚ, ∃ x₁ x₂ : ℝ,
      x₁ < (q : ℝ) ∧ (q : ℝ) < x₂ ∧ (v.1, x₁) ∈ optSet c ∧ (v.1, x₂) ∈ optSet c := by
    rintro ⟨v, x₁, x₂, hne, h1, h2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, x₁, x₂, hq1, hq2, h1, h2⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      exact ⟨q, x₂, x₁, hq1, hq2, h2, h1⟩
  choose f hf using hchoice
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    obtain ⟨xa1, xa2, hax1, hax2, ha1, ha2⟩ := hf a
    obtain ⟨xb1, xb2, hbx1, hbx2, hb1, hb2⟩ := hf b
    rw [hab] at hax1 hax2
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have := single_crossing ha2 hb1 hlt
      linarith
    · have := single_crossing hb2 ha1 hgt
      linarith
  exact Set.countable_coe_iff.1 hinj.countable

/-- Every nonempty open interval has positive standard Gaussian measure. -/
private lemma gam_Ioo_pos {a b : ℝ} (hab : a < b) : 0 < gam (Set.Ioo a b) := by
  have hac : (volume : Measure ℝ) ≪ gam := by
    rw [show gam = gaussianReal 0 1 from rfl]
    exact gaussianReal_absolutelyContinuous' 0 one_ne_zero
  by_contra h
  have h0 : gam (Set.Ioo a b) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
  have hv0 : (volume : Measure ℝ) (Set.Ioo a b) = 0 := hac h0
  exact (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩).ne' hv0

/-- `gam` assigns measure zero to every countable set. -/
private lemma gam_countable_zero {s : Set ℝ} (hs : s.Countable) : gam s = 0 := by
  have : NullSingletonClass gam := by
    rw [show gam = gaussianReal 0 1 from rfl]
    exact nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact hs.measure_zero gam

/-- Given a probability measure `μ` with first marginal `gam` and `μ`-a.e. optimality in
`optSet c`, there exists a globally monotone function `Q : ℝ → ℝ` such that:
1. `X = Q(V)` `μ`-a.s.
2. When `c` is continuous, `Q(v)` maximizes `x' ↦ x' * v - c x'` at every continuity point of `Q`
   (hence Lebesgue-a.e.). -/
theorem monotone_selector_of_optSet (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (c : ℝ → ℝ) (hopt : ∀ᵐ vx ∂μ, vx ∈ optSet c) :
    ∃ Q : ℝ → ℝ, Monotone Q ∧ (∀ᵐ vx ∂μ, vx.2 = Q vx.1) ∧
      (Continuous c → ∀ v : ℝ, ContinuousAt Q v → (v, Q v) ∈ optSet c) := by
  have hdense : ∀ a b : ℝ, a < b → ∃ v ∈ Set.Ioo a b, ∃ x : ℝ, (v, x) ∈ optSet c := by
    intro a b hab
    have hpos : 0 < μ (Prod.fst ⁻¹' Set.Ioo a b) := by
      rw [← Measure.map_apply measurable_fst measurableSet_Ioo, hV]
      exact gam_Ioo_pos hab
    have hne : (optSet c ∩ Prod.fst ⁻¹' Set.Ioo a b).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Prod.fst ⁻¹' Set.Ioo a b ⊆ (optSet c)ᶜ := fun vx h hG =>
        Set.eq_empty_iff_forall_notMem.1 hempty vx ⟨hG, h⟩
      have := measure_mono_null hsub (ae_iff.1 hopt)
      exact hpos.ne' this
    obtain ⟨⟨v, x⟩, hG, hmem⟩ := hne
    exact ⟨v, hmem, x, hG⟩
  set S : ℝ → Set ℝ := fun v => {x | ∃ v' ≤ v, (v', x) ∈ optSet c}
  have hS_ne : ∀ v : ℝ, (S v).Nonempty := by
    intro v
    obtain ⟨v', hv', x, hG⟩ := hdense (v - 1) v (by linarith)
    exact ⟨x, v', hv'.2.le, hG⟩
  have hS_bdd : ∀ v : ℝ, BddAbove (S v) := by
    intro v
    obtain ⟨v'', hv'', x'', hG''⟩ := hdense v (v + 1) (by linarith)
    exact ⟨x'', fun x ⟨v', hv', hG'⟩ => single_crossing hG' hG'' (lt_of_le_of_lt hv' hv''.1)⟩
  set Q : ℝ → ℝ := fun v => sSup (S v)
  have hQ_mono : Monotone Q := fun a b hab =>
    csSup_le_csSup (hS_bdd b) (hS_ne a) (fun x ⟨v', hv', hG'⟩ => ⟨v', hv'.trans hab, hG'⟩)
  have hM_count := countable_multi_sections c
  set M : Set ℝ := {v : ℝ | ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ (v, x₁) ∈ optSet c ∧ (v, x₂) ∈ optSet c}
  have hM_null : μ (Prod.fst ⁻¹' M) = 0 := by
    rw [← Measure.map_apply measurable_fst hM_count.measurableSet, hV]
    exact gam_countable_zero hM_count
  have hae_notM : ∀ᵐ vx ∂μ, vx.1 ∉ M := by
    rw [ae_iff]
    have hset : {vx : ℝ × ℝ | ¬vx.1 ∉ M} = Prod.fst ⁻¹' M := by
      ext vx; simp
    rw [hset]; exact hM_null
  refine ⟨Q, hQ_mono, ?_, ?_⟩
  · filter_upwards [hopt, hae_notM] with ⟨v, x⟩ hG hnotM
    apply le_antisymm
    · exact le_csSup (hS_bdd v) ⟨v, le_rfl, hG⟩
    · refine csSup_le (hS_ne v) fun x' ⟨v', hv', hG'⟩ => ?_
      rcases lt_or_eq_of_le hv' with hlt | rfl
      · exact single_crossing hG' hG hlt
      · by_contra hgt
        exact hnotM ⟨x', x, (lt_of_not_ge hgt).ne', hG', hG⟩
  · intro hc v hv x'
    have hseq : ∀ n : ℕ, ∃ v' ∈ Set.Ioo v (v + 1 / ((n : ℝ) + 1)), ∃ x : ℝ, (v', x) ∈ optSet c :=
      fun n => hdense v (v + 1 / ((n : ℝ) + 1)) (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    choose vn hvn xn hGn using hseq
    have hupper : Tendsto (fun n : ℕ => v + 1 / ((n : ℝ) + 1)) atTop (𝓝 v) := by
      have := (tendsto_const_nhds (x := v)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    have hvn_tendsto : Tendsto vn atTop (𝓝 v) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n => (hvn n).1.le) (fun n => (hvn n).2.le)
    have hQvn_tendsto : Tendsto (fun n => Q (vn n)) atTop (𝓝 (Q v)) :=
      hv.tendsto.comp hvn_tendsto
    have hle_left : ∀ n, Q v ≤ xn n := fun n =>
      csSup_le (hS_ne v) fun x'' ⟨v'', hv'', hG''⟩ =>
        single_crossing hG'' (hGn n) (lt_of_le_of_lt hv'' (hvn n).1)
    have hle_right : ∀ n, xn n ≤ Q (vn n) := fun n =>
      le_csSup (hS_bdd (vn n)) ⟨vn n, le_rfl, hGn n⟩
    have hxn_tendsto : Tendsto xn atTop (𝓝 (Q v)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQvn_tendsto hle_left hle_right
    have hlhs : Tendsto (fun n => x' * vn n - c x') atTop (𝓝 (x' * v - c x')) :=
      (tendsto_const_nhds.mul hvn_tendsto).sub tendsto_const_nhds
    have hrhs : Tendsto (fun n => xn n * vn n - c (xn n)) atTop (𝓝 (Q v * v - c (Q v))) :=
      (hxn_tendsto.mul hvn_tendsto).sub ((hc.tendsto (Q v)).comp hxn_tendsto)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hGn n x')

/-! ### Section 2: Bridge to `V77KyleU` and proof of `T-thm:kmx_one` -/

/-- Expected price `p̄(x) = E[p(x + U)]` faced by a trader submitting order `x`. -/
noncomputable def pbar (μ : Measure (ℝ × ℝ)) (x : ℝ) : ℝ :=
  ∫ u : ℝ, bayesP μ (x + u) ∂gam

/-- When `X = Q(V)` `μ`-a.s., `bayesP μ` equals `V77KyleU.kp Q` everywhere. -/
theorem bayesP_eq_kp (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {Q : ℝ → ℝ} (hQ : Measurable Q)
    (hae : ∀ᵐ vx ∂μ, vx.2 = Q vx.1) :
    bayesP μ = V77KyleU.kp Q := by
  ext y
  have hker : ∀ x : ℝ, Real.exp (-((y - x) ^ 2 / 2)) =
      Real.exp (-(y ^ 2 / 2)) * V77KyleU.lw x y := by
    intro x
    unfold V77KyleU.lw
    rw [← Real.exp_add]
    congr 1; ring
  have hnum : bayesNum μ y = Real.exp (-(y ^ 2 / 2)) * V77KyleU.Nm Q y := by
    unfold bayesNum V77KyleU.Nm
    rw [integral_congr_ae (hae.mono fun vx h => by rw [h])]
    have hmap := integral_map (μ := μ) (φ := Prod.fst)
      (f := fun v : ℝ => v * Real.exp (-((y - Q v) ^ 2 / 2)))
      measurable_fst.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable
    rw [hV] at hmap
    change ∫ vx : ℝ × ℝ, vx.1 * Real.exp (-((y - Q vx.1) ^ 2 / 2)) ∂μ = _
    rw [← hmap, ← integral_const_mul]
    congr 1; ext v
    rw [hker (Q v)]; ring
  have hden : bayesDen μ y = Real.exp (-(y ^ 2 / 2)) * V77KyleU.Dn Q y := by
    unfold bayesDen V77KyleU.Dn
    rw [integral_congr_ae (hae.mono fun vx h => by rw [h])]
    have hmap := integral_map (μ := μ) (φ := Prod.fst)
      (f := fun v : ℝ => Real.exp (-((y - Q v) ^ 2 / 2)))
      measurable_fst.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable
    rw [hV] at hmap
    change ∫ vx : ℝ × ℝ, Real.exp (-((y - Q vx.1) ^ 2 / 2)) ∂μ = _
    rw [← hmap, ← integral_const_mul]
    congr 1; ext v
    exact hker (Q v)
  unfold bayesP V77KyleU.kp
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- When `X = Q(V)` `μ`-a.s., `pbar μ` equals `V77KyleU.Pb (V77KyleU.kp Q)` everywhere. -/
theorem pbar_eq_Pb (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {Q : ℝ → ℝ} (hQ : Measurable Q)
    (hae : ∀ᵐ vx ∂μ, vx.2 = Q vx.1) :
    pbar μ = V77KyleU.Pb (V77KyleU.kp Q) := by
  ext x
  unfold pbar V77KyleU.Pb
  rw [bayesP_eq_kp μ hV hQ hae]

/-- **`T-thm:kmx_one`**: with one trader (`N = 1`) and no fee, in every mixed equilibrium
`(V, X) ~ μ` with `V ~ N(0, 1)`, we have `X = V` a.s., `l = 1/2`, and `w = 1/2`. -/
theorem kmx_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam)
    (hopt : ∀ᵐ vx ∂μ, ∀ x' : ℝ,
      x' * (vx.1 - pbar μ x') ≤ vx.2 * (vx.1 - pbar μ vx.2)) :
    (∀ᵐ vx ∂μ, vx.2 = vx.1) ∧ lVal μ = 1 / 2 ∧ wVal μ = 1 / 2 := by
  set c : ℝ → ℝ := fun x => x * pbar μ x
  have hopt' : ∀ᵐ vx ∂μ, vx ∈ optSet c := hopt.mono fun vx h x' => by
    have := h x'
    dsimp only [c]; linarith
  obtain ⟨Q, hQ_mono, hae_Q, hQ_opt⟩ := monotone_selector_of_optSet μ hV c hopt'
  have hQ_meas : Measurable Q := hQ_mono.measurable
  have hkp : bayesP μ = V77KyleU.kp Q := bayesP_eq_kp μ hV hQ_meas hae_Q
  have hpbar : pbar μ = V77KyleU.Pb (V77KyleU.kp Q) := pbar_eq_Pb μ hV hQ_meas hae_Q
  have hE := V77KyleU.kp_EG hQ_meas
  have hpc : Continuous (pbar μ) := by rw [hpbar]; exact V77KyleU.Pb_cont hE
  have hc_cont : Continuous c := continuous_id.mul hpc
  have hm : V77KyleU.KyleMarket V77KyleU.rho Prod.fst Prod.snd Q (V77KyleU.kp Q) := by
    refine ⟨measurable_fst, measurable_snd, by simp, by simp, ?_, hQ_meas,
      V77KyleU.kp_meas hQ_meas, ?_⟩
    · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp
    · exact V77KyleU.kp_condExp measurable_fst measurable_snd (by simp) (by simp)
        (by rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
                measurable_snd.aemeasurable]; simp) hQ_meas
  have hsmooth : (fun t : ℝ => ∫ ω : ℝ × ℝ, V77KyleU.kp Q (t + ω.2) ∂V77KyleU.rho) = pbar μ := by
    ext t
    rw [hpbar]; unfold V77KyleU.Pb
    have hmap := integral_map (μ := V77KyleU.rho) (φ := Prod.snd)
      (f := fun u : ℝ => V77KyleU.kp Q (t + u))
      measurable_snd.aemeasurable
      ((V77KyleU.kp_meas hQ_meas).comp (measurable_const.add measurable_id)).aestronglyMeasurable
    simp only [Measure.map_snd_prod, measure_univ, one_smul] at hmap
    exact hmap.symm
  have hmax : ∀ᵐ v : ℝ, ∀ q : ℝ,
      V77KyleU.Phi 1 (fun t => ∫ ω : ℝ × ℝ, V77KyleU.kp Q (t + ω.2) ∂V77KyleU.rho) v q ≤
      V77KyleU.Phi 1 (fun t => ∫ ω : ℝ × ℝ, V77KyleU.kp Q (t + ω.2) ∂V77KyleU.rho) v (Q v) := by
    rw [hsmooth]
    filter_upwards [hQ_mono.countable_not_continuousAt.ae_notMem volume] with v hv q
    have hc_at : ContinuousAt Q v := by simpa using hv
    have hq := hQ_opt hc_cont v hc_at q
    unfold V77KyleU.Phi
    norm_num
    dsimp only [c] at hq
    linarith
  have hQ_id : ∀ᵐ v : ℝ, Q v = v := by
    filter_upwards [V77KyleU.kyle_unique_P (N := 1) le_rfl (by norm_num) hm hQ_mono hmax] with v hv
    simpa using hv
  have hQ_id_gam : ∀ᵐ v ∂gam, Q v = v := V77KyleU.ae_gam_iff.2 hQ_id
  have hQ_id_mu : ∀ᵐ vx ∂μ, Q vx.1 = vx.1 :=
    (ae_map_iff (μ := μ) (f := Prod.fst) measurable_fst.aemeasurable
      (measurableSet_eq_fun hQ_meas measurable_id)).1 (by rwa [hV])
  have hXV : ∀ᵐ vx ∂μ, vx.2 = vx.1 := by
    filter_upwards [hae_Q, hQ_id_mu] with vx h1 h2
    rw [h1, h2]
  have hpf : ∀ y : ℝ, bayesP μ y = (1 / 2 : ℝ) * y := by
    intro y
    rw [hkp, V77KyleU.kp_congr hQ_id]
    have hlin := V77KyleU.kp_linear 1 y
    have h1 : (1 : ℝ) / (1 + (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
    rw [h1] at hlin
    simpa [one_mul] using hlin
  have hXV_prod : ∀ᵐ ω ∂(jointLaw μ), ω.1.2 = ω.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae hXV
  have hPY_ae : ∀ᵐ ω ∂(jointLaw μ),
      bayesP μ (ω.1.2 + ω.2) = (1 / 2 : ℝ) * (ω.1.1 + ω.2) :=
    hXV_prod.mono fun ω h => by rw [hpf, h]
  have hl : lVal μ = 1 / 2 := by
    have h1 := kin_one μ hV
    have hzero : ∫ ω, (bayesP μ (ω.1.2 + ω.2) - (1 / 2 : ℝ) * (ω.1.1 + ω.2)) ^ 2
        ∂(jointLaw μ) = 0 := by
      have hcongr : (fun ω : (ℝ × ℝ) × ℝ =>
          (bayesP μ (ω.1.2 + ω.2) - (1 / 2 : ℝ) * (ω.1.1 + ω.2)) ^ 2)
          =ᵐ[jointLaw μ] fun _ => (0 : ℝ) := hPY_ae.mono fun ω h => by simp [h]
      rw [integral_congr_ae hcongr, integral_zero]
    linarith
  have hw : wVal μ = 1 / 2 := by
    have h1 := kin_loss_sq_le μ hV
    rw [hl] at h1
    nlinarith [sq_nonneg (wVal μ - 1 / 2)]
  exact ⟨hXV, hl, hw⟩

/-! ### Section 3: Standard normal density, tail, and rigorous numeric bounds -/

/-- Standard normal density `φ(x) = (√(2π))⁻¹ exp(-x²/2)`. -/
noncomputable def stdPhi (x : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

/-- Standard normal upper tail `Φ̄(x) = 1 - Φ(x) = P(Z > x)`. -/
noncomputable def stdTail (x : ℝ) : ℝ :=
  1 - normalCDF x

lemma stdPhi_pos (x : ℝ) : 0 < stdPhi x := by
  unfold stdPhi; positivity

lemma stdPhi_cont : Continuous stdPhi := by
  unfold stdPhi; fun_prop

lemma stdPhi_meas : Measurable stdPhi := stdPhi_cont.measurable

lemma stdPhi_eq_gaussianPDFReal (x : ℝ) : stdPhi x = gaussianPDFReal 0 1 x := by
  unfold stdPhi gaussianPDFReal
  simp only [NNReal.coe_one, sub_zero, mul_one, neg_div]

lemma stdPhi_integrable : Integrable stdPhi volume := by
  have : stdPhi = gaussianPDFReal 0 1 := funext stdPhi_eq_gaussianPDFReal
  rw [this]; exact integrable_gaussianPDFReal 0 1

lemma hasDerivAt_stdPhi (x : ℝ) : HasDerivAt stdPhi (-x * stdPhi x) x := by
  unfold stdPhi
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1; push_cast; ring
  have h2 := h1.exp.const_mul (√(2 * Real.pi))⁻¹
  convert h2 using 1; ring

lemma stdTail_eq_integral (x : ℝ) : stdTail x = ∫ t in Set.Ioi x, stdPhi t := by
  unfold stdTail normalCDF
  have h1 : gam.real (Set.Iic x) + gam.real (Set.Ioi x) = 1 := by
    have hu := measureReal_union (μ := gam) (s₁ := Set.Iic x) (s₂ := Set.Ioi x)
      (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    rw [Set.Iic_union_Ioi, probReal_univ] at hu
    exact hu.symm
  have h2 : gam.real (Set.Ioi x) = ∫ t in Set.Ioi x, stdPhi t := by
    unfold Measure.real
    rw [show gam = gaussianReal 0 1 from rfl,
        gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Ioi]
    have hnn : ∀ t : ℝ, 0 ≤ gaussianPDFReal 0 1 t := fun t => by
      unfold gaussianPDFReal; positivity
    have hpdf : (fun t : ℝ => gaussianPDF 0 1 t) =
        fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t) := rfl
    rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (Eventually.of_forall hnn), ENNReal.toReal_ofReal (integral_nonneg hnn)]
    congr 1; ext t; exact (stdPhi_eq_gaussianPDFReal t).symm
  linarith

lemma stdTail_pos (x : ℝ) : 0 < stdTail x := by
  rw [stdTail_eq_integral]
  rw [integral_pos_iff_support_of_nonneg (fun t => (stdPhi_pos t).le) stdPhi_integrable.integrableOn]
  have hsupp : Function.support stdPhi = Set.univ := by
    ext t; simp [(stdPhi_pos t).ne']
  rw [hsupp, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma stdTail_zero : stdTail 0 = 1 / 2 := by
  unfold stdTail normalCDF
  have hsym : gam.map Neg.neg = gam := by rw [gaussianReal_map_neg, neg_zero]
  have h1 : gam.real (Set.Ici 0) = gam.real (Set.Iic 0) := by
    have : (Neg.neg ⁻¹' Set.Iic (0 : ℝ)) = Set.Ici (0 : ℝ) := by ext t; simp
    rw [← this]; unfold Measure.real
    rw [← Measure.map_apply (by fun_prop) measurableSet_Iic, hsym]
  have h2 : gam.real (Set.Iic 0 ∪ Set.Ici 0) = 1 := by
    rw [Set.Iic_union_Ici, probReal_univ]
  have h3 : gam.real (Set.Iic 0 ∩ Set.Ici 0) = 0 := by
    rw [Set.Iic_inter_Ici, Set.Icc_self]
    simp [Measure.real, gam_countable_zero (Set.countable_singleton (0 : ℝ))]
  have hu := measureReal_union_add_inter (μ := gam) (s := Set.Iic 0) (t := Set.Ici 0)
    measurableSet_Ici
  linarith

lemma stdTail_anti : Antitone stdTail := by
  intro a b hab
  unfold stdTail normalCDF
  have := measureReal_mono (μ := gam) (Set.Iic_subset_Iic.2 hab)
  linarith

lemma stdTail_eq_one_sub_kappa_div_two (x : ℝ) : stdTail x = (1 - kappa x) / 2 := by
  unfold stdTail kappa; ring

/-- Mills-ratio upper bound: `Φ̄(x) ≤ √(π / 2) φ(x)` for all `x ≥ 0`. -/
theorem stdTail_le_sqrt_pi_div_two_mul_stdPhi {x : ℝ} (hx : 0 ≤ x) :
    stdTail x ≤ √(Real.pi / 2) * stdPhi x := by
  rw [stdTail_eq_integral]
  have hshift : ∫ t in Set.Ioi x, stdPhi t = ∫ s in Set.Ioi (0 : ℝ), stdPhi (x + s) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := integral_add_left_eq_self (μ := volume)
      (f := (Set.Ioi x).indicator stdPhi) x
    rw [← hcomp]
    congr 1; ext s
    by_cases hs : 0 < s
    · have hsx : x < x + s := by linarith
      simp [Set.indicator_of_mem, hs, hsx]
    · have hsx : ¬(x < x + s) := by linarith
      simp [Set.indicator_of_notMem, hs, hsx]
  rw [hshift]
  have hle : ∀ s ∈ Set.Ioi (0 : ℝ), stdPhi (x + s) ≤ Real.exp (-(x ^ 2 / 2)) * stdPhi s := by
    intro s hs
    unfold stdPhi
    have : -((x + s) ^ 2 / 2) ≤ -(x ^ 2 / 2) + -(s ^ 2 / 2) := by
      have : 0 ≤ x * s := mul_nonneg hx hs.le
      linarith
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-((x + s) ^ 2 / 2))
        ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2) + -(s ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (by positivity)
      _ = Real.exp (-(x ^ 2 / 2)) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2 / 2))) := by
          rw [Real.exp_add]; ring
  have hint_l : IntegrableOn (fun s => stdPhi (x + s)) (Set.Ioi 0) :=
    (stdPhi_integrable.comp_add_left x).integrableOn
  have hint_r : IntegrableOn (fun s => Real.exp (-(x ^ 2 / 2)) * stdPhi s) (Set.Ioi 0) :=
    (stdPhi_integrable.const_mul _).integrableOn
  calc ∫ s in Set.Ioi (0 : ℝ), stdPhi (x + s)
      ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)) * stdPhi s :=
        setIntegral_mono_on hint_l hint_r measurableSet_Ioi hle
    _ = Real.exp (-(x ^ 2 / 2)) * stdTail 0 := by
        rw [integral_const_mul, ← stdTail_eq_integral]
    _ = √(Real.pi / 2) * stdPhi x := by
        rw [stdTail_zero]; unfold stdPhi
        have hpi : 0 < Real.pi := Real.pi_pos
        have hc : (1 / 2 : ℝ) = √(Real.pi / 2) * (√(2 * Real.pi))⁻¹ := by
          rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hs2 : 0 < √(2 : ℝ) := by positivity
          have hsp : 0 < √Real.pi := by positivity
          field_simp [hs2.ne', hsp.ne']
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hc]; ring

/-- `x * φ(x)` is integrable on `ℝ` and `∫_{Ioi τ} x φ(x) dx = φ(τ)`. -/
lemma mul_stdPhi_integrable : Integrable (fun x : ℝ => x * stdPhi x) volume := by
  have h1 : Integrable (fun x : ℝ => x) gam :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h1
  convert h1 using 1; ext x
  rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul, mul_comm]

lemma stdPhi_tendsto_atTop : Tendsto stdPhi atTop (𝓝 0) := by
  unfold stdPhi
  have hbot : Tendsto (fun v : ℝ => -(v ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (√(2 * Real.pi))⁻¹

lemma integral_mul_stdPhi_Ioi (τ : ℝ) : ∫ v in Set.Ioi τ, v * stdPhi v = stdPhi τ := by
  have hlim : Tendsto (fun v : ℝ => -stdPhi v) atTop (𝓝 0) := by
    simpa using stdPhi_tendsto_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := τ) (f := fun v => -stdPhi v) (f' := fun v => v * stdPhi v) (m := 0)
    (fun v _ => (hasDerivAt_stdPhi v).neg.congr_deriv (by ring))
    mul_stdPhi_integrable.integrableOn hlim
  simpa using h

/-- `τ * Φ̄(τ) ≤ φ(τ)` for all `τ ≥ 0`. -/
theorem mul_stdTail_le_stdPhi (τ : ℝ) :
    τ * stdTail τ ≤ stdPhi τ := by
  rw [stdTail_eq_integral, ← integral_const_mul, ← integral_mul_stdPhi_Ioi τ]
  refine setIntegral_mono_on (stdPhi_integrable.const_mul τ).integrableOn
    mul_stdPhi_integrable.integrableOn measurableSet_Ioi fun v hv => ?_
  exact mul_le_mul_of_nonneg_right hv.le (stdPhi_pos v).le

/-- `v² φ(v)` is integrable on `ℝ`. -/
lemma sq_mul_stdPhi_integrable : Integrable (fun v : ℝ => v ^ 2 * stdPhi v) volume := by
  have h2 : Integrable (fun v : ℝ => v ^ 2) gam := (memLp_id_gaussianReal 2).integrable_sq
  rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h2
  convert h2 using 1; ext v
  rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul, mul_comm]

/-- `(v - τ)² φ(v)` is integrable on `ℝ`. -/
lemma sub_sq_mul_stdPhi_integrable (τ : ℝ) :
    Integrable (fun v : ℝ => (v - τ) ^ 2 * stdPhi v) volume := by
  have e : (fun v : ℝ => (v - τ) ^ 2 * stdPhi v) =
      fun v => (v ^ 2 * stdPhi v - (2 * τ) * (v * stdPhi v)) + τ ^ 2 * stdPhi v := by
    ext v; ring
  rw [e]
  exact (sq_mul_stdPhi_integrable.sub (mul_stdPhi_integrable.const_mul (2 * τ))).add
    (stdPhi_integrable.const_mul (τ ^ 2))

/-- `(v - τ) φ(v)` is integrable on `ℝ`. -/
lemma sub_mul_stdPhi_integrable (τ : ℝ) :
    Integrable (fun v : ℝ => (v - τ) * stdPhi v) volume := by
  have e : (fun v : ℝ => (v - τ) * stdPhi v) =
      fun v => v * stdPhi v - τ * stdPhi v := by ext v; ring
  rw [e]
  exact mul_stdPhi_integrable.sub (stdPhi_integrable.const_mul τ)

lemma hasDerivAt_stdTail (x : ℝ) : HasDerivAt stdTail (-stdPhi x) x := by
  unfold stdTail normalCDF
  have hcdf : HasDerivAt (fun t : ℝ => gam.real (Set.Iic t)) (stdPhi x) x := by
    have hdiff : ∀ t : ℝ, gam.real (Set.Iic t) =
        gam.real (Set.Iic 0) + ∫ s in (0 : ℝ)..t, stdPhi s := by
      intro t
      have e : stdTail t = 1 - gam.real (Set.Iic t) := rfl
      have e0 : stdTail 0 = 1 - gam.real (Set.Iic 0) := rfl
      have hsub : ∫ s in (0 : ℝ)..t, stdPhi s = stdTail 0 - stdTail t := by
        rcases le_total 0 t with ht | ht
        · rw [intervalIntegral.integral_of_le ht, stdTail_eq_integral, stdTail_eq_integral]
          have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := by
            ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
            constructor
            · intro h; rcases le_or_gt s t with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1]
            · rintro (⟨h, _⟩ | h) <;> linarith
          rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              stdPhi_integrable.integrableOn stdPhi_integrable.integrableOn]
          ring
        · rw [intervalIntegral.integral_of_ge ht, stdTail_eq_integral, stdTail_eq_integral]
          have hu : Set.Ioi t = Set.Ioc t 0 ∪ Set.Ioi 0 := by
            ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
            constructor
            · intro h; rcases le_or_gt s 0 with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1]
            · rintro (⟨h, _⟩ | h) <;> linarith
          rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              stdPhi_integrable.integrableOn stdPhi_integrable.integrableOn]
          ring
      linarith
    have hfun : (fun t : ℝ => gam.real (Set.Iic t)) =
        fun t => gam.real (Set.Iic 0) + ∫ s in (0 : ℝ)..t, stdPhi s := funext hdiff
    rw [hfun]
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (stdPhi_cont.intervalIntegrable 0 x)
      (stdPhi_cont.stronglyMeasurableAtFilter _ _) stdPhi_cont.continuousAt
    simpa using hprim.const_add (gam.real (Set.Iic 0))
  exact ((hasDerivAt_const x (1 : ℝ)).sub hcdf).congr_deriv (by ring)

lemma stdTail_tendsto_atTop : Tendsto stdTail atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun v => (stdTail_pos v).le)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
        exact stdTail_le_sqrt_pi_div_two_mul_stdPhi hv) ?_
  simpa using stdPhi_tendsto_atTop.const_mul (√(Real.pi / 2))

private lemma pow_mul_stdPhi_tendsto_atTop (k : ℕ) :
    Tendsto (fun v : ℝ => v ^ k * stdPhi v) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun v : ℝ => (√(2 * Real.pi))⁻¹ * (v ^ k / Real.exp (v ^ 2 / 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hv k) (stdPhi_pos v).le)]
    unfold stdPhi
    rw [Real.exp_neg, ← div_eq_mul_inv]
    ring_nf; rfl
  · have hbound : Tendsto (fun v : ℝ => (√(2 * Real.pi))⁻¹ * (((k + 1).factorial : ℝ) * 2 ^ (k + 1) / v ^ (k + 2)))
        atTop (𝓝 0) := by
      have : Tendsto (fun v : ℝ => v ^ (k + 2)) atTop atTop :=
        tendsto_pow_atTop (by omega)
      simpa using (tendsto_const_nhds.div_atTop this).const_mul (√(2 * Real.pi))⁻¹
    refine squeeze_zero'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
          exact mul_nonneg (by positivity) (div_nonneg (pow_nonneg hv k) (Real.exp_pos _).le))
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
        have hvpos : 0 < v := by linarith
        have hpow := Real.pow_div_factorial_le_exp (v ^ 2 / 2) (by positivity) (k + 1)
        have hexp : ((v ^ 2 / 2) ^ (k + 1)) / ((k + 1).factorial : ℝ) ≤ Real.exp (v ^ 2 / 2) := hpow
        have hfac_pos : (0 : ℝ) < (k + 1).factorial := by positivity
        have h2_pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        have hstep : v ^ k / Real.exp (v ^ 2 / 2) ≤
            ((k + 1).factorial : ℝ) * 2 ^ (k + 1) / v ^ (k + 2) := by
          rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          calc v ^ k * v ^ (k + 2)
              = v ^ (2 * (k + 1)) := by rw [← pow_add]; congr 1; omega
            _ = 2 ^ (k + 1) * (v ^ 2 / 2) ^ (k + 1) := by
                rw [div_pow, ← pow_mul, mul_div_cancel₀ _ h2_pos.ne']
            _ = ((k + 1).factorial : ℝ) * 2 ^ (k + 1) *
                  (((v ^ 2 / 2) ^ (k + 1)) / ((k + 1).factorial : ℝ)) := by
                field_simp [hfac_pos.ne']
            _ ≤ ((k + 1).factorial : ℝ) * 2 ^ (k + 1) * Real.exp (v ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        exact mul_le_mul_of_nonneg_left hstep (by positivity)) hbound

/-- `∫_{Ioi τ} (v - τ)² φ(v) dv = (1 + τ²) Φ̄(τ) - τ φ(τ) ≤ Φ̄(τ)` for `τ ≥ 0`. -/
theorem integral_sub_sq_stdPhi {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v =
      (1 + τ ^ 2) * stdTail τ - τ * stdPhi τ ∧
    ∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v ≤ stdTail τ := by
  set F : ℝ → ℝ := fun v => -((v - 2 * τ) * stdPhi v) - (1 + τ ^ 2) * stdTail v
  have hder : ∀ v : ℝ, HasDerivAt F ((v - τ) ^ 2 * stdPhi v) v := by
    intro v
    have h1 := ((hasDerivAt_id v).sub_const (2 * τ)).mul (hasDerivAt_stdPhi v)
    have h2 := (hasDerivAt_stdTail v).const_mul (1 + τ ^ 2)
    refine (h1.neg.sub h2).congr_deriv ?_
    simp only [id]; ring
  have hlim_vphi : Tendsto (fun v : ℝ => (v - 2 * τ) * stdPhi v) atTop (𝓝 0) := by
    have e : (fun v : ℝ => (v - 2 * τ) * stdPhi v) =
        fun v => v ^ 1 * stdPhi v - (2 * τ) * stdPhi v := by ext v; ring
    rw [e]
    simpa using (pow_mul_stdPhi_tendsto_atTop 1).sub (stdPhi_tendsto_atTop.const_mul (2 * τ))
  have hlim_F : Tendsto F atTop (𝓝 0) := by
    dsimp only [F]
    simpa using hlim_vphi.neg.sub (stdTail_tendsto_atTop.const_mul (1 + τ ^ 2))
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' (a := τ) (fun v _ => hder v)
    (sub_sq_mul_stdPhi_integrable τ).integrableOn hlim_F
  have hval : ∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v =
      (1 + τ ^ 2) * stdTail τ - τ * stdPhi τ := by
    dsimp only [F] at heq
    linarith
  refine ⟨hval, ?_⟩
  rw [hval]
  have hm := mul_stdTail_le_stdPhi τ
  nlinarith

/-- Integration by parts identity:
`∫_{Ioi τ} (v - τ) Φ̄(v) dv = (1/2) ∫_{Ioi τ} (v - τ)² φ(v) dv` for `τ ≥ 0`. -/
theorem integral_sub_stdTail {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ v in Set.Ioi τ, (v - τ) * stdTail v =
      (1 / 2 : ℝ) * ∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v := by
  have hint_tail : IntegrableOn (fun v : ℝ => (v - τ) * stdTail v) (Set.Ioi τ) := by
    refine ((sub_mul_stdPhi_integrable τ).const_mul (√(Real.pi / 2))).integrableOn.mono'
      (Continuous.aestronglyMeasurable (by
        have hc_tail : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
          (hasDerivAt_stdTail x).continuousAt
        exact (continuous_id.sub continuous_const).mul hc_tail))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    have hv0 : 0 ≤ v := le_trans hτ hv.le
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hv.out]) (stdTail_pos v).le)]
    have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi hv0
    calc (v - τ) * stdTail v
        ≤ (v - τ) * (√(Real.pi / 2) * stdPhi v) := mul_le_mul_of_nonneg_left hm (by linarith [hv.out])
      _ = √(Real.pi / 2) * ((v - τ) * stdPhi v) := by ring
  have hint_sq : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * ((v - τ) ^ 2 * stdPhi v)) (Set.Ioi τ) :=
    ((sub_sq_mul_stdPhi_integrable τ).const_mul (1 / 2)).integrableOn
  set H : ℝ → ℝ := fun v => (1 / 2 : ℝ) * ((v - τ) ^ 2 * stdTail v)
  have hder : ∀ v : ℝ, HasDerivAt H ((v - τ) * stdTail v - (1 / 2 : ℝ) * ((v - τ) ^ 2 * stdPhi v)) v := by
    intro v
    have h1 : HasDerivAt (fun s => (s - τ) ^ 2) (2 * (v - τ)) v := by
      refine (((hasDerivAt_id v).sub_const τ).pow 2).congr_deriv ?_
      simp only [id]; ring
    have h2 := (h1.mul (hasDerivAt_stdTail v)).const_mul (1 / 2 : ℝ)
    convert h2 using 1; ring
  have hlim_H : Tendsto H atTop (𝓝 0) := by
    have hdom : Tendsto (fun v : ℝ => (1 / 2 : ℝ) * √(Real.pi / 2) * ((v - τ) ^ 2 * stdPhi v))
        atTop (𝓝 0) := by
      have e : (fun v : ℝ => (v - τ) ^ 2 * stdPhi v) =
          fun v => (v ^ 2 * stdPhi v - (2 * τ) * (v ^ 1 * stdPhi v)) + τ ^ 2 * stdPhi v := by
        ext v; ring
      have h0 : Tendsto (fun v : ℝ => (v - τ) ^ 2 * stdPhi v) atTop (𝓝 0) := by
        rw [e]
        simpa using ((pow_mul_stdPhi_tendsto_atTop 2).sub
          ((pow_mul_stdPhi_tendsto_atTop 1).const_mul (2 * τ))).add
          (stdPhi_tendsto_atTop.const_mul (τ ^ 2))
      simpa using h0.const_mul ((1 / 2 : ℝ) * √(Real.pi / 2))
    refine squeeze_zero' (Eventually.of_forall fun v => by
        dsimp only [H]; exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (stdTail_pos v).le))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
          dsimp only [H]
          have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi hv
          have := mul_le_mul_of_nonneg_left hm (sq_nonneg (v - τ))
          linarith) hdom
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' (a := τ) (fun v _ => hder v)
    (hint_tail.sub hint_sq) hlim_H
  have hHτ : H τ = 0 := by simp [H]
  rw [hHτ, sub_self] at heq
  rw [integral_sub hint_tail hint_sq, integral_const_mul] at heq
  linarith

/-! ### Section 3b: Rigorous normal CDF / tail bounds -/

/-- Combined alternating Taylor bounds for `exp(-x)` (`x ≥ 0`). -/
private lemma exp_neg_taylor_bound : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
    (Even n → ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ) ≤ Real.exp (-x)) ∧
    (Odd n → Real.exp (-x) ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact ⟨fun _ => by simp [(Real.exp_pos (-x)).le], fun h => by simp at h⟩
  | succ n ih =>
    intro x hx
    set h : ℝ → ℝ := fun t =>
      Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ) with hh
    have h0 : h 0 = 0 := by simp [hh, Finset.sum_range_succ']
    have hder : ∀ t : ℝ, HasDerivAt h
        (-(Real.exp (-t) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))) t := by
      intro t
      have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (x := t)
        (A := fun k s => (-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ))
        (A' := fun k => (-1 : ℝ) ^ k * (k * t ^ (k - 1)) / (k.factorial : ℝ))
        (fun k _ => ((hasDerivAt_pow k t).const_mul ((-1 : ℝ) ^ k)).div_const (k.factorial : ℝ))
      have hs' : HasDerivAt
          (fun s => ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))) t := by
        convert hs using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
        rw [show -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ)) =
              ∑ k ∈ Finset.range n, -((-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ)) from
            (Finset.sum_neg_distrib (s := Finset.range n)
              (f := fun k => (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))).symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hk, hf]
      have h1 : HasDerivAt (fun s => Real.exp (-s) -
            ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ))
          (Real.exp (-t) * (-1) -
            -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))) t :=
        ((hasDerivAt_id t).neg.exp).sub hs'
      rw [hh]
      convert h1 using 1; ring
    constructor
    · intro hev
      have hodd : Odd n := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using hev
      have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hder t).continuousAt.continuousWithinAt)
          (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hder t).deriv]
            have := (ih t (interior_subset ht)).2 hodd
            linarith)
      have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
      rw [h0] at this; dsimp only [h] at this; linarith
    · intro hodd
      have hev : Even n := by simpa [Nat.odd_add_one, Nat.not_odd_iff_even] using hodd
      have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun t _ => (hder t).continuousAt.continuousWithinAt)
          (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hder t).deriv]
            have := (ih t (interior_subset ht)).1 hev
            linarith)
      have := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
      rw [h0] at this; dsimp only [h] at this; linarith

/-- Upper bound on `κ(z)` via the odd alternating Taylor series of `exp(-t²/2)` of `2m + 1` terms. -/
private lemma kappa_le_taylor (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    kappa z ≤
      √(2 / Real.pi) *
        ∑ k ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
  rw [kappa_eq_integral hz]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hint_l : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) volume 0 z :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_r : IntervalIntegrable
      (fun t : ℝ => ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ)) volume 0 z :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hz hint_l hint_r (fun t _ =>
    (exp_neg_taylor_bound (2 * m + 1) (t ^ 2 / 2) (by positivity)).2 ⟨m, rfl⟩)
  have heval : ∫ t in (0 : ℝ)..z,
      ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun t : ℝ => (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ)) =
        fun t => ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * t ^ (2 * k) := by
      ext t; rw [div_pow, ← pow_mul]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero]
    push_cast; field_simp
  rwa [heval] at hmono

private lemma kappa_gt_of_taylor8 {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hnum : (3141593 / 1000000 : ℝ) * c ^ 2 <
      2 * (∑ k ∈ Finset.range 8,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) ^ 2)
    (hs_nn : 0 ≤ ∑ k ∈ Finset.range 8,
      (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
        ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) :
    c < kappa z := by
  have ht := kappa_ge_taylor 4 hz
  change √(2 / Real.pi) * (∑ k ∈ Finset.range 8, _) ≤ kappa z at ht
  have hpi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsq : c ^ 2 < (√(2 / Real.pi) *
      ∑ k ∈ Finset.range 8,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    nlinarith [sq_nonneg c]
  have hlt : c < √(2 / Real.pi) *
      ∑ k ∈ Finset.range 8,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    nlinarith [Real.sqrt_nonneg (2 / Real.pi), mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) hs_nn]
  linarith

private lemma kappa_lt_of_taylor9 {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hnum : 2 * (∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) ^ 2 <
      (3141592 / 1000000 : ℝ) * c ^ 2)
    (hs_nn : 0 ≤ ∑ k ∈ Finset.range 9,
      (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
        ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) :
    kappa z < c := by
  have ht := kappa_le_taylor 4 hz
  change kappa z ≤ √(2 / Real.pi) * (∑ k ∈ Finset.range 9, _) at ht
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsq : (√(2 / Real.pi) *
      ∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) ^ 2 < c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    nlinarith [sq_nonneg c]
  have hlt : √(2 / Real.pi) *
      ∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) < c := by
    nlinarith [Real.sqrt_nonneg (2 / Real.pi), mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) hs_nn]
  linarith

/-- Rigorous bound for `T-thm:kin_one`: `z ≥ 0.6745 → 1/2 < κ(z)`. -/
theorem kappa_gt_half_of_ge_06745 {z : ℝ} (hz : (6745 / 10000 : ℝ) ≤ z) :
    (1 : ℝ) / 2 < kappa z := by
  refine lt_of_lt_of_le ?_ (kappa_mono hz)
  refine kappa_gt_of_taylor8 (by norm_num) (by norm_num) ?_ ?_ <;>
    simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num

/-- Rigorous bound: `1/2 < κ(1)`. -/
theorem kappa_one_gt_half : (1 : ℝ) / 2 < kappa 1 :=
  kappa_gt_half_of_ge_06745 (by norm_num)

/-- Rigorous bound: `κ(1) < 0.683`, hence `Φ̄(1) > 0.1585 > 11.6 / 75`. -/
theorem kappa_one_lt : kappa 1 < (683 / 1000 : ℝ) := by
  refine kappa_lt_of_taylor9 (by norm_num) (by norm_num) ?_ ?_ <;>
    simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num

theorem stdTail_one_ge : (116 / 10 : ℝ) / 75 ≤ stdTail 1 := by
  rw [stdTail_eq_one_sub_kappa_div_two]
  linarith [kappa_one_lt]

/-- Rigorous bound: `√(κ(1)(1 - κ(1))) < 1/2 - 1/75`. -/
theorem sqrt_kappa_one_lt : √(kappa 1 * (1 - kappa 1)) < (1 : ℝ) / 2 - 1 / 75 := by
  have h1 := kappa_one_gt_half
  have h2 := kappa_one_lt
  have hprod : kappa 1 * (1 - kappa 1) < ((1 : ℝ) / 2 - 1 / 75) ^ 2 := by
    have hge : (682 / 1000 : ℝ) < kappa 1 := by
      refine kappa_gt_of_taylor8 (by norm_num) (by norm_num) ?_ ?_ <;>
        simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num
    nlinarith
  have hnn : 0 ≤ (1 : ℝ) / 2 - 1 / 75 := by norm_num
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_lt_sqrt (by nlinarith) hprod

/-! ### Section 4: `T-thm:kin_one` -/

private lemma sqrt_ge_one_sub_abs {x : ℝ} (hx : 0 ≤ x) : 1 - |x - 1| ≤ √x := by
  rcases le_total 1 x with h | h
  · rw [abs_of_nonneg (by linarith)]
    have h1 : (1 : ℝ) ≤ √x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h
    linarith
  · rw [abs_of_nonpos (by linarith)]
    have h1 : x ≤ √x := by
      have hsq : x ^ 2 ≤ x := by nlinarith
      calc x = √(x ^ 2) := (Real.sqrt_sq hx).symm
        _ ≤ √x := Real.sqrt_le_sqrt hsq
    linarith

private lemma inv_sqrt_ge_one_sub_half_abs {y : ℝ} (hy : 0 < y) :
    1 - |y - 1| / 2 ≤ 1 / √y := by
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  have hsq : √y ^ 2 = y := Real.sq_sqrt hy.le
  have hconv : 1 - (y - 1) / 2 ≤ 1 / √y := by
    rw [le_div_iff₀ hs]
    nlinarith [sq_nonneg (√y - 1), hs, hsq]
  have habs : (y - 1) / 2 ≤ |y - 1| / 2 := div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
  linarith

private lemma mul_ge_one_sub_add {A B θ θ' : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hθ0 : 0 ≤ θ) (hθ'0 : 0 ≤ θ')
    (hA : 1 - θ ≤ A) (hB : 1 - θ' ≤ B) :
    1 - θ - θ' ≤ A * B := by
  by_cases h1 : 1 ≤ θ
  · have := mul_nonneg hA0 hB0; linarith
  · by_cases h2 : 1 ≤ θ'
    · have := mul_nonneg hA0 hB0; linarith
    · have := mul_le_mul hA hB (by linarith) hA0
      nlinarith

private lemma sqrt_div_ge {av as : ℝ} (hav : 0 ≤ av) (has : 0 < as) :
    1 - 2 * |av - 1 / 2| - |as - 1 / 2| ≤ √(av / as) := by
  have e : √(av / as) = √(2 * av) * (1 / √(2 * as)) := by
    rw [show av / as = (2 * av) / (2 * as) by field_simp,
        Real.sqrt_div (by linarith), mul_one_div]
  rw [e]
  have h1 : 1 - |2 * av - 1| ≤ √(2 * av) := sqrt_ge_one_sub_abs (by linarith)
  have h2 : 1 - |2 * as - 1| / 2 ≤ 1 / √(2 * as) := inv_sqrt_ge_one_sub_half_abs (by linarith)
  have ha1 : |2 * av - 1| = 2 * |av - 1 / 2| := by
    rw [show 2 * av - 1 = 2 * (av - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha2 : |2 * as - 1| / 2 = |as - 1 / 2| := by
    rw [show 2 * as - 1 = 2 * (as - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [ha1] at h1; rw [ha2] at h2
  exact mul_ge_one_sub_add (Real.sqrt_nonneg _) (by positivity) (by positivity) (by positivity) h1 h2

/-- Constant bound in Step 4 of `thm:kin_one`: `4 * (5/2 + π/8) ≤ 11.6`. -/
lemma four_mul_K_const_le : 4 * ((5 : ℝ) / 2 + Real.pi / 8) ≤ 116 / 10 := by
  linarith [Real.pi_lt_d4]

/-- **Consequence of `thm:kin_one` for `z ≥ 1`**: given `κ(z) < w`, we have `1/75 ≤ 1/2 - l`. -/
theorem kin_one_min_ge_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {z : ℝ} (hz : 1 ≤ z) (hw : kappa z < wVal μ) :
    (1 : ℝ) / 75 ≤ 1 / 2 - lVal μ := by
  have hk1 : kappa 1 < wVal μ := lt_of_le_of_lt (kappa_mono hz) hw
  have h1 : (1 : ℝ) / 2 < kappa 1 := kappa_one_gt_half
  have hprod : wVal μ * (1 - wVal μ) < kappa 1 * (1 - kappa 1) := by
    nlinarith
  have hl_le : lVal μ ≤ √(kappa 1 * (1 - kappa 1)) := by
    have : |lVal μ| ≤ √(wVal μ * (1 - wVal μ)) := kin_abs_loss_le μ hV
    have hlt : √(wVal μ * (1 - wVal μ)) ≤ √(kappa 1 * (1 - kappa 1)) :=
      Real.sqrt_le_sqrt hprod.le
    linarith [le_abs_self (lVal μ)]
  linarith [sqrt_kappa_one_lt]

/-- **`T-thm:kin_one`, last statement**: if `z ≥ 0.6745` and `κ(z) < w`, then `w > 1/2`. -/
theorem kin_one_w_gt_half {z w : ℝ} (hz : (6745 / 10000 : ℝ) ≤ z) (hw : kappa z < w) :
    (1 : ℝ) / 2 < w :=
  lt_trans (kappa_gt_half_of_ge_06745 hz) hw

/-- Gaussian integration by parts identity: `∫ u * f(x + u) dgam(u) = Pbd f x` (definitional). -/
private lemma integral_mul_eq_Pbd (f : ℝ → ℝ) (x : ℝ) :
    ∫ u : ℝ, u * f (x + u) ∂gam = V77KyleU.Pbd f x := rfl

/-- Elementary `L²` projection onto `span{1, u}` in `L²(gam)`. -/
private lemma gam_proj_bound {g : ℝ → ℝ} (hg : MemLp g 2 gam) :
    (∫ u, g u ∂gam) ^ 2 + (∫ u, u * g u ∂gam) ^ 2 ≤ ∫ u, g u ^ 2 ∂gam := by
  set m := ∫ u, g u ∂gam
  set b := ∫ u, u * g u ∂gam
  have h1 : Integrable g gam := hg.integrable one_le_two
  have hu : MemLp (fun u : ℝ => u) 2 gam := memLp_id_gaussianReal 2
  have hu2 : Integrable (fun u : ℝ => u ^ 2) gam := hu.integrable_sq
  have hug : Integrable (fun u : ℝ => u * g u) gam := hu.integrable_mul hg
  have hg2 : Integrable (fun u : ℝ => g u ^ 2) gam := hg.integrable_sq
  have huint : ∫ u : ℝ, u ∂gam = 0 := V77KyleU.integral_id_gam
  have hu2int : ∫ u : ℝ, u ^ 2 ∂gam = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  have hnn : 0 ≤ ∫ u : ℝ, (g u - m - b * u) ^ 2 ∂gam := integral_nonneg fun u => sq_nonneg _
  have hrew : (fun u : ℝ => (g u - m - b * u) ^ 2) =
      fun u => ((((g u ^ 2 + (-(2 * m)) * g u) + (-(2 * b)) * (u * g u)) + m ^ 2) +
        b ^ 2 * u ^ 2) + (2 * m * b) * u := by ext u; ring
  have i1 : Integrable (fun u : ℝ => g u ^ 2 + -(2 * m) * g u) gam := hg2.add (h1.const_mul (-(2 * m)))
  have i2 : Integrable (fun u : ℝ => (g u ^ 2 + -(2 * m) * g u) + -(2 * b) * (u * g u)) gam :=
    i1.add (hug.const_mul (-(2 * b)))
  have i3 : Integrable (fun u : ℝ => ((g u ^ 2 + -(2 * m) * g u) + -(2 * b) * (u * g u)) + m ^ 2) gam :=
    i2.add (integrable_const (m ^ 2))
  have i4 : Integrable (fun u : ℝ => (((g u ^ 2 + -(2 * m) * g u) + -(2 * b) * (u * g u)) + m ^ 2) + b ^ 2 * u ^ 2) gam :=
    i3.add (hu2.const_mul (b ^ 2))
  have i5 : Integrable (fun u : ℝ => (2 * m * b) * u) gam := (hu.integrable one_le_two).const_mul (2 * m * b)
  rw [hrew, integral_add i4 i5, integral_add i3 (hu2.const_mul (b ^ 2)),
      integral_add i2 (integrable_const (m ^ 2)), integral_add i1 (hug.const_mul (-(2 * b))),
      integral_add hg2 (h1.const_mul (-(2 * m)))] at hnn
  have hi5_val : ∫ u : ℝ, (2 * m * b) * u ∂gam = 0 := by
    rw [integral_const_mul, huint, mul_zero]
  rw [hi5_val, add_zero] at hnn
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hu2int, mul_one] at hnn
  have hm_def : ∫ u, g u ∂gam = m := rfl
  have hb_def : ∫ u, u * g u ∂gam = b := rfl
  rw [hm_def, hb_def] at hnn
  have h1 : ∫ u, g u ^ 2 ∂gam + -(2 * m) * m + -(2 * b) * b + m ^ 2 + b ^ 2 =
      ∫ u, g u ^ 2 ∂gam - m ^ 2 - b ^ 2 := by ring
  linarith [hnn, h1]

/-- Dyadic Riemann-sum lower bound for `j(v) - j(t)` where `j = √J`, `J(s) = R(s)^2 * a(s)`,
and `R(s₁) * (s₂ - s₁) ≤ J(s₂) - J(s₁) ≤ R(s₂) * (s₂ - s₁)`. -/
private lemma sqrt_value_integral_le {R a : ℝ → ℝ} {t v : ℝ} (htv : t < v)
    (hR_mono : Monotone R) (hR_pos : ∀ s ∈ Set.Icc t v, 0 < R s)
    (ha_pos : ∀ s ∈ Set.Icc t v, 0 < a s)
    (hsub : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc t v → s₂ ∈ Set.Icc t v →
      R s₁ * (s₂ - s₁) ≤ R s₂ ^ 2 * a s₂ - R s₁ ^ 2 * a s₁) :
    ∫ s in Set.Ioo t v, (1 / (2 * √(a s))) ≤ √(R v ^ 2 * a v) - √(R t ^ 2 * a t) := by
  set J : ℝ → ℝ := fun s => R s ^ 2 * a s
  set j : ℝ → ℝ := fun s => √(J s)
  have hJ_pos : ∀ s ∈ Set.Icc t v, 0 < J s := fun s hs => mul_pos (sq_pos_of_pos (hR_pos s hs)) (ha_pos s hs)
  have hj_pos : ∀ s ∈ Set.Icc t v, 0 < j s := fun s hs => Real.sqrt_pos.2 (hJ_pos s hs)
  have hj_mono : ∀ s₁ s₂, s₁ ∈ Set.Icc t v → s₂ ∈ Set.Icc t v → s₁ ≤ s₂ → j s₁ ≤ j s₂ := by
    intro s₁ s₂ h1 h2 hle
    have := hsub s₁ s₂ h1 h2
    have hRnn := (hR_pos s₁ h1).le
    have hJle : J s₁ ≤ J s₂ := by linarith [mul_nonneg hRnn (sub_nonneg.2 hle)]
    exact Real.sqrt_le_sqrt hJle
  have hJ_cont : ContinuousOn J (Set.Icc t v) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hRv : 0 < R v := hR_pos v ⟨htv.le, le_rfl⟩
    refine ⟨ε / (R v + 1), by positivity, fun s' hs' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases le_total s s' with hle | hle
    · have hlo := hsub s s' hs hs'
      have hhi := hsub s' s hs' hs
      have h1 : 0 ≤ J s' - J s := by linarith [mul_nonneg (hR_pos s hs).le (sub_nonneg.2 hle)]
      have h2 : J s' - J s ≤ R s' * (s' - s) := by linarith
      have h3 : R s' ≤ R v := hR_mono hs'.2
      have hdiff : s' - s < ε / (R v + 1) := by
        rw [abs_of_nonneg (sub_nonneg.2 hle)] at hd; exact hd
      rw [abs_of_nonneg h1]
      have : R v * (s' - s) < ε := by
        have := mul_lt_mul_of_pos_left hdiff (by linarith : 0 < R v + 1)
        have : (R v + 1) * (ε / (R v + 1)) = ε := mul_div_cancel₀ ε (by positivity)
        nlinarith
      nlinarith
    · have hlo := hsub s' s hs' hs
      have hhi := hsub s s' hs hs'
      have h1 : 0 ≤ J s - J s' := by linarith [mul_nonneg (hR_pos s' hs').le (sub_nonneg.2 hle)]
      have h2 : J s - J s' ≤ R s * (s - s') := by linarith
      have h3 : R s ≤ R v := hR_mono hs.2
      have hdiff : s - s' < ε / (R v + 1) := by
        rw [abs_of_nonpos (sub_nonpos.2 hle)] at hd; linarith
      rw [abs_of_nonpos (by linarith : J s' - J s ≤ 0)]
      have : R v * (s - s') < ε := by
        have := mul_lt_mul_of_pos_left hdiff (by linarith : 0 < R v + 1)
        have : (R v + 1) * (ε / (R v + 1)) = ε := mul_div_cancel₀ ε (by positivity)
        nlinarith
      nlinarith
  have hj_cont : ContinuousOn j (Set.Icc t v) := Real.continuous_sqrt.comp_continuousOn hJ_cont
  -- Dyadic partition step functions
  set len : ℝ := v - t
  have hlen : 0 < len := sub_pos.2 htv
  let pts : ℕ → ℕ → ℝ := fun n k => t + (k : ℝ) / (2 ^ n : ℝ) * len
  let hn : ℕ → ℝ → ℝ := fun n s =>
    ∑ k ∈ Finset.range (2 ^ n),
      (Set.Ico (pts n k) (pts n (k + 1))).indicator
        (fun _ => R (pts n k) / (j (pts n (k + 1)) + j (pts n k))) s
  have hpts_mem : ∀ n k, k ≤ 2 ^ n → pts n k ∈ Set.Icc t v := by
    intro n k hk
    dsimp only [pts, len]
    have h1 : (0 : ℝ) ≤ (k : ℝ) / (2 ^ n : ℝ) := by positivity
    have h2 : (k : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk
    constructor <;> nlinarith
  have hpts_lt : ∀ n k, pts n k < pts n (k + 1) := by
    intro n k
    have hdiff : pts n (k + 1) - pts n k = len / (2 ^ n : ℝ) := by
      dsimp only [pts]; push_cast; ring
    have hpos : 0 < len / (2 ^ n : ℝ) := by positivity
    linarith
  have hpts_diff : ∀ n k, pts n (k + 1) - pts n k = len / (2 ^ n : ℝ) := by
    intro n k; dsimp only [pts]; push_cast; ring
  have hstep_bound : ∀ n, ∫ s in Set.Ioo t v, hn n s ≤ j v - j t := by
    intro n
    dsimp only [hn]
    have hint_k : ∀ k ∈ Finset.range (2 ^ n),
        IntegrableOn ((Set.Ico (pts n k) (pts n (k + 1))).indicator
          (fun _ => R (pts n k) / (j (pts n (k + 1)) + j (pts n k)))) (Set.Ioo t v) := by
      intro k _
      exact (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Ico
    rw [integral_finsetSum _ hint_k]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        ∫ s in Set.Ioo t v, (Set.Ico (pts n k) (pts n (k + 1))).indicator
          (fun _ => R (pts n k) / (j (pts n (k + 1)) + j (pts n k))) s ≤
        j (pts n (k + 1)) - j (pts n k) := by
      intro k hk
      have hk_lt : k < 2 ^ n := Finset.mem_range.1 hk
      have h1 : pts n k ∈ Set.Icc t v := hpts_mem n k hk_lt.le
      have h2 : pts n (k + 1) ∈ Set.Icc t v := hpts_mem n (k + 1) hk_lt
      rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
      have hvol : (volume : Measure ℝ).real (Set.Ioo t v ∩ Set.Ico (pts n k) (pts n (k + 1))) ≤
          pts n (k + 1) - pts n k := by
        calc (volume : Measure ℝ).real (Set.Ioo t v ∩ Set.Ico (pts n k) (pts n (k + 1)))
            ≤ (volume : Measure ℝ).real (Set.Ico (pts n k) (pts n (k + 1))) :=
              measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ico])
          _ = pts n (k + 1) - pts n k := by
              rw [Real.volume_real_Ico_of_le (hpts_lt n k).le]
      have hden_pos : 0 < j (pts n (k + 1)) + j (pts n k) :=
        add_pos (hj_pos _ h2) (hj_pos _ h1)
      have hc_nn : 0 ≤ R (pts n k) / (j (pts n (k + 1)) + j (pts n k)) :=
        div_nonneg (hR_pos _ h1).le hden_pos.le
      calc (volume : Measure ℝ).real (Set.Ioo t v ∩ Set.Ico (pts n k) (pts n (k + 1))) *
              (R (pts n k) / (j (pts n (k + 1)) + j (pts n k)))
          ≤ (pts n (k + 1) - pts n k) *
              (R (pts n k) / (j (pts n (k + 1)) + j (pts n k))) :=
            mul_le_mul_of_nonneg_right hvol hc_nn
        _ = (R (pts n k) * (pts n (k + 1) - pts n k)) / (j (pts n (k + 1)) + j (pts n k)) := by ring
        _ ≤ (J (pts n (k + 1)) - J (pts n k)) / (j (pts n (k + 1)) + j (pts n k)) :=
            div_le_div_of_nonneg_right (hsub (pts n k) (pts n (k + 1)) h1 h2) hden_pos.le
        _ = j (pts n (k + 1)) - j (pts n k) := by
            have hsq1 : j (pts n (k + 1)) ^ 2 = J (pts n (k + 1)) := Real.sq_sqrt (hJ_pos _ h2).le
            have hsq2 : j (pts n k) ^ 2 = J (pts n k) := Real.sq_sqrt (hJ_pos _ h1).le
            rw [div_eq_iff hden_pos.ne']
            nlinarith
    have hsum_le := Finset.sum_le_sum hterm
    have hteles : ∑ k ∈ Finset.range (2 ^ n), (j (pts n (k + 1)) - j (pts n k)) =
        j (pts n (2 ^ n)) - j (pts n 0) :=
      Finset.sum_range_sub (fun k => j (pts n k)) (2 ^ n)
    have h0 : pts n 0 = t := by simp [pts]
    have h1 : pts n (2 ^ n) = v := by
      dsimp only [pts, len]
      have h2p : (2 ^ n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h2p]; ring
    rw [hteles, h0, h1] at hsum_le
    exact hsum_le
  -- Dominated convergence as n → ∞
  set B : ℝ := R v / (2 * j t)
  have hB_nn : 0 ≤ B := div_nonneg (hR_pos v ⟨htv.le, le_rfl⟩).le
    (mul_pos (by norm_num) (hj_pos t ⟨le_rfl, htv.le⟩)).le
  have hmeas_n : ∀ n, AEStronglyMeasurable (hn n) (volume.restrict (Set.Ioo t v)) := fun n =>
    (Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
  have hdom_n : ∀ n, ∀ᵐ s ∂(volume.restrict (Set.Ioo t v)), ‖hn n s‖ ≤ B := by
    intro n
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → s ∈ Set.Ico (pts n k₁) (pts n (k₁ + 1)) →
        s ∉ Set.Ico (pts n k₂) (pts n (k₂ + 1)) := by
      intro k₁ k₂ hne h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : pts n (k₁ + 1) ≤ pts n k₂ := by
          dsimp only [pts]
          have : (k₁ + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          have hdiv : (k₁ + 1 : ℝ) / (2 ^ n : ℝ) ≤ (k₂ : ℝ) / (2 ^ n : ℝ) :=
            div_le_div_of_nonneg_right this (by positivity)
          push_cast; nlinarith
        linarith [h1.2, h2.1]
      · have : pts n (k₂ + 1) ≤ pts n k₁ := by
          dsimp only [pts]
          have : (k₂ + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          have hdiv : (k₂ + 1 : ℝ) / (2 ^ n : ℝ) ≤ (k₁ : ℝ) / (2 ^ n : ℝ) :=
            div_le_div_of_nonneg_right this (by positivity)
          push_cast; nlinarith
        linarith [h2.2, h1.1]
    have hnn_s : 0 ≤ hn n s := by
      dsimp only [hn]
      refine Finset.sum_nonneg fun k hk => ?_
      by_cases hm : s ∈ Set.Ico (pts n k) (pts n (k + 1))
      · rw [Set.indicator_of_mem hm]
        have hk_lt := Finset.mem_range.1 hk
        exact div_nonneg (hR_pos _ (hpts_mem n k hk_lt.le)).le
          (add_pos (hj_pos _ (hpts_mem n (k + 1) hk_lt)) (hj_pos _ (hpts_mem n k hk_lt.le))).le
      · rw [Set.indicator_of_notMem hm]
    rw [Real.norm_of_nonneg hnn_s]
    by_cases hex : ∃ k ∈ Finset.range (2 ^ n), s ∈ Set.Ico (pts n k) (pts n (k + 1))
    · obtain ⟨k, hk, hmem⟩ := hex
      have hsingle : hn n s = R (pts n k) / (j (pts n (k + 1)) + j (pts n k)) := by
        dsimp only [hn]
        rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem hmem _
        · intro k' _ hne; exact Set.indicator_of_notMem (hdisj k k' hne.symm hmem) _
        · intro h; exact absurd hk h
      rw [hsingle]
      have hk_lt := Finset.mem_range.1 hk
      have h1 := hpts_mem n k hk_lt.le
      have h2 := hpts_mem n (k + 1) hk_lt
      have hnum : R (pts n k) ≤ R v := hR_mono h1.2
      have hden : 2 * j t ≤ j (pts n (k + 1)) + j (pts n k) := by
        linarith [hj_mono t _ ⟨le_rfl, htv.le⟩ h1 h1.1, hj_mono t _ ⟨le_rfl, htv.le⟩ h2 h2.1]
      exact div_le_div₀ (hR_pos v ⟨htv.le, le_rfl⟩).le hnum (mul_pos (by norm_num) (hj_pos t ⟨le_rfl, htv.le⟩)) hden
    · push_neg at hex
      have h0 : hn n s = 0 := by
        dsimp only [hn]
        exact Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (hex k hk) _
      rw [h0]; exact hB_nn
  have hconv : ∀ᵐ s ∂(volume.restrict (Set.Ioo t v)),
      Tendsto (fun n => hn n s) atTop (𝓝 (1 / (2 * √(a s)))) := by
    have hae_cont : ∀ᵐ s ∂(volume.restrict (Set.Ioo t v)), ContinuousAt R s :=
      ae_restrict_of_ae (by
        filter_upwards [hR_mono.countable_not_continuousAt.ae_notMem volume] with s hs
        simpa using hs)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_cont] with s hs hRs
    have hs_cc : s ∈ Set.Icc t v := ⟨hs.1.le, hs.2.le⟩
    have hidx : ∀ n, ∃ k ∈ Finset.range (2 ^ n), s ∈ Set.Ico (pts n k) (pts n (k + 1)) := by
      intro n
      set u : ℝ := (s - t) / len * (2 ^ n : ℝ)
      have hu0 : 0 ≤ u := by
        dsimp only [u]; exact mul_nonneg (div_nonneg (sub_nonneg.2 hs.1.le) hlen.le) (by positivity)
      have hult : u < (2 ^ n : ℝ) := by
        dsimp only [u]
        have : (s - t) / len < 1 := (div_lt_one hlen).2 (by dsimp only [len]; linarith [hs.2])
        nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
      set k : ℕ := Nat.floor u
      have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu0
      have hk_gt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
      have hk_lt : k < 2 ^ n := by
        by_contra hge
        have : (2 ^ n : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.1 hge
        linarith
      refine ⟨k, Finset.mem_range.2 hk_lt, ?_, ?_⟩
      · dsimp only [pts]
        have : (k : ℝ) / (2 ^ n : ℝ) * len ≤ s - t := by
          have h2p : (0 : ℝ) < 2 ^ n := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ h2p]
          have : u * len = (s - t) * (2 ^ n : ℝ) := by
            dsimp only [u]; field_simp [hlen.ne']
          nlinarith
        linarith
      · dsimp only [pts]
        have : s - t < ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) * len := by
          have h2p : (0 : ℝ) < 2 ^ n := by positivity
          rw [div_mul_eq_mul_div, lt_div_iff₀ h2p]
          have : u * len = (s - t) * (2 ^ n : ℝ) := by
            dsimp only [u]; field_simp [hlen.ne']
          push_cast; nlinarith
        linarith
    choose kn hkn hmem_n using hidx
    have hval_n : ∀ n, hn n s = R (pts n (kn n)) / (j (pts n (kn n + 1)) + j (pts n (kn n))) := by
      intro n; dsimp only [hn]
      rw [Finset.sum_eq_single (kn n)]
      · exact Set.indicator_of_mem (hmem_n n) _
      · intro k' _ hne
        refine Set.indicator_of_notMem (fun h2 => ?_) _
        have h1 := hmem_n n
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : pts n (k' + 1) ≤ pts n (kn n) := by
            dsimp only [pts]
            have : (k' + 1 : ℝ) ≤ (kn n : ℝ) := by exact_mod_cast hlt
            push_cast; nlinarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ n)]
          linarith [h1.1, h2.2]
        · have : pts n (kn n + 1) ≤ pts n k' := by
            dsimp only [pts]
            have : (kn n + 1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hgt
            push_cast; nlinarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ n)]
          linarith [h2.1, h1.2]
      · intro h; exact absurd (hkn n) h
    have hstep_zero : Tendsto (fun n : ℕ => len / (2 ^ n : ℝ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (2 ^ n : ℝ)) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      exact tendsto_const_nhds.div_atTop hpow
    have hL_tend : Tendsto (fun n => pts n (kn n)) atTop (𝓝 s) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hstep_zero)
        tendsto_const_nhds
        (fun n => by linarith [(hmem_n n).2, hpts_diff n (kn n)])
        (fun n => (hmem_n n).1)
    have hR_tend : Tendsto (fun n => pts n (kn n + 1)) atTop (𝓝 s) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hstep_zero)
        (fun n => (hmem_n n).2.le)
        (fun n => by linarith [(hmem_n n).1, hpts_diff n (kn n)])
    have hRL : Tendsto (fun n => R (pts n (kn n))) atTop (𝓝 (R s)) :=
      hRs.tendsto.comp hL_tend
    have hjL : Tendsto (fun n => j (pts n (kn n))) atTop (𝓝 (j s)) :=
      (hj_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)).tendsto.comp hL_tend
    have hjR : Tendsto (fun n => j (pts n (kn n + 1))) atTop (𝓝 (j s)) :=
      (hj_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)).tendsto.comp hR_tend
    have hlim_eq : R s / (j s + j s) = 1 / (2 * √(a s)) := by
      have hRs_pos := hR_pos s hs_cc
      have has_pos := ha_pos s hs_cc
      have hjs_eq : j s = R s * √(a s) := by
        dsimp only [j, J]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRs_pos.le]
      rw [hjs_eq]
      field_simp [hRs_pos.ne', (Real.sqrt_pos.2 has_pos).ne']
      ring
    have hres : Tendsto (fun n => R (pts n (kn n)) / (j (pts n (kn n + 1)) + j (pts n (kn n))))
        atTop (𝓝 (R s / (j s + j s))) :=
      hRL.div (hjR.add hjL) (add_pos (hj_pos s hs_cc) (hj_pos s hs_cc)).ne'
    rw [hlim_eq] at hres
    simpa only [← hval_n] using hres
  have htend := tendsto_integral_of_dominated_convergence (fun _ => B) hmeas_n
    (integrableOn_const (hs := by simp [Real.volume_Ioo])) hdom_n hconv
  exact le_of_tendsto htend (Eventually.of_forall hstep_bound)

/-- Elementary Cauchy-Schwarz inequality `∫ f g ≤ √(∫ f²) * √(∫ g²)`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) ν) (hg2 : Integrable (fun x => g x ^ 2) ν)
    (hfg : Integrable (fun x => f x * g x) ν) :
    ∫ x, f x * g x ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  set A := ∫ x, f x ^ 2 ∂ν
  set B := ∫ x, g x ^ 2 ∂ν
  set C := ∫ x, f x * g x ∂ν
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have hdisc : C ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · have hae : ∀ᵐ x ∂ν, g x ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2).1 hB0
      have hC0 : C = 0 := integral_eq_zero_of_ae (hae.mono fun x hx => by
        have : g x = 0 := by nlinarith
        simp [this])
      rw [hC0, hB0]; norm_num
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hnn : 0 ≤ ∫ x, (f x - (C / B) * g x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
      have e : (fun x => (f x - (C / B) * g x) ^ 2) =
          fun x => (f x ^ 2 - (2 * (C / B)) * (f x * g x)) + (C / B) ^ 2 * g x ^ 2 := by
        ext x; ring
      have h1 : Integrable (fun x => f x ^ 2 - (2 * (C / B)) * (f x * g x)) ν :=
        hf2.sub (hfg.const_mul (2 * (C / B)))
      have h2 : Integrable (fun x => (C / B) ^ 2 * g x ^ 2) ν := hg2.const_mul ((C / B) ^ 2)
      rw [e, integral_add h1 h2, integral_sub hf2 (hfg.const_mul _),
          integral_const_mul, integral_const_mul] at hnn
      have hnn' : 0 ≤ A - 2 * (C / B) * C + (C / B) ^ 2 * B := hnn
      have hmul := mul_le_mul_of_nonneg_right hnn' hBpos.le
      have : (A - 2 * (C / B) * C + (C / B) ^ 2 * B) * B = A * B - C ^ 2 := by
        field_simp [hBpos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self C).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc)

set_option maxHeartbeats 800000 in
/-- Inner proof of `kin_one_main` under the WLOG symmetry assumption `pbar μ 0 ≤ 0`. -/
private theorem kin_one_main_of_pbar_zero_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {z : ℝ} (hz : 0 < z)
    (hopt : ∀ᵐ vx ∂μ, ∀ x' : ℝ,
      x' * (vx.1 - pbar μ x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ vx.2) - z * |vx.2|)
    (hC0 : pbar μ 0 ≤ 0) :
    z ^ 2 * stdTail z / (116 / 10) ≤ 1 / 2 - lVal μ := by
  set c : ℝ → ℝ := fun x => x * pbar μ x + z * |x|
  have hopt' : ∀ᵐ vx ∂μ, vx ∈ optSet c := hopt.mono fun vx h x' => by
    have := h x'; dsimp only [c]; linarith
  obtain ⟨Q, hQ_mono, hae_Q, hQ_opt⟩ := monotone_selector_of_optSet μ hV c hopt'
  have hQ_meas : Measurable Q := hQ_mono.measurable
  have hkp : bayesP μ = V77KyleU.kp Q := bayesP_eq_kp μ hV hQ_meas hae_Q
  have hpbar : pbar μ = V77KyleU.Pb (V77KyleU.kp Q) := pbar_eq_Pb μ hV hQ_meas hae_Q
  have hE := V77KyleU.kp_EG hQ_meas
  have hpc : Continuous (pbar μ) := by rw [hpbar]; exact V77KyleU.Pb_cont hE
  have hc_cont : Continuous c := (continuous_id.mul hpc).add (continuous_const.mul continuous_abs)
  have hP_deriv : ∀ x : ℝ, HasDerivAt (pbar μ) (V77KyleU.Pbd (V77KyleU.kp Q) x) x := by
    intro x; rw [hpbar]; exact V77KyleU.hasDerivAt_Pb hE x
  set P := pbar μ
  set Pd := V77KyleU.Pbd (V77KyleU.kp Q)
  -- Constant Q case: l = 0, 1/2 - l = 1/2 ≥ z² Φ̄(z) / 11.6
  by_cases hconst : ∃ q0 : ℝ, ∀ v : ℝ, Q v = q0
  · obtain ⟨q0, hq0⟩ := hconst
    have hp0 : ∀ y : ℝ, bayesP μ y = 0 := by
      intro y
      rw [hkp]; unfold V77KyleU.kp V77KyleU.Nm
      have hrew : (fun v : ℝ => v * V77KyleU.lw (Q v) y) =
          fun v => V77KyleU.lw q0 y * v := by ext v; rw [hq0 v]; ring
      rw [hrew, integral_const_mul, V77KyleU.integral_id_gam, mul_zero, zero_div]
    have hl0 : lVal μ = 0 := by unfold lVal; simp [hp0]
    rw [hl0, sub_zero]
    have hbound : z ^ 2 * stdTail z ≤ 1 := by
      have hm := mul_stdTail_le_stdPhi z
      have h1 : z * stdPhi z ≤ 1 := by
        unfold stdPhi
        have hexp : z * Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
          have := Real.add_one_le_exp (z ^ 2 / 2)
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          nlinarith [sq_nonneg (z - 1)]
        have hpi : 1 ≤ √(2 * Real.pi) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        calc z * ((√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
            = (√(2 * Real.pi))⁻¹ * (z * Real.exp (-(z ^ 2 / 2))) := by ring
          _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hpi) hexp (by positivity) (by norm_num)
          _ = 1 := one_mul 1
      nlinarith
    linarith
  · -- Nonconstant Q: Pd > 0 everywhere
    have hnonconst : ∃ a b : ℝ, Q a ≠ Q b := by
      push Not at hconst
      obtain ⟨b, hb⟩ := hconst (Q 0)
      exact ⟨0, b, hb.symm⟩
    have hkm : StrictMono (V77KyleU.kp Q) := V77KyleU.kp_strictMono hQ_mono hnonconst
    have hPd_pos : ∀ x : ℝ, 0 < Pd x := V77KyleU.Pbd_pos hE hkm
    have hP_mono : StrictMono P := strictMono_of_deriv_pos fun x => by
      rw [(hP_deriv x).deriv]; exact hPd_pos x
    -- Right-continuous version R of Q: maximizes globally on ALL of ℝ
    set R := Function.rightLim Q
    have hR_mono : Monotone R := hQ_mono.rightLim
    have hRQ_ae : Q =ᵐ[volume] R := by
      filter_upwards [hQ_mono.countable_not_continuousAt.ae_notMem volume] with v hv
      have hc : ContinuousAt Q v := by simpa using hv
      exact ((hQ_mono.continuousWithinAt_Ioi_iff_rightLim_eq).1 hc.continuousWithinAt).symm
    have hR_opt : ∀ v x' : ℝ, x' * (v - P x') - z * |x'| ≤ R v * (v - P (R v)) - z * |R v| := by
      intro v x'
      have hfreq : ∃ᶠ w in 𝓝[>] v, x' * w - c x' ≤ Q w * w - c (Q w) := by
        rw [(nhdsGT_basis v).frequently_iff]
        intro b hb
        have hdense_c : (Set.Ioo v b ∩ {w | ContinuousAt Q w}).Nonempty := by
          have hae_c : ∀ᵐ w : ℝ, ContinuousAt Q w := by
            filter_upwards [hQ_mono.countable_not_continuousAt.ae_notMem volume] with w hw
            simpa using hw
          exact (Measure.dense_of_ae hae_c).inter_open_nonempty (Set.Ioo v b) isOpen_Ioo
            (nonempty_Ioo.2 hb)
        obtain ⟨w, hw1, hw2⟩ := hdense_c
        exact ⟨w, hw1, hQ_opt hc_cont w hw2 x'⟩
      have hid : Tendsto (fun w : ℝ => w) (𝓝[>] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
      have t1 : Tendsto (fun w => x' * w - c x') (𝓝[>] v) (𝓝 (x' * v - c x')) :=
        (tendsto_const_nhds.mul hid).sub tendsto_const_nhds
      have t2 : Tendsto (fun w => Q w * w - c (Q w)) (𝓝[>] v) (𝓝 (R v * v - c (R v))) :=
        ((hQ_mono.tendsto_rightLim v).mul hid).sub
          ((hc_cont.tendsto (R v)).comp (hQ_mono.tendsto_rightLim v))
      have := le_of_tendsto_of_tendsto_of_frequently t1 t2 hfreq
      dsimp only [c] at this; linarith
    -- FOC for R everywhere on ℝ
    have hfoc : ∀ v : ℝ,
        (0 < R v → v - P (R v) = z + R v * Pd (R v)) ∧
        (R v = 0 → |v - P 0| ≤ z) ∧
        (R v < 0 → v - P (R v) = -z + R v * Pd (R v)) := by
      intro v
      have hmax := hR_opt v
      refine ⟨fun hpos => ?_, fun hzero => ?_, fun hneg => ?_⟩
      · have hloc : IsLocalMax (fun x' => x' * (v - P x') - z * |x'|) (R v) :=
          Eventually.of_forall hmax
        have ha : HasDerivAt (fun x' : ℝ => |x'|) 1 (R v) :=
          (hasDerivAt_id (R v)).congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds hpos] with x' hx'; exact abs_of_pos hx')
        have hd : HasDerivAt (fun x' => x' * (v - P x') - z * |x'|)
            (v - P (R v) - R v * Pd (R v) - z) (R v) := by
          have h1 := ((hasDerivAt_id (R v)).mul ((hasDerivAt_const _ v).sub (hP_deriv (R v)))).sub
            (ha.const_mul z)
          refine h1.congr_deriv ?_; simp only [Pi.sub_apply, id]; ring
        have := hloc.hasDerivAt_eq_zero hd
        linarith
      · rw [abs_le]
        constructor
        · have hle' : ∀ t : ℝ, 0 < t → -(v - P (-t)) - z ≤ 0 := by
            intro t ht
            have := hmax (-t)
            rw [hzero, abs_of_neg (by linarith : -t < 0)] at this
            simp only [zero_mul, abs_zero, mul_zero, sub_zero, neg_neg] at this
            have : t * (-(v - P (-t)) - z) ≤ 0 := by linarith
            exact nonpos_of_mul_nonpos_right this ht
          have htend : Tendsto (fun t : ℝ => -(v - P (-t)) - z) (𝓝[>] 0) (𝓝 (-(v - P 0) - z)) := by
            have h1 : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) :=
              by simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
                nhdsWithin_le_nhds).neg
            exact ((tendsto_const_nhds.sub ((hpc.tendsto 0).comp h1)).neg).sub tendsto_const_nhds
          have hres := le_of_tendsto htend (eventually_nhdsWithin_of_forall hle')
          linarith
        · have hle' : ∀ t : ℝ, 0 < t → v - P t - z ≤ 0 := by
            intro t ht
            have := hmax t
            rw [hzero, abs_of_pos ht] at this
            simp only [zero_mul, abs_zero, mul_zero, sub_zero] at this
            have : t * (v - P t - z) ≤ 0 := by linarith
            exact nonpos_of_mul_nonpos_right this ht
          have htend : Tendsto (fun t : ℝ => v - P t - z) (𝓝[>] 0) (𝓝 (v - P 0 - z)) :=
            (tendsto_const_nhds.sub ((hpc.tendsto 0).comp (tendsto_id.mono_left nhdsWithin_le_nhds))).sub
              tendsto_const_nhds
          have hres := le_of_tendsto htend (eventually_nhdsWithin_of_forall hle')
          linarith
      · have hloc : IsLocalMax (fun x' => x' * (v - P x') - z * |x'|) (R v) :=
          Eventually.of_forall hmax
        have ha : HasDerivAt (fun x' : ℝ => |x'|) (-1) (R v) :=
          (hasDerivAt_id (R v)).neg.congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds hneg] with x' hx'; exact abs_of_neg hx')
        have hd : HasDerivAt (fun x' => x' * (v - P x') - z * |x'|)
            (v - P (R v) - R v * Pd (R v) + z) (R v) := by
          have h1 := ((hasDerivAt_id (R v)).mul ((hasDerivAt_const _ v).sub (hP_deriv (R v)))).sub
            (ha.const_mul z)
          refine h1.congr_deriv ?_; simp only [Pi.sub_apply, id]; ring
        have := hloc.hasDerivAt_eq_zero hd
        linarith
    -- Set τ = max (P 0 + z) 0 ∈ [0, z]
    set τ : ℝ := max (P 0 + z) 0
    have hτ0 : 0 ≤ τ := le_max_right _ _
    have hτz : τ ≤ z := max_le (by linarith) hz.le
    have hR_pos : ∀ v : ℝ, τ < v → 0 < R v := by
      intro v hv
      have hvp : P 0 + z < v := lt_of_le_of_lt (le_max_left _ _) hv
      by_contra hnp
      rcases lt_or_eq_of_le (not_lt.1 hnp) with hneg | hzero
      · have hf := (hfoc v).2.2 hneg
        have hPlt : P (R v) < P 0 := hP_mono hneg
        have hprod : R v * Pd (R v) < 0 := mul_neg_of_neg_of_pos hneg (hPd_pos (R v))
        linarith
      · have hf := (hfoc v).2.1 hzero
        rw [abs_le] at hf
        linarith
    -- Step 2: u(v) ≥ z + (1/2) ∫_{τ}^{v} √(a(v)/a(s)) ds for all v > τ
    set u : ℝ → ℝ := fun v => v - P (R v)
    set a : ℝ → ℝ := fun v => Pd (R v)
    have ha_pos : ∀ v : ℝ, 0 < a v := fun v => hPd_pos (R v)
    have hsub_J : ∀ s₁ s₂ : ℝ, τ < s₁ → τ < s₂ →
        R s₁ * (s₂ - s₁) ≤ R s₂ ^ 2 * a s₂ - R s₁ ^ 2 * a s₁ := by
      intro s₁ s₂ h1 h2
      have hf1 := (hfoc s₁).1 (hR_pos s₁ h1)
      have hf2 := (hfoc s₂).1 (hR_pos s₂ h2)
      have hJ1 : R s₁ * (s₁ - P (R s₁)) - z * |R s₁| = R s₁ ^ 2 * a s₁ := by
        rw [abs_of_pos (hR_pos s₁ h1), hf1]; dsimp only [a]; ring
      have hJ2 : R s₂ * (s₂ - P (R s₂)) - z * |R s₂| = R s₂ ^ 2 * a s₂ := by
        rw [abs_of_pos (hR_pos s₂ h2), hf2]; dsimp only [a]; ring
      have hopt2 := hR_opt s₂ (R s₁)
      linarith
    have hu_lower : ∀ v : ℝ, τ < v →
        z + (1 / 2 : ℝ) * ∫ s in Set.Ioo τ v, √(a v / a s) ≤ u v := by
      intro v hv
      have hRv_pos : 0 < R v := hR_pos v hv
      have hfv := (hfoc v).1 hRv_pos
      have hu_eq : u v = z + √(R v ^ 2 * a v) * √(a v) := by
        dsimp only [u, a]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRv_pos.le]
        have : √(Pd (R v)) * √(Pd (R v)) = Pd (R v) := by
          rw [← sq, Real.sq_sqrt (hPd_pos (R v)).le]
        nlinarith
      -- For every t ∈ (τ, v), ∫_{Ioo t v} 1/(2 √(a s)) ≤ √(R v² a v)
      have ht_bound : ∀ t : ℝ, τ < t → t < v →
          ∫ s in Set.Ioo t v, (1 / (2 * √(a s))) ≤ √(R v ^ 2 * a v) := by
        intro t ht htv
        have hstep := sqrt_value_integral_le htv hR_mono
          (fun s hs => hR_pos s (lt_of_lt_of_le ht hs.1))
          (fun s _ => ha_pos s)
          (fun s₁ s₂ h1 h2 => hsub_J s₁ s₂ (lt_of_lt_of_le ht h1.1) (lt_of_lt_of_le ht h2.1))
        linarith [Real.sqrt_nonneg (R t ^ 2 * a t)]
      -- Pass to the limit t ↓ τ using monotone convergence (or indicator domination)
      have hj_lower : ∫ s in Set.Ioo τ v, (1 / (2 * √(a s))) ≤ √(R v ^ 2 * a v) := by
        let tn : ℕ → ℝ := fun n => τ + (v - τ) / ((n : ℝ) + 2)
        have htn_gt : ∀ n, τ < tn n := fun n => by
          dsimp only [tn]
          have : 0 < (v - τ) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hv) (by positivity)
          linarith
        have htn_lt : ∀ n, tn n < v := fun n => by
          dsimp only [tn]
          have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (v - τ) / ((n : ℝ) + 2) < v - τ := by
            rw [div_lt_iff₀ hden]
            have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            nlinarith [sub_pos.2 hv]
          linarith
        have hmono_int : ∀ n, ∫ s in Set.Ioo (tn n) v, (1 / (2 * √(a s))) ≤ √(R v ^ 2 * a v) :=
          fun n => ht_bound (tn n) (htn_gt n) (htn_lt n)
        -- Use lintegral + MonotoneConvergence (works even without knowing integrability first!)
        have hmeas_f : Measurable fun s => 1 / (2 * √(a s)) := by
          have ha_m : Measurable a := (V77KyleU.Pbd_cont hE).measurable.comp hR_mono.measurable
          fun_prop
        have hlin_bound : ∀ n,
            ∫⁻ s in Set.Ioo (tn n) v, ENNReal.ofReal (1 / (2 * √(a s))) ≤
              ENNReal.ofReal (√(R v ^ 2 * a v)) := by
          intro n
          by_cases hint : IntegrableOn (fun s => 1 / (2 * √(a s))) (Set.Ioo (tn n) v)
          · rw [← ofReal_integral_eq_lintegral_ofReal hint
              (Eventually.of_forall fun s => by positivity)]
            exact ENNReal.ofReal_le_ofReal (hmono_int n)
          · -- Since a(s) is bounded below on [tn n, v] by a positive constant (Pbd is continuous
            -- and positive on the compact image [R(tn n), R(v)]), 1/(2√a(s)) is bounded and integrable!
            exfalso
            apply hint
            obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_Icc (a := R (tn n)) (b := R v)).exists_isMinOn
              (nonempty_Icc.2 (hR_mono (htn_lt n).le)) (V77KyleU.Pbd_cont hE).continuousOn
            have hmin_pos : 0 < Pd x₀ := hPd_pos x₀
            refine (integrableOn_const (C := 1 / (2 * √(Pd x₀)))
              (hs := by simp [Real.volume_Ioo])).mono' hmeas_f.aestronglyMeasurable ?_
            refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
            rw [Real.norm_of_nonneg (by positivity)]
            have ha_ge : Pd x₀ ≤ a s := hx₀_min ⟨hR_mono hs.1.le, hR_mono hs.2.le⟩
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_ge) (by norm_num))
        have htn_anti : Antitone tn := fun m n hmn => by
          dsimp only [tn]
          have : (v - τ) / ((n : ℝ) + 2) ≤ (v - τ) / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_left (sub_pos.2 hv).le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hmn 2)
          linarith
        have htn_tend : Tendsto tn atTop (𝓝 τ) := by
          dsimp only [tn]
          have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
          have h1 : Tendsto (fun n : ℕ => (v - τ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hadd
          simpa using tendsto_const_nhds.add h1
        have hfn_mono : Monotone fun n s =>
            (Set.Ioo (tn n) v).indicator (fun s => ENNReal.ofReal (1 / (2 * √(a s)))) s := by
          intro m n hmn s
          change (Set.Ioo (tn m) v).indicator _ s ≤ (Set.Ioo (tn n) v).indicator _ s
          by_cases hm : s ∈ Set.Ioo (tn m) v
          · have hn : s ∈ Set.Ioo (tn n) v := ⟨lt_of_le_of_lt (htn_anti hmn) hm.1, hm.2⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
          · rw [Set.indicator_of_notMem hm]; exact zero_le
        have hsup : ∀ s, (⨆ n, (Set.Ioo (tn n) v).indicator (fun s => ENNReal.ofReal (1 / (2 * √(a s)))) s) =
            (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal (1 / (2 * √(a s)))) s := by
          intro s
          by_cases hs : s ∈ Set.Ioo τ v
          · rw [Set.indicator_of_mem hs]
            have hev : ∀ᶠ n in atTop, tn n < s := htn_tend.eventually (gt_mem_nhds hs.1)
            obtain ⟨N, hN⟩ := hev.exists
            refine le_antisymm ?_ ?_
            · refine iSup_le fun n => ?_
              by_cases hn : s ∈ Set.Ioo (tn n) v
              · rw [Set.indicator_of_mem hn]
              · rw [Set.indicator_of_notMem hn]; exact zero_le
            · refine le_trans ?_ (le_iSup (fun n => (Set.Ioo (tn n) v).indicator
                (fun s => ENNReal.ofReal (1 / (2 * √(a s)))) s) N)
              have hmN : s ∈ Set.Ioo (tn N) v := ⟨hN, hs.2⟩
              rw [Set.indicator_of_mem hmN]
          · rw [Set.indicator_of_notMem hs]
            exact ENNReal.iSup_eq_zero.2 fun n => Set.indicator_of_notMem
              (fun h => hs ⟨lt_trans (htn_gt n) h.1, h.2⟩) _
        have hlint : ∫⁻ s in Set.Ioo τ v, ENNReal.ofReal (1 / (2 * √(a s))) ≤
            ENNReal.ofReal (√(R v ^ 2 * a v)) := by
          rw [← lintegral_indicator measurableSet_Ioo]
          have : (fun s => (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal (1 / (2 * √(a s)))) s) =
              fun s => ⨆ n, (Set.Ioo (tn n) v).indicator (fun s => ENNReal.ofReal (1 / (2 * √(a s)))) s :=
            funext fun s => (hsup s).symm
          rw [this, lintegral_iSup
            (fun n => hmeas_f.ennreal_ofReal.indicator measurableSet_Ioo) hfn_mono]
          refine iSup_le fun n => ?_
          rw [lintegral_indicator measurableSet_Ioo]
          exact hlin_bound n
        have hint_all : IntegrableOn (fun s => 1 / (2 * √(a s))) (Set.Ioo τ v) := by
          refine ⟨hmeas_f.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => by positivity)]
          exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
        have hreal := (ENNReal.toReal_le_toReal (by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_all (Eventually.of_forall fun s => by positivity)]
          exact ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).2 hlint
        rw [← ofReal_integral_eq_lintegral_ofReal hint_all (Eventually.of_forall fun s => by positivity),
            ENNReal.toReal_ofReal (integral_nonneg fun s => by positivity),
            ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
        exact hreal
      -- Multiply by √(a v) and substitute into u v
      have hmul := mul_le_mul_of_nonneg_right hj_lower (Real.sqrt_nonneg (a v))
      rw [← integral_mul_const] at hmul
      have hrew : (fun s => 1 / (2 * √(a s)) * √(a v)) =
          fun s => (1 / 2 : ℝ) * √(a v / a s) := by
        ext s; rw [Real.sqrt_div (ha_pos v).le]; ring
      rw [hrew, integral_const_mul] at hmul
      linarith
    -- Step 3: closeness from `kin_one`
    set η : ℝ → ℝ := fun v => u v - v / 2
    set α : ℝ → ℝ := fun v => a v - 1 / 2
    set εsq : ℝ := 1 / 2 - lVal μ
    have hm_a : Measurable a := (V77KyleU.Pbd_cont hE).measurable.comp hR_mono.measurable
    have hm_α : Measurable α := hm_a.sub measurable_const
    have hm_η : Measurable η := (measurable_id.sub (hpc.measurable.comp hR_mono.measurable)).sub
      (measurable_id.div_const 2)
    have hεsq_nn : 0 ≤ εsq := by
      rw [show εsq = 1 / 2 - lVal μ from rfl, kin_one μ hV]
      exact integral_nonneg fun ω => sq_nonneg _
    have hL2_and_int : Integrable (fun v : ℝ => η v ^ 2 + α v ^ 2) gam ∧
        ∫ v : ℝ, (η v ^ 2 + α v ^ 2) ∂gam ≤ εsq := by
      have hkin := kin_one μ hV
      have hQ_eq_R_mu : ∀ᵐ vx ∂μ, vx.2 = R vx.1 := by
        have hR_mu : ∀ᵐ vx ∂μ, Q vx.1 = R vx.1 :=
          (ae_map_iff (μ := μ) (f := Prod.fst) measurable_fst.aemeasurable
            (measurableSet_eq_fun hQ_meas hR_mono.measurable)).1
            (by rw [hV]; exact V77KyleU.ae_gam_iff.2 hRQ_ae)
        filter_upwards [hae_Q, hR_mu] with vx h1 h2
        rw [h1, h2]
      have hkp_R : bayesP μ = V77KyleU.kp R := bayesP_eq_kp μ hV hR_mono.measurable hQ_eq_R_mu
      have hER : V77KyleU.EG (V77KyleU.kp R) := V77KyleU.kp_EG hR_mono.measurable
      have hPb_R : V77KyleU.Pb (V77KyleU.kp R) = P := by
        rw [hpbar, V77KyleU.kp_congr hRQ_ae]
      have hPbd_R : V77KyleU.Pbd (V77KyleU.kp R) = Pd := by
        have : ∀ x, HasDerivAt (V77KyleU.Pb (V77KyleU.kp R)) (V77KyleU.Pbd (V77KyleU.kp R) x) x :=
          V77KyleU.hasDerivAt_Pb hER
        ext x
        rw [← (this x).deriv, hPb_R, (hP_deriv x).deriv]
      have hpt : ∀ v : ℝ, η v ^ 2 + α v ^ 2 ≤
          ∫ u0 : ℝ, (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)) ^ 2 ∂gam := by
        intro v
        set g : ℝ → ℝ := fun u0 => bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)
        have hg_mem : MemLp g 2 gam := by
          have h1 : MemLp (fun u0 => bayesP μ (R v + u0)) 2 gam := by
            rw [hkp_R]
            have hsq : Integrable (fun u0 => V77KyleU.kp R (R v + u0) ^ 2) gam := by
              simpa [pow_two] using ((hER.shift (R v)).mul (hER.shift (R v))).integrable
            exact (memLp_two_iff_integrable_sq
              ((V77KyleU.kp_meas hR_mono.measurable).comp (measurable_const.add measurable_id)).aestronglyMeasurable).2 hsq
          have h2 : MemLp (fun u0 : ℝ => (1 / 2 : ℝ) * (v + u0)) 2 gam :=
            ((memLp_const v).add (memLp_id_gaussianReal 2)).const_mul (1 / 2)
          exact h1.sub h2
        have hproj := gam_proj_bound hg_mem
        have hm_eq : ∫ u0, g u0 ∂gam = -η v := by
          dsimp only [g, η, u]
          have h1 : Integrable (fun u0 => bayesP μ (R v + u0)) gam := by
            rw [hkp_R]; exact (hER.shift (R v)).integrable
          have h2 : Integrable (fun u0 : ℝ => (1 / 2 : ℝ) * (v + u0)) gam :=
            ((integrable_const v).add (V77KyleU.EG.id.integrable)).const_mul (1 / 2)
          rw [integral_sub h1 h2, integral_const_mul,
              integral_add (integrable_const v) V77KyleU.EG.id.integrable,
              V77KyleU.integral_id_gam, integral_const, probReal_univ, one_smul]
          have hpb_v : ∫ u0, bayesP μ (R v + u0) ∂gam = P (R v) := by
            rw [hkp_R]; exact congrFun hPb_R (R v)
          rw [hpb_v]; ring
        have hb_eq : ∫ u0, u0 * g u0 ∂gam = α v := by
          dsimp only [g, α, a]
          have h1 : Integrable (fun u0 => u0 * bayesP μ (R v + u0)) gam := by
            rw [hkp_R]
            have hsq : Integrable (fun u0 => V77KyleU.kp R (R v + u0) ^ 2) gam := by
              simpa [pow_two] using ((hER.shift (R v)).mul (hER.shift (R v))).integrable
            have hu_mem : MemLp (fun u0 : ℝ => u0) 2 gam := memLp_id_gaussianReal 2
            have hf_mem : MemLp (fun u0 : ℝ => V77KyleU.kp R (R v + u0)) 2 gam :=
              (memLp_two_iff_integrable_sq
                ((V77KyleU.kp_meas hR_mono.measurable).comp (measurable_const.add measurable_id)).aestronglyMeasurable).2 hsq
            exact hu_mem.integrable_mul hf_mem
          have h2 : Integrable (fun u0 : ℝ => u0 * ((1 / 2 : ℝ) * (v + u0))) gam := by
            have e : (fun u0 : ℝ => u0 * ((1 / 2 : ℝ) * (v + u0))) =
                fun u0 => (v / 2) * u0 + (1 / 2) * u0 ^ 2 := by ext u0; ring
            rw [e]
            exact (V77KyleU.EG.id.integrable.const_mul _).add
              ((memLp_id_gaussianReal 2).integrable_sq.const_mul _)
          have e_sub : (fun u0 : ℝ => u0 * (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0))) =
              fun u0 => u0 * bayesP μ (R v + u0) - u0 * ((1 / 2 : ℝ) * (v + u0)) := by ext u0; ring
          rw [e_sub, integral_sub h1 h2]
          have h2_val : ∫ u0 : ℝ, u0 * ((1 / 2 : ℝ) * (v + u0)) ∂gam = 1 / 2 := by
            have e : (fun u0 : ℝ => u0 * ((1 / 2 : ℝ) * (v + u0))) =
                fun u0 => (v / 2) * u0 + (1 / 2) * u0 ^ 2 := by ext u0; ring
            have i1 : Integrable (fun u0 : ℝ => (v / 2) * u0) gam :=
              V77KyleU.EG.id.integrable.const_mul (v / 2)
            have i2 : Integrable (fun u0 : ℝ => (1 / 2 : ℝ) * u0 ^ 2) gam :=
              (memLp_id_gaussianReal 2).integrable_sq.const_mul (1 / 2)
            rw [e, integral_add i1 i2, integral_const_mul, integral_const_mul,
                V77KyleU.integral_id_gam]
            have hu2 : ∫ u0 : ℝ, u0 ^ 2 ∂gam = 1 := by
              have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
              rw [variance_eq_integral (by fun_prop)] at h; simpa using h
            rw [hu2]; ring
          have h1_val : ∫ u0 : ℝ, u0 * bayesP μ (R v + u0) ∂gam = Pd (R v) := by
            rw [hkp_R, ← hPbd_R]
            exact integral_mul_eq_Pbd (V77KyleU.kp R) (R v)
          rw [h1_val, h2_val]
        rw [hm_eq, hb_eq] at hproj
        nlinarith [sq_nonneg (η v)]
      -- Rewrite εsq as ∫ v ∂gam, ∫ u0 ∂gam, (bayesP μ (R v + u0) - (1/2)*(v + u0))^2
      have hsq_int_joint : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
          (bayesP μ (ω.1.2 + ω.2) - (1 / 2 : ℝ) * (ω.1.1 + ω.2)) ^ 2) (jointLaw μ) := by
        have hbp : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
        have hbp2 : Integrable (fun ω : (ℝ × ℝ) × ℝ => bayesP μ (ω.1.2 + ω.2) ^ 2) (jointLaw μ) :=
          bayesP_sq_int μ hV
        have hV2 : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) (jointLaw μ) := by
          have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
          change Integrable (fun v : ℝ => v ^ 2) gam at h
          rw [← hV] at h
          exact ((integrable_map_measure (by fun_prop) (by fun_prop)).1 h).comp_fst gam
        have hU2 : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) (jointLaw μ) :=
          ((memLp_id_gaussianReal 2).integrable_sq).comp_snd μ
        refine ((hbp2.add (hV2.add hU2)).const_mul 3).mono' (by fun_prop)
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        show (bayesP μ (ω.1.2 + ω.2) - (1 / 2 : ℝ) * (ω.1.1 + ω.2)) ^ 2 ≤
          3 * (bayesP μ (ω.1.2 + ω.2) ^ 2 + (ω.1.1 ^ 2 + ω.2 ^ 2))
        nlinarith [sq_nonneg (bayesP μ (ω.1.2 + ω.2) + (1 / 2 : ℝ) * ω.1.1),
                   sq_nonneg (bayesP μ (ω.1.2 + ω.2) + (1 / 2 : ℝ) * ω.2),
                   sq_nonneg (ω.1.1 - ω.2)]
      have hkin_eq : εsq = ∫ v : ℝ,
          ∫ u0 : ℝ, (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)) ^ 2 ∂gam ∂gam := by
        change 1 / 2 - lVal μ = _
        rw [hkin]
        rw [integral_prod _ hsq_int_joint]
        have hae_sub : ∀ᵐ vx ∂μ,
            ∫ u0 : ℝ, (bayesP μ (vx.2 + u0) - (1 / 2 : ℝ) * (vx.1 + u0)) ^ 2 ∂gam =
            ∫ u0 : ℝ, (bayesP μ (R vx.1 + u0) - (1 / 2 : ℝ) * (vx.1 + u0)) ^ 2 ∂gam :=
          hQ_eq_R_mu.mono fun vx h => by simp [h]
        rw [integral_congr_ae hae_sub]
        have hmap := integral_map (μ := μ) (φ := Prod.fst)
          (f := fun v : ℝ => ∫ u0 : ℝ, (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)) ^ 2 ∂gam)
          measurable_fst.aemeasurable
          (by
            have hbp := (bayesP_cont μ hV).measurable
            have hR_m := hR_mono.measurable
            exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
              (bayesP μ (R p.1 + p.2) - (1 / 2 : ℝ) * (p.1 + p.2)) ^ 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
        rw [hV] at hmap
        exact hmap.symm
      rw [hkin_eq]
      have hint_rhs : Integrable (fun v : ℝ =>
          ∫ u0 : ℝ, (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)) ^ 2 ∂gam) gam := by
        have hi := hsq_int_joint.integral_prod_left
        have hae_sub : (fun vx : ℝ × ℝ =>
            ∫ u0 : ℝ, (bayesP μ (vx.2 + u0) - (1 / 2 : ℝ) * (vx.1 + u0)) ^ 2 ∂gam) =ᵐ[μ]
            fun vx => ∫ u0 : ℝ, (bayesP μ (R vx.1 + u0) - (1 / 2 : ℝ) * (vx.1 + u0)) ^ 2 ∂gam :=
          hQ_eq_R_mu.mono fun vx h => by simp [h]
        have hi' := hi.congr hae_sub
        have hbp := (bayesP_cont μ hV).measurable
        have hR_m := hR_mono.measurable
        have hsm : AEStronglyMeasurable
            (fun v : ℝ => ∫ u0 : ℝ, (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)) ^ 2 ∂gam)
            gam :=
          ((by fun_prop : Measurable fun p : ℝ × ℝ =>
            (bayesP μ (R p.1 + p.2) - (1 / 2 : ℝ) * (p.1 + p.2)) ^ 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        have hres := (integrable_map_measure (μ := μ) (f := Prod.fst)
          (g := fun v : ℝ => ∫ u0 : ℝ, (bayesP μ (R v + u0) - (1 / 2 : ℝ) * (v + u0)) ^ 2 ∂gam)
          (by rwa [hV]) measurable_fst.aemeasurable).2 hi'
        rwa [hV] at hres
      have hint_lhs : Integrable (fun v : ℝ => η v ^ 2 + α v ^ 2) gam := by
        refine hint_rhs.mono' ((hm_η.pow_const 2).add (hm_α.pow_const 2)).aestronglyMeasurable
          (Eventually.of_forall fun v => ?_)
        rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hpt v
      exact ⟨hint_lhs, integral_mono hint_lhs hint_rhs hpt⟩
    have hL2_int := hL2_and_int.1
    have hL2 := hL2_and_int.2
    -- Step 3 (continued) + Step 4: pointwise lower bound & Cauchy-Schwarz on (τ, ∞)
    have hpt_ineq : ∀ v : ℝ, τ < v →
        z / 2 ≤ η v + (v - τ) * |α v| + (1 / 2 : ℝ) * ∫ s in Set.Ioo τ v, |α s| := by
      intro v hv
      have hlo := hu_lower v hv
      have hα_int_tv : IntegrableOn (fun s => |α s|) (Set.Ioo τ v) := by
        obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_Icc (a := R τ) (b := R v)).exists_isMaxOn
          (nonempty_Icc.2 (hR_mono hv.le))
          ((V77KyleU.Pbd_cont hE).sub (continuous_const (y := (1 / 2 : ℝ)))).abs.continuousOn
        refine (integrableOn_const (C := |Pd x₀ - 1 / 2|) (hs := by simp)).mono'
          hm_α.abs.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hx₀_max ⟨hR_mono hs.1.le, hR_mono hs.2.le⟩
      have hsub_int : IntegrableOn (fun s => 1 - 2 * |α v| - |α s|) (Set.Ioo τ v) :=
        (integrableOn_const (C := 1 - 2 * |α v|) (hs := by simp)).sub hα_int_tv
      have hsqrt_int : IntegrableOn (fun s => √(a v / a s)) (Set.Ioo τ v) := by
        obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_Icc (a := R τ) (b := R v)).exists_isMinOn
          (nonempty_Icc.2 (hR_mono hv.le)) (V77KyleU.Pbd_cont hE).continuousOn
        have hmin_pos : 0 < Pd x₀ := hPd_pos x₀
        refine (integrableOn_const (C := √(a v / Pd x₀)) (hs := by simp)).mono'
          (Real.continuous_sqrt.measurable.comp (measurable_const.div hm_a)).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (ha_pos v).le hmin_pos
          (hx₀_min ⟨hR_mono hs.1.le, hR_mono hs.2.le⟩))
      have hint_ge := setIntegral_mono_on hsub_int hsqrt_int measurableSet_Ioo
        fun s _ => sqrt_div_ge (ha_pos v).le (ha_pos s)
      have heval_sub : ∫ s in Set.Ioo τ v, (1 - 2 * |α v| - |α s|) =
          (v - τ) * (1 - 2 * |α v|) - ∫ s in Set.Ioo τ v, |α s| := by
        rw [integral_sub (integrableOn_const (C := 1 - 2 * |α v|) (hs := by simp)) hα_int_tv,
            setIntegral_const, Real.volume_real_Ioo_of_le hv.le, smul_eq_mul]
      rw [heval_sub] at hint_ge
      dsimp only [η]
      linarith
    -- Integrate against stdPhi on (τ, ∞) and apply Cauchy-Schwarz
    have hη_sq_int : Integrable (fun v => η v ^ 2) gam :=
      hL2_int.mono' (hm_η.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (α v)])
    have hα_sq_int : Integrable (fun v => α v ^ 2) gam :=
      hL2_int.mono' (hm_α.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (η v)])
    have hη_int_Ioi : IntegrableOn (fun v => η v) (Set.Ioi τ) gam :=
      (((memLp_two_iff_integrable_sq hm_η.aestronglyMeasurable).2 hη_sq_int).integrable one_le_two).integrableOn
    have hη_vol : IntegrableOn (fun v => stdPhi v * η v) (Set.Ioi τ) volume := by
      have h := hη_int_Ioi
      rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          IntegrableOn, restrict_withDensity measurableSet_Ioi,
          integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
            (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
      have e : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • η v) = fun v => stdPhi v * η v :=
        funext fun v => by rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul]
      rwa [e] at h
    have hK_const : (1 + (3 / 2 : ℝ) + Real.pi / 8) * stdTail τ =
        ((5 : ℝ) / 2 + Real.pi / 8) * stdTail τ := by ring
    have hsq_bound : (z / 2 * stdTail τ) ^ 2 ≤
        εsq * (((5 : ℝ) / 2 + Real.pi / 8) * stdTail τ) := by
      have hterm1 : ∫ v in Set.Ioi τ, stdPhi v * η v ≤
          √(∫ v in Set.Ioi τ, stdPhi v) * √(∫ v in Set.Ioi τ, stdPhi v * η v ^ 2) := by
        have hf2 : IntegrableOn (fun v => (√(stdPhi v)) ^ 2) (Set.Ioi τ) volume := by
          have : (fun v => (√(stdPhi v)) ^ 2) = stdPhi := funext fun v => Real.sq_sqrt (stdPhi_pos v).le
          rw [this]; exact stdPhi_integrable.integrableOn
        have hg2 : IntegrableOn (fun v => (√(stdPhi v) * η v) ^ 2) (Set.Ioi τ) volume := by
          have h := hη_sq_int.integrableOn (s := Set.Ioi τ)
          rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
              IntegrableOn, restrict_withDensity measurableSet_Ioi,
              integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
                (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
          have e : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • η v ^ 2) =
              fun v => (√(stdPhi v) * η v) ^ 2 := funext fun v => by
            rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul, mul_pow,
                Real.sq_sqrt (stdPhi_pos v).le]
          rwa [e] at h
        have hfg : IntegrableOn (fun v => √(stdPhi v) * (√(stdPhi v) * η v)) (Set.Ioi τ) volume := by
          have e : (fun v => stdPhi v * η v) = fun v => √(stdPhi v) * (√(stdPhi v) * η v) :=
            funext fun v => by rw [← mul_assoc, Real.mul_self_sqrt (stdPhi_pos v).le]
          rwa [e] at hη_vol
        have hcs := integral_mul_le_sqrt_mul_sqrt hf2 hg2 hfg
        have e1 : (fun v => √(stdPhi v) * (√(stdPhi v) * η v)) = fun v => stdPhi v * η v :=
          funext fun v => by rw [← mul_assoc, Real.mul_self_sqrt (stdPhi_pos v).le]
        have e2 : (fun v => (√(stdPhi v)) ^ 2) = stdPhi :=
          funext fun v => Real.sq_sqrt (stdPhi_pos v).le
        have e3 : (fun v => (√(stdPhi v) * η v) ^ 2) = fun v => stdPhi v * η v ^ 2 :=
          funext fun v => by rw [mul_pow, Real.sq_sqrt (stdPhi_pos v).le]
        simpa only [e1, e2, e3] using hcs
      have hα_wt : ∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) * |α v| ≤
          √(∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v) *
          √(∫ v in Set.Ioi τ, stdPhi v * α v ^ 2) := by
        set w : ℝ → ℝ := fun v => stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v
        have hα_v2 : IntegrableOn (fun v => stdPhi v * α v ^ 2) (Set.Ioi τ) volume := by
          have h := hα_sq_int.integrableOn (s := Set.Ioi τ)
          rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
              IntegrableOn, restrict_withDensity measurableSet_Ioi,
              integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
                (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
          have e : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • α v ^ 2) =
              fun v => stdPhi v * α v ^ 2 := funext fun v => by
            rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul]
          rwa [e] at h
        have hw_v2 : IntegrableOn (fun v => w v ^ 2 / stdPhi v) (Set.Ioi τ) volume := by
          have hmills : ∀ v ∈ Set.Ioi τ, stdTail v ^ 2 / stdPhi v ≤ (Real.pi / 2) * stdPhi v := by
            intro v hv
            have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi (le_trans hτ0 hv.le)
            rw [div_le_iff₀ (stdPhi_pos v)]
            have hsq_m : stdTail v ^ 2 ≤ (Real.pi / 2) * stdPhi v ^ 2 := by
              have h1 := mul_le_mul hm hm (stdTail_pos v).le (mul_nonneg (Real.sqrt_nonneg _) (stdPhi_pos v).le)
              have hsqrt_sq : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (div_nonneg Real.pi_pos.le (by norm_num))
              calc stdTail v ^ 2 = stdTail v * stdTail v := sq _
                _ ≤ (√(Real.pi / 2) * stdPhi v) * (√(Real.pi / 2) * stdPhi v) := h1
                _ = √(Real.pi / 2) ^ 2 * stdPhi v ^ 2 := by ring
                _ = (Real.pi / 2) * stdPhi v ^ 2 := by rw [hsqrt_sq]
            calc stdTail v ^ 2 ≤ (Real.pi / 2) * stdPhi v ^ 2 := hsq_m
              _ = (Real.pi / 2) * stdPhi v * stdPhi v := by ring
          have hc_tail : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
            (hasDerivAt_stdTail x).continuousAt
          have hi1 : IntegrableOn (fun v => (v - τ) ^ 2 * stdPhi v) (Set.Ioi τ) :=
            (sub_sq_mul_stdPhi_integrable τ).integrableOn
          have hi2 : IntegrableOn (fun v => (v - τ) * stdTail v) (Set.Ioi τ) :=
            ((sub_mul_stdPhi_integrable τ).const_mul (√(Real.pi / 2))).integrableOn.mono'
              ((continuous_id.sub continuous_const).mul hc_tail).aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
                rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hv.out]) (stdTail_pos v).le)]
                have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi (le_trans hτ0 hv.le)
                calc (v - τ) * stdTail v
                    ≤ (v - τ) * (√(Real.pi / 2) * stdPhi v) :=
                      mul_le_mul_of_nonneg_left hm (by linarith [hv.out])
                  _ = √(Real.pi / 2) * ((v - τ) * stdPhi v) := by ring)
          have hi3 : IntegrableOn (fun v => (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v)) (Set.Ioi τ) :=
            (stdPhi_integrable.const_mul (Real.pi / 8)).integrableOn.mono'
              (continuous_const.mul ((hc_tail.pow 2).div stdPhi_cont fun x => (stdPhi_pos x).ne')).aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
                rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (stdPhi_pos v).le))]
                linarith [hmills v hv])
          have e : (fun v => w v ^ 2 / stdPhi v) =
              fun v => ((v - τ) ^ 2 * stdPhi v + (v - τ) * stdTail v) +
                (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v) := by
            ext v; dsimp only [w]; field_simp [(stdPhi_pos v).ne']; ring
          rw [e]; exact (hi1.add hi2).add hi3
        have hf2 : IntegrableOn (fun v => (w v / √(stdPhi v)) ^ 2) (Set.Ioi τ) volume := by
          have e : (fun v => w v ^ 2 / stdPhi v) = fun v => (w v / √(stdPhi v)) ^ 2 :=
            funext fun v => by rw [div_pow, Real.sq_sqrt (stdPhi_pos v).le]
          rwa [e] at hw_v2
        have hg2 : IntegrableOn (fun v => (√(stdPhi v) * |α v|) ^ 2) (Set.Ioi τ) volume := by
          have e : (fun v => stdPhi v * α v ^ 2) = fun v => (√(stdPhi v) * |α v|) ^ 2 :=
            funext fun v => by rw [mul_pow, Real.sq_sqrt (stdPhi_pos v).le, sq_abs]
          rwa [e] at hα_v2
        have hfg : IntegrableOn (fun v => (w v / √(stdPhi v)) * (√(stdPhi v) * |α v|)) (Set.Ioi τ) volume := by
          refine (hw_v2.add hα_v2).mono'
            (by
              have hc_tail : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
                (hasDerivAt_stdTail x).continuousAt
              have hw_c : Continuous w := (stdPhi_cont.mul (continuous_id.sub continuous_const)).add
                (continuous_const.mul hc_tail)
              exact ((hw_c.measurable.div (stdPhi_meas.sqrt)).mul
                (stdPhi_meas.sqrt.mul hm_α.abs)).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
              have hwnn : 0 ≤ w v := add_nonneg (mul_nonneg (stdPhi_pos v).le (by linarith [hv.out]))
                (mul_nonneg (by norm_num) (stdTail_pos v).le)
              have hrew : (w v / √(stdPhi v)) * (√(stdPhi v) * |α v|) = w v * |α v| := by
                field_simp [(Real.sqrt_pos.2 (stdPhi_pos v)).ne']
              rw [hrew, Real.norm_of_nonneg (mul_nonneg hwnn (abs_nonneg _))]
              have h1 := sq_nonneg (w v / √(stdPhi v) - √(stdPhi v) * |α v|)
              have h2 : (w v / √(stdPhi v)) ^ 2 = w v ^ 2 / stdPhi v := by
                rw [div_pow, Real.sq_sqrt (stdPhi_pos v).le]
              have h3 : (√(stdPhi v) * |α v|) ^ 2 = stdPhi v * α v ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (stdPhi_pos v).le, sq_abs]
              have h4 : 0 ≤ (w v / √(stdPhi v) - √(stdPhi v) * |α v|) ^ 2 := sq_nonneg _
              have h5 : w v / √(stdPhi v) * (√(stdPhi v) * |α v|) = w v * |α v| := by
                field_simp [(Real.sqrt_pos.2 (stdPhi_pos v)).ne']
              have h6 : (w v / √(stdPhi v) - √(stdPhi v) * |α v|) ^ 2 =
                  w v ^ 2 / stdPhi v - 2 * (w v * |α v|) + stdPhi v * α v ^ 2 := by
                calc (w v / √(stdPhi v) - √(stdPhi v) * |α v|) ^ 2
                    = (w v / √(stdPhi v)) ^ 2 - 2 * (w v / √(stdPhi v) * (√(stdPhi v) * |α v|)) +
                        (√(stdPhi v) * |α v|) ^ 2 := by ring
                  _ = w v ^ 2 / stdPhi v - 2 * (w v * |α v|) + stdPhi v * α v ^ 2 := by
                        rw [h2, h3, h5]
              have h7 : 0 ≤ w v * |α v| := mul_nonneg hwnn (abs_nonneg _)
              show w v * |α v| ≤ w v ^ 2 / stdPhi v + stdPhi v * α v ^ 2
              linarith [h4, h6, h7])
        have hcs := integral_mul_le_sqrt_mul_sqrt hf2 hg2 hfg
        have e1 : (fun v => (w v / √(stdPhi v)) * (√(stdPhi v) * |α v|)) = fun v => w v * |α v| :=
          funext fun v => by field_simp [(Real.sqrt_pos.2 (stdPhi_pos v)).ne']
        have e2 : (fun v => (w v / √(stdPhi v)) ^ 2) = fun v => w v ^ 2 / stdPhi v :=
          funext fun v => by rw [div_pow, Real.sq_sqrt (stdPhi_pos v).le]
        have e3 : (fun v => (√(stdPhi v) * |α v|) ^ 2) = fun v => stdPhi v * α v ^ 2 :=
          funext fun v => by rw [mul_pow, Real.sq_sqrt (stdPhi_pos v).le, sq_abs]
        rw [e1, e2, e3] at hcs
        exact hcs
      -- Bound K = stdTail τ + ∫ (w^2 / stdPhi) ≤ (5/2 + π/8) * stdTail τ
      have hK_le : ∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v ≤
          ((3 / 2 : ℝ) + Real.pi / 8) * stdTail τ := by
        have hsq := (integral_sub_sq_stdPhi hτ0).2
        have hcross := integral_sub_stdTail hτ0
        have hmills : ∀ v ∈ Set.Ioi τ, stdTail v ^ 2 / stdPhi v ≤ (Real.pi / 2) * stdPhi v := by
          intro v hv
          have hv0 : 0 ≤ v := le_trans hτ0 hv.le
          have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi hv0
          rw [div_le_iff₀ (stdPhi_pos v)]
          have hsq_m : stdTail v ^ 2 ≤ (Real.pi / 2) * stdPhi v ^ 2 := by
            have h1 := mul_le_mul hm hm (stdTail_pos v).le (mul_nonneg (Real.sqrt_nonneg _) (stdPhi_pos v).le)
            have hsqrt_sq : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (div_nonneg Real.pi_pos.le (by norm_num))
            calc stdTail v ^ 2 = stdTail v * stdTail v := sq _
              _ ≤ (√(Real.pi / 2) * stdPhi v) * (√(Real.pi / 2) * stdPhi v) := h1
              _ = √(Real.pi / 2) ^ 2 * stdPhi v ^ 2 := by ring
              _ = (Real.pi / 2) * stdPhi v ^ 2 := by rw [hsqrt_sq]
          calc stdTail v ^ 2 ≤ (Real.pi / 2) * stdPhi v ^ 2 := hsq_m
            _ = (Real.pi / 2) * stdPhi v * stdPhi v := by ring
        have hexp : ∀ v, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v =
            (v - τ) ^ 2 * stdPhi v + (v - τ) * stdTail v + (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v) := by
          intro v; field_simp [(stdPhi_pos v).ne']; ring
        have hi1 : IntegrableOn (fun v => (v - τ) ^ 2 * stdPhi v) (Set.Ioi τ) :=
          (sub_sq_mul_stdPhi_integrable τ).integrableOn
        have hi2 : IntegrableOn (fun v => (v - τ) * stdTail v) (Set.Ioi τ) := by
          refine ((sub_mul_stdPhi_integrable τ).const_mul (√(Real.pi / 2))).integrableOn.mono'
            (Continuous.aestronglyMeasurable (by
              have hc : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
                (hasDerivAt_stdTail x).continuousAt
              exact (continuous_id.sub continuous_const).mul hc))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
              rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hv.out]) (stdTail_pos v).le)]
              have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi (le_trans hτ0 hv.le)
              calc (v - τ) * stdTail v
                  ≤ (v - τ) * (√(Real.pi / 2) * stdPhi v) :=
                    mul_le_mul_of_nonneg_left hm (by linarith [hv.out])
                _ = √(Real.pi / 2) * ((v - τ) * stdPhi v) := by ring)
        have hi3 : IntegrableOn (fun v => (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v)) (Set.Ioi τ) := by
          refine (stdPhi_integrable.const_mul (Real.pi / 8)).integrableOn.mono'
            (Continuous.aestronglyMeasurable (by
              have hc : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
                (hasDerivAt_stdTail x).continuousAt
              exact continuous_const.mul ((hc.pow 2).div stdPhi_cont fun x => (stdPhi_pos x).ne')))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
              rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (stdPhi_pos v).le))]
              linarith [hmills v hv])
        have hi3_le : ∫ v in Set.Ioi τ, (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v) ≤
            (Real.pi / 8) * stdTail τ := by
          rw [stdTail_eq_integral, ← integral_const_mul]
          refine setIntegral_mono_on hi3 (stdPhi_integrable.const_mul (Real.pi / 8)).integrableOn
            measurableSet_Ioi fun v hv => by linarith [hmills v hv]
        calc ∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v
            = ∫ v in Set.Ioi τ, ((v - τ) ^ 2 * stdPhi v + (v - τ) * stdTail v) +
                (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v) := by
                congr 1; ext v; exact hexp v
          _ = ((∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v) + (∫ v in Set.Ioi τ, (v - τ) * stdTail v)) +
                (∫ v in Set.Ioi τ, (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v)) := by
                have h12 : IntegrableOn (fun v => (v - τ) ^ 2 * stdPhi v + (v - τ) * stdTail v) (Set.Ioi τ) :=
                  hi1.add hi2
                rw [integral_add h12 hi3, integral_add hi1 hi2]
          _ ≤ (stdTail τ + (1 / 2 : ℝ) * stdTail τ) + (Real.pi / 8) * stdTail τ := by
                rw [hcross]
                have h1 : (∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v) +
                    (1 / 2 : ℝ) * (∫ v in Set.Ioi τ, (v - τ) ^ 2 * stdPhi v) ≤
                    stdTail τ + (1 / 2 : ℝ) * stdTail τ := by linarith [hsq]
                exact add_le_add h1 hi3_le
          _ = ((3 / 2 : ℝ) + Real.pi / 8) * stdTail τ := by ring
      -- Combine using Tonelli/Fubini on ∫ stdPhi v * (∫ s in Ioo τ v, |α s|) and Cauchy-Schwarz
      have hα_vol_sq : IntegrableOn (fun v => stdPhi v * α v ^ 2) (Set.Ioi τ) volume := by
        have h := hα_sq_int.integrableOn (s := Set.Ioi τ)
        rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
            IntegrableOn, restrict_withDensity measurableSet_Ioi,
            integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
              (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
        have e : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • α v ^ 2) =
            fun v => stdPhi v * α v ^ 2 := funext fun v => by
          rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul]
        rwa [e] at h
      have hη_vol_sq : IntegrableOn (fun v => stdPhi v * η v ^ 2) (Set.Ioi τ) volume := by
        have h := hη_sq_int.integrableOn (s := Set.Ioi τ)
        rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
            IntegrableOn, restrict_withDensity measurableSet_Ioi,
            integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
              (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
        have e : (fun v : ℝ => (gaussianPDF 0 1 v).toReal • η v ^ 2) =
            fun v => stdPhi v * η v ^ 2 := funext fun v => by
          rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul]
        rwa [e] at h
      have hwt_sq_int : IntegrableOn (fun v => (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v)
          (Set.Ioi τ) volume := by
        have hmills : ∀ v ∈ Set.Ioi τ, stdTail v ^ 2 / stdPhi v ≤ (Real.pi / 2) * stdPhi v := by
          intro v hv
          have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi (le_trans hτ0 hv.le)
          rw [div_le_iff₀ (stdPhi_pos v)]
          have hsq_m : stdTail v ^ 2 ≤ (Real.pi / 2) * stdPhi v ^ 2 := by
            have h1 := mul_le_mul hm hm (stdTail_pos v).le (mul_nonneg (Real.sqrt_nonneg _) (stdPhi_pos v).le)
            have hsqrt_sq : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (div_nonneg Real.pi_pos.le (by norm_num))
            calc stdTail v ^ 2 = stdTail v * stdTail v := sq _
              _ ≤ (√(Real.pi / 2) * stdPhi v) * (√(Real.pi / 2) * stdPhi v) := h1
              _ = √(Real.pi / 2) ^ 2 * stdPhi v ^ 2 := by ring
              _ = (Real.pi / 2) * stdPhi v ^ 2 := by rw [hsqrt_sq]
          calc stdTail v ^ 2 ≤ (Real.pi / 2) * stdPhi v ^ 2 := hsq_m
            _ = (Real.pi / 2) * stdPhi v * stdPhi v := by ring
        have hc_tail : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
          (hasDerivAt_stdTail x).continuousAt
        have hi1 : IntegrableOn (fun v => (v - τ) ^ 2 * stdPhi v) (Set.Ioi τ) :=
          (sub_sq_mul_stdPhi_integrable τ).integrableOn
        have hi2 : IntegrableOn (fun v => (v - τ) * stdTail v) (Set.Ioi τ) :=
          ((sub_mul_stdPhi_integrable τ).const_mul (√(Real.pi / 2))).integrableOn.mono'
            ((continuous_id.sub continuous_const).mul hc_tail).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
              rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hv.out]) (stdTail_pos v).le)]
              have hm := stdTail_le_sqrt_pi_div_two_mul_stdPhi (le_trans hτ0 hv.le)
              calc (v - τ) * stdTail v
                  ≤ (v - τ) * (√(Real.pi / 2) * stdPhi v) :=
                    mul_le_mul_of_nonneg_left hm (by linarith [hv.out])
                _ = √(Real.pi / 2) * ((v - τ) * stdPhi v) := by ring)
        have hi3 : IntegrableOn (fun v => (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v)) (Set.Ioi τ) :=
          (stdPhi_integrable.const_mul (Real.pi / 8)).integrableOn.mono'
            (continuous_const.mul ((hc_tail.pow 2).div stdPhi_cont fun x => (stdPhi_pos x).ne')).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
              rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (stdPhi_pos v).le))]
              linarith [hmills v hv])
        have e : (fun v => (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v) =
            fun v => ((v - τ) ^ 2 * stdPhi v + (v - τ) * stdTail v) +
              (1 / 4 : ℝ) * (stdTail v ^ 2 / stdPhi v) := by
          ext v; field_simp [(stdPhi_pos v).ne']; ring
        rw [e]; exact (hi1.add hi2).add hi3
      have hα_wt_int : IntegrableOn (fun v => (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) * |α v|)
          (Set.Ioi τ) volume := by
        set w : ℝ → ℝ := fun v => stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v
        have hc_tail : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
          (hasDerivAt_stdTail x).continuousAt
        have hw_c : Continuous w := (stdPhi_cont.mul (continuous_id.sub continuous_const)).add
          (continuous_const.mul hc_tail)
        refine (hwt_sq_int.add hα_vol_sq).mono'
          (hw_c.measurable.mul hm_α.abs).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
            have hwnn : 0 ≤ w v := add_nonneg (mul_nonneg (stdPhi_pos v).le (by linarith [hv.out]))
              (mul_nonneg (by norm_num) (stdTail_pos v).le)
            rw [Real.norm_of_nonneg (mul_nonneg hwnn (abs_nonneg _))]
            have h1 := sq_nonneg (w v / √(stdPhi v) - √(stdPhi v) * |α v|)
            have h2 : (w v / √(stdPhi v)) ^ 2 = w v ^ 2 / stdPhi v := by
              rw [div_pow, Real.sq_sqrt (stdPhi_pos v).le]
            have h3 : (√(stdPhi v) * |α v|) ^ 2 = stdPhi v * α v ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (stdPhi_pos v).le, sq_abs]
            have h4 : w v / √(stdPhi v) * (√(stdPhi v) * |α v|) = w v * |α v| := by
              field_simp [(Real.sqrt_pos.2 (stdPhi_pos v)).ne']
            have h5 : (w v / √(stdPhi v) - √(stdPhi v) * |α v|) ^ 2 =
                w v ^ 2 / stdPhi v - 2 * (w v * |α v|) + stdPhi v * α v ^ 2 := by
              calc (w v / √(stdPhi v) - √(stdPhi v) * |α v|) ^ 2
                  = (w v / √(stdPhi v)) ^ 2 - 2 * (w v / √(stdPhi v) * (√(stdPhi v) * |α v|)) +
                      (√(stdPhi v) * |α v|) ^ 2 := by ring
                _ = w v ^ 2 / stdPhi v - 2 * (w v * |α v|) + stdPhi v * α v ^ 2 := by
                      rw [h2, h3, h4]
            have h6 : 0 ≤ w v * |α v| := mul_nonneg hwnn (abs_nonneg _)
            show w v * |α v| ≤ w v ^ 2 / stdPhi v + stdPhi v * α v ^ 2
            linarith [h1, h5, h6])
      have hfubini : IntegrableOn (fun v => stdPhi v * (∫ s in Set.Ioo τ v, |α s|)) (Set.Ioi τ) volume ∧
          ∫ v in Set.Ioi τ, stdPhi v * (∫ s in Set.Ioo τ v, |α s|) =
          ∫ s in Set.Ioi τ, stdTail s * |α s| := by
        -- Tonelli via lintegral for nonnegative measurable functions
        have htonelli : ∫⁻ v in Set.Ioi τ, ENNReal.ofReal (stdPhi v) *
              (∫⁻ s in Set.Ioi τ, (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal |α s|) s) =
            ∫⁻ s in Set.Ioi τ, ENNReal.ofReal (stdTail s) * ENNReal.ofReal |α s| := by
          have hm_prod : Measurable fun p : ℝ × ℝ =>
              (if p.2 < p.1 then ENNReal.ofReal (stdPhi p.1) * ENNReal.ofReal |α p.2| else 0) :=
            Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
              ((stdPhi_meas.ennreal_ofReal.comp measurable_fst).mul
                (hm_α.abs.ennreal_ofReal.comp measurable_snd)) measurable_const
          have hL : ∫⁻ v in Set.Ioi τ, ENNReal.ofReal (stdPhi v) *
                (∫⁻ s in Set.Ioi τ, (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal |α s|) s) =
              ∫⁻ v in Set.Ioi τ, ∫⁻ s in Set.Ioi τ,
                (if s < v then ENNReal.ofReal (stdPhi v) * ENNReal.ofReal |α s| else 0) := by
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ => ?_)
            dsimp only
            rw [← lintegral_const_mul' (ENNReal.ofReal (stdPhi v)) _ ENNReal.ofReal_ne_top]
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
            by_cases hlt : s < v
            · simp [Set.indicator_of_mem, hs.out, hlt]
            · simp [Set.indicator_of_notMem, hlt]
          have hR : ∫⁻ s in Set.Ioi τ, ENNReal.ofReal (stdTail s) * ENNReal.ofReal |α s| =
              ∫⁻ s in Set.Ioi τ, ∫⁻ v in Set.Ioi τ,
                (if s < v then ENNReal.ofReal (stdPhi v) * ENNReal.ofReal |α s| else 0) := by
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
            dsimp only
            have ht : ENNReal.ofReal (stdTail s) = ∫⁻ v in Set.Ioi s, ENNReal.ofReal (stdPhi v) := by
              rw [stdTail_eq_integral, ofReal_integral_eq_lintegral_ofReal
                stdPhi_integrable.integrableOn (Eventually.of_forall fun v => (stdPhi_pos v).le)]
            rw [ht, ← lintegral_mul_const' (ENNReal.ofReal |α s|) _ ENNReal.ofReal_ne_top]
            have hsub : ∫⁻ v in Set.Ioi s, ENNReal.ofReal (stdPhi v) * ENNReal.ofReal |α s| =
                ∫⁻ v in Set.Ioi τ, (Set.Ioi s).indicator
                  (fun v => ENNReal.ofReal (stdPhi v) * ENNReal.ofReal |α s|) v := by
              rw [lintegral_indicator measurableSet_Ioi,
                  Measure.restrict_restrict measurableSet_Ioi,
                  Set.Ioi_inter_Ioi, max_eq_left hs.out.le]
            rw [hsub]
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ => ?_)
            by_cases hlt : s < v <;> simp [hlt]
          rw [hL, hR]
          exact lintegral_lintegral_swap hm_prod.aemeasurable
        have htail_α_int : IntegrableOn (fun s => stdTail s * |α s|) (Set.Ioi τ) volume := by
          have hc_tail : Continuous stdTail := continuous_iff_continuousAt.2 fun x =>
            (hasDerivAt_stdTail x).continuousAt
          have hhalf : IntegrableOn (fun s => (1 / 2 : ℝ) * (stdTail s * |α s|)) (Set.Ioi τ) volume :=
            hα_wt_int.mono'
              ((measurable_const.mul (hc_tail.measurable.mul hm_α.abs)).aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
                rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (stdTail_pos s).le (abs_nonneg _)))]
                have := mul_nonneg (stdPhi_pos s).le (show 0 ≤ s - τ by linarith [hs.out])
                nlinarith [abs_nonneg (α s)])
          have h2 : IntegrableOn (fun s => (2 : ℝ) * ((1 / 2 : ℝ) * (stdTail s * |α s|))) (Set.Ioi τ) volume :=
            hhalf.const_mul (2 : ℝ)
          have e : (fun s : ℝ => (2 : ℝ) * ((1 / 2 : ℝ) * (stdTail s * |α s|))) =
              fun s => stdTail s * |α s| := funext fun s => by ring
          rwa [e] at h2
        have hcongr : ∫⁻ v in Set.Ioi τ, ENNReal.ofReal (stdPhi v) *
              (∫⁻ s in Set.Ioi τ, (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal |α s|) s) =
            ∫⁻ v in Set.Ioi τ, ENNReal.ofReal (stdPhi v * (∫ s in Set.Ioo τ v, |α s|)) := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
          have hinner : ∫⁻ s in Set.Ioi τ, (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal |α s|) s =
              ENNReal.ofReal (∫ s in Set.Ioo τ v, |α s|) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
                Set.Ioo_inter_Ioi, max_self]
            obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_Icc (a := R τ) (b := R v)).exists_isMaxOn
              (nonempty_Icc.2 (hR_mono hv.out.le))
              ((V77KyleU.Pbd_cont hE).sub (continuous_const (y := (1 / 2 : ℝ)))).abs.continuousOn
            have hint_tv : IntegrableOn (fun s => |α s|) (Set.Ioo τ v) :=
              (integrableOn_const (C := |Pd x₀ - 1 / 2|) (hs := by simp)).mono'
                hm_α.abs.aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
                  rw [Real.norm_of_nonneg (abs_nonneg _)]
                  exact hx₀_max ⟨hR_mono hs.1.le, hR_mono hs.2.le⟩)
            exact (ofReal_integral_eq_lintegral_ofReal hint_tv
              (Eventually.of_forall fun s => abs_nonneg _)).symm
          dsimp only
          rw [hinner, ← ENNReal.ofReal_mul (stdPhi_pos v).le]
        have hmeas_int_fub : Measurable fun v => stdPhi v * (∫ s in Set.Ioo τ v, |α s|) := by
          have hsm : StronglyMeasurable (Function.uncurry fun v s : ℝ =>
              if s < v then |α s| else 0) :=
            (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
              (hm_α.abs.comp measurable_snd) measurable_const).stronglyMeasurable
          have hm1 : Measurable fun v => ∫ s in Set.Ioi τ, (if s < v then |α s| else 0) :=
            (hsm.integral_prod_right (ν := volume.restrict (Set.Ioi τ))).measurable
          have heq_f : ∀ v, (∫ s in Set.Ioo τ v, |α s|) =
              ∫ s in Set.Ioi τ, (if s < v then |α s| else 0) := by
            intro v
            rw [← integral_indicator measurableSet_Ioo]
            have h1 : (fun s => (Set.Ioo τ v).indicator (fun s => |α s|) s) =
                (Set.Ioi τ).indicator (fun s => if s < v then |α s| else 0) := by
              ext s
              by_cases hτs : τ < s
              · by_cases hsv : s < v
                · simp [Set.indicator, hτs, hsv]
                · simp [Set.indicator, hτs, hsv]
              · simp [Set.indicator, hτs]
            rw [h1, integral_indicator measurableSet_Ioi]
          exact stdPhi_meas.mul (by simpa only [heq_f] using hm1)
        have hlint_lt : ∫⁻ v in Set.Ioi τ, ENNReal.ofReal (stdPhi v * (∫ s in Set.Ioo τ v, |α s|)) < ⊤ := by
          have hRHS_fin : ∫⁻ s in Set.Ioi τ, ENNReal.ofReal (stdTail s) * ENNReal.ofReal |α s| < ⊤ := by
            have : (fun s => ENNReal.ofReal (stdTail s) * ENNReal.ofReal |α s|) =
                fun s => ENNReal.ofReal (stdTail s * |α s|) := by
              ext s; exact (ENNReal.ofReal_mul (stdTail_pos s).le).symm
            rw [this, ← ofReal_integral_eq_lintegral_ofReal htail_α_int
              (Eventually.of_forall fun s => mul_nonneg (stdTail_pos s).le (abs_nonneg _))]
            exact ENNReal.ofReal_lt_top
          rw [← hcongr, htonelli]; exact hRHS_fin
        have hint_lhs_fub : IntegrableOn (fun v => stdPhi v * (∫ s in Set.Ioo τ v, |α s|)) (Set.Ioi τ) :=
          ⟨hmeas_int_fub.aestronglyMeasurable,
           (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v =>
             mul_nonneg (stdPhi_pos v).le (integral_nonneg fun s => abs_nonneg _))).2 hlint_lt⟩
        have hlhs_eq : ∫⁻ v in Set.Ioi τ, ENNReal.ofReal (stdPhi v) *
              (∫⁻ s in Set.Ioi τ, (Set.Ioo τ v).indicator (fun s => ENNReal.ofReal |α s|) s) =
            ENNReal.ofReal (∫ v in Set.Ioi τ, stdPhi v * (∫ s in Set.Ioo τ v, |α s|)) := by
          rw [hcongr]
          exact (ofReal_integral_eq_lintegral_ofReal hint_lhs_fub
            (Eventually.of_forall fun v =>
              mul_nonneg (stdPhi_pos v).le (integral_nonneg fun s => abs_nonneg _))).symm
        have hrhs_eq : ∫⁻ s in Set.Ioi τ, ENNReal.ofReal (stdTail s) * ENNReal.ofReal |α s| =
            ENNReal.ofReal (∫ s in Set.Ioi τ, stdTail s * |α s|) := by
          have : (fun s => ENNReal.ofReal (stdTail s) * ENNReal.ofReal |α s|) =
              fun s => ENNReal.ofReal (stdTail s * |α s|) := by
            ext s; exact (ENNReal.ofReal_mul (stdTail_pos s).le).symm
          rw [this, ← ofReal_integral_eq_lintegral_ofReal htail_α_int
            (Eventually.of_forall fun s => mul_nonneg (stdTail_pos s).le (abs_nonneg _))]
        rw [hlhs_eq, hrhs_eq] at htonelli
        exact ⟨hint_lhs_fub, (ENNReal.ofReal_eq_ofReal_iff
          (integral_nonneg fun v => mul_nonneg (stdPhi_pos v).le (integral_nonneg fun s => abs_nonneg _))
          (integral_nonneg fun s => mul_nonneg (stdTail_pos s).le (abs_nonneg _))).1 htonelli⟩
      have hi_fub : IntegrableOn (fun v => (1 / 2 : ℝ) * (stdPhi v * ∫ s in Set.Ioo τ v, |α s|))
          (Set.Ioi τ) := hfubini.1.const_mul (1 / 2)
      have hlin_bound : z / 2 * stdTail τ ≤
          (∫ v in Set.Ioi τ, stdPhi v * η v) +
          (∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) * |α v|) := by
        have hLHS : z / 2 * stdTail τ = ∫ v in Set.Ioi τ, stdPhi v * (z / 2) := by
          rw [stdTail_eq_integral, mul_comm, ← integral_mul_const]
        have hi_tail_α : IntegrableOn (fun v => (1 / 2 : ℝ) * (stdTail v * |α v|)) (Set.Ioi τ) :=
          hα_wt_int.mono'
            (measurable_const.mul ((continuous_iff_continuousAt.2 fun x =>
              (hasDerivAt_stdTail x).continuousAt).measurable.mul hm_α.abs)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
              rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (stdTail_pos s).le (abs_nonneg _)))]
              have := mul_nonneg (stdPhi_pos s).le (show 0 ≤ s - τ by linarith [hs.out])
              nlinarith [abs_nonneg (α s)])
        have hi_phi_α : IntegrableOn (fun v => stdPhi v * (v - τ) * |α v|) (Set.Ioi τ) :=
          hα_wt_int.mono'
            (((stdPhi_meas.mul (measurable_id.sub measurable_const)).mul hm_α.abs).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
              have hnn : 0 ≤ stdPhi s * (s - τ) * |α s| :=
                mul_nonneg (mul_nonneg (stdPhi_pos s).le (by linarith [hs.out])) (abs_nonneg _)
              rw [Real.norm_of_nonneg hnn]
              nlinarith [stdTail_pos s, abs_nonneg (α s)])
        rw [hLHS]
        have h12 : IntegrableOn (fun v => stdPhi v * η v + stdPhi v * (v - τ) * |α v|) (Set.Ioi τ) :=
          hη_vol.add hi_phi_α
        have hmono := setIntegral_mono_on (stdPhi_integrable.mul_const (z / 2)).integrableOn
          (h12.add hi_fub) measurableSet_Ioi fun v hv => by
            have h1 := mul_le_mul_of_nonneg_left (hpt_ineq v hv.out) (stdPhi_pos v).le
            have h2 : stdPhi v * (η v + (v - τ) * |α v| + (1 / 2 : ℝ) * ∫ s in Set.Ioo τ v, |α s|) =
                (stdPhi v * η v + stdPhi v * (v - τ) * |α v|) +
                  (1 / 2 : ℝ) * (stdPhi v * ∫ s in Set.Ioo τ v, |α s|) := by ring
            exact h1.trans_eq h2
        calc ∫ v in Set.Ioi τ, stdPhi v * (z / 2)
            ≤ ∫ v in Set.Ioi τ, ((stdPhi v * η v + stdPhi v * (v - τ) * |α v|) +
                (1 / 2 : ℝ) * (stdPhi v * ∫ s in Set.Ioo τ v, |α s|)) := hmono
          _ = ((∫ v in Set.Ioi τ, stdPhi v * η v) + (∫ v in Set.Ioi τ, stdPhi v * (v - τ) * |α v|)) +
                (1 / 2 : ℝ) * (∫ v in Set.Ioi τ, stdPhi v * ∫ s in Set.Ioo τ v, |α s|) := by
                have hA := integral_add h12 hi_fub
                have hB := integral_add hη_vol hi_phi_α
                have hC := integral_const_mul (μ := volume.restrict (Set.Ioi τ)) (1 / 2 : ℝ)
                  (fun v => stdPhi v * ∫ s in Set.Ioo τ v, |α s|)
                rw [hA, hB, hC]
          _ = (∫ v in Set.Ioi τ, stdPhi v * η v) +
                ((∫ v in Set.Ioi τ, stdPhi v * (v - τ) * |α v|) +
                  (∫ v in Set.Ioi τ, (1 / 2 : ℝ) * (stdTail v * |α v|))) := by
                rw [hfubini.2, ← integral_const_mul]; ring
          _ = (∫ v in Set.Ioi τ, stdPhi v * η v) +
                (∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) * |α v|) := by
                rw [← integral_add hi_phi_α hi_tail_α]
                congr 1; congr 1; ext v; ring
      -- Cauchy-Schwarz: (a₁ b₁ + a₂ b₂)² ≤ (a₁² + a₂²)(b₁² + b₂²)
      set a1 := √(∫ v in Set.Ioi τ, stdPhi v)
      set b1 := √(∫ v in Set.Ioi τ, stdPhi v * η v ^ 2)
      set a2 := √(∫ v in Set.Ioi τ, (stdPhi v * (v - τ) + (1 / 2 : ℝ) * stdTail v) ^ 2 / stdPhi v)
      set b2 := √(∫ v in Set.Ioi τ, stdPhi v * α v ^ 2)
      have ha1_sq : a1 ^ 2 = stdTail τ := by
        dsimp only [a1]; rw [Real.sq_sqrt (integral_nonneg fun v => (stdPhi_pos v).le), ← stdTail_eq_integral]
      have ha2_sq : a2 ^ 2 ≤ ((3 / 2 : ℝ) + Real.pi / 8) * stdTail τ := by
        dsimp only [a2]
        rw [Real.sq_sqrt (integral_nonneg fun v => div_nonneg (sq_nonneg _) (stdPhi_pos v).le)]
        exact hK_le
      have hb_sq : b1 ^ 2 + b2 ^ 2 ≤ εsq := by
        dsimp only [b1, b2]
        rw [Real.sq_sqrt (integral_nonneg fun v => mul_nonneg (stdPhi_pos v).le (sq_nonneg _)),
            Real.sq_sqrt (integral_nonneg fun v => mul_nonneg (stdPhi_pos v).le (sq_nonneg _)),
            ← integral_add hη_vol_sq hα_vol_sq]
        have hvol_eq : ∫ v in Set.Ioi τ, (stdPhi v * η v ^ 2 + stdPhi v * α v ^ 2) =
            ∫ v in Set.Ioi τ, (η v ^ 2 + α v ^ 2) ∂gam := by
          rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
              restrict_withDensity measurableSet_Ioi,
              integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
                (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
          congr 1; ext v; rw [toReal_gaussianPDF, ← stdPhi_eq_gaussianPDFReal, smul_eq_mul]; ring
        rw [hvol_eq]
        have hle_univ : ∫ v in Set.Ioi τ, (η v ^ 2 + α v ^ 2) ∂gam ≤
            ∫ v : ℝ, (η v ^ 2 + α v ^ 2) ∂gam :=
          setIntegral_le_integral hL2_int (Eventually.of_forall fun v => add_nonneg (sq_nonneg _) (sq_nonneg _))
        exact hle_univ.trans hL2
      have hcs_fin : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
        nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
      have hlhs_le : z / 2 * stdTail τ ≤ a1 * b1 + a2 * b2 :=
        hlin_bound.trans (add_le_add hterm1 hα_wt)
      have hsq1 : (z / 2 * stdTail τ) ^ 2 ≤ (a1 * b1 + a2 * b2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg hz.le (by norm_num)) (stdTail_pos τ).le) hlhs_le 2
      have hsum_a : a1 ^ 2 + a2 ^ 2 ≤ ((5 : ℝ) / 2 + Real.pi / 8) * stdTail τ := by linarith
      calc (z / 2 * stdTail τ) ^ 2
          ≤ (a1 * b1 + a2 * b2) ^ 2 := hsq1
        _ ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := hcs_fin
        _ ≤ (((5 : ℝ) / 2 + Real.pi / 8) * stdTail τ) * εsq :=
            mul_le_mul hsum_a hb_sq (add_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (by linarith [Real.pi_pos]) (stdTail_pos τ).le)
        _ = εsq * (((5 : ℝ) / 2 + Real.pi / 8) * stdTail τ) := by ring
    have htail_pos : 0 < stdTail τ := stdTail_pos τ
    have hconst_le := four_mul_K_const_le
    have htail_mono : stdTail z ≤ stdTail τ := stdTail_anti hτz
    have hstep1 : z ^ 2 * stdTail τ / (4 * ((5 : ℝ) / 2 + Real.pi / 8)) ≤ εsq := by
      rw [div_le_iff₀ (by linarith [Real.pi_pos])]
      have h1 : z ^ 2 * stdTail τ * stdTail τ ≤ εsq * (4 * ((5 : ℝ) / 2 + Real.pi / 8)) * stdTail τ := by
        nlinarith [hsq_bound]
      exact le_of_mul_le_mul_right h1 htail_pos
    have hstep2 : z ^ 2 * stdTail z / (116 / 10) ≤ z ^ 2 * stdTail τ / (4 * ((5 : ℝ) / 2 + Real.pi / 8)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [Real.pi_pos])]
      have h1 := mul_le_mul_of_nonneg_left htail_mono (sq_nonneg z)
      exact mul_le_mul h1 hconst_le (by linarith [Real.pi_pos])
        (mul_nonneg (sq_nonneg z) (stdTail_pos τ).le)
    exact hstep2.trans hstep1

/-- **`T-thm:kin_one`, main bound (unconditional)**:
for `z > 0` and every mixed one-trader equilibrium at fee `z`,
`z² Φ̄(z) / 11.6 ≤ 1/2 - l`. -/
theorem kin_one_main (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {z : ℝ} (hz : 0 < z)
    (hopt : ∀ᵐ vx ∂μ, ∀ x' : ℝ,
      x' * (vx.1 - pbar μ x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ vx.2) - z * |vx.2|) :
    z ^ 2 * stdTail z / (116 / 10) ≤ 1 / 2 - lVal μ := by
  by_cases hC0 : pbar μ 0 ≤ 0
  · exact kin_one_main_of_pbar_zero_le μ hV hz hopt hC0
  · -- First get continuity of `pbar μ` from the monotone selector on `μ`
    set c : ℝ → ℝ := fun x => x * pbar μ x + z * |x|
    have hopt_c : ∀ᵐ vx ∂μ, vx ∈ optSet c := hopt.mono fun vx h x' => by
      have := h x'; dsimp only [c]; linarith
    obtain ⟨Q0, hQ0_mono, hae_Q0, _⟩ := monotone_selector_of_optSet μ hV c hopt_c
    have hpc : Continuous (pbar μ) := by
      rw [pbar_eq_Pb μ hV hQ0_mono.measurable hae_Q0]
      exact V77KyleU.Pb_cont (V77KyleU.kp_EG hQ0_mono.measurable)
    -- Reflect (V, X) ↦ (-V, -X)
    set φ : ℝ × ℝ → ℝ × ℝ := fun vx => (-vx.1, -vx.2)
    have hφ_m : Measurable φ := by fun_prop
    set μ' : Measure (ℝ × ℝ) := μ.map φ
    haveI : IsProbabilityMeasure μ' := ⟨by
      change (μ.map φ) Set.univ = 1
      rw [Measure.map_apply hφ_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hgam_neg : gam.map Neg.neg = gam := by rw [gaussianReal_map_neg, neg_zero]
    have hV' : μ'.map Prod.fst = gam := by
      change (μ.map φ).map Prod.fst = gam
      rw [Measure.map_map measurable_fst hφ_m]
      have : Prod.fst ∘ φ = Neg.neg ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map (by fun_prop) measurable_fst, hV, hgam_neg]
    have hbp' : ∀ y : ℝ, bayesP μ' y = -bayesP μ (-y) := by
      have hQ0_m : Measurable Q0 := hQ0_mono.measurable
      have hQ0_neg_m : Measurable (fun v : ℝ => -Q0 (-v)) :=
        measurable_neg.comp (hQ0_m.comp measurable_neg)
      have hae_Q0' : ∀ᵐ vx ∂μ', vx.2 = -Q0 (-vx.1) := by
        have hm_set : MeasurableSet {vx : ℝ × ℝ | vx.2 = -Q0 (-vx.1)} :=
          measurableSet_eq_fun measurable_snd (hQ0_neg_m.comp measurable_fst)
        change ∀ᵐ vx ∂(μ.map φ), vx.2 = -Q0 (-vx.1)
        rw [ae_map_iff hφ_m.aemeasurable hm_set]
        exact hae_Q0.mono fun vx h => by dsimp only [φ]; rw [neg_neg, h]
      intro y
      rw [bayesP_eq_kp μ' hV' hQ0_neg_m hae_Q0',
          bayesP_eq_kp μ hV hQ0_m hae_Q0]
      have hnum : V77KyleU.Nm (fun v => -Q0 (-v)) y = -V77KyleU.Nm Q0 (-y) := by
        unfold V77KyleU.Nm
        have hf_m : Measurable (fun v : ℝ => (-v) * V77KyleU.lw (-Q0 v) y) := by
          unfold V77KyleU.lw
          exact measurable_neg.mul (Real.measurable_exp.comp
            (((measurable_neg.comp hQ0_m).mul_const y).sub
              (((measurable_neg.comp hQ0_m).pow_const 2).div_const 2)))
        have hcomp := integral_map (μ := gam) (φ := Neg.neg)
          (f := fun v : ℝ => (-v) * V77KyleU.lw (-Q0 v) y)
          measurable_neg.aemeasurable hf_m.aestronglyMeasurable
        rw [hgam_neg] at hcomp
        change ∫ v : ℝ, v * V77KyleU.lw (-Q0 (-v)) y ∂gam = _
        have hcomp' : ∫ v : ℝ, (-v) * V77KyleU.lw (-Q0 v) y ∂gam =
            ∫ v : ℝ, v * V77KyleU.lw (-Q0 (-v)) y ∂gam := by
          rw [hcomp]; congr 1; ext v; simp [neg_neg]
        rw [← hcomp', ← integral_neg]
        congr 1; ext v
        unfold V77KyleU.lw
        have : -Q0 v * y - (-Q0 v) ^ 2 / 2 = Q0 v * (-y) - Q0 v ^ 2 / 2 := by ring
        rw [this]; ring
      have hden : V77KyleU.Dn (fun v => -Q0 (-v)) y = V77KyleU.Dn Q0 (-y) := by
        unfold V77KyleU.Dn
        have hf_m : Measurable (fun v : ℝ => V77KyleU.lw (-Q0 v) y) := by
          unfold V77KyleU.lw
          exact Real.measurable_exp.comp
            (((measurable_neg.comp hQ0_m).mul_const y).sub
              (((measurable_neg.comp hQ0_m).pow_const 2).div_const 2))
        have hcomp := integral_map (μ := gam) (φ := Neg.neg)
          (f := fun v : ℝ => V77KyleU.lw (-Q0 v) y)
          measurable_neg.aemeasurable hf_m.aestronglyMeasurable
        rw [hgam_neg] at hcomp
        change ∫ v : ℝ, V77KyleU.lw (-Q0 (-v)) y ∂gam = _
        rw [← hcomp]
        congr 1; ext v
        unfold V77KyleU.lw
        congr 1; ring
      unfold V77KyleU.kp; rw [hnum, hden, neg_div]
    have hpbar' : ∀ x : ℝ, pbar μ' x = -pbar μ (-x) := by
      intro x; unfold pbar
      simp_rw [hbp']
      rw [integral_neg]
      have hcomp := integral_map (μ := gam) (φ := Neg.neg) (f := fun u => bayesP μ (-x + u))
        (by fun_prop) ((bayesP_cont μ hV).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      rw [hgam_neg] at hcomp
      rw [hcomp]
      congr 1; congr 1; ext u; ring_nf
    have hC0' : pbar μ' 0 ≤ 0 := by rw [hpbar', neg_zero]; linarith
    have hl' : lVal μ' = lVal μ := by
      unfold lVal
      have hmap_prod : jointLaw μ' = (jointLaw μ).map (fun ω => (φ ω.1, -ω.2)) := by
        change (μ.map φ).prod gam = (μ.prod gam).map (Prod.map φ Neg.neg)
        have h := Measure.map_prod_map μ gam hφ_m measurable_neg
        rw [hgam_neg] at h
        exact h
      have hm_f : Measurable (fun ω : (ℝ × ℝ) × ℝ => ω.2 * bayesP μ' (ω.1.2 + ω.2)) :=
        measurable_snd.mul ((bayesP_cont μ' hV').measurable.comp (by fun_prop))
      rw [hmap_prod, integral_map (by fun_prop : Measurable _).aemeasurable hm_f.aestronglyMeasurable]
      congr 1; ext ω
      dsimp only [φ]
      rw [hbp']
      have : -(-ω.1.2 + -ω.2) = ω.1.2 + ω.2 := by ring
      rw [this]; ring
    have hopt' : ∀ᵐ vx ∂μ', ∀ x' : ℝ,
        x' * (vx.1 - pbar μ' x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ' vx.2) - z * |vx.2| := by
      rw [ae_map_iff hφ_m.aemeasurable]
      · exact hopt.mono fun vx h x' => by
          have hx := h (-x')
          dsimp only [φ]
          rw [hpbar' x', hpbar' (-vx.2), neg_neg, abs_neg]
          simp only [abs_neg] at hx
          linarith
      · have hpc' : Continuous (pbar μ') := by
          have : pbar μ' = fun x => -pbar μ (-x) := funext hpbar'
          rw [this]; fun_prop
        have hclosed : IsClosed {vx : ℝ × ℝ | ∀ x' : ℝ,
            x' * (vx.1 - pbar μ' x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ' vx.2) - z * |vx.2|} := by
          have heq : {vx : ℝ × ℝ | ∀ x' : ℝ,
              x' * (vx.1 - pbar μ' x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ' vx.2) - z * |vx.2|} =
              ⋂ x' : ℝ, {vx : ℝ × ℝ |
                x' * (vx.1 - pbar μ' x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ' vx.2) - z * |vx.2|} := by
            ext vx; simp
          rw [heq]
          refine isClosed_iInter fun x' => isClosed_le ?_ ?_ <;> fun_prop
        exact hclosed.measurableSet
    have hres := kin_one_main_of_pbar_zero_le μ' hV' hz hopt' hC0'
    rwa [hl'] at hres

/-- **`T-thm:kin_one`, small-fee bound (unconditional)**: for `0 < z ≤ 1`,
`z² / 75 ≤ 1/2 - l`. -/
theorem kin_one_min_le_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hopt : ∀ᵐ vx ∂μ, ∀ x' : ℝ,
      x' * (vx.1 - pbar μ x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ vx.2) - z * |vx.2|) :
    z ^ 2 / 75 ≤ 1 / 2 - lVal μ := by
  have hmain := kin_one_main μ hV hz hopt
  have htail : stdTail 1 ≤ stdTail z := stdTail_anti hz1
  have h1 : (116 / 10 : ℝ) / 75 ≤ stdTail 1 := stdTail_one_ge
  have hstep : z ^ 2 / 75 ≤ z ^ 2 * stdTail z / (116 / 10) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 75) (by norm_num : (0 : ℝ) < 116 / 10)]
    nlinarith [sq_nonneg z]
  linarith

/-- **`T-thm:kin_one`, combined `min(z, 1)` bound**:
`(min z 1)² / 75 ≤ 1/2 - l` (unconditional for `0 < z ≤ 1`; uses `κ(z) < w` from
`thm:kfb_pure` for `z ≥ 1`). -/
theorem kin_one_min (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {z : ℝ} (hz : 0 < z)
    (hopt : ∀ᵐ vx ∂μ, ∀ x' : ℝ,
      x' * (vx.1 - pbar μ x') - z * |x'| ≤ vx.2 * (vx.1 - pbar μ vx.2) - z * |vx.2|)
    (hw : 1 ≤ z → kappa z < wVal μ) :
    (min z 1) ^ 2 / 75 ≤ 1 / 2 - lVal μ := by
  rcases le_or_gt z 1 with h | h
  · rw [min_eq_left h]
    exact kin_one_min_le_one μ hV hz h hopt
  · rw [min_eq_right h.le]
    simpa using kin_one_min_ge_one μ hV h.le (hw h.le)

end V77KinOne
