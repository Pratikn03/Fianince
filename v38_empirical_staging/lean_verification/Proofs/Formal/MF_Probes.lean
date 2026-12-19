import Mathlib
import Proofs.Formal.MF_Trilemma

/-!
# Adversarial probes for the Section 2 formalization (Theorems 2.5–2.8)

Written by the Section-2 checker; updated on 18 Dec 2026 after the `MF_Trilemma` re-encoding.
Nothing here changes the audited files; it only instantiates their hypotheses.

* `probe_thm_2_5_nonvacuous` : all hypotheses of `MFSmoothClarke.thm_2_5_smooth_imposs` hold in a
  concrete instance (`Ω = Unit`, `τ(u) = u²`, signal `s ≡ 1`, `g₀ = -1 ≤ 0 < 1 = g_τ`).
* `probe_thm_2_6_nonvacuous` : the hypothesis of the (weakened) `MFSmoothClarke.thm_2_6_necessity`
  — (R)-witnesses for both signs that are locked — holds for `τ(u) = ḡ|u|` on `Ω = Unit`.
* `probe_trilemma_setting_nat` : the re-encoded `MFTrilemma.Setting ℕ Bool` is INHABITED.
  (The earlier probe `probe_trilemma_setting_nat_empty` showed that the OLD encoding, in which
  each rule carried its own law and background flow, was empty on `ℕ`.  That encoding no
  longer exists, so the probe was retired; the new `Setting` fixes the law map and `u0` as data
  of the market.)  Here `Ω = ℕ`, `ℙ_0 = Geom(1/4)`, `ℙ_τ = Geom(1/2)` for every non-zero fee,
  `u0 ≡ 1`, signal `s(n) = ±1` (`+1` iff `n = 0`), and `g(ℙ) = E_ℙ[s m]` with `g(ℙ_0) = 0`,
  `g(ℙ_τ) = 1/2`.  The richer witness on `Bool × ℕ` with unbounded `u0` is
  `MFTrilemma.trilemma_setting_nondegenerate`.
-/

open MeasureTheory Filter Topology Set
open MFSmoothClarke MFNettingAtom MFTrilemma

namespace CheckSection2

/-! ## A generic Assumption-2.4-compliant exposure choice -/

lemma rightDeriv_unique {f : ℝ → ℝ} {D D' : ℝ} (h : HasRightDerivZero f D)
    (h' : HasRightDerivZero f D') : D = D' :=
  tendsto_nhds_unique h h'

/-! ## Theorem 2.5: a concrete instance of all hypotheses -/

/-- All hypotheses of `thm_2_5_smooth_imposs` are satisfied by: `Ω = Unit`, `ℙ_0 = ℙ_τ = δ_()`,
`τ(u) = u²` (`C = 1`, `q = 1`), `s ≡ 1`, `Π^gross_0(w) = -w`, `Π^gross_τ(w) = w`, exposures chosen
by `chooseW` (Assumption 2.4), a non-constant tape `(p_t, Q_t) = (t, t)`, and `𝒲_A = 0`,
`𝒲_B = 1`.  The theorem then yields `w_τ > 0` (sleeve 2 awakens). -/
theorem probe_thm_2_5_nonvacuous :
    0 < chooseW (netObjective (Measure.dirac ()) (fun w => w) (fun u : ℝ => u ^ 2)
      (fun _ : Unit => (1 : ℝ))) := by
  have hres := thm_2_5_smooth_imposs (Ω := Unit) (P0 := Measure.dirac ())
    (Pτ := Measure.dirac ()) (fun u : ℝ => u ^ 2) (contDiff_id.pow 2)
    (fun u => by positivity) (by simp) (by simp) (C := 1) (q := 1) one_pos zero_le_one
    (fun u hu => by
      rw [show u ^ 2 / u = u by field_simp, Real.rpow_one]
      have := abs_nonneg u; linarith [abs_nonneg u])
    (fun _ => (1 : ℝ)) (Integrable.of_finite) (Integrable.of_finite)
    (fun w => -w) (fun w => w) (-1) 1
    (HasRightDerivZero.of_hasDerivAt (hasDerivAt_neg 0))
    (HasRightDerivZero.of_hasDerivAt (hasDerivAt_id' 0)) ⟨by norm_num, by norm_num⟩
    (chooseW (netObjective (Measure.dirac ()) (fun w => -w) (fun _ => 0) (fun _ : Unit => (1 : ℝ))))
    (chooseW (netObjective (Measure.dirac ()) (fun w => w) (fun u : ℝ => u ^ 2)
      (fun _ : Unit => (1 : ℝ))))
    (profitSeeking_chooseW _) (profitSeeking_chooseW _)
    (fun _ _ q _ => q) (fun t _ => (t : ℝ)) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ t => ((t : ℝ), (t : ℝ))) (fun _ t => ((t : ℝ), (t : ℝ)))
    (fun ω t => by simp) (fun ω t => by simp)
    0 1 (fun _ => by norm_num)
  exact hres.2.2.2.2.2.1

/-! ## Theorem 2.6 necessity: hypotheses (R) + "locks the class" are jointly satisfiable -/

/-- The symmetric `L₁` fee `ḡ|u|`, written in the shape of `thm_2_6_L1_kink`. -/
noncomputable def tauL (gbar : ℝ) : ℝ → ℝ := fun u => gbar * |u| + (fun _ : ℝ => (0 : ℝ)) u

lemma tauL_convex {gbar : ℝ} (hg : 0 ≤ gbar) : ConvexOn ℝ univ (tauL gbar) := by
  have h1 : ConvexOn ℝ univ (fun u : ℝ => gbar • ‖u‖) := (convexOn_univ_norm (E := ℝ)).smul hg
  refine h1.congr ?_
  intro u _
  simp [tauL, Real.norm_eq_abs, smul_eq_mul]

lemma tauL_kink (gbar : ℝ) :
    derivWithin (tauL gbar) (Ioi 0) 0 = gbar ∧ derivWithin (tauL gbar) (Iio 0) 0 = -gbar :=
  thm_2_6_L1_kink gbar (σ := fun _ => (0 : ℝ)) (hasDerivAt_const _ _)

/-- A class sleeve on `Ω = Unit` with constant signal `σ`, `g = ḡ`, `Π^gross(w) = ḡ w`. -/
noncomputable def sleeveU (gbar σ : ℝ) (hσ : σ ≠ 0) :
    DormSleeve (Measure.dirac ()) (tauL gbar) where
  s := fun _ : Unit => σ
  Pig := fun w => gbar * w
  g := gbar
  δ0 := 1
  w := chooseW (netObjective (Measure.dirac ()) (fun w => gbar * w) (tauL gbar) (fun _ => σ))
  integrable_s := Integrable.of_finite
  mu_pos := by simp [abs_pos.mpr hσ]
  δ0_pos := one_pos
  integrable_plus := Integrable.of_finite
  integrable_minus := Integrable.of_finite
  hasDeriv := HasRightDerivZero.of_hasDerivAt (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul gbar)
  profitSeeking := profitSeeking_chooseW _

/-- With `τ = ḡ|·|` on `Ω = Unit`, the hypothesis of `thm_2_6_necessity` holds: for each sign the
sleeve `sleeveU ḡ (±1)` satisfies (R) and is locked (by `thm_2_6_sufficiency`), so the necessity
theorem is not vacuous. -/
theorem probe_thm_2_6_nonvacuous {gbar : ℝ} (hg : 0 < gbar) :
    ∀ σ ∈ ({1, -1} : Set ℝ), ∃ k : DormSleeve (Measure.dirac ()) (tauL gbar),
      (∀ᵐ ω ∂(Measure.dirac ()), 0 ≤ σ * k.s ω) ∧ k.g = gbar * k.mu ∧ k.w = 0 := by
  have hkink : Icc (-gbar) gbar ⊆
      Icc (derivWithin (tauL gbar) (Iio 0) 0) (derivWithin (tauL gbar) (Ioi 0) 0) := by
    rw [(tauL_kink gbar).1, (tauL_kink gbar).2]
  have hnn : ∀ u, 0 ≤ tauL gbar u := fun u => by
    simp only [tauL]; have := abs_nonneg u; positivity
  have h0 : tauL gbar 0 = 0 := by simp [tauL]
  intro σ hσ
  have hσ' : σ = 1 ∨ σ = -1 := by simpa using hσ
  have hσ0 : σ ≠ 0 := by rcases hσ' with rfl | rfl <;> norm_num
  have habs : |σ| = 1 := by rcases hσ' with rfl | rfl <;> norm_num
  have hmu : (sleeveU gbar σ hσ0).mu = 1 := by simp [sleeveU, DormSleeve.mu, habs]
  refine ⟨sleeveU gbar σ hσ0, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun _ => by simp only [sleeveU]; nlinarith [sq_nonneg σ]
  · rw [hmu]; simp [sleeveU]
  · refine (thm_2_6_sufficiency (tauL_convex hg.le) hnn h0 hg hkink _ ?_).2.2
    rw [hmu, div_one]; simp [sleeveU, abs_of_pos hg]

/-! ## Theorem 2.8: the re-encoded `Setting ℕ Bool` is inhabited -/

/-- Success probabilities `1/4` (baseline) and `1/2` (post-intervention). -/
noncomputable def qQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

lemma qQuarter_ne : qQuarter ≠ 0 := fun h => by
  have := congrArg Subtype.val h; norm_num [qQuarter] at this

/-- `x(n) = 3` if `n = 0`, else `-1`, so `E_{Geom(q)}[x] = 4q - 1`. -/
def xN (n : ℕ) : ℝ := if n = 0 then 3 else -1

lemma integral_xN (q : unitInterval) (hq : q ≠ 0) :
    ∫ n, xN n ∂(ProbabilityTheory.geometricMeasure q) = 4 * (q : ℝ) - 1 := by
  have hv : xN = fun n => 4 * ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) n - 1 := by
    funext n; by_cases h : n = 0 <;> norm_num [xN, h]
  rw [hv, integral_sub ((integrable_const _).indicator (measurableSet_singleton 0) |>.const_mul 4)
    (integrable_const _), integral_const_mul,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton 0),
    ProbabilityTheory.geometricMeasure_real_singleton hq]
  simp

/-- `g(ℙ) = E_ℙ[s · m]` with `s = vInst = ±1` and predicted unit return `m = s x / 2`. -/
noncomputable def gN (P : Measure ℕ) : ℝ := ∫ n, vInst n * (vInst n * xN n / 2) ∂P

lemma gN_geom (q : unitInterval) (hq : q ≠ 0) :
    gN (ProbabilityTheory.geometricMeasure q) = (4 * (q : ℝ) - 1) / 2 := by
  have h : (fun n => vInst n * (vInst n * xN n / 2)) = fun n => xN n / 2 := by
    funext n; simp only [vInst]; split_ifs <;> ring
  rw [gN, h, integral_div, integral_xN q hq]

/-- **Probe: the re-encoded Theorem 2.8 setting is inhabited on `Ω = ℕ`.** -/
noncomputable def probe_trilemma_setting_nat : Setting ℕ Bool where
  M := instMarket (ProbabilityTheory.geometricMeasure qQuarter)
    (ProbabilityTheory.geometricMeasure qHalf) (fun _ => (1 : ℝ)) measurable_const vInst gN
  hyp := by
    refine instMarket_hyp (measurable_of_countable _) (fun n => ?_) (fun _ => le_rfl)
      (fun h => ?_) ?_ ?_ ?_
    · unfold vInst; split_ifs <;> simp
    · rw [integral_const_mul, integral_vInst qHalf qHalf_ne]; simp [qHalf]
    · rw [gN_geom qQuarter qQuarter_ne]; norm_num [qQuarter]
    · rw [gN_geom qHalf qHalf_ne]; norm_num [qHalf]
    · rw [gN_geom qHalf qHalf_ne]; norm_num [qHalf]

/-- Consequence: on `ℕ` the bundled trilemma theorem has a non-trivial instance. -/
example := thm_2_8_trilemma probe_trilemma_setting_nat

end CheckSection2

#print axioms CheckSection2.probe_thm_2_5_nonvacuous
#print axioms CheckSection2.probe_thm_2_6_nonvacuous
#print axioms CheckSection2.probe_trilemma_setting_nat
