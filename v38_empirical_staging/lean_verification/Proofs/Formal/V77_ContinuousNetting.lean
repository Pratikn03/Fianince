import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# prop:cts_sing and thm:cts_ratio (ii) (Technical Appendix, continuous billing); class corollary

`α` is any measurable space (print: `[0,T]`), `dU` and `dX` are finite signed measures on it, `mass`
is the total variation, `|dU|` is `tv u`, `ν = dU/|dU|` is `dir u`, `ζ` is `dens x u`, `dX^⊥` is
`perp x u`.

* `lebesgue_decomp`, `netted_bill`: `|U + wX| = ∫ |ν + wζ| |dU| + |w| |X^⊥|`.
* `surviving_kink`, `one_sided_charge`: with random `U`, `X`, `C(w) = τ E[|U + wX| - |U|]` is convex,
  `∂C(0) = τ E ∫ ν ζ |dU| + τ E|X^⊥| [-1,1]`; one-sided derivatives.
* `share_halfwidth`, `share_mem`, `singular_saves_nothing`, `share_self`: the share `E|X^⊥|/E|X|` is in
  `[0,1]`, is one if `dX ⟂ dU` a.s. (then `C(w) = τ|w| E|X|` at every size), is zero for `X = U`.
* `class_singular`, `class_all`: which classes are locked, for one path.
* `play_comp`, `play_nested`: `P_k[P_h[f]] = P_{h+k}[f]` and nesting, for every sequence `f`.
* `idleVol_eq`, `lattice_ratio`, `lattice_to_printed`, `optimal_band_ratio`: the ratio case on a lattice.

Differences from print.
1. `dU`, `dX` are given as signed measures.  That a càdlàg path of finite variation is one, with
   `|X|_T` equal to the total variation of the measure, is not restated here.
2. The dates may be any measurable space.  The integrands are measurable for each path; print's
   optional versions are not needed because the expectation is taken path by path.  Measurability in
   `ω` of the bill increment at each size `w` is an explicit hypothesis (`hm`); `E|U| < ∞` is not needed.
3. The class corollary is for one deterministic path: strategies need not be adapted, and the gain
   density `a` is only measurable (bounded in `class_all`).  `class_singular` needs a book without
   jumps, as in the corrected statement.
4. The ratio case is for a target that is a simple symmetric random walk (an integer martingale with
   unit steps), integer half-widths and one bill per step, not for Brownian motion billed continuously.
   Here `E vol = (T - E(f_T-U_T)²)/(2h+1)` replaces `(σ²T - ...)/(2h)`, so the limit share is
   `(1 - (2k₁+1)/(2k₂+1))_+`; it tends to the printed `(1 - k₁/k₂)_+` as the lattice is refined.
   The passage from the walk to Brownian motion is not formalized.
5. Part (i) of thm:cts_ratio (Brownian books, lem:cts_corner) is not formalized.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace V77ContinuousNetting

section measures

variable {α : Type*} [MeasurableSpace α]

/-- Total variation `|s|` of a signed measure, as a real number (the bill at rate one). -/
noncomputable def mass (s : SignedMeasure α) : ℝ := s.totalVariation.real univ

lemma mass_nonneg (s : SignedMeasure α) : 0 ≤ mass s := measureReal_nonneg

lemma ofReal_add_ofReal_neg (r : ℝ) : ENNReal.ofReal r + ENNReal.ofReal (-r) = ENNReal.ofReal |r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
  · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]

variable {μ : Measure α} {s t : SignedMeasure α} {f : α → ℝ}

lemma totalVariation_decomp (hf : Measurable f) (hfi : Integrable f μ)
    (ht : t ⟂ᵥ μ.toENNRealVectorMeasure) (h : s = t + μ.withDensityᵥ f) :
    s.totalVariation = t.totalVariation + μ.withDensity fun x => ENNReal.ofReal |f x| := by
  rw [SignedMeasure.totalVariation,
    SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity hf hfi ht h]
  simp only [SignedMeasure.totalVariation]
  simp_rw [← ofReal_add_ofReal_neg]
  rw [show (fun x => ENNReal.ofReal (f x) + ENNReal.ofReal (-f x)) =
    (fun x => ENNReal.ofReal (f x)) + fun x => ENNReal.ofReal (-f x) from rfl,
    withDensity_add_left hf.ennreal_ofReal]
  abel

lemma mass_decomp (hf : Measurable f) (hfi : Integrable f μ)
    (ht : t ⟂ᵥ μ.toENNRealVectorMeasure) (h : s = t + μ.withDensityᵥ f) :
    mass s = mass t + ∫ x, |f x| ∂μ := by
  have hfin : (μ.withDensity fun x => ENNReal.ofReal |f x|) univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi.abs (Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal |f x|) := ⟨hfin.lt_top⟩
  rw [mass, totalVariation_decomp hf hfi ht h, measureReal_add_apply, mass]
  congr 1
  rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      hfi.abs.aestronglyMeasurable]

lemma mass_smul (w : ℝ) (s : SignedMeasure α) : mass (w • s) = |w| * mass s := by
  have key : ∀ (c : ℝ≥0) (s : SignedMeasure α), mass (c • s) = c * mass s := by
    intro c s
    rw [mass, SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_smul,
      JordanDecomposition.smul_posPart, JordanDecomposition.smul_negPart, ← smul_add, mass,
      SignedMeasure.totalVariation, measureReal_nnreal_smul_apply]
  rcases le_total 0 w with h | h
  · have := key ⟨w, h⟩ s
    rw [abs_of_nonneg h]; exact this
  · have := key ⟨-w, neg_nonneg.2 h⟩ s
    rw [abs_of_nonpos h, ← show mass (-(w • s)) = mass (w • s) by
      rw [mass, SignedMeasure.totalVariation_neg]; rfl]
    have e : -(w • s) = (⟨-w, neg_nonneg.2 h⟩ : ℝ≥0) • s := by
      ext i hi
      change -(w * s i) = -w * s i
      ring
    rw [e]; exact this

/-- `|dU|`. -/
noncomputable abbrev tv (u : SignedMeasure α) : Measure α := u.totalVariation

/-- `ν = dU/|dU|`. -/
noncomputable def dir (u : SignedMeasure α) : α → ℝ := u.rnDeriv (tv u)

/-- `ζ`, the density of `dX` with respect to `|dU|`. -/
noncomputable def dens (x u : SignedMeasure α) : α → ℝ := x.rnDeriv (tv u)

/-- `dX^⊥`, the part of `dX` singular to `|dU|`. -/
noncomputable def perp (x u : SignedMeasure α) : SignedMeasure α := x.singularPart (tv u)

lemma u_eq (u : SignedMeasure α) : (tv u).withDensityᵥ (dir u) = u := by
  refine (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq u (tv u)).1 ?_
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]

/-- The Lebesgue decomposition `dX = ζ |dU| + dX^⊥`, `dX^⊥ ⟂ |dU|`. -/
theorem lebesgue_decomp (x u : SignedMeasure α) :
    x = perp x u + (tv u).withDensityᵥ (dens x u) ∧ (perp x u).totalVariation ⟂ₘ tv u := by
  refine ⟨(SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := x) (μ := tv u)).symm, ?_⟩
  have := SignedMeasure.mutuallySingular_singularPart x (tv u)
  rwa [SignedMeasure.mutuallySingular_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at this

lemma perp_sing (x u : SignedMeasure α) : perp x u ⟂ᵥ (tv u).toENNRealVectorMeasure :=
  SignedMeasure.mutuallySingular_singularPart x (tv u)

lemma dir_meas (u : SignedMeasure α) : Measurable (dir u) := SignedMeasure.measurable_rnDeriv _ _
lemma dir_int (u : SignedMeasure α) : Integrable (dir u) (tv u) :=
  SignedMeasure.integrable_rnDeriv _ _
lemma dens_meas (x u : SignedMeasure α) : Measurable (dens x u) :=
  SignedMeasure.measurable_rnDeriv _ _
lemma dens_int (x u : SignedMeasure α) : Integrable (dens x u) (tv u) :=
  SignedMeasure.integrable_rnDeriv _ _

/-- `|ν| = 1`, `|dU|`-almost everywhere. -/
lemma abs_dir (u : SignedMeasure α) : ∀ᵐ t ∂(tv u), |dir u t| = 1 := by
  have h := totalVariation_decomp (dir_meas u) (dir_int u)
    (VectorMeasure.MutuallySingular.zero_left (M := ℝ)) (by rw [zero_add, u_eq u])
  rw [SignedMeasure.totalVariation_zero, zero_add] at h
  have h1 : (tv u).withDensity (fun t => ENNReal.ofReal |dir u t|) = (tv u).withDensity 1 := by
    rw [withDensity_one]; exact h.symm
  have h2 := (withDensity_eq_iff (dir_meas u).norm.ennreal_ofReal.aemeasurable
    aemeasurable_const (by
      have h3 := congrArg (fun m : Measure α => m univ) h
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
      exact h3 ▸ measure_ne_top (tv u) univ)).1 h1
  filter_upwards [h2] with t ht
  have : ENNReal.ofReal |dir u t| = 1 := ht
  exact ENNReal.ofReal_eq_one.1 this

/-- **The netted bill.** `|U + wX| = ∫ |ν + wζ| |dU| + |w| |X^⊥|`. -/
theorem netted_bill (u x : SignedMeasure α) (w : ℝ) :
    mass (u + w • x) = ∫ t, |dir u t + w * dens x u t| ∂(tv u) + |w| * mass (perp x u) := by
  have h1 : u + w • x =
      w • perp x u + (tv u).withDensityᵥ (fun t => dir u t + w * dens x u t) := by
    have e : (tv u).withDensityᵥ (fun t => dir u t + w * dens x u t) =
        (tv u).withDensityᵥ (dir u) + w • (tv u).withDensityᵥ (dens x u) := by
      rw [← withDensityᵥ_smul, ← withDensityᵥ_add (dir_int u) ((dens_int x u).smul w)]; rfl
    rw [e, u_eq]
    conv_lhs => rw [(lebesgue_decomp x u).1]
    rw [smul_add]; abel
  rw [mass_decomp (f := fun t => dir u t + w * dens x u t) ((dir_meas u).add ((dens_meas x u).const_mul w))
    ((dir_int u).add ((dens_int x u).const_mul w)) ((perp_sing x u).smul_left w) h1, mass_smul]
  ring

/-- `|X| = ∫ |ζ| |dU| + |X^⊥|`. -/
theorem mass_split (u x : SignedMeasure α) :
    mass x = ∫ t, |dens x u t| ∂(tv u) + mass (perp x u) := by
  rw [mass_decomp (dens_meas x u) (dens_int x u) (perp_sing x u) (lebesgue_decomp x u).1, add_comm]

lemma mass_perp_le (u x : SignedMeasure α) : mass (perp x u) ≤ mass x := by
  rw [mass_split u x]
  have : 0 ≤ ∫ t, |dens x u t| ∂(tv u) := integral_nonneg fun _ => abs_nonneg _
  linarith

/-- The common-trading term `∫ ν ζ |dU|`. -/
noncomputable def drift (u x : SignedMeasure α) : ℝ := ∫ t, dir u t * dens x u t ∂(tv u)

/-- Increment of the bill, `|U + wX| - |U|`. -/
noncomputable def incr (u x : SignedMeasure α) (w : ℝ) : ℝ := mass (u + w • x) - mass u

lemma abs_int (u x : SignedMeasure α) (w : ℝ) :
    Integrable (fun t => |dir u t + w * dens x u t|) (tv u) :=
  ((dir_int u).add ((dens_int x u).const_mul w)).abs

lemma prod_int (u x : SignedMeasure α) : Integrable (fun t => dir u t * dens x u t) (tv u) := by
  refine (dens_int x u).bdd_mul (dir_meas u).aestronglyMeasurable (c := 1) ?_
  filter_upwards [abs_dir u] with t ht; rw [Real.norm_eq_abs, ht]

lemma incr_eq (u x : SignedMeasure α) (w : ℝ) :
    incr u x w = ∫ t, (|dir u t + w * dens x u t| - |dir u t|) ∂(tv u) +
      |w| * mass (perp x u) := by
  have h0 := netted_bill u x 0
  simp only [zero_smul, add_zero, zero_mul, abs_zero] at h0
  rw [incr, netted_bill, h0, integral_sub (abs_int u x w) (dir_int u).abs]; ring

lemma abs_incr_le (u x : SignedMeasure α) (w : ℝ) : |incr u x w| ≤ |w| * mass x := by
  have h : |∫ t, (|dir u t + w * dens x u t| - |dir u t|) ∂(tv u)| ≤
      |w| * ∫ t, |dens x u t| ∂(tv u) := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) ((dens_int x u).abs.const_mul _)
      (Eventually.of_forall fun t => ?_))
    have := abs_abs_sub_abs_le_abs_sub (dir u t + w * dens x u t) (dir u t)
    rwa [add_sub_cancel_left, abs_mul] at this
  rw [incr_eq, mass_split u x, mul_add]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [abs_mul, abs_abs, abs_of_nonneg (mass_nonneg _)]

/-- Pathwise: the increment is differentiable at `0` up to the kink `|w| |X^⊥|`. -/
lemma incr_tendsto (u x : SignedMeasure α) :
    Tendsto (fun w => (incr u x w - |w| * mass (perp x u)) / w) (𝓝[≠] 0) (𝓝 (drift u x)) := by
  have e : ∀ w, (incr u x w - |w| * mass (perp x u)) / w =
      ∫ t, (|dir u t + w * dens x u t| - |dir u t|) / w ∂(tv u) := by
    intro w; rw [incr_eq, add_sub_cancel_right, integral_div]
  simp_rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |dens x u t|)
    (Eventually.of_forall fun w => ?_) ?_ (dens_int x u).abs ?_
  · exact (((dir_meas u).add ((dens_meas x u).const_mul w)).norm.sub
      (dir_meas u).norm |>.div_const w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    refine Eventually.of_forall fun t => ?_
    have hw : w ≠ 0 := hw
    have := abs_abs_sub_abs_le_abs_sub (dir u t + w * dens x u t) (dir u t)
    rw [add_sub_cancel_left, abs_mul] at this
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hw)]
    exact this.trans_eq (mul_comm _ _)
  · filter_upwards [abs_dir u] with t ht
    refine tendsto_const_nhds.congr' ?_
    have hc : ContinuousAt (fun w : ℝ => |w * dens x u t|) 0 := by fun_prop
    have : ∀ᶠ w in 𝓝[≠] (0 : ℝ), |w * dens x u t| < 1 :=
      (hc.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
    filter_upwards [this, self_mem_nhdsWithin] with w h1 hw
    have hw : w ≠ 0 := hw
    rw [eq_div_iff hw, ht]
    rw [abs_lt] at h1
    rcases eq_or_eq_neg_of_abs_eq ht with h | h
    · rw [h, abs_of_nonneg (by linarith)]; ring
    · rw [h, abs_of_nonpos (by linarith)]; ring

lemma incr_convex (u x : SignedMeasure α) : ConvexOn ℝ univ (incr u x) := by
  refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
  have h0 := netted_bill u x 0
  simp only [smul_eq_mul, incr]
  rw [netted_bill u x (p * a + q * b), netted_bill u x a, netted_bill u x b]
  have h1 : ∫ t, |dir u t + (p * a + q * b) * dens x u t| ∂(tv u) ≤
      p * ∫ t, |dir u t + a * dens x u t| ∂(tv u) + q * ∫ t, |dir u t + b * dens x u t| ∂(tv u) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((abs_int u x a).const_mul p) ((abs_int u x b).const_mul q)]
    refine integral_mono (abs_int u x _)
      (((abs_int u x a).const_mul p).add ((abs_int u x b).const_mul q)) fun t => ?_
    have : dir u t + (p * a + q * b) * dens x u t =
        p * (dir u t + a * dens x u t) + q * (dir u t + b * dens x u t) := by
      linear_combination (-(dir u t)) * hpq
    simp only [this]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  have h2 : |p * a + q * b| ≤ p * |a| + q * |b| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  have h3 := mul_le_mul_of_nonneg_right h2 (mass_nonneg (perp x u))
  have h4 : p * mass u + q * mass u = mass u := by rw [← add_mul, hpq, one_mul]
  nlinarith

/-- If `dX ⟂ |dU|`, all of `dX` is the singular part. -/
lemma perp_of_singular {u x : SignedMeasure α} (h : x.totalVariation ⟂ₘ tv u) : perp x u = x := by
  have h' : x ⟂ᵥ (tv u).toENNRealVectorMeasure := by
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  refine (SignedMeasure.eq_singularPart x (0 : α → ℝ) h' ?_).symm
  rw [withDensityᵥ_zero, add_zero]

/-- The singular part of `dU` with respect to `|dU|` is zero. -/
lemma perp_self (u : SignedMeasure α) : perp u u = 0 := by
  refine (SignedMeasure.eq_singularPart 0 (dir u) VectorMeasure.MutuallySingular.zero_left ?_).symm
  rw [zero_add, u_eq]

lemma mass_zero : mass (0 : SignedMeasure α) = 0 := by
  rw [mass, SignedMeasure.totalVariation_zero]; simp

/-- Pathwise: a strategy that never trades with the book is billed in full at every size. -/
lemma incr_of_singular {u x : SignedMeasure α} (h : x.totalVariation ⟂ₘ tv u) (w : ℝ) :
    incr u x w = |w| * mass x := by
  have h' : x ⟂ᵥ (tv u).toENNRealVectorMeasure := by
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  have h1 := mass_decomp (dir_meas u) (dir_int u) (h'.smul_left w) (s := u + w • x)
    (by rw [u_eq, add_comm])
  have h2 := mass_decomp (dir_meas u) (dir_int u) VectorMeasure.MutuallySingular.zero_left (s := u)
    (by rw [zero_add, u_eq])
  rw [mass_zero, zero_add] at h2
  rw [incr, h1, h2, mass_smul]; ring

end measures

/-! ### Subdifferential of a convex function with a kink at zero -/

lemma kink_half {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h0 : f 0 = 0) {D K : ℝ}
    (h : Tendsto (fun w => (f w - |w| * K) / w) (𝓝[≠] 0) (𝓝 D)) {w : ℝ} (hw : 0 < w) :
    w * (D + K) ≤ f w := by
  have h1 : Tendsto (fun t : ℝ => t * w) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t * w) (𝓝 0) (𝓝 (0 * w)) := tendsto_id.mul_const w
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (mul_pos ht hw).ne'
  have h2 : D ≤ f w / w - K := by
    refine le_of_tendsto (h.comp h1) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hc := hf.2 (mem_univ w) (mem_univ 0) ht.1.le (sub_nonneg.2 ht.2.le) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, h0] at hc
    have ht0 : 0 < t * w := mul_pos ht.1 hw
    simp only [Function.comp]
    rw [abs_of_pos ht0, sub_div, mul_div_cancel_left₀ _ ht0.ne']
    have : f (t * w) / (t * w) ≤ f w / w := by
      rw [div_le_div_iff₀ ht0 hw]; nlinarith
    linarith
  have h3 : D + K ≤ f w / w := by linarith
  rw [le_div_iff₀ hw] at h3; linarith

/-- Convex, zero at zero, differentiable at zero up to `K|w|`: the subdifferential at zero is
`[D-K, D+K]`. -/
theorem kink_subdifferential {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h0 : f 0 = 0) {D K : ℝ}
    (h : Tendsto (fun w => (f w - |w| * K) / w) (𝓝[≠] 0) (𝓝 D)) :
    {g : ℝ | ∀ w, g * w ≤ f w} = Icc (D - K) (D + K) := by
  have hneg : Tendsto (fun w => (f (-w) - |w| * K) / w) (𝓝[≠] 0) (𝓝 (-D)) := by
    have hn : Tendsto (fun w : ℝ => -w) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_neg (G := ℝ)).tendsto 0
        rw [neg_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using neg_ne_zero.2 hw
    refine ((h.comp hn).neg).congr fun w => ?_
    simp only [Function.comp, abs_neg, div_neg, neg_neg]
  have hf' : ConvexOn ℝ univ fun w => f (-w) := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    have := hf.2 (mem_univ (-a)) (mem_univ (-b)) hp hq hpq
    simp only [smul_eq_mul] at this ⊢
    rwa [show -(p * a + q * b) = p * -a + q * -b by ring]
  ext g
  simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · intro hg
    constructor
    · have : -g - K ≤ -D := by
        refine ge_of_tendsto (hneg.mono_left (nhdsWithin_mono 0
          (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun w hw => ne_of_gt hw))) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw : 0 < w := hw
        rw [abs_of_pos hw, le_div_iff₀ hw]; linarith [hg (-w)]
      linarith
    · have : g - K ≤ D := by
        refine ge_of_tendsto (h.mono_left (nhdsWithin_mono 0
          (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun w hw => ne_of_gt hw))) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw : 0 < w := hw
        rw [abs_of_pos hw, le_div_iff₀ hw]; linarith [hg w]
      linarith
  · rintro ⟨h1, h2⟩ w
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have := kink_half hf' (by simpa using h0) hneg (neg_pos.2 hw)
      rw [neg_neg] at this
      nlinarith
    · rw [mul_zero, h0]
    · have := kink_half hf h0 h hw
      nlinarith

/-! ### Random book and strategy -/

section random

variable {α Ω : Type*} [MeasurableSpace α] {m0 : MeasurableSpace Ω} (P : Measure Ω)
  (u x : Ω → SignedMeasure α) (τ : ℝ)

/-- `C(w) = τ E[|U + wX|_T - |U|_T]`. -/
noncomputable def charge (w : ℝ) : ℝ := τ * ∫ ω, incr (u ω) (x ω) w ∂P

/-- `E|X|_T`. -/
noncomputable def meanVol : ℝ := ∫ ω, mass (x ω) ∂P

/-- `E|X^⊥|_T`. -/
noncomputable def meanPerp : ℝ := ∫ ω, mass (perp (x ω) (u ω)) ∂P

/-- The share `ς = E|X^⊥|_T / E|X|_T` of the stand-alone deadband that survives netting. -/
noncomputable def share : ℝ := meanPerp P u x / meanVol P x

variable {P u x τ}

lemma perp_aesm (hm : ∀ w, AEStronglyMeasurable (fun ω => incr (u ω) (x ω) w) P) :
    AEStronglyMeasurable (fun ω => mass (perp (x ω) (u ω))) P := by
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp; positivity⟩
  have hs' : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.neg (G := ℝ),
      Eventually.of_forall fun n => by simp; positivity⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) ω =>
    (incr (u ω) (x ω) (1 / ((n : ℝ) + 1)) + incr (u ω) (x ω) (-(1 / ((n : ℝ) + 1)))) /
      (2 * (1 / ((n : ℝ) + 1))))
    (fun n => by simp_rw [div_eq_mul_inv]; exact ((hm _).add (hm _)).mul_const _) (Eventually.of_forall fun ω => ?_)
  have h1 := (incr_tendsto (u ω) (x ω)).comp hs
  have h2 := (incr_tendsto (u ω) (x ω)).comp hs'
  have h3 := (((h1.sub h2).div_const 2).add_const (mass (perp (x ω) (u ω))))
  rw [sub_self, zero_div, zero_add] at h3
  refine h3.congr fun n => ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [Function.comp, abs_neg, abs_of_pos hn]
  field_simp
  ring

lemma perp_integrable (hx : Integrable (fun ω => mass (x ω)) P)
    (hm : ∀ w, AEStronglyMeasurable (fun ω => incr (u ω) (x ω) w) P) :
    Integrable (fun ω => mass (perp (x ω) (u ω))) P :=
  hx.mono' (perp_aesm hm) (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _)]; exact mass_perp_le _ _)

lemma incr_integrable (hx : Integrable (fun ω => mass (x ω)) P)
    (hm : ∀ w, AEStronglyMeasurable (fun ω => incr (u ω) (x ω) w) P) (w : ℝ) :
    Integrable (fun ω => incr (u ω) (x ω) w) P :=
  (hx.const_mul |w|).mono' (hm w) (Eventually.of_forall fun _ => abs_incr_le _ _ w)

/-- **Proposition `cts_sing`.** `U` held fixed, `E|X|_T < ∞`.  The charge `C` is convex; after
the kink `τ|w| E|X^⊥|_T` is removed it is differentiable at `0` with derivative `τ E ∫ ν ζ |dU|`; and
`∂C(0) = τ E ∫ ν ζ |dU| + τ E|X^⊥|_T [-1,1]`. -/
theorem surviving_kink (hτ : 0 ≤ τ) (hx : Integrable (fun ω => mass (x ω)) P)
    (hm : ∀ w, AEStronglyMeasurable (fun ω => incr (u ω) (x ω) w) P) :
    ConvexOn ℝ univ (charge P u x τ) ∧
    HasDerivAt (fun w => charge P u x τ w - |w| * (τ * meanPerp P u x))
      (τ * ∫ ω, drift (u ω) (x ω) ∂P) 0 ∧
    {g : ℝ | ∀ w, g * w ≤ charge P u x τ w} =
      Icc (τ * ∫ ω, drift (u ω) (x ω) ∂P - τ * meanPerp P u x)
        (τ * ∫ ω, drift (u ω) (x ω) ∂P + τ * meanPerp P u x) := by
  have hconv : ConvexOn ℝ univ (charge P u x τ) := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    simp only [charge, smul_eq_mul]
    have : ∫ ω, incr (u ω) (x ω) (p * a + q * b) ∂P ≤
        p * ∫ ω, incr (u ω) (x ω) a ∂P + q * ∫ ω, incr (u ω) (x ω) b ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((incr_integrable hx hm a).const_mul p) ((incr_integrable hx hm b).const_mul q)]
      exact integral_mono (incr_integrable hx hm _) (((incr_integrable hx hm a).const_mul p).add
        ((incr_integrable hx hm b).const_mul q)) fun ω =>
        (incr_convex (u ω) (x ω)).2 (mem_univ a) (mem_univ b) hp hq hpq
    nlinarith
  have hlim : Tendsto (fun w => (charge P u x τ w - |w| * (τ * meanPerp P u x)) / w) (𝓝[≠] 0)
      (𝓝 (τ * ∫ ω, drift (u ω) (x ω) ∂P)) := by
    have e : ∀ w, (charge P u x τ w - |w| * (τ * meanPerp P u x)) / w =
        τ * ∫ ω, (incr (u ω) (x ω) w - |w| * mass (perp (x ω) (u ω))) / w ∂P := by
      intro w
      rw [integral_div, integral_sub (incr_integrable hx hm w)
        ((perp_integrable hx hm).const_mul _), integral_const_mul, charge, meanPerp]
      ring
    simp_rw [e]
    refine Tendsto.const_mul τ (tendsto_integral_filter_of_dominated_convergence
      (fun ω => 2 * mass (x ω)) (Eventually.of_forall fun w => ?_) ?_ (hx.const_mul 2)
      (Eventually.of_forall fun ω => incr_tendsto (u ω) (x ω)))
    · simp_rw [div_eq_mul_inv]; exact ((hm w).sub ((perp_aesm hm).const_mul _)).mul_const _
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw : w ≠ 0 := hw
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hw)]
      refine (abs_sub _ _).trans ?_
      have h1 := abs_incr_le (u ω) (x ω) w
      have h2 : |(|w| * mass (perp (x ω) (u ω)))| ≤ |w| * mass (x ω) := by
        rw [abs_mul, abs_abs, abs_of_nonneg (mass_nonneg _)]
        exact mul_le_mul_of_nonneg_left (mass_perp_le _ _) (abs_nonneg _)
      linarith
  have h0 : charge P u x τ 0 = 0 := by simp [charge, incr]
  refine ⟨hconv, ?_, kink_subdifferential hconv h0 hlim⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr fun w => ?_
  rw [slope_def_field, h0]; simp

/-- The one-sided derivatives of the charge at size zero. -/
theorem one_sided_charge (hτ : 0 ≤ τ) (hx : Integrable (fun ω => mass (x ω)) P)
    (hm : ∀ w, AEStronglyMeasurable (fun ω => incr (u ω) (x ω) w) P) :
    HasDerivWithinAt (charge P u x τ)
      (τ * ∫ ω, drift (u ω) (x ω) ∂P + τ * meanPerp P u x) (Ici 0) 0 ∧
    HasDerivWithinAt (charge P u x τ)
      (τ * ∫ ω, drift (u ω) (x ω) ∂P - τ * meanPerp P u x) (Iic 0) 0 := by
  have h := (surviving_kink hτ hx hm).2.1
  set K := τ * meanPerp P u x
  have hl : HasDerivAt (fun w : ℝ => w * K) K 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const K
  constructor
  · refine ((h.add hl).hasDerivWithinAt (s := Ici 0)).congr (fun w hw => ?_) ?_
    · simp [abs_of_nonneg (show (0 : ℝ) ≤ w from hw)]
    · simp
  · refine ((h.sub hl).hasDerivWithinAt (s := Iic 0)).congr (fun w hw => ?_) ?_
    · simp [abs_of_nonpos (show w ≤ (0 : ℝ) from hw)]
    · simp

/-- The half-width of the netted deadband is the share `ς` of the stand-alone one, `τ E|X|_T`. -/
theorem share_halfwidth (hX : meanVol P x ≠ 0) :
    τ * meanPerp P u x = share P u x * (τ * meanVol P x) := by
  rw [share]; field_simp

theorem share_mem (hx : Integrable (fun ω => mass (x ω)) P)
    (hm : ∀ w, AEStronglyMeasurable (fun ω => incr (u ω) (x ω) w) P) :
    share P u x ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ meanPerp P u x := integral_nonneg fun _ => mass_nonneg _
  have h1 : meanPerp P u x ≤ meanVol P x :=
    integral_mono (perp_integrable hx hm) hx fun _ => mass_perp_le _ _
  exact ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1)⟩

/-- **Proposition `cts_sing`, last sentence.** If `dX ⟂ dU` a.s., netting saves nothing at any
size, and the share is one. -/
theorem singular_saves_nothing
    (h : ∀ᵐ ω ∂P, (x ω).totalVariation ⟂ₘ (u ω).totalVariation) :
    (∀ w, charge P u x τ w = τ * |w| * meanVol P x) ∧
      (meanVol P x ≠ 0 → share P u x = 1) := by
  constructor
  · intro w
    rw [charge, meanVol, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun ω hω => incr_of_singular hω w)
  · intro hX
    have : meanPerp P u x = meanVol P x :=
      integral_congr_ae (h.mono fun ω hω => by simp only [perp_of_singular hω])
    rw [share, this, div_self hX]

/-- **`X = U`.** The share is zero: the deadband is gone although the book trades. -/
theorem share_self : meanPerp P u u = 0 ∧ share P u u = 0 := by
  have : meanPerp P u u = 0 := by simp [meanPerp, perp_self, mass_zero]
  exact ⟨this, by rw [share, this, zero_div]⟩

end random

/-! ### Which classes are locked (Corollary `class`, one path) -/

section classes

variable {α : Type*} [MeasurableSpace α]

/-- `∫ a dX` for a signed measure. -/
noncomputable def sInt (a : α → ℝ) (x : SignedMeasure α) : ℝ :=
  ∫ t, a t ∂x.toJordanDecomposition.posPart - ∫ t, a t ∂x.toJordanDecomposition.negPart

variable {a : α → ℝ} {R τ : ℝ}

lemma a_int (ha : Measurable a) (hb : ∀ t, |a t| ≤ R) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable a μ := Integrable.of_bound ha.aestronglyMeasurable R (Eventually.of_forall hb)

lemma sInt_neg (x : SignedMeasure α) : sInt a (-x) = -sInt a x := by
  simp [sInt, SignedMeasure.toJordanDecomposition_neg]

lemma sInt_decomp (ha : Measurable a) (hb : ∀ t, |a t| ≤ R) {μ : Measure α} {s t : SignedMeasure α}
    {f : α → ℝ} (hf : Measurable f) (hfi : Integrable f μ)
    (ht : t ⟂ᵥ μ.toENNRealVectorMeasure) (h : s = t + μ.withDensityᵥ f) :
    sInt a s = sInt a t + ∫ y, a y * f y ∂μ := by
  have := isFiniteMeasure_withDensity_ofReal hfi.2
  have := isFiniteMeasure_withDensity_ofReal hfi.neg.2
  have i1 : ∀ g : α → ℝ, Measurable g → ∫ y, a y ∂μ.withDensity (fun y => ENNReal.ofReal (g y)) =
      ∫ y, max (g y) 0 * a y ∂μ := by
    intro g hg
    rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal']
  have j1 : ∀ g : α → ℝ, Integrable g μ → Integrable (fun y => max (g y) 0 * a y) μ := by
    intro g hg
    simp_rw [mul_comm _ (a _)]
    exact hg.pos_part.bdd_mul ha.aestronglyMeasurable (c := R) (Eventually.of_forall hb)
  rw [sInt, SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity hf hfi ht h]
  simp only
  have i2 := i1 (fun y => -f y) hf.neg
  have k1 : Integrable a (μ.withDensity fun y => ENNReal.ofReal (-f y)) := by
    have : IsFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal (-f y)) :=
      isFiniteMeasure_withDensity_ofReal hfi.neg.2
    exact a_int ha hb _
  rw [integral_add_measure (a_int ha hb _) (a_int ha hb _), integral_add_measure (a_int ha hb _) k1,
    i1 f hf, i2, sInt]
  have : ∫ y, a y * f y ∂μ = ∫ y, max (f y) 0 * a y ∂μ - ∫ y, max (-f y) 0 * a y ∂μ := by
    rw [← integral_sub (j1 f hfi) (j1 (fun y => -f y) hfi.neg)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [this]; ring

lemma sInt_le (hb : ∀ t, |a t| ≤ τ) (x : SignedMeasure α) :
    sInt a x ≤ τ * mass x := by
  have h1 : ∀ (μ : Measure α) [IsFiniteMeasure μ], |∫ t, a t ∂μ| ≤ τ * μ.real univ := by
    intro μ _
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := a) (C := τ) (Eventually.of_forall hb)
    exact this
  rw [mass, SignedMeasure.totalVariation, measureReal_add_apply, sInt]
  have h2 := (abs_le.1 (h1 x.toJordanDecomposition.posPart)).2
  have h3 := (abs_le.1 (h1 x.toJordanDecomposition.negPart)).1
  linarith

/-- The unit trade at the date `t`. -/
noncomputable def pt (t : α) : SignedMeasure α :=
  JordanDecomposition.toSignedMeasure ⟨Measure.dirac t, 0, Measure.MutuallySingular.zero_right⟩

lemma pt_jordan (t : α) : (pt t).toJordanDecomposition =
    ⟨Measure.dirac t, 0, Measure.MutuallySingular.zero_right⟩ :=
  JordanDecomposition.toJordanDecomposition_toSignedMeasure _

lemma mass_neg (s : SignedMeasure α) : mass (-s) = mass s := by
  rw [mass, SignedMeasure.totalVariation_neg]; rfl

lemma mass_pt (t : α) : mass (pt t) = 1 := by
  rw [mass, SignedMeasure.totalVariation, pt_jordan]; simp

lemma sInt_pt (ha : Measurable a) (t : α) : sInt a (pt t) = a t := by
  rw [sInt, pt_jordan]; simp [integral_dirac' _ _ ha.stronglyMeasurable]

/-- Expected gain at the margin at most the marginal charge, `∫ a dX ≤ τ(∫ ν ζ |dU| + |X^⊥|)`: the
lock under netted billing for one path. -/
def NetLocked (a : α → ℝ) (τ : ℝ) (u x : SignedMeasure α) : Prop :=
  sInt a x ≤ τ * (drift u x + mass (perp x u))

lemma net_of_singular {u x : SignedMeasure α} (h : x.totalVariation ⟂ₘ tv u) :
    drift u x + mass (perp x u) = mass x := by
  have h1 := mass_split u x
  rw [perp_of_singular h] at h1 ⊢
  have h2 : ∫ t, |dens x u t| ∂(tv u) = 0 := by linarith
  have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (dens_int x u).abs).1 h2
  have : drift u x = 0 := integral_eq_zero_of_ae (h3.mono fun t ht => by
    have : dens x u t = 0 := abs_eq_zero.1 ht
    simp [this])
  rw [this, zero_add]

/-- **(i)** If the book has no jumps, all strategies singular to it are locked iff `|a| ≤ τ`
everywhere: the condition for separate billing. -/
theorem class_singular [MeasurableSingletonClass α] (ha : Measurable a)
    {u : SignedMeasure α} (hu : ∀ t, tv u {t} = 0) :
    (∀ x : SignedMeasure α, x.totalVariation ⟂ₘ tv u → NetLocked a τ u x) ↔ ∀ t, |a t| ≤ τ := by
  constructor
  · intro h t
    have hs : (pt t).totalVariation ⟂ₘ tv u := by
      rw [SignedMeasure.totalVariation, pt_jordan]
      refine ⟨{t}ᶜ, (measurableSet_singleton t).compl, by simp, by simpa using hu t⟩
    have hs' : (-pt t).totalVariation ⟂ₘ tv u := by rwa [SignedMeasure.totalVariation_neg]
    have h1 := h _ hs; have h2 := h _ hs'
    rw [NetLocked, net_of_singular hs, sInt_pt ha, mass_pt, mul_one] at h1
    rw [NetLocked, net_of_singular hs', sInt_neg, sInt_pt ha, mass_neg, mass_pt, mul_one] at h2
    rw [abs_le]; constructor <;> linarith
  · intro h x hx
    rw [NetLocked, net_of_singular hx]; exact sInt_le h x

lemma net_le_mass (u x : SignedMeasure α) : drift u x + mass (perp x u) ≤ mass x := by
  rw [mass_split u x]
  have : drift u x ≤ ∫ t, |dens x u t| ∂(tv u) := by
    refine integral_mono_ae (prod_int u x) (dens_int x u).abs ?_
    filter_upwards [abs_dir u] with t ht
    calc _ ≤ |dir u t * dens x u t| := le_abs_self _
      _ = _ := by rw [abs_mul, ht, one_mul]
  linarith

/-- **(ii)** All strategies are locked under netted billing iff `|a| ≤ τ` everywhere and `a = τν`,
`|dU|`-almost everywhere. -/
theorem class_all (hτ : 0 ≤ τ) (ha : Measurable a) (hb : ∀ t, |a t| ≤ R) {u : SignedMeasure α} :
    (∀ x : SignedMeasure α, NetLocked a τ u x) ↔
      (∀ t, |a t| ≤ τ) ∧ ∀ᵐ t ∂(tv u), a t = τ * dir u t := by
  constructor
  · intro h
    have hbd : ∀ t, |a t| ≤ τ := by
      intro t
      have h1 := (h (pt t)).trans (mul_le_mul_of_nonneg_left (net_le_mass _ _) hτ)
      have h2 := (h (-pt t)).trans (mul_le_mul_of_nonneg_left (net_le_mass _ _) hτ)
      rw [sInt_pt ha, mass_pt, mul_one] at h1
      rw [sInt_neg, sInt_pt ha, mass_neg, mass_pt, mul_one] at h2
      rw [abs_le]; constructor <;> linarith
    refine ⟨hbd, ?_⟩
    -- trades `ξ |dU|`
    have key : ∀ ξ : α → ℝ, Measurable ξ → Integrable ξ (tv u) →
        ∫ t, a t * ξ t ∂(tv u) ≤ τ * ∫ t, dir u t * ξ t ∂(tv u) := by
      intro ξ hξ hξi
      set x := (tv u).withDensityᵥ ξ with hx
      have hx0 : x = 0 + (tv u).withDensityᵥ ξ := by rw [zero_add]
      have hp : perp x u = 0 := (SignedMeasure.eq_singularPart (s := x) 0 ξ
        VectorMeasure.MutuallySingular.zero_left hx0).symm
      have hd : dens x u =ᵐ[tv u] ξ :=
        SignedMeasure.eq_rnDeriv 0 ξ hξi VectorMeasure.MutuallySingular.zero_left hx0 |>.symm
      have h1 := h x
      have h0 : sInt a (0 : SignedMeasure α) = 0 := by
        simp [sInt, SignedMeasure.toJordanDecomposition_zero]
      rw [NetLocked, sInt_decomp ha hb hξ hξi VectorMeasure.MutuallySingular.zero_left hx0, hp,
        mass_zero, h0, zero_add, add_zero] at h1
      refine h1.trans_eq ?_
      congr 1
      exact integral_congr_ae (hd.mono fun t ht => by simp only [ht])
    set g : α → ℝ := fun t => a t - τ * dir u t with hg
    have hgm : Measurable g := ha.sub ((dir_meas u).const_mul τ)
    have hgb : ∀ᵐ t ∂(tv u), ‖g t‖ ≤ 2 * τ := by
      filter_upwards [abs_dir u] with t ht
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ht, abs_of_nonneg hτ]; linarith [hbd t]
    have hgi : Integrable g (tv u) := Integrable.of_bound hgm.aestronglyMeasurable _ hgb
    have hgg : Integrable (fun t => g t * g t) (tv u) := hgi.bdd_mul hgm.aestronglyMeasurable hgb
    have h1 := key g hgm hgi
    have ia : Integrable (fun t => a t * g t) (tv u) :=
      hgi.bdd_mul ha.aestronglyMeasurable (Eventually.of_forall hb)
    have id : Integrable (fun t => dir u t * g t) (tv u) := by
      refine hgi.bdd_mul (dir_meas u).aestronglyMeasurable (c := 1) ?_
      filter_upwards [abs_dir u] with t ht; rw [Real.norm_eq_abs, ht]
    have h2 : ∫ t, g t * g t ∂(tv u) ≤ 0 := by
      have : ∫ t, g t * g t ∂(tv u) = ∫ t, a t * g t ∂(tv u) - τ * ∫ t, dir u t * g t ∂(tv u) := by
        rw [← integral_const_mul, ← integral_sub ia (id.const_mul τ)]
        congr 1; ext t; simp only [hg]; ring
      linarith
    have h3 := (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg (g t)) hgg).1
      (le_antisymm h2 (integral_nonneg fun t => mul_self_nonneg _))
    filter_upwards [h3] with t ht
    have : g t = 0 := mul_self_eq_zero.1 ht
    simp only [hg] at this; linarith
  · rintro ⟨h1, h2⟩ x
    rw [NetLocked, sInt_decomp ha h1 (dens_meas x u) (dens_int x u) (perp_sing x u)
      (lebesgue_decomp x u).1, mul_add]
    have e : ∫ y, a y * dens x u y ∂(tv u) = τ * drift u x := by
      rw [drift, ← integral_const_mul]
      exact integral_congr_ae (h2.mono fun t ht => by simp only [ht]; ring)
    rw [e]; linarith [sInt_le h1 (perp x u)]

end classes

/-! ### Nested bands on a lattice: the ratio case of Theorem `cts_ratio` (ii) -/

section play

/-- The band policy ("play") of half-width `h` for the target `f`, from rest: it moves only as far as
needed to keep `|f - U| ≤ h`. -/
def play {R : Type*} [CommRing R] [LinearOrder R] (h : R) (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => max (f (n + 1) - h) (min (f (n + 1) + h) (play h f n))

section generic

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : ℕ → R} {h k : R}

lemma play_band (hh : 0 ≤ h) (f0 : f 0 = 0) (n : ℕ) :
    f n - h ≤ play h f n ∧ play h f n ≤ f n + h := by
  cases n with
  | zero => simp [play, f0, hh]
  | succ n =>
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Composition.** `P_k[P_h[f]] = P_{h+k}[f]`, for an arbitrary sequence `f` from rest. -/
theorem play_comp (hh : 0 ≤ h) (hk : 0 ≤ k) :
    play k (play h f) = play (h + k) f := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb := play_band hk (f := play h f) rfl n
    have e : play k (play h f) (n + 1) = max (play h f (n + 1) - k)
      (min (play h f (n + 1) + k) (play k (play h f) n)) := rfl
    have e2 : play (h + k) f (n + 1) = max (f (n + 1) - (h + k))
      (min (f (n + 1) + (h + k)) (play (h + k) f n)) := rfl
    have e3 : play h f (n + 1) = max (f (n + 1) - h) (min (f (n + 1) + h) (play h f n)) := rfl
    rw [e, e2, ← ih, e3]
    set u := play h f n
    set v := play k (play h f) n
    set y := f (n + 1)
    obtain ⟨h1, h2⟩ := hb
    rcases le_total u (y - h) with a | a
    · rw [min_eq_right (by linarith : u ≤ y + h), max_eq_left a,
        min_eq_right (by linarith : v ≤ y - h + k), min_eq_right (by linarith : v ≤ y + (h + k))]
      congr 1; ring
    · rcases le_total u (y + h) with b | b
      · rw [min_eq_right b, max_eq_right a, min_eq_right (by linarith : v ≤ u + k),
          min_eq_right (by linarith : v ≤ y + (h + k)), max_eq_right (by linarith : u - k ≤ v),
          max_eq_right (by linarith : y - (h + k) ≤ v)]
      · rw [min_eq_left b, max_eq_right (by linarith : y - h ≤ y + h),
          show y + h + k = y + (h + k) by ring]
        rw [max_eq_right (le_min (by linarith) (by linarith)),
          max_eq_right (le_min (by linarith) (by linarith))]

/-- **Nesting.** The wider band moves only when the narrower one does, in the same direction and by no
more. -/
theorem play_nested (hh : 0 ≤ h) (hhk : h ≤ k) (n : ℕ) :
    (0 ≤ play k f (n + 1) - play k f n ∧
        play k f (n + 1) - play k f n ≤ max 0 (play h f (n + 1) - play h f n)) ∨
      (play k f (n + 1) - play k f n ≤ 0 ∧
        min 0 (play h f (n + 1) - play h f n) ≤ play k f (n + 1) - play k f n) := by
  have hc := play_comp (f := f) hh (sub_nonneg.2 hhk)
  rw [add_sub_cancel] at hc
  rw [← hc]
  have hb := play_band (sub_nonneg.2 hhk) (f := play h f) rfl n
  have e : play (k - h) (play h f) (n + 1) = max (play h f (n + 1) - (k - h))
    (min (play h f (n + 1) + (k - h)) (play (k - h) (play h f) n)) := rfl
  rw [e]
  set u := play h f n
  set u' := play h f (n + 1)
  set v := play (k - h) (play h f) n
  rcases le_total v (u' - (k - h)) with a | a
  · left
    rw [min_eq_right (by linarith), max_eq_left a]
    exact ⟨by linarith, le_max_of_le_right (by linarith)⟩
  · rcases le_total v (u' + (k - h)) with b | b
    · left; rw [min_eq_right b, max_eq_right a, sub_self]; exact ⟨le_rfl, le_max_left _ _⟩
    · right
      rw [min_eq_left b, max_eq_right (by linarith)]
      exact ⟨by linarith, min_le_of_right_le (by linarith)⟩

end generic

/-- Volume of `U` up to the date `T`. -/
def vol (U : ℕ → ℤ) (T : ℕ) : ℤ := ∑ n ∈ Finset.range T, |U (n + 1) - U n|

/-- Volume of `X` at the dates at which the book `B` does not trade: the mass of the part of `dX`
singular to `|dB|` on the integers. -/
def idleVol (X B : ℕ → ℤ) (T : ℕ) : ℤ :=
  ∑ n ∈ Finset.range T, if B (n + 1) - B n = 0 then |X (n + 1) - X n| else 0

variable {f : ℕ → ℤ} {h k : ℤ}

lemma play_step (hh : 0 ≤ h) (f0 : f 0 = 0) (hf : ∀ n, |f (n + 1) - f n| = 1) (n : ℕ) :
    |play h f (n + 1) - play h f n| ≤ 1 := by
  have hb := play_band hh f0 n
  have e : play h f (n + 1) = max (f (n + 1) - h) (min (f (n + 1) + h) (play h f n)) := rfl
  have h1 := abs_le.1 (hf n).le
  rw [e, abs_le]
  omega

/-- On the lattice the two bands trade the same amount whenever the wider one trades. -/
lemma play_nested_eq (hh : 0 ≤ h) (hhk : h ≤ k) (f0 : f 0 = 0)
    (hf : ∀ n, |f (n + 1) - f n| = 1) (n : ℕ) (hne : play k f (n + 1) - play k f n ≠ 0) :
    play k f (n + 1) - play k f n = play h f (n + 1) - play h f n := by
  have h1 := play_nested hh hhk n (f := f)
  have h2 := abs_le.1 (play_step hh f0 hf n)
  omega

/-- **Pathwise ratio case.** Book `P_{k₂}[f]`, strategy `β P_{k₁}[f]`, target with unit steps: the
singular part of the strategy's flow has volume `|β| (vol_{k₁} - vol_{k₂})_+`. -/
theorem idleVol_eq {k₁ k₂ : ℤ} (h1 : 0 ≤ k₁) (h2 : 0 ≤ k₂) (f0 : f 0 = 0)
    (hf : ∀ n, |f (n + 1) - f n| = 1) (β : ℤ) (T : ℕ) :
    idleVol (fun n => β * play k₁ f n) (play k₂ f) T =
      |β| * max (vol (play k₁ f) T - vol (play k₂ f) T) 0 := by
  rcases le_total k₁ k₂ with h | h
  · have hle : vol (play k₂ f) T ≤ vol (play k₁ f) T := Finset.sum_le_sum fun n _ => by
      by_cases hz : play k₂ f (n + 1) - play k₂ f n = 0
      · rw [hz, abs_zero]; exact abs_nonneg _
      · rw [play_nested_eq h1 h f0 hf n hz]
    rw [max_eq_left (by linarith), vol, vol, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hz : play k₂ f (n + 1) - play k₂ f n = 0
    · rw [ite_eq_left hz, hz, abs_zero, sub_zero, ← mul_sub, abs_mul]
    · rw [ite_eq_right hz, play_nested_eq h1 h f0 hf n hz, sub_self, mul_zero]
  · have hz : ∀ n, play k₂ f (n + 1) - play k₂ f n = 0 → play k₁ f (n + 1) - play k₁ f n = 0 := by
      intro n hn
      by_contra hne
      exact hne (by rw [play_nested_eq h2 h f0 hf n hne, hn])
    have hle : vol (play k₁ f) T ≤ vol (play k₂ f) T := Finset.sum_le_sum fun n _ => by
      by_cases hz : play k₁ f (n + 1) - play k₁ f n = 0
      · rw [hz, abs_zero]; exact abs_nonneg _
      · rw [play_nested_eq h2 h f0 hf n hz]
    rw [max_eq_right (by linarith), mul_zero]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn : play k₂ f (n + 1) - play k₂ f n = 0
    · rw [ite_eq_left hn, ← mul_sub, hz n hn, mul_zero, abs_zero]
    · rw [ite_eq_right hn]

/-- Pathwise identity behind the mean volume (Itô's formula for `(f-U)²` on the lattice). -/
lemma vol_identity (hh : 0 ≤ h) (f0 : f 0 = 0) (hf : ∀ n, |f (n + 1) - f n| = 1) (T : ℕ) :
    (2 * h + 1) * vol (play h f) T = T +
      2 * ∑ n ∈ Finset.range T, (f n - play h f n) * (f (n + 1) - f n) -
        (f T - play h f T) ^ 2 := by
  induction T with
  | zero => simp [vol, play, f0]
  | succ n ih =>
    rw [vol, Finset.sum_range_succ, ← vol, mul_add, ih, Finset.sum_range_succ]
    have hb := play_band hh f0 n
    have e : play h f (n + 1) = max (f (n + 1) - h) (min (f (n + 1) + h) (play h f n)) := rfl
    have hs : f (n + 1) - f n = 1 ∨ f (n + 1) - f n = -1 := eq_or_eq_neg_of_abs_eq (hf n)
    push_cast
    set u := play h f n
    rcases hs with hs | hs
    · have hy : f (n + 1) = f n + 1 := by linarith
      by_cases hc : f n + 1 - h ≤ u
      · have : play h f (n + 1) = u := by rw [e]; omega
        rw [this, hy, sub_self, abs_zero]; ring
      · have hu : u = f n - h := by omega
        have : play h f (n + 1) = f n + 1 - h := by rw [e]; omega
        rw [this, hy, hu, show f n + 1 - h - (f n - h) = 1 by ring, abs_one]; ring
    · have hy : f (n + 1) = f n - 1 := by linarith
      by_cases hc : u ≤ f n - 1 + h
      · have : play h f (n + 1) = u := by rw [e]; omega
        rw [this, hy, sub_self, abs_zero]; ring
      · have hu : u = f n + h := by omega
        have : play h f (n + 1) = f n - 1 + h := by rw [e]; omega
        rw [this, hy, hu, show f n - 1 + h - (f n + h) = -1 by ring, abs_neg, abs_one]; ring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ m0}

/-- The target is a simple symmetric random walk: an integer martingale from `0` with unit steps. -/
structure Walk (P : Measure Ω) (F : Filtration ℕ m0) (g : ℕ → Ω → ℤ) : Prop where
  zero : ∀ ω, g 0 ω = 0
  step : ∀ n ω, |g (n + 1) ω - g n ω| = 1
  mart : Martingale (fun n ω => (g n ω : ℝ)) F P

variable {g : ℕ → Ω → ℤ}

omit [IsProbabilityMeasure P] in
lemma Walk.meas (W : Walk P F g) (n : ℕ) : Measurable[F n] (g n) := by
  have h1 : Measurable[F n] fun ω => (g n ω : ℝ) := (W.mart.stronglyMeasurable n).measurable
  have : g n = fun ω => ⌊(g n ω : ℝ)⌋ := by ext ω; simp
  rw [this]; exact Int.measurable_floor.comp h1

omit [IsProbabilityMeasure P] in
lemma Walk.play_meas (W : Walk P F g) (h : ℤ) (n : ℕ) :
    Measurable[F n] fun ω => play h (fun m => g m ω) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 := W.meas (n + 1)
    have h2 : Measurable[F (n + 1)] fun ω => play h (fun m => g m ω) n :=
      ih.mono (F.mono (Nat.le_succ n)) le_rfl
    exact (h1.sub_const h).max ((h1.add_const h).min h2)

omit [IsProbabilityMeasure P] in
lemma Walk.gap_le (W : Walk P F g) {h : ℤ} (hh : 0 ≤ h) (n : ℕ) (ω : Ω) :
    |((g n ω : ℝ) - play h (fun m => g m ω) n)| ≤ h := by
  have hb := play_band hh (f := fun m => g m ω) (W.zero ω) n
  have : |g n ω - play h (fun m => g m ω) n| ≤ h := by rw [abs_le]; constructor <;> linarith
  exact_mod_cast this

/-- `E vol_T = (T - E(f_T - U_T)²)/(2h+1)`: the lattice form of the volume formula. -/
theorem Walk.mean_vol (W : Walk P F g) {h : ℤ} (hh : 0 ≤ h) (T : ℕ) :
    Integrable (fun ω => (vol (play h fun m => g m ω) T : ℝ)) P ∧
    (2 * h + 1) * ∫ ω, (vol (play h fun m => g m ω) T : ℝ) ∂P =
      T - ∫ ω, ((g T ω : ℝ) - play h (fun m => g m ω) T) ^ 2 ∂P := by
  have cm : ∀ {m : MeasurableSpace Ω} {q : Ω → ℤ}, Measurable q → Measurable fun ω => (q ω : ℝ) :=
    fun hq => (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp hq
  set Rr : ℕ → Ω → ℝ := fun n ω => (g n ω : ℝ) - play h (fun m => g m ω) n with hR
  have Rm : ∀ n, StronglyMeasurable[F n] (Rr n) := fun n =>
    ((cm (W.meas n)).sub (cm (W.play_meas h n))).stronglyMeasurable
  have hd : ∀ n, Integrable (fun ω => (g (n + 1) ω : ℝ) - g n ω) P := fun n =>
    (W.mart.integrable (n + 1)).sub (W.mart.integrable n)
  have hRi : ∀ n, Integrable (fun ω => Rr n ω * ((g (n + 1) ω : ℝ) - g n ω)) P := fun n =>
    (hd n).bdd_mul ((Rm n).mono (F.le n)).aestronglyMeasurable (c := h)
      (Eventually.of_forall (W.gap_le hh n))
  have h0 : ∀ n, ∫ ω, Rr n ω * ((g (n + 1) ω : ℝ) - g n ω) ∂P = 0 := by
    intro n
    rw [← integral_condExp (F.le n)]
    refine integral_eq_zero_of_ae ?_
    have h1 : P[Rr n * (fun ω => (g (n + 1) ω : ℝ) - g n ω) | F n] =ᵐ[P]
        Rr n * P[fun ω => (g (n + 1) ω : ℝ) - g n ω | F n] :=
      condExp_mul_of_stronglyMeasurable_left (Rm n) (hRi n) (hd n)
    have h2 : P[fun ω => (g (n + 1) ω : ℝ) - g n ω | F n] =ᵐ[P] _ :=
      condExp_sub (W.mart.integrable (n + 1)) (W.mart.integrable n) (F n)
    have h3 := W.mart.condExp_ae_eq (Nat.le_succ n)
    have h4 := W.mart.condExp_ae_eq (le_refl n)
    refine (show _ =ᵐ[P] _ from h1).trans ?_
    filter_upwards [h2, h3, h4] with ω a b c
    rw [Pi.mul_apply, a, Pi.sub_apply, b, c, sub_self, mul_zero]; rfl
  have hsq : Integrable (fun ω => Rr T ω ^ 2) P := by
    refine Integrable.of_bound (((Rm T).mono (F.le T)).pow 2).aestronglyMeasurable ((h : ℝ) ^ 2)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (W.gap_le hh T ω) 2
  have hsum : Integrable (fun ω => ∑ n ∈ Finset.range T,
      Rr n ω * ((g (n + 1) ω : ℝ) - g n ω)) P := integrable_finsetSum _ fun n _ => hRi n
  have hpos : (0 : ℝ) < 2 * h + 1 := by have : (0 : ℝ) ≤ h := by exact_mod_cast hh
                                        linarith
  have key : ∀ ω, (vol (play h fun m => g m ω) T : ℝ) = (2 * h + 1 : ℝ)⁻¹ * (T +
      2 * ∑ n ∈ Finset.range T, Rr n ω * ((g (n + 1) ω : ℝ) - g n ω) - Rr T ω ^ 2) := by
    intro ω
    have := vol_identity hh (f := fun m => g m ω) (W.zero ω) (fun n => W.step n ω) T
    rw [eq_inv_mul_iff_mul_eq₀ hpos.ne']
    simp only [hR]
    exact_mod_cast this
  have hI : Integrable (fun ω => (T : ℝ) +
      2 * ∑ n ∈ Finset.range T, Rr n ω * ((g (n + 1) ω : ℝ) - g n ω) - Rr T ω ^ 2) P :=
    ((integrable_const _).add (hsum.const_mul 2)).sub hsq
  refine ⟨by simp_rw [key]; exact hI.const_mul _, ?_⟩
  simp_rw [key]
  rw [integral_const_mul, mul_inv_cancel_left₀ hpos.ne',
    integral_sub (f := fun ω => (T : ℝ) + 2 * ∑ n ∈ Finset.range T,
      Rr n ω * ((g (n + 1) ω : ℝ) - g n ω)) ((integrable_const _).add (hsum.const_mul 2)) hsq,
    integral_add (integrable_const _) (hsum.const_mul 2), integral_const_mul,
    integral_finsetSum _ fun n _ => hRi n, Finset.sum_eq_zero fun n _ => h0 n]
  simp [hR]

lemma Walk.vol_rate (W : Walk P F g) {h : ℤ} (hh : 0 ≤ h) :
    Tendsto (fun T : ℕ => (∫ ω, (vol (play h fun m => g m ω) T : ℝ) ∂P) / T) atTop
      (𝓝 (1 / (2 * h + 1))) := by
  have hpos : (0 : ℝ) < 2 * h + 1 := by have : (0 : ℝ) ≤ h := by exact_mod_cast hh
                                        linarith
  have hz : Tendsto (fun T : ℕ =>
      (∫ ω, ((g T ω : ℝ) - play h (fun m => g m ω) T) ^ 2 ∂P) / T) atTop (𝓝 0) := by
    refine squeeze_zero (fun T => div_nonneg (integral_nonneg fun ω => sq_nonneg _) T.cast_nonneg)
      (fun T => ?_) (tendsto_const_div_atTop_nhds_zero_nat ((h : ℝ) ^ 2))
    refine div_le_div_of_nonneg_right ?_ T.cast_nonneg
    have := norm_integral_le_of_norm_le_const (μ := P) (C := (h : ℝ) ^ 2)
      (f := fun ω => ((g T ω : ℝ) - play h (fun m => g m ω) T) ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (W.gap_le hh T ω) 2)
    simpa using (le_abs_self _).trans this
  have := (tendsto_const_nhds (x := (1 : ℝ)).sub hz).div_const (2 * h + 1 : ℝ)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have h1 := (W.mean_vol hh T).2
  rw [div_eq_div_iff hpos.ne' hT', sub_mul, div_mul_cancel₀ _ hT', one_mul, mul_comm (∫ _, _ ∂_),
    h1]

/-- **Theorem `cts_ratio` (ii), lattice version.** The target `g` is a simple symmetric random walk,
the book is `P_{k₂}[g]`, the strategy `β P_{k₁}[g]`, `β ≠ 0`, bills at every step.  The surviving share
is `(1 - E vol_{k₂}/E vol_{k₁})_+` once `T > k₁²`, and tends to `(1 - (2k₁+1)/(2k₂+1))_+`. -/
theorem lattice_ratio (W : Walk P F g) {k₁ k₂ : ℤ} (h1 : 0 ≤ k₁) (h2 : 0 ≤ k₂) {β : ℤ}
    (hβ : β ≠ 0) :
    (∀ T : ℕ, (k₁ : ℝ) ^ 2 < T →
      (∫ ω, (idleVol (fun n => β * play k₁ (fun m => g m ω) n) (play k₂ fun m => g m ω) T : ℝ) ∂P) /
          (∫ ω, (vol (fun n => β * play k₁ (fun m => g m ω) n) T : ℝ) ∂P) =
        max (1 - (∫ ω, (vol (play k₂ fun m => g m ω) T : ℝ) ∂P) /
          (∫ ω, (vol (play k₁ fun m => g m ω) T : ℝ) ∂P)) 0) ∧
    Tendsto (fun T : ℕ =>
      (∫ ω, (idleVol (fun n => β * play k₁ (fun m => g m ω) n) (play k₂ fun m => g m ω) T : ℝ) ∂P) /
          (∫ ω, (vol (fun n => β * play k₁ (fun m => g m ω) n) T : ℝ) ∂P)) atTop
      (𝓝 (max (1 - (2 * k₁ + 1) / (2 * k₂ + 1)) 0)) := by
  set V : ℤ → ℕ → ℝ := fun h T => ∫ ω, (vol (play h fun m => g m ω) T : ℝ) ∂P with hV
  have hβ' : (0 : ℝ) < |(β : ℝ)| := abs_pos.2 (by exact_mod_cast hβ)
  have k1r : (0 : ℝ) ≤ k₁ := by exact_mod_cast h1
  have k2r : (0 : ℝ) ≤ k₂ := by exact_mod_cast h2
  have num : ∀ T, ∫ ω, (idleVol (fun n => β * play k₁ (fun m => g m ω) n)
      (play k₂ fun m => g m ω) T : ℝ) ∂P = |(β : ℝ)| * max (V k₁ T - V k₂ T) 0 := by
    intro T
    have i1 := (W.mean_vol h1 T).1
    have i2 := (W.mean_vol h2 T).1
    have e : ∀ ω, (idleVol (fun n => β * play k₁ (fun m => g m ω) n)
        (play k₂ fun m => g m ω) T : ℝ) = |(β : ℝ)| * max ((vol (play k₁ fun m => g m ω) T : ℝ) -
          vol (play k₂ fun m => g m ω) T) 0 := fun ω => by
      rw [idleVol_eq h1 h2 (f := fun m => g m ω) (W.zero ω) (fun n => W.step n ω) β T]
      push_cast; rfl
    simp_rw [e]
    rw [integral_const_mul]
    congr 1
    rcases le_total k₁ k₂ with h | h
    · have hle : ∀ ω, (vol (play k₂ fun m => g m ω) T : ℝ) ≤ vol (play k₁ fun m => g m ω) T := by
        intro ω
        have : vol (play k₂ fun m => g m ω) T ≤ vol (play k₁ fun m => g m ω) T :=
          Finset.sum_le_sum fun n _ => by
            by_cases hz : play k₂ (fun m => g m ω) (n + 1) - play k₂ (fun m => g m ω) n = 0
            · rw [hz, abs_zero]; exact abs_nonneg _
            · rw [play_nested_eq h1 h (W.zero ω) (fun n => W.step n ω) n hz]
        exact_mod_cast this
      rw [max_eq_left (sub_nonneg.2 (integral_mono i2 i1 hle)), ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun ω => max_eq_left (sub_nonneg.2 (hle ω)))
    · have hle : ∀ ω, (vol (play k₁ fun m => g m ω) T : ℝ) ≤ vol (play k₂ fun m => g m ω) T := by
        intro ω
        have : vol (play k₁ fun m => g m ω) T ≤ vol (play k₂ fun m => g m ω) T :=
          Finset.sum_le_sum fun n _ => by
            by_cases hz : play k₁ (fun m => g m ω) (n + 1) - play k₁ (fun m => g m ω) n = 0
            · rw [hz, abs_zero]; exact abs_nonneg _
            · rw [play_nested_eq h2 h (W.zero ω) (fun n => W.step n ω) n hz]
        exact_mod_cast this
      rw [max_eq_right (sub_nonpos.2 (integral_mono i1 i2 hle))]
      exact integral_eq_zero_of_ae
        (Eventually.of_forall fun ω => max_eq_right (sub_nonpos.2 (hle ω)))
  have den : ∀ T, ∫ ω, (vol (fun n => β * play k₁ (fun m => g m ω) n) T : ℝ) ∂P =
      |(β : ℝ)| * V k₁ T := by
    intro T
    rw [hV, ← integral_const_mul]
    congr 1; ext ω
    simp only [vol, ← mul_sub, abs_mul, ← Finset.mul_sum]
    push_cast; rfl
  have pos : ∀ T : ℕ, (k₁ : ℝ) ^ 2 < T → 0 < V k₁ T := by
    intro T hT
    have h3 := (W.mean_vol h1 T).2
    have h4 : ∫ ω, ((g T ω : ℝ) - play k₁ (fun m => g m ω) T) ^ 2 ∂P ≤ (k₁ : ℝ) ^ 2 := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := (k₁ : ℝ) ^ 2)
        (f := fun ω => ((g T ω : ℝ) - play k₁ (fun m => g m ω) T) ^ 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (W.gap_le h1 T ω) 2)
      simpa using (le_abs_self _).trans this
    have h5 : 0 < (2 * (k₁ : ℝ) + 1) * V k₁ T := by simp only [hV]; rw [h3]; linarith
    exact (pos_iff_pos_of_mul_pos h5).1 (by linarith)
  have eq : ∀ T : ℕ, (k₁ : ℝ) ^ 2 < T → |(β : ℝ)| * max (V k₁ T - V k₂ T) 0 / (|(β : ℝ)| * V k₁ T) =
      max (1 - V k₂ T / V k₁ T) 0 := by
    intro T hT
    have hp := pos T hT
    rw [mul_div_mul_left _ _ hβ'.ne', ← max_div_div_right hp.le, sub_div, div_self hp.ne', zero_div]
  simp_rw [num, den]
  refine ⟨eq, ?_⟩
  have hlim : Tendsto (fun T : ℕ => max (1 - (V k₂ T / T) / (V k₁ T / T)) 0) atTop
      (𝓝 (max (1 - (1 / (2 * k₂ + 1)) / (1 / (2 * k₁ + 1))) 0)) :=
    (tendsto_const_nhds.sub ((W.vol_rate h2).div (W.vol_rate h1) (by positivity))).max
      tendsto_const_nhds
  rw [show (1 / (2 * (k₂ : ℝ) + 1)) / (1 / (2 * k₁ + 1)) = (2 * k₁ + 1) / (2 * k₂ + 1) by
    field_simp] at hlim
  refine hlim.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((k₁ : ℝ) ^ 2)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with T hT hT0
  have hT1 : (k₁ : ℝ) ^ 2 < T := hN.trans_le (by exact_mod_cast hT)
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT0.ne'
  rw [eq T hT1, div_div_div_cancel_right₀ hT']

end play

/-- Refining the lattice (bands `m k₁`, `m k₂` steps wide) turns the lattice share into the printed
`(1 - k₁/k₂)_+`. -/
theorem lattice_to_printed {k₁ k₂ : ℝ} (h2 : 0 < k₂) :
    Tendsto (fun m : ℕ => max (1 - (2 * (m * k₁) + 1) / (2 * (m * k₂) + 1)) 0) atTop
      (𝓝 (max (1 - k₁ / k₂) 0)) := by
  have h0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h : Tendsto (fun m : ℕ => (2 * k₁ + 1 / (m : ℝ)) / (2 * k₂ + 1 / (m : ℝ))) atTop
      (𝓝 ((2 * k₁ + 0) / (2 * k₂ + 0))) :=
    (tendsto_const_nhds.add h0).div (tendsto_const_nhds.add h0) (by positivity)
  rw [add_zero, add_zero, mul_div_mul_left _ _ two_ne_zero] at h
  refine ((tendsto_const_nhds.sub h).max tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm : (0 : ℝ) < m := by exact_mod_cast hm
  congr 2
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp

/-- The optimal half-width `h = (3τσ²/(2b))^{1/3}` (`eq:cts_band`). -/
noncomputable def band (τ σ b : ℝ) : ℝ := (3 * τ * σ ^ 2 / (2 * b)) ^ (1 / 3 : ℝ)

/-- With the optimal bands, curvature `b₂` for the book and `b₁` for a strategy with target `β f`
(whose band, in units of `f`, is `band τ (βσ) b₁ / |β|`), the ratio `k₁/k₂` is `(b₂/(|β| b₁))^{1/3}` at
every rate. -/
theorem optimal_band_ratio {τ σ b₁ b₂ β : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (h1 : 0 < b₁) (h2 : 0 < b₂)
    (hβ : β ≠ 0) :
    band τ (β * σ) b₁ / |β| / band τ σ b₂ = (b₂ / (|β| * b₁)) ^ (1 / 3 : ℝ) := by
  have hb : 0 < |β| := abs_pos.2 hβ
  have hc : |β| = (|β| ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  rw [band, band]
  conv_lhs => rw [hc]
  rw [← Real.div_rpow (by positivity) (by positivity), ← Real.div_rpow (by positivity)
    (by positivity)]
  congr 1
  rw [mul_pow, ← sq_abs β]
  field_simp

end V77ContinuousNetting

#print axioms V77ContinuousNetting.lebesgue_decomp
#print axioms V77ContinuousNetting.netted_bill
#print axioms V77ContinuousNetting.surviving_kink
#print axioms V77ContinuousNetting.one_sided_charge
#print axioms V77ContinuousNetting.share_halfwidth
#print axioms V77ContinuousNetting.share_mem
#print axioms V77ContinuousNetting.singular_saves_nothing
#print axioms V77ContinuousNetting.share_self
#print axioms V77ContinuousNetting.class_singular
#print axioms V77ContinuousNetting.class_all
#print axioms V77ContinuousNetting.play_comp
#print axioms V77ContinuousNetting.play_nested
#print axioms V77ContinuousNetting.idleVol_eq
#print axioms V77ContinuousNetting.Walk.mean_vol
#print axioms V77ContinuousNetting.lattice_ratio
#print axioms V77ContinuousNetting.lattice_to_printed
#print axioms V77ContinuousNetting.optimal_band_ratio
