import Mathlib
import PublicationRevision36g

/-!
# Paper 1, Revision 36i: the slit-distance bound for `Ψ_ℓ`

Let `b = b_ℓ`. With the slit-exterior (Joukowski) coordinate `W` defined on the strip by
`b W = 2F - b + κ ℘'(v)/s`, where `s² = ℘(v) - e₂` is a holomorphic square root on the strip
`-3ℓ < Re u < ℓ` (which exists because `℘ - e₂` has no zeros there and the strip is simply connected), one has

  `F = (b/4)(W + 2 + 1/W)`,   `|W| = 1` on the inner line,   `|W| > 1` in the open annulus.

The Phragmén–Lindelöf principle on the strip `-ℓ ≤ Re u ≤ 0` gives `|W| ≥ exp(μ (Re u + ℓ))` for some
`μ > 0`, and `|Ψ - w| ≥ (|Ψ| + |Ψ - b| - b)/2 = (b/4)(|W| + 1/|W| - 2)` for `w ∈ [0, b]`. This yields
`slit_dist` with an explicit positive constant.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair Paper1Revision35

/-- A continuous square root of a function analytic and nonzero at `u₀` is differentiable at `u₀`. -/
theorem differentiableAt_of_sq_eq {s g : ℂ → ℂ} {u₀ : ℂ} (hs : ContinuousAt s u₀)
    (hsq : ∀ᶠ u in 𝓝 u₀, s u ^ 2 = g u) (hg : DifferentiableAt ℂ g u₀) (hg0 : g u₀ ≠ 0) :
    DifferentiableAt ℂ s u₀ := by
  have hs0 : s u₀ ≠ 0 := by
    intro h; apply hg0; rw [← hsq.self_of_nhds, h]; ring
  set h : ℂ → ℂ := fun u => g u / g u₀ with hh
  have hhc : ContinuousAt h u₀ := hg.continuousAt.div_const _
  have hh1 : h u₀ = 1 := div_self hg0
  set r : ℂ → ℂ := fun u => s u / s u₀ with hr
  have hrc : ContinuousAt r u₀ := hs.div_const _
  have hr1 : r u₀ = 1 := div_self hs0
  have hslit : (1 : ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hsqc : ContinuousAt (fun u => h u ^ ((2 : ℂ)⁻¹)) u₀ := by
    have := (continuousAt_cpow_const (b := (2 : ℂ)⁻¹) (by rw [hh1]; exact hslit)).comp hhc
    exact this
  have hsq1 : h u₀ ^ ((2 : ℂ)⁻¹) = 1 := by rw [hh1, one_cpow]
  -- both `r` and `√h` stay within `1/2` of `1`
  have e1 : ∀ᶠ u in 𝓝 u₀, ‖r u - 1‖ < 1 / 2 := by
    have := hrc.tendsto
    rw [hr1] at this
    exact (this.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).mono fun u hu => by
      simpa [dist_eq_norm] using hu
  have e2 : ∀ᶠ u in 𝓝 u₀, ‖h u ^ ((2 : ℂ)⁻¹) - 1‖ < 1 / 2 := by
    have := hsqc.tendsto
    rw [hsq1] at this
    exact (this.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).mono fun u hu => by
      simpa [dist_eq_norm] using hu
  have hloc : s =ᶠ[𝓝 u₀] fun u => s u₀ * h u ^ ((2 : ℂ)⁻¹) := by
    filter_upwards [e1, e2, hsq] with u h1 h2 h3
    have hr2 : r u ^ 2 = h u := by
      show (s u / s u₀) ^ 2 = g u / g u₀
      rw [div_pow, h3, hsq.self_of_nhds]
    have hq2 : (h u ^ ((2 : ℂ)⁻¹)) ^ 2 = h u := Complex.cpow_ofNat_inv_pow _ 2
    have hprod : (r u - h u ^ ((2 : ℂ)⁻¹)) * (r u + h u ^ ((2 : ℂ)⁻¹)) = 0 := by
      linear_combination hr2 - hq2
    have hne : r u + h u ^ ((2 : ℂ)⁻¹) ≠ 0 := by
      intro h0
      set Q := h u ^ ((2 : ℂ)⁻¹) with hQ
      have key : (2 : ℂ) = (r u + Q) - (r u - 1) - (Q - 1) := by ring
      have hn : ‖(2 : ℂ)‖ ≤ ‖r u + Q‖ + ‖r u - 1‖ + ‖Q - 1‖ := by
        calc ‖(2 : ℂ)‖ = ‖(r u + Q) - (r u - 1) - (Q - 1)‖ := by rw [← key]
          _ ≤ ‖(r u + Q) - (r u - 1)‖ + ‖Q - 1‖ := norm_sub_le _ _
          _ ≤ ‖r u + Q‖ + ‖r u - 1‖ + ‖Q - 1‖ := by gcongr; exact norm_sub_le _ _
      rw [h0, norm_zero] at hn
      norm_num at hn
      linarith
    have heq : r u = h u ^ ((2 : ℂ)⁻¹) := by
      have := (mul_eq_zero.1 hprod).resolve_right hne
      linear_combination this
    have : s u = s u₀ * r u := by simp only [hr]; field_simp
    rw [this, heq]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hloc
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.cpow_const (hg.div_const _)
  show g u₀ / g u₀ ∈ slitPlane
  rw [div_self hg0]; exact hslit

/-- Roots of `X² - 2cX + 1` with real `c ∈ [-1, 1]` lie on the unit circle. -/
theorem norm_eq_one_of_quad {X : ℂ} {c : ℝ} (hc : c ∈ Icc (-1) 1)
    (h : X ^ 2 - 2 * (c : ℂ) * X + 1 = 0) : ‖X‖ = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have hn : ‖X‖ ^ 2 = X.re ^ 2 + X.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : X.re ^ 2 + X.im ^ 2 = 1 := by
    rcases eq_or_ne X.im 0 with hy | hy
    · rw [hy] at hre
      have : (X.re - c) ^ 2 = c ^ 2 - 1 := by nlinarith
      have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      have h0 : (X.re - c) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (X.re - c)]) (sq_nonneg _)
      have hx : X.re = c := by nlinarith [sq_nonneg (X.re - c)]
      rw [hy]; nlinarith
    · have hx : X.re = c := by
        have : X.im * (2 * X.re - 2 * c) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left hy
        linarith
      rw [hx] at hre ⊢; nlinarith
  have h0 : 0 ≤ ‖X‖ := norm_nonneg _
  nlinarith [hn, key]

/-- `|w| + |b - w| = b` on the slit, hence `|z - w| ≥ (|z| + |z - b| - b)/2`. -/
theorem slit_dist_of_sum {b : ℝ} {z w : ℂ} (hw : w ∈ slitSet b) :
    (‖z‖ + ‖z - b‖ - b) / 2 ≤ ‖z - w‖ := by
  obtain ⟨him, h0, hb⟩ := hw
  have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have h1 : ‖w‖ = w.re := by rw [hw', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; simp
  have h2 : ‖(b : ℂ) - w‖ = b - w.re := by
    rw [hw', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by simp; linarith)]
    simp
  have t1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
    have := norm_add_le (z - w) w; simpa using this
  have t2 : ‖z - b‖ ≤ ‖z - w‖ + ‖(b : ℂ) - w‖ := by
    have := norm_sub_le (z - w) ((b : ℂ) - w)
    rw [show z - w - ((b : ℂ) - w) = z - b by ring] at this
    linarith [norm_sub_rev (b : ℂ) w]
  linarith

/-- `t + 1/t - 2 ≥ (log t)²/2` for `t ≥ 1`, in the form used below. -/
theorem cosh_bound {t x : ℝ} (hx : 0 ≤ x) (ht : Real.exp x ≤ t) : x ^ 2 / 2 ≤ t + 1 / t - 2 := by
  have he := Real.exp_pos x
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have ht1 : 1 ≤ t := h1.trans ht
  have hmono : Real.exp x + (Real.exp x)⁻¹ ≤ t + t⁻¹ := by
    have e : t + t⁻¹ - (Real.exp x + (Real.exp x)⁻¹) =
        (t - Real.exp x) * (t * Real.exp x - 1) / (t * Real.exp x) := by
      field_simp; ring
    have : 0 ≤ (t - Real.exp x) * (t * Real.exp x - 1) / (t * Real.exp x) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by linarith); nlinarith
    linarith
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hm : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  rw [Real.exp_neg] at hm
  rw [one_div]
  linarith

section jouk

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

/-- The strip `-3ℓ < Re u < ℓ`. -/
def bigStrip (ℓ : ℝ) : Set ℂ := {u : ℂ | -3 * ℓ < u.re ∧ u.re < ℓ}

theorem isOpen_bigStrip : IsOpen (bigStrip ℓ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem convex_bigStrip : Convex ℝ (bigStrip ℓ) :=
  (convex_halfSpace_re_gt (-3 * ℓ)).inter (convex_halfSpace_re_lt ℓ)

include hℓ in
theorem isSimplyConnected_bigStrip : IsSimplyConnected (bigStrip ℓ) := by
  have hne : (bigStrip ℓ).Nonempty := ⟨0, by constructor <;> simp <;> linarith⟩
  have := (convex_bigStrip (ℓ := ℓ)).contractibleSpace hne
  show SimplyConnectedSpace (bigStrip ℓ)
  infer_instance

theorem bOf_complex : ((bOf hℓ : ℝ) : ℂ) =
    (kap hℓ : ℂ) * (e₃ (rectPair ℓ hℓ) - e₁ (rectPair ℓ hℓ)) := by
  rw [e₁_eq hℓ, e₃_eq hℓ]; unfold bOf; push_cast; ring

theorem bOf_ne : ((bOf hℓ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (bOf_pos hℓ).ne'

/-- `℘(u - ℓ - πi) ≠ e₂` on the strip. -/
theorem sub_e₂_ne {u : ℂ} (hu : u ∈ bigStrip ℓ) :
    (rectPair ℓ hℓ).weierstrassP (u - shiftC ℓ) - e₂ (rectPair ℓ hℓ) ≠ 0 := by
  intro h
  have hv := shift_notMem hℓ hu.1 hu.2
  rcases eq_or_neg_of_weierstrassP_eq _ hv (hp₂_notMem _) (sub_eq_zero.1 h) with h' | h'
  · rw [hp₂_rect hℓ] at h'
    exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith [hu.1])
      (by simp [shiftC]; linarith [hu.2]) h'
  · rw [hp₂_rect hℓ] at h'
    exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith [hu.1])
      (by simp [shiftC]; linarith [hu.2]) h'

theorem differentiableAt_Fmap {u : ℂ} (hu : u ∈ bigStrip ℓ) : DifferentiableAt ℂ (Fmap hℓ) u :=
  (hasDerivAt_Fmap hℓ (shift_notMem hℓ hu.1 hu.2)).differentiableAt

/-- If `|W| = 1` and `4 F W = b (W + 1)²` then `F` lies on the slit. -/
theorem mem_slit_of_norm_one {b : ℝ} (hb : 0 < b) {F W : ℂ} (hW : ‖W‖ = 1)
    (hrel : 4 * F * W = (b : ℂ) * (W + 1) ^ 2) : F ∈ slitSet b := by
  have hns : W * (starRingEnd ℂ) W = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hW]; simp
  have hF : 4 * F = (b : ℂ) * (W + (starRingEnd ℂ) W + 2) := by
    have h1 : 4 * F = 4 * F * W * (starRingEnd ℂ) W := by rw [mul_assoc, hns, mul_one]
    rw [h1, hrel]
    linear_combination ((b : ℂ) * (W + 2)) * hns
  have hreW : |W.re| ≤ 1 := by rw [← hW]; exact Complex.abs_re_le_norm W
  have hF' : F = ((b * (1 + W.re) / 2 : ℝ) : ℂ) := by
    have : W + (starRingEnd ℂ) W = ((2 * W.re : ℝ) : ℂ) := Complex.add_conj W
    rw [this] at hF
    push_cast at hF ⊢
    linear_combination hF / 4
  obtain ⟨h1, h2⟩ := abs_le.1 hreW
  rw [hF']
  refine ⟨by simp, ?_, ?_⟩
  · rw [Complex.ofReal_re]; nlinarith
  · rw [Complex.ofReal_re]; nlinarith

/-- Two nonzero solutions `X, Y` of `4 F X = b (X + 1)²` are equal or inverse to each other. -/
theorem jouk_roots {b F X Y : ℂ} (hX : 4 * F * X = b * (X + 1) ^ 2) (hY : 4 * F * Y = b * (Y + 1) ^ 2)
    (hb : b ≠ 0) : X = Y ∨ X * Y = 1 := by
  by_cases h : X = Y
  · exact Or.inl h
  right
  have hXY : X - Y ≠ 0 := sub_ne_zero.2 h
  have h1 : (X - Y) * (4 * F - b * (X + Y + 2)) = 0 := by linear_combination hX - hY
  have h2 : 4 * F = b * (X + Y + 2) := by
    have := (mul_eq_zero.1 h1).resolve_left hXY
    linear_combination this
  have h3 : b * (X * Y - 1) = 0 := by
    have : b * (X + Y + 2) * X = b * (X + 1) ^ 2 := by rw [← h2]; exact hX
    linear_combination this
  have := (mul_eq_zero.1 h3).resolve_left hb
  linear_combination this

/-- **The Joukowski coordinate.** There is a holomorphic nonvanishing `W` on the strip with
`4 F W = b (W + 1)²` and `|W| > 1` for `-ℓ < Re u ≤ 0`. -/
theorem exists_jouk : ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (bigStrip ℓ) ∧
    (∀ u ∈ bigStrip ℓ, W u ≠ 0 ∧ 4 * Fmap hℓ u * W u = (bOf hℓ : ℂ) * (W u + 1) ^ 2) ∧
    (∀ u : ℂ, -ℓ < u.re → u.re ≤ 0 → 1 < ‖W u‖) := by
  set L := rectPair ℓ hℓ
  set g : ℂ → ℂ := fun u => L.weierstrassP (u - shiftC ℓ) - e₂ L with hg
  have hgd : ∀ u ∈ bigStrip ℓ, DifferentiableAt ℂ g u := by
    intro u hu
    have h := (hasDerivAt_weierstrassP L (shift_notMem hℓ hu.1 hu.2)).comp u
      ((hasDerivAt_id u).sub_const (shiftC ℓ))
    exact (h.sub_const (e₂ L)).differentiableAt
  have hgc : ContinuousOn g (bigStrip ℓ) := fun u hu => (hgd u hu).continuousAt.continuousWithinAt
  have hg0 : (0 : ℂ) ∉ g '' bigStrip ℓ := by
    rintro ⟨u, hu, h0⟩; exact sub_e₂_ne hℓ hu h0
  obtain ⟨s, hsc, hs2⟩ := Complex.exists_continuousOn_pow_eq (isSimplyConnected_bigStrip hℓ)
    isOpen_bigStrip hgc hg0 (n := 2) two_ne_zero
  have hs0 : ∀ u ∈ bigStrip ℓ, s u ≠ 0 := by
    intro u hu h0
    apply sub_e₂_ne hℓ hu
    have := hs2 u
    rw [h0] at this
    simp only [hg] at this
    rw [← this]; ring
  have hsd : ∀ u ∈ bigStrip ℓ, DifferentiableAt ℂ s u := by
    intro u hu
    exact differentiableAt_of_sq_eq (hsc.continuousAt (isOpen_bigStrip.mem_nhds hu))
      (Eventually.of_forall hs2) (hgd u hu) (sub_e₂_ne hℓ hu)
  -- the first candidate
  set W₀ : ℂ → ℂ := fun u => (2 * Fmap hℓ u - (bOf hℓ : ℂ) +
    (kap hℓ : ℂ) * L.derivWeierstrassP (u - shiftC ℓ) / s u) / (bOf hℓ : ℂ) with hW₀
  have hb0 := bOf_ne hℓ
  have hW₀d : DifferentiableOn ℂ W₀ (bigStrip ℓ) := by
    intro u hu
    have hv := shift_notMem hℓ hu.1 hu.2
    have h1 := differentiableAt_Fmap hℓ hu
    have h2 : DifferentiableAt ℂ (fun u => L.derivWeierstrassP (u - shiftC ℓ)) u :=
      DifferentiableAt.comp (g := L.derivWeierstrassP) (f := fun u => u - shiftC ℓ) u
        (analyticAt_derivWeierstrassP L hv).differentiableAt
        (differentiableAt_id.sub_const (shiftC ℓ))
    have h3 := hsd u hu
    exact ((((h1.const_mul 2).sub_const _).add ((h2.const_mul _).div h3 (hs0 u hu))).div_const
      _).differentiableWithinAt
  have hrel₀ : ∀ u ∈ bigStrip ℓ, 4 * Fmap hℓ u * W₀ u = (bOf hℓ : ℂ) * (W₀ u + 1) ^ 2 := by
    intro u hu
    have hv := shift_notMem hℓ hu.1 hu.2
    have hQ := derivWeierstrassP_sq_factor L hv
    have hS : s u ^ 2 = L.weierstrassP (u - shiftC ℓ) - e₂ L := hs2 u
    have hS0 := hs0 u hu
    set T := (kap hℓ : ℂ) * L.derivWeierstrassP (u - shiftC ℓ) / s u with hT
    have hF : Fmap hℓ u = (kap hℓ : ℂ) * (L.weierstrassP (u - shiftC ℓ) - e₁ L) := rfl
    have hFb : Fmap hℓ u - (bOf hℓ : ℂ) = (kap hℓ : ℂ) * (L.weierstrassP (u - shiftC ℓ) - e₃ L) := by
      rw [hF, bOf_complex]; ring
    have hT2 : T ^ 2 = 4 * Fmap hℓ u * (Fmap hℓ u - (bOf hℓ : ℂ)) := by
      rw [hT, div_pow, mul_pow, hQ, hFb, hF, div_eq_iff (pow_ne_zero 2 hS0), hS]
      ring
    show 4 * Fmap hℓ u * ((2 * Fmap hℓ u - (bOf hℓ : ℂ) + T) / (bOf hℓ : ℂ)) =
      (bOf hℓ : ℂ) * ((2 * Fmap hℓ u - (bOf hℓ : ℂ) + T) / (bOf hℓ : ℂ) + 1) ^ 2
    field_simp
    linear_combination (-1 : ℂ) * hT2
  have hW₀ne : ∀ u ∈ bigStrip ℓ, W₀ u ≠ 0 := by
    intro u hu h0
    have := hrel₀ u hu
    rw [h0] at this
    apply hb0
    linear_combination -this
  -- on `V = {-ℓ < Re u ≤ 0}` the modulus is never `1`
  set V : Set ℂ := {u : ℂ | -ℓ < u.re ∧ u.re ≤ 0} with hV
  have hVsub : V ⊆ bigStrip ℓ := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_re_gt (-ℓ)).inter (convex_halfSpace_re_le 0)).isPreconnected
  have hnotslit : ∀ u ∈ V, Fmap hℓ u ∉ slitSet (bOf hℓ) := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h0 | h0
    · intro hs
      have hn := norm_Fmap_of_re_zero hℓ h0
      obtain ⟨him, hre0, hreb⟩ := hs
      have : Fmap hℓ u = ((Fmap hℓ u).re : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre0] at hn
      linarith [bOf_lt_one hℓ]
    · rw [← Psi_exp]
      apply Psi_notMem_slit
      · rw [Complex.norm_exp]; unfold Rad; exact Real.exp_lt_exp.2 hu.1
      · rw [Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_lt_exp.2 h0
  have hne1 : ∀ u ∈ V, ‖W₀ u‖ ≠ 1 := fun u hu h1 =>
    hnotslit u hu (mem_slit_of_norm_one (bOf_pos hℓ) h1 (hrel₀ u (hVsub hu)))
  have hnc : ContinuousOn (fun u => ‖W₀ u‖) V := (hW₀d.continuousOn.mono hVsub).norm
  have h0V : (0 : ℂ) ∈ V := ⟨by simp; linarith, by simp⟩
  rcases lt_or_gt_of_ne (hne1 0 h0V) with hlt | hgt
  · -- use `1 / W₀`
    refine ⟨fun u => (W₀ u)⁻¹, fun u hu => ((hW₀d u hu).inv (hW₀ne u hu)), ?_, ?_⟩
    · intro u hu
      refine ⟨inv_ne_zero (hW₀ne u hu), ?_⟩
      have h := hrel₀ u hu
      have hne := hW₀ne u hu
      field_simp
      linear_combination h
    · intro u hu1 hu2
      have huV : u ∈ V := ⟨hu1, hu2⟩
      have hlt' : ‖W₀ u‖ < 1 := by
        by_contra hge
        rw [not_lt] at hge
        obtain ⟨x, hx, hx1⟩ := hVc.intermediate_value₂ h0V huV hnc continuousOn_const hlt.le hge
        exact hne1 x hx hx1
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 (hW₀ne u (hVsub huV)))).2 hlt'
  · refine ⟨W₀, hW₀d, fun u hu => ⟨hW₀ne u hu, hrel₀ u hu⟩, ?_⟩
    intro u hu1 hu2
    have huV : u ∈ V := ⟨hu1, hu2⟩
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨x, hx, hx1⟩ := hVc.intermediate_value₂ huV h0V hnc continuousOn_const hle hgt.le
    exact hne1 x hx hx1

end jouk

end Paper1Revision36
