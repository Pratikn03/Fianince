import PublicationRevision94d4

/-!
# Paper 1, Revision 94d9: the definition of `h`, the comparison of `h_ρ` with `h`, and truncation

* `harmonicMeasure_defined`: existence and uniqueness of the bounded harmonic function with the printed boundary limits.
* `reversed_boundary`: exchanging the boundary values gives `1 - h`. `gamma_lt_h`: `γ(z) < h(z)` on `(b, 1)`.
* `harmonicMeasureR_exists`, `harmonicMeasureR_sub_le`: `h_ρ` exists and `0 ≤ h_ρ - h ≤ C (1 - ρ)`, the comparison step
  in the printed proof of Lemma A.
* `truncation_order`: the criterion over truncation depths is of order `B^(1-γ) δ^γ`.
-/

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

open Paper1Revision35 (slitSet)
open Paper1Revision46 (slitDisk slitHarmonicMeasure IsSlitHarmonicMeasure harmonic_eventually_eq_of_le)

/-! ## The definition of `h` -/

/-- **The definition of `h` (Main text, Section 7.4).** There is a bounded harmonic function on the slit disk
`{|w| < 1} \ [0, b]` with boundary limit `1` at every point of the circle and `0` at every point of the slit, and any
two such functions agree on the slit disk. -/
theorem harmonicMeasure_defined {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ ω : ℂ → ℝ, (HarmonicOnNhd ω (slitDisk b) ∧ (∃ M : ℝ, ∀ w ∈ slitDisk b, |ω w| ≤ M) ∧
        (∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 1)) ∧
        ∀ ξ ∈ slitSet b, Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 0)) ∧
      ∀ ω' : ℂ → ℝ, (HarmonicOnNhd ω' (slitDisk b) ∧ (∃ M : ℝ, ∀ w ∈ slitDisk b, |ω' w| ≤ M) ∧
        (∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto ω' (𝓝[slitDisk b] ξ) (𝓝 1)) ∧
        ∀ ξ ∈ slitSet b, Tendsto ω' (𝓝[slitDisk b] ξ) (𝓝 0)) → EqOn ω' ω (slitDisk b) := by
  obtain ⟨ω, h, hu⟩ := Paper1Revision46.slitHarmonicMeasure_existsUnique hb hb1
  exact ⟨ω, ⟨h.harmonic, h.bounded, h.tendsto_outer, h.tendsto_slit⟩,
    fun ω' h' => hu ω' ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2⟩⟩

/-- Reversing the two boundary values changes `h` to `1 - h`. -/
theorem reversed_boundary {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {v : ℂ → ℝ} (hv : HarmonicOnNhd v (slitDisk b))
    (hbd : ∃ M : ℝ, ∀ w ∈ slitDisk b, |v w| ≤ M) (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto v (𝓝[slitDisk b] ξ) (𝓝 0))
    (h1 : ∀ ξ ∈ slitSet b, Tendsto v (𝓝[slitDisk b] ξ) (𝓝 1)) :
    ∀ w ∈ slitDisk b, v w = 1 - slitHarmonicMeasure b w := by
  have hc : HarmonicOnNhd (fun _ : ℂ => (1:ℝ)) (slitDisk b) := fun _ _ => harmonicAt_const _
  have h : IsSlitHarmonicMeasure b ((fun _ : ℂ => (1:ℝ)) - v) := by
    refine ⟨hc.sub hv, ?_, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · obtain ⟨M, hM⟩ := hbd
      exact ⟨1 + M, fun w hw => (abs_sub _ _).trans (by simpa using hM w hw)⟩
    · have := (tendsto_const_nhds (x := (1:ℝ))).sub (h0 ξ hξ)
      rwa [sub_zero] at this
    · have := (tendsto_const_nhds (x := (1:ℝ))).sub (h1 ξ hξ)
      rwa [sub_self] at this
  intro w hw
  have := h.eqOn (Paper1Revision46.slitHarmonicMeasure_spec hb hb1) hw
  simp only [Pi.sub_apply] at this
  linarith

/-- `γ(z) = log(z/b)/log(1/b) < h(z)` for `z ∈ (b, 1)`. -/
theorem gamma_lt_h {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < slitHarmonicMeasure b z :=
  Paper1Revision46.slitHarmonicMeasure_gt_gamma hb hb1 hz

/-! ## The comparison of `h_ρ` with `h` in the proof of Lemma A -/

/-- **Maximum principle on a bounded open set, with nonpositive boundary limits.** If `v` is harmonic on the
bounded open set `U ⊆ ℂ` and `v(w)` has a limit `c ≤ 0` as `w → q` within `U` for every
boundary point `q ∈ closure U \ U`, then `v ≤ 0` on `U`. -/
theorem harmonic_nonpos_of_boundary {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : ℂ → ℝ} (hv : HarmonicOnNhd v U)
    (hbd : ∀ q ∈ closure U, q ∉ U → ∃ c ≤ 0, Tendsto v (𝓝[U] q) (𝓝 c)) : ∀ w ∈ U, v w ≤ 0 := by
  intro w₀ hw₀
  by_contra hpos'
  have hpos : 0 < v w₀ := not_le.mp hpos'
  have hcont : ∀ q ∈ U, ContinuousAt v q := fun q hq =>
    hv.continuousOn.continuousAt (hU.mem_nhds hq)
  -- the superlevel set `K = {w ∈ U | v w₀ ≤ v w}` is compact
  set K : Set ℂ := {w | w ∈ U ∧ v w₀ ≤ v w} with hK
  have hKU : K ⊆ U := fun w hw => hw.1
  have hKclosed : IsClosed K := by
    rw [← closure_subset_iff_isClosed]
    intro q hq
    by_contra hqK
    have hev : ∀ᶠ w in 𝓝 q, w ∈ U → v w < v w₀ := by
      by_cases hqU : q ∈ U
      · have hlt : v q < v w₀ := by
          by_contra h
          exact hqK ⟨hqU, not_lt.mp h⟩
        exact ((hcont q hqU).eventually (gt_mem_nhds hlt)).mono fun w hw _ => hw
      · have hqcl : q ∈ closure U := closure_mono hKU hq
        obtain ⟨c, hc, hlim⟩ := hbd q hqcl hqU
        exact eventually_nhdsWithin_iff.mp (hlim.eventually (gt_mem_nhds (hc.trans_lt hpos)))
    obtain ⟨w, hwK, hw⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually hev).exists
    exact absurd hwK.2 (not_le.mpr (hw hwK.1))
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed (hUb.subset hKU)
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨w₀, hw₀, le_rfl⟩ (hv.continuousOn.mono hKU)
  have hglob : ∀ w ∈ U, v w ≤ v p := by
    intro w hw
    by_cases h : v w₀ ≤ v w
    · exact isMaxOn_iff.mp hpmax w ⟨hw, h⟩
    · exact (not_le.mp h).le.trans hpK.2
  -- the set `S` where the maximum is attained is open and closed in `ℂ`
  set S : Set ℂ := {w | w ∈ U ∧ v w = v p} with hS
  have hSK : S ⊆ K := fun w hw => ⟨hw.1, by rw [hw.2]; exact hpK.2⟩
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hmax' : ∀ x ∈ U, v x ≤ v w := fun x hx => by rw [hw.2]; exact hglob x hx
    filter_upwards [harmonic_eventually_eq_of_le hU hv hw.1 hmax', hU.mem_nhds hw.1] with x hx hxU
    exact ⟨hxU, hx.trans hw.2⟩
  have hSclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro q hq
    have hqK : q ∈ K := hKclosed.closure_subset (closure_mono hSK hq)
    refine ⟨hqK.1, le_antisymm (hglob q hqK.1) ?_⟩
    by_contra hlt'
    have hlt : v q < v p := not_le.mp hlt'
    have hev := (hcont q hqK.1).eventually (gt_mem_nhds hlt)
    obtain ⟨x, hxS, hx⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually hev).exists
    exact absurd hxS.2 (ne_of_lt hx)
  rcases isClopen_iff.mp ⟨hSclosed, hSopen⟩ with h | h
  · have hpS : p ∈ S := ⟨hpK.1, rfl⟩
    rw [h] at hpS
    exact hpS
  · obtain ⟨r, hr⟩ := hUb.subset_closedBall 0
    have hx : ((|r| + 1 : ℝ) : ℂ) ∈ S := by rw [h]; exact mem_univ _
    have hxr := hr hx.1
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hxr
    linarith [le_abs_self r]

/-- The slit disk of radius `ρ`: `Ω_ρ = {|w| < ρ} \ [0, b]`. -/
def slitDiskR (b ρ : ℝ) : Set ℂ := {w : ℂ | ‖w‖ < ρ ∧ w ∉ slitSet b}

/-- `ω` is the harmonic measure of the circle `{|w| = ρ}` in `Ω_ρ`. -/
structure IsHarmonicMeasureR (b ρ : ℝ) (ω : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd ω (slitDiskR b ρ)
  bounded : ∃ M : ℝ, ∀ w ∈ slitDiskR b ρ, |ω w| ≤ M
  tendsto_outer : ∀ ξ : ℂ, ‖ξ‖ = ρ → Tendsto ω (𝓝[slitDiskR b ρ] ξ) (𝓝 1)
  tendsto_slit : ∀ ξ ∈ slitSet b, Tendsto ω (𝓝[slitDiskR b ρ] ξ) (𝓝 0)

theorem slitDiskR_eq (b ρ : ℝ) : slitDiskR b ρ = Metric.ball (0 : ℂ) ρ \ slitSet b := by
  ext w; simp [slitDiskR]

theorem isOpen_slitDiskR (b ρ : ℝ) : IsOpen (slitDiskR b ρ) := by
  rw [slitDiskR_eq]; exact Metric.isOpen_ball.sdiff (Paper1Revision46.isClosed_slitSet b)

theorem isBounded_slitDiskR (b ρ : ℝ) : Bornology.IsBounded (slitDiskR b ρ) := by
  rw [slitDiskR_eq]; exact Metric.isBounded_ball.subset sdiff_subset

theorem boundaryR {b ρ : ℝ} {q : ℂ} (hq : q ∈ closure (slitDiskR b ρ)) (hqΩ : q ∉ slitDiskR b ρ) :
    ‖q‖ = ρ ∨ q ∈ slitSet b := by
  have h1 : ‖q‖ ≤ ρ := closure_minimal (fun w (hw : w ∈ slitDiskR b ρ) => hw.1.le)
    (isClosed_le continuous_norm continuous_const) hq
  rcases h1.lt_or_eq with h | h
  · right
    by_contra hs
    exact hqΩ ⟨h, hs⟩
  · exact Or.inl h

theorem mem_slitSet_div {b ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} : w / ρ ∈ slitSet (b / ρ) ↔ w ∈ slitSet b := by
  have h1 : 0 ≤ w.re / ρ ↔ 0 ≤ w.re := by rw [le_div_iff₀ hρ, zero_mul]
  simp only [slitSet, mem_ofPred_eq, Complex.div_ofReal_im, Complex.div_ofReal_re, div_eq_zero_iff, hρ.ne', or_false,
    h1, div_le_div_iff_of_pos_right hρ]

theorem harmonicAt_comp_div {u : ℂ → ℝ} {ρ : ℝ} {p : ℂ} (h : HarmonicAt u (p / ρ)) :
    HarmonicAt (fun w => u (w / ρ)) p := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually
  obtain ⟨F, hFa, hFre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := u) (z := p / ρ) (R := r) hball
  have hcont : Continuous fun w : ℂ => w / (ρ : ℂ) := by fun_prop
  have hF : AnalyticAt ℂ (fun w => F (w / ρ)) p := by
    have hdiv : AnalyticAt ℂ (fun w : ℂ => w / (ρ : ℂ)) p := by
      simp_rw [div_eq_mul_inv]
      exact analyticAt_id.mul analyticAt_const
    exact AnalyticAt.comp (g := F) (f := fun w : ℂ => w / (ρ : ℂ)) (hFa _ (Metric.mem_ball_self hr)) hdiv
  refine (harmonicAt_congr_nhds ?_).1 hF.harmonicAt_re
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (p / ρ) hr)] with w hw
  exact hFre hw

/-- `h_ρ` exists: it is `h` for the slit `[0, b/ρ]`, scaled. -/
theorem harmonicMeasureR_exists {b ρ : ℝ} (hb : 0 < b) (hbρ : b < ρ) :
    IsHarmonicMeasureR b ρ fun w => slitHarmonicMeasure (b / ρ) (w / ρ) := by
  have hρ : 0 < ρ := hb.trans hbρ
  have hs := Paper1Revision46.slitHarmonicMeasure_spec (div_pos hb hρ) ((div_lt_one hρ).2 hbρ)
  have hmem : ∀ w, w ∈ slitDiskR b ρ ↔ w / ρ ∈ slitDisk (b / ρ) := fun w => by
    simp only [slitDiskR, slitDisk, mem_ofPred_eq, mem_slitSet_div hρ, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, div_lt_one hρ]
  have hcont : Continuous fun w : ℂ => w / (ρ : ℂ) := by fun_prop
  have hmap : ∀ ξ, Tendsto (fun w : ℂ => w / (ρ : ℂ)) (𝓝[slitDiskR b ρ] ξ) (𝓝[slitDisk (b / ρ)] (ξ / ρ)) := fun ξ =>
    tendsto_nhdsWithin_iff.2 ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw => (hmem w).1 hw⟩
  refine ⟨fun w hw => harmonicAt_comp_div (hs.harmonic _ ((hmem w).1 hw)), ?_, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨M, hM⟩ := hs.bounded
    exact ⟨M, fun w hw => hM _ ((hmem w).1 hw)⟩
  · refine (hs.tendsto_outer (ξ / ρ) ?_).comp (hmap ξ)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, hξ, div_self hρ.ne']
  · exact (hs.tendsto_slit (ξ / ρ) ((mem_slitSet_div hρ).2 hξ)).comp (hmap ξ)

/-- **The comparison step in the proof of Lemma A**: `0 ≤ h_ρ - h ≤ C (1 - ρ)` on `Ω_ρ`, with one `C` for all
`ρ ∈ (b, 1)`. -/
theorem harmonicMeasureR_sub_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ Ioo b 1, ∀ ω : ℂ → ℝ, IsHarmonicMeasureR b ρ ω → ∀ w ∈ slitDiskR b ρ,
      0 ≤ ω w - slitHarmonicMeasure b w ∧ ω w - slitHarmonicMeasure b w ≤ C * (1 - ρ) := by
  obtain ⟨C, hC, hbd⟩ := Paper1Revision46.slitHarmonicMeasure_one_sub_le hb hb1
  refine ⟨C, hC, fun ρ hρ ω hω => ?_⟩
  have hs := Paper1Revision46.slitHarmonicMeasure_spec hb hb1
  have hsub : slitDiskR b ρ ⊆ slitDisk b := fun w hw => ⟨hw.1.trans hρ.2, hw.2⟩
  have hd := hω.harmonic.sub fun w hw => hs.harmonic w (hsub hw)
  have hconst : ∀ a : ℝ, HarmonicOnNhd (fun _ : ℂ => a) (slitDiskR b ρ) := fun _ _ _ => harmonicAt_const _
  have hlim : ∀ q ∈ closure (slitDiskR b ρ), q ∉ slitDiskR b ρ → ∃ c, 0 ≤ c ∧ c ≤ C * (1 - ρ) ∧
      Tendsto (ω - slitHarmonicMeasure b) (𝓝[slitDiskR b ρ] q) (𝓝 c) := by
    intro q hq hqΩ
    rcases boundaryR hq hqΩ with h | h
    · have hqs : q ∈ slitDisk b := ⟨by rw [h]; exact hρ.2, fun hsl => by
        have := Paper1Revision36.norm_le_of_mem_slitSet hsl
        linarith [hρ.1]⟩
      refine ⟨1 - slitHarmonicMeasure b q, ?_, ?_, (hω.tendsto_outer q h).sub ?_⟩
      · linarith [(Paper1Revision46.slitHarmonicMeasure_mem_Ioo hb hb1 hqs).2]
      · have := hbd q hqs
        rwa [h] at this
      · exact (hs.harmonic.continuousOn.continuousAt
          ((Paper1Revision46.isOpen_slitDisk b).mem_nhds hqs)).tendsto.mono_left nhdsWithin_le_nhds
    · refine ⟨0, le_rfl, mul_nonneg hC.le (by linarith [hρ.2]), ?_⟩
      have := (hω.tendsto_slit q h).sub ((hs.tendsto_slit q h).mono_left (nhdsWithin_mono q hsub))
      rwa [sub_zero] at this
  intro w hw
  constructor
  · have h := harmonic_nonpos_of_boundary (isOpen_slitDiskR b ρ) (isBounded_slitDiskR b ρ) ((hconst 0).sub hd)
      (fun q hq hqΩ => by
        obtain ⟨c, h0, -, ht⟩ := hlim q hq hqΩ
        exact ⟨0 - c, by linarith, (tendsto_const_nhds (x := (0:ℝ))).sub ht⟩) w hw
    simp only [Pi.sub_apply] at h
    linarith
  · have h := harmonic_nonpos_of_boundary (isOpen_slitDiskR b ρ) (isBounded_slitDiskR b ρ)
      (hd.sub (hconst (C * (1 - ρ))))
      (fun q hq hqΩ => by
        obtain ⟨c, -, h1, ht⟩ := hlim q hq hqΩ
        exact ⟨c - C * (1 - ρ), by linarith, ht.sub (tendsto_const_nhds (x := C * (1 - ρ)))⟩) w hw
    simp only [Pi.sub_apply] at h
    linarith

/-! ## The order of the criterion over truncation depths -/

/-- The truncated geometric coefficients `c_t = z^(-(t+1))` for `t < n`, zero otherwise. -/
noncomputable def truncCoef (z : ℝ) (n : ℕ) : L2R :=
  toL2 (fun t => if t ∈ Finset.range n then (z ^ (t + 1))⁻¹ else 0)
    (summable_of_ne_finset_zero (s := Finset.range n) fun t ht => by rw [ite_eq_right ht]; simp)

theorem truncCoef_apply (z : ℝ) (n t : ℕ) :
    truncCoef z n t = if t ∈ Finset.range n then (z ^ (t + 1))⁻¹ else 0 := rfl

/-- The approximation error of truncation is largest at `r = b` and equals `(b/z)^n/(z - b)`. -/
theorem gapR_trunc {b z : ℝ} (hb : 0 ≤ b) (hz : b < z) (n : ℕ) :
    gapR b z (truncCoef z n) = (b / z) ^ n / (z - b) := by
  have hz0 : 0 < z := hb.trans_lt hz
  have hval : ∀ r : Icc (0:ℝ) b, |1 / (z - r) - ∑' t, truncCoef z n t * (r : ℝ) ^ t| = (r / z) ^ n / (z - r) := by
    intro r
    have hzr : 0 < z - r := by linarith [r.2.2]
    have hr0 : 0 ≤ (r : ℝ) / z := div_nonneg r.2.1 hz0.le
    have hr1 : (r : ℝ) / z ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hz0.ne']; linarith
    have hs : ∑' t, truncCoef z n t * (r : ℝ) ^ t = z⁻¹ * ∑ t ∈ Finset.range n, ((r : ℝ) / z) ^ t := by
      rw [tsum_eq_sum (s := Finset.range n) fun t ht => by rw [truncCoef_apply, ite_eq_right ht, zero_mul],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [truncCoef_apply, ite_eq_left ht, div_pow, pow_succ]
      field_simp
    have hne : (r : ℝ) / z - 1 ≠ 0 := sub_ne_zero.2 hr1
    have e : 1 / (z - r) - ∑' t, truncCoef z n t * (r : ℝ) ^ t = (r / z) ^ n / (z - r) := by
      rw [hs, geom_sum_eq hr1]
      have : (r : ℝ) / z - 1 = -(z - r) / z := by field_simp; ring
      rw [this]
      field_simp
      ring
    rw [e, abs_of_nonneg (by positivity)]
  unfold gapR
  simp_rw [hval]
  have hne : Nonempty (Icc (0:ℝ) b) := ⟨⟨0, le_rfl, hb⟩⟩
  have hle : ∀ r : Icc (0:ℝ) b, ((r : ℝ) / z) ^ n / (z - r) ≤ (b / z) ^ n / (z - b) := fun r => by
    have h1 : 0 ≤ (r : ℝ) / z := div_nonneg r.2.1 hz0.le
    have h2 : (r : ℝ) ≤ b := r.2.2
    have h3 : 0 < z - b := by linarith
    gcongr
  exact le_antisymm (ciSup_le hle) (le_ciSup (f := fun r : Icc (0:ℝ) b => ((r : ℝ) / z) ^ n / (z - r))
    ⟨_, by rintro _ ⟨r, rfl⟩; exact hle r⟩ ⟨b, hb, le_rfl⟩)

/-- `z^(-n) ≤ ‖c‖₂ ≤ z^(-n)/√(1 - z²)` for the truncated coefficients, `n ≥ 1`. -/
theorem norm_truncCoef {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {n : ℕ} (hn : 1 ≤ n) :
    (z ^ n)⁻¹ ≤ ‖truncCoef z n‖ ∧ ‖truncCoef z n‖ ≤ (z ^ n)⁻¹ / Real.sqrt (1 - z ^ 2) := by
  have hsq : 0 < 1 - z ^ 2 := by nlinarith
  have hnorm : ‖truncCoef z n‖ ^ 2 = ∑ t ∈ Finset.range n, ((z ^ (t + 1))⁻¹) ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range n) fun t ht => by rw [truncCoef_apply, ite_eq_right ht]; simp]
    exact Finset.sum_congr rfl fun t ht => by rw [truncCoef_apply, ite_eq_left ht, Real.norm_eq_abs, sq_abs]
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm]
    have h := Finset.single_le_sum (f := fun t => ((z ^ (t + 1))⁻¹) ^ 2) (fun t _ => sq_nonneg _)
      (Finset.mem_range.2 (show n - 1 < n by omega))
    simpa [Nat.sub_add_cancel hn] using h
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnorm, div_pow, Real.sq_sqrt hsq.le, le_div_iff₀ hsq]
    have h : ∀ m : ℕ, (∑ t ∈ Finset.range m, ((z ^ (t + 1))⁻¹) ^ 2) * (1 - z ^ 2) ≤ ((z ^ m)⁻¹) ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul]
        have e : ((z ^ (m + 1))⁻¹) ^ 2 * (1 - z ^ 2) = ((z ^ (m + 1))⁻¹) ^ 2 - ((z ^ m)⁻¹) ^ 2 := by
          rw [pow_succ]; field_simp; ring
        linarith
    exact h n

/-- **The order of the criterion over truncation depths**, with `γ(z) = log(z/b)/log(1/b)`: the infimum over the depth
`n` of `δ‖c‖₂ + B sup |1/(z - r) - p_c(r)|`, `c` the truncated geometric coefficients, lies between `B^(1-γ) δ^γ` and
`C B^(1-γ) δ^γ` for all `0 < δ ≤ B`. -/
theorem truncation_order {b z : ℝ} (hb : 0 < b) (hz : z ∈ Ioo b 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B δ : ℝ, 0 < δ → δ ≤ B →
      B ^ (1 - Real.log (z / b) / Real.log (1 / b)) * δ ^ (Real.log (z / b) / Real.log (1 / b)) ≤
          ⨅ n, (δ * ‖truncCoef z n‖ + B * gapR b z (truncCoef z n)) ∧
        ⨅ n, (δ * ‖truncCoef z n‖ + B * gapR b z (truncCoef z n)) ≤
          C * (B ^ (1 - Real.log (z / b) / Real.log (1 / b)) * δ ^ (Real.log (z / b) / Real.log (1 / b))) := by
  have hz0 : 0 < z := hb.trans hz.1
  have hb1 : b < 1 := hz.1.trans hz.2
  have hsq : 0 < 1 - z ^ 2 := by nlinarith [hz.2]
  have hzb : 0 < z - b := by linarith [hz.1]
  have hlb : Real.log b < 0 := Real.log_neg hb hb1
  set γ := Real.log (z / b) / Real.log (1 / b) with hγ
  have hγl : γ * Real.log b = -(Real.log z - Real.log b) := by
    rw [hγ, Real.log_div hz0.ne' hb.ne', one_div, Real.log_inv, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.2 hlb.ne)]
    ring
  have hγ0 : 0 < γ := div_pos (Real.log_pos ((one_lt_div hb).2 hz.1)) (Real.log_pos (one_lt_one_div hb hb1))
  have hγ1 : γ < 1 := by
    have : Real.log z < 0 := Real.log_neg hz0 hz.2
    nlinarith
  have hzpow : ∀ n : ℕ, z ^ n = (b ^ n) ^ (1 - γ) := fun n => by
    rw [← Real.rpow_natCast b n, ← Real.rpow_mul hb.le, mul_comm, Real.rpow_mul hb.le, Real.rpow_natCast]
    congr 1
    rw [Real.rpow_def_of_pos hb, mul_sub, mul_one, mul_comm _ γ, hγl]
    rw [show Real.log b - -(Real.log z - Real.log b) = Real.log z by ring]
    exact (Real.exp_log hz0).symm
  have hqpow : ∀ n : ℕ, (b / z) ^ n = (b ^ n) ^ γ := fun n => by
    rw [div_pow, hzpow n, Real.rpow_sub (pow_pos hb n), Real.rpow_one]
    have := Real.rpow_pos_of_pos (pow_pos hb n) γ
    have := pow_pos hb n
    field_simp
  have hcrit0 : ∀ B δ : ℝ, 0 < δ → δ ≤ B → ∀ n, 0 ≤ δ * ‖truncCoef z n‖ + B * gapR b z (truncCoef z n) :=
    fun B δ hδ hδB n => by
      have := gapR_nonneg b z (truncCoef z n)
      have : 0 < B := hδ.trans_le hδB
      positivity
  refine ⟨1 / (z - b) + (b ^ (1 - γ))⁻¹ / Real.sqrt (1 - z ^ 2), by positivity, fun B δ hδ hδB => ?_⟩
  have hB : 0 < B := hδ.trans_le hδB
  set x := δ / B with hx
  have hx0 : 0 < x := div_pos hδ hB
  have hx1 : x ≤ 1 := (div_le_one hB).2 hδB
  have hδx : δ = x * B := by rw [hx]; field_simp
  have htarget : B ^ (1 - γ) * δ ^ γ = B * x ^ γ := by
    rw [hδx, Real.mul_rpow hx0.le hB.le, Real.rpow_sub hB, Real.rpow_one]
    have := Real.rpow_pos_of_pos hB γ
    field_simp
  have htarget2 : δ * (x ^ (1 - γ))⁻¹ = B * x ^ γ := by
    rw [hδx, Real.rpow_sub hx0, Real.rpow_one]
    have := Real.rpow_pos_of_pos hx0 γ
    field_simp
  rw [htarget]
  constructor
  · refine le_ciInf fun n => ?_
    have hy : 0 < b ^ n := pow_pos hb n
    have hgap := gapR_trunc hb.le hz.1 n
    have hnn := gapR_nonneg b z (truncCoef z n)
    by_cases hc : x ≤ b ^ n
    · have h1 : x ^ γ ≤ (b ^ n) ^ γ := Real.rpow_le_rpow hx0.le hc hγ0.le
      have h2 : x ^ γ ≤ gapR b z (truncCoef z n) := by
        rw [hgap, hqpow n, le_div_iff₀ hzb]
        have : 0 ≤ x ^ γ := (Real.rpow_pos_of_pos hx0 γ).le
        nlinarith [hz.2]
      have h3 := mul_le_mul_of_nonneg_left h2 hB.le
      have h4 : 0 ≤ δ * ‖truncCoef z n‖ := by positivity
      linarith
    · push Not at hc
      have hn : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h, pow_zero] at hc; linarith
        · exact h
      have h1 := (norm_truncCoef hz0 hz.2 hn).1
      have h2 : (b ^ n) ^ (1 - γ) ≤ x ^ (1 - γ) := Real.rpow_le_rpow hy.le hc.le (by linarith)
      have h3 : (x ^ (1 - γ))⁻¹ ≤ ‖truncCoef z n‖ := by
        refine le_trans ?_ h1
        rw [hzpow n]
        exact inv_anti₀ (Real.rpow_pos_of_pos hy _) h2
      have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
      rw [htarget2] at h4
      have h5 : 0 ≤ B * gapR b z (truncCoef z n) := by positivity
      linarith
  · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hx0 hx1 hb hb1
    refine (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact hcrit0 B δ hδ hδB n⟩ (m + 1)).trans ?_
    have hy : 0 < b ^ (m + 1) := pow_pos hb _
    have h1 := (norm_truncCoef hz0 hz.2 (Nat.le_add_left 1 m)).2
    have h2 : gapR b z (truncCoef z (m + 1)) ≤ x ^ γ / (z - b) := by
      rw [gapR_trunc hb.le hz.1, hqpow]
      have := Real.rpow_le_rpow hy.le hm1.le hγ0.le
      gcongr
    have h3 : (z ^ (m + 1))⁻¹ ≤ (b ^ (1 - γ))⁻¹ * (x ^ (1 - γ))⁻¹ := by
      rw [hzpow, ← mul_inv, ← Real.mul_rpow hb.le hx0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hm2 hb.le
    have h4 : δ * ‖truncCoef z (m + 1)‖ ≤ (b ^ (1 - γ))⁻¹ / Real.sqrt (1 - z ^ 2) * (B * x ^ γ) := by
      calc δ * ‖truncCoef z (m + 1)‖ ≤ δ * ((b ^ (1 - γ))⁻¹ * (x ^ (1 - γ))⁻¹ / Real.sqrt (1 - z ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) hδ.le
            gcongr
        _ = (b ^ (1 - γ))⁻¹ / Real.sqrt (1 - z ^ 2) * (δ * (x ^ (1 - γ))⁻¹) := by ring
        _ = _ := by rw [htarget2]
    have h5 := mul_le_mul_of_nonneg_left h2 hB.le
    calc _ ≤ (b ^ (1 - γ))⁻¹ / Real.sqrt (1 - z ^ 2) * (B * x ^ γ) + B * (x ^ γ / (z - b)) := add_le_add h4 h5
      _ = _ := by ring

end Paper1Revision94D
