import Mathlib

/-!
# Paper 1, Revision 46b: a maximum principle for harmonic functions on bounded open subsets of `ℂ`

Mathlib (pinned version) has harmonic functions (`InnerProductSpace.HarmonicOnNhd`), the local representation of
a harmonic function on a disc as the real part of a holomorphic function
(`HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`) and the maximum modulus principle for holomorphic functions,
but no maximum principle for harmonic functions. We prove the one needed for the uniqueness of harmonic measure:

* `harmonic_eventually_eq_of_le`: a harmonic function with an interior maximum is constant near that point
  (via `exp ∘ F` with `Re F = v` on a disc and the maximum modulus principle);
* `harmonic_le_zero_of_tendsto`: if `U` is open and bounded, `v` is harmonic on `U` and `v(w) → 0` as `w → q`
  within `U` for every `q ∈ closure U \ U`, then `v ≤ 0` on `U`;
* `harmonic_eqOn_of_tendsto`: two harmonic functions on a bounded open set with the same boundary limits at every
  point of `closure U \ U` agree on `U`.

No connectedness of `U` is needed: the set where the maximum is attained is compact and open in `ℂ`.
-/

namespace Paper1Revision46

open Complex Set Filter Topology InnerProductSpace

/-- **Strong maximum principle, local form.** A harmonic function on an open set `U` that attains its supremum
over `U` at `p ∈ U` is constant in a neighbourhood of `p`. -/
theorem harmonic_eventually_eq_of_le {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} (hv : HarmonicOnNhd v U)
    {p : ℂ} (hp : p ∈ U) (hmax : ∀ w ∈ U, v w ≤ v p) : ∀ᶠ w in 𝓝 p, v w = v p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨F, hFa, hFre⟩ := (hv.mono hball).exists_analyticOnNhd_ball_re_eq
  have hball_nhds : Metric.ball p r ∈ 𝓝 p := Metric.ball_mem_nhds p hr
  have hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun z => Complex.exp (F z)) z :=
    Filter.eventually_of_mem hball_nhds fun z hz => (hFa z hz).differentiableAt.cexp
  have hnorm : ∀ z ∈ Metric.ball p r, ‖Complex.exp (F z)‖ = Real.exp (v z) := by
    intro z hz
    have h1 : (F z).re = v z := hFre hz
    rw [Complex.norm_exp, h1]
  have hloc : IsLocalMax (norm ∘ fun z => Complex.exp (F z)) p := by
    filter_upwards [hball_nhds] with z hz
    simp only [Function.comp_apply]
    rw [hnorm z hz, hnorm p (Metric.mem_ball_self hr)]
    exact Real.exp_le_exp.mpr (hmax z (hball hz))
  filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hloc, hball_nhds] with z hz hzb
  have h := congrArg norm hz
  rw [hnorm z hzb, hnorm p (Metric.mem_ball_self hr)] at h
  exact Real.exp_injective h

/-- **Maximum principle on a bounded open set.** If `v` is harmonic on the bounded open set `U ⊆ ℂ` and
`v(w) → 0` as `w → q` within `U` for every boundary point `q ∈ closure U \ U`, then `v ≤ 0` on `U`. -/
theorem harmonic_le_zero_of_tendsto {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : ℂ → ℝ} (hv : HarmonicOnNhd v U)
    (hbd : ∀ q ∈ closure U, q ∉ U → Tendsto v (𝓝[U] q) (𝓝 0)) : ∀ w ∈ U, v w ≤ 0 := by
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
        exact eventually_nhdsWithin_iff.mp ((hbd q hqcl hqU).eventually (gt_mem_nhds hpos))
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

/-- **Uniqueness for the Dirichlet problem.** Two harmonic functions on a bounded open set `U ⊆ ℂ` that have
the same limit at every boundary point `q ∈ closure U \ U` agree on `U`. -/
theorem harmonic_eqOn_of_tendsto {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {u₁ u₂ : ℂ → ℝ} (h₁ : HarmonicOnNhd u₁ U) (h₂ : HarmonicOnNhd u₂ U)
    (hbd : ∀ q ∈ closure U, q ∉ U →
      ∃ c : ℝ, Tendsto u₁ (𝓝[U] q) (𝓝 c) ∧ Tendsto u₂ (𝓝[U] q) (𝓝 c)) :
    EqOn u₁ u₂ U := by
  have key : ∀ {f g : ℂ → ℝ}, HarmonicOnNhd f U → HarmonicOnNhd g U →
      (∀ q ∈ closure U, q ∉ U →
        ∃ c : ℝ, Tendsto f (𝓝[U] q) (𝓝 c) ∧ Tendsto g (𝓝[U] q) (𝓝 c)) →
      ∀ w ∈ U, f w ≤ g w := by
    intro f g hf hg hfg w hw
    have h := harmonic_le_zero_of_tendsto hU hUb (hf.sub hg) (fun q hq hqU => by
      obtain ⟨c, hc1, hc2⟩ := hfg q hq hqU
      have h := hc1.sub hc2
      rw [sub_self] at h
      exact h) w hw
    simpa [sub_nonpos] using h
  intro w hw
  exact le_antisymm (key h₁ h₂ hbd w hw) (key h₂ h₁ (fun q hq hqU => by
    obtain ⟨c, hc1, hc2⟩ := hbd q hq hqU
    exact ⟨c, hc2, hc1⟩) w hw)

end Paper1Revision46
