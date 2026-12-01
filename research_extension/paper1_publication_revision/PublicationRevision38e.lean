import PublicationRevision38d

/-!
# Paper 1, Revision 38e: the two alternatives of Main Theorem 7.4(ii)

From a reference population in the class and a small centered signed direction, two finite
populations in the class with halved margins, explicit total-variation, tap-difference and
post-cut budget separation bounds. The minus alternative keeps the reference post-cut root
exactly, so no upper modulus (Lemma B) is needed for the separation.
-/

open Set Filter Topology
open Paper1Revision32 Paper1Revision33

namespace Paper1Revision38

set_option maxHeartbeats 1600000 in
/-- **Main Theorem 7.4(ii), deterministic part.** From a reference population in the class
with strict margins, an interior memory and `Q'(z0) ≠ 0`, every small centered signed
direction `ν` on `[0, b]` with `G_ν(z0) > 0` yields two finite populations in the class with
halved margins, within total variation `Ctv |ν|` of the reference, whose taps differ by
`(κ*(D)) k_j(ν)`, and whose post-cut budgets differ by at least
`Cg G_ν(z0) - Ce (√N ‖k(ν)‖ + |ν| b^N)`. -/
theorem slit_pair_alternatives {ι : Type*} [DecidableEq ι] (s0 : Finset ι) (w0 r0 : ι → ℝ)
    (a t c θ b μ f D z0 δ1 ν κp m : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hb1 : b < 1)
    (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hr1 : r0 i1 ∈ Ioo 0 b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ τs > 0, ∃ Ctv > 0, ∃ Cg > 0, ∃ Ce ≥ 0, ∀ (S : Finset ℝ) (νd : ℝ → ℝ) (Bv Kk : ℝ) (N : ℕ),
      (∀ x ∈ S, x ∈ Icc 0 b) → (∀ x ∉ S, νd x = 0) → (∑ x ∈ S, νd x) = 0 →
      (∑ x ∈ S, |νd x|) ≤ Bv → Bv ≤ τs → 0 < (∑ x ∈ S, νd x / (z0 - x)) →
      Summable (fun j : ℕ => (∑ x ∈ S, νd x * x ^ j) ^ 2) →
      (∑' j : ℕ, (∑ x ∈ S, νd x * x ^ j) ^ 2) ≤ Kk →
      ∃ (T : Finset (ι ⊕ ℝ)) (wP wM : ι ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass a t c θ b f T wP (pairMemory r0) D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClass a t c θ b f T wM (pairMemory r0) D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ k ∈ T, |wP k - refMass w0 k|) ≤ Ctv * Bv ∧
        (∑ k ∈ T, |wM k - refMass w0 k|) ≤ Ctv * Bv ∧
        (∀ j, populationTap T wP (pairMemory r0) D a (dealerImpact a t c D) j -
            populationTap T wM (pairMemory r0) D a (dealerImpact a t c D) j =
            (dealerImpact a t c D / D) * ∑ x ∈ S, νd x * x ^ j) ∧
        Cg * (∑ x ∈ S, νd x / (z0 - x)) - Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) ≤
          |priceCutBudget a RP (finiteStieltjes T wP (pairMemory r0) 1)
              (finiteStieltjes T wP (pairMemory r0) RP) -
            priceCutBudget a z0 (finiteStieltjes T wM (pairMemory r0) 1)
              (finiteStieltjes T wM (pairMemory r0) z0)| := by
  obtain ⟨_, hr0, hD, hpre0, hpre, hz0, hzf, hpost0, hslope0, habove0, hbud0⟩ := hcls
  set I := dealerImpact a t c with hIdef
  set S0 := finiteStieltjes s0 w0 r0 with hS0def
  set m0 := effectiveMass w0 r0 D a with hm0def
  have hDa : 0 < D - a := by linarith [hD.1]
  have hbf : b < f := by linarith
  have hb0 : 0 ≤ b := by linarith [hr1.1, hr1.2]
  have hzb : b < z0 := hbf.trans_le hz0.1
  have hw0n : ∀ i ∈ s0, 0 ≤ w0 i := fun i hi => (hw0 i hi).le
  have hWpos : 0 < ∑ i ∈ s0, w0 i :=
    (hw0 i1 hi1).trans_le (Finset.single_le_sum (fun i hi => (hw0 i hi).le) hi1)
  have hSpos (x : ℝ) (hx : x ∈ Icc f 1) : 0 < S0 x :=
    hWpos.trans_le (finite_stieltjes_mass_bounds s0 w0 r0 b μ x hμ (hfμ.trans hx.1) hx.2
      hw0n hr0).1
  have hf1 : f ≤ 1 := hD.1.trans hD.2
  have h1mem : (1:ℝ) ∈ Icc f 1 := ⟨hf1, le_rfl⟩
  have hIpos (x : ℝ) (hx : x ∈ Icc f 1) := dealerImpact_pos a t c f x ha ht hc hf hx
  have hz1 : z0 < 1 := by
    rcases lt_or_eq_of_le hz0.2 with h | h
    · exact h
    · exfalso
      rw [h] at hpost0
      have := mul_pos (mul_pos hθ (hIpos 1 h1mem).1) (hSpos 1 h1mem)
      linarith
  have hD1 : D < 1 := by
    have := mul_pos (hIpos D hD).1 (hSpos D hD); linarith
  have hDz : D < z0 := by
    have hval : D - 1 + θ * I D * S0 D < 0 := by
      have : I D * S0 D = 1 - D := by linarith
      nlinarith
    by_contra hcon
    push Not at hcon
    rcases lt_or_eq_of_le hcon with h | h
    · have := habove0 D ⟨h, hD.2⟩; linarith
    · rw [← h] at hval; linarith
  obtain ⟨rq, hrq, hqloc⟩ := strictDeriv_local_lower (cutQ a t c) _ z0
    (cutQ_hasStrictDerivAt a t c z0 ht ha (hf.trans_le hz0.1) hz1) hQ
  have hm0n : ∀ i ∈ s0, 0 ≤ m0 i := fun i hi => by
    simp only [hm0def, effectiveMass]
    exact div_nonneg (mul_nonneg (hw0n i hi) hDa.le) (by linarith [(hr0 i hi).2, hD.1])
  -- constants
  set dmin := min (r0 i1) (b - r0 i1) with hdmin
  have hdmin0 : 0 < dmin := lt_min hr1.1 (by linarith [hr1.2])
  set Cβ := 2 / ((z0 - b) * dmin) with hCβ
  have hCβ0 : 0 ≤ Cβ := by have := sub_pos.2 hzb; positivity
  set Cm := 2 + 2 * Cβ with hCm
  have hCm0 : 0 < Cm := by positivity
  set U := (∑ i ∈ s0, w0 i) + 1 with hU
  set LI := c / t + c * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / t ^ 2 with hLI
  have hLI0 : 0 ≤ LI := by positivity
  set K := 1 + θ * ((c / t) * (U / μ ^ 2) + LI * (U / μ)) with hK
  have hK0 : 0 < K := by have : 0 ≤ U := by positivity
                         positivity
  set Q' := deriv (cutQ a t c) z0 with hQ'
  set τ1 := κp * μ * (D - a) * t / (2 * c) with hτ1
  set τ2 := (ν / 2) * (D - a) / (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2))) with hτ2
  set τ3 := m * μ * t / (2 * c) with hτ3
  set τ4 := D - a with hτ4
  set τ5 := S0 1 * μ * (D - a) / 2 with hτ5
  set b1 := m0 i1 / (1 + Cβ) with hb1def
  set b2 := rq * ν * (D - a) * (z0 - b) * t / (2 * θ * c) with hb2def
  have hm0i1 : 0 < m0 i1 := by
    simp only [hm0def, effectiveMass]
    exact div_pos (mul_pos (hw0 i1 hi1) hDa) (by linarith [hr1.2, hD.1])
  have hS01 := hSpos 1 h1mem
  have hτ1p : 0 < τ1 := by positivity
  have hτ2p : 0 < τ2 := by
    have : 0 < θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)) := by positivity
    positivity
  have hτ3p : 0 < τ3 := by positivity
  have hτ5p : 0 < τ5 := by positivity
  have hb1p : 0 < b1 := by positivity
  have hb2p : 0 < b2 := by have := sub_pos.2 hzb; positivity
  set τs := min (min b1 b2) (min (min τ1 τ2) (min (min τ3 τ4) τ5) / Cm) with hτs
  have hτsp : 0 < τs := lt_min (lt_min hb1p hb2p)
    (div_pos (lt_min (lt_min hτ1p hτ2p) (lt_min (lt_min hτ3p hDa) hτ5p)) hCm0)
  set Cg := θ * (S0 1 / 2) * (|Q'| / 2) * (θ * (z0 * c / 2) * (z0 - D) / (D - a)) / K with hCg
  have hz0p : 0 < z0 := by linarith [hzb]
  have hCgp : 0 < Cg := by
    have : 0 < |Q'| := abs_pos.2 hQ
    have : 0 < z0 - D := sub_pos.2 hDz
    positivity
  set Ce := θ * |cutQ a t c z0| / (D - a) * (1 + 1 / (1 - b)) with hCe
  have hCe0 : 0 ≤ Ce := by have := sub_pos.2 hb1; positivity
  refine ⟨τs, hτsp, Cm / (D - a), by positivity, Cg, hCgp, Ce, hCe0, ?_⟩
  intro S νd Bv Kk N hS hν0 hsum hTV hBv hG hks hK
  have hBv0 : 0 ≤ Bv := (Finset.sum_nonneg fun x _ => abs_nonneg (νd x)).trans hTV
  set τ := Cm * Bv with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  have hτm : τ ≤ min (min τ1 τ2) (min (min τ3 τ4) τ5) := by
    have := hBv.trans (min_le_right _ _)
    rw [le_div_iff₀ hCm0] at this; rw [hτdef]; linarith
  have hτ1' : τ ≤ τ1 := hτm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2' : τ ≤ τ2 := hτm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3' : τ ≤ τ3 := hτm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτ4' : τ ≤ τ4 := hτm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hτ5' : τ ≤ τ5 := hτm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBb1 : Bv ≤ b1 := hBv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBb2 : Bv ≤ b2 := hBv.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the pair of effective measures
  obtain ⟨T, mP, mM, hinl, hmem, hpos, hdiff, hmassP, hmassM, hstM, href, htvP, htvM⟩ :=
    equal_mass_pair_exact s0 m0 r0 b z0 hzb hz1.le hr0 i1 hi1 hr1 S νd hS hν0 hsum Bv hTV
      (by rw [hb1def, le_div_iff₀ (by positivity)] at hBb1; linarith)
  set rr := pairMemory r0 with hrr
  have hmP : ∀ k ∈ T, 0 ≤ mP k := fun k hk => (hpos k hk (fun i hi => by
    subst hi; exact hm0n i (hinl i hk))).1
  have hmM : ∀ k ∈ T, 0 ≤ mM k := fun k hk => (hpos k hk (fun i hi => by
    subst hi; exact hm0n i (hinl i hk))).2
  have hrrb : ∀ k ∈ T, rr k ≤ b := fun k hk => (hmem k hk).2
  have hsp : (c / t) * (τ / μ) / (D - a) ≤ κp / 2 := by
    rw [hτ1, le_div_iff₀ (by positivity)] at hτ1'
    rw [div_le_iff₀ hDa]
    have : c / t * (τ / μ) = τ * c / (t * μ) := by ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : θ * ((LI * (τ / μ) + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) ≤ ν / 2 := by
    have hden : 0 < θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2)) := by positivity
    rw [hτ2, le_div_iff₀ hden] at hτ2'
    have : θ * ((LI * (τ / μ) + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) =
        τ * (θ * (LI / μ + (c / t) * (1 / μ + 1 / μ ^ 2))) / (D - a) := by ring
    rw [this, div_le_iff₀ hDa]; linarith
  have hclassP := alternative_class s0 w0 r0 T mP rr (refMass m0) a t c θ b μ f D z0 δ1 ν κp τ
    ha ht hc hθ hμ hf hfμ hD hzf hν hτ0 hr0 hmem hmP href (by rw [hmassP]) htvP hpre0 hpre
    hslope0 hsp hsq
  have hclassM := alternative_class s0 w0 r0 T mM rr (refMass m0) a t c θ b μ f D z0 δ1 ν κp τ
    ha ht hc hθ hμ hf hfμ hD hzf hν hτ0 hr0 hmem hmM href (by rw [hmassM]) htvM hpre0 hpre
    hslope0 hsp hsq
  obtain ⟨relP, ΔbP, wnnP, preP, premP, slopeP, massP, budP⟩ := hclassP
  obtain ⟨relM, ΔbM, wnnM, preM, premM, slopeM, massM, budM⟩ := hclassM
  set wP := popWeight mP rr D a with hwP
  set wM := popWeight mM rr D a with hwM
  set SP := finiteStieltjes T wP rr with hSP
  set SM := finiteStieltjes T wM rr with hSM
  set ΔP := fun x => ∑ k ∈ T, (mP k - refMass m0 k) / (x - rr k) with hΔP
  set ΔM := fun x => ∑ k ∈ T, (mM k - refMass m0 k) / (x - rr k) with hΔM
  set G := ∑ x ∈ S, νd x / (z0 - x) with hGdef
  have hrefz : (∑ k ∈ T, refMass m0 k / (z0 - rr k)) = finiteStieltjes s0 m0 r0 z0 := by
    have := href (fun r => 1 / (z0 - r)); simp only [mul_one_div] at this
    rw [this]; rfl
  have hΔM0 : ΔM z0 = 0 := by
    simp only [hΔM, sub_div, Finset.sum_sub_distrib, hrefz]
    rw [← hstM]; unfold finiteStieltjes; ring
  have hΔPM (x : ℝ) : ΔP x - ΔM x = ∑ y ∈ S, νd y / (x - y) := by
    have := hdiff (fun y => 1 / (x - y)); simp only [mul_one_div] at this
    simp only [hΔP, hΔM, sub_div, Finset.sum_sub_distrib]
    rw [← this]; ring
  have htaps : ∀ j : ℕ, (∑ k ∈ T, mP k * rr k ^ j) - (∑ k ∈ T, mM k * rr k ^ j) =
      ∑ x ∈ S, νd x * x ^ j := fun j => hdiff (fun y => y ^ j)
  have hΔP0 : ΔP z0 = G := by have := hΔPM z0; rw [hΔM0] at this; linarith
  have hz0f := hz0.1
  have hSPz : SP z0 = S0 z0 + (D - z0) * G / (D - a) := by rw [relP z0 hz0f, hΔP0]
  have hSMz : SM z0 = S0 z0 := by rw [relM z0 hz0f, hΔM0]; ring
  have hIz := hIpos z0 hz0
  have hFPz : z0 - 1 + θ * I z0 * SP z0 = θ * I z0 * (D - z0) * G / (D - a) := by
    rw [hSPz]; linear_combination hpost0
  -- SP 1 lower bound
  have hSP1 : S0 1 / 2 ≤ SP 1 := by
    rw [relP 1 hf1]
    have hb := ΔbP 1 hf1
    have h1 : |(D - 1) * ΔP 1 / (D - a)| ≤ (τ / μ) / (D - a) := by
      rw [abs_div, abs_mul, abs_of_pos hDa]
      apply div_le_div_of_nonneg_right _ hDa.le
      have hD0 : 0 ≤ D := by linarith [hD.1, hbf, hb0]
      have : |D - 1| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith [hD.2]⟩
      calc |D - 1| * |ΔP 1| ≤ 1 * (τ / μ) := mul_le_mul this hb (abs_nonneg _) zero_le_one
        _ = τ / μ := one_mul _
    have h2 : (τ / μ) / (D - a) ≤ S0 1 / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have h5 : τ ≤ S0 1 * μ * (D - a) / 2 := hτ5'
      have : S0 1 / 2 * (μ * (D - a)) = S0 1 * μ * (D - a) / 2 := by ring
      linarith
    have := neg_abs_le ((D - 1) * ΔP 1 / (D - a))
    linarith
  have hGb : |G| ≤ Bv / (z0 - b) := by
    have h := (signed_stieltjes_bounds S νd (fun x => x) b (z0 - b) Bv (sub_pos.2 hzb)
      (fun x hx => (hS x hx).2) hTV).1 z0 (by linarith only)
    simpa only using h
  -- the plus root
  have hcontP := postRes_continuousOn T wP rr a t c θ b f ht hf hbf hrrb
  have hneg : z0 - 1 + θ * I z0 * SP z0 < 0 := by
    rw [hFPz]
    have : θ * I z0 * (D - z0) * G < 0 := by
      have h := mul_neg_of_pos_of_neg (mul_pos (mul_pos hθ hIz.1) hG) (sub_neg.2 hDz)
      rw [show θ * I z0 * (D - z0) * G = θ * I z0 * G * (D - z0) by ring]; exact h
    exact div_neg_of_neg_of_pos this hDa
  have hposP : 0 < (1:ℝ) - 1 + θ * I 1 * SP 1 := by
    have := mul_pos (mul_pos hθ (hIpos 1 h1mem).1) ((half_pos hS01).trans_le hSP1)
    linarith only [this]
  obtain ⟨RP, hRP, hFR, hdist, _⟩ := plus_root_exists
    (fun u => u - 1 + θ * I u * SP u) z0 δ1 ν hν hδ1 hz1
    (hcontP.mono (Icc_subset_Icc (by linarith) le_rfl)) slopeP hneg hposP
  have hRPf : RP ∈ Icc f 1 := ⟨hz0f.trans hRP.1.le, hRP.2.le⟩
  have hRq : RP ∈ Icc (z0 - rq) (z0 + rq) := by
    have hF : |z0 - 1 + θ * I z0 * SP z0| ≤ θ * (c / t) * (Bv / (z0 - b)) / (D - a) := by
      rw [hFPz, abs_div, abs_of_pos hDa]
      apply div_le_div_of_nonneg_right _ hDa.le
      have hI1 : I z0 ≤ c / t := (dealerImpact_bounds a t c f z0 ha ht hc hf hz0).2
      have hzD : |D - z0| ≤ 1 := by
        rw [abs_le]; constructor
        · linarith only [hz0.2, hD.1, hbf, hb0]
        · linarith only [hDz]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos hIz.1]
      calc θ * I z0 * |D - z0| * |G| ≤ θ * (c / t) * 1 * (Bv / (z0 - b)) := by
            gcongr
        _ = _ := by ring
    have hd2 : RP - z0 ≤ rq := by
      refine hdist.trans ?_
      rw [div_le_iff₀ hν]
      have hb2' := hBb2; rw [hb2def, le_div_iff₀ (by positivity)] at hb2'
      have : 2 * (θ * (c / t) * (Bv / (z0 - b)) / (D - a)) ≤ rq * ν := by
        rw [show 2 * (θ * (c / t) * (Bv / (z0 - b)) / (D - a)) =
          (Bv * (2 * θ * c)) / (t * (z0 - b) * (D - a)) by field_simp]
        rw [div_le_iff₀ (by have := sub_pos.2 hzb; positivity)]
        linarith only [hb2']
      linarith only [this, hF]
    constructor
    · linarith only [hRP.1, hrq]
    · linarith only [hd2]
  -- budgets of the two alternatives
  have hIDD := hIpos D hD
  have hIDD0 : 0 ≤ I D / D := div_nonneg hIDD.1.le (by linarith [hD.1, hbf, hb0])
  have hbudX (Δ1 : ℝ) (hΔ1 : |Δ1| ≤ τ / μ) :
      a / D + (I D / D) * (finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ1) ≤ 1 - m / 2 := by
    have h1 : (I D / D) * Δ1 ≤ (c / t) * (τ / μ) :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hIDD0]
                                exact mul_le_mul hIDD.2.2 hΔ1 (abs_nonneg _) (by positivity))
    have h2 : (c / t) * (τ / μ) ≤ m / 2 := by
      have := hτ3'; rw [hτ3, le_div_iff₀ (by positivity)] at this
      rw [show c / t * (τ / μ) = τ * c / (t * μ) by ring, div_le_iff₀ (by positivity)]
      linarith only [this]
    have h3 : a / D + (I D / D) * (finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ1) =
      (a / D + (I D / D) * finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1) + (I D / D) * Δ1 := by
      ring
    rw [h3]; linarith only [hbud0, h1, h2]
  have hDr : ∀ k ∈ T, D - rr k ≠ 0 := fun k hk => by
    have := (hmem k hk).2; intro h; linarith only [this, h, hD.1, hbf]
  have htvw : ∀ mX : ι ⊕ ℝ → ℝ, (∑ k ∈ T, |mX k - refMass m0 k|) ≤ τ →
      (∑ k ∈ T, |popWeight mX rr D a k - refMass w0 k|) ≤ Cm / (D - a) * Bv := by
    intro mX hX
    have hk : ∀ k ∈ T, |popWeight mX rr D a k - refMass w0 k| ≤ |mX k - refMass m0 k| / (D - a) := by
      intro k hk
      have hrk := hmem k hk
      have hDk : |D - rr k| ≤ 1 := by
        rw [abs_le]; constructor
        · linarith only [hrk.2, hD.2, hD.1, hbf, hrk.1]
        · linarith only [hrk.1, hD.2]
      have heq : popWeight mX rr D a k - refMass w0 k = (mX k - refMass m0 k) * (D - rr k) / (D - a) := by
        rcases k with i | x
        · have hi := hinl i hk
          have hw := popWeight_effectiveMass w0 r0 D a i hDa.ne' (by
            have := (hr0 i hi).2; intro h; linarith only [this, h, hD.1, hbf])
          simp only [popWeight, refMass, hrr, pairMemory] at hw ⊢
          rw [← hw]; ring
        · simp only [popWeight, refMass, sub_zero]
      rw [heq, abs_div, abs_mul, abs_of_pos hDa]
      apply div_le_div_of_nonneg_right _ hDa.le
      calc |mX k - refMass m0 k| * |D - rr k| ≤ |mX k - refMass m0 k| * 1 :=
            mul_le_mul_of_nonneg_left hDk (abs_nonneg _)
        _ = _ := mul_one _
    calc (∑ k ∈ T, |popWeight mX rr D a k - refMass w0 k|)
        ≤ ∑ k ∈ T, |mX k - refMass m0 k| / (D - a) := Finset.sum_le_sum hk
      _ = (∑ k ∈ T, |mX k - refMass m0 k|) / (D - a) := (Finset.sum_div _ _ _).symm
      _ ≤ τ / (D - a) := div_le_div_of_nonneg_right hX hDa.le
      _ = Cm / (D - a) * Bv := by rw [hτdef]; ring
  -- continuity for the root-positivity statements
  have hcontM := postRes_continuousOn T wM rr a t c θ b f ht hf hbf hrrb
  refine ⟨T, wP, wM, RP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨wnnP, hmem, hD, preP, premP, hRPf, by linarith [hRP.1], hFR, ?_, ?_, ?_⟩
    · intro x hx; exact slopeP x ⟨by linarith [hx.1, hRP.1], hx.2⟩
    · exact positive_above_root _ RP (δ1 / 2) (ν / 2) (by positivity) (by positivity)
        (hcontP.mono (Icc_subset_Icc (by linarith [hRP.1]) le_rfl))
        (fun x hx => slopeP x ⟨by linarith [hx.1, hRP.1], hx.2⟩) hFR
    · rw [budP]; exact hbudX _ (ΔbP 1 hf1)
  · have hFM : z0 - 1 + θ * I z0 * SM z0 = 0 := by rw [hSMz]; exact hpost0
    refine ⟨wnnM, hmem, hD, preM, premM, hz0, by linarith, hFM, ?_, ?_, ?_⟩
    · intro x hx; exact slopeM x ⟨by linarith [hx.1], hx.2⟩
    · exact positive_above_root _ z0 (δ1 / 2) (ν / 2) (by positivity) (by positivity)
        (hcontM.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun x hx => slopeM x ⟨by linarith [hx.1], hx.2⟩) hFM
    · rw [budM]; exact hbudX _ (ΔbM 1 hf1)
  · exact htvw mP htvP
  · exact htvw mM htvM
  · intro j
    rw [populationTap_popWeight T mP rr D a (I D) j hDa.ne' hDr,
      populationTap_popWeight T mM rr D a (I D) j hDa.ne' hDr, ← htaps j]
    ring
  · -- the budget gap
    have hUP : (∑ k ∈ T, wP k) ≤ U := by
      have h1 : τ / (D - a) ≤ 1 := by rw [div_le_one hDa]; exact hτ4'
      have := (abs_le.1 massP).2
      simp only [hU]; linarith only [this, h1]
    have hLip := finite_cut_residual_lipschitz T wP rr a t c θ b μ f U z0 RP ha ht hc hθ.le hf hfμ
      hμ hz0 hRPf hUP wnnP hmem
    have hqv := hqloc z0 ⟨by linarith only [hrq], by linarith only [hrq]⟩ RP hRq
    have hFM : z0 - 1 + θ * I z0 * SM z0 = 0 := by rw [hSMz]; exact hpost0
    set η := θ * (z0 * c / 2) * (z0 - D) * G / (D - a) with hη
    have hsep : η ≤ |(z0 - 1 + θ * I z0 * SP z0) - (z0 - 1 + θ * I z0 * SM z0)| := by
      rw [hFM, sub_zero, hFPz, abs_div, abs_of_pos hDa, hη]
      apply div_le_div_of_nonneg_right _ hDa.le
      rw [show θ * I z0 * (D - z0) * G = -(θ * I z0 * (z0 - D) * G) by ring, abs_neg,
        abs_of_pos (by have := sub_pos.2 hDz; have := hIz.1; positivity)]
      have h1 : z0 * c / 2 ≤ I z0 := by linarith only [hIz.2.1]
      have h2 : 0 ≤ (z0 - D) * G := by have := sub_pos.2 hDz; positivity
      have := mul_le_mul_of_nonneg_right h1 h2
      have := mul_le_mul_of_nonneg_left this hθ.le
      linarith only [this]
    set E := 1 / (D - a) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) with hE
    have hunit : |SM 1 - SP 1| ≤ E := by
      rw [relP 1 hf1, relM 1 hf1]
      have h1 := hΔPM 1
      have h2 := stieltjes_one_bound S νd b Bv Kk N hb0 hb1 hS hTV hks hK
      have h3 : finiteStieltjes s0 w0 r0 1 + (D - 1) * ΔM 1 / (D - a) -
          (finiteStieltjes s0 w0 r0 1 + (D - 1) * ΔP 1 / (D - a)) =
          (1 - D) / (D - a) * (ΔP 1 - ΔM 1) := by field_simp; ring
      rw [h3, h1, abs_mul, abs_div, abs_of_pos hDa, hE]
      have hD0 : 0 ≤ 1 - D := by linarith only [hD.2]
      rw [abs_of_nonneg hD0]
      have h4 : (1 - D) / (D - a) ≤ 1 / (D - a) :=
        div_le_div_of_nonneg_right (by linarith only [hD.1, hbf, hb0]) hDa.le
      exact mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    have hgap := alternative_budget_gap_of_transform (fun u => u - 1 + θ * I u * SP u)
      (fun u => u - 1 + θ * I u * SM u) (cutQ a t c) RP z0 θ (SP 1) (SM 1) K (|Q'| / 2) η E
      (|cutQ a t c z0|) hθ ((half_pos hS01).le.trans hSP1) hK0 (by positivity) hFR hFM hsep
      hLip hqv hunit le_rfl
    have hRP0 : RP ≠ 0 := by have := hRPf.1; intro h; rw [h] at this; linarith only [this, hbf, hb0]
    have hz00 : z0 ≠ 0 := hz0p.ne'
    rw [priceCutBudget_eq_cutQ a t c θ RP (SP 1) (SP RP) hθ.ne' hRP0 hRP.2.ne
        (hIpos RP hRPf).1.ne' hFR,
      priceCutBudget_eq_cutQ a t c θ z0 (SM 1) (SM z0) hθ.ne' hz00 hz1.ne hIz.1.ne' hFM,
      abs_sub_comm]
    refine le_trans ?_ hgap
    have hκη : 0 ≤ |Q'| / 2 * (η / K) := by
      have := sub_pos.2 hDz
      have : 0 ≤ η := by rw [hη]; positivity
      positivity
    have hA : Cg * G ≤ θ * (SP 1 * (|Q'| / 2) * (η / K)) := by
      have h1 : Cg * G = θ * (S0 1 / 2 * (|Q'| / 2 * (η / K))) := by
        rw [hCg, hη]; field_simp
      rw [h1, mul_assoc (SP 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSP1 hκη) hθ.le
    have hB : θ * (E * |cutQ a t c z0|) ≤ Ce * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by
      have hb1' : 0 < 1 - b := sub_pos.2 hb1
      have hx : 0 ≤ Real.sqrt N * Real.sqrt Kk := by positivity
      have hy : 0 ≤ Bv * b ^ N := by positivity
      have h1 : Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b) ≤
          (1 + 1 / (1 - b)) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N) := by
        have h2 : 0 ≤ 1 / (1 - b) * (Real.sqrt N * Real.sqrt Kk) := by positivity
        have h3 : Bv * b ^ N / (1 - b) = 1 / (1 - b) * (Bv * b ^ N) := by ring
        rw [h3]; nlinarith only [h2, hx, hy]
      rw [hE, hCe]
      have hq0 : 0 ≤ θ * |cutQ a t c z0| / (D - a) := by positivity
      calc θ * (1 / (D - a) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) *
            |cutQ a t c z0|)
          = θ * |cutQ a t c z0| / (D - a) *
              (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b)) := by ring
        _ ≤ θ * |cutQ a t c z0| / (D - a) *
              ((1 + 1 / (1 - b)) * (Real.sqrt N * Real.sqrt Kk + Bv * b ^ N)) :=
            mul_le_mul_of_nonneg_left h1 hq0
        _ = _ := by ring
    have : θ * (SP 1 * (|Q'| / 2) * (η / K) - E * |cutQ a t c z0|) =
        θ * (SP 1 * (|Q'| / 2) * (η / K)) - θ * (E * |cutQ a t c z0|) := by ring
    rw [this]
    linarith only [hA, hB]

end Paper1Revision38
