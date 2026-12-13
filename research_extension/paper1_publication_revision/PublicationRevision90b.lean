import PublicationRevision90a

/-!
# Paper 1, Revision 90b: Main Theorem 7.3(iii) without extra hypotheses

* `exists_largest_root`: a continuous function that is negative at the left end and positive at `1` has a largest zero.
* `post_cut_perturbation`: the root and the budget of a second population, whose transform is uniformly close; the
  existence and the location of its largest root are conclusions, and no slope bound on it is assumed.
* `main_7_3_iii`: the theorem for positive finite measures on the window, with constants fixed before the window, the
  measures, the cut and the roots. `main_7_3_iii_at` derives the fixed neighbourhood from analyticity at the center.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology Nat

namespace Paper1Revision90

open CurrentMM (p1KappaMinus p1PostBudgetFn)
open Paper1Revision88 (Primitives kappaLow)

/-- `F(D; θ) = D - 1 + θ κ_-(D) S(D)`, equation (Fcut), for a population with Stieltjes transform `S`. -/
noncomputable def postCutF (a A sF sX θ : ℝ) (S : ℝ → ℝ) (D : ℝ) : ℝ := D-1+θ*kappaLow a A sF sX D*S D

/-- `D` is the largest root of `F(·; θ)` on `(lo, 1]`. -/
def LargestRoot (a A sF sX θ lo : ℝ) (S : ℝ → ℝ) (D : ℝ) : Prop :=
  IsGreatest {z | lo < z ∧ z ≤ 1 ∧ postCutF a A sF sX θ S z = 0} D

/-- The smallest `D` at which the dealers' quadratic has real roots. -/
noncomputable def dealerFloor (a A sF sX : ℝ) : ℝ := a+2*A*sF*sX

/-- The Stieltjes transform `∫ (z-r)⁻¹ dM(r)` of `M = g Q`. -/
noncomputable def transformOf (g : ℝ → ℝ) (Q : Measure ℝ) (z : ℝ) : ℝ := ∫ r, g r*(z-r)⁻¹ ∂Q

theorem exists_largest_root {F : ℝ → ℝ} {L : ℝ} (hL : L ≤ 1) (hF : ContinuousOn F (Icc L 1)) (h0 : F L < 0)
    (h1 : 0 < F 1) : ∃ D ∈ Ioo L 1, F D = 0 ∧ ∀ x ∈ Ioc D 1, F x ≠ 0 := by
  have hne : (Icc L 1 ∩ F ⁻¹' {0}).Nonempty := by
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hL hF ⟨h0.le, h1.le⟩
    exact ⟨x, hx, hx0⟩
  have hcomp : IsCompact (Icc L 1 ∩ F ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨D, ⟨hD, hD0⟩, hmax⟩ := hcomp.exists_isGreatest hne
  have hD0' : F D = 0 := hD0
  refine ⟨D, ⟨lt_of_le_of_ne hD.1 fun h => ?_, lt_of_le_of_ne hD.2 fun h => ?_⟩, hD0', fun x hx h => ?_⟩
  · rw [h, hD0'] at h0; exact lt_irrefl _ h0
  · rw [← h, hD0'] at h1; exact lt_irrefl _ h1
  · exact absurd (hmax ⟨⟨hD.1.trans hx.1.le, hx.2⟩, h⟩) (not_le.mpr hx.1)

/-- **Two populations with uniformly close transforms.** `D_A` is a root for `S_A` at which, and to the right of which,
the slope is at least `ν`. If `S_B` is within `η` of `S_A` on `[d₀, 1]` and `η` is small, then `S_B` has a largest
root, it lies in `(D_A - δ₁, 1)`, and roots and budgets differ by the displayed bounds. -/
theorem post_cut_perturbation {a A sF sX : ℝ} (hp : Primitives a A sF sX) {SA SB : ℝ → ℝ}
    {θ d0 s0 ℓ η ν δ1 DA : ℝ} (hd0a : a < d0) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs0 : 0 < s0) (hSA1 : s0 ≤ SA 1)
    (hmono : ∀ D ∈ Icc d0 1, SA 1 ≤ SA D) (hℓ : 0 ≤ ℓ)
    (hlip : ∀ D1 ∈ Icc d0 1, ∀ D2 ∈ Icc d0 1, |SA D1-SA D2| ≤ ℓ*|D1-D2|)
    (hclose : ∀ z ∈ Icc d0 1, |SA z-SB z| ≤ η) (hηs : η ≤ s0/2) (hν : 0 < ν) (hδ : 0 < δ1) (hd0δ : d0 ≤ DA-δ1)
    (hDA1 : DA ≤ 1) (hslope : ∀ x ∈ Icc (DA-δ1) 1, ν ≤ deriv (postCutF a A sF sX θ SA) x)
    (hDA : postCutF a A sF sX θ SA DA = 0) (hSBc : ContinuousOn SB (Icc d0 1))
    (hsmall : 2*(η/(2*A*sX^2))/ν ≤ δ1) :
    ∃ DB ∈ Ioo (DA-δ1) 1, postCutF a A sF sX θ SB DB = 0 ∧ (∀ x ∈ Ioc DB 1, postCutF a A sF sX θ SB x ≠ 0) ∧
      |DA-DB| ≤ 2*(η/(2*A*sX^2))/ν ∧
      |p1PostBudgetFn SA a DA-p1PostBudgetFn SB a DB| ≤
        (a/d0^2+ℓ/s0)*(2*(η/(2*A*sX^2))/ν)+4*η/s0 := by
  have hA := hp.A0
  have hX : 0 < sX^2 := pow_pos hp.X0 2
  have hF : 0 < sF^2 := pow_pos hp.F0 2
  have hd01 : d0 ≤ 1 := by linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hclose 1 ⟨hd01, le_rfl⟩)
  have hsub : Icc (DA-δ1) 1 ⊆ Icc d0 1 := fun x hx => ⟨hd0δ.trans hx.1, hx.2⟩
  have hder (x : ℝ) (hx : x ∈ Icc (DA-δ1) 1) :
      HasDerivAt (postCutF a A sF sX θ SA) (deriv (postCutF a A sF sX θ SA) x) x := by
    refine DifferentiableAt.hasDerivAt ?_
    by_contra h
    have := hslope x hx
    rw [deriv_zero_of_not_differentiableAt h] at this
    linarith
  obtain ⟨-, hdn⟩ := CurrentMM.p1_linear_bounds_of_deriv (postCutF a A sF sX θ SA) _ (DA-δ1) DA ν (by linarith) hDA1
    hder hslope hDA
  have hFBc : ContinuousOn (postCutF a A sF sX θ SB) (Icc (DA-δ1) 1) :=
    (continuousOn_id.sub continuousOn_const).add ((continuousOn_const.mul
      (CurrentMM.p1_kappaMinus_continuous a A (sF^2) (sX^2)).continuousOn).mul (hSBc.mono hsub))
  have hL : postCutF a A sF sX θ SB (DA-δ1) < 0 := by
    have hm : DA-δ1 ∈ Icc (DA-δ1) 1 := ⟨le_rfl, by linarith⟩
    have hx' := hsub hm
    have hk := CurrentMM.p1_kappaMinus_abs_le a A (sF^2) (sX^2) (DA-δ1) hp.a0 hA hF hX (by linarith) hx'.2
    have hS := hclose _ hx'
    have e1 : postCutF a A sF sX θ SB (DA-δ1) = postCutF a A sF sX θ SA (DA-δ1) -
        θ*kappaLow a A sF sX (DA-δ1)*(SA (DA-δ1)-SB (DA-δ1)) := by unfold postCutF; ring
    have e2 : |θ*kappaLow a A sF sX (DA-δ1)*(SA (DA-δ1)-SB (DA-δ1))| ≤ η/(2*A*sX^2) := by
      rw [abs_mul, abs_mul, abs_of_pos hθ]
      calc θ * |kappaLow a A sF sX (DA-δ1)| * |SA (DA-δ1)-SB (DA-δ1)| ≤ 1*(1/(2*A*sX^2))*η :=
            mul_le_mul (mul_le_mul hθ1 hk (abs_nonneg _) zero_le_one) hS (abs_nonneg _) (by positivity)
        _ = η/(2*A*sX^2) := by ring
    have h1 := hdn (DA-δ1) ⟨le_rfl, by linarith⟩
    have h2 : 2*(η/(2*A*sX^2)) ≤ δ1*ν := by rwa [div_le_iff₀ hν] at hsmall
    have h3 : 0 < ν*δ1 := mul_pos hν hδ
    rw [e1]
    have := (abs_le.mp e2).1
    nlinarith
  have hR : 0 < postCutF a A sF sX θ SB 1 := by
    have h1 := (abs_le.mp (hclose 1 ⟨hd01, le_rfl⟩)).2
    have hk1 := CurrentMM.p1_kappaMinus_pos a A (sF^2) (sX^2) 1 hA hF hX one_pos hp.a1
    unfold postCutF kappaLow
    rw [sub_self, zero_add]
    exact mul_pos (mul_pos hθ hk1) (by linarith)
  obtain ⟨DB, hDB, hDB0, hDBl⟩ := exists_largest_root (by linarith) hFBc hL hR
  refine ⟨DB, hDB, hDB0, hDBl, ?_⟩
  exact CurrentMM.p1_eqcut_perturbation SA SB _ a A (sF^2) (sX^2) θ d0 s0 ℓ η ν δ1 DA DB hp.a0 hd0a hA hF hX hθ hθ1
    hs0 hSA1 hmono hℓ hlip hclose hη hηs hν hd0δ hDA1 hder hslope hDA hSBc hsmall hDB.2.le hDB0 hDBl

section Transform

variable {g : ℝ → ℝ} {Q : Measure ℝ} [IsFiniteMeasure Q] {lo hi gm gM μ rbar z : ℝ}

theorem transform_integrable (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi)) (hz : hi < z) :
    Integrable (fun r => g r*(z-r)⁻¹) Q :=
  integrable_window hQ (hg.mul (ContinuousOn.inv₀ (by fun_prop) fun u hu h => by linarith [hu.2]))

omit [IsFiniteMeasure Q] in
theorem ae_window (hQ : Q (Icc lo hi)ᶜ = 0) : ∀ᵐ r ∂Q, r ∈ Icc lo hi := by rwa [ae_iff]

/-- `S_M(1) ≥ W_min min g` when the window lies in `[0, 1)`. -/
theorem transform_one_lower (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi)) (hlo : 0 ≤ lo) (hhi : hi < 1)
    (hgm : ∀ u ∈ Icc lo hi, gm ≤ g u) (hgm0 : 0 ≤ gm) : Q.real univ*gm ≤ transformOf g Q 1 := by
  have h1 : ∫ _, gm ∂Q = Q.real univ*gm := by rw [integral_const, smul_eq_mul]
  rw [← h1]
  refine integral_mono_ae (integrable_const _) (transform_integrable hQ hg hhi) ?_
  filter_upwards [ae_window hQ] with r hr
  have h2 : 0 < 1-r := by linarith [hr.2]
  have h3 : 1 ≤ (1-r)⁻¹ := (one_le_inv₀ h2).mpr (by linarith [hr.1])
  nlinarith [hgm r hr]

theorem transform_one_le (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi))
    (hgm : ∀ u ∈ Icc lo hi, 0 ≤ g u) (hz : hi < z) (hz1 : z ≤ 1) : transformOf g Q 1 ≤ transformOf g Q z := by
  refine integral_mono_ae (transform_integrable hQ hg (by linarith)) (transform_integrable hQ hg hz) ?_
  filter_upwards [ae_window hQ] with r hr
  have h2 : 0 < z-r := by linarith [hr.2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h2 (by linarith)) (hgm r hr)

theorem transform_lipschitz (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi)) (hμ : 0 < μ)
    (hgM : ∀ u ∈ Icc lo hi, |g u| ≤ gM) {x y : ℝ} (hx : hi+μ ≤ x) (hy : hi+μ ≤ y) :
    |transformOf g Q x-transformOf g Q y| ≤ Q.real univ*gM/μ^2*|x-y| := by
  unfold transformOf
  rw [← integral_sub (transform_integrable hQ hg (by linarith)) (transform_integrable hQ hg (by linarith))]
  have h := norm_integral_le_of_norm_le_const (μ := Q) (f := fun r => g r*(x-r)⁻¹-g r*(y-r)⁻¹)
    (C := gM/μ^2*|x-y|) (by
      filter_upwards [ae_window hQ] with r hr
      have h1 : μ ≤ x-r := by linarith [hr.2]
      have h2 : μ ≤ y-r := by linarith [hr.2]
      have h3 : 0 < x-r := hμ.trans_le h1
      have h4 : 0 < y-r := hμ.trans_le h2
      have e : g r*(x-r)⁻¹-g r*(y-r)⁻¹ = g r*((y-x)/((x-r)*(y-r))) := by field_simp; ring
      have hg0 : 0 ≤ gM := (abs_nonneg _).trans (hgM r hr)
      rw [e, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos h3 h4), abs_sub_comm y x]
      calc |g r| * (|x-y|/((x-r)*(y-r))) ≤ gM*(|x-y|/μ^2) := by
            refine mul_le_mul (hgM r hr) ?_ (by positivity) hg0
            refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
            rw [pow_two]; exact mul_le_mul h1 h2 hμ.le h3.le
        _ = gM/μ^2*|x-y| := by ring)
  rw [Real.norm_eq_abs] at h
  calc _ ≤ gM/μ^2*|x-y| * Q.real univ := h
    _ = _ := by ring

theorem transform_continuousOn (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi)) (hμ : 0 < μ)
    (hgM : ∀ u ∈ Icc lo hi, |g u| ≤ gM) {d : ℝ} (hd : hi+μ ≤ d) : ContinuousOn (transformOf g Q) (Icc d 1) := by
  by_cases hne : (Icc lo hi).Nonempty
  · have hgM0 : 0 ≤ gM := (abs_nonneg _).trans (hgM _ hne.some_mem)
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Q.real univ*gM/μ^2, by positivity⟩) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    exact transform_lipschitz hQ hg hμ hgM (hd.trans hx.1) (hd.trans hy.1)
  · have h0 : Q = 0 := by
      rw [not_nonempty_iff_eq_empty.mp hne, compl_empty] at hQ
      exact Measure.measure_univ_eq_zero.mp hQ
    have : transformOf g Q = fun _ => 0 := by funext z; simp [transformOf, h0]
    rw [this]; exact continuousOn_const

end Transform

/-- The bounds on the transforms that the theorem uses, with constants that depend only on `g`, `[α, β]`, `μ`, `W_min`,
`W̄` and the order `n`. -/
theorem window_constants (n : ℕ) {g : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β))
    (hgpos : ∀ u ∈ Icc α β, 0 < g u) {μ Wmin Wbar : ℝ} (hμ : 0 < μ) (hWmin : 0 < Wmin) :
    ∃ E ≥ 0, ∃ s0 > 0, ∃ ℓ ≥ 0, ∀ rbar < 1, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β →
      Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar → ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 →
        QA.real univ ∈ Icc Wmin Wbar → QB.real univ ∈ Icc Wmin Wbar → MatchedTo n QA QB → ∀ d0, rbar+μ ≤ d0 →
        s0 ≤ transformOf g QA 1 ∧ s0 ≤ transformOf g QB 1 ∧
        (∀ D ∈ Icc d0 1, transformOf g QA 1 ≤ transformOf g QA D) ∧
        (∀ D1 ∈ Icc d0 1, ∀ D2 ∈ Icc d0 1, |transformOf g QA D1-transformOf g QA D2| ≤ ℓ*|D1-D2|) ∧
        (∀ z ∈ Icc d0 1, |transformOf g QA z-transformOf g QB z| ≤ E*Δ^(n+1)) ∧
        ContinuousOn (transformOf g QB) (Icc d0 1) := by
  have hne : (Icc α β).Nonempty := ⟨α, le_rfl, hαβ⟩
  obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  obtain ⟨u1, hu1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  have hgm0 : 0 < g u0 := hgpos u0 hu0
  have hgM0 : 0 < g u1 := hgpos u1 hu1
  obtain ⟨Cd, hCd0, hCd⟩ := quotient_derivative_bound hg hμ (n+1)
  have hW0 : 0 ≤ max Wbar 0 := le_max_right _ _
  refine ⟨2*max Wbar 0*(Cd*2^(n+1)/n !), by positivity, Wmin*g u0, mul_pos hWmin hgm0, max Wbar 0*g u1/μ^2,
    by positivity, ?_⟩
  intro rbar hrbar rc Δ hΔ hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch d0 hd0r
  have hlh : rc-Δ < rc+Δ := by linarith
  have hhi : rc+Δ ≤ rbar := (hsub0 ⟨hlh.le, le_rfl⟩).2
  have hlo0 : 0 ≤ rc-Δ := (hsub0 ⟨le_rfl, hlh.le⟩).1
  have hgc : ContinuousOn g (Icc (rc-Δ) (rc+Δ)) := hg.continuousOn.mono hsub
  have hgl (u : ℝ) (hu : u ∈ Icc (rc-Δ) (rc+Δ)) : g u0 ≤ g u := hmin (hsub hu)
  have hgu (u : ℝ) (hu : u ∈ Icc (rc-Δ) (rc+Δ)) : |g u| ≤ g u1 := by
    rw [abs_of_pos (hgpos u (hsub hu))]; exact hmax (hsub hu)
  have hWA : QA.real univ ≤ max Wbar 0 := hmA.2.trans (le_max_left _ _)
  have hWB : QB.real univ ≤ max Wbar 0 := hmB.2.trans (le_max_left _ _)
  refine ⟨?_, ?_, fun D hD => ?_, fun D1 h1 D2 h2 => ?_, fun z hz => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hmA.1 hgm0.le).trans
      (transform_one_lower hQA hgc hlo0 (by linarith) hgl hgm0.le)
  · exact (mul_le_mul_of_nonneg_right hmB.1 hgm0.le).trans
      (transform_one_lower hQB hgc hlo0 (by linarith) hgl hgm0.le)
  · exact transform_one_le hQA hgc (fun u hu => hgm0.le.trans (hgl u hu)) (by linarith [hD.1]) hD.2
  · refine (transform_lipschitz hQA hgc hμ hgu (by linarith [h1.1]) (by linarith [h2.1])).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWA hgM0.le) (by positivity)
  · have hzr : rc+Δ+μ ≤ z := by linarith [hz.1]
    have h := matched_integral_gap (f := fun r => g r*(z-r)⁻¹) hlh.le hQA hQB hmatch
      (by exact_mod_cast (contDiffOn_window hg hsub (n+1)).mul (contDiffOn_resolvent (by linarith) (n+1)))
      (hCd _ _ z hlh hsub hzr)
    refine h.trans ?_
    have h2 : rc+Δ-(rc-Δ) = 2*Δ := by ring
    rw [h2, mul_pow]
    calc (QA.real univ+QB.real univ)*(Cd*(2^(n+1)*Δ^(n+1))/n !) ≤
          (max Wbar 0+max Wbar 0)*(Cd*(2^(n+1)*Δ^(n+1))/n !) :=
          mul_le_mul_of_nonneg_right (add_le_add hWA hWB) (by positivity)
      _ = 2*max Wbar 0*(Cd*2^(n+1)/n !)*Δ^(n+1) := by ring
  · exact transform_continuousOn hQB hgc hμ hgu (by linarith)

/-- At the full cut `F(D; 0) = D - 1`, so the only root is `1` and the budget formula gives `ā`. -/
theorem full_cut {a A sF sX lo D : ℝ} {S : ℝ → ℝ} (hD : LargestRoot a A sF sX 0 lo S D) (hS : S 1 ≠ 0) :
    D = 1 ∧ p1PostBudgetFn S a D = a := by
  have h : D = 1 := by
    have := hD.1.2.2
    unfold postCutF at this; linarith
  subst h
  refine ⟨rfl, ?_⟩
  unfold p1PostBudgetFn
  rw [mul_div_assoc, div_self hS]; ring

theorem full_cut_exists {a A sF sX lo : ℝ} {S : ℝ → ℝ} (hlo : lo < 1) : LargestRoot a A sF sX 0 lo S 1 :=
  ⟨⟨hlo, le_rfl, by unfold postCutF; ring⟩, fun _ hx => hx.2.1⟩

/-- **Main Theorem 7.3(iii).** `K ≥ 1`; `g` is analytic and positive on a fixed compact interval `[α, β]`; the bounds
`ν, δ₁, μ, W_min > 0`, `W̄` and the dealer primitives are given. There are a threshold `Δ₀ > 0` and a constant
`C > 0`, fixed here, such that the following holds for every `r̄ < 1`, every window
`r_c + Δη [-1,1]` inside `[α, β]` and `[0, r̄]` with `0 < Δη ≤ Δ₀`, all positive measures `Q_A`, `Q_B` on the window
with masses in `[W_min, W̄]` that agree on polynomials of degree at most `2K-2`, and every cut `θ ∈ [0, 1]`.

Let `D_θ` be the largest root of `F(·; θ)` for `M_A = g Q_A`, with `D_θ - δ₁ ≥ max(D_min, r̄) + μ` and
`∂_D F(·; θ) ≥ ν` on `[D_θ - δ₁, 1]`. Then `F(·; θ)` for `M_B = g Q_B` has a largest root `D_B`; it lies in
`[D_θ - δ₁, 1]`; and both the roots and the post-cut budgets `1 - (1 - ā/D) S_M(1)/S_M(D)` differ by at most
`C (Δη)^{2K-1}`. The roots are sought on `(lo, 1]` for any `lo ≤ max(D_min, r̄)`, which covers `lo = max(D_min, max r)`
over the memory rates of either population. -/
theorem main_7_3_iii {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {ν δ1 μ Wmin Wbar : ℝ} (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin) :
    ∃ Δ₀ > 0, ∃ C > 0, ∀ rbar < 1, ∀ rc Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β →
      Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 →
        QA.real univ ∈ Icc Wmin Wbar → QB.real univ ∈ Icc Wmin Wbar → MatchedTo (2*K-2) QA QB →
      ∀ θ ∈ Icc (0:ℝ) 1, ∀ loA loB Dθ : ℝ, loA ≤ max (dealerFloor a A sF sX) rbar →
        loB ≤ max (dealerFloor a A sF sX) rbar → LargestRoot a A sF sX θ loA (transformOf g QA) Dθ →
        max (dealerFloor a A sF sX) rbar+μ ≤ Dθ-δ1 →
        (∀ z ∈ Icc (Dθ-δ1) 1, ν ≤ deriv (postCutF a A sF sX θ (transformOf g QA)) z) →
      ∃ DB, LargestRoot a A sF sX θ loB (transformOf g QB) DB ∧ DB ∈ Icc (Dθ-δ1) 1 ∧
        |Dθ-DB| ≤ C*Δ^(2*K-1) ∧
        |p1PostBudgetFn (transformOf g QA) a Dθ-p1PostBudgetFn (transformOf g QB) a DB| ≤ C*Δ^(2*K-1) := by
  have hA := hp.A0
  have hX := hp.X0
  have hF := hp.F0
  have ha0 := hp.a0
  obtain ⟨E, hE0, s0, hs0p, ℓ, hℓ0, hcon⟩ := window_constants (2*K-2) hαβ hg hgpos hμ hWmin (Wbar := Wbar)
  have hn1 : 2*K-2+1 = 2*K-1 := by omega
  rw [hn1] at hcon
  set R := E/(A*sX^2)/ν with hR
  have hR0 : 0 ≤ R := by positivity
  have hB0 : 0 ≤ (a/μ^2+ℓ/s0)*R+4*E/s0 := by positivity
  have hC0 : 0 < R+((a/μ^2+ℓ/s0)*R+4*E/s0)+1 := by positivity
  refine ⟨min 1 (min (s0/2) (δ1*(ν*(A*sX^2)))/(E+1)), by positivity, R+((a/μ^2+ℓ/s0)*R+4*E/s0)+1, hC0, ?_⟩
  intro rbar hrbar rc Δ hΔ hΔ0 hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch θ hθ loA loB Dθ hloA hloB hroot hgap hslope
  have hΔ1 : Δ ≤ 1 := hΔ0.trans (min_le_left _ _)
  set d0 := max (dealerFloor a A sF sX) rbar+μ with hd0
  have hfl : a ≤ dealerFloor a A sF sX := by unfold dealerFloor; have : 0 < 2*A*sF*sX := by positivity
                                             linarith
  have hd0a : a < d0 := by have := le_max_left (dealerFloor a A sF sX) rbar; linarith
  have hd0r : rbar+μ ≤ d0 := by have := le_max_right (dealerFloor a A sF sX) rbar; linarith
  have hrb0 : 0 ≤ rbar := (hsub0 ⟨le_rfl, by linarith⟩).1.trans (hsub0 ⟨le_rfl, by linarith⟩).2
  have hd0μ : μ ≤ d0 := by linarith
  obtain ⟨hSA, hSB, hmono, hlip, hclose, hSBc⟩ := hcon rbar hrbar rc Δ hΔ hsub hsub0 QA QB hQA hQB hmA hmB
    hmatch d0 hd0r
  have hD1 := hroot.1.2.1
  have hd01 : d0 ≤ 1 := by linarith
  have hP : 0 ≤ Δ^(2*K-1) := by positivity
  rcases hθ.1.eq_or_lt with h0 | hθ0
  · -- the full cut: both roots are `1` and both budgets are `ā`
    subst h0
    obtain ⟨h1, h2⟩ := full_cut hroot (hs0p.trans_le hSA).ne'
    have h3 := full_cut_exists (a := a) (A := A) (sF := sF) (sX := sX) (S := transformOf g QB)
      (show loB < 1 by linarith)
    refine ⟨1, h3, ⟨by linarith, le_rfl⟩, ?_, ?_⟩
    · rw [h1, sub_self, abs_zero]; positivity
    · rw [h2, (full_cut h3 (hs0p.trans_le hSB).ne').2, sub_self, abs_zero]; positivity
  · have hpow1 : Δ^(2*K-1) ≤ Δ := by
      rw [← hn1, pow_succ]; exact mul_le_of_le_one_left hΔ.le (pow_le_one₀ hΔ.le hΔ1)
    have hηm : E*Δ^(2*K-1) ≤ min (s0/2) (δ1*(ν*(A*sX^2))) := by
      have h1 : Δ ≤ min (s0/2) (δ1*(ν*(A*sX^2)))/(E+1) := hΔ0.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : E*Δ^(2*K-1) ≤ E*Δ := mul_le_mul_of_nonneg_left hpow1 hE0
      nlinarith
    have hRη : 2*(E*Δ^(2*K-1)/(2*A*sX^2))/ν = R*Δ^(2*K-1) := by rw [hR]; field_simp
    obtain ⟨DB, hDB, hDB0, hDBl, hb1, hb2⟩ := post_cut_perturbation hp hd0a hθ0 hθ.2 hs0p hSA hmono hℓ0 hlip hclose
      (hηm.trans (min_le_left _ _)) hν hδ hgap hD1 hslope hroot.1.2.2 hSBc (by
        have h1 := hηm.trans (min_le_right _ _)
        rw [div_le_iff₀ hν, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith)
    refine ⟨DB, ⟨⟨by linarith [hDB.1], hDB.2.le, hDB0⟩, fun x hx => ?_⟩, ⟨hDB.1.le, hDB.2.le⟩, ?_, ?_⟩
    · by_contra hcon
      exact hDBl x ⟨not_le.mp hcon, hx.2.1⟩ hx.2.2
    · rw [hRη] at hb1
      exact hb1.trans (mul_le_mul_of_nonneg_right (by linarith) hP)
    · rw [hRη] at hb2
      have h3 : a/d0^2 ≤ a/μ^2 := div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hμ.le hd0μ 2)
      have hRP : 0 ≤ R*Δ^(2*K-1) := mul_nonneg hR0 hP
      calc _ ≤ (a/d0^2+ℓ/s0)*(R*Δ^(2*K-1))+4*(E*Δ^(2*K-1))/s0 := hb2
        _ ≤ (a/μ^2+ℓ/s0)*(R*Δ^(2*K-1))+4*(E*Δ^(2*K-1))/s0 := by
            have := mul_le_mul_of_nonneg_right h3 hRP
            linarith
        _ = ((a/μ^2+ℓ/s0)*R+4*E/s0)*Δ^(2*K-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP

/-- **Main Theorem 7.3(iii), with `g` analytic near the center.** The fixed compact neighbourhood of the previous
statement is derived: if `g` is analytic at `r_c` and `g(r_c) > 0`, the conclusion holds for every window
`r_c + Δη [-1,1] ⊆ [0, r̄]` with `Δη ≤ Δ₀`. -/
theorem main_7_3_iii_at {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {rc : ℝ}
    (hg : AnalyticAt ℝ g rc) (hgpos : 0 < g rc)
    {ν δ1 μ Wmin Wbar : ℝ} (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin) :
    ∃ Δ₀ > 0, ∃ C > 0, ∀ rbar < 1, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 →
        QA.real univ ∈ Icc Wmin Wbar → QB.real univ ∈ Icc Wmin Wbar → MatchedTo (2*K-2) QA QB →
      ∀ θ ∈ Icc (0:ℝ) 1, ∀ loA loB Dθ : ℝ, loA ≤ max (dealerFloor a A sF sX) rbar →
        loB ≤ max (dealerFloor a A sF sX) rbar → LargestRoot a A sF sX θ loA (transformOf g QA) Dθ →
        max (dealerFloor a A sF sX) rbar+μ ≤ Dθ-δ1 →
        (∀ z ∈ Icc (Dθ-δ1) 1, ν ≤ deriv (postCutF a A sF sX θ (transformOf g QA)) z) →
      ∃ DB, LargestRoot a A sF sX θ loB (transformOf g QB) DB ∧ DB ∈ Icc (Dθ-δ1) 1 ∧
        |Dθ-DB| ≤ C*Δ^(2*K-1) ∧
        |p1PostBudgetFn (transformOf g QA) a Dθ-p1PostBudgetFn (transformOf g QB) a DB| ≤ C*Δ^(2*K-1) := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually (lt_mem_nhds hgpos)))
  have hin (u : ℝ) (hu : u ∈ Icc (rc-R/2) (rc+R/2)) : dist u rc < R := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  obtain ⟨Δ₀, hΔ₀, C, hC, h⟩ := main_7_3_iii hK hp (show rc-R/2 ≤ rc+R/2 by linarith)
    (fun u hu => (hball (hin u hu)).1) (fun u hu => (hball (hin u hu)).2) hν hδ hμ hWmin (Wbar := Wbar)
  refine ⟨min Δ₀ (R/2), lt_min hΔ₀ (by linarith), C, hC, fun rbar hrbar Δ hΔ hΔ0 => ?_⟩
  have h1 : Δ ≤ R/2 := hΔ0.trans (min_le_right _ _)
  exact h rbar hrbar rc Δ hΔ (hΔ0.trans (min_le_left _ _)) (Icc_subset_Icc (by linarith) (by linarith))

end Paper1Revision90
