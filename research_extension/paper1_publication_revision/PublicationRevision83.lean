import PublicationRevision37k
import PublicationRevision38c
import PublicationRevision79

/-!
# Paper 1, Revision 83: the two-stage estimator of Main Theorem 7.4(iii)

Revisions 37 and 50 prove part (iii) with a one-stage estimator. This file defines the estimator that the proof in
Supplement, Section S17, constructs and proves the printed rate for it.

* Stage 1 (`pilotRoot`): the largest root of the plug-in equation of Theorem 7.3(iv).
* Stage 2 (`twoStageCut`): on the window `[d₁ - τ, d₁ + τ]` around the pilot root, tested for inclusion in
  `[floor, (1 + D̄_θ)/2]`, the effective transform is estimated with the coefficients of Lemma B at the nodes of a grid,
  interpolated linearly (`gridInterp`, `gridInterp_cell`), and the largest root of the cut equation on the window is
  taken. The output is `1 - θ Ŝ(1) Q(root)`.
* `two_stage_certified`: the deterministic certificate. `two_stage_rate_core`: the rate, uniformly over the class.
* `error_record_two_stage_rate`, `price_record_two_stage_rate`: part (iii) for both records, for every `θ ≥ 0`.
-/

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision83

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision37
open Paper1Revision38 (cutQ)

section Interpolation

/-- The hat function. -/
noncomputable def hat (x : ℝ) : ℝ := max 0 (1-|x|)

theorem hat_nonneg (x : ℝ) : 0 ≤ hat x := le_max_left _ _

theorem hat_eq_zero {x : ℝ} (h : 1 ≤ |x|) : hat x = 0 := max_eq_left (by linarith)

theorem hat_continuous : Continuous hat := by unfold hat; fun_prop

theorem hat_sum (K : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ K → (∑ k ∈ Finset.range (K+1), hat (x-k)) = 1 := by
  induction K with
  | zero =>
    intro x h0 h1
    have : x = 0 := le_antisymm (by simpa using h1) h0
    simp [hat, this]
  | succ K ih =>
    intro x h0 h1
    rw [Finset.sum_range_succ]
    rcases le_or_gt x K with h | h
    · rw [ih x h0 h, hat_eq_zero, add_zero]
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
    · rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      · push_cast at h1 ⊢
        have e1 : hat (x-K) = 1-(x-K) := by
          unfold hat; rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
        have e2 : hat (x-(K+1)) = 1-((K+1)-x) := by
          unfold hat; rw [abs_of_nonpos (by linarith), neg_sub]; exact max_eq_right (by linarith)
        rw [e1, e2]; ring
      · intro k hk
        have hk1 : (k:ℝ)+1 ≤ K := by exact_mod_cast Finset.mem_range.mp hk
        apply hat_eq_zero
        rw [abs_of_nonneg (by linarith)]; linarith

/-- Linear interpolation of the values of `g` at the `K + 1` nodes of the uniform grid on `[lo, hi]`. -/
noncomputable def gridInterp (g : ℝ → ℝ) (lo hi : ℝ) (K : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), g (gridNode lo hi K k)*hat ((z-lo)/((hi-lo)/K)-k)

/-- On each cell of the grid the interpolation is the straight line through the two node values. -/
theorem gridInterp_cell (g : ℝ → ℝ) (lo hi : ℝ) (K : ℕ) (hlh : lo < hi) (k : ℕ) (hk : k < K) (v : ℝ)
    (hv : v ∈ Icc (0:ℝ) 1) :
    gridInterp g lo hi K ((1-v)*gridNode lo hi K k+v*gridNode lo hi K (k+1)) =
      (1-v)*g (gridNode lo hi K k)+v*g (gridNode lo hi K (k+1)) := by
  have hK : (0:ℝ) < K := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hh : 0 < (hi-lo)/K := div_pos (by linarith) hK
  have hx : ((1-v)*gridNode lo hi K k+v*gridNode lo hi K (k+1)-lo)/((hi-lo)/K) = k+v := by
    rw [div_eq_iff hh.ne']; unfold gridNode; push_cast; ring
  unfold gridInterp
  rw [hx, Finset.sum_eq_add k (k+1) (by omega)]
  · have e1 : hat ((k:ℝ)+v-k) = 1-v := by
      unfold hat; rw [add_sub_cancel_left, abs_of_nonneg hv.1]; exact max_eq_right (by linarith [hv.2])
    have e2 : hat ((k:ℝ)+v-((k+1:ℕ):ℝ)) = v := by
      unfold hat
      rw [show (k:ℝ)+v-((k+1:ℕ):ℝ) = -(1-v) by push_cast; ring, abs_neg, abs_of_nonneg (by linarith [hv.2])]
      rw [max_eq_right (by linarith [hv.1])]; ring
    rw [e1, e2]; ring
  · intro j _ hj
    rw [hat_eq_zero, mul_zero]
    rcases lt_or_gt_of_ne hj.1 with h | h
    · have : (j:ℝ)+1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.1]
    · have : (k:ℝ)+2 ≤ j := by exact_mod_cast (by have := hj.2; omega : k+2 ≤ j)
      rw [abs_of_nonpos (by linarith [hv.2])]; linarith [hv.2]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem gridInterp_continuous (g : ℝ → ℝ) (lo hi : ℝ) (K : ℕ) : Continuous (gridInterp g lo hi K) := by
  unfold gridInterp
  refine continuous_finsetSum _ fun k _ => continuous_const.mul (hat_continuous.comp ?_)
  fun_prop

theorem gridNode_mem (lo hi : ℝ) (K : ℕ) (hK : 0 < K) (hlh : lo ≤ hi) {k : ℕ} (hk : k ≤ K) :
    gridNode lo hi K k ∈ Icc lo hi := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hh : 0 ≤ (hi-lo)/K := div_nonneg (by linarith) hK0.le
  have hkK : (k:ℝ) ≤ K := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_right hkK hh
  rw [mul_div_cancel₀ _ hK0.ne'] at h1
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh
  unfold gridNode
  exact ⟨by linarith, by linarith⟩

/-- The interpolation error is the node error plus the variation of the target over one cell. -/
theorem gridInterp_error (g G : ℝ → ℝ) (lo hi e L z : ℝ) (K : ℕ) (hK : 0 < K) (hlh : lo < hi)
    (hz : z ∈ Icc lo hi) (hL : 0 ≤ L)
    (hnode : ∀ k ≤ K, |g (gridNode lo hi K k)-G (gridNode lo hi K k)| ≤ e)
    (hLip : ∀ x ∈ Icc lo hi, |G x-G z| ≤ L*|x-z|) :
    |gridInterp g lo hi K z-G z| ≤ e+L*((hi-lo)/K) := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hh : 0 < (hi-lo)/K := div_pos (by linarith) hK0
  set h := (hi-lo)/K with hhdef
  set x := (z-lo)/h with hxdef
  have hx0 : 0 ≤ x := div_nonneg (by linarith [hz.1]) hh.le
  have hxK : x ≤ K := by
    rw [hxdef, div_le_iff₀ hh, hhdef, mul_div_cancel₀ _ hK0.ne']; linarith [hz.2]
  have hsum := hat_sum K x hx0 hxK
  have h1 : gridInterp g lo hi K z-G z = ∑ k ∈ Finset.range (K+1), (g (gridNode lo hi K k)-G z)*hat (x-k) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]; rfl
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ k ∈ Finset.range (K+1), |(g (gridNode lo hi K k)-G z)*hat (x-k)|)
      ≤ ∑ k ∈ Finset.range (K+1), (e+L*h)*hat (x-k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : k ≤ K := by have := Finset.mem_range.mp hk; omega
        rw [abs_mul, abs_of_nonneg (hat_nonneg _)]
        rcases le_or_gt 1 |x-k| with hf | hn
        · rw [hat_eq_zero hf]; simp
        · refine mul_le_mul_of_nonneg_right ?_ (hat_nonneg _)
          have hd : |gridNode lo hi K k-z| ≤ h := by
            have : gridNode lo hi K k-z = -((x-k)*h) := by
              unfold gridNode; rw [sub_mul, hxdef, div_mul_cancel₀ _ hh.ne']; ring
            rw [this, abs_neg, abs_mul, abs_of_pos hh]
            exact mul_le_of_le_one_left hh.le hn.le
          have h2 := hLip _ (gridNode_mem lo hi K hK hlh.le hkK)
          calc |g (gridNode lo hi K k)-G z| ≤ |g (gridNode lo hi K k)-G (gridNode lo hi K k)|+
                |G (gridNode lo hi K k)-G z| := abs_sub_le _ _ _
            _ ≤ e+L*h := add_le_add (hnode k hkK) (h2.trans (mul_le_mul_of_nonneg_left hd hL))
    _ = e+L*h := by rw [← Finset.mul_sum, hsum, mul_one]

end Interpolation

section Estimator

/-- The plug-in Stieltjes transform of Theorem 7.3(iv), from the truncated autoregressive transform. -/
noncomputable def pilotStieltjes {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l)) (a floor : ℝ)
    (impact : ℝ → ℝ) (z : ℝ) : ℝ :=
  reconstructedStieltjes a impact (fit ⟨0,hl⟩) (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))
    (fittedARTransform fit z) z

/-- **Stage 1.** The pilot root: the largest root on `[floor, 1]` of the plug-in equation of Theorem 7.3(iv). -/
noncomputable def pilotRoot {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l)) (a θ floor : ℝ)
    (impact : ℝ → ℝ) : Option ℝ :=
  selectPrincipalRoot (fun z => z-1+θ*impact z*pilotStieltjes hl fit a floor impact z) floor 1

/-- **Stage 2, transform.** On the window `[lo, hi]` the effective transform is estimated at the grid nodes with the
coefficients of Lemma B and interpolated linearly; the primitive transform is its affine image. -/
noncomputable def windowStieltjes (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) {l : ℕ} (hl : 0 < l)
    (fit : EuclideanSpace ℝ (Fin l)) (a floor : ℝ) (impact : ℝ → ℝ) (lo hi : ℝ) (K : ℕ) (z : ℝ) : ℝ :=
  reconstructedStieltjes a impact (fit ⟨0,hl⟩) (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))
    ((a/fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))/z +
      gridInterp (lemmaBCore coef fit a (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))) lo hi K z) z

/-- **The two-stage estimator of the proof of Main Theorem 7.4(iii)** (Supplement, Section S17), from fitted taps.
Stage 1 gives a pilot root `d₁`. If the window `[d₁ - τ, d₁ + τ]` lies in `[floor, ceil]`, Stage 2 takes the largest
root on the window of the cut equation with the interpolated transform and returns `1 - θ Ŝ(1) Q(root)`, where
`Ŝ(1)` comes from the truncated transform. It returns `none` (the fallback) if the pilot root does not exist, the
window is not included, or Stage 2 has no root. At `θ = 0` it returns the known budget `a`. -/
noncomputable def twoStageCut (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) {l : ℕ} (hl : 0 < l)
    (fit : EuclideanSpace ℝ (Fin l)) (a t c θ floor ceil τ : ℝ) (K : ℕ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else
    (pilotRoot hl fit a θ floor (dealerImpact a t c)).bind fun d₁ =>
      if floor ≤ d₁-τ ∧ d₁+τ ≤ ceil then
        (selectPrincipalRoot (fun z => z-1+θ*dealerImpact a t c z*
          windowStieltjes coef hl fit a floor (dealerImpact a t c) (d₁-τ) (d₁+τ) K z) (d₁-τ) (d₁+τ)).map
          fun root => 1-θ*pilotStieltjes hl fit a floor (dealerImpact a t c) 1*cutQ a t c root
      else none

theorem reconstructed_continuousOn (a : ℝ) (impact : ℝ → ℝ) (v d lo hi : ℝ) (w : ℝ → ℝ) (hlo : 0 < lo)
    (hw : ContinuousOn w (Icc lo hi)) :
    ContinuousOn (fun z => reconstructedStieltjes a impact v d (w z) z) (Icc lo hi) := by
  have h0 : ∀ z ∈ Icc lo hi, z ≠ 0 := fun z hz => (hlo.trans_le hz.1).ne'
  unfold reconstructedStieltjes
  exact (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul
    (hw.sub (continuousOn_const.div continuousOn_id h0)))).div_const _

theorem dealerImpact_continuousOn (a t c floor hi : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hf : a+t < floor) (hhi : hi ≤ 1) :
    ContinuousOn (dealerImpact a t c) (Icc floor hi) := by
  intro z hz
  have hd := (dealer_den_band a t floor z ha ht hf ⟨hz.1, hz.2.trans hhi⟩).1
  unfold dealerImpact dealerDen
  fun_prop (disch := exact (ht.trans_le hd).ne')

/-- `Q(z) = (1 - a/z) κ(z)/(1 - z)` in terms of the reconstruction denominator. -/
theorem cutQ_eq (a t c z : ℝ) (hz : z ≠ 0) : cutQ a t c z = (dealerImpact a t c z/z)*(z-a)/(1-z) := by
  unfold cutQ; congr 1; field_simp

/-- `Q` is bounded and Lipschitz on `[floor, ceil]`, `ceil < 1`. -/
theorem cutQ_bounds (a t c floor ceil x y : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < floor)
    (hceil : ceil < 1) (hx : x ∈ Icc floor ceil) (hy : y ∈ Icc floor ceil) :
    |cutQ a t c x| ≤ (c/t)/(1-ceil) ∧
    |cutQ a t c x-cutQ a t c y| ≤
      ((c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2)/(1-ceil)+(c/t)/(1-ceil)^2)*|x-y| := by
  have hg : 0 < 1-ceil := by linarith
  have hx1 : x ∈ Icc floor 1 := ⟨hx.1, hx.2.trans hceil.le⟩
  have hy1 : y ∈ Icc floor 1 := ⟨hy.1, hy.2.trans hceil.le⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hbx := dealer_reconstruction_den_band a t c floor x ha ht hc hf hx1
  have hby := dealer_reconstruction_den_band a t c floor y ha ht hc hf hy1
  have hlip := dealer_reconstruction_den_lipschitz a t c floor x y ha ht hc hf hx1 hy1
  set q := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
  set X := (dealerImpact a t c x/x)*(x-a)
  set Y := (dealerImpact a t c y/y)*(y-a)
  have hct : 0 < c*t/2 := by positivity
  have hXx : 1-ceil ≤ 1-x := by linarith [hx.2]
  have hYy : 1-ceil ≤ 1-y := by linarith [hy.2]
  rw [cutQ_eq a t c x hx0.ne', cutQ_eq a t c y hy0.ne']
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos (hct.trans_le hbx.1), abs_of_pos (hg.trans_le hXx)]
    exact div_le_div₀ (by positivity) hbx.2 hg hXx
  · have e : X/(1-x)-Y/(1-y) = (X-Y)/(1-x)+Y*(x-y)/((1-x)*(1-y)) := by
      have h1 : 1-x ≠ 0 := (hg.trans_le hXx).ne'
      have h2 : 1-y ≠ 0 := (hg.trans_le hYy).ne'
      field_simp; ring
    rw [e, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (hg.trans_le hXx), div_mul_eq_mul_div]
      exact div_le_div₀ ((abs_nonneg _).trans hlip) hlip hg hXx
    · rw [abs_div, abs_mul, abs_of_pos (hct.trans_le hby.1),
        abs_of_pos (mul_pos (hg.trans_le hXx) (hg.trans_le hYy)), div_mul_eq_mul_div, pow_two]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hby.2 (abs_nonneg _)) (by positivity)
        (mul_le_mul hXx hYy hg.le (hg.trans_le hXx).le)

/-- At the post-cut root the budget of Theorem 7.3(i) is `1 - θ S(1) Q(R)`. -/
theorem budget_eq_cutQ (a t c θ R S1 SR : ℝ) (hR1 : R < 1)
    (hroot : R-1+θ*dealerImpact a t c R*SR = 0) :
    priceCutBudget a R S1 SR = 1-θ*S1*cutQ a t c R := by
  have h1 : 1-R ≠ 0 := by linarith
  have hS : SR ≠ 0 := by rintro rfl; apply h1; linarith
  have h2 : θ*dealerImpact a t c R*SR = 1-R := by linarith
  unfold priceCutBudget cutQ
  have : θ*S1*((1-a/R)*dealerImpact a t c R/(1-R)) = (1-a/R)*(S1/SR) := by
    rw [← h2]
    have h3 : θ*dealerImpact a t c R*SR ≠ 0 := by rw [h2]; exact h1
    have h4 : θ ≠ 0 := by rintro rfl; simp at h3
    have h5 : dealerImpact a t c R ≠ 0 := by intro h; rw [h] at h3; simp at h3
    field_simp
  rw [this]

/-- **Deterministic certificate for the two-stage estimator.** `S` is the primitive transform, `F` the cut residual,
`R` its root. The pilot transform is within `EP` of `S`, the Lemma B plug-in errors at window points within `2τ` of
`R` lead to a transform error at most `E₂`, and the window half-width `τ` exceeds both root errors. -/
theorem two_stage_certified {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l))
    (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) (S Gω : ℝ → ℝ) (a t c θ floor ceil τ R δ ν Kθ EP G LG E₂ σ₁ H : ℝ) (K : ℕ)
    (hK : 0 < K) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hf : a+t < floor) (hceil : ceil < 1)
    (hτ : 0 < τ) (hτδ : 2*τ ≤ δ) (hRlo : floor ≤ R-δ) (hRhi : R+2*τ ≤ ceil) (hν : 0 < ν)
    (hKθ : 0 ≤ Kθ) (hEP : 0 ≤ EP) (hE₂ : 0 ≤ E₂) (hLG : 0 ≤ LG)
    (hroot : R-1+θ*dealerImpact a t c R*S R = 0)
    (hmono : ∀ x ∈ Icc (R-δ) 1, ∀ y ∈ Icc (R-δ) 1, x ≤ y →
      ν*(y-x) ≤ (y-1+θ*dealerImpact a t c y*S y)-(x-1+θ*dealerImpact a t c x*S x))
    (hI : ∀ z ∈ Icc floor 1, |θ*dealerImpact a t c z| ≤ Kθ)
    (hpilot : ∀ z ∈ Icc floor 1, |pilotStieltjes hl fit a floor (dealerImpact a t c) z-S z| ≤ EP)
    (hG : ∀ z ∈ Icc floor ceil, |z-R| ≤ 2*τ →
      |lemmaBCore coef fit a (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) z-Gω z| ≤ G)
    (hGL : ∀ x ∈ Icc floor 1, ∀ y ∈ Icc floor 1, |Gω x-Gω y| ≤ LG*|x-y|)
    (hstage : ∀ z ∈ Icc floor 1, ∀ g : ℝ, |g-Gω z| ≤ G+LG*(2*τ/K) →
      |reconstructedStieltjes a (dealerImpact a t c) (fit ⟨0,hl⟩) (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))
        ((a/fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))/z+g) z-S z| ≤ E₂)
    (hone : |pilotStieltjes hl fit a floor (dealerImpact a t c) 1-S 1| ≤ σ₁) (hH : |S 1| ≤ H)
    (h1 : 2*(Kθ*EP)/ν ≤ τ/2) (h2 : 2*(Kθ*E₂)/ν ≤ τ/2) :
    ∃ est, twoStageCut coef hl fit a t c θ floor ceil τ K = some est ∧
      |est-priceCutBudget a R (S 1) (S R)| ≤ θ*(σ₁*((c/t)/(1-ceil))+
        H*(((c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2)/(1-ceil)+(c/t)/(1-ceil)^2)*(2*(Kθ*E₂)/ν))) := by
  classical
  set I := dealerImpact a t c with hIdef
  set dhat := fittedDealerRoot a floor 1 (fit ⟨0,hl⟩) with hdhat
  have hf0 : 0 < floor := by linarith
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hres (Shat : ℝ → ℝ) (E z : ℝ) (hz : z ∈ Icc floor 1) (hE : |Shat z-S z| ≤ E) :
      |(z-1+θ*I z*Shat z)-(z-1+θ*I z*S z)| ≤ Kθ*E := by
    rw [show (z-1+θ*I z*Shat z)-(z-1+θ*I z*S z) = (θ*I z)*(Shat z-S z) by ring, abs_mul]
    exact mul_le_mul (hI z hz) hE (abs_nonneg _) hKθ
  have hIc (hi : ℝ) (hhi : hi ≤ 1) : ContinuousOn I (Icc floor hi) :=
    dealerImpact_continuousOn a t c floor hi ha ht hf hhi
  -- Stage 1
  have hAR : ContinuousOn (fittedARTransform fit) (Icc floor 1) := by
    unfold fittedARTransform
    refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
    exact (continuousOn_id.pow _).inv₀ fun z hz => pow_ne_zero _ (hf0.trans_le hz.1).ne'
  have hc1 : ContinuousOn (fun z => z-1+θ*I z*pilotStieltjes hl fit a floor I z) (Icc floor 1) :=
    (continuousOn_id.sub continuousOn_const).add ((continuousOn_const.mul (hIc 1 le_rfl)).mul
      (reconstructed_continuousOn a I _ _ floor 1 _ hf0 hAR))
  have hsub1 : Icc (R-δ) 1 ⊆ Icc floor 1 := Icc_subset_Icc_left hRlo
  obtain ⟨d₁, hd₁, -, hd₁R⟩ := principal_root_rule_certified (fun z => z-1+θ*I z*S z)
    (fun z => z-1+θ*I z*pilotStieltjes hl fit a floor I z) floor (R-δ) 1 R ν (Kθ*EP) hRlo hν
    (mul_nonneg hKθ hEP) (by linarith) (by linarith) hroot (hc1.mono hsub1)
    (fun z hz => hres _ EP z (hsub1 hz) (hpilot z (hsub1 hz))) hmono
  have hd₁R' : |d₁-R| ≤ τ/2 := hd₁R.trans h1
  obtain ⟨hdl, hdr⟩ := abs_le.mp hd₁R'
  -- the window
  have hwin : floor ≤ d₁-τ ∧ d₁+τ ≤ ceil := ⟨by linarith, by linarith⟩
  have hsub2 : Icc (d₁-τ) (d₁+τ) ⊆ Icc floor ceil := Icc_subset_Icc hwin.1 hwin.2
  have hsub3 : Icc floor ceil ⊆ Icc floor 1 := Icc_subset_Icc_right hceil.le
  have hnear (z : ℝ) (hz : z ∈ Icc (d₁-τ) (d₁+τ)) : |z-R| ≤ 2*τ := by
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have hlh : d₁-τ < d₁+τ := by linarith
  -- Stage 2
  have hcore (z : ℝ) (hz : z ∈ Icc (d₁-τ) (d₁+τ)) :
      |gridInterp (lemmaBCore coef fit a dhat) (d₁-τ) (d₁+τ) K z-Gω z| ≤ G+LG*(2*τ/K) := by
    have h := gridInterp_error (lemmaBCore coef fit a dhat) Gω (d₁-τ) (d₁+τ) G LG z K hK hlh hz hLG
      (fun k hk => by
        have hm := gridNode_mem (d₁-τ) (d₁+τ) K hK hlh.le hk
        exact hG _ (hsub2 hm) (hnear _ hm))
      (fun x hx => hGL x (hsub3 (hsub2 hx)) z (hsub3 (hsub2 hz)))
    rwa [show d₁+τ-(d₁-τ) = 2*τ by ring] at h
  have hwS (z : ℝ) (hz : z ∈ Icc (d₁-τ) (d₁+τ)) :
      |windowStieltjes coef hl fit a floor I (d₁-τ) (d₁+τ) K z-S z| ≤ E₂ :=
    hstage z (hsub3 (hsub2 hz)) _ (hcore z hz)
  have hlo0 : 0 < d₁-τ := hf0.trans_le hwin.1
  have hc2 : ContinuousOn (fun z => z-1+θ*I z*windowStieltjes coef hl fit a floor I (d₁-τ) (d₁+τ) K z)
      (Icc (d₁-τ) (d₁+τ)) := by
    refine (continuousOn_id.sub continuousOn_const).add ((continuousOn_const.mul
      ((hIc ceil hceil.le).mono hsub2)).mul (reconstructed_continuousOn a I _ _ _ _ _ hlo0 ?_))
    exact (continuousOn_const.div continuousOn_id fun z hz => (hlo0.trans_le hz.1).ne').add
      (gridInterp_continuous _ _ _ _).continuousOn
  have hsub4 : Icc (d₁-τ) (d₁+τ) ⊆ Icc (R-δ) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨root, hr, -, hrR⟩ := principal_root_rule_certified (fun z => z-1+θ*I z*S z)
    (fun z => z-1+θ*I z*windowStieltjes coef hl fit a floor I (d₁-τ) (d₁+τ) K z) (d₁-τ) (d₁-τ) (d₁+τ) R ν
    (Kθ*E₂) le_rfl hν (mul_nonneg hKθ hE₂) (by linarith) (by linarith) hroot hc2
    (fun z hz => hres _ E₂ z (hsub3 (hsub2 hz)) (hwS z hz))
    (fun x hx y hy hxy => hmono x (hsub4 hx) y (hsub4 hy) hxy)
  have hrmem : root ∈ Icc floor ceil := by
    obtain ⟨h3, h4⟩ := abs_le.mp (hrR.trans h2)
    exact ⟨by linarith, by linarith⟩
  have hRmem : R ∈ Icc floor ceil := ⟨by linarith, by linarith⟩
  refine ⟨1-θ*pilotStieltjes hl fit a floor I 1*cutQ a t c root, ?_, ?_⟩
  · unfold twoStageCut pilotRoot
    rw [ite_eq_right hθ.ne', hd₁, Option.bind_some, ite_eq_left hwin, hr, Option.map_some]
  · rw [budget_eq_cutQ a t c θ R (S 1) (S R) (by linarith) hroot]
    have hQ := cutQ_bounds a t c floor ceil root R ha ht hc hf hceil hrmem hRmem
    rw [show 1-θ*pilotStieltjes hl fit a floor I 1*cutQ a t c root-(1-θ*S 1*cutQ a t c R) =
      -(θ*((pilotStieltjes hl fit a floor I 1-S 1)*cutQ a t c root+S 1*(cutQ a t c root-cutQ a t c R))) by ring,
      abs_neg, abs_mul, abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hθ.le
    · rw [abs_mul]
      exact mul_le_mul hone hQ.1 (abs_nonneg _) ((abs_nonneg _).trans hone)
    · rw [abs_mul]
      refine mul_le_mul hH (hQ.2.trans (mul_le_mul_of_nonneg_left hrR ?_)) (abs_nonneg _)
        ((abs_nonneg _).trans hH)
      have : 0 < 1-ceil := by linarith
      positivity

end Estimator

end Paper1Revision83

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision83

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision37
open Paper1Revision38 (cutQ)

/-- The impact at any admissible root is at least the impact at one. -/
theorem dealerImpact_ge_one (a t c floor z : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < floor)
    (hz : z ∈ Icc floor 1) : dealerImpact a t c 1 ≤ dealerImpact a t c z := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hd := ht.trans_le (dealer_den_band a t floor z ha ht hf hz).1
  have hd1 := ht.trans_le (dealer_den_band a t floor 1 ha ht hf ⟨hz.1.trans hz.2, le_rfl⟩).1
  have hkey : dealerDen a t z ≤ z*dealerDen a t 1 := by
    unfold dealerDen
    have h1 : z-a ≤ z*(1-a) := by nlinarith [hz.2]
    have h0 : 0 ≤ z-a := by linarith [hz.1]
    have h2 : Real.sqrt ((z-a)^2-t^2) ≤ z*Real.sqrt ((1-a)^2-t^2) := by
      rw [← Real.sqrt_sq hz0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz0.le]
      apply Real.sqrt_le_sqrt
      have h3 := pow_le_pow_left₀ h0 h1 2
      have h4 : z^2 ≤ 1 := pow_le_one₀ hz0.le hz.2
      nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr h4) (sq_nonneg t)]
    linarith
  unfold dealerImpact
  rw [one_mul, mul_div_assoc', div_le_div_iff₀ hd1 hd]
  nlinarith [mul_le_mul_of_nonneg_left hkey hc.le]

/-- The ceiling `(1 + D̄_θ)/2` of the paper's search interval, `D̄_θ = 1 - θ κ(1) W_min`. -/
noncomputable def windowCeiling (a t c θ M : ℝ) : ℝ := 1-θ*dealerImpact a t c 1*M/2

theorem dealerImpact_one_pos (a t c floor : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < floor)
    (hf1 : floor ≤ 1) : 0 < dealerImpact a t c 1 :=
  mul_pos one_pos (div_pos hc (ht.trans_le (dealer_den_band a t floor 1 ha ht hf ⟨hf1, le_rfl⟩).1))

/-- Model facts used by the two-stage certificate, for one finite population of the class and one fitted tap vector
within `e` of the true taps. -/
theorem population_transform_facts {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l))
    (a t c θ b μ floor D R δ ν M U A e : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ)
    (hD : D ∈ Icc floor 1) (hR : R ∈ Icc floor 1) (hleft : floor ≤ R-δ)
    (hM : 0 < M) (hA : 0 ≤ A)
    (hMlow : M ≤ ∑ i ∈ s, w i) (hU : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPre : D-1+dealerImpact a t c D*finiteStieltjes s w r D=0)
    (hPost : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0)
    (hSlope : ∀ z ∈ interior (Icc (R-δ) 1),
      ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z)
    (hφ : ∀ j, |populationTap s w r D a (dealerImpact a t c D) j| ≤ A*b^j)
    (hfit : ‖fit-(WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val) :
      EuclideanSpace ℝ (Fin l))‖ ≤ e) :
    let I := dealerImpact a t c
    let S := finiteStieltjes s w r
    let Gω := fun z => (I D/D)*finiteStieltjes s (effectiveMass w r D a) r z
    let dhat := fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)
    let m := c*t/2
    let q := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
    let H := U/μ
    let ei := |a| *e/floor^2
    let Bω := A/(floor-b) + |a|/floor^2
    let σ := fun G : ℝ => ((e+ei)+(e*(Bω+G) + ((ei/floor + G)+ei/floor)))/m + ((c/t)*H)*(q*e)/m^2
    let tail := A/floor*(b/floor)^l/(1-b/floor)
    let tail1 := A*b^l/(1-b)
    let Bw1 := Real.sqrt l*e + tail1 + A/(floor-b) + |a|/floor
    let σ1 := ((e+ei)+(e*Bw1 + 1*((Real.sqrt l*e + tail1) + ei/floor)))/m + ((c/t)*H)*(q*e)/m^2
    (∀ z ∈ Icc floor 1, |θ*I z| ≤ θ*(c/t)) ∧
    (∀ x ∈ Icc (R-δ) 1, ∀ y ∈ Icc (R-δ) 1, x ≤ y →
      ν*(y-x) ≤ (y-1+θ*I y*S y)-(x-1+θ*I x*S x)) ∧
    (Real.sqrt l*(floor^l)⁻¹*e+tail ≤ 1 → ∀ z ∈ Icc floor 1, |pilotStieltjes hl fit a floor I z-S z| ≤
      reconstructionRadius l a floor e tail m q (A/(floor-b)+1+a/floor^2) ((c/t)*H)) ∧
    (∀ z ∈ Icc floor 1, ∀ g G : ℝ, |g-Gω z| ≤ G →
      |reconstructedStieltjes a I (fit ⟨0,hl⟩) dhat ((a/dhat)/z+g) z-S z| ≤ σ G) ∧
    |pilotStieltjes hl fit a floor I 1-S 1| ≤ σ1 ∧ |S 1| ≤ H ∧
    (∀ x ∈ Icc floor 1, ∀ y ∈ Icc floor 1, |Gω x-Gω y| ≤ ((c/t)*(U/μ)/μ^2)*|x-y|) ∧
    R ≤ 1-θ*I 1*M := by
  intro I S Gω dhat m q H ei Bω σ tail tail1 Bw1 σ1
  set φ := populationTap s w r D a (I D) with hφdef
  set taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val) with htaps
  have hf0 : 0 < floor := by linarith
  have hbf : b < floor := by linarith
  have hU0 : 0 ≤ U := hM.le.trans (hMlow.trans hU)
  have hOne : (1:ℝ) ∈ Icc floor 1 := ⟨hD.1.trans hD.2,le_rfl⟩
  have hm : 0 < m := by positivity
  have hq : 0 ≤ q := by positivity
  have he : 0 ≤ e := (norm_nonneg _).trans hfit
  have hi (z : ℝ) (hz : z ∈ Icc floor 1) : 0 < I z := mul_pos (hf0.trans_le hz.1)
    (div_pos hc (ht.trans_le (dealer_den_band a t floor z ha ht hf hz).1))
  let Ψ := fun z => a/D/z+(I D/D)*finiteStieltjes s (effectiveMass w r D a) r z
  have hid (z : ℝ) (hz : z ∈ Icc floor 1) :
      S z = reconstructedStieltjes a I (φ 0) D (Ψ z) z :=
    (population_reconstruction_exact s w r I a D z (hf0.trans_le hD.1).ne' (hi D hD).ne'
      (show 0 < D-a by linarith [hD.1]).ne'
      (fun i hm => (show 0 < D-r i by linarith [(hr i hm).2,hD.1]).ne')
      (fun i hm => (show 0 < z-r i by linarith [(hr i hm).2,hz.1]).ne')).symm
  have hSbound (z : ℝ) (hz : z ∈ Icc floor 1) : M ≤ S z ∧ S z ≤ H := by
    have h := finite_stieltjes_mass_bounds s w r b μ z hμ (hfμ.trans hz.1) hz.2 hw hr
    exact ⟨hMlow.trans h.1,h.2.trans (div_le_div_of_nonneg_right hU hμ.le)⟩
  have hn (z : ℝ) (hz : z ∈ Icc floor 1) :
      |taps ⟨0,hl⟩-a/D+(D-z)*(Ψ z-(a/D)/z)| ≤ (c/t)*H := by
    have hden := dealer_reconstruction_den_band a t c floor D ha ht hc hf hD
    have hp : 0 < (I D/D)*(D-a) := (by positivity : 0 < c*t/2).trans_le hden.1
    have heq := hid z hz
    change S z = (φ 0-a/D+(D-z)*(Ψ z-(a/D)/z))/((I D/D)*(D-a)) at heq
    rw [eq_div_iff hp.ne'] at heq
    change |φ 0-a/D+(D-z)*(Ψ z-(a/D)/z)| ≤ _
    rw [← heq,abs_mul,abs_of_nonneg (hM.le.trans (hSbound z hz).1),abs_of_pos hp,mul_comm]
    exact mul_le_mul hden.2 (hSbound z hz).2 (hM.le.trans (hSbound z hz).1) (by positivity)
  have hBω (z : ℝ) (hz : z ∈ Icc floor 1) : |Gω z| ≤ Bω := by
    have h4 := population_ar_transform_bound s w r D a (I D) b floor A hb hbf hA hr hφ z hz.1
    have hz0 : 0 < z := hf0.trans_le hz.1
    have hD0 : 0 < D := hf0.trans_le hD.1
    have h5 : |a/D/z| ≤ |a|/floor^2 := by
      rw [div_div, abs_div, abs_of_pos (mul_pos hD0 hz0), pow_two]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul hD.1 hz.1 hf0.le hD0.le)
    have h6 := abs_sub (a/D/z + Gω z) (a/D/z)
    rw [add_sub_cancel_left] at h6
    change |a/D/z + Gω z| ≤ _ at h4
    change |Gω z| ≤ A/(floor-b) + |a|/floor^2
    linarith
  have hroot0 : D = 1+a-taps ⟨0,hl⟩ := by
    have ht0 := population_first_tap_from_root s w r D a (I D) (hf0.trans_le hD.1).ne' hPre
    change D = 1+a-φ 0
    linarith [ht0]
  let zeroLag : Fin l := ⟨0,hl⟩
  have hV : |fit zeroLag-taps zeroLag| ≤ e := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (fit-taps) zeroLag).trans hfit
  have hd : dhat ∈ Icc floor (1:ℝ) := by
    change max floor (min 1 (1+a-fit zeroLag)) ∈ Icc floor (1:ℝ)
    exact ⟨le_max_left _ _, max_le hOne.1 (min_le_left _ _)⟩
  have hrd : |dhat-D| ≤ e := fitted_dealer_root_error a floor 1 _ _ D e hroot0 hD.1 hD.2 hV
  have hia : |a/dhat-a/D| ≤ ei := by
    simpa only [ei, sub_self, abs_zero, zero_div, zero_add] using
      fitted_budget_ratio_error a a dhat D floor |a| 0 e hf0 hd.1 hD.1 le_rfl (by simp) hrd
  have hdenB (x : ℝ) (hx : x ∈ Icc floor 1) := dealer_reconstruction_den_band a t c floor x ha ht hc hf hx
  have hdenL := (dealer_reconstruction_den_lipschitz a t c floor dhat D ha ht hc hf hd hD).trans
    (mul_le_mul_of_nonneg_left hrd hq)
  have hτz (z : ℝ) (hz : z ∈ Icc floor 1) : |fittedARTransform taps z-Ψ z| ≤ tail :=
    population_ar_transform_tail s w r D a (I D) b floor A l hb hbf hA hr hφ z hz.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hd := (dealer_den_band a t floor z ha ht hf hz).1
    rw [abs_mul,abs_of_pos hθ,abs_of_pos (hi z hz)]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    exact (mul_le_of_le_one_left (div_nonneg hc.le (ht.le.trans hd)) hz.2).trans
      (div_le_div_of_nonneg_left hc.le ht hd)
  · have hFs : DifferentiableOn ℝ (fun z => z-1+θ*I z*S z) (Icc (R-δ) 1) := by
      intro z hz
      have hzf : floor ≤ z := hleft.trans hz.1
      have hdisc : 0 < (z-a)^2-t^2 := by
        have hza : t < z-a := by linarith
        nlinarith only [mul_pos (sub_pos.mpr hza) (show 0 < z-a+t by linarith)]
      have hd := (ht.trans_le (dealer_den_band a t floor z ha ht hf ⟨hzf,hz.2⟩).1).ne'
      have hmem (i : ι) (hi : i ∈ s) : z-r i ≠ 0 :=
        (show 0 < z-r i by linarith [(hr i hi).2]).ne'
      have hSt : DifferentiableAt ℝ S z := by
        unfold S finiteStieltjes
        exact DifferentiableAt.fun_sum fun i hi => (differentiableAt_const (c := w i)).div
          (differentiableAt_id.sub_const (r i)) (hmem i hi)
      have hIt : DifferentiableAt ℝ I z := by
        unfold I dealerImpact dealerDen
        fun_prop (disch := first | exact hd | exact hdisc.ne')
      exact ((differentiableAt_id.sub_const 1).add
        ((hIt.const_mul θ).mul hSt)).differentiableWithinAt
    exact residual_secant_of_derivative _ (R-δ) 1 ν hFs.continuousOn (hFs.mono interior_subset) hSlope
  · intro htr z hz
    rw [hid z hz]
    refine uniform_reconstruction_from_taps hl fit taps a floor D e tail m q (A/(floor-b)+1+a/floor^2)
      ((c/t)*H) I Ψ hf0 hOne.1 hD hroot0 hfit hτz hm (fun x hx => (hdenB x hx).1)
      (fun x hx => dealer_reconstruction_den_lipschitz a t c floor x D ha ht hc hf hx hD) hq ?_ hn z hz
    intro z hz
    have hh := fitted_ar_transform_error fit taps z (floor^l)⁻¹ e (by positivity)
      (ar_transform_weights_of_floor floor z hf0 hOne.1 hz.1) hfit
    have hbnd : |fittedARTransform fit z| ≤ A/(floor-b)+1 := by
      have h1 := abs_sub_abs_le_abs_sub (fittedARTransform fit z) (fittedARTransform taps z)
      have h2 := abs_sub_abs_le_abs_sub (fittedARTransform taps z) (Ψ z)
      have h3 := hτz z hz
      have h4 := population_ar_transform_bound s w r D a (I D) b floor A hb hbf hA hr hφ z hz.1
      change |Ψ z| ≤ _ at h4
      linarith only [hh,h1,h2,h3,h4,htr]
    apply (abs_sub _ _).trans
    apply add_le_add hbnd
    rw [div_div, abs_of_nonneg (div_nonneg ha (mul_nonneg (hf0.le.trans hd.1) (hf0.le.trans hz.1)))]
    exact div_le_div_of_nonneg_left ha (sq_pos_of_pos hf0) (by
      rw [pow_two]
      exact mul_le_mul hd.1 hz.1 hf0.le (hf0.le.trans hd.1))
  · intro z hz g G hG
    have hG0 : 0 ≤ G := (abs_nonneg _).trans hG
    have hz0 : 0 < z := hf0.trans_le hz.1
    have hiZ : |(a/dhat)/z-(a/D)/z| ≤ ei/floor := by
      rw [← sub_div, abs_div, abs_of_pos hz0]
      exact div_le_div₀ ((abs_nonneg _).trans hia) hia hf0 hz.1
    have hw1 : |((a/dhat)/z+g)-Ψ z| ≤ ei/floor+G := by
      rw [show ((a/dhat)/z+g)-Ψ z = ((a/dhat)/z-(a/D)/z)+(g-Gω z) by simp only [Ψ, Gω]; ring]
      exact (abs_add_le _ _).trans (add_le_add hiZ hG)
    have hW : |((a/dhat)/z+g)-(a/dhat)/z| ≤ Bω+G := by
      rw [add_sub_cancel_left]
      have := abs_sub_abs_le_abs_sub g (Gω z)
      linarith [hBω z hz]
    have hdz : |D-z| ≤ 1 := abs_le.mpr ⟨by linarith [hD.1,hz.2],by linarith [hD.2,hz.1]⟩
    rw [hid z hz]
    have h := reconstructed_stieltjes_error a I (fit zeroLag) (taps zeroLag) dhat D ((a/dhat)/z+g) (Ψ z) z
      floor m e e (ei/floor+G) ei (q*e) 1 (Bω+G) ((c/t)*H) hf0 hz.1 hm (hdenB _ hd).1 (hdenB _ hD).1 hV hrd hw1
      hia hdenL hdz hW (hn z hz)
    simpa only [one_mul] using h
  · have hτ1 : |fittedARTransform taps 1 - Ψ 1| ≤ tail1 := by
      have h := population_ar_transform_tail s w r D a (I D) b 1 A l hb hb1 hA hr hφ 1 le_rfl
      show |fittedARTransform taps 1 - (a/D/1+(I D/D)*finiteStieltjes s (effectiveMass w r D a) r 1)|
        ≤ A*b^l/(1-b)
      simpa using h
    have hw1 : |fittedARTransform fit 1 - Ψ 1| ≤ Real.sqrt l*e + tail1 := by
      have h := fitted_ar_transform_error fit taps 1 1 e zero_le_one (fun j => by simp) hfit
      rw [mul_one] at h
      exact (abs_sub_le _ (fittedARTransform taps 1) _).trans (add_le_add h hτ1)
    have hW1 : |fittedARTransform fit 1 - (a/dhat)/1| ≤ Bw1 := by
      have h4 := population_ar_transform_bound s w r D a (I D) b floor A hb hbf hA hr hφ 1 hOne.1
      have h5 : |a/dhat| ≤ |a|/floor := by
        rw [abs_div, abs_of_pos (hf0.trans_le hd.1)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hf0 hd.1
      rw [div_one]
      have h6 := abs_sub_le (fittedARTransform fit 1) (Ψ 1) (a/dhat)
      have h7 := abs_sub_le (Ψ 1) 0 (a/dhat)
      simp only [sub_zero, zero_sub, abs_neg] at h7
      change |Ψ 1| ≤ _ at h4
      simp only [Bw1]
      linarith
    rw [hid 1 hOne]
    have hdz : |D-1| ≤ 1 := abs_le.mpr ⟨by linarith [hD.1,hf0], by linarith [hD.2]⟩
    exact reconstructed_stieltjes_error a I (fit zeroLag) (taps zeroLag) dhat D
      (fittedARTransform fit 1) (Ψ 1) 1 floor m e e (Real.sqrt l*e + tail1) ei (q*e) 1 Bw1
      ((c/t)*H) hf0 hOne.1 hm (hdenB _ hd).1 (hdenB _ hD).1 hV hrd hw1 hia hdenL hdz hW1 (hn 1 hOne)
  · rw [abs_of_pos (hM.trans_le (hSbound 1 hOne).1)]; exact (hSbound 1 hOne).2
  · intro x hx y hy
    have hID : I D/D = c/dealerDen a t D := by
      have : D ≠ 0 := (hf0.trans_le hD.1).ne'
      simp only [I, dealerImpact]; field_simp
    have hden := (dealer_den_band a t floor D ha ht hf hD).1
    have himp0 : 0 ≤ I D/D := by rw [hID]; exact div_nonneg hc.le (ht.le.trans hden)
    have himp : I D/D ≤ c/t := by rw [hID]; exact div_le_div_of_nonneg_left hc.le ht hden
    have hem : ∀ i ∈ s, 0 ≤ effectiveMass w r D a i ∧ effectiveMass w r D a i ≤ w i/μ := by
      intro i hi
      have hDr : μ ≤ D - r i := by linarith [(hr i hi).2, hD.1]
      have hDa : 0 ≤ D - a := by linarith [hD.1]
      have hDa1 : D - a ≤ 1 := by linarith [hD.2]
      unfold effectiveMass
      constructor
      · exact div_nonneg (mul_nonneg (hw i hi) hDa) (by linarith)
      · rw [div_le_div_iff₀ (by linarith) hμ]
        nlinarith [hw i hi, mul_le_mul_of_nonneg_left hDa1 (hw i hi)]
    have hsum : (∑ i ∈ s, effectiveMass w r D a i) ≤ U/μ := by
      calc (∑ i ∈ s, effectiveMass w r D a i) ≤ ∑ i ∈ s, w i/μ := Finset.sum_le_sum fun i hi => (hem i hi).2
        _ = (∑ i ∈ s, w i)/μ := by rw [Finset.sum_div]
        _ ≤ U/μ := div_le_div_of_nonneg_right hU hμ.le
    have hlip := finite_stieltjes_lipschitz s (effectiveMass w r D a) r b μ x y hμ (hfμ.trans hx.1)
      (hfμ.trans hy.1) (fun i hi => (hem i hi).1) (fun i hi => (hr i hi).2)
    have h1 : |Gω x-Gω y| = (I D/D)*|finiteStieltjes s (effectiveMass w r D a) r x-
        finiteStieltjes s (effectiveMass w r D a) r y| := by
      simp only [Gω]; rw [← mul_sub, abs_mul, abs_of_nonneg himp0]
    rw [h1]
    calc _ ≤ (c/t)*((U/μ)/μ^2*|x-y|) := by
          refine mul_le_mul himp (hlip.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  · have h1 := dealerImpact_ge_one a t c floor R ha ht hc hf hR
    have h2 := (hSbound R hR).1
    have h3 : I 1*M ≤ I R*S R := mul_le_mul h1 h2 hM.le (hi R hR).le
    have h4 := mul_le_mul_of_nonneg_left h3 hθ.le
    change R-1+θ*I R*S R = 0 at hPost
    nlinarith

end Paper1Revision83

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision83

universe u

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision37
open Paper1Revision38 (cutQ)

/-- Lemma B applied to the fitted effective taps of one population, at one point `z`. -/
theorem plugin_error {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D : ℝ) {l : ℕ} (hl : 0 < l)
    (fit : EuclideanSpace ℝ (Fin l)) (coef : ℝ → Σ N : ℕ, (Fin N → ℝ))
    (a t c b μ f U A Wω Cδ E₀ u z B : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hf1 : f < 1) (hU0 : 0 ≤ U)
    (hA_def : A = 1+(c/t)*(U/μ)) (hWω : Wω = (c/t)*(U/μ))
    (hCδ : Cδ = (1+|a|/f^2)*E₀ + A/Real.sqrt (1-b^2)) (hbl : b^l ≤ u)
    (hD : D ∈ Icc f 1) (hUw : ∑ i ∈ s, w i ≤ U) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPre : D-1+dealerImpact a t c D*finiteStieltjes s w r D=0)
    (hcoef : ∀ {ι' : Type u} (s' : Finset ι') (w' r' : ι' → ℝ), (∀ i ∈ s', 0 ≤ w' i) →
      (∀ i ∈ s', r' i ∈ Icc (0:ℝ) b) → (∑ i ∈ s', w' i) ≤ Wω →
      ∀ khat : ℕ → ℝ, (∀ N : ℕ, Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s', w' i * r' i ^ (j:ℕ))^2)
        ≤ Cδ*u) →
      |∑ j : Fin (coef z).1, (coef z).2 j * khat j - finiteStieltjes s' w' r' z| ≤ B)
    (hfit : ‖fit - (WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val) :
      EuclideanSpace ℝ (Fin l))‖ ≤ E₀*u) :
    |lemmaBCore coef fit a (fittedDealerRoot a f 1 (fit ⟨0,hl⟩)) z -
      (dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r z| ≤ B := by
  have hf0 : 0 < f := by linarith
  have hA : 0 ≤ A := by rw [hA_def]; positivity
  set I := dealerImpact a t c with hI_def
  have hD0 : 0 < D := hf0.trans_le hD.1
  have hφ : ∀ j, |populationTap s w r D a (I D) j| ≤ A*b^j := by
    rw [hA_def]; exact finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb hμ hf hfμ hD hUw hw hr
  set dhat := fittedDealerRoot a f 1 (fit ⟨0,hl⟩) with hdhat_def
  have hroot0 : D = 1+a-populationTap s w r D a (I D) 0 := by
    have ht0 := population_first_tap_from_root s w r D a (I D) hD0.ne' hPre
    linarith [ht0]
  have hV : |fit ⟨0,hl⟩ - populationTap s w r D a (I D) 0| ≤ E₀*u := by
    have := (PiLp.norm_apply_le (fit - (WithLp.toLp 2 (fun j => populationTap s w r D a (I D) j.val) :
      EuclideanSpace ℝ (Fin l))) ⟨0,hl⟩).trans hfit
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using this
  have hdmem : dhat ∈ Icc f (1:ℝ) := ⟨le_max_left _ _, max_le hf1.le (min_le_left _ _)⟩
  have hrd : |dhat - D| ≤ E₀*u := fitted_dealer_root_error a f 1 _ _ D _ hroot0 hD.1 hD.2 hV
  have hia : |a/dhat - a/D| ≤ |a| * (E₀*u)/f^2 := by
    simpa only [sub_self, abs_zero, zero_div, zero_add] using
      fitted_budget_ratio_error a a dhat D f |a| 0 (E₀*u) hf0 hdmem.1 hD.1 le_rfl (by simp) hrd
  let ωw : ι → ℝ := fun i => (I D/D)*effectiveMass w r D a i
  have hID : I D/D = c/dealerDen a t D := by
    simp only [hI_def, dealerImpact]; field_simp
  have hden := (dealer_den_band a t f D ha ht hf hD).1
  have himp0 : 0 ≤ I D/D := by rw [hID]; exact div_nonneg hc.le (ht.le.trans hden)
  have himp : I D/D ≤ c/t := by rw [hID]; exact div_le_div_of_nonneg_left hc.le ht hden
  have hem : ∀ i ∈ s, 0 ≤ effectiveMass w r D a i ∧ effectiveMass w r D a i ≤ w i/μ := by
    intro i hi
    have hDr : μ ≤ D - r i := by linarith [(hr i hi).2, hD.1]
    have hDa : 0 ≤ D - a := by linarith [hD.1]
    have hDa1 : D - a ≤ 1 := by linarith [hD.2]
    unfold effectiveMass
    constructor
    · exact div_nonneg (mul_nonneg (hw i hi) hDa) (by linarith)
    · rw [div_le_div_iff₀ (by linarith) hμ]
      nlinarith [hw i hi, mul_le_mul_of_nonneg_left hDa1 (hw i hi)]
  have hω0 : ∀ i ∈ s, 0 ≤ ωw i := fun i hi => mul_nonneg himp0 (hem i hi).1
  have hωsum : (∑ i ∈ s, ωw i) ≤ Wω := by
    calc (∑ i ∈ s, ωw i) ≤ ∑ i ∈ s, (c/t)*(w i/μ) :=
          Finset.sum_le_sum fun i hi => mul_le_mul himp (hem i hi).2 (hem i hi).1 (by positivity)
      _ = (c/t)*((∑ i ∈ s, w i)/μ) := by rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ Wω := by rw [hWω]; gcongr
  have hmom : ∀ j : ℕ, (∑ i ∈ s, ωw i * r i ^ j) =
      populationTap s w r D a (I D) j - (if j = 0 then a/D else 0) := by
    intro j
    simp only [populationTap, ωw, Finset.mul_sum]
    ring_nf
  have hGω : (I D/D)*finiteStieltjes s (effectiveMass w r D a) r z = finiteStieltjes s ωw r z := by
    simp only [finiteStieltjes, Finset.mul_sum, ωw]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hGω, lemmaBCore]
  refine hcoef s ωw r hω0 hr hωsum (fun j => tapAt fit j - if j = 0 then a/dhat else 0) fun N => ?_
  simp only [hmom]
  refine (lemmaB_tap_distance N fit (populationTap s w r D a (I D)) (E₀*u) (|a| * (E₀*u)/f^2) A b (a/D) (a/dhat)
    hb hb1 hA hfit hφ hia).trans ?_
  have hs : 0 < 1-b^2 := by nlinarith
  have hbl' : A*b^l/Real.sqrt (1-b^2) ≤ A/Real.sqrt (1-b^2)*u := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hbl (by positivity)
  rw [hCδ]
  have : |a| * (E₀*u)/f^2 = |a|/f^2*E₀*u := by ring
  rw [this]; nlinarith

/-- Half-width of the Stage 2 window: `C_τ (log n)^4 n^{-γ/2}` with `γ = log(f/b)/log(1/b)`, the pilot rate. -/
noncomputable def windowHalf (Cτ b f : ℝ) (n : ℕ) : ℝ :=
  Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b)/2)))

/-- The scalar conditions of the two-stage certificate hold for all large records. -/
theorem two_stage_numeric (κ E₀ Cδ Wω Cw Cτ g δ₁ r₀ LC Kc γ η : ℝ) (hWω : 0 < Wω)
    (hCτ : 0 < Cτ) (hg : 0 < g) (hδ₁ : 0 < δ₁) (hr₀ : 0 < r₀)
    (hγ : 0 < γ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      E₀*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ)) ≤ 1 ∧ Cδ*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ)) ≤ Wω/2 ∧
      Cw*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2))) ≤ 1 ∧
      2*(Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)))) ≤ 1 ∧ 2*(Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)))) ≤ g ∧
      2*(Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)))) ≤ δ₁ ∧ 2*(Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)))) ≤ r₀ ∧
      LC*(2*(Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)))))*Real.log n ≤ 1 ∧
      Kc*(Real.log n^(5:ℝ)*(n:ℝ)^(-((γ+η)/2))) ≤ Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)))/2 := by
  have hev (C k p ε : ℝ) (hp : 0 < p) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, C*(Real.log n^k*(n:ℝ)^(-p)) ≤ ε := by
    have h := (tendsto_logpow k p hp).const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hε)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog, hev E₀ κ (1/2) 1 (by norm_num) one_pos, hev Cδ κ (1/2) (Wω/2) (by norm_num) (by positivity),
    hev Cw 4 (γ/2) 1 (by positivity) one_pos, hev (2*Cτ) 4 (γ/2) (min 1 (min g (min δ₁ r₀))) (by positivity)
      (lt_min one_pos (lt_min hg (lt_min hδ₁ hr₀))),
    hev (LC*(2*Cτ)) 5 (γ/2) 1 (by positivity) one_pos, hev Kc 1 (η/2) (Cτ/2) (by positivity) (by positivity)]
    with n hL h1 h2 h3 h4 h5 h6
  have hL0 : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) (hc.trans zero_le_one)
    linarith
  have h54 : Real.log n^(5:ℝ) = Real.log n^(4:ℝ)*Real.log n := by
    rw [← Real.rpow_add_one hL0.ne']; norm_num
  rw [mul_assoc] at h4
  have h4a := h4.trans (min_le_left _ _)
  have h4b := (h4.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4c := ((h4.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4d := ((h4.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨h1, h2, h3, h4a, h4b, h4c, h4d, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h5
    rw [h54]; ring
  · have hsplit : (n:ℝ)^(-((γ+η)/2)) = (n:ℝ)^(-(γ/2))*(n:ℝ)^(-(η/2)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [Real.rpow_one] at h6
    have hp : 0 ≤ Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)) := by positivity
    calc Kc*(Real.log n^(5:ℝ)*(n:ℝ)^(-((γ+η)/2))) =
          (Kc*(Real.log n*(n:ℝ)^(-(η/2))))*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2))) := by
            rw [h54, hsplit]; ring
      _ ≤ (Cτ/2)*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2))) := mul_le_mul_of_nonneg_right h6 hp
      _ = _ := by ring

end Paper1Revision83

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision83

universe u

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision37
open Paper1Revision38 (cutQ)

set_option maxHeartbeats 4000000 in
/-- **Main Theorem 7.4(iii), the paper's two-stage estimator, deterministic part, uniform over the class.**
At a noise exponent `κ` with `0 ≤ κ ≤ 7/2` and `κ h ≤ 3` on the search interval there are Lemma B coefficients
(free of the population), a window constant `C_τ` and a rate constant `J` such that, for all large `n`, every fitted
tap vector within `E₀ (log n)^κ n^(-1/2)` of the true taps of any finite population of the class makes the two-stage
estimator succeed with error at most `J (log n)^5 n^(-h(D_θ)/2)`. The grid has `n` cells on a window of length at most
one, so its mesh is at most `1/n`. -/
theorem two_stage_rate_core {b : ℝ} (C : Paper1Revision35.SlitAnnulusCert b)
    (a t c θ μ f δ₁ ν M U E₀ κ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hE₀ : 0 < E₀)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 7/2)
    (hκh : ∀ z ∈ Icc f (windowCeiling a t c θ M), κ * Paper1Revision35.hSlit b z ≤ 3) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      2*windowHalf Cτ b f n ≤ 1 ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ),
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ∀ fit : EuclideanSpace ℝ (Fin (fitOrder b n)),
        ‖fit - (WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val) :
          EuclideanSpace ℝ (Fin (fitOrder b n)))‖ ≤
            E₀*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ)) →
        ∃ est, twoStageCut (coef n) hl fit a t c θ f (windowCeiling a t c θ M) (windowHalf Cτ b f n) n = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2)) := by
  have hbf : b < f := by linarith
  have hb1 : b < 1 := hbf.trans hf1
  have hf0 : 0 < f := hb.trans hbf
  have hU0 : 0 < U := hM.trans_le hU
  have hI1 : 0 < dealerImpact a t c 1 := dealerImpact_one_pos a t c f ha ht hc hf hf1.le
  set g := θ*dealerImpact a t c 1*M/2 with hg
  have hg0 : 0 < g := by positivity
  have hceq : windowCeiling a t c θ M = 1-g := rfl
  set ceil := windowCeiling a t c θ M with hceil_def
  have hceil1 : ceil < 1 := by linarith
  by_cases hfz : f ≤ ceil
  swap
  · refine ⟨fun _ _ => ⟨0, fun _ => 0⟩, 1, one_pos, 1, one_pos, ?_⟩
    have hγ : 0 < Real.log (f/b)/Real.log (1/b) := extrapolation_power_pos b f hb hbf hf1
    have hlim := (tendsto_logpow 4 (Real.log (f/b)/Real.log (1/b)/2) (by positivity)).eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_gt_atTop 1, hlim] with n hn hn2
    refine ⟨by unfold windowHalf; linarith, (fit_order_bounds b n hb hb1 hn).1, ?_⟩
    intro ι s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope fit _
    exfalso; apply hfz
    have hφ := finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb.le hμ hf hfμ hD hUw hw hr
    have h := (population_transform_facts s w r (fit_order_bounds b n hb hb1 hn).1 fit a t c θ b μ f D R δ₁ ν M U
      (1+(c/t)*(U/μ)) _ ha ht hc hθ hb.le hb1 hf hfμ hμ hD hR hleft hM (by positivity) hMw hUw hw hr hPre hPost
      hSlope hφ le_rfl).2.2.2.2.2.2.2
    linarith [hR.1]
  -- constants
  set q := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2 with hq_def
  have hq : 0 ≤ q := by positivity
  set Wω := (c/t)*(U/μ) with hWω
  have hWω0 : 0 < Wω := by positivity
  obtain ⟨KB, hKB, hLB⟩ := stieltjes_estimate_from_taps_univ.{u} C hb.le hb1 hbf hceil1
  obtain ⟨hmin, hmax, r₀, Lip, hmin0, hmax1, hr₀, hLip0, hhb, hhLip⟩ :=
    hSlit_bounds_and_lipschitz C hbf hceil1 hfz
  set A := 1+(c/t)*(U/μ) with hA_def
  have hA : 0 ≤ A := by positivity
  have hb2 : 0 < 1 - b^2 := by nlinarith
  have h1b : 0 < 1-b := by linarith
  have hfb : 0 < f-b := by linarith
  set Cδ := (1+|a|/f^2)*E₀ + A/Real.sqrt (1-b^2) with hCδ
  have hCδ0 : 0 < Cδ := by positivity
  choose Nf cf hcf using hLB
  let δn : ℕ → ℝ := fun n => Cδ * (Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))
  let coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ) := fun n z => by
    classical
    exact if h : z ∈ Icc f ceil ∧ 0 < δn n ∧ δn n ≤ Wω/2 then
      ⟨Nf z h.1 Wω (δn n) h.2.1 h.2.2, cf z h.1 Wω (δn n) h.2.1 h.2.2⟩ else ⟨0, fun _ => 0⟩
  have hcoef_bound : ∀ n : ℕ, 0 < δn n → δn n ≤ Wω/2 → ∀ z ∈ Icc f ceil,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) →
      (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ Wω →
      ∀ khat : ℕ → ℝ, (∀ N : ℕ, Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2)
        ≤ δn n) →
      |∑ j : Fin (coef n z).1, (coef n z).2 j * khat j - finiteStieltjes s w r z| ≤
        KB * Wω^(1-Paper1Revision35.hSlit b z) * (δn n)^(Paper1Revision35.hSlit b z) *
          (Real.log (Wω/δn n))^2 := by
    intro n hδ hδW z hz ι s w r hw hr hW khat hk
    have hcond : z ∈ Icc f ceil ∧ 0 < δn n ∧ δn n ≤ Wω/2 := ⟨hz, hδ, hδW⟩
    have heq : coef n z = ⟨Nf z hz Wω (δn n) hδ hδW, cf z hz Wω (δn n) hδ hδW⟩ := by
      show (if h : z ∈ Icc f ceil ∧ 0 < δn n ∧ δn n ≤ Wω/2 then
        (⟨Nf z h.1 Wω (δn n) h.2.1 h.2.2, cf z h.1 Wω (δn n) h.2.1 h.2.2⟩ : Σ N : ℕ, (Fin N → ℝ))
        else ⟨0, fun _ => 0⟩) = _
      split_ifs
      rfl
    have key : ∀ p : Σ N : ℕ, (Fin N → ℝ),
        p = ⟨Nf z hz Wω (δn n) hδ hδW, cf z hz Wω (δn n) hδ hδW⟩ →
        |∑ j : Fin p.1, p.2 j * khat j - finiteStieltjes s w r z| ≤
          KB * Wω^(1-Paper1Revision35.hSlit b z) * (δn n)^(Paper1Revision35.hSlit b z) *
            (Real.log (Wω/δn n))^2 := by
      rintro p rfl
      exact hcf z hz Wω (δn n) hδ hδW s w r hw hr hW khat (hk _)
    exact key _ heq
  obtain ⟨Dl, hDl, hdepth⟩ := eventual_log_depth_bounds b b (1/2) hb hb1 hb hb1 (by norm_num) (by norm_num)
  let γ := Real.log (f/b)/Real.log (1/b)
  have hγ : 0 < γ := extrapolation_power_pos b f hb hbf hf1
  have hlogb : 0 < Real.log (1/b) := Real.log_pos ((one_lt_div hb).2 hb1)
  let η := Real.log ((f+δ₁)/f)/Real.log (1/b)
  have hη : 0 < η := div_pos (Real.log_pos ((one_lt_div hf0).2 (by linarith))) hlogb
  let m := c*t/2
  have hm : 0 < m := by positivity
  let H := U/μ
  have hH : 0 < H := by positivity
  let Kθ := θ*(c/t)
  have hKθ : 0 < Kθ := by positivity
  let Bω := A/(f-b) + |a|/f^2
  have hBω : 0 ≤ Bω := by positivity
  let Hq := (c/t)*H*q
  have hHq : 0 ≤ Hq := by positivity
  let Cσ := (2 + |a|/f^2 + Bω + 2*(|a|/f^2/f))/m + Hq/m^2
  have hCσ : 0 ≤ Cσ := by positivity
  let Bw0 := A/(f-b) + |a|/f
  have hBw0 : 0 ≤ Bw0 := by positivity
  let C1 := (2 + |a|/f^2 + Bw0 + |a|/f^2/f)/m + Hq/m^2
  have hC1 : 0 ≤ C1 := by positivity
  let Cℓ := |Real.log Wω| + |Real.log Cδ| + 1
  have hCℓ : 0 < Cℓ := by positivity
  let CG := Real.exp 1 * KB * Wω * max 1 (Cδ/Wω) * Cℓ^2
  have hCG : 0 ≤ CG := by positivity
  let Cx := Real.sqrt Dl * E₀ + A/(1-b)
  have hCx : 0 ≤ Cx := by positivity
  let LG := (c/t)*(U/μ)/μ^2
  have hLG : 0 ≤ LG := by positivity
  let c2 := Cσ*(E₀+(CG+LG))
  have hc2 : 0 ≤ c2 := by positivity
  let c1 := C1*(E₀+Cx)
  have hc1 : 0 ≤ c1 := by positivity
  have hbf1 : 0 < 1-b/f := sub_pos.mpr ((div_lt_one hf0).2 hbf)
  let Cw := Real.sqrt Dl*f⁻¹*E₀ + A/f/(1-b/f)
  have hCw : 0 ≤ Cw := by positivity
  let Bp := A/(f-b)+1+a/f^2
  have hBp : 0 ≤ Bp := by positivity
  let Kr := (2+|a|/f^2+Bp+|a|/f^2/f)/m+((c/t)*H)*q/m^2
  have hKr : 0 ≤ Kr := by positivity
  let Cτ := 4*(Kθ*(Kr*Cw))/ν+1
  have hCτ : 0 < Cτ := by positivity
  let Qm := (c/t)/(1-ceil)
  let Ql := q/(1-ceil)+(c/t)/(1-ceil)^2
  have h1c : 0 < 1-ceil := by linarith
  have hQm : 0 ≤ Qm := by positivity
  have hQl : 0 ≤ Ql := by positivity
  let J := θ*(c1*Qm+H*(Ql*(2*(Kθ*c2)/ν)))+1
  have hJ : 0 < J := by positivity
  refine ⟨coef, Cτ, hCτ, J, hJ, ?_⟩
  filter_upwards [hdepth, eventually_gt_atTop 1,
    two_stage_numeric κ E₀ Cδ Wω Cw Cτ g δ₁ r₀ (Lip*Cℓ) (2*(Kθ*c2)/ν) γ η hWω0 hCτ hg0 hδ₁ hr₀ hγ hη]
    with n hd hn1 hnum
  dsimp only at hd
  obtain ⟨hL, hl, hld, _, hdD, _, _, hbl, _⟩ := hd
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hnum
  set τ := windowHalf Cτ b f n with hτ_def
  have hτeq : τ = Cτ*(Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2))) := rfl
  rw [← hτeq] at n4 n5 n6 n7 n8 n9
  refine ⟨n4, hl, ?_⟩
  intro ι s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope fit hfit
  have hn0 : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn1)
  have hn1' : (1:ℝ) < n := by exact_mod_cast hn1
  have hL0 : 0 < Real.log n := by linarith
  set u := Real.log n^κ*(n:ℝ)^(-(1/2):ℝ) with hu_def
  have hu : 0 < u := by positivity
  set e := E₀*u with he_def
  have he0 : 0 ≤ e := by positivity
  have hφ : ∀ j, |populationTap s w r D a (dealerImpact a t c D) j| ≤ A*b^j :=
    finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb.le hμ hf hfμ hD hUw hw hr
  obtain ⟨fI, fmono, fpilot, fstage, fone, fH, fLip, fR⟩ := population_transform_facts s w r hl fit a t c θ b μ f D R
    δ₁ ν M U A e ha ht hc hθ hb.le hb1 hf hfμ hμ hD hR hleft hM hA hMw hUw hw hr hPre hPost hSlope hφ hfit
  have hRceil : R+g ≤ ceil := by rw [hceq, hg]; linarith
  have hRmem : R ∈ Icc f ceil := ⟨hR.1, by linarith⟩
  have hlD : ((fitOrder b n : ℕ):ℝ) ≤ Dl*Real.log n :=
    (by exact_mod_cast hld : ((fitOrder b n : ℕ):ℝ) ≤ _).trans hdD
  have hsl : Real.sqrt (fitOrder b n) ≤ Real.sqrt Dl*Real.log n^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hDl.le]; exact Real.sqrt_le_sqrt hlD
  -- exponent facts at the root
  have hhR := hhb R hRmem
  have hhRI : Paper1Revision35.hSlit b R ∈ Icc (0:ℝ) 1 := ⟨hmin0.le.trans hhR.1, hhR.2.trans hmax1.le⟩
  have hhγ : γ+η ≤ Paper1Revision35.hSlit b R := by
    have hbR : b < R := hbf.trans_le hR.1
    have h1 := (Paper1Revision36.hSlit_gt_gamma hb hb1 (z := R) ⟨hbR, by linarith [hRmem.2]⟩).le
    refine le_trans ?_ h1
    have h2 : γ+η = Real.log ((f+δ₁)/b)/Real.log (1/b) := by
      simp only [γ, η]
      rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
      congr 2; field_simp
    rw [h2]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlogb.le
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  set v := Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2) with hv_def
  have hv0 : 0 ≤ v := by positivity
  have hvmax : v ≤ Real.log n^(5:ℝ)*(n:ℝ)^(-((γ+η)/2)) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1'.le ?_) (by positivity)
    linarith
  obtain ⟨r1, r2, r3, r4, _⟩ := rate_comparisons_sharp n κ (Paper1Revision35.hSlit b R) hL hhRI
    hκ0 (by linarith) (hκh R hRmem)
  have hbl_u : b^(fitOrder b n) ≤ u := hbl.trans r1
  -- Stage 1
  set τ₀ := Real.log n^(4:ℝ)*(n:ℝ)^(-(γ/2)) with hτ₀
  have hτ₀0 : 0 < τ₀ := by positivity
  have hτ0 : 0 < τ := by rw [hτeq]; positivity
  have hp := (fit_order_bounds b n hb hb1 hn1).2
  let tail := A/f*(b/f)^(fitOrder b n)/(1-b/f)
  have htail0 : 0 ≤ tail := by positivity
  have hw1 : Real.sqrt (fitOrder b n)*(f^(fitOrder b n))⁻¹*e+tail ≤ Cw*τ₀ := by
    have e1 : (n:ℝ)^(-γ/2) = (n:ℝ)^(-(γ/2)) := by congr 1; ring
    have e2 : Real.log n^(4:ℕ) = Real.log n^(4:ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have hfit72 : e ≤ E₀*(Real.log n)^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by
      rw [he_def, hu_def, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hE₀.le
      exact Real.rpow_le_rpow_of_exponent_le hL hκ1
    have h1 := fitted_transform_log_four_rate n b f (Real.sqrt Dl) E₀ e (fitOrder b n) hn1' hb hbf hf1
      (Real.sqrt_nonneg _) he0 hp.1 hp.2 hsl hfit72
    change _ ≤ (Real.sqrt Dl*f⁻¹*E₀)*(Real.log n)^4*(n:ℝ)^(-γ/2) at h1
    rw [e1, e2] at h1
    have h1' : Real.sqrt (fitOrder b n)*(f^(fitOrder b n))⁻¹*e ≤ Real.sqrt Dl*f⁻¹*E₀*τ₀ := by
      refine h1.trans (le_of_eq ?_)
      rw [hτ₀]; ring
    have h2 := (logarithmic_horizon_extrapolation n b f (fitOrder b n) hn1'.le hb hbf hf1 hp.1 hp.2).1
    change (b/f)^(fitOrder b n) ≤ (n:ℝ)^(-γ/2) at h2
    rw [e1] at h2
    have h3 : tail ≤ A/f/(1-b/f)*τ₀ := by
      calc tail = A/f/(1-b/f)*(b/f)^(fitOrder b n) := by simp only [tail]; ring
        _ ≤ A/f/(1-b/f)*τ₀ := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hL (by norm_num))
    calc _ ≤ Real.sqrt Dl*f⁻¹*E₀*τ₀+A/f/(1-b/f)*τ₀ := add_le_add h1' h3
      _ = Cw*τ₀ := by simp only [Cw]; ring
  set EP := reconstructionRadius (fitOrder b n) a f e tail m q Bp ((c/t)*H) with hEP_def
  obtain ⟨hEP0, hEPle, _⟩ := reconstruction_radius_of_transform (fitOrder b n) a f e tail m q Bp ((c/t)*H) hl hf0
    hf1.le he0 htail0 hm hq hBp (by positivity)
  have hEPτ : EP ≤ Kr*(Cw*τ₀) := hEPle.trans (mul_le_mul_of_nonneg_left hw1 hKr)
  have h1 : 2*(Kθ*EP)/ν ≤ τ/2 := by
    have h2 : 2*(Kθ*EP)/ν ≤ 2*(Kθ*(Kr*(Cw*τ₀)))/ν :=
      div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hEPτ hKθ.le; linarith) hν.le
    refine h2.trans ?_
    have h3 : τ/2 = 2*(Kθ*(Kr*(Cw*τ₀)))/ν+τ₀/2 := by
      rw [hτeq]; simp only [Cτ]; field_simp; ring
    rw [h3]; linarith
  -- Stage 2
  set δ := Cδ*u with hδ_def
  have hδpos : 0 < δ := by positivity
  have hδn : δn n = δ := rfl
  set Λ := Real.log (Wω/δ) with hΛ_def
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδpos]; linarith)
  have hΛL : Λ ≤ Cℓ * Real.log n := rate_log_bound_sharp n Wω Cδ κ hWω0 hCδ0 hL hκ0
  have hLipΛ : (Lip*(2*τ))*Λ ≤ 1 := by
    calc (Lip*(2*τ))*Λ ≤ (Lip*(2*τ))*(Cℓ*Real.log n) := mul_le_mul_of_nonneg_left hΛL (by positivity)
      _ = Lip*Cℓ*(2*τ)*Real.log n := by ring
      _ ≤ 1 := n8
  set G := Real.exp 1 * KB * Wω * (δ/Wω)^(Paper1Revision35.hSlit b R) * Λ^2 with hG_def
  have hG0 : 0 ≤ G := by positivity
  have hGv : G ≤ CG*v := G_rate_bound_sharp n KB Wω Cδ Cℓ Λ κ _ hKB.le hWω0 hCδ0 hL hhRI hΛ0 hΛL hκ0
    (by linarith) (hκh R hRmem)
  have hnode : ∀ z ∈ Icc f ceil, |z-R| ≤ 2*τ →
      |lemmaBCore (coef n) fit a (fittedDealerRoot a f 1 (fit ⟨0,hl⟩)) z -
        (dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r z| ≤ G := by
    intro z hz hzR
    refine (plugin_error s w r D hl fit (coef n) a t c b μ f U A Wω Cδ E₀ u z _ ha ht hc hb.le hb1 hf hfμ hμ hf1
      hU0.le hA_def hWω hCδ hbl_u hD hUw hw hr hPre (hcoef_bound n hδpos n2 z hz) hfit).trans ?_
    have hlip := hhLip z hz R hRmem (hzR.trans n7)
    have hh : Paper1Revision35.hSlit b R - Lip*(2*τ) ≤ Paper1Revision35.hSlit b z := by
      have h3 := (abs_le.mp hlip).1
      have h4 := mul_le_mul_of_nonneg_left hzR hLip0
      linarith
    exact node_bound_near KB Wω δ Λ _ _ (Lip*(2*τ)) hKB.le hWω0 hδpos (by linarith [hδn ▸ n2]) rfl hh hLipΛ
  set G' := G+LG*(2*τ/n) with hG'_def
  have hG'0 : 0 ≤ G' := by positivity
  have hG'v : G' ≤ (CG+LG)*v := by
    have h3 : 2*τ/n ≤ v := by
      rw [div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) n4).trans r4
    rw [add_mul]; exact add_le_add hGv (mul_le_mul_of_nonneg_left h3 hLG)
  set E₂ := ((e+|a| *e/f^2)+(e*(Bω+G') + ((|a| *e/f^2/f + G')+|a| *e/f^2/f)))/m + ((c/t)*H)*(q*e)/m^2 with hE₂_def
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hE₂v : E₂ ≤ c2*v := by
    have h3 := sigma_linear e G' a f m Bω Hq he0 n1 hG'0 hf0 hm hBω hHq
    calc E₂ = ((e+|a| * e/f^2)+(e*(Bω+G') + ((|a| * e/f^2/f + G')+|a| * e/f^2/f)))/m + Hq*e/m^2 := by
          simp only [hE₂_def, Hq]; ring
      _ ≤ Cσ*(e+G') := h3
      _ ≤ Cσ*(E₀*v+(CG+LG)*v) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hG'v) hCσ
          exact mul_le_mul_of_nonneg_left r2 hE₀.le
      _ = c2*v := by simp only [c2]; ring
  have hEv : 2*(Kθ*E₂)/ν ≤ 2*(Kθ*c2)/ν*v := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hν.le
    have := mul_le_mul_of_nonneg_left hE₂v hKθ.le
    linarith
  have h2 : 2*(Kθ*E₂)/ν ≤ τ/2 :=
    hEv.trans ((mul_le_mul_of_nonneg_left hvmax (by positivity)).trans n9)
  -- the truncated part of `S(1)`
  set x := Real.sqrt (fitOrder b n)*e + A*b^(fitOrder b n)/(1-b) with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hxv : x ≤ Cx*v := by
    have h3 : Real.sqrt (fitOrder b n)*e ≤ Real.sqrt Dl*E₀*v := by
      calc Real.sqrt (fitOrder b n)*e ≤ (Real.sqrt Dl*Real.log n^(1/2:ℝ))*e := mul_le_mul_of_nonneg_right hsl he0
        _ = Real.sqrt Dl*E₀*(Real.log n^(κ+1/2)*(n:ℝ)^(-(1/2):ℝ)) := by
            rw [he_def, hu_def, Real.rpow_add hL0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left r3 (by positivity)
    have h4 : A*b^(fitOrder b n)/(1-b) ≤ A/(1-b)*v := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hbl.trans (r1.trans r2)) (by positivity)
    calc x ≤ Real.sqrt Dl*E₀*v+A/(1-b)*v := add_le_add h3 h4
      _ = Cx*v := by simp only [Cx]; ring
  set σ₁ := ((e+|a| *e/f^2)+(e*(Real.sqrt (fitOrder b n)*e + A*b^(fitOrder b n)/(1-b) + A/(f-b) + |a|/f) +
    1*((Real.sqrt (fitOrder b n)*e + A*b^(fitOrder b n)/(1-b)) + |a| *e/f^2/f)))/m + ((c/t)*H)*(q*e)/m^2 with hσ₁_def
  have hσ₁v : σ₁ ≤ c1*v := by
    have h3 := sigma1_linear e x a f m Bw0 Hq he0 n1 hx0 hf0 hm hBw0 hHq
    calc σ₁ = ((e+|a| * e/f^2)+(e*(x + Bw0) + 1*(x + |a| * e/f^2/f)))/m + Hq*e/m^2 := by
          simp only [hσ₁_def, hx_def, Bw0, Hq]; ring
      _ ≤ C1*(e+x) := h3
      _ ≤ C1*(E₀*v+Cx*v) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left r2 hE₀.le) hxv) hC1
      _ = c1*v := by simp only [c1]; ring
  -- the certificate
  obtain ⟨est, hest, herr⟩ := two_stage_certified hl fit (coef n) (finiteStieltjes s w r)
    (fun z => (dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r z) a t c θ f ceil τ R δ₁ ν Kθ EP G LG
    E₂ σ₁ H n (by omega) ha ht hc hθ hf hceil1 hτ0 n6 hleft (by linarith) hν hKθ.le hEP0 hE₂0 hLG hPost fmono fI
    (fpilot (hw1.trans n3)) hnode fLip (fun z hz g hg => fstage z hz g G' hg) fone fH h1 h2
  refine ⟨est, hest, herr.trans ?_⟩
  have h5 : σ₁*Qm ≤ c1*Qm*v := by
    calc σ₁*Qm ≤ (c1*v)*Qm := mul_le_mul_of_nonneg_right hσ₁v hQm
      _ = _ := by ring
  have h6 : H*(Ql*(2*(Kθ*E₂)/ν)) ≤ H*(Ql*(2*(Kθ*c2)/ν))*v := by
    calc H*(Ql*(2*(Kθ*E₂)/ν)) ≤ H*(Ql*(2*(Kθ*c2)/ν*v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEv hQl) hH.le
      _ = _ := by ring
  calc θ*(σ₁*Qm+H*(Ql*(2*(Kθ*E₂)/ν))) ≤ θ*(c1*Qm*v+H*(Ql*(2*(Kθ*c2)/ν))*v) :=
        mul_le_mul_of_nonneg_left (add_le_add h5 h6) hθ.le
    _ = θ*(c1*Qm+H*(Ql*(2*(Kθ*c2)/ν)))*v := by ring
    _ ≤ J*v := mul_le_mul_of_nonneg_right (by simp only [J]; linarith) hv0

end Paper1Revision83

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Paper1Revision83

universe u

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision37
open Paper1Revision46 (slitHarmonicMeasure slitHarmonicMeasure_eq_hSlit)

/-- The two-stage estimator from a pricing-error record: least-squares taps, then both stages. -/
noncomputable def twoStageCutFromErrors (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) (n l : ℕ) (hl : 0 < l)
    (y : EuclideanSpace ℝ (Fin n)) (a t c θ floor ceil τ : ℝ) (K : ℕ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else if (Paper1Revision40b.olsGram n l y).PosDef then
    twoStageCut coef hl (Paper1Revision40b.olsFit n l y) a t c θ floor ceil τ K else none

/-- The two-stage estimator from a price record: Yule–Walker taps from the inverted return covariances. -/
noncomputable def twoStageCutFromReturns (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) (n depth l : ℕ) (hl : 0 < l)
    (y : EuclideanSpace ℝ (Fin n)) (a t c θ floor ceil τ : ℝ) (K : ℕ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else if (lagGram l (fun h => recordCovariance n h (depth-h) y)).PosDef then
    twoStageCut coef hl (recordYuleWalker n depth l y) a t c θ floor ceil τ K else none

/-- **The full cut.** At `θ = 0` the post-cut root is one and the budget of Theorem 7.3(i) is the carry share `a`. -/
theorem full_cut_target {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a t c b μ M R : ℝ) (hb1 : b+μ ≤ 1) (hμ : 0 < μ)
    (hM : 0 < M) (hMw : M ≤ ∑ i ∈ s, w i) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPost : R-1+0*dealerImpact a t c R*finiteStieltjes s w r R=0) :
    R = 1 ∧ priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R) = a := by
  have hR : R = 1 := by linarith
  subst hR
  have hS : 0 < finiteStieltjes s w r 1 :=
    hM.trans_le (hMw.trans (finite_stieltjes_mass_bounds s w r b μ 1 hμ hb1 le_rfl hw hr).1)
  refine ⟨rfl, ?_⟩
  unfold priceCutBudget
  rw [div_self hS.ne']; ring

theorem windowCeiling_lt_one (a t c θ f M : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hf : a+t < f)
    (hf1 : f < 1) (hM : 0 < M) : windowCeiling a t c θ M < 1 := by
  have := dealerImpact_one_pos a t c f ha ht hc hf hf1.le
  have : 0 < θ*dealerImpact a t c 1*M/2 := by positivity
  unfold windowCeiling; linarith

/-- **Main Theorem 7.4(iii), pricing-error record, with the estimator constructed in the paper.** `θ ≥ 0`: the full cut
is included. The window has half-width `C_τ (log n)^4 n^(-γ/2)` around the pilot root and the grid has mesh at most
`1/n`. -/
theorem error_record_two_stage_rate (a t c θ b μ f δ₁ ν M U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, 2*windowHalf Cτ b f n/n ≤ 1/n ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ ∃ est, twoStageCutFromErrors (coef n) n (fitOrder b n) hl y a t c θ f (windowCeiling a t c θ M)
          (windowHalf Cτ b f n) n = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 : b < 1 := hbf.trans hf1
  have hU0 : 0 < U := hM.trans_le hU
  rcases hθ.eq_or_lt with rfl | hθ
  · refine ⟨fun _ _ => ⟨0, fun _ => 0⟩, 1, one_pos, 1, one_pos, ?_⟩
    have hγ : 0 < Real.log (f/b)/Real.log (1/b) := extrapolation_power_pos b f hb hbf hf1
    have hlim := (tendsto_logpow 4 (Real.log (f/b)/Real.log (1/b)/2) (by positivity)).eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_gt_atTop 1, hlim] with n hn hn2
    refine ⟨div_le_div_of_nonneg_right (by unfold windowHalf; linarith) (Nat.cast_nonneg n),
      (fit_order_bounds b n hb hb1 hn).1, ?_⟩
    intro ι s w r D R σ ψ _ _ _ _ hMw _ hw hr _ hPost _ _ _ _
    have ht0 := (full_cut_target s w r a t c b μ M R (by linarith) hμ hM hMw hw hr hPost).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hempty : {y : EuclideanSpace ℝ (Fin n) | ¬ ∃ est, twoStageCutFromErrors (fun _ => ⟨0, fun _ => 0⟩) n
        (fitOrder b n) (fit_order_bounds b n hb hb1 hn).1 y a t c 0 f (windowCeiling a t c 0 M)
          (windowHalf 1 b f n) n = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            1*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      refine hy ⟨a, by simp [twoStageCutFromErrors], ?_⟩
      rw [ht0, sub_self, abs_zero]; positivity
    rw [hempty]; simpa using hβ.le
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  have hceil := windowCeiling_lt_one a t c θ f M ha ht hc hθ hf hf1 hM
  have hκh : ∀ z ∈ Icc f (windowCeiling a t c θ M), (1/2:ℝ) * Paper1Revision35.hSlit b z ≤ 3 := fun z hz => by
    have := (hSlit_mem_Ioo_of_cert C hbf hceil z hz).2
    linarith
  obtain ⟨Ce, hCe, hev⟩ := Paper1Revision40.equilibrium_tap_error_rate a t c b μ f U m β
    ha ht hc hb hf1 hf hfμ hμ hU0.le hm hβ hβ1
  obtain ⟨Dl, hDl, hdepth⟩ := eventual_log_depth_bounds b b (1/2) hb hb1 hb hb1 (by norm_num) (by norm_num)
  obtain ⟨coef, Cτ, hCτ, J, hJ, hcore⟩ := two_stage_rate_core.{u} C a t c θ μ f δ₁ ν M U
    (Ce*Real.sqrt Dl) (1/2) ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU (by positivity)
    (by norm_num) (by norm_num) hκh
  refine ⟨coef, Cτ, hCτ, J, hJ, ?_⟩
  filter_upwards [hev, hcore, hdepth] with n hn hc' hd
  obtain ⟨hwin, hl, hc'⟩ := hc'
  dsimp only at hd
  obtain ⟨_, _, hld, _, hdD, _⟩ := hd
  refine ⟨div_le_div_of_nonneg_right hwin (Nat.cast_nonneg n), hl, ?_⟩
  intro ι s w r D R σ ψ hσ hD hR hleft hMw hUw hw hr hPre hPost hSlope h0 hrec hbudget
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 (Paper1Revision50.postcut_root_mem_Ioo s w r a t c θ b μ f δ₁ R ha ht hc hθ
    hf hfμ hμ hδ₁ hR hleft (hM.trans_le hMw) hw hr hPost)]
  have hn' := hn.2.2 s w r D σ ψ hσ hD hUw hw hr h0 hrec hbudget
  dsimp only at hn'
  refine (measureReal_mono ?_).trans hn'
  intro y hy hgood
  apply hy
  obtain ⟨hpos, hfit⟩ := hgood
  have hsl : Real.sqrt (fitOrder b n) ≤ Real.sqrt Dl * Real.log n^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hDl.le]
    exact Real.sqrt_le_sqrt ((by exact_mod_cast hld : ((fitOrder b n : ℕ):ℝ) ≤ _).trans hdD)
  have hfit' : ‖Paper1Revision40b.olsFit n (fitOrder b n) y - (WithLp.toLp 2 (fun j =>
      populationTap s w r D a (dealerImpact a t c D) j.val) :
        EuclideanSpace ℝ (Fin (fitOrder b n)))‖ ≤
      Ce*Real.sqrt Dl*(Real.log n^(1/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)) := by
    refine hfit.trans ?_
    have hp : 0 ≤ (n:ℝ)^(-(1/2):ℝ) := by positivity
    calc Ce*Real.sqrt (fitOrder b n)*(n:ℝ)^(-(1/2):ℝ)
        ≤ Ce*(Real.sqrt Dl * Real.log n^(1/2:ℝ))*(n:ℝ)^(-(1/2):ℝ) := by gcongr
      _ = _ := by ring
  obtain ⟨est, hest, herr⟩ := hc' s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope _ hfit'
  refine ⟨est, ?_, herr⟩
  unfold twoStageCutFromErrors
  simp only [hθ.ne', ↓reduceIte, hpos]
  exact hest

/-- **Main Theorem 7.4(iii), price record, with the estimator constructed in the paper.** The innovation variance is the
equilibrium value `(κ(D)/D)² ξ`; its band is derived (`population_innovation_variance_band`). -/
theorem price_record_two_stage_rate (a t c θ b μ f δ₁ ν M U m ξ σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hξ : 0 < ξ) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, 2*windowHalf Cτ b f n/n ≤ 1/n ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ) (ψ : ℕ → ℝ),
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n
          (observedReturnCovariance (innovationCovariance ψ ((dealerImpact a t c D/D)^2*ξ)) σF))).real
        {y | ¬ ∃ est, twoStageCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n) hl y a t c θ f
          (windowCeiling a t c θ M) (windowHalf Cτ b f n) n = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 : b < 1 := hbf.trans hf1
  have hU0 : 0 < U := hM.trans_le hU
  rcases hθ.eq_or_lt with rfl | hθ
  · refine ⟨(b+1)/2, ⟨by linarith, by linarith⟩, fun _ _ => ⟨0, fun _ => 0⟩, 1, one_pos, 1, one_pos, ?_⟩
    have hγ : 0 < Real.log (f/b)/Real.log (1/b) := extrapolation_power_pos b f hb hbf hf1
    have hlim := (tendsto_logpow 4 (Real.log (f/b)/Real.log (1/b)/2) (by positivity)).eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_gt_atTop 1, hlim] with n hn hn2
    refine ⟨div_le_div_of_nonneg_right (by unfold windowHalf; linarith) (Nat.cast_nonneg n),
      (fit_order_bounds b n hb hb1 hn).1, ?_⟩
    intro ι s w r D R ψ _ _ _ hMw _ hw hr _ hPost _ _ _ _
    have ht0 := (full_cut_target s w r a t c b μ M R (by linarith) hμ hM hMw hw hr hPost).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hempty : {y : EuclideanSpace ℝ (Fin n) | ¬ ∃ est, twoStageCutFromReturns (fun _ => ⟨0, fun _ => 0⟩) n
        (inversionDepth b ((b+1)/2) n) (fitOrder b n) (fit_order_bounds b n hb hb1 hn).1 y a t c 0 f
          (windowCeiling a t c 0 M) (windowHalf 1 b f n) n = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            1*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      refine hy ⟨a, by simp [twoStageCutFromReturns], ?_⟩
      rw [ht0, sub_self, abs_zero]; positivity
    rw [hempty]; simpa using hβ.le
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  have hceil := windowCeiling_lt_one a t c θ f M ha ht hc hθ hf hf1 hM
  obtain ⟨ε, hε, hε1, hκh⟩ := exists_sharp_exponent C hbf hceil
  obtain ⟨ρ, hρ, Jt, hJt, hev⟩ := uniform_price_record_tap_event_sharp a t c b μ f U m ((c/2)^2*ξ) ((c/t)^2*ξ) σF
    β ε ha ht hc hb hf1 hf hfμ hμ hU0.le hm (by positivity)
    (Paper1Revision79.equilibrium_band_ordered a t c f ξ ha ht hc hf1 hf hξ) hσF hβ hβ1 hε hε1
  obtain ⟨coef, Cτ, hCτ, J, hJ, hcore⟩ := two_stage_rate_core.{u} C a t c θ μ f δ₁ ν M U Jt (3+ε)
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hJt (by linarith) (by linarith) hκh
  refine ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, ?_⟩
  filter_upwards [hev, hcore] with n hn hc'
  obtain ⟨hwin, hl, hc'⟩ := hc'
  refine ⟨div_le_div_of_nonneg_right hwin (Nat.cast_nonneg n), hl, ?_⟩
  intro ι s w r D R ψ hD hR hleft hMw hUw hw hr hPre hPost hSlope h0 hrec hbudget
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 (Paper1Revision50.postcut_root_mem_Ioo s w r a t c θ b μ f δ₁ R ha ht hc hθ
    hf hfμ hμ hδ₁ hR hleft (hM.trans_le hMw) hw hr hPost)]
  have hn' := hn s w r D _ ψ (population_innovation_variance_band a t c f D ξ ha ht hc hf hD hξ) hD hUw hw hr h0 hrec
    hbudget
  dsimp only at hn'
  refine (measureReal_mono ?_).trans hn'
  intro y hy hgood
  apply hy
  obtain ⟨hpos, hfit⟩ := hgood
  obtain ⟨est, hest, herr⟩ := hc' s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope
    (recordYuleWalker n (inversionDepth b ρ n) (fitOrder b n) y) (by rw [← mul_assoc]; exact hfit)
  refine ⟨est, ?_, herr⟩
  unfold twoStageCutFromReturns
  simp only [hθ.ne', ↓reduceIte, hpos]
  exact hest

end Paper1Revision83
