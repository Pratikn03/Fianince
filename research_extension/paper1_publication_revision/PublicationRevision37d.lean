import PublicationRevision37c

/-!
# Paper 1, Revision 37d: the adaptive estimator of Main Theorem 7.4(iii) and its deterministic certificate

This file defines the Stage 2 estimator from fitted price-record taps (`adaptivePriceCut`,
`adaptivePriceCutFromReturns`).

* The pre-cut root is `D̂ = 1 + a - φ̂₀`, clipped to `[floor, 1]` as in Revision 32. The effective taps
  are `k̂_j = φ̂_j - [j=0] a/D̂`. The paper's division by `κ*` cancels in the reconstruction below.
* At each node `z` of a uniform grid on `[floor, zhi]`, the effective Stieltjes transform is
  estimated by the Lemma B plug-in `Σ_j c_j(z) k̂_j`. `S_M(z)` is then reconstructed by Revision 32's
  rational map, which is affine in that plug-in.
* The post-cut root is the largest grid node at which the estimated cut residual is nonpositive
  (`gridRoot`).
* `S_M(1)` uses the truncated autoregressive transform.
* The output is `1 - (1 - a/root) Ŝ(1)/Ŝ(root)`, Revision 32's `priceCutBudget`, with the same
  positivity guards and fallback (`none`).

`adaptive_price_cut_certified` bounds the error for one finite population and one tap vector within
`e` of the true taps, given the Lemma B plug-in errors at the nodes.
-/

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
open Set

namespace Paper1Revision37

/-- The `k`-th node of the uniform grid with `K` cells on `[lo, hi]`. -/
noncomputable def gridNode (lo hi : ℝ) (K k : ℕ) : ℝ := lo + k*((hi - lo)/K)

/-- Grid root rule: the largest grid node at which the estimated residual is nonpositive. -/
noncomputable def gridRoot (F : ℝ → ℝ) (lo hi : ℝ) (K : ℕ) : Option ℝ := by
  classical
  exact if h : ((Finset.range (K+1)).filter (fun k => F (gridNode lo hi K k) ≤ 0)).Nonempty then
    some (gridNode lo hi K (((Finset.range (K+1)).filter
      (fun k => F (gridNode lo hi K k) ≤ 0)).max' h)) else none

theorem gridNode_mono {lo hi : ℝ} {K : ℕ} (hlh : lo ≤ hi) {k k' : ℕ} (h : k ≤ k') :
    gridNode lo hi K k ≤ gridNode lo hi K k' := by
  unfold gridNode
  have : 0 ≤ (hi - lo)/K := div_nonneg (by linarith) (Nat.cast_nonneg K)
  have hk : (k:ℝ) ≤ k' := by exact_mod_cast h
  nlinarith

/-- **Grid root rule.** If the true residual `F` has slope `m` from just below its root `R` up to
`hi`, the estimate is within `e` at the grid nodes just below `R - 2e/m`, and the estimate errs by
less than `m (g - R)` at every node `g > R + 2e/m`, then the grid root exists and is within
`2e/m + Δg` of `R`, where `Δg` bounds the mesh. -/
theorem gridRoot_error (F Fhat : ℝ → ℝ) (lo hi R m e Δg : ℝ) (K : ℕ) (hK : 0 < K)
    (hlh : lo < hi) (hmesh : (hi - lo)/K ≤ Δg) (hm : 0 < m) (he : 0 ≤ e)
    (hlow : lo ≤ R - 2*e/m - Δg) (hRhi : R ≤ hi) (hR0 : F R = 0)
    (hslope : ∀ x ∈ Icc (R - 2*e/m - Δg) hi, ∀ y ∈ Icc (R - 2*e/m - Δg) hi, x ≤ y →
      m*(y - x) ≤ F y - F x)
    (hnear : ∀ k ≤ K, gridNode lo hi K k ∈ Icc (R - 2*e/m - Δg) (R - 2*e/m) →
      |Fhat (gridNode lo hi K k) - F (gridNode lo hi K k)| ≤ e)
    (hfar : ∀ k ≤ K, R + 2*e/m < gridNode lo hi K k →
      |Fhat (gridNode lo hi K k) - F (gridNode lo hi K k)| < m*(gridNode lo hi K k - R)) :
    ∃ ρ, gridRoot Fhat lo hi K = some ρ ∧ |ρ - R| ≤ 2*e/m + Δg ∧
      ∃ k ≤ K, ρ = gridNode lo hi K k := by
  classical
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  set μ := (hi - lo)/K with hμ
  have hμ0 : 0 < μ := div_pos (by linarith) hKpos
  have h2e : 0 ≤ 2*e/m := by positivity
  have hΔ : 0 ≤ Δg := hμ0.le.trans hmesh
  have hnode (k : ℕ) : gridNode lo hi K k = lo + k*μ := rfl
  -- the node just below R - 2e/m
  set x := (R - 2*e/m - lo)/μ with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hμ0.le
  set k₀ := ⌊x⌋₊ with hk₀
  have hk₀x : (k₀:ℝ) ≤ x := Nat.floor_le hx0
  have hxk₀ : x < k₀ + 1 := Nat.lt_floor_add_one x
  have hxK : x ≤ K := by
    rw [hx, div_le_iff₀ hμ0, hμ, mul_div_cancel₀ _ hKpos.ne']; linarith
  have hk₀K : k₀ ≤ K := by exact_mod_cast hk₀x.trans hxK
  have hg₀up : gridNode lo hi K k₀ ≤ R - 2*e/m := by
    rw [hnode]
    have := mul_le_mul_of_nonneg_right hk₀x hμ0.le
    rw [hx, div_mul_cancel₀ _ hμ0.ne'] at this
    linarith
  have hg₀lo : R - 2*e/m - Δg ≤ gridNode lo hi K k₀ := by
    rw [hnode]
    have := mul_lt_mul_of_pos_right hxk₀ hμ0
    rw [hx, div_mul_cancel₀ _ hμ0.ne', add_mul, one_mul] at this
    linarith
  have hRmem : R ∈ Icc (R - 2*e/m - Δg) hi := ⟨by linarith, hRhi⟩
  have hg₀mem : gridNode lo hi K k₀ ∈ Icc (R - 2*e/m - Δg) hi := ⟨hg₀lo, by linarith⟩
  have hFg₀ : F (gridNode lo hi K k₀) ≤ -(2*e) := by
    have := hslope _ hg₀mem R hRmem (by linarith)
    have h2 : m*(R - gridNode lo hi K k₀) ≥ m*(2*e/m) := by
      apply mul_le_mul_of_nonneg_left _ hm.le; linarith
    rw [show m*(2*e/m) = 2*e by field_simp] at h2
    linarith
  have hFhat₀ : Fhat (gridNode lo hi K k₀) ≤ 0 := by
    have := hnear k₀ hk₀K ⟨hg₀lo, hg₀up⟩
    have := (abs_le.mp this).2
    linarith
  set S := (Finset.range (K+1)).filter (fun k => Fhat (gridNode lo hi K k) ≤ 0) with hS
  have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hFhat₀⟩
  have hne : S.Nonempty := ⟨k₀, hk₀S⟩
  refine ⟨gridNode lo hi K (S.max' hne), by simp only [gridRoot, ← hS, hne, dite_true], ?_⟩
  have hmaxS := S.max'_mem hne
  have hmaxK : S.max' hne ≤ K := by
    have := (Finset.mem_filter.mp hmaxS).1; rw [Finset.mem_range] at this; omega
  have hge : gridNode lo hi K k₀ ≤ gridNode lo hi K (S.max' hne) :=
    gridNode_mono hlh.le (S.le_max' k₀ hk₀S)
  have hle : gridNode lo hi K (S.max' hne) ≤ R + 2*e/m := by
    by_contra hgt
    push Not at hgt
    have hfar' := hfar _ hmaxK hgt
    have hmem : gridNode lo hi K (S.max' hne) ∈ Icc (R - 2*e/m - Δg) hi := by
      refine ⟨by linarith, ?_⟩
      rw [hnode]
      have : ((S.max' hne : ℕ):ℝ) ≤ K := by exact_mod_cast hmaxK
      have := mul_le_mul_of_nonneg_right this hμ0.le
      rw [hμ, mul_div_cancel₀ _ hKpos.ne'] at this
      linarith
    have hsl := hslope R hRmem _ hmem (by linarith)
    rw [hR0, sub_zero] at hsl
    have hFh := (Finset.mem_filter.mp hmaxS).2
    have := (abs_lt.mp hfar').1
    linarith
  refine ⟨?_, S.max' hne, hmaxK, rfl⟩
  rw [abs_le]; constructor <;> linarith

/-- The fitted tap at lag `j`, zero beyond the fitted order. -/
noncomputable def tapAt {l : ℕ} (fit : EuclideanSpace ℝ (Fin l)) (j : ℕ) : ℝ :=
  if h : j < l then fit ⟨j, h⟩ else 0

/-- The Lemma B plug-in `Σ_j c_j(z) k̂_j`, with effective taps `k̂_j = φ̂_j - [j=0] a/d`. -/
noncomputable def lemmaBCore (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) {l : ℕ}
    (fit : EuclideanSpace ℝ (Fin l)) (a d z : ℝ) : ℝ :=
  ∑ j : Fin (coef z).1, (coef z).2 j * (tapAt fit j - if (j:ℕ) = 0 then a/d else 0)

/-- The Stage 2 estimate of the Stieltjes transform: the reconstruction of Revision 32 with the
autoregressive transform replaced by `(a/d)/z + Σ_j c_j(z) k̂_j`. -/
noncomputable def adaptiveStieltjes (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) {l : ℕ} (hl : 0 < l)
    (fit : EuclideanSpace ℝ (Fin l)) (a floor : ℝ) (impact : ℝ → ℝ) (z : ℝ) : ℝ :=
  reconstructedStieltjes a impact (fit ⟨0,hl⟩) (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))
    ((a/fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))/z +
      lemmaBCore coef fit a (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) z) z

/-- The adaptive post-cut budget estimator from fitted taps. `S_M(1)` uses the truncated
autoregressive transform. The root is the grid root of the estimated cut residual on
`[floor, zhi]`. The budget is `1 - (1 - a/root) Ŝ(1)/Ŝ(root)`. -/
noncomputable def adaptivePriceCut (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) {l : ℕ} (hl : 0 < l)
    (fit : EuclideanSpace ℝ (Fin l)) (a θ floor zhi : ℝ) (K : ℕ) (impact : ℝ → ℝ) :
    Option ℝ := by
  classical
  exact if θ = 0 then some a else
    (gridRoot (fun z => z - 1 + θ*impact z*adaptiveStieltjes coef hl fit a floor impact z)
      floor zhi K).bind fun root =>
      if 0 < reconstructedStieltjes a impact (fit ⟨0,hl⟩)
          (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) (fittedARTransform fit 1) 1 ∧
        0 < adaptiveStieltjes coef hl fit a floor impact root then
        some (priceCutBudget a root (reconstructedStieltjes a impact (fit ⟨0,hl⟩)
          (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) (fittedARTransform fit 1) 1)
          (adaptiveStieltjes coef hl fit a floor impact root))
      else none

/-- The estimator from the price record: Yule–Walker taps from the inverted return covariances,
abstaining when the fitted Gram matrix is not positive definite. -/
noncomputable def adaptivePriceCutFromReturns (coef : ℝ → Σ N : ℕ, (Fin N → ℝ))
    (n depth l : ℕ) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin n)) (a θ floor zhi : ℝ) (K : ℕ)
    (impact : ℝ → ℝ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else
    if (lagGram l (fun h => recordCovariance n h (depth-h) y)).PosDef then
      adaptivePriceCut coef hl (recordYuleWalker n depth l y) a θ floor zhi K impact
    else none

/-- Error of the Stage 2 Stieltjes estimate at one point `z`, from the tap error `e` and the Lemma B
plug-in error `G` at `z`. -/
theorem adaptive_stieltjes_error (coef : ℝ → Σ N : ℕ, (Fin N → ℝ)) {l : ℕ} (hl : 0 < l)
    (fit φ : EuclideanSpace ℝ (Fin l)) (impact Gω : ℝ → ℝ)
    (a floor D e m q Bω B_num G z : ℝ)
    (hf : 0 < floor) (hf1 : floor ≤ 1) (hD : D ∈ Icc floor 1)
    (hroot : D = 1+a-φ ⟨0,hl⟩) (htaps : ‖fit-φ‖ ≤ e) (hm : 0 < m) (hq : 0 ≤ q)
    (hden : ∀ x ∈ Icc floor (1:ℝ), m ≤ (impact x/x)*(x-a))
    (hdenLip : ∀ x ∈ Icc floor (1:ℝ),
      |(impact x/x)*(x-a)-(impact D/D)*(D-a)| ≤ q*|x-D|)
    (hz : z ∈ Icc floor (1:ℝ))
    (hω : |Gω z| ≤ Bω)
    (hnum : |φ ⟨0,hl⟩-a/D+(D-z)*((a/D/z + Gω z)-(a/D)/z)| ≤ B_num)
    (hG : |lemmaBCore coef fit a (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) z - Gω z| ≤ G) :
    |adaptiveStieltjes coef hl fit a floor impact z -
        reconstructedStieltjes a impact (φ ⟨0,hl⟩) D (a/D/z + Gω z) z| ≤
      ((e+|a| *e/floor^2)+(e*(Bω+G) + ((|a| *e/floor^2/floor + G)+|a| *e/floor^2/floor)))/m +
        B_num*(q*e)/m^2 := by
  let zeroLag : Fin l := ⟨0,hl⟩
  set d := fittedDealerRoot a floor 1 (fit ⟨0,hl⟩) with hd_def
  set ei := |a| *e/floor^2 with hei
  have hV : |fit zeroLag-φ zeroLag| ≤ e := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (fit-φ) zeroLag).trans htaps
  have hd : d ∈ Icc floor (1:ℝ) := by
    change max floor (min 1 (1+a-fit zeroLag)) ∈ Icc floor (1:ℝ)
    exact ⟨le_max_left _ _, max_le hf1 (min_le_left _ _)⟩
  have hrd : |d-D| ≤ e := fitted_dealer_root_error a floor 1 _ _ D e hroot hD.1 hD.2 hV
  have hi : |a/d-a/D| ≤ ei := by
    simpa only [ei, sub_self, abs_zero, zero_div, zero_add] using
      fitted_budget_ratio_error a a d D floor |a| 0 e hf hd.1 hD.1 le_rfl (by simp) hrd
  have hz0 : 0 < z := hf.trans_le hz.1
  have hiZ : |(a/d)/z-(a/D)/z| ≤ ei/floor := by
    rw [← sub_div, abs_div, abs_of_pos hz0]
    exact div_le_div₀ ((abs_nonneg _).trans hi) hi hf hz.1
  have hw : |((a/d)/z + lemmaBCore coef fit a d z) - (a/D/z + Gω z)| ≤ ei/floor + G := by
    rw [show ((a/d)/z + lemmaBCore coef fit a d z) - (a/D/z + Gω z) =
      ((a/d)/z-(a/D)/z) + (lemmaBCore coef fit a d z - Gω z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hiZ hG)
  have hW : |((a/d)/z + lemmaBCore coef fit a d z) - (a/d)/z| ≤ Bω + G := by
    rw [add_sub_cancel_left]
    have := abs_sub_abs_le_abs_sub (lemmaBCore coef fit a d z) (Gω z)
    linarith
  have hdz : |D-z| ≤ 1 := abs_le.mpr ⟨by linarith [hD.1,hz.2],by linarith [hD.2,hz.1]⟩
  have h := reconstructed_stieltjes_error a impact (fit zeroLag) (φ zeroLag) d D
    ((a/d)/z + lemmaBCore coef fit a d z) (a/D/z + Gω z) z floor m e e (ei/floor + G) ei (q*e)
    1 (Bω+G) B_num hf hz.1 hm (hden _ hd) (hden _ hD) hV hrd hw hi
    ((hdenLip _ hd).trans (mul_le_mul_of_nonneg_left hrd hq)) hdz hW hnum
  simpa only [one_mul, adaptiveStieltjes, ← hd_def] using h

/-- **Deterministic Stage 2 certificate.** For one finite population of the class and one fitted tap
vector within `e` of the true taps, the adaptive estimator returns a budget within the stated
radius. The Lemma B plug-in errors at the grid nodes enter through `Gnear`, for nodes within `ρ₁`
of the post-cut root, and through `Gmax`, for all nodes. -/
theorem adaptive_price_cut_certified {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l)) (coef : ℝ → Σ N : ℕ, (Fin N → ℝ))
    (Kg : ℕ) (hKg : 0 < Kg)
    (a t c θ b μ floor zhi D R δ ν M U A e Gnear Gmax ρ₁ Δg : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ)
    (hD : D ∈ Icc floor 1) (hR : R ∈ Icc floor 1) (hδ : 0 < δ) (hleft : floor ≤ R-δ)
    (hν : 0 < ν) (hM : 0 < M) (hA : 0 ≤ A)
    (hMlow : M ≤ ∑ i ∈ s, w i) (hU : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPre : D-1+dealerImpact a t c D*finiteStieltjes s w r D=0)
    (hPost : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0)
    (hSlope : ∀ z ∈ interior (Icc (R-δ) 1),
      ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z)
    (hzhi : zhi ≤ 1) (hRzhi : R ≤ zhi) (hmesh : (zhi - floor)/Kg ≤ Δg) (hG0 : 0 ≤ Gnear) :
    let I := dealerImpact a t c
    let S := finiteStieltjes s w r
    let φ := populationTap s w r D a (I D)
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    let Gω := fun z => (I D/D)*finiteStieltjes s (effectiveMass w r D a) r z
    let dhat := fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)
    let m := c*t/2
    let q := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
    let H := U/μ
    let L := U/μ^2
    let K := θ*(c/t)
    let ei := |a| *e/floor^2
    let Bω := A/(floor-b) + |a|/floor^2
    let σ := fun G : ℝ => ((e+ei)+(e*(Bω+G) + ((ei/floor + G)+ei/floor)))/m +
      ((c/t)*H)*(q*e)/m^2
    let tail1 := A*b^l/(1-b)
    let Bw1 := Real.sqrt l*e + tail1 + A/(floor-b) + |a|/floor
    let σ1 := ((e+ei)+(e*Bw1 + 1*((Real.sqrt l*e + tail1) + ei/floor)))/m + ((c/t)*H)*(q*e)/m^2
    let eR := 2*(K*σ Gnear)/ν + Δg
    (∀ j, |φ j| ≤ A*b^j) → ‖fit-taps‖ ≤ e →
    (∀ k ≤ Kg, |lemmaBCore coef fit a dhat (gridNode floor zhi Kg k) -
      Gω (gridNode floor zhi Kg k)| ≤ Gmax) →
    (∀ k ≤ Kg, |gridNode floor zhi Kg k - R| ≤ ρ₁ →
      |lemmaBCore coef fit a dhat (gridNode floor zhi Kg k) -
        Gω (gridNode floor zhi Kg k)| ≤ Gnear) →
    eR ≤ δ → eR ≤ ρ₁ → K*σ Gmax < ν*ρ₁ → σ Gnear ≤ M/2 → σ1 ≤ M/2 →
    ∃ est, adaptivePriceCut coef hl fit a θ floor zhi Kg I = some est ∧
      |est-priceCutBudget a R (S 1) (S R)| ≤
        (|a| *eR/floor^2)*((H+σ1)/(M/2)) + (1+|a|/floor)*(σ1/(M/2) + H*(σ Gnear + L*eR)/(M/2)^2) := by
  intro I S φ taps Gω dhat m q H L K ei Bω σ tail1 Bw1 σ1 eR hφ hfit hGall hGnear
    heRδ heRρ hfar hσnear hσ1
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
      |taps ⟨0,hl⟩-a/D+(D-z)*((a/D/z + Gω z)-(a/D)/z)| ≤ (c/t)*H := by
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
  -- node errors for the Stieltjes estimate
  have hnodeS (z : ℝ) (hz : z ∈ Icc floor 1) (G : ℝ)
      (hG : |lemmaBCore coef fit a dhat z - Gω z| ≤ G) :
      |adaptiveStieltjes coef hl fit a floor I z - S z| ≤ σ G := by
    rw [hid z hz]
    exact adaptive_stieltjes_error coef hl fit taps I Gω a floor D e m q Bω ((c/t)*H) G z hf0
      hOne.1 hD hroot0 hfit hm hq
      (fun x hx => (dealer_reconstruction_den_band a t c floor x ha ht hc hf hx).1)
      (fun x hx => dealer_reconstruction_den_lipschitz a t c floor x D ha ht hc hf hx hD)
      hz (hBω z hz) (hn z hz) hG
  have hKbound (z : ℝ) (hz : z ∈ Icc floor 1) : |θ*I z| ≤ K := by
    have hd := (dealer_den_band a t floor z ha ht hf hz).1
    rw [abs_mul,abs_of_pos hθ,abs_of_pos (hi z hz)]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    exact (mul_le_of_le_one_left (div_nonneg hc.le (ht.le.trans hd)) hz.2).trans
      (div_le_div_of_nonneg_left hc.le ht hd)
  let Fhat := fun z => z - 1 + θ*I z*adaptiveStieltjes coef hl fit a floor I z
  let F := fun z => z - 1 + θ*I z*S z
  have hK0 : 0 ≤ K := by positivity
  have hres (z : ℝ) (hz : z ∈ Icc floor 1) (G : ℝ)
      (hG : |lemmaBCore coef fit a dhat z - Gω z| ≤ G) : |Fhat z - F z| ≤ K*σ G := by
    have h1 : Fhat z - F z = (θ*I z)*(adaptiveStieltjes coef hl fit a floor I z - S z) := by
      simp only [Fhat, F]; ring
    rw [h1, abs_mul]
    exact mul_le_mul (hKbound z hz) (hnodeS z hz G hG) (abs_nonneg _) hK0
  have hKgpos : (0:ℝ) < Kg := by exact_mod_cast hKg
  have hnodemem (k : ℕ) (hk : k ≤ Kg) : gridNode floor zhi Kg k ∈ Icc floor 1 := by
    have hzf : floor ≤ zhi := by linarith [hleft, hR.1]
    have hmesh0 : 0 ≤ (zhi - floor)/Kg := div_nonneg (by linarith) hKgpos.le
    have hkK : (k:ℝ) ≤ Kg := by exact_mod_cast hk
    refine ⟨by unfold gridNode; nlinarith, ?_⟩
    unfold gridNode
    have := mul_le_mul_of_nonneg_right hkK hmesh0
    rw [mul_div_cancel₀ _ hKgpos.ne'] at this
    linarith
  -- slope of the true residual
  have hI : ContinuousOn I (Icc (R-δ) 1) := by
    intro z hz
    have hd := (dealer_den_band a t floor z ha ht hf ⟨hleft.trans hz.1,hz.2⟩).1
    unfold I dealerImpact dealerDen
    fun_prop (disch := exact (ht.trans_le hd).ne')
  have hFs : DifferentiableOn ℝ F (Icc (R-δ) 1) := by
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
  have hmono := residual_secant_of_derivative F (R-δ) 1 ν hFs.continuousOn
    (hFs.mono interior_subset) hSlope
  set e' := K*σ Gnear with he'
  have he'0 : 0 ≤ e' := by
    have : 0 ≤ Bω := by have : 0 < floor - b := by linarith
                        positivity
    have : 0 ≤ σ Gnear := by simp only [σ]; positivity
    positivity
  have h2e : 0 ≤ 2*e'/ν := by positivity
  have hΔg : 0 ≤ Δg := (div_nonneg (by linarith [hleft, hR.1, hRzhi]) hKgpos.le).trans hmesh
  obtain ⟨ρ, hroot, hρerr, k, hk, hρk⟩ := gridRoot_error F Fhat floor zhi R ν e' Δg Kg hKg
    (by linarith [hleft, hR.1]) hmesh hν he'0 (by linarith) hRzhi
    (by simpa [F, S, I] using hPost)
    (fun x hx y hy hxy => hmono x ⟨by linarith [hx.1], hx.2.trans hzhi⟩ y
      ⟨by linarith [hy.1], hy.2.trans hzhi⟩ hxy)
    (fun k hk hmem => hres _ (hnodemem k hk) Gnear (hGnear k hk (by
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2])))
    (by
      intro k hk hgt
      set g := gridNode floor zhi Kg k
      by_cases hnear : |g - R| ≤ ρ₁
      · refine (hres g (hnodemem k hk) Gnear (hGnear k hk hnear)).trans_lt ?_
        have : ν*(2*e'/ν) < ν*(g - R) := mul_lt_mul_of_pos_left (by linarith) hν
        rw [show ν*(2*e'/ν) = 2*e' by field_simp] at this
        linarith
      · push Not at hnear
        have hgR : ρ₁ < g - R := by
          rw [abs_of_pos (by linarith : 0 < g - R)] at hnear; exact hnear
        refine (hres g (hnodemem k hk) Gmax (hGall k hk)).trans_lt (hfar.trans ?_)
        exact mul_lt_mul_of_pos_left hgR hν)
  have hρmem : ρ ∈ Icc floor 1 := hρk ▸ hnodemem k hk
  have hSρ : |adaptiveStieltjes coef hl fit a floor I ρ - S ρ| ≤ σ Gnear :=
    hnodeS ρ hρmem Gnear (hρk ▸ hGnear k hk (by rw [← hρk]; exact hρerr.trans heRρ))
  -- the estimate of S(1)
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
  have hτ1 : |fittedARTransform taps 1 - Ψ 1| ≤ tail1 := by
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
  have hS1 : |reconstructedStieltjes a I (fit zeroLag) dhat (fittedARTransform fit 1) 1 - S 1| ≤ σ1 := by
    rw [hid 1 hOne]
    have hdz : |D-1| ≤ 1 := abs_le.mpr ⟨by linarith [hD.1,hf0], by linarith [hD.2]⟩
    exact reconstructed_stieltjes_error a I (fit zeroLag) (taps zeroLag) dhat D
      (fittedARTransform fit 1) (Ψ 1) 1 floor m e e (Real.sqrt l*e + tail1) ei (q*e) 1 Bw1
      ((c/t)*H) hf0 hOne.1 hm
      ((dealer_reconstruction_den_band a t c floor dhat ha ht hc hf hd).1)
      ((dealer_reconstruction_den_band a t c floor D ha ht hc hf hD).1) hV hrd hw1 hia
      ((dealer_reconstruction_den_lipschitz a t c floor dhat D ha ht hc hf hd hD).trans
        (mul_le_mul_of_nonneg_left hrd hq)) hdz hW1 (hn 1 hOne)
  -- guards and the final budget
  have hs1pos : M/2 ≤ reconstructedStieltjes a I (fit zeroLag) dhat (fittedARTransform fit 1) 1 := by
    have := (abs_le.mp hS1).1; linarith [(hSbound 1 hOne).1]
  have hSρpos : M/2 ≤ adaptiveStieltjes coef hl fit a floor I ρ := by
    have := (abs_le.mp hSρ).1; linarith [(hSbound ρ hρmem).1]
  have hM2 : 0 < M/2 := by positivity
  have hrat : |reconstructedStieltjes a I (fit zeroLag) dhat (fittedARTransform fit 1) 1 /
      adaptiveStieltjes coef hl fit a floor I ρ| ≤ (H+σ1)/(M/2) := by
    have hnum : |reconstructedStieltjes a I (fit zeroLag) dhat (fittedARTransform fit 1) 1| ≤ H+σ1 := by
      have := abs_sub_abs_le_abs_sub
        (reconstructedStieltjes a I (fit zeroLag) dhat (fittedARTransform fit 1) 1) (S 1)
      rw [abs_of_pos (hM.trans_le (hSbound 1 hOne).1)] at this
      linarith [(hSbound 1 hOne).2]
    rw [abs_div, abs_of_pos (hM2.trans_le hSρpos)]
    exact div_le_div₀ ((abs_nonneg _).trans hnum) hnum hM2 hSρpos
  have hAt : |adaptiveStieltjes coef hl fit a floor I ρ - S R| ≤ σ Gnear + L*eR := by
    have hLip := (finite_stieltjes_lipschitz s w r b μ ρ R hμ (hfμ.trans hρmem.1)
      (hfμ.trans hR.1) hw (fun i hm => (hr i hm).2)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hU (by positivity)) (abs_nonneg _))
    have hL0 : 0 ≤ L := by positivity
    exact (abs_sub_le _ (S ρ) _).trans (add_le_add hSρ (hLip.trans
      (mul_le_mul_of_nonneg_left hρerr hL0)))
  have hcoef : |1-a/R| ≤ 1+|a|/floor := by
    have hj := norm_sub_le (1:ℝ) (a/R)
    rw [norm_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (hf0.trans_le hR.1)] at hj
    exact hj.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hf0 hR.1))
  refine ⟨priceCutBudget a ρ (reconstructedStieltjes a I (fit zeroLag) dhat (fittedARTransform fit 1) 1)
    (adaptiveStieltjes coef hl fit a floor I ρ), ?_, ?_⟩
  · classical
    unfold adaptivePriceCut
    simp only [hθ.ne', ↓reduceIte]
    change (gridRoot Fhat floor zhi Kg).bind _ = _
    rw [hroot]
    simp only [Option.bind_some]
    split_ifs with hguard
    · rfl
    · exact absurd (And.intro (hM2.trans_le hs1pos) (hM2.trans_le hSρpos)) hguard
  · exact price_cut_budget_error a ρ R _ _ (S 1) (S R) (M/2) floor eR σ1 (σ Gnear + L*eR)
      ((H+σ1)/(M/2)) H hM2 hf0 hρmem.1 hR.1 hSρpos (by linarith [(hSbound R hR).1]) hrat
      (by rw [abs_of_pos (hM.trans_le (hSbound 1 hOne).1)]; exact (hSbound 1 hOne).2)
      hcoef hρerr hS1 hAt

end Paper1Revision37
