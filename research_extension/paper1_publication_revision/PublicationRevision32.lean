import PublicationRevision31

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix InnerProductSpace MatrixOrder

namespace Paper1Revision32

open Paper1Revision25 Paper1Revision29 Paper1Revision30 Paper1Revision31

/-- The transform computed from the finite autoregression, in lag order. -/
noncomputable def fittedARTransform {l : ℕ} (tap : EuclideanSpace ℝ (Fin l)) (z : ℝ) : ℝ :=
  ∑ j, tap j * (z ^ (j.val+1))⁻¹

theorem fitted_ar_transform_error {l : ℕ}
    (fit truth : EuclideanSpace ℝ (Fin l)) (z Λ e : ℝ)
    (hΛ : 0 ≤ Λ) (hweight : ∀ j : Fin l, |(z^(j.val+1))⁻¹| ≤ Λ)
    (he : ‖fit-truth‖ ≤ e) :
    |fittedARTransform fit z-fittedARTransform truth z| ≤ Real.sqrt l * Λ * e := by
  let w : Fin l → ℝ := fun j => (z^(j.val+1))⁻¹
  let v := fit-truth
  have hv : ∑ j, (v j)^2 = ‖v‖^2 := (EuclideanSpace.real_norm_sq_eq v).symm
  have hw : ∑ j, (w j)^2 ≤ l * Λ^2 := by
    calc
      _ ≤ ∑ _ : Fin l, Λ^2 := Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hweight j) 2
      _ = _ := by simp
  have hs : (∑ j, v j * w j)^2 ≤ (Real.sqrt l * Λ * e)^2 := by
    have he0 := (norm_nonneg _).trans he
    calc
      _ ≤ (∑ j, (v j)^2) * ∑ j, (w j)^2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ e^2 * (l * Λ^2) := mul_le_mul
        (by rw [hv]; exact pow_le_pow_left₀ (norm_nonneg _) he 2)
        hw (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hid : fittedARTransform fit z-fittedARTransform truth z = ∑ j, v j*w j := by
    simp only [fittedARTransform, v, w, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hid]
  have hh : 0 ≤ Real.sqrt l * Λ * e :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hΛ) ((norm_nonneg _).trans he)
  apply nonneg_le_nonneg_of_sq_le_sq hh
  simpa only [← pow_two, sq_abs] using hs

theorem ar_transform_weights_of_floor {l : ℕ} (b z : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hz : b ≤ z) (j : Fin l) :
    |(z^(j.val+1))⁻¹| ≤ (b^l)⁻¹ := by
  have hz0 : 0 < z := hb.trans_le hz
  rw [abs_of_nonneg (by positivity : 0 ≤ (z^(j.val+1))⁻¹)]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact (pow_le_pow_of_le_one hb.le hb1 (Nat.succ_le_of_lt j.isLt)).trans
    (pow_le_pow_left₀ hb.le hz _)

/-- Reconstruction used by the price-only plug-in. -/
noncomputable def reconstructedStieltjes (a : ℝ) (impact : ℝ → ℝ) (v d w z : ℝ) : ℝ :=
  (v-a/d+(d-z)*(w-(a/d)/z)) / ((impact d/d)*(d-a))

/-- The implemented budget formula, evaluated at the selected root. -/
noncomputable def priceCutBudget (a root sOne sRoot : ℝ) : ℝ :=
  1-(1-a/root)*(sOne/sRoot)

private theorem product_error (x X y Y bx byy ex ey : ℝ)
    (hx : |x-X| ≤ ex) (hy : |y-Y| ≤ ey) (hbX : |X| ≤ bx) (hby : |y| ≤ byy) :
    |x*y-X*Y| ≤ ex*byy + bx*ey := by
  rw [show x*y-X*Y = (x-X)*y+X*(y-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul hx hby (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hbX hy (abs_nonneg _) ((abs_nonneg _).trans hbX))

/-- Explicit propagation through the reconstructed two-transform budget ratio. -/
theorem price_cut_budget_error (a r R s t S T m b eRoot eOne eAt B Smax : ℝ)
    (hm : 0 < m) (hb : 0 < b) (hr : b ≤ r) (hR : b ≤ R)
    (hs : m ≤ t) (hS : m ≤ T) (hB : |s/t| ≤ B) (hmax : |S| ≤ Smax)
    (hcoef : |1-a/R| ≤ 1+|a|/b)
    (hroot : |r-R| ≤ eRoot) (hone : |s-S| ≤ eOne) (hat : |t-T| ≤ eAt) :
    |priceCutBudget a r s t-priceCutBudget a R S T| ≤
      (|a| *eRoot/b^2)*B+(1+|a|/b)*(eOne/m+Smax*eAt/m^2) := by
  have ha : |(1-a/r)-(1-a/R)| ≤ |a| *eRoot/b^2 := by
    rw [show (1-a/r)-(1-a/R) = -(a/r-a/R) by ring, abs_neg]
    simpa only [sub_self, abs_zero, zero_div, zero_add] using
      fitted_budget_ratio_error a a r R b |a| 0 eRoot hb hr hR le_rfl (by simp) hroot
  have hs' := fitted_budget_ratio_error s S t T m Smax eOne eAt hm hs hS hmax hone hat
  unfold priceCutBudget
  rw [show (1-(1-a/r)*(s/t))-(1-(1-a/R)*(S/T)) =
    -((1-a/r)*(s/t)-(1-a/R)*(S/T)) by ring, abs_neg]
  exact product_error _ _ _ _ _ _ _ _ ha hs' hcoef hB


/-- Fit-to-transform error for the concrete rational reconstruction. Constants bound
the projected root and the two dealer scalar functions on the search interval. -/
theorem reconstructed_stieltjes_error (a : ℝ) (impact : ℝ → ℝ)
    (v V d D w W z b m eV eD eW eInv eDen B_dz B_w B_num : ℝ)
    (hb : 0 < b) (hz : b ≤ z) (hm : 0 < m)
    (hd : m ≤ (impact d/d)*(d-a)) (hD : m ≤ (impact D/D)*(D-a))
    (hv : |v-V| ≤ eV) (hr : |d-D| ≤ eD) (hw : |w-W| ≤ eW)
    (hi : |a/d-a/D| ≤ eInv)
    (hden : |(impact d/d)*(d-a) - (impact D/D)*(D-a)| ≤ eDen)
    (hdz : |D-z| ≤ B_dz) (hW : |w-(a/d)/z| ≤ B_w)
    (hnum : |V-a/D+(D-z)*(W-(a/D)/z)| ≤ B_num) :
    |reconstructedStieltjes a impact v d w z-
      reconstructedStieltjes a impact V D W z| ≤
      ((eV+eInv)+(eD*B_w + B_dz*(eW+eInv/b)))/m + B_num*eDen/m^2 := by
  have hiZ : |(a/d)/z-(a/D)/z| ≤ eInv/b := by
    rw [← sub_div, abs_div, abs_of_pos (hb.trans_le hz)]
    exact div_le_div₀ ((abs_nonneg _).trans hi) hi hb hz
  have hshift : |(w-(a/d)/z)-(W-(a/D)/z)| ≤ eW+eInv/b := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hw hiZ)
  have hprod := product_error (d-z) (D-z) (w-(a/d)/z) (W-(a/D)/z)
    B_dz B_w eD (eW+eInv/b) (by simpa only [sub_sub_sub_cancel_right] using hr)
    hshift hdz hW
  have hfirst : |(v-a/d)-(V-a/D)| ≤ eV+eInv := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hv hi)
  apply fitted_budget_ratio_error _ _ _ _ m B_num _ eDen hm hd hD hnum _ hden
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hfirst hprod)

/-- The exact-real estimator has the same reconstruction and ratio as the numerical
implementation. The largest-zero search is over the full compact interval. -/
noncomputable def priceCutFromFit {l : ℕ} (hl : 0 < l)
    (tap : EuclideanSpace ℝ (Fin l)) (a θ floor : ℝ) (impact : ℝ → ℝ) : Option ℝ := by
  classical
  let v := tap ⟨0,hl⟩
  let d := fittedDealerRoot a floor 1 v
  let s := fun z => reconstructedStieltjes a impact v d (fittedARTransform tap z) z
  exact if θ = 0 then some a else
    (selectPrincipalRoot (fun z => z-1+θ*impact z*s z) floor 1).bind fun root =>
      if 0 < s 1 ∧ 0 < s root then some (priceCutBudget a root (s 1) (s root)) else none


/-- The covariance event gives the positive-definite guard used by the
price-record solver, with the same lower margin as the perturbation estimate. -/
theorem fitted_lag_gram_posDef (n depth l : ℕ) (y : EuclideanSpace ℝ (Fin n))
    (c : ℕ → ℝ) (m e : ℝ) (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hG : ∀ x, m*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) x, x⟫_ℝ)
    (hrecord : ∀ h ≤ l, |recordCovariance n h (depth-h) y-c h| ≤ e) :
    (lagGram l (fun h => recordCovariance n h (depth-h) y)).PosDef := by
  let H := lagGram l (fun h => recordCovariance n h (depth-h) y)
  let G := lagGram l c
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  have hentry (i j : Fin l) : |(H-G) i j| ≤ e := by
    change |recordCovariance n (max i.val j.val-min i.val j.val)
      (depth-(max i.val j.val-min i.val j.val)) y-c (max i.val j.val-min i.val j.val)| ≤ e
    exact hrecord _ (by omega)
  have hM : ‖M H-M G‖ ≤ (l : ℝ)*e := by
    have ht := Paper1Revision26.matrix_operator_error_of_entry_bound (H-G) e he hentry
    simpa only [M, map_sub, Fintype.card_fin] using ht
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change star H = H
    ext i j
    simp [H, Matrix.star_apply, lagGram, max_comm, min_comm]
  · intro v hv
    let x : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 v
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr (by
      intro hz
      apply hv
      exact congrArg WithLp.ofLp hz)
    have ht := (abs_real_inner_le_norm ((M H-M G) x) x).trans
      (mul_le_mul_of_nonneg_right
        (((M H-M G).le_opNorm x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
        (norm_nonneg _))
    have ht' : |⟪M H x,x⟫_ℝ-⟪M G x,x⟫_ℝ| ≤ ((l : ℝ)*e)*‖x‖^2 := by
      simpa only [sub_apply, inner_sub_left, pow_two, mul_assoc] using ht
    have hp : 0 < ⟪M H x,x⟫_ℝ := by
      have hleft := (abs_le.mp ht').1
      have hright := hG x
      have hpos := mul_pos (sub_pos.mpr hm) (sq_pos_of_pos hnx)
      linarith only [hleft,hright,hpos]
    rw [real_inner_comm x (M H x)] at hp
    change 0 < ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) H x⟫_ℝ at hp
    rw [Matrix.inner_toEuclideanCLM] at hp
    simpa only [x, WithLp.ofLp_toLp, star_trivial] using hp

/-- Failed covariance solves and failed root or denominator guards all abstain. -/
noncomputable def priceCutFromReturns (n depth l : ℕ) (hl : 0 < l)
    (y : EuclideanSpace ℝ (Fin n)) (a θ floor : ℝ) (impact : ℝ → ℝ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else
    if (lagGram l (fun h => recordCovariance n h (depth-h) y)).PosDef then
      priceCutFromFit hl (recordYuleWalker n depth l y) a θ floor impact
    else none

noncomputable def priceRecordDecision (fit : Option ℝ) (radius ceiling : ℝ) : Option Bool :=
  fit.bind (fun t => ceilingDecision t radius ceiling)

private theorem principal_root_mem {F : ℝ → ℝ} {lo hi r : ℝ}
    (h : selectPrincipalRoot F lo hi = some r) : r ∈ Icc lo hi := by
  classical
  let roots := {x ∈ Icc lo hi | F x = 0}
  change (if roots.Nonempty then some (sSup roots) else none) = some r at h
  split at h
  case isTrue hne =>
    have hh := Option.some.inj h
    have hba : BddAbove roots := ⟨hi, fun x hx => hx.1.2⟩
    rw [← hh]
    obtain ⟨x,hx⟩ := hne
    exact ⟨hx.1.1.trans (le_csSup hba hx), csSup_le ⟨x,hx⟩ (fun x hx => hx.1.2)⟩
  case isFalse => contradiction

/-- One uniform transform event suffices for selection, both ratio guards and
the actual estimate. The fitted residual is constructed from that transform. -/
theorem price_cut_from_fit_certified {l : ℕ} (hl : 0 < l)
    (tap : EuclideanSpace ℝ (Fin l)) (a θ floor lo R slope e E W M K L : ℝ)
    (impact pop : ℝ → ℝ) (hθ : θ ≠ 0) (hfloor : 0 < floor)
    (hflo : floor ≤ lo) (hR : R ∈ Icc lo 1)
    (hslope : 0 < slope) (he : 0 ≤ e)
    (hleft : lo ≤ R-2*e/slope) (hright : R+2*e/slope ≤ 1)
    (hpop : R-1+θ*impact R*pop R = 0)
    (hmono : ∀ x ∈ Icc lo (1:ℝ), ∀ z ∈ Icc lo (1:ℝ), x ≤ z →
      slope*(z-x) ≤ (z-1+θ*impact z*pop z)-(x-1+θ*impact x*pop x))
    (hcont : ContinuousOn (fun z => z-1+θ*impact z*
      reconstructedStieltjes a impact (tap ⟨0,hl⟩)
        (fittedDealerRoot a floor 1 (tap ⟨0,hl⟩)) (fittedARTransform tap z) z) (Icc lo 1))
    (htransform : ∀ z ∈ Icc floor (1:ℝ), |reconstructedStieltjes a impact (tap ⟨0,hl⟩)
      (fittedDealerRoot a floor 1 (tap ⟨0,hl⟩)) (fittedARTransform tap z) z-pop z| ≤ E)
    (hscale : ∀ z ∈ Icc lo (1:ℝ), |θ*impact z| *E ≤ e)
    (hpositive : ∀ z ∈ Icc floor (1:ℝ), 2*W ≤ pop z)
    (hW : 0 < W) (hE : E ≤ W)
    (hM : |pop 1| ≤ M)
    (hK : (M+E)/W ≤ K)
    (hcoef : |1-a/R| ≤ 1+|a|/floor)
    (hLip : ∀ z ∈ Icc floor (1:ℝ), |pop z-pop R| ≤ L*|z-R|)
    (hL : 0 ≤ L) :
    ∃ est, priceCutFromFit hl tap a θ floor impact = some est ∧
      |est-priceCutBudget a R (pop 1) (pop R)| ≤
        (|a| *(2*e/slope)/floor^2)*K+
          (1+|a|/floor)*(E/W+M*(E+L*(2*e/slope))/W^2) := by
  let s := fun z => reconstructedStieltjes a impact (tap ⟨0,hl⟩)
    (fittedDealerRoot a floor 1 (tap ⟨0,hl⟩)) (fittedARTransform tap z) z
  let F := fun z => z-1+θ*impact z*pop z
  let Fhat := fun z => z-1+θ*impact z*s z
  have hfit (z : ℝ) (hz : z ∈ Icc lo (1:ℝ)) : |Fhat z-F z| ≤ e := by
    change |(z-1+θ*impact z*s z)-(z-1+θ*impact z*pop z)| ≤ e
    rw [show (z-1+θ*impact z*s z)-(z-1+θ*impact z*pop z) =
      (θ*impact z)*(s z-pop z) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left (htransform z ⟨hflo.trans hz.1,hz.2⟩) (abs_nonneg _)).trans
      (hscale z hz)
  obtain ⟨root,hroot,_,herr⟩ :=
    principal_root_rule_certified F Fhat floor lo 1 R slope e hflo hslope he hleft hright
      hpop hcont hfit hmono
  have hr := principal_root_mem hroot
  have hOne : (1:ℝ) ∈ Icc floor 1 := ⟨hflo.trans (hR.1.trans hR.2),le_rfl⟩
  have hR' : R ∈ Icc floor 1 := ⟨hflo.trans hR.1,hR.2⟩
  have hpos (z : ℝ) (hz : z ∈ Icc floor (1:ℝ)) : W ≤ s z := by
    have ht := (abs_le.mp (htransform z hz)).1
    linarith [hpositive z hz]
  have hpopR : W ≤ pop R := by linarith [hpositive R hR']
  have hrat : |s 1/s root| ≤ K := by
    have hu := (abs_sub_le (s 1) (pop 1) 0)
    rw [sub_zero, sub_zero] at hu
    have hnum : |s 1| ≤ M+E := by linarith [htransform 1 hOne]
    rw [abs_div, abs_of_pos (hW.trans_le (hpos root hr))]
    exact (div_le_div₀ ((abs_nonneg _).trans hnum) hnum hW (hpos root hr)).trans hK
  have hAt : |s root-pop R| ≤ E+L*(2*e/slope) :=
    (abs_sub_le _ (pop root) _).trans
      (add_le_add (htransform root hr)
        ((hLip root hr).trans (mul_le_mul_of_nonneg_left herr hL)))
  refine ⟨priceCutBudget a root (s 1) (s root), ?_, ?_⟩
  · classical
    change (if θ = 0 then some a else (selectPrincipalRoot Fhat floor 1).bind
      (fun root => if 0 < s 1 ∧ 0 < s root then some (priceCutBudget a root (s 1) (s root)) else none)) = _
    simp [hθ,hroot,hW.trans_le (hpos 1 hOne),hW.trans_le (hpos root hr)]
  · exact price_cut_budget_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW hfloor hr.1 hR'.1
      (hpos root hr) hpopR hrat hM hcoef herr (htransform 1 hOne) hAt


/-- The bad event includes both an undefined estimate and an estimate outside
the proposed radius. It is contained in the actual covariance-inversion event. -/
theorem price_cut_failure_of_covariance_event (n depth l : ℕ) (hl : 0 < l)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure P]
    (c : ℕ → ℝ) (φ tail : EuclideanSpace ℝ (Fin l))
    (m e a θ floor truth radius β : ℝ) (impact : ℝ → ℝ)
    (hθ : θ ≠ 0) (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hG : ∀ x, m * ‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) x, x⟫_ℝ)
    (htrue : lagVector l c = Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) φ + tail)
    (hCov : P.real {y | ∃ h ≤ l, e < |recordCovariance n h (depth-h) y-c h|} ≤ β)
    (hfit : ∀ tap : EuclideanSpace ℝ (Fin l),
      ‖tap-φ‖ ≤ (Real.sqrt l*e+l*e*‖φ‖+‖tail‖)/(m-l*e) →
      ∃ est, priceCutFromFit hl tap a θ floor impact = some est ∧ |est-truth| ≤ radius) :
    P.real {y | ¬ ∃ est, priceCutFromReturns n depth l hl y a θ floor impact = some est ∧
      |est-truth| ≤ radius} ≤ β := by
  classical
  refine (measureReal_mono ?_).trans hCov
  intro y hy
  by_contra h
  have hlag (k : ℕ) (hk : k ≤ l) : |recordCovariance n k (depth-k) y-c k| ≤ e :=
    le_of_not_gt (fun he' => h ⟨k,hk,he'⟩)
  have hpos := fitted_lag_gram_posDef n depth l y c m e he hm hG hlag
  have herr := (record_yule_walker_certified n depth l y c φ tail m e he hm hG htrue hlag).2
  obtain ⟨est,hest,herr'⟩ := hfit _ herr
  apply hy
  exact ⟨est, by simp [priceCutFromReturns,hθ,hpos,hest], herr'⟩

/-- An undefined price fit abstains. A wrong declaration or a failure to
declare at a strict gap of twice the radius requires a failed confidence event. -/
theorem price_policy_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (fit : Ω → Option ℝ)
    (truth radius ceiling β : ℝ)
    (hfail : P.real {y | ¬ ∃ est, fit y = some est ∧ |est-truth| ≤ radius} ≤ β) :
    P.real {y |
      (priceRecordDecision (fit y) radius ceiling = some true ∧ ceiling ≤ truth) ∨
      (priceRecordDecision (fit y) radius ceiling = some false ∧ truth ≤ ceiling) ∨
      (truth+2*radius < ceiling ∧ priceRecordDecision (fit y) radius ceiling ≠ some true) ∨
      (ceiling < truth-2*radius ∧ priceRecordDecision (fit y) radius ceiling ≠ some false)} ≤ β := by
  refine (measureReal_mono ?_).trans hfail
  intro y hy
  rintro ⟨est,hest,he⟩
  have hs := ceiling_decision_sound est truth radius ceiling he
  have hm := ceiling_decision_with_margin est truth radius ceiling he
  simp only [Set.mem_ofPred_eq, priceRecordDecision, hest, Option.bind] at hy
  rcases hy with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact (not_lt_of_ge h') (hs.1 h)
  · exact (not_lt_of_ge h') (hs.2 h)
  · exact h' (hm.1 h)
  · exact h' (hm.2 h)


/-- The quantitative inner-collar estimate in the annulus construction:
a radial gap of order 1/N produces a slit separation of order 1/N². -/
theorem joukowski_collar_separation (a x c B : ℝ) (N : ℕ) (v : ℂ)
    (ha : 0 < a) (hx : |x| ≤ a) (hc : 0 < c) (hN : 0 < N)
    (hgap : c/(N : ℝ) ≤ ‖v‖-1) (houter : ‖v‖ ≤ B) :
    (a*c^2/(2*B))/(N : ℝ)^2 ≤ ‖exteriorJoukowski a v-(x : ℂ)‖ := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hgap0 := (div_pos hc hN').le.trans hgap
  have hv1 : 1 ≤ ‖v‖ := by linarith
  have hv0 : 0 < ‖v‖ := zero_lt_one.trans_le hv1
  have hdist := Paper1Revision27.distance_to_centered_slit a x ha hx v hv1
  calc
    _ = (a/(2*B))*(c/(N : ℝ))^2 := by ring
    _ ≤ (a/(2*‖v‖))*(‖v‖-1)^2 :=
      mul_le_mul (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
        (pow_le_pow_left₀ (div_pos hc hN').le hgap 2)
        (sq_nonneg _) (by positivity)
    _ ≤ _ := hdist

/-- Both of the Cauchy quotient estimates needed by the Hardy construction
follow from the same normalized projection. -/
theorem cauchy_quotient_slit_and_boundary (U : ℂ → ℂ) (z : ℂ)
    (slit boundary : Set ℂ) (u p B d₀ d₁ : ℝ) (hu : 0 < u)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hz : u ≤ ‖U z‖)
    (hs : ∀ w ∈ slit, d₀ ≤ ‖z-w‖ ∧ ‖U w‖ ≤ p)
    (hb : ∀ w ∈ boundary, d₁ ≤ ‖z-w‖ ∧ ‖U w‖ ≤ B) :
    (∀ w ∈ slit, ‖(z-w)⁻¹-(1-U w/U z)/(z-w)‖ ≤ p/(u*d₀)) ∧
      (∀ w ∈ boundary, ‖(1-U w/U z)/(z-w)‖ ≤ (1+B/u)/d₁) := by
  constructor
  · intro w hw
    exact Paper1Revision26.cauchy_quotient_error U z w u p d₀ hu hd₀ hz (hs w hw).1 (hs w hw).2
  · intro w hw
    obtain ⟨hd,hU⟩ := hb w hw
    have hratio : ‖U w/U z‖ ≤ B/u := by
      rw [norm_div]
      exact div_le_div₀ ((norm_nonneg _).trans hU) hU hu hz
    have he : ‖1-U w/U z‖ ≤ 1+B/u := by
      simpa using (norm_sub_le (1:ℂ) _).trans (add_le_add (by simp) hratio)
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans he) he hd₁ hd

open InformationTheory

/-- Once a signed moment direction yields the relative spectral discrepancy
and the target gap, the actual Gaussian records give the stated testing risk. -/
theorem gaussian_alternatives_minimax (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (m : ℝ) (hm : 0 < m)
    (hband : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → NNReal),
      IsUnit A → A*S*star A = 1 → A*T*star A = Matrix.diagonal (fun i => (v i : ℝ)) →
      (∀ i, m ≤ (v i : ℝ)) ∧ (∑ i, ((v i : ℝ)-1)^2) ≤ 2*m)
    (est : EuclideanSpace ℝ (Fin n) → ℝ) (hest : Measurable est)
    (left right r : ℝ) (hsep : 2*r ≤ right-left) :
    1/12 ≤ max
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real
        {y | r ≤ |est y-left|})
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {y | r ≤ |est y-right|}) := by
  exact two_point_minimax_probability _ _ est hest left right r hsep
    (gaussian_whitened_unit_kl n S T hS hT m hm hband)


/-- Uniform reconstruction from one Euclidean Yule–Walker error event.
The population tail is the truncation error of the infinite AR transform. -/
theorem uniform_reconstruction_from_taps {l : ℕ} (hl : 0 < l)
    (fit φ : EuclideanSpace ℝ (Fin l)) (a floor D e tail m q B_w B_num : ℝ)
    (impact Ψ : ℝ → ℝ)
    (hf : 0 < floor) (hf1 : floor ≤ 1) (hD : D ∈ Icc floor 1)
    (hroot : D = 1+a-φ ⟨0,hl⟩) (htaps : ‖fit-φ‖ ≤ e)
    (hTail : ∀ z ∈ Icc floor (1:ℝ), |fittedARTransform φ z-Ψ z| ≤ tail)
    (hm : 0 < m)
    (hden : ∀ x ∈ Icc floor (1:ℝ), m ≤ (impact x/x)*(x-a))
    (hdenLip : ∀ x ∈ Icc floor (1:ℝ),
      |(impact x/x)*(x-a)-(impact D/D)*(D-a)| ≤ q*|x-D|)
    (hq : 0 ≤ q)
    (hW : ∀ z ∈ Icc floor (1:ℝ),
      |fittedARTransform fit z - (a/fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))/z| ≤ B_w)
    (hnum : ∀ z ∈ Icc floor (1:ℝ), |φ ⟨0,hl⟩-a/D+(D-z)*(Ψ z-(a/D)/z)| ≤ B_num) :
    let d := fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)
    let ei := |a| * e/floor^2
    let ew := Real.sqrt l * (floor^l)⁻¹ * e + tail
    ∀ z ∈ Icc floor (1:ℝ), |reconstructedStieltjes a impact (fit ⟨0,hl⟩) d
        (fittedARTransform fit z) z-reconstructedStieltjes a impact (φ ⟨0,hl⟩) D (Ψ z) z| ≤
      ((e+ei)+(e*B_w + (ew+ei/floor)))/m + B_num*(q*e)/m^2 := by
  intro d ei ew z hz
  let zeroLag : Fin l := ⟨0,hl⟩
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
  have hw : |fittedARTransform fit z-Ψ z| ≤ ew :=
    (abs_sub_le _ (fittedARTransform φ z) _).trans
      (add_le_add (fitted_ar_transform_error fit φ z _ e (by positivity)
        (ar_transform_weights_of_floor floor z hf hf1 hz.1) htaps) (hTail z hz))
  have hdz : |D-z| ≤ 1 := abs_le.mpr ⟨by linarith [hD.1,hz.2],by linarith [hD.2,hz.1]⟩
  have h := reconstructed_stieltjes_error a impact (fit zeroLag) (φ zeroLag) d D
    (fittedARTransform fit z) (Ψ z) z floor m e e ew ei (q*e) 1 B_w B_num
    hf hz.1 hm (hden _ hd) (hden _ hD) hV hrd hw hi
    ((hdenLip _ hd).trans (mul_le_mul_of_nonneg_left hrd hq)) hdz (hW z hz) (hnum z hz)
  simpa only [one_mul] using h


/-- Gaussian lag concentration controls both estimator failure and the final
ceiling policy on the same event. The deterministic reconstruction lemma
supplies the stipulated stability of the fitted estimator over the tap ball. -/
theorem gaussian_price_cut_confidence (n depth l : ℕ) (hl : 0 < l)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (c : ℕ → ℝ) (φ tail : EuclideanSpace ℝ (Fin l))
    (C r fNorm opNorm x m e a θ floor truth radius : ℝ) (impact : ℝ → ℝ)
    (hx : 0 < x) (hdepth : depth < n) (hld : l ≤ depth)
    (hf : 0 < fNorm) (hop : 0 < opNorm) (hθ : θ ≠ 0)
    (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hc : ∀ h, |c h| ≤ C*r^h)
    (hstat : ∀ h ∈ Finset.Icc 1 depth, ∀ i : Fin (n - h),
      S (lagStart i) (lagEnd i) = 2*c h-c (h-1)-c (h+1) ∧
      S (lagEnd i) (lagStart i) = 2*c h-c (h-1)-c (h+1))
    (h₂ : ∀ h ∈ Finset.Icc 1 depth, ∀ H :
      (CFC.sqrt S*sampleLagMatrix n h*CFC.sqrt S).IsHermitian,
      ∑ i, (H.eigenvalues i)^2 ≤ fNorm^2)
    (hmax : ∀ h ∈ Finset.Icc 1 depth, ∀ (H :
      (CFC.sqrt S*sampleLagMatrix n h*CFC.sqrt S).IsHermitian) i,
      |H.eigenvalues i| ≤ opNorm)
    (hthreshold : ∀ h ≤ l, let k := depth-h
      (∑ j ∈ Finset.range k, ((j : ℝ)+1))*(4*fNorm*Real.sqrt x+4*opNorm*x) +
        C*(((k : ℝ)+1)*r^(h+k)+(k : ℝ)*r^(h+k+1)) ≤ e)
    (hG : ∀ y, m*‖y‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) y, y⟫_ℝ)
    (htrue : lagVector l c = Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) φ + tail)
    (hfit : ∀ tap : EuclideanSpace ℝ (Fin l),
      ‖tap-φ‖ ≤ (Real.sqrt l*e+l*e*‖φ‖+‖tail‖)/(m-l*e) →
      ∃ est, priceCutFromFit hl tap a θ floor impact = some est ∧ |est-truth| ≤ radius) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    P.real {y | ¬ ∃ est, priceCutFromReturns n depth l hl y a θ floor impact = some est ∧
      |est-truth| ≤ radius} ≤ (Finset.Icc 1 depth).card*(2*Real.exp (-x)) := by
  dsimp only
  apply price_cut_failure_of_covariance_event n depth l hl _ c φ tail m e a θ floor truth radius _
    impact hθ he hm hG htrue _ hfit
  refine (measureReal_mono ?_).trans
    (record_covariance_failure n depth S hS c C r fNorm opNorm x hx hdepth hf hop hc hstat h₂ hmax)
  rintro y ⟨h,hh,hy⟩
  exact ⟨h,hh.trans hld,(hthreshold h hh).trans_lt hy⟩


section GaussianPerturbations

open scoped Matrix.Norms.L2Operator

private def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

private theorem frobSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobSq Aᵀ = frobSq A := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobSq_left_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A*B) ≤ ‖A‖^2*frobSq B := by
  have hc (j : Fin n) : ∑ i, ((A*B) i j)^2 ≤ ‖A‖^2 * ∑ i, (B i j)^2 := by
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => B i j)
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
    simpa only [x, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  unfold frobSq
  rw [Finset.sum_comm (f := fun i j => ((A*B) i j)^2),
    Finset.sum_comm (f := fun i j => (B i j)^2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hc j

private theorem frobSq_right_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A*B) ≤ ‖B‖^2*frobSq A := by
  have h := frobSq_left_mul Bᵀ Aᵀ
  rw [← Matrix.transpose_mul, frobSq_transpose, frobSq_transpose] at h
  have he : Bᵀ = Bᴴ := by ext i j; simp
  simpa only [he, Matrix.l2_opNorm_conjTranspose] using h

private theorem quadratic_sandwich {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ ((A*S*star A)*ᵥx) = (star A *ᵥ x) ⬝ᵥ (S*ᵥ (star A*ᵥx)) := by
  have hA : star A = Aᵀ := by ext i j; simp
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hAx : x ᵥ* A = star A *ᵥ x := by rw [hA, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [Matrix.dotProduct_mulVec, hAx]

/-- The whitening transform is bounded by the lower covariance band. -/
theorem whitening_operator_bound {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ) (hm : 0 < m)
    (hS : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (S*ᵥx))
    (hI : A*S*star A = 1) :
    ‖A‖ ≤ (Real.sqrt m)⁻¹ := by
  have hstar : ‖star A‖ ≤ (Real.sqrt m)⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (star A) x
    have h := hS (star A*ᵥ (fun i => x i))
    rw [← quadratic_sandwich, hI, Matrix.one_mulVec] at h
    have hy : m*‖y‖^2 ≤ ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simpa only [y, Matrix.ofLp_toEuclideanCLM, dotProduct, pow_two] using h
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two, ← pow_two, mul_pow, inv_pow, Real.sq_sqrt hm.le]
    exact (le_inv_mul_iff₀ hm).2 (by simpa [mul_comm] using hy)
  simpa only [norm_star] using hstar

/-- The finite-record Gaussian KL bound from two quadratic covariance bands
and their entrywise squared difference. -/
theorem gaussian_kl_of_frobenius_gap (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hSl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (S*ᵥx))
    (hSu : ∀ x : Fin n → ℝ, x ⬝ᵥ (S*ᵥx) ≤ M*(∑ i, (x i)^2))
    (hTl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (T*ᵥx))
    (hgap : (∑ i, ∑ j, (T i j-S i j)^2) ≤ 2*(m/M)*m^2) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
      (multivariateGaussian 0 S) ≤ 1 := by
  apply gaussian_whitened_unit_kl n S T hS hT (m/M) (div_pos hm hM)
  intro A v _ hI hD
  constructor
  · intro i
    let x : Fin n → ℝ := Pi.single i 1
    have hLo := hTl (star A*ᵥx)
    have hHi := hSu (star A*ᵥx)
    rw [← quadratic_sandwich, hD] at hLo
    rw [← quadratic_sandwich, hI] at hHi
    have h₁ : m*(∑ j, (star A*ᵥx) j^2) ≤ (v i : ℝ) := by
      simpa [x, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, ite_mul] using hLo
    have h₂ : 1 ≤ M*(∑ j, (star A*ᵥx) j^2) := by
      simpa [x, dotProduct, Pi.single_apply, mul_ite, ite_mul, Matrix.one_mulVec] using hHi
    apply (div_le_iff₀ hM).2
    have hlow := mul_le_mul_of_nonneg_left h₂ hm.le
    have hhigh := mul_le_mul_of_nonneg_right h₁ hM.le
    nlinarith only [hlow, hhigh]
  · have hgap' : frobSq (T-S) ≤ 2*(m/M)*m^2 := by simpa [frobSq] using hgap
    have hA := whitening_operator_bound A S m hm hSl hI
    have hA2 : ‖A‖^2 ≤ m⁻¹ := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hA 2
      simpa [inv_pow, Real.sq_sqrt hm.le] using h
    have hid : A*(T-S)*star A = Matrix.diagonal (fun i => (v i : ℝ)-1) := by
      rw [mul_sub, sub_mul, hD, hI, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    have hf : frobSq (Matrix.diagonal (fun i => (v i : ℝ)-1)) =
        ∑ i, ((v i : ℝ)-1)^2 := by
      unfold frobSq
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Matrix.diagonal_apply_ne _ (Ne.symm h)]
      · simp
    rw [← hf, ← hid]
    calc
      _ ≤ ‖star A‖^2*frobSq (A*(T-S)) := frobSq_right_mul _ _
      _ ≤ ‖A‖^2*(‖A‖^2*frobSq (T-S)) := by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_left (frobSq_left_mul A _) (sq_nonneg _)
      _ ≤ m⁻¹*(m⁻¹*(2*(m/M)*m^2)) := by
        exact mul_le_mul hA2 (mul_le_mul hA2 hgap' (frobSq_nonneg _) (by positivity))
          (mul_nonneg (sq_nonneg _) (frobSq_nonneg _)) (by positivity)
      _ = _ := by field_simp [hm.ne']

end GaussianPerturbations


/-- The geometric AR tail for a transform evaluated above the memory bound. -/
theorem ar_transform_geometric_tail (φ : ℕ → ℝ) (n : ℕ) (C r z : ℝ)
    (hr : 0 ≤ r) (hz : r < z)
    (hφ : ∀ j, |φ j| ≤ C*r^j) :
    |∑' j : ℕ, φ (n+j) / z^(n+j+1)| ≤ C/z*(r/z)^n/(1-r/z) := by
  have hz0 : 0 < z := hr.trans_lt hz
  have hq0 : 0 ≤ r/z := div_nonneg hr hz0.le
  have hq1 : r/z < 1 := (div_lt_one hz0).2 hz
  have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left (C/z*(r/z)^n)
  have hentry (j : ℕ) : ‖φ (n+j)/z^(n+j+1)‖ ≤ (C/z*(r/z)^n)*(r/z)^j := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hz0 _)]
    calc
      _ ≤ C*r^(n+j)/z^(n+j+1) :=
        div_le_div_of_nonneg_right (hφ (n+j)) (pow_nonneg hz0.le _)
      _ = _ := by
        rw [pow_succ, pow_add r n j, pow_add z n j, div_pow, div_pow]
        field_simp [hz0.ne']
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hentry hs)).trans ?_
  calc
    _ ≤ ∑' j : ℕ, (C/z*(r/z)^n)*(r/z)^j :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hentry hs).tsum_le_tsum hentry hs
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv (C/z*(r/z)^n)]

/-- Exact return-covariance sections give the mean of each sampled lag in
the Gaussian concentration lemma. -/
theorem observed_section_sample_lag_means (n : ℕ) (γ : ℤ → ℝ) (σ : ℝ)
    (heven : ∀ k, γ (-k) = γ k) (h : ℕ) (hpos : 0 < h) (i : Fin (n-h)) :
    let S := Paper1Revision27.covarianceSection n (observedReturnCovariance γ σ)
    let c := fun k : ℕ => γ k
    S (lagStart i) (lagEnd i) = 2*c h-c (h-1)-c (h+1) ∧
      S (lagEnd i) (lagStart i) = 2*c h-c (h-1)-c (h+1) := by
  intro S c
  have ha : ((lagStart i : Fin n).val : ℤ) - (lagEnd i : Fin n).val = -(h : ℤ) := by
    unfold lagStart lagEnd
    simp
  have hb : ((lagEnd i : Fin n).val : ℤ) - (lagStart i : Fin n).val = (h : ℤ) := by omega
  have hd : observedReturnCovariance γ σ (h : ℤ) = 2*c h-c (h-1)-c (h+1) := by
    have hn : (h : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hs : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by omega
    simp only [observedReturnCovariance, hn, ite_false, zero_add, c, Nat.cast_add, Nat.cast_one, hs]
    ring
  exact ⟨by simpa only [S, Paper1Revision27.covarianceSection, ha, observed_return_covariance_even γ σ heven] using hd,
    by simpa only [S, Paper1Revision27.covarianceSection, hb] using hd⟩


/-- Embed a finite signed direction into positive models. Their common
effective mass is preserved, and each is within the direction's total
variation of the reference model. -/
theorem nearby_equal_mass_alternatives {I : Type*} (support : Finset I)
    (base δ : I → ℝ) (mass : ℝ) (hmass : 0 < mass)
    (hbase : ∀ i ∈ support, 0 ≤ base i)
    (hMass : (∑ i ∈ support, base i) = mass)
    (hzero : (∑ i ∈ support, δ i) = 0)
    (hsmall : (∑ i ∈ support, |δ i|) ≤ 2*mass) :
    ∃ left right : I → ℝ,
      (∀ i ∈ support, 0 ≤ left i ∧ 0 ≤ right i) ∧
      (∑ i ∈ support, left i) = mass ∧ (∑ i ∈ support, right i) = mass ∧
      (∀ i, left i-right i = δ i) ∧
      (∑ i ∈ support, |left i-base i|) ≤ ∑ i ∈ support, |δ i| ∧
      (∑ i ∈ support, |right i-base i|) ≤ ∑ i ∈ support, |δ i| := by
  let p := fun i => max (δ i) 0
  let q := fun i => max (-δ i) 0
  have hpart (i : I) : p i-q i = δ i ∧ p i+q i = |δ i| := by
    rcases le_total 0 (δ i) with h | h
    · simp [p,q,max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
    · simp [p,q,max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  have heq : (∑ i ∈ support, p i) = ∑ i ∈ support, q i := by
    have h := hzero
    simp_rw [← fun i => (hpart i).1, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  let u := ∑ i ∈ support, p i
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have htv : (∑ i ∈ support, |δ i|) = 2*u := by
    simp_rw [← fun i => (hpart i).2, Finset.sum_add_distrib, ← heq]
    simp only [u, two_mul]
  have hul : u ≤ mass := by linarith
  let scale := 1-u/mass
  have hscale : 0 ≤ scale := sub_nonneg.mpr ((div_le_one hmass).2 hul)
  have hs : scale*mass + u = mass := by
    dsimp only [scale]
    field_simp [hmass.ne']
    ring
  have hnear (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hvsum : ∑ i ∈ support, v i = u) :
      (∑ i ∈ support, |scale*base i+v i-base i|) ≤ ∑ i ∈ support, |δ i| := by
    calc
      _ ≤ ∑ i ∈ support, ((u/mass)*base i+v i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show scale*base i+v i-base i = -((u/mass)*base i)+v i by dsimp [scale]; ring]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hu hmass.le) (hbase i hi)),
            abs_of_nonneg (hv i)])
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMass, hvsum, htv, div_mul_cancel₀ _ hmass.ne']
        ring
  have hq : ∑ i ∈ support, q i = u := heq.symm
  refine ⟨fun i => scale*base i+p i, fun i => scale*base i+q i, ?_, ?_, ?_, ?_,
    hnear p (fun _ => le_max_right _ _) rfl, hnear q (fun _ => le_max_right _ _) hq⟩
  · intro i hi
    exact ⟨add_nonneg (mul_nonneg hscale (hbase i hi)) (le_max_right _ _),
      add_nonneg (mul_nonneg hscale (hbase i hi)) (le_max_right _ _)⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMass, hs]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMass, hq, hs]
  · intro i
    linarith [(hpart i).1]


/-- An exact last-sign-change search succeeds once a grid point on the
principal branch is nonpositive and the right endpoint is positive. Every
zero in the selected cell is then between that grid point and any certified
upper bound for zeros on the branch. -/
theorem final_grid_bracket_certified (N : ℕ) (F : ℝ → ℝ) (grid : ℕ → ℝ)
    (zlo zhi : ℝ) (hgrid : Monotone grid) (hpos : 0 < F (grid N))
    (hcont : ContinuousOn F (Icc (grid 0) (grid N)))
    (hleft : ∃ i ≤ N, zlo ≤ grid i ∧ F (grid i) ≤ 0)
    (hupper : ∀ z ∈ Icc zlo (grid N), F z = 0 → z ≤ zhi) :
    ∃ j < N, zlo ≤ grid j ∧ F (grid j) ≤ 0 ∧ 0 < F (grid (j+1)) ∧
      (∀ k ≤ N, F (grid k) ≤ 0 → k ≤ j) ∧
      (∃ x ∈ Icc (grid j) (grid (j+1)), F x = 0) ∧
      (∀ x ∈ Icc (grid j) (grid (j+1)), F x = 0 → x ∈ Icc zlo zhi) := by
  classical
  let s := (Finset.range (N+1)).filter (fun i => F (grid i) ≤ 0)
  obtain ⟨i,hi,hilo,his⟩ := hleft
  have hsi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),his⟩
  let j := s.max' ⟨i,hsi⟩
  have hj : j ∈ s := Finset.max'_mem _ _
  obtain ⟨hjn,hj'⟩ := Finset.mem_filter.mp hj
  have hmax (k : ℕ) (hk : k ≤ N) (hv : F (grid k) ≤ 0) : k ≤ j :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩)
  have hjlt : j < N := by
    have hjN := Finset.mem_range.mp hjn
    by_contra! hn
    have he : j = N := by omega
    rw [he] at hj'
    exact (not_le_of_gt hpos) hj'
  have hnext : 0 < F (grid (j+1)) := by
    by_contra! hn
    have := hmax (j+1) (by omega) hn
    omega
  have hlow : zlo ≤ grid j := hilo.trans (hgrid (hmax i hi his))
  refine ⟨j,hjlt,hlow,hj',hnext,hmax,?_,?_⟩
  · have hc : ContinuousOn F (Icc (grid j) (grid (j+1))) := hcont.mono
      (Icc_subset_Icc (hgrid (Nat.zero_le _)) (hgrid (by omega)))
    exact intermediate_value_Icc (hgrid (Nat.le_succ _)) hc ⟨hj',hnext.le⟩
  · intro x hx hzero
    have hxlo := hlow.trans hx.1
    exact ⟨hxlo,hupper x ⟨hxlo,hx.2.trans (hgrid (by omega))⟩ hzero⟩


/-- A small full lag-space perturbation gives unit KL for the actual
Toeplitz Gaussian records. This is the finite-record statistical step
after producing a signed direction with controlled lag norm. -/
theorem gaussian_toeplitz_kl_of_lag_gap (n : ℕ) (γ η : ℤ → ℝ) (m M : ℝ)
    (hm : 0 < m) (hM : 0 < M)
    (hs : Summable (fun k => (η k-γ k)^2))
    (hgap : (n : ℝ)*(∑' k : ℤ, (η k-γ k)^2) ≤ 2*(m/M)*m^2)
    (hS : (Paper1Revision27.covarianceSection n γ).PosDef)
    (hT : (Paper1Revision27.covarianceSection n η).PosDef)
    (hSl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤
      x ⬝ᵥ (Paper1Revision27.covarianceSection n γ*ᵥx))
    (hSu : ∀ x : Fin n → ℝ, x ⬝ᵥ (Paper1Revision27.covarianceSection n γ*ᵥx) ≤
      M*(∑ i, (x i)^2))
    (hTl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤
      x ⬝ᵥ (Paper1Revision27.covarianceSection n η*ᵥx)) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Paper1Revision27.covarianceSection n η))
      (multivariateGaussian 0 (Paper1Revision27.covarianceSection n γ)) ≤ 1 := by
  apply gaussian_kl_of_frobenius_gap n _ _ hS hT m M hm hM hSl hSu hTl
  exact (toeplitz_section_frobenius_bound n (fun k => η k-γ k) hs).trans hgap

/-- With a fixed innovation variance and stable feedback, the spectral
perturbation is pointwise Lipschitz in the AR symbol. -/
theorem stable_price_spectral_difference (P Q : ℂ) (σ m : ℝ) (hm : 0 < m)
    (hσ : 0 ≤ σ) (hP : ‖P‖ ≤ 1-m) (hQ : ‖Q‖ ≤ 1-m) :
    |σ/‖1-P‖^2-σ/‖1-Q‖^2| ≤ 4*σ*‖P-Q‖/m^4 := by
  let a := ‖(1:ℂ)-P‖
  let b := ‖(1:ℂ)-Q‖
  have ha : m ≤ a := by
    have hp := norm_add_le ((1:ℂ)-P) P
    rw [sub_add_cancel, norm_one] at hp
    linarith
  have hb : m ≤ b := by
    have hp := norm_add_le ((1:ℂ)-Q) Q
    rw [sub_add_cancel, norm_one] at hp
    linarith
  have ha0 := hm.trans_le ha
  have hb0 := hm.trans_le hb
  have hab : a+b ≤ 4 := by
    have hp := norm_sub_le (1:ℂ) P
    have hq := norm_sub_le (1:ℂ) Q
    rw [norm_one] at hp hq
    linarith
  have habd : |a-b| ≤ ‖P-Q‖ := by
    have h := abs_norm_sub_norm_le ((1:ℂ)-P) ((1:ℂ)-Q)
    rw [show (1:ℂ)-P-(1-Q) = -(P-Q) by ring, norm_neg] at h
    exact h
  have hnum : σ*|b^2-a^2| ≤ 4*σ*‖P-Q‖ := by
    rw [show b^2-a^2 = (b-a)*(b+a) by ring, abs_mul, abs_sub_comm b a,
      abs_of_pos (add_pos hb0 ha0)]
    have hh := mul_le_mul habd (by linarith : b+a ≤ 4) (by positivity) (norm_nonneg (P-Q))
    have hh' := mul_le_mul_of_nonneg_left hh hσ
    linarith only [hh', show σ*(‖P-Q‖*4) = 4*σ*‖P-Q‖ by ring]
  change |σ/a^2-σ/b^2| ≤ _
  rw [show σ/a^2-σ/b^2 = (σ*(b^2-a^2))/(a^2*b^2) by field_simp [ha0.ne',hb0.ne'],
    abs_div, abs_mul, abs_of_nonneg hσ, abs_of_pos (by positivity : 0 < a^2*b^2)]
  apply div_le_div₀ (by positivity) hnum (by positivity)
  have h := mul_le_mul (pow_le_pow_left₀ hm.le ha 2) (pow_le_pow_left₀ hm.le hb 2)
    (sq_nonneg m) (sq_nonneg a)
  simpa only [← pow_add] using h


/-- Transform radius obtained by propagating the Euclidean fit error. -/
noncomputable def reconstructionRadius (l : ℕ)
    (a floor e tail m q B_w B_num : ℝ) : ℝ :=
  let ei := |a| * e/floor^2
  let ew := Real.sqrt l*(floor^l)⁻¹*e+tail
  ((e+ei)+(e*B_w+(ew+ei/floor)))/m + B_num*(q*e)/m^2

/-- The exact-real price estimator needs only a single tap-error event
under the explicit population branch, tail, and reconstruction margins. -/
theorem price_cut_fit_from_tap_event {l : ℕ} (hl : 0 < l)
    (fit φ : EuclideanSpace ℝ (Fin l)) (impact Ψ pop : ℝ → ℝ)
    (a θ floor D lo R w m q B_w B_num slope K L M e tail : ℝ)
    (hf : 0 < floor) (hfl : floor ≤ lo) (hD : D ∈ Icc floor 1)
    (hDroot : D = 1+a-φ ⟨0,hl⟩) (hfit : ‖fit-φ‖ ≤ e)
    (hθ : θ ≠ 0) (hm : 0 < m) (hq : 0 ≤ q) (hw : 0 < w)
    (hslope : 0 < slope) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hTail : ∀ z ∈ Icc floor (1:ℝ), |fittedARTransform φ z-Ψ z| ≤ tail)
    (hIdentity : ∀ z ∈ Icc floor (1:ℝ),
      pop z = reconstructedStieltjes a impact (φ ⟨0,hl⟩) D (Ψ z) z)
    (hden : ∀ x ∈ Icc floor (1:ℝ), m ≤ (impact x/x)*(x-a))
    (hdenLip : ∀ x ∈ Icc floor (1:ℝ),
      |(impact x/x)*(x-a)-(impact D/D)*(D-a)| ≤ q*|x-D|)
    (hW : ∀ z ∈ Icc floor (1:ℝ),
      |fittedARTransform fit z - (a/fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))/z| ≤ B_w)
    (hnum : ∀ z ∈ Icc floor (1:ℝ), |φ ⟨0,hl⟩-a/D+(D-z)*(Ψ z-(a/D)/z)| ≤ B_num)
    (hImpact : ContinuousOn impact (Icc lo 1))
    (hKbound : ∀ z ∈ Icc lo (1:ℝ), |θ*impact z| ≤ K)
    (hR : R ∈ Icc lo 1) (hpopRoot : R-1+θ*impact R*pop R = 0)
    (hmono : ∀ x ∈ Icc lo (1:ℝ), ∀ z ∈ Icc lo (1:ℝ), x ≤ z →
      slope*(z-x) ≤ (z-1+θ*impact z*pop z)-(x-1+θ*impact x*pop x))
    (hpositive : ∀ z ∈ Icc floor (1:ℝ), 2*w ≤ pop z)
    (hM : |pop 1| ≤ M)
    (hLip : ∀ z ∈ Icc floor (1:ℝ), |pop z-pop R| ≤ L*|z-R|) :
    let E := reconstructionRadius l a floor e tail m q B_w B_num
    let Δ := 2*(K*E)/slope
    E ≤ w → lo ≤ R-Δ → R+Δ ≤ 1 →
    ∃ est, priceCutFromFit hl fit a θ floor impact = some est ∧
      |est-priceCutBudget a R (pop 1) (pop R)| ≤
        (|a| * Δ/floor^2)*((M+E)/w)+(1+|a|/floor)*(E/w+M*(E+L*Δ)/w^2) := by
  intro E Δ hsmall hleft hright
  have ht := uniform_reconstruction_from_taps hl fit φ a floor D e tail m q B_w B_num
    impact Ψ hf (hfl.trans (hR.1.trans hR.2)) hD hDroot hfit hTail hm hden hdenLip hq hW hnum
  have hs (z : ℝ) (hz : z ∈ Icc floor (1:ℝ)) :
      |reconstructedStieltjes a impact (fit ⟨0,hl⟩)
        (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) (fittedARTransform fit z) z-pop z| ≤ E := by
    rw [hIdentity z hz]
    exact ht z hz
  have hE : 0 ≤ E := (abs_nonneg _).trans (hs D hD)
  have hc : ContinuousOn (fun z => z-1+θ*impact z*
      reconstructedStieltjes a impact (fit ⟨0,hl⟩)
        (fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)) (fittedARTransform fit z) z) (Icc lo 1) := by
    intro z hz
    have hz0 : z ≠ 0 := (hf.trans_le (hfl.trans hz.1)).ne'
    have hAR : ContinuousOn (fittedARTransform fit) (Icc lo 1) := by
      unfold fittedARTransform
      refine continuousOn_finsetSum _ (fun j _ => ?_)
      intro t ht
      exact continuousWithinAt_const.mul ((continuousWithinAt_id.pow _).inv₀
        (pow_ne_zero _ (hf.trans_le (hfl.trans ht.1)).ne'))
    let d := fittedDealerRoot a floor 1 (fit ⟨0,hl⟩)
    have hdiv : ContinuousWithinAt (fun t : ℝ => (a/d)/t) (Icc lo 1) z :=
      continuousWithinAt_const.div continuousWithinAt_id hz0
    have hsub : ContinuousWithinAt (fun t : ℝ => d-t) (Icc lo 1) z :=
      continuousWithinAt_const.sub continuousWithinAt_id
    have hprod := hsub.mul ((hAR z hz).sub hdiv)
    have hnum' : ContinuousWithinAt
        (fun t => fit ⟨0,hl⟩-a/d+(d-t)*(fittedARTransform fit t-(a/d)/t)) (Icc lo 1) z :=
      continuousWithinAt_const.add hprod
    unfold reconstructedStieltjes
    exact (continuousWithinAt_id.sub continuousWithinAt_const).add
      ((continuousWithinAt_const.mul (hImpact z hz)).mul (hnum'.div_const _))
  have hcoef : |1-a/R| ≤ 1+|a|/floor := by
    have hRf := hfl.trans hR.1
    have hj := norm_sub_le (1:ℝ) (a/R)
    rw [norm_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (hf.trans_le hRf)] at hj
    exact hj.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hf hRf))
  exact price_cut_from_fit_certified hl fit a θ floor lo R slope (K*E) E w M ((M+E)/w) L
    impact pop hθ hf hfl hR hslope (mul_nonneg hK hE) hleft hright hpopRoot hmono hc hs
    (fun z hz => mul_le_mul_of_nonneg_right (hKbound z hz) hE) hpositive hw hsmall hM
    le_rfl hcoef hLip hL


/-- The logarithmic horizon yields exactly the extrapolation exponent in
the paper. The depth bounds are the defining inequalities for the ceiling. -/
theorem logarithmic_horizon_extrapolation (T r b : ℝ) (l : ℕ)
    (hT : 1 ≤ T) (hr : 0 < r) (hrb : r < b) (hb : b < 1)
    (hlo : Real.log T/(-2*Real.log r) ≤ l)
    (hhi : (l : ℝ) ≤ Real.log T/(-2*Real.log r)+1) :
    let γ := Real.log (b/r)/Real.log (1/r)
    (r/b)^l ≤ T ^ (-γ/2) ∧
      (b^l)⁻¹ ≤ b⁻¹*T ^ ((1-γ)/2) := by
  intro γ
  have hb0 := hr.trans hrb
  have hlogr := Real.log_neg hr (hrb.trans hb)
  have hlogb := Real.log_neg hb0 hb
  have hlogratio : Real.log (r/b) = Real.log r-Real.log b := Real.log_div hr.ne' hb0.ne'
  have hgamma : γ = (Real.log b-Real.log r)/(-Real.log r) := by
    unfold γ
    rw [Real.log_div hb0.ne' hr.ne', Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub]
  have hneg : Real.log (r/b) ≤ 0 :=
    Real.log_nonpos (div_pos hr hb0).le ((div_le_one hb0).2 hrb.le)
  have heq₁ : (Real.log T/(-2*Real.log r))*Real.log (r/b) = (-γ/2)*Real.log T := by
    rw [hgamma, hlogratio]
    field_simp [hlogr.ne']
    ring
  have hconj : 1-γ = Real.log b/Real.log r := by
    rw [hgamma, div_neg, sub_neg_eq_add, sub_div, div_self hlogr.ne]
    ring
  have heq₂ : (Real.log T/(-2*Real.log r)+1)*(-Real.log b) =
      -Real.log b+((1-γ)/2)*Real.log T := by
    rw [hconj, div_eq_mul_inv (Real.log T), div_eq_mul_inv (Real.log b)]
    rw [mul_inv, inv_neg]
    ring
  have hl₁ : (l : ℝ)*Real.log (r/b) ≤ (-γ/2)*Real.log T := by
    rw [← heq₁]
    exact mul_le_mul_of_nonpos_right hlo hneg
  have hl₂ : (l : ℝ)*(-Real.log b) ≤ -Real.log b+((1-γ)/2)*Real.log T := by
    rw [← heq₂]
    exact mul_le_mul_of_nonneg_right hhi (neg_nonneg.mpr hlogb.le)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  constructor
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hr hb0), Real.rpow_def_of_pos hT0]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hl₁)
  · have hbInv : b⁻¹ = Real.exp (-Real.log b) := by rw [Real.exp_neg, Real.exp_log hb0]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, ← Real.exp_neg, hbInv,
      Real.rpow_def_of_pos hT0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hl₂])



section LagNorms

open scoped Matrix.Norms.L2Operator

/-- The exact sampled lag has the Rayleigh bound used by Gaussian
quadratic-form concentration. -/
theorem sample_lag_quadratic_bound (n h : ℕ) (hh : h < n) (y : Fin n → ℝ) :
    |y ⬝ᵥ (sampleLagMatrix n h*ᵥy)| ≤ (∑ i, (y i)^2)/((n-h : ℕ) : ℝ) := by
  have h0 : 0 < ((n-h : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hh
  rw [sample_lag_matrix_evaluation n h hh, abs_div, abs_of_pos h0]
  apply div_le_div_of_nonneg_right _ h0.le
  have hstart : Function.Injective (@lagStart n h) := by
    intro i j he
    apply Fin.ext
    exact congrArg (fun k : Fin n => k.val) he
  have hend : Function.Injective (@lagEnd n h) := by
    intro i j e
    have h' := congrArg Fin.val e
    change i.val+h = j.val+h at h'
    exact Fin.ext (Nat.add_right_cancel h')
  have hs (g : Fin (n-h) → Fin n) (hg : Function.Injective g) :
      (∑ i, (y (g i))^2) ≤ ∑ i, (y i)^2 := by
    classical
    calc
      _ = ∑ i ∈ Finset.univ.image g, (y i)^2 :=
        (Finset.sum_image (f := fun i => (y i)^2) (fun i _ j _ he => hg he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sq_nonneg (y i))
  have hp (u v : ℝ) : |u*v| ≤ (u^2+v^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|u|-|v|), sq_abs u, sq_abs v]
  calc
    _ ≤ ∑ i : Fin (n-h), |y (lagStart i)*y (lagEnd i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n-h), ((y (lagStart i))^2+(y (lagEnd i))^2)/2 :=
      Finset.sum_le_sum fun _ _ => hp _ _
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [hs _ hstart, hs _ hend]

private theorem frobSq_hermitian_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : frobSq A = ∑ i, (hA.eigenvalues i)^2 := by
  have hh : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  calc
    _ = (A^2).trace := by
      unfold frobSq Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two, Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [show A j i = A i j from congrFun (congrFun hh i) j, pow_two]
    _ = _ := by
      let U := hA.eigenvectorUnitary
      let D := Matrix.diagonal hA.eigenvalues
      have hdiag : A = Unitary.conjStarAlgAut ℝ _ U D := by
        simpa [U,D,Function.comp_def] using hA.spectral_theorem
      conv_lhs => rw [hdiag]
      rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
      rfl

/-- Whitening a sample-lag matrix multiplies its Frobenius norm bound by
the covariance operator bound. -/
theorem whitened_lag_frobenius_bound (n h : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (K : ℝ) (hK : ‖S‖ ≤ K)
    (H : (CFC.sqrt S*sampleLagMatrix n h*CFC.sqrt S).IsHermitian) :
    ∑ i, (H.eigenvalues i)^2 ≤ K^2 * (∑ i, ∑ j, (sampleLagMatrix n h i j)^2) := by
  let C := CFC.sqrt S
  let A := sampleLagMatrix n h
  have hC : C.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hCS : ‖C‖^2 = ‖S‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hC.eq,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  rw [← frobSq_hermitian_eigen _ H]
  change frobSq (C*A*C) ≤ K^2*frobSq A
  calc
    _ ≤ ‖C‖^2*frobSq (C*A) := frobSq_right_mul _ _
    _ ≤ ‖C‖^2*(‖C‖^2*frobSq A) :=
      mul_le_mul_of_nonneg_left (frobSq_left_mul _ _) (sq_nonneg _)
    _ = ‖S‖^2*frobSq A := by rw [hCS]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hK 2) (frobSq_nonneg _)


/-- The two disjoint oriented lag diagonals give the exact Frobenius energy. -/
theorem sample_lag_frobenius_exact (n h : ℕ) (hp : 0 < h) (hn : h < n) :
    (∑ i, ∑ j, (sampleLagMatrix n h i j)^2) = 1/(2*((n-h : ℕ):ℝ)) := by
  classical
  let u : ℝ := 1/(2*((n-h : ℕ):ℝ))
  let e : Bool × Fin (n-h) → Fin n × Fin n := fun (b,k) =>
    if b then (lagStart k,lagEnd k) else (lagEnd k,lagStart k)
  have he : Function.Injective e := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hEq
    have e₁ := congrArg (fun x : Fin n × Fin n => x.1.val) hEq
    have e₂ := congrArg (fun x : Fin n × Fin n => x.2.val) hEq
    cases b <;> cases c
    · have hfin : i=j := Fin.ext (by simpa [e,lagStart,lagEnd] using e₂)
      simp [hfin]
    · simp [e, lagStart, lagEnd] at e₁ e₂
      omega
    · simp [e, lagStart, lagEnd] at e₁ e₂
      omega
    · have hfin : i=j := Fin.ext (by simpa [e,lagStart,lagEnd] using e₁)
      simp [hfin]
  have hentry (p : Fin n × Fin n) :
      sampleLagMatrix n h p.1 p.2 = ∑ k : Bool × Fin (n-h), if e k = p then u else 0 := by
    rcases p with ⟨i,j⟩
    rw [Fintype.sum_prod_type]
    simp only [sampleLagMatrix, Matrix.sum_apply, Matrix.add_apply]
    simp [e, Matrix.single, Finset.sum_add_distrib, u]
  have hsq (p : Fin n × Fin n) :
      (sampleLagMatrix n h p.1 p.2)^2 =
        ∑ k : Bool × Fin (n-h), if e k = p then u^2 else 0 := by
    rw [hentry]
    by_cases hmem : ∃ k, e k = p
    · obtain ⟨k,hk⟩ := hmem
      subst p
      have ha (j : Bool × Fin (n-h)) : e j = e k ↔ j=k := ⟨fun h => he h, congrArg e⟩
      simp [ha]
    · have hn' (j : Bool × Fin (n-h)) : e j ≠ p := fun hj => hmem ⟨j,hj⟩
      simp [hn']
  rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => (sampleLagMatrix n h p.1 p.2)^2)]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hterm (k : Bool × Fin (n-h)) :
      (∑ p : Fin n × Fin n, if e k = p then u^2 else 0) = u^2 := by simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h0 : ((n-h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  dsimp only [u]
  field_simp [h0]


/-- The covariance band yields the operator norm bound after whitening
the actual sampled-lag matrix. -/
theorem whitened_lag_operator_bound (n h : ℕ) (hn : h < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (K : ℝ) (hK : ‖S‖ ≤ K)
    (H : (CFC.sqrt S*sampleLagMatrix n h*CFC.sqrt S).IsHermitian) (i : Fin n) :
    |H.eigenvalues i| ≤ K/((n-h : ℕ):ℝ) := by
  let C := CFC.sqrt S
  let A := sampleLagMatrix n h
  let x := H.eigenvectorBasis i
  let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) C x
  have hC : C.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hstar : star C = C := hC.eq
  have hCS : ‖C‖^2 = ‖S‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hC.eq,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have hn0 : 0 ≤ ((n-h : ℕ):ℝ) := by positivity
  have hnorm : ‖y‖^2 ≤ K := by
    have hx : ‖x‖ = 1 := H.eigenvectorBasis.orthonormal.1 i
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).le_opNorm x
    rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (hCS.trans_le hK)
  have hquad := quadratic_sandwich C A (fun j => x j)
  rw [hstar] at hquad
  have heig : H.eigenvalues i = (fun j => x j) ⬝ᵥ ((C*A*C)*ᵥ (fun j => x j)) := by
    simpa [x,C,A] using H.eigenvalues_eq i
  rw [heig, hquad]
  have hy : (fun j => y j) = C*ᵥ (fun j => x j) := Matrix.ofLp_toEuclideanCLM _ _
  rw [← hy]
  exact (sample_lag_quadratic_bound n h hn (fun j => y j)).trans
    (div_le_div_of_nonneg_right ((EuclideanSpace.real_norm_sq_eq y).symm.trans_le hnorm) hn0)



/-- A common threshold at the largest sampled lag is valid for every
smaller positive lag. Both scales depend only on the covariance band
and the record lengths. -/
theorem gaussian_sample_lag_scales (n depth : ℕ) (hd : depth < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (K : ℝ) (hK : ‖S‖ ≤ K)
    (h : ℕ) (hh : h ∈ Finset.Icc 1 depth)
    (H : (CFC.sqrt S*sampleLagMatrix n h*CFC.sqrt S).IsHermitian) :
    (∑ i, (H.eigenvalues i)^2) ≤ (K/Real.sqrt (2*((n-depth : ℕ):ℝ)))^2 ∧
      ∀ i, |H.eigenvalues i| ≤ K/((n-depth : ℕ):ℝ) := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hh
  have ht := hhi.trans_lt hd
  have hpos : 0 < ((n-depth : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have hcomp : ((n-depth : ℕ):ℝ) ≤ ((n-h : ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hhi n
  constructor
  · have hf := whitened_lag_frobenius_bound n h S hS K hK H
    rw [sample_lag_frobenius_exact n h (by omega) ht] at hf
    refine hf.trans ?_
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ K^2*(1/(2*((n-depth : ℕ):ℝ))) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)) (sq_nonneg _)
      _ = _ := by ring
  · intro i
    exact (whitened_lag_operator_bound n h ht S hS K hK H i).trans
      (div_le_div_of_nonneg_left ((norm_nonneg _).trans hK) hpos hcomp)



/-- The observed-return confidence bound with the Gaussian scales computed
from the covariance band, and the lag means fixed by the observation law. -/
theorem observed_price_cut_confidence (n depth l : ℕ) (hl : 0 < l)
    (γ : ℤ → ℝ) (σF K C r x m e a θ floor truth radius : ℝ)
    (φ tail : EuclideanSpace ℝ (Fin l)) (impact : ℝ → ℝ)
    (heven : ∀ k, γ (-k) = γ k)
    (hx : 0 < x) (hdepth : depth < n) (hld : l ≤ depth) (hK : 0 < K)
    (hθ : θ ≠ 0) (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hc : ∀ h : ℕ, |γ h| ≤ C*r^h)
    (hS : (Paper1Revision27.covarianceSection n (observedReturnCovariance γ σF)).PosSemidef)
    (hSnorm : ‖Paper1Revision27.covarianceSection n (observedReturnCovariance γ σF)‖ ≤ K)
    (hthreshold : ∀ h ≤ l, let k := depth-h
      let f := K/Real.sqrt (2*((n-depth : ℕ):ℝ))
      let b := K/((n-depth : ℕ):ℝ)
      (∑ j ∈ Finset.range k, ((j : ℝ)+1))*(4*f*Real.sqrt x+4*b*x) +
        C*(((k : ℝ)+1)*r^(h+k)+(k : ℝ)*r^(h+k+1)) ≤ e)
    (hG : ∀ y, m*‖y‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
      (lagGram l (fun k : ℕ => γ k)) y, y⟫_ℝ)
    (htrue : lagVector l (fun k : ℕ => γ k) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) φ + tail)
    (hfit : ∀ tap : EuclideanSpace ℝ (Fin l),
      ‖tap-φ‖ ≤ (Real.sqrt l*e+l*e*‖φ‖+‖tail‖)/(m-l*e) →
      ∃ est, priceCutFromFit hl tap a θ floor impact = some est ∧ |est-truth| ≤ radius) :
    let S := Paper1Revision27.covarianceSection n (observedReturnCovariance γ σF)
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    P.real {y | ¬ ∃ est, priceCutFromReturns n depth l hl y a θ floor impact = some est ∧
      |est-truth| ≤ radius} ≤ (Finset.Icc 1 depth).card*(2*Real.exp (-x)) := by
  intro S P
  have hpos : 0 < ((n-depth : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdepth
  exact gaussian_price_cut_confidence n depth l hl S hS (fun k : ℕ => γ k) φ tail
    C r (K/Real.sqrt (2*((n-depth : ℕ):ℝ))) (K/((n-depth : ℕ):ℝ)) x m e a θ floor truth
    radius impact hx hdepth hld (by positivity) (by positivity) hθ he hm hc
    (fun h hh i => observed_section_sample_lag_means n γ σF heven h
      (Finset.mem_Icc.mp hh).1 i)
    (fun h hh H => (gaussian_sample_lag_scales n depth hdepth S hS K hSnorm h hh H).1)
    (fun h hh H => (gaussian_sample_lag_scales n depth hdepth S hS K hSnorm h hh H).2)
    hthreshold hG htrue hfit

end LagNorms


/-- Balancing the Hardy noise term and the inner-contour bias gives the
harmonic-measure power. The bracket is the one obtained by rounding the
logarithmic contour degree to an integer. -/
theorem annulus_hardy_power_balance (R B δ h : ℝ) (n : ℕ) (hR : 0 < R)
    (hB : 0 < B) (hδ : 0 < δ) (hh : h ∈ Icc (0:ℝ) 1)
    (hlo : R*(δ/B) ≤ R^n) (hhi : R^n ≤ δ/B) :
    let p := R^(1-h)
    δ/p^n + B*(R/p)^n*(n : ℝ)^2 ≤
      (R^(h-1)+(n : ℝ)^2)*(B^(1-h)*δ^h) := by
  intro p
  have hf (s : ℝ) : (R^s)^n = (R^n)^s := by
    rw [← Real.rpow_mul_natCast hR.le, ← Real.rpow_natCast_mul hR.le, mul_comm]
  have hp : R/p = R^h := by
    change R/R^(1-h) = _
    conv_lhs => arg 1; rw [← Real.rpow_one R]
    rw [← Real.rpow_sub hR, sub_sub_cancel]
  have hratio : 0 < δ/B := div_pos hδ hB
  have hcast : B*(δ/B)^h = B^(1-h)*δ^h := by
    rw [Real.div_rpow hδ.le hB.le, Real.rpow_sub hB, Real.rpow_one]
    ring
  have hnoise : δ/p^n ≤ R^(h-1)*(B^(1-h)*δ^h) := by
    change δ/(R^(1-h))^n ≤ _
    rw [hf, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_sub]
    calc
      _ ≤ δ*(R*(δ/B))^(h-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith [hh.2])) hδ.le
      _ = _ := by
        rw [Real.mul_rpow hR.le hratio.le, Real.div_rpow hδ.le hB.le,
          div_eq_mul_inv (δ^(h-1)), ← Real.rpow_neg hB.le, neg_sub]
        rw [show δ*(R^(h-1)*(δ^(h-1)*B^(1-h))) =
          R^(h-1)*(B^(1-h)*(δ*δ^(h-1))) by ring]
        congr 2
        rw [mul_comm δ, ← Real.rpow_add_one hδ.ne', sub_add_cancel]
  have hbias : B*(R/p)^n*(n : ℝ)^2 ≤ (B^(1-h)*δ^h)*(n : ℝ)^2 := by
    rw [hp, hf, ← hcast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhi hh.1) hB.le)
      (sq_nonneg _)
  exact (add_le_add hnoise hbias).trans_eq (by ring)


/-- A single explicit lag-inversion radius dominates all the covariance
coordinates entering the fit. -/
theorem uniform_lag_inversion_radius (depth h : ℕ) (C r η : ℝ)
    (hd : h ≤ depth) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hη : 0 ≤ η) :
    let k := depth-h
    (∑ j ∈ Finset.range k, ((j : ℝ)+1))*η +
      C*(((k : ℝ)+1)*r^(h+k)+(k : ℝ)*r^(h+k+1)) ≤
    (depth : ℝ)^2*η + C*((2*(depth : ℝ)+1)*r^depth) := by
  intro k
  have hk : k ≤ depth := Nat.sub_le _ _
  have hsum : (∑ j ∈ Finset.range k, ((j : ℝ)+1)) ≤ (depth : ℝ)^2 := by
    have hk' : (k : ℝ) ≤ depth := by exact_mod_cast hk
    calc
      _ ≤ ∑ _ ∈ Finset.range k, (depth : ℝ) := Finset.sum_le_sum fun j hj => by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hk
      _ = (k : ℝ)*(depth : ℝ) := by simp
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hk' (by positivity)
  have hdk : h+k = depth := by dsimp [k]; omega
  have hrpow : r^(depth+1) ≤ r^depth := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr _) hr1
  have htail : ((k : ℝ)+1)*r^(h+k)+(k : ℝ)*r^(h+k+1) ≤
      (2*(depth : ℝ)+1)*r^depth := by
    rw [hdk]
    have hk' : (k : ℝ) ≤ depth := by exact_mod_cast hk
    calc
      _ ≤ ((k : ℝ)+1)*r^depth+(k : ℝ)*r^depth :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow (by positivity))
      _ = (2*(k : ℝ)+1)*r^depth := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr _)
  exact add_le_add (mul_le_mul_of_nonneg_right hsum hη) (mul_le_mul_of_nonneg_left htail hC)



/-- At logarithmic depth the finite transform propagates the tap rate with
the claimed logarithmic fourth power. The input is the tap envelope from
the normal-equation estimate at fixed confidence. -/
theorem fitted_transform_log_four_rate (T r b A C e : ℝ) (l : ℕ)
    (hT : 1 < T) (hr : 0 < r) (hrb : r < b) (hb : b < 1)
    (hA : 0 ≤ A) (he : 0 ≤ e)
    (hlo : Real.log T/(-2*Real.log r) ≤ l)
    (hhi : (l : ℝ) ≤ Real.log T/(-2*Real.log r)+1)
    (hdepth : Real.sqrt l ≤ A*(Real.log T)^(1/2:ℝ))
    (hfit : e ≤ C*(Real.log T)^(7/2:ℝ)*T^(-(1/2):ℝ)) :
    let γ := Real.log (b/r)/Real.log (1/r)
    Real.sqrt l*(b^l)⁻¹*e ≤
      (A*b⁻¹*C)*(Real.log T)^4*T^(-γ/2) := by
  intro γ
  have hb0 := hr.trans hrb
  have hlog := Real.log_pos hT
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hpow := (logarithmic_horizon_extrapolation T r b l hT.le hr hrb hb hlo hhi).2
  calc
    _ ≤ (A*(Real.log T)^(1/2:ℝ))*(b⁻¹*T^((1-γ)/2))*
        (C*(Real.log T)^(7/2:ℝ)*T^(-(1/2):ℝ)) :=
      mul_le_mul
        (mul_le_mul hdepth hpow (by positivity) (by positivity))
        hfit he (by positivity)
    _ = _ := by
      calc
        _ = (A*b⁻¹*C) * ((Real.log T)^(1/2:ℝ)*(Real.log T)^(7/2:ℝ)) *
            (T^((1-γ)/2)*T^(-(1/2):ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hlog, ← Real.rpow_add hT0,
            show (1/2:ℝ)+7/2=4 by norm_num,
            show (1-γ)/2+(-(1/2):ℝ) = -γ/2 by ring, Real.rpow_ofNat]


/-- The two-point lower bound follows directly from the lag discrepancy
and target gap of the two stationary Gaussian alternatives. -/
theorem gaussian_toeplitz_minimax_of_lag_gap (n : ℕ) (γ η : ℤ → ℝ) (m M : ℝ)
    (hm : 0 < m) (hM : 0 < M)
    (hs : Summable (fun k => (η k-γ k)^2))
    (hgap : (n : ℝ)*(∑' k : ℤ, (η k-γ k)^2) ≤ 2*(m/M)*m^2)
    (hS : (Paper1Revision27.covarianceSection n γ).PosDef)
    (hT : (Paper1Revision27.covarianceSection n η).PosDef)
    (hSl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤
      x ⬝ᵥ (Paper1Revision27.covarianceSection n γ*ᵥx))
    (hSu : ∀ x : Fin n → ℝ, x ⬝ᵥ (Paper1Revision27.covarianceSection n γ*ᵥx) ≤
      M*(∑ i, (x i)^2))
    (hTl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤
      x ⬝ᵥ (Paper1Revision27.covarianceSection n η*ᵥx))
    (est : EuclideanSpace ℝ (Fin n) → ℝ) (hest : Measurable est)
    (left right radius : ℝ) (hsep : 2*radius ≤ right-left) :
    1/12 ≤ max
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n η)).real {y | radius ≤ |est y-left|})
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n γ)).real {y | radius ≤ |est y-right|}) :=
  two_point_minimax_probability _ _ est hest left right radius hsep
    (gaussian_toeplitz_kl_of_lag_gap n γ η m M hm hM hs hgap hS hT hSl hSu hTl)


/-- Adding a common independent fundamental and mapping to prices preserves
the two-point testing conclusion at unit KL. -/
theorem common_fundamental_price_minimax {X F Y : Type*}
    [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace Y]
    (P Q : Measure X) (R : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (observe : X × F → Y) (ho : Measurable observe)
    (est : Y → ℝ) (he : Measurable est) (left right radius : ℝ)
    (hKL : klDiv P Q ≤ 1) (hs : 2*radius ≤ right-left) :
    1/12 ≤ max (((P.prod R).map observe).real {y | radius ≤ |est y-left|})
      (((Q.prod R).map observe).real {y | radius ≤ |est y-right|}) := by
  have h := Paper1Revision24.common_fundamental_observation_kl_le P Q R
    (ne_top_of_le_ne_top ENNReal.one_ne_top hKL) observe ho
  let _ : IsProbabilityMeasure ((P.prod R).map observe) :=
    ⟨by rw [Measure.map_apply ho MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure ((Q.prod R).map observe) :=
    ⟨by rw [Measure.map_apply ho MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact two_point_minimax_probability _ _ est he left right radius hs (h.trans hKL)



/-- Parseval identifies the squared full covariance lag discrepancy with
the squared error of the two continuous spectra. -/
theorem covariance_lag_gap_parseval (T : ℝ) [Fact (0 < T)] (γ η : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (hη : Summable (fun k => ‖η k‖)) :
    HasSum (fun k => (η k-γ k)^2)
      (∫ x, ‖covarianceFourier T η x-covarianceFourier T γ x‖^2 ∂AddCircle.haarAddCircle) := by
  let f := covarianceFourier T η - covarianceFourier T γ
  let u := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f
  have hcoef (k : ℤ) : fourierCoeff u k = ((η k-γ k : ℝ) : ℂ) := by
    rw [show fourierCoeff u k = fourierCoeff f k from fourierCoeff_toLp f k]
    change (∫ x, fourier (-k) x * (covarianceFourier T η x-covarianceFourier T γ x)
      ∂AddCircle.haarAddCircle) = _
    have hInt (a : C(AddCircle T, ℂ)) :
        Integrable (fun x => fourier (-k) x * a x) AddCircle.haarAddCircle :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    simp_rw [mul_sub]
    rw [integral_sub (hInt _) (hInt _), covariance_fourier_coefficient η hη,
      covariance_fourier_coefficient γ hγ, Complex.ofReal_sub]
  have hu (k : ℤ) : ‖fourierCoeff u k‖^2 = (η k-γ k)^2 := by
    rw [hcoef, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hInt : (∫ x, ‖u x‖^2 ∂AddCircle.haarAddCircle) =
      ∫ x, ‖covarianceFourier T η x-covarianceFourier T γ x‖^2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp AddCircle.haarAddCircle f (p := 2) (𝕜 := ℂ)]
      with x hx
    rw [show u x = f x from hx]
    rfl
  simpa only [hu,hInt] using hasSum_sq_fourierCoeff u


/-- The squared covariance-lag gap is bounded by the squared AR-tap gap
when the two models have a common innovation variance and stability margin. -/
theorem stable_price_lag_gap_control (T : ℝ) [Fact (0 < T)]
    (γ η δ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (hη : Summable (fun k => ‖η k‖))
    (hδ : Summable (fun k => ‖δ k‖))
    (P Q : AddCircle T → ℂ) (σ m : ℝ) (hm : 0 < m) (hσ : 0 ≤ σ)
    (hP : ∀ x, ‖P x‖ ≤ 1-m) (hQ : ∀ x, ‖Q x‖ ≤ 1-m)
    (hδeq : ∀ x, P x-Q x = covarianceFourier T δ x)
    (hγeq : ∀ x, covarianceFourier T γ x = ((σ/‖1-P x‖^2 : ℝ) : ℂ))
    (hηeq : ∀ x, covarianceFourier T η x = ((σ/‖1-Q x‖^2 : ℝ) : ℂ)) :
    (∑' k : ℤ, (η k-γ k)^2) ≤ (4*σ/m^4)^2 * ∑' k : ℤ, (δ k)^2 := by
  have hzero : covarianceFourier T (fun _ => 0) = 0 := by
    change (∑' k : ℤ, ((0 : ℝ) : ℂ) • (fourier k : C(AddCircle T, ℂ))) = 0
    simp
  have hparseδ := (covariance_lag_gap_parseval T (fun _ => 0) δ (by simp) hδ).tsum_eq
  simp only [sub_zero, hzero, ContinuousMap.zero_apply] at hparseδ
  rw [(covariance_lag_gap_parseval T γ η hγ hη).tsum_eq, hparseδ, ← integral_const_mul]
  have hInt (f : C(AddCircle T, ℂ)) :
      Integrable (fun x => ‖f x‖^2) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  apply integral_mono (hInt (covarianceFourier T η-covarianceFourier T γ))
    ((hInt (covarianceFourier T δ)).const_mul _)
  intro x
  change ‖covarianceFourier T η x-covarianceFourier T γ x‖^2 ≤
    (4*σ/m^4)^2 * ‖covarianceFourier T δ x‖^2
  rw [hγeq,hηeq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    ← hδeq, ← mul_pow, div_mul_eq_mul_div]
  exact pow_le_pow_left₀ (abs_nonneg _) (stable_price_spectral_difference (P x) (Q x)
    σ m hm hσ (hP x) (hQ x)) 2

end Paper1Revision32
