import PublicationRevision28
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import CurrentProofs.Paper1Pinsker
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ProbabilityTheory InnerProductSpace ENNReal NNReal Matrix MatrixOrder

namespace Paper1Revision29

/-- Absolute summability of taps and a common innovation norm give a
well-defined two-sided causal filter in L² at every date. -/
theorem innovation_filter_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (innov : ℤ → Lp ℝ 2 P) (ψ : ℕ → ℝ) (K : ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (hK : ∀ t, ‖innov t‖ ≤ K) (t : ℤ) :
    let term := fun j : ℕ => ψ j • innov (t - (j : ℤ))
    HasSum term (∑' j, term j) ∧
      (∀ᵐ ω ∂P, HasSum (fun j : ℕ => ψ j * innov (t - (j : ℤ)) ω)
        ((∑' j, term j : Lp ℝ 2 P) ω)) := by
  dsimp only
  let term := fun j : ℕ => ψ j • innov (t - (j : ℤ))
  have hb (j : ℕ) : ‖term j‖ ≤ ‖ψ j‖ * K := by
    rw [show ‖term j‖ = ‖ψ j‖ * ‖innov (t - (j : ℤ))‖ by exact norm_smul _ _]
    exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  have hn := (hψ.mul_right K).of_nonneg_of_le (fun j => norm_nonneg (term j)) hb
  refine ⟨hn.of_norm.hasSum, ?_⟩
  have he : ∑' j, ‖term j‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.2 hn
  have hs := Lp.hasSum_coeFn_tsum he
  have hc : ∀ᵐ ω ∂P, ∀ j : ℕ, term j ω = ψ j * innov (t - (j : ℤ)) ω := by
    rw [ae_all_iff]
    intro j
    exact Lp.coeFn_smul _ _
  filter_upwards [hs, hc] with ω hsω hcω
  simpa only [hcω] using hsω

/-- Inner products of the limiting filter agree with the absolutely
convergent covariance convolution for white innovations. -/
theorem innovation_filter_covariance_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (innov : ℤ → Lp ℝ 2 P) (ψ : ℕ → ℝ) (K σ : ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (hK : ∀ t, ‖innov t‖ ≤ K)
    (hWhite : ∀ s t, ⟪innov s, innov t⟫_ℝ = if s = t then (σ : ℝ) else 0)
    (s t : ℤ) :
    let x := fun i : ℤ => ∑' j : ℕ, ψ j • innov (i - (j : ℤ))
    ⟪x s, x t⟫_ℝ =
      ∑' j : ℕ, ∑' k : ℕ,
        if (j : ℤ) - k = s - t then ψ j * (ψ k * σ) else 0 := by
  let a := fun j : ℕ => ψ j • innov (s - (j : ℤ))
  let b := fun k : ℕ => ψ k • innov (t - (k : ℤ))
  have ha : HasSum a (∑' j, a j) := (innovation_filter_L2 P innov ψ K hψ hK s).1
  have hb : HasSum b (∑' k, b k) := (innovation_filter_L2 P innov ψ K hψ hK t).1
  change ⟪∑' j, a j, ∑' k, b k⟫_ℝ = _
  have houter := ha.mapL (innerSL ℝ (∑' k, b k))
  rw [← real_inner_comm (∑' j, a j)]
  change innerSL ℝ (∑' k, b k) (∑' j, a j) = _
  rw [← houter.tsum_eq]
  apply tsum_congr
  intro j
  change ⟪∑' k, b k, a j⟫_ℝ = _
  rw [real_inner_comm]
  have hrow := hb.mapL (innerSL ℝ (a j))
  change innerSL ℝ (a j) (∑' k, b k) = _
  rw [← hrow.tsum_eq]
  apply tsum_congr
  intro k
  change ⟪ψ j • innov (s - (j : ℤ)), ψ k • innov (t - (k : ℤ))⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, hWhite]
  by_cases h : (j : ℤ) - k = s - t
  · have hi : s - (j : ℤ) = t - (k : ℤ) := by omega
    simp [h, hi]
  · have hi : s - (j : ℤ) ≠ t - (k : ℤ) := by omega
    simp [h, hi]

/-- The principal-root rule has a largest zero and its error is controlled
by a uniform residual error and the population branch margin. -/
theorem principal_root_exists_and_bound (F Fhat : ℝ → ℝ) (lo hi D m e : ℝ)
    (hm : 0 < m) (he : 0 ≤ e) (hleft : lo ≤ D - 2 * e / m)
    (hright : D + 2 * e / m ≤ hi) (hf : F D = 0)
    (hHat : ContinuousOn Fhat (Icc lo hi))
    (hfit : ∀ x ∈ Icc lo hi, |Fhat x - F x| ≤ e)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → m * (y - x) ≤ F y - F x) :
    ∃ root, IsGreatest {x ∈ Icc lo hi | Fhat x = 0} root ∧ |root - D| ≤ 2 * e / m := by
  let r := 2 * e / m
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hD : D ∈ Icc lo hi := ⟨by linarith [hleft], by linarith [hright]⟩
  have hl : D - r ∈ Icc lo hi := ⟨hleft, by linarith [hD.2]⟩
  have hh : D + r ∈ Icc lo hi := ⟨by linarith [hD.1], hright⟩
  have hmul : m * r = 2 * e := by dsimp [r]; field_simp
  have hneg : Fhat (D - r) ≤ 0 := by
    have h := hslope (D - r) hl D hD (by linarith)
    have hf' := (abs_le.mp (hfit _ hl)).2
    have h' : m * (D - (D - r)) = 2 * e := by rw [show D - (D - r) = r by ring, hmul]
    linarith
  have hpos : 0 ≤ Fhat (D + r) := by
    have h := hslope D hD (D + r) hh (by linarith)
    have hf' := (abs_le.mp (hfit _ hh)).1
    have h' : m * (D + r - D) = 2 * e := by rw [show D + r - D = r by ring, hmul]
    linarith
  have hsmall : Icc (D - r) (D + r) ⊆ Icc lo hi := Icc_subset_Icc hl.1 hh.2
  obtain ⟨w, hw, hzero⟩ := intermediate_value_Icc (show D - r ≤ D + r by linarith)
    (hHat.mono hsmall) (show 0 ∈ Icc (Fhat (D - r)) (Fhat (D + r)) from ⟨hneg, hpos⟩)
  let roots := {x ∈ Icc lo hi | Fhat x = 0}
  let : CompactSpace (Icc lo hi) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (fun x : Icc lo hi => Fhat x) :=
    continuousOn_iff_continuous_domRestrict.mp hHat
  have hclosed : IsClosed ((fun x : Icc lo hi => Fhat x) ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage hcont
  have himage : roots = Subtype.val '' ((fun x : Icc lo hi => Fhat x) ⁻¹' ({0} : Set ℝ)) := by
    ext x
    simp [roots, and_comm]
  have hc : IsCompact roots := himage ▸ (hclosed.isCompact.image continuous_subtype_val)
  obtain ⟨root, hroot⟩ := hc.exists_isGreatest ⟨w, hsmall hw, hzero⟩
  have hwroot := hroot.2 (show w ∈ roots from ⟨hsmall hw, hzero⟩)
  obtain ⟨hrootmem, hz⟩ := hroot.1
  refine ⟨root, hroot, abs_le.2 ⟨by linarith [hw.1], ?_⟩⟩
  by_contra! hbad
  have hpop := hslope D hD root hrootmem (by linarith)
  have herr := (abs_le.mp (hfit _ hrootmem)).1
  have hgt := mul_lt_mul_of_pos_left hbad hm
  linarith

open Paper1Revision25

private theorem normalPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt normalPrimitive (gaussianPDFReal 0 1 x) x := by
  have h : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem onePremium_hasDerivAt (z s : ℝ) :
    HasDerivAt (oneSidedPremium z) (gaussianPDFReal 0 1 (s - z)) s := by
  have h := (normalPrimitive_hasDerivAt (s - z)).comp s ((hasDerivAt_id s).sub_const z)
  change HasDerivAt (fun x => normalPrimitive (x - z) - normalPrimitive (-z)) _ s
  simpa only [Function.comp_def, id_eq, mul_one] using h.sub_const (normalPrimitive (-z))

private theorem twoPremium_hasDerivAt (z s : ℝ) :
    HasDerivAt (twoSidedPremium z)
      (gaussianPDFReal 0 1 (s - z) - gaussianPDFReal 0 1 (-s - z)) s := by
  have h : HasDerivAt (fun x => oneSidedPremium z (-x)) (-gaussianPDFReal 0 1 (-s - z)) s := by
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, mul_neg, mul_one] using
      (onePremium_hasDerivAt z (-s)).comp s (hasDerivAt_id s).neg
  change HasDerivAt (oneSidedPremium z + fun x => oneSidedPremium z (-x)) _ s
  exact (onePremium_hasDerivAt z s).add h

/-- Uniform small-shift expansions for the actual Gaussian premiums.
The two-sided error is quadratic, uniformly on bounded cutoff sets. -/
theorem uniform_gaussian_power_expansions (B : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ z s : ℝ, |z| ≤ B → 0 ≤ s → s < δ →
      |oneSidedPremium z s - gaussianPDFReal 0 1 z * s| ≤ ε * s ∧
      |twoSidedPremium z s - (z * gaussianPDFReal 0 1 z) * s ^ 2| ≤ ε * s ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := uniform_gaussian_power_derivatives B (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun z s hz hs hsδ => ?_⟩
  by_cases hsz : s = 0
  · simp [hsz, oneSidedPremium, twoSidedPremium]
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hsz)
  let f := fun u => oneSidedPremium z u - gaussianPDFReal 0 1 z * u
  let g := fun u => twoSidedPremium z u - (z * gaussianPDFReal 0 1 z) * u ^ 2
  have hfd (u : ℝ) : HasDerivAt f (deriv (oneSidedPremium z) u - gaussianPDFReal 0 1 z) u := by
    have hp := onePremium_hasDerivAt z u
    rw [hp.deriv]
    change HasDerivAt (oneSidedPremium z - fun x => gaussianPDFReal 0 1 z * x) _ u
    simpa only [id_eq, mul_one] using hp.sub ((hasDerivAt_id u).const_mul (gaussianPDFReal 0 1 z))
  have hgd (u : ℝ) : HasDerivAt g (deriv (twoSidedPremium z) u -
      (z * gaussianPDFReal 0 1 z) * (2 * u)) u := by
    have hp := twoPremium_hasDerivAt z u
    rw [hp.deriv]
    change HasDerivAt (twoSidedPremium z - fun x => (z * gaussianPDFReal 0 1 z) * x ^ 2) _ u
    simpa only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] using hp.sub (((hasDerivAt_id u).pow 2).const_mul (z * gaussianPDFReal 0 1 z))
  obtain ⟨u, hu, hfu⟩ := exists_deriv_eq_slope f hs'
    (fun x _ => (hfd x).continuousAt.continuousWithinAt)
    (fun x _ => (hfd x).differentiableAt.differentiableWithinAt)
  obtain ⟨v, hv, hgv⟩ := exists_deriv_eq_slope g hs'
    (fun x _ => (hgd x).continuousAt.continuousWithinAt)
    (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
  have hzeroF : f 0 = 0 := by simp [f, oneSidedPremium]
  have hzeroG : g 0 = 0 := by simp [g, twoSidedPremium, oneSidedPremium]
  rw [(hfd u).deriv, hzeroF, sub_zero, sub_zero] at hfu
  rw [(hgd v).deriv, hzeroG, sub_zero, sub_zero] at hgv
  constructor
  · change |f s| ≤ ε * s
    apply (div_le_iff₀ hs').1
    rw [show |f s| / s = |f s / s| by rw [abs_div, abs_of_pos hs'], ← hfu]
    exact (hnear z u hz hu.1 (hu.2.trans hsδ)).1.le.trans (by linarith)
  · change |g s| ≤ ε * s ^ 2
    have htarget : ε * s ^ 2 = (ε * s) * s := by ring
    rw [htarget]
    apply (div_le_iff₀ hs').1
    rw [show |g s| / s = |g s / s| by rw [abs_div, abs_of_pos hs'], ← hgv]
    have hx := (hnear z v hz hv.1 (hv.2.trans hsδ)).2
    have hval : deriv (twoSidedPremium z) v -
        (z * gaussianPDFReal 0 1 z) * (2 * v) =
        (deriv (twoSidedPremium z) v / (2 * v) - z * gaussianPDFReal 0 1 z) * (2 * v) := by
      field_simp [hv.1.ne']
    rw [hval, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hv.1)]
    have hb := mul_le_mul_of_nonneg_right hx.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.1.le)
    have hc : ε * v ≤ ε * s := mul_le_mul_of_nonneg_left hv.2.le hε.le
    calc
      _ ≤ ε * v := by linarith only [hb, show ε / 2 * (2 * v) = ε * v by ring]
      _ ≤ ε * s := hc

/-- The exterior branch of the Joukowski map covers precisely the complement
of the centered slit, with one preimage at each exterior point. -/
theorem joukowski_exterior_unique (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hw : ¬ ∃ x : ℝ, |x| ≤ a ∧ (x : ℂ) = w) :
    ∃! v : ℂ, 1 < ‖v‖ ∧ (a : ℂ) / 2 * (v + v⁻¹) = w := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let z := w / (a : ℂ)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) (n := 2) (by decide)
  let u := z + b
  let v := z - b
  have huv : u * v = 1 := by
    change (z + b) * (z - b) = 1
    linear_combination -hb
  have hui : u⁻¹ = v := by
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at huv
    rw [← one_div]
    exact ((eq_div_iff hu0).2 (by rw [mul_comm]; exact huv)).symm
  have hvi : v⁻¹ = u := by rw [← hui, inv_inv]
  have hJu : (a : ℂ) / 2 * (u + u⁻¹) = w := by
    rw [hui]
    change (a : ℂ) / 2 * ((z + b) + (z - b)) = w
    dsimp [z]
    field_simp
    ring
  have hJv : (a : ℂ) / 2 * (v + v⁻¹) = w := by rw [hvi, add_comm, ← hui, hJu]
  have hnotUnit (q : ℂ) (hq : (a : ℂ) / 2 * (q + q⁻¹) = w) : ‖q‖ ≠ 1 := by
    intro hn
    have hsq : Complex.normSq q = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
    have hi : q⁻¹ = star q := by simp [Complex.inv_def, hsq]
    apply hw
    refine ⟨a * q.re, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos ha]
      have h := (Complex.abs_re_le_norm q).trans_eq hn
      nlinarith only [mul_le_mul_of_nonneg_left h ha.le]
    · rw [← hq, hi]
      apply Complex.ext
      · simp [Complex.mul_re]
        ring
      · simp [Complex.mul_im]
  have hnorm : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, huv, norm_one]
  have he : ∃ q : ℂ, 1 < ‖q‖ ∧ (a : ℂ) / 2 * (q + q⁻¹) = w := by
    by_cases hu : 1 < ‖u‖
    · exact ⟨u, hu, hJu⟩
    · have hu' : ‖u‖ < 1 := lt_of_le_of_ne (le_of_not_gt hu) (hnotUnit u hJu)
      have hv' : 1 < ‖v‖ := by
        by_contra! h
        have hbound := mul_le_mul_of_nonneg_left h (norm_nonneg u)
        linarith
      exact ⟨v, hv', hJv⟩
  obtain ⟨q, hq⟩ := he
  refine ⟨q, hq, ?_⟩
  intro p hp
  have hp0 : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hp.1)
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq.1)
  have heq : p + p⁻¹ = q + q⁻¹ :=
    mul_left_cancel₀ (div_ne_zero haC (by norm_num)) (hp.2.trans hq.2.symm)
  have hprod : (p - q) * (p * q - 1) = 0 := by
    field_simp [hp0, hq0] at heq
    linear_combination heq
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hnorm' := congrArg norm (sub_eq_zero.mp h)
    rw [norm_mul, norm_one] at hnorm'
    have hstrict := mul_lt_mul_of_pos_right hp.1 (zero_lt_one.trans hq.1)
    linarith

open InformationTheory

/-- Once the two model laws have unit KL and separated target values, the
manuscript's probability lower bound holds for every measurable estimator. -/
theorem two_point_minimax_probability {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (est : Ω → ℝ) (hest : Measurable est) (a b r : ℝ)
    (hsep : 2 * r ≤ b - a) (hkl : klDiv P Q ≤ 1) :
    1 / 12 ≤ max (P.real {x | r ≤ |est x - a|}) (Q.real {x | r ≤ |est x - b|}) := by
  let A := {x | (a + b) / 2 ≤ est x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hest
  have hP : A ⊆ {x | r ≤ |est x - a|} := by
    intro x hx
    change (a + b) / 2 ≤ est x at hx
    exact (show r ≤ est x - a by linarith).trans (le_abs_self _)
  have hQ : Aᶜ ⊆ {x | r ≤ |est x - b|} := by
    intro x hx
    change ¬ (a + b) / 2 ≤ est x at hx
    exact (show r ≤ -(est x - b) by linarith [lt_of_not_ge hx]).trans (neg_le_abs _)
  have hPb := measureReal_mono (μ := P) hP
  have hQb := measureReal_mono (μ := Q) hQ
  have hqc : Q.real Aᶜ = 1 - Q.real A := by rw [measureReal_compl hA]; simp
  by_contra! hsmall
  have hsmallP := (le_max_left _ _).trans_lt hsmall
  have hsmallQ := (le_max_right _ _).trans_lt hsmall
  have hpin := (CurrentMM.p1_set_pinsker P Q hA).trans hkl
  have he : 2 * (P.real A - Q.real A) ^ 2 ≤ 1 := by
    rw [← ENNReal.ofReal_one] at hpin
    exact ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1) |>.1 hpin
  have hd : 5 / 6 < Q.real A - P.real A := by linarith
  nlinarith [mul_pos (show 0 < Q.real A - P.real A - 5 / 6 by linarith)
    (show 0 < Q.real A - P.real A + 5 / 6 by linarith)]

/-- The actual unbiased lag statistic applied to a finite return record. -/
noncomputable def recordLag (n h : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin (n - h), y (lagStart i) * y (lagEnd i)) / ((n - h : ℕ) : ℝ)

/-- The manuscript's truncated second-difference inversion on the observed record. -/
noncomputable def recordCovariance (n h m : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ j ∈ Finset.range m, ((j : ℝ) + 1) * recordLag n (h + 1 + j) y

/-- The Gaussian quadratic-form event gives a simultaneous guarantee for the
whole covariance vector that enters the Yule–Walker fit. -/
theorem record_covariance_failure (n depth : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (c : ℕ → ℝ) (C r a b x : ℝ) (hx : 0 < x)
    (hdepth : depth < n) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ h, |c h| ≤ C * r ^ h)
    (hstat : ∀ h ∈ Finset.Icc 1 depth, ∀ i : Fin (n - h),
      S (lagStart i) (lagEnd i) = 2 * c h - c (h - 1) - c (h + 1) ∧
      S (lagEnd i) (lagStart i) = 2 * c h - c (h - 1) - c (h + 1))
    (h₂ : ∀ h ∈ Finset.Icc 1 depth, ∀ H :
      (CFC.sqrt S * sampleLagMatrix n h * CFC.sqrt S).IsHermitian,
      ∑ i, (H.eigenvalues i) ^ 2 ≤ a ^ 2)
    (hmax : ∀ h ∈ Finset.Icc 1 depth, ∀ (H :
      (CFC.sqrt S * sampleLagMatrix n h * CFC.sqrt S).IsHermitian) i,
      |H.eigenvalues i| ≤ b) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    let e := 4 * a * Real.sqrt x + 4 * b * x
    P.real {y | ∃ h ≤ depth, let m := depth - h
      ((∑ j ∈ Finset.range m, ((j : ℝ) + 1)) * e +
        C * (((m : ℝ) + 1) * r ^ (h + m) + (m : ℝ) * r ^ (h + m + 1))) <
      |recordCovariance n h m y - c h|} ≤ (Finset.Icc 1 depth).card * (2 * Real.exp (-x)) := by
  dsimp only
  let d := fun h : ℕ => 2 * c h - c (h - 1) - c (h + 1)
  let e := 4 * a * Real.sqrt x + 4 * b * x
  have hf := Paper1Revision28.gaussian_record_joint_lag_failure n S hS (Finset.Icc 1 depth)
    d (fun _ => a) (fun _ => b) x hx (fun h hh => (Finset.mem_Icc.mp hh).2.trans_lt hdepth)
    hstat (fun _ _ => ha) (fun _ _ => hb) h₂ hmax
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hf
  intro y hy
  by_contra hout
  have hlag (k : ℕ) (hk : k ∈ Finset.Icc 1 depth) :
      |recordLag n k y - d k| ≤ e := by
    apply le_of_not_ge
    intro h
    exact hout (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, h⟩⟩)
  rcases hy with ⟨h, hh, hbad⟩
  apply (not_lt_of_ge (Paper1Revision27.truncated_return_inversion_error c (fun k => recordLag n k y)
    C r e hc h (depth - h) ?_)) hbad
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hmem : h + 1 + j ∈ Finset.Icc 1 depth := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  simpa [d, show h + 1 + j - 1 = h + j by omega,
    show h + 1 + j + 1 = h + j + 2 by omega] using hlag _ hmem

private theorem lp_mean_eq_inner {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    (∫ ω, f ω ∂P) = ⟪Lp.const 2 P (1 : ℝ), f⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := P) (c := (1 : ℝ))] with ω hω
  rw [hω]
  simp [RCLike.inner_apply]

private theorem lp_variance_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    Var[(f : Ω → ℝ); P] = ‖f‖ ^ 2 - (∫ ω, f ω ∂P) ^ 2 := by
  rw [variance_eq_sub (Lp.memLp f), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])

/-- Gaussianity is closed under actual real L² convergence. The proof sends
the means and variances to their L² limits and compares characteristic functions. -/
theorem gaussian_real_of_L2_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ℕ → Lp ℝ 2 P) (g : Lp ℝ 2 P)
    (hlim : Tendsto f atTop (𝓝 g))
    (hGaussian : ∀ n, HasGaussianLaw (f n : Ω → ℝ) P) :
    HasGaussianLaw (g : Ω → ℝ) P := by
  have hmean : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
    simp only [lp_mean_eq_inner]
    exact (innerSL ℝ (Lp.const 2 P (1 : ℝ))).continuous.tendsto g |>.comp hlim
  have hvar : Tendsto (fun n => Var[(f n : Ω → ℝ); P]) atTop (𝓝 Var[(g : Ω → ℝ); P]) := by
    simp only [lp_variance_eq]
    exact (hlim.norm.pow 2).sub (hmean.pow 2)
  have hdist := (tendstoInMeasure_of_tendsto_Lp hlim).tendstoInDistribution
    (fun n => (Lp.memLp (f n)).aemeasurable)
  have heq : P.map (g : Ω → ℝ) = gaussianReal (∫ ω, g ω ∂P) Var[(g : Ω → ℝ); P].toNNReal := by
    apply Measure.ext_of_charFun
    funext t
    have hchar := hdist.tendsto_charFun t
    have hm : Tendsto (fun n => ((∫ ω, f n ω ∂P : ℝ) : ℂ)) atTop
        (𝓝 ((∫ ω, g ω ∂P : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hmean
    have hv : Tendsto (fun n => (Var[(f n : Ω → ℝ); P] : ℂ)) atTop
        (𝓝 (Var[(g : Ω → ℝ); P] : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hvar
    have hh := ((((tendsto_const_nhds (x := (t : ℂ))).mul hm).mul
      (tendsto_const_nhds (x := Complex.I))).sub
        ((hv.mul (tendsto_const_nhds (x := (t : ℂ) ^ 2))).div_const 2)).cexp
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
    apply tendsto_nhds_unique hchar
    refine hh.congr fun n => ?_
    rw [(hGaussian n).map_eq_gaussianReal, charFun_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg _ _)]
  exact ⟨(Lp.memLp g).aemeasurable, heq ▸ inferInstance⟩

/-- Every finite section of the infinite L² innovation filter has a Gaussian
law, using the actual finite truncations on the same innovation space. -/
theorem infinite_innovation_filter_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (innov : ℤ → Lp ℝ 2 P)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) P)
    (hGaussian : ∀ t, HasGaussianLaw (innov t : Ω → ℝ) P)
    (ψ : ℕ → ℝ) (K : ℝ) (hψ : Summable (fun j => ‖ψ j‖))
    (hK : ∀ t, ‖innov t‖ ≤ K) :
    IsGaussianProcess (fun t ω => (∑' j : ℕ, ψ j • innov (t - (j : ℤ))) ω) P := by
  classical
  let X := fun t : ℤ => ∑' j : ℕ, ψ j • innov (t - (j : ℤ))
  let Y := fun n (t : ℤ) => ∑ j ∈ Finset.range n, ψ j • innov (t - (j : ℤ))
  have hY (t : ℤ) : Tendsto (fun n => Y n t) atTop (𝓝 (X t)) :=
    (innovation_filter_L2 P innov ψ K hψ hK t).1.tendsto_sum_nat
  have hYG (n : ℕ) : IsGaussianProcess (fun t ω => Y n t ω) P := by
    let emb : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
    have hfinite := Paper1Revision28.finite_innovation_filter_gaussian P _ hind hGaussian
      ((Finset.range n).map emb) (fun j => ψ j.toNat)
    apply hfinite.congr
    intro t
    have hh : ∀ᵐ ω ∂P, ∀ j : ℕ, (ψ j • innov (t - (j : ℤ))) ω =
        ψ j * innov (t - (j : ℤ)) ω := by
      rw [ae_all_iff]
      intro j
      exact Lp.coeFn_smul _ _
    filter_upwards [hh, Lp.coeFn_fun_finsetSum (Finset.range n)
      (fun j => ψ j • innov (t - (j : ℤ)))] with ω hω hs
    rw [Finset.sum_map]
    change (∑ j ∈ Finset.range n, ψ j * innov (t - (j : ℤ)) ω) = _
    exact (Finset.sum_congr rfl (fun j _ => (hω j).symm)).trans hs.symm
  constructor
  intro I
  let sample := fun ω (t : I) => X t ω
  have hm : AEMeasurable sample P := AEMeasurable.of_eval (fun t => (Lp.memLp (X t)).aemeasurable)
  refine ⟨hm, isGaussian_of_isGaussian_map fun L => ?_⟩
  let weights := fun t : I => L (Pi.single t (1 : ℝ))
  have hlinear (v : I → ℝ) : L v = ∑ t : I, weights t * v t := by
    have hdecomp : (∑ t : I, Pi.single t (v t)) = v := by
      ext t
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single t v
    conv_lhs => rw [← hdecomp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hsingle : Pi.single t (v t) = v t • Pi.single t (1 : ℝ) := by
      ext s
      by_cases h : s = t
      · simp [h]
      · simp [h]
    rw [hsingle, map_smul]
    change v t * weights t = weights t * v t
    ring
  let g := ∑ t : I, weights t • X t
  let f := fun n => ∑ t : I, weights t • Y n t
  have hconv : Tendsto f atTop (𝓝 g) := by
    apply tendsto_finsetSum
    intro t _
    exact (hY t).const_smul _
  have hae (Z : I → Lp ℝ 2 P) :
      (⇑(∑ t : I, weights t • Z t)) =ᵐ[P] fun ω => L (fun t => Z t ω) := by
    have hmul : ∀ᵐ ω ∂P, ∀ t : I, (weights t • Z t) ω = weights t * Z t ω := by
      rw [ae_all_iff]
      intro t
      exact Lp.coeFn_smul _ _
    filter_upwards [hmul, Lp.coeFn_fun_finsetSum Finset.univ (fun t => weights t • Z t)]
      with ω hω hs
    rw [hs, hlinear]
    exact Finset.sum_congr rfl fun t _ => hω t
  have hf (n : ℕ) : HasGaussianLaw (f n : Ω → ℝ) P :=
    (((hYG n).hasGaussianLaw I).map_fun L).congr (hae (fun t => Y n t)).symm
  have hg := (gaussian_real_of_L2_limit P f g hconv hf).congr (hae (fun t => X t))
  change IsGaussian ((P.map sample).map L)
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
  exact hg.isGaussian_map

/-- A finitely supported covariance symbol gives the exact weighted shift
representation of the Toeplitz covariance section. -/
theorem finite_covariance_section_shifts (n : ℕ) (lags : Finset ℤ) (γ : ℤ → ℝ) :
    Paper1Revision27.covarianceSection n (fun d => if -d ∈ lags then γ (-d) else 0) =
      ∑ k ∈ lags, γ k • Paper1Revision27.finiteShift n k := by
  classical
  ext i j
  simp only [Paper1Revision27.covarianceSection, Matrix.sum_apply, Matrix.smul_apply,
    Paper1Revision27.finiteShift, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have he (k : ℤ) : (j.val : ℤ) = i.val + k ↔ k = -((i.val : ℤ) - j.val) := by omega
  simp_rw [he]
  rw [Finset.sum_ite_eq']

/-- The mixed trace limit holds for two concrete finite-band covariance
sections, with the closed paths given by opposing lags. -/
theorem finite_band_covariance_mixed_trace (lags other : Finset ℤ) (γ η : ℤ → ℝ) :
    Tendsto (fun n : ℕ => ((Paper1Revision27.covarianceSection n
        (fun d => if -d ∈ lags then γ (-d) else 0)) *
      (Paper1Revision27.covarianceSection n
        (fun d => if -d ∈ other then η (-d) else 0))).trace / (n : ℝ)) atTop
      (𝓝 (∑ p ∈ lags ×ˢ other, if p.1 + p.2 = 0 then γ p.1 * η p.2 else 0)) := by
  have h := Paper1Revision27.finite_shift_expansion_normalized_trace_limit
    (lags ×ˢ other) (fun p => [p.1, p.2]) (fun p => γ p.1 * η p.2)
  simp only [List.sum_cons, List.sum_nil, add_zero] at h
  refine h.congr fun n => ?_
  rw [finite_covariance_section_shifts, finite_covariance_section_shifts]
  congr 2
  rw [Finset.sum_product, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Paper1Revision27.shiftProduct, smul_smul, mul_comm (γ k) (η j)]

/-- The ceiling policy declares which side of the ceiling the whole
confidence interval lies on, and abstains if it crosses the ceiling. -/
noncomputable def ceilingDecision (estimate radius ceiling : ℝ) : Option Bool :=
  if estimate + radius < ceiling then some true
  else if ceiling < estimate - radius then some false
  else none

/-- The exact threshold rule is sound at every good record. -/
theorem ceiling_decision_sound (estimate truth radius ceiling : ℝ)
    (he : |estimate - truth| ≤ radius) :
    (ceilingDecision estimate radius ceiling = some true → truth < ceiling) ∧
    (ceilingDecision estimate radius ceiling = some false → ceiling < truth) := by
  obtain ⟨hl, hh⟩ := abs_le.mp he
  by_cases h : estimate + radius < ceiling
  · simp [ceilingDecision, h]
    linarith
  · by_cases h' : ceiling < estimate - radius
    · simp [ceilingDecision, h, h']
      linarith
    · simp [ceilingDecision, h, h']

/-- The wrong-declaration event is controlled by the estimator's confidence
failure for any total budget estimator. -/
theorem ceiling_decision_error_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (estimate : Ω → ℝ) (truth radius ceiling : ℝ) :
    P {ω | (ceilingDecision (estimate ω) radius ceiling = some true ∧ ceiling ≤ truth) ∨
         (ceilingDecision (estimate ω) radius ceiling = some false ∧ truth ≤ ceiling)} ≤
      P {ω | radius < |estimate ω - truth|} := by
  apply measure_mono
  intro ω hbad
  by_contra h
  have hs := ceiling_decision_sound (estimate ω) truth radius ceiling (le_of_not_gt h)
  rcases hbad with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (not_lt_of_ge h₂) (hs.1 h₁)
  · exact (not_lt_of_ge h₂) (hs.2 h₁)

theorem ceiling_decision_with_margin (estimate truth radius ceiling : ℝ)
    (he : |estimate - truth| ≤ radius) :
    (truth + 2 * radius < ceiling → ceilingDecision estimate radius ceiling = some true) ∧
    (ceiling < truth - 2 * radius → ceilingDecision estimate radius ceiling = some false) := by
  obtain ⟨hl, hh⟩ := abs_le.mp he
  constructor
  · intro h
    simp [ceilingDecision, show estimate + radius < ceiling by linarith]
  · intro h
    have ha : ceiling < estimate - radius := by linarith
    have hr : 0 ≤ radius := (abs_nonneg _).trans he
    simp [ceilingDecision, show ¬ estimate + radius < ceiling by linarith, ha]

private theorem twoPremium_monotoneOn (z : ℝ) (hz : 0 ≤ z) :
    MonotoneOn (twoSidedPremium z) (Ici 0) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hxy with hlt | rfl
  · obtain ⟨u, hu, hd⟩ := exists_deriv_eq_slope (twoSidedPremium z) hlt
      (fun t _ => (twoPremium_hasDerivAt z t).continuousAt.continuousWithinAt)
      (fun t _ => (twoPremium_hasDerivAt z t).differentiableAt.differentiableWithinAt)
    have hu0 : 0 ≤ u := hx.trans hu.1.le
    have he : gaussianPDFReal 0 1 (-u - z) ≤ gaussianPDFReal 0 1 (u - z) := by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg hu0 hz
      nlinarith
    rw [(twoPremium_hasDerivAt z u).deriv] at hd
    have hq : 0 ≤ (twoSidedPremium z y - twoSidedPremium z x) / (y-x) :=
      hd ▸ sub_nonneg.mpr he
    have hmul := mul_nonneg hq (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    exact sub_nonneg.mp hmul
  · exact le_rfl

private theorem onePremium_monotone (z : ℝ) : Monotone (oneSidedPremium z) := by
  apply (strictMono_of_deriv_pos ?_).monotone
  intro x
  rw [(onePremium_hasDerivAt z x).deriv]
  exact gaussianPDFReal_pos 0 1 _ one_ne_zero

/-- Shrinking spacing of every minimizer implies shrinking Gaussian information
shift, uniformly when the admissible Gaussian cutoffs have a common positive
lower bound on their leading coefficients. -/
theorem uniform_gaussian_shift_at_minimizers {A : Type*}
    (levels : Set A) (two : A → Bool) (cutoff : A → ℝ)
    (L k δ B a : ℝ) (hL : 0 < L) (hk : 0 ≤ k) (hδ : 0 < δ)
    (ha : 0 < a) (hcut : ∀ level ∈ levels, 0 ≤ cutoff level ∧ |cutoff level| ≤ B ∧
      a ≤ gaussianPDFReal 0 1 (cutoff level) ∧
      a ≤ cutoff level * gaussianPDFReal 0 1 (cutoff level))
    (shift : ℕ → ℝ → ℝ) (hshift : ∀ n d, 0 ≤ d → 0 ≤ shift n d) (hzero : ∀ n, shift n 0 = 0) :
    let prem := fun level s => if two level then twoSidedPremium (cutoff level) s
                               else oneSidedPremium (cutoff level) s
    let Min := fun n level d =>
      IsMinOn (fun y => L * prem level (shift n y) + k * (δ - y) ^ 2) (Icc 0 δ) d
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ level ∈ levels, ∀ d ∈ Icc 0 δ, Min n level d → d < ε) →
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ level ∈ levels, ∀ d ∈ Icc 0 δ, Min n level d →
      shift n d < ε := by
  dsimp only
  intro hlocal ε hε
  obtain ⟨t, ht, hnear⟩ := uniform_gaussian_power_expansions B (a / 2) (by positivity)
  let u := min ε t / 2
  have hu : 0 < u := div_pos (lt_min hε ht) (by norm_num)
  have hue : u < ε := by have h := min_le_left ε t; dsimp [u]; linarith
  have hut : u < t := by have h := min_le_right ε t; dsimp [u]; linarith
  let g := (a / 2) * min u (u ^ 2)
  have hg : 0 < g := mul_pos (by positivity) (lt_min hu (sq_pos_of_pos hu))
  let K := 2 * k * δ / L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let ρ := g / (K + 1)
  have hρ : 0 < ρ := div_pos hg (by positivity)
  filter_upwards [hlocal ρ hρ] with n hn
  intro level hl d hd hm
  have hclose := hn level hl d hd hm
  have hcut' := hcut level hl
  have hsmall := hnear (cutoff level) u hcut'.2.1 hu.le hut
  have hbudget : K * d < g := by
    have hn' : K * d ≤ K * ρ := mul_le_mul_of_nonneg_left hclose.le hK
    have hdiv : ρ * (K + 1) = g := div_mul_cancel₀ _ (by positivity)
    nlinarith
  by_contra! hge
  have huse := hue.le.trans hge
  have hlow₁ : g ≤ oneSidedPremium (cutoff level) u := by
    have hm' := mul_le_mul_of_nonneg_left (min_le_left u (u ^ 2)) (by positivity : 0 ≤ a / 2)
    have hb := mul_le_mul_of_nonneg_right hcut'.2.2.1 hu.le
    have hh := (abs_le.mp hsmall.1).1
    dsimp [g]
    linarith only [hm', hb, hh]
  have hlow₂ : g ≤ twoSidedPremium (cutoff level) u := by
    have hm' := mul_le_mul_of_nonneg_left (min_le_right u (u ^ 2)) (by positivity : 0 ≤ a / 2)
    have hb := mul_le_mul_of_nonneg_right hcut'.2.2.2 (sq_nonneg u)
    have hh := (abs_le.mp hsmall.2).1
    dsimp [g]
    linarith only [hm', hb, hh]
  have hbound : (if two level then twoSidedPremium (cutoff level) (shift n d)
      else oneSidedPremium (cutoff level) (shift n d)) ≤ K * d := by
    have hz : (if two level then twoSidedPremium (cutoff level) (shift n 0)
        else oneSidedPremium (cutoff level) (shift n 0)) = 0 := by
      simp [hzero, twoSidedPremium, oneSidedPremium]
    have hb := Paper1Revision27.monitoring_power_premium_bound
      (fun y => if two level then twoSidedPremium (cutoff level) (shift n y)
                else oneSidedPremium (cutoff level) (shift n y)) L k δ d hL hk hδ.le hm
    change (if two level then twoSidedPremium (cutoff level) (shift n d)
      else oneSidedPremium (cutoff level) (shift n d)) -
      (if two level then twoSidedPremium (cutoff level) (shift n 0)
      else oneSidedPremium (cutoff level) (shift n 0)) ≤ _ at hb
    rw [hz, sub_zero] at hb
    convert hb using 1
    dsimp [K]
    ring
  split at hbound
  · exact (not_le_of_gt hbudget) (hlow₂.trans
      ((twoPremium_monotoneOn _ hcut'.1) hu.le (hshift n d hd.1) huse) |>.trans hbound)
  · exact (not_le_of_gt hbudget) (hlow₁.trans ((onePremium_monotone _) huse) |>.trans hbound)

/-- Quantitative payoff remainder at any interior stationary response.
The same bound applies to the linear and quadratic Gaussian power premiums. -/
theorem monitoring_payoff_remainder (L k δ d p u v a m ε mass : ℝ)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hdδ : d ≤ δ) (hp : 0 < p)
    (hm : 0 < m) (hmv : m ≤ v) (hε : 0 ≤ ε)
    (hu : |u - a| ≤ ε) (hv : |v - a| ≤ ε)
    (hFOC : L * p * v * mass = 2 * k * (δ - d) * d) :
    |L * u * mass - 2 * k * δ / p * d| ≤
      (2 * k / p * d) * (δ * (2 * ε / m) + d) := by
  have hvpos : 0 < v := hm.trans_le hmv
  have hdiff : |u - v| ≤ 2 * ε := by
    calc
      _ = |(u - a) + -(v - a)| := by congr 1; ring
      _ ≤ |u - a| + |-(v - a)| := abs_add_le _ _
      _ ≤ 2 * ε := by rw [abs_neg]; linarith
  have hratio : |u / v - 1| ≤ 2 * ε / m := by
    rw [show u / v - 1 = (u - v) / v by field_simp, abs_div, abs_of_pos hvpos]
    exact (div_le_div_of_nonneg_right hdiff hvpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm hmv)
  have hscale : L * u * mass = (2 * k / p * d) * ((δ - d) * (u / v)) := by
    field_simp
    linear_combination u * hFOC
  have hcoef : 0 ≤ 2 * k / p * d := by positivity
  have hδd : 0 ≤ δ - d := sub_nonneg.mpr hdδ
  have hin : |(δ - d) * (u / v) - δ| ≤ δ * (2 * ε / m) + d := by
    rw [show (δ - d) * (u / v) - δ = (δ - d) * (u / v - 1) + -d by ring]
    calc
      _ ≤ |(δ - d) * (u / v - 1)| + |-d| := abs_add_le _ _
      _ = (δ - d) * |u / v - 1| + d := by rw [abs_mul, abs_of_nonneg hδd, abs_neg, abs_of_nonneg hd]
      _ ≤ δ * (2 * ε / m) + d :=
        add_le_add (mul_le_mul (show δ - d ≤ δ by linarith only [hd]) hratio (abs_nonneg _) (hd.trans hdδ)) le_rfl
  rw [hscale, show 2 * k * δ / p * d = (2 * k / p * d) * δ by ring, ← mul_sub,
    abs_mul, abs_of_nonneg hcoef]
  exact mul_le_mul_of_nonneg_left hin hcoef

private theorem lp_covariance_eq_inner_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f g : Lp ℝ 2 P) :
    cov[(f : Ω → ℝ), (g : Ω → ℝ); P] =
      ⟪f, g⟫_ℝ - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by
  rw [covariance_eq_sub (Lp.memLp f) (Lp.memLp g), L2.inner_def]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [RCLike.inner_apply, mul_comm])

/-- For the paper's centered independent Gaussian innovations, the infinite
filter is a centered Gaussian process with the stated shift-invariant
covariance. No Gaussian or covariance premise is placed on the output. -/
theorem centered_gaussian_filter_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (innov : ℤ → Lp ℝ 2 P) (σ : ℝ≥0)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) P)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) P)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) :
    let X := fun t : ℤ => ∑' j : ℕ, ψ j • innov (t - (j : ℤ))
    IsGaussianProcess (fun t ω => X t ω) P ∧
      (∀ t, (∫ ω, X t ω ∂P) = 0) ∧
      ∀ s t, cov[(X s : Ω → ℝ), (X t : Ω → ℝ); P] =
        ∑' j : ℕ, ∑' k : ℕ, if (j : ℤ) - k = s - t then ψ j * (ψ k * (σ : ℝ)) else 0 := by
  dsimp only
  let X := fun t : ℤ => ∑' j : ℕ, ψ j • innov (t - (j : ℤ))
  have hzero (t : ℤ) : (∫ ω, innov t ω ∂P) = 0 := by
    rw [(hLaw t).integral_eq, integral_id_gaussianReal]
  have hvar (t : ℤ) : Var[(innov t : Ω → ℝ); P] = σ := by
    rw [(hLaw t).variance_eq]
    exact variance_fun_id_gaussianReal
  have hK (t : ℤ) : ‖innov t‖ ≤ Real.sqrt σ := by
    have he := hvar t
    rw [lp_variance_eq, hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at he
    rw [← Real.sqrt_sq (norm_nonneg (innov t)), he]
  have hwhite (s t : ℤ) : ⟪innov s, innov t⟫_ℝ = if s = t then (σ : ℝ) else 0 := by
    have h := lp_covariance_eq_inner_sub P (innov s) (innov t)
    rw [hzero, zero_mul, sub_zero] at h
    rw [← h]
    by_cases he : s = t
    · subst t
      simpa only [ite_true, covariance_self ((Lp.memLp (innov s)).aemeasurable)] using hvar s
    · rw [ite_eq_right he]
      exact (hind.indepFun he).covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  have hmean (t : ℤ) : (∫ ω, X t ω ∂P) = 0 := by
    rw [lp_mean_eq_inner]
    have h := (innovation_filter_L2 P innov ψ (Real.sqrt σ) hψ hK t).1.mapL
      (innerSL ℝ (Lp.const 2 P (1 : ℝ)))
    change innerSL ℝ (Lp.const 2 P (1 : ℝ)) (X t) = 0
    rw [← h.tsum_eq]
    have hterm (j : ℕ) :
        innerSL ℝ (Lp.const 2 P (1 : ℝ)) (ψ j • innov (t - (j : ℤ))) = 0 := by
      change ⟪Lp.const 2 P (1 : ℝ), ψ j • innov (t - (j : ℤ))⟫_ℝ = 0
      rw [real_inner_smul_right, ← lp_mean_eq_inner, hzero, mul_zero]
    simp [hterm]
  refine ⟨infinite_innovation_filter_gaussian P innov hind
    (fun t => (hLaw t).hasGaussianLaw) ψ _ hψ hK, hmean, ?_⟩
  intro s t
  change cov[(X s : Ω → ℝ), (X t : Ω → ℝ); P] = _
  rw [lp_covariance_eq_inner_sub, hmean, zero_mul, sub_zero]
  exact innovation_filter_covariance_L2 P innov ψ _ σ hψ hK hwhite s t

/-- The ideal root search is total, with an empty result when no fitted
root is available. -/
noncomputable def selectPrincipalRoot (Fhat : ℝ → ℝ) (lo hi : ℝ) : Option ℝ := by
  classical
  let roots := {x ∈ Icc lo hi | Fhat x = 0}
  exact if roots.Nonempty then some (sSup roots) else none

/-- On the residual-error event, the actual selection rule does not
fall back and its returned root obeys the branch error bound. -/
theorem principal_root_rule_certified (F Fhat : ℝ → ℝ) (searchLo lo hi D m e : ℝ)
    (hsearch : searchLo ≤ lo) (hm : 0 < m) (he : 0 ≤ e) (hleft : lo ≤ D - 2 * e / m)
    (hright : D + 2 * e / m ≤ hi) (hf : F D = 0)
    (hHat : ContinuousOn Fhat (Icc lo hi))
    (hfit : ∀ x ∈ Icc lo hi, |Fhat x - F x| ≤ e)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → m * (y - x) ≤ F y - F x) :
    ∃ root, selectPrincipalRoot Fhat searchLo hi = some root ∧
      Fhat root = 0 ∧ |root - D| ≤ 2 * e / m := by
  obtain ⟨root, hlo, he'⟩ :=
    principal_root_exists_and_bound F Fhat lo hi D m e hm he hleft hright hf hHat hfit hslope
  let roots := {x ∈ Icc searchLo hi | Fhat x = 0}
  have hgreatest : IsGreatest roots root := by
    refine ⟨⟨⟨hsearch.trans hlo.1.1.1, hlo.1.1.2⟩, hlo.1.2⟩, ?_⟩
    intro x hx
    by_cases hxlo : lo ≤ x
    · exact hlo.2 ⟨⟨hxlo, hx.1.2⟩, hx.2⟩
    · exact (le_of_not_ge hxlo).trans hlo.1.1.1
  have hex : roots.Nonempty := ⟨root, hgreatest.1⟩
  refine ⟨root, ?_, hlo.1.2, he'⟩
  classical
  change (if roots.Nonempty then some (sSup roots) else none) = some root
  rw [ite_eq_left hex, hgreatest.csSup_eq]

/-- The equal-mass alternatives used in the lower bound can be built on
the union of the original support and the support of the signed direction.
This establishes nonnegative weights, mass conservation and exact separation. -/
theorem equal_mass_nonnegative_alternatives {I : Type*} (support : Finset I)
    (base perturbation : I → ℝ) (mass : ℝ) (hmass : 0 < mass)
    (hbase : ∀ i ∈ support, 0 ≤ base i)
    (hsum : (∑ i ∈ support, base i) = mass)
    (hcenter : (∑ i ∈ support, perturbation i) = 0)
    (hsmall : (∑ i ∈ support, max (perturbation i) 0) ≤ mass) :
    ∃ left right : I → ℝ,
      (∀ i ∈ support, 0 ≤ left i ∧ 0 ≤ right i) ∧
      (∑ i ∈ support, left i) = mass ∧ (∑ i ∈ support, right i) = mass ∧
      ∀ i, left i - right i = perturbation i := by
  let pos := fun i => max (perturbation i) 0
  let neg := fun i => max (-perturbation i) 0
  let α := 1 - (∑ i ∈ support, pos i) / mass
  have hpart (i : I) : pos i - neg i = perturbation i := by
    dsimp [pos, neg]
    rcases le_total 0 (perturbation i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have hparts : (∑ i ∈ support, pos i) = ∑ i ∈ support, neg i := by
    have h : (∑ i ∈ support, (pos i - neg i)) = 0 := by simp_rw [hpart]; exact hcenter
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h
    exact h
  have hα : 0 ≤ α := sub_nonneg.mpr ((div_le_one hmass).2 hsmall)
  refine ⟨fun i => α * base i + pos i, fun i => α * base i + neg i, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨add_nonneg (mul_nonneg hα (hbase i hi)) (le_max_right _ _),
      add_nonneg (mul_nonneg hα (hbase i hi)) (le_max_right _ _)⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    dsimp [α]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hmass.ne', sub_add_cancel]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← hparts]
    dsimp [α]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hmass.ne', sub_add_cancel]
  · intro i
    linarith only [hpart i]

/-- The covariance section of the actual infinite Gaussian filter is Toeplitz
at every starting date and record length. -/
theorem gaussian_filter_toeplitz_section {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (innov : ℤ → Lp ℝ 2 P) (σ : ℝ≥0)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) P)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) P)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (n : ℕ) (offset : ℤ) :
    let X := fun t : ℤ => ∑' j : ℕ, ψ j • innov (t - (j : ℤ))
    let γ := fun h : ℤ => ∑' j : ℕ, ∑' k : ℕ,
      if (j : ℤ) - k = h then ψ j * (ψ k * (σ : ℝ)) else 0
    (fun i j : Fin n => cov[(X (offset + i.val) : Ω → ℝ),
      (X (offset + j.val) : Ω → ℝ); P]) = Paper1Revision27.covarianceSection n γ := by
  dsimp only
  let X := fun t : ℤ => ∑' j : ℕ, ψ j • innov (t - (j : ℤ))
  let γ := fun h : ℤ => ∑' j : ℕ, ∑' k : ℕ,
    if (j : ℤ) - k = h then ψ j * (ψ k * (σ : ℝ)) else 0
  exact Paper1Revision27.covariance_section_eq_of_stationary P (fun t => (X t : Ω → ℝ)) γ
    (centered_gaussian_filter_law P innov σ hind hLaw ψ hψ).2.2 n offset

/-- The actual normalized spectral trace functional of a finite symmetric
section, using the (real) matrix eigenvalues with multiplicity. -/
noncomputable def normalizedEigenTrace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ} (hband : ∀ i, hA.eigenvalues i ∈ Icc m M) :
    C(Icc m M, ℝ) →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i, ContinuousMap.evalCLM ℝ ⟨hA.eigenvalues i, hband i⟩

theorem normalized_eigen_trace_norm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ} (hband : ∀ i, hA.eigenvalues i ∈ Icc m M) :
    ‖normalizedEigenTrace hA hband‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simp only [normalizedEigenTrace, smul_apply,
    sum_apply, ContinuousMap.evalCLM_apply, smul_eq_mul, one_mul]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖f ⟨hA.eigenvalues i, hband i⟩‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn'.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ‖f‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => f.norm_coe_le_norm _)
        (inv_nonneg.mpr hn'.le)
    _ = ‖f‖ := by simp [hn'.ne']

/-- Evaluating that functional at log is the actual normalized matrix log
determinant. This identity applies to the covariance sections. -/
theorem normalized_logdet_eq_eigen_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {m M : ℝ} (hm : 0 < m)
    (hband : ∀ i, hA.isHermitian.eigenvalues i ∈ Icc m M) :
    let logFun : C(Icc m M, ℝ) := ⟨fun x => Real.log x,
      continuous_subtype_val.log (fun x => (hm.trans_le x.2.1).ne')⟩
    Real.log A.det / (n : ℝ) = normalizedEigenTrace hA.isHermitian hband logFun := by
  dsimp [normalizedEigenTrace]
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  change Real.log (∏ i, hA.isHermitian.eigenvalues i) / (n : ℝ) = _
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  simp only [smul_apply, sum_apply, ContinuousMap.evalCLM_apply,
    smul_eq_mul, ContinuousMap.coe_mk]
  exact div_eq_inv_mul _ _

open Paper1Revision28

/-- For the actual Gaussian shift and the strict stakes margin, the
small-shift limit holds uniformly over all global minimizing responses. -/
theorem gaussian_monitoring_minimizers_small_shift {A : Type*}
    (levels : Set A) (two : A → Bool) (cutoff : A → ℝ)
    (L k δ maxSize B a c p : ℝ) (hL : 0 < L) (hk : 0 ≤ k) (hδ : 0 < δ)
    (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hmargin : k * δ ^ 2 < L * (1 - maxSize))
    (hcut : ∀ level ∈ levels, 0 ≤ cutoff level ∧ |cutoff level| ≤ B ∧
      a ≤ gaussianPDFReal 0 1 (cutoff level) ∧
      a ≤ cutoff level * gaussianPDFReal 0 1 (cutoff level)) :
    let power := fun level s => if two level then twoSidedPower (cutoff level) s
                                else oneSidedPower (cutoff level) s
    (∀ level ∈ levels, power level 0 ≤ maxSize) →
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ level ∈ levels, ∀ d ∈ Icc 0 δ,
      IsMinOn (fun y => L * power level (gaussianShift c p n y) + k * (δ - y) ^ 2)
        (Icc 0 δ) d → gaussianShift c p n d < ε := by
  let power := fun level s => if two level then twoSidedPower (cutoff level) s
                              else oneSidedPower (cutoff level) s
  let prem := fun level s => if two level then twoSidedPremium (cutoff level) s
                             else oneSidedPremium (cutoff level) s
  change (∀ level ∈ levels, power level 0 ≤ maxSize) → _
  intro hsize ε hε
  have he (level : A) (s : ℝ) : power level s = prem level s + power level 0 := by
    dsimp [power, prem]
    split
    · rw [two_sided_premium_eq_cdf]
      simp [twoSidedPower, normalCDF]
      ring
    · rw [one_sided_premium_eq_cdf]
      simp [oneSidedPower, normalCDF]
  have heMin (n : ℕ) (level : A) (d : ℝ) :
      IsMinOn (fun y => L * power level (gaussianShift c p n y) + k * (δ - y) ^ 2)
        (Icc 0 δ) d ↔
      IsMinOn (fun y => L * prem level (gaussianShift c p n y) + k * (δ - y) ^ 2)
        (Icc 0 δ) d := by
    constructor <;> intro h t ht
    · have ht' : L * power level (gaussianShift c p n d) + k * (δ - d) ^ 2 ≤
          L * power level (gaussianShift c p n t) + k * (δ - t) ^ 2 := h ht
      rw [he level (gaussianShift c p n d), he level (gaussianShift c p n t)] at ht'
      change L * prem level (gaussianShift c p n d) + k * (δ - d) ^ 2 ≤ _
      linarith
    · have ht' : L * prem level (gaussianShift c p n d) + k * (δ - d) ^ 2 ≤
          L * prem level (gaussianShift c p n t) + k * (δ - t) ^ 2 := h ht
      change L * power level (gaussianShift c p n d) + k * (δ - d) ^ 2 ≤ _
      change _ ≤ L * power level (gaussianShift c p n t) + k * (δ - t) ^ 2
      rw [he level (gaussianShift c p n d), he level (gaussianShift c p n t)]
      linarith
  have hlocal := gaussian_monitoring_localization levels two cutoff (fun level => power level 0)
      L k δ maxSize B c p hL hk hδ.le hc hp hmargin hsize
      (fun level hl => (abs_le.mp (hcut level hl).2.1).2) (fun _ => rfl)
  have hsmall := uniform_gaussian_shift_at_minimizers levels two cutoff L k δ B a
      hL hk hδ ha hcut (gaussianShift c p)
      (fun n d hd => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hd _))
      (fun n => by simp [gaussianShift, Real.zero_rpow hp.ne'])
  have hpremLocal : ∀ e > 0, ∀ᶠ n in atTop,
      ∀ level ∈ levels, ∀ d ∈ Icc 0 δ,
        IsMinOn (fun y => L * prem level (gaussianShift c p n y) + k * (δ - y) ^ 2)
          (Icc 0 δ) d → d < e := by
    intro e he'
    filter_upwards [hlocal e he'] with n hn
    intro level hl d hd hmin
    exact hn level hl d hd ((heMin n level d).2 hmin)
  filter_upwards [hsmall hpremLocal ε hε] with n hn
  intro level hl d hd hmin
  exact hn level hl d hd ((heMin n level d).1 hmin)

/-- At every interior Gaussian best response, multiplying the actual
first-order condition by the spacing identifies the scaled derivative. -/
theorem gaussian_premium_first_order (two : Bool) (z d δ scale p L k : ℝ)
    (hd : d ∈ Ioo 0 δ) :
    let premium := if two then twoSidedPremium z else oneSidedPremium z
    let s := scale * d ^ p
    IsMinOn (fun y => L * premium (scale * y ^ p) + k * (δ - y) ^ 2) (Icc 0 δ) d →
    L * p * deriv premium s * s = 2 * k * (δ - d) * d := by
  let premium := if two then twoSidedPremium z else oneSidedPremium z
  let s := scale * d ^ p
  change IsMinOn (fun y => L * premium (scale * y ^ p) + k * (δ - y) ^ 2) (Icc 0 δ) d →
    L * p * deriv premium s * s = _
  intro h
  have hp : DifferentiableAt ℝ premium s := by
    cases two
    · exact (onePremium_hasDerivAt z s).differentiableAt
    · exact (twoPremium_hasDerivAt z s).differentiableAt
  have hf := Paper1Revision26.monitoring_interior_first_order premium d δ scale p L k
    (deriv premium s) hd.1 hp.hasDerivAt (h.isLocalMin (Icc_mem_nhds hd.1 hd.2))
  have hdPow : d ^ (p - 1) * d = d ^ p := by
    calc
      _ = d ^ (p - 1) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = d ^ (p - 1 + 1) := (Real.rpow_add hd.1 _ _).symm
      _ = d ^ p := by ring_nf
  dsimp [s]
  calc
    _ = L * deriv premium (scale * d ^ p) * scale * p * (d ^ (p - 1) * d) := by
      rw [hdPow]
      ring
    _ = _ := by linear_combination d * hf

end Paper1Revision29
