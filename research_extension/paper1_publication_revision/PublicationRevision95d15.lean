import PublicationRevision88
import PublicationRevision95d14

/-!
# Paper 1, Revision 95D, part 15: Proposition S20.1(iii)-(iv) and Theorem S22.3(ii)-(iii)

* `taylor_two`, `kink_of_branches`: a function `A + B max(m, 0)` with twice differentiable `A, B, m` and a
  transversal zero of `m` has two one-sided slopes, with quadratic remainders.
* `kinked_pairs`: next to any such kink, moment-matched pairs of `K`-group populations whose values differ by order
  `Δη`, one with a group beyond the threshold and one without; the constants are fixed before `Δη`.
* `supp_S20_1_iii`, `supp_S20_1_iv`: the exit and the cap.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open CurrentMM

/-! ### Kinks -/

section Kink

/-- A twice continuously differentiable function is linear up to a quadratic remainder. -/
theorem taylor_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∃ M ≥ 0, ∃ δ > 0, ∀ y, |y-x| < δ → |f y-f x-deriv f x*(y-x)| ≤ M*(y-x)^2 := by
  have h1 : ContDiffAt ℝ 1 (deriv f) x := by
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
    have h3 : deriv f = fun y => fderiv ℝ f y 1 := funext fun y => fderiv_apply_one_eq_deriv.symm
    rw [h3]; exact h2.clm_apply contDiffAt_const
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h4 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht h4)
  refine ⟨K, K.2, δ, hδ, fun y hy => ?_⟩
  have hsub : Metric.closedBall x |y-x| ⊆ Metric.ball x δ := Metric.closedBall_subset_ball hy
  have hd : ∀ z ∈ Metric.closedBall x |y-x|, HasDerivAt (fun z => f z-deriv f x*z) (deriv f z-deriv f x) z :=
    fun z hz => by
      have h5 : DifferentiableAt ℝ f z := (hball (hsub hz)).2
      have h7 := h5.hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv f x))
      rw [mul_one] at h7; exact h7
  have h6 := (convex_closedBall x |y-x|).norm_image_sub_le_of_norm_deriv_le (f := fun z => f z-deriv f x*z)
    (C := K*|y-x|) (x := x) (y := y) (fun z hz => (hd z hz).differentiableAt) (fun z hz => by
      rw [(hd z hz).deriv]
      have h7 := hK.dist_le_mul z (hball (hsub hz)).1 x (hball (Metric.mem_ball_self hδ)).1
      rw [Real.dist_eq, Real.dist_eq] at h7
      rw [Real.norm_eq_abs]
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ K.2)
      rw [Metric.mem_closedBall, Real.dist_eq] at hz; exact hz) (by simp) (by simp [Real.dist_eq])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h6
  calc |f y-f x-deriv f x*(y-x)| = |f y-deriv f x*y-(f x-deriv f x*x)| := by congr 1; ring
    _ ≤ K*|y-x| * |y-x| := h6
    _ = K*(y-x)^2 := by rw [mul_assoc, ← pow_two, sq_abs]

/-- The two branches meet with different slopes. `σ = 1` when `m > 0` to the right of `x`, `σ = -1` when `m > 0` to
the left. -/
theorem kink_of_branches {A B m : ℝ → ℝ} {x : ℝ} (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
    (hm : ContDiffAt ℝ 2 m x) (h0 : m x = 0) (h1 : deriv m x ≠ 0) (hB0 : B x ≠ 0) :
    ∃ mr ml : ℝ, mr ≠ ml ∧ ∃ M ≥ 0, ∃ δ > 0, (∀ y, |y-x| < δ →
        (0 < deriv m x*(y-x) ↔ 0 < m y) ∧ (deriv m x*(y-x) < 0 ↔ m y < 0)) ∧
      (∀ y, |y-x| < δ → x ≤ y → |(A y+B y*max (m y) 0)-A x-mr*(y-x)| ≤ M*(y-x)^2) ∧
      ∀ y, |y-x| < δ → y ≤ x → |(A y+B y*max (m y) 0)-A x-ml*(y-x)| ≤ M*(y-x)^2 := by
  obtain ⟨M1, hM1, δ1, hδ1, t1⟩ := taylor_two hA
  obtain ⟨M2, hM2, δ2, hδ2, t2⟩ := taylor_two (hA.add (hB.mul hm))
  obtain ⟨M3, hM3, δ3, hδ3, t3⟩ := taylor_two hm
  have hd2 : deriv (fun y => A y+B y*m y) x = deriv A x+B x*deriv m x := by
    have a1 := (hA.differentiableAt (by norm_num)).hasDerivAt
    have a2 := (hB.differentiableAt (by norm_num)).hasDerivAt
    have a3 := (hm.differentiableAt (by norm_num)).hasDerivAt
    have a4 := (a1.add (a2.mul a3)).deriv
    rw [h0, mul_zero, zero_add] at a4
    exact a4
  have hJ : B x*deriv m x ≠ 0 := mul_ne_zero hB0 h1
  have hdm : 0 < |deriv m x| := abs_pos.mpr h1
  set δ := min (min δ1 δ2) (min δ3 (|deriv m x|/(M3+1)))
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (by positivity))
  -- the sign of `m`
  have hsign (y : ℝ) (hy : |y-x| < δ) :
      (0 < deriv m x*(y-x) ↔ 0 < m y) ∧ (deriv m x*(y-x) < 0 ↔ m y < 0) := by
    have e1 := t3 y (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have e2 : |y-x| * (M3+1) < |deriv m x| := by
      have := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rwa [lt_div_iff₀ (by positivity)] at this
    rw [h0, sub_zero] at e1
    by_cases hyx : y = x
    · subst hyx; simp [h0]
    · have hne : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
      have e3 : M3*(y-x)^2 < |deriv m x*(y-x)| := by
        rw [abs_mul, ← sq_abs (y-x)]
        have : M3*|y-x| < |deriv m x| := by nlinarith
        nlinarith
      obtain ⟨e4, e5⟩ := abs_le.mp e1
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [abs_of_pos h] at e3; linarith
      · by_contra hcon
        push Not at hcon
        rw [abs_of_nonpos hcon] at e3; linarith
      · rw [abs_of_neg h] at e3; linarith
      · by_contra hcon
        push Not at hcon
        rw [abs_of_nonneg hcon] at e3; linarith
  have hbr1 (y : ℝ) (hy : |y-x| < δ) (h : 0 < deriv m x*(y-x) ∨ y = x) :
      |(A y+B y*max (m y) 0)-A x-(deriv A x+B x*deriv m x)*(y-x)| ≤ (M1+M2)*(y-x)^2 := by
    have e1 := t2 y (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have e0 : A x+B x*m x = A x := by simp [h0]
    have e2 : deriv (fun x => A x+B x*m x) x = deriv A x+B x*deriv m x := hd2
    rw [e0, e2] at e1
    have e3 : max (m y) 0 = m y := by
      rcases h with h | h
      · exact max_eq_left ((hsign y hy).1.mp h).le
      · rw [h, h0, max_self]
    rw [e3]
    refine e1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hbr2 (y : ℝ) (hy : |y-x| < δ) (h : ¬0 < deriv m x*(y-x)) :
      |(A y+B y*max (m y) 0)-A x-deriv A x*(y-x)| ≤ (M1+M2)*(y-x)^2 := by
    have e1 := t1 y (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have e3 : max (m y) 0 = 0 := max_eq_right (not_lt.mp fun h' => h ((hsign y hy).1.mpr h'))
    rw [e3, mul_zero, add_zero]
    exact e1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rcases lt_or_gt_of_ne h1 with hneg | hpos
  · refine ⟨deriv A x, deriv A x+B x*deriv m x, fun h => hJ (by linarith), M1+M2, by positivity, δ, hδ, hsign,
      fun y hy hxy => hbr2 y hy (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith))), fun y hy hxy => ?_⟩
    rcases hxy.eq_or_lt with h | h
    · exact hbr1 y hy (Or.inr h)
    · exact hbr1 y hy (Or.inl (mul_pos_of_neg_of_neg hneg (by linarith)))
  · refine ⟨deriv A x+B x*deriv m x, deriv A x, fun h => hJ (by linarith), M1+M2, by positivity, δ, hδ, hsign,
      fun y hy hxy => ?_, fun y hy hxy => hbr2 y hy (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)))⟩
    rcases hxy.eq_or_lt with h | h
    · exact hbr1 y hy (Or.inr h.symm)
    · exact hbr1 y hy (Or.inl (mul_pos hpos (by linarith)))

/-- Two populations of `K` groups next to a threshold `re`, at spacing `d`. The first has every group strictly on the
side `σ` of the threshold, the second has exactly one group strictly on the other side and the others on the side
`σ`. -/
structure KinkPair {K : ℕ} (re σ W d : ℝ) (w r w' r' : Fin K → ℝ) : Prop where
  pos : ∀ i, 0 < w i ∧ 0 < w' i
  total : ∑ i, w i = W ∧ ∑ i, w' i = W
  distinct : Function.Injective r ∧ Function.Injective r'
  window : ∀ i, |r i-re| ≤ 2*d ∧ |r' i-re| ≤ 2*d
  moments : ∀ j < 2*K-1, ∑ i, w i*r i^j = ∑ i, w' i*r' i^j
  first : ∀ i, 0 < σ*(r i-re)
  second : ∃ i0, σ*(r' i0-re) < 0 ∧ ∀ i, i ≠ i0 → 0 < σ*(r' i-re)

/-- The smallest rate of the impulse responses of two cohort economies: a test between the reset records of two matched
populations in `[0, r1]`. -/
noncomputable def resetMean {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : ℕ → ℝ :=
  actualCohortImpulse a κ (fun i => w i/(1-r i)) (fun i => 1-r i)

set_option maxHeartbeats 1000000 in
/-- **Moment-matched pairs at a kink.** `K ≥ 2` groups of total weight `W`, stability margin `s < 1` on rates up to
`r1`. The function `g` has one-sided slopes `mr ≠ ml` at `re ∈ (0, r1)` with quadratic remainders. For either side `σ
= ±1` there are constants `c_gap, c_* > 0` and `d₀ > 0`, and for every spacing `0 < d ≤ d₀` a pair of populations as
in `KinkPair` with `c_gap d ≤ |κ ∑ w' g(r') - κ ∑ w g(r)| ≤ 4 c_gap d`, such that a test from `N` reset records of
any length with both error probabilities at most `1/4` needs `N ≥ c_* σ² d^{-(4K-2)}`. -/
theorem kinked_pairs (K : ℕ) (hK : 2 ≤ K) (a κ W s r1 re : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hre : re ∈ Ioo 0 r1)
    (hr1 : r1 < 1) (hs : |a|+|κ| * (W/(1-r1)) ≤ s) (hs1 : s < 1) (g : ℝ → ℝ) (mr ml : ℝ) (hm : mr ≠ ml) (M : ℝ)
    (hM : 0 ≤ M) (δ : ℝ) (hδ : 0 < δ) (hR : ∀ y, |y-re| < δ → re ≤ y → |g y-g re-mr*(y-re)| ≤ M*(y-re)^2)
    (hL : ∀ y, |y-re| < δ → y ≤ re → |g y-g re-ml*(y-re)| ≤ M*(y-re)^2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ cgap > 0, ∃ cstar > 0, ∃ d0 > 0, ∀ d, 0 < d → d ≤ d0 → ∃ w r w' r' : Fin K → ℝ,
      KinkPair re σ W d w r w' r' ∧ (∀ i, r i ∈ Ioo 0 1 ∧ r' i ∈ Ioo 0 1) ∧
      cgap*d ≤ |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ∧
      |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ≤ 4*cgap*d ∧
      ∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ Ev : Set (ObservationRecord (N*T)), MeasurableSet Ev →
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetMean a κ w r)) v).real Ev ≤ 1/4 →
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetMean a κ w' r')) v).real Evᶜ ≤ 1/4 →
        cstar*v/d^(4*K-2) ≤ N := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, hsR0, hsGin, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, -⟩ :=
    p1_gauss_radau_general_K_exists K hK
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hG0 (i : Fin K) : sG i0 ≤ sG i := hsGm.monotone (Fin.le_def.mpr (Nat.zero_le _))
  have hR1 (i : Fin K) (hi : i ≠ i0) : sR i1 ≤ sR i := hsRm.monotone (by
    rw [Fin.le_def]; have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    change 1 ≤ i.1; omega)
  have hR01 : -1 < sR i1 := by rw [← hsR0]; exact hsRm (by simp [Fin.lt_def, i1])
  set sk := (-1+min (sG i0) (sR i1))/2
  have hmin : -1 < min (sG i0) (sR i1) := lt_min (hsGin i0).1 hR01
  have hsk0 : -1 < sk := by simp only [sk]; linarith
  have hskG : sk < sG i0 := by have := min_le_left (sG i0) (sR i1); simp only [sk]; linarith
  have hskR : sk < sR i1 := by have := min_le_right (sG i0) (sR i1); simp only [sk]; linarith
  have hsk1 : sk < 1 := hskG.trans (hsGin i0).2
  have hσ2 : σ*σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set J := |mr-ml|
  have hJ : 0 < J := abs_pos.mpr (sub_ne_zero.mpr hm)
  set G := κ*(W*(J*(wR i0*(1+sk))))
  have hG : 0 < G := by have := hwRp i0; have : 0 < 1+sk := by linarith
                        positivity
  set C := 2*κ^2*W/((1-r1)^(2*K-1+1)*(1-s)^2)
  have h1r : 0 < 1-r1 := by linarith
  have h1s : 0 < 1-s := by linarith
  have hC : 0 < C := by positivity
  set d0 := min (min (re/4) ((r1-re)/4)) (min (δ/4) (G/(16*κ*W*M+1)))
  have hd0 : 0 < d0 := lt_min (lt_min (by linarith [hre.1]) (by linarith [hre.2]))
    (lt_min (by linarith) (by positivity))
  refine ⟨G/2, by positivity, (C^2)⁻¹, by positivity, d0, hd0, fun d hd hdd => ?_⟩
  have d1 : d ≤ re/4 := hdd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : d ≤ (r1-re)/4 := hdd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : d ≤ δ/4 := hdd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : d*(16*κ*W*M+1) ≤ G := by
    have := hdd.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  -- the node `s` sits at `re + σ d (s - sk)`
  set c := re-σ*d*sk
  have hnode (x : ℝ) : c+d*(σ*x)-re = σ*d*(x-sk) := by simp only [c]; ring
  have hwin (x : ℝ) (hx : |x| ≤ 1) : |c+d*(σ*x)-re| ≤ 2*d := by
    rw [hnode, abs_mul, abs_mul, hσa, abs_of_pos hd, one_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hd.le
    have := abs_le.mp hx; rw [abs_le]; constructor <;> linarith
  have hσ1 : |σ*d*sk| ≤ d := by
    rw [abs_mul, abs_mul, hσa, abs_of_pos hd, one_mul]
    exact mul_le_of_le_one_right hd.le (abs_le.mpr ⟨by linarith, hsk1.le⟩)
  have hσ1' := abs_le.mp hσ1
  have hc0 : 0 ≤ c := by simp only [c]; linarith [hre.1]
  have hcd : c+d < 1 := by simp only [c]; linarith [hre.2]
  have hcd1 : c+d ≤ r1 := by simp only [c]; linarith [hre.2]
  set w : Fin K → ℝ := fun i => W*wG i
  set w' : Fin K → ℝ := fun i => W*wR i
  set r : Fin K → ℝ := fun i => c+d*(σ*sG i)
  set r' : Fin K → ℝ := fun i => c+d*(σ*sR i)
  have hσne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hinj {t : Fin K → ℝ} (ht : StrictMono t) : Function.Injective fun i => c+d*(σ*t i) := fun i j hij => by
    have : d*(σ*t i) = d*(σ*t j) := by dsimp only at hij; linarith
    exact ht.injective (mul_left_cancel₀ hσne (mul_left_cancel₀ hd.ne' this))
  have hmomσ (j : ℕ) (hj : j < 2*K-1) : ∑ i, w i*(σ*sG i)^j = ∑ i, w' i*(σ*sR i)^j := by
    have e1 (u t : Fin K → ℝ) : ∑ i, W*u i*(σ*t i)^j = W*σ^j*∑ i, u i*t i^j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp only [w, w']; rw [e1, e1, hmom j hj]
  have hmomr (j : ℕ) (hj : j < 2*K-1) : ∑ i, w i*r i^j = ∑ i, w' i*r' i^j := by
    have e1 (u t : Fin K → ℝ) : ∑ i, u i*(c+d*t i)^j =
        ∑ l ∈ Finset.range (j+1), c^l*d^(j-l)*(j.choose l)*∑ i, u i*t i^(j-l) := by
      simp only [add_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]; ring
    simp only [r, r']
    rw [e1 w (fun i => σ*sG i), e1 w' (fun i => σ*sR i)]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hmomσ (j-l) (by omega)]
  have hpair : KinkPair re σ W d w r w' r' := by
    refine ⟨fun i => ⟨mul_pos hW (hwGp i), mul_pos hW (hwRp i)⟩, ⟨?_, ?_⟩, ⟨hinj hsGm, hinj hsRm⟩,
      fun i => ⟨hwin _ (hsGb i), hwin _ (hsRb i)⟩, hmomr, fun i => ?_, ⟨i0, ?_, fun i hi => ?_⟩⟩
    · simp only [w]; rw [← Finset.mul_sum, hwGs, mul_one]
    · simp only [w']; rw [← Finset.mul_sum, hwRs, mul_one]
    · simp only [r]; rw [hnode, show σ*(σ*d*(sG i-sk)) = σ*σ*(d*(sG i-sk)) by ring, hσ2, one_mul]
      exact mul_pos hd (by linarith [hG0 i])
    · simp only [r']; rw [hnode, show σ*(σ*d*(sR i0-sk)) = σ*σ*(d*(sR i0-sk)) by ring, hσ2, one_mul,
        show sR i0 = -1 from hsR0]
      exact mul_neg_of_pos_of_neg hd (by linarith)
    · simp only [r']; rw [hnode, show σ*(σ*d*(sR i-sk)) = σ*σ*(d*(sR i-sk)) by ring, hσ2, one_mul]
      exact mul_pos hd (by linarith [hR1 i hi])
  have hrin (x : ℝ) (hx : |x| ≤ 1) : c+d*(σ*x) ∈ Ioo (0:ℝ) 1 := by
    have := abs_le.mp (hwin x hx)
    constructor <;> linarith [hre.1, hre.2]
  -- slopes on the two sides of the threshold
  set μin := if σ = 1 then mr else ml
  set μout := if σ = 1 then ml else mr
  have hμ : |μout-μin| = J := by
    simp only [μin, μout, J]; split_ifs
    · exact abs_sub_comm _ _
    · rfl
  have hin (y : ℝ) (hy : |y-re| < δ) (h : 0 < σ*(y-re)) : |g y-g re-μin*(y-re)| ≤ M*(y-re)^2 := by
    rcases hσ with h' | h'
    · simp only [μin]; rw [ite_eq_left h']; rw [h', one_mul] at h; exact hR y hy (by linarith)
    · simp only [μin]; rw [ite_eq_right (by rw [h']; norm_num)]; rw [h'] at h; exact hL y hy (by linarith)
  have hout (y : ℝ) (hy : |y-re| < δ) (h : σ*(y-re) < 0) : |g y-g re-μout*(y-re)| ≤ M*(y-re)^2 := by
    rcases hσ with h' | h'
    · simp only [μout]; rw [ite_eq_left h']; rw [h', one_mul] at h; exact hL y hy (by linarith)
    · simp only [μout]; rw [ite_eq_right (by rw [h']; norm_num)]; rw [h'] at h; exact hR y hy (by linarith)
  -- remainders
  let ρ : ℝ → ℝ := fun y => g y-g re-μin*(y-re)
  have hsqb (y : ℝ) (hy : |y-re| ≤ 2*d) : M*(y-re)^2 ≤ 4*M*d^2 := by
    have : (y-re)^2 ≤ (2*d)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith
  have hrG (i : Fin K) : |ρ (r i)| ≤ 4*M*d^2 :=
    (hin _ ((hpair.window i).1.trans_lt (by linarith)) (hpair.first i)).trans (hsqb _ (hpair.window i).1)
  have hrR (i : Fin K) (hi : i ≠ i0) : |ρ (r' i)| ≤ 4*M*d^2 :=
    (hin _ ((hpair.window i).2.trans_lt (by linarith)) (by
      simp only [r']; rw [hnode, show σ*(σ*d*(sR i-sk)) = σ*σ*(d*(sR i-sk)) by ring, hσ2, one_mul]
      exact mul_pos hd (by linarith [hR1 i hi]))).trans (hsqb _ (hpair.window i).2)
  have hr0 : r' i0-re = -(σ*d*(1+sk)) := by simp only [r']; rw [hnode, show sR i0 = -1 from hsR0]; ring
  have hrR0 : |ρ (r' i0)-(μout-μin)*(r' i0-re)| ≤ 4*M*d^2 := by
    have h1 := hout (r' i0) ((hpair.window i0).2.trans_lt (by linarith)) (by
      rw [hr0, show σ*(-(σ*d*(1+sk))) = -(σ*σ*(d*(1+sk))) by ring, hσ2, one_mul]
      have : 0 < d*(1+sk) := mul_pos hd (by linarith)
      linarith)
    have h2 : ρ (r' i0)-(μout-μin)*(r' i0-re) = g (r' i0)-g re-μout*(r' i0-re) := by simp only [ρ]; ring
    rw [h2]; exact h1.trans (hsqb _ (hpair.window i0).2)
  -- the linear parts cancel
  have hlin : ∑ i, w' i*g (r' i)-∑ i, w i*g (r i) = ∑ i, w' i*ρ (r' i)-∑ i, w i*ρ (r i) := by
    have e1 (u t : Fin K → ℝ) : ∑ i, u i*g (t i) = ∑ i, u i*ρ (t i)+(g re-μin*re)*∑ i, u i*t i^0+
        μin*∑ i, u i*t i^1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [ρ]; ring
    rw [e1 w' r', e1 w r, hmomr 0 (by omega), hmomr 1 (by omega)]; ring
  have hsumw : ∑ i, w i = W := hpair.total.1
  have hsumw' : ∑ i, w' i = W := hpair.total.2
  set jump := w' i0*((μout-μin)*(r' i0-re))
  have hjump : |jump| = W*(J*(wR i0*(1+sk)))*d := by
    simp only [jump]
    rw [hr0, abs_mul, abs_mul (μout-μin), hμ, abs_neg, abs_mul (σ*d), abs_mul σ, hσa, abs_of_pos hd,
      abs_of_pos (by linarith : 0 < 1+sk),
      abs_of_pos (hpair.pos i0).2]
    simp only [w']; ring
  have hrem : |(∑ i, w' i*g (r' i)-∑ i, w i*g (r i))-jump| ≤ 8*W*M*d^2 := by
    rw [hlin]
    have e1 : ∑ i, w' i*ρ (r' i)-∑ i, w i*ρ (r i)-jump =
        ∑ i, w' i*(ρ (r' i)-if i = i0 then (μout-μin)*(r' i0-re) else 0)-∑ i, w i*ρ (r i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [jump]; ring
    have b1 : |∑ i, w' i*(ρ (r' i)-if i = i0 then (μout-μin)*(r' i0-re) else 0)| ≤ W*(4*M*d^2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hsumw', Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_pos (hpair.pos i).2]
      refine mul_le_mul_of_nonneg_left ?_ (hpair.pos i).2.le
      by_cases hi : i = i0
      · rw [ite_eq_left hi, hi]; exact hrR0
      · rw [ite_eq_right hi, sub_zero]; exact hrR i hi
    have b2 : |∑ i, w i*ρ (r i)| ≤ W*(4*M*d^2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hsumw, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_pos (hpair.pos i).1]
      exact mul_le_mul_of_nonneg_left (hrG i) (hpair.pos i).1.le
    rw [e1]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ W*(4*M*d^2)+W*(4*M*d^2) := add_le_add b1 b2
      _ = _ := by ring
  set Δ := ∑ i, w' i*g (r' i)-∑ i, w i*g (r i)
  have hΔ : κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i) = κ*Δ := by simp only [Δ]; ring
  have hGd : κ*|jump| = G*d := by rw [hjump]; simp only [G]; ring
  have hremd : κ*(8*W*M*d^2) ≤ G*d/2 := by
    have h1 : d*(16*κ*W*M) ≤ G := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hd.le
    calc κ*(8*W*M*d^2) = d*(16*κ*W*M)*d/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 zero_le_two
  have hlow : |jump|-|Δ| ≤ 8*W*M*d^2 := by
    have := abs_sub_abs_le_abs_sub jump Δ; rw [abs_sub_comm jump Δ] at this
    exact this.trans hrem
  have hup : |Δ|-|jump| ≤ 8*W*M*d^2 := (abs_sub_abs_le_abs_sub Δ jump).trans hrem
  have hlow' := mul_le_mul_of_nonneg_left hlow hκ.le
  have hup' := mul_le_mul_of_nonneg_left hup hκ.le
  rw [mul_sub, hGd] at hlow' hup'
  refine ⟨w, r, w', r', hpair, fun i => ⟨hrin _ (hsGb i), hrin _ (hsRb i)⟩, ?_, ?_, fun N T v hv Ev hEv h0 h1 => ?_⟩
  · rw [hΔ, abs_mul, abs_of_pos hκ]; linarith
  · rw [hΔ, abs_mul, abs_of_pos hκ]
    have : 0 < G*d := mul_pos hG hd
    linarith
  · have hr1i (i : Fin K) : 1-r i ≠ 0 := by have := (hrin _ (hsGb i)).2; simp only [r]; linarith
    have hr1i' (i : Fin K) : 1-r' i ≠ 0 := by have := (hrin _ (hsRb i)).2; simp only [r']; linarith
    have hgap := Paper1Revision88.matched_response_gap (2*K-1) a κ c d W s hc0 hd.le (by linarith) hcd (by
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))).trans hs
        exact div_le_div_of_nonneg_left hW.le h1r (by linarith)) hs1 w (fun i => σ*sG i) w' (fun i => σ*sR i)
      (fun i => w i/(1-r i)) (fun i => 1-r i) (fun i => w' i/(1-r' i)) (fun i => 1-r' i)
      (fun i => (hpair.pos i).1.le) (fun i => (hpair.pos i).2.le) hsumw.le hsumw'.le
      (fun i => by rw [abs_mul, hσa, one_mul]; exact hsGb i) (fun i => by rw [abs_mul, hσa, one_mul]; exact hsRb i)
      hmomσ (fun i => by simp only [r]; ring) (fun i => by simp only [r']; ring)
      (fun i => div_mul_cancel₀ _ (hr1i i)) (fun i => div_mul_cancel₀ _ (hr1i' i)) T
    have hCle : 2*κ^2*W/((1-(c+d))^(2*K-1+1)*(1-s)^2)*d^(2*K-1) ≤ C*d^(2*K-1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact pow_le_pow_left₀ h1r.le (by linarith) _
    have hcd' : 0 < 1-(c+d) := by linarith
    have hgap' := hgap.trans (pow_le_pow_left₀ (by positivity) hCle 2)
    have ht := Paper1Revision88.reset_test_bound (resetMean a κ w r) (resetMean a κ w' r') (C*d^(2*K-1)) N T hgap' v hv
      (1/4) (1/4) (by norm_num) Ev hEv h0 h1
    have e1 : (C*d^(2*K-1))^2 = C^2*d^(4*K-2) := by
      rw [mul_pow, ← pow_mul]; congr 2; omega
    rw [e1] at ht
    rw [div_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    norm_num at ht
    linarith

end Kink

/-! ### The exit and the cap -/

section Instruments

/-- The pre-policy scale is positive; `incidence` is the function `g` of the paper. -/
theorem exit_incidence (β b τ V T r : ℝ) (hβ : 0 < β) (hb : 0 < b) (hV : 0 < V) :
    incidence (β/b) (max (β*V-τ*T) 0/(b*V)) r = 1/(1-r)+(-(1/(β*V*(1-r))))*max (β*V-τ*T) 0 := by
  unfold incidence
  by_cases h : 1-r = 0
  · rw [h]; simp
  · field_simp; ring

/-- A quadratic remainder on one side gives a one-sided derivative. -/
theorem deriv_of_remainder {g : ℝ → ℝ} {x m M δ : ℝ} (hδ : 0 < δ) {S : Set ℝ}
    (h : ∀ y ∈ S, |y-x| < δ → |g y-g x-m*(y-x)| ≤ M*(y-x)^2) : HasDerivWithinAt g m S x := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun y => g y-g x-(y-x) • m) =O[𝓝[S] x] fun y => (y-x)^2 := by
    refine Asymptotics.IsBigO.of_bound M ?_
    have h2 : ∀ᶠ y in 𝓝[S] x, |y-x| < δ := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hyS
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul, mul_comm (y-x) m]
    exact h y hyS hy
  refine h1.trans_isLittleO ?_
  have h3 : (fun y : ℝ => (y-x)^2) =o[𝓝 x] fun y => y-x := by
    have h4 : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 (x-x)) := (continuous_id.sub continuous_const).tendsto x
      rwa [sub_self] at this
    have h5 := (Asymptotics.isLittleO_one_iff ℝ).mpr h4
    have h6 := h5.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ => y-x) (𝓝 x))
    simpa [pow_two] using h6
  exact h3.mono nhdsWithin_le_nhds

/-- **An instrument whose incidence has the form `A + B max(m, 0)` near an interior memory.** `ε = ±1` is the sign of
`m` in the first population: every group has `ε m > 0` there, and in the second exactly one group has `ε m < 0`. -/
theorem kink_instrument (K : ℕ) (hK : 2 ≤ K) (a κ W s r1 re : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hre : re ∈ Ioo 0 r1)
    (hr1 : r1 < 1) (hs : |a|+|κ| * (W/(1-r1)) ≤ s) (hs1 : s < 1) (A B m g : ℝ → ℝ) (hA : ContDiffAt ℝ 2 A re)
    (hB : ContDiffAt ℝ 2 B re) (hm : ContDiffAt ℝ 2 m re) (h0 : m re = 0) (h1 : deriv m re ≠ 0) (hB0 : B re ≠ 0)
    (hg : ∀ᶠ y in 𝓝 re, g y = A y+B y*max (m y) 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (∃ mr ml, mr ≠ ml ∧ HasDerivWithinAt g mr (Ici re) re ∧ HasDerivWithinAt g ml (Iic re) re) ∧
      ∃ σ : ℝ, ∃ cgap > 0, ∃ cstar > 0, ∃ d0 > 0, ∀ d, 0 < d → d ≤ d0 → ∃ w r w' r' : Fin K → ℝ,
        KinkPair re σ W d w r w' r' ∧ (∀ i, 0 < ε*m (r i)) ∧
        (∃ i0, ε*m (r' i0) < 0 ∧ ∀ i, i ≠ i0 → 0 < ε*m (r' i)) ∧
        cgap*d ≤ |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ∧
        |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ≤ 4*cgap*d ∧
        ∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ Ev : Set (ObservationRecord (N*T)), MeasurableSet Ev →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetMean a κ w r)) v).real Ev ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetMean a κ w' r')) v).real Evᶜ ≤ 1/4 →
          cstar*v/d^(4*K-2) ≤ N := by
  obtain ⟨mr, ml, hne, M, hM, δ1, hδ1, hsign, hR, hL⟩ := kink_of_branches hA hB hm h0 h1 hB0
  obtain ⟨δ2, hδ2, hg2⟩ := Metric.eventually_nhds_iff.mp hg
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hgx : g re = A re := by
    have := hg2 (y := re) (by rw [dist_self]; exact hδ2)
    rw [this, h0, max_self, mul_zero, add_zero]
  have hgy (y : ℝ) (hy : |y-re| < δ) : g y = A y+B y*max (m y) 0 :=
    hg2 (by rw [Real.dist_eq]; exact hy.trans_le (min_le_right _ _))
  have hR' (y : ℝ) (hy : |y-re| < δ) (h : re ≤ y) : |g y-g re-mr*(y-re)| ≤ M*(y-re)^2 := by
    rw [hgy y hy, hgx]; exact hR y (hy.trans_le (min_le_left _ _)) h
  have hL' (y : ℝ) (hy : |y-re| < δ) (h : y ≤ re) : |g y-g re-ml*(y-re)| ≤ M*(y-re)^2 := by
    rw [hgy y hy, hgx]; exact hL y (hy.trans_le (min_le_left _ _)) h
  refine ⟨⟨mr, ml, hne, deriv_of_remainder hδ fun y hy h => hR' y h hy,
    deriv_of_remainder hδ fun y hy h => hL' y h hy⟩, ?_⟩
  -- the side on which `ε m > 0`
  obtain ⟨σ, hσ, hσm⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : ℝ, (0 < σ*z ↔ 0 < ε*(deriv m re*z)) ∧
      (σ*z < 0 ↔ ε*(deriv m re*z) < 0) := by
    have hp : ε*deriv m re ≠ 0 := mul_ne_zero (by rcases hε with h | h <;> rw [h] <;> norm_num) h1
    rcases lt_or_gt_of_ne hp with h | h
    · refine ⟨-1, Or.inr rfl, fun z => ?_⟩
      rw [← mul_assoc]
      constructor <;> constructor <;> intro h' <;> nlinarith
    · refine ⟨1, Or.inl rfl, fun z => ?_⟩
      rw [← mul_assoc, one_mul]
      constructor <;> constructor <;> intro h'
      · exact mul_pos h h'
      · exact (pos_iff_pos_of_mul_pos h').mp h
      · exact mul_neg_of_pos_of_neg h h'
      · exact neg_of_mul_neg_right h' h.le
  have hσε (y : ℝ) (hy : |y-re| < δ) : (0 < σ*(y-re) ↔ 0 < ε*m y) ∧ (σ*(y-re) < 0 ↔ ε*m y < 0) := by
    obtain ⟨s1, s2⟩ := hsign y (hy.trans_le (min_le_left _ _))
    obtain ⟨t1, t2⟩ := hσm (y-re)
    rcases hε with h | h
    · rw [h] at t1 t2 ⊢; simp only [one_mul] at t1 t2 ⊢; exact ⟨t1.trans s1, t2.trans s2⟩
    · rw [h] at t1 t2 ⊢; simp only [neg_one_mul, neg_pos, neg_lt_zero] at t1 t2 ⊢
      exact ⟨t1.trans s2, t2.trans s1⟩
  obtain ⟨cgap, hcg, cstar, hcs, d0, hd0, hmain⟩ := kinked_pairs K hK a κ W s r1 re hκ hW hre hr1 hs hs1 g mr ml hne
    M hM
    δ hδ hR' hL' σ hσ
  refine ⟨σ, cgap, hcg, cstar, hcs, min d0 (δ/4), lt_min hd0 (by linarith), fun d hd hdd => ?_⟩
  obtain ⟨w, r, w', r', hpair, -, e1, e2, e3⟩ := hmain d hd (hdd.trans (min_le_left _ _))
  have hd4 : d ≤ δ/4 := hdd.trans (min_le_right _ _)
  have hw1 (i : Fin K) : |r i-re| < δ := (hpair.window i).1.trans_lt (by linarith)
  have hw2 (i : Fin K) : |r' i-re| < δ := (hpair.window i).2.trans_lt (by linarith)
  refine ⟨w, r, w', r', hpair, fun i => (hσε _ (hw1 i)).1.mp (hpair.first i), ?_, e1, e2, e3⟩
  obtain ⟨i0, h2, h3⟩ := hpair.second
  exact ⟨i0, (hσε _ (hw2 i0)).2.mp h2, fun i hi => (hσε _ (hw2 i)).1.mp (h3 i hi)⟩

/-- **Proposition S20.1(iii) and Theorem S22.3(ii), exit under a proportional tax.** `V` and `T` are the signal
variance and the expected turnover per unit of scale as functions of the memory rate, twice continuously
differentiable near `re` with `V(re) > 0`; the margin `β V - τ T` has a transversal zero at the interior memory `re`.
Then the incidence `g(r) = (1 - q¹/q⁰)/(1-r)` has two different one-sided slopes at `re`. In the reset model with any
common noise variance there are, for every small spacing `Δη = d`, moment-matched pairs of `K`-group populations, in
the first every group stays active (`β V - τ T > 0`), in the second exactly one exits (`β V - τ T < 0`), whose budget
reductions `κ ∑ w_i g(r_i)` differ by order `Δη`, and telling them apart with both error probabilities at most `1/4`
takes `N ≥ c_* σ² (Δη)^{-(4K-2)}` records. The constants are fixed before `Δη`. -/
theorem supp_S20_1_iii (K : ℕ) (hK : 2 ≤ K) (a κ W s r1 re : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hre : re ∈ Ioo 0 r1)
    (hr1 : r1 < 1) (hs : |a|+|κ| * (W/(1-r1)) ≤ s) (hs1 : s < 1) (β b τ : ℝ) (hβ : 0 < β) (hb : 0 < b) (V T : ℝ → ℝ)
    (hV : ContDiffAt ℝ 2 V re) (hT : ContDiffAt ℝ 2 T re) (hV0 : 0 < V re) (hzero : β*V re-τ*T re = 0)
    (htrans : deriv (fun r => β*V r-τ*T r) re ≠ 0) :
    let g := fun r => incidence (β/b) (max (β*V r-τ*T r) 0/(b*V r)) r
    (∃ mr ml, mr ≠ ml ∧ HasDerivWithinAt g mr (Ici re) re ∧ HasDerivWithinAt g ml (Iic re) re) ∧
      ∃ σ : ℝ, ∃ cgap > 0, ∃ cstar > 0, ∃ d0 > 0, ∀ d, 0 < d → d ≤ d0 → ∃ w r w' r' : Fin K → ℝ,
        KinkPair re σ W d w r w' r' ∧ (∀ i, 0 < β*V (r i)-τ*T (r i)) ∧
        (∃ i0, β*V (r' i0)-τ*T (r' i0) < 0 ∧ ∀ i, i ≠ i0 → 0 < β*V (r' i)-τ*T (r' i)) ∧
        cgap*d ≤ |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ∧
        |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ≤ 4*cgap*d ∧
        ∀ (N T' : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ Ev : Set (ObservationRecord (N*T')), MeasurableSet Ev →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w r)) v).real Ev ≤ 1/4 →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w' r')) v).real Evᶜ ≤ 1/4 →
          cstar*v/d^(4*K-2) ≤ N := by
  intro g
  have hre1 : 1-re ≠ 0 := by linarith [hre.2]
  have hden : ContDiffAt ℝ 2 (fun r : ℝ => 1-r) re := contDiffAt_const.sub contDiffAt_id
  have h := kink_instrument K hK a κ W s r1 re hκ hW hre hr1 hs hs1 (fun r => 1/(1-r)) (fun r => -(1/(β*V r*(1-r))))
    (fun r => β*V r-τ*T r) g (contDiffAt_const.div hden hre1)
    (contDiffAt_const.div ((contDiffAt_const.mul hV).mul hden) (mul_ne_zero (mul_pos hβ hV0).ne' hre1)).neg
    ((contDiffAt_const.mul hV).sub (contDiffAt_const.mul hT)) hzero htrans
    (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (mul_pos hβ hV0).ne' hre1))) (by
      filter_upwards [hV.continuousAt.eventually (lt_mem_nhds hV0)] with r hr
      exact exit_incidence β b τ (V r) (T r) r hβ hb hr) 1 (Or.inl rfl)
  simpa only [one_mul] using h

/-- The incidence of a cap, with `u` the scale without the cap and `q0` the pre-policy scale. -/
theorem cap_incidence (q0 u T c r : ℝ) (hq0 : 0 < q0) (hT : 0 < T) :
    incidence q0 (min (c/T) u) r = (1-u/q0)/(1-r)+1/(q0*T*(1-r))*max (u*T-c) 0 := by
  have h1 : min (c/T) u = u-max (u*T-c) 0/T := by
    rcases le_total u (c/T) with h | h
    · have h2 : u*T ≤ c := by rwa [le_div_iff₀ hT] at h
      rw [min_eq_right h, max_eq_right (by linarith), zero_div, sub_zero]
    · have h2 : c ≤ u*T := by rwa [div_le_iff₀ hT] at h
      rw [min_eq_left h, max_eq_left (by linarith)]; field_simp; ring
  unfold incidence
  rw [h1]
  by_cases h : 1-r = 0
  · rw [h]; simp
  · field_simp; ring

/-- **Proposition S20.1(iv) and Theorem S22.3(iii), a turnover cap.** `u` is the scale without the cap and `T` the
expected turnover per unit of scale, twice continuously differentiable near the interior memory `re`, `T(re) > 0`;
the unconstrained turnover `u T` crosses the cap `c > 0` transversally at `re`. Then the incidence has two different
one-sided slopes at `re`, and the pairs of part (iii) exist: in the first population the cap binds for no group (`u T
< c`), in the second for exactly one (`u T > c`), their budget reductions differ by order `Δη`, and a test between
them, so also any decision whether the cap binds, takes `N ≥ c_* σ² (Δη)^{-(4K-2)}` records. -/
theorem supp_S20_1_iv (K : ℕ) (hK : 2 ≤ K) (a κ W s r1 re : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hre : re ∈ Ioo 0 r1)
    (hr1 : r1 < 1) (hs : |a|+|κ| * (W/(1-r1)) ≤ s) (hs1 : s < 1) (q0 c : ℝ) (hq0 : 0 < q0) (u T : ℝ → ℝ)
    (hu : ContDiffAt ℝ 2 u re) (hT : ContDiffAt ℝ 2 T re) (hT0 : 0 < T re) (hcross : u re*T re = c)
    (htrans : deriv (fun r => u r*T r) re ≠ 0) :
    let g := fun r => incidence q0 (min (c/T r) (u r)) r
    (∃ mr ml, mr ≠ ml ∧ HasDerivWithinAt g mr (Ici re) re ∧ HasDerivWithinAt g ml (Iic re) re) ∧
      ∃ σ : ℝ, ∃ cgap > 0, ∃ cstar > 0, ∃ d0 > 0, ∀ d, 0 < d → d ≤ d0 → ∃ w r w' r' : Fin K → ℝ,
        KinkPair re σ W d w r w' r' ∧ (∀ i, u (r i)*T (r i) < c) ∧
        (∃ i0, c < u (r' i0)*T (r' i0) ∧ ∀ i, i ≠ i0 → u (r' i)*T (r' i) < c) ∧
        cgap*d ≤ |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ∧
        |κ*∑ i, w' i*g (r' i)-κ*∑ i, w i*g (r i)| ≤ 4*cgap*d ∧
        ∀ (N T' : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ Ev : Set (ObservationRecord (N*T')), MeasurableSet Ev →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w r)) v).real Ev ≤ 1/4 →
          (gaussianRecordLaw (N*T') (p1RepeatedMean N T' (resetMean a κ w' r')) v).real Evᶜ ≤ 1/4 →
          cstar*v/d^(4*K-2) ≤ N := by
  intro g
  have hre1 : 1-re ≠ 0 := by linarith [hre.2]
  have hden : ContDiffAt ℝ 2 (fun r : ℝ => 1-r) re := contDiffAt_const.sub contDiffAt_id
  have hne : q0*T re*(1-re) ≠ 0 := mul_ne_zero (mul_pos hq0 hT0).ne' hre1
  have h := kink_instrument K hK a κ W s r1 re hκ hW hre hr1 hs hs1 (fun r => (1-u r/q0)/(1-r))
    (fun r => 1/(q0*T r*(1-r))) (fun r => u r*T r-c) g ((contDiffAt_const.sub (hu.div_const q0)).div hden hre1)
    (contDiffAt_const.div ((contDiffAt_const.mul hT).mul hden) hne) ((hu.mul hT).sub contDiffAt_const)
    (by rw [hcross, sub_self]) (by rw [deriv_sub_const]; exact htrans) (one_div_ne_zero hne) (by
      filter_upwards [hT.continuousAt.eventually (lt_mem_nhds hT0)] with r hr
      exact cap_incidence q0 (u r) (T r) c r hq0 hr) (-1) (Or.inr rfl)
  simpa only [neg_one_mul, neg_pos, neg_lt_zero, sub_neg, sub_pos] using h

end Instruments

end Paper1Revision95D
