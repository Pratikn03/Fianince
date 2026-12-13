import PublicationRevision90f

/-!
# Paper 1, Revision 90: the hypotheses of Theorem 7.3(iii) and Proposition S16.1 can be met

`hypotheses_met`: for all dealer primitives with `D_min < 1` (that is, `Λ₀ > 0`), every `K ≥ 2` and every center, there
are margins and a total weight such that for all small spacings the scaled Gauss and Gauss-Radau rules, with `g = 1`,
satisfy every hypothesis: matched moments of order `0, …, 2K-2`, unequal moments of order `2K-1`, principal roots, the
slope bound on `[D_A - δ₁, 1]`, the distance from the floor, and budgets at most `1 - m`.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

namespace Paper1Revision90

open CurrentMM (p1KappaMinus p1SM p1PostBudgetFn)
open Paper1Revision88 (Primitives kappaLow loopBudget PrincipalRoot)
open Paper1Revision33 (effectiveMass finiteStieltjes)

/-- A lower bound on the secants to the left of a point is a lower bound on the derivative there. -/
theorem deriv_ge_of_left_secants {F : ℝ → ℝ} {d x ν : ℝ} (hd : d < x) (hF : DifferentiableAt ℝ F x)
    (h : ∀ y ∈ Ioo d x, ν*(x-y) ≤ F x-F y) : ν ≤ deriv F x := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt).mono_left
    (nhdsWithin_mono x fun y (hy : y ∈ Iio x) => hy.ne)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with y hy
  have h2 : 0 < x-y := sub_pos.mpr hy.2
  rw [slope_comm, slope_def_field, le_div_iff₀ h2]
  exact h y hy

theorem postCutF_differentiable {a A sF sX θ : ℝ} (hp : Primitives a A sF sX) {K : ℕ} (w r : Fin K → ℝ) {x : ℝ}
    (hx : dealerFloor a A sF sX < x) (hr : ∀ i, r i < x) :
    DifferentiableAt ℝ (postCutF a A sF sX θ (p1SM Finset.univ w r)) x := by
  have hA := hp.A0
  have hF := hp.F0
  have hX := hp.X0
  have ht : 0 < 2*A*sF*sX := by positivity
  unfold dealerFloor at hx
  have hpos : 0 < (x-a)^2-4*A^2*sF^2*sX^2 := by
    have e : (x-a)^2-4*A^2*sF^2*sX^2 = (x-a-2*A*sF*sX)*(x-a+2*A*sF*sX) := by ring
    rw [e]; exact mul_pos (by linarith) (by linarith)
  have hκ : DifferentiableAt ℝ (fun D => kappaLow a A sF sX D) x := by
    unfold kappaLow p1KappaMinus
    have hs : DifferentiableAt ℝ (fun D : ℝ => Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2)) x :=
      DifferentiableAt.sqrt (by fun_prop) hpos.ne'
    exact (differentiableAt_id.mul ((differentiableAt_id.sub_const a).sub hs)).div_const _
  have hS : DifferentiableAt ℝ (p1SM Finset.univ w r) x := by
    unfold p1SM
    refine DifferentiableAt.fun_sum fun i _ => ?_
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) (sub_pos.mpr (hr i)).ne'
  exact (differentiableAt_id.sub_const 1).add (((differentiableAt_const θ).mul hκ).mul hS)

/-- The feedback term `κ_-(z) S_M(z)` on `[max(D_min, r̄) + μ, 1]`: positive, at most a constant times the total weight,
and Lipschitz with a constant times the total weight. The constant depends on the dealer primitives and `μ` only. -/
theorem feedback_bounds {a A sF sX μ : ℝ} (hp : Primitives a A sF sX) (hμ : 0 < μ) :
    ∃ C > 0, ∀ {K : ℕ} (w r : Fin K → ℝ) (rbar W : ℝ), (∀ i, 0 ≤ w i) → (∀ i, r i ∈ Icc 0 rbar) → ∑ i, w i = W →
      0 < W → 0 ≤ rbar → ∀ d, dealerFloor a A sF sX+μ ≤ d → rbar+μ ≤ d →
      (∀ z ∈ Icc d 1, 0 < kappaLow a A sF sX z*p1SM Finset.univ w r z ∧
        kappaLow a A sF sX z*p1SM Finset.univ w r z ≤ C*W) ∧
      ∀ x ∈ Icc d 1, ∀ y ∈ Icc d 1, |kappaLow a A sF sX x*p1SM Finset.univ w r x-
        kappaLow a A sF sX y*p1SM Finset.univ w r y| ≤ C*W*|x-y| := by
  have hA := hp.A0
  have hX2 : 0 < sX^2 := pow_pos hp.X0 2
  have hF2 : 0 < sF^2 := pow_pos hp.F0 2
  have hafl := floor_gt hp
  set k1 := 1/(2*A*sX^2) with hk1
  have hk10 : 0 < k1 := by positivity
  set L := (1+1/μ)/(2*A*sX^2)+k1/μ with hL
  have hL0 : 0 < L := by positivity
  refine ⟨k1/μ+(L/μ+k1/μ^2), by positivity, ?_⟩
  intro K w r rbar W hw hr hsum hW0 hrb0 d hd1 hd2
  have S1 (z : ℝ) (hz : z ∈ Icc d 1) : W ≤ p1SM Finset.univ w r z ∧ p1SM Finset.univ w r z ≤ W/μ := by
    have h := Paper1Revision33.finite_stieltjes_mass_bounds Finset.univ w r rbar μ z hμ (hd2.trans hz.1) hz.2
      (fun i _ => hw i) fun i _ => hr i
    rw [hsum] at h; exact h
  have κ1 (z : ℝ) (hz : z ∈ Icc d 1) : 0 < kappaLow a A sF sX z ∧ kappaLow a A sF sX z ≤ k1 := by
    have h0 : a < z := by linarith [hz.1]
    have h1 := CurrentMM.p1_kappaMinus_pos a A (sF^2) (sX^2) z hA hF2 hX2 (hp.a0.trans_lt h0) h0
    have h2 := CurrentMM.p1_kappaMinus_abs_le a A (sF^2) (sX^2) z hp.a0 hA hF2 hX2 h0 hz.2
    rw [abs_of_pos h1] at h2; exact ⟨h1, h2⟩
  have hKW : 0 ≤ (L/μ+k1/μ^2)*W := by positivity
  have hKW' : 0 ≤ k1/μ*W := by positivity
  refine ⟨fun z hz => ⟨mul_pos (κ1 z hz).1 (hW0.trans_le (S1 z hz).1), ?_⟩, fun x hx y hy => ?_⟩
  · refine (mul_le_mul (κ1 z hz).2 (S1 z hz).2 (hW0.trans_le (S1 z hz).1).le hk10.le).trans ?_
    have e : k1*(W/μ) = k1/μ*W := by ring
    rw [e, add_mul]; linarith
  · have S2 : |p1SM Finset.univ w r x-p1SM Finset.univ w r y| ≤ W/μ^2*|x-y| := by
      have h := Paper1Revision33.finite_stieltjes_lipschitz Finset.univ w r rbar μ x y hμ (hd2.trans hx.1)
        (hd2.trans hy.1) (fun i _ => hw i) fun i _ => (hr i).2
      rw [hsum] at h; exact h
    have κ2 : |kappaLow a A sF sX x-kappaLow a A sF sX y| ≤ L*|x-y| := by
      have h1 := impact_lipschitz hp hμ (hd1.trans hx.1) (hd1.trans hy.1) hx.2 hy.2
      have hay : a < y := by linarith [hy.1]
      have hy0 : 0 < y := hp.a0.trans_lt hay
      have hx0 : 0 < x := by linarith [hx.1, hp.a0]
      obtain ⟨h2, h3⟩ := impact_le hp hμ hay (by linarith [hy.1]) hy.2
      have e : kappaLow a A sF sX x-kappaLow a A sF sX y =
          x*(kappaLow a A sF sX x/x-kappaLow a A sF sX y/y)+kappaLow a A sF sX y/y*(x-y) := by field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos h2, hL, add_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
      exact (mul_le_mul hx.2 h1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have e : kappaLow a A sF sX x*p1SM Finset.univ w r x-kappaLow a A sF sX y*p1SM Finset.univ w r y =
        (kappaLow a A sF sX x-kappaLow a A sF sX y)*p1SM Finset.univ w r x+
          kappaLow a A sF sX y*(p1SM Finset.univ w r x-p1SM Finset.univ w r y) := by ring
    have hSx := hW0.trans_le (S1 x hx).1
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hSx, abs_of_pos (κ1 y hy).1]
    have h2 := mul_le_mul κ2 (S1 x hx).2 hSx.le (by positivity)
    have h3 := mul_le_mul (κ1 y hy).2 S2 (abs_nonneg _) hk10.le
    refine (add_le_add h2 h3).trans ?_
    have e2 : L*|x-y| * (W/μ)+k1*(W/μ^2*|x-y|) = (L/μ+k1/μ^2)*W*|x-y| := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [add_mul (k1/μ)]; linarith

/-- The budget formula gives a margin `μ²` when `D - ā ≥ μ` and `S(D) ≤ S(1)/μ`. -/
theorem budget_margin {a D μ S1 SD : ℝ} (ha : 0 ≤ a) (hμ : 0 < μ) (hD1 : D ≤ 1) (hDa : μ ≤ D-a) (hSD : 0 < SD)
    (hS : μ*SD ≤ S1) : 1-(1-a/D)*S1/SD ≤ 1-μ^2 := by
  have hD0 : 0 < D := by linarith
  have c1 : μ ≤ 1-a/D := by
    have h : 1-a/D = (D-a)/D := by field_simp
    rw [h]
    exact hDa.trans (le_div_self (by linarith) hD0 hD1)
  have c2 : μ ≤ S1/SD := by rw [le_div_iff₀ hSD]; exact hS
  have c3 : μ*μ ≤ (1-a/D)*(S1/SD) := mul_le_mul c1 c2 hμ.le (hμ.le.trans c1)
  rw [mul_div_assoc, pow_two]; linarith

/-- **Small total weight.** With total weight `W` below a bound that depends only on the dealer primitives and `r̄`, the
principal root exists within `μ` of `1`, the slope of `F(·; 1)` is at least `1/2` on `[D - μ, 1]`, and the budget is at
most `1 - μ²`, where `μ = (1 - max(D_min, r̄))/4`. -/
theorem small_weight {a A sF sX rbar : ℝ} (hp : Primitives a A sF sX) (hfl : dealerFloor a A sF sX < 1)
    (hrb : rbar < 1) : ∃ W > 0, ∀ {K : ℕ}, 0 < K → ∀ (w r : Fin K → ℝ), (∀ i, 0 < w i) → (∀ i, r i ∈ Icc 0 rbar) →
      ∑ i, w i = W → let μ := (1-max (dealerFloor a A sF sX) rbar)/4
      ∃ D, PrincipalRoot a A sF sX w r D ∧ max (dealerFloor a A sF sX) rbar+μ ≤ D-μ ∧
        (∀ z ∈ Icc (D-μ) 1, 1/2 ≤ deriv (postCutF a A sF sX 1 (p1SM Finset.univ w r)) z) ∧
        loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass w r D a) r ≤ 1-μ^2 := by
  set M0 := max (dealerFloor a A sF sX) rbar with hM0
  have hM1 : M0 < 1 := max_lt hfl hrb
  set μ := (1-M0)/4 with hμd
  have hμ : 0 < μ := by rw [hμd]; linarith
  have hM0f : dealerFloor a A sF sX ≤ M0 := le_max_left _ _
  have hM0r : rbar ≤ M0 := le_max_right _ _
  have hafl := floor_gt hp
  have hM4 : M0+4*μ = 1 := by rw [hμd]; ring
  obtain ⟨C, hC, hcon⟩ := feedback_bounds hp hμ
  have hμ1 : μ ≤ 1 := by linarith [hp.a0]
  refine ⟨μ/(2*C), by positivity, ?_⟩
  intro K hK w r hw hr hsum
  have hrb0 : 0 ≤ rbar := (hr ⟨0, hK⟩).1.trans (hr ⟨0, hK⟩).2
  have hCW : C*(μ/(2*C)) = μ/2 := by field_simp
  obtain ⟨b1, b2⟩ := hcon w r rbar _ (fun i => (hw i).le) hr hsum (by positivity) hrb0 (M0+μ) (by linarith)
    (by linarith)
  rw [hCW] at b1 b2
  set S := p1SM Finset.univ w r with hS
  have hsec (x y : ℝ) (hy : M0+μ ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
      1/2*(x-y) ≤ postCutF a A sF sX 1 S x-postCutF a A sF sX 1 S y := by
    have h1 := (abs_le.mp (b2 x ⟨hy.trans hyx, hx1⟩ y ⟨hy, hyx.trans hx1⟩)).1
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h1
    have h2 : μ/2*(x-y) ≤ 1/2*(x-y) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hyx)
    unfold postCutF
    rw [one_mul, one_mul]; linarith
  have hFl : postCutF a A sF sX 1 S (1-μ) < 0 := by
    have h1 := (b1 (1-μ) ⟨by linarith, by linarith⟩).2
    unfold postCutF
    rw [one_mul]; linarith
  have hF1 : 0 < postCutF a A sF sX 1 S 1 := by
    have h1 := (b1 1 ⟨by linarith, le_rfl⟩).1
    unfold postCutF
    rw [one_mul, sub_self, zero_add]; exact h1
  have hdiff (x : ℝ) (hx : M0 < x) : DifferentiableAt ℝ (postCutF a A sF sX 1 S) x :=
    postCutF_differentiable hp w r (hM0f.trans_lt hx) fun i => ((hr i).2.trans hM0r).trans_lt hx
  have hcont : ContinuousOn (postCutF a A sF sX 1 S) (Icc (1-μ) 1) := fun x hx =>
    (hdiff x (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨D, hD, hD0, hDl⟩ := exists_largest_root (by linarith) hcont hFl hF1
  have hMD : M0 < D := by linarith [hD.1]
  have hrD (i : Fin K) : r i < D := ((hr i).2.trans hM0r).trans_lt hMD
  have hprin : PrincipalRoot a A sF sX w r D := by
    refine ⟨⟨hM0f.trans_lt hMD, hrD, hD.2.le, hD0⟩, fun z hz => ?_⟩
    by_contra hcon
    exact hDl z ⟨not_le.mp hcon, hz.2.2.1⟩ hz.2.2.2
  refine ⟨D, hprin, by linarith [hD.1], fun z hz => ?_, ?_⟩
  · have hz1 : M0+μ < z := by linarith [hD.1, hz.1]
    exact deriv_ge_of_left_secants hz1 (hdiff z (by linarith)) fun y hy => hsec z y hy.1.le hy.2.le hz.2
  · have hW0 : 0 < μ/(2*C) := by positivity
    have s1 (z : ℝ) (hz : rbar+μ ≤ z) (hz1 : z ≤ 1) : μ/(2*C) ≤ S z ∧ S z ≤ μ/(2*C)/μ := by
      have h := Paper1Revision33.finite_stieltjes_mass_bounds Finset.univ w r rbar μ z hμ hz hz1
        (fun i _ => (hw i).le) fun i _ => hr i
      rw [hsum] at h; exact h
    have c1 := s1 D (by linarith [hD.1]) hD.2.le
    have c2 := s1 1 (by linarith) le_rfl
    have hSD : 0 < S D := hW0.trans_le c1.1
    have hb := budget_at_root (θ := 1) hp (by linarith : a < D) (fun i => (hrD i).ne)
      (fun i => ((hr i).2.trans_lt hrb).ne) hSD.ne' hD0
    simp only [one_mul] at hb
    rw [hb]
    have h3 := c1.2
    rw [le_div_iff₀ hμ] at h3
    exact budget_margin hp.a0 hμ hD.2.le (by linarith [hD.1]) hSD (by linarith [c2.1])

/-- **The hypotheses of Main Theorem 7.3(iii) (at `θ = 1`) and of Proposition S16.1 can be met**, for every `K ≥ 2`,
all dealer primitives with `D_min < 1`, every center `r_c ∈ (0, r̄)`, and all small spacings; here `g = 1`. -/
theorem hypotheses_met {K : ℕ} (hK : 2 ≤ K) {a A sF sX rbar rc : ℝ} (hp : Primitives a A sF sX)
    (hfl : dealerFloor a A sF sX < 1) (hrb : rbar < 1) (hrc : 0 < rc) (hrc1 : rc < rbar) :
    ∃ W > 0, ∃ μ > 0, ∃ Δ₁ > 0, ∀ Δ ∈ Ioc 0 Δ₁, Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar ∧
      ∃ (q r q' r' : Fin K → ℝ) (DA DB : ℝ), (∀ i, 0 < q i) ∧ (∀ i, 0 < q' i) ∧
        (∀ i, r i ∈ Icc (rc-Δ) (rc+Δ)) ∧ (∀ i, r' i ∈ Icc (rc-Δ) (rc+Δ)) ∧ ∑ i, q i = W ∧ ∑ i, q' i = W ∧
        (∀ j ≤ 2*K-2, ∑ i, q i*r i^j = ∑ i, q' i*r' i^j) ∧
        ∑ i, q i*r i^(2*K-1) ≠ ∑ i, q' i*r' i^(2*K-1) ∧
        PrincipalRoot a A sF sX q r DA ∧ PrincipalRoot a A sF sX q' r' DB ∧
        max (dealerFloor a A sF sX) rbar+μ ≤ DA-μ ∧
        (∀ z ∈ Icc (DA-μ) 1, 1/2 ≤ deriv (postCutF a A sF sX 1 (p1SM Finset.univ q r)) z) ∧
        loopBudget (a/DA) (kappaLow a A sF sX DA/DA) (effectiveMass q r DA a) r ≤ 1-μ^2 ∧
        loopBudget (a/DB) (kappaLow a A sF sX DB/DB) (effectiveMass q' r' DB a) r' ≤ 1-μ^2 := by
  obtain ⟨sG, wG, sR, wR, -, -, -, -, hG, hR, hwG, hwR, hGs, hRs, hmom, hgap⟩ :=
    CurrentMM.p1_gauss_radau_general_K_exists K hK
  obtain ⟨W, hW, h⟩ := small_weight hp hfl hrb
  have hM1 : max (dealerFloor a A sF sX) rbar < 1 := max_lt hfl hrb
  refine ⟨W, hW, (1-max (dealerFloor a A sF sX) rbar)/4, by linarith, min rc (rbar-rc), lt_min hrc (by linarith), ?_⟩
  intro Δ hΔ
  have h1 : Δ ≤ rc := hΔ.2.trans (min_le_left _ _)
  have h2 : Δ ≤ rbar-rc := hΔ.2.trans (min_le_right _ _)
  have hsub : Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar := Icc_subset_Icc (by linarith) (by linarith)
  have hb (t : Fin K → ℝ) (ht : ∀ i, |t i| ≤ 1) (i : Fin K) : rc+Δ*t i ∈ Icc (rc-Δ) (rc+Δ) := by
    have := abs_le.mp (ht i); have := hΔ.1; constructor <;> nlinarith
  have hmass (ω : Fin K → ℝ) (h : ∑ i, ω i = 1) : ∑ i, W*ω i = W := by rw [← Finset.mul_sum, h, mul_one]
  have hmomW : ∀ j < 2*K-1, ∑ i, W*wG i*sG i^j = ∑ i, W*wR i*sR i^j := fun j hj => by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]
  have hshift := Paper1Revision88.shifted_moment (fun i => W*wG i) sG (fun i => W*wR i) sR rc Δ (2*K-1) hmomW
  obtain ⟨DA, a1, a2, a3, a4⟩ := h (by omega : 0 < K) (fun i => W*wG i) (fun i => rc+Δ*sG i)
    (fun i => mul_pos hW (hwG i)) (fun i => hsub (hb sG hG i)) (hmass wG hGs)
  obtain ⟨DB, b1, b2, b3, b4⟩ := h (by omega : 0 < K) (fun i => W*wR i) (fun i => rc+Δ*sR i)
    (fun i => mul_pos hW (hwR i)) (fun i => hsub (hb sR hR i)) (hmass wR hRs)
  refine ⟨hsub, _, _, _, _, DA, DB, fun i => mul_pos hW (hwG i), fun i => mul_pos hW (hwR i), hb sG hG, hb sR hR,
    hmass wG hGs, hmass wR hRs, fun j hj => hshift.1 j (by omega), ?_, a1, b1, a2, a3, a4, b4⟩
  rw [← sub_ne_zero, hshift.2]
  refine mul_ne_zero (pow_ne_zero _ hΔ.1.ne') ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← mul_sub]
  exact mul_ne_zero hW.ne' (sub_ne_zero.mpr hgap)

end Paper1Revision90
