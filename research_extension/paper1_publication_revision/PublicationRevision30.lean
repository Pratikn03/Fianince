import PublicationRevision29
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal Matrix MatrixOrder InnerProductSpace ComplexOrder

namespace Paper1Revision30

open Paper1Revision25 Paper1Revision28 Paper1Revision29

private noncomputable def power (two : Bool) (z s : ℝ) : ℝ :=
  if two then twoSidedPower z s else oneSidedPower z s

private noncomputable def premium (two : Bool) (z s : ℝ) : ℝ :=
  if two then twoSidedPremium z s else oneSidedPremium z s

private noncomputable def coefficient (two : Bool) (z : ℝ) : ℝ :=
  if two then z * gaussianPDFReal 0 1 z else gaussianPDFReal 0 1 z

private noncomputable def order (two : Bool) : ℝ := if two then 2 else 1

private theorem order_ge_one (two : Bool) : 1 ≤ order two := by cases two <;> norm_num [order]

private theorem power_eq_premium (two : Bool) (z s : ℝ) :
    power two z s = premium two z s + power two z 0 := by
  cases two
  · simp [power, premium, one_sided_premium_eq_cdf, oneSidedPower, normalCDF]
  · simp [power, premium, two_sided_premium_eq_cdf, twoSidedPower, normalCDF]
    ring

private theorem isMin_premium_iff (two : Bool) (z L k δ : ℝ) (s : ℝ → ℝ) (d : ℝ) :
    IsMinOn (fun y => L * premium two z (s y) + k * (δ - y)^2) (Icc 0 δ) d ↔
    IsMinOn (fun y => L * power two z (s y) + k * (δ - y)^2) (Icc 0 δ) d := by
  constructor <;> intro h x hx
  · have hh := h hx
    change L * premium two z (s d) + k * (δ - d)^2 ≤
      L * premium two z (s x) + k * (δ - x)^2 at hh
    change L * power two z (s d) + k * (δ - d)^2 ≤
      L * power two z (s x) + k * (δ - x)^2
    rw [power_eq_premium two z (s d), power_eq_premium two z (s x)]
    linarith
  · have hh := h hx
    change L * power two z (s d) + k * (δ - d)^2 ≤
      L * power two z (s x) + k * (δ - x)^2 at hh
    rw [power_eq_premium two z (s d), power_eq_premium two z (s x)] at hh
    change L * premium two z (s d) + k * (δ - d)^2 ≤
      L * premium two z (s x) + k * (δ - x)^2
    linarith

private theorem premium_at_zero_has_deriv (two : Bool) (z : ℝ) :
    ∃ g, HasDerivAt (premium two z) g 0 := by
  cases two
  · exact ⟨_, one_sided_gaussian_power_derivative z⟩
  · have he : HasDerivAt (oneSidedPremium z) (gaussianPDFReal 0 1 z) ((-id) (0 : ℝ)) := by
      simpa only [Pi.neg_apply, id_eq, neg_zero] using one_sided_gaussian_power_derivative z
    have h := he.comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
    have h' : HasDerivAt (fun s : ℝ => oneSidedPremium z (-s)) (-gaussianPDFReal 0 1 z) 0 := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, neg_zero, mul_neg, mul_one] using h
    exact ⟨_, (one_sided_gaussian_power_derivative z).add h'⟩

private theorem uniform_coefficients (B : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ τ > 0, ∀ (two : Bool) z s, |z| ≤ B → 0 < s → s < τ →
      |premium two z s / s ^ order two - coefficient two z| ≤ ε ∧
      |deriv (premium two z) s * s / (order two * s ^ order two) -
        coefficient two z| ≤ ε := by
  obtain ⟨r, hr, hp⟩ := uniform_gaussian_power_expansions B ε he
  obtain ⟨t, ht, hd⟩ := uniform_gaussian_power_derivatives B ε he
  refine ⟨min r t, lt_min hr ht, ?_⟩
  intro two z s hz hs hst
  have hP := hp z s hz hs.le (hst.trans_le (min_le_left _ _))
  have hD := hd z s hz hs (hst.trans_le (min_le_right _ _))
  cases two
  · change |_ / s ^ (1 : ℝ) - _| ≤ ε ∧ |_ * s / (1 * s ^ (1 : ℝ)) - _| ≤ ε
    rw [Real.rpow_one, one_mul, mul_div_cancel_right₀ _ hs.ne']
    refine ⟨?_, hD.1.le⟩
    change |oneSidedPremium z s / s - gaussianPDFReal 0 1 z| ≤ ε
    rw [show oneSidedPremium z s / s - gaussianPDFReal 0 1 z =
      (oneSidedPremium z s - gaussianPDFReal 0 1 z * s) / s by field_simp,
      abs_div, abs_of_pos hs]
    exact (div_le_iff₀ hs).2 hP.1
  · change |_ / s ^ (2 : ℝ) - _| ≤ ε ∧ |_ * s / (2 * s ^ (2 : ℝ)) - _| ≤ ε
    rw [Real.rpow_two]
    change |twoSidedPremium z s / s^2 - z * gaussianPDFReal 0 1 z| ≤ ε ∧
      |deriv (twoSidedPremium z) s * s / (2*s^2) - z * gaussianPDFReal 0 1 z| ≤ ε
    have he' : deriv (twoSidedPremium z) s * s / (2 * s ^ 2) =
        deriv (twoSidedPremium z) s / (2 * s) := by field_simp
    rw [he']
    refine ⟨?_, hD.2.le⟩
    rw [show twoSidedPremium z s / s ^ 2 - z * gaussianPDFReal 0 1 z =
      (twoSidedPremium z s - (z * gaussianPDFReal 0 1 z) * s ^ 2) / s ^ 2 by field_simp,
      abs_div, abs_of_pos (sq_pos_of_pos hs)]
    exact (div_le_iff₀ (sq_pos_of_pos hs)).2 hP.2

set_option maxHeartbeats 650000 in
/-- The normalized optimizer and first-order payoff remainder are controlled
on the same event, uniformly in the cutoff and response. -/
theorem uniform_gaussian_monitoring_asymptotics (two : Bool) (levels : Set ℝ)
    (L k δ B a c p maxSize : ℝ) (hL : 0 < L) (hk : 0 < k) (hδ : 0 < δ)
    (ha : 0 < a) (hc : 0 < c) (hp : 1 < p)
    (hmargin : k * δ^2 < L * (1 - maxSize))
    (hcut : ∀ z ∈ levels, 0 ≤ z ∧ |z| ≤ B ∧ a ≤ gaussianPDFReal 0 1 z ∧
      a ≤ z * gaussianPDFReal 0 1 z)
    (hsize : ∀ z ∈ levels, (if two then twoSidedPower z 0 else oneSidedPower z 0) ≤ maxSize) :
    let q : ℝ := if two then 2 else 1
    let P := fun z s => if two then twoSidedPower z s else oneSidedPower z s
    let A := fun z => if two then z * gaussianPDFReal 0 1 z else gaussianPDFReal 0 1 z
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ levels, ∀ d ∈ Icc 0 δ,
      IsMinOn (fun y => L * P z (gaussianShift c p n y) + k * (δ-y)^2) (Icc 0 δ) d →
      let scale := Real.sqrt (2 * c * n)
      let s := gaussianShift c p n d
      0 < d ∧
      |(L * (q * p) * A z / (2*k*δ) * scale ^ q) ^ (1 / (q*p-1)) * d - 1| < ε ∧
      |L * (P z s - P z 0) - (2*k*δ/(q*p))*d| ≤ ε * d ∧
      |(L * P z s + k*(δ-d)^2) -
        (L * P z 0 + k*δ^2 - 2*k*δ*(1-1/(q*p))*d)| ≤ ε*d := by
  let q := order two
  let P := power two
  let A := coefficient two
  change ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ levels, ∀ d ∈ Icc 0 δ,
    IsMinOn (fun y => L * P z (gaussianShift c p n y) + k * (δ-y)^2) (Icc 0 δ) d → _
  intro ε hε
  have hqp : 1 < q * p := by
    have h := mul_le_mul_of_nonneg_right (order_ge_one two) (by linarith : 0 ≤ p)
    linarith
  have hq : 0 < q := zero_lt_one.trans_le (order_ge_one two)
  have hpp : 0 < p := zero_lt_one.trans hp
  have hcoef (z : ℝ) (hz : z ∈ levels) : a ≤ A z := by
    cases two
    · exact (hcut z hz).2.2.1
    · exact (hcut z hz).2.2.2
  let M := 2*k/(q*p)
  have hM : 0 < M := by dsimp [M]; positivity
  have hcont : ContinuousAt (fun x : ℝ => x ^ (1/(q*p-1))) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let e := min (a/4) (min (r*a/16) (ε*a/(32*(M+1)*δ)))
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hea : e ≤ a/4 := min_le_left _ _
  have her : e ≤ r*a/16 := (min_le_right _ _).trans (min_le_left _ _)
  have heε : e ≤ ε*a/(32*(M+1)*δ) := (min_le_right _ _).trans (min_le_right _ _)
  let b := min (δ/2) (min (r*δ/4) (ε/(4*(M+k+1))))
  have hb : 0 < b := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨τ, hτ, hTaylor⟩ := uniform_coefficients B e he
  have hlocal := gaussian_monitoring_localization levels (fun _ => two) id (fun z => P z 0)
    L k δ maxSize B c p hL hk.le hδ.le hc hpp hmargin hsize
    (fun z hz => (abs_le.mp (hcut z hz).2.1).2) (fun _ => rfl) b hb
  have hsmall := gaussian_monitoring_minimizers_small_shift levels (fun _ => two) id
    L k δ maxSize B a c p hL hk.le hδ ha hc hpp hmargin hcut hsize τ hτ
  filter_upwards [hlocal, hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hs hn1
  intro z hz d hd hm
  have hdb : d < b := hn z hz d hd hm
  have hdδ : d < δ := by
    have hb' : b ≤ δ / 2 := min_le_left _ _
    linarith
  have hmin := (isMin_premium_iff two z L k δ (gaussianShift c p n) d).2 hm
  let scale := Real.sqrt (2*c*n)
  let s := gaussianShift c p n d
  have hscale : 0 < scale := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    dsimp [scale]
    positivity
  obtain ⟨g, hg⟩ := premium_at_zero_has_deriv two z
  have hd0 : 0 < d := by
    rcases eq_or_lt_of_le hd.1 with h | h
    · exfalso
      subst d
      exact Paper1Revision27.monitoring_zero_not_minimizer (premium two z)
        scale p L k δ g hp hk hδ hg hmin
    · exact h
  have hs0 : 0 < s := mul_pos hscale (Real.rpow_pos_of_pos hd0 _)
  have ht := hTaylor two z s (hcut z hz).2.1 hs0 (hs z hz d hd hm)
  let u := premium two z s / s ^ q
  let v := deriv (premium two z) s * s / (q * s ^ q)
  have hu : |u-A z| ≤ e := ht.1
  have hv : |v-A z| ≤ e := ht.2
  have hva : a/2 ≤ v := by linarith [(abs_le.mp hv).1, hcoef z hz]
  have hv0 : 0 < v := (by positivity : 0 < a/2).trans_le hva
  have hss : 0 < s ^ q := Real.rpow_pos_of_pos hs0 _
  have huMul : u * s ^ q = premium two z s := div_mul_cancel₀ _ hss.ne'
  have hvMul : v * (q * s ^ q) = deriv (premium two z) s * s :=
    div_mul_cancel₀ _ (mul_pos hq hss).ne'
  have hf : L * p * deriv (premium two z) s * s = 2*k*(δ-d)*d := by
    cases two
    · exact gaussian_premium_first_order false z d δ scale p L k ⟨hd0, hdδ⟩ hmin
    · exact gaussian_premium_first_order true z d δ scale p L k ⟨hd0, hdδ⟩ hmin
  have hFOC : L * (q*p) * v * s ^ q = 2*k*(δ-d)*d := by
    linear_combination hf + L*p*hvMul
  have hpay := monitoring_payoff_remainder L k δ d (q*p) u v (A z) (a/2) e (s^q)
    hk.le hd0.le hdδ.le (mul_pos hq hpp) (by positivity) hva he.le hu hv hFOC
  rw [mul_assoc L u, huMul] at hpay
  have hdep : d ≤ r*δ/4 := hdb.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdpay : d ≤ ε/(4*(M+k+1)) := hdb.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hboundE : δ * (2*e/(a/2)) ≤ ε/(8*(M+1)) := by
    have he' := (le_div_iff₀ (by positivity : 0 < 32*(M+1)*δ)).1 heε
    apply (le_div_iff₀ (by positivity : 0 < 8*(M+1))).2
    field_simp
    nlinarith only [he']
  have hdpay' := (le_div_iff₀ (by positivity : 0 < 4*(M+k+1))).1 hdpay
  have hmulE : M * (δ * (2*e/(a/2))) ≤ ε / 8 := by
    have hb' := (le_div_iff₀ (by positivity : 0 < 8*(M+1))).1 hboundE
    have hnon : 0 ≤ δ * (2*e/(a/2)) := by positivity
    nlinarith only [hb', hnon]
  have hdterm : (M+k)*d ≤ ε/4 := by nlinarith only [hdpay', hd0.le]
  have hpBound : (M*d)*(δ*(2*e/(a/2))+d) ≤ (ε/2)*d := by
    have hd' : M*d ≤ ε/4 := by nlinarith only [hdterm, mul_nonneg hk.le hd0.le]
    have h' : M * (δ*(2*e/(a/2))+d) ≤ ε/2 := by nlinarith only [hmulE, hd', hε]
    nlinarith only [mul_le_mul_of_nonneg_right h' hd0.le]
  have hpay' : |L*(P z s-P z 0) - 2*k*δ/(q*p)*d| ≤ ε/2*d := by
    have heq : P z s - P z 0 = premium two z s := by
      change power two z s - power two z 0 = _
      rw [power_eq_premium two z s]
      ring
    rw [heq]
    exact hpay.trans hpBound
  have hpow : s ^ q = scale ^ q * d ^ (q*p) := by
    change (scale * d ^ p) ^ q = _
    rw [Real.mul_rpow hscale.le (Real.rpow_nonneg hd0.le _), ← Real.rpow_mul hd0.le, mul_comm p q]
  have hdPow : d ^ (q*p-1)*d = d ^ (q*p) := by
    rw [← Real.rpow_add_one hd0.ne', sub_add_cancel]
  let C := L*(q*p)*A z/(2*k*δ)*scale ^ q
  have hC : 0 < C := by
    have hA := ha.trans_le (hcoef z hz)
    dsimp [C]
    positivity
  have hratioEq : C * d ^ (q*p-1) = (A z / v) * (1 - d/δ) := by
    have h' : L*(q*p)*v*scale ^ q*d ^ (q*p-1) = 2*k*(δ-d) := by
      rw [hpow, ← hdPow] at hFOC
      apply (mul_left_inj' hd0.ne').mp
      linear_combination hFOC
    dsimp [C]
    field_simp
    linear_combination A z * h'
  have hratio : |A z / v - 1| ≤ 2*e/a := by
    rw [show A z/v-1=(A z-v)/v by field_simp, abs_div, abs_of_pos hv0, abs_sub_comm]
    refine (div_le_div_of_nonneg_right hv hv0.le).trans ?_
    have heq : e/(a/2)=2*e/a := by field_simp
    rw [← heq]
    exact div_le_div_of_nonneg_left he.le (by positivity) hva
  have hmarg : 0 ≤ 1 - d/δ := sub_nonneg.mpr ((div_le_one hδ).2 hdδ.le)
  have hmarg' : 1 - d/δ ≤ 1 := by linarith [div_nonneg hd0.le hδ.le]
  have hR : |C*d^(q*p-1)-1| < r := by
    rw [hratioEq, show A z/v*(1-d/δ)-1=(A z/v-1)*(1-d/δ) + -(d/δ) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg hmarg, abs_neg, abs_of_nonneg (div_nonneg hd0.le hδ.le)]
    have h1 := mul_le_mul hratio hmarg' hmarg (by positivity : 0 ≤ 2*e/a)
    have h2 : 2*e/a ≤ r/8 := (div_le_iff₀ ha).2 (by nlinarith only [(le_div_iff₀ (by norm_num : (0:ℝ)<16)).1 her] :
      2*e ≤ r/8*a)
    have h3 : d/δ ≤ r/4 := (div_le_iff₀ hδ).2 (by linarith only [hdep] : d ≤ r/4*δ)
    linarith only [h1, h2, h3, hr]
  have hopt := hnear (x := C*d^(q*p-1)) (by rwa [Real.dist_eq])
  rw [Real.dist_eq, Real.one_rpow, Real.mul_rpow hC.le (Real.rpow_nonneg hd0.le _),
    ← Real.rpow_mul hd0.le, show (q*p-1)*(1/(q*p-1))=1 by field_simp [(sub_pos.mpr hqp).ne'],
    Real.rpow_one] at hopt
  refine ⟨hd0, hopt, hpay'.trans (by nlinarith [mul_nonneg hε.le hd0.le]), ?_⟩
  change |(L * P z s + k*(δ-d)^2) -
    (L * P z 0 + k*δ^2 - 2*k*δ*(1-1/(q*p))*d)| ≤ ε*d
  rw [show L * P z s + k*(δ-d)^2 -
      (L * P z 0 + k*δ^2 - 2*k*δ*(1-1/(q*p))*d) =
      (L*(P z s-P z 0)-2*k*δ/(q*p)*d)+k*d^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hk.le (sq_nonneg d))]
  have hkd : k*d ≤ ε/4 := by nlinarith only [hdterm, mul_nonneg hM.le hd0.le]
  nlinarith only [mul_le_mul_of_nonneg_right hkd hd0.le, mul_nonneg hε.le hd0.le, hpay']

/-- The coefficient bounds in the optimizer theorem follow from the
positive compact cutoff interval in the Gaussian experiment. -/
theorem compact_gaussian_cutoff_bounds (levels : Set ℝ) (lower upper : ℝ)
    (hl : 0 < lower) (hbox : levels ⊆ Icc lower upper) :
    ∃ a > 0, ∀ z ∈ levels, 0 ≤ z ∧ |z| ≤ upper ∧ a ≤ gaussianPDFReal 0 1 z ∧
      a ≤ z * gaussianPDFReal 0 1 z := by
  let g := gaussianPDFReal 0 1 upper
  have hg : 0 < g := gaussianPDFReal_pos 0 1 _ one_ne_zero
  let a := min 1 lower * g
  refine ⟨a, mul_pos (lt_min zero_lt_one hl) hg, ?_⟩
  intro z hz
  have hz' := hbox hz
  have hz0 := hl.le.trans hz'.1
  have hgz : g ≤ gaussianPDFReal 0 1 z := by
    dsimp [g]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ hz0 hz'.2 2
    nlinarith
  refine ⟨hz0, by simpa [abs_of_nonneg hz0] using hz'.2, ?_, ?_⟩
  · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hg.le).trans_eq (one_mul _)).trans hgz
  · exact mul_le_mul ((min_le_right _ _).trans hz'.1) hgz hg.le hz0

section FullToeplitz

open Paper1Revision27

/-- Exact weighted shift expansion for any finite product of banded sections. -/
private theorem finiteBand_product (n m : ℕ) (lags : Finset ℤ) (γ : Fin m → ℤ → ℝ) :
    (List.ofFn fun i => ∑ k : lags, γ i k • finiteShift n k).prod =
      ∑ w : Fin m → lags, (∏ i, γ i (w i)) • shiftProduct n (List.ofFn fun i => (w i : ℤ)) := by
  classical
  induction m with
  | zero =>
      simp [shiftProduct, Finset.univ_unique]
  | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun i k => γ i.succ k)]
      rw [Matrix.sum_mul]
      simp_rw [Matrix.mul_sum]
      let g := fun x : lags × (Fin m → lags) =>
        (γ 0 x.1 • finiteShift n x.1) *
          (∏ i, γ i.succ (x.2 i)) • shiftProduct n (List.ofFn fun i => (x.2 i : ℤ))
      change (∑ a : lags, ∑ w : Fin m → lags, g (a,w)) = _
      rw [← Fintype.sum_prod_type g]
      let f := fun w : Fin (m+1) → lags =>
        (∏ i, γ i (w i)) • shiftProduct n (List.ofFn fun i => (w i : ℤ))
      change _ = ∑ w, f w
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => ↥lags)) f]
      apply Finset.sum_congr rfl
      rintro ⟨a, w⟩ _
      simp [g, f, Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, shiftProduct, smul_smul,
        mul_comm (γ 0 a)]

private theorem finiteShift_vanishes_outside (n : ℕ) (k : ℤ)
    (hk : k ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    finiteShift n k = 0 := by
  ext i j
  simp only [finiteShift, Matrix.zero_apply]
  rw [ite_eq_right]
  intro he
  have hi := i.isLt
  have hj := j.isLt
  exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem trace_ratio_abs_le_one (n : ℕ) (steps : List ℤ) :
    |(shiftProduct n steps).trace / (n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have hN : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Matrix.trace
  rw [abs_div, abs_of_pos hN]
  refine (div_le_iff₀ hN).mpr ?_
  simp only [one_mul]
  calc
    _ ≤ ∑ i : Fin n, |shiftProduct n steps i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [shift_product_entry]
      split <;> norm_num
    _ = (n : ℝ) := by simp

private theorem path_weight_summable (m : ℕ) (γ : Fin m → ℤ → ℝ)
    (hγ : ∀ i, Summable (fun k => ‖γ i k‖)) :
    Summable (fun w : Fin m → ℤ => ∏ i, ‖γ i (w i)‖) := by
  classical
  induction m with
  | zero =>
      let : Unique (Fin 0 → ℤ) := ⟨⟨fun i => i.elim0⟩, fun w => funext fun i => i.elim0⟩
      exact (hasSum_fintype _).summable
  | succ m ih =>
      have hs := (hγ 0).mul_of_nonneg (ih (fun i => γ i.succ) (fun i => hγ i.succ))
        (fun _ => norm_nonneg _) (fun _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      apply (Fin.consEquiv (fun _ : Fin (m+1) => ℤ)).summable_iff.mp
      simpa [Fin.consEquiv, Function.comp_def, Fin.prod_univ_succ] using hs

/-- Full bandwidth mixed trace limit. Each fixed closed lag path has
limiting normalized trace one, and the absolute product of the summable
covariance sequences dominates the infinite sum over all paths. -/
theorem full_band_covariance_mixed_trace (m : ℕ) (γ : Fin m → ℤ → ℝ)
    (hγ : ∀ i, Summable (fun k => ‖γ i k‖)) :
    Tendsto (fun n : ℕ =>
        ((List.ofFn fun i => covarianceSection n (fun k => γ i (-k))).prod).trace / (n : ℝ))
      atTop
      (𝓝 (∑' w : Fin m → ℤ, if (List.ofFn w).sum = 0 then ∏ i, γ i (w i) else 0)) := by
  classical
  let term := fun n (w : Fin m → ℤ) =>
    (∏ i, γ i (w i)) * ((shiftProduct n (List.ofFn w)).trace / (n : ℝ))
  have hlim : Tendsto (fun n => ∑' w, term n w) atTop
      (𝓝 (∑' w : Fin m → ℤ, if (List.ofFn w).sum = 0 then ∏ i, γ i (w i) else 0)) := by
    apply tendsto_tsum_of_dominated_convergence (path_weight_summable m γ hγ)
    · intro w
      simpa only [term, mul_ite, mul_one, mul_zero] using
        (mixed_shift_normalized_trace_limit (List.ofFn w)).const_mul (∏ i, γ i (w i))
    · exact Eventually.of_forall (fun n w => by
        dsimp [term]
        rw [abs_mul]
        calc
          _ ≤ |∏ i, γ i (w i)| * 1 := mul_le_mul_of_nonneg_left
            (trace_ratio_abs_le_one n (List.ofFn w)) (abs_nonneg _)
          _ = _ := by rw [mul_one, Finset.abs_prod])
  refine hlim.congr fun n => ?_
  let lags := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let P := {w : Fin m → ℤ | ∀ i, w i ∈ lags}
  let lift : (Fin m → ↥lags) ≃ P :=
    { toFun := fun w => ⟨fun i => w i, fun i => (w i).property⟩
      invFun := fun w i => ⟨w.val i, w.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Function.support (term n) ⊆ P := by
    intro w hw
    by_contra h
    have hbad : ∃ i, w i ∉ lags := by
      change ¬ ∀ i, w i ∈ lags at h
      push Not at h
      exact h
    obtain ⟨i, hi⟩ := hbad
    have hzero : shiftProduct n (List.ofFn w) = 0 := by
      unfold shiftProduct
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      exact ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩, finiteShift_vanishes_outside n (w i) hi⟩
    exact hw (by simp [term, hzero])
  have hsection (i : Fin m) :
      covarianceSection n (fun k => γ i (-k)) = ∑ k : lags, γ i k • finiteShift n k := by
    have hband := finite_covariance_section_shifts n lags (γ i)
    rw [← Finset.sum_attach lags (fun k => γ i k • finiteShift n k)] at hband
    refine Eq.trans ?_ hband
    ext a b
    simp only [covarianceSection]
    have hlag : -((a.val : ℤ) - b.val) ∈ lags := by
      have ha := a.isLt
      have hb := b.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [ite_eq_left hlag]
  simp_rw [hsection]
  rw [finiteBand_product]
  rw [← tsum_subtype_eq_of_support_subset hP, ← Equiv.tsum_eq lift]
  rw [tsum_fintype]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  rfl

private noncomputable def fourierTerm (T : ℝ) (γ : ℤ → ℝ) (k : ℤ) :
    C(AddCircle T, ℂ) := (γ k : ℂ) • fourier k

/-- The symbol attached to an absolutely summable sequence of lag coefficients. -/
noncomputable def covarianceFourier (T : ℝ) (γ : ℤ → ℝ) : C(AddCircle T, ℂ) :=
  ∑' k, fourierTerm T γ k

private noncomputable def pathFourier (T : ℝ) {m : ℕ}
    (γ : Fin m → ℤ → ℝ) (w : Fin m → ℤ) : C(AddCircle T, ℂ) :=
  ((∏ i, γ i (w i) : ℝ) : ℂ) • fourier (List.ofFn w).sum

private theorem fourierTerm_norm (T : ℝ) [Fact (0 < T)] (γ : ℤ → ℝ) (k : ℤ) :
    ‖fourierTerm T γ k‖ = ‖γ k‖ := by
  rw [fourierTerm, norm_smul, fourier_norm, mul_one, Complex.norm_real]

private theorem pathFourier_summable (T : ℝ) [Fact (0 < T)] {m : ℕ}
    (γ : Fin m → ℤ → ℝ) (hγ : ∀ i, Summable (fun k => ‖γ i k‖)) :
    Summable (fun w => ‖pathFourier T γ w‖) := by
  have he (w : Fin m → ℤ) : ‖pathFourier T γ w‖ = ∏ i, ‖γ i (w i)‖ := by
    rw [pathFourier, norm_smul, fourier_norm, mul_one, Complex.norm_real]
    simp only [Real.norm_eq_abs, Finset.abs_prod]
  simpa only [he] using path_weight_summable m γ hγ

private theorem product_covarianceFourier (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (γ : Fin m → ℤ → ℝ) (hγ : ∀ i, Summable (fun k => ‖γ i k‖)) :
    (∏ i, covarianceFourier T (γ i)) = ∑' w, pathFourier T γ w := by
  classical
  induction m with
  | zero =>
      let : Unique (Fin 0 → ℤ) := ⟨⟨fun i => i.elim0⟩, fun w => funext fun i => i.elim0⟩
      rw [tsum_fintype]
      ext x
      simp [pathFourier, Finset.univ_unique]
  | succ m ih =>
      rw [Fin.prod_univ_succ, ih (fun i => γ i.succ) (fun i => hγ i.succ)]
      unfold covarianceFourier
      rw [tsum_mul_tsum_of_summable_norm
        (by simpa only [fourierTerm_norm] using hγ 0)
        (pathFourier_summable T (fun i => γ i.succ) (fun i => hγ i.succ))]
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ℤ)).tsum_eq]
      apply tsum_congr
      rintro ⟨k, w⟩
      ext x
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, pathFourier, fourierTerm,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
        List.sum_cons, Complex.ofReal_mul, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rw [fourier_add]
      ring

/-- The closed-path limit equals integration of the product of the
symbols against normalized Haar measure. -/
theorem full_band_covariance_fourier_trace (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (γ : Fin m → ℤ → ℝ) (hγ : ∀ i, Summable (fun k => ‖γ i k‖)) :
    Tendsto (fun n : ℕ => (((List.ofFn fun i =>
      covarianceSection n (fun k => γ i (-k))).prod).trace / (n : ℝ) : ℝ))
      atTop
      (𝓝 ((∫ x, (∏ i, covarianceFourier T (γ i)) x ∂AddCircle.haarAddCircle).re)) := by
  let mean : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (fourierLp (T := T) 2 0)).comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)
  have hMean (u : C(AddCircle T, ℂ)) : (∫ x, u x ∂AddCircle.haarAddCircle) = mean u := by
    change _ = ⟪fourierLp (T := T) 2 0, ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ u⟫_ℂ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_fourierLp (T := T) (p := 2) (0 : ℤ),
      ContinuousMap.coeFn_toLp AddCircle.haarAddCircle u (p := 2) (𝕜 := ℂ)] with x hx hy
    rw [hx, hy, fourier_zero]
    simp [RCLike.inner_apply]
  have hMode (k : ℤ) : mean (fourier k) = if k = 0 then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := T))) 0 k
    change ⟪fourierLp (T := T) 2 0, fourierLp (T := T) 2 k⟫_ℂ = _
    by_cases hk : k = 0
    · simpa [hk] using h
    · simpa [hk, Ne.symm hk] using h
  have hterm (w : Fin m → ℤ) :
      mean (pathFourier T γ w) = ↑(if (List.ofFn w).sum = 0 then ∏ i, γ i (w i) else 0 : ℝ) := by
    rw [pathFourier, map_smul, hMode]
    split <;> simp
  have hintegral : (∫ x, (∏ i, covarianceFourier T (γ i)) x ∂AddCircle.haarAddCircle) =
      ↑(∑' w : Fin m → ℤ, if (List.ofFn w).sum = 0 then ∏ i, γ i (w i) else 0 : ℝ) := by
    rw [hMean, product_covarianceFourier T m γ hγ, Complex.ofReal_tsum]
    have hs := ((pathFourier_summable T γ hγ).of_norm.hasSum).mapL mean
    rw [← hs.tsum_eq]
    exact tsum_congr hterm
  rw [hintegral, Complex.ofReal_re]
  exact full_band_covariance_mixed_trace m γ hγ

/-- The inverse trace is the weighted reciprocal spectral moment:
the diagonal weights are the other section in the first section's eigenbasis. -/
theorem inverse_trace_eq_weighted_reciprocals {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
    (A⁻¹ * B).trace =
      ∑ i, (hA.isHermitian.eigenvalues i)⁻¹ * (star U * B * U) i i := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal hA.isHermitian.eigenvalues
  let E := Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : A = U * D * star U := by
    simpa [D, U, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hED : E * D = 1 := by
    simp only [E, D, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun i =>
      inv_mul_cancel₀ (hA.eigenvalues_pos i).ne')).trans Matrix.diagonal_one
  have hinv : A⁻¹ = U * E * star U := by
    apply Matrix.inv_eq_left_inv
    rw [hdiag]
    calc
      _ = U * E * (star U * U) * D * star U := by noncomm_ring
      _ = U * (E * D) * star U := by
        rw [hU]
        noncomm_ring
      _ = _ := by rw [hED, mul_one, hU']
  change (A⁻¹ * B).trace = ∑ i, (hA.isHermitian.eigenvalues i)⁻¹ * (star U * B * U) i i
  rw [hinv]
  have htrace : ((U * E * star U) * B).trace = (E * (star U * B * U)).trace := by
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [mul_assoc]
  rw [htrace]
  simp [Matrix.trace, E, Matrix.diagonal_mul]

/-- Weighted normalized spectral trace used for the mixed inverse trace. -/
noncomputable def normalizedWeightedTrace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ} (hband : ∀ i, hA.eigenvalues i ∈ Icc m M)
    (w : Fin n → ℝ) : C(Icc m M, ℝ) →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i, w i • ContinuousMap.evalCLM ℝ ⟨hA.eigenvalues i, hband i⟩

theorem normalized_weighted_trace_norm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M K : ℝ} (hband : ∀ i, hA.eigenvalues i ∈ Icc m M)
    (w : Fin n → ℝ) (hK : 0 ≤ K) (hw : ∀ i, |w i| ≤ K) :
    ‖normalizedWeightedTrace hA hband w‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro f
  simp only [normalizedWeightedTrace, smul_apply, sum_apply, ContinuousMap.evalCLM_apply, smul_eq_mul]
  by_cases hn : n = 0
  · simpa [hn] using mul_nonneg hK (norm_nonneg f)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i * f ⟨hA.eigenvalues i,hband i⟩‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn'.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (K * ‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn'.le)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_eq_abs (w i)]
      exact mul_le_mul (hw i) (f.norm_coe_le_norm _) (norm_nonneg _) hK
    _ = K*‖f‖ := by simp [hn'.ne']

/-- Evaluating the weighted trace at the reciprocal gives the actual
normalized mixed inverse trace of the two covariance sections. -/
theorem normalized_inverse_trace_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    {m M : ℝ} (hm : 0 < m) (hband : ∀ i, hA.isHermitian.eigenvalues i ∈ Icc m M) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
    let invFun : C(Icc m M, ℝ) := ⟨fun x => (x : ℝ)⁻¹,
      continuous_subtype_val.inv₀ (fun x => (hm.trans_le (mem_Icc.mp x.property).1).ne')⟩
    (A⁻¹ * B).trace / (n : ℝ) =
      normalizedWeightedTrace hA.isHermitian hband (fun i => (star U * B * U) i i) invFun := by
  dsimp only
  rw [inverse_trace_eq_weighted_reciprocals A B hA, div_eq_inv_mul]
  simp only [normalizedWeightedTrace, smul_apply, sum_apply, ContinuousMap.evalCLM_apply,
    smul_eq_mul, ContinuousMap.coe_mk, mul_comm]

/-- Weighted spectral monomials are normalized mixed matrix power traces. -/
theorem normalized_weighted_monomial_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) {m M : ℝ} (hband : ∀ i, hA.eigenvalues i ∈ Icc m M) (k : ℕ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    (A^k * B).trace / (n : ℝ) =
      normalizedWeightedTrace hA hband (fun i => (star U * B * U) i i)
        (((Polynomial.X : Polynomial ℝ) ^ k).toContinuousMapOn (Icc m M)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let D := Matrix.diagonal hA.eigenvalues
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : A = U * D * star U := by
    simpa [D, U, Function.comp_def] using hA.spectral_theorem
  have hpow : A^k = U * D^k * star U := by
    induction k with
    | zero => simpa using hU'.symm
    | succ k ih =>
        calc
          A^(k+1) = (U * D^k * star U) * (U * D * star U) := by
            rw [pow_succ, ih, ← hdiag]
          _ = U * (D^k * (star U * U) * D) * star U := by noncomm_ring
          _ = U * D^(k+1) * star U := by rw [hU, mul_one, pow_succ]
  change _ = normalizedWeightedTrace hA hband (fun i => (star U * B * U) i i) _
  have htrace : ((U * D^k * star U) * B).trace = (D^k * (star U * B * U)).trace := by
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [mul_assoc]
  rw [hpow, htrace, div_eq_inv_mul]
  simp [D, Matrix.diagonal_pow, Matrix.trace, Matrix.diagonal_mul, normalizedWeightedTrace,
    mul_comm]

/-- Convergence on monomials is enough to pass to reciprocal and log
evaluation, using the operator-norm bounds on the two traces. -/
theorem inverse_log_limits_of_monomials (m M K : ℝ) (hm : 0 < m) (hK : 0 ≤ K)
    (trace : ℕ → C(Icc m M, ℝ) →L[ℝ] ℝ) (integral : C(Icc m M, ℝ) →L[ℝ] ℝ)
    (hTrace : ∀ n, ‖trace n‖ ≤ K) (hIntegral : ‖integral‖ ≤ K)
    (hMonomial : ∀ k : ℕ, Tendsto
      (fun n => trace n (((Polynomial.X : Polynomial ℝ) ^ k).toContinuousMapOn (Icc m M)))
      atTop
      (𝓝 (integral (((Polynomial.X : Polynomial ℝ) ^ k).toContinuousMapOn (Icc m M))))) :
    let invFun : C(Icc m M, ℝ) := ⟨fun x => (x : ℝ)⁻¹,
      continuous_subtype_val.inv₀ (fun x => (hm.trans_le x.2.1).ne')⟩
    let logFun : C(Icc m M, ℝ) := ⟨fun x => Real.log x,
      continuous_subtype_val.log (fun x => (hm.trans_le x.2.1).ne')⟩
    Tendsto (fun n => trace n invFun) atTop (𝓝 (integral invFun)) ∧
    Tendsto (fun n => trace n logFun) atTop (𝓝 (integral logFun)) := by
  apply inverse_log_spectral_limits m M K hm hK trace integral hTrace hIntegral
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hpq : (p+q).toContinuousMapOn (Icc m M) =
          p.toContinuousMapOn (Icc m M) + q.toContinuousMapOn (Icc m M) := by
        ext x
        simp
      simpa only [hpq, map_add] using hp.add hq
  | monomial k a =>
      have heq : (Polynomial.monomial k a).toContinuousMapOn (Icc m M) =
          a • ((Polynomial.X : Polynomial ℝ) ^ k).toContinuousMapOn (Icc m M) := by
        ext x
        simp [smul_eq_mul]
      simpa only [heq, map_smul, smul_eq_mul] using (tendsto_const_nhds.mul (hMonomial k))

private noncomputable def weightedCircleIntegral (T : ℝ) [Fact (0 < T)]
    {m M : ℝ} (a : C(AddCircle T, Icc m M)) (b : C(AddCircle T, ℝ))
    (K : ℝ) (hb : ∀ x, ‖b x‖ ≤ K) : C(Icc m M, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, b x * f (a x) ∂AddCircle.haarAddCircle
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        rw [integral_add]
        · exact (b.continuous.mul (f.continuous.comp a.continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · exact (b.continuous.mul (g.continuous.comp a.continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      map_smul' := by
        intro r f
        change (∫ x, b x * (r * f (a x)) ∂AddCircle.haarAddCircle) =
          r * ∫ x, b x * f (a x) ∂AddCircle.haarAddCircle
        simp_rw [mul_left_comm _ r, ← smul_eq_mul r, integral_smul] }
    K (fun f => by
      change ‖∫ x, b x * f (a x) ∂AddCircle.haarAddCircle‖ ≤ K * ‖f‖
      have hpoint : ∀ x, ‖b x * f (a x)‖ ≤ K * ‖f‖ := fun x => by
        rw [norm_mul]
        exact mul_le_mul (hb x) (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hb x))
      simpa using norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
        (Filter.Eventually.of_forall hpoint))

/-- The full covariance sections converge on reciprocal and logarithmic
spectral functions on a common band, with the second symbol as a weight. -/
theorem covariance_weighted_spectral_limit (T : ℝ) [Fact (0 < T)] (γ η : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (hη : Summable (fun k => ‖η k‖))
    {m M K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (a : C(AddCircle T, Icc m M)) (b : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = ((a x : ℝ) : ℂ))
    (hb : ∀ x, covarianceFourier T η x = (b x : ℂ))
    (hbK : ∀ x, ‖b x‖ ≤ K)
    (A B : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n, (A n).IsHermitian)
    (hAband : ∀ n i, (hA n).eigenvalues i ∈ Icc m M)
    (hAsection : ∀ n, A n = covarianceSection n (fun k => γ (-k)))
    (hBsection : ∀ n, B n = covarianceSection n (fun k => η (-k)))
    (hweights : ∀ n, let U : Matrix (Fin n) (Fin n) ℝ := (hA n).eigenvectorUnitary
      ∀ i, |(star U * B n * U) i i| ≤ K) :
    let traces := fun n =>
      let U : Matrix (Fin n) (Fin n) ℝ := (hA n).eigenvectorUnitary
      normalizedWeightedTrace (hA n) (hAband n) (fun i => (star U * B n * U) i i)
    let invFun : C(Icc m M, ℝ) := ⟨fun x => (x : ℝ)⁻¹,
      continuous_subtype_val.inv₀ (fun x => (hm.trans_le x.2.1).ne')⟩
    let logFun : C(Icc m M, ℝ) := ⟨fun x => Real.log x,
      continuous_subtype_val.log (fun x => (hm.trans_le x.2.1).ne')⟩
    Tendsto (fun n => traces n invFun) atTop
        (𝓝 (∫ x, b x * (a x : ℝ)⁻¹ ∂AddCircle.haarAddCircle)) ∧
      Tendsto (fun n => traces n logFun) atTop
        (𝓝 (∫ x, b x * Real.log (a x : ℝ) ∂AddCircle.haarAddCircle)) := by
  intro traces invFun logFun
  let mean := weightedCircleIntegral T a b K hbK
  have htrace n : ‖traces n‖ ≤ K :=
    normalized_weighted_trace_norm_le (hA n) (hAband n) _ hK (hweights n)
  have hmean : ‖mean‖ ≤ K := LinearMap.mkContinuous_norm_le _ hK _
  have hmonomial (k : ℕ) := full_band_covariance_fourier_trace T (k+1)
    (Fin.cons η (fun _ : Fin k => γ))
    (fun i => Fin.cases hη (fun _ => hγ) i)
  apply inverse_log_limits_of_monomials m M K hm hK traces mean htrace hmean
  intro k
  have hmixed := hmonomial k
  convert hmixed using 1
  · funext n
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.prod_cons, List.ofFn_const, List.prod_replicate,
      ← hAsection n, ← hBsection n, Matrix.trace_mul_comm (B n)]
    exact (normalized_weighted_monomial_eq (A n) (B n) (hA n) (hAband n) k).symm
  · congr 1
    change (∫ x, b x * (((Polynomial.X : Polynomial ℝ)^k).eval (a x : ℝ))
      ∂AddCircle.haarAddCircle) = _
    rw [← Complex.ofReal_re (∫ x, b x * (((Polynomial.X : Polynomial ℝ)^k).eval (a x : ℝ))
      ∂AddCircle.haarAddCircle), ← integral_complex_ofReal]
    congr 2
    ext x
    simp [Fin.prod_univ_succ, ha, hb]

/-- Actual mixed inverse traces and log determinants of full Toeplitz
sections converge to the corresponding Haar integrals on a common band. -/
theorem covariance_inverse_trace_logdet_limits (T : ℝ) [Fact (0 < T)] (γ η : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (hη : Summable (fun k => ‖η k‖))
    {m M K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (a : C(AddCircle T, Icc m M)) (b : C(AddCircle T, ℝ))
    (ha : ∀ x, covarianceFourier T γ x = ((a x : ℝ) : ℂ))
    (hb : ∀ x, covarianceFourier T η x = (b x : ℂ))
    (hbK : ∀ x, ‖b x‖ ≤ K)
    (A B : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n, (A n).PosDef)
    (hAband : ∀ n i, (hA n).isHermitian.eigenvalues i ∈ Icc m M)
    (hAsection : ∀ n, A n = covarianceSection n (fun k => γ (-k)))
    (hBsection : ∀ n, B n = covarianceSection n (fun k => η (-k)))
    (hweights : ∀ n, let U : Matrix (Fin n) (Fin n) ℝ := (hA n).isHermitian.eigenvectorUnitary
      ∀ i, |(star U * B n * U) i i| ≤ K) :
    Tendsto (fun n => ((A n)⁻¹ * B n).trace / (n : ℝ)) atTop
        (𝓝 (∫ x, b x * (a x : ℝ)⁻¹ ∂AddCircle.haarAddCircle)) ∧
      Tendsto (fun n => Real.log (A n).det / (n : ℝ)) atTop
        (𝓝 (∫ x, Real.log (a x : ℝ) ∂AddCircle.haarAddCircle)) := by
  constructor
  · have h := (covariance_weighted_spectral_limit T γ η hγ hη hm hK a b ha hb hbK A B
      (fun n => (hA n).isHermitian) hAband hAsection hBsection hweights).1
    exact h.congr (fun n => (normalized_inverse_trace_eq (A n) (B n) (hA n) hm (hAband n)).symm)
  · let δ : ℤ → ℝ := fun k => if k = 0 then 1 else 0
    have hδ : Summable (fun k => ‖δ k‖) := by
      apply summable_of_hasFiniteSupport
      refine (Set.finite_singleton (0 : ℤ)).subset ?_
      intro k hk
      by_contra h
      have hk0 : k ≠ 0 := h
      exact hk (by simp [δ, hk0])
    have hsymbol (x : AddCircle T) : covarianceFourier T δ x = ((1 : C(AddCircle T, ℝ)) x : ℂ) := by
      have hterm (k : ℤ) : fourierTerm T δ k = if k = 0 then 1 else 0 := by
        by_cases hk : k = 0
        · ext y
          simp [fourierTerm, δ, hk]
        · simp [fourierTerm, δ, hk]
      simp [covarianceFourier, hterm]
    have hsection (n : ℕ) :
        (1 : Matrix (Fin n) (Fin n) ℝ) = covarianceSection n (fun k => δ (-k)) := by
      ext i j
      simp [covarianceSection, Matrix.one_apply, δ, sub_eq_zero, Fin.val_inj, eq_comm]
    have hone (n : ℕ) :
        let U : Matrix (Fin n) (Fin n) ℝ := (hA n).isHermitian.eigenvectorUnitary
        ∀ i : Fin n, |(star U * (1 : Matrix (Fin n) (Fin n) ℝ) * U) i i| ≤ (1 : ℝ) := by
      intro U i
      have hu : star U * U = 1 := Unitary.coe_star_mul_self _
      rw [mul_one, hu]
      simp
    have h := (covariance_weighted_spectral_limit T γ δ hγ hδ hm zero_le_one a 1 ha hsymbol
      (by simp) A (fun _ => 1) (fun n => (hA n).isHermitian) hAband hAsection hsection hone).2
    simp only [ContinuousMap.one_apply, one_mul] at h
    apply h.congr
    intro n
    rw [normalized_logdet_eq_eigen_trace (hA n) hm (hAband n)]
    simp [normalizedWeightedTrace, normalizedEigenTrace]

end FullToeplitz

section YuleWalker

/-- Toeplitz Gram matrix and lag vector used by the finite Yule–Walker fit. -/
def lagGram (l : ℕ) (c : ℕ → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j => c (max i.val j.val - min i.val j.val)

noncomputable def lagVector (l : ℕ) (c : ℕ → ℝ) : EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun i => c (i.val + 1))

/-- This estimator uses the unbiased lag inversion of Revision 29 and
solves the fitted normal equations by a matrix inverse. -/
noncomputable def recordYuleWalker (n depth l : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin l) :=
  let chat := fun h => recordCovariance n h (depth-h) y
  Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l chat)⁻¹ (lagVector l chat)

private theorem gram_perturbation_invertible {l : ℕ} (G H : Matrix (Fin l) (Fin l) ℝ)
    (m u : ℝ) (hm : u < m)
    (hG : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G x, x⟫_ℝ)
    (hH : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G - Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ ≤ u) :
    IsUnit H := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) G
  let U := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hker (x : EuclideanSpace ℝ (Fin l)) (hx : U x = 0) : x = 0 := by
    by_contra hnx
    have hn := norm_pos_iff.mpr hnx
    have htx : T x = (T - U) x := by rw [sub_apply, hx, sub_zero]
    have hupper : ⟪T x, x⟫_ℝ ≤ u * ‖x‖^2 := by
      rw [htx]
      calc
        _ ≤ ‖⟪(T-U) x, x⟫_ℝ‖ := le_abs_self _
        _ ≤ ‖(T-U) x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (u * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right
          (((T-U).le_opNorm x).trans (mul_le_mul_of_nonneg_right hH hn.le)) hn.le
        _ = _ := by ring
    have hle := (hG x).trans hupper
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hm (sq_pos_of_pos hn))) hle
  have hinj : Function.Injective U := by
    intro x y he
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, he, sub_self]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have h' : U (WithLp.toLp 2 x) = U (WithLp.toLp 2 y) := by
    change WithLp.toLp 2 (H *ᵥ x) = WithLp.toLp 2 (H *ᵥ y)
    rw [he]
  exact congrArg WithLp.ofLp (hinj h')

/-- The concrete record fit is invertible on its covariance event. This
discharges the estimated normal-equation hypothesis in the tap error bound. -/
theorem record_yule_walker_certified (n depth l : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (c : ℕ → ℝ) (φ tail : EuclideanSpace ℝ (Fin l))
    (m e : ℝ) (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hG : ∀ x, m * ‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) x, x⟫_ℝ)
    (htrue : lagVector l c = Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) φ + tail)
    (hrecord : ∀ h ≤ l, |recordCovariance n h (depth-h) y - c h| ≤ e) :
    IsUnit (lagGram l (fun h => recordCovariance n h (depth-h) y)) ∧
      ‖recordYuleWalker n depth l y - φ‖ ≤
        (Real.sqrt l * e + l*e*‖φ‖ + ‖tail‖)/(m-l*e) := by
  let chat := fun h => recordCovariance n h (depth-h) y
  let G := lagGram l c
  let H := lagGram l chat
  have hentry (i j : Fin l) : |H i j - G i j| ≤ e := by
    apply hrecord
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hT := Paper1Revision26.matrix_operator_error_of_entry_bound (H-G) e he hentry
  rw [map_sub, Fintype.card_fin] at hT
  have hU := gram_perturbation_invertible G H m (l*e) hm hG (by
    rw [← norm_sub_rev]
    exact hT)
  refine ⟨hU, ?_⟩
  have hsolve : Matrix.toEuclideanCLM (𝕜 := ℝ) H (recordYuleWalker n depth l y) =
      lagVector l chat := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹ (lagVector l chat)) = _
    rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hU), map_one]
    rfl
  have hv (i : Fin l) : |lagVector l chat i - lagVector l c i| ≤ e :=
    hrecord _ (Nat.succ_le_of_lt i.isLt)
  simpa only [Fintype.card_fin] using Paper1Revision26.finite_yule_walker_from_entry_errors
    G H φ (recordYuleWalker n depth l y) (lagVector l c) (lagVector l chat)
    tail m e he (by simpa only [Fintype.card_fin] using hm) hG hentry hv htrue hsolve

/-- From fitted taps to the pilot regime's post-cut budget, with the
explicit truncation tail and the Euclidean coefficient error. -/
theorem pilot_budget_from_taps (l : ℕ) (fitted truth : EuclideanSpace ℝ (Fin l))
    (budget remainder e : ℝ)
    (he : ‖fitted - truth‖ ≤ e)
    (htail : |(∑ i : Fin l, truth i) - budget| ≤ remainder) :
    |(∑ i : Fin l, fitted i) - budget| ≤ Real.sqrt l * e + remainder := by
  let x := fitted - truth
  have he' : |∑ i : Fin l, x i| ≤ Real.sqrt l * ‖x‖ := by
    have hs : (∑ i : Fin l, x i)^2 ≤ (l : ℝ)*‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq
        (R := ℝ) (Finset.univ : Finset (Fin l)) (fun i => x i) (fun _ => 1)
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two, ← pow_two, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
    exact hs
  rw [show (∑ i : Fin l, fitted i) - budget =
      (∑ i : Fin l, x i) + ((∑ i : Fin l, truth i) - budget) by
    dsimp [x]
    rw [Finset.sum_sub_distrib]
    ring]
  exact (abs_add_le _ _).trans
    (add_le_add (he'.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))) htail)

/-- Two pilot records may be dependent. The confidence event for their
budget difference follows from the two marginal budget bounds. -/
theorem joint_pilot_budget_failure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (pre post : Ω → ℝ)
    (S₀ S₁ r₀ r₁ β₀ β₁ : ℝ)
    (hpre : P.real {x | r₀ < |pre x - S₀|} ≤ β₀)
    (hpost : P.real {x | r₁ < |post x - S₁|} ≤ β₁) :
    P.real {x | r₀+r₁ < |(post x-pre x)-(S₁-S₀)|} ≤ β₀+β₁ := by
  have hsub : {x | r₀+r₁ < |(post x-pre x)-(S₁-S₀)|} ⊆
      {x | r₀ < |pre x-S₀|} ∪ {x | r₁ < |post x-S₁|} := by
    intro x hx
    by_contra h
    have h0 : |pre x-S₀| ≤ r₀ := le_of_not_gt (fun he => h (Or.inl he))
    have h1 : |post x-S₁| ≤ r₁ := le_of_not_gt (fun he => h (Or.inr he))
    have hsum := abs_sub_le (post x-S₁) 0 (pre x-S₀)
    rw [sub_zero, zero_sub, abs_neg] at hsum
    have heq : (post x-S₁)-(pre x-S₀) = (post x-pre x)-(S₁-S₀) := by ring
    rw [heq] at hsum
    exact (not_lt_of_ge (hsum.trans (add_le_add h1 h0) |>.trans_eq (add_comm _ _))) hx
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hpre hpost))

/-- The feedback budget in the recorded regime is the sum of its fitted taps. -/
noncomputable def recordFeedbackBudget (n depth l : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin l, recordYuleWalker n depth l y i

/-- Propagate the covariance confidence event through the actual normal
equations and the scalar budget estimate used in the pilot. -/
theorem record_budget_confidence (n depth l : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure P]
    (c : ℕ → ℝ) (φ tail : EuclideanSpace ℝ (Fin l)) (m e budget remainder β : ℝ)
    (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hG : ∀ x, m * ‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) x, x⟫_ℝ)
    (htrue : lagVector l c = Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) φ + tail)
    (htail : |(∑ i : Fin l, φ i)-budget| ≤ remainder)
    (hCov : P.real {y | ∃ h ≤ l, e < |recordCovariance n h (depth-h) y - c h|} ≤ β) :
    let bound := (Real.sqrt l * e + l*e*‖φ‖ + ‖tail‖)/(m-l*e)
    P.real {y | Real.sqrt l * bound + remainder <
      |recordFeedbackBudget n depth l y - budget|} ≤ β := by
  dsimp only
  refine (measureReal_mono ?_).trans hCov
  intro y hy
  by_contra h
  have hrec (j : ℕ) (hj : j ≤ l) : |recordCovariance n j (depth-j) y - c j| ≤ e :=
    le_of_not_gt (fun he' => h ⟨j, hj, he'⟩)
  have hfit := (record_yule_walker_certified n depth l y c φ tail m e he hm hG htrue hrec).2
  exact (not_lt_of_ge (pilot_budget_from_taps l (recordYuleWalker n depth l y) φ
    budget remainder _ hfit htail)) hy

/-- A Gaussian price-return record drives the covariance inversion, the
normal-equation solve, and the final scalar budget confidence interval. -/
theorem gaussian_record_budget_confidence (n depth l : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (c : ℕ → ℝ) (φ tail : EuclideanSpace ℝ (Fin l))
    (C r a b x m e budget remainder : ℝ) (hx : 0 < x)
    (hdepth : depth < n) (hl : l ≤ depth) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ h, |c h| ≤ C * r ^ h)
    (hstat : ∀ h ∈ Finset.Icc 1 depth, ∀ i : Fin (n - h),
      S (lagStart i) (lagEnd i) = 2 * c h - c (h - 1) - c (h + 1) ∧
      S (lagEnd i) (lagStart i) = 2 * c h - c (h - 1) - c (h + 1))
    (h₂ : ∀ h ∈ Finset.Icc 1 depth, ∀ H :
      (CFC.sqrt S * sampleLagMatrix n h * CFC.sqrt S).IsHermitian,
      ∑ i, (H.eigenvalues i) ^ 2 ≤ a ^ 2)
    (hmax : ∀ h ∈ Finset.Icc 1 depth, ∀ (H :
      (CFC.sqrt S * sampleLagMatrix n h * CFC.sqrt S).IsHermitian) i,
      |H.eigenvalues i| ≤ b)
    (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hthreshold : ∀ h ≤ l, let q := depth-h
      (∑ j ∈ Finset.range q, ((j : ℝ)+1)) * (4*a*Real.sqrt x + 4*b*x) +
        C * (((q : ℝ)+1)*r^(h+q) + (q : ℝ)*r^(h+q+1)) ≤ e)
    (hG : ∀ y, m * ‖y‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) y, y⟫_ℝ)
    (htrue : lagVector l c = Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l c) φ + tail)
    (htail : |(∑ i : Fin l, φ i)-budget| ≤ remainder) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    let bound := (Real.sqrt l * e + l*e*‖φ‖ + ‖tail‖)/(m-l*e)
    P.real {y | Real.sqrt l * bound + remainder <
      |recordFeedbackBudget n depth l y - budget|} ≤ (Finset.Icc 1 depth).card * (2 * Real.exp (-x)) := by
  dsimp only
  apply record_budget_confidence n depth l _ c φ tail m e budget remainder _ he hm hG htrue htail
  refine (measureReal_mono ?_).trans
    (record_covariance_failure n depth S hS c C r a b x hx hdepth ha hb hc hstat h₂ hmax)
  rintro y ⟨h, hh, hy⟩
  exact ⟨h, hh.trans hl, (hthreshold h hh).trans_lt hy⟩

/-- Confidence bounds for the two fitted records suffice for a sound
ceiling decision on the change in the pilot budget, under any joint law. -/
theorem two_record_pilot_ceiling_error {n₀ n₁ : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁)))
    [IsFiniteMeasure P] (depth₀ depth₁ l₀ l₁ : ℕ)
    (S₀ S₁ r₀ r₁ β₀ β₁ ceiling : ℝ)
    (hpre : P.real {y | r₀ < |recordFeedbackBudget n₀ depth₀ l₀ y.1 - S₀|} ≤ β₀)
    (hpost : P.real {y | r₁ < |recordFeedbackBudget n₁ depth₁ l₁ y.2 - S₁|} ≤ β₁) :
    let estimate := fun y : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁) =>
      recordFeedbackBudget n₁ depth₁ l₁ y.2 - recordFeedbackBudget n₀ depth₀ l₀ y.1
    P.real {y | (ceilingDecision (estimate y) (r₀+r₁) ceiling = some true ∧ ceiling ≤ S₁-S₀) ∨
      (ceilingDecision (estimate y) (r₀+r₁) ceiling = some false ∧ S₁-S₀ ≤ ceiling)} ≤ β₀+β₁ := by
  intro estimate
  apply le_trans (b := P.real {y | r₀+r₁ < |estimate y - (S₁-S₀)|})
  · exact measureReal_mono (fun y hy => by
      by_contra h
      have hs := ceiling_decision_sound (estimate y) (S₁-S₀) (r₀+r₁) ceiling (le_of_not_gt h)
      rcases hy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact (not_lt_of_ge h₂) (hs.1 h₁)
      · exact (not_lt_of_ge h₂) (hs.2 h₁))
  · exact joint_pilot_budget_failure P (fun y => recordFeedbackBudget n₀ depth₀ l₀ y.1)
      (fun y => recordFeedbackBudget n₁ depth₁ l₁ y.2) S₀ S₁ r₀ r₁ β₀ β₁ hpre hpost

/-- The population correction in the two-record pilot is Lipschitz in
the evaluation root, uniformly over moment orders and the support interval. -/
theorem pilot_correction_root_lipschitz (ν : Measure ℝ) [IsFiniteMeasure ν]
    (j : ℕ) (b μ d e : ℝ) (hb : b ≤ 1) (hμ : 0 < μ)
    (hd : b + μ ≤ d) (he : b + μ ≤ e)
    (hsupport : ∀ᵐ r ∂ν, r ∈ Icc 0 b) :
    |(∫ r, r^j/(d-r) ∂ν) - (∫ r, r^j/(e-r) ∂ν)| ≤
      ν.real univ / μ^2 * |d-e| := by
  have hbound (u : ℝ) (hu : b+μ ≤ u) :
      Integrable (fun r : ℝ => r^j/(u-r)) ν := by
    have hm : Measurable (fun r : ℝ => r^j/(u-r)) := by fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable (1/μ)
    filter_upwards [hsupport] with r hr
    have hsep : μ ≤ u-r := by linarith only [hu, hr.2]
    have hp := pow_le_one₀ hr.1 (hr.2.trans hb) (n := j)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hr.1 _) (hμ.le.trans hsep))]
    exact div_le_div₀ zero_le_one hp hμ hsep
  rw [← integral_sub (hbound d hd) (hbound e he), ← Real.norm_eq_abs]
  calc
    _ ≤ (|d-e|/μ^2) * ν.real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hsupport] with r hr
      have hrd : μ ≤ d-r := by linarith only [hd, hr.2]
      have hre : μ ≤ e-r := by linarith only [he, hr.2]
      have hd0 := hμ.trans_le hrd
      have he0 := hμ.trans_le hre
      have hprod : μ^2 ≤ (d-r)*(e-r) := by
        simpa only [pow_two] using mul_le_mul hrd hre hμ.le hd0.le
      have hp := pow_le_one₀ hr.1 (hr.2.trans hb) (n := j)
      rw [show r^j/(d-r) - r^j/(e-r) = r^j*(e-d)/((d-r)*(e-r)) by
          field_simp [hd0.ne', he0.ne']; ring,
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hr.1 _),
        abs_of_pos (mul_pos hd0 he0), abs_sub_comm e d]
      have hnum : r^j * |d-e| ≤ |d-e| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (abs_nonneg (d-e))
      exact div_le_div₀ (abs_nonneg _) hnum (by positivity) hprod
    _ = _ := by ring

end YuleWalker

section ExactRate

open InformationTheory Paper1Revision27

/-- The covariance-section Frobenius bound follows by injecting each row
into the full lag sequence. It also applies to differences of two sections. -/
theorem toeplitz_section_frobenius_bound (n : ℕ) (c : ℤ → ℝ)
    (hc : Summable (fun k => c k ^ 2)) :
    (∑ i : Fin n, ∑ j : Fin n, (covarianceSection n c i j)^2) ≤
      n * ∑' k : ℤ, c k ^ 2 := by
  classical
  have hrow (i : Fin n) : (∑ j : Fin n, (covarianceSection n c i j)^2) ≤
      ∑' k : ℤ, c k ^ 2 := by
    let f := fun j : Fin n => (i.val : ℤ) - j.val
    have hinj : Function.Injective f := by
      intro x y h
      apply Fin.ext
      dsimp [f] at h
      omega
    calc
      _ = ∑ k ∈ Finset.univ.image f, c k ^ 2 := by
        rw [Finset.sum_image hinj.injOn]
        rfl
      _ ≤ _ := hc.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _ : Fin n, ∑' k : ℤ, c k ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp

/-- Applying the tangent inequality for log to the reciprocal gives the
quadratic Gaussian likelihood bound on any positive spectral interval. -/
theorem gaussian_log_contrast_quadratic (v m : ℝ) (hm : 0 < m) (hv : m ≤ v) :
    v - 1 - Real.log v ≤ (v-1)^2 / m := by
  have hv0 := hm.trans_le hv
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv0)
  rw [Real.log_inv] at h
  have hq : v-1-Real.log v ≤ (v-1)^2/v := by
    rw [show (v-1)^2/v = v-2+v⁻¹ by field_simp; ring]
    linarith
  exact hq.trans (div_le_div_of_nonneg_left (sq_nonneg _) hm hv)

/-- Unit KL for the actual Gaussian record follows once simultaneous
whitening gives a common lower eigenvalue and a quadratic discrepancy bound. -/
theorem gaussian_whitened_unit_kl (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (m : ℝ) (hm : 0 < m)
    (hband : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ≥0),
      IsUnit A → A*S*star A = 1 → A*T*star A = Matrix.diagonal (fun i => (v i : ℝ)) →
      (∀ i, m ≤ (v i : ℝ)) ∧ (∑ i, ((v i : ℝ)-1)^2) ≤ 2*m) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
      (multivariateGaussian 0 S) ≤ 1 := by
  obtain ⟨v, _, ⟨A, hA, hI, hD⟩, hKL⟩ := positive_definite_gaussian_record_kl n S T hS hT
  obtain ⟨hlo, hsum⟩ := hband A v hA hI hD
  rw [hKL]
  calc
    _ ≤ ∑ i, ENNReal.ofReal (((v i : ℝ)-1)^2 / (2*m)) := by
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      have h := gaussian_log_contrast_quadratic (v i) m hm (hlo i)
      linarith only [h, show ((v i : ℝ)-1)^2/(2*m) = (((v i : ℝ)-1)^2/m)/2 by ring]
    _ = ENNReal.ofReal ((∑ i, ((v i : ℝ)-1)^2)/(2*m)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.sum_div]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_one (by positivity)).2 hsum

/-- The exact finite-record Gaussian KL identity passes to the stationary
trace and log-determinant limits, with the dimension correction retained. -/
theorem gaussian_record_kl_rate (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).PosDef) (hT : ∀ n, (T n).PosDef) (τ s t : ℝ)
    (htrace : Tendsto (fun n => ((S n)⁻¹ * T n).trace / (n : ℝ)) atTop (𝓝 τ))
    (hlogs : Tendsto (fun n => Real.log (S n).det / (n : ℝ)) atTop (𝓝 s))
    (hlogt : Tendsto (fun n => Real.log (T n).det / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n))
      (multivariateGaussian 0 (S n))).toReal / (n : ℝ))
      atTop (𝓝 ((τ - 1 - t + s)/2)) := by
  have h := (((htrace.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub hlogt).add hlogs).div_const 2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Paper1Revision26.gaussian_record_trace_logdet_kl (S n) (T n) (hS n) (hT n)]
  field_simp

/-- Turning a signed residual difference into two different budgets uses
branch Lipschitz control and the stated nondegeneracy of the budget derivative. -/
theorem post_cut_target_separation (F Q : ℝ → ℝ) (dl dr wl wr J K q : ℝ)
    (hF : F dr = 0) (hK : 0 < K) (hq : 0 ≤ q) (hw : 0 ≤ wl)
    (hgap : J ≤ |F dl|) (hLip : |F dr - F dl| ≤ K * |dr-dl|)
    (hQ : q * |dr-dl| ≤ |Q dr-Q dl|) :
    wl * q * (J/K) - |wr-wl| * |Q dr| ≤ |wr * Q dr - wl * Q dl| := by
  rw [hF, zero_sub, abs_neg] at hLip
  have hd := (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hgap.trans hLip)
  have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hd hq).trans hQ) hw
  have ht := abs_add_le (wr * Q dr - wl * Q dl) (-(wr-wl)*Q dr)
  rw [show wr * Q dr - wl * Q dl + -(wr-wl)*Q dr = wl * (Q dr-Q dl) by ring,
      abs_mul, abs_of_nonneg hw, abs_mul (-(wr-wl)), abs_neg] at ht
  linarith only [ht, h, show wl * q * (J/K) = wl * (q*(J/K)) by ring]

end ExactRate

/-- The exponential deviations of normalized finite-record likelihoods
imply almost-sure convergence on nested prefixes by Borel–Cantelli. -/
theorem likelihood_limit_of_exponential_tails {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (likelihood : ℕ → Ω → ℝ) (mean : ℕ → ℝ) (rate : ℝ)
    (hlim : Tendsto mean atTop (𝓝 rate))
    (htail : ∀ ε > 0, ∃ a > 0, ∀ n : ℕ,
      P {ω | ε ≤ |likelihood n ω - mean n|} ≤ ENNReal.ofReal (2 * Real.exp (-a * n))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => likelihood n ω) atTop (𝓝 rate) := by
  have hEvent (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |likelihood n ω - mean n| < 1 / (k+1 : ℝ) := by
    let e := 1 / (k+1 : ℝ)
    obtain ⟨a, ha, hbound⟩ := htail e (by dsimp [e]; positivity)
    have hgeo : Summable (fun n : ℕ => 2 * Real.exp (-a * n)) := by
      have hlt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
      simpa only [← Real.exp_nat_mul, mul_comm _ (-a)] using
        (summable_geometric_of_lt_one (Real.exp_pos (-a)).le hlt).mul_left 2
    have hsum : (∑' n, P {ω | e ≤ |likelihood n ω - mean n|}) ≠ ∞ :=
      ne_top_of_le_ne_top hgeo.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbound)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    exact hω.mono fun n hn => lt_of_not_ge hn
  have hcount : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
      |likelihood n ω - mean n| < 1 / (k+1 : ℝ) := ae_all_iff.mpr hEvent
  filter_upwards [hcount] with ω hω
  have hcenter : Tendsto (fun n => likelihood n ω - mean n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
    filter_upwards [hω k] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hn.trans hk
  simpa only [sub_add_cancel, zero_add] using hcenter.add hlim

/-- Nested prefixes with their actual Gaussian laws satisfy the almost-sure
likelihood limit once the whitened eigenvalues and the mean limit are bounded. -/
theorem gaussian_prefix_likelihood_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (hY : ∀ n, Measurable (Y n))
    (S A : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hA : ∀ n, (A n).IsHermitian)
    (hlaw : ∀ n, P.map (Y n) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n))
    (offset : ℕ → ℝ) (K rate : ℝ) (hK : 0 < K)
    (heigen : ∀ n (H : (CFC.sqrt (S n) * A n * CFC.sqrt (S n)).IsHermitian) i,
      |H.eigenvalues i| ≤ K)
    (hmean : Tendsto (fun n => ((S n * A n).trace + offset n) / (n : ℝ)) atTop (𝓝 rate)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ((Y n ω ⬝ᵥ A n *ᵥ Y n ω) + offset n) / (n : ℝ)) atTop (𝓝 rate) := by
  apply likelihood_limit_of_exponential_tails P _ _ rate hmean
  intro ε hε
  let t := min 1 (ε / (8*K))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : 8*K*t ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 8*K by positivity)).mp (min_le_right 1 (ε/(8*K)))
    nlinarith only [h]
  refine ⟨t^2, by positivity, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [not_le_of_gt hε]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsq (H : (CFC.sqrt (S n) * A n * CFC.sqrt (S n)).IsHermitian) :
      ∑ i, (H.eigenvalues i)^2 ≤ (K*Real.sqrt n)^2 := by
    calc
      _ ≤ ∑ _ : Fin n, K^2 := Finset.sum_le_sum (fun i _ => by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (H.eigenvalues i)) (heigen n H i) 2)
      _ = _ := by simp [mul_pow, Real.sq_sqrt hn'.le, mul_comm]
  have hx : 0 < t^2*(n : ℝ) := by positivity
  have htail := actual_gaussian_quadratic_tail (S n) (A n) (hS n) (hA n)
    (K*Real.sqrt n) K (t^2*n) (by positivity) hK hx hsq (heigen n)
  have hsqrt : Real.sqrt (t^2*(n : ℝ)) = t*Real.sqrt n := by
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hthreshold : 4*(K*Real.sqrt n)*Real.sqrt (t^2*n) + 4*K*(t^2*n) ≤ ε*n := by
    rw [hsqrt]
    have ht2 : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left ht1 ht.le]
    calc
      _ = (4*K*t + 4*K*t^2)*n := by
        calc
          _ = (4*K*t * (Real.sqrt n)^2) + (4*K*t^2)*n := by ring
          _ = _ := by rw [Real.sq_sqrt hn'.le]; ring
      _ ≤ ε*n := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 4*K by positivity), htε]) hn'.le
  let E := {y : EuclideanSpace ℝ (Fin n) | 4*(K*Real.sqrt n)*Real.sqrt (t^2*n) + 4*K*(t^2*n) ≤
    |(y ⬝ᵥ A n *ᵥ y) - (S n * A n).trace|}
  have hE : MeasurableSet E := by
    unfold E dotProduct Matrix.mulVec
    exact measurableSet_le measurable_const (by fun_prop)
  refine (measure_mono (t := (Y n) ⁻¹' E) ?_).trans ?_
  · intro ω hω
    change _ ≤ |(Y n ω ⬝ᵥ A n *ᵥ Y n ω) - (S n * A n).trace|
    apply hthreshold.trans
    apply (le_div_iff₀ hn').mp
    simpa only [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hn'] using (Set.mem_ofPred_eq.mp hω)
  · rw [← Measure.map_apply (hY n) hE, hlaw n, show -(t^2)*n = -(t^2*n) by ring]
    simpa [E, measureReal_def] using ENNReal.ofReal_le_ofReal htail

end Paper1Revision30
