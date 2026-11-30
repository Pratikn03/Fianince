import PublicationRevision33
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Revision 34: logarithmic depth and finite-grid minimax certificates
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators InnerProductSpace NNReal ENNReal
open Asymptotics Paper1Revision31 Paper1Revision32 Paper1Revision33

namespace Paper1Revision34

/-- The autoregression order used by the price-only estimator. -/
noncomputable def fitOrder (b : ℝ) (n : ℕ) : ℕ :=
  ⌈Real.log n / (-2 * Real.log b)⌉₊

/-- Additional return lags undo the second difference at the common covariance radius. -/
noncomputable def inversionDepth (b ρ : ℝ) (n : ℕ) : ℕ :=
  max (fitOrder b n + 1) (fitOrder ρ n)

theorem fit_order_bounds (b : ℝ) (n : ℕ) (hb : 0 < b) (hb1 : b < 1) (hn : 1 < n) :
    0 < fitOrder b n ∧
    Real.log n / (-2 * Real.log b) ≤ (fitOrder b n : ℝ) ∧
    (fitOrder b n : ℝ) ≤ Real.log n / (-2 * Real.log b) + 1 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < Real.log n / (-2 * Real.log b) :=
    div_pos (Real.log_pos hn') (by linarith [Real.log_neg hb hb1])
  exact ⟨by rw [fitOrder, Nat.ceil_pos]; exact hpos, Nat.le_ceil _,
    (Nat.ceil_lt_add_one hpos.le).le⟩

theorem geometric_tail_at_fit_order (b : ℝ) (n : ℕ)
    (hb : 0 < b) (hb1 : b < 1) (hn : 1 < n) :
    b ^ fitOrder b n ≤ (n : ℝ) ^ (-(1/2) : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hbLog := Real.log_neg hb hb1
  have h := mul_le_mul_of_nonpos_left (fit_order_bounds b n hb hb1 hn).2.1 hbLog.le
  have heq : Real.log b * (Real.log n / (-2 * Real.log b)) =
      Real.log n * (-(1/2) : ℝ) := by
    field_simp [hbLog.ne', hbLog.ne]
  rw [heq] at h
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hn']
  exact Real.exp_le_exp.mpr h

private theorem eventually_log_power_mul_decay (k : ℝ) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k hp).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 ≤ (n : ℝ) := by positivity
  change Real.log n ^ k / (n:ℝ)^p = _
  rw [Real.rpow_neg hpos, div_eq_mul_inv]

/-- Both logarithmic depths fit in the record, with at least half the
observations left at the largest sampled lag. -/
theorem eventual_log_depth_bounds (b ρ β : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop,
      let l := fitOrder b n
      let d := inversionDepth b ρ n
      let x := Real.log (2*(d:ℝ)/β)
      1 ≤ Real.log n ∧ 0 < l ∧ l ≤ d ∧ d < n ∧
      (d:ℝ) ≤ D*Real.log n ∧ (n:ℝ)/2 ≤ ((n-d:ℕ):ℝ) ∧
      (0 < x ∧ x ≤ Real.log n) ∧
      b^l ≤ (n:ℝ)^(-(1/2):ℝ) ∧ ρ^d ≤ (n:ℝ)^(-(1/2):ℝ) := by
  let B := 1 / (-2 * Real.log b)
  let P := 1 / (-2 * Real.log ρ)
  let D := B+P+2
  have hB : 0 < B := by dsimp [B]; exact one_div_pos.mpr (by linarith [Real.log_neg hb hb1])
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (by linarith [Real.log_neg hρ hρ1])
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hsmall := (eventually_log_power_mul_decay 1 1 zero_lt_one).eventually
    (gt_mem_nhds (show 0 < β/(2*D) by positivity))
  filter_upwards [hlog,hsmall,eventually_gt_atTop (1:ℕ)] with n hlogn hsn hn
  dsimp only
  let l := fitOrder b n
  let d := inversionDepth b ρ n
  have hl := fit_order_bounds b n hb hb1 hn
  have hr := fit_order_bounds ρ n hρ hρ1 hn
  have hld : l ≤ d := (Nat.le_succ l).trans (le_max_left _ _)
  have hdp : 0 < d := hl.1.trans_le hld
  have hdlog : (d:ℝ) ≤ D*Real.log n := by
    unfold d inversionDepth
    rw [Nat.cast_max]
    apply max_le
    · rw [Nat.cast_add, Nat.cast_one]
      have hh := hl.2.2
      rw [div_eq_mul_one_div] at hh
      dsimp [B,D] at *
      nlinarith only [hh,hlogn,mul_nonneg hP.le (show 0 ≤ Real.log n by linarith)]
    · have hh := hr.2.2
      rw [div_eq_mul_one_div] at hh
      dsimp [P,D] at *
      nlinarith only [hh,hlogn,mul_nonneg hB.le (show 0 ≤ Real.log n by linarith)]
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hscaled : D*Real.log n < β*(n:ℝ)/2 := by
    rw [Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv] at hsn
    have h := (div_lt_div_iff₀ hnpos (show 0 < 2*D by positivity)).1 hsn
    linarith only [h]
  have hdhalf : (d:ℝ) < (n:ℝ)/2 := hdlog.trans_lt
    (hscaled.trans_le (by nlinarith only [mul_nonneg (sub_nonneg.mpr hβ1.le) hnpos.le]))
  have hdn : d < n := by
    exact_mod_cast (show (d:ℝ) < (n:ℝ) by linarith)
  have hxp := (price_lag_failure_level d β hdp hβ hβ1).1
  have hxle : Real.log (2*(d:ℝ)/β) ≤ Real.log n := by
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ hβ).2
    linarith only [hdlog,hscaled]
  refine ⟨hlogn,hl.1,hld,hdn,hdlog,?_,⟨hxp,hxle⟩,geometric_tail_at_fit_order b n hb hb1 hn,?_⟩
  · rw [Nat.cast_sub hdn.le]
    linarith
  · exact (pow_le_pow_of_le_one hρ.le hρ1.le (le_max_right (l+1) _)).trans
      (geometric_tail_at_fit_order ρ n hρ hρ1 hn)

/-- A strict continuous approximation lower bound on a compact coefficient
set is witnessed by finitely many points of the memory support. -/
theorem finite_grid_witness {E X : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) (loss : E → X → ℝ) (A : ℝ)
    (hc : ∀ x, Continuous fun p => loss p x)
    (hw : ∀ p ∈ K, ∃ x, A < loss p x) :
    ∃ s : Finset X, ∀ p ∈ K, ∃ x ∈ s, A < loss p x := by
  classical
  let V := fun x => {p | A < loss p x}
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V
    (fun x => isOpen_lt continuous_const (hc x)) (fun p hp => by
      obtain ⟨x,hx⟩ := hw p hp
      exact mem_iUnion.mpr ⟨x,hx⟩)
  refine ⟨s,fun p hp => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs hp)
  obtain ⟨hm,hval⟩ := mem_iUnion.mp hx
  exact ⟨x,hm,hval⟩

/-- Transfer an approximation bound on the memory interval to finite
support signed weights. The strict inequality absorbs compactness loss. -/
theorem interval_stieltjes_signed_certificate (N : ℕ) (b z B ε L L' : ℝ)
    (hB : 0 < B) (he : 0 < ε) (hLL : L' < L)
    (hLower : ∀ p : EuclideanSpace ℝ (Fin N), ‖p‖ ≤ L' →
      ∃ r ∈ Icc (0:ℝ) b, L ≤ |B/(z-r)-(B/ε)*(∑ j : Fin N, p j*r^j.val)|) :
    ∃ (s : Finset (Icc (0:ℝ) b)) (ω : s → ℝ), (∑ i, |ω i|) ≤ B ∧
      ‖(WithLp.toLp 2 (fun j : Fin N => ∑ i : s, ω i*(i.val.val)^j.val) :
        EuclideanSpace ℝ (Fin N))‖ ≤ ε ∧
      L' ≤ finiteStieltjes Finset.univ ω (fun i : s => i.val.val) z := by
  let loss := fun (p : EuclideanSpace ℝ (Fin N)) (r : Icc (0:ℝ) b) =>
    |B/(z-r.val)-(B/ε)*(∑ j : Fin N, p j*r.val^j.val)|
  have hc (r : Icc (0:ℝ) b) : Continuous fun p => loss p r := by
    unfold loss
    fun_prop
  obtain ⟨s,hs⟩ := finite_grid_witness
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) L') loss L' hc (by
      intro p hp
      have hball : ‖p‖ ≤ L' := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      obtain ⟨r,hr,hl⟩ := hLower p hball
      exact ⟨⟨r,hr⟩,hLL.trans_le hl⟩)
  refine ⟨s,finite_stieltjes_signed_certificate N (fun i : s => i.val.val) z B ε L' hB he ?_⟩
  intro p
  by_cases h : L' ≤ ‖p‖
  · exact h.trans (le_max_right _ _)
  · obtain ⟨r,hr,hval⟩ := hs p (by
      simpa [Metric.mem_closedBall,dist_zero_right] using (lt_of_not_ge h).le)
    refine hval.le.trans ((norm_le_pi_norm (fun i : s =>
      B/(z-i.val.val)-(B/ε)*(∑ j : Fin N, p j*i.val.val^j.val)) ⟨r,hr⟩).trans
      (le_max_left _ _))

/-- Uniform lag and tap radii at the actual logarithmic depths. Constants
depend on the spectral and tail bounds, independently of the population. -/
theorem eventual_logarithmic_tap_bound (b ρ β C K A σ : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hσ : 0 < σ) :
    ∃ D J, 0 < J ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      let l := fitOrder b n
      let d := inversionDepth b ρ n
      let x := Real.log (2*(d:ℝ)/β)
      let η := 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(K/((n-d:ℕ):ℝ))*x
      let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
      let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
        Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
      1 ≤ Real.log n ∧ 0 < l ∧ l ≤ d ∧ d < n ∧ 0 < x ∧
      0 ≤ e ∧ (l:ℝ)*e ≤ σ/8 ∧
      Real.sqrt l ≤ D*(Real.log n)^(1/2:ℝ) ∧
      0 ≤ tap ∧ tap ≤ J*(Real.log n)^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by
  obtain ⟨D,hD,hdepth⟩ := eventual_log_depth_bounds b ρ β hb hb1 hρ hρ1 hβ hβ1
  let V := 12*K*D^2+C*(2*D+1)
  let W := Real.sqrt (A^2/(1-b^2))
  let U := A*C/(1-b)
  let J := (Real.sqrt D*V+D*V*W+Real.sqrt D*U)/(σ/8)+1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨Real.sqrt D,J,hJ,Real.sqrt_pos.2 hD,?_⟩
  have hlim : Tendsto (fun n : ℕ => (D*V)*(Real.log n)^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using
      (eventually_log_power_mul_decay (7/2) (1/2) (by norm_num)).const_mul (D*V)
  have hroom := hlim.eventually (gt_mem_nhds (show (0:ℝ) < σ/8 by positivity))
  filter_upwards [hdepth,hroom,eventually_gt_atTop (1:ℕ)] with n hd hevent hn
  dsimp only at hd ⊢
  rcases hd with ⟨hlog,hl,hld,hdn,hdlog,hdhalf,⟨hx,hxlog⟩,hbl,hρd⟩
  let l := fitOrder b n
  let d := inversionDepth b ρ n
  let x := Real.log (2*(d:ℝ)/β)
  let η := 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(K/((n-d:ℕ):ℝ))*x
  let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
  let L := Real.log n
  let I := (n:ℝ)^(-(1/2):ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn.le
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hL : 1 ≤ L := hlog
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hI : 0 ≤ I := Real.rpow_nonneg hn0.le _
  have hsqrtN : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hIeq : (Real.sqrt n)⁻¹ = I := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le]
  have hd0 : 0 < ((n-d:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηbound : η ≤ (12*K)*Real.sqrt L*I := by
    have hone : Real.sqrt n ≤ Real.sqrt (2*((n-d:ℕ):ℝ)) :=
      Real.sqrt_le_sqrt (by linarith only [hdhalf])
    have htwo : K/((n-d:ℕ):ℝ) ≤ 2*K/(n:ℝ) := by
      calc
        _ ≤ K/((n:ℝ)/2) := div_le_div_of_nonneg_left hK (by positivity) hdhalf
        _ = _ := by ring
    have hlogn : L ≤ (n:ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (sub_le_self _ zero_le_one)
    have hterm : L/(n:ℝ) ≤ Real.sqrt L*I := by
      rw [← hIeq, ← div_eq_mul_inv, ← Real.sqrt_div hL0]
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      exact mul_le_of_le_one_right (div_nonneg hL0 hn0.le) ((div_le_one hn0).2 hlogn)
    have hterm₁ : 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x ≤
        (4*K)*Real.sqrt L*I := by
      calc
        _ ≤ 4*(K/Real.sqrt n)*Real.sqrt L := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hK hsqrtN hone) (by norm_num))
            (Real.sqrt_le_sqrt hxlog) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [← hIeq]; ring
    have hterm₂ : 4*(K/((n-d:ℕ):ℝ))*x ≤ (8*K)*Real.sqrt L*I := by
      calc
        _ ≤ 4*(2*K/(n:ℝ))*L :=
          mul_le_mul (mul_le_mul_of_nonneg_left htwo (by norm_num))
            hxlog hx.le (by positivity)
        _ = (8*K)*(L/(n:ℝ)) := by ring
        _ ≤ _ := by
          rw [mul_assoc (8*K)]
          exact mul_le_mul_of_nonneg_left hterm (by positivity)
    dsimp [η]
    linarith only [hterm₁,hterm₂]
  have hcast : (l:ℝ) ≤ (d:ℝ) := by exact_mod_cast hld
  have hlL : (l:ℝ) ≤ D*L := hcast.trans hdlog
  have hroot : Real.sqrt l ≤ Real.sqrt D*Real.sqrt L := by
    rw [← Real.sqrt_mul hD.le]
    exact Real.sqrt_le_sqrt hlL
  have hpow (r s : ℝ) (hrs : r ≤ s) : L^r ≤ L^s := Real.rpow_le_rpow_of_exponent_le hL hrs
  have hcombine (r s : ℝ) : L^r * L^s = L^(r+s) :=
    (Real.rpow_add (zero_lt_one.trans_le hL) _ _).symm
  have hlog25 : L^2*Real.sqrt L = L^(5/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, hcombine]
    norm_num
  have hLle25 : L ≤ L^(5/2:ℝ) := by simpa only [Real.rpow_one] using hpow 1 (5/2) (by norm_num)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have heb : e ≤ V*L^(5/2:ℝ)*I := by
    have h1 : (d:ℝ)^2*η ≤ (12*K*D^2)*L^(5/2:ℝ)*I := by
      calc
        _ ≤ (D*L)^2*((12*K)*Real.sqrt L*I) := by gcongr
        _ = _ := by rw [show (D*L)^2*((12*K)*Real.sqrt L*I) =
            (12*K*D^2)*(L^2*Real.sqrt L)*I by ring,hlog25]
    have h2 : C*((2*(d:ℝ)+1)*ρ^d) ≤ C*(2*D+1)*L^(5/2:ℝ)*I := by
      have hcoef : 2*(d:ℝ)+1 ≤ (2*D+1)*L := by nlinarith only [hdlog,hL]
      calc
        _ ≤ C*((2*D+1)*L*I) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact mul_le_mul hcoef hρd (pow_nonneg hρ.le _) (by positivity)
        _ = C*(2*D+1)*L*I := by ring
        _ ≤ _ := by gcongr
    dsimp [e,V]
    linarith only [h1,h2]
  have h37 : L*L^(5/2:ℝ) = L^(7/2:ℝ) := by
    simpa only [Real.rpow_one, show (1:ℝ)+5/2=7/2 by norm_num] using hcombine 1 (5/2)
  have hsmall : (l:ℝ)*e ≤ σ/8 := by
    have h := mul_le_mul hlL heb he0 (mul_nonneg hD.le hL0)
    rw [show D*L*(V*L^(5/2:ℝ)*I) = (D*V)*(L*L^(5/2:ℝ))*I by ring, h37] at h
    apply h.trans
    have hevent' : (D*V)*(L^(7/2:ℝ)*I) < σ/8 := by
      simpa only [← mul_assoc] using hevent
    linarith only [hevent']
  have hden : σ/8 ≤ σ/4-l*e := by linarith
  have hDden : 0 < σ/4-l*e := (by positivity : 0 < σ/8).trans_le hden
  have hlog3 : Real.sqrt L*L^(5/2:ℝ) = L^(3:ℝ) := by
    rw [Real.sqrt_eq_rpow,hcombine]
    norm_num
  have hbudget1 : Real.sqrt l*e ≤ Real.sqrt D*V*L^(7/2:ℝ)*I := by
    calc
      _ ≤ (Real.sqrt D*Real.sqrt L)*(V*L^(5/2:ℝ)*I) :=
        mul_le_mul hroot heb he0 (by positivity)
      _ = Real.sqrt D*V*(Real.sqrt L*L^(5/2:ℝ))*I := by ring
      _ ≤ _ := by rw [hlog3]; gcongr; norm_num
  have hbudget2 : (l:ℝ)*e*W ≤ D*V*W*L^(7/2:ℝ)*I := by
    calc
      _ ≤ (D*L)*(V*L^(5/2:ℝ)*I)*W := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hlL heb he0 (by positivity)) hW
      _ = _ := by rw [show D*L*(V*L^(5/2:ℝ)*I)*W =
        D*V*W*(L*L^(5/2:ℝ))*I by ring,h37]
  have hbudget3 : Real.sqrt l*(A*C*b^l/(1-b)) ≤ Real.sqrt D*U*L^(7/2:ℝ)*I := by
    have ht : A*C*b^l/(1-b) ≤ U*I := by
      rw [show A*C*b^l/(1-b) = U*b^l by dsimp [U]; ring]
      exact mul_le_mul_of_nonneg_left hbl hU
    calc
      _ ≤ (Real.sqrt D*Real.sqrt L)*(U*I) :=
        mul_le_mul hroot ht (by positivity) (by positivity)
      _ = Real.sqrt D*U*Real.sqrt L*I := by ring
      _ ≤ _ := by
        have hp : Real.sqrt L ≤ L^(7/2:ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact hpow _ _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hI
  refine ⟨hL,hl,hld,hdn,hx,he0,hsmall,by simpa only [Real.sqrt_eq_rpow L] using hroot,?_,?_⟩
  · exact div_nonneg (by positivity) hDden.le
  · calc
      _ ≤ (Real.sqrt D*V+D*V*W+Real.sqrt D*U)*(L^(7/2:ℝ)*I)/(σ/8) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hden
        nlinarith only [hbudget1,hbudget2,hbudget3]
      _ = (J-1)*L^(7/2:ℝ)*I := by dsimp [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self J zero_le_one) (by positivity)) hI

/-- A single transform error bounds the complete Stieltjes reconstruction
radius, including root displacement and the denominator perturbation. -/
theorem reconstruction_radius_of_transform (l : ℕ) (a f e tail m q W B : ℝ)
    (hl : 0 < l) (hf : 0 < f) (hf1 : f ≤ 1) (he : 0 ≤ e) (ht : 0 ≤ tail)
    (hm : 0 < m) (hq : 0 ≤ q) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    let w := Real.sqrt l*(f^l)⁻¹*e+tail
    let j := |a|/f^2
    let K := (2+j+W+j/f)/m+B*q/m^2
    0 ≤ reconstructionRadius l a f e tail m q W B ∧
    reconstructionRadius l a f e tail m q W B ≤ K*w ∧ 0 ≤ w := by
  intro w j K
  have ht1 : 1 ≤ Real.sqrt l := by
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    simpa using Real.sqrt_le_sqrt hl1
  have ht2 : 1 ≤ (f^l)⁻¹ := (one_le_inv₀ (pow_pos hf l)).2 (pow_le_one₀ hf.le hf1)
  have ht3 : 1 ≤ Real.sqrt l*(f^l)⁻¹ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2),ht1,ht2]
  have hew : e ≤ w := by
    have hh := mul_le_mul_of_nonneg_right ht3 he
    dsimp [w]
    linarith
  have hw := he.trans hew
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hcoef : 0 ≤ j+1+W+j/f := by positivity
  have EQ : reconstructionRadius l a f e tail m q W B =
      ((j+1+W+j/f)*e+w)/m+(B*q/m^2)*e := by
    unfold reconstructionRadius
    dsimp [j,w]
    ring
  rw [EQ]
  refine ⟨by positivity,?_,hw⟩
  have h1 := add_le_add_left (mul_le_mul_of_nonneg_left hew hcoef) w
  have h2 := mul_le_mul_of_nonneg_left hew (show 0 ≤ B*q/m^2 by positivity)
  calc
    _ ≤ ((j+1+W+j/f)*w+w)/m+(B*q/m^2)*w :=
      add_le_add (div_le_div_of_nonneg_right h1 hm.le) h2
    _ = _ := by unfold K; ring

theorem extrapolation_power_pos (b f : ℝ) (hb : 0 < b) (hbf : b < f) (hf : f < 1) :
    0 < Real.log (f/b)/Real.log (1/b) := by
  exact div_pos (Real.log_pos ((one_lt_div hb).2 hbf))
    (Real.log_pos ((one_lt_div hb).2 (hbf.trans hf)))

/-- At the manuscript's logarithmic horizons, the reconstructed
population transform eventually has the stated log-four rate. -/
theorem eventual_logarithmic_reconstruction (b ρ β C K A σ a f m q W B : ℝ)
    (hb : 0 < b) (hbf : b < f) (hf : f < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hm : 0 < m) (hq : 0 ≤ q) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      let γ := Real.log (f/b)/Real.log (1/b)
      let l := fitOrder b n
      let d := inversionDepth b ρ n
      let x := Real.log (2*(d:ℝ)/β)
      let η := 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(K/((n-d:ℕ):ℝ))*x
      let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
      let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
        Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
      let tail := A/f*(b/f)^l/(1-b/f)
      let w := Real.sqrt l*(f^l)⁻¹*tap+tail
      let E := reconstructionRadius l a f tap tail m q W B
      0 < l ∧ l ≤ d ∧ d < n ∧ 0 < x ∧ 0 ≤ e ∧ (l:ℝ)*e ≤ σ/8 ∧
      0 ≤ w ∧ w ≤ J*(Real.log n)^4*(n:ℝ)^(-γ/2) ∧
      0 ≤ E ∧ E ≤ J*(Real.log n)^4*(n:ℝ)^(-γ/2) := by
  have hb1 := hbf.trans hf
  have hf0 := hb.trans hbf
  have hratio : 0 < 1-b/f := sub_pos.mpr ((div_lt_one hf0).2 hbf)
  obtain ⟨D,F,hF,hD,hbounds⟩ := eventual_logarithmic_tap_bound b ρ β C K A σ
    hb hb1 hρ hρ1 hβ hβ1 hC hK hA hσ
  let T := A/f/(1-b/f)
  let H := D*f⁻¹*F+T
  let G := (2+|a|/f^2+W+(|a|/f^2)/f)/m+B*q/m^2
  let J := (1+G)*H+1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J,hJ,?_⟩
  filter_upwards [hbounds,eventually_gt_atTop (1:ℕ)] with n hn hn1
  dsimp only at hn ⊢
  obtain ⟨hlog,hl,hld,hd,hx,he,hs,hroot,ht0,ht⟩ := hn
  have hn1' : 1 < (n:ℝ) := by exact_mod_cast hn1
  let γ := Real.log (f/b)/Real.log (1/b)
  let l := fitOrder b n
  let d := inversionDepth b ρ n
  let x := Real.log (2*(d:ℝ)/β)
  let η := 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(K/((n-d:ℕ):ℝ))*x
  let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
  let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
    Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
  let tail := A/f*(b/f)^l/(1-b/f)
  let u := (Real.log n)^4*(n:ℝ)^(-γ/2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have htail : tail ≤ T*u := by
    have hp := (fit_order_bounds b n hb hb1 hn1).2
    have h := (logarithmic_horizon_extrapolation n b f l hn1'.le hb hbf hf hp.1 hp.2).1
    have hlo : 1 ≤ (Real.log n)^4 := one_le_pow₀ hlog
    calc
      tail = T*(b/f)^l := by dsimp [tail,T]; ring
      _ ≤ T*((n:ℝ)^(-γ/2)) := mul_le_mul_of_nonneg_left h hT
      _ ≤ T*u := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hlo) hT
  have hw : Real.sqrt l*(f^l)⁻¹*tap+tail ≤ H*u := by
    have hp := (fit_order_bounds b n hb hb1 hn1).2
    have h := fitted_transform_log_four_rate n b f D F tap l hn1' hb hbf hf hD.le ht0
      hp.1 hp.2 hroot ht
    calc
      _ ≤ (D*f⁻¹*F)*u+T*u := add_le_add (by simpa only [u,mul_assoc,γ] using h) htail
      _ = _ := by dsimp [H]; ring
  have htpos : 0 ≤ tail := by dsimp [tail]; positivity
  obtain ⟨hE0,hE,hw0⟩ :=
    reconstruction_radius_of_transform l a f tap tail m q W B hl hf0 hf.le ht0 htpos hm hq hW hB
  have hJ1 : H ≤ J := by dsimp [J]; nlinarith only [mul_nonneg hG hH]
  have hJ2 : G*H ≤ J := by dsimp [J]; nlinarith only [hH]
  refine ⟨hl,hld,hd,hx,he,hs,hw0,?_,hE0,?_⟩
  · exact hw.trans ((mul_le_mul_of_nonneg_right hJ1 hu).trans_eq (by dsimp [u]; ring))
  · have hh := mul_le_mul_of_nonneg_left hw hG
    rw [← mul_assoc] at hh
    exact hE.trans (hh.trans ((mul_le_mul_of_nonneg_right hJ2 hu).trans_eq (by dsimp [u]; ring)))

/-- Uniformity of the inverse-filter envelope over all finite populations
satisfying the manuscript's mass, memory and effective-budget bounds. -/
theorem uniform_population_inverse_envelope (a t c b μ f U m : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1)
    (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hU : 0 ≤ U) (hm : 0 < m) :
    ∃ ρ ∈ Ioo b 1, ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D : ℝ) (ψ : ℕ → ℝ),
      D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      ∀ j, |ψ j| ≤ ρ^j := by
  let A := 1+(c/t)*(U/μ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨ρ,hρ,hweighted⟩ := uniform_weighted_ar_budget A b m hA hb hb1 hm
  refine ⟨ρ,hρ,?_⟩
  intro ι s w r D ψ hD hmass hw hr hbudget h0 hrec
  let I := dealerImpact a t c D
  let φ := populationTap s w r D a I
  have hφ : ∀ j, |φ j| ≤ A*b^j :=
    finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb hμ hf hfμ hD hmass hw hr
  have hsum : Summable (fun j => |φ j|) :=
    ((summable_geometric_of_lt_one hb hb1).mul_left A).of_nonneg_of_le (fun _ => abs_nonneg _) hφ
  have hD0 : 0 < D := by linarith [hD.1]
  have hI : 0 ≤ I := mul_nonneg hD0.le
    (div_nonneg hc.le (ht.le.trans (dealer_den_band a t f D ha ht hf hD).1))
  have hslack : (∑' j, |φ j|) ≤ 1-m := by
    have hp := finite_population_ar_budget s w r a D I b hD0 ha (by linarith [hD.1])
      hI hb1 (by linarith [hD.1]) hw hr
    simp only [Real.norm_eq_abs] at hp
    exact hp.le.trans hbudget
  exact causal_inverse_geometric_envelope φ ψ ρ (hb.trans_lt hρ.1) h0 hrec
    (hweighted φ hsum hslack hφ)

/-- The finite-sample budget radius is linear in the reconstruction error
once the denominator guard holds. -/
theorem budget_radius_of_reconstruction (a f M H L V E : ℝ)
    (hf : 0 < f) (hM : 0 < M) (hV : 0 ≤ V)
    (hE : 0 ≤ E) (hsmall : E ≤ M/2) :
    let K := (|a| *V/f^2)*((H+M/2)/(M/2))+
      (1+|a|/f)*(1/(M/2)+H*(1+L*V)/(M/2)^2)
    (|a| *(V*E)/f^2)*((H+E)/(M/2))+
      (1+|a|/f)*(E/(M/2)+H*(E+L*(V*E))/(M/2)^2) ≤ K*E := by
  intro K
  have h := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hsmall H) (by positivity : 0 ≤ M/2))
    (show 0 ≤ |a| *(V*E)/f^2 by positivity)
  apply (add_le_add_left h _).trans_eq
  dsimp [K]
  ring

/-- The equilibrium flow-innovation loading has a uniform positive lower
bound and a uniform upper bound on the compact dealer branch. -/
theorem population_innovation_variance_band (a t c f D ξ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < f)
    (hD : D ∈ Icc f 1) (hξ : 0 < ξ) :
    let σ := (dealerImpact a t c D/D)^2*ξ
    (c/2)^2*ξ ≤ σ ∧ σ ≤ (c/t)^2*ξ := by
  intro σ
  have hD0 : 0 < D := by linarith [hD.1]
  have h := dealer_den_band a t f D ha ht hf hD
  have hd := ht.trans_le h.1
  change (c/2)^2*ξ ≤ (dealerImpact a t c D/D)^2*ξ ∧
    (dealerImpact a t c D/D)^2*ξ ≤ (c/t)^2*ξ
  rw [dealerImpact,mul_comm D,mul_div_cancel_right₀ _ hD0.ne']
  exact ⟨mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hc.le hd h.2) _) hξ.le,
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hc.le ht h.1) _) hξ.le⟩

private theorem reconstruction_radius_mono (l : ℕ) (a f u v tail m q W B : ℝ)
    (hf : 0 < f) (hm : 0 < m) (hq : 0 ≤ q) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (huv : u ≤ v) (ht : 0 ≤ tail) :
    0 ≤ reconstructionRadius l a f u tail m q W B ∧
      reconstructionRadius l a f u tail m q W B ≤ reconstructionRadius l a f v tail m q W B := by
  simp only [reconstructionRadius]
  exact ⟨by positivity, by gcongr⟩

set_option maxHeartbeats 1400000 in
/-- The price-only rate at the manuscript's logarithmic depths. The same fit
order, inversion depth, rate constant and starting record length work for
every finite population with the stated primitive and variance bounds. -/
theorem uniform_finite_population_price_rate
    (a t c θ b μ f δ ν M U m σLo σHi σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U)
    (hm : 0 < m) (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      σ ∈ Icc σLo σHi →
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ) 1),
        ν ≤ deriv (fun u => u-1+θ*dealerImpact a t c u*finiteStieltjes s w r u) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (observedReturnCovariance (innovationCovariance ψ σ) σF))
      let γ := Real.log (f/b)/Real.log (1/b)
      P.real {y | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl
        y a θ f (dealerImpact a t c) = some est ∧
        |est-priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
          J*(Real.log n)^4*(n:ℝ)^(-γ/2)} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 := hbf.trans hf1
  have hf0 := hb.trans hbf
  have hU0 := hM.le.trans hU
  obtain ⟨ρ,hρ,henvelope⟩ := uniform_population_inverse_envelope a t c b μ f U m
    ha ht hc hb.le hb1 hμ hf hfμ hU0 hm
  have hρ0 := hb.trans hρ.1
  let C := σHi/(1-ρ^2)
  let Kobs := σF+4*σHi/m^2
  let A := 1+(c/t)*(U/μ)
  let q := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2
  let K := θ*(c/t)
  let L := U/μ^2
  let H := U/μ
  let W := A/(f-b)+1+a/f^2
  let B := (c/t)*H
  let V := 2*K/ν
  let G := (|a| *V/f^2)*((H+M/2)/(M/2))+
    (1+|a|/f)*(1/(M/2)+H*(1+L*V)/(M/2)^2)
  let gap := min δ (θ*(c/2)*M/(1+θ*((c/t)*L+q*H)))
  let γ := Real.log (f/b)/Real.log (1/b)
  have hσH : 0 < σHi := hσLo.trans_le hσHi
  have hρ2 : ρ^2 < 1 := by nlinarith only [hρ.2, mul_pos hρ0 (sub_pos.mpr hρ.2)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKobs : 0 ≤ Kobs := by dsimp [Kobs]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hgap : 0 < gap := by dsimp [gap]; exact lt_min hδ (by positivity)
  obtain ⟨J,hJ,hbounds⟩ := eventual_logarithmic_reconstruction b ρ β C Kobs A σLo a f
    (c*t/2) q W B hb hbf hf1 hρ0 hρ.2 hβ hβ1 hC hKobs hA hσLo (by positivity) hq hW hB
  refine ⟨ρ,hρ,(G+1)*J,by positivity,?_⟩
  have hg : 0 < γ/2 := by dsimp [γ]; exact half_pos (extrapolation_power_pos b f hb hbf hf1)
  have hlim : Tendsto (fun n : ℕ => J*((Real.log n)^4*(n:ℝ)^(-γ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.rpow_ofNat,neg_div] using
      (eventually_log_power_mul_decay 4 (γ/2) hg).const_mul J
  have hroom := hlim.eventually (gt_mem_nhds (show 0 < min 1 (min (M/2) (gap/V)) from
    lt_min one_pos (lt_min (by positivity) (div_pos hgap hV))))
  filter_upwards [hbounds,hroom] with n hn hsmall
  obtain ⟨hl,hld,hd,hx,he,hσ8,_,hwb,_,hEb⟩ := hn
  refine ⟨hl,?_⟩
  intro ι s w r D R σ ψ hσb hD hR hleft hMW hUW hw hr hPre hPost hSlope h0 hrec hbudget
  dsimp only
  let l := fitOrder b n
  let d := inversionDepth b ρ n
  let x := Real.log (2*(d:ℝ)/β)
  let η := 4*(Kobs/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(Kobs/((n-d:ℕ):ℝ))*x
  let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
  let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*C*b^l/(1-b)))/(σLo/4-l*e)
  let tail := A/f*(b/f)^l/(1-b/f)
  let E := reconstructionRadius l a f tap tail (c*t/2) q W B
  let u := (Real.log n)^4*(n:ℝ)^(-γ/2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hJu : J*(Real.log n)^4*(n:ℝ)^(-γ/2) = J*u := by dsimp [u]; ring
  have hEb' : E ≤ J*u := hEb.trans_eq hJu
  have hwb' : Real.sqrt l*(f^l)⁻¹*tap+tail ≤ J*u := by
    exact hwb.trans_eq hJu
  have hσ : 0 < σ := hσLo.trans_le hσb.1
  let Ca := σ/(1-ρ^2)
  let Ka := σF+4*σ/m^2
  let ηa := 4*(Ka/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(Ka/((n-d:ℕ):ℝ))*x
  let tapa := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*Ca*b^l/(1-b)))/(σ/4-l*e)
  let Ea := reconstructionRadius l a f tapa tail (c*t/2) q W B
  have hCa : Ca ≤ C := div_le_div_of_nonneg_right hσb.2 (by linarith)
  have hCc : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hKa : Ka ≤ Kobs := by
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσb.2 (by norm_num))
      (sq_nonneg m)) σF
  have hηa : ηa ≤ η := by dsimp [ηa,η]; gcongr
  have hlage : (d:ℝ)^2*ηa+Ca*((2*(d:ℝ)+1)*ρ^d) ≤ e := by
    dsimp [e]
    gcongr
  have hden : 0 < σLo/4-l*e := by linarith only [hσ8,hσLo]
  have hden' : σLo/4-l*e ≤ σ/4-l*e := by linarith [hσb.1]
  have hta0 : 0 ≤ tapa := by
    unfold tapa
    exact div_nonneg (by positivity) (hden.le.trans hden')
  have hta : tapa ≤ tap := by
    unfold tapa tap
    apply div_le_div₀ (by positivity) _ hden hden'
    gcongr
  have htail : 0 ≤ tail := by
    have hh : 0 < 1-b/f := sub_pos.mpr ((div_lt_one hf0).2 hbf)
    dsimp [tail]
    positivity
  obtain ⟨hEa0,hEa⟩ := reconstruction_radius_mono l a f tapa tap tail (c*t/2) q W B
    hf0 (by positivity) hq hW hB hta0 hta htail
  have hEaJ := hEa.trans hEb'
  have hwa : Real.sqrt l*(f^l)⁻¹*tapa+tail ≤ J*u := by
    apply LE.le.trans _ hwb'
    gcongr
  have hroom1 : J*u ≤ 1 := (hsmall.trans_le (min_le_left _ _)).le
  have hroom2 : Ea ≤ M/2 := hEaJ.trans
    ((hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le)
  have hroom3 : V*Ea ≤ gap := by
    have hh : Ea ≤ gap/V := hEaJ.trans
      ((hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
    rw [mul_comm]
    exact (le_div_iff₀ hV).1 hh
  have hΔ : 2*(K*Ea)/ν = V*Ea := by dsimp [V]; ring
  have hΔgap : 2*(K*Ea)/ν ≤ gap := hΔ.le.trans hroom3
  have hFail := finite_population_gaussian_price_cut s w r n d l hl ψ
    a t c θ b μ f D R δ ν M U ρ m σ σF x e
    ha ht hc hθ hb.le hb1 hf hfμ hμ hD hR hδ hleft hν hM hMW hUW hw hr hPre hPost hSlope
    hρ0.le hρ.2 hm hσ hσF hx he hd hld (henvelope s w r D ψ hD hUW hw hr hbudget h0 hrec) h0 hrec hbudget
    (by linarith only [hσ8,hσb.1,hσLo]) hlage (hwa.trans hroom1) hroom2 hΔgap
  have hprob := (price_lag_failure_level d β (hl.trans_le hld) hβ hβ1).2
  rw [hprob] at hFail
  refine (measureReal_mono ?_).trans hFail
  intro y hy hfit
  obtain ⟨est,hest,herr⟩ := hfit
  apply hy
  refine ⟨est,hest,herr.trans ?_⟩
  change (|a| *(2*(K*Ea)/ν)/f^2)*((H+Ea)/(M/2))+
    (1+|a|/f)*(Ea/(M/2)+H*(Ea+L*(2*(K*Ea)/ν))/(M/2)^2) ≤ _
  rw [hΔ]
  refine (budget_radius_of_reconstruction a f M H L V Ea hf0 hM hV.le hEa0 hroom2).trans ?_
  calc
    G*Ea ≤ G*(J*u) := mul_le_mul_of_nonneg_left hEaJ hG
    _ ≤ ((G+1)*J)*u := by nlinarith only [mul_nonneg hJ.le hu]
    _ = _ := by dsimp [γ,u]; ring

open Complex.HadamardThreeLines in
/-- Two-constants estimate on a round annulus, proved on its exponential
cover. The interpolation coordinate is the logarithmic radial coordinate. -/
theorem annulus_two_constants (F : ℂ → ℂ) (r R a b : ℝ) (hr : 0 < r) (hrR : r < R)
    (hc : ContinuousOn F {w : ℂ | ‖w‖ ∈ Icc r R})
    (hd : DifferentiableOn ℂ F {w : ℂ | ‖w‖ ∈ Ioo r R})
    (ha : ∀ w : ℂ, ‖w‖ = r → ‖F w‖ ≤ a)
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ b)
    (w : ℂ) (hw : ‖w‖ ∈ Icc r R) :
    let h := (Real.log ‖w‖-Real.log r)/(Real.log R-Real.log r)
    ‖F w‖ ≤ a^(1-h)*b^h := by
  intro h
  have hl := Real.log_lt_log hr hrR
  have hR := hr.trans hrR
  let f := F ∘ Complex.exp
  have hmap : MapsTo Complex.exp (verticalClosedStrip (Real.log r) (Real.log R))
      {w : ℂ | ‖w‖ ∈ Icc r R} := by
    intro z hz
    change z.re ∈ Icc (Real.log r) (Real.log R) at hz
    change ‖Complex.exp z‖ ∈ Icc r R
    rw [Complex.norm_exp]
    exact ⟨by simpa only [Real.exp_log hr] using Real.exp_le_exp.mpr hz.1,
      by simpa only [Real.exp_log hR] using Real.exp_le_exp.mpr hz.2⟩
  have hmap' : MapsTo Complex.exp (verticalStrip (Real.log r) (Real.log R))
      {w : ℂ | ‖w‖ ∈ Ioo r R} := by
    intro z hz
    change z.re ∈ Ioo (Real.log r) (Real.log R) at hz
    change ‖Complex.exp z‖ ∈ Ioo r R
    rw [Complex.norm_exp]
    exact ⟨by simpa only [Real.exp_log hr] using Real.exp_lt_exp.mpr hz.1,
      by simpa only [Real.exp_log hR] using Real.exp_lt_exp.mpr hz.2⟩
  have hclosure : closure (verticalStrip (Real.log r) (Real.log R)) ⊆
      verticalClosedStrip (Real.log r) (Real.log R) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hdiff : DiffContOnCl ℂ f (verticalStrip (Real.log r) (Real.log R)) :=
    ⟨hd.comp Complex.differentiable_exp.differentiableOn hmap',
      (hc.comp Complex.continuous_exp.continuousOn hmap).mono hclosure⟩
  have hcompact : IsCompact {w : ℂ | ‖w‖ ∈ Icc r R} := by
    have hset : {w : ℂ | ‖w‖ ∈ Icc r R} =
        Metric.closedBall (0:ℂ) R ∩ {w : ℂ | r ≤ ‖w‖} := by
      ext u
      simp only [mem_ofPred_eq,mem_Icc,mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
      exact and_comm
    rw [hset]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hbounded := (hcompact.image_of_continuousOn (continuous_norm.comp_continuousOn hc)).bddAbove
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip (Real.log r) (Real.log R)) :=
    hbounded.mono (by rintro _ ⟨z,hz,rfl⟩; exact ⟨Complex.exp z,hmap hz,rfl⟩)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0,norm_zero] at hw
    exact hr.not_ge hw.1
  have hx : Complex.log w ∈ verticalClosedStrip (Real.log r) (Real.log R) := by
    change (Complex.log w).re ∈ Icc _ _
    rw [Complex.log_re]
    exact ⟨Real.log_le_log hr hw.1, Real.log_le_log (hr.trans_le hw.1) hw.2⟩
  have ha' : ∀ z ∈ Complex.re ⁻¹' ({Real.log r} : Set ℝ), ‖f z‖ ≤ a := by
    intro z hz
    change z.re = Real.log r at hz
    apply ha
    rw [Complex.norm_exp,hz,Real.exp_log hr]
  have hb' : ∀ z ∈ Complex.re ⁻¹' ({Real.log R} : Set ℝ), ‖f z‖ ≤ b := by
    intro z hz
    change z.re = Real.log R at hz
    apply hb
    rw [Complex.norm_exp,hz,Real.exp_log hR]
  have ht := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hl hx hdiff hB ha' hb'
  simpa only [f,Function.comp_apply,Complex.exp_log hw0,Complex.log_re,h] using ht

/-- The two-constants estimate forces the approximation error to exceed
the power of the outer boundary bound used in the lower modulus. -/
theorem approximation_error_of_two_constants (ε H h : ℝ) (hε : 0 < ε)
    (hH : 0 < H) (hh : h < 1) (hval : 1 ≤ ε^(1-h)*H^h) :
    H^(-h/(1-h)) ≤ ε := by
  have hpos := sub_pos.mpr hh
  have hb : H^(-h) ≤ ε^(1-h) := by
    rw [Real.rpow_neg hH.le, ← one_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hH h)).2 hval
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hb (one_div_pos.mpr hpos).le
  rw [← Real.rpow_mul hH.le, ← Real.rpow_mul hε.le] at hpow
  convert hpow using 1
  · congr 1
    ring
  · rw [show (1-h)*(1/(1-h)) = 1 by field_simp [hpos.ne'], Real.rpow_one]

/-- The signed certificate controls the whole squared moment sequence:
the compact grid handles the initial segment and the memory bound handles
the remaining tail. -/
theorem interval_signed_certificate_full_moments (N : ℕ) (b z B ε L L' : ℝ)
    (hb : 0 ≤ b) (hb1 : b < 1) (hB : 0 < B) (he : 0 < ε) (hLL : L' < L)
    (hLower : ∀ p : EuclideanSpace ℝ (Fin N), ‖p‖ ≤ L' →
      ∃ r ∈ Icc (0:ℝ) b, L ≤ |B/(z-r)-(B/ε)*(∑ j : Fin N, p j*r^j.val)|) :
    ∃ (s : Finset (Icc (0:ℝ) b)) (ω : s → ℝ),
      let q := fun j : ℕ => ∑ i : s, ω i*i.val.val^j
      (∑ i, |ω i|) ≤ B ∧ Summable (fun j => (q j)^2) ∧
      (∑' j, (q j)^2) ≤ ε^2+B^2*b^(2*N)/(1-b^2) ∧
      L' ≤ finiteStieltjes Finset.univ ω (fun i : s => i.val.val) z := by
  obtain ⟨s,ω,hB',hfirst,hTarget⟩ :=
    interval_stieltjes_signed_certificate N b z B ε L L' hB he hLL hLower
  refine ⟨s,ω,hB',?_⟩
  let q := fun j : ℕ => ∑ i : s, ω i*i.val.val^j
  have hband (i : s) : i.val.val ∈ Icc (0:ℝ) b := i.val.property
  obtain ⟨hs,htail⟩ := finite_signed_moment_tail (fun i : s => i.val.val) ω N B b hb hb1 hband hB'
  have hsum : Summable (fun j => (q j)^2) := (summable_nat_add_iff N).1 (by
    simpa only [Nat.add_comm] using hs)
  have hfront : (∑ j ∈ Finset.range N, (q j)^2) ≤ ε^2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (q j)^2)]
    have h := pow_le_pow_left₀ (norm_nonneg _) hfirst 2
    rw [EuclideanSpace.real_norm_sq_eq] at h
    exact h
  exact ⟨hsum, (hsum.sum_add_tsum_nat_add N).symm.le.trans (add_le_add hfront (by simpa only [Nat.add_comm] using htail)), hTarget⟩

/-- Truncating a square-summable Taylor series retains its norm bound
and costs at most a uniform geometric term on the memory interval. -/
theorem hardy_series_polynomial_truncation (c : ℕ → ℂ) (A b : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hb1 : b < 1)
    (hc : Summable (fun j => ‖c j‖^2)) (hB : (∑' j, ‖c j‖^2) ≤ A^2)
    (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ b) :
    (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ A^2 ∧
      Summable (fun j => c j*z^j) ∧
      ‖(∑' j, c j*z^j)-(∑ j ∈ Finset.range N, c j*z^j)‖ ≤ A*b^N/(1-b) := by
  have hcoef (j : ℕ) : ‖c j‖ ≤ A := by
    have h := (hc.le_tsum j (fun k _ => sq_nonneg (‖c k‖))).trans hB
    exact nonneg_le_nonneg_of_sq_le_sq hA (by simpa [pow_two] using h)
  have hdom (j : ℕ) : ‖c j*z^j‖ ≤ A*b^j := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul (hcoef j) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) hA
  have hs := ((summable_geometric_of_lt_one hb hb1).mul_left A).of_norm_bounded hdom
  refine ⟨(hc.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans hB,hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have hsdom := (summable_geometric_of_lt_one hb hb1).mul_left (A*b^N)
  have hbnd (j : ℕ) : ‖c (j+N)*z^(j+N)‖ ≤ (A*b^N)*b^j := by
    refine (hdom (j+N)).trans_eq ?_
    rw [pow_add]
    ring
  have htail := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbnd hsdom
  refine (norm_tsum_le_tsum_norm htail).trans ((htail.tsum_le_tsum hbnd hsdom).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hb hb1,div_eq_mul_inv]

/-- A holomorphic function on a neighborhood of the closed unit disk
admits a polynomial truncation whose squared coefficient norm is bounded
by the squared supremum on the unit circle. -/
theorem hardy_polynomial_of_holomorphic_disk (F : ℂ → ℂ) (R : ℝ≥0) (A b : ℝ)
    (hR : 1 < R) (hF : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hb1 : b < 1)
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ ≤ A) (N : ℕ) :
    ∃ c : ℕ → ℂ, (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ A^2 ∧
      ∀ z : ℂ, ‖z‖ ≤ b → ‖F z-(∑ j ∈ Finset.range N, c j*z^j)‖ ≤ A*b^N/(1-b) := by
  obtain ⟨p,hp⟩ : ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall F p 0 R :=
    ⟨_, hF.hasFPowerSeriesOnBall (zero_lt_one.trans hR)⟩
  let c := fun j : ℕ => p j (fun _ => 1)
  have hnorm (j : ℕ) : ‖c j‖ ≤ ‖p j‖ := by
    simpa only [c,norm_one,Finset.prod_const_one,mul_one] using (p j).le_opNorm (fun _ => 1)
  have hpn := p.summable_norm_mul_pow (lt_of_lt_of_le
    (show ((1:ℝ≥0):ENNReal) < R by exact_mod_cast hR) hp.r_le)
  have hc : Summable (fun j => ‖c j‖) :=
    (by simpa only [NNReal.coe_one,one_pow,mul_one] using hpn :
      Summable (fun j => ‖p j‖)).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have ht (z : ℂ) (h : ‖z‖ ≤ 1) : HasSum (fun j => c j*z^j) (F z) := by
    have hz : z ∈ Metric.eball (0:ℂ) R := by
      rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
      exact h.trans_lt (by exact_mod_cast hR)
    have hs := hp.hasSum hz
    rw [zero_add] at hs
    convert hs using 1
    ext j
    change c j*z^j = p j (fun _ => z)
    have hsmul := (p j).map_smul_univ (fun _ => z) (fun _ => (1:ℂ))
    simp [c,smul_eq_mul,mul_comm] at hsmul ⊢
  let : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let t := fun j : ℕ => c j • (fourier (T := (1:ℝ)) (j:ℤ))
  have htSum : Summable t := .of_norm (by simpa [t,norm_smul,fourier_norm] using hc)
  let g := ∑' j, t j
  let U := ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (1:ℝ) _) ℂ
  let u := U g
  have hfour (x : AddCircle (1:ℝ)) (j : ℕ) : fourier (j:ℤ) x = (fourier 1 x)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]
  have hg (x : AddCircle (1:ℝ)) : g x = F (fourier 1 x) := by
    have hn : ‖fourier (T := (1:ℝ)) 1 x‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    change ContinuousMap.evalCLM ℂ x (∑' j, t j) = _
    rw [← (htSum.hasSum.mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq]
    simpa only [t,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul,hfour] using
      (ht (fourier 1 x) hn.le).tsum_eq
  have hu : ‖u‖ ≤ A := by
    have h := Lp.norm_le_of_ae_bound (f := u) hA (by
      filter_upwards [ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle 1 _) g (p := 2) (𝕜 := ℂ)]
        with x hx
      rw [show u x = g x from hx, hg]
      apply hboundary
      rw [fourier_apply,Circle.norm_coe])
    simpa [measureUnivNNReal, measure_univ] using h
  let v := fun j : ℕ => fourierLp (T := (1:ℝ)) 2 (j:ℤ)
  have hv : Orthonormal ℂ v := orthonormal_fourier.comp (fun j : ℕ => (j:ℤ)) Nat.cast_injective
  have hcoef (j : ℕ) : ⟪v j,u⟫_ℂ = c j := by
    let L := (innerSL ℂ (v j)).comp U
    change L (∑' k, t k) = c j
    rw [← (htSum.hasSum.mapL L).tsum_eq]
    have hsum (i : ℕ) : L (t i) = if i=j then c j else 0 := by
      change ⟪v j, U (c i • fourier (i:ℤ))⟫_ℂ = _
      rw [map_smul]
      change ⟪v j, c i • v i⟫_ℂ = _
      rw [inner_smul_right, (orthonormal_iff_ite.mp hv) j i]
      by_cases hi : i=j
      · simp [hi]
      · simp [hi,Ne.symm hi]
    simp_rw [hsum]
    simp
  have hsq : Summable (fun j => ‖c j‖^2) := by
    simpa only [hcoef] using hv.inner_products_summable u
  have hsum : (∑' j, ‖c j‖^2) ≤ A^2 := by
    have hn := hv.tsum_inner_products_le u
    simp only [hcoef] at hn
    exact hn.trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  refine ⟨c,(hsq.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans hsum,?_⟩
  intro z hz
  rw [← (ht z (hz.trans hb1.le)).tsum_eq]
  exact (hardy_series_polynomial_truncation c A b hA hb hb1 hsq hsum N z hz).2.2

/-- The contour degree chosen by logarithmic rounding satisfies the two
power bounds needed to balance noise and approximation bias. -/
theorem rounded_annulus_degree (R η : ℝ) (hR : 0 < R) (hR1 : R < 1)
    (hη : 0 < η) (hη1 : η < 1) :
    let n := ⌈Real.log η/Real.log R⌉₊
    0 < n ∧ R*η ≤ R^n ∧ R^n ≤ η := by
  intro n
  have hL := Real.log_neg hR hR1
  have hpos : 0 < Real.log η/Real.log R := div_pos_of_neg_of_neg (Real.log_neg hη hη1) hL
  have h₁ : Real.log η/Real.log R ≤ (n:ℝ) := Nat.le_ceil _
  have h₂ : (n:ℝ) ≤ Real.log η/Real.log R+1 := (Nat.ceil_lt_add_one hpos.le).le
  have heta : Real.log R*(Real.log η/Real.log R) = Real.log η := by
    rw [mul_comm, div_mul_cancel₀ _ hL.ne]
  have hupper := mul_le_mul_of_nonpos_left h₁ hL.le
  have hlower := mul_le_mul_of_nonpos_left h₂ hL.le
  rw [heta] at hupper
  rw [mul_add,heta,mul_one] at hlower
  refine ⟨by dsimp [n]; exact Nat.ceil_pos.2 hpos,?_,?_⟩
  · calc
      R*η = Real.exp (Real.log R+Real.log η) := by rw [Real.exp_add,Real.exp_log hR,Real.exp_log hη]
      _ ≤ R^n := by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos hR]
        exact Real.exp_le_exp.mpr (by linarith only [hlower])
  · calc
      R^n = Real.exp (Real.log R*(n:ℝ)) := by rw [← Real.rpow_natCast,Real.rpow_def_of_pos hR]
      _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr hupper
      _ = η := Real.exp_log hη

/-- Combine the annular two-constants residual inequality with the
manuscript's scalar lower-modulus optimization. -/
theorem approximation_modulus_tradeoff (ε H h η B : ℝ)
    (hε : 0 < ε) (hH : 1 ≤ H) (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hη : 0 < η) (hηB : η ≤ B) (hval : 1 ≤ ε^(1-h)*H^h) :
    let q := h/(1-h)
    min (1/2) ((2:ℝ)^(-q))*(η^h*B^(1-h)) ≤ η*(H-1)+B*ε := by
  intro q
  have hq : 0 ≤ q := div_nonneg hh0 (sub_nonneg.mpr hh1.le)
  have hbal : q*(1-h) = h := div_mul_cancel₀ _ (sub_pos.mpr hh1).ne'
  have hh := Paper1RawPrice.modulus_tradeoff η B H h q hη hηB hH hh0 hh1.le hq hbal
  have he := approximation_error_of_two_constants ε H h hε (zero_lt_one.trans_le hH) hh1 hval
  rw [neg_div] at he
  exact hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he (hη.le.trans hηB)) _)

/-- The analytic Cauchy quotient yields a finite polynomial approximant
with the same Hardy norm bound and an explicit Taylor truncation term. -/
theorem hardy_polynomial_of_cauchy_quotient (U : ℂ → ℂ) (z : ℂ) (R S : ℝ≥0)
    (b u p B d₀ d₁ : ℝ) (hR : 1 < R) (hRS : R < S)
    (hb : 0 ≤ b) (hb1 : b < 1) (hz : ‖z‖ < 1) (hu : 0 < u) (hB : 0 ≤ B)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hU : DifferentiableOn ℂ U (Metric.ball 0 S)) (hUz : u ≤ ‖U z‖)
    (hslit : ∀ w : ℂ, ‖w‖ ≤ b → w.im = 0 → 0 ≤ w.re → d₀ ≤ ‖z-w‖ ∧ ‖U w‖ ≤ p)
    (hboundary : ∀ w : ℂ, ‖w‖ = 1 → d₁ ≤ ‖z-w‖ ∧ ‖U w‖ ≤ B) (N : ℕ) :
    let A := (1+B/u)/d₁
    ∃ c : ℕ → ℂ, (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ A^2 ∧
      ∀ r ∈ Icc (0:ℝ) b,
        ‖(z-(r:ℂ))⁻¹-(∑ j ∈ Finset.range N, c j*(r:ℂ)^j)‖ ≤
          p/(u*d₀)+A*b^N/(1-b) := by
  intro A
  let D := Metric.ball (0:ℂ) S
  have hR' : (1:ℝ) < (R:ℝ) := by exact_mod_cast hR
  have hRS' : (R:ℝ) < (S:ℝ) := by exact_mod_cast hRS
  have hsmall (w : ℂ) (h : ‖w‖ ≤ 1) : w ∈ D := by
    change w ∈ Metric.ball (0:ℂ) S
    rw [Metric.mem_ball,dist_zero_right]
    exact h.trans_lt (hR'.trans hRS')
  have hnz : U z ≠ 0 := by
    intro hz0
    rw [hz0,norm_zero] at hUz
    exact (not_le_of_gt hu) hUz
  obtain ⟨F,hF,hquot⟩ := Paper1Revision25.conformal_quotient_extension D Metric.isOpen_ball U hU
    z (hsmall z hz.le) hnz
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := hF.mono (fun w hw => by
    change w ∈ Metric.closedBall (0:ℂ) R at hw
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    change w ∈ Metric.ball (0:ℂ) S
    rw [Metric.mem_ball,dist_zero_right]
    exact hw.trans_lt hRS')
  let slit := {w : ℂ | ‖w‖ ≤ b ∧ w.im = 0 ∧ 0 ≤ w.re}
  let boundary := {w : ℂ | ‖w‖ = 1}
  have hh := cauchy_quotient_slit_and_boundary U z slit boundary u p B d₀ d₁ hu hd₀ hd₁ hUz
    (fun w hw => hslit w hw.1 hw.2.1 hw.2.2) (fun w hw => hboundary w hw)
  have hFB (w : ℂ) (hw : ‖w‖ = 1) : ‖F w‖ ≤ A := by
    have hn : w ≠ z := by intro he; rw [he] at hw; linarith only [hw,hz]
    rw [hquot w (hsmall w hw.le) hn]
    exact hh.2 w hw
  obtain ⟨c,hc,herr⟩ := hardy_polynomial_of_holomorphic_disk F R A b hR hdiff
    (by dsimp [A]; positivity) hb hb1 hFB N
  refine ⟨c,hc,?_⟩
  intro r hr
  have hnr : ‖(r:ℂ)‖ ≤ b := by
    rw [Complex.norm_real,Real.norm_of_nonneg hr.1]
    exact hr.2
  have hms : (r:ℂ) ∈ slit := ⟨hnr,Complex.ofReal_im _,by simpa using hr.1⟩
  have hrnz : (r:ℂ) ≠ z := by
    intro he
    have h := (hslit r hms.1 hms.2.1 hms.2.2).1
    rw [he,sub_self,norm_zero] at h
    exact (not_le_of_gt hd₀) h
  have hsl := hh.1 (r:ℂ) hms
  rw [← hquot _ (hsmall _ (hnr.trans hb1.le)) hrnz] at hsl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F r) _).trans (add_le_add hsl (herr r hnr))

/-- Moving the search floor away from the memory support only improves
the extrapolation exponent. This recovers the rate stated at `b + μ`. -/
theorem search_floor_exponent_mono (b f₀ f₁ : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hf₀ : 0 < f₀) (hf : f₀ ≤ f₁) :
    Real.log (f₀/b)/Real.log (1/b) ≤ Real.log (f₁/b)/Real.log (1/b) :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hf₀ hb) (div_le_div_of_nonneg_right hf hb.le))
    (Real.log_nonneg ((one_le_div hb).2 hb1.le))

/-- A full cut has a known budget, so no covariance or branch guard is
needed. -/
theorem full_cut_budget (n d l : ℕ) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin n))
    (a f : ℝ) (impact : ℝ → ℝ) :
    priceCutFromReturns n d l hl y a 0 f impact = some a := by
  simp [priceCutFromReturns]

/-- The finite coefficient norm controls evaluations on every smaller
circle with the same factor as the full Hardy series. -/
theorem finite_polynomial_disk_bound {N : ℕ} (p : EuclideanSpace ℝ (Fin N))
    (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hz : ‖z‖ ≤ r) :
    ‖∑ j : Fin N, (p j:ℂ)*z^j.val‖ ≤ ‖p‖ / Real.sqrt (1-r^2) := by
  have hr2 : r^2 < 1 := by
    nlinarith only [hr1,mul_pos (sub_pos.mpr hr1) (show 0 < 1+r by linarith)]
  have hi := summable_geometric_of_lt_one (sq_nonneg r) hr2
  have hf (j : Fin N) : ‖(p j:ℂ)*z^j.val‖ ≤ |p j| *r^j.val := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (abs_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hf j).trans ?_)
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two, ← pow_two]
  have ht : (∑ j : Fin N, (r^j.val)^2) ≤ 1/(1-r^2) := by
    calc
      _ = ∑ j ∈ Finset.range N, (r^2)^j := by
        simp_rw [← pow_mul, mul_comm _ 2, pow_mul r 2]
        exact Fin.sum_univ_eq_sum_range (fun j => (r^2)^j) N
      _ ≤ ∑' j : ℕ, (r^2)^j := hi.sum_le_tsum _ (fun _ _ => by positivity)
      _ = _ := by rw [tsum_geometric_of_lt_one (sq_nonneg r) hr2,one_div]
  calc
    _ ≤ (∑ j : Fin N, |p j|^2)*(∑ j : Fin N, (r^j.val)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ‖p‖^2*(1/(1-r^2)) := by
      simp_rw [sq_abs]
      rw [EuclideanSpace.real_norm_sq_eq]
      exact mul_le_mul_of_nonneg_left ht (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [div_pow,Real.sq_sqrt (sub_nonneg.mpr hr2.le)]
      ring

/-- A normalized residual pulled back from the slit domain to a round
annulus obeys the lower modulus bound. This uses the two analytic
boundary estimates on the pullback. -/
theorem annular_residual_modulus (F : ℂ → ℂ) (w : ℂ) (r R ε H η B : ℝ)
    (hr : 0 < r) (hrR : r < R) (hw : ‖w‖ ∈ Ioo r R)
    (hc : ContinuousOn F {z : ℂ | ‖z‖ ∈ Icc r R})
    (hd : DifferentiableOn ℂ F {z : ℂ | ‖z‖ ∈ Ioo r R})
    (hinner : ∀ z : ℂ, ‖z‖ = r → ‖F z‖ ≤ ε)
    (houter : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ H)
    (hε : 0 < ε) (hH : 1 ≤ H) (hη : 0 < η) (hηB : η ≤ B) (hFw : F w = 1) :
    let h := (Real.log ‖w‖-Real.log r)/(Real.log R-Real.log r)
    let q := h/(1-h)
    min (1/2) ((2:ℝ)^(-q))*(η^h*B^(1-h)) ≤ η*(H-1)+B*ε := by
  intro h
  dsimp only
  have hL := Real.log_lt_log hr hrR
  have hwL := Real.log_lt_log hr hw.1
  have hwR := Real.log_lt_log (hr.trans hw.1) hw.2
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hwL.le) (sub_nonneg.mpr hL.le)
  have hh1 : h < 1 := (div_lt_one (sub_pos.mpr hL)).2 (sub_lt_sub_right hwR _)
  have hval := annulus_two_constants F r R ε H hr hrR hc hd hinner houter w (Ioo_subset_Icc_self hw)
  rw [hFw,norm_one] at hval
  exact approximation_modulus_tradeoff ε H h η B hε hH hh0 hh1 hη hηB hval


/-- Turn the degree-indexed annulus approximation bounds into the
harmonic-measure rate with the explicit squared logarithmic loss. -/
theorem annulus_approximation_upper_rate (R B δ h C : ℝ)
    (hR : 0 < R) (hR1 : R < 1) (hδ : 0 < δ) (hδB : δ < B)
    (hh : h ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (error : ℕ → ℝ)
    (herror : ∀ n : ℕ, 0 < n →
      error n ≤ C*(δ/(R^(1-h))^n+B*(R/(R^(1-h)))^n*(n:ℝ)^2)) :
    let n := ⌈Real.log (δ/B)/Real.log R⌉₊
    error n ≤ C*(R^(h-1)+(Real.log (B/δ)/(-Real.log R)+1)^2)*
      (B^(1-h)*δ^h) := by
  intro n
  have hB : 0 < B := hδ.trans hδB
  have hratio := div_pos hδ hB
  have hratio1 := (div_lt_one hB).2 hδB
  obtain ⟨hn,hlo,hhi⟩ := rounded_annulus_degree R (δ/B) hR hR1 hratio hratio1
  have hpos : 0 < Real.log (δ/B)/Real.log R :=
    div_pos_of_neg_of_neg (Real.log_neg hratio hratio1) (Real.log_neg hR hR1)
  have hn' : (n:ℝ) ≤ Real.log (B/δ)/(-Real.log R)+1 := by
    have he : Real.log (δ/B)/Real.log R = Real.log (B/δ)/(-Real.log R) := by
      rw [Real.log_div hδ.ne' hB.ne',Real.log_div hB.ne' hδ.ne',div_neg,← neg_div]
      congr 1
      ring
    rw [← he]
    exact (Nat.ceil_lt_add_one hpos.le).le
  have hn2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 2
  have hbalance := annulus_hardy_power_balance R B δ h n hR hB hδ hh hlo hhi
  refine (herror n hn).trans (mul_le_mul_of_nonneg_left hbalance hC |>.trans ?_)
  calc
    _ ≤ C*((R^(h-1)+(Real.log (B/δ)/(-Real.log R)+1)^2)*(B^(1-h)*δ^h)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add_right hn2 _) (by positivity)) hC
    _ = _ := by ring

end Paper1Revision34
