import PublicationRevision40d
import PublicationRevision41k
import PublicationRevision86b

/-!
# Paper 1, Revision 86c: remaining clauses of Theorems 6.2, 7.1 and 7.5 for finitely many groups

* `main_6_2_ii`: Theorem 6.2(ii) with the printed record length `C ε⁻² β⁻¹ Δ^{-(4K-2)} log(1/(εΔ))`.
* `main_7_1_iii_budget`: the budget from reset records with one constant for the number of records and one for the depth.
* `main_7_5_ii_taps`: the effect of a restriction from tap records, `N` of order `κ² σ² ε⁻² log(1/ε) log(1/β)`.
* `main_7_5_iv_budget`: the effective budget of the pilot equilibrium at the rate of Theorem 6.2(i).
* `main_7_5_iv_identity`: the printed correction for the removed groups' effective moments.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision86

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision33 Paper1Revision34 Paper1Revision40 Paper1Revision41
  Paper1Revision82 Paper1Revision84 Paper1Revision85 CurrentMM

/-- The equilibrium taps are those of a fixed-impact loop with persistence `a/D`, impact `k/D` and effective weights. -/
theorem populationTap_eq_passiveAR {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D a k : ℝ) :
    populationTap s w r D a k = passiveAR s (effectiveMass w r D a) r (a/D) (k/D) := by
  funext j; rfl

/-- With `a = 0` the fitted budget is the sum of the fitted autoregressive coefficients. -/
theorem budgetFit_zero (n L : ℕ) (hL : 0 < L) (y : EuclideanSpace ℝ (Fin n)) :
    passiveBudgetFit n L hL 0 y = ∑ j, Paper1Revision40b.olsFit n L y j := by
  unfold passiveBudgetFit passiveThetaFit Paper1Revision40b.olsFit
  rw [zero_smul, sub_zero, zero_add]

/-- Persistence is a group without memory: the taps of `(a, κ, w, r)` are those of unit impact, no persistence, weights `κ w_i`
and one more group with weight `a` and memory `0`. -/
theorem passiveAR_as_kernel {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) :
    passiveAR s w r a κ = passiveAR (Finset.insertNone s) (fun o => o.elim a fun i => κ*w i) (fun o => o.elim 0 r) 0 1 := by
  funext j
  simp only [passiveAR, kernelTap, Finset.sum_insertNone, Option.elim, ite_self, zero_add, one_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => mul_assoc κ (w i) (r i^j)]
  congr 1
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Theorem 7.5(iv), first claim.** The record of a stationary equilibrium (the pilot's, with root `D'` and the retained
groups) estimates its effective budget by the sum of its fitted autoregressive coefficients at the rate of Theorem 6.2(i):
one constant `C`, free of the composition, the root, the news variance and the confidence level. Nothing about the
equilibrium enters the estimator. -/
theorem main_7_5_iv_budget (a t c b μ f U m : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hf1 : f < 1)
    (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hU : 0 ≤ U) (hm : 0 < m) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, 0 < L ∧ ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T : ℕ, C*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (D : ℝ) (q : ℝ≥0) (ξ H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) (o : ℤ),
      D ∈ Icc f 1 → 0 < q → (∑ i ∈ s, w i) ≤ U → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      D-1+dealerImpact a t c D*finiteStieltjes s w r D = 0 →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      P.real {ω | ε < |∑ j, Paper1Revision40b.olsFit (T+L) L (errorRecord x (T+L) o ω) j-
        (a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1)|} ≤ 2*β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨C, hC, h⟩ := budget_rate_law.{u} 1 m b (1+c/t*(U/μ)) one_pos hm hb hb1 (by positivity)
  refine ⟨C, hC, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL, h⟩ := h ε hε hε1
  refine ⟨L, hL, fun β hβ hβ1 T hT Ω _ P _ ι s w r D q ξ H x u o hD hq hUw hw hr hroot hbud hp hξ => ?_⟩
  have hD0 : 0 < D := by linarith [hD.1]
  have hden := (dealer_den_band a t f D ha ht hf hD).1
  set k := dealerImpact a t c D/D with hk
  have hID : k = c/dealerDen a t D := by rw [hk]; unfold dealerImpact; field_simp
  have hk0 : 0 < k := by rw [hID]; exact div_pos hc (ht.trans_le hden)
  have hk1 : k ≤ c/t := by rw [hID]; exact div_le_div_of_nonneg_left hc.le ht hden
  have hem : ∀ i ∈ s, 0 ≤ effectiveMass w r D a i ∧ effectiveMass w r D a i ≤ w i/μ := by
    intro i hi
    have hDr : μ ≤ D-r i := by linarith [(hr i hi).2, hD.1]
    have hDa : 0 ≤ D-a := by linarith [hD.1]
    have hDa1 : D-a ≤ 1 := by linarith [hD.2]
    unfold effectiveMass
    constructor
    · exact div_nonneg (mul_nonneg (hw i hi) hDa) (by linarith)
    · rw [div_le_div_iff₀ (by linarith) hμ]
      nlinarith [hw i hi, mul_le_mul_of_nonneg_left hDa1 (hw i hi)]
  have hsum : (∑ i ∈ s, effectiveMass w r D a i) ≤ U/μ := by
    calc (∑ i ∈ s, effectiveMass w r D a i) ≤ ∑ i ∈ s, w i/μ := Finset.sum_le_sum fun i hi => (hem i hi).2
      _ = (∑ i ∈ s, w i)/μ := by rw [Finset.sum_div]
      _ ≤ U/μ := div_le_div_of_nonneg_right hUw hμ.le
  have hsum0 : 0 ≤ ∑ i ∈ s, effectiveMass w r D a i := Finset.sum_nonneg fun i hi => (hem i hi).1
  have haD : 0 ≤ a/D := div_nonneg ha hD0.le
  have haD1 : a/D ≤ 1 := (div_le_one hD0).mpr (by linarith [hD.1])
  have hqr : (0:ℝ) < q := hq
  have hlaw := (errorRecord_law (Y := ℝ) ha ht hc hb hb1 hμ hf hfμ hU hm hD hUw hw hr hroot hbud hp hq hξ (T+L) o).1
  have hrec := causalInverse_step (populationTap s w r D a (dealerImpact a t c D))
  rw [populationTap_eq_passiveAR, passiveAR_as_kernel] at hlaw hrec
  have hB : 0+1*∑ i ∈ Finset.insertNone s, (fun o : Option ι => o.elim (a/D) fun i => k*effectiveMass w r D a i) i/
      (1-(fun o : Option ι => o.elim 0 r) i) = a/D+k*finiteStieltjes s (effectiveMass w r D a) r 1 := by
    simp only [Finset.sum_insertNone, Option.elim, sub_zero, div_one, zero_add, one_mul, finiteStieltjes]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => mul_div_assoc k (effectiveMass w r D a i) (1-r i)]
  have key := h β hβ hβ1 T hT (Finset.insertNone s) (fun o => o.elim (a/D) fun i => k*effectiveMass w r D a i)
    (fun o => o.elim 0 r) 0 1 (k^2*q) _ one_pos le_rfl le_rfl (by positivity)
    (by intro i hi
        cases i with
        | none => exact haD
        | some i => exact mul_nonneg hk0.le (hem i (Finset.some_mem_insertNone.mp hi)).1)
    (by intro i hi
        cases i with
        | none => exact ⟨le_rfl, hb⟩
        | some i => exact hr i (Finset.some_mem_insertNone.mp hi))
    (by simp only [Finset.sum_insertNone, Option.elim]
        rw [← Finset.mul_sum]
        exact add_le_add haD1 (mul_le_mul hk1 hsum hsum0 (by positivity)))
    (by rw [hB]; exact hbud) (Paper1Revision38.causalInverse_zero _) hrec
  rw [hB] at key
  simp only [budgetFit_zero] at key
  exact record_bound (errorRecord_aemeasurable hp (T+L) o) hlaw
    {y | ε < |∑ j, Paper1Revision40b.olsFit (T+L) L y j-(a/D+k*finiteStieltjes s (effectiveMass w r D a) r 1)|} (2*β) key

/-- **Theorem 7.5(iv), the displayed identity**, with the convergence of its series. `k̃` are the effective taps before (root
`D`) and during the pilot (root `D'`, groups without `p`). -/
theorem main_7_5_iv_identity {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (a D D' : ℝ)
    (m : ℕ) (hD0 : 0 < D) (hr : ∀ i ∈ s, |r i| < D) (hr' : ∀ i ∈ s, r i ≠ D') (hD' : D' ≠ a) :
    Summable (fun n => p1EffTap (s.filter fun i => ¬ p i) w r a D' (m+n)/D^(n+1)) ∧
    (∑ i ∈ s.filter p, w i*r i^m*((D-a)/(D-r i))) = p1EffTap s w r a D m-
      (D-a)/(D'-a)*(p1EffTap (s.filter fun i => ¬ p i) w r a D' m+
        (D'-D)*∑' n, p1EffTap (s.filter fun i => ¬ p i) w r a D' (m+n)/D^(n+1)) := by
  have h := p1_pilot_equilibrium_correction s p w r a D D' m hD0 hr hr' hD'
  exact ⟨h.1.summable, h.2⟩

/-- **Theorem 7.5(ii), tap records.** `N` records of the first `L` taps in each regime, with independent sub-Gaussian errors
of variance proxy `v` within each regime; the two regimes may depend on each other. `A` and `B` depend only on
`(κ, r̄, W̄)`; `L ≤ A (1 + log(1/ε))` and `N ≥ 32 κ² v L log(4/β)/ε²` records are enough. -/
theorem main_7_5_ii_taps (κ rbar Wbar : ℝ) (hκ : 0 < κ) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) :
    ∃ A > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ A*(1+Real.log (1/ε)) ∧
      ∀ {ι : Type u} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) →
        (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (β : ℝ) (v : ℝ≥0)
        (ξ₀ ξ₁ : Fin N × Fin L → Ω → ℝ), 0 < N → 0 < β → β ≤ 1 → 0 < v → iIndepFun ξ₀ P → iIndepFun ξ₁ P →
        (∀ q, HasSubgaussianMGF (ξ₀ q) v P) → (∀ q, HasSubgaussianMGF (ξ₁ q) v P) →
        32*κ^2*v*L*Real.log (4/β)/ε^2 ≤ N →
        P.real {ω | ε < |κ*((∑ t ∈ Finset.range L, kernelTap s w r t+(∑ q, ξ₀ q ω)/N)-
          (∑ t ∈ Finset.range L, kernelTap (s.filter fun i => ¬ p i) w r t+(∑ q, ξ₁ q ω)/N))-
          κ*∑ i ∈ s.filter p, w i/(1-r i)|} ≤ β := by
  have h1r : 0 < 1-rbar := by linarith
  obtain ⟨A, hA, hdepth⟩ := log_depth_exists (2*(κ*Wbar/(1-rbar))) rbar 1 (by positivity) hr0 hr1
  refine ⟨A, hA, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL1, _, hLA, htail⟩ := hdepth ε hε hε1
  have hL : 0 < L := by omega
  refine ⟨L, hL, hLA, ?_⟩
  intro ι s p _ w r hw hr hWs Ω _ P _ N β v ξ₀ ξ₁ hN hβ hβ1 hv hi₀ hi₁ hs₀ hs₁ hNb
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hL1' : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have hvr : (0:ℝ) < v := by exact_mod_cast hv
  have hsubs : s.filter p ⊆ s := Finset.filter_subset _ _
  -- the difference of the summed taps
  have hdiff : (∑ t ∈ Finset.range L, kernelTap s w r t)-
      ∑ t ∈ Finset.range L, kernelTap (s.filter fun i => ¬ p i) w r t =
        ∑ i ∈ s.filter p, w i*∑ t ∈ Finset.range L, r i^t := by
    rw [← Finset.sum_sub_distrib]
    have h1 (t : ℕ) : kernelTap s w r t-kernelTap (s.filter fun i => ¬ p i) w r t = ∑ i ∈ s.filter p, w i*r i^t := by
      unfold kernelTap
      rw [← Finset.sum_filter_add_sum_filter_not s p]; ring
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have htailb : |κ*(∑ i ∈ s.filter p, w i*∑ t ∈ Finset.range L, r i^t)-κ*∑ i ∈ s.filter p, w i/(1-r i)| ≤ ε/2 := by
    have h1 : (∑ i ∈ s.filter p, w i/(1-r i))-∑ i ∈ s.filter p, w i*∑ t ∈ Finset.range L, r i^t =
        ∑ i ∈ s.filter p, w i*(r i^L/(1-r i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : 1-r i ≠ 0 := by have := (hr i (hsubs hi)).2; intro h; linarith
      rw [geom_sum_eq (by intro h; exact hne (by linarith))]
      have : r i-1 ≠ 0 := fun h => hne (by linarith)
      field_simp; ring
    have h0 : 0 ≤ ∑ i ∈ s.filter p, w i*(r i^L/(1-r i)) := Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i (hsubs hi)) (div_nonneg (pow_nonneg (hr i (hsubs hi)).1 _) (by linarith [(hr i (hsubs hi)).2]))
    have h2 : (∑ i ∈ s.filter p, w i*(r i^L/(1-r i))) ≤ Wbar*(rbar^L/(1-rbar)) := by
      calc (∑ i ∈ s.filter p, w i*(r i^L/(1-r i))) ≤ ∑ i ∈ s.filter p, w i*(rbar^L/(1-rbar)) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i (hsubs hi))
            exact div_le_div₀ (pow_nonneg hr0 _) (pow_le_pow_left₀ (hr i (hsubs hi)).1 (hr i (hsubs hi)).2 _) h1r
              (by linarith [(hr i (hsubs hi)).2])
        _ = (∑ i ∈ s.filter p, w i)*(rbar^L/(1-rbar)) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsubs fun i hi _ => hw i hi).trans
            hWs) (by positivity)
    rw [← mul_sub, abs_mul, abs_of_pos hκ, abs_sub_comm, h1, abs_of_nonneg h0]
    have h3 : κ*(Wbar*(rbar^L/(1-rbar))) ≤ κ*Wbar/(1-rbar)*L*rbar^L := by
      rw [show κ*(Wbar*(rbar^L/(1-rbar))) = κ*Wbar/(1-rbar)*1*rbar^L by ring]
      gcongr
    have := mul_le_mul_of_nonneg_left h2 hκ.le
    linarith
  -- the noise
  set g := ε/(4*κ) with hg
  have hg0 : 0 ≤ g := by positivity
  have hexp : 2*Real.exp (-(N*g^2)/(2*(L*v))) ≤ β/2 := by
    have hlog : Real.log (4/β) ≤ N*g^2/(2*(L*v)) := by
      rw [div_le_iff₀ (by positivity)] at hNb
      rw [le_div_iff₀ (by positivity), hg, div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have h1 : Real.exp (-(N*g^2)/(2*(L*v))) ≤ β/4 := by
      rw [neg_div]
      calc Real.exp (-(N*g^2/(2*(L*v)))) ≤ Real.exp (-Real.log (4/β)) := Real.exp_le_exp.mpr (by linarith)
        _ = β/4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  have t0 := (p1_reset_sum_tail P hN hL ξ₀ v hv hi₀ hs₀ hg0).trans hexp
  have t1 := (p1_reset_sum_tail P hN hL ξ₁ v hv hi₁ hs₁ hg0).trans hexp
  have hincl : {ω | ε < |κ*((∑ t ∈ Finset.range L, kernelTap s w r t+(∑ q, ξ₀ q ω)/N)-
      (∑ t ∈ Finset.range L, kernelTap (s.filter fun i => ¬ p i) w r t+(∑ q, ξ₁ q ω)/N))-
      κ*∑ i ∈ s.filter p, w i/(1-r i)|} ⊆
      {ω | g ≤ |(∑ q, ξ₀ q ω)/N|} ∪ {ω | g ≤ |(∑ q, ξ₁ q ω)/N|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    obtain ⟨c0, c1⟩ := hcon
    simp only [Set.mem_ofPred_eq] at hω
    refine absurd hω (not_lt.mpr ?_)
    rw [show κ*((∑ t ∈ Finset.range L, kernelTap s w r t+(∑ q, ξ₀ q ω)/N)-
      (∑ t ∈ Finset.range L, kernelTap (s.filter fun i => ¬ p i) w r t+(∑ q, ξ₁ q ω)/N))-
      κ*∑ i ∈ s.filter p, w i/(1-r i) = (κ*(∑ i ∈ s.filter p, w i*∑ t ∈ Finset.range L, r i^t)-
        κ*∑ i ∈ s.filter p, w i/(1-r i))+κ*((∑ q, ξ₀ q ω)/N-(∑ q, ξ₁ q ω)/N) by rw [← hdiff]; ring]
    have h3 : |κ*((∑ q, ξ₀ q ω)/N-(∑ q, ξ₁ q ω)/N)| ≤ ε/2 := by
      rw [abs_mul, abs_of_pos hκ]
      have h4 := (abs_sub ((∑ q, ξ₀ q ω)/(N:ℝ)) ((∑ q, ξ₁ q ω)/N)).trans (add_le_add c0.le c1.le)
      have h5 := mul_le_mul_of_nonneg_left h4 hκ.le
      have h6 : κ*(g+g) = ε/2 := by rw [hg]; field_simp; ring
      linarith
    linarith [abs_add_le (κ*(∑ i ∈ s.filter p, w i*∑ t ∈ Finset.range L, r i^t)-κ*∑ i ∈ s.filter p, w i/(1-r i))
      (κ*((∑ q, ξ₀ q ω)/N-(∑ q, ξ₁ q ω)/N))]
  calc _ ≤ P.real ({ω | g ≤ |(∑ q, ξ₀ q ω)/N|} ∪ {ω | g ≤ |(∑ q, ξ₁ q ω)/N|}) := measureReal_mono hincl
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ β/2+β/2 := add_le_add t0 t1
    _ = β := by ring

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.2(ii), composition from one passive record.** The constants depend only on `(κ, r̄, W̄)` and the compact
class, so the last sentence of the theorem is included: the dependence on the margin is `𝔪⁻⁴ (1 + log(1/𝔪))²`. Here
`Δ ≤ 1 - |r_c|`, the depth is of order `log(1/(εΔ))` and `T` counts the usable rows of the regression. -/
theorem main_6_2_ii {K : ℕ} (hK : 1 ≤ K) (cls : PronyClass K) (κ rbar Wbar : ℝ) (hκ : 0 < κ)
    (hr0 : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < Wbar) :
    ∃ ε₀ > 0, ∃ A > 0, ∃ C > 0, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ ε Δ : ℝ, 0 < ε → ε ≤ ε₀ → 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2*K ≤ L ∧ (L:ℝ) ≤ A*(1+Real.log (1/m))*Real.log (1/(ε*Δ)) ∧ ∀ β : ℝ, 0 < β → ∀ T : ℕ, 0 < T →
      C*((m^4)⁻¹*(1+Real.log (1/m))^2)*(ε^2)⁻¹*β⁻¹*(Δ^(4*K-2))⁻¹*Real.log (1/(ε*Δ)) ≤ T →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1-|rc| → ∀ sv ∈ cls.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc cls.ωmin cls.ωmax) →
      ∀ (a : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < σ → (∀ i, rc+Δ*sv i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a+κ*∑ i, ω i/(1-(rc+Δ*sv i)) ≤ 1-m →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (e x : ℤ → Ω → ℝ) (o : ℤ),
        PassiveProcess P Finset.univ ω (fun i => rc+Δ*sv i) a κ e x → GaussianShocks P e σ →
        P.real {y | ¬ PronyRecovers K rc Δ (Paper1Revision40d.passiveKernelSeq (T+L) L hL a κ (errorRecord x (T+L) o y)) sv ω ε} ≤
          2*β := by
  obtain ⟨ε₀, hε₀, LP, hLP, h⟩ := Paper1Revision40d.passive_prony_record_length cls
  set ℓ : ℝ := Real.log (1/rbar) with hℓdef
  have h1r : 0 < 1-rbar := by linarith
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  set c' : ℝ := 2*(2*(8*Wbar/(1-rbar))/ℓ)*(LP*2^(2*K)) with hc'
  have hc'0 : 0 < c' := by positivity
  set A' : ℝ := 2*K+1+2/ℓ*(|Real.log c'|+2+(2*K-1)) with hA'
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hA'0 : 0 < A' := by
    have : 0 ≤ 2/ℓ*(|Real.log c'|+2+(2*K-1)) := mul_nonneg (by positivity) (by linarith [abs_nonneg (Real.log c')])
    rw [hA']; linarith
  refine ⟨min ε₀ (Real.exp (-1)), lt_min hε₀ (Real.exp_pos _), A', hA'0, 128*A'^2+2048*A'*(LP*2^(2*K))^2/κ^2,
    by positivity, fun m hm hm1 ε Δ hε hεε hΔ hΔ1 => ?_⟩
  set M : ℝ := 1+Real.log (1/m) with hM
  have hM1 : 1 ≤ M := by
    rw [hM]; linarith [Real.log_nonneg (show 1 ≤ 1/m by rw [le_div_iff₀ hm]; linarith)]
  set c : ℝ := 2*(2*(8*Wbar/((1-rbar)*m^2))/ℓ)*(LP*2^(2*K)) with hc
  have hc0 : 0 < c := by positivity
  set A : ℝ := 2*K+1+2/ℓ*(|Real.log c|+(2*K-1)) with hA
  have hA0 : 0 < A := by
    have : 0 ≤ 2/ℓ*(|Real.log c|+(2*K-1)) := mul_nonneg (by positivity) (by linarith [abs_nonneg (Real.log c)])
    rw [hA]; linarith
  have hAM : A ≤ A'*M := by
    have e0 : Real.log c = Real.log c'+2*Real.log (1/m) := by
      rw [show c = c'*(1/m)^2 by rw [hc, hc']; field_simp, Real.log_mul hc'0.ne' (by positivity), Real.log_pow]
      push_cast; ring
    have h1 : |Real.log c| ≤ |Real.log c'|+2*Real.log (1/m) := by
      rw [e0]; refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ 2*Real.log (1/m) by linarith)]
    have h2 : |Real.log c|+(2*K-1) ≤ (|Real.log c'|+2+(2*K-1))*M := by
      have h3 : |Real.log c'|+(2*K-1) ≤ (|Real.log c'|+(2*K-1))*M :=
        le_mul_of_one_le_right (by linarith [abs_nonneg (Real.log c')]) hM1
      linarith [add_mul (|Real.log c'|+(2*(K:ℝ)-1)) 2 M, show (|Real.log c'|+2+(2*(K:ℝ)-1))*M =
        (|Real.log c'|+(2*(K:ℝ)-1)+2)*M by ring]
    have h4 : 2*(K:ℝ)+1 ≤ (2*K+1)*M := le_mul_of_one_le_right (by linarith) hM1
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/ℓ by positivity)
    rw [hA, hA', add_mul, mul_assoc (2/ℓ)]
    linarith
  set C : ℝ := 128*A^2/m^4+2048*A*(LP*2^(2*K))^2/(κ^2*m^4) with hC
  have hCM : C ≤ (128*A'^2+2048*A'*(LP*2^(2*K))^2/κ^2)*((m^4)⁻¹*M^2) := by
    have h1 : A^2 ≤ A'^2*M^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hA0.le hAM 2
    have h2 : A ≤ A'*M^2 := hAM.trans (mul_le_mul_of_nonneg_left (by nlinarith) hA'0.le)
    calc C = 128*(m^4)⁻¹*A^2+2048*(LP*2^(2*K))^2/κ^2*(m^4)⁻¹*A := by rw [hC]; field_simp
      _ ≤ 128*(m^4)⁻¹*(A'^2*M^2)+2048*(LP*2^(2*K))^2/κ^2*(m^4)⁻¹*(A'*M^2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  have hεe : ε ≤ Real.exp (-1) := hεε.trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := hεe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  set X : ℝ := Real.log (1/(ε*Δ)) with hX
  have hXsplit : X = Real.log (1/ε)+Real.log (1/Δ) := by
    rw [hX, ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hlε : 1 ≤ Real.log (1/ε) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hε]
    calc Real.exp 1*ε ≤ Real.exp 1*Real.exp (-1) := mul_le_mul_of_nonneg_left hεe (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hlΔ : 0 ≤ Real.log (1/Δ) := Real.log_nonneg (by rw [le_div_iff₀ hΔ]; linarith)
  have hX1 : 1 ≤ X := by rw [hXsplit]; linarith
  set z : ℝ := 2*Real.log (c/(ε*Δ^(2*K-1)))/ℓ with hz
  have hzle : z ≤ 2/ℓ*(|Real.log c|+(2*K-1))*X := by
    have e1 : Real.log (c/(ε*Δ^(2*K-1))) = Real.log c+Real.log (1/ε)+(2*K-1)*Real.log (1/Δ) := by
      rw [Real.log_div hc0.ne' (by positivity), Real.log_mul hε.ne' (by positivity), Real.log_pow, one_div, one_div,
        Real.log_inv, Real.log_inv, Nat.cast_sub (by omega)]
      push_cast; ring
    have h2 : Real.log c+Real.log (1/ε)+(2*K-1)*Real.log (1/Δ) ≤ (|Real.log c|+(2*K-1))*X := by
      have h3 : Real.log c ≤ |Real.log c| * X := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hX1)
      have h4 : Real.log (1/ε) ≤ (2*K-1)*Real.log (1/ε) := le_mul_of_one_le_left (by linarith) (by linarith)
      have h5 : (|Real.log c|+(2*K-1))*X = |Real.log c| * X+((2*K-1)*Real.log (1/ε)+(2*K-1)*Real.log (1/Δ)) := by
        rw [add_mul, hXsplit]; ring
      linarith
    rw [hz, e1]
    calc 2*(Real.log c+Real.log (1/ε)+(2*K-1)*Real.log (1/Δ))/ℓ
        = 2/ℓ*(Real.log c+Real.log (1/ε)+(2*K-1)*Real.log (1/Δ)) := by ring
      _ ≤ 2/ℓ*((|Real.log c|+(2*K-1))*X) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  set L : ℕ := 2*K+⌈z⌉₊ with hLdef
  have hL : 0 < L := by omega
  have hzL : z ≤ L := by
    rw [hLdef]; push_cast
    have := Nat.le_ceil z
    linarith
  have hLA : (L:ℝ) ≤ A*X := by
    have h0 : 0 ≤ 2/ℓ*(|Real.log c|+(2*K-1))*X :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith [abs_nonneg (Real.log c)])) (by linarith)
    have h1 : (⌈z⌉₊:ℝ) ≤ 2/ℓ*(|Real.log c|+(2*K-1))*X+1 :=
      (Nat.cast_le.mpr (Nat.ceil_mono hzle)).trans (Nat.ceil_lt_add_one h0).le
    have h2 : 2*(K:ℝ)+1 ≤ (2*K+1)*X := le_mul_of_one_le_right (by linarith) hX1
    rw [hLdef, hA]; push_cast
    linarith [add_mul (2*(K:ℝ)+1) (2/ℓ*(|Real.log c|+(2*K-1))) X]
  refine ⟨L, hL, by omega, hLA.trans (mul_le_mul_of_nonneg_right hAM (by linarith)), fun β hβ T hT0 hT' rc hrc hΔrc sv hsv ω hω a σ ha hσ hr hWs hS Ω _ P _ e x o hx he => ?_⟩
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  set G : ℝ := (ε^2)⁻¹*β⁻¹*(Δ^(4*K-2))⁻¹ with hG
  have hG0 : 0 < G := by positivity
  have hGX : 0 ≤ G*X := by positivity
  have hTG : C*(G*X) ≤ T := by
    refine (mul_le_mul_of_nonneg_right hCM hGX).trans ?_
    rw [hG]; convert hT' using 1; ring
  have hp1 : 0 ≤ 128*A^2/m^4 := by positivity
  have hp2 : 0 ≤ 2048*A*(LP*2^(2*K))^2/(κ^2*m^4) := by positivity
  have hsub : T+L-L = T := Nat.add_sub_cancel T L
  have c1 : 128*(L:ℝ)^2/(m^4*β) ≤ T := by
    have hXle : X ≤ 1/(ε*Δ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hprod : 1/(ε*Δ) ≤ (ε^2)⁻¹*(Δ^(4*K-2))⁻¹ := by
      rw [← mul_inv, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      refine mul_le_mul ?_ ?_ (by positivity) hε.le
      · simpa using pow_le_pow_of_le_one hε.le hε1 (show 1 ≤ 2 by norm_num)
      · simpa using pow_le_pow_of_le_one hΔ.le hΔ1 (show 1 ≤ 4*K-2 by omega)
    have hL2 : (L:ℝ)^2 ≤ A^2*(X*((ε^2)⁻¹*(Δ^(4*K-2))⁻¹)) := by
      calc (L:ℝ)^2 ≤ (A*X)^2 := pow_le_pow_left₀ hLr.le hLA 2
        _ = A^2*(X*X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXle.trans hprod) (by linarith)) (by positivity)
    calc 128*(L:ℝ)^2/(m^4*β) = 128/(m^4*β)*(L:ℝ)^2 := by ring
      _ ≤ 128/(m^4*β)*(A^2*(X*((ε^2)⁻¹*(Δ^(4*K-2))⁻¹))) := mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = 128*A^2/m^4*(G*X) := by rw [hG]; field_simp
      _ ≤ C*(G*X) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hGX
      _ ≤ T := hTG
  have c2 : 2048*(L:ℝ)/(κ^2*m^4*β*(ε*Δ^(2*K-1)/(LP*2^(2*K)))^2) ≤ T := by
    have e2 : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
    calc 2048*(L:ℝ)/(κ^2*m^4*β*(ε*Δ^(2*K-1)/(LP*2^(2*K)))^2) = 2048*(LP*2^(2*K))^2/(κ^2*m^4)*G*L := by
          rw [hG, div_pow, mul_pow ε, e2]; field_simp
      _ ≤ 2048*(LP*2^(2*K))^2/(κ^2*m^4)*G*(A*X) := mul_le_mul_of_nonneg_left hLA (by positivity)
      _ = 2048*A*(LP*2^(2*K))^2/(κ^2*m^4)*(G*X) := by ring
      _ ≤ C*(G*X) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hGX
      _ ≤ T := hTG
  have cz : 2*Real.log ((2*(8*Wbar/((1-rbar)*m^2))/Real.log (1/rbar)+0)/(ε*Δ^(2*K-1)/(LP*2^(2*K))/2))/
      Real.log (1/rbar) ≤ L := by
    have e3 : (2*(8*Wbar/((1-rbar)*m^2))/Real.log (1/rbar)+0)/(ε*Δ^(2*K-1)/(LP*2^(2*K))/2) = c/(ε*Δ^(2*K-1)) := by
      rw [← hℓdef, hc]; field_simp; ring
    rw [e3]; exact hzL
  have hw (i : Fin K) (_ : i ∈ Finset.univ) : 0 ≤ ω i := cls.ωmin_pos.le.trans (hω i).1
  exact record_bound (passive_record_aemeasurable hx (T+L) o)
    (passive_record_law hx hσ he ha hκ.le hm hr1 hw (fun i _ => hr i) hS _ response_zero response_step (T+L) o)
    {y | ¬ PronyRecovers K rc Δ (Paper1Revision40d.passiveKernelSeq (T+L) L hL a κ y) sv ω ε} (2*β)
    (h rc Δ hrc hΔ hΔrc sv hsv ω hω a κ m rbar Wbar σ β ε (T+L) L hL ha hκ hm hr0 hr1 (by exact_mod_cast hσ) hβ hε
      (hεε.trans (min_le_left _ _)) hr hWs hS (by omega) (by omega) cz (by rw [hsub]; exact c1) (by rw [hsub]; exact c2)
      _ response_zero response_step)

/-- **Theorem 7.1(iii), the budget from reset records.** `N` independent records of the first `L` values of the impulse
response `h`, with independent sub-Gaussian errors of variance proxy `v` (for Gaussian noise, its variance). `A` and `C`
depend only on `(a, κ, 𝔪, r̄, W̄)`. -/
theorem main_7_1_iii_budget (a κ m rbar Wbar : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar)
    (hr1 : rbar < 1) (hW : 0 ≤ Wbar) :
    ∃ A > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ A*(1+Real.log (1/ε)) ∧
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (h : ℕ → ℝ), (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) →
        ∑ i ∈ s, w i ≤ Wbar → a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m → h 0 = κ →
        (∀ t, h (t+1) = a*h t+κ*∑ j ∈ Finset.range (t+1), (∑ i ∈ s, w i*r i^j)*h (t-j)) →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (β : ℝ) (v : ℝ≥0)
        (ξ : Fin N × Fin L → Ω → ℝ), 0 < N → 0 < β → β ≤ 1 → 0 < v → iIndepFun ξ P →
        (∀ q, HasSubgaussianMGF (ξ q) v P) →
        C*v*(κ^2)⁻¹*(ε^2)⁻¹*(1+Real.log (1/ε))*(1+Real.log (1/β)) ≤ N →
        P.real {ω | ε < |(1-κ/(∑ t ∈ Finset.range L, h t+(∑ q, ξ q ω)/N))-(a+κ*∑ i ∈ s, w i/(1-r i))|} ≤ β := by
  set R : ℝ := (1+rbar)/2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hR1 : R < 1 := by rw [hR]; linarith
  have hrR : rbar ≤ R := by rw [hR]; linarith
  set ρ0 : ℝ := 1+min (m/(2*(a+4*κ*(Wbar+1)/(1-R)^2))) ((1+1/R)/2-1) with hρ
  have hR1' : 0 < 1-R := by linarith
  have hρ1 : 1 < ρ0 := by
    have h1 : 0 < m/(2*(a+4*κ*(Wbar+1)/(1-R)^2)) := by positivity
    have h2 : 0 < (1+1/R)/2-1 := by
      have : 1 < 1/R := by rw [lt_div_iff₀ hR0]; linarith
      linarith
    rw [hρ]; linarith [lt_min h1 h2]
  have hx0 : 0 ≤ ρ0⁻¹ := by positivity
  have hx1 : ρ0⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h1x : 0 < 1-ρ0⁻¹ := by linarith
  obtain ⟨A, hA, hdepth⟩ := log_depth_exists (8/(1-ρ0⁻¹)) ρ0⁻¹ 1 (by positivity) hx0 hx1
  refine ⟨A, hA, 128*A, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL1, _, hLA, htail⟩ := hdepth ε hε hε1
  have hL : 0 < L := by omega
  refine ⟨L, hL, hLA, fun s w r h hw hr hWs hS h0 hrec Ω _ P _ N β v ξ hN hβ hβ1 hv hi hs hNb => ?_⟩
  have hLone : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have hLtail : (ρ0⁻¹)^L/(1-ρ0⁻¹) ≤ ε/8 := by
    have h1 : 8/(1-ρ0⁻¹)*1*(ρ0⁻¹)^L ≤ 8/(1-ρ0⁻¹)*L*(ρ0⁻¹)^L := by gcongr
    have h2 : 8/(1-ρ0⁻¹)*1*(ρ0⁻¹)^L = 8*((ρ0⁻¹)^L/(1-ρ0⁻¹)) := by ring
    linarith
  have hlogβ : Real.log (2/β) ≤ 1+Real.log (1/β) := by
    rw [show 2/β = 2*(1/β) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hlogβ0 : 0 ≤ Real.log (2/β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  refine p1_thm_reset_budget s w r a κ R (Wbar+1) m ρ0 ε β h P ξ v ha hκ hw (by linarith) (by linarith)
    (fun i hi => ⟨(hr i hi).1, (hr i hi).2.trans hrR⟩) hR0 hR1 hm hS h0 hrec hρ hε (by linarith) hβ hLtail hL hN ?_ hv hi hs
  refine le_trans ?_ hNb
  calc 128*L*v*Real.log (2/β)/(κ^2*ε^2) = 128*v*(κ^2)⁻¹*(ε^2)⁻¹*(L*Real.log (2/β)) := by field_simp
    _ ≤ 128*v*(κ^2)⁻¹*(ε^2)⁻¹*(A*(1+Real.log (1/ε))*(1+Real.log (1/β))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hLA hlogβ hlogβ0 ?_) (by positivity)
        exact hLone.trans hLA |>.trans' (by norm_num)
    _ = _ := by ring

end Paper1Revision86
