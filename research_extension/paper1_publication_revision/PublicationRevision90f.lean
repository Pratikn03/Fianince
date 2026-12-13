import PublicationRevision88c
import PublicationRevision90e

/-!
# Paper 1, Revision 90f: Proposition S16.1, the barrier at the principal roots

* `taps_near`: with both roots in `[max(D_min, r̄) + μ, 1]` the autoregressive coefficients are close in `ℓ¹`.
* `response_close`: from coefficients to price responses.
* `supp_S16_1`: the proposition for positive finite measures; no smallness of the spacing is assumed.
* `supp_S16_1_finite`: for finite populations, with the coefficients, budget and price response of the equilibrium.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

namespace Paper1Revision90

open CurrentMM (p1KappaMinus p1SM gaussianRecordLaw p1RepeatedMean ObservationRecord)
open Paper1Revision88 (Primitives kappaLow loopBudget fullResetLaw)
open Paper1Revision38 (causalInverse causalInverse_zero)

theorem impact_le {a A sF sX μ D : ℝ} (hp : Primitives a A sF sX) (hμ : 0 < μ) (hDa : a < D) (hDμ : μ ≤ D)
    (hD1 : D ≤ 1) : 0 < kappaLow a A sF sX D/D ∧ kappaLow a A sF sX D/D ≤ 1/(2*A*sX^2)/μ := by
  have hD0 : 0 < D := hμ.trans_le hDμ
  have hk := CurrentMM.p1_kappaMinus_pos a A (sF^2) (sX^2) D hp.A0 (pow_pos hp.F0 2) (pow_pos hp.X0 2) hD0 hDa
  have hk1 := CurrentMM.p1_kappaMinus_abs_le a A (sF^2) (sX^2) D hp.a0 hp.A0 (pow_pos hp.F0 2) (pow_pos hp.X0 2)
    hDa hD1
  rw [abs_of_pos hk] at hk1
  have := hp.A0; have := hp.X0
  exact ⟨div_pos hk hD0, div_le_div₀ (by positivity) hk1 hμ hDμ⟩

/-- **Coefficients at two nearby roots.** -/
theorem taps_near (n : ℕ) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hg : AnalyticOnNhd ℝ g (Icc α β)) {b μ Wbar R : ℝ} (hb : 0 < b) (hb1 : b < 1) (hμ : 0 < μ) (hW : 0 ≤ Wbar)
    (hR : 0 ≤ R) :
    ∃ G ≥ 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 b →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QA.real univ ≤ Wbar → QB.real univ ≤ Wbar →
        MatchedTo n QA QB → ∀ DA DB : ℝ, dealerFloor a A sF sX+μ ≤ DA → b+μ ≤ DA → DA ≤ 1 →
        dealerFloor a A sF sX+μ ≤ DB → b+μ ≤ DB → DB ≤ 1 → |DA-DB| ≤ R*Δ^(n+1) →
        |kappaLow a A sF sX DA/DA-kappaLow a A sF sX DB/DB| ≤ G*Δ^(n+1) ∧
        ∀ N, ∑ j ∈ Finset.range N, |tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j| ≤ G*Δ^(n+1) := by
  have hA := hp.A0
  have hX := hp.X0
  have ha0 := hp.a0
  obtain ⟨gM, hgM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hgM0 : 0 ≤ gM := (norm_nonneg _).trans (hgM α ⟨le_rfl, hαβ⟩)
  obtain ⟨E, hE0, hE⟩ := effectiveTap_gap n (a := a) hg hb hb1 hμ hW
  set L := (1+1/μ)/(2*A*sX^2) with hL
  set c := 1/(2*A*sX^2)/μ with hc
  set V := Wbar*gM with hV
  have hL0 : 0 ≤ L := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hV0 : 0 ≤ V := by positivity
  have h1b : 0 < 1-b := by linarith
  have hT0 : 0 ≤ (a/μ^2+(L*(V/μ)+c*(V/μ^2))/(1-b))*R+c*E := by positivity
  refine ⟨L*R+((a/μ^2+(L*(V/μ)+c*(V/μ^2))/(1-b))*R+c*E), by positivity, ?_⟩
  intro rc Δ hΔ hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch DA DB hA1 hA2 hA3 hB1 hB2 hB3 hδ
  have hlh : rc-Δ < rc+Δ := by linarith
  have hhi : rc+Δ ≤ b := (hsub0 ⟨hlh.le, le_rfl⟩).2
  have hlo0 : 0 ≤ rc-Δ := (hsub0 ⟨le_rfl, hlh.le⟩).1
  have hgc : ContinuousOn g (Icc (rc-Δ) (rc+Δ)) := hg.continuousOn.mono hsub
  have hgu (u : ℝ) (hu : u ∈ Icc (rc-Δ) (rc+Δ)) : |g u| ≤ gM := hgM u (hsub hu)
  have hfl := floor_gt hp
  have hP : 0 ≤ Δ^(n+1) := by positivity
  set δ := |DA-DB| with hδd
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hκ := impact_lipschitz hp hμ hA1 hB1 hA3 hB3
  rw [← hL] at hκ
  obtain ⟨hcB0, hcB⟩ := impact_le hp hμ (by linarith : a < DB) (by linarith) hB3
  have hDA0 : 0 < DA := by linarith
  have hDB0 : 0 < DB := by linarith
  have hterm (j : ℕ) : |tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j| ≤
      (if j = 0 then a/μ^2*δ else 0)+(L*(V/μ)+c*(V/μ^2))*δ*b^j+
        c*|effectiveTap a g QA DA j-effectiveTap a g QB DA j| := by
    have t1 := (effectiveTap_le (a := a) hQA hlo0 hhi hμ hgu hA2 (by linarith) (by linarith) j).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmA hgM0) hμ.le)
        (pow_nonneg hb.le j))
    have t2 := (effectiveTap_lipschitz (a := a) hQB hgc hlo0 hhi hb1.le hμ ha0 hp.a1.le hgu hA2 hB2 j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmB hgM0) (sq_nonneg μ)) (pow_nonneg hb.le j)) hδ0)
    rw [← hV] at t1 t2
    have t0 : |(if j = 0 then a/DA else 0)-(if j = 0 then a/DB else 0)| ≤ if j = 0 then a/μ^2*δ else 0 := by
      split_ifs
      · have e : a/DA-a/DB = a*(DB-DA)/(DA*DB) := by field_simp
        rw [e, abs_div, abs_mul, abs_of_nonneg ha0, abs_of_pos (mul_pos hDA0 hDB0), abs_sub_comm DB DA,
          div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [pow_two]; exact mul_le_mul (by linarith) (by linarith) hμ.le hDA0.le
      · simp
    set cA := kappaLow a A sF sX DA/DA
    set cB := kappaLow a A sF sX DB/DB
    have e : tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j =
        ((if j = 0 then a/DA else 0)-(if j = 0 then a/DB else 0))+(cA-cB)*effectiveTap a g QA DA j+
          cB*(effectiveTap a g QB DA j-effectiveTap a g QB DB j)+
            cB*(effectiveTap a g QA DA j-effectiveTap a g QB DA j) := by unfold tapOf; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · have s1 : |(cA-cB)*effectiveTap a g QA DA j| ≤ L*δ*(V/μ*b^j) := by
        rw [abs_mul]; exact mul_le_mul hκ t1 (abs_nonneg _) (by positivity)
      have s2 : |cB*(effectiveTap a g QB DA j-effectiveTap a g QB DB j)| ≤ c*(V/μ^2*b^j*δ) := by
        rw [abs_mul, abs_of_pos hcB0]; exact mul_le_mul hcB t2 (abs_nonneg _) hc0
      have s3 := (abs_add_le ((if j = 0 then a/DA else 0)-(if j = 0 then a/DB else 0))
        ((cA-cB)*effectiveTap a g QA DA j)).trans (add_le_add t0 s1)
      refine (add_le_add s3 s2).trans (le_of_eq ?_)
      ring
    · rw [abs_mul, abs_of_pos hcB0]; exact mul_le_mul_of_nonneg_right hcB (abs_nonneg _)
  have hgap := hE rc Δ hΔ hsub hsub0 QA QB hQA hQB hmA hmB hmatch DA hA2 (by linarith) (by linarith)
  refine ⟨?_, fun N => ?_⟩
  · calc _ ≤ L*δ := hκ
      _ ≤ L*(R*Δ^(n+1)) := mul_le_mul_of_nonneg_left hδ hL0
      _ = L*R*Δ^(n+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP
  · refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have u1 : ∑ j ∈ Finset.range N, (if j = 0 then a/μ^2*δ else 0) ≤ a/μ^2*δ := by
      rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => a/μ^2*δ)]; split_ifs <;> [exact le_rfl; positivity]
    have u2 : ∑ j ∈ Finset.range N, b^j ≤ 1/(1-b) := by
      rw [one_div, ← tsum_geometric_of_lt_one hb.le hb1]
      exact (summable_geometric_of_lt_one hb.le hb1).sum_le_tsum _ fun i _ => pow_nonneg hb.le i
    have hM0 : 0 ≤ (L*(V/μ)+c*(V/μ^2))*δ := by positivity
    calc _ ≤ a/μ^2*δ+(L*(V/μ)+c*(V/μ^2))*δ*(1/(1-b))+c*(E*Δ^(n+1)) :=
          add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u2 hM0)) (mul_le_mul_of_nonneg_left (hgap N) hc0)
      _ = (a/μ^2+(L*(V/μ)+c*(V/μ^2))/(1-b))*δ+c*E*Δ^(n+1) := by ring
      _ ≤ (a/μ^2+(L*(V/μ)+c*(V/μ^2))/(1-b))*(R*Δ^(n+1))+c*E*Δ^(n+1) := by
          have : 0 ≤ a/μ^2+(L*(V/μ)+c*(V/μ^2))/(1-b) := by positivity
          have := mul_le_mul_of_nonneg_left hδ this
          linarith
      _ = ((a/μ^2+(L*(V/μ)+c*(V/μ^2))/(1-b))*R+c*E)*Δ^(n+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hL0 hR]) hP

/-- **From coefficients to responses.** Nonnegative coefficients with sums at most `1 - m`. -/
theorem response_close {φ φ' : ℕ → ℝ} {m E e cA cB c : ℝ} (hm : 0 < m) (hφ : ∀ j, 0 ≤ φ j) (hφ' : ∀ j, 0 ≤ φ' j)
    (hs : ∀ N, ∑ j ∈ Finset.range N, φ j ≤ 1-m) (hs' : ∀ N, ∑ j ∈ Finset.range N, φ' j ≤ 1-m)
    (hE : ∀ N, ∑ j ∈ Finset.range N, |φ j-φ' j| ≤ E) (he : |cA-cB| ≤ e) (hcB : 0 ≤ cB) (hc : cB ≤ c) (T : ℕ) :
    ∑ j ∈ Finset.range T, |cA*causalInverse φ j-cB*causalInverse φ' j| ≤ e/m+c*(E/m^2) := by
  have abs_sum (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j) (hs : ∀ N, ∑ j ∈ Finset.range N, φ j ≤ 1-m) (N : ℕ) :
      ∑ j ∈ Finset.range N, |φ j| ≤ 1-m := by
    rw [Finset.sum_congr rfl fun j _ => abs_of_nonneg (hφ j)]; exact hs N
  have hrec (φ : ℕ → ℝ) (t : ℕ) : causalInverse φ (t+1) = 0*causalInverse φ t+
      1*∑ j ∈ Finset.range (t+1), φ j*causalInverse φ (t-j) := by
    rw [Paper1Revision84.causalInverse_step]; ring
  have hcond : |(0:ℝ)|+|(1:ℝ)| * (1-m) ≤ 1-m := by rw [abs_zero, abs_one]; linarith
  have r (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j) (hs : ∀ N, ∑ j ∈ Finset.range N, φ j ≤ 1-m) (N : ℕ) :
      ∑ j ∈ Finset.range N, |causalInverse φ j| ≤ 1/m := by
    have h := CurrentMM.p1_response_l1 0 1 (1-m) (1-m) φ (causalInverse φ) (causalInverse_zero φ) (hrec φ)
      (abs_sum φ hφ hs) hcond (by linarith) N
    simpa using h
  have hd (N : ℕ) : ∑ j ∈ Finset.range N, |causalInverse φ j-causalInverse φ' j| ≤ E/m^2 := by
    have h := CurrentMM.p1_response_diff_l1 0 1 (1-m) (1-m) E (1/m) φ φ' (causalInverse φ) (causalInverse φ')
      (causalInverse_zero φ) (causalInverse_zero φ') (hrec φ) (hrec φ') (abs_sum φ hφ hs) hcond (by linarith) hE
      (r φ' hφ' hs') N
    refine h.trans (le_of_eq ?_)
    rw [abs_one, sub_sub_cancel]; field_simp
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  calc ∑ j ∈ Finset.range T, |cA*causalInverse φ j-cB*causalInverse φ' j|
      ≤ ∑ j ∈ Finset.range T, (e*|causalInverse φ j|+cB*|causalInverse φ j-causalInverse φ' j|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have e1 : cA*causalInverse φ j-cB*causalInverse φ' j =
            (cA-cB)*causalInverse φ j+cB*(causalInverse φ j-causalInverse φ' j) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg hcB]
    _ = e*∑ j ∈ Finset.range T, |causalInverse φ j|+
          cB*∑ j ∈ Finset.range T, |causalInverse φ j-causalInverse φ' j| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ e*(1/m)+c*(E/m^2) := by
        have hE0 : 0 ≤ E/m^2 := (by simpa using hd 0 : (0:ℝ) ≤ E/m^2)
        exact add_le_add (mul_le_mul_of_nonneg_left (r φ hφ hs T) he0) (mul_le_mul hc (hd T)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hcB.trans hc))
    _ = e/m+c*(E/m^2) := by ring

/-- The number of experiments from the testing inequality. -/
theorem sample_bound {C P v N : ℝ} (hC : 0 < C) (hP : 0 < P) (h : 4*v*(1-1/4-1/4)^2 ≤ N*(C^2*P)) :
    1/C^2*v/P ≤ N := by
  rw [div_le_iff₀ hP, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-- The bounds behind Proposition S16.1: roots, autoregressive coefficients and price responses of the two principal
equilibria differ by `O((Δη)^{2K-1})`; see `supp_S16_1` for the setting. -/
theorem principal_barrier_gap {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {rbar ν δ1 μ Wmin Wbar m : ℝ} (hrbar : rbar < 1) (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin)
    (hm : 0 < m) :
    ∃ C > 0, ∃ C₂ > 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 →
        QA.real univ ∈ Icc Wmin Wbar → QB.real univ ∈ Icc Wmin Wbar → MatchedTo (2*K-2) QA QB →
      ∀ loA loB DA DB : ℝ, loA ≤ max (dealerFloor a A sF sX) rbar → loB ≤ max (dealerFloor a A sF sX) rbar →
        dealerFloor a A sF sX ≤ loB → (∀ᵐ r ∂QB, r ≤ loB) →
        LargestRoot a A sF sX 1 loA (transformOf g QA) DA → LargestRoot a A sF sX 1 loB (transformOf g QB) DB →
        max (dealerFloor a A sF sX) rbar+μ ≤ DA-δ1 →
        (∀ z ∈ Icc (DA-δ1) 1, ν ≤ deriv (postCutF a A sF sX 1 (transformOf g QA)) z) →
        budgetOf a A sF sX g QA DA ≤ 1-m → budgetOf a A sF sX g QB DB ≤ 1-m →
      |DA-DB| ≤ C*Δ^(2*K-1) ∧
      (Summable (fun j => (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2) ∧
        Real.sqrt (∑' j, (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2) ≤ C*Δ^(2*K-1)) ∧
      ∀ T, ∑ j ∈ Finset.range T, (responseOf a A sF sX g QA DA j-responseOf a A sF sX g QB DB j)^2 ≤
        (C₂*Δ^(2*K-1))^2 := by
  have hA := hp.A0
  have hX := hp.X0
  obtain ⟨Δ₀, hΔ₀, R, hR, hroots⟩ := main_7_3_iii hK hp hαβ hg hgpos hν hδ hμ hWmin (Wbar := Wbar)
  -- `taps_near` at the bound `r̄`; for `r̄ ≤ 0` there is no window
  obtain ⟨G, hG0, hG⟩ : ∃ G ≥ 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QA.real univ ≤ max Wbar 0 →
        QB.real univ ≤ max Wbar 0 →
        MatchedTo (2*K-2) QA QB → ∀ DA DB : ℝ, dealerFloor a A sF sX+μ ≤ DA → rbar+μ ≤ DA → DA ≤ 1 →
        dealerFloor a A sF sX+μ ≤ DB → rbar+μ ≤ DB → DB ≤ 1 → |DA-DB| ≤ R*Δ^(2*K-2+1) →
        |kappaLow a A sF sX DA/DA-kappaLow a A sF sX DB/DB| ≤ G*Δ^(2*K-2+1) ∧
        ∀ N, ∑ j ∈ Finset.range N, |tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j| ≤ G*Δ^(2*K-2+1) := by
    rcases lt_or_ge 0 rbar with h0 | h0
    · exact taps_near (2*K-2) hp hαβ hg h0 hrbar hμ (le_max_right _ _) hR.le
    · refine ⟨0, le_rfl, fun rc Δ hΔ _ hsub0 => ?_⟩
      have h1 := (hsub0 ⟨le_rfl, by linarith⟩ : rc-Δ ∈ Icc 0 rbar).1
      have h2 := (hsub0 ⟨by linarith, le_rfl⟩ : rc+Δ ∈ Icc 0 rbar).2
      linarith
  have hn1 : 2*K-2+1 = 2*K-1 := by omega
  rw [hn1] at hG
  set p := 2*K-1 with hp2
  set cb := (1-a)/(2*A*sX^2) with hcb
  have hcb0 : 0 < cb := div_pos (by linarith [hp.a1]) (by positivity)
  -- the constants: `C₁` for roots and coefficients, `C₂` for responses
  set C₁ := R+G+2/Δ₀^p with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set e₁ := G+2*cb/Δ₀^p with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  set C₂ := e₁/m+cb*(C₁/m^2)+1 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁, hC₁0, C₂, hC₂0, ?_⟩
  intro rc Δ hΔ hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch loA loB DA DB hloA hloB hflB haeB hrA hrB hgap hslope hbA
    hbB
  have hlh : rc-Δ < rc+Δ := by linarith
  have hhi : rc+Δ ≤ rbar := (hsub0 ⟨hlh.le, le_rfl⟩).2
  have hlo0 : 0 ≤ rc-Δ := (hsub0 ⟨le_rfl, hlh.le⟩).1
  have hgc : ContinuousOn g (Icc (rc-Δ) (rc+Δ)) := hg.continuousOn.mono hsub
  have hg0 (u : ℝ) (hu : u ∈ Icc (rc-Δ) (rc+Δ)) : 0 ≤ g u := (hgpos u (hsub hu)).le
  have hfl := floor_gt hp
  have hm1 := le_max_left (dealerFloor a A sF sX) rbar
  have hm2 := le_max_right (dealerFloor a A sF sX) rbar
  have hDA1 := hrA.1.2.1
  have hDB1 := hrB.1.2.1
  have hDBlo := hrB.1.1
  have hDAa : a < DA := by linarith
  have hDBa : a < DB := by linarith
  have hDA0 : 0 < DA := hp.a0.trans_lt hDAa
  have hDB0 : 0 < DB := hp.a0.trans_lt hDBa
  have hP : 0 < Δ^p := by positivity
  -- the coefficients of each equilibrium
  obtain ⟨hA1, hA2⟩ := taps_budget hp hQA hgc hg0 hlo0 (by linarith : rc+Δ < 1) (by linarith : rc+Δ < DA) hDAa
  have hQB' : QB (Icc (rc-Δ) (min (rc+Δ) loB))ᶜ = 0 := by
    have h : ∀ᵐ r ∂QB, r ∈ Icc (rc-Δ) (min (rc+Δ) loB) := by
      filter_upwards [ae_window hQB, haeB] with r h1 h2 using ⟨h1.1, le_min h1.2 h2⟩
    exact ae_iff.mp h
  have hsubB : Icc (rc-Δ) (min (rc+Δ) loB) ⊆ Icc (rc-Δ) (rc+Δ) := Icc_subset_Icc le_rfl (min_le_left _ _)
  obtain ⟨hB1, hB2⟩ := taps_budget hp hQB' (hgc.mono hsubB) (fun u hu => hg0 u (hsubB hu)) hlo0
    ((min_le_left _ _).trans_lt (by linarith : rc+Δ < 1)) ((min_le_right _ _).trans_lt hDBlo) hDBa
  have hA3 (N : ℕ) := (hA2 N).trans hbA
  have hB3 (N : ℕ) := (hB2 N).trans hbB
  have hcap (D : ℝ) (hDa : a < D) (hD1 : D ≤ 1) : 0 < kappaLow a A sF sX D/D ∧ kappaLow a A sF sX D/D ≤ cb := by
    have hD0 : 0 < D := hp.a0.trans_lt hDa
    have h1 := CurrentMM.p1_kappaMinus_pos a A (sF^2) (sX^2) D hA (pow_pos hp.F0 2) (pow_pos hX 2) hD0 hDa
    have h2 := CurrentMM.p1_kappaMinus_le a A (sF^2) (sX^2) D hA (pow_pos hX 2) hD0.le
    refine ⟨div_pos h1 hD0, ?_⟩
    rw [div_le_iff₀ hD0]
    refine h2.trans ?_
    rw [hcb, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hD0.le
  obtain ⟨hcA0, hcA⟩ := hcap DA hDAa hDA1
  obtain ⟨hcB0, hcB⟩ := hcap DB hDBa hDB1
  -- roots, impacts and coefficients, for small and for large spacing
  have main : |DA-DB| ≤ C₁*Δ^p ∧ |kappaLow a A sF sX DA/DA-kappaLow a A sF sX DB/DB| ≤ e₁*Δ^p ∧
      ∀ N, ∑ j ∈ Finset.range N, |tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j| ≤ C₁*Δ^p := by
    rcases le_or_gt Δ Δ₀ with hsmall | hlarge
    · obtain ⟨DB', hDB', hDBm, hd, -⟩ := hroots rbar hrbar rc Δ hΔ hsmall hsub hsub0 QA QB hQA hQB hmA hmB hmatch 1
        ⟨zero_le_one, le_rfl⟩ loA loB DA hloA hloB hrA hgap hslope
      have hDD : DB = DB' := hrB.unique hDB'
      subst hDD
      obtain ⟨h1, h2⟩ := hG rc Δ hΔ hsub hsub0 QA QB hQA hQB (hmA.2.trans (le_max_left _ _))
        (hmB.2.trans (le_max_left _ _)) hmatch DA DB (by linarith) (by linarith) hDA1 (by linarith [hDBm.1])
        (by linarith [hDBm.1]) hDB1 hd
      have h3 : 0 ≤ 2/Δ₀^p := by positivity
      have h4 : 0 ≤ 2*cb/Δ₀^p := by positivity
      exact ⟨hd.trans (mul_le_mul_of_nonneg_right (by linarith) hP.le),
        h1.trans (mul_le_mul_of_nonneg_right (by linarith) hP.le),
        fun N => (h2 N).trans (mul_le_mul_of_nonneg_right (by linarith) hP.le)⟩
    · have hone : 1 ≤ Δ^p/Δ₀^p := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hΔ₀.le hlarge.le p
      have h3 : 2 ≤ C₁*Δ^p := by
        have : 2/Δ₀^p*Δ^p ≤ C₁*Δ^p := mul_le_mul_of_nonneg_right (by linarith) hP.le
        have e : 2/Δ₀^p*Δ^p = 2*(Δ^p/Δ₀^p) := by ring
        linarith
      have h4 : 2*cb ≤ e₁*Δ^p := by
        have : 2*cb/Δ₀^p*Δ^p ≤ e₁*Δ^p := mul_le_mul_of_nonneg_right (by linarith) hP.le
        have e : 2*cb/Δ₀^p*Δ^p = 2*cb*(Δ^p/Δ₀^p) := by ring
        nlinarith
      refine ⟨?_, ?_, fun N => ?_⟩
      · refine le_trans (abs_le.mpr ⟨?_, ?_⟩) h3 <;> linarith
      · refine le_trans (abs_le.mpr ⟨?_, ?_⟩) h4 <;> linarith
      · have h5 : ∑ j ∈ Finset.range N, |tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j| ≤
            ∑ j ∈ Finset.range N, (tapOf a A sF sX g QA DA j+tapOf a A sF sX g QB DB j) :=
          Finset.sum_le_sum fun j _ => abs_le.mpr ⟨by linarith [hA1 j, hB1 j], by linarith [hA1 j, hB1 j]⟩
        rw [Finset.sum_add_distrib] at h5
        linarith [hA3 N, hB3 N]
  obtain ⟨m1, m2, m3⟩ := main
  have hsq (N : ℕ) : ∑ j ∈ Finset.range N, (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2 ≤ (C₁*Δ^p)^2 :=
    (CurrentMM.p1_sq_sum_le_sq_abs_sum _ _).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (m3 N) 2)
  refine ⟨m1, ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hsq, ?_⟩, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hsq⟩
  · intro T
    have hr := response_close hm hA1 hB1 hA3 hB3 m3 m2 hcB0.le hcB T
    refine (CurrentMM.p1_sq_sum_le_sq_abs_sum _ _).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hr.trans ?_) 2)
    have e : e₁*Δ^p/m+cb*(C₁*Δ^p/m^2) = (e₁/m+cb*(C₁/m^2))*Δ^p := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hP.le

/-- **Proposition S16.1.** The setting of Main Theorem 7.3(iii) with `θ = 1`: `g` analytic and positive on a fixed
compact interval; `C` and `c` are fixed before the window, the measures and the roots; no upper bound on `Δη` is
assumed. `D_A`, `D_B` are the largest roots on `(lo_A, 1]` and `(lo_B, 1]`, where `lo_X` is at least `D_min` and at
least every memory rate of `Q_X` and at most `max(D_min, r̄)` (in the paper `lo_X = max(D_min, max r)`). Then the roots
differ by at most `C (Δη)^{2K-1}`; so do the autoregressive coefficients in `ℓ²`; and a test of the two price responses
from `N` reset experiments, of any finite length `T` or recording the whole response, with both errors at most `1/4`,
has `N ≥ c σ² (Δη)^{-(4K-2)}`. -/
theorem supp_S16_1 {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {rbar ν δ1 μ Wmin Wbar m : ℝ} (hrbar : rbar < 1) (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin)
    (hm : 0 < m) :
    ∃ C > 0, ∃ c > 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 →
        QA.real univ ∈ Icc Wmin Wbar → QB.real univ ∈ Icc Wmin Wbar → MatchedTo (2*K-2) QA QB →
      ∀ loA loB DA DB : ℝ, loA ≤ max (dealerFloor a A sF sX) rbar → loB ≤ max (dealerFloor a A sF sX) rbar →
        dealerFloor a A sF sX ≤ loB → (∀ᵐ r ∂QB, r ≤ loB) →
        LargestRoot a A sF sX 1 loA (transformOf g QA) DA → LargestRoot a A sF sX 1 loB (transformOf g QB) DB →
        max (dealerFloor a A sF sX) rbar+μ ≤ DA-δ1 →
        (∀ z ∈ Icc (DA-δ1) 1, ν ≤ deriv (postCutF a A sF sX 1 (transformOf g QA)) z) →
        budgetOf a A sF sX g QA DA ≤ 1-m → budgetOf a A sF sX g QB DB ≤ 1-m →
      |DA-DB| ≤ C*Δ^(2*K-1) ∧
      (Summable (fun j => (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2) ∧
        Real.sqrt (∑' j, (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2) ≤ C*Δ^(2*K-1)) ∧
      (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (ObservationRecord (N*T)), MeasurableSet S →
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T (responseOf a A sF sX g QA DA)) v).real S ≤ 1/4 →
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T (responseOf a A sF sX g QB DB)) v).real Sᶜ ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (Fin N × ℕ → ℝ), MeasurableSet S →
        (fullResetLaw N (responseOf a A sF sX g QA DA) v).real S ≤ 1/4 →
        (fullResetLaw N (responseOf a A sF sX g QB DB) v).real Sᶜ ≤ 1/4 → c*v/Δ^(4*K-2) ≤ N := by
  obtain ⟨C, hC, C₂, hC₂, h⟩ := principal_barrier_gap hK hp hαβ hg hgpos hrbar hν hδ hμ hWmin hm (Wbar := Wbar)
  refine ⟨C, hC, 1/C₂^2, by positivity, ?_⟩
  intro rc Δ hΔ hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch loA loB DA DB hloA hloB hflB haeB hrA hrB hgap hslope hbA
    hbB
  obtain ⟨h1, h2, h3⟩ := h rc Δ hΔ hsub hsub0 QA QB hQA hQB hmA hmB hmatch loA loB DA DB hloA hloB hflB haeB hrA hrB
    hgap hslope hbA hbB
  have hpow : (C₂*Δ^(2*K-1))^2 = C₂^2*Δ^(4*K-2) := by rw [mul_pow, ← pow_mul]; congr 2; omega
  refine ⟨h1, h2, fun N T v hv S hS h0 h1 => ?_, fun N v hv S hS h0 h1 => ?_⟩
  · have htest := Paper1Revision88.reset_test_bound _ _ (C₂*Δ^(2*K-1)) N T (h3 T) v hv (1/4) (1/4) (by norm_num) S hS
      h0 h1
    rw [hpow] at htest
    exact sample_bound hC₂ (by positivity) htest
  · have htest := Paper1Revision88.full_reset_test_bound _ _ (C₂*Δ^(2*K-1)) N h3 v hv (1/4) (1/4) (by norm_num) S hS
      h0 h1
    rw [hpow] at htest
    exact sample_bound hC₂ (by positivity) htest

/-! ### Finite populations -/

open Paper1Revision33 (populationTap effectiveMass)
open Paper1Revision88 (PrincipalRoot statePrice shockState)

theorem tapOf_atoms {a A sF sX : ℝ} {N : ℕ} {q r : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) (g : ℝ → ℝ) (D : ℝ) :
    tapOf a A sF sX g (atoms q r) D =
      populationTap Finset.univ (fun i => g (r i)*q i) r D a (kappaLow a A sF sX D) := by
  funext j
  unfold tapOf effectiveTap populationTap effectiveMass
  rw [integral_atoms hq, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring

theorem budgetOf_atoms {a A sF sX : ℝ} {N : ℕ} {q r : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) (g : ℝ → ℝ) (D : ℝ) :
    budgetOf a A sF sX g (atoms q r) D =
      loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => g (r i)*q i) r D a) r := by
  unfold budgetOf loopBudget effectiveMass
  rw [integral_atoms hq, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- The largest root on `(max(D_min, max r_i), 1]` is a largest root in the sense of `LargestRoot`. -/
theorem largestRoot_of_principal {a A sF sX rbar : ℝ} {N : ℕ} {w r : Fin N → ℝ} (hN : 0 < N) (hr : ∀ i, r i ≤ rbar)
    {D : ℝ} (hD : PrincipalRoot a A sF sX w r D) :
    ∃ lo, dealerFloor a A sF sX ≤ lo ∧ lo ≤ max (dealerFloor a A sF sX) rbar ∧ (∀ i, r i ≤ lo) ∧
      LargestRoot a A sF sX 1 lo (p1SM Finset.univ w r) D := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨max (dealerFloor a A sF sX) (Finset.univ.sup' hne r), le_max_left _ _,
    max_le_max_left _ (Finset.sup'_le hne r fun i _ => hr i),
    fun i => (Finset.le_sup' r (Finset.mem_univ i)).trans (le_max_right _ _), ?_⟩
  have hiff (z : ℝ) : max (dealerFloor a A sF sX) (Finset.univ.sup' hne r) < z ↔
      a+2*A*sF*sX < z ∧ ∀ i, r i < z := by
    rw [max_lt_iff, Finset.sup'_lt_iff]
    exact ⟨fun h => ⟨h.1, fun i => h.2 i (Finset.mem_univ _)⟩, fun h => ⟨h.1, fun i _ => h.2 i⟩⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, hmax⟩ := hD
  exact ⟨⟨(hiff D).mpr ⟨h1, h2⟩, h3, h4⟩, fun z hz => hmax ⟨((hiff z).mp hz.1).1, ((hiff z).mp hz.1).2, hz.2.1, hz.2.2⟩⟩

/-- The price response of the inventory economy to a unit flow shock at rest, `n` dates later (Revision 88b). -/
noncomputable def equilibriumResponse {N : ℕ} (κ D a : ℝ) (w r : Fin N → ℝ) (n : ℕ) : ℝ :=
  (statePrice κ D r (shockState κ D a w r n)).re

/-- **Proposition S16.1 for finite populations** `w_i = g(r_i) q_i`, `w'_j = g(r'_j) q'_j`: `D_A`, `D_B` are the
principal roots on `(max(D_min, max r), 1]`, the budgets are those of the reduced forms, the coefficients are those of
the autoregressive form of Theorem 5.3(iii), and the reset experiments record the price response of the equilibrium. -/
theorem supp_S16_1_finite {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {rbar ν δ1 μ Wmin Wbar m : ℝ} (hrbar : rbar < 1) (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin)
    (hm : 0 < m) :
    ∃ C > 0, ∃ c > 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ {M M' : ℕ} (q r : Fin M → ℝ) (q' r' : Fin M' → ℝ), (∀ i, 0 < q i) → (∀ i, 0 < q' i) →
        (∀ i, r i ∈ Icc (rc-Δ) (rc+Δ)) → (∀ i, r' i ∈ Icc (rc-Δ) (rc+Δ)) →
        ∑ i, q i ∈ Icc Wmin Wbar → ∑ i, q' i ∈ Icc Wmin Wbar →
        (∀ j ≤ 2*K-2, ∑ i, q i*r i^j = ∑ i, q' i*r' i^j) →
      ∀ DA DB : ℝ, let w := fun i => g (r i)*q i
        let w' := fun i => g (r' i)*q' i
        PrincipalRoot a A sF sX w r DA → PrincipalRoot a A sF sX w' r' DB →
        max (dealerFloor a A sF sX) rbar+μ ≤ DA-δ1 →
        (∀ z ∈ Icc (DA-δ1) 1, ν ≤ deriv (CurrentMM.p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1) z) →
        loopBudget (a/DA) (kappaLow a A sF sX DA/DA) (effectiveMass w r DA a) r ≤ 1-m →
        loopBudget (a/DB) (kappaLow a A sF sX DB/DB) (effectiveMass w' r' DB a) r' ≤ 1-m →
      |DA-DB| ≤ C*Δ^(2*K-1) ∧
      (Summable (fun j => (populationTap Finset.univ w r DA a (kappaLow a A sF sX DA) j-
          populationTap Finset.univ w' r' DB a (kappaLow a A sF sX DB) j)^2) ∧
        Real.sqrt (∑' j, (populationTap Finset.univ w r DA a (kappaLow a A sF sX DA) j-
          populationTap Finset.univ w' r' DB a (kappaLow a A sF sX DB) j)^2) ≤ C*Δ^(2*K-1)) ∧
      (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (ObservationRecord (N*T)), MeasurableSet S →
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T (equilibriumResponse (kappaLow a A sF sX DA) DA a w r)) v).real S
          ≤ 1/4 →
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T
          (equilibriumResponse (kappaLow a A sF sX DB) DB a w' r')) v).real Sᶜ ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (Fin N × ℕ → ℝ), MeasurableSet S →
        (fullResetLaw N (equilibriumResponse (kappaLow a A sF sX DA) DA a w r) v).real S ≤ 1/4 →
        (fullResetLaw N (equilibriumResponse (kappaLow a A sF sX DB) DB a w' r') v).real Sᶜ ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N := by
  obtain ⟨C, hC, c, hc, h⟩ := supp_S16_1 hK hp hαβ hg hgpos hrbar hν hδ hμ hWmin hm (Wbar := Wbar)
  refine ⟨C, hC, c, hc, ?_⟩
  intro rc Δ hΔ hsub hsub0 M M' q r q' r' hq hq' hr hr' hmA hmB hmom DA DB w w' hrA hrB hgap hslope hbA hbB
  have hq0 (i : Fin M) : 0 ≤ q i := (hq i).le
  have hq0' (i : Fin M') : 0 ≤ q' i := (hq' i).le
  have pos {n : ℕ} (p : Fin n → ℝ) (hp : Wmin ≤ ∑ i, p i) : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hp; linarith
    · exact h0
  obtain ⟨loA, -, hA2, -, hA4⟩ := largestRoot_of_principal (pos q hmA.1) (fun i => (hsub0 (hr i)).2) hrA
  obtain ⟨loB, hB1, hB2, hB3, hB4⟩ := largestRoot_of_principal (pos q' hmB.1) (fun i => (hsub0 (hr' i)).2) hrB
  have resp {n : ℕ} (p s : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (D : ℝ)
      (hD : PrincipalRoot a A sF sX (fun i => g (s i)*p i) s D) :
      equilibriumResponse (kappaLow a A sF sX D) D a (fun i => g (s i)*p i) s =
        responseOf a A sF sX g (atoms p s) D := by
    funext n
    have hfl := floor_gt hp
    have hD0 : 0 < D := by have := hD.1.1; have := hp.a0; unfold dealerFloor at hfl; linarith
    have hroot : D-1+kappaLow a A sF sX D*
        Paper1Revision33.finiteStieltjes Finset.univ (fun i => g (s i)*p i) s D = 0 := by
      have h4 := hD.1.2.2.2
      unfold CurrentMM.p1Fcut at h4
      rw [one_mul] at h4
      exact h4
    unfold equilibriumResponse responseOf
    rw [Paper1Revision88.shock_response hD0.ne' (fun i => (sub_pos.mpr (hD.1.2.1 i)).ne') hroot, tapOf_atoms hp0,
      Complex.ofReal_re]
  have h1 := h rc Δ hΔ hsub hsub0 (atoms q r) (atoms q' r') (atoms_window measurableSet_Icc hr)
    (atoms_window measurableSet_Icc hr') (by rwa [atoms_mass hq0]) (by rwa [atoms_mass hq0'])
    (atoms_matched hq0 hq0' hmom) loA loB DA DB hA2 hB2 hB1
    (ae_iff.mpr (atoms_window (I := {x | x ≤ loB}) measurableSet_Iic hB3))
    (by rw [transform_atoms hq0]; exact hA4) (by rw [transform_atoms hq0']; exact hB4) hgap
    (by rw [transform_atoms hq0]; exact hslope) (by rw [budgetOf_atoms hq0]; exact hbA)
    (by rw [budgetOf_atoms hq0']; exact hbB)
  rw [tapOf_atoms hq0, tapOf_atoms hq0', ← resp q r hq0 DA hrA, ← resp q' r' hq0' DB hrB] at h1
  exact h1

end Paper1Revision90
