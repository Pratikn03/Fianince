import PublicationRevision38f

/-!
# Paper 1, Revision 38: Main Theorem 7.4(ii), the lower bound `h(D_θ)/2`

Assembly of Lemma A (Revision 38a), the exact-root pair (38b, 38e), the Gaussian divergence of
the two stationary records (38c) and the record-length asymptotics (38f). The slit-annulus
certificate of Revision 35 is an explicit argument.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open Matrix
open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision35

namespace Paper1Revision38

set_option maxHeartbeats 1000000 in
/-- **Main Theorem 7.4(ii)** (no method is faster than `h(D_θ)/2`), for a slit-annulus
certificate `Cert` of the memory segment `[0, b]`. For a reference population in the class with
strict margins, an interior memory and `Q'(z0) ≠ 0`, for all large `T` there are two finite
populations in the class (margins halved), each within total variation `Ctv (log T)^(-4)` of
the reference, such that every measurable estimator from the stationary Gaussian pricing-error
record `x_0, …, x_T`, or from any measurable observation of that record together with an
independent fundamental (in particular the price record), errs by at least
`c' T^(-h/2) (log T)^(-5)`, `h = hSlit b z0`, with probability at least `1/12` under one of
them. -/
theorem main_theorem_7_4_ii {b : ℝ} (Cert : SlitAnnulusCert b) {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hr1 : r0 i1 ∈ Ioo 0 b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Tset : Finset (ι ⊕ ℝ)) (wP wM : ι ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass a t c θ b f Tset wP (pairMemory r0) D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClass a t c θ b f Tset wM (pairMemory r0) D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ k ∈ Tset, |wP k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ k ∈ Tset, |wM k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes Tset wP (pairMemory r0) 1)
          (finiteStieltjes Tset wP (pairMemory r0) RP)
        let SM := priceCutBudget a z0 (finiteStieltjes Tset wM (pairMemory r0) 1)
          (finiteStieltjes Tset wM (pairMemory r0) z0)
        let rad := c' * (T : ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hcls0 := hcls
  obtain ⟨_, hr0, hD, _, _, hz0, hzf, _, _, _, _⟩ := hcls0
  have hb0 : 0 < b := hr1.1.trans hr1.2
  have hb1 : b < 1 := by linarith [hfμ, hz0.2, hz0.1, hμ]
  have hz1 : z0 < 1 := class_root_lt_one s0 w0 r0 a t c θ b μ f D z0 δ1 ν κp m ha ht hc hθ hμ hf
    hfμ i1 hi1 (hw0 i1 hi1) hcls
  have hzb : b < z0 := by linarith [hz0.1]
  have hzmem : z0 ∈ Ioo b 1 := ⟨hzb, hz1⟩
  obtain ⟨hh0, hh1⟩ := cert_hSlit_mem Cert hzmem
  obtain ⟨cA, hcA, x0, hx0, hx01, hLA⟩ := lemmaA_signed_measure Cert hzmem
  obtain ⟨τs, hτs, Ctv, hCtv, Cg, hCg, Ce, hCe, hpair⟩ := slit_pair_alternatives s0 w0 r0
    a t c θ b μ f D z0 δ1 ν κp m ha ht hc hθ hθ1 hb1 hμ hf hfμ hw0 i1 hi1 hr1 hδ1 hν hκp hm hcls hQ
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  obtain ⟨Kq, hKq⟩ : ∃ Kq, Kq = 4 * (1 + 1 / (1 - b ^ 2)) := ⟨_, rfl⟩
  have hKq0 : 0 < Kq := by rw [hKq]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (4 * σ / (m / 2) ^ 4) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = 2 * ((σ / 4) / (σ / (m / 2) ^ 2)) * (σ / 4) ^ 2 := ⟨_, rfl⟩
  have hA2p : 0 < A2 := by rw [hA2]; positivity
  have hr0' : 0 < (c / t) ^ 2 := by positivity
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = Real.sqrt (A2 / (2 * (q * (c / t) ^ 2 * Kq))) := ⟨_, rfl⟩
  have hc0p : 0 < c0 := by rw [hc0]; exact Real.sqrt_pos.2 (by positivity)
  have hc0sq : c0 ^ 2 = A2 / (2 * (q * (c / t) ^ 2 * Kq)) := by
    rw [hc0]; exact Real.sq_sqrt (by positivity)
  obtain ⟨ℓb, hℓb⟩ : ∃ ℓb, ℓb = Real.log (1 / b) := ⟨_, rfl⟩
  have hℓb0 : 0 < ℓb := by rw [hℓb, one_div, Real.log_inv]; linarith [Real.log_neg hb0 hb1]
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = Cg * cA * c0 ^ hSlit b z0 /
      (4 * (Cg * Real.sqrt 2 / (z0 - b) + Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1)) * c0) :=
    ⟨_, rfl⟩
  have hKc0 : 0 < Kc := by
    rw [hKc]
    have : 0 < Cg * Real.sqrt 2 / (z0 - b) := by have := sub_pos.2 hzb; positivity
    have : 0 ≤ Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1) := by positivity
    have : 0 < 4 * (Cg * Real.sqrt 2 / (z0 - b) + Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1)) * c0 := by
      positivity
    positivity
  obtain ⟨T1, hT1⟩ := eventual_record_length x0 c0 (min τs 1) Kc ((1 - hSlit b z0) / 2) hx0 hc0p
    (lt_min hτs one_pos) hKc0 (by linarith)
  obtain ⟨T2, hT2⟩ := eventual_record_length (1 / Real.sqrt 2) c0 1 1 1 (by positivity) hc0p
    one_pos one_pos one_pos
  refine ⟨2 * Ctv, Cg * cA * c0 ^ hSlit b z0 / 4, by positivity, max T1 T2, ?_⟩
  intro T hT
  obtain ⟨hL1, hcond2, hcond3, hcond4, hcond5⟩ := hT1 T (le_of_max_le_left hT)
  obtain ⟨_, hcond2', _, _, _⟩ := hT2 T (le_of_max_le_right hT)
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, Real.log_zero] at hL1; linarith
  have hTpos : (0:ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)
  obtain ⟨hB0, hB1, hδ0, hδB, hδ1, hlogδ, hBvτ, hBv2, hBδ, hlgL, hδsq⟩ :=
    record_scales (Real.log T) T c0 x0 (min τs 1) hL1 hTpos hc0p hx01 rfl hcond2 hcond3 hcond4
      hcond2'
  obtain ⟨S, νs, hS, hνs0, hTVA, hsA, hmA, hGA⟩ :=
    hLA (1 / Real.log T ^ 4) (c0 / Real.sqrt T) hB0 hδ0 hδB
  have hsq2 : (Real.sqrt 2 * (c0 / Real.sqrt T)) ^ 2 = 2 * (c0 / Real.sqrt T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨hS', hsum0, hTV', hs', hm', hG'⟩ := center_signed_at_endpoint S νs b z0
    (Real.sqrt 2 * (c0 / Real.sqrt T)) (1 / Real.log T ^ 4) hS hb0.le hb1 hzb hνs0 hTVA
    (by positivity) hsA (by rw [hsq2]; exact hmA)
  have hν'0 : ∀ x ∉ insert b S,
      (fun r => νs r - (if r = b then (∑ r ∈ insert b S, νs r) else 0)) x = 0 := by
    intro x hx
    have hxb : x ≠ b := fun h => hx (h ▸ Finset.mem_insert_self b S)
    have hxS : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
    show νs x - (if x = b then (∑ r ∈ insert b S, νs r) else 0) = 0
    rw [show (if x = b then (∑ r ∈ insert b S, νs r) else 0) = 0 from by simp [hxb], sub_zero]
    exact hνs0 x hxS
  have hmK : (∑' j : ℕ, (∑ x ∈ insert b S,
      (fun r => νs r - (if r = b then (∑ r ∈ insert b S, νs r) else 0)) x * x ^ j) ^ 2) ≤
      Kq * (c0 / Real.sqrt T) ^ 2 := by
    refine hm'.trans (le_of_eq ?_)
    rw [hsq2, hKq]; ring
  obtain ⟨N, hbN, hsqN⟩ := depth_choice b (c0 / Real.sqrt T) (Real.log T) hb0 hb1 hδ0 hδ1
    (by linarith) hlogδ
  have hmain := lemmaA_main_term (Real.log T) T c0 (hSlit b z0)
    (Real.log (1 / Real.log T ^ 4 / (c0 / Real.sqrt T))) hL1 hTpos hc0p hh0 hh1
    (Real.log_pos hBδ) hlgL
  have hGν := (mul_le_mul_of_nonneg_left hmain hcA.le).trans hGA
  have hBvle1 : 1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T) ≤ 1 :=
    hBvτ.trans (min_le_right _ _)
  have hBvb : (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) * b ^ N ≤ c0 / Real.sqrt T := by
    calc (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) * b ^ N
        ≤ 1 * (c0 / Real.sqrt T) := mul_le_mul hBvle1 hbN (by positivity) zero_le_one
      _ = c0 / Real.sqrt T := one_mul _
  have hsqK : Real.sqrt (Kq * (c0 / Real.sqrt T) ^ 2) = Real.sqrt Kq * (c0 / Real.sqrt T) := by
    rw [Real.sqrt_mul hKq0.le, Real.sqrt_sq hδ0.le]
  obtain ⟨hGpos, hbal⟩ := final_balance _ _ (c0 / Real.sqrt T) (Real.log T) T c0 (hSlit b z0) cA Cg Ce
    Kq ℓb (Real.sqrt N) (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) (b ^ N) (z0 - b)
    (c0 ^ hSlit b z0 * (T:ℝ) ^ (-(hSlit b z0 / 2)) / Real.log T ^ 5)
    hL1 hTpos hc0p hcA hCg hCe hKq0 hℓb0 (sub_pos.2 hzb) hδ0 rfl rfl hGν hG'
    (Real.sqrt_nonneg _) (by rw [hℓb]; exact hsqN) (by positivity) hBvb (by positivity)
    (by rw [← hKc]; exact hcond5)
  obtain ⟨Tset, wP, wM, RP, hclsP, hclsM, htvP, htvM, htaps, hgap⟩ :=
    hpair (insert b S) _ _ (Kq * (c0 / Real.sqrt T) ^ 2) N hS' hν'0 hsum0 hTV'
      (hBvτ.trans (min_le_left _ _)) hGpos hs' hmK
  have hCtvL : Ctv * (1 / Real.log T ^ 4 + Real.sqrt 2 * (c0 / Real.sqrt T)) ≤
      2 * Ctv / Real.log T ^ 4 := by
    have := mul_le_mul_of_nonneg_left hBv2 hCtv.le
    rw [show 2 * Ctv / Real.log T ^ 4 = Ctv * (2 / Real.log T ^ 4) by ring]; exact this
  refine ⟨Tset, wP, wM, RP, hclsP, hclsM, htvP.trans hCtvL, htvM.trans hCtvL, ?_⟩
  intro PP PM SP SM rad
  have hsep : 2 * rad ≤ |SP - SM| := by
    have h5 : 2 * rad = Cg * cA * (c0 ^ hSlit b z0 * (T:ℝ) ^ (-(hSlit b z0 / 2)) /
        Real.log T ^ 5) / 2 := by
      simp only [rad]; ring
    rw [h5]
    refine le_trans ?_ hgap
    rw [hsqK]; exact hbal
  obtain ⟨hφPs, hbP, hψPs, hψP0, hrecP⟩ := class_record_filter Tset wP (pairMemory r0)
    a t c θ b μ f D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ha ht hc hb0.le hb1 hμ hf hfμ
    (by positivity) hclsP
  obtain ⟨hφMs, hbM, hψMs, hψM0, hrecM⟩ := class_record_filter Tset wM (pairMemory r0)
    a t c θ b μ f D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ha ht hc hb0.le hb1 hμ hf hfμ
    (by positivity) hclsM
  have hIDD := dealerImpact_pos a t c f D ha ht hc hf hD
  have hIDD0 : 0 ≤ dealerImpact a t c D / D :=
    div_nonneg hIDD.1.le (by linarith [hD.1, hfμ, hb0, hμ])
  have hX : (∑' j, (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j -
      populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2) ≤
      (c / t) ^ 2 * (Kq * (c0 / Real.sqrt T) ^ 2) := by
    simp_rw [htaps, mul_pow]
    rw [tsum_mul_left]
    exact mul_le_mul (pow_le_pow_left₀ hIDD0 hIDD.2.2 2) hmK (tsum_nonneg fun j => sq_nonneg _)
      (by positivity)
  have hKLgap := kl_gap_numeric T hT0 q ((c / t) ^ 2) Kq A2 c0 (c0 / Real.sqrt T) _ hq0.le hr0'
    hKq0 hA2p hc0sq hq0 hδsq (tsum_nonneg fun j => sq_nonneg _) hX
  rw [hq, hA2] at hKLgap
  have hKLgap' : ((T + 1 : ℕ) : ℝ) * ((4 * σ / (m / 2) ^ 4) ^ 2 * ∑' j,
      (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j -
        populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2) ≤
      2 * ((σ / 4) / (σ / (m / 2) ^ 2)) * (σ / 4) ^ 2 := by
    have : (fun j => (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j -
        populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2) =
        fun j => (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D) j -
        populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D) j) ^ 2 := by
      funext j; ring
    rw [this]; exact hKLgap
  constructor
  · intro est hest
    exact stable_records_minimax (T + 1) _ _ _ _ (m / 2) σ (by positivity) hσ hφPs hφMs hψPs
      hψMs hbP hbM hψP0 hψM0 hrecP hrecM hKLgap est hest SP SM rad hsep
  · intro F Y _ _ R _ obs hobs est hest
    have hKL1 := stable_records_kl (T + 1) _ _ _ _ (m / 2) σ (by positivity) hσ hφPs hφMs hψPs
      hψMs hbP hbM hψP0 hψM0 hrecP hrecM hKLgap
    have hKL2 := stable_records_kl (T + 1) _ _ _ _ (m / 2) σ (by positivity) hσ hφMs hφPs hψMs
      hψPs hbM hbP hψM0 hψP0 hrecM hrecP hKLgap'
    rcases le_total SP SM with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hsep
      exact common_fundamental_price_minimax PP PM R obs hobs est hest SP SM rad hKL1 hsep
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hsep
      rw [max_comm]
      exact common_fundamental_price_minimax PM PP R obs hobs est hest SM SP rad hKL2 hsep

end Paper1Revision38
