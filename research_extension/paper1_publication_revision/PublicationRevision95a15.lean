import CurrentProofs.Paper1UnknownPrimitives
import PublicationRevision95a7

/-!
# Paper 1, Revision 95a15: Supplement Corollary S7.3 (unknown primitives)

The observer knows `r_c` and `Δ`, but neither the fundamental value `p*`, nor the impact `κ`, nor the persistence `a`.
Each of `N` resets gives noisy prices `p* + υ_t` for `t < T`, `T ≥ 2K + 2`, and one noisy pre-probe quote `p*`
(`priceRecord`). The estimator subtracts the quote, sets `κ̂ = υ̂_0`, solves the recursion of part (i) with `κ̂` alone,
applies Prony's method to the values at lags `1, …, 2K`, divides the weights by the rates and reads `a` from lag zero
(`fitImpact`, `fitKernel`, `fitShifted`, `fitWeight`, `fitPersistence`).
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision40 Paper1Revision41 Paper1Revision48 CurrentMM

section Identity

variable {K : ℕ}

/-- The kernel with the persistence absorbed at lag zero: `k̃_0 = k_0 + a/κ`, `k̃_m = k_m` for `m ≥ 1`. -/
noncomputable def absorbed (a κ : ℝ) (w r : Fin K → ℝ) (m : ℕ) : ℝ :=
  kernelTap Finset.univ w r m+if m = 0 then a/κ else 0

/-- **Corollary S7.3(i).** The response depends on `(a, κ, M)` only through `κ` and `k̃`, by the recursion without
persistence; and `k̃` is the kernel of the population with one more group, of memory rate zero and merged weight `a/κ`.
-/
theorem supp_S7_3_i (a κ : ℝ) (hκ : κ ≠ 0) (w r : Fin K → ℝ) (hr : ∀ i, r i < 1) :
    resetResponse a κ w r 0 = κ ∧
    (∀ t, resetResponse a κ w r (t+1) =
      κ*∑ m ∈ Finset.range (t+1), absorbed a κ w r m*resetResponse a κ w r (t-m)) ∧
    ∀ m, absorbed a κ w r m = ∑ i : Option (Fin K), (i.elim (a/κ) w)*(i.elim 0 r)^m := by
  refine ⟨resetResponse_zero _ _ _ _, fun t => ?_, fun m => ?_⟩
  · rw [resetResponse_step a κ w r hr]
    simp only [absorbed, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
      Nat.succ_pos, ↓reduceIte, Nat.sub_zero]
    field_simp; ring
  · rw [Fintype.sum_option]
    unfold absorbed kernelTap
    cases m <;> simp [add_comm]

/-- Two economies with the same response have the same `κ` and the same absorbed kernel, and conversely. -/
theorem response_iff_absorbed {K' : ℕ} (a κ a' κ' : ℝ) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (w r : Fin K → ℝ)
    (w' r' : Fin K' → ℝ)
    (hr : ∀ i, r i < 1) (hr' : ∀ i, r' i < 1) (n : ℕ) :
    (∀ t ≤ n, resetResponse a κ w r t = resetResponse a' κ' w' r' t) ↔
      κ = κ' ∧ ∀ m < n, absorbed a κ w r m = absorbed a' κ' w' r' m := by
  obtain ⟨h0, h1, -⟩ := supp_S7_3_i a κ hκ w r hr
  obtain ⟨h0', h1', -⟩ := supp_S7_3_i a' κ' hκ' w' r' hr'
  constructor
  · intro h
    have hk : κ = κ' := by rw [← h0, ← h0', h 0 (Nat.zero_le _)]
    subst hk
    refine ⟨rfl, fun m => ?_⟩
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h2 := h (m+1) hm
      rw [h1, h1', Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h0, h0'] at h2
      have h3 : ∑ j ∈ Finset.range m, absorbed a κ w r j*resetResponse a κ w r (m-j) =
          ∑ j ∈ Finset.range m, absorbed a' κ w' r' j*resetResponse a' κ w' r' (m-j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_range] at hj; rw [ih j hj (by omega), h (m-j) (by omega)]
      rw [h3] at h2
      have h4 := mul_left_cancel₀ hκ h2
      exact mul_right_cancel₀ hκ (by linarith)
  · rintro ⟨rfl, hm⟩ t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      rcases t with _ | t
      · rw [h0, h0']
      · rw [h1, h1']
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [hm j (by omega), ih (t-j) (by omega) (by omega)]

/-- **Corollary S7.3(ii).** The responses `υ_0, …, υ_{2K+1}` determine `κ`, `a` and the groups: `κ = υ_0`; the values
`k̃_0, …, k̃_{2K}` solve the recursion; `k̃_1, …, k̃_{2K}` are the moments of orders `0, …, 2K - 1` of `∑ w_i r_i
δ_{r_i}`; `a = κ (k̃_0 - ∑ w_i)`; and two economies with `K` increasing rates in `(0, 1)`, positive weights and the same
responses through lag `2K + 1` are the same. -/
theorem supp_S7_3_ii (a κ : ℝ) (hκ : κ ≠ 0) (w r : Fin K → ℝ) (hr : ∀ i, r i < 1) :
    κ = resetResponse a κ w r 0 ∧
    (∀ t, absorbed a κ w r t = deconv 0 (resetResponse a κ w r 0) (resetResponse a κ w r) t) ∧
    (∀ m, absorbed a κ w r (m+1) = ∑ i, w i*r i*r i^m) ∧ a = κ*(absorbed a κ w r 0-∑ i, w i) ∧
    ∀ (a' κ' : ℝ) (w' r' : Fin K → ℝ), κ' ≠ 0 → StrictMono r → StrictMono r' → (∀ i, 0 < r i) →
        (∀ i, 0 < r' i ∧ r' i < 1) →
      (∀ i, 0 < w i) → (∀ i, 0 < w' i) → (∀ t ≤ 2*K+1, resetResponse a κ w r t = resetResponse a' κ' w' r' t) →
      κ = κ' ∧ a = a' ∧ w = w' ∧ r = r' := by
  obtain ⟨h0, h1, -⟩ := supp_S7_3_i a κ hκ w r hr
  have hshift {w r : Fin K → ℝ} {a κ : ℝ} (m : ℕ) : absorbed a κ w r (m+1) = ∑ i, w i*r i*r i^m := by
    unfold absorbed kernelTap
    rw [ite_eq_right (Nat.succ_ne_zero m), add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hzero {w r : Fin K → ℝ} {a κ : ℝ} (hκ : κ ≠ 0) : a = κ*(absorbed a κ w r 0-∑ i, w i) := by
    unfold absorbed kernelTap; simp only [pow_zero, mul_one, ↓reduceIte]; field_simp; ring
  refine ⟨h0.symm, fun t => ?_, hshift, hzero hκ, ?_⟩
  · rw [h0]
    exact (p1_deconv_true 0 κ hκ (absorbed a κ w r) _ h0 (fun t => by rw [h1]; ring) t).symm
  · intro a' κ' w' r' hκ' hm hm' hr0 hr' hw hw' hres
    obtain ⟨hk, habs⟩ := (response_iff_absorbed a κ a' κ' hκ hκ' w r w' r' hr (fun i => (hr' i).2) (2*K+1)).mp hres
    have hmom : momentMap K (r, fun i => w i*r i) = momentMap K (r', fun i => w' i*r' i) := by
      funext m
      have := habs (m+1) (by omega)
      rw [hshift, hshift] at this
      exact this
    have hx := p1_ordered_representation_unique (r, fun i => w i*r i) (r', fun i => w' i*r' i) hm hm'
      (fun i => (mul_pos (hw i) (hr0 i)).ne') (fun i => (mul_pos (hw' i) (hr' i).1).ne') hmom
    obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ hx
    have e3 : w = w' := by
      funext i
      have h2 := congrFun e2 i
      rw [← e1] at h2
      exact mul_right_cancel₀ (hr0 i).ne' h2
    refine ⟨hk, ?_, e3, e1⟩
    rw [hzero (w := w) (r := r) (a := a) hκ, hzero (w := w') (r := r') (a := a') hκ', habs 0 (by omega), e3, hk]

end Identity

section Blocks

open MeasureTheory.Measure

/-- Independence under an image measure gives independence of the composed variables. -/
theorem iIndepFun_of_map {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {g : Ω → Ω'} (hg : Measurable g) {F : ι → Ω' → ℝ} (hF : ∀ i, Measurable (F i)) (h : iIndepFun F (P.map g)) :
    iIndepFun (fun i ω => F i (g ω)) P := by
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  change iIndepFun (fun i => F i ∘ g) P
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => (hF i).comp hg]
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hF).mp h
  rw [Measure.map_map (by fun_prop) hg] at h1
  refine h1.trans ?_
  congr 1; funext i; exact Measure.map_map (hF i) hg

/-- Functions of disjoint blocks of independent coordinates are independent: blocks by the first index. -/
theorem blocks_first {ι κ : Type*} (μ : ι → κ → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i, Measurable (φ i)) :
    iIndepFun (fun i (y : ι × κ → ℝ) => φ i fun j => y (i, j)) (Measure.infinitePi fun p : ι × κ => μ p.1 p.2) := by
  have hc := infinitePi_map_curry μ
  have h1 : iIndepFun (fun i (z : ι → κ → ℝ) => φ i (z i)) (Measure.infinitePi fun i => Measure.infinitePi (μ i)) :=
    iIndepFun_infinitePi hφ
  rw [← hc] at h1
  exact iIndepFun_of_map (MeasurableEquiv.measurable _) (fun i => (hφ i).comp (measurable_pi_apply i)) h1

/-- The same with blocks by the second index. -/
theorem blocks_second {ι κ : Type*} (μ : ι → κ → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] (φ : κ → (ι → ℝ) → ℝ)
    (hφ : ∀ j, Measurable (φ j)) :
    iIndepFun (fun j (y : ι × κ → ℝ) => φ j fun i => y (i, j)) (Measure.infinitePi fun p : ι × κ => μ p.1 p.2) := by
  have h1 := blocks_first (fun j i => μ i j) φ hφ
  have h2 := infinitePi_reindex (Prod.swap : κ × ι → ι × κ) Prod.swap_injective fun p => μ p.1 p.2
  rw [show (Measure.infinitePi fun p : κ × ι => μ p.2 p.1) =
    (Measure.infinitePi fun p : ι × κ => μ p.1 p.2).map fun y k => y (Prod.swap k) from h2.symm] at h1
  exact iIndepFun_of_map (by fun_prop) (fun j => (hφ j).comp (by fun_prop)) h1

end Blocks

section Estimator

/-- The kernel values with the impact estimated by the first response. -/
noncomputable def fitKernel (h : ℕ → ℝ) : ℕ → ℝ := deconv 0 (h 0) h

/-- Prony's method on the values at lags `1, …, 2K`: rescaled rates and the weights `w_i r_i`. -/
noncomputable def fitShifted (K : ℕ) (rc Δ : ℝ) (h : ℕ → ℝ) : PronyParam K :=
    pronyEstimate K rc Δ fun m => fitKernel h (m+1)

noncomputable def fitWeight (K : ℕ) (rc Δ : ℝ) (h : ℕ → ℝ) (i : Fin K) : ℝ :=
  (fitShifted K rc Δ h).2 i/(rc+Δ*(fitShifted K rc Δ h).1 i)

noncomputable def fitPersistence (K : ℕ) (rc Δ : ℝ) (h : ℕ → ℝ) : ℝ := h 0*(fitKernel h 0-∑ i, fitWeight K rc Δ h i)

/-- Scaling the response by the impact. -/
theorem deconv_scale (κ : ℝ) (hκ : κ ≠ 0) (h : ℕ → ℝ) (t : ℕ) : deconv 0 κ h t = deconv 0 1 (fun t => h t/κ) t/κ := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [p1_deconv_eq, p1_deconv_eq]
    have e : ∑ j ∈ Finset.range t, deconv 0 κ h j*h (t-j) =
        ∑ j ∈ Finset.range t, deconv 0 1 (fun t => h t/κ) j*(h (t-j)/κ) :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]; ring
    rw [e]; field_simp

set_option maxHeartbeats 1600000 in
/-- **The estimators from response errors.** Class `C`, memory rates at least `ε₀`, `κ ∈ [κ₁, κ₂]`, `a ∈ [0, ā]`: if
every response through lag `2K + 1` is known within `e` and `q = e Δ^{-(2K-1)} ≤ c₁`, then every weight, the persistence
and the impact are recovered with total error at most `L q`. -/
theorem unknown_from_taps {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ₁ κ₂ abar ε₀ : ℝ) (hκ₁ : 0 < κ₁) (hκ₁₂ : κ₁ ≤ κ₂)
    (habar : 0 ≤ abar) (hε : 0 < ε₀) :
    ∃ c₁ > 0, ∃ L > 0, ∀ rc Δ : ℝ, 0 < Δ → ε₀ ≤ rc-Δ → rc+Δ < 1 → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ κ ∈ Icc κ₁ κ₂, ∀ a ∈ Icc 0 abar, ∀ (h' : ℕ → ℝ) (e : ℝ), 0 ≤ e →
      (∀ t ≤ 2*K+1, |h' t-resetResponse a κ ω (fun i => rc+Δ*s i) t| ≤ e) → e*(Δ^(2*K-1))⁻¹ ≤ c₁ →
      ∀ i, |fitWeight K rc Δ h' i-ω i|+|fitPersistence K rc Δ h'-a|+|h' 0-κ| ≤ L*(e*(Δ^(2*K-1))⁻¹) := by
  have hωmax : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  set ε := min ε₀ 1 with hεd
  have hε0 : 0 < ε := lt_min hε one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨c₀, hc₀, L₀, hL₀, hdet⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box (C.ωmin*ε) C.ωmax
    (mul_pos C.ωmin_pos hε0) ((mul_le_of_le_one_right C.ωmin_pos.le hε1).trans C.ωle)
  have hKr : (0:ℝ) ≤ K := Nat.cast_nonneg K
  set A := abar+κ₂*(K*C.ωmax) with hAd
  have hA : 0 ≤ A := by positivity
  obtain ⟨B, hB0, hBnd⟩ := p1_response_bound 0 1 A hA (2*K+1)
  obtain ⟨Cd, hCd, hCp⟩ := p1_deconv_perturb 0 1 A B one_ne_zero hA hB0 (2*K+1) (2*K+1)
  set G := (2+2*B)/κ₁ with hGd
  have hG : 0 < G := by positivity
  set H := 2*Cd*G/κ₁+2*A/κ₁^2+1 with hHd
  have hH : 0 < H := by positivity
  set L₁ := L₀*(2^(2*K)*H) with hL₁d
  have hL₁ : 0 < L₁ := by positivity
  set L₂ := 2*L₁/ε+2*C.ωmax*L₁/ε with hL₂d
  have hL₂ : 0 < L₂ := by positivity
  set L₃ := A/κ₁+K*C.ωmax+H+K*L₂+κ₂*(H+K*L₂) with hL₃d
  have hL₃ : 0 < L₃ := by positivity
  refine ⟨min (min 1 (κ₁/2)) (min (1/G) (min (c₀/(2^(2*K)*H)) (ε/(2*L₁)))), by positivity, L₂+L₃+1, by positivity, ?_⟩
  intro rc Δ hΔ hlo hhi s hs ω hω κ hκ a ha h' e he0 hclose hq
  set q := e*(Δ^(2*K-1))⁻¹ with hqd
  obtain ⟨hq12, hq3⟩ := le_min_iff.mp hq
  obtain ⟨hq1, hq2⟩ := le_min_iff.mp hq12
  obtain ⟨hqG, hq4⟩ := le_min_iff.mp hq3
  obtain ⟨hqc, hqε⟩ := le_min_iff.mp hq4
  have hrc0 : 0 < rc := by linarith
  have hΔ1 : Δ ≤ 1 := by linarith
  have hDJ : 0 < Δ^(2*K-1) := pow_pos hΔ _
  have hq0 : 0 ≤ q := by positivity
  have heq : e ≤ q := le_mul_of_one_le_right he0 ((one_le_inv₀ hDJ).mpr (pow_le_one₀ hΔ.le hΔ1))
  have hκ0 : 0 < κ := hκ₁.trans_le hκ.1
  set r : Fin K → ℝ := fun i => rc+Δ*s i with hrd
  have hrb (i : Fin K) : ε ≤ r i ∧ r i < 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp (C.box s hs i)
    have h3 : ε ≤ ε₀ := min_le_left _ _
    simp only [hrd]; constructor <;> nlinarith
  set υ := resetResponse a κ ω r with hυ
  obtain ⟨hυ0, hυs, -⟩ := supp_S7_3_i a κ hκ0.ne' ω r fun i => (hrb i).2
  simp only [← hυ] at hυ0 hυs
  set D : ℕ → ℝ := fun m => κ*absorbed a κ ω r m with hDd
  have hωp (i : Fin K) : 0 < ω i := C.ωmin_pos.trans_le (hω i).1
  have hkb (m : ℕ) : 0 ≤ kernelTap Finset.univ ω r m ∧ kernelTap Finset.univ ω r m ≤ K*C.ωmax := by
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hωp i).le (pow_nonneg (hε0.le.trans (hrb i).1) _)
    · calc _ ≤ ∑ _i : Fin K, C.ωmax := Finset.sum_le_sum fun i _ =>
            (mul_le_of_le_one_right (hωp i).le (pow_le_one₀ (hε0.le.trans (hrb i).1) (hrb i).2.le)).trans (hω i).2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDb (m : ℕ) : |D m| ≤ A := by
    have e1 : D m = κ*kernelTap Finset.univ ω r m+if m = 0 then a else 0 := by
      simp only [hDd, absorbed]; split_ifs <;> field_simp
      ring
    have h1 : 0 ≤ κ*kernelTap Finset.univ ω r m := mul_nonneg hκ0.le (hkb m).1
    have h2 : κ*kernelTap Finset.univ ω r m ≤ κ₂*(K*C.ωmax) := mul_le_mul hκ.2 (hkb m).2 (hkb m).1 hκ₂.le
    rw [e1]; split_ifs
    · rw [abs_of_nonneg (by linarith [ha.1])]; linarith [ha.2]
    · rw [add_zero, abs_of_nonneg h1]; linarith
  set g : ℕ → ℝ := fun t => υ t/κ with hgd
  have hg0 : g 0 = 1 := by simp only [hgd, hυ0]; field_simp
  have hgs (t : ℕ) : g (t+1) = 0*g t+1*∑ m ∈ Finset.range (t+1), D m*g (t-m) := by
    simp only [hgd, hυs, hDd, Finset.mul_sum, Finset.sum_div, zero_mul, zero_add, one_mul]
    exact Finset.sum_congr rfl fun m _ => by field_simp
  have hgb := hBnd D g hg0 hgs hDb
  have hdecg := p1_deconv_true 0 1 one_ne_zero D g hg0 hgs
  -- the estimated impact
  have hκd : |h' 0-κ| ≤ e := by rw [← hυ0]; exact hclose 0 (Nat.zero_le _)
  set κh := h' 0 with hκh
  have hκh0 : κ₁/2 ≤ κh := by have := abs_le.mp hκd; linarith [hκ.1]
  have hκhp : 0 < κh := by linarith
  have hinv (x : ℝ) : |x/κh-x/κ| ≤ |x|/κ*(2*e/κ₁) := by
    rw [div_sub_div _ _ hκhp.ne' hκ0.ne', abs_div, abs_of_pos (mul_pos hκhp hκ0), show x*κ-κh*x = -(x*(κh-κ)) by ring,
      abs_neg, abs_mul, div_le_iff₀ (mul_pos hκhp hκ0)]
    have h1 : |x| * |κh-κ| ≤ |x| *e := mul_le_mul_of_nonneg_left hκd (abs_nonneg _)
    have h2 : |x| *e ≤ |x|/κ*(2*e/κ₁)*(κ₁/2*κ) := by apply le_of_eq; field_simp
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact mul_le_mul_of_nonneg_right hκh0 hκ0.le
  set gh : ℕ → ℝ := fun t => h' t/κh with hghd
  have hghb (t : ℕ) (ht : t ≤ 2*K+1) : |gh t-g t| ≤ G*e := by
    have h1 : |h' t/κh-υ t/κh| ≤ e/(κ₁/2) := by
      rw [← sub_div, abs_div, abs_of_pos hκhp]
      exact div_le_div₀ he0 (hclose t ht) (by positivity) hκh0
    have h2 := hinv (υ t)
    have h3 : |υ t|/κ ≤ B := by
      have := hgb t ht; simp only [hgd, abs_div, abs_of_pos hκ0] at this; exact this
    calc |gh t-g t| ≤ |h' t/κh-υ t/κh|+|υ t/κh-υ t/κ| := abs_sub_le _ _ _
      _ ≤ e/(κ₁/2)+B*(2*e/κ₁) := add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
      _ = G*e := by rw [hGd]; field_simp
  have hGe : G*e ≤ 1 := by
    rw [le_div_iff₀ hG] at hqG; nlinarith
  have hker (m : ℕ) (hm : m < 2*K+1) : |fitKernel h' m-absorbed a κ ω r m| ≤ H*e := by
    have h1 := hCp g gh (G*e) (by positivity) hGe hghb hgb (fun t _ => by rw [hdecg]; exact hDb t) m hm hm
    rw [hdecg] at h1
    have e1 : fitKernel h' m = deconv 0 1 gh m/κh := deconv_scale κh hκhp.ne' h' m
    have e2 : absorbed a κ ω r m = D m/κ := by simp only [hDd]; field_simp
    rw [e1, e2]
    have h2 : |deconv 0 1 gh m/κh-D m/κh| ≤ Cd*(G*e)/(κ₁/2) := by
      rw [← sub_div, abs_div, abs_of_pos hκhp]; exact div_le_div₀ (by positivity) h1 (by positivity) hκh0
    have h3 := hinv (D m)
    have h4 : |D m|/κ ≤ A/κ₁ := div_le_div₀ hA (hDb m) hκ₁ hκ.1
    calc _ ≤ |deconv 0 1 gh m/κh-D m/κh|+|D m/κh-D m/κ| := abs_sub_le _ _ _
      _ ≤ Cd*(G*e)/(κ₁/2)+A/κ₁*(2*e/κ₁) := add_le_add h2 (h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
      _ = (H-1)*e := by rw [hHd]; field_simp; ring
      _ ≤ H*e := by nlinarith
  -- Prony on the shifted kernel
  have hv (i : Fin K) : ω i*r i ∈ Icc (C.ωmin*ε) C.ωmax :=
    ⟨mul_le_mul (hω i).1 (hrb i).1 hε0.le (hωp i).le,
      (mul_le_of_le_one_right (hωp i).le (hrb i).2.le).trans (hω i).2⟩
  have hpr : PronyRecovers K rc Δ (fun m => fitKernel h' (m+1)) s (fun i => ω i*r i) (L₁*q) := by
    have h1 := hdet rc Δ (by rw [abs_of_pos hrc0]; linarith) hΔ (by rw [abs_of_pos hrc0]; linarith) s hs _ hv
      (fun m => fitKernel h' (m+1)) (H*e) (by positivity) (fun j hj => by
        have h2 := hker (j+1) (by omega)
        have h3 : absorbed a κ ω r (j+1) = atomTaps rc Δ s (fun i => ω i*r i) j := by
          unfold absorbed kernelTap atomTaps
          rw [ite_eq_right (Nat.succ_ne_zero j), add_zero]
          exact Finset.sum_congr rfl fun i _ => by simp only [hrd]; ring
        rw [← h3]; exact h2) (by
        rw [le_div_iff₀ (by positivity)] at hqc
        calc _ = q*(2^(2*K)*H) := by rw [hqd]; ring
          _ ≤ c₀ := hqc)
    have e1 : L₀*(2^(2*K)*(H*e)*(Δ^(2*K-1))⁻¹) = L₁*q := by rw [hL₁d, hqd]; ring
    rw [e1] at h1; exact h1
  have hx (i : Fin K) := pronyEstimate_close hpr i
  set x := fitShifted K rc Δ h' with hxd
  have hx1 (i : Fin K) : |x.1 i-s i| ≤ L₁*q := (hx i).1
  have hx2 (i : Fin K) : |x.2 i-ω i*r i| ≤ L₁*q := (hx i).2
  have hLq : L₁*q ≤ ε/2 := by
    rw [le_div_iff₀ (by positivity)] at hqε; linarith
  have hrh (i : Fin K) : |rc+Δ*x.1 i-r i| ≤ L₁*q ∧ ε/2 ≤ rc+Δ*x.1 i := by
    have h1 : |rc+Δ*x.1 i-r i| ≤ L₁*q := by
      rw [show rc+Δ*x.1 i-r i = Δ*(x.1 i-s i) by simp only [hrd]; ring, abs_mul, abs_of_pos hΔ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hΔ1).trans (hx1 i)
    refine ⟨h1, ?_⟩
    have := (abs_le.mp h1).1; linarith [(hrb i).1]
  have hw (i : Fin K) : |fitWeight K rc Δ h' i-ω i| ≤ L₂*q := by
    obtain ⟨h1, h2⟩ := hrh i
    have h3 : 0 < rc+Δ*x.1 i := by linarith
    have e1 : fitWeight K rc Δ h' i-ω i = ((x.2 i-ω i*r i)-ω i*(rc+Δ*x.1 i-r i))/(rc+Δ*x.1 i) := by
      unfold fitWeight; rw [← hxd]; field_simp; ring
    rw [e1, abs_div, abs_of_pos h3]
    calc _ ≤ (L₁*q+C.ωmax*(L₁*q))/(ε/2) := by
          refine div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add (hx2 i) ?_)) (by positivity) h2
          rw [abs_mul, abs_of_pos (hωp i)]
          exact mul_le_mul (hω i).2 h1 (abs_nonneg _) hωmax
      _ = L₂*q := by rw [hL₂d]; field_simp
  have hsumw : |∑ i, fitWeight K rc Δ h' i-∑ i, ω i| ≤ K*L₂*q := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, |fitWeight K rc Δ h' i-ω i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin K, L₂*q := Finset.sum_le_sum fun i _ => hw i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hapers : |fitPersistence K rc Δ h'-a| ≤ L₃*q := by
    have e0 : a = κ*(absorbed a κ ω r 0-∑ i, ω i) := by
      unfold absorbed kernelTap; simp only [pow_zero, mul_one, ↓reduceIte]; field_simp; ring
    have h1 := hker 0 (by omega)
    set z := fitKernel h' 0-∑ i, fitWeight K rc Δ h' i with hzd
    set y := absorbed a κ ω r 0-∑ i, ω i with hyd
    have h2 : |z-y| ≤ H*e+K*L₂*q := by
      rw [show z-y = (fitKernel h' 0-absorbed a κ ω r 0)-(∑ i, fitWeight K rc Δ h' i-∑ i, ω i) by rw [hzd, hyd]; ring]
      exact (abs_sub _ _).trans (add_le_add h1 hsumw)
    have h2' : |z-y| ≤ (H+K*L₂)*q := h2.trans (by nlinarith)
    have h3 : |y| ≤ A/κ₁+K*C.ωmax := by
      have h4 : |absorbed a κ ω r 0| ≤ A/κ₁ := by
        have e2 : absorbed a κ ω r 0 = D 0/κ := by simp only [hDd]; field_simp
        rw [e2, abs_div, abs_of_pos hκ0]; exact div_le_div₀ hA (hDb 0) hκ₁ hκ.1
      have h5 : |∑ i, ω i| ≤ K*C.ωmax := by
        have := hkb 0
        simp only [kernelTap, pow_zero, mul_one] at this
        rw [abs_of_nonneg this.1]; exact this.2
      exact (abs_sub _ _).trans (add_le_add h4 h5)
    have e1 : fitPersistence K rc Δ h'-a = (κh-κ)*z+κ*(z-y) := by
      unfold fitPersistence; rw [← hκh, ← hzd]; linear_combination -e0
    have h6 : |z| ≤ A/κ₁+K*C.ωmax+(H+K*L₂) := by
      have h7 : |z| ≤ |y|+|z-y| := by
        have := abs_add_le y (z-y); rwa [add_sub_cancel] at this
      have h8 : (H+K*L₂)*q ≤ H+K*L₂ := mul_le_of_le_one_right (by positivity) hq1
      linarith
    rw [e1]
    calc _ ≤ |(κh-κ)*z|+|κ*(z-y)| := abs_add_le _ _
      _ ≤ q*(A/κ₁+K*C.ωmax+(H+K*L₂))+κ₂*((H+K*L₂)*q) := by
          rw [abs_mul, abs_mul, abs_of_pos hκ0]
          exact add_le_add (mul_le_mul (hκd.trans heq) h6 (abs_nonneg _) hq0)
              (mul_le_mul hκ.2 h2' (abs_nonneg _) hκ₂.le)
      _ = L₃*q := by rw [hL₃d]; ring
  intro i
  have h9 := hw i
  have h10 : |h' 0-κ| ≤ 1*q := by rw [one_mul]; exact hκd.trans heq
  calc _ ≤ L₂*q+L₃*q+1*q := add_le_add (add_le_add h9 hapers) h10
    _ = _ := by ring

/-- **The record.** `N` independent resets, each with a pre-probe quote `p*` (`none`) and the prices `p* + υ_t`, `t < T`
(`some t`), all with independent `N(0, v)` errors. -/
noncomputable def priceRecord (N : ℕ) (T : ℕ∞) (pstar : ℝ) (υ : ℕ → ℝ) (v : ℝ≥0) :
    Measure (Fin N × Option {t : ℕ // (t:ℕ∞) < T} → ℝ) :=
  Measure.infinitePi fun p => gaussianReal (pstar+p.2.elim 0 fun t => υ t) v

instance (N : ℕ) (T : ℕ∞) (pstar : ℝ) (υ : ℕ → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (priceRecord N T pstar υ v) := by
  unfold priceRecord; infer_instance

/-- The averaged difference between the price at date `t` and the pre-probe quote. -/
noncomputable def quoteMean {N : ℕ} {T : ℕ∞} (y : Fin N × Option {t : ℕ // (t:ℕ∞) < T} → ℝ) (t : ℕ) : ℝ :=
  if h : (t:ℕ∞) < T then (∑ n, (y (n, some ⟨t, h⟩)-y (n, none)))/N else 0

/-- Each averaged difference misses by `2√(v L/N)` with probability at most `2e^{-L}`. -/
theorem quote_error (N : ℕ) (hN : 0 < N) (T : ℕ∞) (pstar : ℝ) (υ : ℕ → ℝ) (v : ℝ≥0) (hv : 0 < v) (t : ℕ)
    (ht : (t:ℕ∞) < T)
    (l : ℝ) (hl : 0 ≤ l) : (priceRecord N T pstar υ v).real
      {y | 2*Real.sqrt l*Real.sqrt v/Real.sqrt N ≤ |quoteMean y t-υ t|} ≤ 2*Real.exp (-l) := by
  set P := priceRecord N T pstar υ v with hP
  let X : Fin N × Option {t : ℕ // (t:ℕ∞) < T} → (Fin N × Option {t : ℕ // (t:ℕ∞) < T} → ℝ) → ℝ :=
    fun p y => y p-(pstar+p.2.elim 0 fun t => υ t)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (p : Fin N × Option {t : ℕ // (t:ℕ∞) < T}) (z : ℝ) =>
      z-(pstar+p.2.elim 0 fun t => υ t)) (by fun_prop)
  have hsub (p : Fin N × Option {t : ℕ // (t:ℕ∞) < T}) : HasSubgaussianMGF (X p) v P := by
    refine gaussian_noise_subgaussian _ _ v (by fun_prop) ?_
    have h1 : P.map (fun y => y p) = gaussianReal (pstar+p.2.elim 0 fun t => υ t) v :=
      Measure.infinitePi_map_eval (μ := fun p : Fin N × Option {t : ℕ // (t:ℕ∞) < T} =>
        gaussianReal (pstar+p.2.elim 0 fun t => υ t) v) p
    have h2 := gaussianReal_map_sub_const (μ := pstar+p.2.elim 0 fun t => υ t) (v := v) (pstar+p.2.elim 0 fun t => υ t)
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), sub_self] at h2
    exact h2
  let ξ : Fin N → (Fin N × Option {t : ℕ // (t:ℕ∞) < T} → ℝ) → ℝ := fun n y => X (n, some ⟨t, ht⟩) y-X (n, none) y
  have hξi : iIndepFun ξ P := by
    exact blocks_first (fun (_ : Fin N) (p : Option {t : ℕ // (t:ℕ∞) < T}) =>
      gaussianReal (pstar+p.elim 0 fun t => υ t) v)
      (fun _ z => (z (some ⟨t, ht⟩)-(pstar+υ t))-(z none-(pstar+0))) fun _ => by fun_prop
  have hξs (n : Fin N) : HasSubgaussianMGF (ξ n) (v+v) P :=
    (hsub _).sub_of_indepFun (hsub _) (hind.indepFun (by simp))
  have h := p1_mean_noise_tail P hN ξ (v+v) hξi hξs (ε := 2*Real.sqrt l*Real.sqrt v/Real.sqrt N) (by positivity)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hv' : (0:ℝ) < v := hv
  have e1 : -(N*(2*Real.sqrt l*Real.sqrt v/Real.sqrt N)^2)/(2*((v+v:ℝ≥0):ℝ)) = -l := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hl, Real.sq_sqrt hv'.le, Real.sq_sqrt hN'.le, NNReal.coe_add]
    field_simp; ring
  rw [e1] at h
  refine (measureReal_mono fun y hy => ?_).trans h
  refine le_trans (show 2*Real.sqrt l*Real.sqrt v/Real.sqrt N ≤ |quoteMean y t-υ t| from hy) (le_of_eq ?_)
  congr 1
  simp only [quoteMean, ht, ↓reduceDIte, ξ, X, Option.elim]
  have : ∑ n : Fin N, (y (n, some ⟨t, ht⟩)-(pstar+υ t)-(y (n, none)-(pstar+0))) =
      ∑ n : Fin N, (y (n, some ⟨t, ht⟩)-y (n, none))-N*υ t := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [this]; field_simp

/-- **Corollary S7.3(iii).** In the setting of Theorem S4.2 with depth `T ≥ 2K + 2` and a pre-probe quote, memory rates
at least `ε₀ > 0`, unknown `p*`, `κ ∈ [κ₁, κ₂]` and `a ∈ [0, ā]`: there are `c₀, C > 0`, free of `Δ`, such that if
`ε_N √(log(8K/β)) ≤ c₀`, the estimated weights, persistence and impact satisfy the displayed bound with probability at
least `1 - β`. -/
theorem supp_S7_3_iii {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ₁ κ₂ abar ε₀ : ℝ) (hκ₁ : 0 < κ₁) (hκ₁₂ : κ₁ ≤ κ₂)
    (habar : 0 ≤ abar) (hε : 0 < ε₀) :
    ∃ c₀ > 0, ∃ Cst > 0, ∀ rc Δ : ℝ, 0 < Δ → ε₀ ≤ rc-Δ → rc+Δ < 1 → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ κ ∈ Icc κ₁ κ₂, ∀ a ∈ Icc 0 abar, ∀ (pstar : ℝ) (N : ℕ) (T : ℕ∞) (v : ℝ≥0)
          (β : ℝ),
      0 < N → ((2*K+1:ℕ):ℕ∞) < T → 0 < v → 0 < β → β < 1 →
      Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹*Real.sqrt (Real.log (8*K/β)) ≤ c₀ →
      (priceRecord N T pstar (resetResponse a κ ω fun i => rc+Δ*s i) v).real {y | ¬ ∀ i,
        |fitWeight K rc Δ (quoteMean y) i-ω i|+|fitPersistence K rc Δ (quoteMean y)-a|+|quoteMean y 0-κ| ≤
          Cst*Real.sqrt (Real.log (8*K/β))*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹)} ≤ β := by
  obtain ⟨c₁, hc₁, L, hL, hdet⟩ := unknown_from_taps hK C κ₁ κ₂ abar ε₀ hκ₁ hκ₁₂ habar hε
  refine ⟨c₁/2, by positivity, 2*L, by positivity, ?_⟩
  intro rc Δ hΔ hlo hhi s hs ω hω κ hκ a ha pstar N T v β hN hT hv hβ hβ1 hsm
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 0 < Real.log (8*K/β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith)
  set l := Real.log (8*K/β) with hl
  set e := 2*Real.sqrt l*Real.sqrt v/Real.sqrt N with he
  have he0 : 0 ≤ e := by positivity
  have e1 : e*(Δ^(2*K-1))⁻¹ = 2*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹*Real.sqrt l) := by rw [he]; ring
  set P := priceRecord N T pstar (resetResponse a κ ω fun i => rc+Δ*s i) v with hPd
  have hPp : IsProbabilityMeasure P := by rw [hPd]; infer_instance
  have hbad : P.real (⋃ t ∈ Finset.range (2*K+2), {y | e ≤ |quoteMean y t-resetResponse a κ ω (fun i => rc+Δ*s i) t|})
      ≤ β := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _t ∈ Finset.range (2*K+2), 2*(β/(8*K)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have h1 := quote_error N hN T pstar (resetResponse a κ ω fun i => rc+Δ*s i) v hv t
            (lt_of_le_of_lt (by exact_mod_cast (by rw [Finset.mem_range] at ht; omega : t ≤ 2*K+1)) hT) l hlog.le
          refine h1.trans (le_of_eq ?_)
          rw [Real.exp_neg, hl, Real.exp_log (by positivity), inv_div]
      _ ≤ β := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
          rw [show (2*(K:ℝ)+2)*(2*(β/(8*K))) = β*((K+1)/(2*K)) by field_simp; ring]
          exact mul_le_of_le_one_right hβ.le (by rw [div_le_one (by positivity)]; linarith)
  refine (measureReal_mono (fun y hy => ?_) (measure_ne_top P _)).trans hbad
  by_contra hgood
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le, Finset.mem_range] at hgood
  refine hy fun i => ?_
  have h2 := hdet rc Δ hΔ hlo hhi s hs ω hω κ hκ a ha (quoteMean y) e he0 (fun t ht => (hgood t (by omega)).le)
    (by rw [e1]; linarith) i
  refine h2.trans (le_of_eq ?_)
  rw [e1]; ring

/-- **The sample size of Corollary S7.3.** For every accuracy and confidence, `N ≥ C' v Δ^{-(4K-2)}` experiments
suffice, the same order as with known primitives. -/
theorem supp_S7_3_count {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ₁ κ₂ abar ε₀ ε β : ℝ) (hκ₁ : 0 < κ₁) (hκ₁₂ : κ₁ ≤ κ₂)
    (habar : 0 ≤ abar) (hε₀ : 0 < ε₀) (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C' > 0, ∀ rc Δ : ℝ, 0 < Δ → ε₀ ≤ rc-Δ → rc+Δ < 1 → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ κ ∈ Icc κ₁ κ₂, ∀ a ∈ Icc 0 abar, ∀ (pstar : ℝ) (N : ℕ) (T : ℕ∞) (v : ℝ≥0),
      ((2*K+1:ℕ):ℕ∞) < T → 0 < v → C'*v*(Δ^(4*K-2))⁻¹ ≤ N →
      (priceRecord N T pstar (resetResponse a κ ω fun i => rc+Δ*s i) v).real {y | ¬ ∀ i,
        |fitWeight K rc Δ (quoteMean y) i-ω i|+|fitPersistence K rc Δ (quoteMean y)-a|+|quoteMean y 0-κ| ≤ ε} ≤ β := by
  obtain ⟨c₀, hc₀, Cst, hCst, h⟩ := supp_S7_3_iii hK C κ₁ κ₂ abar ε₀ hκ₁ hκ₁₂ habar hε₀
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlam0 : 0 < Real.sqrt (Real.log (8*K/β)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith))
  set lam := Real.sqrt (Real.log (8*K/β))
  set M := max (lam/c₀) (Cst*lam/ε) with hM
  have hM0 : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨M^2, by positivity, fun rc Δ hΔ hlo hhi s hs ω hω κ hκ a ha pstar N T v hT hv hN => ?_⟩
  have hv' : (0:ℝ) < v := hv
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have h2 := epsN_small hK hΔ hM0 hN hN0
  set εN := Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹
  have hεN0 : 0 ≤ εN := by positivity
  have h3 : lam/c₀*εN ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hεN0).trans h2
  have h4 : Cst*lam/ε*εN ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hεN0).trans h2
  have h5 : εN*lam ≤ c₀ := by rw [div_mul_eq_mul_div, div_le_one hc₀] at h3; linarith
  have h6 : Cst*lam*εN ≤ ε := by rwa [div_mul_eq_mul_div, div_le_one hε] at h4
  refine (measureReal_mono ?_).trans (h rc Δ hΔ hlo hhi s hs ω hω κ hκ a ha pstar N T v β hN0 hT hv hβ hβ1 h5)
  intro y hy hcon
  exact hy fun i => (hcon i).trans h6

end Estimator

end Paper1Revision95A
