import PublicationRevision95b5
import CurrentProofs.Paper1PartialDisclosureUpper

/-!
# Paper 1, Revision 95b6: partial disclosure (Online Supplement Theorem `thm:partial`, S5.5)

The economy has `M` tagged groups (weights `wt`, memories `rt`) and `K'` untagged groups (rescaled memories `s`,
weights `ω`). The record of one experiment is the price response and the flow responses of the tagged groups.

* `partial_deterministic`: subtract the estimated tagged part from the estimated kernel and apply Prony's method with
  `K'` nodes; the error is the error of the inputs times `Δ^{-(2K'-1)}`.
* `supp_S5_5_i`: the lower bound. `supp_S5_5_ii`: the printed procedure. `supp_S5_5_iii`: at most one untagged group.
* `supp_S5_5_count`: the least number of experiments is of order `Δ^{-(4K'-2)}` for `K' ≥ 2`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision41

/-- `real_le_of_imp` with a weaker bound. -/
theorem real_imp_trans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {p q : Ω → Prop} {α β : ℝ}
    (h : μ.real {x | ¬ q x} ≤ β) (hpq : ∀ x, q x → p x) (hβ : β ≤ α) : μ.real {x | ¬ p x} ≤ α :=
  (real_le_of_imp h hpq).trans hβ

section Model

variable {M K : ℕ}

/-- Price response of the economy with tagged groups `(wt, rt)` and untagged groups `(ω, r)`. -/
noncomputable def mixedPrice (a κ : ℝ) (wt rt : Fin M → ℝ) (ω r : Fin K → ℝ) : ℕ → ℝ :=
  priceResp a κ (Sum.elim wt ω) (Sum.elim rt r)

/-- Law of the record: prices at `T` dates and the flows of the tagged groups at `T'` dates, `N` experiments. -/
noncomputable def partialLaw (N T T' : ℕ) (a κ : ℝ) (wt rt : Fin M → ℝ) (ω r : Fin K → ℝ) (σ2 σf2 : ℝ≥0) :
    Measure (Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ) :=
  recordLaw N T T' (mixedPrice a κ wt rt ω r) (fun i => taggedFlowImpulse (wt i) (rt i) (mixedPrice a κ wt rt ω r)) σ2
      σf2

instance (N T T' : ℕ) (a κ : ℝ) (wt rt : Fin M → ℝ) (ω r : Fin K → ℝ) (σ2 σf2 : ℝ≥0) :
    IsProbabilityMeasure (partialLaw N T T' a κ wt rt ω r σ2 σf2) := by unfold partialLaw; infer_instance

theorem kern_elim (wt rt : Fin M → ℝ) (ω r : Fin K → ℝ) (j : ℕ) :
    kern (Sum.elim wt ω) (Sum.elim rt r) j = kern wt rt j+kern ω r j := by
  unfold kern; rw [Fintype.sum_sum_type]; rfl

/-- Estimated kernel taps: deconvolution of the averaged prices; the first response `κ` is known. -/
noncomputable def kHat {N T T' : ℕ} (a κ : ℝ) (x : Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ) : ℕ → ℝ :=
  deconv a κ fun t => if t = 0 then κ else if h : t < T then avg x (Sum.inl ⟨t, h⟩) else 0

/-- The residual kernel: the estimated kernel minus the estimated part of the tagged groups. -/
noncomputable def residual {N T T' : ℕ} (a κ : ℝ) (hT : 2 ≤ T) (hT' : 2 ≤ T')
    (x : Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ) (j : ℕ) : ℝ :=
  kHat a κ x j-∑ i, wHat hT hT' i x*(clampTo 0 1 (rHat hT hT' i x))^j

end Model

section Deterministic

/-- **Subtract, then Prony.** On a separated class of `K` untagged groups and for `M` tagged groups with weights of
modulus at most `vmax` and memories in `[0, 1]`: if the taps `0, …, 2K` are within `e` and the tagged weights and
memories within `Lt e`, with `e ≤ e₁ Δ^{2K-1}`, then Prony's method with `K` nodes applied to the residual kernel has a
solution, it is unique, and it is within `L e Δ^{-(2K-1)}` of the untagged groups. -/
theorem partial_deterministic {K : ℕ} (C : PronyClass K) (M : ℕ) (a κ vmax Lt : ℝ) (hκ : κ ≠ 0) (hv : 0 ≤ vmax)
    (hLt : 0 ≤ Lt) :
    ∃ e₁ > 0, ∃ L > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1-|rc| → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ wt rt : Fin M → ℝ, (∀ i, |wt i| ≤ vmax) → (∀ i, rt i ∈ Icc (0:ℝ) 1) →
      ∀ (h : ℕ → ℝ) (wt' rt' : Fin M → ℝ) (e : ℝ), 0 ≤ e → e ≤ e₁*Δ^(2*K-1) →
        (∀ t ≤ 2*K, |h t-mixedPrice a κ wt rt ω (rate rc Δ s) t| ≤ e) → (∀ i, |wt' i-wt i| ≤ Lt*e) →
        (∀ i, |rt' i-rt i| ≤ Lt*e) → (∀ i, |rt' i| ≤ 1) →
        PronyRecovers K rc Δ (fun j => deconv a κ h j-∑ i, wt' i*rt' i^j) s ω (L*(e*(Δ^(2*K-1))⁻¹)) := by
  obtain ⟨c₁, hc₁, L, hL, hdet⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box C.ωmin C.ωmax
    C.ωmin_pos C.ωle
  have hωM : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  set A : ℝ := M*vmax+K*C.ωmax with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨B, hB0, hBnd⟩ := p1_response_bound a κ A hA0 (2*K)
  obtain ⟨Cd, hCd0, hCd⟩ := p1_deconv_perturb a κ A B hκ hA0 hB0 (2*K) (2*K)
  set Cη : ℝ := Cd+M*(Lt+vmax*(2*K)*Lt) with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  set Q : ℝ := 2^(2*K)*(Cη+1) with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨min 1 (c₁/Q), by positivity, L*Q, by positivity, ?_⟩
  intro rc Δ hrc hΔ hΔ1 s hs ω hω wt rt hwt hrt h wt' rt' e he0 he hh hw' hr' hr1
  have hΔle : Δ ≤ 1 := hΔ1.trans (by linarith [abs_nonneg rc])
  set D : ℝ := Δ^(2*K-1) with hD
  have hD0 : 0 < D := pow_pos hΔ _
  have hD1 : D ≤ 1 := pow_le_one₀ hΔ.le hΔle
  have he1 : e ≤ 1 := he.trans (by
    calc min 1 (c₁/Q)*D ≤ 1*1 := mul_le_mul (min_le_left _ _) hD1 hD0.le zero_le_one
      _ = 1 := one_mul 1)
  have hl := priceResp_loop a κ (Sum.elim wt ω) (Sum.elim rt (rate rc Δ s))
  set k := kern (Sum.elim wt ω) (Sum.elim rt (rate rc Δ s)) with hk
  have hkA (j : ℕ) : |k j| ≤ A := by
    rw [hk, kern_elim]
    refine (abs_add_le _ _).trans (add_le_add ?_ (kern_abs_le C hΔ hΔ1 hs hω j))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ i, |wt i*rt i^j|) ≤ ∑ _i : Fin M, vmax := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (hrt i).1 j)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hrt i).1 (hrt i).2) |>.trans (hwt i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := p1_deconv_true a κ hκ _ _ hl.1 hl.2
  have hkd (j : ℕ) (hj : j < 2*K) : |deconv a κ h j-k j| ≤ Cd*e := by
    have := hCd (priceResp a κ (Sum.elim wt ω) (Sum.elim rt (rate rc Δ s))) h e he0 he1 hh (hBnd _ _ hl.1 hl.2 hkA)
      (fun t _ => by rw [hd]; exact hkA t) j hj hj
    rwa [hd] at this
  have hres := p1_residual_kernel_close (K := K) wt rt wt' rt' vmax hwt
    (fun i => by rw [abs_of_nonneg (hrt i).1]; exact (hrt i).2) hr1 (atomTaps rc Δ s ω) k (deconv a κ h)
    (fun j => by rw [hk, kern_elim]; rfl) (Cd*e) (Lt*e) (Lt*e) (by positivity) hkd hw' hr'
  have hη : Cd*e+M*(Lt*e+vmax*(2*K)*(Lt*e)) = Cη*e := by rw [hCη]; ring
  rw [hη] at hres
  have hδ : 2^(2*K)*(Cη*e)*D⁻¹ ≤ Q*(e*D⁻¹) := by
    have : 0 ≤ 2^(2*K)*(e*D⁻¹) := by positivity
    rw [hQ]; nlinarith
  have hδ1 : Q*(e*D⁻¹) ≤ c₁ := by
    have h1 : e*D⁻¹ ≤ c₁/Q := by
      rw [mul_inv_le_iff₀ hD0]
      exact he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
    calc Q*(e*D⁻¹) ≤ Q*(c₁/Q) := mul_le_mul_of_nonneg_left h1 hQ0.le
      _ = c₁ := by field_simp
  obtain ⟨hex, hun⟩ := hdet rc Δ hrc hΔ hΔ1 s hs ω hω _ (Cη*e) (by positivity) hres (hδ.trans hδ1)
  refine ⟨hex, fun x hx1 hx2 hx3 i => ?_⟩
  have h3 := hun x hx1 hx2 hx3 i
  have h4 : L*(2^(2*K)*(Cη*e)*D⁻¹) ≤ L*Q*(e*D⁻¹) := by
    rw [mul_assoc L Q]; exact mul_le_mul_of_nonneg_left hδ hL.le
  exact ⟨h3.1.trans h4, h3.2.trans h4⟩

end Deterministic

section Event

variable {M K : ℕ}

/-- The averages used by the procedure are all within `e`: prices at dates `0, …, n`, flows at dates `0, 1`. -/
def GoodAverages {N T T' : ℕ} (n : ℕ) (hn : n < T) (hT' : 2 ≤ T') (υ : ℕ → ℝ) (f : Fin M → ℕ → ℝ) (e : ℝ)
    (x : Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ) : Prop :=
  (∀ t : Fin (n+1), |avg x (Sum.inl ⟨t, by omega⟩)-υ t| < e) ∧
    ∀ i, ∀ j : Fin 2, |avg x (Sum.inr (i, ⟨j, by omega⟩))-f i j| < e

theorem goodAverages_prob {N T T' : ℕ} (hN : 0 < N) (n : ℕ) (hn : n < T) (hT' : 2 ≤ T') (υ : ℕ → ℝ) (f : Fin M → ℕ → ℝ)
    (σ2 σf2 V : ℝ≥0) (hσ : σ2 ≤ V) (hσf : σf2 ≤ V) (e : ℝ) (he : 0 ≤ e) :
    (recordLaw N T T' υ f σ2 σf2).real {x | ¬ GoodAverages n hn hT' υ f e x} ≤
      ((n:ℝ)+1+M*2)*(2*Real.exp (-(N*e^2)/(2*V))) := by
  classical
  let c : Fin (n+1) ⊕ Fin M × Fin 2 → Fin T ⊕ Fin M × Fin T' :=
    Sum.map (fun i => ⟨i, by omega⟩) (Prod.map id fun i => ⟨i, by omega⟩)
  have hun := avg_union hN (recordMean T T' υ f) (recordVar (Fin M) T T' σ2 σf2) V
    (by rintro (t | ⟨q, t⟩)
        · exact hσ
        · exact hσf) Finset.univ c e he
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hun
  push_cast at hun
  refine real_le_of_imp hun fun x hgood => ?_
  exact ⟨fun t => hgood (Sum.inl t) (Finset.mem_univ _), fun i j => hgood (Sum.inr (i, j)) (Finset.mem_univ _)⟩

/-- A bound on the ratio of the first two prices. -/
theorem mixed_ratio {a κ vmax ωmax : ℝ} (hκ : 0 < κ) (wt rt : Fin M → ℝ) (ω r : Fin K → ℝ) (hwt : ∀ i, |wt i| ≤ vmax)
    (hω : ∀ i, |ω i| ≤ ωmax) :
    |mixedPrice a κ wt rt ω r 1| ≤ (|a|+κ*(M*vmax+K*ωmax))*mixedPrice a κ wt rt ω r 0 := by
  unfold mixedPrice
  rw [priceResp_one, (priceResp_loop _ _ _ _).1, abs_mul, abs_of_pos hκ, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hκ.le
  rw [abs_mul, abs_of_pos hκ, Fintype.sum_sum_type]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hκ.le
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hwt i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hω i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- On the good event the tagged weights and memories are within `L e`. -/
theorem good_tags {N T T' : ℕ} {n : ℕ} (hn : n < T) (hn1 : 1 ≤ n) (hT : 2 ≤ T) (hT' : 2 ≤ T') {κ vmin vmax U e : ℝ}
    (hκ : 0 < κ) (hvmin : 0 < vmin) (he1 : e ≤ κ/2) (he2 : e ≤ κ*vmin/2) (υ : ℕ → ℝ) (hυ0 : υ 0 = κ)
    (hυ1 : |υ 1| ≤ U*υ 0) (wt rt : Fin M → ℝ) (hwt : ∀ i, wt i ∈ Icc vmin vmax) (hrt : ∀ i, rt i ∈ Icc (0:ℝ) 1)
    {x : Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ}
    (hx : GoodAverages n hn hT' υ (fun i => taggedFlowImpulse (wt i) (rt i) υ) e x) (i : Fin M) :
    |wHat hT hT' i x-wt i| ≤ tagLip κ vmin vmax U*e ∧ |rHat hT hT' i x-rt i| ≤ tagLip κ vmin vmax U*e := by
  have a0 := hx.1 ⟨0, by omega⟩; have a1 := hx.1 ⟨1, by omega⟩; have f0 := hx.2 i 0; have f1 := hx.2 i 1
  simp only [Fin.val_zero, Fin.val_one] at a0 a1 f0 f1
  rw [flow_zero] at f0
  rw [flow_one] at f1
  exact tag_inversion hκ hυ0.ge hvmin (hwt i) (hrt i) hυ1 he1 he2 a0.le a1.le f0.le f1.le

end Event

section Upper

variable {M K : ℕ}

/-- **Theorem S5.5(ii), the printed procedure.** `M` tagged groups with weights in `[v_min, v_max]` and memories in
`[0, 1]`; untagged groups in a separated class with `K' = K ≥ 1` nodes. Estimate every tagged group from the averages
of its first two flows and of the first two prices, subtract its contribution from the kernel estimated from the prices
at dates `1, …, 2K'`, and apply Prony's method with `K'` nodes to the residual. For every accuracy `ε` and level `α`
there is `C`, free of the spacing and of the numbers of dates, such that from `N ≥ C Δ^{-(4K'-2)}` experiments, with
probability at least `1 - α`: every tagged weight is within `ε`, Prony's method has a solution, and all its
weights (and rescaled memories) are within `ε` of those of the untagged groups. -/
theorem supp_S5_5_ii (hK : 1 ≤ K) (C : PronyClass K) (a κ vmin vmax rc Δm : ℝ) (hκ : 0 < κ) (hvmin : 0 < vmin)
    (hvle : vmin ≤ vmax) (hΔm : Δm ≤ 1-|rc|) (hrc : |rc| < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α : ℝ) (hε : 0 < ε)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ A > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ (T T' : ℕ) (hT : 2*K+1 ≤ T) (hT' : 2 ≤ T') (N : ℕ), A/Δ^(4*K-2) ≤ N →
      ∀ s ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ wt rt : Fin M → ℝ, (∀ i, wt i ∈ Icc vmin vmax) →
      (∀ i, rt i ∈ Icc (0:ℝ) 1) →
      (partialLaw N T T' a κ wt rt ω (rate rc Δ s) σ2 σf2).real
        {x | ¬ ((∀ i, |wHat (by omega) hT' i x-wt i| ≤ ε) ∧
          PronyRecovers K rc Δ (residual a κ (by omega) hT' x) s ω ε)} ≤ α := by
  have hv0 : 0 ≤ vmax := hvmin.le.trans hvle
  have hωM : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  set U : ℝ := |a|+κ*(M*vmax+K*C.ωmax) with hU
  have hU0 : 0 ≤ U := by positivity
  set Lt := tagLip κ vmin vmax U with hLt
  have hLt0 : 0 < Lt := tagLip_pos hκ hvmin hv0 hU0
  obtain ⟨e₁, he₁, L, hL, hdet⟩ := partial_deterministic C M a κ vmax Lt hκ.ne' hv0 hLt0.le
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  set e₀ : ℝ := min (min (κ/2) (κ*vmin/2)) (min e₁ (min (ε/L) (ε/Lt))) with he₀
  have he₀0 : 0 < e₀ := by positivity
  set m : ℝ := ((2*K : ℕ):ℝ)+1+M*2 with hm
  have hm0 : 0 < m := by positivity
  have hm1 : 1 ≤ m := by
    have h1 : (0:ℝ) ≤ ((2*K : ℕ):ℝ) := Nat.cast_nonneg _
    have h2 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg _
    rw [hm]; linarith
  have hℓ0 : 0 < Real.log (2*m/α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  refine ⟨2*V*Real.log (2*m/α)/e₀^2, by positivity, ?_⟩
  intro Δ hΔ hΔ1 T T' hT hT' N hN s hs ω hω wt rt hwt hrt
  have hΔle : Δ ≤ 1 := (hΔ1.trans hΔm).trans (by linarith [abs_nonneg rc])
  set D : ℝ := Δ^(2*K-1) with hD
  have hD0 : 0 < D := pow_pos hΔ _
  have hD1 : D ≤ 1 := pow_le_one₀ hΔ.le hΔle
  have hD2 : D^2 = Δ^(4*K-2) := by rw [hD, ← pow_mul]; congr 1; omega
  set e : ℝ := e₀*D with he
  have he0 : 0 < e := by positivity
  have hee : e ≤ e₀ := mul_le_of_le_one_right he₀0.le hD1
  have b1 : e₀ ≤ κ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : e₀ ≤ κ*vmin/2 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : e₀ ≤ e₁ := (min_le_right _ _).trans (min_le_left _ _)
  have b4 : e₀ ≤ ε/L := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have b5 : e₀ ≤ ε/Lt := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hp := goodAverages_prob (M := M) (T := T) (T' := T') (by exact_mod_cast hNr : 0 < N) (2*K) (by omega) hT'
    (mixedPrice a κ wt rt ω (rate rc Δ s))
    (fun i => taggedFlowImpulse (wt i) (rt i) (mixedPrice a κ wt rt ω (rate rc Δ s))) σ2 σf2 V (le_max_left _ _)
    (le_max_right _ _) e he0.le
  refine real_imp_trans hp (fun x hgood => ?_) ?_
  · have hwtb (i : Fin M) : |wt i| ≤ vmax := by rw [abs_of_nonneg (hvmin.le.trans (hwt i).1)]; exact (hwt i).2
    have hωb (i : Fin K) : |ω i| ≤ C.ωmax := by rw [abs_of_nonneg (C.ωmin_pos.le.trans (hω i).1)]; exact (hω i).2
    have htag := good_tags (by omega) (by omega) (by omega : 2 ≤ T) hT' hκ hvmin (hee.trans b1) (hee.trans b2) _
      (priceResp_loop _ _ _ _).1 (mixed_ratio (a := a) hκ wt rt ω (rate rc Δ s) hwtb hωb) wt rt hwt hrt hgood
    refine ⟨fun i => (htag i).1.trans ?_, ?_⟩
    · calc Lt*e ≤ Lt*(ε/Lt) := mul_le_mul_of_nonneg_left (hee.trans b5) hLt0.le
        _ = ε := by field_simp
    · have hrec := hdet rc Δ hrc hΔ (hΔ1.trans hΔm) s hs ω hω wt rt hwtb hrt
        (fun t => if t = 0 then κ else if h : t < T then avg x (Sum.inl ⟨t, h⟩) else 0)
        (fun i => wHat (by omega) hT' i x)
        (fun i => clampTo 0 1 (rHat (by omega) hT' i x)) e he0.le (mul_le_mul_of_nonneg_right b3 hD0.le)
        (fun t ht => by
          by_cases h0 : t = 0
          · subst h0
            simp only [ite_true]
            rw [show mixedPrice a κ wt rt ω (rate rc Δ s) 0 = κ from (priceResp_loop _ _ _ _).1, sub_self, abs_zero]
            exact he0.le
          · simp only [h0, ite_false, show t < T by omega, dite_true]
            exact (hgood.1 ⟨t, by omega⟩).le) (fun i => (htag i).1)
        (fun i => (clampTo_close (hrt i) _).trans (htag i).2)
        (fun i => by
          have := clampTo_mem (zero_le_one (α := ℝ)) (rHat (by omega : 2 ≤ T) hT' i x)
          rw [abs_of_nonneg this.1]; exact this.2)
      refine Paper1Revision41.pronyRecovers_mono hrec ?_
      calc L*(e*D⁻¹) = L*e₀ := by rw [he]; field_simp
        _ ≤ L*(ε/L) := mul_le_mul_of_nonneg_left b4 hL.le
        _ = ε := by field_simp
  · rw [← hm, neg_div]
    refine tail_small hm0 hα ?_
    rw [le_div_iff₀ (by positivity), he, mul_pow, hD2]
    rw [div_div, div_le_iff₀ (by positivity)] at hN
    linarith

end Upper

section Classes

variable {M K : ℕ}

/-- The class of Theorem S5.5 at spacing `Δ`: `M` tagged groups with weights in `[v_min, v_max]` and memories in
`[0, r̄]`, untagged groups in the separated class `C` at memories `r_c + Δ s_i`; the target lists the weights of all
groups, tagged first. -/
def partialClass (M : ℕ) (C : PronyClass K) (a κ vmin vmax rbar rc Δ : ℝ) : Set (Member (Fin M) (M+K)) :=
  {p | ∃ wt rt : Fin M → ℝ, ∃ s ∈ C.S, ∃ ω : Fin K → ℝ, (∀ i, wt i ∈ Icc vmin vmax) ∧ (∀ i, rt i ∈ Icc 0 rbar) ∧
    (∀ i, ω i ∈ Icc C.ωmin C.ωmax) ∧ p = ⟨mixedPrice a κ wt rt ω (rate rc Δ s),
      fun i => taggedFlowImpulse (wt i) (rt i) (mixedPrice a κ wt rt ω (rate rc Δ s)), Fin.append wt ω⟩}

theorem append_close (u u' : Fin M → ℝ) (v v' : Fin K → ℝ) (ε : ℝ) (h : ∀ i, |u i-u' i| ≤ ε) (h' : ∀ i, |v i-v' i| ≤ ε)
    (i : Fin (M+K)) : |Fin.append u v i-Fin.append u' v' i| ≤ ε := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]; exact h i
  · rw [Fin.append_right, Fin.append_right]; exact h' i

/-- **At most `K'` untagged groups, a measurable procedure.** As `supp_S5_5_ii`, for all weights at once, with a
measurable procedure: choose a member of the class whose predicted averages are close to the observed ones. -/
theorem partial_recovers (hK : 1 ≤ K) (C : PronyClass K) (a κ vmin vmax rbar rc Δm : ℝ) (hκ : 0 < κ) (hvmin : 0 < vmin)
    (hvle : vmin ≤ vmax) (hrbar : rbar ≤ 1) (hΔm : Δm ≤ 1-|rc|) (hrc : |rc| < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) (hα1 : α < 1) :
    ∃ A > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' → ∀ N : ℕ, A/Δ^(4*K-2) ≤ N →
      Recovers N T T' σ2 σf2 ε α (partialClass M C a κ vmin vmax rbar rc Δ) := by
  classical
  have hv0 : 0 ≤ vmax := hvmin.le.trans hvle
  have hωM : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  set U : ℝ := |a|+κ*(M*vmax+K*C.ωmax) with hU
  have hU0 : 0 ≤ U := by positivity
  set Lt := tagLip κ vmin vmax U with hLt
  have hLt0 : 0 < Lt := tagLip_pos hκ hvmin hv0 hU0
  obtain ⟨e₁, he₁, L, hL, hdet⟩ := partial_deterministic C M a κ vmax Lt hκ.ne' hv0 hLt0.le
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  set e₀ : ℝ := min (min (κ/2) (κ*vmin/2)) (min e₁ (min (ε/L) (ε/Lt)))/2 with he₀
  have he₀0 : 0 < e₀ := by positivity
  set m : ℝ := ((2*K : ℕ):ℝ)+1+M*2 with hm
  have hm0 : 0 < m := by positivity
  have hm1 : 1 ≤ m := by
    have h1 : (0:ℝ) ≤ ((2*K : ℕ):ℝ) := Nat.cast_nonneg _
    have h2 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg _
    rw [hm]; linarith
  have hℓ0 : 0 < Real.log (2*m/α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  refine ⟨2*V*Real.log (2*m/α)/e₀^2, by positivity, ?_⟩
  intro Δ hΔ hΔ1 T T' hT hT' N hN
  have hΔle : Δ ≤ 1 := (hΔ1.trans hΔm).trans (by linarith [abs_nonneg rc])
  set D : ℝ := Δ^(2*K-1) with hD
  have hD0 : 0 < D := pow_pos hΔ _
  have hD1 : D ≤ 1 := pow_le_one₀ hΔ.le hΔle
  have hD2 : D^2 = Δ^(4*K-2) := by rw [hD, ← pow_mul]; congr 1; omega
  set e : ℝ := e₀*D with he
  have he0 : 0 < e := by positivity
  have hee : 2*e ≤ 2*e₀ := by nlinarith
  have b1 : 2*e₀ ≤ κ/2 := by
    rw [he₀, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : 2*e₀ ≤ κ*vmin/2 := by
    rw [he₀, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : 2*e₀ ≤ e₁ := by
    rw [he₀, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b4 : 2*e₀ ≤ ε/L := by
    rw [he₀, mul_div_cancel₀ _ two_ne_zero]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have b5 : 2*e₀ ≤ ε/Lt := by
    rw [he₀, mul_div_cancel₀ _ two_ne_zero]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  -- predictions: prices at dates `0, …, 2K`, then flows at dates `0, 1`
  let I := Fin (2*K+1) ⊕ Fin M × Fin 2
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let pred : Member (Fin M) (M+K) → I → ℝ := fun p => Sum.elim (fun t => p.price t) fun q => p.flow q.1 q.2
  let data : (Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ) → I → ℝ := fun x =>
    Sum.elim (fun t => avg x (Sum.inl ⟨t, by omega⟩)) fun q => avg x (Sum.inr (q.1, ⟨q.2, by omega⟩))
  obtain ⟨est, hest, hsel⟩ := exists_selector (partialClass M C a κ vmin vmax rbar rc Δ)
    (fun p k => pred p (eI.symm k)) (fun p => p.target) (fun x k => data x (eI.symm k))
    (Measurable.of_eval fun k => by
      rcases h : eI.symm k with t | q
      · simp only [data, Sum.elim_inl]; exact measurable_avg _
      · simp only [data, Sum.elim_inr]; exact measurable_avg _) e
  refine ⟨est, hest, ?_⟩
  intro p hp
  have hprob := goodAverages_prob (M := M) (T := T) (T' := T') (by exact_mod_cast hNr : 0 < N) (2*K) (by omega) hT'
    p.price p.flow σ2 σf2 V (le_max_left _ _) (le_max_right _ _) e he0.le
  refine real_imp_trans hprob (fun x hgood => ?_) ?_
  swap
  · rw [← hm, neg_div]
    refine tail_small hm0 hα ?_
    rw [le_div_iff₀ (by positivity), he, mul_pow, hD2]
    rw [div_div, div_le_iff₀ (by positivity)] at hN
    linarith
  have hd : dist (fun k => data x (eI.symm k)) (fun k => pred p (eI.symm k)) < e :=
    (dist_pi_lt_iff he0).mpr fun k => by
      rw [Real.dist_eq]
      rcases h : eI.symm k with t | q
      · exact hgood.1 t
      · exact hgood.2 q.1 q.2
  obtain ⟨p', hp', hpd, hpe⟩ := hsel x ⟨p, hp, hd⟩
  have hcl (z : I) : |pred p' z-pred p z| ≤ 2*e := by
    have h1 := (dist_pi_lt_iff he0).mp hpd (eI z)
    have h2 := (dist_pi_lt_iff he0).mp hd (eI z)
    rw [Real.dist_eq, Equiv.symm_apply_apply] at h1 h2
    have h3 := abs_sub_le (pred p' z) (data x z) (pred p z)
    rw [abs_sub_comm (pred p' z) (data x z)] at h3
    linarith
  obtain ⟨wt, rt, s, hs, ω, hwt, hrt, hω, rfl⟩ := hp
  obtain ⟨wt', rt', s', hs', ω', hwt', hrt', hω', rfl⟩ := hp'
  set υ := mixedPrice a κ wt rt ω (rate rc Δ s) with hυ
  set υ' := mixedPrice a κ wt' rt' ω' (rate rc Δ s') with hυ'
  have hwtb (i : Fin M) : |wt i| ≤ vmax := by rw [abs_of_nonneg (hvmin.le.trans (hwt i).1)]; exact (hwt i).2
  have hωb (i : Fin K) : |ω i| ≤ C.ωmax := by rw [abs_of_nonneg (C.ωmin_pos.le.trans (hω i).1)]; exact (hω i).2
  have q0 : υ 0 = κ := (priceResp_loop _ _ _ _).1
  have q0' : υ' 0 = κ := (priceResp_loop _ _ _ _).1
  have hr01 (i : Fin M) : rt i ∈ Icc (0:ℝ) 1 := ⟨(hrt i).1, (hrt i).2.trans hrbar⟩
  -- the tagged groups of the two members are close: invert the predictions of the chosen member
  have htag (i : Fin M) : |wt' i-wt i| ≤ Lt*(2*e) ∧ |rt' i-rt i| ≤ Lt*(2*e) := by
    have g0 := hcl (Sum.inl ⟨0, by omega⟩)
    have g1 := hcl (Sum.inl ⟨1, by omega⟩)
    have f0 := hcl (Sum.inr (i, 0))
    have f1 := hcl (Sum.inr (i, 1))
    simp only [pred, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one] at g0 g1 f0 f1
    rw [flow_zero, flow_zero] at f0
    rw [flow_one, flow_one] at f1
    have h := tag_inversion (A₀ := υ' 0) (A₁ := υ' 1) (F₀ := wt' i*υ' 0) (F₁ := wt' i*(rt' i*υ' 0+υ' 1)) hκ q0.ge hvmin
      (hwt i) (hr01 i) (mixed_ratio (a := a) hκ wt rt ω (rate rc Δ s) hwtb hωb) (hee.trans b1) (hee.trans b2) g0 g1 f0
      f1
    have hwne : wt' i ≠ 0 := (hvmin.trans_le (hwt' i).1).ne'
    have e1 : wt' i*υ' 0/υ' 0 = wt' i := by rw [q0']; field_simp
    have e2 : wt' i*(rt' i*υ' 0+υ' 1)/(wt' i*υ' 0)-υ' 1/υ' 0 = rt' i := by rw [q0']; field_simp; ring
    rw [e1, e2] at h
    exact h
  have hrec := hdet rc Δ hrc hΔ (hΔ1.trans hΔm) s hs ω hω wt rt hwtb hr01 υ' wt' rt' (2*e) (by positivity)
    (by rw [he, ← mul_assoc]; exact mul_le_mul_of_nonneg_right b3 hD0.le)
    (fun t ht => by simpa [pred] using hcl (Sum.inl ⟨t, by omega⟩)) (fun i => (htag i).1) (fun i => (htag i).2)
    (fun i => by rw [abs_of_nonneg (hrt' i).1]; exact (hrt' i).2.trans hrbar)
  -- the residual of the chosen member is its own untagged kernel
  have hres : (fun j => deconv a κ υ' j-∑ i, wt' i*rt' i^j) = atomTaps rc Δ s' ω' := by
    funext j
    have hl := priceResp_loop a κ (Sum.elim wt' ω') (Sum.elim rt' (rate rc Δ s'))
    rw [show deconv a κ υ' j = _ from p1_deconv_true a κ hκ.ne' _ _ hl.1 hl.2 j, kern_elim]
    show (∑ i, wt' i*rt' i^j)+_-_ = _
    rw [add_sub_cancel_left]; rfl
  rw [hres] at hrec
  have hmono : StrictMono s' := fun i j hij => by have := C.sep s' hs' i j hij; linarith [C.γpos]
  have hunt := hrec.2 (s', ω') hmono (fun i => (C.ωmin_pos.trans_le (hω' i).1).ne')
    (kernel_centring_true rc Δ hΔ.ne' s' ω').symm
  intro i
  have h4 : est x i = Fin.append wt' ω' i := congrFun hpe i
  rw [h4]
  refine append_close wt' wt ω' ω ε (fun i => (htag i).1.trans ?_) (fun i => (hunt i).2.trans ?_) i
  · calc Lt*(2*e) ≤ Lt*(ε/Lt) := mul_le_mul_of_nonneg_left (hee.trans b5) hLt0.le
      _ = ε := by field_simp
  · calc L*(2*e*D⁻¹) = L*(2*e₀) := by rw [he]; field_simp
      _ ≤ L*(ε/L) := mul_le_mul_of_nonneg_left b4 hL.le
      _ = ε := by field_simp

end Classes

section LowerBound

variable {M K : ℕ}

/-- **Theorem S5.5(i).** `K' = K ≥ 2` untagged groups. For every set of tagged groups with nonnegative weights `wt` and
memories `r_c + Δ st_i`, `|st_i| ≤ 1`, common to both economies, the untagged groups form the `K'`-node Gauss and
Gauss-Radau pair of total weight `W`. If the economies are stable at the largest spacing, there is `c > 0`, free of the
spacing and of the numbers of dates, such that every test with both error probabilities at most `1/4`, from `N` records
of prices and tagged flows, has `N ≥ c Δ^{-(4K'-2)}`. -/
theorem supp_S5_5_i {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG) (hR : IsRadauRule sR ωR)
    (hbG : ∀ i, |sG i| ≤ 1) (hbR : ∀ i, |sR i| ≤ 1) (a κ rc Δm W : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W)
    (hΔm : Δm ≤ rc) (hwin : rc+Δm < 1) (wt st : Fin M → ℝ) (hwt : ∀ i, 0 ≤ wt i) (hst : ∀ i, |st i| ≤ 1)
    (hstab : a+κ*(∑ i, wt i+W)/(1-rc-Δm) < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) :
    ∃ c > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm →
      (∀ i, rate rc Δ st i ∈ Icc (rc-Δ) (rc+Δ)) ∧ (∀ i, rate rc Δ sG i ∈ Icc (rc-Δ) (rc+Δ)) ∧
      (∀ i, rate rc Δ sR i ∈ Icc (rc-Δ) (rc+Δ)) ∧
      ∀ (N T T' : ℕ) (A : Set (Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ)), MeasurableSet A →
        (partialLaw N T T' a κ wt (rate rc Δ st) (fun i => W*ωG i) (rate rc Δ sG) σ2 σf2).real A ≤ 1/4 →
        (partialLaw N T T' a κ wt (rate rc Δ st) (fun i => W*ωR i) (rate rc Δ sR) σ2 σf2).real Aᶜ ≤ 1/4 →
        c/Δ^(4*K-2) ≤ N := by
  obtain ⟨hs1, hs2, hmom⟩ := rules_match hG hR
  set ρ := rc+Δm with hρ
  have h1ρ : 0 < 1-ρ := by linarith
  have hWt : 0 ≤ ∑ i, wt i := Finset.sum_nonneg fun i _ => hwt i
  have hst' : |a|+|κ| * ((∑ i, wt i+W)/(1-ρ)) < 1 := by
    rw [abs_of_nonneg ha, abs_of_pos hκ, ← mul_div_assoc, show 1-ρ = 1-rc-Δm by rw [hρ]; ring]; exact hstab
  obtain ⟨H, hH, G, hG0, hRb⟩ := respBound_stable a κ _ _ le_rfl hst'
  have hσp : (0:ℝ) < σ2 := by positivity
  have hσfp : (0:ℝ) < σf2 := by positivity
  set Eg : ℝ := 2*W/(1-ρ)^(2*K-1+1) with hEg
  have hEg0 : 0 ≤ Eg := by positivity
  set Q : ℝ := (G*Eg)^2/σ2+M*(((∑ i, wt i)/(1-ρ)*(G*Eg))^2/σf2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨1/(Q+1), by positivity, fun Δ hΔ hΔ1 => ?_⟩
  have hband (s : Fin K → ℝ) (hb : ∀ i, |s i| ≤ 1) (i : Fin K) : rate rc Δ s i ∈ Icc (rc-Δ) (rc+Δ) := by
    have := abs_le.mp (hb i); unfold rate; constructor <;> nlinarith
  have hband' (i : Fin M) : rate rc Δ st i ∈ Icc (rc-Δ) (rc+Δ) := by
    have := abs_le.mp (hst i); unfold rate; constructor <;> nlinarith
  refine ⟨hband', hband sG hbG, hband sR hbR, fun N T T' A hA h0 h1 => ?_⟩
  have hr (s : Fin K → ℝ) (hb : ∀ i, |s i| ≤ 1) (z : Fin M ⊕ Fin K) :
      0 ≤ Sum.elim (rate rc Δ st) (rate rc Δ s) z ∧ Sum.elim (rate rc Δ st) (rate rc Δ s) z ≤ ρ := by
    rcases z with i | i
    · have := hband' i; simp only [Sum.elim_inl]; constructor <;> linarith [this.1, this.2]
    · have := hband s hb i; simp only [Sum.elim_inr]; constructor <;> linarith [this.1, this.2]
  have hk (s ω : Fin K → ℝ) (hb : ∀ i, |s i| ≤ 1) (hp : ∀ i, 0 < ω i) (hs : ∑ i, ω i = 1) :=
    kern_l1 (Sum.elim wt fun i => W*ω i) (Sum.elim (rate rc Δ st) (rate rc Δ s)) ρ ((∑ i, wt i+W)/(1-ρ))
      (by rintro (i | i)
          · exact hwt i
          · exact (mul_pos hW (hp i)).le) (fun z => (hr s hb z).1) (fun z => (hr s hb z).2) (by linarith)
      (by rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hs, mul_one]
          exact le_rfl)
  have hrc0 : 0 ≤ rc := by linarith
  have hE (n : ℕ) : (∑ m ∈ Finset.range n, |kern (Sum.elim wt fun i => W*ωG i) (Sum.elim (rate rc Δ st) (rate rc Δ sG))
      m-
      kern (Sum.elim wt fun i => W*ωR i) (Sum.elim (rate rc Δ st) (rate rc Δ sR)) m|) ≤ Eg*Δ^(2*K-1) := by
    have h2 := p1_matched_kernel_gap_l1 (fun i => W*ωG i) sG (fun i => W*ωR i) sR rc Δ W (2*K-1) hΔ.le
      (by rw [abs_of_nonneg hrc0]; linarith) (fun i => (mul_pos hW (hG.pos i)).le) (fun i => (mul_pos hW (hR.pos i)).le)
      (by rw [← Finset.mul_sum, hs1, mul_one]) (by rw [← Finset.mul_sum, hs2, mul_one]) hbG hbR
      (fun j hj => by simp only [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]) n
    have e1 (m : ℕ) : kern (Sum.elim wt fun i => W*ωG i) (Sum.elim (rate rc Δ st) (rate rc Δ sG)) m-
        kern (Sum.elim wt fun i => W*ωR i) (Sum.elim (rate rc Δ st) (rate rc Δ sR)) m =
        (∑ i, W*ωG i*(rc+Δ*sG i)^m)-∑ i, W*ωR i*(rc+Δ*sR i)^m := by
      rw [kern_elim, kern_elim, add_sub_add_left_eq_sub]; rfl
    simp only [e1]
    refine h2.trans ?_
    rw [abs_of_nonneg hrc0, mul_one_div, hEg, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h1ρ.le (by linarith) _)
  have htest := record_two_point N T T' _ _ _ _ σ2 σf2 hσ hσf A hA (1/4) (1/4) (by norm_num) h0 h1
  have hinf := information_le (J := Fin M) T T' hRb _ _ _ _ (hk sG ωG hbG hG.pos hs1) (hk sR ωR hbR hR.pos hs2)
    (Eg*Δ^(2*K-1)) hE wt (rate rc Δ st) wt (rate rc Δ st) ((∑ i, wt i)/(1-ρ)) 0
    (fun i => by
      have := geo_l1 (wt i) _ ρ (hr sG hbG (Sum.inl i)).1 (hr sG hbG (Sum.inl i)).2 (by linarith) T'
      rw [abs_of_nonneg (hwt i)] at this
      exact this.trans (div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hwt j) (Finset.mem_univ i)) h1ρ.le))
    (fun i => by simp) σ2 σf2
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h3 := htest.trans (mul_le_mul_of_nonneg_left hinf hN0)
  have hp : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp
    · rw [← pow_mul]; congr 1; omega
  have e2 : (G*(Eg*Δ^(2*K-1)))^2/σ2+(Fintype.card (Fin M):ℝ)*(((∑ i, wt i)/(1-ρ)*(G*(Eg*Δ^(2*K-1)))+0*H)^2/σf2) =
      Q*Δ^(4*K-2) := by rw [hQ, Fintype.card_fin, ← hp]; ring
  rw [e2] at h3
  have hpp : 0 < Δ^(4*K-2) := pow_pos hΔ _
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hN0 hpp.le]

/-- **Theorem S5.5, the order of the number of experiments for `K' ≥ 2` untagged groups.** The class: `M` tagged groups
with weights in `[v_min, v_max]` and memories in `[0, r̄]`, untagged groups in a rich class that contains the Gauss and
Gauss-Radau pair of weight `W`. The accuracy is below half the largest weight difference of the pair, the confidence
above one half. Some admissible choice `(v, st)` of tagged groups with memories in the window keeps the pair stable.
Then the least number of experiments that recovers all weights, from prices and tagged flows, lies between
`c Δ^{-(4K'-2)}` and `A Δ^{-(4K'-2)}`. -/
theorem supp_S5_5_count (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (a κ rc Δm W vmin vmax rbar : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔ0 : 0 < Δm)
    (hΔm : Δm ≤ rc) (hwin : rc+Δm ≤ rbar) (hrbar : rbar < 1) (hSG : sG ∈ C.S) (hSR : sR ∈ C.S)
    (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) (hvmin : 0 < vmin)
    (hvle : vmin ≤ vmax) (wt st : Fin M → ℝ) (hwt : ∀ i, wt i ∈ Icc vmin vmax) (hst : ∀ i, |st i| ≤ 1)
    (hstab : a+κ*(∑ i, wt i+W)/(1-rc-Δm) < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (tol α : ℝ) (htol : 0 < tol)
    (hgap : ∃ i, 2*tol < |W*ωG i-W*ωR i|) (hα : 0 < α) (hα1 : α ≤ 1/4) :
    ∃ c > 0, ∃ A > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      let P := partialClass M C a κ vmin vmax rbar rc Δ
      let Nstar := leastCount T T' σ2 σf2 tol α P
      Recovers Nstar T T' σ2 σf2 tol α P ∧ c/Δ^(4*K-2) ≤ Nstar ∧ Nstar ≤ A/Δ^(4*K-2) := by
  have hrc : |rc| = rc := abs_of_nonneg (by linarith)
  obtain ⟨c, hc, hlow⟩ := supp_S5_5_i hG hR (C.box sG hSG) (C.box sR hSR) a κ rc Δm W ha hκ hW hΔm (by linarith) wt st
    (fun i => hvmin.le.trans (hwt i).1) hst hstab σ2 σf2 hσ hσf
  obtain ⟨A, hA, hup⟩ := partial_recovers (M := M) (by omega) C a κ vmin vmax rbar rc Δm hκ hvmin hvle hrbar.le
    (by rw [hrc]; linarith) (by rw [hrc]; linarith) σ2 σf2 hσ tol α htol hα (by linarith)
  refine ⟨c, hc, A+1, by positivity, fun Δ hΔ hΔ1 T T' hT hT' => ?_⟩
  obtain ⟨-, -, -, hlow⟩ := hlow Δ hΔ hΔ1
  have hmem (s ω : Fin K → ℝ) (hs : s ∈ C.S) (hω : ∀ i, W*ω i ∈ Icc C.ωmin C.ωmax) :
      (⟨mixedPrice a κ wt (rate rc Δ st) (fun i => W*ω i) (rate rc Δ s),
      fun i => taggedFlowImpulse (wt i) (rate rc Δ st i)
        (mixedPrice a κ wt (rate rc Δ st) (fun i => W*ω i) (rate rc Δ s)), Fin.append wt fun i => W*ω i⟩ :
        Member (Fin M) (M+K)) ∈ partialClass M C a κ vmin vmax rbar rc Δ := by
    refine ⟨wt, rate rc Δ st, s, hs, _, hwt, fun i => ?_, hω, rfl⟩
    have := rate_mem hΔ hΔ1 hΔm hst i
    exact ⟨this.1, this.2.trans hwin⟩
  intro P Nstar
  obtain ⟨b1, b2, b3⟩ := count_bounds (fun N => Recovers N T T' σ2 σf2 tol α P) A c Δ (4*K-2) hA hΔ (by linarith)
    (fun N hN => hup Δ hΔ hΔ1 T T' hT hT' N hN) (fun N hrec => by
      obtain ⟨est, hest, hall⟩ := hrec
      obtain ⟨i, hi⟩ := hgap
      let j : Fin (M+K) := Fin.natAdd M i
      have hmA : MeasurableSet {x | |est x j-W*ωG i| ≤ tol} := measurableSet_le
        (continuous_abs.measurable.comp (((measurable_pi_apply j).comp hest).sub_const _)) measurable_const
      refine hlow N T T' {x | |est x j-W*ωG i| ≤ tol}ᶜ hmA.compl ?_ ?_
      · refine real_le_of_imp (p := fun x => |est x j-W*ωG i| ≤ tol) ((hall _ (hmem sG ωG hSG hωG)).trans hα1)
          fun x hx' => ?_
        have := hx' j
        simpa only [j, Fin.append_right] using this
      · rw [compl_compl]
        refine le_trans (measureReal_mono (fun x hx => ?_)) ((hall _ (hmem sR ωR hSR hωR)).trans hα1)
        intro hx'
        have h1 := hx' j
        simp only [j, Fin.append_right] at h1
        have h2 : |est x j-W*ωG i| ≤ tol := hx
        have h3 := abs_sub_le (W*ωG i) (est x j) (W*ωR i)
        rw [abs_sub_comm (W*ωG i) (est x j)] at h3
        linarith)
  exact ⟨b1, b2, b3⟩

end LowerBound

section OneUntagged

variable {M : ℕ}

/-- **Theorem S5.5(iii), one untagged group.** Its weight is the first kernel value minus the tagged weights. A number
of experiments that does not depend on the memories recovers all `M + 1` weights. The memories lie anywhere in
`[0, 1]`. -/
theorem supp_S5_5_iii_one (a κ vmin vmax : ℝ) (hκ : 0 < κ) (hvmin : 0 < vmin) (hvle : vmin ≤ vmax) (σ2 σf2 : ℝ≥0)
    (hσ : σ2 ≠ 0) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) (hα1 : α < 1) :
    ∃ A > (0:ℝ), ∀ T T' : ℕ, 2 ≤ T → 2 ≤ T' → ∀ N : ℕ, A ≤ N → Recovers N T T' σ2 σf2 ε α
      {p : Member (Fin M) (M+1) | ∃ wt rt : Fin M → ℝ, ∃ v r : Fin 1 → ℝ, (∀ i, wt i ∈ Icc vmin vmax) ∧
        (∀ i, rt i ∈ Icc (0:ℝ) 1) ∧ (∀ i, v i ∈ Icc vmin vmax) ∧ (∀ i, r i ∈ Icc (0:ℝ) 1) ∧ p =
        ⟨mixedPrice a κ wt rt v r,
          fun i => taggedFlowImpulse (wt i) (rt i) (mixedPrice a κ wt rt v r), Fin.append wt v⟩} := by
  have hv0 : 0 ≤ vmax := hvmin.le.trans hvle
  set U : ℝ := |a|+κ*(M*vmax+(1:ℕ)*vmax) with hU
  have hU0 : 0 ≤ U := by positivity
  set Lt := tagLip κ vmin vmax U with hLt
  have hLt0 : 0 < Lt := tagLip_pos hκ hvmin hv0 hU0
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  set Lv : ℝ := 1/κ^2+M*Lt with hLv
  have hLv0 : 0 < Lv := by positivity
  set e : ℝ := min (min (κ/2) (κ*vmin/2)) (min (ε/Lt) (ε/Lv)) with he
  have he0 : 0 < e := by positivity
  have b1 : e ≤ κ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : e ≤ κ*vmin/2 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : e ≤ ε/Lt := (min_le_right _ _).trans (min_le_left _ _)
  have b4 : e ≤ ε/Lv := (min_le_right _ _).trans (min_le_right _ _)
  set m : ℝ := ((1:ℕ):ℝ)+1+M*2 with hm
  have hm0 : 0 < m := by positivity
  have hm1 : 1 ≤ m := by
    have h2 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg _
    rw [hm, Nat.cast_one]; linarith
  have hℓ0 : 0 < Real.log (2*m/α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  refine ⟨2*V*Real.log (2*m/α)/e^2, by positivity, ?_⟩
  intro T T' hT hT' N hN
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  let vHat : (Fin N × (Fin T ⊕ Fin M × Fin T') → ℝ) → Fin 1 → ℝ := fun x _ =>
    (avg x (Sum.inl ⟨1, by omega⟩)-a*κ)/κ^2-∑ i, wHat hT hT' i x
  have hmeas : Measurable fun x => Fin.append (fun i => wHat hT hT' i x) (vHat x) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact measurable_wHat hT hT' i
    · simp only [Fin.append_right, vHat]
      exact (((measurable_avg _).sub_const _).div_const _).sub
        (Finset.measurable_sum _ fun i _ => measurable_wHat hT hT' i)
  refine ⟨_, hmeas, ?_⟩
  rintro p ⟨wt, rt, v, r, hwt, hrt, hv, hr, rfl⟩
  have hp := goodAverages_prob (M := M) (T := T) (T' := T') (by exact_mod_cast hNr : 0 < N) 1 (by omega) hT'
    (mixedPrice a κ wt rt v r) (fun i => taggedFlowImpulse (wt i) (rt i) (mixedPrice a κ wt rt v r)) σ2 σf2 V
    (le_max_left _ _) (le_max_right _ _) e he0.le
  refine real_imp_trans hp (fun x hgood => ?_) ?_
  · have hab (z : ℝ) (hz : z ∈ Icc vmin vmax) : |z| ≤ vmax := by
      rw [abs_of_nonneg (hvmin.le.trans hz.1)]; exact hz.2
    have htag := good_tags (by omega) le_rfl hT hT' hκ hvmin b1 b2 _ (priceResp_loop _ _ _ _).1
      (mixed_ratio (a := a) hκ wt rt v r (fun i => hab _ (hwt i)) (fun i => hab _ (hv i))) wt rt hwt hrt hgood
    intro i
    refine append_close _ wt (vHat x) v ε (fun i => (htag i).1.trans ?_) (fun i => ?_) i
    · calc Lt*e ≤ Lt*(ε/Lt) := mul_le_mul_of_nonneg_left b3 hLt0.le
        _ = ε := by field_simp
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have h1 : |avg x (Sum.inl ⟨1, by omega⟩)-mixedPrice a κ wt rt v r 1| < e := hgood.1 ⟨1, by omega⟩
      have h2 : mixedPrice a κ wt rt v r 1 = κ*(a+κ*(∑ i, wt i+v 0)) := by
        unfold mixedPrice; rw [priceResp_one, Fintype.sum_sum_type]; simp
      have e1 : vHat x 0-v 0 = (avg x (Sum.inl ⟨1, by omega⟩)-mixedPrice a κ wt rt v r 1)/κ^2-
          ∑ i, (wHat hT hT' i x-wt i) := by
        simp only [vHat]; rw [h2, Finset.sum_sub_distrib]; field_simp; ring
      rw [e1]
      have h3 : |∑ i, (wHat hT hT' i x-wt i)| ≤ M*(Lt*e) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (htag i).1).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4 : |(avg x (Sum.inl ⟨1, by omega⟩)-mixedPrice a κ wt rt v r 1)/κ^2| ≤ e/κ^2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < κ^2)]
        exact div_le_div_of_nonneg_right h1.le (by positivity)
      calc _ ≤ e/κ^2+M*(Lt*e) := (abs_sub _ _).trans (add_le_add h4 h3)
        _ = Lv*e := by rw [hLv]; ring
        _ ≤ Lv*(ε/Lv) := mul_le_mul_of_nonneg_left b4 hLv0.le
        _ = ε := by field_simp
  · rw [← hm, neg_div]
    refine tail_small hm0 hα ?_
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith

/-- **Theorem S5.5(iii), no untagged group.** All `M` groups are tagged; a number of experiments that does not depend
on the memories recovers all weights. -/
theorem supp_S5_5_iii_none (a κ vmin vmax : ℝ) (hκ : 0 < κ) (hvmin : 0 < vmin) (hvle : vmin ≤ vmax) (σ2 σf2 : ℝ≥0)
    (hσ : σ2 ≠ 0) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) (hα1 : α < 1) :
    ∃ A > (0:ℝ), ∀ T T' : ℕ, 2 ≤ T → 2 ≤ T' → ∀ N : ℕ, A ≤ N → Recovers N T T' σ2 σf2 ε α
      {p : Member (Fin M) M | ∃ wt rt : Fin M → ℝ, (∀ i, wt i ∈ Icc vmin vmax) ∧ (∀ i, rt i ∈ Icc (0:ℝ) 1) ∧
        p = ⟨priceResp a κ wt rt, fun i => taggedFlowImpulse (wt i) (rt i) (priceResp a κ wt rt), wt⟩} := by
  have hv0 : 0 ≤ vmax := hvmin.le.trans hvle
  set U : ℝ := |a|+κ*(M*vmax) with hU
  have hU0 : 0 ≤ U := by positivity
  set Lt := tagLip κ vmin vmax U with hLt
  have hLt0 : 0 < Lt := tagLip_pos hκ hvmin hv0 hU0
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  set e : ℝ := min (min (κ/2) (κ*vmin/2)) (ε/Lt) with he
  have he0 : 0 < e := by positivity
  have hm0 : (0:ℝ) < 2*Fintype.card (Fin M)+2 := by positivity
  have hℓ0 : 0 < Real.log (2*(2*(Fintype.card (Fin M):ℝ)+2)/α) := Real.log_pos (by
    have h2 : (0:ℝ) ≤ (Fintype.card (Fin M):ℝ) := Nat.cast_nonneg _
    rw [lt_div_iff₀ hα]; linarith)
  refine ⟨2*V*Real.log (2*(2*(Fintype.card (Fin M):ℝ)+2)/α)/e^2, by positivity, ?_⟩
  intro T T' hT hT' N hN
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨fun x i => wHat hT hT' i x, Measurable.of_eval fun i => measurable_wHat hT hT' i, ?_⟩
  rintro p ⟨wt, rt, hwt, hrt, rfl⟩
  have hrat : |priceResp a κ wt rt 1| ≤ U*priceResp a κ wt rt 0 := by
    rw [priceResp_one, (priceResp_loop _ _ _ _).1, abs_mul, abs_of_pos hκ, mul_comm]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hκ.le
    rw [abs_mul, abs_of_pos hκ]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hκ.le
    calc (∑ i, |wt i|) ≤ ∑ _i : Fin M, vmax := Finset.sum_le_sum fun i _ => by
          rw [abs_of_nonneg (hvmin.le.trans (hwt i).1)]; exact (hwt i).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htag := tag_recovers (J := Fin M) hκ hvmin he0 ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (by exact_mod_cast hNr : 0 < N) hT hT' (le_max_left σ2 σf2)
    (le_max_right σ2 σf2) (priceResp a κ wt rt) (by rw [(priceResp_loop _ _ _ _).1]) hrat wt rt hwt hrt
  refine real_imp_trans htag (fun x hx' i => ((hx'.2 i).1).trans ?_) ?_
  · calc Lt*e ≤ Lt*(ε/Lt) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLt0.le
      _ = ε := by field_simp
  · rw [neg_div]
    refine tail_small hm0 hα ?_
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith

end OneUntagged

end Paper1Revision95B
