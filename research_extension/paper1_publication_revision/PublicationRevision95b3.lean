import PublicationRevision95b2

/-!
# Paper 1, Revision 95b3: recovery from prices and from tags, and the two lower bounds

`Econ K` collects what an experiment on a `K`-group economy depends on: rescaled memories `s`, the merged weights `ω`
with which the groups enter prices, the closed loop `(a, κ)`, and the weights `φ` with which they enter their own
flows. At fixed impact `φ = ω` and `(a, κ)` is one known pair; in the dealer equilibrium `ω` are the effective and `φ`
the true weights, and `(a, κ)` are `(ā/D, κ/D)`, which vary over the class.

* `price_recovers`: on a compact class of separated memories a measurable procedure recovers any function of the
  rescaled memories, of the price weights and of the impact, at fixed accuracy, from the first `2K + 1` averaged taps
  of `N ≥ C Δ^{-(4K-2)}` price records. The impact need not be known; the persistence must be a Lipschitz function of
  it.
* `wHat`, `rHat`, `tag_recovers`: the weight and the memory of a recorded class from the averages of its first two
  flows and of the first two prices; the error does not depend on the spacing or on the other classes. The impact need
  not be known.
* `price_lower`: two members with equal moments below `2K - 1` need `N ≥ c Δ^{-(4K-2)}` price records.
* `rate_lower`: two members with equal price weights whose memories and flow weights differ by order `Δ` need
  `N ≥ c Δ^{-2}` tagged records.
* `count_bounds`: from sufficient and necessary numbers of experiments to the least number.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision41

/-- Rescaled memories, price weights, persistence, impact and flow weights of an economy. -/
structure Econ (K : ℕ) where
  s : Fin K → ℝ
  ω : Fin K → ℝ
  a : ℝ
  κ : ℝ
  φ : Fin K → ℝ

/-- Memory rates `r_c + Δ s_i`. -/
def rate {K : ℕ} (rc Δ : ℝ) (s : Fin K → ℝ) (i : Fin K) : ℝ := rc+Δ*s i

/-- The price response of an economy at spacing `Δ`. -/
noncomputable def Econ.price {K : ℕ} (rc Δ : ℝ) (x : Econ K) : ℕ → ℝ := priceResp x.a x.κ x.ω (rate rc Δ x.s)

section Price

/-- The class of price records of the members `Θ`, with target `τ`. -/
def priceFamily {K : ℕ} (rc Δ : ℝ) (Θ : Set (Econ K)) (τ : Econ K → Fin K → ℝ) : Set (Member Empty K) :=
  {p | ∃ x ∈ Θ, p = ⟨x.price rc Δ, fun e => e.elim, τ x⟩}

theorem kern_abs_le {K : ℕ} (C : PronyClass K) {rc Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1-|rc|) {s ω : Fin K → ℝ}
    (hs : s ∈ C.S)
    (hω : ∀ i, ω i ∈ Icc C.ωmin C.ωmax) (j : ℕ) : |kern ω (rate rc Δ s) j| ≤ K*C.ωmax := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ i, |ω i*rate rc Δ s i^j|) ≤ ∑ _i : Fin K, C.ωmax := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_pow, abs_of_pos (C.ωmin_pos.trans_le (hω i).1)]
        have hr : |rate rc Δ s i| ≤ 1 := by
          unfold rate
          calc |rc+Δ*s i| ≤ |rc|+|Δ*s i| := abs_add_le _ _
            _ ≤ |rc|+Δ*1 := by rw [abs_mul, abs_of_pos hΔ]; gcongr; exact C.box s hs i
            _ ≤ 1 := by linarith
        calc ω i * |rate rc Δ s i|^j ≤ C.ωmax*1 :=
              mul_le_mul (hω i).2 (pow_le_one₀ (abs_nonneg _) hr) (by positivity) (C.ωmin_pos.le.trans C.ωle)
          _ = _ := mul_one _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Autoregressive taps of the normalized response `υ/κ`. -/
theorem response_isLoop {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : IsLoop 0 1
    (fun j => (if j = 0 then a else 0)+κ*kern w r j)
    (Paper1Revision86.response Finset.univ w r a κ) := by
  refine ⟨Paper1Revision86.response_zero, fun t => ?_⟩
  rw [Paper1Revision86.response_step, zero_mul, zero_add, one_mul]
  rfl

/-- Members of a class whose first `2K + 1` price responses are close have close memories, price weights and impacts. -/
theorem price_stability {K : ℕ} (C : PronyClass K) (κm κM La : ℝ) (hκm : 0 < κm) (hκM : κm ≤ κM) (hLa : 0 ≤ La)
    (acc : ℝ)
    (hacc : 0 < acc) :
    ∃ e₀ > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1-|rc| → ∀ x y : Econ K, x.s ∈ C.S → y.s ∈ C.S →
      (∀ i, x.ω i ∈ Icc C.ωmin C.ωmax) → (∀ i, y.ω i ∈ Icc C.ωmin C.ωmax) → x.κ ∈ Icc κm κM → y.κ ∈ Icc κm κM →
      |x.a| ≤ 1 → |y.a-x.a| ≤ La * |y.κ-x.κ| →
      (∀ t ≤ 2*K, |y.price rc Δ t-x.price rc Δ t| ≤ 2*(e₀*Δ^(2*K-1))) →
      (∀ i, |x.s i-y.s i| ≤ acc ∧ |x.ω i-y.ω i| ≤ acc) ∧ |x.κ-y.κ| ≤ acc := by
  obtain ⟨c₁, hc₁, L, hL, hdet⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box C.ωmin C.ωmax
    C.ωmin_pos C.ωle
  have hωM : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  have hκM0 : 0 < κM := hκm.trans_le hκM
  set Ak : ℝ := K*C.ωmax with hAk
  have hAk0 : 0 ≤ Ak := by positivity
  set A : ℝ := 1+κM*Ak with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨B, hB0, hBnd⟩ := p1_response_bound 0 1 A hA0 (2*K)
  obtain ⟨Cd, hCd0, hCd⟩ := p1_deconv_perturb 0 1 A B one_ne_zero hA0 hB0 (2*K) (2*K)
  -- `e₁ = U (2e)` bounds the difference of the normalized responses, `Ct (2e)` that of the kernels
  set U : ℝ := (1+B)/κm with hU
  have hU0 : 0 < U := by positivity
  set Ct : ℝ := (Cd*U+La+Ak)/κm with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  set M : ℝ := 2^(2*K)*(Ct+1)*2 with hM
  have hM0 : 0 < M := by positivity
  set e₀ : ℝ := min (min (1/(2*U)) (acc/2)) (min (c₁/M) (acc/(L*M))) with he₀
  have he₀pos : 0 < e₀ := by positivity
  refine ⟨e₀, he₀pos, ?_⟩
  intro rc Δ hrc hΔ hΔ1 x y hx hy hxω hyω hxκ hyκ hxa hya hclose
  have hΔle : Δ ≤ 1 := hΔ1.trans (by linarith [abs_nonneg rc])
  set D : ℝ := Δ^(2*K-1) with hD
  have hD0 : 0 < D := pow_pos hΔ _
  have hD1 : D ≤ 1 := pow_le_one₀ hΔ.le hΔle
  set e : ℝ := 2*(e₀*D) with he
  have he0 : 0 ≤ e := by positivity
  have hee : e ≤ 2*e₀ := by rw [he]; nlinarith
  have hxκ0 : 0 < x.κ := hκm.trans_le hxκ.1
  have hyκ0 : 0 < y.κ := hκm.trans_le hyκ.1
  set ψ := Paper1Revision86.response Finset.univ x.ω (rate rc Δ x.s) x.a x.κ with hψ
  set ψ' := Paper1Revision86.response Finset.univ y.ω (rate rc Δ y.s) y.a y.κ with hψ'
  have hp (t : ℕ) : x.price rc Δ t = x.κ*ψ t := rfl
  have hp' (t : ℕ) : y.price rc Δ t = y.κ*ψ' t := rfl
  have hκe : |y.κ-x.κ| ≤ e := by
    have := hclose 0 (Nat.zero_le _)
    rwa [hp, hp', hψ, hψ', Paper1Revision86.response_zero, Paper1Revision86.response_zero, mul_one, mul_one] at this
  set f : ℕ → ℝ := fun j => (if j = 0 then x.a else 0)+x.κ*kern x.ω (rate rc Δ x.s) j with hf
  set f' : ℕ → ℝ := fun j => (if j = 0 then y.a else 0)+y.κ*kern y.ω (rate rc Δ y.s) j with hf'
  have hl : IsLoop 0 1 f ψ := response_isLoop x.a x.κ x.ω _
  have hl' : IsLoop 0 1 f' ψ' := response_isLoop y.a y.κ y.ω _
  have hkx := kern_abs_le C hΔ hΔ1 hx hxω
  have hky := kern_abs_le C hΔ hΔ1 hy hyω
  have hfA (j : ℕ) : |f j| ≤ A := by
    simp only [hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · split
      · exact hxa
      · rw [abs_zero]; exact zero_le_one
    · rw [abs_mul, abs_of_pos hxκ0]
      exact mul_le_mul hxκ.2 (hkx j) (abs_nonneg _) hκM0.le
  have hψB := hBnd f ψ hl.1 hl.2 hfA
  have hUe : U*e ≤ 1 := by
    have h1 : e₀ ≤ 1/(2*U) := (min_le_left _ _).trans (min_le_left _ _)
    calc U*e ≤ U*(2*(1/(2*U))) := mul_le_mul_of_nonneg_left (hee.trans (by linarith)) hU0.le
      _ = 1 := by field_simp
  have hψe (t : ℕ) (ht : t ≤ 2*K) : |ψ' t-ψ t| ≤ U*e := by
    have h1 := hclose t ht
    rw [hp, hp'] at h1
    have e1 : ψ' t-ψ t = ((y.κ*ψ' t-x.κ*ψ t)-(y.κ-x.κ)*ψ t)/y.κ := by field_simp; ring
    rw [e1, abs_div, abs_of_pos hyκ0, div_le_iff₀ hyκ0]
    have h2 : |(y.κ*ψ' t-x.κ*ψ t)-(y.κ-x.κ)*ψ t| ≤ e+e*B := by
      refine (abs_sub _ _).trans (add_le_add h1 ?_)
      rw [abs_mul]; exact mul_le_mul hκe (hψB t ht) (abs_nonneg _) he0
    calc _ ≤ e+e*B := h2
      _ = U*e*κm := by rw [hU]; field_simp
      _ ≤ U*e*y.κ := mul_le_mul_of_nonneg_left hyκ.1 (by positivity)
  have hdx := p1_deconv_true 0 1 one_ne_zero _ _ hl.1 hl.2
  have hdy := p1_deconv_true 0 1 one_ne_zero _ _ hl'.1 hl'.2
  have hkern (j : ℕ) (hj : j < 2*K) : |atomTaps rc Δ y.s y.ω j-atomTaps rc Δ x.s x.ω j| ≤ Ct*e := by
    have h := hCd ψ ψ' (U*e) (by positivity) hUe hψe hψB (fun t _ => by rw [hdx]; exact hfA t) j hj hj
    rw [hdx, hdy] at h
    show |kern y.ω (rate rc Δ y.s) j-kern x.ω (rate rc Δ x.s) j| ≤ _
    set k := kern x.ω (rate rc Δ x.s) j
    set k' := kern y.ω (rate rc Δ y.s) j
    have e1 : k'-k = ((f' j-f j)-((if j = 0 then y.a else 0)-(if j = 0 then x.a else 0))-(y.κ-x.κ)*k)/y.κ := by
      simp only [hf, hf', k, k']; field_simp; ring
    rw [e1, abs_div, abs_of_pos hyκ0, div_le_iff₀ hyκ0]
    have h3 : |(if j = 0 then y.a else 0)-(if j = 0 then x.a else 0)| ≤ La*e := by
      split
      · exact hya.trans (mul_le_mul_of_nonneg_left hκe hLa)
      · rw [sub_self, abs_zero]; positivity
    have h4 : |(y.κ-x.κ)*k| ≤ e*Ak := by rw [abs_mul]; exact mul_le_mul hκe (hkx j) (abs_nonneg _) he0
    calc _ ≤ Cd*(U*e)+La*e+e*Ak := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h h3)) h4)
      _ = Ct*e*κm := by rw [hCt]; field_simp
      _ ≤ Ct*e*y.κ := mul_le_mul_of_nonneg_left hyκ.1 (by positivity)
  have hcancel : 2^(2*K)*(Ct*e)*D⁻¹ = 2^(2*K)*Ct*2*e₀ := by rw [he]; field_simp
  have hle : 2^(2*K)*(Ct*e)*D⁻¹ ≤ M*e₀ := by
    rw [hcancel, hM]
    have : 0 ≤ (2:ℝ)^(2*K)*2*e₀ := by positivity
    nlinarith
  have hc : M*e₀ ≤ c₁ := by
    have h1 : e₀ ≤ c₁/M := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hM0] at h1; linarith
  have ht : L*(M*e₀) ≤ acc := by
    have h1 : e₀ ≤ acc/(L*M) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hmono (z : Fin K → ℝ) (hz : z ∈ C.S) : StrictMono z := fun i j hij => by
    have := C.sep z hz i j hij; linarith [C.γpos]
  obtain ⟨-, huniq⟩ := hdet rc Δ hrc hΔ hΔ1 x.s hx x.ω hxω (atomTaps rc Δ y.s y.ω) _ (by positivity) hkern
      (hle.trans hc)
  have hfin := (mul_le_mul_of_nonneg_left hle hL.le).trans ht
  refine ⟨fun i => ?_, ?_⟩
  · have h := huniq (y.s, y.ω) (hmono y.s hy) (fun i => (C.ωmin_pos.trans_le (hyω i).1).ne')
      (kernel_centring_true rc Δ hΔ.ne' y.s y.ω).symm i
    rw [abs_sub_comm (x.s i), abs_sub_comm (x.ω i)]
    exact ⟨h.1.trans hfin, h.2.trans hfin⟩
  · rw [abs_sub_comm]
    have h1 : e₀ ≤ acc/2 := (min_le_left _ _).trans (min_le_right _ _)
    exact hκe.trans (hee.trans (by linarith))

/-- **Recovery from prices.** `N (e₀ Δ^{2K-1})²/(2σ²) ≥ log(2(2K+1)/α)` experiments suffice, with `e₀` free of the
spacing, the noise, the level and the depth. The procedure is measurable. -/
theorem price_recovers {K : ℕ} (C : PronyClass K) (κm κM La : ℝ) (hκm : 0 < κm) (hκM : κm ≤ κM) (hLa : 0 ≤ La) (acc : ℝ)
    (hacc : 0 < acc) :
    ∃ e₀ > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1-|rc| → ∀ (Θ : Set (Econ K)) (τ : Econ K → Fin K → ℝ)
      (tol α : ℝ), (∀ x ∈ Θ, x.s ∈ C.S ∧ (∀ i, x.ω i ∈ Icc C.ωmin C.ωmax) ∧ x.κ ∈ Icc κm κM ∧ |x.a| ≤ 1) →
      (∀ x ∈ Θ, ∀ y ∈ Θ, |y.a-x.a| ≤ La * |y.κ-x.κ|) →
      (∀ x ∈ Θ, ∀ y ∈ Θ, (∀ i, |x.s i-y.s i| ≤ acc ∧ |x.ω i-y.ω i| ≤ acc) → |x.κ-y.κ| ≤ acc → ∀ i, |τ x i-τ y i| ≤ tol)
      →
      ∀ (N T T' : ℕ) (σ2 σf2 : ℝ≥0), 0 < N → 2*K+1 ≤ T →
      (2*(K:ℝ)+1)*(2*Real.exp (-(N*(e₀*Δ^(2*K-1))^2)/(2*σ2))) ≤ α →
      Recovers N T T' σ2 σf2 tol α (priceFamily rc Δ Θ τ) := by
  obtain ⟨e₀, he₀, hst⟩ := price_stability C κm κM La hκm hκM hLa acc hacc
  refine ⟨e₀, he₀, ?_⟩
  intro rc Δ hrc hΔ hΔ1 Θ τ tol α hΘ ha hτ N T T' σ2 σf2 hN hT hα
  set e : ℝ := e₀*Δ^(2*K-1) with he
  have he0 : 0 < e := by positivity
  let coord : Fin (2*K+1) → Fin T ⊕ Empty × Fin T' := fun t => Sum.inl ⟨t, by omega⟩
  obtain ⟨est, hest, hsel⟩ := exists_selector Θ (fun x (t : Fin (2*K+1)) => x.price rc Δ t) τ
    (fun (x : Fin N × (Fin T ⊕ Empty × Fin T') → ℝ) t => avg x (coord t))
    (Measurable.of_eval fun t => measurable_avg (coord t)) e
  refine ⟨est, hest, ?_⟩
  rintro p ⟨x, hx, rfl⟩
  let f0 : Empty → ℕ → ℝ := fun e => e.elim
  have hun := avg_union hN (recordMean T T' (x.price rc Δ) f0) (recordVar Empty T T' σ2 σf2) σ2
    (by rintro (t | ⟨q, -⟩)
        · exact le_rfl
        · exact q.elim) Finset.univ coord e he0.le
  rw [Finset.card_univ, Fintype.card_fin] at hun
  push_cast at hun
  refine le_trans (measureReal_mono ?_) (hun.trans hα)
  intro z hz hgood
  apply hz
  have hgood' : ∀ h ∈ Finset.univ, |avg z (coord h)-x.price rc Δ h| < e := hgood
  have hd : dist (fun t => avg z (coord t)) (fun t : Fin (2*K+1) => x.price rc Δ t) < e :=
    (dist_pi_lt_iff he0).mpr fun t => by rw [Real.dist_eq]; exact hgood' t (Finset.mem_univ _)
  obtain ⟨y, hy, hyd, hye⟩ := hsel z ⟨x, hx, hd⟩
  have hclose : ∀ t ≤ 2*K, |x.price rc Δ t-y.price rc Δ t| ≤ 2*e := by
    intro t ht
    have h1 := (dist_pi_lt_iff he0).mp hyd ⟨t, by omega⟩
    have h2 := hgood' ⟨t, by omega⟩ (Finset.mem_univ _)
    rw [Real.dist_eq] at h1
    have h3 := abs_sub_le (x.price rc Δ t) (avg z (coord ⟨t, by omega⟩)) (y.price rc Δ t)
    rw [abs_sub_comm (x.price rc Δ t) (avg z _)] at h3
    linarith
  obtain ⟨y1, y2, y3, y4⟩ := hΘ y hy
  obtain ⟨x1, x2, x3, x4⟩ := hΘ x hx
  obtain ⟨hfin, hfin'⟩ := hst rc Δ hrc hΔ hΔ1 y x y1 x1 y2 x2 y3 x3 y4 (ha y hy x hx) hclose
  intro i
  have h4 : est z i = τ y i := congrFun hye i
  rw [h4]
  exact hτ y hy x hx hfin hfin' i

end Price

section Tags

variable {J : Type*} [Fintype J]

/-- The weight of class `j` from its first averaged flow and the first averaged price. -/
noncomputable def wHat {N T T' : ℕ} (hT : 2 ≤ T) (hT' : 2 ≤ T') (j : J) (x : Fin N × (Fin T ⊕ J × Fin T') → ℝ) : ℝ :=
  avg x (Sum.inr (j, ⟨0, by omega⟩))/avg x (Sum.inl ⟨0, by omega⟩)

/-- The memory of class `j` from its first two averaged flows and the first two averaged prices. -/
noncomputable def rHat {N T T' : ℕ} (hT : 2 ≤ T) (hT' : 2 ≤ T') (j : J) (x : Fin N × (Fin T ⊕ J × Fin T') → ℝ) : ℝ :=
  avg x (Sum.inr (j, ⟨1, by omega⟩))/avg x (Sum.inr (j, ⟨0, by omega⟩))-
    avg x (Sum.inl ⟨1, by omega⟩)/avg x (Sum.inl ⟨0, by omega⟩)

omit [Fintype J] in
theorem measurable_wHat {N T T' : ℕ} (hT : 2 ≤ T) (hT' : 2 ≤ T') (j : J) :
    Measurable (wHat hT hT' j : (Fin N × (Fin T ⊕ J × Fin T') → ℝ) → ℝ) := (measurable_avg _).div (measurable_avg _)

omit [Fintype J] in
theorem measurable_rHat {N T T' : ℕ} (hT : 2 ≤ T) (hT' : 2 ≤ T') (j : J) :
    Measurable (rHat hT hT' j : (Fin N × (Fin T ⊕ J × Fin T') → ℝ) → ℝ) :=
  ((measurable_avg _).div (measurable_avg _)).sub ((measurable_avg _).div (measurable_avg _))

/-- The Lipschitz constant of the inversion: `κ` a lower bound on the impact, `U` a bound on `υ₁/υ₀`. -/
noncomputable def tagLip (κ vmin vmax U : ℝ) : ℝ := 2*(1+vmax)/κ+2*(2+U)/(κ*vmin)+2*(1+U)/κ

theorem tagLip_pos {κ vmin vmax U : ℝ} (hκ : 0 < κ) (hv : 0 < vmin) (hvM : 0 ≤ vmax) (hU : 0 ≤ U) :
    0 < tagLip κ vmin vmax U := by unfold tagLip; positivity

theorem ratio_error {A a₀ F f₀ m e q : ℝ} (hm : 0 < m) (hA : m/2 ≤ A) (hf : f₀ = q*a₀) (h1 : |A-a₀| ≤ e)
    (h2 : |F-f₀| ≤ e) {Q : ℝ} (hQ : |q| ≤ Q) : |F/A-q| ≤ 2*(1+Q)/m*e := by
  have hA0 : 0 < A := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have e1 : F/A-q = ((F-f₀)-q*(A-a₀))/A := by rw [hf]; field_simp; ring
  rw [e1, abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
  have h3 : |(F-f₀)-q*(A-a₀)| ≤ e+Q*e := by
    refine (abs_sub _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul hQ h1 (abs_nonneg _) ((abs_nonneg _).trans hQ)
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans hQ
  calc |(F-f₀)-q*(A-a₀)| ≤ e+Q*e := h3
    _ = 2*(1+Q)/m*e*(m/2) := by field_simp
    _ ≤ 2*(1+Q)/m*e*A := mul_le_mul_of_nonneg_left hA (by positivity)

/-- **The inversion is Lipschitz**, with a constant that involves no other class. -/
theorem tag_inversion {κm κ vmin vmax U v r u₁ e A₀ A₁ F₀ F₁ : ℝ} (hκm : 0 < κm) (hκ : κm ≤ κ) (hvmin : 0 < vmin)
    (hv : v ∈ Icc vmin vmax) (hr : r ∈ Icc (0:ℝ) 1) (hU : |u₁| ≤ U*κ) (he1 : e ≤ κm/2) (he2 : e ≤ κm*vmin/2)
    (hA₀ : |A₀-κ| ≤ e) (hA₁ : |A₁-u₁| ≤ e) (hF₀ : |F₀-v*κ| ≤ e) (hF₁ : |F₁-v*(r*κ+u₁)| ≤ e) :
    |F₀/A₀-v| ≤ tagLip κm vmin vmax U*e ∧ |F₁/F₀-A₁/A₀-r| ≤ tagLip κm vmin vmax U*e := by
  have hκ0 : 0 < κ := hκm.trans_le hκ
  have he : 0 ≤ e := (abs_nonneg _).trans hA₀
  have hv0 : 0 < v := hvmin.trans_le hv.1
  have hU0 : 0 ≤ U := by by_contra h; have := (abs_nonneg _).trans hU; nlinarith
  have hA : κm/2 ≤ A₀ := by have := (abs_le.mp hA₀).1; linarith
  have hF : κm*vmin/2 ≤ F₀ := by
    have h1 := (abs_le.mp hF₀).1
    have h2 : vmin*κm ≤ v*κ := mul_le_mul hv.1 hκ hκm.le hv0.le
    linarith
  have hu : |u₁/κ| ≤ U := by rw [abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]; exact hU
  have g1 := ratio_error (Q := vmax) hκm hA rfl hA₀ hF₀ (by rw [abs_of_pos hv0]; exact hv.2)
  have g2 := ratio_error (Q := 1+U) (q := r+u₁/κ) (by positivity : 0 < κm*vmin) hF
    (by field_simp : v*(r*κ+u₁) = (r+u₁/κ)*(v*κ)) hF₀ hF₁
    ((abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg hr.1]; exact hr.2) hu))
  have g3 := ratio_error (Q := U) (q := u₁/κ) hκm hA (by field_simp) hA₀ hA₁ hu
  have p1 : 0 ≤ 2*(1+vmax)/κm*e := (abs_nonneg _).trans g1
  have p2 : 0 ≤ 2*(1+(1+U))/(κm*vmin)*e := (abs_nonneg _).trans g2
  have p3 : 0 ≤ 2*(1+U)/κm*e := (abs_nonneg _).trans g3
  have e0 : tagLip κm vmin vmax U*e = 2*(1+vmax)/κm*e+2*(1+(1+U))/(κm*vmin)*e+2*(1+U)/κm*e := by unfold tagLip; ring
  rw [e0]
  refine ⟨by linarith, ?_⟩
  have e1 : F₁/F₀-A₁/A₀-r = (F₁/F₀-(r+u₁/κ))-(A₁/A₀-u₁/κ) := by ring
  rw [e1]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **Recovery from tags.** With probability at least `1 - (2|J|+2) 2 exp(-N e²/(2V))` the averages of the first two
prices are within `e`, and every recorded class has weight and memory within `L e`; `L` depends on a lower bound on the
impact, the weight bounds and a bound on the ratio of the first two price responses only. -/
theorem tag_recovers {κm vmin vmax U e : ℝ} (hκm : 0 < κm) (hvmin : 0 < vmin) (he0 : 0 < e) (he1 : e ≤ κm/2)
    (he2 : e ≤ κm*vmin/2) {N T T' : ℕ} (hN : 0 < N) (hT : 2 ≤ T) (hT' : 2 ≤ T') {σ2 σf2 V : ℝ≥0} (hσ : σ2 ≤ V)
    (hσf : σf2 ≤ V) (υ : ℕ → ℝ) (hυ0 : κm ≤ υ 0) (hυ1 : |υ 1| ≤ U*υ 0) (v r : J → ℝ) (hv : ∀ j, v j ∈ Icc vmin vmax)
    (hr : ∀ j, r j ∈ Icc (0:ℝ) 1) :
    (recordLaw N T T' υ (fun j => taggedFlowImpulse (v j) (r j) υ) σ2 σf2).real
      {x | ¬ ((∀ i : Fin 2, |avg x (Sum.inl ⟨i, by omega⟩)-υ i| < e) ∧
        ∀ j, |wHat hT hT' j x-v j| ≤ tagLip κm vmin vmax U*e ∧ |rHat hT hT' j x-r j| ≤ tagLip κm vmin vmax U*e)} ≤
      (2*Fintype.card J+2)*(2*Real.exp (-(N*e^2)/(2*V))) := by
  classical
  let c : Fin 2 ⊕ J × Fin 2 → Fin T ⊕ J × Fin T' :=
    Sum.map (fun i => ⟨i, by omega⟩) (Prod.map id fun i => ⟨i, by omega⟩)
  have hun := avg_union hN (recordMean T T' υ fun j => taggedFlowImpulse (v j) (r j) υ) (recordVar J T T' σ2 σf2) V
    (by rintro (t | ⟨q, t⟩)
        · exact hσ
        · exact hσf) Finset.univ c e he0.le
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hun
  push_cast at hun
  rw [show 2*(Fintype.card J:ℝ)+2 = 2+Fintype.card J*2 by ring]
  refine le_trans (measureReal_mono ?_) hun
  intro x hx hgood
  apply hx
  have h1 (i : Fin 2) : |avg x (Sum.inl ⟨i, by omega⟩)-υ i| < e := hgood (Sum.inl i) (Finset.mem_univ _)
  have h2 (j : J) (i : Fin 2) : |avg x (Sum.inr (j, ⟨i, by omega⟩))-taggedFlowImpulse (v j) (r j) υ i| < e :=
    hgood (Sum.inr (j, i)) (Finset.mem_univ _)
  refine ⟨h1, fun j => ?_⟩
  have a0 := h1 0; have a1 := h1 1; have f0 := h2 j 0; have f1 := h2 j 1
  simp only [Fin.val_zero, Fin.val_one] at a0 a1 f0 f1
  rw [flow_zero] at f0
  rw [flow_one] at f1
  exact tag_inversion hκm hυ0 hvmin (hv j) (hr j) hυ1 he1 he2 a0.le a1.le f0.le f1.le

end Tags

section Lower

variable {K : ℕ}

theorem rate_mem {rc Δ Δm : ℝ} (hΔ : 0 < Δ) (hΔm : Δ ≤ Δm) (hrc : Δm ≤ rc) {s : Fin K → ℝ} (hb : ∀ i, |s i| ≤ 1)
    (i : Fin K) : rate rc Δ s i ∈ Icc 0 (rc+Δm) := by
  have := abs_le.mp (hb i); unfold rate; constructor <;> nlinarith

/-- **Prices alone.** Two members with one closed loop whose rules match all moments below `2K - 1`. -/
theorem price_lower {a κ B H G : ℝ} (hR : RespBound a κ B H G) (T T' : ℕ) (rc Δ Δm W : ℝ) (hΔ : 0 < Δ) (hΔm : Δ ≤ Δm)
    (hrc : Δm ≤ rc) (hwin : rc+Δm < 1) (hW : 0 ≤ W) (hB : W/(1-(rc+Δm)) ≤ B) (s s' ω ω' φ φ' : Fin K → ℝ)
    (hbx : ∀ i, |s i| ≤ 1) (hby : ∀ i, |s' i| ≤ 1) (hwx : ∀ i, 0 ≤ ω i) (hwy : ∀ i, 0 ≤ ω' i) (hWx : ∑ i, ω i = W)
    (hWy : ∑ i, ω' i = W) (hmom : ∀ j < 2*K-1, ∑ i, ω i*s i^j = ∑ i, ω' i*s' i^j) (Θ : Set (Econ K))
    (τ : Econ K → Fin K → ℝ) (hx : ⟨s, ω, a, κ, φ⟩ ∈ Θ) (hy : ⟨s', ω', a, κ, φ'⟩ ∈ Θ) (N : ℕ) (σ2 σf2 : ℝ≥0)
    (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (tol α : ℝ) (hα : α ≤ 1/2) (i : Fin K)
    (hgap : 2*tol < |τ ⟨s, ω, a, κ, φ⟩ i-τ ⟨s', ω', a, κ, φ'⟩ i|)
    (h : Recovers N T T' σ2 σf2 tol α (priceFamily rc Δ Θ τ)) :
    4*(1-2*α)^2 ≤ N*((G*(2*W/(1-(rc+Δm))^(2*K-1+1)))^2/σ2*(Δ^(2*K-1))^2) := by
  have h1 : 0 < 1-(rc+Δm) := by linarith
  have hk (z ω : Fin K → ℝ) (hb : ∀ i, |z i| ≤ 1) (hz : ∀ i, 0 ≤ ω i) (hs : ∑ i, ω i = W) :=
    kern_l1 ω (rate rc Δ z) (rc+Δm) B hz (fun i => (rate_mem hΔ hΔm hrc hb i).1) (fun i => (rate_mem hΔ hΔm hrc hb i).2)
      hwin (by rw [hs]; exact hB)
  have hrc0 : 0 ≤ rc := by linarith
  have hE (n : ℕ) : (∑ m ∈ Finset.range n, |kern ω (rate rc Δ s) m-kern ω' (rate rc Δ s') m|) ≤
      2*W/(1-(rc+Δm))^(2*K-1+1)*Δ^(2*K-1) := by
    have h2 := p1_matched_kernel_gap_l1 ω s ω' s' rc Δ W (2*K-1) hΔ.le (by rw [abs_of_nonneg hrc0]; linarith)
      hwx hwy hWx.le hWy.le hbx hby hmom n
    refine h2.trans ?_
    rw [abs_of_nonneg hrc0, mul_one_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h1.le (by linarith) _)
  have hl := recovers_lower hσ hσf hα h _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ i hgap
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hinf := information_le (J := Empty) T T' hR ω (rate rc Δ s) ω' (rate rc Δ s') (hk s ω hbx hwx hWx)
    (hk s' ω' hby hwy hWy) _ hE (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) 0 0
    (fun e => e.elim) (fun e => e.elim) σ2 σf2
  have e1 : (G*(2*W/(1-(rc+Δm))^(2*K-1+1)*Δ^(2*K-1)))^2/(σ2:ℝ) =
      (G*(2*W/(1-(rc+Δm))^(2*K-1+1)))^2/σ2*(Δ^(2*K-1))^2 := by ring
  rw [e1] at hinf
  simpa [Econ.price] using hinf

/-- The class of tagged records of the members `Θ`: prices and the flows `f_{i,t} = φ_i ∑_{u ≤ t} r_i^{t-u} υ_u` of all
groups. -/
def tagFamily (rc Δ : ℝ) (Θ : Set (Econ K)) (τ : Econ K → Fin K → ℝ) : Set (Member (Fin K) K) :=
  {p | ∃ x ∈ Θ, p = ⟨x.price rc Δ, fun i => taggedFlowImpulse (x.φ i) (rate rc Δ x.s i) (x.price rc Δ), τ x⟩}

/-- **Tagged records.** Two members with one closed loop and the same price weights, whose memories lie in the window
and whose flow weights differ by at most `Lf Δ`. -/
theorem rate_lower {a κ B H G : ℝ} (hR : RespBound a κ B H G) (T T' : ℕ) (vmax Lf : ℝ)
    (rc Δ Δm W : ℝ) (hΔ : 0 < Δ) (hΔm : Δ ≤ Δm) (hrc : Δm ≤ rc) (hwin : rc+Δm < 1) (hB : W/(1-(rc+Δm)) ≤ B)
    (s s' ω φ φ' : Fin K → ℝ) (hbx : ∀ i, |s i| ≤ 1) (hby : ∀ i, |s' i| ≤ 1) (hω : ∀ i, 0 ≤ ω i) (hWω : ∑ i, ω i = W)
    (hφ : ∀ i, |φ i| ≤ vmax) (hφ' : ∀ i, |φ' i| ≤ vmax) (hφd : ∀ i, |φ i-φ' i| ≤ Lf*Δ) (Θ : Set (Econ K))
    (τ : Econ K → Fin K → ℝ) (hx : ⟨s, ω, a, κ, φ⟩ ∈ Θ) (hy : ⟨s', ω, a, κ, φ'⟩ ∈ Θ) (N : ℕ) (σ2 σf2 : ℝ≥0)
    (hσ : σ2 ≠ 0)
    (hσf : σf2 ≠ 0) (tol α : ℝ) (hα : α ≤ 1/2) (i : Fin K) (hgap : 2*tol < |τ ⟨s, ω, a, κ, φ⟩ i-τ ⟨s', ω, a, κ, φ'⟩ i|)
    (h : Recovers N T T' σ2 σf2 tol α (tagFamily rc Δ Θ τ)) :
    4*(1-2*α)^2 ≤ N*(((G*(2*W/(1-(rc+Δm))^2))^2/σ2+K*((vmax/(1-(rc+Δm))*(G*(2*W/(1-(rc+Δm))^2))+
      (Lf/(1-(rc+Δm))+2*vmax/(1-(rc+Δm))^2)*H)^2/σf2))*Δ^2) := by
  set ρ := rc+Δm with hρ
  have h1 : 0 < 1-ρ := by linarith
  have hr (z : Fin K → ℝ) (hb : ∀ i, |z i| ≤ 1) (i : Fin K) : rate rc Δ z i ∈ Icc 0 ρ := rate_mem hΔ hΔm hrc hb i
  have hvm0 : 0 ≤ vmax := (abs_nonneg _).trans (hφ i)
  have hdr (i : Fin K) : |rate rc Δ s i-rate rc Δ s' i| ≤ 2*Δ := by
    have a1 := abs_le.mp (hbx i); have a2 := abs_le.mp (hby i)
    unfold rate
    rw [show rc+Δ*s i-(rc+Δ*s' i) = Δ*(s i-s' i) by ring, abs_mul, abs_of_pos hΔ, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hΔ.le
  have hk (z : Fin K → ℝ) (hb : ∀ i, |z i| ≤ 1) := kern_l1 ω (rate rc Δ z) ρ B hω (fun i => (hr z hb i).1)
    (fun i => (hr z hb i).2) hwin (by rw [hWω]; exact hB)
  have hE (n : ℕ) : (∑ m ∈ Finset.range n, |kern ω (rate rc Δ s) m-kern ω (rate rc Δ s') m|) ≤ 2*W/(1-ρ)^2*Δ := by
    calc (∑ m ∈ Finset.range n, |kern ω (rate rc Δ s) m-kern ω (rate rc Δ s') m|)
        ≤ ∑ m ∈ Finset.range n, ∑ i, |ω i*rate rc Δ s i^m-ω i*rate rc Δ s' i^m| :=
          Finset.sum_le_sum fun m _ => by
            unfold kern; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ m ∈ Finset.range n, |ω i*rate rc Δ s i^m-ω i*rate rc Δ s' i^m| := Finset.sum_comm
      _ ≤ ∑ i, ω i*(2*Δ)/(1-ρ)^2 := Finset.sum_le_sum fun i _ => by
          have := geo_gap (ω i) (ω i) _ _ ρ (hr s hbx i).1 (hr s hbx i).2 (hr s' hby i).1 (hr s' hby i).2 hwin n
          rw [sub_self, abs_zero, zero_div, zero_add, abs_of_nonneg (hω i)] at this
          refine this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdr i) (hω i)) (by positivity))
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul, hWω]; ring
  have hl := recovers_lower hσ hσf hα h _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ i hgap
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hinf := information_le (J := Fin K) T T' hR ω (rate rc Δ s) ω (rate rc Δ s') (hk s hbx) (hk s' hby)
    _ hE φ (rate rc Δ s) φ' (rate rc Δ s') (vmax/(1-ρ)) ((Lf/(1-ρ)+2*vmax/(1-ρ)^2)*Δ)
    (fun i => (geo_l1 _ _ ρ (hr s hbx i).1 (hr s hbx i).2 hwin T').trans (div_le_div_of_nonneg_right (hφ i) h1.le))
    (fun i => by
      refine (geo_gap _ _ _ _ ρ (hr s hbx i).1 (hr s hbx i).2 (hr s' hby i).1 (hr s' hby i).2 hwin T').trans ?_
      have g1 : |φ i-φ' i|/(1-ρ) ≤ Lf*Δ/(1-ρ) := div_le_div_of_nonneg_right (hφd i) h1.le
      have g2 : |φ' i| * |rate rc Δ s i-rate rc Δ s' i|/(1-ρ)^2 ≤ vmax*(2*Δ)/(1-ρ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul (hφ' i) (hdr i) (abs_nonneg _) hvm0) (by positivity)
      calc _ ≤ Lf*Δ/(1-ρ)+vmax*(2*Δ)/(1-ρ)^2 := add_le_add g1 g2
        _ = _ := by ring) σ2 σf2
  rw [Fintype.card_fin] at hinf
  refine hinf.trans (le_of_eq ?_)
  ring

end Lower

section Counts

/-- From the numbers that suffice and the numbers that are necessary to the least count, with constants free of the
spacing. -/
theorem count_bounds (R : ℕ → Prop) (A B Δ : ℝ) (n : ℕ) (hA : 0 < A) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hup : ∀ N : ℕ, A/Δ^n ≤ N → R N) (hlow : ∀ N : ℕ, R N → B/Δ^n ≤ N) :
    R (sInf {N | R N}) ∧ B/Δ^n ≤ (sInf {N | R N} : ℕ) ∧ ((sInf {N | R N} : ℕ) : ℝ) ≤ (A+1)/Δ^n := by
  have hp : 0 < Δ^n := pow_pos hΔ n
  have hx : 0 < A/Δ^n := div_pos hA hp
  have hceil : R ⌈A/Δ^n⌉₊ := hup _ (Nat.le_ceil _)
  have hmem : R (sInf {N | R N}) := Nat.sInf_mem (s := {N | R N}) ⟨_, hceil⟩
  refine ⟨hmem, hlow _ hmem, ?_⟩
  have h1 : ((sInf {N | R N} : ℕ) : ℝ) ≤ (⌈A/Δ^n⌉₊ : ℝ) := by exact_mod_cast Nat.sInf_le hceil
  have h2 := (Nat.ceil_lt_add_one hx.le).le
  have h3 : 1 ≤ 1/Δ^n := by rw [le_div_iff₀ hp, one_mul]; exact pow_le_one₀ hΔ.le hΔ1
  calc _ ≤ A/Δ^n+1/Δ^n := by linarith
    _ = _ := by ring

/-- An exponential tail below a level: `M 2 exp(-x) ≤ α` once `x ≥ log(2M/α)`. -/
theorem tail_small {M x α : ℝ} (hM : 0 < M) (hα : 0 < α) (hx : Real.log (2*M/α) ≤ x) : M*(2*Real.exp (-x)) ≤ α := by
  have h1 : Real.exp (-x) ≤ α/(2*M) := by
    calc Real.exp (-x) ≤ Real.exp (-Real.log (2*M/α)) := Real.exp_le_exp.mpr (by linarith)
      _ = α/(2*M) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc M*(2*Real.exp (-x)) ≤ M*(2*(α/(2*M))) := by gcongr
    _ = α := by field_simp

end Counts

end Paper1Revision95B
