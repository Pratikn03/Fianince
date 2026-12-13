import CurrentProofs.Paper1ChoiceTargetK
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.EReal.Basic

/-!
# Paper 1, revision 95e, part 5: when an audit trail is chosen (Proposition T4.5 `prop:choice`)

`Paper1ChoiceTargetK` proves the steps for `c_t = T̄ x_t²`, `c_p = T̄ x_p^n` with `x_t`, `x_p` given. Here the statement
is the printed one: the constants `c_p, c_t`, the cycle `T̄` and the number of groups `K ≥ 2` are given, the three
spacings are the printed roots, the choice is the comparison of the two expected losses, and the number of markets is a
positive integer. New are the strict increase before `Δη_p`, the sign of `G` beyond it, the limit zero at infinity, the
interval as a set, the threshold `M*` with the value `∞`, and that the interval grows strictly when `F > 0`.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set CurrentMM

/-- Price-only attribution time `c_p Δη^{-(4K-2)}`. -/
noncomputable def timePrice (cp : ℝ) (K : ℕ) (x : ℝ) : ℝ := cp/x^(4*K-2)

/-- Attribution time with class-tagged records, `c_t Δη^{-2}`. -/
noncomputable def timeTags (ct x : ℝ) : ℝ := ct/x^2

/-- The delay saved, `G = min{T̄, T_p} - min{T̄, T_t}`. -/
noncomputable def delaySaved (Tbar cp ct : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  min Tbar (timePrice cp K x)-min Tbar (timeTags ct x)

/-- Expected loss without disclosure, over `M` markets. -/
noncomputable def lossPrice (Tbar cp ℓ : ℝ) (K M : ℕ) (x : ℝ) : ℝ := M*ℓ*min Tbar (timePrice cp K x)

/-- Expected loss with disclosure. -/
noncomputable def lossTrail (Tbar ct ℓ F c : ℝ) (M : ℕ) (x : ℝ) : ℝ := F+M*c+M*ℓ*min Tbar (timeTags ct x)

/-- `Δη_t = (c_t/T̄)^{1/2}`. -/
noncomputable def spacingT (Tbar ct : ℝ) : ℝ := (ct/Tbar)^((1:ℝ)/2)

/-- `Δη_p = (c_p/T̄)^{1/(4K-2)}`. -/
noncomputable def spacingP (Tbar cp : ℝ) (K : ℕ) : ℝ := (cp/Tbar)^((1:ℝ)/(4*K-2))

/-- `(c_p/c_t)^{1/(4K-4)}`. -/
noncomputable def spacingZero (cp ct : ℝ) (K : ℕ) : ℝ := (cp/ct)^((1:ℝ)/(4*K-4))

/-- The spacings at which the supervisor strictly prefers disclosure. -/
def chosen (Tbar cp ct ℓ F c : ℝ) (K M : ℕ) : Set ℝ :=
  {x | 0 < x ∧ lossTrail Tbar ct ℓ F c M x < lossPrice Tbar cp ℓ K M x}

/-- `M* = F/(ℓG* - c)`, and `∞` if `ℓG* ≤ c`. -/
noncomputable def marketThreshold (Gs ℓ F c : ℝ) : EReal := if ℓ*Gs ≤ c then ⊤ else ((F/(ℓ*Gs-c) : ℝ) : EReal)

section Choice

variable {Tbar cp ct : ℝ} {K : ℕ}

theorem delaySaved_eq (Tbar cp ct : ℝ) (K : ℕ) : delaySaved Tbar cp ct K = p1Gap Tbar cp ct (4*K-2) := rfl

theorem root_pow {y e : ℝ} {n : ℕ} (hy : 0 < y) (hn : n ≠ 0) (he : e = n) : (y^((1:ℝ)/e))^n = y := by
  rw [he, one_div]; exact Real.rpow_inv_natCast_pow hy.le hn

theorem spacing_facts (hT : 0 < Tbar) (hcp : 0 < cp) (hct : 0 < ct) (hK : 2 ≤ K) :
    0 < spacingT Tbar ct ∧ 0 < spacingP Tbar cp K ∧ 0 < spacingZero cp ct K ∧ Tbar*spacingT Tbar ct^2 = ct ∧
      Tbar*spacingP Tbar cp K^(4*K-2) = cp ∧ ct*spacingZero cp ct K^(4*K-4) = cp := by
  have e2 : ((4:ℝ)*K-2) = ((4*K-2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e4 : ((4:ℝ)*K-4) = ((4*K-4 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨Real.rpow_pos_of_pos (div_pos hct hT) _, Real.rpow_pos_of_pos (div_pos hcp hT) _,
    Real.rpow_pos_of_pos (div_pos hcp hct) _, ?_, ?_, ?_⟩
  · unfold spacingT
    rw [root_pow (div_pos hct hT) two_ne_zero (by norm_num)]; field_simp
  · unfold spacingP
    rw [root_pow (div_pos hcp hT) (by omega) e2]; field_simp
  · unfold spacingZero
    rw [root_pow (div_pos hcp hct) (by omega) e4]; field_simp

/-- **T4.5(i).** The supervisor strictly prefers disclosure exactly when `F/M + c < ℓ G(Δη)`. -/
theorem appendix_T4_5_i (Tbar cp ct ℓ F c : ℝ) (K : ℕ) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    lossTrail Tbar ct ℓ F c M x < lossPrice Tbar cp ℓ K M x ↔ F/M+c < ℓ*delaySaved Tbar cp ct K x :=
  p1_choice_prefers_iff (Nat.cast_pos.mpr hM)

theorem spacing_order (hT : 0 < Tbar) (hcp : 0 < cp) (hct : 0 < ct) (hK : 2 ≤ K)
    (h : spacingT Tbar ct < spacingP Tbar cp K) : spacingP Tbar cp K < spacingZero cp ct K := by
  obtain ⟨ht, hp, h0, et, ep, e0⟩ := spacing_facts (K := K) hT hcp hct hK
  set xt := spacingT Tbar ct
  set xp := spacingP Tbar cp K
  set x0 := spacingZero cp ct K
  have hm : 4*K-2 = (4*K-4)+2 := by omega
  have h1 : ct*xp^(4*K-4) < ct*x0^(4*K-4) := by
    rw [e0, ← ep, ← et, hm, pow_add]
    have h2 : xt^2 < xp^2 := pow_lt_pow_left₀ h ht.le two_ne_zero
    have h3 : 0 < Tbar*xp^(4*K-4) := mul_pos hT (pow_pos hp _)
    nlinarith
  exact lt_of_pow_lt_pow_left₀ _ h0.le (lt_of_mul_lt_mul_left h1 hct.le)

/-- Beyond `Δη_p`, `G = (c_p - c_t Δη^{4K-4})/Δη^{4K-2}`. -/
theorem delaySaved_high (hT : 0 < Tbar) (hcp : 0 < cp) (hct : 0 < ct) (hK : 2 ≤ K)
    (h : spacingT Tbar ct < spacingP Tbar cp K) {x : ℝ} (hx : spacingP Tbar cp K ≤ x) :
    delaySaved Tbar cp ct K x = cp/x^(4*K-2)-ct/x^2 ∧
      delaySaved Tbar cp ct K x = (cp-ct*x^(4*K-4))/x^(4*K-2) := by
  obtain ⟨ht, hp, h0, et, ep, e0⟩ := spacing_facts (K := K) hT hcp hct hK
  have hx0 : 0 < x := hp.trans_le hx
  have h1 := p1_gap_eq_high (n := 4*K-2) hT ht h (by omega) hx
  rw [ep, et] at h1
  refine ⟨h1, ?_⟩
  rw [delaySaved_eq, h1, show 4*K-2 = (4*K-4)+2 by omega, pow_add]
  have := hx0.ne'
  field_simp

/-- **T4.5(ii), the shape of `G`.** Zero up to `Δη_t`; strictly increasing on `(Δη_t, Δη_p]`, with the largest value
over all spacings `G* = T̄ - T_t(Δη_p) > 0` at `Δη_p`; beyond `Δη_p` strictly decreasing wherever it is positive,
which is exactly up to `(c_p/c_t)^{1/(4K-4)}`; negative after that point, with limit zero. -/
theorem appendix_T4_5_ii_shape (hT : 0 < Tbar) (hcp : 0 < cp) (hct : 0 < ct) (hK : 2 ≤ K)
    (h : spacingT Tbar ct < spacingP Tbar cp K) :
    (∀ x, 0 < x → x ≤ spacingT Tbar ct → delaySaved Tbar cp ct K x = 0) ∧
    StrictMonoOn (delaySaved Tbar cp ct K) (Ioc (spacingT Tbar ct) (spacingP Tbar cp K)) ∧
    (delaySaved Tbar cp ct K (spacingP Tbar cp K) = Tbar-timeTags ct (spacingP Tbar cp K) ∧
      0 < Tbar-timeTags ct (spacingP Tbar cp K) ∧
      ∀ x, 0 < x → delaySaved Tbar cp ct K x ≤ Tbar-timeTags ct (spacingP Tbar cp K)) ∧
    (∀ y z, spacingP Tbar cp K ≤ y → y < z → 0 < delaySaved Tbar cp ct K z →
      delaySaved Tbar cp ct K z < delaySaved Tbar cp ct K y) ∧
    (∀ x, spacingP Tbar cp K ≤ x → (0 < delaySaved Tbar cp ct K x ↔ x < spacingZero cp ct K)) ∧
    (∀ x, spacingZero cp ct K < x → delaySaved Tbar cp ct K x < 0) ∧
    Tendsto (delaySaved Tbar cp ct K) atTop (𝓝 0) := by
  obtain ⟨ht, hp, h0, et, ep, e0⟩ := spacing_facts (K := K) hT hcp hct hK
  have hord := spacing_order hT hcp hct hK h
  have hhigh {x : ℝ} (hx : spacingP Tbar cp K ≤ x) := delaySaved_high hT hcp hct hK h hx
  have hmid {x : ℝ} (h1 : spacingT Tbar ct < x) (h2 : x ≤ spacingP Tbar cp K) :
      delaySaved Tbar cp ct K x = Tbar-ct/x^2 := by
    have := p1_gap_eq_mid (n := 4*K-2) hT ht (by omega) h1 h2
    rwa [ep, et] at this
  have hm : 4*K-2 = (4*K-4)+2 := by omega
  have hstar : delaySaved Tbar cp ct K (spacingP Tbar cp K) = Tbar-timeTags ct (spacingP Tbar cp K) := hmid h le_rfl
  refine ⟨fun x hx hxt => ?_, fun y hy z hz hyz => ?_, ⟨hstar, ?_, fun x hx => ?_⟩, fun y z hy hyz hz => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := p1_gap_eq_zero (n := 4*K-2) hT ht h (by omega) hx hxt
    rwa [ep, et] at this
  · rw [hmid hy.1 hy.2, hmid hz.1 hz.2]
    have hy0 : 0 < y := ht.trans hy.1
    have := div_lt_div_of_pos_left hct (pow_pos hy0 2) (pow_lt_pow_left₀ hyz hy0.le two_ne_zero)
    linarith
  · have := p1_gap_max_pos hT ht h (4*K-4)
    rw [← hm, ep, et] at this
    rw [← hstar]; exact this
  · have := p1_gap_max hT ht h (4*K-4) hx
    rw [← hm, ep, et] at this
    rw [← hstar]; exact this
  · have := p1_gap_strictAnti_high hT ht h (4*K-4) hy hyz
    rw [← hm, ep, et] at this
    exact this hz
  · have hx0 : 0 < x := hp.trans_le hx
    rw [(hhigh hx).2, div_pos_iff_of_pos_right (pow_pos hx0 _), sub_pos,
      show ct*x^(4*K-4) < cp ↔ ct*x^(4*K-4) < ct*spacingZero cp ct K^(4*K-4) by rw [e0],
      mul_lt_mul_iff_right₀ hct]
    exact pow_lt_pow_iff_left₀ hx0.le h0.le (by omega)
  · have hx0 : 0 < x := h0.trans hx
    rw [(hhigh (hord.trans hx).le).2]
    refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (pow_pos hx0 _)
    calc cp = ct*spacingZero cp ct K^(4*K-4) := e0.symm
      _ < ct*x^(4*K-4) := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx h0.le (by omega)) hct
  · have h1 : Tendsto (fun x : ℝ => cp/x^(4*K-2)-ct/x^2) atTop (𝓝 (0-0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))).sub
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (spacingP Tbar cp K)] with x hx
    exact (hhigh hx).1.symm

/-- **T4.5(ii), the spacings at which disclosure is chosen.** They form an interval inside
`(Δη_t, (c_p/c_t)^{1/(4K-4)})`, which contains `Δη_p` unless it is empty: for `Δη ≤ Δη_t` and for
`Δη ≥ (c_p/c_t)^{1/(4K-4)}` disclosure is never chosen. Costs `F, c ≥ 0`, any number `M ≥ 1` of markets. -/
theorem appendix_T4_5_ii_interval (hT : 0 < Tbar) (hcp : 0 < cp) (hct : 0 < ct) (hK : 2 ≤ K)
    (h : spacingT Tbar ct < spacingP Tbar cp K) {ℓ F c : ℝ} (hℓ : 0 < ℓ) (hF : 0 ≤ F) (hc : 0 ≤ c) {M : ℕ}
    (hM : 0 < M) :
    (chosen Tbar cp ct ℓ F c K M).OrdConnected ∧
    chosen Tbar cp ct ℓ F c K M ⊆ Ioo (spacingT Tbar ct) (spacingZero cp ct K) ∧
    ((chosen Tbar cp ct ℓ F c K M).Nonempty → spacingP Tbar cp K ∈ chosen Tbar cp ct ℓ F c K M) := by
  obtain ⟨ht, hp, h0, et, ep, e0⟩ := spacing_facts (K := K) hT hcp hct hK
  obtain ⟨hz, -, ⟨hstar, -, hmax⟩, -, hpos, -, -⟩ := appendix_T4_5_ii_shape hT hcp hct hK h
  have hm : 4*K-2 = (4*K-4)+2 := by omega
  have hlev : 0 ≤ F/M+c := add_nonneg (div_nonneg hF (Nat.cast_nonneg M)) hc
  have hmem (x : ℝ) : x ∈ chosen Tbar cp ct ℓ F c K M ↔ 0 < x ∧ F/M+c < ℓ*delaySaved Tbar cp ct K x := by
    rw [← appendix_T4_5_i Tbar cp ct ℓ F c K hM]; rfl
  have hGpos {x : ℝ} (hx : F/M+c < ℓ*delaySaved Tbar cp ct K x) : 0 < delaySaved Tbar cp ct K x :=
    pos_of_mul_pos_right (hlev.trans_lt hx) hℓ.le
  refine ⟨⟨fun y hy w hw z hzz => ?_⟩, fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · rw [hmem] at hy hw ⊢
    refine ⟨hy.1.trans_le hzz.1, ?_⟩
    rcases hzz.1.eq_or_lt with rfl | hyz
    · exact hy.2
    rcases hzz.2.eq_or_lt with rfl | hzw
    · exact hw.2
    have hi := p1_gap_superlevel_interval hT ht h (4*K-4)
      (lev := min (delaySaved Tbar cp ct K y) (delaySaved Tbar cp ct K w)) (lt_min (hGpos hy.2) (hGpos hw.2))
      hy.1 hyz hzw (by rw [← hm, ep, et]; exact min_le_left _ _) (by rw [← hm, ep, et]; exact min_le_right _ _)
    rw [← hm, ep, et] at hi
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hi hℓ.le)
    rcases min_choice (delaySaved Tbar cp ct K y) (delaySaved Tbar cp ct K w) with e | e <;> rw [e]
    · exact hy.2
    · exact hw.2
  · rw [hmem] at hx
    have hG := hGpos hx.2
    have h1 : spacingT Tbar ct < x := by
      by_contra hn
      rw [hz x hx.1 (not_lt.mp hn)] at hG; exact lt_irrefl _ hG
    refine ⟨h1, ?_⟩
    rcases le_total (spacingP Tbar cp K) x with h2 | h2
    · exact (hpos x h2).mp hG
    · exact h2.trans_lt (spacing_order hT hcp hct hK h)
  · rw [hmem] at hx ⊢
    refine ⟨hp, hx.2.trans_le (mul_le_mul_of_nonneg_left ?_ hℓ.le)⟩
    rw [hstar]; exact hmax x hx.1

/-- **T4.5(iii).** The interval is nonempty exactly when `M > M* = F/(ℓG* - c)`, with `M* = ∞` if `ℓG* ≤ c`. It does not
shrink when `M` grows, and when `F > 0` and it is nonempty at the larger `M` it grows strictly. -/
theorem appendix_T4_5_iii (hT : 0 < Tbar) (hcp : 0 < cp) (hct : 0 < ct) (hK : 2 ≤ K)
    (h : spacingT Tbar ct < spacingP Tbar cp K) {ℓ F c : ℝ} (hℓ : 0 < ℓ) (hF : 0 ≤ F) (hc : 0 ≤ c) :
    (∀ M : ℕ, 0 < M → ((chosen Tbar cp ct ℓ F c K M).Nonempty ↔
      marketThreshold (Tbar-timeTags ct (spacingP Tbar cp K)) ℓ F c < ((M : ℝ) : EReal))) ∧
    (∀ M M' : ℕ, 0 < M → M ≤ M' → chosen Tbar cp ct ℓ F c K M ⊆ chosen Tbar cp ct ℓ F c K M') ∧
    (∀ M M' : ℕ, 0 < M → M < M' → 0 < F → (chosen Tbar cp ct ℓ F c K M').Nonempty →
      chosen Tbar cp ct ℓ F c K M ⊂ chosen Tbar cp ct ℓ F c K M') := by
  obtain ⟨ht, hp, h0, et, ep, e0⟩ := spacing_facts (K := K) hT hcp hct hK
  obtain ⟨hz, -, ⟨hstar, -, hmax⟩, -, -, -, -⟩ := appendix_T4_5_ii_shape hT hcp hct hK h
  have hmem {M : ℕ} (hM : 0 < M) (x : ℝ) : x ∈ chosen Tbar cp ct ℓ F c K M ↔
      0 < x ∧ F/M+c < ℓ*delaySaved Tbar cp ct K x := by
    rw [← appendix_T4_5_i Tbar cp ct ℓ F c K hM]; rfl
  have hsub (M M' : ℕ) (hM : 0 < M) (hMM : M ≤ M') :
      chosen Tbar cp ct ℓ F c K M ⊆ chosen Tbar cp ct ℓ F c K M' := fun x hx => by
    rw [hmem hM] at hx
    rw [hmem (hM.trans_le hMM)]
    exact ⟨hx.1, p1_choice_widens hF (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hMM) hx.2⟩
  refine ⟨fun M hM => ?_, hsub, fun M M' hM hMM hF0 hne => ?_⟩
  · have hMr : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have h1 : (chosen Tbar cp ct ℓ F c K M).Nonempty ↔
        F/M+c < ℓ*(Tbar-timeTags ct (spacingP Tbar cp K)) := by
      constructor
      · intro hne
        have := (appendix_T4_5_ii_interval hT hcp hct hK h hℓ hF hc hM).2.2 hne
        rw [hmem hM, hstar] at this; exact this.2
      · intro hlt
        exact ⟨spacingP Tbar cp K, (hmem hM _).mpr ⟨hp, by rw [hstar]; exact hlt⟩⟩
    rw [h1]
    unfold marketThreshold
    split_ifs with hle
    · simp only [not_top_lt, iff_false]
      exact p1_choice_never hF hMr hle
    · rw [EReal.coe_lt_coe_iff]
      exact p1_choice_Mstar_iff hMr (not_le.mp hle)
  · refine ⟨hsub M M' hM hMM.le, fun hback => ?_⟩
    have hM' := hM.trans hMM
    have hMr : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have hpM' := (appendix_T4_5_ii_interval hT hcp hct hK h hℓ hF hc hM').2.2 hne
    have hpM := (hmem hM _).mp (hback hpM')
    have hcont : ContinuousOn (fun x => ℓ*delaySaved Tbar cp ct K x) (Icc (spacingT Tbar ct) (spacingP Tbar cp K)) := by
      unfold delaySaved timePrice timeTags
      have hne0 : ∀ x ∈ Icc (spacingT Tbar ct) (spacingP Tbar cp K), x ≠ 0 := fun x hx => (ht.trans_le hx.1).ne'
      exact continuousOn_const.mul ((continuousOn_const.inf (continuousOn_const.div (by fun_prop) fun x hx =>
        pow_ne_zero _ (hne0 x hx))).sub (continuousOn_const.inf (continuousOn_const.div (by fun_prop) fun x hx =>
        pow_ne_zero _ (hne0 x hx))))
    have hlev : 0 < F/M+c := add_pos_of_pos_of_nonneg (div_pos hF0 hMr) hc
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc h.le hcont
      ⟨by simp only [hz _ ht le_rfl, mul_zero]; exact hlev.le, hpM.2.le⟩
    simp only at hxeq
    have hx0 : 0 < x := ht.trans_le hx.1
    have hlt : F/M'+c < F/M+c := by
      have := div_lt_div_of_pos_left hF0 hMr (Nat.cast_lt.mpr hMM)
      linarith
    have hxM' : x ∈ chosen Tbar cp ct ℓ F c K M' := (hmem hM' x).mpr ⟨hx0, by rw [hxeq]; exact hlt⟩
    have hxM := (hmem hM x).mp (hback hxM')
    rw [hxeq] at hxM
    exact lt_irrefl _ hxM.2

end Choice

/-- The interval can be empty and can be nonempty: with `K = 2`, `T̄ = 1`, `c_t = 1`, `c_p = 64`, `ℓ = 1`, `F = 1` and
`c = 0`, it is empty for one market and nonempty for two. -/
theorem appendix_T4_5_example : spacingT 1 1 < spacingP 1 64 2 ∧
    ¬ (chosen 1 64 1 1 1 0 2 1).Nonempty ∧ (chosen 1 64 1 1 1 0 2 2).Nonempty := by
  have hp : spacingP 1 64 2 = 2 := by
    unfold spacingP
    rw [show (64:ℝ)/1 = 2^(6:ℕ) by norm_num, show (1:ℝ)/(4*(2:ℕ)-2) = ((6:ℕ):ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have ht : spacingT 1 1 = 1 := by unfold spacingT; simp
  have h : spacingT 1 1 < spacingP 1 64 2 := by rw [hp, ht]; norm_num
  have h3 := (appendix_T4_5_iii one_pos (by norm_num : (0:ℝ) < 64) one_pos le_rfl h one_pos zero_le_one
    (le_refl (0:ℝ))).1
  have hthr : marketThreshold (1-timeTags 1 (spacingP 1 64 2)) 1 1 0 = ((4/3 : ℝ) : EReal) := by
    rw [hp]; unfold marketThreshold timeTags
    rw [ite_eq_right (by norm_num)]; norm_num
  refine ⟨h, ?_, ?_⟩
  · rw [h3 1 one_pos, hthr, EReal.coe_lt_coe_iff]; norm_num
  · rw [h3 2 two_pos, hthr, EReal.coe_lt_coe_iff]; norm_num

end Paper1Revision95E
