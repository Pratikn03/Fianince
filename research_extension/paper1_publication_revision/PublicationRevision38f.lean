import PublicationRevision38a
import PublicationRevision38e

/-!
# Paper 1, Revision 38f: record filters and record-length asymptotics for 7.4(ii)
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open Matrix
open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision35

namespace Paper1Revision38


/-- The pricing-error record of a population in the class: summable taps with effective
budget at most `1 - m`, and a summable causal inverse filter satisfying the recursion. -/
theorem class_record_filter {κ : Type*} (s : Finset κ) (w r : κ → ℝ)
    (a t c θ b μ f D R δ ν κp m : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s w r D R δ ν κp m) :
    let φ := populationTap s w r D a (dealerImpact a t c D)
    Summable (fun j => ‖φ j‖) ∧ (∑' j, ‖φ j‖) ≤ 1 - m ∧
      Summable (fun j => ‖causalInverse φ j‖) ∧ causalInverse φ 0 = 1 ∧
      ∀ k, causalInverse φ (k + 1) =
        ∑ j ∈ Finset.range (k + 1), φ j * causalInverse φ (k - j) := by
  intro φ
  obtain ⟨hw, hr, hD, _, _, _, _, _, _, _, hbud⟩ := hcls
  have hφb := finite_population_uniform_taps s w r a t c b μ f D (∑ i ∈ s, w i) ha ht hc hb0 hμ
    hf hfμ hD le_rfl hw hr
  set A := 1 + (c / t) * ((∑ i ∈ s, w i) / μ) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
    positivity
  have hgeo := (summable_geometric_of_lt_one hb0 hb1).mul_left A
  have hφs : Summable (fun j => ‖φ j‖) :=
    hgeo.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by rw [Real.norm_eq_abs]; exact hφb j)
  have hD0 : 0 < D := by linarith [hD.1]
  have hIDp := (dealerImpact_pos a t c f D ha ht hc hf hD).1
  have hbudeq := finite_population_ar_budget s w r a D (dealerImpact a t c D) b hD0 ha
    (by linarith [hD.1]) hIDp.le hb1 (by linarith [hD.1]) hw hr
  have hb : (∑' j, ‖φ j‖) ≤ 1 - m := by rw [hbudeq]; exact hbud
  obtain ⟨ρ, hρ, hρb⟩ := uniform_weighted_ar_budget A b m hA0 hb0 hb1 hm
  have hρb' := hρb φ (by simpa only [Real.norm_eq_abs] using hφs)
    (by simpa only [Real.norm_eq_abs] using hb) hφb
  have hψ := causal_inverse_geometric_envelope φ (causalInverse φ) ρ (hb0.trans_lt hρ.1)
    (causalInverse_zero φ) (causalInverse_rec φ) hρb'
  refine ⟨hφs, hb, ?_, causalInverse_zero φ, causalInverse_rec φ⟩
  exact (summable_geometric_of_lt_one (hb0.trans hρ.1.le) hρ.2).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => by rw [Real.norm_eq_abs]; exact hψ j)



/-- All eventual numerical conditions used in the final assembly of 7.4(ii). -/
theorem eventual_record_length (x0 c0 τ K s : ℝ) (hx0 : 0 < x0) (hc0 : 0 < c0) (hτ : 0 < τ)
    (hK : 0 < K) (hs : 0 < s) :
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      1 ≤ Real.log T ∧ c0 * Real.log T ^ 4 ≤ x0 * Real.sqrt T ∧
      1 / Real.log T ^ 4 + Real.sqrt 2 * c0 / Real.sqrt T ≤ τ ∧
      1 ≤ c0 * Real.sqrt T ∧ Real.log T ^ 6 ≤ K * (T:ℝ) ^ s := by
  have hlog := Real.tendsto_log_atTop
  have e1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := hlog.eventually_ge_atTop 1
  have e2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ ((4:ℕ):ℝ) ≤ (x0 / c0) * x ^ (1/2:ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
      (by positivity : (0:ℝ) < x0 / c0)
    filter_upwards [this, e1, eventually_gt_atTop 0] with x hx h1 hxp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    exact hx
  have e3 : ∀ᶠ x : ℝ in atTop, 2 / τ ≤ Real.log x ^ 4 :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp hlog |>.eventually_ge_atTop _
  have e4 : ∀ᶠ x : ℝ in atTop, (2 * Real.sqrt 2 * c0 / τ) ^ 2 + (1 / c0) ^ 2 ≤ x :=
    eventually_ge_atTop _
  have e5 : ∀ᶠ x : ℝ in atTop, Real.log x ^ ((6:ℕ):ℝ) ≤ K * x ^ s := by
    have := (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) hs).bound hK
    filter_upwards [this, e1, eventually_gt_atTop 0] with x hx h1 hxp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    exact hx
  have hall := tendsto_natCast_atTop_atTop.eventually (e1.and (e2.and (e3.and (e4.and e5))))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hall
  refine ⟨T0, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT0 T hT
  have hTpos : (0:ℝ) < T := by
    have : (1/c0)^2 ≤ (T:ℝ) := le_trans (by nlinarith [sq_nonneg (2 * Real.sqrt 2 * c0 / τ)]) h4
    exact lt_of_lt_of_le (by positivity) this
  have hsq : Real.sqrt T = (T:ℝ) ^ (1/2:ℝ) := Real.sqrt_eq_rpow T
  rw [Real.rpow_natCast] at h2 h5
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · rw [hsq]
    have := mul_le_mul_of_nonneg_left h2 hc0.le
    calc c0 * Real.log T ^ 4 ≤ c0 * (x0 / c0 * (T:ℝ) ^ (1/2:ℝ)) := this
      _ = x0 * (T:ℝ) ^ (1/2:ℝ) := by field_simp
  · have hL4 : 0 < Real.log T ^ 4 := by positivity
    have ha : 1 / Real.log T ^ 4 ≤ τ / 2 := by
      rw [div_le_iff₀ hL4]; rw [div_le_iff₀ hτ] at h3; linarith
    have hsT : 2 * Real.sqrt 2 * c0 / τ ≤ Real.sqrt T := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (1 / c0)]
    have hsp : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
    have hb : Real.sqrt 2 * c0 / Real.sqrt T ≤ τ / 2 := by
      rw [div_le_iff₀ hsp]; rw [div_le_iff₀ hτ] at hsT; linarith
    linarith
  · have hsT : 1 / c0 ≤ Real.sqrt T := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (2 * Real.sqrt 2 * c0 / τ)]
    rw [div_le_iff₀ hc0] at hsT; linarith


/-- The main term of Lemma A at `B = (log T)^(-4)` and `δ = c0 T^(-1/2)`. -/
theorem lemmaA_main_term (L T c0 h lg : ℝ) (hL : 1 ≤ L) (hT : 0 < T) (hc0 : 0 < c0)
    (hh0 : 0 < h) (hh1 : h < 1) (hlg : 0 < lg) (hlgL : lg ≤ L) :
    c0 ^ h * T ^ (-(h / 2)) / L ^ 5 ≤
      (1 / L ^ 4) ^ (1 - h) * (c0 / Real.sqrt T / Real.sqrt lg) ^ h := by
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < 1 / L ^ 4 := by positivity
  have hB1 : 1 / L ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hL
  have h1 : 1 / L ^ 4 ≤ (1 / L ^ 4) ^ (1 - h) := by
    have := Real.rpow_le_rpow_of_exponent_ge hB0 hB1 (show 1 - h ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hslg : 0 < Real.sqrt lg := Real.sqrt_pos.2 hlg
  have h2 : (c0 / Real.sqrt T / Real.sqrt L) ^ h ≤ (c0 / Real.sqrt T / Real.sqrt lg) ^ h := by
    apply Real.rpow_le_rpow (by positivity) _ hh0.le
    exact div_le_div_of_nonneg_left (by positivity) hslg (Real.sqrt_le_sqrt hlgL)
  have hsL1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL
  have h3 : Real.sqrt L ^ h ≤ L := by
    calc Real.sqrt L ^ h ≤ Real.sqrt L ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hsL1 hh1.le
      _ = Real.sqrt L := Real.rpow_one _
      _ ≤ L := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
  have h4 : (c0 / Real.sqrt T) ^ h = c0 ^ h * T ^ (-(h / 2)) := by
    rw [Real.div_rpow hc0.le hsT.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le, Real.rpow_neg hT.le,
      div_eq_mul_inv]
    congr 2; ring
  have h5 : c0 ^ h * T ^ (-(h / 2)) / L ^ 5 ≤ 1 / L ^ 4 * (c0 / Real.sqrt T / Real.sqrt L) ^ h := by
    rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _), h4]
    have hp : 0 < Real.sqrt L ^ h := by positivity
    have hX : 0 ≤ c0 ^ h * T ^ (-(h / 2)) := by positivity
    rw [show L ^ 5 = L ^ 4 * L by ring]
    rw [show 1 / L ^ 4 * (c0 ^ h * T ^ (-(h / 2)) / Real.sqrt L ^ h) =
      c0 ^ h * T ^ (-(h / 2)) / (L ^ 4 * Real.sqrt L ^ h) by field_simp]
    exact div_le_div_of_nonneg_left hX (by positivity)
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  calc c0 ^ h * T ^ (-(h / 2)) / L ^ 5 ≤ 1 / L ^ 4 * (c0 / Real.sqrt T / Real.sqrt L) ^ h := h5
    _ ≤ (1 / L ^ 4) ^ (1 - h) * (c0 / Real.sqrt T / Real.sqrt lg) ^ h :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- A moment depth with geometric tail below `δ` and logarithmic square root. -/
theorem depth_choice (b δ L : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL : 0 ≤ L) (hδL : Real.log (1 / δ) ≤ L) :
    ∃ N : ℕ, b ^ N ≤ δ ∧ Real.sqrt N ≤ (1 / Real.log (1 / b) + 1) * (L + 1) := by
  have hlb : Real.log b < 0 := Real.log_neg hb0 hb1
  have hlδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hq : 0 ≤ Real.log δ / Real.log b := (div_pos_of_neg_of_neg hlδ hlb).le
  refine ⟨⌈Real.log δ / Real.log b⌉₊, ?_, ?_⟩
  · have h1 := Nat.le_ceil (Real.log δ / Real.log b)
    rw [← Real.rpow_natCast]
    calc b ^ ((⌈Real.log δ / Real.log b⌉₊ : ℕ) : ℝ) ≤ b ^ (Real.log δ / Real.log b) :=
          Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le h1
      _ = δ := by
          rw [show Real.log δ / Real.log b = Real.logb b δ from rfl, Real.rpow_logb hb0 hb1.ne hδ0]
  · have h1 := (Nat.ceil_lt_add_one hq).le
    have hlb' : 0 < Real.log (1 / b) := by rw [one_div, Real.log_inv]; linarith
    have heq : Real.log δ / Real.log b = Real.log (1 / δ) / Real.log (1 / b) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_div_neg_eq]
    have h2 : Real.log δ / Real.log b ≤ L / Real.log (1 / b) := by
      rw [heq]; exact div_le_div_of_nonneg_right hδL hlb'.le
    set y := L / Real.log (1 / b) + 1
    have hy1 : 1 ≤ y := by have : 0 ≤ L / Real.log (1 / b) := by positivity
                           linarith
    have hN : ((⌈Real.log δ / Real.log b⌉₊ : ℕ) : ℝ) ≤ y := by linarith
    calc Real.sqrt _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hN
      _ ≤ y := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      _ ≤ (1 / Real.log (1 / b) + 1) * (L + 1) := by
          have : 0 ≤ 1 / Real.log (1 / b) := by positivity
          have : L / Real.log (1 / b) = 1 / Real.log (1 / b) * L := by ring
          nlinarith


theorem class_root_lt_one {κ : Type*} (s : Finset κ) (w r : κ → ℝ)
    (a t c θ b μ f D R δ ν κp m : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ)
    (hμ : 0 < μ) (hf : a + t < f) (hfμ : b + μ ≤ f) (k0 : κ) (hk0 : k0 ∈ s) (hwk : 0 < w k0)
    (hcls : InCutClass a t c θ b f s w r D R δ ν κp m) : R < 1 := by
  obtain ⟨hw, hr, hD, _, _, hR, _, hroot, _, _, _⟩ := hcls
  rcases lt_or_eq_of_le hR.2 with h | h
  · exact h
  · exfalso
    have h1mem : (1:ℝ) ∈ Icc f 1 := ⟨hD.1.trans hD.2, le_rfl⟩
    have hS : 0 < finiteStieltjes s w r 1 :=
      ((hwk).trans_le (Finset.single_le_sum hw hk0)).trans_le
        (finite_stieltjes_mass_bounds s w r b μ 1 hμ (hfμ.trans h1mem.1) le_rfl hw hr).1
    have := mul_pos (mul_pos hθ (dealerImpact_pos a t c f 1 ha ht hc hf h1mem).1) hS
    rw [h] at hroot; linarith




/-- Scales at record length `T`: `B = (log T)^(-4)`, `δ = c0 T^(-1/2)`. -/
theorem record_scales (L T c0 x0 τ : ℝ) (hL1 : 1 ≤ L) (hT : 0 < T) (hc0 : 0 < c0)
    (hx01 : x0 < 1) (hLT : L = Real.log T)
    (h2 : c0 * L ^ 4 ≤ x0 * Real.sqrt T) (h3 : 1 / L ^ 4 + Real.sqrt 2 * c0 / Real.sqrt T ≤ τ)
    (h4 : 1 ≤ c0 * Real.sqrt T) (h2' : c0 * L ^ 4 ≤ 1 / Real.sqrt 2 * Real.sqrt T) :
    let B := 1 / L ^ 4
    let δ := c0 / Real.sqrt T
    0 < B ∧ B ≤ 1 ∧ 0 < δ ∧ δ ≤ x0 * B ∧ δ < 1 ∧ Real.log (1 / δ) ≤ L ∧
      B + Real.sqrt 2 * δ ≤ τ ∧ B + Real.sqrt 2 * δ ≤ 2 / L ^ 4 ∧ 1 < B / δ ∧
      Real.log (B / δ) ≤ L ∧ δ ^ 2 = c0 ^ 2 / T := by
  intro B δ
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hL4 : 0 < L ^ 4 := by positivity
  have hB0 : 0 < B := by positivity
  have hB1 : B ≤ 1 := by
    show 1 / L ^ 4 ≤ 1
    rw [div_le_one hL4]; exact one_le_pow₀ hL1
  have hδ0 : 0 < δ := by positivity
  have hδB : δ ≤ x0 * B := by
    show c0 / Real.sqrt T ≤ x0 * (1 / L ^ 4)
    rw [div_le_iff₀ hsT, show x0 * (1 / L ^ 4) * Real.sqrt T = x0 * Real.sqrt T / L ^ 4 by ring,
      le_div_iff₀ hL4]
    exact h2
  have hx0 : 0 < x0 := by
    by_contra h; push Not at h
    have : x0 * Real.sqrt T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hsT.le
    have : 0 < c0 * L ^ 4 := by positivity
    linarith
  have hδlt : δ < B := lt_of_le_of_lt hδB (by nlinarith)
  have hinvδ : 1 / δ ≤ T := by
    show 1 / (c0 / Real.sqrt T) ≤ T
    rw [one_div_div, div_le_iff₀ hc0]
    have := Real.mul_self_sqrt hT.le
    nlinarith
  have hlogδ : Real.log (1 / δ) ≤ L := by
    rw [hLT]; exact Real.log_le_log (by positivity) hinvδ
  have hs2 : Real.sqrt 2 * δ = Real.sqrt 2 * c0 / Real.sqrt T := by
    show Real.sqrt 2 * (c0 / Real.sqrt T) = _; ring
  have hBδ : 1 < B / δ := by rw [one_lt_div hδ0]; exact hδlt
  refine ⟨hB0, hB1, hδ0, hδB, lt_of_lt_of_le hδlt hB1, hlogδ, ?_, ?_, hBδ, ?_, ?_⟩
  · rw [hs2]; exact h3
  · have h1 : Real.sqrt 2 * δ ≤ 1 / L ^ 4 := by
      have hr2 : 0 < Real.sqrt 2 := by positivity
      rw [hs2, div_le_div_iff₀ hsT hL4]
      have := mul_le_mul_of_nonneg_left h2' hr2.le
      rw [show Real.sqrt 2 * (1 / Real.sqrt 2 * Real.sqrt T) = Real.sqrt T by field_simp] at this
      nlinarith
    show 1 / L ^ 4 + Real.sqrt 2 * δ ≤ 2 / L ^ 4
    have : 2 / L ^ 4 = 1 / L ^ 4 + 1 / L ^ 4 := by ring
    linarith
  · refine (Real.log_le_log (by linarith) ?_).trans hlogδ
    rw [div_le_div_iff_of_pos_right hδ0]; exact hB1
  · show (c0 / Real.sqrt T) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hT.le]

/-- The final numerical balance: main term against all error terms. -/
theorem final_balance (Gν G' δ L T c0 h cA Cg Ce Kq ℓb sN Bv bN zb m1 : ℝ)
    (hL1 : 1 ≤ L) (hT : 0 < T) (hc0 : 0 < c0) (hcA : 0 < cA) (hCg : 0 < Cg) (hCe : 0 ≤ Ce)
    (hKq : 0 < Kq) (hℓb : 0 < ℓb) (hzb : 0 < zb) (hδ0 : 0 < δ) (hδ : δ = c0 / Real.sqrt T)
    (hm1 : m1 = c0 ^ h * T ^ (-(h / 2)) / L ^ 5)
    (hGν : cA * m1 ≤ Gν) (hG' : Gν - Real.sqrt 2 * δ / zb ≤ G')
    (hsN : 0 ≤ sN) (hsN' : sN ≤ (1 / ℓb + 1) * (L + 1)) (hBv0 : 0 ≤ Bv) (hBv : Bv * bN ≤ δ)
    (hbN : 0 ≤ bN)
    (h6 : L ^ 6 ≤ Cg * cA * c0 ^ h /
      (4 * (Cg * Real.sqrt 2 / zb + Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1)) * c0) *
        T ^ ((1 - h) / 2)) :
    0 < G' ∧ Cg * cA * m1 / 2 ≤ Cg * G' - Ce * (sN * (Real.sqrt Kq * δ) + Bv * bN) := by
  set Ke := Cg * Real.sqrt 2 / zb + Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1) with hKe
  have hKe0 : 0 < Ke := by
    have : 0 < Cg * Real.sqrt 2 / zb := by positivity
    have : 0 ≤ Ce * ((1 / ℓb + 1) * Real.sqrt Kq + 1) := by positivity
    linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hL0 : 0 < L := by linarith
  -- error bound
  have herr : Cg * (Real.sqrt 2 * δ / zb) + Ce * (sN * (Real.sqrt Kq * δ) + Bv * bN)
      ≤ Ke * (L + 1) * δ := by
    have hL1' : 1 ≤ L + 1 := by linarith
    have e1 : Cg * (Real.sqrt 2 * δ / zb) ≤ Cg * Real.sqrt 2 / zb * (L + 1) * δ := by
      have : Cg * (Real.sqrt 2 * δ / zb) = Cg * Real.sqrt 2 / zb * 1 * δ := by ring
      rw [this]; gcongr
    have e2 : sN * (Real.sqrt Kq * δ) + Bv * bN ≤ ((1 / ℓb + 1) * Real.sqrt Kq + 1) * (L + 1) * δ := by
      have h1 : sN * (Real.sqrt Kq * δ) ≤ (1 / ℓb + 1) * (L + 1) * (Real.sqrt Kq * δ) :=
        mul_le_mul_of_nonneg_right hsN' (by positivity)
      have h2 : δ ≤ 1 * (L + 1) * δ := by nlinarith
      have : ((1 / ℓb + 1) * Real.sqrt Kq + 1) * (L + 1) * δ =
          (1 / ℓb + 1) * (L + 1) * (Real.sqrt Kq * δ) + 1 * (L + 1) * δ := by ring
      linarith
    have e3 := mul_le_mul_of_nonneg_left e2 hCe
    have : Ke * (L + 1) * δ = Cg * Real.sqrt 2 / zb * (L + 1) * δ +
        Ce * (((1 / ℓb + 1) * Real.sqrt Kq + 1) * (L + 1) * δ) := by rw [hKe]; ring
    linarith
  -- error against main term
  have hKeb : Ke * (L + 1) * δ ≤ Cg * cA * m1 / 2 := by
    have hpow : T ^ ((1 - h) / 2) = T ^ (-(h / 2)) * Real.sqrt T := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]; congr 1; ring
    have hTp : 0 < T ^ (-(h / 2)) := Real.rpow_pos_of_pos hT _
    have hTq : 0 < T ^ ((1 - h) / 2) := Real.rpow_pos_of_pos hT _
    have hD : 0 < 4 * Ke * c0 := by positivity
    have h6' : 4 * Ke * c0 * L ^ 6 ≤ Cg * cA * c0 ^ h * T ^ ((1 - h) / 2) := by
      have := mul_le_mul_of_nonneg_left h6 hD.le
      rw [show 4 * Ke * c0 * (Cg * cA * c0 ^ h / (4 * Ke * c0) * T ^ ((1 - h) / 2)) =
        Cg * cA * c0 ^ h * T ^ ((1 - h) / 2) by field_simp] at this
      exact this
    have hstep : Ke * (L + 1) * δ ≤ Ke * (2 * L) * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ0.le
      apply mul_le_mul_of_nonneg_left _ hKe0.le; linarith
    refine hstep.trans ?_
    rw [hδ, hm1]
    have hL5 : 0 < L ^ 5 := by positivity
    rw [show Ke * (2 * L) * (c0 / Real.sqrt T) = (4 * Ke * c0 * L ^ 6) / (2 * L ^ 5 * Real.sqrt T) by
      field_simp; ring]
    rw [show Cg * cA * (c0 ^ h * T ^ (-(h / 2)) / L ^ 5) / 2 =
      (Cg * cA * c0 ^ h * T ^ ((1 - h) / 2)) / (2 * L ^ 5 * Real.sqrt T) by
        rw [hpow]; field_simp]
    exact div_le_div_of_nonneg_right h6' (by positivity)
  have hm1p : 0 < m1 := by rw [hm1]; positivity
  have h3 := mul_le_mul_of_nonneg_left hGν hCg.le
  have h4 := mul_le_mul_of_nonneg_left hG' hCg.le
  have hCe0 : 0 ≤ Ce * (sN * (Real.sqrt Kq * δ) + Bv * bN) := by positivity
  have hmain : Cg * cA * m1 / 2 ≤ Cg * G' - Ce * (sN * (Real.sqrt Kq * δ) + Bv * bN) := by
    have : Cg * (Gν - Real.sqrt 2 * δ / zb) = Cg * Gν - Cg * (Real.sqrt 2 * δ / zb) := by ring
    nlinarith
  refine ⟨?_, hmain⟩
  have hpos : 0 < Cg * G' := by
    have : 0 < Cg * cA * m1 / 2 := by positivity
    linarith
  exact pos_of_mul_pos_right hpos hCg.le


theorem kl_gap_numeric (T : ℕ) (hT0 : T ≠ 0) (q r Kq A2 c0 δ X : ℝ) (hq : 0 ≤ q) (hr : 0 < r)
    (hKq : 0 < Kq) (hA2 : 0 < A2) (hc0 : c0 ^ 2 = A2 / (2 * (q * r * Kq))) (hqp : 0 < q)
    (hδ : δ ^ 2 = c0 ^ 2 / T) (hX0 : 0 ≤ X) (hX : X ≤ r * (Kq * δ ^ 2)) :
    ((T + 1 : ℕ) : ℝ) * (q * X) ≤ A2 := by
  have hTp : (0:ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)
  have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * T := by
    push_cast
    have : (1:ℝ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hT0
    linarith
  have h1 : q * X ≤ A2 / (2 * T) := by
    calc q * X ≤ q * (r * (Kq * δ ^ 2)) := mul_le_mul_of_nonneg_left hX hq
      _ = A2 / (2 * T) := by rw [hδ, hc0]; field_simp
  calc ((T + 1 : ℕ) : ℝ) * (q * X) ≤ (2 * T) * (A2 / (2 * T)) := by
        apply mul_le_mul hT1 h1 (mul_nonneg hq hX0) (by positivity)
    _ = A2 := by field_simp

end Paper1Revision38
