import Proofs.Formal.V77_Oscillation

/-!
# thm:duality_bahadur (ii), second sentence — no self-certifying kink when predicted returns with
the incumbents switched off are unbounded

Class `𝔏` with finitely many incumbents `s_j` (mean-zero, square-integrable functions of the public
state), `ρ_w = ρ_off - λ Σ_j w_j s_j`.  Under the pure kink `k|u|` with friction `c_j`, an active
incumbent satisfies `E[s_j ρ_w] = k E|s_j| + c_j'(w_j)`.  A kink `k > 0` is self-certifying when
`ω(ρ_w) = osc(ρ_w)/2 ≤ k` at an equilibrium.

(N2) is stated in the form the proof uses: with one incumbent and `ρ_off = β s₁`, the signal `s₁` is
not a.s. constant on `{s₁ > 0}`, or not a.s. constant on `{s₁ < 0}`.  The supplement's wording
("two distinct values of the same sign, each with positive probability") implies this, but is
NOT satisfied by the Gaussian signal to which the supplement applies it; the form here is.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory

namespace V77SelfCert
open V77Oscillation

variable {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} [IsProbabilityMeasure ζ]
  {κ : Type*} [Fintype κ]

/-- Predicted return with incumbents at exposures `w`. -/
def ret (ρoff : Z → ℝ) (lam : ℝ) (s : κ → Z → ℝ) (w : κ → ℝ) (z : Z) : ℝ :=
  ρoff z - lam * ∑ j, w j * s j z

/-- First-order conditions of the incumbents under the kink `k|u|`; `dc j` is the derivative of the
friction cost of incumbent `j`, nonnegative on `[0, ∞)`. -/
structure IncEq (ζ : Measure Z) (ρoff : Z → ℝ) (lam : ℝ) (s : κ → Z → ℝ) (dc : κ → ℝ → ℝ) (k : ℝ)
    (w : κ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  active : ∀ j, 0 < w j →
    ∫ z, s j z * ret ρoff lam s w z ∂ζ = k * ∫ z, |s j z| ∂ζ + dc j (w j)

/-- `k` is self-certifying at the equilibrium `w`: `ω(ρ_k) ≤ k`. -/
def SelfCert (ζ : Measure Z) (ρ : Z → ℝ) (k : ℝ) : Prop := osc ζ ρ ≤ ((2 * k : ℝ) : EReal)

/-- Finite oscillation at most `2k` means `|ρ - c*| ≤ k` a.s. for a midpoint `c*`. -/
theorem midpoint {ρ : Z → ℝ} {k : ℝ} (h : SelfCert ζ ρ k) :
    ∃ c : ℝ, ∀ᵐ z ∂ζ, |ρ z - c| ≤ k := by
  have hSae : ∀ᵐ z ∂ζ, (ρ z : EReal) ≤ essSup (fun z => (ρ z : EReal)) ζ := ae_le_essSup
  have hIae : ∀ᵐ z ∂ζ, essInf (fun z => (ρ z : EReal)) ζ ≤ (ρ z : EReal) := ae_essInf_le
  unfold SelfCert osc at h
  generalize essSup (fun z => (ρ z : EReal)) ζ = S at h hSae
  generalize essInf (fun z => (ρ z : EReal)) ζ = I at h hIae
  have hne : (ae ζ).NeBot := inferInstance
  have hSb : S ≠ ⊥ := by
    rintro rfl; obtain ⟨z, hz⟩ := hSae.exists; exact EReal.coe_ne_bot _ (le_bot_iff.1 hz)
  have hIt : I ≠ ⊤ := by
    rintro rfl; obtain ⟨z, hz⟩ := hIae.exists; exact EReal.coe_ne_top _ (top_le_iff.1 hz)
  have hSt : S ≠ ⊤ := by
    rintro rfl
    rw [EReal.top_sub hIt] at h; exact EReal.coe_ne_top _ (top_le_iff.1 h)
  have hIb : I ≠ ⊥ := by
    rintro rfl
    rw [EReal.sub_bot hSb] at h; exact EReal.coe_ne_top _ (top_le_iff.1 h)
  lift S to ℝ using ⟨hSt, hSb⟩
  lift I to ℝ using ⟨hIt, hIb⟩
  have h' : S - I ≤ 2 * k := by rw [← EReal.coe_sub] at h; exact_mod_cast h
  refine ⟨(S + I) / 2, ?_⟩
  filter_upwards [hSae, hIae] with z h1 h2
  have h1' : ρ z ≤ S := by exact_mod_cast h1
  have h2' : I ≤ ρ z := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- **An active incumbent at a self-certifying kink** (S prop:selfcert_L (ii)): its marginal
friction is zero and `s_j (ρ_k - c*) = k |s_j|` a.s. -/
theorem active_incumbent {ρ s : Z → ℝ} (hs : Integrable s ζ) (h0 : ∫ z, s z ∂ζ = 0)
    (hρm : AEStronglyMeasurable ρ ζ) (hsρ : Integrable (fun z => s z * ρ z) ζ) {k d : ℝ}
    (hd : 0 ≤ d) (hsc : SelfCert ζ ρ k)
    (hfoc : ∫ z, s z * ρ z ∂ζ = k * ∫ z, |s z| ∂ζ + d) :
    d = 0 ∧ ∃ c : ℝ, ∀ᵐ z ∂ζ, s z * (ρ z - c) = k * |s z| := by
  obtain ⟨c, hc⟩ := midpoint hsc
  have hi : Integrable (fun z => k * |s z| - (s z * ρ z - c * s z)) ζ :=
    (hs.abs.const_mul k).sub (hsρ.sub (hs.const_mul c))
  have hv : ∫ z, (k * |s z| - (s z * ρ z - c * s z)) ∂ζ = -d := by
    have hi2 : Integrable (fun z => s z * ρ z - c * s z) ζ := hsρ.sub (hs.const_mul c)
    rw [integral_sub (hs.abs.const_mul k) hi2,
      integral_sub hsρ (hs.const_mul c), integral_const_mul, integral_const_mul, h0, hfoc]
    ring
  have hnn : 0 ≤ᵐ[ζ] fun z => k * |s z| - (s z * ρ z - c * s z) := by
    filter_upwards [hc] with z hz
    have h1 : s z * (ρ z - c) ≤ |s z| * k := by
      calc _ ≤ |s z * (ρ z - c)| := le_abs_self _
        _ = |s z| * |ρ z - c| := abs_mul _ _
        _ ≤ _ := by gcongr
    show 0 ≤ k * |s z| - (s z * ρ z - c * s z)
    linarith
  have hd0 : d = 0 := by
    have := integral_nonneg_of_ae hnn; rw [hv] at this; linarith
  refine ⟨hd0, c, ?_⟩
  rw [hd0, neg_zero] at hv
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hi).1 hv] with z hz
  simp only [Pi.zero_apply] at hz; linarith

/-- (N1): friction with strictly positive marginal cost at positive exposure. -/
def N1 (dc : κ → ℝ → ℝ) : Prop := ∀ j, ∀ w, 0 < w → 0 < dc j w

/-- (N2): one incumbent, `ρ_off = β s₁`, and `s₁` not constant on one of its sign sets. -/
def N2 (ζ : Measure Z) (ρoff : Z → ℝ) (s : κ → Z → ℝ) : Prop :=
  ∃ j0 : κ, (∀ j, j = j0) ∧ (∃ β : ℝ, ∀ z, ρoff z = β * s j0 z) ∧
    ((¬ ∃ v, ∀ᵐ z ∂ζ, 0 < s j0 z → s j0 z = v) ∨ (¬ ∃ v, ∀ᵐ z ∂ζ, s j0 z < 0 → s j0 z = v))

/-- Under (N1) or (N2) every self-certifying kink shuts every incumbent down. -/
theorem incumbents_off {ρoff : Z → ℝ} {lam : ℝ} {s : κ → Z → ℝ} {dc : κ → ℝ → ℝ} {k : ℝ}
    {w : κ → ℝ} (hρ : MemLp ρoff 2 ζ) (hs : ∀ j, MemLp (s j) 2 ζ) (h0 : ∀ j, ∫ z, s j z ∂ζ = 0)
    (hdc : ∀ j x, 0 ≤ x → 0 ≤ dc j x) (hk : 0 < k) (hN : N1 dc ∨ N2 ζ ρoff s)
    (heq : IncEq ζ ρoff lam s dc k w) (hsc : SelfCert ζ (ret ρoff lam s w) k) :
    ∀ j, w j = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have hjp : 0 < w j := lt_of_le_of_ne (heq.nonneg j) (Ne.symm hj)
  have hrL : MemLp (ret ρoff lam s w) 2 ζ := by
    unfold ret
    exact hρ.sub ((memLp_finset_sum _ fun j _ => (hs j).const_mul (w j)).const_mul lam)
  have hsi : ∀ j, Integrable (s j) ζ := fun j => (hs j).integrable (by norm_num)
  obtain ⟨hd0, c, hc⟩ := active_incumbent (hsi j) (h0 j) hrL.aestronglyMeasurable
    ((hs j).integrable_mul hrL) (hdc j _ hjp.le) hsc (heq.active j hjp)
  rcases hN with h1 | ⟨j0, hj0, ⟨β, hβ⟩, h2⟩
  · exact absurd hd0 (h1 j _ hjp).ne'
  · obtain rfl := hj0 j
    have hret : ∀ z, ret ρoff lam s w z = (β - lam * w j) * s j z := fun z => by
      unfold ret
      rw [hβ, Finset.sum_eq_single j (fun i _ hi => absurd (hj0 i) hi) (fun h => absurd (Finset.mem_univ j) h)]
      ring
    set g := β - lam * w j
    have hg0 : g ≠ 0 := by
      intro hg
      have h3 := heq.active j hjp
      simp only [hret, hg, zero_mul, mul_zero, integral_zero, hd0, add_zero] at h3
      have h4 : ∫ z, |s j z| ∂ζ = 0 := by
        rcases mul_eq_zero.1 h3.symm with h | h
        · exact absurd h hk.ne'
        · exact h
      have h5 := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg _) (hsi j).abs).1 h4
      rcases h2 with h2 | h2 <;> refine h2 ⟨0, ?_⟩ <;> filter_upwards [h5] with z hz _ <;>
        exact abs_eq_zero.1 hz
    rcases h2 with h2 | h2
    · refine h2 ⟨(k + c) / g, ?_⟩
      filter_upwards [hc] with z hz hpos
      rw [hret, abs_of_pos hpos] at hz
      have : g * s j z - c = k := mul_left_cancel₀ hpos.ne' (by linarith)
      rw [eq_div_iff hg0]; linarith
    · refine h2 ⟨(c - k) / g, ?_⟩
      filter_upwards [hc] with z hz hneg
      rw [hret, abs_of_neg hneg] at hz
      have : g * s j z - c = -k := mul_left_cancel₀ hneg.ne (by linarith)
      rw [eq_div_iff hg0]; linarith

/-- **No self-certifying kink** (thm:duality_bahadur (ii), second sentence; S prop:selfcert_L
(iii)): if `ρ_off` is unbounded and (N1) or (N2) holds, then `K_sc = ∅`. -/
theorem no_self_certifying {ρoff : Z → ℝ} {lam : ℝ} {s : κ → Z → ℝ} {dc : κ → ℝ → ℝ}
    (hρ : MemLp ρoff 2 ζ) (hs : ∀ j, MemLp (s j) 2 ζ) (h0 : ∀ j, ∫ z, s j z ∂ζ = 0)
    (hdc : ∀ j x, 0 ≤ x → 0 ≤ dc j x) (hN : N1 dc ∨ N2 ζ ρoff s)
    (hunb : ¬ ∃ K : ℝ, ∀ᵐ z ∂ζ, |ρoff z| ≤ K) :
    {k : ℝ | 0 < k ∧ ∃ w, IncEq ζ ρoff lam s dc k w ∧ SelfCert ζ (ret ρoff lam s w) k} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro k ⟨hk, w, heq, hsc⟩
  have hw := incumbents_off hρ hs h0 hdc hk hN heq hsc
  obtain ⟨c, hc⟩ := midpoint hsc
  refine hunb ⟨k + |c|, ?_⟩
  filter_upwards [hc] with z hz
  have e : ret ρoff lam s w z = ρoff z := by simp [ret, hw]
  rw [e] at hz
  calc |ρoff z| = |(ρoff z - c) + c| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **The Gaussian witness** (S prop:selfcert_L (iv)): `z ~ N(0,1)`, one incumbent `s₁ = a z`,
`ρ_off = β s₁` with `a, β ≠ 0`, any friction: no kink is self-certifying. -/
theorem gaussian_no_self_certifying {a β lam : ℝ} (ha : a ≠ 0) (hβ : β ≠ 0) {dc : Unit → ℝ → ℝ}
    (hdc : ∀ j x, 0 ≤ x → 0 ≤ dc j x) :
    {k : ℝ | 0 < k ∧ ∃ w, IncEq (gaussianReal 0 1) (fun z => β * (a * z)) lam
      (fun (_ : Unit) z => a * z) dc k w ∧
      SelfCert (gaussianReal 0 1) (ret (fun z => β * (a * z)) lam (fun (_ : Unit) z => a * z) w) k}
      = ∅ := by
  have hid : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    exact this
  -- every nonempty open set has positive probability
  haveI : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hopen : ∀ (U : Set ℝ), IsOpen U → U.Nonempty → ∀ p : ℝ → Prop,
      (∀ᵐ z ∂(gaussianReal 0 1), p z) → ∃ z ∈ U, p z := by
    intro U hU hne p hp
    by_contra hno
    push Not at hno
    apply hU.measure_ne_zero (gaussianReal 0 1) hne
    rw [← nonpos_iff_eq_zero, ← ae_iff.1 hp]
    exact measure_mono fun z hz => hno z hz
  refine no_self_certifying ((hid.const_mul a).const_mul β) (fun _ => hid.const_mul a)
    (fun _ => by rw [integral_const_mul]; simp) hdc (Or.inr ⟨(), fun _ => rfl, ⟨β, fun z => rfl⟩,
      Or.inl ?_⟩) ?_
  · rintro ⟨v, hv⟩
    obtain ⟨z1, h1, e1⟩ := hopen ({z | 0 < a * z} ∩ {z | a * z < 1})
      ((isOpen_lt continuous_const (continuous_const_mul a)).inter
        (isOpen_lt (continuous_const_mul a) continuous_const))
      ⟨a⁻¹ / 2, by
        have : a * (a⁻¹ / 2) = 1 / 2 := by field_simp
        constructor
        · show 0 < a * (a⁻¹ / 2); rw [this]; norm_num
        · show a * (a⁻¹ / 2) < 1; rw [this]; norm_num⟩ _ hv
    obtain ⟨z2, h2, e2⟩ := hopen {z | 1 < a * z} (isOpen_lt continuous_const (by fun_prop))
      ⟨a⁻¹ * 2, by show 1 < a * (a⁻¹ * 2); field_simp; norm_num⟩ _ hv
    have h2' : 1 < a * z2 := h2
    have h1a : 0 < a * z1 := h1.1
    have h1b : a * z1 < 1 := h1.2
    have := e1 h1a; have := e2 (by linarith); linarith
  · rintro ⟨K, hK⟩
    obtain ⟨z, h1, h2⟩ := hopen {z | |K| + 1 < β * (a * z)}
      (isOpen_lt continuous_const (by fun_prop))
      ⟨(|K| + 2) / (β * a), by
        show |K| + 1 < β * (a * ((|K| + 2) / (β * a)))
        have : β * (a * ((|K| + 2) / (β * a))) = |K| + 2 := by field_simp
        rw [this]; linarith⟩ _ hK
    have h1' : |K| + 1 < β * (a * z) := h1
    linarith [le_abs_self (β * (a * z)), le_abs_self K]

end V77SelfCert
