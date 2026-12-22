import Mathlib
import Proofs.Formal.V77_Copycat

/-!
# `thm:natural_uncond_witness` on the two-point state space

`Bool` is the state space: `true` is `z = +1`, `false` is `z = -1`, each with probability `1/2`;
`E2` is the expectation. The one-sided sleeves are `s₊ = 1{z=+1}`, `s₋ = -1{z=-1}` and the incumbent is
`s₁ = z`. `nat_g` and `nat_variance` derive the marginal profits and `W_x = Var(p - F)` from these
primitives and identify the market with the class-`𝔏` economy `natEcon` on `V = ℝ` (mean-zero functions on
two points are multiples of `z`).

Part (iii) is proved in the **corrected** form: the floor for `s₋` copycats is
`(μ₀ - |τ'₋(0)|)₊²`. This is the wording of the current paper (commit 6f1550cb);
an earlier version had the opposite sign for `s₋`, refuted by `printed_minus_floor_false`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace
open V77ClassL V77Copycat

namespace V77Natural

/-! ## Primitives on the two-point space -/

/-- Expectation under the symmetric law on `{+1, -1}`. -/
noncomputable def E2 (f : Bool → ℝ) : ℝ := (f true + f false) / 2
/-- The state `z`. -/
def zv (b : Bool) : ℝ := if b then 1 else -1
/-- One-sided sleeve: `σ = true` is `s₊ = 1{z=+1}`, `σ = false` is `s₋ = -1{z=-1}`. -/
def sOne (σ b : Bool) : ℝ := if σ then (if b then 1 else 0) else (if b then 0 else -1)
/-- Predictable flow with incumbent exposure `w1` and total copycat exposure `W`. -/
def flow (σ : Bool) (w1 W : ℝ) (b : Bool) : ℝ := w1 * zv b + W * sOne σ b
/-- Predicted return `ρ(z) = μ₀ z + λ (E m - m(z))`. -/
noncomputable def rho (μ0 lam : ℝ) (m : Bool → ℝ) (b : Bool) : ℝ := μ0 * zv b + lam * (E2 m - m b)

lemma sOne_facts (σ : Bool) : E2 (fun b => |sOne σ b|) = 1 / 2 ∧
    E2 (sOne σ) = (if σ then 1 else -1) / 2 ∧
    (∀ b, 0 ≤ (if σ then (1 : ℝ) else -1) * sOne σ b) := by
  refine ⟨?_, ?_, ?_⟩
  · cases σ <;> simp [E2, sOne]
  · cases σ <;> simp [E2, sOne]
  · cases σ <;> intro b <;> cases b <;> simp [sOne]

/-- The economy as an element of class `𝔏` with `V = ℝ`; `C0` is the incumbent's cost and `Cc` each copycat's cost. -/
noncomputable def natEcon (μ0 lam : ℝ) (hl : 0 < lam) (N : ℕ) (C0 Cc : ℝ → ℝ) (h1 : C0 0 = 0)
    (h2 : Cc 0 = 0) (h3 : ConvexOn ℝ (Ici 0) C0) (h4 : ConvexOn ℝ (Ici 0) Cc)
    (h5 : DifferentiableWithinAt ℝ C0 (Ioi 0) 0) (h6 : DifferentiableWithinAt ℝ Cc (Ioi 0) 0) :
    Econ ℝ (Unit ⊕ Fin N) where
  μF := μ0
  b := 0
  lam := lam
  lam_pos := hl
  s := Sum.elim (fun _ => 1) (fun _ => 1 / 2)
  C := Sum.elim (fun _ => C0) (fun _ => Cc)
  C_zero := by rintro (_ | _) <;> assumption
  C_convex := by rintro (_ | _) <;> assumption
  C_diff0 := by rintro (_ | _) <;> assumption

section basic
variable {μ0 lam : ℝ} {hl : 0 < lam} {N : ℕ} {C0 Cc : ℝ → ℝ} {h1 : C0 0 = 0}
    {h2 : Cc 0 = 0} {h3 : ConvexOn ℝ (Ici 0) C0} {h4 : ConvexOn ℝ (Ici 0) Cc}
    {h5 : DifferentiableWithinAt ℝ C0 (Ioi 0) 0} {h6 : DifferentiableWithinAt ℝ Cc (Ioi 0) 0}

/-- Demeaned flow coefficient: `m - E m = (w₁ + W/2) z`. -/
lemma nat_m (w : Unit ⊕ Fin N → ℝ) :
    (natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).m w
      = w (Sum.inl ()) + (∑ j, w (Sum.inr j)) / 2 := by
  simp [Econ.m, Econ.v, natEcon, div_eq_mul_inv]
  rw [Finset.sum_mul]

/-- **Marginal profits from primitives.** `E[s_k ρ]` on the two-point space equals `g_k` of the economy, for the
incumbent and for either one-sided copycat. -/
theorem nat_g (σ : Bool) (w : Unit ⊕ Fin N → ℝ) :
    let W := ∑ j, w (Sum.inr j)
    let ρ := rho μ0 lam (flow σ (w (Sum.inl ())) W)
    E2 (fun b => zv b * ρ b) = (natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).g w (Sum.inl ()) ∧
    ∀ j, E2 (fun b => sOne σ b * ρ b)
      = (natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).g w (Sum.inr j) := by
  intro W ρ
  have hm := nat_m (μ0 := μ0) (lam := lam) (hl := hl) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4)
    (h5 := h5) (h6 := h6) w
  refine ⟨?_, fun j => ?_⟩
  · unfold Econ.g Econ.ρ
    rw [hm]
    cases σ <;> simp [natEcon, E2, ρ, rho, flow, zv, sOne, W] <;> ring
  · unfold Econ.g Econ.ρ
    rw [hm]
    cases σ <;> simp [natEcon, E2, ρ, rho, flow, zv, sOne, W] <;> ring
end basic

/-- **`W_x = Var(p - F)` from primitives.** `z` symmetric on two points, `η` square-integrable and
independent of `z`: `Var(λ(m(z) + η)) = λ²((w₁ + W/2)² + Var η)`. -/
theorem nat_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Bool} (hz : Measurable z) (hsym : P.real {ω | z ω = true} = 1 / 2) {η : Ω → ℝ}
    (hη : MemLp η 2 P) (hind : IndepFun z η P) (lam : ℝ) (σ : Bool) (w1 W : ℝ) :
    variance (fun ω => lam * (flow σ w1 W (z ω) + η ω)) P
      = Wx lam (variance η P) (w1 + W / 2) := by
  have hm : ∀ f : Bool → ℝ, MemLp (fun ω => f (z ω)) 2 P := fun f =>
    MemLp.of_bound ((measurable_of_countable f).comp hz).aestronglyMeasurable (|f true| + |f false|)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        cases z ω
        · linarith [abs_nonneg (f true)]
        · linarith [abs_nonneg (f false)])
  have hE : ∀ f : Bool → ℝ, ∫ ω, f (z ω) ∂P = E2 f := by
    intro f
    have hA : MeasurableSet {ω | z ω = true} := hz (measurableSet_singleton true)
    have hc : P.real {ω | z ω = true}ᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub hA, hsym]; norm_num
    rw [← integral_add_compl hA ((hm f).integrable (by norm_num)),
      setIntegral_congr_fun hA (g := fun _ => f true) (fun ω hω => by
        simp only [mem_setOf_eq] at hω; simp [hω]),
      setIntegral_congr_fun hA.compl (g := fun _ => f false) (fun ω hω => by
        simp only [mem_compl_iff, mem_setOf_eq, Bool.not_eq_true] at hω; simp [hω])]
    simp only [setIntegral_const, smul_eq_mul]
    rw [hsym, hc]; unfold E2; ring
  rw [variance_const_mul]
  have hI : IndepFun (fun ω => flow σ w1 W (z ω)) η P :=
    hind.comp (measurable_of_countable (flow σ w1 W)) measurable_id
  have h1 := hI.variance_add (hm _) hη
  have e : (fun ω => flow σ w1 W (z ω) + η ω) = (fun ω => flow σ w1 W (z ω)) + η := rfl
  rw [e, h1, variance_eq_sub (hm _)]
  have e2 : ∫ ω, ((fun ω => flow σ w1 W (z ω)) ^ 2) ω ∂P = E2 fun b => flow σ w1 W b ^ 2 := by
    rw [← hE]; rfl
  have e3 : (E2 fun b => flow σ w1 W b ^ 2) - E2 (flow σ w1 W) ^ 2 = (w1 + W / 2) ^ 2 := by
    cases σ <;> simp [E2, flow, zv, sOne] <;> ring
  rw [e2, hE, show (E2 fun b => flow σ w1 W b) = E2 (flow σ w1 W) from rfl, e3]
  unfold Wx
  rw [Real.norm_eq_abs, sq_abs]

/-! ## Existence of equilibria -/

/-- If total exposure is controlled by `‖v‖` on the orthant, an equilibrium exists for arbitrary
convex costs. -/
theorem exists_eq_of_coercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (E : Econ V ι) {a : ℝ} (ha : 0 < a)
    (hco : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → a * ∑ k, w k ≤ ‖E.v w‖) : ∃ w, E.IsEq w := by
  set O : Set (ι → ℝ) := {w | ∀ k, 0 ≤ w k} with hO
  have hOc : IsClosed O := by
    simp only [hO, setOf_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
  have hCc : ∀ k, ContinuousOn (E.C k) (Ici 0) := by
    intro k x hx
    rcases (mem_Ici.1 hx).eq_or_lt with rfl | h
    · exact continuousWithinAt_Ioi_iff_Ici.1 (E.C_diff0 k).continuousWithinAt
    · have h1 := (E.C_convex k).continuousOn_interior
      rw [interior_Ici] at h1
      exact (h1.continuousAt (Ioi_mem_nhds h)).continuousWithinAt
  have hvc : Continuous E.v := by unfold Econ.v; fun_prop
  have hΨ : ContinuousOn E.Ψ O := by
    unfold Econ.Ψ
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_finsetSum _ fun k _ =>
        (hCc k).comp (continuous_apply k).continuousOn fun w hw => hw k
    · exact (continuous_const.mul (hvc.norm.pow 2)).continuousOn
    · exact (Continuous.inner continuous_const hvc).continuousOn
  set D := ∑ k, |E.CR k 0| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => abs_nonneg _
  set Nn := ‖E.μF - E.lam • E.b‖ with hNn
  have hl := E.lam_pos
  set R := 2 * (Nn + D / a) / E.lam with hR
  have hR0 : 0 ≤ R := by positivity
  have hv0 : E.v 0 = 0 := by unfold Econ.v; simp
  have hΨ0 : E.Ψ 0 = 0 := by unfold Econ.Ψ; rw [hv0]; simp [E.C_zero]
  have hcost : ∀ k x, 0 ≤ x → E.CR k 0 * x ≤ E.C k x := by
    intro k x hx
    rcases hx.eq_or_lt with rfl | h
    · simp [E.C_zero]
    · have := E.CR_le k le_rfl h
      rwa [sub_zero, E.C_zero, sub_zero] at this
  have hbd : ∀ w ∈ O, E.Ψ w ≤ 0 → ∀ k, w k ≤ R / a := by
    intro w hw hΨw k
    have h1 : -(D * ∑ i, w i) ≤ ∑ i, E.C i (w i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (hcost i (w i) (hw i))
      have h2 : |E.CR i 0| ≤ D := Finset.single_le_sum (f := fun k => |E.CR k 0|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      nlinarith [neg_abs_le (E.CR i 0), hw i, mul_le_mul_of_nonneg_right h2 (hw i),
        mul_le_mul_of_nonneg_right (neg_abs_le (E.CR i 0)) (hw i)]
    have h3 := hco w hw
    have h4 := real_inner_le_norm (E.μF - E.lam • E.b) (E.v w)
    have h5 : ∑ i, w i ≤ ‖E.v w‖ / a := by rw [le_div_iff₀ ha]; linarith
    have h6 : E.lam / 2 * ‖E.v w‖ ^ 2 ≤ (Nn + D / a) * ‖E.v w‖ := by
      have := mul_le_mul_of_nonneg_left h5 hD0
      unfold Econ.Ψ at hΨw
      have e : D * (‖E.v w‖ / a) = D / a * ‖E.v w‖ := by ring
      rw [e] at this
      linarith
    have h7 : ‖E.v w‖ ≤ R := by
      rw [hR, le_div_iff₀ hl]
      by_contra hc; push Not at hc
      have hp : 0 < ‖E.v w‖ := by
        by_contra h0
        have : ‖E.v w‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
        rw [this, zero_mul] at hc
        have : 0 ≤ Nn + D / a := by positivity
        linarith
      nlinarith
    have h8 : w k ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ k)
    rw [le_div_iff₀ ha]
    nlinarith
  have h0O : (0 : ι → ℝ) ∈ O := fun _ => le_rfl
  obtain ⟨w, hwS, hw⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => R / a)).exists_isMinOn
    ⟨0, ⟨le_rfl, fun _ => by positivity⟩⟩ (hΨ.mono fun w hw => fun k => hw.1 k)
  refine ⟨w, (E.isEq_iff_isMin w).2 ⟨hwS.1, fun w' hw' => ?_⟩⟩
  by_cases h : E.Ψ w' ≤ 0
  · exact hw (⟨hw', hbd w' hw' h⟩ : w' ∈ Icc (0 : ι → ℝ) fun _ => R / a)
  · have h9 : E.Ψ w ≤ E.Ψ 0 := hw ⟨le_rfl, fun _ => by positivity⟩
    rw [hΨ0] at h9
    linarith

/-- The two-point economy has an equilibrium for every `N` and all convex costs of the class. -/
theorem nat_exists_eq (μ0 lam : ℝ) (hl : 0 < lam) (N : ℕ) (C0 Cc : ℝ → ℝ) (h1 : C0 0 = 0)
    (h2 : Cc 0 = 0) (h3 : ConvexOn ℝ (Ici 0) C0) (h4 : ConvexOn ℝ (Ici 0) Cc)
    (h5 : DifferentiableWithinAt ℝ C0 (Ioi 0) 0) (h6 : DifferentiableWithinAt ℝ Cc (Ioi 0) 0) :
    ∃ w, (natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).IsEq w := by
  refine exists_eq_of_coercive _ (a := 1 / 2) (by norm_num) fun w hw => ?_
  have e : (natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).v w
      = w (Sum.inl ()) + (∑ j, w (Sum.inr j)) / 2 := by
    rw [← nat_m (μ0 := μ0) (hl := hl) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5)
      (h6 := h6)]
    simp [Econ.m, natEcon]
  rw [e, Fintype.sum_sum_type, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have := hw (Sum.inl ())
  have h7 : w (Sum.inl default) = w (Sum.inl ()) := rfl
  rw [h7]; linarith

/-! ## (i) and (ii) -/

lemma inner_real (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by simp [mul_comm]

/-- Incumbent-only market: marginal profit `μ₀ - λ w₁`. -/
lemma rho_A (μ0 lam w1 : ℝ) (σ : Bool) (b : Bool) :
    rho μ0 lam (flow σ w1 0) b = (μ0 - lam * w1) * zv b := by
  cases b <;> simp [rho, flow, E2, zv] <;> ring

/-- **(i).** At `τ ≡ 0` with a frictionless incumbent, `w₁ = μ₀/λ` is the unique equilibrium of `𝒫_A`
(`g₁ = 0`), predicted returns vanish, `W_x = λ²σ_η² + μ₀² > W̄`, and both one-sided twins have marginal profit `0`,
so (with zero-slope friction) `D_+Π(0) = 0`: they are dormant, and appending them at zero exposure leaves the flow
`m`, hence the tape, unchanged. -/
theorem natural_i {μ0 lam : ℝ} (hμ : 0 < μ0) (hl : 0 < lam) (σ2 : ℝ) :
    (∀ w1, (0 ≤ w1 ∧ E2 (fun b => zv b * rho μ0 lam (flow true w1 0) b) ≤ 0 ∧
        (0 < w1 → 0 ≤ E2 (fun b => zv b * rho μ0 lam (flow true w1 0) b))) ↔ w1 = μ0 / lam) ∧
    (∀ σ b, rho μ0 lam (flow σ (μ0 / lam) 0) b = 0) ∧
    Wx lam σ2 (μ0 / lam) = lam ^ 2 * σ2 + μ0 ^ 2 ∧
    (∀ Wbar, Wbar < lam ^ 2 * σ2 + μ0 ^ 2 → Wbar < Wx lam σ2 (μ0 / lam)) ∧
    (∀ σ, E2 (fun b => sOne σ b * rho μ0 lam (flow σ (μ0 / lam) 0) b) = 0) ∧
    (∀ σ (Pig c : ℝ → ℝ), HasDerivWithinAt Pig
        (E2 fun b => sOne σ b * rho μ0 lam (flow σ (μ0 / lam) 0) b) (Ioi 0) 0 →
      HasDerivWithinAt c 0 (Ioi 0) 0 → HasDerivWithinAt (fun w => Pig w - c w) 0 (Ioi 0) 0) ∧
    (∀ σ b, flow σ (μ0 / lam) 0 b = μ0 / lam * zv b) := by
  have hE : ∀ w1, E2 (fun b => zv b * rho μ0 lam (flow true w1 0) b) = μ0 - lam * w1 := by
    intro w1; simp only [rho_A]; simp [E2, zv]
  have hz : ∀ σ b, rho μ0 lam (flow σ (μ0 / lam) 0) b = 0 := by
    intro σ b; rw [rho_A, mul_div_cancel₀ _ hl.ne', sub_self, zero_mul]
  have hW : Wx lam σ2 (μ0 / lam) = lam ^ 2 * σ2 + μ0 ^ 2 := by
    unfold Wx; rw [Real.norm_eq_abs, sq_abs]; field_simp; ring
  have hg : ∀ σ, E2 (fun b => sOne σ b * rho μ0 lam (flow σ (μ0 / lam) 0) b) = 0 := by
    intro σ; simp [hz, E2]
  refine ⟨fun w1 => ?_, hz, hW, fun _ h => by rwa [hW], hg, fun σ Pig c h1 h2 => ?_, fun σ b => by
    simp [flow]⟩
  · rw [hE, eq_div_iff hl.ne']
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hpos : 0 < w1 := by
        rcases h0.eq_or_lt with rfl | h
        · simp at h1; linarith
        · exact h
      linarith [h2 hpos]
    · intro h
      refine ⟨?_, by linarith, fun _ => by linarith⟩
      by_contra hc; push Not at hc; nlinarith
  · rw [hg] at h1; have h3 := h1.sub h2; rw [sub_zero] at h3; exact h3

/-- **(ii).** Under `τ*(u) = μ₀|u|` (`ḡ = μ₀`): the incumbent's cost is `E τ*(w z) = μ₀ w`, its unique
equilibrium is `w₁ = 0`, `W_x = λ²σ_η² < W̄`; both one-sided twins have `g = ḡ E|s| = μ₀/2` with
`± s ≥ 0`, which is richness (R); their net marginal profit is `0`, and `-ε/2 < 0` at the larger rate `μ₀ + ε`. -/
theorem natural_ii {μ0 lam : ℝ} (hμ : 0 < μ0) (hl : 0 < lam) (σ2 : ℝ) :
    (∀ w, E2 (fun b => μ0 * |w * zv b|) = μ0 * |w|) ∧
    (∀ w1, (0 ≤ w1 ∧ E2 (fun b => zv b * rho μ0 lam (flow true w1 0) b) ≤ μ0 ∧
        (0 < w1 → μ0 ≤ E2 (fun b => zv b * rho μ0 lam (flow true w1 0) b))) ↔ w1 = 0) ∧
    Wx lam σ2 (0 : ℝ) = lam ^ 2 * σ2 ∧
    (∀ σ, E2 (fun b => sOne σ b * rho μ0 lam (flow σ 0 0) b) = μ0 * E2 (fun b => |sOne σ b|) ∧
      E2 (fun b => sOne σ b * rho μ0 lam (flow σ 0 0) b) = μ0 / 2 ∧
      ∀ b, 0 ≤ (if σ then (1 : ℝ) else -1) * sOne σ b) ∧
    (∀ σ ε (Pig c : ℝ → ℝ), HasDerivWithinAt Pig
        (E2 fun b => sOne σ b * rho μ0 lam (flow σ 0 0) b) (Ioi 0) 0 →
      HasDerivWithinAt c 0 (Ioi 0) 0 → HasDerivWithinAt
        (fun w => Pig w - (E2 (fun b => (μ0 + ε) * |w * sOne σ b|) + c w)) (-(ε / 2)) (Ioi 0) 0) := by
  have hE : ∀ w1, E2 (fun b => zv b * rho μ0 lam (flow true w1 0) b) = μ0 - lam * w1 := by
    intro w1; simp only [rho_A]; simp [E2, zv]
  have hg : ∀ σ, E2 (fun b => sOne σ b * rho μ0 lam (flow σ 0 0) b) = μ0 / 2 := by
    intro σ; simp only [rho_A]; cases σ <;> simp [E2, sOne, zv]
  refine ⟨fun w => by simp [E2, zv], fun w1 => ?_, by simp [Wx], fun σ => ⟨?_, hg σ,
    (sOne_facts σ).2.2⟩, fun σ ε Pig c h1 h2 => ?_⟩
  · rw [hE]
    constructor
    · rintro ⟨h0, h1, h2⟩
      by_contra hc
      have hpos : 0 < w1 := lt_of_le_of_ne h0 (Ne.symm hc)
      nlinarith [h2 hpos]
    · rintro rfl; simp
  · rw [hg, (sOne_facts σ).1]; ring
  · have h3 : HasDerivWithinAt (fun w => E2 (fun b => (μ0 + ε) * |w * sOne σ b|)) ((μ0 + ε) / 2)
        (Ioi 0) 0 := by
      have h : HasDerivWithinAt (fun w : ℝ => w * ((μ0 + ε) / 2)) ((μ0 + ε) / 2) (Ioi 0) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).mul_const ((μ0 + ε) / 2)
      refine h.congr (fun w hw => ?_) (by simp [E2])
      have hw' : (0 : ℝ) < w := hw
      cases σ <;> simp [E2, sOne, abs_of_pos hw'] <;> ring
    rw [hg] at h1
    have h4 := h1.sub (h3.add h2)
    convert h4 using 1; ring

/-- The locked profile is an equilibrium of every copycat economy under `τ*`: with incumbent cost `μ₀ w`
and copycat cost `μ₀ w/2 + c(w)` on `[0,∞)`, `w = 0` is an equilibrium, so `W_x(𝒫_B^N; τ*) = λ²σ_η²` at
**every** equilibrium (the predictable flow is unique). -/
theorem natural_ii_locked {μ0 lam : ℝ} (hl : 0 < lam) (σ2 : ℝ) {N : ℕ}
    {C0 Cc : ℝ → ℝ} {h1 : C0 0 = 0} {h2 : Cc 0 = 0} {h3 : ConvexOn ℝ (Ici 0) C0}
    {h4 : ConvexOn ℝ (Ici 0) Cc} {h5 : DifferentiableWithinAt ℝ C0 (Ioi 0) 0}
    {h6 : DifferentiableWithinAt ℝ Cc (Ioi 0) 0}
    (hd0 : HasDerivWithinAt C0 μ0 (Ioi 0) 0) (hdc : HasDerivWithinAt Cc (μ0 / 2) (Ioi 0) 0)
    {w : Unit ⊕ Fin N → ℝ} (hw : (natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).IsEq w) :
    Wx lam σ2 ((natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).m w) = lam ^ 2 * σ2 := by
  set E := natEcon μ0 lam hl N C0 Cc h1 h2 h3 h4 h5 h6 with hE
  have hm0 : E.m 0 = 0 := by rw [hE, nat_m]; simp
  have h0 : E.IsEq 0 := by
    intro k
    refine ⟨le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
    unfold Econ.g Econ.ρ
    rw [hm0]
    rcases k with k | j
    · have : E.CR (Sum.inl k) 0 = μ0 := hd0.derivWithin (uniqueDiffWithinAt_Ioi 0)
      show _ ≤ E.CR (Sum.inl k) 0
      rw [this]; simp [hE, natEcon]
    · have : E.CR (Sum.inr j) 0 = μ0 / 2 := hdc.derivWithin (uniqueDiffWithinAt_Ioi 0)
      show _ ≤ E.CR (Sum.inr j) 0
      rw [this]; simp [hE, natEcon]; linarith
  rw [E.m_unique hw h0, hm0]; simp [Wx]

/-! ## (iii) -/

/-- A family of copycat economies `𝒫_B^{σ,N}` with an equilibrium for each `N ≥ 1`. The incumbent's cost may
depend on `N` and on the rule in any way allowed by the class. -/
structure NatFamily (μ0 lam : ℝ) where
  E : ∀ N : ℕ, Econ ℝ (Unit ⊕ Fin N)
  w : ∀ N : ℕ, Unit ⊕ Fin N → ℝ
  hμ : ∀ N, (E N).μF = μ0
  hb : ∀ N, (E N).b = 0
  hlam : ∀ N, (E N).lam = lam
  hs1 : ∀ N k, (E N).s (Sum.inl k) = 1
  hs2 : ∀ N j, (E N).s (Sum.inr j) = 1 / 2
  heq : ∀ N, 1 ≤ N → (E N).IsEq (w N)

variable {μ0 lam : ℝ}

lemma NatFamily.coercive (T : NatFamily μ0 lam) :
    ∃ a > 0, ∃ B, ∀ N, 1 ≤ N → a * ∑ j, T.w N (Sum.inr j) - B ≤ ‖(T.E N).m (T.w N)‖ := by
  refine ⟨1 / 2, by norm_num, 0, fun N hN => ?_⟩
  have e : (T.E N).m (T.w N) = T.w N (Sum.inl ()) + (∑ j, T.w N (Sum.inr j)) / 2 := by
    unfold Econ.m Econ.v
    rw [Fintype.sum_sum_type, T.hb]
    simp [T.hs1, T.hs2, div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [e, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  linarith [(T.heq N hN (Sum.inl ())).1]

/-- Two-point engine: copycat marginal cost `≤ L + ε` near zero gives the floor `(μ₀ - 2L)₊²`. -/
theorem nat_engine (T : NatFamily μ0 lam) {σ2 L : ℝ}
    (hmarg : ∀ Wm, 0 ≤ Wm → ∀ ε > 0, ∀ x : ℕ → ℝ, (∀ N, 1 ≤ N → 0 ≤ x N ∧ x N ≤ Wm / N) →
      ∃ᶠ N in atTop, ∀ j, (T.E N).CR (Sum.inr j) (x N) ≤ L + ε)
    {M : ℝ} (hM : M < lam ^ 2 * σ2 + max (μ0 - 2 * L) 0 ^ 2) :
    ∃ N, 1 ≤ N ∧ M < Wx lam σ2 ((T.E N).m (T.w N)) := by
  refine copycat_engine T.E T.w (s2 := (1 / 2 : ℝ)) (by norm_num) T.hμ T.hlam T.hs2 T.heq T.coercive
    hmarg ?_
  have e : max (⟪(1 / 2 : ℝ), μ0⟫_ℝ - L) 0 ^ 2 / ‖(1 / 2 : ℝ)‖ ^ 2 = max (μ0 - 2 * L) 0 ^ 2 := by
    rw [inner_real, show (1 / 2 : ℝ) * μ0 - L = 1 / 2 * (μ0 - 2 * L) by ring,
      show (0 : ℝ) = 1 / 2 * 0 by ring, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, mul_zero, Real.norm_eq_abs, sq_abs]
    field_simp
  rw [e]; exact hM

/-- **(iii), gross convex fees (corrected sign).** Copycats of `s_σ` under a gross convex fee `τ` with `C¹`
zero-slope friction, cost `E τ(w s_σ) + c(w)`. For `σ = +`, `sup_N W_x ≥ λ²σ_η² + (μ₀ - τ'₊(0))₊²`; for `σ = -`,
`sup_N W_x ≥ λ²σ_η² + (μ₀ - (-τ'₋(0)))₊²`; when `τ ≥ 0` one has `-τ'₋(0) = |τ'₋(0)|`. -/
theorem natural_iii_gross (T : NatFamily μ0 lam) (σ : Bool) {τ c : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hc : HasDerivWithinAt c 0 (Ioi 0) 0)
    (hcost : ∀ N j x, 0 ≤ x → (T.E N).C (Sum.inr j) x = E2 (fun b => τ (x * sOne σ b)) + c x)
    {σ2 M : ℝ} (hM : M < lam ^ 2 * σ2 + max (μ0 - (if σ then derivWithin τ (Ioi 0) 0
      else -derivWithin τ (Iio 0) 0)) 0 ^ 2) :
    ∃ N, 1 ≤ N ∧ M < Wx lam σ2 ((T.E N).m (T.w N)) := by
  set d := if σ then derivWithin τ (Ioi 0) 0 else -derivWithin τ (Iio 0) 0 with hd
  have hCR : ∀ N j, (T.E N).CR (Sum.inr j) 0 = d / 2 := by
    intro N j
    have h1 : HasDerivWithinAt (fun x => E2 (fun b => τ (x * sOne σ b))) (d / 2) (Ioi 0) 0 := by
      have hr := MFSmoothClarke.convex_rightDeriv_hasDerivWithinAt hτ
      have hle := MFSmoothClarke.convex_leftDeriv_hasDerivWithinAt hτ
      cases σ
      · have h2 : HasDerivWithinAt (fun x : ℝ => τ (-x)) (-derivWithin τ (Iio 0) 0) (Ioi 0) 0 := by
          have hn : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi 0) 0 :=
            (hasDerivAt_neg 0).hasDerivWithinAt
          have h3 := HasDerivWithinAt.scomp (0 : ℝ) (show HasDerivWithinAt τ
            (derivWithin τ (Iio 0) 0) (Iio 0) (-(0 : ℝ)) by simpa using hle) hn
            (fun x hx => by simpa using hx)
          simpa [Function.comp_def] using h3
        have h4 := h2.div_const 2
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine h4.congr (fun x _ => ?_) ?_ <;> simp [E2, sOne, h0]
      · have h4 := hr.div_const 2
        simp only [hd, ↓reduceIte]
        refine h4.congr (fun x _ => ?_) ?_ <;> simp [E2, sOne, h0]
    have h3 := h1.add hc
    rw [add_zero] at h3
    have h4 : HasDerivWithinAt ((T.E N).C (Sum.inr j)) (d / 2) (Ioi 0) 0 :=
      h3.congr (fun y hy => hcost N j y (le_of_lt hy)) (hcost N j 0 le_rfl)
    exact h4.derivWithin (uniqueDiffWithinAt_Ioi 0)
  refine nat_engine T (L := d / 2) ?_ (by rwa [mul_div_cancel₀ _ (two_ne_zero)])
  intro Wm hWm ε hε x hx
  obtain ⟨δ, hδ0, h⟩ := gross_marginal (T.E 1) (Sum.inr 0) hε
  refine Eventually.frequently ?_
  have hxt : ∀ᶠ N : ℕ in atTop, Wm / N < δ :=
    (tendsto_natCast_atTop_atTop.const_div_atTop Wm).eventually (gt_mem_nhds hδ0)
  filter_upwards [hxt, eventually_ge_atTop 1] with N h1 h2
  intro j
  obtain ⟨hx0, hxle⟩ := hx N h2
  have h3 := h (x N) hx0 (hxle.trans_lt h1)
  rw [hCR] at h3
  have h4 : (T.E N).CR (Sum.inr j) (x N) = (T.E 1).CR (Sum.inr 0) (x N) := by
    unfold Econ.CR
    refine derivWithin_congr (fun y hy => ?_) ?_
    · rw [hcost N j y (hx0.trans (le_of_lt hy)), hcost 1 0 y (hx0.trans (le_of_lt hy))]
    · rw [hcost N j _ hx0, hcost 1 0 _ hx0]
  rw [h4]; exact h3

/-- **(iii), property (A).** A smooth gross fee (`τ'(0) = 0`) fails for copycats of either sign:
`sup_N W_x ≥ λ²σ_η² + μ₀² > W̄`. -/
theorem natural_iii_smooth (hμ : 0 < μ0) (T : NatFamily μ0 lam) (σ : Bool) {τ c : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hA : HasDerivAt τ 0 0)
    (hc : HasDerivWithinAt c 0 (Ioi 0) 0)
    (hcost : ∀ N j x, 0 ≤ x → (T.E N).C (Sum.inr j) x = E2 (fun b => τ (x * sOne σ b)) + c x)
    {σ2 Wbar : ℝ} (hW : Wbar < lam ^ 2 * σ2 + μ0 ^ 2) :
    ∃ N, 1 ≤ N ∧ Wbar < Wx lam σ2 ((T.E N).m (T.w N)) := by
  refine natural_iii_gross T σ hτ h0 hc hcost ?_
  rw [hA.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0),
    hA.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)]
  simp only [neg_zero, ite_self, sub_zero, max_eq_left hμ.le]
  exact hW

/-- **(iii), property (B).** Firm-netted fee `τ_lin|·| + τ_s` against `α_N v_j` (common law `v`, no atom at zero,
independent of the state), `0 < α_N ≤ A`, `N α_N → ∞`, `α_N → α_∞` along a subsequence `φ`, growth and moment
bound of (S). With `c₀ = τ_lin E[sgn v] + E[τ_s'(α_∞ v)]` and a sign `σ` with `σ c₀ ≤ 0` (one always exists,
no symmetry of `v` needed): `sup_N W_x ≥ λ²σ_η² + μ₀² > W̄`. -/
theorem natural_iii_netted (hμ : 0 < μ0) (T : NatFamily μ0 lam) (σ : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → Bool}
    (hz : Measurable z) (hsym : P.real {ω | z ω = true} = 1 / 2) {v : Ω → ℝ} (hv : Measurable v)
    (hind : IndepFun v z P) (hv0 : P {ω | v ω = 0} = 0) {τlin : ℝ} (hτ : 0 ≤ τlin)
    {τs c : ℝ → ℝ} (hd : ContDiff ℝ 1 τs) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hgr : ∀ x, |deriv τs x| ≤ C * (1 + |x| ^ q))
    (hmom : Integrable (fun ω => (1 + |v ω| + |sOne σ (z ω)|) ^ q * |sOne σ (z ω)|) P)
    (hc : ContDiff ℝ 1 c) (hc0 : deriv c 0 = 0) {α : ℕ → ℝ} {A αinf : ℝ} (hα0 : ∀ N, 0 < α N)
    (hαA : ∀ N, α N ≤ A) (hNα : Tendsto (fun N : ℕ => (N : ℝ) * α N) atTop atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hα : Tendsto (α ∘ φ) atTop (𝓝 αinf))
    (hσ : (if σ then (1 : ℝ) else -1)
      * (τlin * ∫ ω, Real.sign (v ω) ∂P + ∫ ω, deriv τs (αinf * v ω) ∂P) ≤ 0)
    (hcost : ∀ N j x, 0 ≤ x → (T.E N).C (Sum.inr j) x
      = V77BillingUnits.mergeFee P (fun ω => α N * v ω) (feeOf τlin τs)
          (fun ω => sOne σ (z ω)) x + c x)
    {σ2 Wbar : ℝ} (hW : Wbar < lam ^ 2 * σ2 + μ0 ^ 2) :
    ∃ N, 1 ≤ N ∧ Wbar < Wx lam σ2 ((T.E N).m (T.w N)) := by
  have hsm : Measurable fun ω => sOne σ (z ω) := (measurable_of_countable (sOne σ)).comp hz
  have hinds : IndepFun v (fun ω => sOne σ (z ω)) P :=
    hind.comp measurable_id (measurable_of_countable (sOne σ))
  have hmean : ∫ ω, sOne σ (z ω) ∂P = (if σ then 1 else -1) / 2 := by
    have hA : MeasurableSet {ω | z ω = true} := hz (measurableSet_singleton true)
    have hAc : P.real {ω | z ω = true}ᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub hA, hsym]; norm_num
    cases σ
    · have : (fun ω => sOne false (z ω)) = {ω | z ω = true}ᶜ.indicator fun _ => (-1 : ℝ) := by
        funext ω; by_cases h : z ω = true <;> simp [sOne, Set.indicator, h]
      rw [this, integral_indicator hA.compl, setIntegral_const, hAc]; norm_num
    · have : (fun ω => sOne true (z ω)) = {ω | z ω = true}.indicator fun _ => (1 : ℝ) := by
        funext ω; by_cases h : z ω = true <;> simp [sOne, Set.indicator, h]
      rw [this, integral_indicator hA, setIntegral_const, hsym]; norm_num
  refine nat_engine T (fun Wm hWm ε hε x hx => netted_marginal T.E hv hsm hinds hv0 hτ hd hC hq hgr
    hmom hc hc0 hα0 hαA hNα hφ hα hcost Wm hWm ε hε x hx) ?_
  rw [hmean]
  refine hW.trans_le ?_
  have h1 : μ0 ≤ max (μ0 - 2 * ((τlin * ∫ ω, Real.sign (v ω) ∂P + ∫ ω, deriv τs (αinf * v ω) ∂P)
      * ((if σ then 1 else -1) / 2))) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    linarith
  have := pow_le_pow_left₀ hμ.le h1 2
  linarith

/-- **(iii), last clause.** If a gross convex fee keeps every copycat family of both signs within every bound
`W̄ > λ²σ_η²`, then `[-μ₀, μ₀] ⊆ [τ'₋(0), τ'₊(0)] = ∂τ(0)`. -/
theorem natural_iii_forces_kink (T : Bool → NatFamily μ0 lam) {τ c : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hc : HasDerivWithinAt c 0 (Ioi 0) 0)
    (hcost : ∀ σ N j x, 0 ≤ x →
      ((T σ).E N).C (Sum.inr j) x = E2 (fun b => τ (x * sOne σ b)) + c x) {σ2 : ℝ}
    (hsafe : ∀ σ, ∀ Wbar, lam ^ 2 * σ2 < Wbar → ∀ N, 1 ≤ N →
      Wx lam σ2 (((T σ).E N).m ((T σ).w N)) ≤ Wbar) :
    Icc (-μ0) μ0 ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0) := by
  have key : ∀ σ : Bool, μ0 ≤ if σ then derivWithin τ (Ioi 0) 0 else -derivWithin τ (Iio 0) 0 := by
    intro σ
    by_contra hcon; push Not at hcon
    set d := if σ then derivWithin τ (Ioi 0) 0 else -derivWithin τ (Iio 0) 0
    have hpos : 0 < max (μ0 - d) 0 ^ 2 := by
      have : 0 < max (μ0 - d) 0 := lt_max_of_lt_left (by linarith)
      positivity
    obtain ⟨N, hN, h⟩ := natural_iii_gross (T σ) σ hτ h0 hc (hcost σ) (σ2 := σ2)
      (M := lam ^ 2 * σ2 + max (μ0 - d) 0 ^ 2 / 2) (by linarith)
    exact absurd (hsafe σ _ (by linarith) N hN) (not_le.2 h)
  have h1 := key true
  have h2 := key false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  exact Icc_subset_Icc (by linarith) h1

/-- **The minus-sign floor of an earlier version of the paper is false.** `μ₀ = 1`, `τ(u) = |u|/2` on incumbent and frictionless `s₋` copycats
(costs `w/2` and `w/4` on `[0,∞)`), so `τ'₋(0) = -1/2`. At every equilibrium and every `N`,
`W_x = λ²σ_η² + 1/4`, below the earlier `λ²σ_η² + (μ₀ - τ'₋(0))² = λ²σ_η² + 9/4`. -/
theorem printed_minus_floor_false {lam : ℝ} (hl : 0 < lam) (σ2 : ℝ) {N : ℕ}
    {C0 Cc : ℝ → ℝ} {h1 : C0 0 = 0} {h2 : Cc 0 = 0} {h3 : ConvexOn ℝ (Ici 0) C0}
    {h4 : ConvexOn ℝ (Ici 0) Cc} {h5 : DifferentiableWithinAt ℝ C0 (Ioi 0) 0}
    {h6 : DifferentiableWithinAt ℝ Cc (Ioi 0) 0}
    (hC0 : ∀ x, C0 x = E2 fun b => 1 / 2 * |x * zv b|)
    (hCc : ∀ x, Cc x = E2 fun b => 1 / 2 * |x * sOne false b|)
    {w : Unit ⊕ Fin N → ℝ} (hw : (natEcon 1 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).IsEq w) :
    Wx lam σ2 ((natEcon 1 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).m w) = lam ^ 2 * σ2 + 1 / 4 ∧
    Wx lam σ2 ((natEcon 1 lam hl N C0 Cc h1 h2 h3 h4 h5 h6).m w)
      < lam ^ 2 * σ2 + max (1 - derivWithin (fun u : ℝ => 1 / 2 * |u|) (Iio 0) 0) 0 ^ 2 := by
  set E := natEcon 1 lam hl N C0 Cc h1 h2 h3 h4 h5 h6 with hE
  have hC0' : ∀ x, 0 ≤ x → C0 x = 1 / 2 * x := fun x hx => by
    rw [hC0]; simp [E2, zv, abs_of_nonneg hx]
  have hCc' : ∀ x, 0 ≤ x → Cc x = 1 / 4 * x := fun x hx => by
    rw [hCc]; simp [E2, sOne, abs_of_nonneg hx]; ring
  -- marginal costs
  have hlinR : ∀ (f : ℝ → ℝ) (a : ℝ), (∀ x, 0 ≤ x → f x = a * x) → ∀ x, 0 ≤ x →
      derivWithin f (Ioi x) x = a := by
    intro f a hf x hx
    have : HasDerivWithinAt (fun y : ℝ => a * y) a (Ioi x) x := by
      simpa using (hasDerivWithinAt_id x (Ioi x)).const_mul a
    exact (this.congr (fun y hy => hf y (hx.trans (le_of_lt hy))) (hf x hx)).derivWithin
      (uniqueDiffWithinAt_Ioi x)
  have hlinL : ∀ (f : ℝ → ℝ) (a : ℝ), (∀ x, 0 ≤ x → f x = a * x) → ∀ x, 0 < x →
      derivWithin f (Iio x) x = a := by
    intro f a hf x hx
    have h7 : HasDerivWithinAt (fun y : ℝ => a * y) a (Iio x) x := by
      simpa using (hasDerivWithinAt_id x (Iio x)).const_mul a
    have h8 : f =ᶠ[𝓝[<] x] fun y => a * y := by
      filter_upwards [Ioo_mem_nhdsLT hx] with y hy using hf y hy.1.le
    exact (h7.congr_of_eventuallyEq h8 (hf x hx.le)).derivWithin (uniqueDiffWithinAt_Iio x)
  set m := E.m w with hm
  have hmv : m = w (Sum.inl ()) + (∑ j, w (Sum.inr j)) / 2 := by rw [hm, hE, nat_m]
  have hg1 : E.g w (Sum.inl ()) = 1 - lam * m := by
    unfold Econ.g Econ.ρ; rw [inner_real, ← hm]; simp [hE, natEcon]
  have hg2 : ∀ j, E.g w (Sum.inr j) = 1 / 2 * (1 - lam * m) := by
    intro j; unfold Econ.g Econ.ρ; rw [inner_real, ← hm]; simp [hE, natEcon]
  have hub : 1 / 2 ≤ lam * m := by
    have h7 := (hw (Sum.inl ())).2.1
    rw [hg1, show E.CR (Sum.inl ()) (w (Sum.inl ())) = 1 / 2 from
      hlinR C0 _ hC0' _ (hw (Sum.inl ())).1] at h7
    linarith
  have hlb : lam * m ≤ 1 / 2 := by
    -- some sleeve is active
    have hmpos : 0 < m := by
      by_contra h; push Not at h; nlinarith
    by_cases hi : 0 < w (Sum.inl ())
    · have h7 := (hw (Sum.inl ())).2.2 hi
      rw [hg1, show E.CL (Sum.inl ()) (w (Sum.inl ())) = 1 / 2 from hlinL C0 _ hC0' _ hi] at h7
      linarith
    · have h8 : w (Sum.inl ()) = 0 := le_antisymm (not_lt.1 hi) (hw (Sum.inl ())).1
      rw [hmv, h8, zero_add] at hmpos
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ : Fin N => (0 : ℝ)) (g := fun j => w (Sum.inr j)) (by simpa using by linarith)
      have h7 := (hw (Sum.inr j)).2.2 hj
      rw [hg2, show E.CL (Sum.inr j) (w (Sum.inr j)) = 1 / 4 from hlinL Cc _ hCc' _ hj] at h7
      linarith
  have hlm : lam * m = 1 / 2 := le_antisymm hlb hub
  have hW : Wx lam σ2 m = lam ^ 2 * σ2 + 1 / 4 := by
    unfold Wx
    rw [Real.norm_eq_abs, sq_abs]
    have : lam ^ 2 * m ^ 2 = 1 / 4 := by rw [← mul_pow, hlm]; norm_num
    linarith
  refine ⟨hW, ?_⟩
  have hd : derivWithin (fun u : ℝ => 1 / 2 * |u|) (Iio 0) 0 = -(1 / 2) := by
    have h7 : HasDerivWithinAt (fun u : ℝ => 1 / 2 * |u|) (-(1 / 2)) (Iio 0) 0 := by
      have h8 : HasDerivWithinAt (fun u : ℝ => -(1 / 2) * u) (-(1 / 2)) (Iio 0) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Iio 0)).const_mul (-(1 / 2) : ℝ)
      exact h8.congr (fun u hu => by rw [abs_of_neg hu]; ring) (by simp)
    exact h7.derivWithin (uniqueDiffWithinAt_Iio 0)
  rw [hW, hd]; norm_num

end V77Natural
