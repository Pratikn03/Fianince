import PublicationRevision61
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalExpectation

/-!
# Paper 1, Revision 89a: the dealers' problem and the characterization at every state

Main Theorem 5.1 (`n:thm_inventory`) and Online Supplement Theorem S3.1 (`thm:inventory`), from the model. This file
treats one step of the inventory economy from an arbitrary state `(H_t, u_{·,t+1}) = (H, v)`.

* `Dealers`: the primitives `(ā, A, σ_F, σ_ξ)`. `shockLaw`: the law of `(ΔF_{t+1}, ξ_{t+1})`, a product of centered
  Gaussian laws.
* `lawPrice`: a linear pricing law. `IsNextPrice`: the next pricing error solves its own equation, because the law at
  date `t + 1` contains the trades `u_{·,t+2}`, which react to `x_{t+1}`.
* `dealerUtility`: expected CARA utility of a dealer who buys `h` at `p_t`, passes the share `ā` to the next generation
  and the rest to passive capital, both at `p_{t+1}`.
* `ClearsEverywhere`: at every state the inventory `H` maximizes expected utility, and `V` is the variance of the next
  price. This is market clearing as printed; `demand_iff` derives `H = (E p_{t+1} - p_t)/(A V)` from the optimization.
* `clears_iff`: for any linear law, market clearing at every state is equivalent to the equations for the coefficients.
  `printed_clears_iff`: the same for the printed law, with the printed system.
* `freezing`, `condExp_step`, `condVar_step`: along any path on which the next shocks are independent of the dealers'
  information, the state-by-state moments are the conditional expectation and the conditional variance.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace Paper1Revision89

/-- Dealer primitives: carry share `ab = ā ∈ [0, 1)`, risk aversion `A > 0`, and the standard deviations `σ_F > 0` of
news about the fundamental and `σ_ξ > 0` of the flow shock. -/
structure Dealers where
  ab : ℝ
  A : ℝ
  sF : ℝ
  sX : ℝ
  ab0 : 0 ≤ ab
  ab1 : ab < 1
  A0 : 0 < A
  F0 : 0 < sF
  X0 : 0 < sX

/-- A variance `s²` as a nonnegative real. -/
def sqNN (s : ℝ) : ℝ≥0 := ⟨s^2, sq_nonneg s⟩

@[simp] theorem coe_sqNN (s : ℝ) : ((sqNN s : ℝ≥0) : ℝ) = s^2 := rfl

/-- The law of the shocks `(ΔF, ξ)` of one date: independent, `N(0, σ_F²)` and `N(0, σ_ξ²)`. -/
noncomputable def shockLaw (E : Dealers) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (sqNN E.sF)).prod (gaussianReal 0 (sqNN E.sX))

instance (E : Dealers) : IsProbabilityMeasure (shockLaw E) := by unfold shockLaw; infer_instance

section OneStep

variable {K : ℕ}

/-- A linear pricing law: the pricing error at inventory `H` and next trades `v`. -/
def lawPrice (κ : ℝ) (β : Fin K → ℝ) (H : ℝ) (v : Fin K → ℝ) : ℝ := -κ*H + ∑ i, β i*v i

/-- Customer flow `Y = ∑ u_i + ξ`. -/
def customerFlow (v : Fin K → ℝ) (ξ : ℝ) : ℝ := ∑ i, v i + ξ

/-- Inventory accounting `H' = ā H - Y'`. -/
def nextInventory (ab H : ℝ) (v : Fin K → ℝ) (ξ : ℝ) : ℝ := ab*H - customerFlow v ξ

/-- The groups' rule `u'_i = r_i u_i + w_i x`. -/
def nextTrades (w r v : Fin K → ℝ) (x : ℝ) : Fin K → ℝ := fun i => r i*v i + w i*x

/-- `X H v ξ` is the next pricing error from the state `(H, v)` when the flow shock is `ξ`: it satisfies the pricing
law at the next state, which itself depends on it through the groups' trades. -/
def IsNextPrice (ab κ : ℝ) (w r β : Fin K → ℝ) (X : ℝ → (Fin K → ℝ) → ℝ → ℝ) : Prop :=
  ∀ H v ξ, X H v ξ = lawPrice κ β (nextInventory ab H v ξ) (nextTrades w r v (X H v ξ))

/-- Terminal wealth of a dealer with other wealth `W0` who buys `h` at `p` and sells the share `ā` to the next
generation and the share `1 - ā` to passive capital, both at `p'`. -/
def dealerWealth (ab p p' W0 h : ℝ) : ℝ := W0 - p*h + (p'*(ab*h) + p'*((1-ab)*h))

/-- Expected CARA utility `E[-exp(-A W)]` at the state `(H, v)`, when the fundamental is `F` and the pricing errors are
`x` now and `X ξ` next. -/
noncomputable def dealerUtility (E : Dealers) (F x : ℝ) (X : ℝ → ℝ) (W0 h : ℝ) : ℝ :=
  ∫ s, -Real.exp (-(E.A*dealerWealth E.ab (F+x) (F+s.1+X s.2) W0 h)) ∂(shockLaw E)

/-- **Market clearing at every state.** There is a next pricing error `X` consistent with the pricing law such that at
every state `(H, v)`, for every value of the fundamental and every other wealth, the aggregate inventory `H` is an
optimal holding of the representative dealer, and `V` is the variance of the next price. -/
def ClearsEverywhere (E : Dealers) (w r : Fin K → ℝ) (κ : ℝ) (β : Fin K → ℝ) (V : ℝ) : Prop :=
  ∃ X, IsNextPrice E.ab κ w r β X ∧ ∀ H v F,
    Var[fun s => F+s.1+X H v s.2; shockLaw E] = V ∧
    ∀ W0, IsMaxOn (dealerUtility E F (lawPrice κ β H v) (X H v) W0) univ H

/-! ### The dealers' optimization -/

/-- The law of `ΔF + c ξ`. -/
theorem innovation_law (E : Dealers) (c : ℝ) :
    (shockLaw E).map (fun s => s.1+c*s.2) = gaussianReal 0 (sqNN E.sF+sqNN c*sqNN E.sX) := by
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (sqNN E.sF)) (shockLaw E) :=
    ⟨by fun_prop, by unfold shockLaw; exact measurePreserving_fst.map_eq⟩
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (sqNN E.sX)) (shockLaw E) :=
    ⟨by fun_prop, by unfold shockLaw; exact measurePreserving_snd.map_eq⟩
  have h3 : HasLaw (fun s : ℝ × ℝ => c*s.2) (gaussianReal 0 (sqNN c*sqNN E.sX)) (shockLaw E) := by
    refine ⟨by fun_prop, ?_⟩
    have h := gaussianReal_map_const_mul (μ := 0) (v := sqNN E.sX) c
    rw [mul_zero] at h
    change (shockLaw E).map ((fun y : ℝ => c*y) ∘ Prod.snd) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), h2.map_eq, h]
    rfl
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun s : ℝ × ℝ => c*s.2) (shockLaw E) := by
    unfold shockLaw
    exact indepFun_prod (X := fun x : ℝ => x) (Y := fun y : ℝ => c*y) (by fun_prop) (by fun_prop)
  have := gaussianReal_add_gaussianReal_of_indepFun hind h1 h3
  rw [add_zero] at this
  exact this

/-- The variance of one step, `σ_F² + c² σ_ξ²`. -/
theorem variance_step (E : Dealers) (m c : ℝ) :
    Var[fun s => m+(s.1+c*s.2); shockLaw E] = E.sF^2+c^2*E.sX^2 := by
  have hl : HasLaw (fun s : ℝ × ℝ => s.1+c*s.2) (gaussianReal 0 (sqNN E.sF+sqNN c*sqNN E.sX)) (shockLaw E) :=
    ⟨by fun_prop, innovation_law E c⟩
  rw [variance_const_add (by fun_prop), hl.variance_eq, variance_id_gaussianReal]
  simp

/-- The mean of one step. -/
theorem mean_step (E : Dealers) (m c : ℝ) : (∫ s, m+(s.1+c*s.2) ∂(shockLaw E)) = m := by
  have hl : HasLaw (fun s : ℝ × ℝ => s.1+c*s.2) (gaussianReal 0 (sqNN E.sF+sqNN c*sqNN E.sX)) (shockLaw E) :=
    ⟨by fun_prop, innovation_law E c⟩
  have hi : Integrable (fun s : ℝ × ℝ => s.1+c*s.2) (shockLaw E) := by
    have h := (hl.memLp (p := 1) ((memLp_id_gaussianReal (p := 1)).congr_norm (by fun_prop) (by simp)))
    exact memLp_one_iff_integrable.mp h
  rw [integral_add (integrable_const _) hi, hl.integral_eq]
  simp

/-- Expected utility in closed form when the next pricing error is affine in the flow shock. -/
theorem dealerUtility_affine (E : Dealers) (F x m c W0 h : ℝ) :
    dealerUtility E F x (fun ξ => m+c*ξ) W0 h =
      -Real.exp (-(E.A*W0)-E.A*h*(m-x)+(E.A*h)^2*(E.sF^2+c^2*E.sX^2)/2) := by
  have hl : HasLaw (fun s : ℝ × ℝ => s.1+c*s.2) (gaussianReal 0 (sqNN E.sF+sqNN c*sqNN E.sX)) (shockLaw E) :=
    ⟨by fun_prop, innovation_law E c⟩
  have hm := mgf_gaussianReal hl (-(E.A*h))
  unfold mgf at hm
  have h1 : ∀ s : ℝ × ℝ, -Real.exp (-(E.A*dealerWealth E.ab (F+x) (F+s.1+(m+c*s.2)) W0 h)) =
      (-Real.exp (-(E.A*W0)-E.A*h*(m-x)))*Real.exp (-(E.A*h)*(s.1+c*s.2)) := fun s => by
    rw [neg_mul, ← Real.exp_add]
    congr 2
    unfold dealerWealth; ring
  unfold dealerUtility
  simp only [h1]
  rw [integral_const_mul, hm, neg_mul, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_add, NNReal.coe_mul, coe_sqNN]
  ring

/-- **The dealers' first-order condition, necessary and sufficient.** With a normal next price of conditional mean
`F + m` and conditional variance `V = σ_F² + c² σ_ξ²`, the holding `H` maximizes expected CARA utility if and only if
the expected price change is `A V H`, i.e. `H = (E_t p_{t+1} - p_t)/(A V)`. -/
theorem demand_iff (E : Dealers) (F x m c W0 H : ℝ) :
    IsMaxOn (dealerUtility E F x (fun ξ => m+c*ξ) W0) univ H ↔ m-x = E.A*(E.sF^2+c^2*E.sX^2)*H := by
  set V := E.sF^2+c^2*E.sX^2 with hV
  have hV0 : 0 < V := by have := E.F0; positivity
  have hA := E.A0
  have key : ∀ h, dealerUtility E F x (fun ξ => m+c*ξ) W0 h ≤ dealerUtility E F x (fun ξ => m+c*ξ) W0 H ↔
      -(E.A*H*(m-x))+(E.A*H)^2*V/2 ≤ -(E.A*h*(m-x))+(E.A*h)^2*V/2 := fun h => by
    rw [dealerUtility_affine, dealerUtility_affine, ← hV, neg_le_neg_iff, Real.exp_le_exp]
    constructor <;> intro h <;> linarith
  rw [isMaxOn_univ_iff]
  simp only [key]
  constructor
  · intro h
    have h1 := h ((m-x)/(E.A*V))
    have h2 : -(E.A*((m-x)/(E.A*V))*(m-x))+(E.A*((m-x)/(E.A*V)))^2*V/2 = -((m-x)^2/(2*V)) := by
      field_simp; ring
    rw [h2] at h1
    have h3 : (m-x-E.A*V*H)^2 ≤ 0 := by
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*V)
      have h5 : 2*V*(-((m-x)^2/(2*V))) = -(m-x)^2 := by field_simp
      rw [h5] at h4
      nlinarith
    have h6 : m-x-E.A*V*H = 0 := by nlinarith [sq_nonneg (m-x-E.A*V*H)]
    linarith
  · intro h y
    rw [h]
    nlinarith [mul_nonneg (mul_nonneg hA.le hA.le) (mul_nonneg hV0.le (sq_nonneg (y-H)))]

/-! ### The next price and the coefficient equations -/

/-- The pricing error of the next date, solved from its own equation, at one state and one shock. -/
theorem price_solve {ab κ : ℝ} {w r β : Fin K → ℝ} {H ξ x : ℝ} {v : Fin K → ℝ}
    (h1 : x = lawPrice κ β (nextInventory ab H v ξ) (nextTrades w r v x)) :
    (1-∑ i, β i*w i)*x = -κ*ab*H + ∑ i, (κ+β i*r i)*v i + κ*ξ := by
  unfold lawPrice nextInventory nextTrades customerFlow at h1
  have h2 : ∑ i, β i*(r i*v i+w i*x) = ∑ i, β i*r i*v i + (∑ i, β i*w i)*x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, (κ+β i*r i)*v i = κ*∑ i, v i + ∑ i, β i*r i*v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [h3]
  linarith

/-- The same for the function `X` of the state and the shock. -/
theorem nextPrice_eq {ab κ : ℝ} {w r β : Fin K → ℝ} {X : ℝ → (Fin K → ℝ) → ℝ → ℝ}
    (h : IsNextPrice ab κ w r β X) (H : ℝ) (v : Fin K → ℝ) (ξ : ℝ) :
    (1-∑ i, β i*w i)*X H v ξ = -κ*ab*H + ∑ i, (κ+β i*r i)*v i + κ*ξ := price_solve (h H v ξ)

/-- A linear law with a consistent next price has `∑ β_i w_i ≠ 1`: otherwise the next price is not determined. -/
theorem loop_ne_zero {ab κ : ℝ} {w r β : Fin K → ℝ} {X : ℝ → (Fin K → ℝ) → ℝ → ℝ} (hr : ∀ i, r i ≠ 0)
    (h : IsNextPrice ab κ w r β X) : 1-∑ i, β i*w i ≠ 0 := by
  classical
  intro h0
  have hκ : κ = 0 := by
    have := nextPrice_eq h 0 0 1
    rw [h0] at this
    simpa using this.symm
  have hβ : ∀ i, β i = 0 := fun i => by
    have := nextPrice_eq h 0 (Pi.single i 1) 0
    rw [h0, hκ] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_mul,
      neg_zero, zero_add, add_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (hr i)
  simp [hβ] at h0

/-- The affine form of the next pricing error: conditional mean plus `κ/D` times the flow shock. -/
theorem nextPrice_affine {ab κ : ℝ} {w r β : Fin K → ℝ} {X : ℝ → (Fin K → ℝ) → ℝ → ℝ}
    (h : IsNextPrice ab κ w r β X) (hD : 1-∑ i, β i*w i ≠ 0) (H : ℝ) (v : Fin K → ℝ) :
    X H v = fun ξ => (-κ*ab*H + ∑ i, (κ+β i*r i)*v i)/(1-∑ i, β i*w i) + κ/(1-∑ i, β i*w i)*ξ := by
  funext ξ
  have := nextPrice_eq h H v ξ
  field_simp
  linarith

/-- The affine formula defines a consistent next price. -/
theorem isNextPrice_affine (ab κ : ℝ) (w r β : Fin K → ℝ) (hD : 1-∑ i, β i*w i ≠ 0) :
    IsNextPrice ab κ w r β (fun H v ξ =>
      (-κ*ab*H + ∑ i, (κ+β i*r i)*v i)/(1-∑ i, β i*w i) + κ/(1-∑ i, β i*w i)*ξ) := by
  intro H v ξ
  set D := 1-∑ i, β i*w i with hDd
  set x := (-κ*ab*H + ∑ i, (κ+β i*r i)*v i)/D + κ/D*ξ with hx
  have hDx : D*x = -κ*ab*H + ∑ i, (κ+β i*r i)*v i + κ*ξ := by rw [hx]; field_simp
  unfold lawPrice nextInventory nextTrades customerFlow
  have h2 : ∑ i, β i*(r i*v i+w i*x) = ∑ i, β i*r i*v i + (∑ i, β i*w i)*x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, (κ+β i*r i)*v i = κ*∑ i, v i + ∑ i, β i*r i*v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, β i*w i = 1-D := by rw [hDd]; ring
  rw [h3] at hDx
  rw [h2, h4]
  linarith

/-- **Market clearing at every state, for any linear law.** With `D = 1 - ∑ β_i w_i`, the market clears at every state
with one-step variance `V` if and only if `D ≠ 0`, `κ (D - ā) = A V D`, `β_i (D - r_i) = κ` for every group, and
`V = σ_F² + κ² σ_ξ²/D²`. -/
theorem clears_iff (E : Dealers) (w r : Fin K → ℝ) (hr : ∀ i, r i ≠ 0) (κ : ℝ) (β : Fin K → ℝ) (V : ℝ) :
    ClearsEverywhere E w r κ β V ↔
      1-∑ i, β i*w i ≠ 0 ∧ κ*((1-∑ i, β i*w i)-E.ab) = E.A*V*(1-∑ i, β i*w i) ∧
      (∀ i, β i*((1-∑ i, β i*w i)-r i) = κ) ∧ V = E.sF^2+κ^2*E.sX^2/(1-∑ i, β i*w i)^2 := by
  set D := 1-∑ i, β i*w i with hDd
  have hvar : ∀ (m F : ℝ), Var[fun s => F+s.1+(m+κ/D*s.2); shockLaw E] = E.sF^2+(κ/D)^2*E.sX^2 := fun m F => by
    rw [← variance_step E (F+m) (κ/D)]
    congr 1
    funext s; ring
  have hsq : E.sF^2+(κ/D)^2*E.sX^2 = E.sF^2+κ^2*E.sX^2/D^2 := by rw [div_pow]; ring
  constructor
  · rintro ⟨X, hX, hc⟩
    have hD : D ≠ 0 := loop_ne_zero hr hX
    have hXa := nextPrice_affine hX hD
    have hV : V = E.sF^2+κ^2*E.sX^2/D^2 := by
      have h := (hc 0 0 0).1
      rw [hXa, hvar, hsq] at h
      exact h.symm
    have hfoc : ∀ (H : ℝ) (v : Fin K → ℝ), (-κ*E.ab*H + ∑ i, (κ+β i*r i)*v i)/D
        - (-κ*H + ∑ i, β i*v i) = E.A*V*H := fun H v => by
      have h := (hc H v 0).2 0
      rw [hXa, demand_iff, hsq, ← hV] at h
      exact h
    have hn := CurrentMM.p1_inventory_necessity E.A V E.ab κ D r β hD hfoc
    exact ⟨hD, hn.1, hn.2, hV⟩
  · rintro ⟨hD, hκ, hβ, hV⟩
    refine ⟨_, isNextPrice_affine E.ab κ w r β hD, fun H v F => ⟨?_, fun W0 => ?_⟩⟩
    · rw [hV, ← hsq]; exact hvar _ F
    · rw [demand_iff, hsq, ← hV, sub_eq_iff_eq_add]
      have h1 : ∑ i, (κ+β i*r i)*v i = D*∑ i, β i*v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by linear_combination (-(v i))*hβ i
      rw [h1, div_eq_iff hD]
      unfold lawPrice
      linear_combination H*hκ

/-- In a market that clears at every state, unit inventory has a nonzero price. -/
theorem impact_ne_zero {E : Dealers} {w r : Fin K → ℝ} (hr : ∀ i, r i ≠ 0) {κ : ℝ} {β : Fin K → ℝ} {V : ℝ}
    (h : ClearsEverywhere E w r κ β V) : κ ≠ 0 := by
  obtain ⟨hD, hκ, -, hV⟩ := (clears_iff E w r hr κ β V).mp h
  intro h0
  rw [h0, zero_mul] at hκ
  have hV0 : 0 < V := by rw [hV]; have := E.F0; positivity
  exact mul_ne_zero (mul_pos E.A0 hV0).ne' hD hκ.symm

/-- The printed coefficients `κ/(D - r_i)` on the groups' next trades. -/
noncomputable def printedLoad (κ D : ℝ) (r : Fin K → ℝ) : Fin K → ℝ := fun i => κ/(D-r i)

theorem printedLoad_sum (κ D : ℝ) (w r : Fin K → ℝ) :
    ∑ i, printedLoad κ D r i*w i = κ*∑ i, w i/(D-r i) := by
  unfold printedLoad; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Main Theorem 5.1(i), the static part, in both directions.** For the printed law with `D ≠ 0` and `D ≠ r_i`, the
market clears at every state with one-step variance `V` if and only if `(κ, D, V)` solves the printed system. With no
groups `D` does not enter the law, so the statement needs at least one group; its weight may be zero. -/
theorem printed_clears_iff (E : Dealers) (hK : 0 < K) (w r : Fin K → ℝ) (hr : ∀ i, r i ≠ 0) (κ D V : ℝ)
    (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) :
    ClearsEverywhere E w r κ (printedLoad κ D r) V ↔
      D = 1-κ*∑ i, w i/(D-r i) ∧ κ*(D-E.ab) = E.A*V*D ∧ V = E.sF^2+κ^2*E.sX^2/D^2 := by
  rw [← printedLoad_sum]
  constructor
  · intro h
    have hκ := impact_ne_zero hr h
    obtain ⟨hD, h1, h2, h3⟩ := (clears_iff E w r hr κ _ V).mp h
    have h4 := h2 ⟨0, hK⟩
    set D' := 1-∑ i, printedLoad κ D r i*w i
    have h5 : D-r ⟨0, hK⟩ ≠ 0 := sub_ne_zero.mpr (hDr _)
    have h6 : D = D' := by
      unfold printedLoad at h4
      rw [div_mul_eq_mul_div, div_eq_iff h5] at h4
      have := mul_left_cancel₀ hκ h4
      linarith
    rw [h6]
    exact ⟨rfl, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [clears_iff E w r hr, ← h1]
    refine ⟨hD0, h2, fun i => ?_, h3⟩
    have h5 : D-r i ≠ 0 := sub_ne_zero.mpr (hDr i)
    unfold printedLoad
    field_simp

/-- **Every linear law that clears the market at every state has the printed form**, with `D = 1 - ∑ β_i w_i`. -/
theorem printed_form {E : Dealers} {w r : Fin K → ℝ} (hr : ∀ i, r i ≠ 0) {κ : ℝ} {β : Fin K → ℝ} {V : ℝ}
    (h : ClearsEverywhere E w r κ β V) :
    let D := 1-∑ i, β i*w i
    D ≠ 0 ∧ (∀ i, D ≠ r i) ∧ β = printedLoad κ D r := by
  intro D
  have hκ := impact_ne_zero hr h
  obtain ⟨hD, -, h2, -⟩ := (clears_iff E w r hr κ β V).mp h
  have h3 : ∀ i, D ≠ r i := fun i hi => by
    have := h2 i
    rw [show (1-∑ i, β i*w i) = r i from hi, sub_self, mul_zero] at this
    exact hκ this.symm
  refine ⟨hD, h3, funext fun i => ?_⟩
  unfold printedLoad
  rw [eq_div_iff (sub_ne_zero.mpr (h3 i))]
  exact h2 i

end OneStep

/-! ### The state-by-state moments are conditional moments -/

section Conditional

variable {Ω Z S : Type*} {𝓖 m₀ : MeasurableSpace Ω} [MeasurableSpace Z] [MeasurableSpace S]

/-- **Freezing the state.** If `s` is known to the dealers (`𝓖`-measurable) and the shock `ζ` is independent of what
they know, the conditional expectation of `g (s, ζ)` is the integral over the law of `ζ` at the frozen state. -/
theorem freezing {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m₀) (ζ : Ω → Z)
    (hζ : Measurable ζ) (hind : Indep (MeasurableSpace.comap ζ inferInstance) 𝓖 P) (s : Ω → S)
    (hs : Measurable[𝓖] s) (g : S × Z → ℝ) (hg : Measurable g) (hint : Integrable (fun ω => g (s ω, ζ ω)) P) :
    P[fun ω => g (s ω, ζ ω) | 𝓖] =ᵐ[P] fun ω => ∫ z, g (s ω, z) ∂(P.map ζ) := by
  have hsm : Measurable s := hs.mono h𝓖 le_rfl
  have hprob : IsProbabilityMeasure (P.map ζ) :=
    (Measure.isProbabilityMeasure_map_iff hζ.aemeasurable).mpr inferInstance
  have hGm : StronglyMeasurable (fun y => ∫ z, g (y, z) ∂(P.map ζ)) :=
    hg.stronglyMeasurable.integral_prod_right'
  -- the joint law of a known variable and the shock is a product
  have hlaw {S' : Type _} [MeasurableSpace S'] (s' : Ω → S') (hs' : Measurable[𝓖] s') :
      P.map (fun ω => (s' ω, ζ ω)) = (P.map s').prod (P.map ζ) := by
    have hI : IndepFun s' ζ P := by
      rw [IndepFun_iff_Indep]
      exact (indep_of_indep_of_le_right hind hs'.comap_le).symm
    exact (indepFun_iff_map_prod_eq_prod_map_map (hs'.mono h𝓖 le_rfl).aemeasurable hζ.aemeasurable).mp hI
  have hGint : Integrable (fun ω => ∫ z, g (s ω, z) ∂(P.map ζ)) P := by
    have h1 : Integrable g ((P.map s).prod (P.map ζ)) := by
      rw [← hlaw s hs]
      exact (integrable_map_measure hg.aestronglyMeasurable (hsm.prodMk hζ).aemeasurable).mpr hint
    exact (integrable_map_measure hGm.aestronglyMeasurable hsm.aemeasurable).mp h1.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖 hint (fun _ _ _ => hGint.integrableOn) (fun B hB _ => ?_)
    (hGm.comp_measurable hs).aestronglyMeasurable).symm
  -- compare the integrals over `B ∈ 𝓖` through the pair (state, indicator of `B`)
  let b : Ω → ℝ := B.indicator (fun _ => 1)
  have hb : Measurable[𝓖] b := measurable_const.indicator hB
  have hbg (f : Ω → ℝ) : ∫ ω in B, f ω ∂P = ∫ ω, b ω*f ω ∂P := by
    rw [← integral_indicator (h𝓖 _ hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [b, hω]
  rw [hbg, hbg]
  let q : S × ℝ → ℝ := fun y => y.2*∫ z, g (y.1, z) ∂(P.map ζ)
  let p : (S × ℝ) × Z → ℝ := fun y => y.1.2*g (y.1.1, y.2)
  have hpm : Measurable p := by
    simp only [p]; exact (measurable_snd.comp measurable_fst).mul (hg.comp (by fun_prop))
  have hqm : AEStronglyMeasurable q (P.map (fun ω => (s ω, b ω))) :=
    (measurable_snd.stronglyMeasurable.mul (hGm.comp_measurable measurable_fst)).aestronglyMeasurable
  have hpair : Measurable[𝓖] (fun ω => (s ω, b ω)) := hs.prodMk hb
  have hpairm : Measurable (fun ω => (s ω, b ω)) := hpair.mono h𝓖 le_rfl
  have hpint : Integrable p ((P.map (fun ω => (s ω, b ω))).prod (P.map ζ)) := by
    rw [← hlaw _ hpair, integrable_map_measure hpm.aestronglyMeasurable (hpairm.prodMk hζ).aemeasurable]
    refine hint.norm.mono' (hpm.comp (hpairm.prodMk hζ)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [p, b, hω]
  have e1 : ∫ ω, b ω*∫ z, g (s ω, z) ∂(P.map ζ) ∂P = ∫ y, q y ∂(P.map (fun ω => (s ω, b ω))) :=
    (integral_map hpairm.aemeasurable hqm).symm
  have e2 : ∫ ω, b ω*g (s ω, ζ ω) ∂P = ∫ y, p y ∂((P.map (fun ω => (s ω, b ω))).prod (P.map ζ)) := by
    rw [← hlaw _ hpair, integral_map (hpairm.prodMk hζ).aemeasurable hpm.aestronglyMeasurable]
  rw [e1, e2, integral_prod _ hpint]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [q, p]; rw [integral_const_mul])

/-- **One-step conditional expectation.** For a state known to the dealers and shocks independent of it, the
conditional expectation of `m + ΔF + c ξ` is `m`. -/
theorem condExp_step (E : Dealers) {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m₀) (f ξ m : Ω → ℝ)
    (hfξ : Measurable (fun ω => (f ω, ξ ω))) (hlaw : P.map (fun ω => (f ω, ξ ω)) = shockLaw E)
    (hind : Indep (MeasurableSpace.comap (fun ω => (f ω, ξ ω)) inferInstance) 𝓖 P) (hm : Measurable[𝓖] m)
    (hm1 : Integrable m P) (c : ℝ) : P[fun ω => m ω+(f ω+c*ξ ω) | 𝓖] =ᵐ[P] m := by
  have hl : HasLaw (fun s : ℝ × ℝ => s.1+c*s.2) (gaussianReal 0 (sqNN E.sF+sqNN c*sqNN E.sX)) (shockLaw E) :=
    ⟨by fun_prop, innovation_law E c⟩
  have hi : Integrable (fun s : ℝ × ℝ => s.1+c*s.2) (shockLaw E) := memLp_one_iff_integrable.mp
    (hl.memLp (p := 1) ((memLp_id_gaussianReal (p := 1)).congr_norm (by fun_prop) (by simp)))
  have hi' : Integrable (fun ω => f ω+c*ξ ω) P := by
    rw [← hlaw] at hi
    exact (integrable_map_measure (by fun_prop) hfξ.aemeasurable).mp hi
  have h := freezing h𝓖 (fun ω => (f ω, ξ ω)) hfξ hind m hm (fun y : ℝ × (ℝ × ℝ) => y.1+(y.2.1+c*y.2.2))
    (by fun_prop) (hm1.add hi')
  refine h.trans (ae_of_all _ fun ω => ?_)
  rw [hlaw]; exact mean_step E (m ω) c

/-- **One-step conditional variance.** It is `σ_F² + c² σ_ξ²`, whatever the state. -/
theorem condVar_step (E : Dealers) {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m₀) (f ξ m : Ω → ℝ)
    (hfξ : Measurable (fun ω => (f ω, ξ ω))) (hlaw : P.map (fun ω => (f ω, ξ ω)) = shockLaw E)
    (hind : Indep (MeasurableSpace.comap (fun ω => (f ω, ξ ω)) inferInstance) 𝓖 P) (hm : Measurable[𝓖] m)
    (hm1 : Integrable m P) (c : ℝ) :
    Var[fun ω => m ω+(f ω+c*ξ ω); P | 𝓖] =ᵐ[P] fun _ => E.sF^2+c^2*E.sX^2 := by
  have h1 := condExp_step E h𝓖 f ξ m hfξ hlaw hind hm hm1 c
  have h2 : (fun ω => m ω+(f ω+c*ξ ω)) - P[fun ω => m ω+(f ω+c*ξ ω) | 𝓖] =ᵐ[P] fun ω => f ω+c*ξ ω := by
    filter_upwards [h1] with ω hω
    rw [Pi.sub_apply, hω]; ring
  have h3 : ((fun ω => m ω+(f ω+c*ξ ω)) - P[fun ω => m ω+(f ω+c*ξ ω) | 𝓖])^2 =ᵐ[P] fun ω => (f ω+c*ξ ω)^2 := by
    filter_upwards [h2] with ω hω
    rw [Pi.pow_apply, hω]
  unfold condVar
  refine (condExp_congr_ae h3).trans ?_
  have hmeas : StronglyMeasurable[MeasurableSpace.comap (fun ω => (f ω, ξ ω)) inferInstance]
      (fun ω => (f ω+c*ξ ω)^2) :=
    (Measurable.stronglyMeasurable (f := fun y : ℝ × ℝ => (y.1+c*y.2)^2) (by fun_prop)).comp_measurable
      (comap_measurable _)
  refine (condExp_indep_eq hfξ.comap_le h𝓖 hmeas hind).trans (ae_of_all _ fun ω => ?_)
  change (∫ ω, (f ω+c*ξ ω)^2 ∂P) = _
  have h4 : (∫ ω, (f ω+c*ξ ω)^2 ∂P) = ∫ s, (s.1+c*s.2)^2 ∂(shockLaw E) := by
    rw [← hlaw, integral_map hfξ.aemeasurable (by fun_prop)]
  have h5 := variance_step E 0 c
  simp only [zero_add] at h5
  rw [h4, ← h5, variance_of_integral_eq_zero (by fun_prop)]
  have := mean_step E 0 c
  simpa only [zero_add] using this

/-- **The dealers' objective is a conditional expectation.** At a known state with pricing error `x` now and `X ξ`
next, the state-by-state expected utility of a holding `h` is its conditional expectation given what dealers know,
whenever the utility is integrable. -/
theorem condExp_utility (E : Dealers) {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m₀) (f ξ : Ω → ℝ)
    (hfξ : Measurable (fun ω => (f ω, ξ ω))) (hlaw : P.map (fun ω => (f ω, ξ ω)) = shockLaw E)
    (hind : Indep (MeasurableSpace.comap (fun ω => (f ω, ξ ω)) inferInstance) 𝓖 P) (F x m : Ω → ℝ)
    (hF : Measurable[𝓖] F) (hx : Measurable[𝓖] x) (hm : Measurable[𝓖] m) (c W0 h : ℝ)
    (hint : Integrable (fun ω =>
      -Real.exp (-(E.A*dealerWealth E.ab (F ω+x ω) (F ω+f ω+(m ω+c*ξ ω)) W0 h))) P) :
    P[fun ω => -Real.exp (-(E.A*dealerWealth E.ab (F ω+x ω) (F ω+f ω+(m ω+c*ξ ω)) W0 h)) | 𝓖] =ᵐ[P]
      fun ω => dealerUtility E (F ω) (x ω) (fun ξ => m ω+c*ξ) W0 h := by
  have hg : Measurable (fun y : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      -Real.exp (-(E.A*dealerWealth E.ab (y.1.1+y.1.2.1) (y.1.1+y.2.1+(y.1.2.2+c*y.2.2)) W0 h))) := by
    unfold dealerWealth; fun_prop
  have h1 := freezing h𝓖 (fun ω => (f ω, ξ ω)) hfξ hind (fun ω => (F ω, x ω, m ω)) (hF.prodMk (hx.prodMk hm)) _ hg
    hint
  rw [hlaw] at h1
  exact h1

end Conditional

end Paper1Revision89
