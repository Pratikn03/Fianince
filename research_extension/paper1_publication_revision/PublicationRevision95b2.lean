import PublicationRevision86d
import PublicationRevision95b1
import CurrentProofs.Paper1PartialDisclosureLower

/-!
# Paper 1, Revision 95b2: price and flow responses to a unit impulse, and how far apart two economies are

* `priceResp a κ w r`: the price response `υ` to a unit impulse from the reset state, for merged weights `w` and memory
  rates `r` over any finite set of groups; it solves the closed loop `υ₀ = κ`,
  `υ_{t+1} = a υ_t + κ ∑_{j ≤ t} k_j υ_{t-j}` with `k_j = ∑ i, w i r_i^j`. `priceResp_eq_cohort`, `flow_eq_state`: it
  is the response of the state equations of the model, and `f_{i,t} = w_i ∑_{s ≤ t} r_i^{t-s} υ_s` is the flow
  `q_i y_{i,t}` of group `i`.
* `RespBound`, `respBound_stable`: absolute sums of a response and of the difference of two responses, with constants
  that hold for every number of dates when the feedback budget is at most `s < 1`.
* `flow_gap`, `information_le`: the two-point information of a record of prices and flows.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM

section Responses

variable {ι : Type*} [Fintype ι]

/-- The feedback kernel `k_j = ∑ i, w i r_i^j`. -/
noncomputable def kern (w r : ι → ℝ) (j : ℕ) : ℝ := ∑ i, w i*r i^j

/-- The price response to a unit impulse from the reset state. -/
noncomputable def priceResp (a κ : ℝ) (w r : ι → ℝ) (t : ℕ) : ℝ := κ*Paper1Revision86.response Finset.univ w r a κ t

/-- `h` is the response of the closed loop with kernel `k`. -/
def IsLoop (a κ : ℝ) (k h : ℕ → ℝ) : Prop :=
  h 0 = κ ∧ ∀ t, h (t+1) = a*h t+κ*∑ j ∈ Finset.range (t+1), k j*h (t-j)

theorem priceResp_loop (a κ : ℝ) (w r : ι → ℝ) : IsLoop a κ (kern w r) (priceResp a κ w r) := by
  refine ⟨by unfold priceResp; rw [Paper1Revision86.response_zero, mul_one], fun t => ?_⟩
  unfold priceResp
  rw [Paper1Revision86.response_step]
  have e (k : ℕ) : Paper1Revision40.passiveAR Finset.univ w r a κ k = (if k = 0 then a else 0)+κ*kern w r k := rfl
  simp only [e, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (t+1)) 0, ite_eq_left (by simp), Nat.sub_zero, mul_add, Finset.mul_sum,
      Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem IsLoop.unique {a κ : ℝ} {k h h' : ℕ → ℝ} (H : IsLoop a κ k h) (H' : IsLoop a κ k h') : h = h' := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · rw [H.1, H'.1]
    · rw [H.2, H'.2, ih t (by omega)]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by rw [ih (t-j) (by omega)]

theorem priceResp_one (a κ : ℝ) (w r : ι → ℝ) : priceResp a κ w r 1 = κ*(a+κ*∑ i, w i) := by
  have h := priceResp_loop a κ w r
  rw [h.2 0]
  simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, h.1, kern, pow_zero, mul_one]
  ring

/-- The response of the state equations of the model (groups with adaptation rates `1 - r_i` and intensities
`q_i = w_i/(1 - r_i)`). -/
theorem priceResp_eq_cohort {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (hr : ∀ i, r i ≠ 1) :
    priceResp a κ w r = actualCohortImpulse a κ (fun i => w i/(1-r i)) (fun i => 1-r i) := by
  refine (priceResp_loop a κ w r).unique ⟨p1_impulse_zero _ _ _ _, fun t => ?_⟩
  rw [p1_impulse_closed_loop_recursion]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold cohortKernel kern
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hr i).symm), sub_sub_cancel]

/-- The flow response is the flow `q_i y_{i,t}` of the state equations. -/
theorem flow_eq_state {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (hr : ∀ i, r i ≠ 1) (i : Fin K) (t : ℕ) :
    w i/(1-r i)*cohortImpulseMemory a κ (fun i => w i/(1-r i)) (fun i => 1-r i) i t =
      taggedFlowImpulse (w i) (r i) (priceResp a κ w r) t := by
  rw [p1_impulse_memory_closed, priceResp_eq_cohort a κ w r hr, taggedFlowImpulse, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : 1-r i ≠ 0 := sub_ne_zero.mpr (hr i).symm
  rw [sub_sub_cancel]
  field_simp

theorem flow_zero (w r : ℝ) (υ : ℕ → ℝ) : taggedFlowImpulse w r υ 0 = w*υ 0 := by simp [taggedFlowImpulse]

theorem flow_one (w r : ℝ) (υ : ℕ → ℝ) : taggedFlowImpulse w r υ 1 = w*(r*υ 0+υ 1) := by
  simp [taggedFlowImpulse, Finset.sum_range_succ]

end Responses

section Bounds

/-- Absolute sums over the first dates, for every number of dates: a response is at most `H`, and two responses whose
kernels differ by at most `E` in absolute sum differ by at most `G E`. Kernels have absolute sum at most `B`. -/
def RespBound (a κ B H G : ℝ) : Prop := ∀ k k' h h' : ℕ → ℝ, IsLoop a κ k h → IsLoop a κ k' h' →
  (∀ n, ∑ m ∈ Finset.range n, |k m| ≤ B) → (∀ n, ∑ m ∈ Finset.range n, |k' m| ≤ B) → ∀ T : ℕ,
  (∑ t ∈ Finset.range T, |h' t|) ≤ H ∧
    ∀ E, (∀ n, ∑ m ∈ Finset.range n, |k m-k' m| ≤ E) → (∑ t ∈ Finset.range T, |h t-h' t|) ≤ G*E

/-- The constants of a feedback budget at most `s < 1`. -/
theorem respBound_stable (a κ B s : ℝ) (hs : |a|+|κ| * B ≤ s) (hs1 : s < 1) :
    ∃ H ≥ 0, ∃ G ≥ 0, RespBound a κ B H G := by
  have h1 : 0 < 1-s := by linarith
  refine ⟨|κ|/(1-s), by positivity, |κ| * (|κ|/(1-s))/(1-s), by positivity, fun k k' h h' hl hl' hk hk' T => ?_⟩
  have hH := p1_response_l1 a κ B s k' h' hl'.1 hl'.2 hk' hs hs1
  refine ⟨hH T, fun E hE => ?_⟩
  refine (p1_response_diff_l1 a κ B s E _ k k' h h' hl.1 hl'.1 hl.2 hl'.2 hk hs hs1 hE hH T).trans (le_of_eq ?_)
  ring

theorem geom_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (n : ℕ) : (∑ m ∈ Finset.range n, ρ^m) ≤ 1/(1-ρ) := by
  rw [one_div, ← tsum_geometric_of_lt_one hρ0 hρ]
  exact (summable_geometric_of_lt_one hρ0 hρ).sum_le_tsum _ fun _ _ => pow_nonneg hρ0 _

theorem geo_l1 (v r ρ : ℝ) (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : ρ < 1) (n : ℕ) :
    (∑ m ∈ Finset.range n, |v*r^m|) ≤ |v|/(1-ρ) := by
  have h1 : 0 < 1-ρ := by linarith
  calc (∑ m ∈ Finset.range n, |v*r^m|) ≤ ∑ m ∈ Finset.range n, |v| * ρ^m := Finset.sum_le_sum fun m _ => by
        rw [abs_mul, abs_pow, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrρ m) (abs_nonneg _)
    _ = |v| * ∑ m ∈ Finset.range n, ρ^m := by rw [Finset.mul_sum]
    _ ≤ |v| * (1/(1-ρ)) := mul_le_mul_of_nonneg_left (geom_le ρ (hr.trans hrρ) hρ n) (abs_nonneg _)
    _ = _ := by ring

/-- Two geometric sequences: `∑ |v r^m - v' r'^m| ≤ |v - v'|/(1-ρ) + |v'| |r - r'|/(1-ρ)²`. -/
theorem geo_gap (v v' r r' ρ : ℝ) (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hr' : 0 ≤ r') (hrρ' : r' ≤ ρ) (hρ : ρ < 1) (n : ℕ) :
    (∑ m ∈ Finset.range n, |v*r^m-v'*r'^m|) ≤ |v-v'|/(1-ρ)+|v'| * |r-r'|/(1-ρ)^2 := by
  have h1 : 0 < 1-ρ := by linarith
  have hρ0 : 0 ≤ ρ := hr.trans hrρ
  have key : (∑ m ∈ Finset.range n, |r^m-r'^m|) ≤ |r-r'|/(1-ρ)^2 := by
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, abs_zero, add_zero]
      have hstep (m : ℕ) : |r^(m+1)-r'^(m+1)| ≤ ρ*|r^m-r'^m|+|r-r'| * ρ^m := by
        rw [show r^(m+1)-r'^(m+1) = r*(r^m-r'^m)+(r-r')*r'^m by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (pow_nonneg hr' m)]
        gcongr
      calc (∑ m ∈ Finset.range n, |r^(m+1)-r'^(m+1)|)
          ≤ ∑ m ∈ Finset.range n, (ρ*|r^m-r'^m|+|r-r'| * ρ^m) := Finset.sum_le_sum fun m _ => hstep m
        _ = ρ*(∑ m ∈ Finset.range n, |r^m-r'^m|)+|r-r'| * ∑ m ∈ Finset.range n, ρ^m := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ ρ*(|r-r'|/(1-ρ)^2)+|r-r'| * (1/(1-ρ)) := by
            gcongr
            exact geom_le ρ hρ0 hρ n
        _ = |r-r'|/(1-ρ)^2 := by field_simp; ring
  calc (∑ m ∈ Finset.range n, |v*r^m-v'*r'^m|)
      ≤ ∑ m ∈ Finset.range n, (|(v-v')*r^m|+|v'| * |r^m-r'^m|) := Finset.sum_le_sum fun m _ => by
        rw [show v*r^m-v'*r'^m = (v-v')*r^m+v'*(r^m-r'^m) by ring, ← abs_mul v']
        exact abs_add_le _ _
    _ = (∑ m ∈ Finset.range n, |(v-v')*r^m|)+|v'| * ∑ m ∈ Finset.range n, |r^m-r'^m| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ |v-v'|/(1-ρ)+|v'| * (|r-r'|/(1-ρ)^2) := add_le_add (geo_l1 _ _ _ hr hrρ hρ n)
        (mul_le_mul_of_nonneg_left key (abs_nonneg _))
    _ = _ := by ring

theorem kern_l1 {ι : Type*} [Fintype ι] (w r : ι → ℝ) (ρ B : ℝ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hrρ : ∀ i, r i ≤ ρ)
    (hρ : ρ < 1) (hB : (∑ i, w i)/(1-ρ) ≤ B) (n : ℕ) : (∑ m ∈ Finset.range n, |kern w r m|) ≤ B := by
  refine le_trans ?_ hB
  calc (∑ m ∈ Finset.range n, |kern w r m|) ≤ ∑ m ∈ Finset.range n, ∑ i, |w i*r i^m| :=
        Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ m ∈ Finset.range n, |w i*r i^m| := Finset.sum_comm
    _ ≤ ∑ i, w i/(1-ρ) := Finset.sum_le_sum fun i _ => by
        have := geo_l1 (w i) (r i) ρ (hr i) (hrρ i) hρ n
        rwa [abs_of_nonneg (hw i)] at this
    _ = _ := by rw [Finset.sum_div]

/-- The kernel of a population is bounded in absolute sum by its feedback intensity `∑ w_i/(1 - r_i)`. -/
theorem kern_l1_budget {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1)
    (n : ℕ) : (∑ m ∈ Finset.range n, |kern w r m|) ≤ ∑ i, w i/(1-r i) := by
  calc (∑ m ∈ Finset.range n, |kern w r m|) ≤ ∑ m ∈ Finset.range n, ∑ i, |w i*r i^m| :=
        Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ m ∈ Finset.range n, |w i*r i^m| := Finset.sum_comm
    _ ≤ ∑ i, w i/(1-r i) := Finset.sum_le_sum fun i _ => by
        have := geo_l1 (w i) (r i) (r i) (hr i) le_rfl (hr1 i) n
        rwa [abs_of_nonneg (hw i)] at this

/-- Flows of one class in two economies: absolute sums over the first `T` dates. -/
theorem flow_gap (v r v' r' : ℝ) (υ υ' : ℕ → ℝ) (T : ℕ) (V F X H : ℝ) (hV : (∑ m ∈ Finset.range T, |v*r^m|) ≤ V)
    (hF : (∑ m ∈ Finset.range T, |v*r^m-v'*r'^m|) ≤ F) (hX : (∑ t ∈ Finset.range T, |υ t-υ' t|) ≤ X)
    (hH : (∑ t ∈ Finset.range T, |υ' t|) ≤ H) :
    (∑ t ∈ Finset.range T, |taggedFlowImpulse v r υ t-taggedFlowImpulse v' r' υ' t|) ≤ V*X+F*H := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hV
  have hF0 : 0 ≤ F := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hF
  have hflow (v r : ℝ) (υ : ℕ → ℝ) (t : ℕ) : taggedFlowImpulse v r υ t = ∑ j ∈ Finset.range (t+1), v*r^j*υ (t-j) := by
    unfold taggedFlowImpulse
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [show t+1-1-j = t-j by omega, show t-(t-j) = j by omega]; ring
  have hstep (t : ℕ) : |taggedFlowImpulse v r υ t-taggedFlowImpulse v' r' υ' t| ≤
      (∑ j ∈ Finset.range (t+1), |v*r^j| * |υ (t-j)-υ' (t-j)|)+
        ∑ j ∈ Finset.range (t+1), |v*r^j-v'*r'^j| * |υ' (t-j)| := by
    rw [hflow, hflow, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [show v*r^j*υ (t-j)-v'*r'^j*υ' (t-j) = v*r^j*(υ (t-j)-υ' (t-j))+(v*r^j-v'*r'^j)*υ' (t-j) by ring,
      ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  refine (Finset.sum_le_sum fun t _ => hstep t).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ((p1_conv_l1_le (fun j => v*r^j) (fun t => υ t-υ' t) T).trans ?_)
    ((p1_conv_l1_le (fun j => v*r^j-v'*r'^j) υ' T).trans ?_)
  · exact mul_le_mul hV hX (Finset.sum_nonneg fun _ _ => abs_nonneg _) hV0
  · exact mul_le_mul hF hH (Finset.sum_nonneg fun _ _ => abs_nonneg _) hF0

/-- **The information of one experiment about two economies.** -/
theorem information_le {ι ι' J : Type*} [Fintype ι] [Fintype ι'] [Fintype J] {a κ B H G : ℝ} (T T' : ℕ)
    (hR : RespBound a κ B H G) (w r : ι → ℝ) (w' r' : ι' → ℝ)
    (hk : ∀ n, ∑ m ∈ Finset.range n, |kern w r m| ≤ B) (hk' : ∀ n, ∑ m ∈ Finset.range n, |kern w' r' m| ≤ B) (E : ℝ)
    (hE : ∀ n, ∑ m ∈ Finset.range n, |kern w r m-kern w' r' m| ≤ E) (v ρ v' ρ' : J → ℝ) (V F : ℝ)
    (hV : ∀ j, (∑ m ∈ Finset.range T', |v j*ρ j^m|) ≤ V)
    (hF : ∀ j, (∑ m ∈ Finset.range T', |v j*ρ j^m-v' j*ρ' j^m|) ≤ F) (σ2 σf2 : ℝ≥0) :
    (∑ t ∈ Finset.range T, |priceResp a κ w r t-priceResp a κ w' r' t|)^2/σ2+
      ∑ j, (∑ t ∈ Finset.range T', |taggedFlowImpulse (v j) (ρ j) (priceResp a κ w r) t-
        taggedFlowImpulse (v' j) (ρ' j) (priceResp a κ w' r') t|)^2/σf2 ≤
    (G*E)^2/σ2+Fintype.card J*((V*(G*E)+F*H)^2/σf2) := by
  have hR := hR _ _ _ _ (priceResp_loop a κ w r) (priceResp_loop a κ w' r') hk hk'
  have hnn (T : ℕ) (z : ℕ → ℝ) : 0 ≤ ∑ t ∈ Finset.range T, |z t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hnn _ _) ((hR T).2 E hE) 2) (NNReal.coe_nonneg _)) ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hnn _ _) (flow_gap _ _ _ _ _ _ T' V F (G*E) H (hV j) (hF j) ((hR T').2 E hE) (hR T').1) 2)
    (NNReal.coe_nonneg _)

end Bounds

end Paper1Revision95B
