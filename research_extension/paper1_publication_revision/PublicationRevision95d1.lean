import PublicationRevision52b
import PublicationRevision57

/-!
# Paper 1, Revision 95D, part 1: S1.1, S15.1, T1.1, T1.3, T1.4, T7.1 and the sniping paragraph

* `supp_S1_1_i`, `supp_S1_1_i_gain`, `supp_S1_1_ii`: the two motivating examples. The steady-state filter is the best
  linear predictor of the trend from the past signals, in any real inner product space of random variables.
* `supp_S15_1`, `supp_S15_1_separates`, `supp_S15_1_normalized`, `supp_S15_1_reinstated`: the class ban.
* `appendix_T1_1_i`, `_ii`, `_iii`, `appendix_T1_3_i`, `appendix_T1_3_ii`, `appendix_T1_4_*`.
* `appendix_T7_1_fill`, `appendix_T7_1_i`, `appendix_T7_1_ii`: one fixed batch.
* `sniping_*`: the probabilities in the paragraph "Sniping under the two clocks".
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Paper1Revision95D

/-! ### Lemma S1.1 -/

section Kalman

/-- The printed gain of the steady-state filter, with `Q = σ_ζ²` and `R = σ_ν²`. -/
noncomputable def gain (Q R : ℝ) : ℝ := (-Q+Real.sqrt (Q^2+4*Q*R))/(2*R)

/-- The steady-state prediction variance. -/
noncomputable def steadyVar (Q R : ℝ) : ℝ := (Q+Real.sqrt (Q^2+4*Q*R))/2

/-- The printed gain lies in `(0, 1)`; it is `P/(P + R)` at the steady-state prediction variance `P`, which is the only
positive solution of the variance recursion `P = P - P²/(P + R) + Q`. -/
theorem supp_S1_1_i_gain (Q R : ℝ) (hQ : 0 < Q) (hR : 0 < R) :
    gain Q R ∈ Ioo (0:ℝ) 1 ∧ 0 < steadyVar Q R ∧ gain Q R = steadyVar Q R/(steadyVar Q R+R) ∧
      ∀ p, 0 < p → (p = p-p^2/(p+R)+Q ↔ p = steadyVar Q R) := by
  have hs : Real.sqrt (Q^2+4*Q*R)^2 = Q^2+4*Q*R := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (Q^2+4*Q*R)
  have h1 : Q < Real.sqrt (Q^2+4*Q*R) := by
    by_contra h; push Not at h
    have : Real.sqrt (Q^2+4*Q*R)^2 ≤ Q^2 := pow_le_pow_left₀ hs0 h 2
    have : 0 < Q*R := mul_pos hQ hR
    linarith
  have h2 : Real.sqrt (Q^2+4*Q*R) < Q+2*R := by
    by_contra h; push Not at h
    have : (Q+2*R)^2 ≤ Real.sqrt (Q^2+4*Q*R)^2 := pow_le_pow_left₀ (by positivity) h 2
    have : 0 < R^2 := by positivity
    nlinarith
  unfold gain steadyVar
  set d := Real.sqrt (Q^2+4*Q*R)
  refine ⟨⟨by apply div_pos <;> linarith, by rw [div_lt_one (by positivity)]; linarith⟩, by linarith, ?_, ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (1/2)*hs
  · intro p hp
    have hpR : p+R ≠ 0 := by positivity
    constructor
    · intro h
      have h3 : p^2 = Q*(p+R) := by field_simp at h; linarith
      have h4 : (p-(Q+d)/2)*(p-(Q-d)/2) = 0 := by linear_combination h3-(1/4)*hs
      rcases mul_eq_zero.mp h4 with h5 | h5 <;> linarith
    · rintro rfl
      have h3 : ((Q+d)/2)^2 = Q*((Q+d)/2+R) := by linear_combination (1/4)*hs
      field_simp; linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- What the desk has seen before date `t`: its prior forecast and the signals `r_0, …, r_{t-1}`. -/
def seen (vh0 : H) (r : ℕ → H) (t : ℕ) : Submodule ℝ H := Submodule.span ℝ (insert vh0 (r '' {s | s < t}))

/-- **Lemma S1.1(i).** The trend `v_{t+1} = v_t + ζ_{t+1}` is observed through `r_t = v_t + ν_t`, the shocks are
orthogonal to each other and to the state at date zero, and the desk starts in the steady state: its prior error is
orthogonal to its prior forecast and has the steady-state variance. Then the forecasts that follow
`v̂_{t+1} = (1 - η) v̂_t + η r_t` at the printed gain are the orthogonal projections of `v_{t+1}` on everything the
desk has seen, at every date, with the same error variance. The space is any space of square-integrable variables with
`⟪X, Y⟫ = E[XY]`; for Gaussian variables the projection is the conditional mean. -/
theorem supp_S1_1_i (Q R : ℝ) (hQ : 0 < Q) (hR : 0 < R) (v ζ ν r vh : ℕ → H)
    (hv : ∀ t, v (t+1) = v t+ζ (t+1)) (hr : ∀ t, r t = v t+ν t)
    (hζ : ∀ t, ‖ζ (t+1)‖^2 = Q) (hν : ∀ t, ‖ν t‖^2 = R)
    (hζζ : ∀ s t, s ≠ t → inner ℝ (ζ (s+1)) (ζ (t+1)) = 0) (hνν : ∀ s t, s ≠ t → inner ℝ (ν s) (ν t) = 0)
    (hζν : ∀ s t, inner ℝ (ζ (s+1)) (ν t) = 0)
    (hζ0 : ∀ t, inner ℝ (ζ (t+1)) (v 0) = 0) (hν0 : ∀ t, inner ℝ (ν t) (v 0) = 0)
    (hζh : ∀ t, inner ℝ (ζ (t+1)) (vh 0) = 0) (hνh : ∀ t, inner ℝ (ν t) (vh 0) = 0)
    (h0 : inner ℝ (v 0-vh 0) (vh 0) = 0) (hP : ‖v 0-vh 0‖^2 = steadyVar Q R)
    (hstep : ∀ t, vh (t+1) = (1-gain Q R) • vh t+gain Q R • r t) (t : ℕ) :
    vh t ∈ seen (vh 0) r t ∧ (∀ z ∈ seen (vh 0) r t, inner ℝ (v t-vh t) z = 0) ∧
      ‖v t-vh t‖^2 = steadyVar Q R ∧
      ∀ z ∈ seen (vh 0) r t, ‖v t-vh t‖ ≤ ‖v t-z‖ ∧ (‖v t-z‖ = ‖v t-vh t‖ → z = vh t) := by
  obtain ⟨-, hPpos, hg, hric⟩ := supp_S1_1_i_gain Q R hQ hR
  have hric' := (hric _ hPpos).mpr rfl
  set P := steadyVar Q R
  set η := gain Q R
  have hPR : P+R ≠ 0 := by positivity
  -- the shocks of the future are orthogonal to the past
  have hvζ (k s : ℕ) (hks : s ≤ k) : inner ℝ (ζ (k+1)) (v s) = 0 := by
    induction s with
    | zero => exact hζ0 k
    | succ s ih => rw [hv, inner_add_right, ih (by omega), hζζ k s (by omega), add_zero]
  have hνv (k s : ℕ) : inner ℝ (ν k) (v s) = 0 := by
    induction s with
    | zero => exact hν0 k
    | succ s ih => rw [hv, inner_add_right, ih, real_inner_comm, hζν, add_zero]
  have hζr (k s : ℕ) (hks : s ≤ k) : inner ℝ (ζ (k+1)) (r s) = 0 := by
    rw [hr, inner_add_right, hvζ k s hks, hζν, add_zero]
  have hνr (k s : ℕ) (hks : s < k) : inner ℝ (ν k) (r s) = 0 := by
    rw [hr, inner_add_right, hνv, hνν k s (by omega), add_zero]
  have hext (x : H) (t : ℕ) (hx0 : inner ℝ x (vh 0) = 0) (hx : ∀ s < t, inner ℝ x (r s) = 0) :
      ∀ z ∈ seen (vh 0) r t, inner ℝ x z = 0 := by
    intro z hz
    unfold seen at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨s, hs, rfl⟩
      · exact hx0
      · exact hx s hs
    | zero => exact inner_zero_right _
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
  have hmain (t : ℕ) : vh t ∈ seen (vh 0) r t ∧ (∀ z ∈ seen (vh 0) r t, inner ℝ (v t-vh t) z = 0) ∧
      ‖v t-vh t‖^2 = P := by
    induction t with
    | zero =>
      exact ⟨Submodule.subset_span (mem_insert _ _), hext _ 0 h0 (fun s hs => by omega), hP⟩
    | succ t ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have hmono : seen (vh 0) r t ≤ seen (vh 0) r (t+1) :=
        Submodule.span_mono (insert_subset_insert (image_mono fun s (hs : s < t) => Nat.lt_succ_of_lt hs))
      have hrt : r t ∈ seen (vh 0) r (t+1) :=
        Submodule.subset_span (mem_insert_of_mem _ ⟨t, Nat.lt_succ_self t, rfl⟩)
      have herr : v (t+1)-vh (t+1) = (1-η) • (v t-vh t)+ζ (t+1)-η • ν t := by
        rw [hv, hstep, hr]; module
      have hζe : inner ℝ (ζ (t+1)) (v t-vh t) = 0 := by
        rw [inner_sub_right, hvζ t t le_rfl, hext _ t (hζh t) (fun s hs => hζr t s hs.le) _ i1, sub_zero]
      have hνe : inner ℝ (ν t) (v t-vh t) = 0 := by
        rw [inner_sub_right, hνv, hext _ t (hνh t) (fun s hs => hνr t s hs) _ i1, sub_zero]
      have hee : inner ℝ (v t-vh t) (v t-vh t) = P := by rw [real_inner_self_eq_norm_sq, i3]
      refine ⟨?_, hext _ (t+1) ?_ ?_, ?_⟩
      · rw [hstep]
        exact add_mem (Submodule.smul_mem _ _ (hmono i1)) (Submodule.smul_mem _ _ hrt)
      · rw [herr, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hζh, hνh,
          i2 _ (Submodule.subset_span (mem_insert _ _))]
        simp
      · intro s hs
        rw [herr, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hζr t s (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
        · rw [hνr t s hs', i2 _ (Submodule.subset_span (mem_insert_of_mem _ ⟨s, hs', rfl⟩))]
          simp
        · have h1 : inner ℝ (v s-vh s) (r s) = P := by
            have : r s = (v s-vh s)+vh s+ν s := by rw [hr]; abel
            rw [this, inner_add_right, inner_add_right, hee, i2 _ i1, real_inner_comm, hνe]; ring
          have h2 : inner ℝ (ν s) (r s) = R := by
            rw [hr, inner_add_right, hνv, real_inner_self_eq_norm_sq, hν, zero_add]
          rw [h1, h2, hg]
          simp only [conj_trivial]
          field_simp; ring
      · have h3 : ‖v (t+1)-vh (t+1)‖^2 = (1-η)^2*P+Q+η^2*R := by
          rw [← real_inner_self_eq_norm_sq, herr]
          generalize v t-vh t = e at hζe hνe hee
          have a1 := real_inner_self_eq_norm_sq (ζ (t+1))
          have a2 := real_inner_self_eq_norm_sq (ν t)
          rw [hζ] at a1; rw [hν] at a2
          simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, conj_trivial, real_inner_comm (ζ (t+1)) e, real_inner_comm (ν t) e,
            real_inner_comm (ζ (t+1)) (ν t), hee, hζe, hνe, hζν, a1, a2]
          ring
        rw [h3, hg]
        have h4 : P^2 = Q*(P+R) := by field_simp at hric'; linarith
        field_simp
        linear_combination (P+R)*(-h4)
  obtain ⟨m1, m2, m3⟩ := hmain t
  refine ⟨m1, m2, m3, fun z hz => ?_⟩
  have hpyth : ‖v t-z‖^2 = ‖v t-vh t‖^2+‖vh t-z‖^2 := by
    have h1 : v t-z = (v t-vh t)+(vh t-z) := by abel
    rw [h1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_add_self, real_inner_comm (v t-vh t) (vh t-z), m2 _ (sub_mem m1 hz)]
    ring
  refine ⟨?_, fun h => ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have := sq_nonneg ‖vh t-z‖; linarith
  · rw [h] at hpyth
    have : ‖vh t-z‖ = 0 := by
      have h5 : ‖vh t-z‖^2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h5
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- **Lemma S1.1(ii).** One step of gradient descent with weight decay on `θ ↦ H (x - θ)²/2` is the exponential update
with `η = γ + α H` and `q = α H/η`; `η ∈ (0, 1)` when `γ + α H < 1`; a tabular value update has the same form with
`q = 1`. -/
theorem supp_S1_1_ii (γ α H : ℝ) (hγ : γ ∈ Ioo (0:ℝ) 1) (hα : 0 < α) (hH : 0 ≤ H) (x θ : ℝ) :
    ∃ g, HasDerivAt (fun ϑ => 1/2*H*(x-ϑ)^2) g θ ∧
      θ-α*g-γ*θ = (1-(γ+α*H))*θ+(γ+α*H)*(α*H/(γ+α*H))*x ∧
      (γ+α*H < 1 → γ+α*H ∈ Ioo (0:ℝ) 1) ∧ ∀ η : ℝ, θ+η*(x-θ) = (1-η)*θ+η*1*x := by
  have hη : 0 < γ+α*H := by have := hγ.1; positivity
  refine ⟨1/2*H*(2*(x-θ)*(-1)), ?_, ?_, fun h => ⟨hη, h⟩, fun η => by ring⟩
  · have h1 : HasDerivAt (fun ϑ : ℝ => x-ϑ) (-1) θ := by simpa using (hasDerivAt_id θ).const_sub x
    have := (h1.pow 2).const_mul (1/2*H)
    simpa using this
  · rw [mul_div_cancel₀ _ hη.ne']; ring

/-- The last clause of Lemma S1.1: a policy with two actions that trades the sign of its learned value is not a linear
function of its state, so it is not of the exponential-memory form. -/
theorem supp_S1_1_ii_need_not : ¬∃ c d : ℝ, ∀ θ : ℝ, (if 0 ≤ θ then (1:ℝ) else -1) = c*θ+d := by
  rintro ⟨c, d, h⟩
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  norm_num at h0 h1 h2
  linarith

end Kalman

/-! ### Proposition S15.1 -/

section Ban

/-- The short-lag feedback sum of a class with taps `k` at one security. -/
noncomputable def shortSum (L : ℕ) (k : ℕ → ℝ) : ℝ := ∑ m ∈ Finset.range L, k m

/-- Impact-weighted feedback `A = κ K`, where `K` sums the short-lag sums of the classes present. -/
noncomputable def impactFeedback {C : Type*} (present : Finset C) (L : ℕ) (k : C → ℕ → ℝ) (κ : ℝ) : ℝ :=
  κ*∑ c ∈ present, shortSum L (k c)

/-- **Proposition S15.1, the change.** At one security class `S` is banned and impact moves from `κ₀` to
`κ₀ - d K_S`. The change of `A = κ K` is the printed one, and the response of impact enters only through the last
term: the change at fixed impact is `-κ₀ K_S`. -/
theorem supp_S15_1 {C : Type*} [DecidableEq C] (classes : Finset C) (S : C) (hS : S ∈ classes) (L : ℕ)
    (k : C → ℕ → ℝ) (κ0 d : ℝ) :
    let KS := shortSum L (k S)
    let Krem := ∑ c ∈ classes.erase S, shortSum L (k c)
    let Δ := impactFeedback (classes.erase S) L k (κ0-d*KS)-impactFeedback classes L k κ0
    Δ = -(κ0+d*Krem)*KS ∧ Δ = -κ0*KS-d*Krem*KS ∧
      Δ-(impactFeedback (classes.erase S) L k κ0-impactFeedback classes L k κ0) = -d*Krem*KS := by
  dsimp only
  unfold impactFeedback
  rw [← Finset.add_sum_erase classes _ hS]
  refine ⟨by ring, by ring, by ring⟩

/-- **Proposition S15.1, common coefficients.** With common `κ₀`, `d`, `K_rem` and `κ₀ + d K_rem > 0`, the change is
strictly decreasing in the pre-ban sum of the banned class, so it separates any two securities with different sums,
whatever the turnover shares of the class. -/
theorem supp_S15_1_separates {ι : Type*} (KS share : ι → ℝ) (κ0 d Krem : ℝ) (hpos : 0 < κ0+d*Krem) (i j : ι)
    (_hshare : share i = share j) :
    (KS i < KS j ↔ -(κ0+d*Krem)*KS j < -(κ0+d*Krem)*KS i) ∧
      (KS i ≠ KS j → -(κ0+d*Krem)*KS i ≠ -(κ0+d*Krem)*KS j) := by
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, fun h h' => h ?_⟩
  exact mul_left_cancel₀ (by linarith : -(κ0+d*Krem) ≠ 0) h'

/-- **Proposition S15.1, security-specific coefficients.** The normalized change is `-K_S` whenever the normalizing
factor is not zero, so it separates securities with different sums. -/
theorem supp_S15_1_normalized {ι : Type*} (KS κ0 d Krem : ι → ℝ) (hne : ∀ i, κ0 i+d i*Krem i ≠ 0) :
    (∀ i, (-(κ0 i+d i*Krem i)*KS i)/(κ0 i+d i*Krem i) = -KS i) ∧
      ∀ i j, KS i ≠ KS j → (-(κ0 i+d i*Krem i)*KS i)/(κ0 i+d i*Krem i) ≠
        (-(κ0 j+d j*Krem j)*KS j)/(κ0 j+d j*Krem j) := by
  have h (i : ι) : (-(κ0 i+d i*Krem i)*KS i)/(κ0 i+d i*Krem i) = -KS i := by
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (hne i)]
  exact ⟨h, fun i j hij h' => hij (by rw [h, h] at h'; linarith)⟩

/-- **Proposition S15.1, reinstatement.** Readmitting the class and restoring impact reverses the sign of the change. -/
theorem supp_S15_1_reinstated {C : Type*} [DecidableEq C] (classes : Finset C) (S : C) (hS : S ∈ classes) (L : ℕ)
    (k : C → ℕ → ℝ) (κ0 d : ℝ) :
    impactFeedback classes L k κ0-impactFeedback (classes.erase S) L k (κ0-d*shortSum L (k S)) =
      (κ0+d*∑ c ∈ classes.erase S, shortSum L (k c))*shortSum L (k S) := by
  unfold impactFeedback
  rw [← Finset.add_sum_erase classes _ hS]
  ring

/-- Two securities at which the banned class has the same share of turnover and different short-lag sums. Both pricing
errors are white noise of variance `γ₀`, so a signal of memory rate `r` has variance `V(r) = γ₀ (1-r)/(1+r)`, and the
other classes are the same at both. At the first security the banned class has memory zero and activity `1`, at the
second memory `1/2` and activity `√3`: its flow has the same variance, so for Gaussian prices the same law, the same
turnover and the same share. With one lag its sums are `1` and `√3/2`. -/
theorem supp_S15_1_equal_share_example (γ0 : ℝ) :
    let V := fun r : ℝ => γ0*(1-r)/(1+r)
    1^2*V 0 = Real.sqrt 3^2*V (1/2) ∧ shortSum 1 (fun m => 1*(1-0)*(0:ℝ)^m) = 1 ∧
      shortSum 1 (fun m => Real.sqrt 3*(1-1/2)*(1/2:ℝ)^m) = Real.sqrt 3/2 ∧ (1:ℝ) ≠ Real.sqrt 3/2 := by
  have h3 : Real.sqrt 3^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · dsimp only; rw [h3]; ring
  · unfold shortSum; norm_num
  · unfold shortSum; norm_num; ring
  · have h1 : Real.sqrt 3 = 2 := by linarith
    rw [h1] at h3; norm_num at h3

end Ban

/-! ### Proposition T1.1 and Corollary T1.3 -/

section Intervention

/-- **Proposition T1.1(i).** The safe set is a function of the observation law. -/
theorem appendix_T1_1_i {Pop FlowMap Law Action : Type*} (flow : Pop → FlowMap) (obs : FlowMap → Law)
    (ℓ : Action → FlowMap → ℝ) (loss : Action → Pop → ℝ) (c : ℝ)
    (hobs : InjOn obs (range flow)) (hloss : ∀ a p, loss a p = ℓ a (flow p)) :
    ∃ G : Law → Set Action, ∀ p, Paper1Revision57.safeSet loss c p = G (obs (flow p)) :=
  Paper1Revision57.interv_i_identified flow obs ℓ loss c hobs hloss

/-- **Proposition T1.1(ii).** With a common flow map every randomized rule acts with the same probability, also when the
action is safe in one population and unsafe in the other. -/
theorem appendix_T1_1_ii {Ω : Type*} [MeasurableSpace Ω] {Pop Flow : Type*} (F : Pop → Flow)
    (law : Flow → Measure Ω) (act : Ω → ℝ) (A B : Pop) (h : F A = F B) :
    ∫ x, act x ∂(law (F A)) = ∫ x, act x ∂(law (F B)) :=
  (Paper1Revision52.interv_rule_same F law act A B h).1

/-- **Proposition T1.1(iii).** -/
theorem appendix_T1_1_iii {Ω : Type*} [MeasurableSpace Ω] (Psafe Punsafe : Measure Ω) [IsProbabilityMeasure Psafe]
    [IsProbabilityMeasure Punsafe] {δ p : ℝ} (hδ : Paper1Revision52.tvDist Psafe Punsafe ≤ δ) (act : Ω → ℝ)
    (hm : Measurable act) (h0 : ∀ x, 0 ≤ act x) (h1 : ∀ x, act x ≤ 1) (hp : ∫ x, act x ∂Psafe = p) :
    p-δ ≤ ∫ x, act x ∂Punsafe := by
  rw [← hp]; exact Paper1Revision52.interv_rule_tv Psafe Punsafe hδ act hm h0 h1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The budget after the policy `θ` under the labeling `π`. -/
noncomputable def postBudget (a : ℝ) (u θ : ι → ℝ) (π : Equiv.Perm ι) : ℝ := a+∑ c, θ c*u (π c)

/-- Halting the single label `c`. -/
def haltLabel (c : ι) : ι → ℝ := fun d => if d = c then 0 else 1

/-- **Corollary T1.3(i).** Halting one label leaves `S - u_{π(c)}`; the largest value over labelings is
`S - min_d u_d`, attained exactly at the labelings with `u_{π(c)}` minimal, which exist; so the guaranteed reduction is
`min_d u_d`, and the worst budget exceeds `S` if and only if `min_d u_d < 0`. -/
theorem appendix_T1_3_i [Nonempty ι] (a : ℝ) (u : ι → ℝ) (c : ι) :
    let S := a+∑ d, u d
    let m := Finset.univ.inf' Finset.univ_nonempty u
    (∀ π, postBudget a u (haltLabel c) π = S-u (π c)) ∧
      IsGreatest (range fun π : Equiv.Perm ι => postBudget a u (haltLabel c) π) (S-m) ∧
      (∀ π, postBudget a u (haltLabel c) π = S-m ↔ u (π c) = m) ∧ (S < S-m ↔ m < 0) := by
  intro S m
  have h1 (π : Equiv.Perm ι) : postBudget a u (haltLabel c) π = S-u (π c) := by
    have h2 : ∑ d, u d = ∑ d, u (π d) := (Equiv.sum_comp π u).symm
    have h3 : ∑ d, haltLabel c d*u (π d) = ∑ d, u (π d)-u (π c) := by
      rw [← Finset.sum_erase_add _ (fun d => haltLabel c d*u (π d)) (Finset.mem_univ c),
        ← Finset.sum_erase_add _ (fun d => u (π d)) (Finset.mem_univ c)]
      have : ∀ d ∈ Finset.univ.erase c, haltLabel c d*u (π d) = u (π d) := fun d hd => by
        simp [haltLabel, Finset.ne_of_mem_erase hd]
      rw [Finset.sum_congr rfl this]; simp [haltLabel]
    unfold postBudget; rw [h3]; simp only [S]; rw [h2]; ring
  have hle (d : ι) : m ≤ u d := Finset.inf'_le _ (Finset.mem_univ d)
  refine ⟨h1, ⟨?_, ?_⟩, fun π => ?_, by constructor <;> intro h <;> linarith⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    exact ⟨Equiv.swap c d, by dsimp only; rw [h1, Equiv.swap_apply_left, ← hd]⟩
  · rintro _ ⟨π, rfl⟩
    dsimp only; rw [h1]; linarith [hle (π c)]
  · rw [h1]; constructor <;> intro h <;> linarith

omit [DecidableEq ι] in
/-- **Corollary T1.3(ii).** -/
theorem appendix_T1_3_ii (a S sbar : ℝ) (hS : a < S) (h1 : a ≤ sbar) (h2 : sbar ≤ S) :
    (sbar-a)/(S-a) ∈ Icc (0:ℝ) 1 ∧
      (∀ u : ι → ℝ, a+∑ d, u d = S → ∀ π, postBudget a u (fun _ => (sbar-a)/(S-a)) π = sbar) ∧
      ∀ u : ι → ℝ, a+∑ d, u d = S → ∀ (θ : ι → ℝ) (π : Equiv.Perm ι), postBudget a u θ π ≤ sbar →
        S-sbar ≤ ∑ c, (1-θ c)*u (π c) := by
  have hd : 0 < S-a := by linarith
  refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, fun u hu π => ?_, fun u hu θ π h => ?_⟩
  · unfold postBudget
    rw [← Finset.mul_sum, Equiv.sum_comp π u, show ∑ d, u d = S-a by linarith, div_mul_cancel₀ _ hd.ne']
    ring
  · have h3 : ∑ c, (1-θ c)*u (π c) = ∑ d, u d-∑ c, θ c*u (π c) := by
      rw [← Equiv.sum_comp π u, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    unfold postBudget at h
    rw [h3]; linarith

end Intervention

end Paper1Revision95D
