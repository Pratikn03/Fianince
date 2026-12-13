import PublicationRevision53b
import PublicationRevision53c
import PublicationRevision56a
import PublicationRevision95a10

/-!
# Paper 1, Revision 95a16: Supplement Lemmas S7.1, S7.2 and Theorem S13.1

* `supp_S7_1`: the positive price-response geometry, for `η_i ∈ (0, 1)` as in the model. `supp_S7_1_symmetric`: the
  aside "`J` is non-normal" is not true for every positive stable economy; if `κ q_i = a η_i` the transition matrix is
  symmetric.
* `StartedLoop`, `startedLoop_law`: the closed loop from an observed initial state, driven by i.i.d. news of any law,
  and the law of its first `T` prices. `supp_S7_2`: the divergence bound and the sample size of Lemma S7.2 for records
  of such processes.
* `supp_S13_1_i`, `supp_S13_1_ii`: smooth families of causal rules, nonlinear ones included, under any predictable probe
  policy.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision40 Paper1Revision41 Paper1Revision53a Paper1Revision53b Paper1Revision53c Paper1Revision56 CurrentMM

section Geometry

variable {K : ℕ}

/-- **Supplement Lemma S7.1.** Positive stable economy: `a ≥ 0`, `κ > 0`, `q_i ≥ 0`, `η_i ∈ (0, 1)`, budget below one.
-/
theorem supp_S7_1 (a κ : ℝ) (q η : Fin K → ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 < η i)
    (hη1 : ∀ i, η i < 1) (hS : a+κ*∑ i, q i < 1) :
    let υ := actualCohortImpulse a κ q η
    (∃ ω lam : Fin (K+2) → ℝ, (∀ l, 0 ≤ ω l) ∧ ∑ l, ω l = κ ∧ (∀ l, 0 ≤ lam l ∧ lam l < 1) ∧ ∀ j, υ j = ∑ l,
        ω l*lam l^j) ∧
    CompletelyMonotoneSeq υ ∧ Antitone υ ∧ υ 0 = κ ∧ (∀ j, υ j ≤ κ) ∧
    (⨆ t : ℕ, ‖priceRow a κ q η t‖) = 1 := lem_cm_positive_price_response a κ q η ha hκ hq hη0 hη1 hS

/-- For `κ q_i = a η_i` the transition matrix is symmetric, hence normal: "non-normal" is the generic case, not every
case. -/
theorem supp_S7_1_symmetric (a κ : ℝ) (q η : Fin K → ℝ) (h : ∀ i, κ*q i = a*η i) :
    (cohortMatrix a κ q η).transpose = cohortMatrix a κ q η ∧
      cohortMatrix a κ q η*(cohortMatrix a κ q η).transpose = (cohortMatrix a κ q η).transpose*cohortMatrix a κ q η :=
          by
  have h1 : (cohortMatrix a κ q η).transpose = cohortMatrix a κ q η := by
    unfold cohortMatrix
    rw [Matrix.transpose_add, Matrix.diagonal_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply]
    cases i <;> cases j <;> simp only [inVec, feedVec, Option.elim] <;> (try rw [h]) <;> (try rw [h]) <;> ring
  exact ⟨h1, by rw [h1]⟩

/-- An economy of this kind: one group, `a = 3/10`, `κ = 1/2`, `η = 1/2`, `q = 3/10`, budget `9/20`. -/
theorem supp_S7_1_symmetric_example : (0:ℝ) ≤ 3/10 ∧ (3/10:ℝ)+1/2*(3/10) < 1 ∧ (1/2:ℝ)*(3/10) = 3/10*(1/2) :=
    by norm_num

end Geometry

section Started

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The record of `x_1, …, x_t` in the nested form used for laws. -/
def histOf (x : ℕ → Ω → ℝ) : (t : ℕ) → Ω → Hist Unit ℝ t
  | 0, _ => ()
  | t+1, ω => (histOf x t ω, x (t+1) ω)

omit [MeasurableSpace Ω] in
theorem histOf_toVec (x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (s : Fin t) : toVec t (histOf x t ω) s = x (s+1) ω := by
  induction t with
  | zero => exact s.elim0
  | succ t ih =>
    unfold toVec histOf
    refine Fin.lastCases ?_ (fun s => ?_) s
    · rw [Fin.snoc_last]; simp
    · rw [Fin.snoc_castSucc, ih]; simp

/-- If `x_{t+1}` is an affine function of `x_1, …, x_t` plus news independent of the past, the record has the law
`linLaw`. -/
theorem law_of_recursion (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ε x : ℕ → Ω → ℝ)
    (hm : ∀ t, Measurable (ε t)) (hlaw : ∀ t, P.map (ε t) = ν) (hind : iIndepFun ε P) (b : (t : ℕ) → Fin t → ℝ)
        (c : ℕ → ℝ)
    (hrec : ∀ t ω, x (t+1) ω = linMean b c t (histOf x t ω)+ε (t+1) ω) (T : ℕ) : P.map (histOf x T) = linLaw ν b c T :=
        by
  have hG : ∀ t, ∃ G : ((Finset.Icc 1 t) → ℝ) → Hist Unit ℝ t, Measurable G ∧ ∀ ω, histOf x t ω = G fun i => ε i ω := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => (), measurable_const, fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨G, hG, hG'⟩ := ih
      let inc : (Finset.Icc 1 (t+1) → ℝ) → (Finset.Icc 1 t → ℝ) := fun z i =>
        z ⟨i, by have := Finset.mem_Icc.mp i.2; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩⟩
      have hinc : Measurable inc := by fun_prop
      have hlast : (t+1) ∈ Finset.Icc 1 (t+1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      refine ⟨fun z => (G (inc z), linMean b c t (G (inc z))+z ⟨t+1, hlast⟩), ?_, fun ω => ?_⟩
      · exact (hG.comp hinc).prodMk
          (((measurable_linMean b c t).comp (hG.comp hinc)).add (measurable_pi_apply _))
      · change (histOf x t ω, x (t+1) ω) = _
        rw [hrec, hG']
  have hmeas (t : ℕ) : Measurable (histOf x t) := by
    obtain ⟨G, hG1, hG2⟩ := hG t
    have : histOf x t = G ∘ fun ω i => ε i ω := funext hG2
    rw [this]; exact hG1.comp (by fun_prop)
  induction T with
  | zero =>
    have : histOf x 0 = fun _ => () := rfl
    rw [this, Measure.map_const, measure_univ, one_smul]; rfl
  | succ T ih =>
    have hi : IndepFun (histOf x T) (ε (T+1)) P := by
      obtain ⟨G, hG1, hG2⟩ := hG T
      have h1 := hind.indepFun_finset (Finset.Icc 1 T) {T+1} (by simp) hm
      have h2 := h1.comp hG1 (measurable_pi_apply (⟨T+1, by simp⟩ : ({T+1} : Finset ℕ)))
      have : histOf x T = G ∘ fun ω i => ε i ω := funext hG2
      rw [this]; exact h2
    have hj : P.map (fun ω => (histOf x T ω, ε (T+1) ω)) = (linLaw ν b c T).prod ν := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hmeas T).aemeasurable (hm _).aemeasurable).mp hi, ih, hlaw]
    rw [linLaw_succ]
    have e : histOf x (T+1) = (fun p : Hist Unit ℝ T × ℝ => (p.1, linMean b c T p.1+p.2)) ∘
        fun ω => (histOf x T ω, ε (T+1) ω) := by
      funext ω
      change (histOf x T ω, x (T+1) ω) = _
      rw [hrec]; rfl
    have hmm : Measurable fun p : Hist Unit ℝ T × ℝ => (p.1, linMean b c T p.1+p.2) :=
      measurable_fst.prodMk (((measurable_linMean b c T).comp measurable_fst).add measurable_snd)
    rw [e, ← Measure.map_map hmm ((hmeas T).prodMk (hm _)), hj]
    ext s hs
    rw [Measure.map_apply hmm hs, Measure.prod_apply (hmm hs), Measure.compProd_apply hs]
    refine lintegral_congr fun h => ?_
    rw [locKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl

/-- The closed loop with `K` groups from the observed initial state `(x_0, y_0)`, driven by the news `ε`. -/
structure StartedLoop {K : ℕ} (a κ : ℝ) (q η y₀ : Fin K → ℝ) (x₀ : ℝ) (ε x : ℕ → Ω → ℝ) : Prop where
  state : ∃ y : Fin K → ℕ → Ω → ℝ, (∀ ω, x 0 ω = x₀) ∧ (∀ i ω, y i 0 ω = y₀ i) ∧
    (∀ t ω, x (t+1) ω = a*x t ω+κ*∑ i, q i*y i t ω+ε (t+1) ω) ∧
    ∀ i t ω, y i (t+1) ω = (1-η i)*y i t ω+η i*x (t+1) ω

/-- The known contribution of the initial state to the predictor of `x_{t+1}`. -/
noncomputable def initialPart {K : ℕ} (a κ : ℝ) (q η y₀ : Fin K → ℝ) (x₀ : ℝ) (t : ℕ) : ℝ :=
  (if t = 0 then a*x₀ else 0)+κ*∑ i, q i*((1-η i)^t*y₀ i)

theorem startedLoop_law {K : ℕ} {a κ : ℝ} {q η y₀ : Fin K → ℝ} {x₀ : ℝ} {ε x : ℕ → Ω → ℝ}
    (h : StartedLoop a κ q η y₀ x₀ ε x) (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
        [IsProbabilityMeasure ν]
    (hm : ∀ t, Measurable (ε t)) (hlaw : ∀ t, P.map (ε t) = ν) (hind : iIndepFun ε P) (T : ℕ) :
    P.map (histOf x T) = linLaw ν (closedLoopB a κ (cohortKernel q η)) (initialPart a κ q η y₀ x₀) T := by
  obtain ⟨y, hx0, hy0, hx, hy⟩ := h.state
  have hysol (i : Fin K) (t : ℕ) (ω : Ω) :
      y i t ω = (1-η i)^t*y₀ i+∑ s : Fin t, η i*(1-η i)^(t-1-s)*x (s+1) ω := by
    induction t with
    | zero => simp [hy0]
    | succ t ih =>
      rw [hy, ih, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      have e : ∑ s : Fin t, (1-η i)*(η i*(1-η i)^(t-1-s)*x (s+1) ω) =
          ∑ s : Fin t, η i*(1-η i)^(t+1-1-(s.castSucc:ℕ))*x ((s.castSucc:ℕ)+1) ω := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have : t+1-1-(s.castSucc:ℕ) = (t-1-s)+1 := by simp only [Fin.val_castSucc]; have := s.2; omega
        rw [this, pow_succ, Fin.val_castSucc]; ring
      rw [e]; simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_succ]; ring
  refine law_of_recursion P ν ε x hm hlaw hind _ _ (fun t ω => ?_) T
  rw [hx]
  congr 1
  simp only [hysol, mul_add, Finset.sum_add_distrib]
  rcases t with _ | t
  · simp [linMean, linEval, initialPart, hx0]
  · rw [linMean_closedLoop]
    simp only [initialPart, Nat.succ_ne_zero, ↓reduceIte, zero_add, histOf_toVec, Fin.val_last]
    have e : ∑ i, q i*∑ s : Fin (t+1), η i*(1-η i)^(t+1-1-s)*x (s+1) ω =
        ∑ s : Fin (t+1), cohortKernel q η (t-s)*x (s+1) ω := by
      simp only [Finset.mul_sum, cohortKernel, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_cancel]; ring
    rw [e]; ring

/-- **Supplement Lemma S7.2.** News of law `ν = f dx` with mean zero, variance `σ²` and `KL(f(· - u) ‖ f) ≤ C_f u²`. Two
economies, with any numbers of groups and any primitives, start from observed initial states. `P_j` is the law of `x_1,
…, x_T` under economy `j` with news `ν`, `Q_j` with Gaussian news. Then `KL(P_1 ‖ P_0) ≤ 2σ² C_f KL(Q_1 ‖ Q_0)`; and if
`KL(Q_1 ‖ Q_0) ≤ T I_*` and a test requires divergence at least `d > 0`, it requires `T ≥ d/(2σ² C_f I_*)`. -/
theorem supp_S7_2 {K₀ K₁ : ℕ} (a₀ κ₀ a₁ κ₁ : ℝ) (q₀ η₀ y₀ : Fin K₀ → ℝ) (q₁ η₁ y₁ : Fin K₁ → ℝ) (z₀ z₁ : ℝ)
    (f : ℝ → ℝ≥0∞) (ν : Measure ℝ) [IsProbabilityMeasure ν] (_hf : ν = volume.withDensity f) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e^2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e^2 ∂ν = σ2) (Cf : ℝ) (hCf : 0 < Cf)
    (hloc : ∀ u, klDiv (ν.map fun e => u+e) ν ≤ ENNReal.ofReal (Cf*u^2))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (ε : ℕ → Ω → ℝ) (g : ℕ → Ω' → ℝ) (hεm : ∀ t, Measurable (ε t))
        (hεl : ∀ t, P.map (ε t) = ν)
    (hεi : iIndepFun ε P) (hgm : ∀ t, Measurable (g t)) (hgl : ∀ t, P'.map (g t) = gaussianReal 0 σ2)
        (hgi : iIndepFun g P')
    (x₀ x₁ : ℕ → Ω → ℝ) (u₀ u₁ : ℕ → Ω' → ℝ) (hx₀ : StartedLoop a₀ κ₀ q₀ η₀ y₀ z₀ ε x₀)
    (hx₁ : StartedLoop a₁ κ₁ q₁ η₁ y₁ z₁ ε x₁) (hu₀ : StartedLoop a₀ κ₀ q₀ η₀ y₀ z₀ g u₀)
    (hu₁ : StartedLoop a₁ κ₁ q₁ η₁ y₁ z₁ g u₁) (T : ℕ) :
    klDiv (P.map (histOf x₁ T)) (P.map (histOf x₀ T)) ≤
      ENNReal.ofReal (2*σ2*Cf)*klDiv (P'.map (histOf u₁ T)) (P'.map (histOf u₀ T)) ∧
    ∀ Is d : ℝ, 0 < Is → 0 < d → klDiv (P'.map (histOf u₁ T)) (P'.map (histOf u₀ T)) ≤ ENNReal.ofReal (T*Is) →
      ENNReal.ofReal d ≤ klDiv (P.map (histOf x₁ T)) (P.map (histOf x₀ T)) → d/(2*σ2*Cf*Is) ≤ T := by
  rw [startedLoop_law hx₁ P ν hεm hεl hεi, startedLoop_law hx₀ P ν hεm hεl hεi,
    startedLoop_law hu₁ P' (gaussianReal 0 σ2) hgm hgl hgi, startedLoop_law hu₀ P' (gaussianReal 0 σ2) hgm hgl hgi]
  have hmain := lemma_S7_2 ν σ2 hσ hint h1 h2 Cf hCf.le hloc (closedLoopB a₀ κ₀ (cohortKernel q₀ η₀))
    (closedLoopB a₁ κ₁ (cohortKernel q₁ η₁)) (initialPart a₀ κ₀ q₀ η₀ y₀ z₀) (initialPart a₁ κ₁ q₁ η₁ y₁ z₁) T
  refine ⟨hmain, fun Is d hIs hd hQ hP => ?_⟩
  have hσp : (0:ℝ) < σ2 := by positivity
  have h3 := hP.trans (hmain.trans (mul_le_mul_right hQ _))
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [div_le_iff₀ (by positivity)]; linarith

omit [MeasurableSpace Ω] in
/-- A started loop exists for every news sequence. -/
theorem startedLoop_exists {K : ℕ} (a κ : ℝ) (q η y₀ : Fin K → ℝ) (x₀ : ℝ) (ε : ℕ → Ω → ℝ) :
    ∃ x, StartedLoop a κ q η y₀ x₀ ε x := by
  let z : ℕ → Ω → ℝ × (Fin K → ℝ) := fun t ω => Nat.rec (x₀, y₀)
    (fun t p => (a*p.1+κ*∑ i, q i*p.2 i+ε (t+1) ω,
      fun i => (1-η i)*p.2 i+η i*(a*p.1+κ*∑ i, q i*p.2 i+ε (t+1) ω))) t
  exact ⟨fun t ω => (z t ω).1, ⟨fun i t ω => (z t ω).2 i, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl⟩⟩

end Started

section Smooth

variable {K : ℕ}

/-- Taylor's formula about the center, with the remainder of Lagrange. -/
theorem taylor_center (f : ℝ → ℝ) (θc Δ B : ℝ) (n : ℕ) (hΔ : 0 < Δ) (hf : ContDiffOn ℝ (n+1) f (Icc (θc-Δ) (θc+Δ)))
    (hB : ∀ θ ∈ Ioo (θc-Δ) (θc+Δ), |iteratedDeriv (n+1) f θ| ≤ B) (s : ℝ) (hs : |s| ≤ 1) :
    |f (θc+Δ*s)-∑ k ∈ Finset.range (n+1), iteratedDeriv k f θc/(k.factorial:ℝ)*(Δ*s)^k| ≤
      B*Δ^(n+1)/((n+1).factorial:ℝ) := by
  have hfact : (0:ℝ) < ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcI : θc ∈ Ioo (θc-Δ) (θc+Δ) := ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB θc hcI)
  rcases eq_or_ne s 0 with rfl | hs0
  · have e : ∑ k ∈ Finset.range (n+1), iteratedDeriv k f θc/(k.factorial:ℝ)*(Δ*0)^k = f θc := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by rw [mul_zero, zero_pow (Nat.succ_ne_zero k),
          mul_zero]]
      simp
    rw [e, mul_zero, add_zero, sub_self, abs_zero]; positivity
  set x := θc+Δ*s with hx
  have hxne : θc ≠ x := by
    intro h; have : Δ*s = 0 := by linarith
    exact hs0 ((mul_eq_zero.mp this).resolve_left hΔ.ne')
  have hxI : x ∈ Icc (θc-Δ) (θc+Δ) := by
    obtain ⟨h1, h2⟩ := abs_le.mp hs; constructor <;> nlinarith
  have hsub : uIcc θc x ⊆ Icc (θc-Δ) (θc+Δ) := (convex_Icc _ _).ordConnected.uIcc_subset (Ioo_subset_Icc_self hcI) hxI
  obtain ⟨ξ, hξ, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne (hf.mono hsub)
  have hat : ContDiffAt ℝ (n+1) f θc := hf.contDiffAt (Icc_mem_nhds hcI.1 hcI.2)
  have hpoly : taylorWithinEval f n (uIcc θc x) θc x =
      ∑ k ∈ Finset.range (n+1), iteratedDeriv k f θc/(k.factorial:ℝ)*(Δ*s)^k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxne)
      (hat.of_le (by exact_mod_cast (by rw [Finset.mem_range] at hk; omega : k ≤ n+1))) left_mem_uIcc,
      show x-θc = Δ*s by rw [hx]; ring, smul_eq_mul]; ring
  rw [hpoly] at hT
  rw [hT, abs_div, abs_of_pos hfact, abs_mul]
  refine div_le_div_of_nonneg_right ?_ hfact.le
  have hξI : ξ ∈ Ioo (θc-Δ) (θc+Δ) := by
    rw [uIoo, mem_Ioo] at hξ
    constructor
    · exact lt_of_le_of_lt (le_min hcI.1.le hxI.1) hξ.1
    · exact lt_of_lt_of_le hξ.2 (max_le hcI.2.le hxI.2)
  refine mul_le_mul (hB ξ hξI) ?_ (abs_nonneg _) hB0
  rw [abs_pow, show x-θc = Δ*s by rw [hx]; ring, abs_mul, abs_of_pos hΔ]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hΔ.le hs) _

/-- The flow of a population with weights `W ω_i` at types `θ_c + Δ s_i`. -/
noncomputable def population {H : Type*} (f : ℝ → H → ℝ) (W θc Δ : ℝ) (s ω : Fin K → ℝ) (h : H) : ℝ :=
  ∑ i, W*ω i*f (θc+Δ*s i) h

/-- **Supplement Theorem S13.1(i).** Any family of causal rules `f_θ(h)`, linear or not, with `2K - 1` continuous
derivatives in `θ` on `[θ_c - Δ, θ_c + Δ]` at every history and `|∂_θ^{2K-1} f_θ(h)| ≤ B(h)`. The images `ν`, `ν'` of
the Gauss and Gauss-Radau rules have `K` types in the window, positive weights with sum `W` and distance `W₁(ν, ν') =
d_K W Δ`, `d_K > 0`, and the flows satisfy the printed bound at every history. -/
theorem supp_S13_1_i (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    {H : Type*} (f : ℝ → H → ℝ) (B : H → ℝ) (θc Δ W : ℝ) (hΔ : 0 < Δ) (hW : 0 < W)
    (hf : ∀ h, ContDiffOn ℝ (2*K-1 : ℕ) (fun θ => f θ h) (Icc (θc-Δ) (θc+Δ)))
    (hB : ∀ h, ∀ θ ∈ Ioo (θc-Δ) (θc+Δ), |iteratedDeriv (2*K-1) (fun θ => f θ h) θ| ≤ B h) :
    (∀ i, θc+Δ*sG i ∈ Icc (θc-Δ) (θc+Δ)) ∧ (∀ i, θc+Δ*sR i ∈ Icc (θc-Δ) (θc+Δ)) ∧
    (∀ i, 0 < W*ωG i) ∧ (∀ i, 0 < W*ωR i) ∧ ∑ i, W*ωG i = W ∧ ∑ i, W*ωR i = W ∧
    0 < 2*cK sG ωG sR ωR ∧
    W1 (atomMeasure (fun i => W*ωG i) fun i => θc+Δ*sG i) (atomMeasure (fun i => W*ωR i) fun i => θc+Δ*sR i) =
      ENNReal.ofReal (2*cK sG ωG sR ωR*W*Δ) ∧
    ∀ h, |population f W θc Δ sG ωG h-population f W θc Δ sR ωR h| ≤
      2*W/((2*K-1).factorial:ℝ)*B h*Δ^(2*K-1) := by
  obtain ⟨-, g1, g2, g3⟩ := hG.facts hK
  obtain ⟨-, r1, -, r2, r3, -⟩ := hR.facts hK
  have hmem {s : Fin K → ℝ} (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : θc+Δ*s i ∈ Icc (θc-Δ) (θc+Δ) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hs i); constructor <;> nlinarith
  obtain ⟨hc1, hc2⟩ := cK_pos hK hG hR
  refine ⟨hmem g1, hmem r1, fun i => mul_pos hW (g2 i), fun i => mul_pos hW (r2 i),
      by rw [← Finset.mul_sum, g3, mul_one],
    by rw [← Finset.mul_sum, r3, mul_one], by positivity, ?_, fun h => ?_⟩
  · rw [W1_scale (hG.unit hK) (hR.unit hK) hW hΔ, hc2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · obtain ⟨n, hn⟩ : ∃ n, 2*K-1 = n+1 := ⟨2*K-2, by omega⟩
    have hmom := rules_match (by omega : 1 ≤ K) hG hR
    have ht {s ω : Fin K → ℝ} (hs : ∀ i, |s i| ≤ 1) (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1) :
        |population f W θc Δ s ω h-W*∑ k ∈ Finset.range (n+1),
          iteratedDeriv k (fun θ => f θ h) θc/(k.factorial:ℝ)*Δ^k*∑ i, ω i*s i^k| ≤ W*(B h*Δ^(n+1)/((n+1).factorial:ℝ))
              := by
      have e : population f W θc Δ s ω h-W*∑ k ∈ Finset.range (n+1),
          iteratedDeriv k (fun θ => f θ h) θc/(k.factorial:ℝ)*Δ^k*∑ i, ω i*s i^k =
          ∑ i, W*ω i*(f (θc+Δ*s i) h-∑ k ∈ Finset.range (n+1), iteratedDeriv k (fun θ => f θ h)
              θc/(k.factorial:ℝ)*(Δ*s i)^k) := by
        simp only [population, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
      rw [e]
      calc _ ≤ ∑ i, W*ω i*(B h*Δ^(n+1)/((n+1).factorial:ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul, abs_of_pos (mul_pos hW (hω i))]
            refine mul_le_mul_of_nonneg_left ?_ (mul_pos hW (hω i)).le
            exact taylor_center (fun θ => f θ h) θc Δ (B h) n hΔ (by have := hf h; rw [hn] at this; exact_mod_cast this)
              (by have := hB h; rwa [hn] at this) (s i) (hs i)
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hω1, mul_one]
    have e2 : ∑ k ∈ Finset.range (n+1), iteratedDeriv k (fun θ => f θ h) θc/(k.factorial:ℝ)*Δ^k*∑ i, ωG i*sG i^k =
        ∑ k ∈ Finset.range (n+1), iteratedDeriv k (fun θ => f θ h) θc/(k.factorial:ℝ)*Δ^k*∑ i, ωR i*sR i^k :=
      Finset.sum_congr rfl fun k hk => by rw [hmom k (by rw [Finset.mem_range] at hk; omega)]
    have h1 := ht g1 g2 g3
    have h2 := ht r1 r2 r3
    rw [e2] at h1
    rw [hn]
    rw [abs_sub_comm] at h2
    exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans (le_of_eq (by ring))

theorem population_measurable {H : Type*} [MeasurableSpace H] {f : ℝ → H → ℝ} (hf : ∀ θ, Measurable (f θ)) (W θc Δ : ℝ)
    (s ω : Fin K → ℝ) : Measurable (population f W θc Δ s ω) := by
  unfold population; exact Finset.measurable_sum _ fun i _ => (hf _).const_mul _

variable {I : Type} [MeasurableSpace I]

/-- **Supplement Theorem S13.1(ii).** Prices are `x_{t+1} = b_t(h_t) + κ (F(h_t) + v_{t+1}) + ε_{t+1}` (in the paper
`b_t = a x_t`), `ε` i.i.d. `N(0, σ²)` given the past observations and probes, from a common law of the observed initial
information and under a common predictable probe policy `ρ`, possibly randomized. If `E_ν B(h_t)² ≤ B̄²` at every date,
a test with both error probabilities below `1/4` needs at least the printed number of periods. -/
theorem supp_S13_1_ii (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (f : ℝ → (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (B : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (θc Δ W Bbar κ : ℝ) (hΔ : 0 < Δ)
    (hW : 0 < W) (hBbar : 0 < Bbar) (hκ : 0 < κ) (hfm : ∀ t θ, Measurable (f θ t))
    (hf : ∀ t h, ContDiffOn ℝ (2*K-1 : ℕ) (fun θ => f θ t h) (Icc (θc-Δ) (θc+Δ)))
    (hB : ∀ t h, ∀ θ ∈ Ioo (θc-Δ) (θc+Δ), |iteratedDeriv (2*K-1) (fun θ => f θ t h) θ| ≤ B t h)
    (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (b : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ)
    (hb : ∀ t, Measurable (b t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ)
    (hmom : ∀ t < T, ∫⁻ h, ENNReal.ofReal (B t h^2) ∂(probeLaw μ0 (gaussianReal 0 σ2) κ b
      (fun t => population (fun θ => f θ t) W θc Δ sG ωG) hb
        (fun t => population_measurable (hfm t) W θc Δ sG ωG) ρ t) ≤ ENNReal.ofReal (Bbar^2))
    (A : Set (Hist I (ℝ × ℝ) T)) (hA : MeasurableSet A)
    (h1 : (probeLaw μ0 (gaussianReal 0 σ2) κ b (fun t => population (fun θ => f θ t) W θc Δ sG ωG) hb
      (fun t => population_measurable (hfm t) W θc Δ sG ωG) ρ T).real A < 1/4)
    (h2 : (probeLaw μ0 (gaussianReal 0 σ2) κ b (fun t => population (fun θ => f θ t) W θc Δ sR ωR) hb
      (fun t => population_measurable (hfm t) W θc Δ sR ωR) ρ T).real Aᶜ < 1/4) :
    ((2*K-1).factorial:ℝ)^2/(4*κ^2*W^2*Bbar^2)*σ2*(Δ^(4*K-2))⁻¹ ≤ T := by
  have hσp : (0:ℝ) < σ2 := by positivity
  have hfact : (0:ℝ) < ((2*K-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨-, hkl, htest⟩ := thm_S15_1_ennreal μ0 σ2 hσ κ b (fun t => population (fun θ => f θ t) W θc Δ sG ωG)
    (fun t => population (fun θ => f θ t) W θc Δ sR ωR) hb (fun t => population_measurable (hfm t) W θc Δ sG ωG)
    (fun t => population_measurable (hfm t) W θc Δ sR ωR) ρ T
  have h3 := htest A hA h1 h2
  rw [hkl] at h3
  set cst := κ^2*(2*W/((2*K-1).factorial:ℝ)*Δ^(2*K-1))^2/(2*σ2) with hcst
  have hcst0 : 0 < cst := by positivity
  have hterm : ∀ t ∈ Finset.range T, ∫⁻ h, ENNReal.ofReal ((κ*(population (fun θ => f θ t) W θc Δ sG ωG h-
      population (fun θ => f θ t) W θc Δ sR ωR h))^2/(2*(σ2:ℝ))) ∂(probeLaw μ0 (gaussianReal 0 σ2) κ b
        (fun t => population (fun θ => f θ t) W θc Δ sG ωG) hb
        (fun t => population_measurable (hfm t) W θc Δ sG ωG) ρ t) ≤ ENNReal.ofReal (cst*Bbar^2) := by
    intro t ht
    have hgap := (supp_S13_1_i hK hG hR (fun θ => f θ t) (B t) θc Δ W hΔ hW (hf t) (hB t)).2.2.2.2.2.2.2.2
    calc _ ≤ ∫⁻ h, ENNReal.ofReal cst*ENNReal.ofReal (B t h^2) ∂(probeLaw μ0 (gaussianReal 0 σ2) κ b
            (fun t => population (fun θ => f θ t) W θc Δ sG ωG) hb
        (fun t => population_measurable (hfm t) W θc Δ sG ωG) ρ t) := by
          refine lintegral_mono fun h => ?_
          rw [← ENNReal.ofReal_mul hcst0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 := pow_le_pow_left₀ (abs_nonneg _) (hgap h) 2
          rw [sq_abs] at h4
          rw [mul_pow, hcst, div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc _ ≤ κ^2*(2*W/((2*K-1).factorial:ℝ)*B t h*Δ^(2*K-1))^2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg κ)
            _ = _ := by ring
      _ ≤ ENNReal.ofReal cst*ENNReal.ofReal (Bbar^2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hmom t (Finset.mem_range.mp ht)) _
      _ = _ := by rw [← ENNReal.ofReal_mul hcst0.le]
  have h5 := h3.le.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg T),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have e1 : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← e1]
  have e2 : cst*Bbar^2 = 2*κ^2*W^2*Bbar^2*(Δ^(2*K-1))^2/(((2*K-1).factorial:ℝ)^2*σ2) := by rw [hcst]; field_simp
  rw [e2, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h5
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Smooth

end Paper1Revision95A
