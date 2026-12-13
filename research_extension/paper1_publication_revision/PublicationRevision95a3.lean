import PublicationRevision91e
import PublicationRevision95a1
import PublicationRevision95a2

/-!
# Paper 1, Revision 95a3: Theorem 6.1(i)-(ii) and Supplement Theorem S4.1

Two rules `(s₁, ω₁)`, `(s₂, ω₂)` on `[-1, 1]` with positive weights of unit mass and equal moments below an order `J`
give two economies with merged weights `W ω` and memory rates `r_c + Δ s`. The constants below depend on the rules, on
`(a, κ, W)` and on the stability margin `m`, not on `Δ`, the noise or the length of the record.

* `window_class`, `window_gap`, `window_lead`: the two economies lie in the class, their kernels differ by `O(Δ^J)`,
  with leading term `W g Δ^J` at lag `J`.
* `window_passive`: divergence rate, divergence of every record and tests, for records of the processes.
* `resetResponse`, `window_reset`: the impulse responses and tests of `N` reset experiments, of finite depth and of
  infinite depth (`resetRecord`).
* `main_6_1_i`, `main_6_1_ii`: Theorem 6.1(i)-(ii).
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision40 Paper1Revision41 Paper1Revision82 Paper1Revision84
  Paper1Revision85 Paper1Revision86 CurrentMM

/-- A rule on `[-1, 1]`: nonnegative weights of unit mass at nodes in `[-1, 1]`. -/
structure UnitRule {K : ℕ} (s ω : Fin K → ℝ) : Prop where
  node : ∀ i, |s i| ≤ 1
  weight : ∀ i, 0 ≤ ω i
  mass : ∑ i, ω i = 1

theorem GaussRule.unit {K : ℕ} (hK : 2 ≤ K) {s ω : Fin K → ℝ} (h : GaussRule K s ω) : UnitRule s ω := by
  obtain ⟨-, h1, h2, h3⟩ := h.facts hK
  exact ⟨h1, fun i => (h2 i).le, h3⟩

theorem RadauRule.unit {K : ℕ} (hK : 2 ≤ K) {s ω : Fin K → ℝ} (h : RadauRule K s ω) : UnitRule s ω := by
  obtain ⟨-, h1, -, h2, h3, -⟩ := h.facts hK
  exact ⟨h1, fun i => (h2 i).le, h3⟩

section Window

variable {K K' : ℕ} {s₁ ω₁ : Fin K → ℝ} {s₂ ω₂ : Fin K' → ℝ} {a κ W m rc Δ : ℝ}

/-- The stability margin keeps the window away from one: `κ W ≤ 1 - r_c - Δ`. -/
theorem window_margin (ha : 0 ≤ a) (hm : 0 < m) (h1 : rc+Δ < 1)
    (hS : a+κ*(W/(1-rc-Δ)) ≤ 1-m) : κ*W ≤ 1-(rc+Δ) := by
  have h2 : 0 < 1-rc-Δ := by linarith
  have h3 : κ*W/(1-rc-Δ) ≤ 1 := by rw [mul_div_assoc]; linarith
  rw [div_le_one h2] at h3; linarith

theorem window_rate (hΔ : 0 < Δ) (h0 : Δ ≤ rc) {s : Fin K → ℝ} (hs : ∀ i, |s i| ≤ 1) (i : Fin K) :
    rc+Δ*s i ∈ Icc 0 (rc+Δ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp (hs i)
  constructor <;> nlinarith

/-- Both economies are positive, with memory rates in the window and budget at most `1 - m`. -/
theorem window_class (hκ : 0 < κ) (hW : 0 < W) (hΔ : 0 < Δ) (h0 : Δ ≤ rc) (h1 : rc+Δ < 1)
    (hS : a+κ*(W/(1-rc-Δ)) ≤ 1-m) {s ω : Fin K → ℝ} (h : UnitRule s ω) :
    InClass Finset.univ (fun i => W*ω i) (fun i => rc+Δ*s i) a κ (rc+Δ) m := by
  refine ⟨fun i _ => mul_nonneg hW.le (h.weight i), fun i _ => window_rate hΔ h0 h.node i, ?_⟩
  have h2 : 0 < 1-rc-Δ := by linarith
  have h3 : ∑ i, W*ω i/(1-(rc+Δ*s i)) ≤ W/(1-rc-Δ) := by
    calc _ ≤ ∑ i, W*ω i/(1-rc-Δ) := Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_left (mul_nonneg hW.le (h.weight i)) h2 (by linarith [(window_rate hΔ h0 h.node i).2])
      _ = W/(1-rc-Δ) := by rw [← Finset.sum_div, ← Finset.mul_sum, h.mass, mul_one]
  linarith [mul_le_mul_of_nonneg_left h3 hκ.le]

/-- Equal moments of the rules give equal moments of the merged measures, hence equal first kernel values. -/
theorem window_low (J : ℕ) (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) (j : ℕ) (hj : j < J) :
    kernelTap Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) j =
      kernelTap Finset.univ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i) j := by
  unfold kernelTap
  rw [p1_population_kernel_expand, p1_population_kernel_expand]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [hmom k (by omega)]

/-- The first kernel value that differs. -/
theorem window_lead (J : ℕ) (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) :
    kernelTap Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) J-
      kernelTap Finset.univ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i) J =
      W*(∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J)*Δ^J := by
  unfold kernelTap
  rw [p1_population_kernel_expand, p1_population_kernel_expand, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk => by
      rw [← mul_sub]; simp only [mul_assoc, ← Finset.mul_sum]
      rw [hmom k (Finset.mem_range.mp hk), sub_self]; ring)]
  simp only [mul_assoc, ← Finset.mul_sum, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
  ring

/-- The total gap of the two kernels. -/
theorem window_gap (hW : 0 < W) (hΔ : 0 < Δ) (h0 : Δ ≤ rc) (h1 : rc+Δ < 1) (hu₁ : UnitRule s₁ ω₁) (hu₂ : UnitRule s₂ ω₂)
    (J : ℕ) (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) (N : ℕ) :
    ∑ j ∈ Finset.range N, |kernelTap Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) j-
      kernelTap Finset.univ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i) j| ≤ 2*W*Δ^J*(1/(1-(rc+Δ))^(J+1)) := by
  have hrc : 0 ≤ rc := hΔ.le.trans h0
  have h := p1_matched_kernel_gap_l1 (fun i => W*ω₁ i) s₁ (fun i => W*ω₂ i) s₂ rc Δ W J hΔ.le
    (by rw [abs_of_nonneg hrc]; exact h1) (fun i => mul_nonneg hW.le (hu₁.weight i))
    (fun i => mul_nonneg hW.le (hu₂.weight i)) (by rw [← Finset.mul_sum, hu₁.mass, mul_one])
    (by rw [← Finset.mul_sum, hu₂.mass, mul_one]) hu₁.node hu₂.node
    (fun j hj => by simp only [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]) N
  rw [abs_of_nonneg hrc] at h; exact h

theorem window_gap' (hκ : 0 < κ) (hwm : κ*W ≤ 1-(rc+Δ)) (hW : 0 < W) (hΔ : 0 < Δ)
    (h0 : Δ ≤ rc) (h1 : rc+Δ < 1) (hu₁ : UnitRule s₁ ω₁) (hu₂ : UnitRule s₂ ω₂)
    (J : ℕ) (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) (N : ℕ) :
    ∑ j ∈ Finset.range N, |kernelTap Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) j-
      kernelTap Finset.univ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i) j| ≤ 2*W/(κ*W)^(J+1)*Δ^J := by
  refine (window_gap hW hΔ h0 h1 hu₁ hu₂ J hmom N).trans ?_
  have h3 : 0 < κ*W := mul_pos hκ hW
  rw [show 2*W/(κ*W)^(J+1)*Δ^J = 2*W*Δ^J*(1/(κ*W)^(J+1)) by ring]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h3.le hwm _))
      (by positivity)

end Window

section Passive

variable {K K' : ℕ}

/-- The constant of the upper bounds on the divergence. -/
noncomputable def klConst (κ W m : ℝ) (J : ℕ) : ℝ := 512/m^10*(κ*(2*W/(κ*W)^(J+1)))^2

theorem klConst_pos {κ W m : ℝ} (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) (J : ℕ) : 0 < klConst κ W m J := by
  unfold klConst; positivity

/-- The threshold below which the lower bound on the divergence rate holds. -/
noncomputable def klThreshold (κ W m g : ℝ) (J : ℕ) : ℝ := min 1 (m^2*|g| * (κ*W)^(2*J+1)/8)

/-- **Passive records of a matched pair.** `g` is the difference of the moments of order `J`. -/
theorem window_passive {s₁ ω₁ : Fin K → ℝ} {s₂ ω₂ : Fin K' → ℝ} (hu₁ : UnitRule s₁ ω₁) (hu₂ : UnitRule s₂ ω₂)
    (J : ℕ) (hJ : 1 ≤ J) (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) {a κ W m rc Δ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) (hΔ : 0 < Δ) (h0 : Δ ≤ rc) (h1 : rc+Δ < 1)
    (hS : a+κ*(W/(1-rc-Δ)) ≤ 1-m) {σ : ℝ≥0} (hσ : 0 < σ)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {x : ℤ → Ω → ℝ} {x' : ℤ → Ω' → ℝ}
    (hx : PassiveEconomy P Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) a κ σ x)
    (hx' : PassiveEconomy P' Finset.univ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i) a κ σ x') (o o' : ℤ) :
    (∃ I, Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o'))).toReal/(n:ℝ)) atTop
        (𝓝 I) ∧ I ≤ klConst κ W m J*Δ^(2*J) ∧
      (Δ ≤ klThreshold κ W m (∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J) J →
        m^2/64*(κ*(W*(∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J)))^2*Δ^(2*J) ≤ I)) ∧
    (∀ n : ℕ, klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤
      ENNReal.ofReal (klConst κ W m J*n*Δ^(2*J))) ∧
    ∀ (n : ℕ) (α β : ℝ), α+β ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      P.real {ω | errorRecord x n o ω ∈ A} ≤ α → P'.real {ω | errorRecord x' n o' ω ∉ A} ≤ β →
      2*(1-α-β)^2/klConst κ W m J*(Δ^(2*J))⁻¹ ≤ n := by
  have hc₁ := window_class (a := a) (m := m) hκ hW hΔ h0 h1 hS hu₁
  have hc₂ := window_class (a := a) (m := m) hκ hW hΔ h0 h1 hS hu₂
  have hL := window_gap' hκ (window_margin ha hm h1 hS) hW hΔ h0 h1 hu₁ hu₂ J hmom
  have hp := pair_rate ha hκ hm h1 h1 hc₁ hc₂ (σ := σ) (by exact_mod_cast hσ) J (window_low J hmom) _ hL
  rw [window_lead J hmom] at hp
  set g := ∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J
  set L₀ := 2*W/(κ*W)^(J+1) with hL₀
  have hκW : 0 < κ*W := mul_pos hκ hW
  have e1 (n : ℕ) := economy_law hx hσ ha hκ.le hm h1 hc₁ n o
  have e2 (n : ℕ) := economy_law hx' hσ ha hκ.le hm h1 hc₂ n o'
  have e3 : (κ*(L₀*Δ^J))^2 = (κ*L₀)^2*Δ^(2*J) := by rw [pow_mul', ← mul_assoc, mul_pow]
  obtain ⟨g1, g2, g3, g4⟩ := hp
  simp_rw [← e1, ← e2] at g1
  refine ⟨⟨_, g1, ?_, fun hs => ?_⟩, fun n => ?_, fun n α β hab A hA hP hP' => ?_⟩
  · refine g2.trans (le_of_eq ?_); rw [e3, klConst]; ring
  · have h3 : κ*(W*g*Δ^J) = κ*(W*g)*Δ^J := by ring
    have h3' : m^2/64*(κ*(W*g*Δ^J))^2 = m^2/64*(κ*(W*g))^2*Δ^(2*J) := by
      rw [h3, mul_pow (κ*(W*g)), ← pow_mul, mul_comm J 2, ← mul_assoc]
    rw [h3'] at g3
    refine g3 ?_
    have hΔ1 : Δ ≤ 1 := hs.trans (min_le_left _ _)
    have h4 : Δ^J ≤ m^2*|g| * (κ*W)^(2*J+1)/8 :=
      (pow_le_of_le_one hΔ.le hΔ1 (by omega)).trans (hs.trans (min_le_right _ _))
    rw [abs_mul, abs_mul, abs_of_pos hW, abs_of_pos (pow_pos hΔ J), e3]
    have h5 : (κ*L₀)^2*Δ^(2*J) = 4/(κ*W)^(2*J)*Δ^J*Δ^J := by
      rw [hL₀, pow_mul' Δ 2 J]; field_simp; ring
    rw [h5]
    calc 4/(κ*W)^(2*J)*Δ^J*Δ^J ≤ 4/(κ*W)^(2*J)*(m^2*|g| * (κ*W)^(2*J+1)/8)*Δ^J := by gcongr
      _ = m^2*(κ*(W*|g| * Δ^J))/2 := by rw [pow_succ]; field_simp; ring
  · rw [e1, e2]
    refine (g4 n).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [e3, klConst]; ring
  · have h3 := pair_test ha hκ hm h1 h1 hc₁ hc₂ hσ _ hL P P' hx hx' o o' n α β hab A hA hP hP'
    have hC := klConst_pos hκ hW hm J
    rw [div_mul_eq_mul_div, div_le_iff₀ hC, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    rw [e3, klConst]; ring

end Passive

section Reset

/-- The impulse response of the reset state: `υ_0 = κ` and the closed loop (`resetResponse_zero`, `resetResponse_step`).
It is the response of the state recursion with intensities `w_i/(1 - r_i)` and adaptation rates `1 - r_i`. -/
noncomputable def resetResponse {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : ℕ → ℝ :=
  actualCohortImpulse a κ (fun i => w i/(1-r i)) (fun i => 1-r i)

variable {K K' : ℕ}

theorem resetResponse_zero (a κ : ℝ) (w r : Fin K → ℝ) : resetResponse a κ w r 0 = κ := p1_impulse_zero a κ _ _

theorem resetResponse_step (a κ : ℝ) (w r : Fin K → ℝ) (hr : ∀ i, r i < 1) (t : ℕ) :
    resetResponse a κ w r (t+1) = a*resetResponse a κ w r t+
      κ*∑ j ∈ Finset.range (t+1), kernelTap Finset.univ w r j*resetResponse a κ w r (t-j) := by
  have e (j : ℕ) : cohortKernel (fun i => w i/(1-r i)) (fun i => 1-r i) j = kernelTap Finset.univ w r j := by
    unfold cohortKernel kernelTap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_cancel₀ _ (by have := hr i; intro h; linarith : (1-r i) ≠ 0), sub_sub_cancel]
  unfold resetResponse
  rw [p1_impulse_closed_loop_recursion]
  simp only [e]

/-- **The record of `N` independent reset experiments of depth `T`**, `T = ∞` allowed: entry `(n, t)`, `t < T`, is the
response at `t` plus an independent `N(0, v)` error. -/
noncomputable def resetRecord (N : ℕ) (T : ℕ∞) (υ : ℕ → ℝ) (v : ℝ≥0) : Measure (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) :=
  Measure.infinitePi fun p => gaussianReal (υ p.2) v

instance (N : ℕ) (T : ℕ∞) (υ : ℕ → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (resetRecord N T υ v) := by
  unfold resetRecord; infer_instance

/-- A subfamily of an independent family. -/
theorem infinitePi_reindex {ι κ : Type*} (f : κ → ι) (hf : Function.Injective f) (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun y k => y (f k)) = Measure.infinitePi fun k => μ (f k) := by
  classical
  have hmeas : Measurable fun (y : ι → ℝ) (k : κ) => y (f k) := by fun_prop
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun (y : ι → ℝ) (k : κ) => y (f k)) ⁻¹' (Set.pi s t) =
      Set.pi (s.map ⟨f, hf⟩ : Finset ι) (Function.extend f t fun _ => univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hf.extend_apply]
  rw [e, Measure.infinitePi_pi _ fun i hi => ?_, Finset.prod_map]
  · simp [hf.extend_apply]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    simpa [hf.extend_apply] using ht k

/-- The divergence of a finite part of two reset records. -/
theorem finite_part_kl (N T : ℕ) (υ υ' : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (D : ℝ)
    (hD : ∑ t ∈ Finset.range T, (υ t-υ' t)^2 ≤ D) :
    klDiv (Measure.pi fun i : Fin (N*T) => gaussianReal (p1RepeatedMean N T υ i) v)
      (Measure.pi fun i : Fin (N*T) => gaussianReal (p1RepeatedMean N T υ' i) v) ≤ ENNReal.ofReal (N*D/(2*v)) := by
  rw [← Paper1Revision91.map_recordVec, ← Paper1Revision91.map_recordVec]
  refine (klDiv_map_le _ _ (Paper1Revision91.measurable_recordVec _)).trans ?_
  rw [p1_repeated_record_kl N T υ υ' v hv]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N))
    (by positivity))

/-- **Tests from reset records of any depth.** If the responses differ by at most `√D` in `ℓ²`, two error probabilities
`α + β ≤ 1` need `N D ≥ 4 v (1 - α - β)²`. -/
theorem reset_test (N : ℕ) (T : ℕ∞) (υ υ' : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (D : ℝ)
    (hD : ∀ n, ∑ t ∈ Finset.range n, (υ t-υ' t)^2 ≤ D) (α β : ℝ) (hab : α+β ≤ 1)
    (A : Set (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ)) (hA : MeasurableSet A) (h1 : (resetRecord N T υ v).real A ≤ α)
    (h2 : (resetRecord N T υ' v).real Aᶜ ≤ β) : 4*(v:ℝ)*(1-α-β)^2 ≤ N*D := by
  have hvpos : 0 < (v:ℝ) := by positivity
  have hD0 : 0 ≤ D := by simpa using hD 0
  -- it is enough to treat infinite depth
  let g : Fin N × {t : ℕ // (t:ℕ∞) < T} → Fin N × ℕ := fun p => (p.1, p.2)
  have hg : Function.Injective g := fun p q h => by
    simp only [g, Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)
  let Q : (ℕ → ℝ) → Measure (Fin N × ℕ → ℝ) := fun u => Measure.infinitePi fun p => gaussianReal (u p.2) v
  have hQ (u : ℕ → ℝ) : (Q u).map (fun y k => y (g k)) = resetRecord N T u v := infinitePi_reindex g hg _
  have hgm : Measurable fun (y : Fin N × ℕ → ℝ) k => y (g k) := by fun_prop
  -- cylinders
  have hcyl : ∀ B ∈ measurableCylinders (fun _ : Fin N × ℕ => ℝ), ∀ a b : ℝ, a+b ≤ 1 → (Q υ).real B ≤ a →
      (Q υ').real Bᶜ ≤ b → 4*(v:ℝ)*(1-a-b)^2 ≤ N*D := by
    intro B hB a b hab' hBa hBb
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hB
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p ∈ I, p.2 < n := ⟨I.sup (fun p => p.2)+1, fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin N × ℕ => p.2) hp)⟩
    let f : Fin (N*n) → Fin N × ℕ := fun i => ((finProdFinEquiv.symm i).1, ((finProdFinEquiv.symm i).2 : ℕ))
    have hf : Function.Injective f := fun i j h => by
      simp only [f, Prod.mk.injEq] at h
      exact finProdFinEquiv.symm.injective (Prod.ext h.1 (Fin.ext h.2))
    have hfm : Measurable fun (y : Fin N × ℕ → ℝ) k => y (f k) := by fun_prop
    have hlaw (u : ℕ → ℝ) : (Q u).map (fun y k => y (f k)) =
        Measure.pi fun i : Fin (N*n) => gaussianReal (p1RepeatedMean N n u i) v := by
      rw [infinitePi_reindex f hf, Measure.infinitePi_eq_pi]; rfl
    let back : (Fin (N*n) → ℝ) → (∀ _ : I, ℝ) := fun z p =>
      z (finProdFinEquiv (p.1.1, ⟨p.1.2, hn p.1 p.2⟩))
    have hback : Measurable back := by fun_prop
    have hset : cylinder I S = (fun (y : Fin N × ℕ → ℝ) k => y (f k)) ⁻¹' (back ⁻¹' S) := by
      ext y
      simp only [cylinder, Set.mem_preimage]
      have : I.restrict y = back (fun k => y (f k)) := by
        funext p
        simp only [back, f, Equiv.symm_apply_apply, Finset.restrict]
      rw [this]
    have hSm : MeasurableSet (back ⁻¹' S) := hback hS
    have e1 : (Measure.pi fun i : Fin (N*n) => gaussianReal (p1RepeatedMean N n υ i) v).real (back ⁻¹' S) ≤ a := by
      rw [← hlaw, map_measureReal_apply hfm hSm, ← hset]; exact hBa
    have e2 : (Measure.pi fun i : Fin (N*n) => gaussianReal (p1RepeatedMean N n υ' i) v).real (back ⁻¹' S)ᶜ ≤ b := by
      rw [← hlaw, map_measureReal_apply hfm hSm.compl, Set.preimage_compl, ← hset]; exact hBb
    have h3 := (p1_test_error_kl_lower_bound_general _ _ hSm a b hab' e1 e2).trans
        (finite_part_kl N n υ υ' v hv D (hD n))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (by positivity)] at h3
    linarith
  -- general sets
  set B : Set (Fin N × ℕ → ℝ) := (fun y k => y (g k)) ⁻¹' A with hBdef
  have hB : MeasurableSet B := hgm hA
  have b1 : (Q υ).real B ≤ α := by rw [hBdef, ← map_measureReal_apply hgm hA, hQ]; exact h1
  have b2 : (Q υ').real Bᶜ ≤ β := by
    rw [hBdef, ← Set.preimage_compl, ← map_measureReal_apply hgm hA.compl, hQ]; exact h2
  have happrox : ∀ ε : ℝ, 0 < ε → α+β+2*ε ≤ 1 → 4*(v:ℝ)*(1-(α+ε)-(β+ε))^2 ≤ N*D := by
    intro ε hε hab'
    have hring : IsSetRing (measurableCylinders (fun _ : Fin N × ℕ => ℝ)) :=
      ⟨empty_mem_measurableCylinders _, fun _ _ => union_mem_measurableCylinders,
        fun _ _ => sdiff_mem_measurableCylinders⟩
    obtain ⟨C, hC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := Q υ+Q υ') hring
      ⟨{univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hB (ε := ENNReal.ofReal ε) (by simpa using hε)
    have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    rw [Measure.add_apply] at hlt
    have d1 : (Q υ).real (symmDiff C B) ≤ ε := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hε.le (le_self_add.trans hlt.le)
    have d2 : (Q υ').real (symmDiff C B) ≤ ε := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hε.le (le_add_self.trans hlt.le)
    refine hcyl C hC (α+ε) (β+ε) (by linarith) ?_ ?_
    · refine (measureReal_mono (s₂ := B ∪ symmDiff C B) fun y hy => ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add b1 d1))
      by_cases h : y ∈ B
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hy, h⟩)
    · refine (measureReal_mono (s₂ := Bᶜ ∪ symmDiff C B) fun y hy => ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add b2 d2))
      by_cases h : y ∈ B
      · exact Or.inr (Or.inr ⟨h, hy⟩)
      · exact Or.inl h
  rcases hab.eq_or_lt with h0 | h0
  · rw [show 1-α-β = 0 by linarith]; simp; positivity
  have hcont : Tendsto (fun ε : ℝ => 4*(v:ℝ)*(1-(α+ε)-(β+ε))^2) (𝓝[>] 0) (𝓝 (4*(v:ℝ)*(1-(α+0)-(β+0))^2)) :=
    ((by fun_prop : Continuous fun ε : ℝ => 4*(v:ℝ)*(1-(α+ε)-(β+ε))^2).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at hcont
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (1-α-β)/2 by linarith)] with ε hε
  exact happrox ε hε.1 (by linarith [hε.2])

variable {s₁ ω₁ : Fin K → ℝ} {s₂ ω₂ : Fin K' → ℝ}

/-- The constant of the response gap. -/
noncomputable def respConst (κ W m : ℝ) (J : ℕ) : ℝ := κ^2*(2*W/(κ*W)^(J+1))/m^2

theorem respConst_pos {κ W m : ℝ} (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) (J : ℕ) : 0 < respConst κ W m J := by
  unfold respConst; positivity

/-- The kernel of a positive population is summable with sum at most `∑ w_i/(1 - r_i)`. -/
theorem kernel_l1 {w r : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ∈ Ico 0 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, |kernelTap Finset.univ w r j| ≤ ∑ i, w i/(1-r i) := by
  have e (j : ℕ) : |kernelTap Finset.univ w r j| = ∑ i, w i*r i^j :=
    abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hr i).1 j))
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one (hr i).1 (hr i).2]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (hr i).1 (hr i).2).sum_le_tsum _
    fun j _ => pow_nonneg (hr i).1 j) (hw i)

/-- **One margin for all spacings.** If the budget of the whole window, `a + κ W/(1 - r_c - Δ)`, is below one, then the
budget of a rule of mean at most `μ < 1` in that window is at most `1 - m`, with one `m > 0` for all such spacings. -/
theorem common_margin {a κ W rc μ : ℝ} (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1) (hμ : μ < 1) :
    ∃ m > 0, ∀ Δ : ℝ, 0 < Δ → rc+Δ < 1 → a+κ*(W/(1-rc-Δ)) < 1 → ∀ {K : ℕ} {s ω : Fin K → ℝ}, UnitRule s ω →
      ∑ i, ω i*s i ≤ μ → a+κ*∑ i, W*ω i/(1-(rc+Δ*s i)) ≤ 1-m := by
  set u := 1-rc with hu
  have hu0 : 0 < u := by linarith
  -- the sum against its value at the edge of the window
  have hsum {Δ : ℝ} (hΔ : 0 < Δ) (hΔu : Δ < u) {K : ℕ} {s ω : Fin K → ℝ} (h : UnitRule s ω) (hs : ∑ i, ω i*s i ≤ μ) :
      ∑ i, W*ω i/(1-(rc+Δ*s i)) ≤ W/(u-Δ)-W*(Δ*(1-μ)/u^2) := by
    calc ∑ i, W*ω i/(1-(rc+Δ*s i)) ≤ ∑ i, (W*ω i/(u-Δ)-W*(Δ/u^2*(ω i-ω i*s i))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨s1, s2⟩ := abs_le.mp (h.node i)
          have hd1 : 0 < u-Δ := by linarith
          have hd2 : 0 < u-Δ*s i := by nlinarith
          have hprod : (u-Δ)*(u-Δ*s i) ≤ u^2 := by
            calc (u-Δ)*(u-Δ*s i) ≤ (u-Δ)*(u+Δ) := mul_le_mul_of_nonneg_left (by nlinarith) hd1.le
              _ ≤ u^2 := by nlinarith [sq_nonneg Δ]
          have h1 : 1/(u-Δ*s i) ≤ 1/(u-Δ)-Δ/u^2*(1-s i) := by
            have e : 1/(u-Δ)-1/(u-Δ*s i) = Δ*(1-s i)/((u-Δ)*(u-Δ*s i)) := by field_simp; ring
            have h2 : Δ*(1-s i)/u^2 ≤ Δ*(1-s i)/((u-Δ)*(u-Δ*s i)) :=
              div_le_div_of_nonneg_left (mul_nonneg hΔ.le (by linarith)) (by positivity) hprod
            have h3 : Δ/u^2*(1-s i) = Δ*(1-s i)/u^2 := by ring
            linarith
          have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hW.le (h.weight i))
          rw [show 1-(rc+Δ*s i) = u-Δ*s i by rw [hu]; ring]
          calc W*ω i/(u-Δ*s i) = W*ω i*(1/(u-Δ*s i)) := by ring
            _ ≤ W*ω i*(1/(u-Δ)-Δ/u^2*(1-s i)) := h4
            _ = _ := by ring
      _ = W/(u-Δ)-W*(Δ/u^2*(1-∑ i, ω i*s i)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, h.mass, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_sub_distrib, h.mass, mul_one]
      _ ≤ _ := by
          have : Δ/u^2*(1-μ) ≤ Δ/u^2*(1-∑ i, ω i*s i) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have e : Δ*(1-μ)/u^2 = Δ/u^2*(1-μ) := by ring
          rw [e]; linarith [mul_le_mul_of_nonneg_left this hW.le]
  have hmono {x y : ℝ} (hxy : x ≤ y) (hy : y < u) : κ*(W/(u-x)) ≤ κ*(W/(u-y)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hW.le (by linarith) (by linarith)) hκ.le
  by_cases h0 : a+κ*(W/u) < 1
  · have hcont : ContinuousAt (fun x : ℝ => a+κ*(W/(u-x))) 0 := by
      refine continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div (by fun_prop) ?_))
      rw [sub_zero]; exact hu0.ne'
    have h1 : ∀ᶠ x in 𝓝 (0:ℝ), a+κ*(W/(u-x)) < 1 := hcont.eventually_lt_const (by simpa using h0)
    obtain ⟨Δ₁, h2, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu0)).exists
    have hμ' : 0 < 1-μ := by linarith
    refine ⟨min (1-(a+κ*(W/(u-Δ₁)))) (κ*(W*(Δ₁*(1-μ)/u^2))), lt_min (by linarith) (by positivity), ?_⟩
    intro Δ hΔ hΔ1 hb K s ω h hs
    have h5 := mul_le_mul_of_nonneg_left (hsum hΔ (by linarith) h hs) hκ.le
    rw [mul_sub] at h5
    have h6 : 0 ≤ κ*(W*(Δ*(1-μ)/u^2)) := by positivity
    rcases le_total Δ Δ₁ with h7 | h7
    · linarith [hmono h7 h4, min_le_left (1-(a+κ*(W/(u-Δ₁)))) (κ*(W*(Δ₁*(1-μ)/u^2)))]
    · have h8 : κ*(W*(Δ₁*(1-μ)/u^2)) ≤ κ*(W*(Δ*(1-μ)/u^2)) := by gcongr
      linarith [min_le_right (1-(a+κ*(W/(u-Δ₁)))) (κ*(W*(Δ₁*(1-μ)/u^2)))]
  · refine ⟨1, one_pos, fun Δ hΔ hΔ1 hb => absurd ?_ h0⟩
    have := hmono hΔ.le (by linarith : Δ < u)
    rw [sub_zero] at this; linarith

/-- The mean of a rule with some mass below one is below one. -/
theorem UnitRule.mean_lt {s ω : Fin K → ℝ} (h : UnitRule s ω) (i : Fin K) (hi : 0 < ω i) (hs : s i < 1) :
    ∑ i, ω i*s i < 1 := by
  rw [← h.mass]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · exact mul_le_of_le_one_right (h.weight j) (abs_le.mp (h.node j)).2
  · exact mul_lt_of_lt_one_right hi hs

/-- **Reset records of a matched pair.** The responses agree through lag `J`, differ at lag `J + 1` by `κ² W g Δ^J`, and
differ by at most a constant times `Δ^J` over every horizon; tests of `N` records of any depth. Only the budgets of the
two economies enter. -/
theorem window_reset_budget (hu₁ : UnitRule s₁ ω₁) (hu₂ : UnitRule s₂ ω₂)
    (J : ℕ) (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) {a κ W m rc Δ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) (hΔ : 0 < Δ) (h0 : Δ ≤ rc) (h1 : rc+Δ < 1)
    (hwm : κ*W ≤ 1-(rc+Δ)) (hb₁ : a+κ*∑ i, W*ω₁ i/(1-(rc+Δ*s₁ i)) ≤ 1-m)
    (hb₂ : a+κ*∑ i, W*ω₂ i/(1-(rc+Δ*s₂ i)) ≤ 1-m) :
    let υ₁ := resetResponse a κ (fun i => W*ω₁ i) fun i => rc+Δ*s₁ i
    let υ₂ := resetResponse a κ (fun i => W*ω₂ i) fun i => rc+Δ*s₂ i
    (∀ t ≤ J, υ₁ t = υ₂ t) ∧ υ₁ (J+1)-υ₂ (J+1) = κ^2*(W*(∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J))*Δ^J ∧
    (∀ T, ∑ t ∈ Finset.range T, |υ₁ t-υ₂ t| ≤ respConst κ W m J*Δ^J) ∧
    (∀ T, ∑ t ∈ Finset.range T, (υ₁ t-υ₂ t)^2 ≤ (respConst κ W m J*Δ^J)^2) ∧
    ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), v ≠ 0 → ∀ α β : ℝ, α+β ≤ 1 →
      ∀ A : Set (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ), MeasurableSet A → (resetRecord N T υ₁ v).real A ≤ α →
        (resetRecord N T υ₂ v).real Aᶜ ≤ β → 4*(1-α-β)^2/respConst κ W m J^2*v*(Δ^(2*J))⁻¹ ≤ N := by
  intro υ₁ υ₂
  have hlt (K : ℕ) (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : rc+Δ*s i < 1 :=
    (window_rate hΔ h0 hs i).2.trans_lt h1
  have r1 := resetResponse_step a κ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) (hlt K s₁ hu₁.node)
  have r2 := resetResponse_step a κ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i) (hlt K' s₂ hu₂.node)
  have z1 := resetResponse_zero a κ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i)
  have z2 := resetResponse_zero a κ (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i)
  have hL := window_gap' hκ hwm hW hΔ h0 h1 hu₁ hu₂ J hmom
  have hs₁ : |a|+|κ| * ∑ i, W*ω₁ i/(1-(rc+Δ*s₁ i)) ≤ 1-m := by rw [abs_of_nonneg ha, abs_of_pos hκ]; exact hb₁
  have hs₂ : |a|+|κ| * ∑ i, W*ω₂ i/(1-(rc+Δ*s₂ i)) ≤ 1-m := by rw [abs_of_nonneg ha, abs_of_pos hκ]; exact hb₂
  have hl₁ := kernel_l1 (w := fun i => W*ω₁ i) (r := fun i => rc+Δ*s₁ i) (fun i => mul_nonneg hW.le (hu₁.weight i))
    fun i => ⟨(window_rate hΔ h0 hu₁.node i).1, hlt K s₁ hu₁.node i⟩
  have hl₂ := kernel_l1 (w := fun i => W*ω₂ i) (r := fun i => rc+Δ*s₂ i) (fun i => mul_nonneg hW.le (hu₂.weight i))
    fun i => ⟨(window_rate hΔ h0 hu₂.node i).1, hlt K' s₂ hu₂.node i⟩
  have hH := p1_response_l1 a κ _ (1-m) _ υ₂ z2 r2 hl₂ hs₂ (by linarith)
  have hd := p1_response_diff_l1 a κ _ (1-m) _ _ _ _ υ₁ υ₂ z1 z2 r1 r2 hl₁ hs₁ (by linarith) hL hH
  have hfirst := p1_impulse_first_gap_exact a κ _ _ υ₁ υ₂ J z1 z2 r1 r2 (window_low J hmom)
  rw [window_lead J hmom] at hfirst
  have hC := respConst_pos hκ hW hm J
  have hd' : ∀ T, ∑ t ∈ Finset.range T, |υ₁ t-υ₂ t| ≤ respConst κ W m J*Δ^J := fun T => by
    refine (hd T).trans (le_of_eq ?_)
    rw [abs_of_pos hκ, respConst, sub_sub_cancel]; field_simp
  have hd2 : ∀ T, ∑ t ∈ Finset.range T, (υ₁ t-υ₂ t)^2 ≤ (respConst κ W m J*Δ^J)^2 := fun T => by
    calc _ = ∑ t ∈ Finset.range T, |υ₁ t-υ₂ t|^2 := Finset.sum_congr rfl fun t _ => (sq_abs _).symm
      _ ≤ (∑ t ∈ Finset.range T, |υ₁ t-υ₂ t|)^2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hd' T) 2
  refine ⟨hfirst.1, by rw [hfirst.2]; ring, hd', hd2, fun N T v hv α β hab A hA e1 e2 => ?_⟩
  have h3 := reset_test N T υ₁ υ₂ v hv _ hd2 α β hab A hA e1 e2
  rw [mul_pow, ← pow_mul, mul_comm J 2] at h3
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  linarith

end Reset

end Paper1Revision95A
