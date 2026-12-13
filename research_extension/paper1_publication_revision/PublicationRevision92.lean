import PublicationRevision92b

/-!
# Paper 1, Revision 92: from finite populations to a general population

A bound on the failure probability of an estimator that holds for every finite population of a class, with constants
that depend only on the class, holds for every Borel population of the class.

* `gaussian_limit_bound`: a bound for the laws `N(0, T_k)` of any event passes to `N(0, S)` when `T_k → S` entrywise
  and `S` is positive definite.
* `innovationCovariance_tendsto`: the covariance of the causal filter depends continuously on the impulse response.
* `MeasureCutClass`: the hypotheses of Theorem 7.3(iv) on a general population; `cutClass_sequence`: finite
  populations of the class with slope margin `ν/2`, the same weight, roots, budget and transforms at `1` and at the
  post-cut root, whose impulse responses agree with that of `M` up to any given lag.
* `cutClass_error_transfer`, `cutClass_return_transfer`: the transfer for the two records of the equilibrium.
* `PassiveClass`, `passive_transfer`: the transfer for the record at fixed impact.
* `errorRecord_law_measure`, `loop_record_law_measure`, `equilibrium_process_exists_measure`,
  `loop_process_exists_measure`: the laws of the records and the existence of the processes under the class bounds.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision92

universe v

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34 Paper1Revision82
  Paper1Revision84
open Paper1Revision40 (kernelTap passiveAR)
open Paper1Revision38 (causalInverse causalInverse_zero)

/-! ## Gaussian laws with converging covariances -/

theorem quadratic_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    |x ⬝ᵥ A.mulVec x| ≤ (∑ i, ∑ j, |A i j|)*∑ i, (x i)^2 := by
  have hx (i j : Fin n) : |x i| * |x j| ≤ ∑ i, (x i)^2 := by
    have h1 : (x i)^2 ≤ ∑ i, (x i)^2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
    have h2 : (x j)^2 ≤ ∑ i, (x i)^2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (|x i|-|x j|), sq_abs (x i), sq_abs (x j)]
  simp only [dotProduct, Matrix.mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, show |x i| * (|A i j| * |x j|) = |A i j| * (|x i| * |x j|) by ring]
  exact mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)

/-- A positive definite form is bounded below by a positive multiple of the squared norm. -/
theorem posDef_lower {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∃ m > 0, ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ S.mulVec x := by
  let K : Set (Fin n → ℝ) := {x | ∑ i, (x i)^2 = 1}
  have hKb : K ⊆ Icc (-1) 1 := by
    intro x hx
    have h (i : Fin n) : (x i)^2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)).trans_eq hx
    exact ⟨fun i => (abs_le_one_iff_mul_self_le_one.mpr (by have := h i; nlinarith) |> abs_le.mp).1,
      fun i => (abs_le_one_iff_mul_self_le_one.mpr (by have := h i; nlinarith) |> abs_le.mp).2⟩
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) hKb
  have hcont : Continuous (fun x : Fin n → ℝ => x ⬝ᵥ S.mulVec x) := by
    unfold dotProduct Matrix.mulVec dotProduct; fun_prop
  rcases K.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : ∑ i, (x i)^2 = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i, (x i)^2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hne)
      have : (fun i => (Real.sqrt (∑ i, (x i)^2))⁻¹*x i) ∈ K := by
        change (∑ i, ((Real.sqrt (∑ i, (x i)^2))⁻¹*x i)^2) = 1
        simp only [mul_pow]
        rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      rw [h0] at this; exact this
    have hx0 : x = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp hx i (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    subst hx0; simp
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : (∑ i : Fin n, ((0 : Fin n → ℝ) i)^2) = 1 := hy
    simp at this
  have hpos : 0 < y ⬝ᵥ S.mulVec y := by simpa using hS.dotProduct_mulVec_pos hy0
  refine ⟨_, hpos, fun x => ?_⟩
  by_cases hx : ∑ i, (x i)^2 = 0
  · have hx0 : x = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp hx i (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    subst hx0; simp
  have hN : 0 < ∑ i, (x i)^2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hx)
  let c := (Real.sqrt (∑ i, (x i)^2))⁻¹
  have hc2 : c^2*(∑ i, (x i)^2) = 1 := by
    simp only [c]; rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hx]
  have hmem : c • x ∈ K := by
    change (∑ i, (c*x i)^2) = 1
    simp only [mul_pow]
    rw [← Finset.mul_sum, hc2]
  have h1 : y ⬝ᵥ S.mulVec y ≤ (c • x) ⬝ᵥ S.mulVec (c • x) := hmin hmem
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hN.le
  calc _ ≤ c^2*(x ⬝ᵥ S.mulVec x)*∑ i, (x i)^2 := h2
    _ = (c^2*∑ i, (x i)^2)*(x ⬝ᵥ S.mulVec x) := by ring
    _ = _ := by rw [hc2, one_mul]

/-- **Passage to the limit.** If `T_k → S` entrywise, all positive definite, a bound on the probability of an event
(measurable or not, in the sense of outer measure) under `N(0, T_k)` for all large `k` holds under `N(0, S)`. -/
theorem gaussian_limit_bound {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : ∀ k, (T k).PosDef) (hlim : ∀ i j, Tendsto (fun k => T k i j) atTop (𝓝 (S i j)))
    (A : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (hA : ∀ᶠ k in atTop, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T k)).real A ≤ β) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real A ≤ β := by
  obtain ⟨m, hm, hlow⟩ := posDef_lower S hS
  let B := (∑ i, ∑ j, |S i j|)+1
  have hB : 0 < B := by positivity
  have hup (x : Fin n → ℝ) : x ⬝ᵥ S.mulVec x ≤ B*(∑ i, (x i)^2) :=
    (le_abs_self _).trans ((quadratic_le S x).trans
      (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  let d : ℕ → ℝ := fun k => ∑ i, ∑ j, |(T k-S) i j|
  have hd : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto d atTop (𝓝 (∑ i : Fin n, ∑ j : Fin n, |S i j-S i j|)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hlim i j).sub_const _).abs
    simpa using h1
  let g : ℕ → ℝ := fun k => B/(2*(m/2)^3)*∑ i, ∑ j, (T k i j-S i j)^2
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto g atTop (𝓝 (B/(2*(m/2)^3)*∑ i : Fin n, ∑ j : Fin n, (S i j-S i j)^2)) :=
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hlim i j).sub_const _).pow 2).const_mul _
    simpa using h1
  have hev : ∀ᶠ k in atTop, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real A ≤ β+Real.sqrt (g k/2) := by
    filter_upwards [hA, hd.eventually (gt_mem_nhds (half_pos hm))] with k hk hdk
    have hTl (x : Fin n → ℝ) : m/2*(∑ i, (x i)^2) ≤ x ⬝ᵥ (T k).mulVec x := by
      have h1 := quadratic_le (T k-S) x
      have hx0 : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_right hdk.le hx0
      have h3 : x ⬝ᵥ (T k).mulVec x = x ⬝ᵥ S.mulVec x+x ⬝ᵥ (T k-S).mulVec x := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; ring
      have h4 := (abs_le.mp (h1.trans h2)).1
      have h5 := hlow x
      rw [h3]; linarith
    have hkl := Paper1Revision39.gaussian_kl_le_frobenius n S (T k) hS (hT k) (m/2) B (half_pos hm) hB
      (fun x => le_trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hlow x))
      hup hTl
    let μT := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T k)
    let μS := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    let A' := toMeasurable μT A
    have hpin := (CurrentMM.p1_set_pinsker μT μS (measurableSet_toMeasurable μT A)).trans hkl
    have hg0 : 0 ≤ g k := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    have h1 : 2*(μT.real A'-μS.real A')^2 ≤ g k := (ENNReal.ofReal_le_ofReal_iff hg0).mp hpin
    have h2 : |μT.real A'-μS.real A'| ≤ Real.sqrt (g k/2) := Real.abs_le_sqrt (by linarith)
    have h3 : μT.real A' = μT.real A := by
      simp only [measureReal_def, A']; rw [measure_toMeasurable]
    have h4 : μS.real A ≤ μS.real A' := measureReal_mono (subset_toMeasurable μT A)
    have h5 := (abs_le.mp h2).1
    change μS.real A ≤ _
    have hk' : μT.real A ≤ β := hk
    linarith
  have hlim2 : Tendsto (fun k => β+Real.sqrt (g k/2)) atTop (𝓝 (β+Real.sqrt (0/2))) :=
    tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp (hg.div_const 2))
  rw [zero_div, Real.sqrt_zero, add_zero] at hlim2
  exact ge_of_tendsto hlim2 hev

/-! ## Impulse responses -/

/-- The causal inverse depends on the taps causally. -/
theorem causalInverse_prefix (φ φ' : ℕ → ℝ) (N : ℕ) (h : ∀ j < N, φ j = φ' j) :
    ∀ j ≤ N, causalInverse φ j = causalInverse φ' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => rw [causalInverse_zero, causalInverse_zero]
    | succ j =>
      rw [causalInverse_step, causalInverse_step]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [h k (by omega), ih (j-k) (by omega) (by omega)]

/-- A common geometric envelope for the impulse responses of all taps with total at most `1 - m` and `|φ_j| ≤ A b^j`. -/
theorem tap_envelope (A b m : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) (hb1 : b < 1) (hm : 0 < m) :
    ∃ ρ ∈ Ioo b 1, ∀ φ : ℕ → ℝ, Summable (fun j => ‖φ j‖) → (∑' j, ‖φ j‖) ≤ 1-m → (∀ j, |φ j| ≤ A*b^j) →
      ∀ j, |causalInverse φ j| ≤ ρ^j := by
  obtain ⟨ρ, hρ, h⟩ := uniform_weighted_ar_budget A b m hA hb hb1 hm
  exact ⟨ρ, hρ, fun φ h1 h2 h3 => causal_inverse_geometric_envelope φ _ ρ (hb.trans_lt hρ.1) (causalInverse_zero _)
    (causalInverse_step _) (h φ h1 h2 h3)⟩

/-- The covariance of the causal filter is continuous in the impulse response, under a common geometric envelope. -/
theorem innovationCovariance_tendsto (Ψ : ℕ → ℕ → ℝ) (ψ : ℕ → ℝ) (σ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : ∀ N j, |Ψ N j| ≤ ρ^j) (hlim : ∀ j, Tendsto (fun N => Ψ N j) atTop (𝓝 (ψ j))) (h : ℤ) :
    Tendsto (fun N => innovationCovariance (Ψ N) σ h) atTop (𝓝 (innovationCovariance ψ σ h)) := by
  have hg := summable_geometric_of_lt_one hρ0 hρ1
  have ht (N j k : ℕ) : ‖if (j:ℤ)-k = h then Ψ N j*(Ψ N k*σ) else 0‖ ≤ ρ^j*(ρ^k*|σ|) := by
    have hp : 0 ≤ ρ^j*(ρ^k*|σ|) := by positivity
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hb N j) (mul_le_mul_of_nonneg_right (hb N k) (abs_nonneg _)) (by positivity) (by positivity)
    · rwa [norm_zero]
  have hinner (j : ℕ) : Summable (fun k : ℕ => ρ^j*(ρ^k*|σ|)) := (hg.mul_right _).mul_left _
  unfold innovationCovariance
  refine tendsto_tsum_of_dominated_convergence (bound := fun j => ∑' k : ℕ, ρ^j*(ρ^k*|σ|)) ?_ (fun j => ?_) ?_
  · simp only [tsum_mul_left]; exact hg.mul_right _
  · refine tendsto_tsum_of_dominated_convergence (hinner j) (fun k => ?_) (Eventually.of_forall fun N k => ht N j k)
    split_ifs
    · exact (hlim j).mul ((hlim k).mul_const σ)
    · exact tendsto_const_nhds
  · refine Eventually.of_forall fun N j => ?_
    have hs : Summable (fun k : ℕ => ‖if (j:ℤ)-k = h then Ψ N j*(Ψ N k*σ) else 0‖) :=
      (hinner j).of_nonneg_of_le (fun _ => norm_nonneg _) (ht N j)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (ht N j) (hinner j))

theorem observedReturnCovariance_tendsto (Γ : ℕ → ℤ → ℝ) (γ : ℤ → ℝ) (σF : ℝ)
    (hlim : ∀ h, Tendsto (fun N => Γ N h) atTop (𝓝 (γ h))) (h : ℤ) :
    Tendsto (fun N => observedReturnCovariance (Γ N) σF h) atTop (𝓝 (observedReturnCovariance γ σF h)) := by
  unfold observedReturnCovariance
  exact tendsto_const_nhds.add ((((hlim h).const_mul 2).sub (hlim (h+1))).sub (hlim (h-1)))

/-! ## The class of Theorem 7.3(iv) for a general population -/

/-- The hypotheses of Main Theorem 7.3(iv) on one population `M`, a finite positive Borel measure on `[0, b]`: total
weight in `[Wlo, Whi]`, pre-cut root `D` and post-cut root `R` in `[f, 1]`, `R - δ₁ ≥ f`, the slope margin `ν` on
`[R - δ₁, 1]`, and effective budget at most `1 - m`. The slope condition makes `R` the largest root in `[f, 1]`.
Compare `Paper1Revision84.CutClass`. -/
structure MeasureCutClass (a t c θ b f δ₁ ν Wlo Whi m : ℝ) (M : Measure ℝ) (D R : ℝ) : Prop where
  population : Population b M
  root_mem : D ∈ Icc f 1
  cut_mem : R ∈ Icc f 1
  left : f ≤ R-δ₁
  mass_low : Wlo ≤ M.real univ
  mass_high : M.real univ ≤ Whi
  root : D-1+dealerImpact a t c D*stieltjes M D = 0
  cut : R-1+θ*dealerImpact a t c R*stieltjes M R = 0
  slope : ∀ z ∈ interior (Icc (R-δ₁) 1), ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*stieltjes M x) z
  budget : a/D+(dealerImpact a t c D/D)*stieltjes (tilt M D a) 1 ≤ 1-m

/-- The post-cut budget of Theorem 7.3(i), `S*_θ = 1 - (1 - a/R) S_M(1)/S_M(R)`. -/
noncomputable def measureCutBudget (a : ℝ) (M : Measure ℝ) (R : ℝ) : ℝ :=
  priceCutBudget a R (stieltjes M 1) (stieltjes M R)

/-- On atomic populations the class is that of Revision 84. -/
theorem measureCutClass_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) {a t c θ b f δ₁ ν Wlo Whi m D R : ℝ}
    (hbf : b < f) (haf : a ≤ f) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) :
    MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m (atoms s w r) D R ↔
      CutClass a t c θ b f δ₁ ν Wlo Whi m s w r D R := by
  have hS : stieltjes (atoms s w r) = finiteStieltjes s w r := funext (stieltjes_atoms s w r hw)
  have hbud (hD : D ∈ Icc f 1) := tilt_stieltjes_atoms s w r b D a 1 hw hr (hbf.trans_le hD.1) (haf.trans hD.1)
  constructor
  · rintro ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [mass_atoms s w r hw] at h4 h5
    rw [hS] at h6 h7 h8
    rw [hbud h1] at h9
    exact ⟨h1, h2, h3, h4, h5, hw, hr, h6, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, -, h6, h7, h8, h9⟩
    refine ⟨atoms_population s w r b hr, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mass_atoms s w r hw]; exact h4
    · rw [mass_atoms s w r hw]; exact h5
    · rw [hS]; exact h6
    · rw [hS]; exact h7
    · rw [hS]; exact h8
    · rw [hbud h1]; exact h9

theorem measureCutBudget_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a R : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    measureCutBudget a (atoms s w r) R = cutBudget a s w r R := by
  unfold measureCutBudget cutBudget
  rw [stieltjes_atoms s w r hw, stieltjes_atoms s w r hw]

theorem dealerImpact_bounds {a t c f z : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < f) (hz : z ∈ Icc f 1) :
    0 < dealerImpact a t c z ∧ dealerImpact a t c z ≤ c/t := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hd := (dealer_den_band a t f z ha ht hf hz).1
  refine ⟨mul_pos hz0 (div_pos hc (ht.trans_le hd)), ?_⟩
  unfold dealerImpact
  calc z*(c/dealerDen a t z) ≤ 1*(c/dealerDen a t z) :=
        mul_le_mul_of_nonneg_right hz.2 (div_nonneg hc.le (ht.le.trans hd))
    _ ≤ c/t := by rw [one_mul]; exact div_le_div_of_nonneg_left hc.le ht hd

theorem dealerImpact_differentiableAt {a t c f z : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hf : a+t < f) (hz : z ∈ Icc f 1) :
    DifferentiableAt ℝ (dealerImpact a t c) z := by
  have hd := (dealer_den_band a t f z ha ht hf hz).1
  have h1 : (z-a)^2-t^2 ≠ 0 := by have : t < z-a := by linarith [hz.1]
                                  nlinarith
  have h2 : DifferentiableAt ℝ (dealerDen a t) z := by
    unfold dealerDen
    exact (differentiableAt_id.sub_const a).add (DifferentiableAt.sqrt (by fun_prop) h1)
  unfold dealerImpact
  exact differentiableAt_id.mul ((differentiableAt_const c).div h2 (ht.trans_le hd).ne')

/-- The taps of a population of the class are stable. -/
theorem stableTaps_measure {a t c b μ f m D : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c)
    (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hm : 0 < m) (hM : Population b M)
    (hD : D ∈ Icc f 1) (hbud : a/D+(dealerImpact a t c D/D)*stieltjes (tilt M D a) 1 ≤ 1-m) :
    StableTaps (measureTap M D a (dealerImpact a t c D))
      (causalInverse (measureTap M D a (dealerImpact a t c D))) m := by
  have hbD : b < D := by linarith [hD.1]
  have hDa : a ≤ D := by linarith [hD.1]
  have hD0 : 0 < D := by linarith [hD.1]
  have hk := dealerImpact_bounds ha ht hc hf hD
  have htilt := tilt_population hM hbD hDa
  have := htilt.finite
  obtain ⟨hs, ht'⟩ := measureTap_tsum hM hb hb1 hbD ha hDa hk.1.le
  let A := a/D+(dealerImpact a t c D/D)*(tilt M D a).real univ
  have hk0 : 0 ≤ dealerImpact a t c D/D := div_nonneg hk.1.le hD0.le
  have hA : 0 ≤ A := add_nonneg (div_nonneg ha hD0.le) (mul_nonneg hk0 measureReal_nonneg)
  have hgeo (j : ℕ) : |measureTap M D a (dealerImpact a t c D) j| ≤ A*b^j := by
    rw [abs_of_nonneg (measureTap_nonneg hM hb hbD ha hDa hk.1.le j)]
    unfold measureTap
    have h1 := mul_le_mul_of_nonneg_left (moment_le htilt hb le_rfl j) hk0
    have h2 : (if j = 0 then a/D else 0) ≤ a/D*b^j := by
      split_ifs with h
      · rw [h, pow_zero, mul_one]
      · positivity
    simp only [A]; linarith
  obtain ⟨ρ, hρ, henv⟩ := tap_envelope A b m hA hb hb1 hm
  refine ⟨hm, hs, ht'.trans_le hbud, ?_, causalInverse_zero _, causalInverse_step _⟩
  exact (summable_geometric_of_lt_one (hb.trans hρ.1.le) hρ.2).of_nonneg_of_le (fun _ => norm_nonneg _)
    (henv _ hs (ht'.trans_le hbud) hgeo)

/-- **Finite populations of the class next to a general one.** For every `N` there is a finite population of the class
with slope margin `ν/2`, with the same roots, total weight, budget and transforms at `1` and `R` as `M`, whose first
`N` taps are those of `M`. -/
theorem cutClass_approx {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c)
    (hθ : 0 ≤ θ) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hν : 0 < ν)
    (hWhi : 0 ≤ Whi) (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) (N : ℕ) :
    ∃ (ι : Type) (s : Finset ι) (w r : ι → ℝ), CutClass a t c θ b f δ₁ (ν/2) Wlo Whi m s w r D R ∧
      finiteStieltjes s w r 1 = stieltjes M 1 ∧ finiteStieltjes s w r R = stieltjes M R ∧
      ∀ j < N, populationTap s w r D a (dealerImpact a t c D) j = measureTap M D a (dealerImpact a t c D) j := by
  have hM := hcl.population
  have hbD : b < D := by linarith [hcl.root_mem.1]
  have hbR : b < R := by linarith [hcl.cut_mem.1]
  have hDa : a ≤ D := by linarith [hcl.root_mem.1]
  have hbf : b < f := by linarith
  let K := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2
  have hK : 0 ≤ K := by positivity
  let ε := ν/(2*(θ*(K+c/t)+1))
  have hden : 0 < θ*(K+c/t)+1 := by positivity
  have hε : 0 < ε := by positivity
  obtain ⟨G, hGf, hGc, hG⟩ := uniform_transform_net b μ Whi ε hμ hWhi hε
  let q : ℕ → ℝ → ℝ := fun j r => (D-a)/(D-r)*r^j
  let G' : Set (ℝ → ℝ) := G ∪ (q '' Iio N ∪
    {fun r => 1/(D-r), fun r => 1/(R-r), fun r => 1/(1-r), fun r => (D-a)/(D-r)*(1/(1-r))})
  have hcD : ContinuousOn (fun r : ℝ => (D-a)/(D-r)) (Icc 0 b) := by
    have := (continuousOn_kernel b D hbD).const_mul (D-a)
    simpa only [mul_one_div] using this
  have hG'f : G'.Finite := hGf.union (((finite_Iio N).image q).union (by simp))
  have hG'c : ∀ g ∈ G', ContinuousOn g (Icc 0 b) := by
    rintro g (hg | ⟨j, -, rfl⟩ | hg)
    · exact hGc g hg
    · exact hcD.mul (by fun_prop)
    · simp only [mem_insert_iff, mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact continuousOn_kernel b D hbD
      · exact continuousOn_kernel b R hbR
      · exact continuousOn_kernel b 1 hb1
      · exact hcD.mul (continuousOn_kernel b 1 hb1)
  obtain ⟨ι, hι, w, r, hw, hr, hmass, hint⟩ := finite_quadrature hM G' hG'f hG'c
  let s : Finset ι := Finset.univ
  have hws : ∀ i ∈ s, 0 ≤ w i := fun i _ => hw i
  have hrs : ∀ i ∈ s, r i ∈ Icc 0 b := fun i _ => hr i
  have hM' := atoms_population s w r b hrs
  have hmass' : (atoms s w r).real univ = M.real univ := (mass_atoms s w r hws).trans hmass
  have hI (g : ℝ → ℝ) (hg : g ∈ G') : (∫ x, g x ∂(atoms s w r)) = ∫ x, g x ∂M := by
    rw [integral_atoms s w r hws]
    exact hint g hg
  have hSD : stieltjes (atoms s w r) D = stieltjes M D := hI _ (Or.inr (Or.inr (by simp)))
  have hSR : stieltjes (atoms s w r) R = stieltjes M R := hI _ (Or.inr (Or.inr (by simp)))
  have hS1 : stieltjes (atoms s w r) 1 = stieltjes M 1 := hI _ (Or.inr (Or.inr (by simp)))
  have hSB : stieltjes (tilt (atoms s w r) D a) 1 = stieltjes (tilt M D a) 1 := by
    unfold stieltjes
    rw [integral_tilt hM' hbD hDa, integral_tilt hM hbD hDa]
    exact hI _ (Or.inr (Or.inr (by simp)))
  have htap (j : ℕ) (hj : j < N) : measureTap (atoms s w r) D a (dealerImpact a t c D) j =
      measureTap M D a (dealerImpact a t c D) j := by
    unfold measureTap moment
    rw [integral_tilt hM' hbD hDa, integral_tilt hM hbD hDa]
    rw [hI (q j) (Or.inr (Or.inl ⟨j, hj, rfl⟩))]
  have hclose := hG (atoms s w r) M hM' hM (hmass'.trans_le hcl.mass_high) hcl.mass_high
    (fun g hg => hI g (Or.inl hg))
  have hclass : MeasureCutClass a t c θ b f δ₁ (ν/2) Wlo Whi m (atoms s w r) D R := by
    refine ⟨hM', hcl.root_mem, hcl.cut_mem, hcl.left, hcl.mass_low.trans_eq hmass'.symm,
      hmass'.trans_le hcl.mass_high, by rw [hSD]; exact hcl.root, by rw [hSR]; exact hcl.cut, fun z hz => ?_,
      by rw [hSB]; exact hcl.budget⟩
    have hsl := hcl.slope z hz
    rw [interior_Icc] at hz
    have hzf : f < z := hcl.left.trans_lt hz.1
    have hzI : z ∈ Icc f 1 := ⟨hzf.le, hz.2.le⟩
    have hzb : b < z := hbf.trans hzf
    have hκ := (dealerImpact_differentiableAt (c := c) ha ht hf hzI).hasDerivAt
    have hκb := dealerImpact_bounds ha ht hc hf hzI
    have hκ' : |deriv (dealerImpact a t c) z| ≤ K := by
      have hL : LipschitzOnWith K.toNNReal (dealerImpact a t c) (Icc f 1) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [Real.coe_toNNReal K hK, Real.dist_eq, Real.dist_eq]
        exact dealer_impact_lipschitz a t c f x y ha ht hc hf hx hy
      have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hzf hz.2) hL
      rwa [Real.coe_toNNReal K hK] at this
    have hder (Q : Measure ℝ) (hQ : Population b Q) : deriv (fun x => x-1+θ*dealerImpact a t c x*stieltjes Q x) z =
        1+(θ*deriv (dealerImpact a t c) z*stieltjes Q z+θ*dealerImpact a t c z*(-∫ r, 1/(z-r)^2 ∂Q)) := by
      have h1 := stieltjes_hasDerivAt hQ hzb
      rw [integral_neg] at h1
      exact (((hasDerivAt_id' z).sub_const 1).add ((hκ.const_mul θ).mul h1)).deriv
    rw [hder _ hM] at hsl
    rw [hder _ hM']
    obtain ⟨c1, c2⟩ := hclose z ⟨hfμ.trans hzI.1, hzI.2⟩
    have e1 : |θ*deriv (dealerImpact a t c) z*(stieltjes (atoms s w r) z-stieltjes M z)| ≤ θ*K*ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hκ' hθ) c1 (abs_nonneg _) (by positivity)
    have e2 : |θ*dealerImpact a t c z*((∫ r, 1/(z-r)^2 ∂(atoms s w r))-∫ r, 1/(z-r)^2 ∂M)| ≤ θ*(c/t)*ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_pos hκb.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hκb.2 hθ) c2 (abs_nonneg _) (by positivity)
    have e3 : θ*K*ε+θ*(c/t)*ε ≤ ν/2 := by
      have : θ*K*ε+θ*(c/t)*ε = ν/2*((θ*(K+c/t))/(θ*(K+c/t)+1)) := by simp only [ε]; field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hden).mpr (by linarith))
    have f1 := (abs_le.mp e1).1
    have f2 := (abs_le.mp e2).2
    rw [mul_sub] at f1 f2
    linarith
  refine ⟨ι, s, w, r, (measureCutClass_atoms s w r hbf (by linarith) hws hrs).mp hclass, ?_, ?_, fun j hj => ?_⟩
  · rw [← stieltjes_atoms s w r hws]; exact hS1
  · rw [← stieltjes_atoms s w r hws]; exact hSR
  · rw [← measureTap_atoms s w r b D a _ hws hrs hbD hDa]; exact htap j hj

/-- The impulse responses of the finite populations of `cutClass_approx` converge to that of `M` under a common
geometric envelope. -/
theorem cutClass_sequence {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hν : 0 < ν)
    (hWhi : 0 ≤ Whi) (hm : 0 < m) (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) :
    ∃ Ψ : ℕ → ℕ → ℝ,
      (∀ N, ∃ (ι : Type) (s : Finset ι) (w r : ι → ℝ), CutClass a t c θ b f δ₁ (ν/2) Wlo Whi m s w r D R ∧
        finiteStieltjes s w r 1 = stieltjes M 1 ∧ finiteStieltjes s w r R = stieltjes M R ∧
        Ψ N = causalInverse (populationTap s w r D a (dealerImpact a t c D)) ∧
        StableTaps (populationTap s w r D a (dealerImpact a t c D)) (Ψ N) m) ∧
      ∀ σ h, Tendsto (fun N => innovationCovariance (Ψ N) σ h) atTop
        (𝓝 (innovationCovariance (causalInverse (measureTap M D a (dealerImpact a t c D))) σ h)) := by
  choose ι s w r h1 h2 h3 h4 using cutClass_approx ha ht hc hθ hb1 hμ hf hfμ hν hWhi hcl
  obtain ⟨ρ, hρ, henv⟩ := uniform_population_inverse_envelope a t c b μ f Whi m ha ht hc hb hb1 hμ hf hfμ hWhi hm
  refine ⟨fun N => causalInverse (populationTap (s N) (w N) (r N) D a (dealerImpact a t c D)), fun N => ⟨ι N, s N, w N,
    r N, h1 N, h2 N, h3 N, rfl, ?_⟩, fun σ h => ?_⟩
  · exact stableTaps_of_class (s N) (w N) (r N) a t c b μ f Whi m D ha ht hc hb hb1 hμ hf hfμ hWhi hm (h1 N).root_mem
      (h1 N).mass_high (h1 N).weight (h1 N).memory (h1 N).budget _ (causalInverse_zero _) (causalInverse_step _)
  · refine innovationCovariance_tendsto _ _ σ ρ (hb.trans hρ.1.le) hρ.2 (fun N => ?_) (fun j => ?_) h
    · exact henv (s N) (w N) (r N) D _ (h1 N).root_mem (h1 N).mass_high (h1 N).weight (h1 N).memory (h1 N).budget
        (causalInverse_zero _) (causalInverse_step _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with N hN
      exact (causalInverse_prefix _ _ N (h4 N) j hN).symm

/-- **Transfer for the pricing-error record.** A bound on the probability of an event that holds for the finite
populations of the class with slope margin `ν/2` and the transforms of `M` at `1` and `R` holds for `M`. -/
theorem cutClass_error_transfer {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hν : 0 < ν)
    (hWhi : 0 ≤ Whi) (hm : 0 < m) (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) {σ : ℝ}
    (hσ : 0 < σ) (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (hfin : ∀ (ι : Type) (s : Finset ι) (w r : ι → ℝ), CutClass a t c θ b f δ₁ (ν/2) Wlo Whi m s w r D R →
      cutBudget a s w r R = measureCutBudget a M R →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance
        (causalInverse (populationTap s w r D a (dealerImpact a t c D))) σ))).real A ≤ β) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance
      (causalInverse (measureTap M D a (dealerImpact a t c D))) σ))).real A ≤ β := by
  obtain ⟨Ψ, hΨ, hlim⟩ := cutClass_sequence ha ht hc hθ hb hb1 hμ hf hfμ hν hWhi hm hcl
  have hst := stableTaps_measure ha ht hc hb hb1 hμ hf hfμ hm hcl.population hcl.root_mem hcl.budget
  refine gaussian_limit_bound _ (fun N => covarianceSection n (innovationCovariance (Ψ N) σ)) ?_ (fun N => ?_)
    (fun i j => hlim σ _) A β (Eventually.of_forall fun N => ?_)
  · exact (Paper1Revision40c.causal_error_section_margins _ _ n 0 m σ hst.pos hσ hst.summable hst.response hst.budget
      hst.zero hst.step).1
  · obtain ⟨ι, s, w, r, -, -, -, -, hs⟩ := hΨ N
    exact (Paper1Revision40c.causal_error_section_margins _ _ n 0 m σ hs.pos hσ hs.summable hs.response hs.budget
      hs.zero hs.step).1
  · obtain ⟨ι, s, w, r, h1, h2, h3, h4, -⟩ := hΨ N
    simp only [h4]
    exact hfin ι s w r h1 (by unfold cutBudget measureCutBudget; rw [h2, h3])

/-- **Transfer for the price record.** -/
theorem cutClass_return_transfer {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hν : 0 < ν)
    (hWhi : 0 ≤ Whi) (hm : 0 < m) (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) {σ σF : ℝ}
    (hσ : 0 < σ) (hσF : 0 < σF) (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (hfin : ∀ (ι : Type) (s : Finset ι) (w r : ι → ℝ), CutClass a t c θ b f δ₁ (ν/2) Wlo Whi m s w r D R →
      cutBudget a s w r R = measureCutBudget a M R →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (observedReturnCovariance
        (innovationCovariance (causalInverse (populationTap s w r D a (dealerImpact a t c D))) σ) σF))).real A ≤ β) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (observedReturnCovariance
      (innovationCovariance (causalInverse (measureTap M D a (dealerImpact a t c D))) σ) σF))).real A ≤ β := by
  obtain ⟨Ψ, hΨ, hlim⟩ := cutClass_sequence ha ht hc hθ hb hb1 hμ hf hfμ hν hWhi hm hcl
  have hst := stableTaps_measure ha ht hc hb hb1 hμ hf hfμ hm hcl.population hcl.root_mem hcl.budget
  refine gaussian_limit_bound _
    (fun N => covarianceSection n (observedReturnCovariance (innovationCovariance (Ψ N) σ) σF)) ?_ (fun N => ?_)
    (fun i j => observedReturnCovariance_tendsto _ _ σF (hlim σ) _) A β (Eventually.of_forall fun N => ?_)
  · exact (causal_record_spectral_margins _ _ n 0 m σ σF hst.pos hσ hσF hst.summable hst.response hst.budget
      hst.zero hst.step).2.1
  · obtain ⟨ι, s, w, r, -, -, -, -, hs⟩ := hΨ N
    exact (causal_record_spectral_margins _ _ n 0 m σ σF hs.pos hσ hσF hs.summable hs.response hs.budget
      hs.zero hs.step).2.1
  · obtain ⟨ι, s, w, r, h1, h2, h3, h4, -⟩ := hΨ N
    simp only [h4]
    exact hfin ι s w r h1 (by unfold cutBudget measureCutBudget; rw [h2, h3])

/-! ## The class of Theorem 6.2 -/

/-- The hypotheses of Main Theorem 6.2 on a general population: weights on `[0, b]` of total at most `W` and budget
`S = a + κ ∑ k_j` at most `1 - m`. -/
structure PassiveClass (a κ b W m : ℝ) (M : Measure ℝ) : Prop where
  population : Population b M
  mass : M.real univ ≤ W
  budget : a+κ*stieltjes M 1 ≤ 1-m

/-- The stable taps of a population at fixed impact, with a common envelope for the class. -/
theorem passive_envelope (a κ b W m : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hb1 : b < 1) (hW : 0 ≤ W)
    (hm : 0 < m) : ∃ ρ ∈ Ioo b 1, ∀ M : Measure ℝ, PassiveClass a κ b W m M →
      StableTaps (measureAR M a κ) (causalInverse (measureAR M a κ)) m ∧
        ∀ j, |causalInverse (measureAR M a κ) j| ≤ ρ^j := by
  obtain ⟨ρ, hρ, henv⟩ := tap_envelope (a+κ*W) b m (by positivity) hb hb1 hm
  refine ⟨ρ, hρ, fun M hM => ?_⟩
  obtain ⟨hs, ht⟩ := measureAR_tsum (κ := κ) hM.population hb hb1 ha hκ
  have hgeo (j : ℕ) : |measureAR M a κ j| ≤ (a+κ*W)*b^j := by
    rw [abs_of_nonneg (measureAR_nonneg hM.population ha hκ j)]
    unfold measureAR
    have h1 := mul_le_mul_of_nonneg_left (moment_le hM.population hb hM.mass j) hκ
    have h2 : (if j = 0 then a else 0) ≤ a*b^j := by
      split_ifs with h
      · rw [h, pow_zero, mul_one]
      · positivity
    linarith
  have h := henv _ hs (ht.trans_le hM.budget) hgeo
  exact ⟨⟨hm, hs, ht.trans_le hM.budget, (summable_geometric_of_lt_one (hb.trans hρ.1.le) hρ.2).of_nonneg_of_le
    (fun _ => norm_nonneg _) h, causalInverse_zero _, causalInverse_step _⟩, h⟩

/-- **Transfer for the record at fixed impact.** A bound on the probability of an event that holds for the finite
populations of the class with the first `L` kernel taps and the budget of `M` holds for `M`. -/
theorem passive_transfer {a κ b W m : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hW : 0 ≤ W) (hm : 0 < m) (hM : PassiveClass a κ b W m M) {σ : ℝ} (hσ : 0 < σ) (n L : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (hfin : ∀ (ι : Type) (s : Finset ι) (w r : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (∑ i ∈ s, w i) ≤ W → (∑ i ∈ s, w i/(1-r i)) = stieltjes M 1 → (∀ j < L, kernelTap s w r j = moment M j) →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance
        (causalInverse (passiveAR s w r a κ)) σ))).real A ≤ β) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance
      (causalInverse (measureAR M a κ)) σ))).real A ≤ β := by
  obtain ⟨ρ, hρ, henv⟩ := passive_envelope a κ b W m ha hκ hb hb1 hW hm
  have happ (N : ℕ) : ∃ (ι : Type) (s : Finset ι) (w r : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ (∀ i ∈ s, r i ∈ Icc 0 b) ∧
      PassiveClass a κ b W m (atoms s w r) ∧ stieltjes (atoms s w r) 1 = stieltjes M 1 ∧
      ∀ j < N, moment (atoms s w r) j = moment M j := by
    let q : ℕ → ℝ → ℝ := fun j r => r^j
    obtain ⟨ι, hι, w, r, hw, hr, hmass, hint⟩ := finite_quadrature hM.population (q '' Iio N ∪ {fun r => 1/(1-r)})
      (((finite_Iio N).image q).union (finite_singleton _)) (by
        rintro g (⟨j, -, rfl⟩ | rfl)
        · simp only [q]; fun_prop
        · exact continuousOn_kernel b 1 hb1)
    have hI (g : ℝ → ℝ) (hg : g ∈ (q '' Iio N ∪ {fun r => 1/(1-r)} : Set (ℝ → ℝ))) :
        (∫ x, g x ∂(atoms Finset.univ w r)) = ∫ x, g x ∂M := by
      rw [integral_atoms Finset.univ w r fun i _ => hw i]
      exact hint g hg
    have h1 : stieltjes (atoms Finset.univ w r) 1 = stieltjes M 1 := hI _ (Or.inr rfl)
    refine ⟨ι, Finset.univ, w, r, fun i _ => hw i, fun i _ => hr i, ⟨atoms_population _ w r b fun i _ => hr i, ?_, ?_⟩,
      h1, fun j hj => hI (q j) (Or.inl ⟨j, hj, rfl⟩)⟩
    · rw [mass_atoms _ w r fun i _ => hw i, hmass]; exact hM.mass
    · rw [h1]; exact hM.budget
  choose ι s w r h1 h2 h3 h4 h5 using happ
  have hst := (henv M hM).1
  refine gaussian_limit_bound _ (fun N => covarianceSection n (innovationCovariance
    (causalInverse (measureAR (atoms (s N) (w N) (r N)) a κ)) σ)) ?_ (fun N => ?_) (fun i j => ?_) A β ?_
  · exact (Paper1Revision40c.causal_error_section_margins _ _ n 0 m σ hst.pos hσ hst.summable hst.response hst.budget
      hst.zero hst.step).1
  · have hs := (henv _ (h3 N)).1
    exact (Paper1Revision40c.causal_error_section_margins _ _ n 0 m σ hs.pos hσ hs.summable hs.response hs.budget
      hs.zero hs.step).1
  · refine innovationCovariance_tendsto _ _ σ ρ (hb.trans hρ.1.le) hρ.2 (fun N => (henv _ (h3 N)).2) (fun j => ?_) _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with N hN
    refine (causalInverse_prefix _ _ N (fun k hk => ?_) j hN).symm
    unfold measureAR; rw [h5 N k hk]
  · filter_upwards [eventually_ge_atTop L] with N hN
    rw [measureAR_atoms (s N) (w N) (r N) a κ (h1 N)]
    refine hfin (ι N) (s N) (w N) (r N) (h1 N) (h2 N) ?_ ?_ fun j hj => ?_
    · rw [← mass_atoms (s N) (w N) (r N) (h1 N)]; exact (h3 N).mass
    · rw [← h4 N, stieltjes_atoms (s N) (w N) (r N) (h1 N)]; rfl
    · rw [← moment_atoms (s N) (w N) (r N) (h1 N)]; exact h5 N j (hj.trans_le hN)

/-! ## Laws of the records under the class bounds -/

section Records

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem errorRecord_aemeasurable_of_memLp {x : ℤ → Ω → ℝ} (hx : ∀ t, MemLp (x t) 2 P) (n : ℕ) (offset : ℤ) :
    AEMeasurable (errorRecord x n offset) P :=
  (WithLp.measurable_toLp 2 _).comp_aemeasurable
    (AEMeasurable.of_eval fun _ => (hx _).aestronglyMeasurable.aemeasurable)

theorem returnRecord_aemeasurable_of_memLp {x news : ℤ → Ω → ℝ} {qF : ℝ≥0} (hx : ∀ t, MemLp (x t) 2 P)
    (hn : GaussianShocks P news qF) (n : ℕ) (offset : ℤ) : AEMeasurable (returnRecord x news n offset) P := by
  refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
  exact (hn.law _).aemeasurable.add ((hx _).aestronglyMeasurable.aemeasurable.sub
    (hx _).aestronglyMeasurable.aemeasurable)

/-- **The laws of the two records of a stationary equilibrium of the class, for a general population.** -/
theorem errorRecord_law_measure [IsProbabilityMeasure P] {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f)
    (hm : 0 < m) (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) {ξ H x : ℤ → Ω → ℝ} {u : ℝ → ℤ → Lp ℝ 2 P}
    (h : MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u) {q : ℝ≥0} (hq : 0 < q)
    (hξ : GaussianShocks P ξ q) (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance
          (causalInverse (measureTap M D a (dealerImpact a t c D))) ((dealerImpact a t c D/D)^2*q))) ∧
    ∀ (news : ℤ → Ω → ℝ) (qF : ℝ≥0), 0 < qF → GaussianShocks P news qF →
      IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.map (returnRecord x news n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (observedReturnCovariance (innovationCovariance
          (causalInverse (measureTap M D a (dealerImpact a t c D))) ((dealerImpact a t c D/D)^2*q)) qF)) := by
  have hD := hcl.root_mem
  have hD0 : 0 < D := by linarith [hD.1]
  have hst := stableTaps_measure ha ht hc hb hb1 hμ hf hfμ hm hcl.population hD hcl.budget
  have hfil := h.isFilter hξ hcl.population hb1 hD0.ne' (by linarith [hD.1]) (by linarith [hD.1]) hcl.root hst
  have hc0 : dealerImpact a t c D/D ≠ 0 := (div_pos (dealerImpact_bounds ha ht hc hf hD).1 hD0).ne'
  exact ⟨hfil.record_law hq hc0 hst n offset, fun news qF hqF hn hcross =>
    hfil.return_law hq hc0 hst hqF hn hcross n offset⟩

/-- **The law of the record of the loop at fixed impact, for a general population.** -/
theorem loop_record_law_measure [IsProbabilityMeasure P] {a κ b W m : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hb : 0 ≤ b) (hb1 : b < 1) (hW : 0 ≤ W) (hm : 0 < m) (hM : PassiveClass a κ b W m M) {e x : ℤ → Ω → ℝ}
    {y : ℝ → ℤ → Lp ℝ 2 P} (h : MeasureStationaryLoop P M a κ e x y) {σ : ℝ≥0} (hσ : 0 < σ) (he : GaussianShocks P e σ)
    (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance (causalInverse (measureAR M a κ)) σ)) := by
  obtain ⟨ρ, -, henv⟩ := passive_envelope a κ b W m ha hκ hb hb1 hW hm
  have hst := (henv M hM).1
  have h1 := (h.isFilter he hM.population hb1 hst).record_law hσ one_ne_zero hst n offset
  simpa only [one_pow, one_mul] using h1

end Records

/-! ## Existence of the processes -/

/-- A probability space with two independent sequences of independent centered Gaussian variables. -/
theorem gaussian_shocks_exist (q qF : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ news : ℤ → Ω → ℝ),
      GaussianShocks P ξ q ∧ GaussianShocks P news qF ∧ IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P := by
  let P₁ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 q)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 qF)
  let P := P₁.prod P₂
  let ξ : ℤ → (ℤ → ℝ) × (ℤ → ℝ) → ℝ := fun t ω => ω.1 t
  let news : ℤ → (ℤ → ℝ) × (ℤ → ℝ) → ℝ := fun t ω => ω.2 t
  have m1 : MeasurePreserving (Prod.fst : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) P P₁ := measurePreserving_fst
  have m2 : MeasurePreserving (Prod.snd : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) P P₂ := measurePreserving_snd
  have l1 (t : ℤ) : P.map (ξ t) = gaussianReal 0 q := by
    change P.map ((fun ω : ℤ → ℝ => ω t) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, m1.map_eq]
    exact Measure.infinitePi_map_eval _ t
  have l2 (t : ℤ) : P.map (news t) = gaussianReal 0 qF := by
    change P.map ((fun ω : ℤ → ℝ => ω t) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, m2.map_eq]
    exact Measure.infinitePi_map_eval _ t
  refine ⟨_, _, P, inferInstance, ξ, news, ⟨fun t => ⟨by fun_prop, l1 t⟩, ?_⟩, ⟨fun t => ⟨by fun_prop, l2 t⟩, ?_⟩,
    indepFun_prod measurable_id measurable_id⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp only [l1]
    exact m1.map_eq
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp only [l2]
    exact m2.map_eq

/-- **For every population of the class there is a stationary equilibrium process**, on a probability space that also
carries independent Gaussian news about the fundamental. -/
theorem equilibrium_process_exists_measure {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a)
    (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hm : 0 < m)
    (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) (q qF : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ news H x : ℤ → Ω → ℝ)
      (u : ℝ → ℤ → Lp ℝ 2 P), GaussianShocks P ξ q ∧ GaussianShocks P news qF ∧
        IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P ∧
        MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u := by
  have hD := hcl.root_mem
  have hD0 : 0 < D := by linarith [hD.1]
  have hst := stableTaps_measure ha ht hc hb hb1 hμ hf hfμ hm hcl.population hD hcl.budget
  obtain ⟨Ω, _, P, _, ξ, news, g1, g2, hcross⟩ := gaussian_shocks_exist q qF
  obtain ⟨H, x, u, hpath⟩ := measureStationaryPath_exists P ξ (shock_memLp g1.law) (shock_norm g1.law)
    hcl.population hb1 (dealerImpact_bounds ha ht hc hf hD).1.ne' hD0.ne' (by linarith [hD.1]) (by linarith [hD.1])
    hcl.root hst
  exact ⟨Ω, _, P, inferInstance, ξ, news, H, x, u, g1, g2, hcross, hpath⟩

/-- **For every population of the class of Theorem 6.2 there is a stationary solution of the loop.** -/
theorem loop_process_exists_measure {a κ b W m : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hb1 : b < 1) (hW : 0 ≤ W) (hm : 0 < m) (hM : PassiveClass a κ b W m M) (σ : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (e x : ℤ → Ω → ℝ)
      (y : ℝ → ℤ → Lp ℝ 2 P), GaussianShocks P e σ ∧ MeasureStationaryLoop P M a κ e x y := by
  obtain ⟨ρ, -, henv⟩ := passive_envelope a κ b W m ha hκ hb hb1 hW hm
  obtain ⟨Ω, _, P, _, e, -, g1, -, -⟩ := gaussian_shocks_exist σ σ
  obtain ⟨x, y, hpath⟩ := measureStationaryLoop_exists P e (shock_memLp g1.law) (shock_norm g1.law) hM.population hb1
    (henv M hM).1
  exact ⟨Ω, _, P, inferInstance, e, x, y, g1, hpath⟩

end Paper1Revision92
