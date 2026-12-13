import PublicationRevision48a
import PublicationRevision95a4

/-!
# Paper 1, Revision 95a7: Prony's method on reset records (Theorem 6.1(iii), Supplement Theorem S4.2)

The record is `y`, distributed as `resetRecord N T υ v`: `N` experiments of depth `T ≥ 2K + 1` (`T = ∞` allowed) with
independent `N(0, v)` errors. `tapMean` averages the experiments, `kernelFit` puts the known `υ_0 = κ` at lag zero and
solves the closed-loop recursion for the kernel values, and `pronyFit` applies Prony's method
(`Paper1Revision48.pronyEstimate`) to the first `2K` of them, with known `r_c` and `Δ`.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

universe u v

open Paper1Revision40 Paper1Revision41 Paper1Revision48 CurrentMM

section Estimator

variable {N : ℕ} {T : ℕ∞}

/-- The averaged response at date `t` (zero beyond the recorded depth). -/
noncomputable def tapMean (y : Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) (t : ℕ) : ℝ :=
  if h : (t:ℕ∞) < T then (∑ n, y (n, ⟨t, h⟩))/N else 0

/-- Kernel values from the averaged responses, with `υ_0 = κ` known. -/
noncomputable def kernelFit (a κ : ℝ) (y : Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) : ℕ → ℝ :=
  deconv a κ fun t => if t = 0 then κ else tapMean y t

/-- Prony's method on the first `2K` estimated kernel values: increasing rescaled rates and their weights. -/
noncomputable def pronyFit (K : ℕ) (a κ rc Δ : ℝ) (y : Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) : PronyParam K :=
  pronyEstimate K rc Δ (kernelFit a κ y)

end Estimator

/-- The averaged errors of `m` recorded dates are all small with high probability. -/
theorem tap_errors (N : ℕ) (hN : 0 < N) (T : ℕ∞) (υ : ℕ → ℝ) (v : ℝ≥0) (hv : 0 < v) (K : ℕ) (hK : 1 ≤ K)
    (hT : ((2*K:ℕ):ℕ∞) < T) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    (resetRecord N T υ v).real {y | ∃ t ∈ Finset.Icc 1 (2*K),
      Real.sqrt 2*Real.sqrt (Real.log (4*K/β))*Real.sqrt v/Real.sqrt N ≤ |tapMean y t-υ t|} ≤ β := by
  have hT0 : ((0:ℕ):ℕ∞) < T := lt_of_le_of_lt (by exact_mod_cast Nat.zero_le _) hT
  let τ : ℕ → {t : ℕ // (t:ℕ∞) < T} := fun t => if h : (t:ℕ∞) < T then ⟨t, h⟩ else ⟨0, hT0⟩
  let ξ : Fin N → ℕ → (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → ℝ := fun n t y => y (n, τ t)-υ (τ t)
  have hind (t : ℕ) : iIndepFun (fun n => ξ n t) (resetRecord N T υ v) := by
    have h1 : iIndepFun (fun (p : Fin N × {t : ℕ // (t:ℕ∞) < T}) (y : Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) =>
        y p-υ p.2) (resetRecord N T υ v) :=
      iIndepFun_infinitePi (X := fun (p : Fin N × {t : ℕ // (t:ℕ∞) < T}) (z : ℝ) => z-υ p.2) (by fun_prop)
    exact h1.precomp (g := fun n : Fin N => (n, τ t)) fun n n' h => by simpa using h
  have hsub (n : Fin N) (t : ℕ) : HasSubgaussianMGF (ξ n t) v (resetRecord N T υ v) := by
    refine gaussian_noise_subgaussian _ _ v (by fun_prop) ?_
    have h1 : (resetRecord N T υ v).map (fun y => y (n, τ t)) = gaussianReal (υ (τ t)) v :=
      Measure.infinitePi_map_eval (μ := fun p : Fin N × {t : ℕ // (t:ℕ∞) < T} => gaussianReal (υ p.2) v) (n, τ t)
    have h2 := gaussianReal_map_sub_const (μ := υ (τ t)) (v := v) (υ (τ t))
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), sub_self] at h2
    exact h2
  refine (measureReal_mono fun y hy => ?_).trans (p1_noise_union _ hN ξ v hv hind hsub hK hβ hβ1)
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨t, ht, hy.trans (le_of_eq ?_)⟩
  have hlt : (t:ℕ∞) < T := lt_of_le_of_lt (by exact_mod_cast (Finset.mem_Icc.mp ht).2) hT
  have hτ : τ t = ⟨t, hlt⟩ := by simp only [τ, dite_eq_left hlt]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  simp only [tapMean, hlt, ↓reduceDIte, ξ, hτ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Prony's method from response errors.** On the class `C`, if every averaged response through lag `2K` is within `e
≤ 1` of the truth and `e Δ^{-(2K-1)} ≤ c₁`, rates and weights are recovered within `L e Δ^{-(2K-1)}`. -/
theorem prony_from_taps {K : ℕ} (C : PronyClass K) (a κ : ℝ) (hκ : κ ≠ 0) :
    ∃ c₁ > 0, ∃ L > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1-|rc| → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → (∀ i, rc+Δ*s i < 1) → ∀ (h' : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ 1 →
      (∀ t ≤ 2*K, |h' t-resetResponse a κ ω (fun i => rc+Δ*s i) t| ≤ e) → e*(Δ^(2*K-1))⁻¹ ≤ c₁ →
      PronyRecovers K rc Δ (deconv a κ h') s ω (L*(e*(Δ^(2*K-1))⁻¹)) := by
  obtain ⟨c₁, hc₁, L, hL, hdet⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box C.ωmin C.ωmax
    C.ωmin_pos C.ωle
  set A : ℝ := K*C.ωmax with hAdef
  have hωmax : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hωmax
  obtain ⟨B, hB0, hBnd⟩ := p1_response_bound a κ A hA (2*K)
  obtain ⟨Cd, hCd, hCp⟩ := p1_deconv_perturb a κ A B hκ hA hB0 (2*K) (2*K)
  refine ⟨c₁/(2^(2*K)*(Cd+1)), by positivity, L*(2^(2*K)*(Cd+1)), by positivity, ?_⟩
  intro rc Δ hrc hΔ hΔ1 s hs ω hω hr1 h' e he0 he1 hclose hsmall
  set h := resetResponse a κ ω (fun i => rc+Δ*s i) with hh
  have h0 : h 0 = κ := resetResponse_zero _ _ _ _
  have hrec := resetResponse_step a κ ω (fun i => rc+Δ*s i) hr1
  have hker (j : ℕ) : kernelTap Finset.univ ω (fun i => rc+Δ*s i) j = atomTaps rc Δ s ω j := rfl
  have hr (i : Fin K) : |rc+Δ*s i| ≤ 1 := by
    calc |rc+Δ*s i| ≤ |rc|+|Δ*s i| := abs_add_le _ _
      _ = |rc|+Δ*|s i| := by rw [abs_mul, abs_of_pos hΔ]
      _ ≤ |rc|+Δ*1 := by gcongr; exact C.box s hs i
      _ ≤ 1 := by linarith
  have hkA (j : ℕ) : |kernelTap Finset.univ ω (fun i => rc+Δ*s i) j| ≤ A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |ω i*(rc+Δ*s i)^j| ≤ ∑ _i : Fin K, C.ωmax := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow, abs_of_pos (C.ωmin_pos.trans_le (hω i).1)]
          calc ω i * |rc+Δ*s i|^j ≤ C.ωmax*1 :=
                mul_le_mul (hω i).2 (pow_le_one₀ (abs_nonneg _) (hr i)) (pow_nonneg (abs_nonneg _) _) hωmax
            _ = C.ωmax := mul_one _
      _ = A := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdec := p1_deconv_true a κ hκ _ h h0 hrec
  have hhB := hBnd _ h h0 hrec hkA
  have hpert (j : ℕ) (hj : j < 2*K) : |deconv a κ h' j-atomTaps rc Δ s ω j| ≤ (Cd+1)*e := by
    rw [← hker, ← hdec]
    exact (hCp h h' e he0 he1 hclose hhB (fun t _ => by rw [hdec]; exact hkA t) j hj hj).trans (by nlinarith)
  have e1 : (2:ℝ)^(2*K)*((Cd+1)*e)*(Δ^(2*K-1))⁻¹ = 2^(2*K)*(Cd+1)*(e*(Δ^(2*K-1))⁻¹) := by ring
  have hres := hdet rc Δ hrc hΔ hΔ1 s hs ω hω (deconv a κ h') ((Cd+1)*e) (by positivity) hpert (by
    rw [e1]; rw [le_div_iff₀ (by positivity)] at hsmall; linarith)
  rw [e1] at hres
  refine ⟨hres.1, fun x hx1 hx2 hx3 i => ?_⟩
  have := hres.2 x hx1 hx2 hx3 i
  rw [mul_assoc L]; exact this

/-- **Supplement Theorem S4.2, the displayed bound.** `C` is the class of the theorem: a compact set of increasing
rescaled rates in `[-1, 1]` with gaps at least `γ`, weights in `[ω_min, ω_max]`, `ω_min > 0`. There are `c₀, C > 0`,
depending only on the class and on `(a, κ)`, such that with `ε_N = √v N^{-1/2} Δ^{-(2K-1)} ≤ c₀/√(log(4K/β))` Prony's
method recovers every weight and every rescaled rate to `C √(log(4K/β)) ε_N` with probability at least `1 - β`. -/
theorem supp_S4_2_bound {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (a κ : ℝ) (hκ : 0 < κ) :
    ∃ c₀ > 0, ∃ Cst > 0, ∀ rc Δ : ℝ, 0 < Δ → Δ < rc → rc+Δ < 1 → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0) (β : ℝ), 0 < N → ((2*K:ℕ):ℕ∞) < T → 0 < v → 0 < β →
      β < 1 → Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹ ≤ c₀/Real.sqrt (Real.log (4*K/β)) →
      (resetRecord N T (resetResponse a κ ω fun i => rc+Δ*s i) v).real {y | ¬ ∀ i,
        |(pronyFit K a κ rc Δ y).2 i-ω i| ≤
          Cst*Real.sqrt (Real.log (4*K/β))*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹) ∧
        |(pronyFit K a κ rc Δ y).1 i-s i| ≤
          Cst*Real.sqrt (Real.log (4*K/β))*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹)} ≤ β := by
  obtain ⟨c₁, hc₁, L, hL, hdet⟩ := prony_from_taps C a κ hκ.ne'
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨min (c₁/Real.sqrt 2) (1/Real.sqrt 2), by positivity, L*Real.sqrt 2, by positivity, ?_⟩
  intro rc Δ hΔ h0 h1 s hs ω hω N T v β hN hT hv hβ hβ1 hεN
  have hrc0 : 0 < rc := hΔ.trans h0
  have hΔ1 : Δ ≤ 1 := by linarith
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlg : 0 < Real.log (4*K/β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith)
  set lam := Real.sqrt (Real.log (4*K/β)) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hlg
  set D := Δ^(2*K-1) with hD
  have hD0 : 0 < D := pow_pos hΔ _
  have hDinv : 1 ≤ D⁻¹ := (one_le_inv₀ hD0).mpr (pow_le_one₀ hΔ.le hΔ1)
  set e := Real.sqrt 2*lam*Real.sqrt v/Real.sqrt N with he
  have he0 : 0 ≤ e := by positivity
  set εN := Real.sqrt v/Real.sqrt N*D⁻¹ with hεNd
  rw [le_div_iff₀ hlam0] at hεN
  have e1 : e*D⁻¹ = Real.sqrt 2*(εN*lam) := by rw [he, hεNd]; ring
  have he1 : e ≤ 1 := by
    calc e ≤ e*D⁻¹ := le_mul_of_one_le_right he0 hDinv
      _ ≤ Real.sqrt 2*(1/Real.sqrt 2) := by rw [e1]; gcongr; exact hεN.trans (min_le_right _ _)
      _ = 1 := by field_simp
  have hsm : e*D⁻¹ ≤ c₁ := by
    calc e*D⁻¹ ≤ Real.sqrt 2*(c₁/Real.sqrt 2) := by rw [e1]; gcongr; exact hεN.trans (min_le_left _ _)
      _ = c₁ := by field_simp
  refine (measureReal_mono ?_).trans (tap_errors N hN T (resetResponse a κ ω fun i => rc+Δ*s i) v hv K hK hT β hβ hβ1)
  intro y hy
  by_contra hgood
  refine hy fun i => ?_
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hgood
  have hrec := hdet rc Δ (by rw [abs_of_pos hrc0]; linarith) hΔ (by rw [abs_of_pos hrc0]; linarith) s hs ω hω
    (fun i => by nlinarith [(abs_le.mp (C.box s hs i)).2]) (fun t => if t = 0 then κ else tapMean y t) e he0 he1
    (fun t ht => by
      split_ifs with h0t
      · rw [h0t, resetResponse_zero, sub_self, abs_zero]; exact he0
      · exact (hgood t (Finset.mem_Icc.mpr ⟨by omega, ht⟩)).le) hsm
  have h2 := pronyEstimate_close hrec i
  have e2 : L*Real.sqrt 2*lam*εN = L*(e*D⁻¹) := by rw [e1]; ring
  rw [e2]
  exact ⟨h2.2, h2.1⟩

/-- The printed sample size gives the printed condition on `ε_N`, and any fixed accuracy. -/
theorem epsN_small {K : ℕ} (hK : 1 ≤ K) {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 < M) {N : ℕ} {v : ℝ≥0}
    (h : M^2*v*(Δ^(4*K-2))⁻¹ ≤ N) (hN : 0 < N) : M*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹) ≤ 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hv' : (0:ℝ) ≤ v := v.2
  have h1 : (M*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹))^2 ≤ 1^2 := by
    have e1 : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
    rw [mul_pow, mul_pow, div_pow, inv_pow, e1, Real.sq_sqrt hv', Real.sq_sqrt hN'.le, one_pow,
      show M^2*((v:ℝ)/N*(Δ^(4*K-2))⁻¹) = M^2*v*(Δ^(4*K-2))⁻¹/N by ring]
    exact (div_le_one hN').mpr h
  exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp h1

/-- **Theorem 6.1(iii) and the sample size of Theorem S4.2.** For every accuracy `ε` and confidence `1 - β` there is
`C'`, depending only on the class, `(a, κ)`, `ε` and `β`, such that `N ≥ C' v Δ^{-(4K-2)}` reset experiments recover
every rescaled offset `s_i = (r_i - r_c)/Δ` and every weight to accuracy `ε` with probability at least `1 - β`. -/
theorem main_6_1_iii {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (a κ ε β : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (hβ : 0 < β)
    (hβ1 : β < 1) : ∃ C' > 0, ∀ rc Δ : ℝ, 0 < Δ → Δ < rc → rc+Δ < 1 → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc C.ωmin C.ωmax) → ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), ((2*K:ℕ):ℕ∞) < T → 0 < v →
      C'*v*(Δ^(4*K-2))⁻¹ ≤ N → (resetRecord N T (resetResponse a κ ω fun i => rc+Δ*s i) v).real {y | ¬ ∀ i,
        |(pronyFit K a κ rc Δ y).1 i-s i| ≤ ε ∧ |(pronyFit K a κ rc Δ y).2 i-ω i| ≤ ε} ≤ β := by
  obtain ⟨c₀, hc₀, Cst, hCst, h⟩ := supp_S4_2_bound hK C a κ hκ
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlam0 : 0 < Real.sqrt (Real.log (4*K/β)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith))
  set lam := Real.sqrt (Real.log (4*K/β))
  set M := max (lam/c₀) (Cst*lam/ε) with hM
  have hM0 : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨M^2, by positivity, fun rc Δ hΔ h0 h1 s hs ω hω N T v hT hv hN => ?_⟩
  have hv' : (0:ℝ) < v := hv
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have h2 := epsN_small hK hΔ hM0 hN hN0
  set εN := Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹
  have hεN0 : 0 ≤ εN := by positivity
  have h3 : lam/c₀*εN ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hεN0).trans h2
  have h4 : Cst*lam/ε*εN ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hεN0).trans h2
  have h5 : εN ≤ c₀/lam := by
    rw [le_div_iff₀ hlam0]; rw [div_mul_eq_mul_div, div_le_one hc₀] at h3; linarith
  have h6 : Cst*lam*εN ≤ ε := by rwa [div_mul_eq_mul_div, div_le_one hε] at h4
  refine (measureReal_mono ?_).trans (h rc Δ hΔ h0 h1 s hs ω hω N T v β hN0 hT hv hβ hβ1 h5)
  intro y hy hcon
  exact hy fun i => ⟨(hcon i).2.trans h6, (hcon i).1.trans h6⟩

/-- **Estimation is at least as hard as testing.** If two loss events cover the sample space, the events `E₁` under the
first economy and `E₂` under the second cannot both have small probability with fewer experiments. The sets need not be
measurable. -/
theorem cover_test {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] {p : Prop}
    {α β : ℝ} (h : ∀ A, MeasurableSet A → P.real A ≤ α → Q.real Aᶜ ≤ β → p) {E₁ E₂ : Set X} (hE : E₁ ∪ E₂ = univ)
    (h1 : P.real E₁ ≤ α) (h2 : Q.real E₂ ≤ β) : p := by
  refine h (toMeasurable P E₁) (measurableSet_toMeasurable _ _) ?_ ((measureReal_mono fun x hx => ?_).trans h2)
  · rw [measureReal_def, measure_toMeasurable]; exact h1
  · have h3 : x ∈ E₁ ∪ E₂ := hE ▸ mem_univ x
    exact h3.resolve_left fun h4 => hx (subset_toMeasurable _ _ h4)

end Paper1Revision95A
