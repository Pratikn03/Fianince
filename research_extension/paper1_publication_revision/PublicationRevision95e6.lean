import PublicationRevision85
import PublicationRevision91b

/-!
# Paper 1, revision 95e, part 6: endogenous pricing at a maintained dealer rule (Proposition T3.1
`prop:endogenous_kappa`)

`Γ_M(κ)` is a covariance record at fixed impact on a common admissible interval `I`, `𝒦` a dealer rule, and an impact
is a fixed point `κ = 𝒦(Γ_M(κ))`.

* `appendix_T3_1_i`: part (i) as printed, for an arbitrary type of covariance records and any solution concept.
* `modelCovariance`, `modelCovariance_is_covariance`, `appendix_T3_1_i_model`: in the closed loop of the paper the first
  hypothesis of (i) holds. Equal merged measures give the same autocovariances at every impact, whatever the number of
  groups.
* `selection_matters`: one map with two impacts; without uniqueness or a common selection the impacts can differ.
* `appendix_T3_1_ii`, `appendix_T3_1_ii_order`: the bound and the order `(Δη)^{2K-1}`.
* `appendix_T3_1_ii_threshold`: with a threshold rule the covariance discrepancy is `(Δη)^{2K-1}` and the impacts stay
  one unit apart.

No existence of a fixed point is claimed, as in the printed text. The dealer rule is an assumption.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set MeasureTheory ProbabilityTheory CurrentMM Paper1Revision27 Paper1Revision31 Paper1Revision41
  Paper1Revision84 Paper1Revision85 Paper1Revision91
open scoped BigOperators NNReal

/-- An impact: a fixed point of the dealer rule composed with the covariance map on `I`. -/
def IsImpact {Rec : Type*} {I : Set ℝ} (Γ : I → Rec) (𝒦 : Rec → ℝ) (κ : I) : Prop := (κ : ℝ) = 𝒦 (Γ κ)

/-- **T3.1(i).** If equal merged measures give the same covariance map, then for two economies with equal merged
measures: they have the same impacts; if the impact is unique the two are equal; and any selection rule that depends
only on the map selects the same impact in both. -/
theorem appendix_T3_1_i {Econ Meas Rec : Type*} {I : Set ℝ} (merged : Econ → Meas) (Γ : Econ → I → Rec) (𝒦 : Rec → ℝ)
    (hΓ : ∀ A B, merged A = merged B → Γ A = Γ B) {A B : Econ} (h : merged A = merged B) :
    (∀ κ, IsImpact (Γ A) 𝒦 κ ↔ IsImpact (Γ B) 𝒦 κ) ∧
    ((∃! κ, IsImpact (Γ A) 𝒦 κ) → ∀ κA κB, IsImpact (Γ A) 𝒦 κA → IsImpact (Γ B) 𝒦 κB → κA = κB) ∧
    ∀ select : (I → Rec) → I, select (Γ A) = select (Γ B) := by
  rw [hΓ A B h]
  exact ⟨fun _ => Iff.rfl, fun hu κA κB hA hB => hu.unique hA hB, fun _ => rfl⟩

/-- The autocovariances of the stationary price deviation of a finite population at impact `κ` (news variance `σ`). -/
noncomputable def modelCovariance {K : ℕ} (a σ : ℝ) (q rate : Fin K → ℝ) (κ : ℝ) : ℤ → ℝ :=
  innovationCovariance (cohortFilter a κ q rate) σ

/-- `modelCovariance` is what it says: at a stable economy every record of every stationary solution of the closed loop
with Gaussian news is centered normal with these autocovariances. -/
theorem modelCovariance_is_covariance {K : ℕ} (a κ K1 S b : ℝ) (hκ : 0 < κ) (q rate : Fin K → ℝ)
    (hK1 : ∀ N, ∑ j ∈ Finset.range N, |cohortKernel q rate j| ≤ K1) (hS : |a|+κ*K1 ≤ S) (hS1 : S < 1)
    (hb1 : b < 1) (hr : ∀ i, 1-rate i ∈ Icc 0 b) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {e x : ℤ → Ω → ℝ} {y : Fin K → ℤ → Ω → ℝ}
    (h : StationaryLoop P Finset.univ q rate a κ e x y) {σ : ℝ≥0} (hσ : 0 < σ) (he : GaussianShocks P e σ)
    (n : ℕ) (offset : ℤ) : P.map (errorRecord x n offset) =
      multivariateGaussian 0 (covarianceSection n (modelCovariance a σ q rate κ)) :=
  stationaryLoop_record_law a κ K1 S b hκ q rate hK1 hS hS1 hb1 hr P h hσ he n offset

/-- **The hypothesis of T3.1(i) holds in the model.** Equal merged measures `∑ q_i η_i δ_{1-η_i}` give the same
autocovariances at every impact, whatever the numbers of groups. -/
theorem modelCovariance_merged {K K' : ℕ} (a σ : ℝ) (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ)
    (h : mergedMeasure (fun i => q i*rate i) (fun i => 1-rate i) =
      mergedMeasure (fun i => q' i*rate' i) (fun i => 1-rate' i)) :
    modelCovariance a σ q rate = modelCovariance a σ q' rate' := by
  have hk : ∀ m, cohortKernel q rate m = cohortKernel q' rate' m := (mergedMeasure_eq_iff_kernel _ _ _ _).mp h
  funext κ
  unfold modelCovariance
  congr 1
  funext j
  unfold cohortFilter
  rw [p1_thm_merged_model_converse a κ q rate q' rate' hk j]

/-- **T3.1(i) in the model**, for any dealer rule that reads the autocovariances. -/
theorem appendix_T3_1_i_model {K K' : ℕ} (a σ : ℝ) (I : Set ℝ) (𝒦 : (ℤ → ℝ) → ℝ) (q rate : Fin K → ℝ)
    (q' rate' : Fin K' → ℝ) (h : mergedMeasure (fun i => q i*rate i) (fun i => 1-rate i) =
      mergedMeasure (fun i => q' i*rate' i) (fun i => 1-rate' i)) :
    ((∃! κ : I, IsImpact (fun κ : I => modelCovariance a σ q rate κ) 𝒦 κ) → ∀ κA κB : I,
      IsImpact (fun κ : I => modelCovariance a σ q rate κ) 𝒦 κA →
      IsImpact (fun κ : I => modelCovariance a σ q' rate' κ) 𝒦 κB → κA = κB) ∧
    ∀ select : (I → ℤ → ℝ) → I, select (fun κ : I => modelCovariance a σ q rate κ) =
      select (fun κ : I => modelCovariance a σ q' rate' κ) := by
  rw [modelCovariance_merged a σ q rate q' rate' h]
  exact ⟨fun hu κA κB hA hB => hu.unique hA hB, fun _ => rfl⟩

/-- Uniqueness or a common selection cannot be dropped: the same covariance map and dealer rule can have two impacts. -/
theorem selection_matters : ∃ (Γ : Icc (0:ℝ) 1 → ℝ) (𝒦 : ℝ → ℝ) (κA κB : Icc (0:ℝ) 1),
    IsImpact Γ 𝒦 κA ∧ IsImpact Γ 𝒦 κB ∧ κA ≠ κB :=
  ⟨fun κ => κ, id, ⟨0, by simp⟩, ⟨1, by simp⟩, rfl, rfl, fun h => by simp at h⟩

/-- **T3.1(ii), the bound `|κ_A - κ_B| ≤ L_K ε/(1 - L_K L_Γ)`** for any two existing fixed points. The dealer rule is
`L_K`-Lipschitz on a set `D` of records that contains the values of both maps. -/
theorem appendix_T3_1_ii {Rec : Type*} [SeminormedAddCommGroup Rec] {I : Set ℝ} {D : Set Rec} {𝒦 : Rec → ℝ}
    {ΓA ΓB : ℝ → Rec} {LK LG : ℝ≥0} {ε : ℝ} (h𝒦 : LipschitzOnWith LK 𝒦 D) (hA : LipschitzOnWith LG ΓA I)
    (hAD : MapsTo ΓA I D) (hBD : MapsTo ΓB I D) (hL : (LK:ℝ)*LG < 1) (hε : ∀ κ ∈ I, ‖ΓA κ-ΓB κ‖ ≤ ε) {κA κB : ℝ}
    (hκA : κA ∈ I) (hκB : κB ∈ I) (hfA : κA = 𝒦 (ΓA κA)) (hfB : κB = 𝒦 (ΓB κB)) :
    |κA-κB| ≤ LK*ε/(1-LK*LG) := by
  have h1 : |κA-κB| ≤ LK*‖ΓA κA-ΓB κB‖ := by
    have := h𝒦.dist_le_mul _ (hAD hκA) _ (hBD hκB)
    rwa [← hfA, ← hfB, Real.dist_eq, dist_eq_norm] at this
  have h2 : ‖ΓA κA-ΓA κB‖ ≤ LG*|κA-κB| := by
    have := hA.dist_le_mul _ hκA _ hκB
    rwa [dist_eq_norm, Real.dist_eq] at this
  have h3 : ‖ΓA κA-ΓB κB‖ ≤ LG*|κA-κB|+ε := by
    have := norm_sub_le_norm_sub_add_norm_sub (ΓA κA) (ΓA κB) (ΓB κB)
    linarith [hε κB hκB]
  have h4 := mul_le_mul_of_nonneg_left h3 LK.coe_nonneg
  have h5 : (0:ℝ) < 1-LK*LG := by linarith
  rw [le_div_iff₀ h5]
  nlinarith

/-- **T3.1(ii), the order is preserved.** With `L_K`, `L_Γ` and `C` fixed there is one constant `C'` such that a
covariance discrepancy of at most `C (Δη)^{2K-1}` gives impacts within `C' (Δη)^{2K-1}`, for all spacings, intervals,
rules and maps. -/
theorem appendix_T3_1_ii_order (LK LG : ℝ≥0) (hL : (LK:ℝ)*LG < 1) (C : ℝ) : ∃ C' : ℝ,
    ∀ (K : ℕ) {Rec : Type*} [SeminormedAddCommGroup Rec] (I : Set ℝ) (D : Set Rec) (𝒦 : Rec → ℝ) (ΓA ΓB : ℝ → Rec)
      (Δ κA κB : ℝ), LipschitzOnWith LK 𝒦 D → LipschitzOnWith LG ΓA I → LipschitzOnWith LG ΓB I → MapsTo ΓA I D →
      MapsTo ΓB I D → (∀ κ ∈ I, ‖ΓA κ-ΓB κ‖ ≤ C*Δ^(2*K-1)) → κA ∈ I → κB ∈ I → κA = 𝒦 (ΓA κA) → κB = 𝒦 (ΓB κB) →
      |κA-κB| ≤ C'*Δ^(2*K-1) := by
  refine ⟨LK*C/(1-LK*LG), ?_⟩
  intro K Rec _ I D 𝒦 ΓA ΓB Δ κA κB h1 h2 _ h4 h5 h6 h7 h8 h9 h10
  refine (appendix_T3_1_ii h1 h2 h4 h5 hL h6 h7 h8 h9 h10).trans (le_of_eq ?_)
  ring

/-- **T3.1(ii), the order can be lost without these conditions.** A threshold rule on variances, `𝒦(v) = 1` for `v ≤
1` and `2` above, and records that do not depend on impact and differ by exactly `(Δη)^{2K-1}`: each economy has one
impact, the impacts are `1` and `2` at every spacing, and no multiple of `(Δη)^{2K-1}` bounds their distance. -/
theorem appendix_T3_1_ii_threshold (K : ℕ) (hK : 1 ≤ K) :
    ∃ (𝒦 : ℝ → ℝ) (ΓA ΓB : ℝ → ℝ → ℝ), (∀ Δ, LipschitzWith 0 (ΓA Δ) ∧ LipschitzWith 0 (ΓB Δ)) ∧
      (∀ Δ, 0 < Δ → (∀ κ, 0 < ΓA Δ κ ∧ 0 < ΓB Δ κ ∧ |ΓA Δ κ-ΓB Δ κ| = Δ^(2*K-1)) ∧
        (∀ κ, κ = 𝒦 (ΓA Δ κ) ↔ κ = 1) ∧ ∀ κ, κ = 𝒦 (ΓB Δ κ) ↔ κ = 2) ∧
      ¬ ∃ C' : ℝ, ∀ Δ, 0 < Δ → ∀ κA κB, κA = 𝒦 (ΓA Δ κA) → κB = 𝒦 (ΓB Δ κB) → |κA-κB| ≤ C'*Δ^(2*K-1) := by
  set 𝒦 : ℝ → ℝ := fun v => if v ≤ 1 then 1 else 2 with h𝒦
  set ΓA : ℝ → ℝ → ℝ := fun _ _ => 1
  set ΓB : ℝ → ℝ → ℝ := fun Δ _ => 1+Δ^(2*K-1)
  have hA (Δ κ : ℝ) : 𝒦 (ΓA Δ κ) = 1 := ite_eq_left le_rfl
  have hB {Δ : ℝ} (hΔ : 0 < Δ) (κ : ℝ) : 𝒦 (ΓB Δ κ) = 2 := by
    have := pow_pos hΔ (2*K-1)
    exact ite_eq_right (by simp only [ΓB, not_le]; linarith)
  refine ⟨𝒦, ΓA, ΓB, fun Δ => ⟨LipschitzWith.const _, LipschitzWith.const _⟩, fun Δ hΔ => ⟨fun κ => ?_, fun κ => ?_,
    fun κ => ?_⟩, ?_⟩
  · have := pow_pos hΔ (2*K-1)
    refine ⟨one_pos, by simp only [ΓB]; linarith, ?_⟩
    simp only [ΓA, ΓB]
    rw [show (1:ℝ)-(1+Δ^(2*K-1)) = -Δ^(2*K-1) by ring, abs_neg, abs_of_pos this]
  · rw [hA Δ κ]
  · rw [hB hΔ κ]
  · rintro ⟨C', hC⟩
    have hlim : Tendsto (fun Δ : ℝ => C'*Δ^(2*K-1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun Δ : ℝ => C'*Δ^(2*K-1) := by fun_prop
      have h0 := hc.tendsto 0
      rw [zero_pow (by omega), mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨Δ, hlt, hΔ⟩ := ((hlim.eventually (eventually_lt_nhds one_pos)).and self_mem_nhdsWithin).exists
    have := hC Δ hΔ 1 2 (hA Δ 1).symm (hB hΔ 2).symm
    norm_num at this
    linarith

end Paper1Revision95E
