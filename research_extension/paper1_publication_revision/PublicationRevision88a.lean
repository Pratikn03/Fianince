import PublicationRevision85

/-!
# Paper 1, Revision 88a: the covariance of a causal filter determines the filter

`φ` is an absolutely summable sequence of autoregressive coefficients (any signs) and `ψ` its absolutely summable
impulse response, `ψ 0 = 1`, `ψ (j+1) = ∑ k ≤ j, φ k ψ (j-k)`.

* `covariance_backward`, `covariance_forward`: the two Yule-Walker identities at every integer lag.
* `taps_identified`: equal covariance sequences with positive innovation variances have equal innovation variances,
  coefficients and impulse responses. No bound on the sum of the coefficients is used.
* `section_posSemidef`: every finite section of the covariance sequence is positive semidefinite.
* `bounded_ar_unique_summable`: uniqueness of bounded solutions without a contraction bound.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision88

open Paper1Revision27 Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision33 Paper1Revision82

/-- The autoregressive coefficients `φ` and the impulse response `ψ` of a causal, invertible filter: both absolutely
summable, no restriction on signs or on the size of the sum. -/
structure CausalPair (φ ψ : ℕ → ℝ) : Prop where
  summable : Summable (fun j => ‖φ j‖)
  response : Summable (fun j => ‖ψ j‖)
  zero : ψ 0 = 1
  step : ∀ j, ψ (j+1) = ∑ i ∈ Finset.range (j+1), φ i*ψ (j-i)

theorem causalImpulse_norm_le (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (h : ℤ) :
    ‖causalImpulse ψ h‖ ≤ ∑' j, ‖ψ j‖ := by
  unfold causalImpulse
  split
  · exact hψ.le_tsum _ (fun _ _ => norm_nonneg _)
  · simpa using tsum_nonneg fun j => norm_nonneg (ψ j)

/-- The covariance as a filter of the reflected impulse response. -/
theorem covariance_as_filter (ψ : ℕ → ℝ) (σ : ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (h : ℤ) :
    innovationCovariance ψ σ h = ∑' j : ℕ, ψ j • (σ*causalImpulse ψ (-(-h-(j:ℤ)))) := by
  rw [innovation_covariance_overlap ψ σ hψ]
  refine tsum_congr fun j => ?_
  rw [smul_eq_mul, show -(-h-(j:ℤ)) = (j:ℤ)+h by ring]; ring

/-- `γ(h) = σ ψ(h) + ∑ φ_k γ(h+1+k)` for every integer lag `h`, with `ψ` extended by zero. -/
theorem covariance_backward {φ ψ : ℕ → ℝ} (σ : ℝ) (hp : CausalPair φ ψ) (h : ℤ) :
    innovationCovariance ψ σ h =
      σ*causalImpulse ψ h + ∑' k : ℕ, φ k*innovationCovariance ψ σ (h+1+(k:ℤ)) := by
  have hK (t : ℤ) : ‖σ*causalImpulse ψ (-t)‖ ≤ ‖σ‖*(∑' j, ‖ψ j‖) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (causalImpulse_norm_le ψ hp.response _) (norm_nonneg _)
  have key := filter_solves_ar φ ψ hp.summable hp.response hp.zero hp.step (fun t => σ*causalImpulse ψ (-t)) _ hK (-h)
  rw [← covariance_as_filter ψ σ hp.response h, neg_neg] at key
  rw [key]
  congr 1
  refine tsum_congr fun k => ?_
  rw [covariance_as_filter ψ σ hp.response, smul_eq_mul]
  congr 1
  refine tsum_congr fun j => ?_
  congr 3; ring

/-- `γ(h) = σ ψ(-h) + ∑ φ_k γ(h-1-k)` for every integer lag `h`. -/
theorem covariance_forward {φ ψ : ℕ → ℝ} (σ : ℝ) (hp : CausalPair φ ψ) (h : ℤ) :
    innovationCovariance ψ σ h =
      σ*causalImpulse ψ (-h) + ∑' k : ℕ, φ k*innovationCovariance ψ σ (h-1-(k:ℤ)) := by
  rw [← innovation_covariance_even ψ σ hp.response h, covariance_backward σ hp (-h)]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← innovation_covariance_even ψ σ hp.response (h-1-(k:ℤ))]
  congr 2; ring

theorem causalImpulse_neg (ψ : ℕ → ℝ) (h : ℤ) (hh : h < 0) : causalImpulse ψ h = 0 := by
  simp [causalImpulse, not_le.mpr hh]

theorem causalImpulse_nat (ψ : ℕ → ℝ) (n : ℕ) : causalImpulse ψ (n:ℤ) = ψ n := by simp [causalImpulse]

/-- **The covariance sequence determines the innovation variance, the autoregressive coefficients and the impulse
response.** -/
theorem taps_identified {φ ψ φ' ψ' : ℕ → ℝ} {σ σ' : ℝ} (hp : CausalPair φ ψ) (hp' : CausalPair φ' ψ')
    (hσ' : 0 < σ') (hγ : ∀ h, innovationCovariance ψ σ h = innovationCovariance ψ' σ' h) :
    σ = σ' ∧ φ = φ' ∧ ψ = ψ' := by
  set γ := innovationCovariance ψ σ with hγd
  obtain ⟨G, hG⟩ : ∃ G, ∀ h, ‖γ h‖ ≤ G := by
    have hs := innovation_covariance_summable ψ σ hp.response
    exact ⟨_, fun h => hs.le_tsum h (fun _ _ => norm_nonneg _)⟩
  have hf (h : ℤ) : γ h - ∑' k : ℕ, φ k*γ (h-1-(k:ℤ)) = σ*causalImpulse ψ (-h) := by
    rw [hγd, covariance_forward σ hp h]; ring_nf
  have hb (h : ℤ) : γ h - ∑' k : ℕ, φ' k*γ (h+1+(k:ℤ)) = σ'*causalImpulse ψ' h := by
    have := covariance_backward σ' hp' h
    simp only [← hγ] at this
    linarith
  have sφ (g : ℕ → ℤ) : Summable (fun k : ℕ => φ k*γ (g k)) :=
    (hp.summable.mul_right G).of_norm_bounded fun k => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)
  have sφ' (g : ℕ → ℤ) : Summable (fun k : ℕ => φ' k*γ (g k)) :=
    (hp'.summable.mul_right G).of_norm_bounded fun k => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)
  -- the two one-sided filters commute
  have hcomm (h : ℤ) : σ*causalImpulse ψ (-h) - ∑' k : ℕ, φ' k*(σ*causalImpulse ψ (-(h+1+(k:ℤ)))) =
      σ'*causalImpulse ψ' h - ∑' j : ℕ, φ j*(σ'*causalImpulse ψ' (h-1-(j:ℤ))) := by
    let F : ℕ → ℕ → ℝ := fun k j => φ' k*(φ j*γ (h+(k:ℤ)-(j:ℤ)))
    have hF : Summable (Function.uncurry F) := by
      refine ((hp'.summable.mul_of_nonneg hp.summable (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).mul_right G).of_norm_bounded fun p => ?_
      change ‖φ' p.1*(φ p.2*γ _)‖ ≤ _
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)) (norm_nonneg _)
    have e1 : (∑' k : ℕ, φ' k*(σ*causalImpulse ψ (-(h+1+(k:ℤ))))) =
        (∑' k : ℕ, φ' k*γ (h+1+(k:ℤ))) - ∑' k : ℕ, ∑' j : ℕ, F k j := by
      rw [← (sφ' fun k => h+1+(k:ℤ)).tsum_sub (show Summable (fun k => ∑' j, F k j) from hF.prod)]
      refine tsum_congr fun k => ?_
      rw [← hf, mul_sub, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun j => ?_
      simp only [F]; congr 3; ring
    have e2 : (∑' j : ℕ, φ j*(σ'*causalImpulse ψ' (h-1-(j:ℤ)))) =
        (∑' j : ℕ, φ j*γ (h-1-(j:ℤ))) - ∑' j : ℕ, ∑' k : ℕ, F k j := by
      rw [← (sφ fun j => h-1-(j:ℤ)).tsum_sub (show Summable (fun j => ∑' k, F k j) from hF.prod_symm.prod)]
      refine tsum_congr fun j => ?_
      rw [← hb, mul_sub, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun k => ?_
      simp only [F]
      rw [show h-1-(j:ℤ)+1+(k:ℤ) = h+(k:ℤ)-(j:ℤ) by ring]; ring
    rw [e1, e2, ← hf, ← hb, hF.tsum_comm]; ring
  have h0 := hcomm 0
  have hz1 (k : ℕ) : causalImpulse ψ (-((0:ℤ)+1+(k:ℤ))) = 0 := causalImpulse_neg _ _ (by omega)
  have hz2 (k : ℕ) : causalImpulse ψ' ((0:ℤ)-1-(k:ℤ)) = 0 := causalImpulse_neg _ _ (by omega)
  have hσ : σ = σ' := by
    simp only [hz1, hz2, mul_zero, tsum_zero, sub_zero, neg_zero] at h0
    simpa [causalImpulse, hp.zero, hp'.zero] using h0
  have hstep (n : ℕ) : ψ' (n+1) = ∑ j ∈ Finset.range (n+1), φ j*ψ' (n-j) := by
    have h1 := hcomm ((n+1 : ℕ):ℤ)
    have hz (k : ℕ) : causalImpulse ψ (-(((n+1 : ℕ):ℤ)+1+(k:ℤ))) = 0 := causalImpulse_neg _ _ (by omega)
    rw [causalImpulse_neg ψ (-((n+1 : ℕ):ℤ)) (by omega), causalImpulse_nat] at h1
    simp only [hz, mul_zero, tsum_zero, sub_zero] at h1
    rw [tsum_eq_sum (s := Finset.range (n+1)) (fun j hj => by
      have : n+1 ≤ j := by simpa using hj
      rw [causalImpulse_neg _ _ (by push_cast; omega)]; ring)] at h1
    have h2 : σ'*ψ' (n+1) = σ'*∑ j ∈ Finset.range (n+1), φ j*ψ' (n-j) := by
      rw [eq_of_sub_eq_zero h1.symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≤ n := by have := Finset.mem_range.mp hj; omega
      rw [show ((n+1 : ℕ):ℤ)-1-(j:ℤ) = ((n-j : ℕ):ℤ) by omega, causalImpulse_nat]; ring
    exact mul_left_cancel₀ hσ'.ne' h2
  have hφ : φ = φ' := by
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := (hstep n).symm.trans (hp'.step n)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hp'.zero, mul_one, mul_one,
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]] at h1
      exact add_left_cancel h1
  refine ⟨hσ, hφ, ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hp.zero, hp'.zero]
    | succ n =>
      rw [hp.step, hp'.step, hφ]
      exact Finset.sum_congr rfl fun j hj => by rw [ih (n-j) (by omega)]

/-- Every finite section of the covariance sequence of a summable filter is positive semidefinite. -/
theorem section_posSemidef (ψ : ℕ → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (hψ : Summable (fun j => ‖ψ j‖)) (n : ℕ) :
    (covarianceSection n (innovationCovariance ψ σ)).PosSemidef := by
  have : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  let a : C(AddCircle (1:ℝ), ℝ) :=
    ⟨fun x => (covarianceFourier 1 (innovationCovariance ψ σ) x).re, by fun_prop⟩
  have hval (x : AddCircle (1:ℝ)) : a x = σ*‖∑' j : ℕ, (ψ j : ℂ)*fourier (j : ℤ) x‖^2 := by
    change (covarianceFourier 1 (innovationCovariance ψ σ) x).re = _
    rw [innovation_covariance_fourier ψ σ hψ]
    norm_cast
  have ha (x : AddCircle (1:ℝ)) : covarianceFourier 1 (innovationCovariance ψ σ) x = (a x : ℂ) := by
    rw [hval, innovation_covariance_fourier ψ σ hψ]; push_cast; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, covarianceSection, star_trivial]
    rw [← innovation_covariance_even ψ σ hψ]; congr 1; ring
  · have h := (covariance_quadratic_spectral_bounds (innovationCovariance ψ σ)
      (innovation_covariance_summable ψ σ hψ) a ha 0 ‖a‖ (fun x => ⟨by rw [hval]; positivity,
        (le_abs_self _).trans (a.norm_coe_le_norm x)⟩) v).1
    simpa using h

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A bounded solution of the homogeneous autoregression is zero when the impulse response is summable. -/
theorem homogeneous_zero_of_summable {φ ψ : ℕ → ℝ} (hp : CausalPair φ ψ) (d : ℤ → E) (C : ℝ)
    (hC : ∀ t, ‖d t‖ ≤ C) (hd : ∀ t, d t = ∑' k : ℕ, φ k • d (t-1-(k:ℤ))) (t : ℤ) : d t = 0 := by
  have key := filter_solves_ar φ ψ hp.summable hp.response hp.zero hp.step d C hC t
  let F : ℕ → ℕ → E := fun k j => φ k • (ψ j • d (t-1-(k:ℤ)-(j:ℤ)))
  have hF : Summable (Function.uncurry F) := by
    refine ((hp.summable.mul_of_nonneg hp.response (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).mul_right C).of_norm_bounded fun p => ?_
    change ‖φ p.1 • (ψ p.2 • d _)‖ ≤ _
    rw [norm_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (norm_nonneg _)
  have h1 : (∑' k : ℕ, φ k • ∑' j : ℕ, ψ j • d (t-1-(k:ℤ)-(j:ℤ))) = ∑' j : ℕ, ψ j • d (t-(j:ℤ)) := by
    have e1 (k : ℕ) : φ k • ∑' j : ℕ, ψ j • d (t-1-(k:ℤ)-(j:ℤ)) = ∑' j : ℕ, F k j :=
      ((filter_summable ψ hp.response d C hC _).tsum_const_smul _).symm
    simp_rw [e1]
    rw [← hF.tsum_comm]
    refine tsum_congr fun j => ?_
    rw [hd (t-(j:ℤ)), ← (filter_summable φ hp.summable d C hC _).tsum_const_smul]
    refine tsum_congr fun k => ?_
    simp only [F]
    rw [smul_comm, show t-1-(k:ℤ)-(j:ℤ) = t-(j:ℤ)-1-(k:ℤ) by ring]
  rw [h1] at key
  exact add_eq_right.mp key.symm

/-- **Uniqueness without a contraction bound.** A bounded solution of the autoregression is the causal filter of its
innovations. -/
theorem bounded_ar_unique_summable {φ ψ : ℕ → ℝ} (hp : CausalPair φ ψ) (C K : ℝ) (e x : ℤ → E)
    (hK : ∀ t, ‖e t‖ ≤ K) (hC : ∀ t, ‖x t‖ ≤ C) (hx : ∀ t, x t = e t + ∑' k : ℕ, φ k • x (t-1-(k:ℤ))) (t : ℤ) :
    x t = ∑' j : ℕ, ψ j • e (t-(j:ℤ)) := by
  let X : ℤ → E := fun t => ∑' j : ℕ, ψ j • e (t-(j:ℤ))
  have hXb (t : ℤ) : ‖X t‖ ≤ (∑' j, ‖ψ j‖)*K := filter_bounded ψ hp.response e K hK t
  have hsx (z : ℤ → E) (B : ℝ) (hB : ∀ t, ‖z t‖ ≤ B) (t : ℤ) :
      Summable (fun k : ℕ => φ k • z (t-1-(k:ℤ))) := filter_summable φ hp.summable z B hB (t-1)
  have hd := homogeneous_zero_of_summable hp (fun t => x t - X t) (C+(∑' j, ‖ψ j‖)*K)
    (fun t => (norm_sub_le _ _).trans (add_le_add (hC t) (hXb t))) (fun t => by
      have hX : X t = e t + ∑' k : ℕ, φ k • X (t-1-(k:ℤ)) :=
        filter_solves_ar φ ψ hp.summable hp.response hp.zero hp.step e K hK t
      rw [hx t, hX, add_sub_add_left_eq_sub, ← (hsx x C hC t).tsum_sub (hsx X _ hXb t)]
      exact tsum_congr fun k => (smul_sub _ _ _).symm)
  exact sub_eq_zero.mp (hd t)

end Linear

end Paper1Revision88
