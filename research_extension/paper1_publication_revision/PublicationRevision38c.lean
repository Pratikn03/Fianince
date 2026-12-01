import PublicationRevision38b

/-!
# Paper 1, Revision 38c: roots, budget identity and Gaussian divergence for 7.4(ii)

`Q`, its strict derivative, the plus-population root, the causal inverse filter, and the
finite-record Gaussian divergence and two-point bound for stable pricing-error records.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open Matrix
open Paper1Revision27 Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32
  Paper1Revision33

namespace Paper1Revision38


/-- The function `Q(D) = (1 - a/D) κ₋(D)/(1 - D)` of Main Theorem 7.4(ii). -/
noncomputable def cutQ (a t c : ℝ) (D : ℝ) : ℝ := (1 - a / D) * dealerImpact a t c D / (1 - D)

theorem dealerImpact_contDiffAt (a t c x : ℝ) (ht : 0 < t) (hx : a + t < x) :
    ContDiffAt ℝ 1 (dealerImpact a t c) x := by
  have hpos : 0 < (x - a) ^ 2 - t ^ 2 := by nlinarith
  have hden : (x - a) + Real.sqrt ((x - a) ^ 2 - t ^ 2) ≠ 0 := by
    have := Real.sqrt_nonneg ((x - a) ^ 2 - t ^ 2); intro h; linarith
  have hd : ContDiffAt ℝ 1 (fun z => (z - a) + Real.sqrt ((z - a) ^ 2 - t ^ 2)) x := by
    apply ContDiffAt.add (by fun_prop)
    exact ContDiffAt.sqrt (by fun_prop) hpos.ne'
  have : dealerImpact a t c = fun z => z * (c / ((z - a) + Real.sqrt ((z - a) ^ 2 - t ^ 2))) := by
    funext z; rfl
  rw [this]
  exact contDiffAt_id.mul (contDiffAt_const.div hd hden)

/-- `Q` is continuously differentiable on the dealer branch below one, so it has a strict
derivative there. -/
theorem cutQ_hasStrictDerivAt (a t c x : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hx : a + t < x)
    (hx1 : x < 1) : HasStrictDerivAt (cutQ a t c) (deriv (cutQ a t c) x) x := by
  have hx0 : x ≠ 0 := by intro h; subst h; linarith
  have h1 : (1 : ℝ) - x ≠ 0 := by linarith
  have hc : ContDiffAt ℝ 1 (cutQ a t c) x := by
    have : cutQ a t c = fun D => (1 - a / D) * dealerImpact a t c D / (1 - D) := rfl
    rw [this]
    exact ((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hx0)).mul
      (dealerImpact_contDiffAt a t c x ht hx)).div (contDiffAt_const.sub contDiffAt_id) h1
  exact hc.hasStrictDerivAt (by norm_num)

/-- A nonzero strict derivative gives a local lower Lipschitz bound. -/
theorem strictDeriv_local_lower (q : ℝ → ℝ) (q' z : ℝ) (hq : HasStrictDerivAt q q' z)
    (hq' : q' ≠ 0) :
    ∃ r > 0, ∀ x ∈ Icc (z - r) (z + r), ∀ y ∈ Icc (z - r) (z + r),
      |q'| / 2 * |x - y| ≤ |q x - q y| := by
  have hlo := hq.isLittleO
  have hc : (0:ℝ) < |q'| / 2 := by positivity
  have hev := hlo.def hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, ?_⟩
  intro x hx y hy
  have hd : dist (x, y) (z, z) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_lt
    · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have h := hball hd
  simp only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  have hmain : |(x - y) * q'| ≤ |q x - q y| + |q x - q y - (x - y) * q'| := by
    have := abs_sub_abs_le_abs_sub (q x - q y) (q x - q y - (x - y) * q')
    rw [show q x - q y - (q x - q y - (x - y) * q') = (x - y) * q' by ring] at this
    have h2 := abs_sub_abs_le_abs_sub ((x - y) * q') (q x - q y)
    have h3 : |(x - y) * q' - (q x - q y)| = |q x - q y - (x - y) * q'| := by
      rw [abs_sub_comm]
    linarith
  rw [abs_mul] at hmain
  nlinarith [abs_nonneg (x - y)]

/-- The post-cut budget of Theorem 7.4 in the form `1 - θ S_M(1) Q(D_θ)`. -/
theorem priceCutBudget_eq_cutQ (a t c θ R S1 SR : ℝ) (hθ : θ ≠ 0) (hR : R ≠ 0)
    (hR1 : R ≠ 1) (hI : dealerImpact a t c R ≠ 0)
    (hroot : R - 1 + θ * dealerImpact a t c R * SR = 0) :
    priceCutBudget a R S1 SR = 1 - θ * S1 * cutQ a t c R := by
  have hSR : SR = (1 - R) / (θ * dealerImpact a t c R) := by
    field_simp; linarith
  have h1R : (1 : ℝ) - R ≠ 0 := sub_ne_zero.2 (Ne.symm hR1)
  unfold priceCutBudget cutQ
  rw [hSR]
  field_simp

/-- C8 without an upper modulus: the minus alternative keeps the reference post-cut root
`z0`, the plus alternative's residual at `z0` is the transform of the signed direction,
and the plus root lies in `(z0, 1)`, is unique on `[z0 - δ1, 1]` and is within
`2|F₊(z0)|/ν` of `z0`. -/
theorem plus_root_exists (F : ℝ → ℝ) (z0 δ1 ν : ℝ) (hν : 0 < ν) (hδ1 : 0 < δ1) (hz1 : z0 < 1)
    (hc : ContinuousOn F (Icc (z0 - δ1) 1))
    (hslope : ∀ x ∈ Ioo (z0 - δ1) 1, ν / 2 ≤ deriv F x)
    (hneg : F z0 < 0) (hpos : 0 < F 1) :
    ∃ R ∈ Ioo z0 1, F R = 0 ∧ R - z0 ≤ 2 * |F z0| / ν ∧
      ∀ x ∈ Icc (z0 - δ1) 1, F x = 0 → x = R := by
  have hd : DifferentiableOn ℝ F (interior (Icc (z0 - δ1) 1)) := by
    rw [interior_Icc]
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    by_contra hnd
    have := hslope x hx
    rw [deriv_zero_of_not_differentiableAt hnd] at this
    linarith
  have hmono : StrictMonoOn F (Icc (z0 - δ1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
      rw [interior_Icc]; intro x hx; linarith [hslope x hx])
  have hsub : Icc z0 1 ⊆ Icc (z0 - δ1) 1 := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨R, hR, hFR⟩ := intermediate_value_Icc hz1.le (hc.mono hsub)
    (show (0:ℝ) ∈ Icc (F z0) (F 1) from ⟨hneg.le, hpos.le⟩)
  have hRz : z0 < R := lt_of_le_of_ne hR.1 (by rintro rfl; linarith)
  have hR1 : R < 1 := lt_of_le_of_ne hR.2 (by rintro rfl; linarith)
  have hsec := residual_secant_of_derivative F (z0 - δ1) 1 (ν / 2) hc hd
    (by rw [interior_Icc]; exact hslope)
  refine ⟨R, ⟨hRz, hR1⟩, hFR, ?_, ?_⟩
  · have := hsec z0 ⟨by linarith, hz1.le⟩ R (hsub hR) hRz.le
    rw [hFR, abs_of_neg hneg] at *
    rw [le_div_iff₀ hν]
    linarith
  · intro x hx hFx
    exact hmono.injOn hx (hsub hR) (hFx.trans hFR.symm)



/-- The causal inverse filter of AR taps `φ`: `ψ₀ = 1`, `ψ_{n+1} = Σ_{j ≤ n} φ_j ψ_{n-j}`. -/
noncomputable def causalInverse (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ j : Fin (n + 1), φ j * causalInverse φ (n - j)
decreasing_by omega

theorem causalInverse_zero (φ : ℕ → ℝ) : causalInverse φ 0 = 1 := by
  rw [causalInverse]

theorem causalInverse_rec (φ : ℕ → ℝ) (n : ℕ) :
    causalInverse φ (n + 1) = ∑ j ∈ Finset.range (n + 1), φ j * causalInverse φ (n - j) := by
  rw [causalInverse, Fin.sum_univ_eq_sum_range (fun j => φ j * causalInverse φ (n - j))]

theorem covarianceFourier_apply (T : ℝ) [Fact (0 < T)] (γ : ℤ → ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (x : AddCircle T) :
    covarianceFourier T γ x = ∑' k : ℤ, (γ k : ℂ) * fourier k x := by
  have hs : Summable (fun k : ℤ => (γ k : ℂ) • (fourier k : C(AddCircle T, ℂ))) :=
    .of_norm (by simpa [norm_smul, fourier_norm] using hγ)
  change ContinuousMap.evalCLM ℂ x
    (∑' k : ℤ, (γ k : ℂ) • (fourier k : C(AddCircle T, ℂ))) = _
  rw [← (hs.hasSum.mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq]
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- Lag sequence on `ℤ` carrying `d j` at lag `j + 1`. -/
noncomputable def shiftSeq (d : ℕ → ℝ) (k : ℤ) : ℝ := if 0 < k then d (k.toNat - 1) else 0

theorem tsum_shiftSeq {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (d : ℕ → ℝ) (F : ℤ → ℝ → M) (hF : ∀ k, F k 0 = 0) :
    (∑' k : ℤ, F k (shiftSeq d k)) = ∑' j : ℕ, F ((j : ℤ) + 1) (d j) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) + 1) := by
    intro i j h; simpa using h
  have hsupp : Function.support (fun k : ℤ => F k (shiftSeq d k)) ⊆
      Set.range (fun j : ℕ => (j : ℤ) + 1) := by
    intro k hk
    by_contra hne
    apply hk
    have : ¬ 0 < k := by
      intro hpos
      exact hne ⟨k.toNat - 1, by simp only; omega⟩
    simp [shiftSeq, this, hF]
  rw [← hinj.tsum_eq hsupp]
  apply tsum_congr
  intro j
  simp [shiftSeq, show (0:ℤ) < (j:ℤ) + 1 by omega]

theorem shiftSeq_summable (d : ℕ → ℝ) (hd : Summable (fun j => ‖d j‖)) :
    Summable (fun k => ‖shiftSeq d k‖) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) + 1) := by
    intro i j h; simpa using h
  have hsupp : Function.support (fun k : ℤ => ‖shiftSeq d k‖) ⊆
      Set.range (fun j : ℕ => (j : ℤ) + 1) := by
    intro k hk
    by_contra hne
    apply hk
    have : ¬ 0 < k := by
      intro hpos
      exact hne ⟨k.toNat - 1, by simp only; omega⟩
    simp [shiftSeq, this]
  rw [← hinj.summable_iff (fun x hx => by
    by_contra h; exact hx (hsupp h))]
  convert hd using 1
  funext j
  simp [shiftSeq, show (0:ℤ) < (j:ℤ) + 1 by omega]

theorem fourier_one_pow (x : AddCircle (1:ℝ)) (j : ℕ) :
    fourier (j : ℤ) x = (fourier 1 x) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- The AR symbol `P(x) = Σ φ_j e^{2πi(j+1)x}`. -/
noncomputable def arSymbol (φ : ℕ → ℝ) (x : AddCircle (1:ℝ)) : ℂ :=
  ∑' j : ℕ, (φ j : ℂ) * (fourier 1 x) ^ (j + 1)

theorem arSymbol_sub_eq (φ χ : ℕ → ℝ) (hφ : Summable (fun j => ‖φ j‖))
    (hχ : Summable (fun j => ‖χ j‖)) (x : AddCircle (1:ℝ)) :
    let _ : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
    arSymbol φ x - arSymbol χ x = covarianceFourier 1 (shiftSeq (fun j => φ j - χ j)) x := by
  intro _
  have hd : Summable (fun j => ‖φ j - χ j‖) :=
    (hφ.add hχ).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_sub_le _ _)
  rw [covarianceFourier_apply 1 _ (shiftSeq_summable _ hd)]
  rw [tsum_shiftSeq (fun j => φ j - χ j) (fun k v => (v : ℂ) * fourier k x) (by simp)]
  have hw : ‖fourier 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hs (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) :
      Summable (fun j : ℕ => (ψ j : ℂ) * (fourier 1 x) ^ (j + 1)) :=
    .of_norm (by simpa [norm_mul, norm_pow, hw] using hψ)
  unfold arSymbol
  rw [← (hs φ hφ).tsum_sub (hs χ hχ)]
  apply tsum_congr
  intro j
  have : fourier ((j : ℤ) + 1) x = (fourier 1 x) ^ (j + 1) := by
    rw [← fourier_one_pow]; push_cast; rfl
  rw [this]; push_cast; ring


/-- The stationary pricing-error record of stable AR taps: symbol bound, exact spectral
density `σ/|1-P|²`, and the spectral band `[σ/4, σ/m²]` on every finite section. -/
theorem stable_record_facts (φ ψ : ℕ → ℝ) (m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ)
    (hφ : Summable (fun j => ‖φ j‖)) (hψ : Summable (fun j => ‖ψ j‖))
    (hbud : (∑' j, ‖φ j‖) ≤ 1 - m) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j)) :
    let _ : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
    (∀ x, ‖arSymbol φ x‖ ≤ 1 - m) ∧
    (∀ x, covarianceFourier 1 (innovationCovariance ψ σ) x =
      ((σ / ‖1 - arSymbol φ x‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ (n : ℕ) (v : Fin n → ℝ), σ / 4 * (∑ i, (v i) ^ 2) ≤
        v ⬝ᵥ (covarianceSection n (innovationCovariance ψ σ) *ᵥ v) ∧
      v ⬝ᵥ (covarianceSection n (innovationCovariance ψ σ) *ᵥ v) ≤
        σ / m ^ 2 * (∑ i, (v i) ^ 2)) ∧
    ∀ n : ℕ, (covarianceSection n (innovationCovariance ψ σ)).PosDef := by
  intro _
  have hw (x : AddCircle (1:ℝ)) : ‖fourier 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hT (x : AddCircle (1:ℝ)) :=
    causal_transfer_identity φ ψ (fourier 1 x) (hw x) hφ hψ hψ0 hrec
  have hP (x : AddCircle (1:ℝ)) : ‖arSymbol φ x‖ ≤ 1 - m := (hT x).2.trans hbud
  have hlo (x : AddCircle (1:ℝ)) : m ≤ ‖1 - arSymbol φ x‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (arSymbol φ x)
    rw [norm_one] at hh; linarith [hP x]
  have hhi (x : AddCircle (1:ℝ)) : ‖1 - arSymbol φ x‖ ≤ 2 := by
    have hh := norm_sub_le (1:ℂ) (arSymbol φ x)
    rw [norm_one] at hh; linarith [hP x, norm_nonneg (arSymbol φ x), hm]
  have hspec (x : AddCircle (1:ℝ)) : covarianceFourier 1 (innovationCovariance ψ σ) x =
      ((σ / ‖1 - arSymbol φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [innovation_covariance_fourier ψ σ hψ]
    simp_rw [fourier_one_pow]
    have hH := (hT x).1
    set H := ∑' j : ℕ, (ψ j : ℂ) * (fourier 1 x) ^ j
    have hn := congrArg norm hH
    rw [norm_mul, norm_one] at hn
    have hpos : 0 < ‖1 - arSymbol φ x‖ := hm.trans_le (hlo x)
    have hHn : ‖H‖ = 1 / ‖1 - arSymbol φ x‖ := by
      rw [eq_div_iff hpos.ne']; unfold arSymbol; linarith
    rw [hHn]; push_cast; ring
  set γ := innovationCovariance ψ σ
  have hγs : Summable (fun k => ‖γ k‖) := innovation_covariance_summable ψ σ hψ
  let a : C(AddCircle (1:ℝ), ℝ) := ⟨fun x => (covarianceFourier 1 γ x).re,
    Complex.continuous_re.comp (covarianceFourier 1 γ).continuous⟩
  have ha (x : AddCircle (1:ℝ)) : covarianceFourier 1 γ x = (a x : ℂ) := by
    change _ = ((covarianceFourier 1 γ x).re : ℂ)
    rw [hspec x, Complex.ofReal_re]
  have hband (x : AddCircle (1:ℝ)) : a x ∈ Icc (σ / 4) (σ / m ^ 2) := by
    change (covarianceFourier 1 γ x).re ∈ _
    rw [hspec x, Complex.ofReal_re]
    have h1 := hlo x; have h2 := hhi x
    have hp : 0 < ‖1 - arSymbol φ x‖ := hm.trans_le h1
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    · exact div_le_div_of_nonneg_left hσ.le (by positivity) (pow_le_pow_left₀ hm.le h1 2)
  have hherm (n : ℕ) : (covarianceSection n γ).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    change γ ((j.val : ℤ) - i.val) = γ ((i.val : ℤ) - j.val)
    rw [← neg_sub]
    exact innovation_covariance_even ψ σ hψ _
  refine ⟨hP, hspec, ?_, ?_⟩
  · intro n v
    have h := covariance_quadratic_spectral_bounds γ hγs a ha (σ / 4) (σ / m ^ 2) hband v
    exact ⟨h.1, h.2⟩
  · intro n
    exact (hherm n).posDef_iff_eigenvalues_pos.mpr (fun i =>
      (by positivity : (0:ℝ) < σ / 4).trans_le
        (covariance_eigenvalues_in_symbol_band γ hγs a ha _ _ hband (hherm n) i).1)

/-- C7. Two stable pricing-error records with a common innovation variance and stability
margin have Gaussian divergence at most one once the record length times the squared tap
gap is below an explicit constant (finite Toeplitz Frobenius bound plus Parseval). -/
theorem stable_records_kl (n : ℕ) (φ1 φ2 ψ1 ψ2 : ℕ → ℝ) (m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ)
    (hφ1 : Summable (fun j => ‖φ1 j‖)) (hφ2 : Summable (fun j => ‖φ2 j‖))
    (hψ1 : Summable (fun j => ‖ψ1 j‖)) (hψ2 : Summable (fun j => ‖ψ2 j‖))
    (hb1 : (∑' j, ‖φ1 j‖) ≤ 1 - m) (hb2 : (∑' j, ‖φ2 j‖) ≤ 1 - m)
    (h10 : ψ1 0 = 1) (h20 : ψ2 0 = 1)
    (hr1 : ∀ k, ψ1 (k + 1) = ∑ j ∈ Finset.range (k + 1), φ1 j * ψ1 (k - j))
    (hr2 : ∀ k, ψ2 (k + 1) = ∑ j ∈ Finset.range (k + 1), φ2 j * ψ2 (k - j))
    (hgap : (n : ℝ) * ((4 * σ / m ^ 4) ^ 2 * ∑' j, (φ1 j - φ2 j) ^ 2) ≤
      2 * ((σ / 4) / (σ / m ^ 2)) * (σ / 4) ^ 2) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ1 σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ2 σ))) ≤ 1 := by
  let _ : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨hP1, hs1, hq1, hpd1⟩ := stable_record_facts φ1 ψ1 m σ hm hσ hφ1 hψ1 hb1 h10 hr1
  obtain ⟨hP2, hs2, hq2, hpd2⟩ := stable_record_facts φ2 ψ2 m σ hm hσ hφ2 hψ2 hb2 h20 hr2
  set γ := innovationCovariance ψ2 σ
  set η := innovationCovariance ψ1 σ
  have hγs := innovation_covariance_summable ψ2 σ hψ2
  have hηs := innovation_covariance_summable ψ1 σ hψ1
  have hd : Summable (fun j => ‖φ2 j - φ1 j‖) :=
    (hφ2.add hφ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_sub_le _ _)
  have hctrl := stable_price_lag_gap_control 1 γ η (shiftSeq (fun j => φ2 j - φ1 j)) hγs hηs
    (shiftSeq_summable _ hd) (arSymbol φ2) (arSymbol φ1) σ m hm hσ.le hP2 hP1
    (fun x => arSymbol_sub_eq φ2 φ1 hφ2 hφ1 x) hs2 hs1
  have hshift : (∑' k : ℤ, (shiftSeq (fun j => φ2 j - φ1 j) k) ^ 2) =
      ∑' j, (φ1 j - φ2 j) ^ 2 := by
    rw [tsum_shiftSeq (fun j => φ2 j - φ1 j) (fun _ v => v ^ 2) (by simp)]
    apply tsum_congr; intro j; ring
  rw [hshift] at hctrl
  have hsum := (covariance_lag_gap_parseval 1 γ η hγs hηs).summable
  apply gaussian_toeplitz_kl_of_lag_gap n γ η (σ / 4) (σ / m ^ 2) (by positivity)
    (by positivity) hsum _ (hpd2 n) (hpd1 n) (fun v => (hq2 n v).1) (fun v => (hq2 n v).2)
    (fun v => (hq1 n v).1)
  exact (mul_le_mul_of_nonneg_left hctrl (Nat.cast_nonneg n)).trans hgap

/-- The two-point testing bound for pricing-error records, in either order of the targets. -/
theorem stable_records_minimax (n : ℕ) (φ1 φ2 ψ1 ψ2 : ℕ → ℝ) (m σ : ℝ) (hm : 0 < m)
    (hσ : 0 < σ)
    (hφ1 : Summable (fun j => ‖φ1 j‖)) (hφ2 : Summable (fun j => ‖φ2 j‖))
    (hψ1 : Summable (fun j => ‖ψ1 j‖)) (hψ2 : Summable (fun j => ‖ψ2 j‖))
    (hb1 : (∑' j, ‖φ1 j‖) ≤ 1 - m) (hb2 : (∑' j, ‖φ2 j‖) ≤ 1 - m)
    (h10 : ψ1 0 = 1) (h20 : ψ2 0 = 1)
    (hr1 : ∀ k, ψ1 (k + 1) = ∑ j ∈ Finset.range (k + 1), φ1 j * ψ1 (k - j))
    (hr2 : ∀ k, ψ2 (k + 1) = ∑ j ∈ Finset.range (k + 1), φ2 j * ψ2 (k - j))
    (hgap : (n : ℝ) * ((4 * σ / m ^ 4) ^ 2 * ∑' j, (φ1 j - φ2 j) ^ 2) ≤
      2 * ((σ / 4) / (σ / m ^ 2)) * (σ / 4) ^ 2)
    (est : EuclideanSpace ℝ (Fin n) → ℝ) (hest : Measurable est) (x1 x2 r : ℝ)
    (hsep : 2 * r ≤ |x1 - x2|) :
    1 / 12 ≤ max
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ1 σ))).real {y | r ≤ |est y - x1|})
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ2 σ))).real {y | r ≤ |est y - x2|}) := by
  have hgap' : (n : ℝ) * ((4 * σ / m ^ 4) ^ 2 * ∑' j, (φ2 j - φ1 j) ^ 2) ≤
      2 * ((σ / 4) / (σ / m ^ 2)) * (σ / 4) ^ 2 := by
    simpa only [show ∀ j, (φ2 j - φ1 j) ^ 2 = (φ1 j - φ2 j) ^ 2 from fun j => by ring] using hgap
  rcases le_total x1 x2 with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hsep
    exact two_point_minimax_probability _ _ est hest x1 x2 r hsep
      (stable_records_kl n φ1 φ2 ψ1 ψ2 m σ hm hσ hφ1 hφ2 hψ1 hψ2 hb1 hb2 h10 h20 hr1 hr2 hgap)
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at hsep
    rw [max_comm]
    exact two_point_minimax_probability _ _ est hest x2 x1 r hsep
      (stable_records_kl n φ2 φ1 ψ2 ψ1 m σ hm hσ hφ2 hφ1 hψ2 hψ1 hb2 hb1 h20 h10 hr2 hr1 hgap')

end Paper1Revision38
