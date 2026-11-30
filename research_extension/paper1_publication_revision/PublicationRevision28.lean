import PublicationRevision27
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory BigOperators Matrix MatrixOrder Polynomial

namespace Paper1Revision28

noncomputable def normalCDF := cdf (gaussianReal 0 1)

noncomputable def oneSidedPower (z s : ℝ) : ℝ := normalCDF (s - z)

noncomputable def twoSidedPower (z s : ℝ) : ℝ :=
  normalCDF (s - z) + normalCDF (-s - z)

/-- Mill's bound is unnecessary here: monotonicity and the upper CDF limit
give a common saturation threshold for both tests at every cutoff below B. -/
theorem gaussian_power_saturation (B η : ℝ) (hη : 0 < η) :
    ∃ S : ℝ, ∀ z s : ℝ, z ≤ B → S ≤ s →
      1 - η ≤ oneSidedPower z s ∧ 1 - η ≤ twoSidedPower z s := by
  have hlim : Tendsto (fun x : ℝ => normalCDF x) atTop (𝓝 1) :=
    tendsto_cdf_atTop _
  have he : ∀ᶠ x in atTop, normalCDF x ∈ Ioi (1 - η) :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨x, hx⟩ := eventually_atTop.1 he
  refine ⟨x + B, fun z s hz hs => ?_⟩
  have hlow : 1 - η ≤ normalCDF (s - z) :=
    le_of_lt (hx (s - z) (by linarith))
  exact ⟨hlow, hlow.trans (le_add_of_nonneg_right (cdf_nonneg _ _))⟩

/-- A common diverging lower bound for shifts gives a common saturation
event, with the test direction chosen independently at each monitoring level. -/
theorem gaussian_saturation_event {A : Type*} (levels : Set A)
    (twoSided : A → Bool) (cutoff : A → ℝ) (shift : ℕ → ℝ → ℝ)
    (B δ : ℝ) (hcutoff : ∀ a ∈ levels, cutoff a ≤ B)
    (hshift : ∀ ε > 0, ∀ S : ℝ, ∀ᶠ n in atTop,
      ∀ d ∈ Icc ε δ, S ≤ shift n d) :
    ∀ ε > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ a ∈ levels, ∀ d ∈ Icc ε δ,
      1 - η ≤ if twoSided a then twoSidedPower (cutoff a) (shift n d)
              else oneSidedPower (cutoff a) (shift n d) := by
  intro ε hε η hη
  obtain ⟨S, hS⟩ := gaussian_power_saturation B η hη
  filter_upwards [hshift ε hε S] with n hn
  intro a ha d hd
  have hp := hS (cutoff a) (shift n d) (hcutoff a ha) (hn d hd)
  split
  · exact hp.2
  · exact hp.1

noncomputable def gaussianShift (c p : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  Real.sqrt (2 * c * n) * d ^ p

/-- The manuscript's shift, with p = n/2 in its spacing notation, diverges
uniformly on every interval of spacings bounded away from zero. -/
theorem gaussian_shift_diverges (c p δ : ℝ) (hc : 0 < c) (hp : 0 < p) :
    ∀ ε > 0, ∀ S : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Icc ε δ,
      S ≤ gaussianShift c p n d := by
  intro ε hε S
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => Real.sqrt (2 * c * n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hn.const_mul_atTop (by positivity : 0 < 2 * c))
  have hg : Tendsto (fun n : ℕ => gaussianShift c p n ε) atTop atTop :=
    hs.atTop_mul_const (Real.rpow_pos_of_pos hε p)
  filter_upwards [(tendsto_atTop.1 hg) S] with n hS
  intro d hd
  exact hS.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hε.le hd.1 hp.le) (Real.sqrt_nonneg _))

/-- Gaussian power with the actual square-root information shift discharges
the saturation premise in the uniform best-response localization theorem. -/
theorem gaussian_monitoring_localization {A : Type*} (levels : Set A)
    (twoSided : A → Bool) (cutoff size : A → ℝ)
    (L k δ maxSize B c p : ℝ) (hL : 0 < L) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hc : 0 < c) (hp : 0 < p) (hmargin : k * δ ^ 2 < L * (1 - maxSize))
    (hsize : ∀ a ∈ levels, size a ≤ maxSize) (hcutoff : ∀ a ∈ levels, cutoff a ≤ B)
    (hzero : ∀ a, (if twoSided a then twoSidedPower (cutoff a) 0
                   else oneSidedPower (cutoff a) 0) = size a)
    (ε : ℝ) (hε : 0 < ε) :
    let power := fun n a d =>
      if twoSided a then twoSidedPower (cutoff a) (gaussianShift c p n d)
      else oneSidedPower (cutoff a) (gaussianShift c p n d)
    ∀ᶠ n in atTop, ∀ a ∈ levels, ∀ d ∈ Icc 0 δ,
      IsMinOn (fun y => L * power n a y + k * (δ - y) ^ 2) (Icc 0 δ) d → d < ε := by
  dsimp only
  apply Paper1Revision27.monitoring_uniform_high_stakes_localization
    levels size _ L k δ maxSize hL hk hδ hmargin hsize _ _ ε hε
  · intro n a
    simpa [gaussianShift, Real.zero_rpow hp.ne'] using hzero a
  · exact gaussian_saturation_event levels twoSided cutoff (gaussianShift c p) B δ
      hcutoff (gaussian_shift_diverges c p δ hc hp)

/-- Uniform localization of all minimizing responses makes every positive
monitoring commitment strictly unprofitable at a positive cost floor. -/
theorem monitoring_commitment_payoff_event {A : Type*}
    (levels : Set A) (size cost : A → ℝ) (power : ℕ → A → ℝ → ℝ)
    (L k δ V cmin : ℝ) (hL : 0 < L) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hcost : ∀ a ∈ levels, cmin ≤ cost a) (hzero : ∀ n a, power n a 0 = size a)
    (hlocal : ∀ ε > 0, ∀ᶠ n in atTop, ∀ a ∈ levels, ∀ d ∈ Icc 0 δ,
       IsMinOn (fun y => L * power n a y + k * (δ - y) ^ 2) (Icc 0 δ) d → d < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ levels, ∀ d ∈ Icc 0 δ,
       IsMinOn (fun y => L * power n a y + k * (δ - y) ^ 2) (Icc 0 δ) d →
       V * (power n a d - size a) - cost a < 0 := by
  let K := V * (2 * k * δ) / L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let ε := cmin / (K + 1)
  have hε : 0 < ε := div_pos hcmin (by linarith)
  filter_upwards [hlocal ε hε] with n hn
  intro a ha d hd hmin
  have hp := Paper1Revision27.monitoring_power_premium_bound _ L k δ d hL hk hδ hmin
  rw [hzero] at hp
  have hv := mul_le_mul_of_nonneg_left hp hV
  have hrewrite : V * (2 * k * δ * d / L) = K * d := by
    dsimp [K]
    ring
  rw [hrewrite] at hv
  have hd' := hn a ha d hd hmin
  have hprod := mul_le_mul_of_nonneg_left hd'.le hK
  have hscale : (K + 1) * ε = cmin := by
    dsimp [ε]
    exact mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < K + 1))
  linarith [hcost a ha, show (K + 1) * ε = K * ε + ε by ring]

/-- A positive deterministic monitoring choice has a profitable deviation
to zero, while at zero the full spacing induces a profitable positive deviation. -/
theorem no_pure_monitoring_equilibrium {A : Type*} (levels : Set A) (zero active : A)
    (δ : ℝ) (supervisor traderLoss : A → ℝ → ℝ)
    (hactive : active ∈ levels)
    (hzero : ∀ d, supervisor zero d = 0)
    (hfull : ∀ d ∈ Icc 0 δ, IsMinOn (traderLoss zero) (Icc 0 δ) d → d = δ)
    (hdeviate : 0 < supervisor active δ)
    (hpositive : ∀ a ∈ levels, ∀ d ∈ Icc 0 δ,
       IsMinOn (traderLoss a) (Icc 0 δ) d → supervisor a d < 0) :
    ¬ ∃ a ∈ insert zero levels, ∃ d ∈ Icc 0 δ,
      IsMinOn (traderLoss a) (Icc 0 δ) d ∧
      ∀ b ∈ insert zero levels, supervisor b d ≤ supervisor a d := by
  rintro ⟨a, ha, d, hd, hmin, hmax⟩
  rcases mem_insert_iff.mp ha with rfl | ha
  · have h := hmax active (mem_insert_of_mem _ hactive)
    rw [hfull d hd hmin, hzero] at h
    exact (not_le_of_gt hdeviate) h
  · have h := hmax zero (mem_insert _ _)
    rw [hzero] at h
    exact (not_le_of_gt (hpositive a ha d hd hmin)) h

/-- With the Gaussian shift, a strict uniform stakes margin and a profitable
active deviation at full separation give eventual absence of pure equilibrium. -/
theorem gaussian_monitoring_no_pure_event {A : Type*} [DecidableEq A]
    (levels : Set A) (zero active : A) (twoSided : A → Bool)
    (cutoff size cost : A → ℝ) (L k δ V cmin maxSize B c p : ℝ)
    (hL : 0 < L) (hk : 0 < k) (hδ : 0 < δ) (hV : 0 < V) (hcmin : 0 < cmin)
    (hc : 0 < c) (hp : 0 < p) (hmargin : k * δ ^ 2 < L * (1 - maxSize))
    (hzero : zero ∉ levels) (hactive : active ∈ levels)
    (hsizeZero : size zero = 0) (hcostZero : cost zero = 0)
    (hsize : ∀ a ∈ levels, size a ≤ maxSize) (hcutoff : ∀ a ∈ levels, cutoff a ≤ B)
    (hcost : ∀ a ∈ levels, cmin ≤ cost a)
    (hnormal : ∀ a ∈ levels, (if twoSided a then twoSidedPower (cutoff a) 0
                   else oneSidedPower (cutoff a) 0) = size a)
    (hvalue : cost active < V * (1 - size active)) :
    let power := fun n a d =>
      if a = zero then 0
      else if twoSided a then twoSidedPower (cutoff a) (gaussianShift c p n d)
      else oneSidedPower (cutoff a) (gaussianShift c p n d)
    let supPayoff := fun n a d => V * (power n a d - size a) - cost a
    let traderLoss := fun n a d => L * power n a d + k * (δ - d) ^ 2
    ∀ᶠ n in atTop, ¬ ∃ a ∈ insert zero levels, ∃ d ∈ Icc 0 δ,
      IsMinOn (traderLoss n a) (Icc 0 δ) d ∧
      ∀ b ∈ insert zero levels, supPayoff n b d ≤ supPayoff n a d := by
  dsimp only
  let gauss := fun n a d =>
    if twoSided a then twoSidedPower (cutoff a) (gaussianShift c p n d)
    else oneSidedPower (cutoff a) (gaussianShift c p n d)
  let normalSize := fun a =>
    if twoSided a then twoSidedPower (cutoff a) 0 else oneSidedPower (cutoff a) 0
  have hgaussZero (n : ℕ) (a : A) : gauss n a 0 = normalSize a := by
    simp [gauss, normalSize, gaussianShift, Real.zero_rpow hp.ne']
  have hnormalSize : ∀ a ∈ levels, normalSize a ≤ maxSize := by
    intro a ha
    exact (hnormal a ha).trans_le (hsize a ha)
  have hlocal := gaussian_monitoring_localization levels twoSided cutoff normalSize L k δ
    maxSize B c p hL hk.le hδ.le hc hp hmargin hnormalSize hcutoff (fun _ => rfl)
  have hcommit := monitoring_commitment_payoff_event levels normalSize cost gauss
    L k δ V cmin hL hk.le hδ.le hV.le hcmin hcost hgaussZero hlocal
  let η := (V * (1 - size active) - cost active) / (2 * V)
  have hη : 0 < η := div_pos (sub_pos.mpr hvalue) (by positivity)
  have hsat := gaussian_saturation_event levels twoSided cutoff (gaussianShift c p)
    B δ hcutoff (gaussian_shift_diverges c p δ hc hp) δ hδ η hη
  filter_upwards [hcommit, hsat] with n hn hs
  apply no_pure_monitoring_equilibrium levels zero active δ _ _ hactive
  · intro d
    simp [hsizeZero, hcostZero]
  · intro d hd hmin
    have h := hmin (show δ ∈ Icc 0 δ from ⟨hδ.le, le_rfl⟩)
    change L * (if zero = zero then 0 else gauss n zero d) + k * (δ - d) ^ 2 ≤
      L * (if zero = zero then 0 else gauss n zero δ) + k * (δ - δ) ^ 2 at h
    simp at h
    have hz : δ - d = 0 := by
      by_contra hne
      exact (not_le_of_gt (mul_pos hk (sq_pos_of_ne_zero hne))) h
    linarith
  · have hneq : active ≠ zero := fun heq => hzero (heq ▸ hactive)
    simp only [ite_eq_right hneq]
    have hnear := mul_le_mul_of_nonneg_left (hs active hactive δ ⟨le_rfl, le_rfl⟩) hV.le
    have heta : η * (2 * V) = V * (1 - size active) - cost active :=
      div_mul_cancel₀ _ (by positivity)
    change 0 < V * (gauss n active δ - size active) - cost active
    change V * (1 - η) ≤ V * gauss n active δ at hnear
    linarith only [hnear, heta, hvalue]
  · intro a ha d hd hmin
    have hneq : a ≠ zero := fun heq => hzero (heq ▸ ha)
    have h := hn a ha d hd (by simpa [hneq, gauss] using hmin)
    change V * (gauss n a d - normalSize a) - cost a < 0 at h
    rw [show normalSize a = size a from hnormal a ha] at h
    simpa [hneq, gauss] using h

/-- Positive fundamental variance lifts the differenced price spectrum
uniformly away from zero, even at zero frequency. -/
theorem observed_return_symbol_interval (w P : ℂ) (m σe σF : ℝ)
    (hw : ‖w‖ = 1) (hm : 0 < m) (hP : ‖P‖ ≤ 1 - m) (he : 0 ≤ σe) :
    let a := σF + ‖(1 : ℂ) - w‖ ^ 2 * (σe / ‖(1 : ℂ) - P‖ ^ 2)
    σF ≤ a ∧ a ≤ σF + 4 * σe / m ^ 2 := by
  dsimp only
  have h := Paper1Revision26.stable_price_symbol_interval P m σe hm hP he
  have hw' := norm_sub_le (1 : ℂ) w
  rw [norm_one, hw] at hw'
  have hsq : ‖(1 : ℂ) - w‖ ^ 2 ≤ 4 := by
    nlinarith only [hw', norm_nonneg ((1 : ℂ) - w)]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hbound := mul_le_mul hsq h.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [hbound, show 4 * (σe / m ^ 2) = 4 * σe / m ^ 2 by ring]

/-- All selected positive lags of the same Gaussian record are controlled
jointly, at their concrete quadratic-form thresholds. -/
theorem gaussian_record_joint_lag_failure (n : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (lags : Finset ℕ) (d a b : ℕ → ℝ) (x : ℝ) (hx : 0 < x)
    (hvalid : ∀ h ∈ lags, h < n)
    (hstationary : ∀ h ∈ lags, ∀ i : Fin (n - h),
      S (Paper1Revision25.lagStart i) (Paper1Revision25.lagEnd i) = d h ∧
      S (Paper1Revision25.lagEnd i) (Paper1Revision25.lagStart i) = d h)
    (ha : ∀ h ∈ lags, 0 < a h) (hb : ∀ h ∈ lags, 0 < b h)
    (h₂ : ∀ h ∈ lags, ∀ H :
      (CFC.sqrt S * Paper1Revision25.sampleLagMatrix n h * CFC.sqrt S).IsHermitian,
      ∑ i, (H.eigenvalues i) ^ 2 ≤ (a h) ^ 2)
    (hmax : ∀ h ∈ lags, ∀ (H :
      (CFC.sqrt S * Paper1Revision25.sampleLagMatrix n h * CFC.sqrt S).IsHermitian) i,
      |H.eigenvalues i| ≤ b h) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    P.real (⋃ h ∈ lags, {y : EuclideanSpace ℝ (Fin n) |
      4 * a h * Real.sqrt x + 4 * b h * x ≤
        |(∑ i : Fin (n - h), y (Paper1Revision25.lagStart i) *
          y (Paper1Revision25.lagEnd i)) / ((n - h : ℕ) : ℝ) - d h|}) ≤
      lags.card * (2 * Real.exp (-x)) := by
  dsimp only
  apply Paper1Revision25.finite_lag_failure_probability
  intro h hh
  exact Paper1Revision25.observed_gaussian_lag_covariance_tail
    n h (hvalid h hh) S hS (d h) (a h) (b h) x
    (hstationary h hh) (ha h hh) (hb h hh) hx (h₂ h hh) (hmax h hh)

/-- On a common compact spectral interval, polynomial convergence of uniformly
bounded trace functionals suffices for the continuous functional calculus. -/
theorem spectral_functional_limit_of_polynomials (m M K : ℝ) (hK : 0 ≤ K)
    (normalizedTrace : ℕ → C(Icc m M, ℝ) →L[ℝ] ℝ)
    (spectralIntegral : C(Icc m M, ℝ) →L[ℝ] ℝ)
    (hTrace : ∀ n, ‖normalizedTrace n‖ ≤ K) (hIntegral : ‖spectralIntegral‖ ≤ K)
    (hPoly : ∀ p : ℝ[X], Tendsto (fun n => normalizedTrace n (p.toContinuousMapOn _))
      atTop (𝓝 (spectralIntegral (p.toContinuousMapOn _))))
    (f : C(Icc m M, ℝ)) :
    Tendsto (fun n => normalizedTrace n f) atTop (𝓝 (spectralIntegral f)) := by
  apply Paper1Revision25.normalized_trace_limit_of_uniform_approximation
  intro ε hε
  obtain ⟨p, hdist⟩ := exists_polynomial_near_continuousMap m M f (ε / (K + 1))
    (div_pos hε (by linarith))
  let q : C(Icc m M, ℝ) := p.toContinuousMapOn _
  have hd : ‖q - f‖ ≤ ε / (K + 1) := hdist.le
  have hprod : K * ‖q - f‖ ≤ ε := by
    have hx := (le_div_iff₀ (by linarith : 0 < K + 1)).1 hd
    nlinarith only [hx, norm_nonneg (q - f)]
  have hcontrol (A : C(Icc m M, ℝ) →L[ℝ] ℝ) (hA : ‖A‖ ≤ K) :
      |A q - A f| ≤ ε := by
    rw [← A.map_sub, ← Real.norm_eq_abs]
    exact (A.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans hprod)
  exact ⟨fun n => normalizedTrace n q, spectralIntegral q, hPoly p,
    fun n => by rw [abs_sub_comm]; exact hcontrol _ (hTrace n), hcontrol _ hIntegral⟩

/-- Both functions needed for the stationary Gaussian likelihood are admissible
in the spectral polynomial passage on a strictly positive interval. -/
theorem inverse_log_spectral_limits (m M K : ℝ) (hm : 0 < m) (hK : 0 ≤ K)
    (normalizedTrace : ℕ → C(Icc m M, ℝ) →L[ℝ] ℝ)
    (spectralIntegral : C(Icc m M, ℝ) →L[ℝ] ℝ)
    (hTrace : ∀ n, ‖normalizedTrace n‖ ≤ K) (hIntegral : ‖spectralIntegral‖ ≤ K)
    (hPoly : ∀ p : ℝ[X], Tendsto (fun n => normalizedTrace n (p.toContinuousMapOn _))
      atTop (𝓝 (spectralIntegral (p.toContinuousMapOn _)))) :
    let invFun : C(Icc m M, ℝ) := ⟨fun x => (x : ℝ)⁻¹,
      continuous_subtype_val.inv₀ (fun x => (hm.trans_le x.2.1).ne')⟩
    let logFun : C(Icc m M, ℝ) := ⟨fun x => Real.log x,
      continuous_subtype_val.log (fun x => (hm.trans_le x.2.1).ne')⟩
    Tendsto (fun n => normalizedTrace n invFun) atTop (𝓝 (spectralIntegral invFun)) ∧
    Tendsto (fun n => normalizedTrace n logFun) atTop (𝓝 (spectralIntegral logFun)) := by
  dsimp only
  exact ⟨spectral_functional_limit_of_polynomials m M K hK _ _ hTrace hIntegral hPoly _,
    spectral_functional_limit_of_polynomials m M K hK _ _ hTrace hIntegral hPoly _⟩

/-- Every finite-lag filter of the independent Gaussian innovations is itself
a Gaussian process, with all finite-dimensional joint laws covered. -/
theorem finite_innovation_filter_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : ℤ → Ω → ℝ) (he : iIndepFun e P)
    (hGaussian : ∀ t, HasGaussianLaw (e t) P) (lags : Finset ℤ) (ψ : ℤ → ℝ) :
    IsGaussianProcess (fun t ω => ∑ j ∈ lags, ψ j * e (t - j) ω) P := by
  have hg : IsGaussianProcess e P := by
    constructor
    intro I
    exact (he.precomp (g := fun t : I => (t : ℤ)) Subtype.val_injective).hasGaussianLaw
      (fun t => hGaussian t)
  apply hg.of_isGaussianProcess
  intro t
  classical
  let I := lags.image (t - ·)
  let index (j : lags) : I := ⟨t - (j : ℤ), Finset.mem_image_of_mem _ j.property⟩
  refine ⟨I, {
    toFun := fun x => ∑ j : lags, ψ j * x (index j)
    map_add' := ?_
    map_smul' := ?_ }, ?_⟩
  · intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro ω
    exact (Finset.sum_attach _ _).symm

/-- The covariance of finite filtered white noise is the truncated convolution.
The equality depends only on the innovation second moments. -/
theorem finite_innovation_filter_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ)
    (he : ∀ t, MemLp (e t) 2 P) (σ : ℝ)
    (hwhite : ∀ s t, cov[e s, e t; P] = if s = t then σ else 0)
    (lags : Finset ℤ) (ψ : ℤ → ℝ) (s t : ℤ) :
    cov[fun ω => ∑ j ∈ lags, ψ j * e (s - j) ω,
      fun ω => ∑ k ∈ lags, ψ k * e (t - k) ω; P] =
      ∑ j ∈ lags, ∑ k ∈ lags, if j - k = s - t then ψ j * (ψ k * σ) else 0 := by
  have hm (u j : ℤ) : MemLp (fun ω => ψ j * e (u - j) ω) 2 P :=
    (he _).const_mul _
  rw [covariance_fun_sum_fun_sum' (fun i _ => hm s i) (fun j _ => hm t j)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [covariance_const_mul_left, covariance_const_mul_right, hwhite]
  by_cases h : j - k = s - t
  · have h' : s - j = t - k := by omega
    simp [h, h']
  · have h' : s - j ≠ t - k := by omega
    simp [h, h']

end Paper1Revision28
