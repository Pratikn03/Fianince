# Revision 39 correspondence note (item 14: stationary Gaussian KL and the Whittle limit)

Files: `PublicationRevision39a.lean` (continuous-symbol Toeplitz theory and the Whittle KL limit),
`PublicationRevision39.lean` (instantiation on Theorems 6.1 and 5.4), and the axiom files
`PublicationRevision39aAxioms.lean`, `PublicationRevision39Axioms.lean`.
Both compile with `-DwarningAsError=true` through `/home/claude/leanbuild/check.sh`, contain no
`sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`set_option`, and every public
theorem (41 in total) depends only on `propext`, `Classical.choice`, `Quot.sound` (receipt at the end).
Private helper lemmas are covered transitively by the public theorems that use them.

## 1. Paper statements

**Proof supplement, section 1** (`Paper1_Four_Proof_Gaps.md`, the written proof formalized here):

> Use symbols $a_i(\omega)=2\pi f_i(\omega)$ and integration with $d\omega/(2\pi)$. Let $T_n(a)$ be the Toeplitz covariance
> section, with the lag-$k$ covariance given by the $k$th Fourier coefficient. Assume $0<m\le a_i\le M$ and continuous symbols.
> [...] $n^{-1}\operatorname{tr}(T_n(a_0)^{-1}T_n(a_1))\to\int a_1/a_0,\qquad n^{-1}\log\det T_n(a_i)\to\int\log a_i.$
> The exact Gaussian likelihood calculation in section 3 now gives
> $\lim_{n\to\infty}n^{-1}\mathrm{KL}(P_1^{(n)}\Vert P_0^{(n)})=\frac1{4\pi}\int_{-\pi}^{\pi}[f_1/f_0-1-\log(f_1/f_0)]\,d\omega.$

**Main text, Theorem 6.1(i)** (`n:cost`):

> *Passive price observation.* Let prices be observed passively as the stationary output of~\eqref{eq:baseline} driven by
> i.i.d. Gaussian news $\varepsilon_t \sim N(0, \sigma^2)$. There exist two $K$-group economies, with rates in
> $r_c + \Delta\eta[-1,1]$ and positive weights, whose merged measures match all moments of order $0, \dots, 2K-2$ and whose
> Kullback--Leibler divergence per observation is of exact order $(\Delta\eta)^{4K-2}$. [...]

with the theorem's standing hypothesis "Fix known $(a,\kappa)$ with $a+\kappa W/(1-r_c-\Delta\eta)$ bounded below one by a common
positive margin". **Supplement, Theorem `prop:passive` proof**: "For stationary Gaussian processes with spectral densities
$f_j\propto|H_j(e^{i\omega})|^2$, the divergence rate is $I=\frac1{4\pi}\int_{-\pi}^{\pi}(\varrho-1-\log\varrho)\,d\omega$,
$\varrho=f_1/f_0=|H_1/H_0|^2$." and "For a fixed pair, $T^{-1}\KL(P_1^T\|P_0^T)\to I$".

**Main text, Theorem 5.4(iv)** (`n:thm_eqreduced`) and the following remark:

> *Minimax rate preservation.* Under the uniform stability condition $a^* + \kappa^* W / (1 - r_c - \Delta\eta) < 1$ of
> Theorem 6.1, two inventory equilibria with identical primitives $(A, \sigma_F^2, \sigma_\xi^2, \bar{a})$ that differ only in
> their feedback-trader composition form a pair requiring $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ reset experiments [...]
> Part~(iv) uses the reset contract [...]; the finite-record bound in the proof of Theorem 6.1 gives the same order for one
> passive record.

The supplement's Lean boundary table lists for 5.4 "stationary ergodic Whittle limit inherited from Thm 6.1" and for 6.1
"ergodic passage $M,T\to\infty$ to the stationary Whittle spectral integral" as not machine-checked; Revision 26's
`gaussian_whittle_limit_of_toeplitz_limits` takes the three normalized Toeplitz limits as hypotheses, and Revisions 30–31
discharge them only for absolutely summable (Wiener-class) covariance sequences.

## 2. Lean definitions (verbatim)

```lean
noncomputable def cCoeff (a : C(AddCircle T, ℂ)) (k : ℤ) : ℂ :=
  ∫ x, fourier (-k) x * a x ∂AddCircle.haarAddCircle

noncomputable def symbolCoeff (a : C(AddCircle T, ℝ)) (k : ℤ) : ℝ :=
  (cCoeff (toComplexMap a) k).re

noncomputable def toeplitzSection (n : ℕ) (a : C(AddCircle T, ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  covarianceSection n (symbolCoeff a)
```
(`covarianceSection n γ i j = γ (i - j)` from Revision 27; `toComplexMap a x = (a x : ℂ)`.)

```lean
noncomputable def transfer (ψ : ℕ → ℝ) (x : AddCircle T) : ℂ :=
  ∑' j : ℕ, (ψ j : ℂ) * fourier (j : ℤ) x

noncomputable def filterSymbol (ψ : ℕ → ℝ) (σ : ℝ) : C(AddCircle T, ℝ) :=
  ⟨fun x => (covarianceFourier T (innovationCovariance ψ σ) x).re,
    Complex.continuous_re.comp (covarianceFourier T _).continuous⟩
```

## 3. Lean statements (verbatim)

### 3a. The general Toeplitz/Whittle limit (PublicationRevision39a.lean)

```lean
theorem toeplitz_opNorm_le (n : ℕ) (a : C(AddCircle T, ℝ)) :
    ‖toeplitzSection n a‖ ≤ ‖a‖ := by
```
(norm: the scoped L2 operator norm `Matrix.Norms.L2Operator`; `‖a‖` the sup norm.)

```lean
theorem continuous_mixed_moment_limit (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, a (-x) = a x) (hb : ∀ x, b (-x) = b x) (k : ℕ) :
    Tendsto (fun n : ℕ => (toeplitzSection n b * toeplitzSection n a ^ k).trace / (n : ℝ))
      atTop (𝓝 (∫ x, b x * a x ^ k ∂AddCircle.haarAddCircle)) := by

theorem continuous_inverse_trace_limit (a b : C(AddCircle T, ℝ))
    (ha : ∀ x, a (-x) = a x) (hb : ∀ x, b (-x) = b x)
    {m M : ℝ} (hm : 0 < m) (haBand : ∀ x, a x ∈ Icc m M) (hbBand : ∀ x, b x ∈ Icc m M) :
    Tendsto (fun n : ℕ => ((toeplitzSection n a)⁻¹ * toeplitzSection n b).trace / (n : ℝ))
      atTop (𝓝 (∫ x, b x / a x ∂AddCircle.haarAddCircle)) := by

theorem continuous_logdet_limit (a : C(AddCircle T, ℝ)) (ha : ∀ x, a (-x) = a x)
    {m M : ℝ} (hm : 0 < m) (haBand : ∀ x, a x ∈ Icc m M) :
    Tendsto (fun n : ℕ => Real.log (toeplitzSection n a).det / (n : ℝ))
      atTop (𝓝 (∫ x, Real.log (a x) ∂AddCircle.haarAddCircle)) := by

theorem continuous_whittle_kl_limit (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁))
      (multivariateGaussian 0 (toeplitzSection n a₀))).toReal / (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x))
        ∂AddCircle.haarAddCircle)) := by

theorem paper_whittle_kl_limit (f₀ f₁ : C(AddCircle (2 * Real.pi), ℝ))
    (h₀ : ∀ x, f₀ (-x) = f₀ x) (h₁ : ∀ x, f₁ (-x) = f₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, f₀ x ∈ Icc m M) (hb₁ : ∀ x, f₁ x ∈ Icc m M) :
    let a₀ := (2 * Real.pi) • f₀
    let a₁ := (2 * Real.pi) • f₁
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁))
      (multivariateGaussian 0 (toeplitzSection n a₀))).toReal / (n : ℝ)) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        (f₁ ω / f₀ ω - 1 - Real.log (f₁ ω / f₀ ω)))) := by
```

### 3b. Instantiation (PublicationRevision39.lean)

```lean
theorem stationary_filter_record_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σ : ℝ≥0)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) μ)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (n : ℕ) (offset : ℤ)
    (hS : (covarianceSection n (innovationCovariance ψ σ)).PosSemidef) :
    let X := fun t : ℤ => ((∑' j : ℕ, ψ j • innov (t - (j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    μ.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X (offset + i.val) ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ σ)) := by

theorem stable_filter_whittle_limit (c₀ ψ₀ c₁ ψ₁ : ℕ → ℝ) (s σ : ℝ) (hs1 : s < 1)
    (hσ : 0 < σ) (hc₀0 : c₀ 0 = 1) (hc₁0 : c₁ 0 = 1)
    (hc₀ : ∀ N, ∑ j ∈ Finset.range N, |c₀ (j + 1)| ≤ s)
    (hc₁ : ∀ N, ∑ j ∈ Finset.range N, |c₁ (j + 1)| ≤ s)
    (hψ₀ : Summable (fun j => ‖ψ₀ j‖)) (hψ₁ : Summable (fun j => ‖ψ₁ j‖))
    (hrec₀ : CurrentMM.IsReciprocal c₀ ψ₀) (hrec₁ : CurrentMM.IsReciprocal c₁ ψ₁) :
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer ψ₁ x‖ ^ 2 / ‖transfer ψ₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer ψ₁ x‖ ^ 2 / ‖transfer ψ₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T)))) := by

theorem passive_class_whittle_limit {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T)))) := by

theorem passive_gauss_radau_whittle_limit (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        Tendsto (fun n : ℕ => (InformationTheory.klDiv
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ)))
          (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
            (n : ℝ)) atTop
          (𝓝 ((1 / 2) * ∫ x, (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2 - 1 -
            Real.log (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2))
              ∂(AddCircle.haarAddCircle (T := T)))) := by

theorem passive_class_whittle_rate_paper {K K' : ℕ} {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (innov₀ : ℤ → Lp ℝ 2 μ₀) (innov₁ : ℤ → Lp ℝ 2 μ₁) (σ : ℝ≥0) (hσ : 0 < (σ : ℝ))
    (hind₀ : iIndepFun (fun t => (innov₀ t : Ω₀ → ℝ)) μ₀)
    (hind₁ : iIndepFun (fun t => (innov₁ t : Ω₁ → ℝ)) μ₁)
    (hLaw₀ : ∀ t, HasLaw (innov₀ t : Ω₀ → ℝ) (gaussianReal 0 σ) μ₀)
    (hLaw₁ : ∀ t, HasLaw (innov₁ t : Ω₁ → ℝ) (gaussianReal 0 σ) μ₁)
    (a κ c d W s : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) (offset₀ offset₁ : ℤ) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let X₀ := fun t : ℤ => ((∑' j : ℕ, g₀ j • innov₀ (t - (j : ℤ)) : Lp ℝ 2 μ₀) : Ω₀ → ℝ)
    let X₁ := fun t : ℤ => ((∑' j : ℕ, g₁ j • innov₁ (t - (j : ℤ)) : Lp ℝ 2 μ₁) : Ω₁ → ℝ)
    let ρ := fun ω : ℝ => ‖transfer (T := 2 * Real.pi) g₁ ω‖ ^ 2 /
      ‖transfer (T := 2 * Real.pi) g₀ ω‖ ^ 2
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (μ₁.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₁ (offset₁ + i.val) ω)))
      (μ₀.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₀ (offset₀ + i.val) ω)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (ρ ω - 1 - Real.log (ρ ω)))) := by

theorem eqreduced_passive_whittle_limit
    (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N Tr : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1),
      qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1),
      qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (σ : ℝ) (hσ : 0 < σ) :
    (let D := 1 - ks * W / (1 - as)
    let ab := as * D
    let κ := ks * D
    let V := sF2 + ks ^ 2 * sX2
    let A := ks * D * (1 - as) / V
    let w := fun i => (qtilde i * rate i) * (D - (1 - rate i)) / (D - ab)
    let w' := fun i => (qtilde' i * rate' i) * (D - (1 - rate' i)) / (D - ab)
    0 < D ∧ (∀ i, 1 - rate i < D) ∧ (∀ i, 1 - rate' i < D) ∧
    (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    D + κ * ∑ i, w i / (D - (1 - rate i)) = 1 ∧
    D + κ * ∑ i, w' i / (D - (1 - rate' i)) = 1 ∧
    κ * (D - ab) = A * V * D ∧
    (∀ (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 →
      ∀ (Ev : Set (ObservationRecord (N * Tr))), MeasurableSet Ev →
        (gaussianRecordLaw (N * Tr) (p1RepeatedMean N Tr (actualCohortImpulse as ks qtilde rate))
          variance).real Ev ≤ α₀ →
        (gaussianRecordLaw (N * Tr) (p1RepeatedMean N Tr (actualCohortImpulse as ks qtilde' rate'))
          variance).real Evᶜ ≤ β₀ →
        4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤
          N * (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2) * d ^ (2 * L + 1)) ^ 2)) ∧
    (let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T))))) := by

theorem eqreduced_passive_whittle_rate_paper {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (innov₀ : ℤ → Lp ℝ 2 μ₀) (innov₁ : ℤ → Lp ℝ 2 μ₁) (σ : ℝ≥0) (hσ : 0 < (σ : ℝ))
    (hind₀ : iIndepFun (fun t => (innov₀ t : Ω₀ → ℝ)) μ₀)
    (hind₁ : iIndepFun (fun t => (innov₁ t : Ω₁ → ℝ)) μ₁)
    (hLaw₀ : ∀ t, HasLaw (innov₀ t : Ω₀ → ℝ) (gaussianReal 0 σ) μ₀)
    (hLaw₁ : ∀ t, HasLaw (innov₁ t : Ω₁ → ℝ) (gaussianReal 0 σ) μ₁)
    (L : ℕ) (as ks c d W s : ℝ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (hks : 0 < ks)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hW : 0 < W)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1),
      qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1),
      qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (offset₀ offset₁ : ℤ) :
    let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    let X₀ := fun t : ℤ => ((∑' j : ℕ, g₀ j • innov₀ (t - (j : ℤ)) : Lp ℝ 2 μ₀) : Ω₀ → ℝ)
    let X₁ := fun t : ℤ => ((∑' j : ℕ, g₁ j • innov₁ (t - (j : ℤ)) : Lp ℝ 2 μ₁) : Ω₁ → ℝ)
    let ρ := fun ω : ℝ => ‖transfer (T := 2 * Real.pi) g₁ ω‖ ^ 2 /
      ‖transfer (T := 2 * Real.pi) g₀ ω‖ ^ 2
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (μ₁.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₁ (offset₁ + i.val) ω)))
      (μ₀.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₀ (offset₀ + i.val) ω)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (ρ ω - 1 - Real.log (ρ ω)))) := by
```

Other public theorems: `cCoeff_sub`, `symbolCoeff_sub`, `cCoeff_neg_real`, `symbolCoeff_neg`, `toeplitzSection_sub`,
`toeplitzSection_isHermitian`, `cCoeff_fourier`, `toeplitz_quadratic_bounds`, `toeplitz_eigenvalues_in_band`,
`toeplitz_weights_in_band`, `normalized_trace_abs_le`, `mixed_power_norm_le`, `even_symbol_trig_approx`,
`continuous_weighted_spectral_limit`, `toeplitzSection_one`, `toeplitzSection_posDef`, `whittle_integral_split`,
`haar_integral_eq_interval`, instance `factTwoPiPos`, `filterSymbol_complex`, `filter_toeplitzSection`, `transfer_neg`,
`filterSymbol_even`, `transfer_band`, `filterSymbol_band`, `cohort_filter_hypotheses`, `stable_filter_whittle_limit_actual`,
`half_haar_eq_paper`.

## 4. Route (matches the written proof)

1. Quadratic form `v·T_n(a)v = ∫ |Σ v_i e_i|² a` (re-proved for continuous symbols, no coefficient summability) gives the
   spectral band and `‖T_n(a)‖ ≤ ‖a‖∞`; `|tr A|/n ≤ ‖A‖`.
2. Even real trigonometric polynomials with finitely many real coefficients approximate any even continuous real symbol
   uniformly (`span_fourier_closure_eq_top` plus the even-real-part map, by span induction).
3. Trigonometric-polynomial mixed moments converge by the offset counting of Revisions 24/27/30
   (`full_band_covariance_fourier_trace`).
4. Telescoping in a normed ring (`mixed_power_norm_le`) controls `T_n(b)T_n(a)^k` and `b a^k` uniformly in `n`.
5. Polynomial approximation of `x⁻¹` and `log` on `[m,M]` with the eigenvalue/eigenbasis-weight trace functionals
   (Revisions 28/30, `inverse_log_limits_of_monomials`) gives the inverse-trace and log-determinant limits.
6. The exact finite Gaussian KL formula (Revision 26/30, `gaussian_record_kl_rate`) gives the KL limit.
7. For the model: the closed-loop impulse response `g = h/κ` has reciprocal `clRecip` (existing
   `p1_closed_loop_reciprocal`), the Cauchy product gives `(1-P)Ψ = 1` on the circle, so the symbol `σ|Ψ|²` is continuous,
   even, and lies in `[σ/(1+s)², σ/(1-s)²]`; its continuous-symbol section is the actual covariance convolution, and the record
   law of the stationary filter is that Gaussian (`stationary_filter_record_law`, from Revisions 29/31).

## 5. Differences from the paper

1. **Evenness.** The Lean symbols carry the hypothesis `a (-x) = a x`. The paper's symbols are covariance symbols of real
   stationary records, which are automatically even; in the instances the evenness is derived (`filterSymbol_even`), not
   assumed. For a non-even real symbol the section built from real Fourier coefficients is that of the even part, so the
   mixed-moment limit would be false; the hypothesis is necessary in this formulation.
2. **Normalization.** 39a works on `AddCircle T` (any `T > 0`) with Haar probability measure, i.e. `dω/(2π)` after
   rescaling, and states the limit as `(1/2)∫(a₁/a₀ - 1 - log(a₁/a₀)) dHaar`. `paper_whittle_kl_limit` and
   `passive_class_whittle_rate_paper`/`eqreduced_passive_whittle_rate_paper` give the paper's
   `(4π)⁻¹∫_{-π}^{π}[f₁/f₀ - 1 - log(f₁/f₀)]dω` exactly, with `a_i = 2π f_i` on `AddCircle (2π)`.
3. **Toeplitz convention.** Entry `(i,j)` is `Re ∫ e^{-i(i-j)x} a(x) dHaar`; for even real `a` this is the `(i-j)` Fourier
   coefficient, i.e. the paper's lag covariance.
4. **KL direction.** `KL(P₁⁽ⁿ⁾ ‖ P₀⁽ⁿ⁾)` with `P_i = N(0, T_n(a_i))`, ratio `a₁/a₀`, as in the paper.
5. **Theorem 6.1 instance.** The model class hypotheses are copied from the existing passive-cost Lean
   (`p1_thm_passive_cost_matched`: rates `1 - r_i = c + d s_i`, `|s_i| ≤ 1`, nonnegative merged weights summing to at most
   `W`, `|a| + κ W/(1-c-d) ≤ s < 1`, `κ > 0`). The passive record is the stationary output `x_t = Σ_j g_j ξ_{t-j}` of i.i.d.
   `N(0,σ)` news with `g = h/κ` (the normalization the existing `obsLaw` uses); `σ` is the news variance. The spectral ratio is
   `ρ = |Ψ₁/Ψ₀|²` with `Ψ` the transfer of `g`; it equals the paper's `|H₁/H₀|²` because both economies share `κ`.
   The two records may live on different probability spaces with arbitrary start dates.
6. **Theorem 5.4 instance.** The reduced-form equilibrium records are represented, as in the existing
   `p1_eqreduced_minimax_lower_bound_uniform`, by the cohort impulse with effective parameters `(as, ks, qtilde, rate)` on the
   grid compositions; `eqreduced_passive_whittle_limit` returns that theorem's full conclusion together with the Whittle
   limit, under the same hypotheses plus `σ > 0`. That these effective parameters are the equilibrium's reduced form is the
   content of Theorem 5.4(i) as already formalized (`p1_eq_realize_D`); it is not re-proved here.
7. **Satisfiability.** The continuous-symbol theorems are satisfied by any constant positive symbols; the 6.1 instance
   by `passive_gauss_radau_whittle_limit`, whose witnesses come from `p1_gauss_radau_general_K_exists`, with e.g.
   `a = 0, κ = 1, c = d = 0.1, W = 0.1, s = 1/8`; the 5.4 instances use exactly the hypotheses of the existing theorem.

## 6. What remains open

* **Exact order in 6.1(i).** The paper's claim that the divergence rate is of *exact order* `(Δη)^{4K-2}` needs the
  expansion `u = c(ω)ε + o(ε)`, the non-vanishing of `∫c²` (harmonic-function argument) and the integrand sandwich applied
  under the integral. Only the integrand sandwich (`p1_whittle_kl_integrand_sandwich`) exists; the rest is not formalized.
* **Finite-record bound for the stationary law.** The existing finite-`T` KL bound `≤ C T ε²` is for the burn-in law
  `obsLaw M T`; the corresponding bound for the stationary record (spectral sandwich of Toeplitz sections) and the passage
  `M → ∞` are not formalized here.
* **Almost-sure likelihood limit** for merely continuous (non-Wiener) symbols is not redone; Revision 31 proves it for
  summable covariances, which covers every instance in this file (the impulse responses are absolutely summable).
* Stein/Chernoff error exponents in the supplement are not formalized.

## 7. Axiom receipt

```
'Paper1Revision39.cCoeff_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.symbolCoeff_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.cCoeff_neg_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.symbolCoeff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitzSection_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitzSection_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.cCoeff_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitz_quadratic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitz_eigenvalues_in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitz_weights_in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitz_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.normalized_trace_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.mixed_power_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.even_symbol_trig_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.continuous_mixed_moment_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.continuous_weighted_spectral_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitzSection_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.toeplitzSection_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.continuous_inverse_trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.continuous_logdet_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.whittle_integral_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.continuous_whittle_kl_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.factTwoPiPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.haar_integral_eq_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.paper_whittle_kl_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.filterSymbol_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.filter_toeplitzSection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.transfer_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.filterSymbol_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.transfer_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.filterSymbol_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.stable_filter_whittle_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.stationary_filter_record_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.cohort_filter_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.passive_class_whittle_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.passive_gauss_radau_whittle_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.eqreduced_passive_whittle_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.stable_filter_whittle_limit_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.half_haar_eq_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.passive_class_whittle_rate_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.eqreduced_passive_whittle_rate_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
```


---

# Revisions 39b–39d (follow-up: the open items of Section 6)

Files: `PublicationRevision39b.lean`, `PublicationRevision39c.lean`, `PublicationRevision39d.lean` with
`PublicationRevision39bAxioms.lean`, `PublicationRevision39cAxioms.lean`, `PublicationRevision39dAxioms.lean`.
All compile with `-DwarningAsError=true` (oleans in `/home/claude/leanbuild/olean/`), contain no forbidden token,
and all 19 public theorems use only `propext`, `Classical.choice`, `Quot.sound` (receipt at the end).
In 39b the helpers `fourier_nat_pow` and `shiftedLag_*` are public.

## A. Stationary finite-record bound (39b), used by Theorem 7.4(ii) and Theorem 6.1

**Paper (Supplement S18, proof of the 7.4 lower bound, "Information"):**

> Write $N=T+1$ and $\Sigma_\pm$ for the $N\times N$ Toeplitz covariances of the two stationary Gaussian pricing-error
> records. Their spectra are $f_\pm=\sigma_e^2/(2\pi |1-\Phi_\pm|^2)$. [...] Counting entries on each diagonal and applying
> Parseval to the covariance coefficients gives $\|\Sigma_+-\Sigma_-\|_F^2\le C N\|\Delta\phi\|_2^2$. [...] The Gaussian
> divergence is $\tfrac12\sum_i(\lambda_i-1-\log\lambda_i)\le C\|\Sigma_-^{-1/2}(\Sigma_+-\Sigma_-)\Sigma_-^{-1/2}\|_F^2\le C'(T+1)\delta^2.$
> [...] Adding an independent fundamental of common law preserves KL. Mapping to the summed price record cannot increase it.

The same argument is the finite-record bound "KL(P_1^T‖P_0^T) ≤ C T ε²" in the proof of `prop:passive`.

**Lean (verbatim):**

```lean
theorem gaussian_kl_le_frobenius (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hSl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (S*ᵥx))
    (hSu : ∀ x : Fin n → ℝ, x ⬝ᵥ (S*ᵥx) ≤ M*(∑ i, (x i)^2))
    (hTl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (T*ᵥx)) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
      (multivariateGaussian 0 S) ≤
        ENNReal.ofReal (M / (2 * m^3) * ∑ i, ∑ j, (T i j - S i j)^2) := by

theorem ar_record_symbol {T : ℝ} [Fact (0 < T)] (φ ψ : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφ : Summable fun j => ‖φ j‖) (hψ : Summable fun j => ‖ψ j‖)
    (hbudget : (∑' j, ‖φ j‖) ≤ 1 - m) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j * ψ (k-j)) (x : AddCircle T) :
    ‖arSymbol φ x‖ ≤ 1 - m ∧
      covarianceFourier T (innovationCovariance ψ σ) x =
        ((σ / ‖1 - arSymbol φ x‖^2 : ℝ) : ℂ) ∧
      filterSymbol ψ σ x = σ / ‖1 - arSymbol φ x‖^2 ∧
      filterSymbol ψ σ x ∈ Icc (σ / 4) (σ / m^2) := by

theorem stationary_ar_record_kl_le (φp ψp φm ψm : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφp : Summable fun j => ‖φp j‖) (hψp : Summable fun j => ‖ψp j‖)
    (hφm : Summable fun j => ‖φm j‖) (hψm : Summable fun j => ‖ψm j‖)
    (hbp : (∑' j, ‖φp j‖) ≤ 1 - m) (hbm : (∑' j, ‖φm j‖) ≤ 1 - m)
    (hψp0 : ψp 0 = 1) (hψm0 : ψm 0 = 1)
    (hrecp : ∀ k, ψp (k+1) = ∑ j ∈ Finset.range (k+1), φp j * ψp (k-j))
    (hrecm : ∀ k, ψm (k+1) = ∑ j ∈ Finset.range (k+1), φm j * ψm (k-j)) (n : ℕ) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψp σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψm σ))) ≤
      ENNReal.ofReal (512 / m^10 * n * ∑' j, (φp j - φm j)^2) := by

theorem stationary_ar_observed_kl_le {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (φp ψp φm ψm : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφp : Summable fun j => ‖φp j‖) (hψp : Summable fun j => ‖ψp j‖)
    (hφm : Summable fun j => ‖φm j‖) (hψm : Summable fun j => ‖ψm j‖)
    (hbp : (∑' j, ‖φp j‖) ≤ 1 - m) (hbm : (∑' j, ‖φm j‖) ≤ 1 - m)
    (hψp0 : ψp 0 = 1) (hψm0 : ψm 0 = 1)
    (hrecp : ∀ k, ψp (k+1) = ∑ j ∈ Finset.range (k+1), φp j * ψp (k-j))
    (hrecm : ∀ k, ψm (k+1) = ∑ j ∈ Finset.range (k+1), φm j * ψm (k-j)) (n : ℕ)
    (R : Measure F) [IsProbabilityMeasure R]
    (observe : EuclideanSpace ℝ (Fin n) × F → Y) (ho : Measurable observe) :
    klDiv (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψp σ))).prod R).map observe)
      (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψm σ))).prod R).map observe) ≤
      ENNReal.ofReal (512 / m^10 * n * ∑' j, (φp j - φm j)^2) := by

theorem stationary_ar_price_kl_le (φp ψp φm ψm : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφp : Summable fun j => ‖φp j‖) (hψp : Summable fun j => ‖ψp j‖)
    (hφm : Summable fun j => ‖φm j‖) (hψm : Summable fun j => ‖ψm j‖)
    (hbp : (∑' j, ‖φp j‖) ≤ 1 - m) (hbm : (∑' j, ‖φm j‖) ≤ 1 - m)
    (hψp0 : ψp 0 = 1) (hψm0 : ψm 0 = 1)
    (hrecp : ∀ k, ψp (k+1) = ∑ j ∈ Finset.range (k+1), φp j * ψp (k-j))
    (hrecm : ∀ k, ψm (k+1) = ∑ j ∈ Finset.range (k+1), φm j * ψm (k-j)) (n : ℕ)
    (R : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure R] :
    klDiv (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψp σ))).prod R).map (fun p => p.1 + p.2))
      (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψm σ))).prod R).map (fun p => p.1 + p.2)) ≤
      ENNReal.ofReal (512 / m^10 * n * ∑' j, (φp j - φm j)^2) :=
```

**Differences.** (1) The AR model is the Revision 33 convention: `x_t = Σ_j φ_j x_{t-j-1} + ξ_t`, `Φ(w) = Σ φ_j w^{j+1}`,
causal solution `ψ` (`ψ₀ = 1`, `ψ_{k+1} = Σ_{j≤k} φ_j ψ_{k-j}`), stability `Σ|φ_j| ≤ 1-m`. The paper's spectral bounds are
derived from it (`[σ/4, σ/m²]`), and the constant is explicit, `C = 512/m¹⁰`, independent of `σ` and `n`. (2) The laws are the
Toeplitz Gaussians `N(0, covarianceSection n (innovationCovariance ψ σ))`; that these are the actual stationary record laws is
`stationary_filter_record_law` (Revision 39) and Revision 29. (3) The price extension is data processing of `P ⊗ R` under
`(x, f) ↦ x + f`, with `R` any law of the fundamental segment (for example the random-walk segment), independent of `x` and common
to both models. (4) The record length is `n` (the paper's `N = T + 1`).

## B. Exact order of the passive divergence rate in Theorem 6.1(i) (39c)

**Paper:** Theorem 6.1(i): "[...] whose Kullback--Leibler divergence per observation is of exact order $(\Delta\eta)^{4K-2}$";
Supplement `prop:passive`(iii): "$I=\Theta((\Delta\eta)^{4K-2})$", with constants depending only on K, the stability margin, the
rate interval, the total weight and the construction. The written proof expands the spectral ratio and uses a harmonic-function
argument that the leading term does not vanish identically.

**Lean (verbatim):**

```lean
theorem whittle_integrand_quadratic_lower (v B : ℝ) (hv : 0 < v) (hvB : v ≤ B) (hB : 1 ≤ B) :
    (v - 1)^2 / (2 * B) ≤ v - 1 - Real.log v := by

theorem ar_whittle_rate_bounds (φ₀ ψ₀ φ₁ ψ₁ : ℕ → ℝ) (m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ)
    (hφ₀ : Summable fun j => ‖φ₀ j‖) (hψ₀ : Summable fun j => ‖ψ₀ j‖)
    (hφ₁ : Summable fun j => ‖φ₁ j‖) (hψ₁ : Summable fun j => ‖ψ₁ j‖)
    (hb₀ : (∑' j, ‖φ₀ j‖) ≤ 1 - m) (hb₁ : (∑' j, ‖φ₁ j‖) ≤ 1 - m)
    (hψ₀0 : ψ₀ 0 = 1) (hψ₁0 : ψ₁ 0 = 1)
    (hrec₀ : ∀ k, ψ₀ (k+1) = ∑ j ∈ Finset.range (k+1), φ₀ j * ψ₀ (k-j))
    (hrec₁ : ∀ k, ψ₁ (k+1) = ∑ j ∈ Finset.range (k+1), φ₁ j * ψ₁ (k-j))
    (J : ℕ) (hJ : 1 ≤ J) (hzero : ∀ i, i + 1 < J → φ₁ i = φ₀ i) :
    let rate := (1 / 2) * ∫ x, (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x - 1 -
        Real.log (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 rate) ∧
      ((∑' j, ‖φ₁ j - φ₀ j‖)^2 ≤ m^2 * |φ₁ (J-1) - φ₀ (J-1)| / 2 →
        m^2 / 64 * (φ₁ (J-1) - φ₀ (J-1))^2 ≤ rate) ∧
      rate ≤ 512 / m^10 * ∑' j, (φ₁ j - φ₀ j)^2 := by

theorem passive_class_whittle_order {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let G := ∑ i, w i * sn i ^ J - ∑ i, w' i * sn' i ^ J
    let E := 2 * W * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 I) ∧
      I ≤ 512 / (1 - s)^10 * (κ * E)^2 ∧
      ((κ * E)^2 ≤ (1 - s)^2 * (κ * d ^ J * |G|) / 2 →
        (1 - s)^2 / 64 * (κ * d ^ J * G)^2 ≤ I) := by

theorem passive_gauss_radau_exact_order (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ) (gK : ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧ 0 < gK ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * K))
        let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
            Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
              ∂(AddCircle.haarAddCircle (T := T))
        Tendsto (fun n : ℕ => (klDiv
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ)))
          (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
            (n : ℝ)) atTop (𝓝 I) ∧
          I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * (d ^ (2 * K - 1))^2 ∧
          (κ * C^2 * d ^ (2 * K - 1) ≤ (1 - s)^2 * W * gK / 2 →
            (1 - s)^2 / 64 * κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2 ≤ I) := by
```

**Route and differences.**
* The lower bound replaces the expansion and harmonic-function argument by an exact Fourier argument. With `D = (Φ₁ − Φ₀)H₁`,
  `ρ = f₁/f₀ = |1 + D|²`, so `ρ − 1 = 2 Re D + |D|²`. `D` is causal with first coefficient `φ₁_{J−1} − φ₀_{J−1}` at frequency `J`,
  so the `J`-th Fourier coefficient of `ρ − 1` equals that tap gap up to `∫|D|² ≤ (L/m)²`. Cauchy–Schwarz and
  `v − 1 − log v ≥ (v−1)²/(2B)` on `(0, B]` give `I ≥ (m²/64)(Δφ_{J−1})²`. The upper bound is the limit of the 39b bound.
* For the Gauss/Gauss–Radau pair, `Δφ_j = κ Δk_j`; `Δk_j = 0` for `j < 2K−1`; `Δk_{2K−1} = W d^{2K−1} g_K` (binomial expansion and
  moment matching); and `Σ|Δk| ≤ 2W d^{2K−1}/(1−c−d)^{2K}` (existing `p1_matched_kernel_gap_l1`). Hence
  `c₁ (Δη)^{4K−2} ≤ I ≤ c₂ (Δη)^{4K−2}` with `d = Δη`, `c₁ = (1−s)² κ² W² g_K²/64`, `c₂ = 512 κ² C²/(1−s)¹⁰`,
  `C = 2W/(1−c−d)^{2K}`. The lower bound holds once `κ C² d^{2K−1} ≤ (1−s)² W g_K/2`, an explicit small-spacing condition, which
  matches the paper's "as the separation shrinks". The constants are uniform in `d` while `c + d` stays below a fixed `λ < 1` and
  `s` is the common stability index; `g_K > 0` depends only on `K`.
* The model class is the existing Lean class (rates `1 − r_i = c + d s_i`). `I` is the limit of the actual normalized divergences of
  the stationary Toeplitz Gaussian record laws and is identified with the Whittle integral `½∫(ρ − 1 − log ρ)`, `ρ = f₁/f₀`. The
  paper's interval normalization follows from `half_haar_eq_paper` with `T = 2π`.
* `passive_class_whittle_order` also covers the grid compositions of Theorem 5.4(iv) (moment matching from
  `p1_grid_matched_moments`); no separate 5.4 corollary was written.
* Parts (i) and (ii) of `prop:passive` (single group against a symmetric pair; the two-group τ pair) are not instantiated.

## C. Almost-sure likelihood limit for continuous symbols (39d)

```lean
theorem continuous_symbol_likelihood_as_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M)
    (Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (hY : ∀ n, Measurable (Y n))
    (hLaw : ∀ n, μ.map (Y n) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (toeplitzSection n a₁)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((Y n ω ⬝ᵥ ((1/2 : ℝ) • ((toeplitzSection n a₀)⁻¹ - (toeplitzSection n a₁)⁻¹)) *ᵥ Y n ω) +
        (Real.log (toeplitzSection n a₀).det - Real.log (toeplitzSection n a₁).det) / 2) / (n : ℝ))
        atTop (𝓝 ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x))
          ∂AddCircle.haarAddCircle)) := by
```

This removes the summability (Wiener-class) assumption of Revision 31's almost-sure Whittle limit; the records need not be nested.

## D. Still open

* **Stein/Chernoff error exponents** (Supplement `prop:passive`: "at fixed type-I error the likelihood-ratio test's type-II error
  decays at exponential rate $I$ (Stein's lemma), and both errors decay at the Chernoff-information rate"): **not formalized.**
  Available: a.s. convergence of the normalized log-likelihood statistic (39d, Revision 31) and the rate identification. Missing:
  identifying that quadratic statistic with the log Radon–Nikodym derivative of the two multivariate Gaussian laws, the
  change-of-measure bound for the type-II error, the converse, and the Chernoff-information limit.
* The burn-in passage `M → ∞` from the existing `obsLaw M T` to the stationary law (the statements above use the stationary law
  directly).

## E. Axiom receipt (39b–39d)

```
'Paper1Revision39.gaussian_kl_le_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.fourier_nat_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.shiftedLag_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.shiftedLag_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.shiftedLag_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.shiftedLag_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.shiftedLag_sq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.shiftedLag_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.ar_record_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.stationary_ar_record_kl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.stationary_ar_observed_kl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.stationary_ar_price_kl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.whittle_integrand_quadratic_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.ar_whittle_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.ar_whittle_rate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.cohort_ar_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.passive_class_whittle_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.passive_gauss_radau_exact_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision39.continuous_symbol_likelihood_as_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
```
