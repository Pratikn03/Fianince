# Revision 40 correspondence note (agent W5, items 12 and 6)

Files: `PublicationRevision40a.lean` (Gaussian quadratic forms), `PublicationRevision40b.lean`
(least squares on a finite record), `PublicationRevision40c.lean` (stationary Gaussian
pricing-error record), `PublicationRevision40.lean` (Theorem 6.2, Theorem 7.3(iv)), with
`...Axioms.lean` for each. Lean 4.34.1, pinned Mathlib, `-DwarningAsError=true`, axioms
`propext, Classical.choice, Quot.sound` only (`rowIdx_injective` uses only `propext, Quot.sound`).
Specification: `ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.tex` (Theorems
`n:passiveupper` and `n:eqcut`) and the online supplement (Section `sec:eqcut`, proof of (iv)).

## Common model and law

The record is a vector `y : EuclideanSpace ℝ (Fin n)` with law
`multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ σ))`, where `ψ` is the
causal impulse response of the autoregression (hypotheses `ψ 0 = 1` and the convolution
recursion; `causal_inverse_spec` constructs such a `ψ`, so they are satisfiable and they
determine `ψ`). `actual_error_record_law` proves that this is the law of `n` consecutive values
of the actual stationary process `x_t = ∑_j ψ_j e_(t-j)` (an `L²` series) built from independent
`N(0,σ)` innovations on any probability space. `causal_error_section_margins` derives from the
recursion and the tap-mass bound `∑|φ_j| ≤ 1-m`: symbol in `[σ/4, σ/m²]`, every section positive
definite with `‖Γ_n‖ ≤ σ/m²`, `|γ_k| ≤ σ/m²`, absolutely and square summable covariances,
evenness, and the Gram floor `σ/4` (spectral floor).

The least-squares estimator (`olsGram`, `olsTarget`, `olsFit`, `rowIdx`, `windowProduct`):
with `l` lags, regression rows are the dates `t = l, …, n-1` (`T = n - l` rows); row `k` regresses
`y_(k+l)` on `y_(k+l-1), …, y_(k)`; `olsFit = Ĝ⁻¹ v̂` with `Ĝ = T⁻¹ ∑ X_t X_tᵀ`, `v̂ = T⁻¹ ∑ X_t y_t`.

```lean
def rowIdx {n l : ℕ} (k : Fin (n-l)) (s : Fin (l+1)) : Fin n :=
  ⟨k.val + l - s.val, by have := k.isLt; have := s.isLt; omega⟩

def windowProduct (n l : ℕ) (s s' : Fin (l+1)) (y : Fin n → ℝ) : ℝ :=
  (∑ k : Fin (n-l), y (rowIdx k s) * y (rowIdx k s')) / ((n-l : ℕ) : ℝ)

def olsGram (n l : ℕ) (y : Fin n → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j => windowProduct n l i.succ j.succ y

def olsTarget (n l : ℕ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun i => windowProduct n l i.succ 0 y)

def olsFit (n l : ℕ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y)⁻¹ (olsTarget n l y)
```

Probability inputs, proved: `standard_normal_moments` (`E Z² = 1`, `E Z⁴ = 3`, from the mgf),
`weighted_chi_square_second_moment`, and the matrix-form Wick/Isserlis identity

```lean
theorem gaussian_quadratic_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian) :
    ∃ hW : (CFC.sqrt S * A * CFC.sqrt S).IsHermitian,
      Integrable (fun y : EuclideanSpace ℝ ι => (y ⬝ᵥ A *ᵥ y - (S * A).trace)^2)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) ∧
      (∫ y, (y ⬝ᵥ A *ᵥ y - (S * A).trace)^2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) =
        2 * ∑ i, (hW.eigenvalues i)^2
```

with the bound `≤ 2‖S‖²‖A‖_F²` (`gaussian_quadratic_second_moment_le`). Every Gram entry and every
centred score entry is such a quadratic form (`window_matrix_evaluation`, `window_matrix_trace`,
`residual_matrix_evaluation`, `residual_matrix_trace`), with Frobenius energies `≤ 1/T` and
`≤ (1+∑|φ_j|)²/T` (`window_matrix_frobSq_le`, `residual_matrix_frobSq_le`). Chebyshev through
Revision 23's `frobenius_error_mean_le` and `bad_event_le_mean_div`, and Revision 23's
`normal_equation_error_le`, give

```lean
theorem ols_tap_confidence (n l : ℕ) (hln : l < n) (γ : ℤ → ℝ)
    (heven : ∀ k, γ (-k) = γ k) (φ tail : EuclideanSpace ℝ (Fin l)) (σ K u : ℝ)
    (hσ : 0 < σ) (hu : 0 < u)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef)
    (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K)
    (hG : ∀ x, (σ/4)*‖x‖^2 ≤
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) x, x⟫_ℝ)
    (htrue : lagVector l (fun k : ℕ => γ k) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) φ + tail)
    (hφ : ∑ j, |φ j| ≤ 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n γ)).real
      {y | ¬ ((olsGram n l y).PosDef ∧ ‖olsFit n l y - φ‖ ≤ 8*(u+‖tail‖)/σ)} ≤
      128*(l:ℝ)^2*K^2/(σ^2*((n-l : ℕ) : ℝ)) + 8*(l:ℝ)*K^2/(((n-l : ℕ) : ℝ)*u^2)
```

```lean
theorem causal_ols_tap_rate (n l : ℕ) (hl : 0 < l) (hln : l < n) (φ ψ : ℕ → ℝ)
    (ρ m σ β : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m) (hσ : 0 < σ) (hβ : 0 < β)
    (hφ : Summable fun j => ‖φ j‖) (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j))
    (hT : 128*(l:ℝ)^2/(m^4*β) ≤ ((n-l : ℕ) : ℝ)) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ ((olsGram n l y).PosDef ∧
        ‖olsFit n l y - taps‖ ≤ 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) +
          (∑' j, ‖φ (l+j)‖)/m^2))} ≤ 2*β
```


## Item 6: Theorem 7.3(iv)

Paper statement (main text, Theorem `n:eqcut`(iv)), quoted:

```latex
\item[(iv)] \emph{One passive record learns it, at a rate free of the spacing.} Observe one stationary record $x_1, \dots, x_T$ of the pre-cut principal equilibrium's pricing error with Gaussian news, effective budget at most $1 - m$, primitive weight in $[W_{\min}, \bar W]$, pre-cut root $D \ge \max(D_{\min},\bar r)+\mu$, and $\partial_D F \ge \nu$ on an interval $[D_\theta - \delta_1, 1]$ with $D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$. The record's first autoregressive coefficient is $\phi_0 = 1 + \bar a - D$. Let $\hat\phi$ be the least-squares coefficients of $x_t$ on $L = \lceil \log T / (2\log(1/\bar r)) \rceil$ own lags, $\hat D = 1 + \bar a - \hat\phi_0$, and, with $a^* = \bar a/\hat D$, $\kappa^* = \kappa_-(\hat D)/\hat D$ and $\hat\Psi(z) = \sum_{j < L} \hat\phi_j z^{-(j+1)}$,
  \[
    \hat S_M(z) = \frac{\hat\phi_0 - a^* + (\hat D - z)\{\hat\Psi(z) - a^*/z\}}{\kappa^*(\hat D - \bar a)}, \qquad z \in [\bar r + \mu, 1].
  \]
  Take the largest root of~\eqref{eq:Fcut} with $\hat S_M$ in place of $S_M$ on $[\max(D_{\min},\bar r)+\mu,1]$ and evaluate~(i). Use a fixed fallback if the plug-in is undefined or no root is found. Then with probability at least $1 - 3\beta$,
  \[
    |\hat S^*_\theta - S^*_\theta| \le C\, (\log T)\, T^{-\gamma/2}, \qquad \gamma = \frac{\log\{(\bar r + \mu)/\bar r\}}{\log(1/\bar r)} \in (0, 1),
  \]
  with $C$ depending only on $(\beta, m, \mu, \nu, \delta_1, \bar r, W_{\min}, \bar W)$ and the dealer primitives, not on the number of groups or the spacing of their memories.
```

Supplement, Step 1 (tap error), quoted:

```latex
\emph{Step 1.} The proof of Main Theorem~\ref{M-n:passiveupper} uses only that the autoregressive coefficients are nonnegative with sum at most $1 - m$; it applies verbatim to the regression of $x_t$ on $L$ own lags with the theorem's $a$ set to zero and $\theta_j = \phi_j$. Hence, with probability at least $1 - 3\beta$ and for $T \ge 128L^2/(m^4\beta)$, $E_\phi = \|\hat\phi - \phi_{0:L-1}\|_2 \le 8\sqrt L\{(m\sqrt{T\beta})^{-1} + \rho_L/(m^2\beta)\}$ [...] With $L = \lceil \log T/(2\log(1/\bar r))\rceil$, $\bar r^L \le T^{-1/2}$ and $E_\phi \le C\sqrt L\, T^{-1/2}$; also $|\hat D - D| = |\hat\phi_0 - \phi_0| \le E_\phi$.
```

Lean, verbatim:

```lean
def errorCutFromRecord (n l : ℕ) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin n))
    (a θ floor : ℝ) (impact : ℝ → ℝ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else
    if (olsGram n l y).PosDef then priceCutFromFit hl (olsFit n l y) a θ floor impact else none
```

```lean
theorem uniform_finite_population_error_rate
    (a t c θ b μ f δ ν M U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U)
    (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ →
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ) 1),
        ν ≤ deriv (fun u => u-1+θ*dealerImpact a t c u*finiteStieltjes s w r u) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))
      let γ := Real.log ((b+μ)/b)/Real.log (1/b)
      P.real {y | ¬ ∃ est, errorCutFromRecord n (fitOrder b n) hl y a θ f (dealerImpact a t c)
          = some est ∧
        |est-priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
          J*Real.log n*(n:ℝ)^(-γ/2)} ≤ β
```

Tap-error export (for W2's 7.4(iii)):

```lean
theorem equilibrium_tap_error_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, 0 < fitOrder b n ∧ fitOrder b n < n ∧
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let l := fitOrder b n
      let taps : EuclideanSpace ℝ (Fin l) :=
        WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ ((olsGram n l y).PosDef ∧
          ‖olsFit n l y - taps‖ ≤ C*Real.sqrt l*(n:ℝ)^(-(1/2):ℝ))} ≤ β
```

### Dictionary

| Paper | Lean |
| --- | --- |
| dealer primitives `(ā, A, σ_F², σ_ξ²)` | `a = ā`, `t = 2Aσ_Fσ_ξ`, `c = 2Aσ_F²`; `dealerImpact a t c z = z·c/((z-a)+√((z-a)²-t²)) = κ_-(z)` (Revision 33 rationalization), `D_min = a + t` |
| search floor `max(D_min, r̄) + μ` | `f` with `a + t < f` and `b + μ ≤ f` (`b = r̄`) |
| record `x_1,…,x_T` | `y : EuclideanSpace ℝ (Fin n)`, `n = T`, law above with `ψ` the causal inverse of the pre-cut effective taps `populationTap s w r D a (κ_-(D))` |
| `L = ⌈log T/(2 log(1/r̄))⌉` | `fitOrder b n = ⌈log n/(-2 log b)⌉₊` |
| `φ̂` least squares on `L` own lags | `olsFit n (fitOrder b n) y` |
| `D̂`, `a*`, `κ*`, `Ψ̂`, `Ŝ_M`, largest root, formula (i) | `priceCutFromFit` (Revision 32): `fittedDealerRoot`, `reconstructedStieltjes`, `fittedARTransform`, `selectPrincipalRoot` (supremum of the zero set on `[f,1]`), `priceCutBudget` |
| pre-cut root `D`, post-cut principal root `D_θ` | `D` with `hPre`, `R` with `hPost`; the slope hypothesis on `[R-δ,1]` makes `R` the largest root on `[f,1]` |
| `∂_D F ≥ ν` on `[D_θ-δ_1,1]`, `D_θ-δ_1 ≥ floor` | `ν ≤ deriv F` on `interior (Icc (R-δ) 1)`, `f ≤ R-δ` |
| weight in `[W_min, W̄]`, memories `≤ r̄` | `M ≤ ∑ w ≤ U`, `r i ∈ [0,b]`, `w i ≥ 0` |
| effective budget `≤ 1-m` | `a/D + (κ_-(D)/D)·S_(h_D M)(1) ≤ 1-m` (= `∑_j |φ_j|`, Revision 33 `finite_population_ar_budget`) |
| `γ = log((r̄+μ)/r̄)/log(1/r̄)` | `Real.log ((b+μ)/b)/Real.log (1/b)` |
| `S*_θ` | `priceCutBudget a R (S_M(1)) (S_M(R))` = `1-(1-ā/D_θ)S_M(1)/S_M(D_θ)` |

### Differences (all in the direction of a stronger Lean statement unless noted)

1. Probability `≥ 1 - β` instead of `≥ 1 - 3β` (the Lean failure event is the union of two
   Chebyshev events at level `β/2`). The constant `J` depends on `β`, as in the paper.
2. The bad event includes abstention: if the sample Gram matrix is singular or the root search
   or a ratio guard fails, the estimator returns `none` and this counts as failure. The paper
   allows any fixed fallback; the Lean guarantee says the estimate is defined and accurate.
3. `θ > 0` is assumed; `θ = 0` is handled separately by `full_cut_error_budget` (returns `ā`).
4. The constant `J` is stated as depending on `(a,t,c,θ,b,μ,f,δ,ν,M,U,m,β)`; `θ` and `f` are fixed
   in the paper's statement, and `f` is a function of the dealer primitives, `r̄` and `μ`. It does
   not depend on the population, its number of atoms, the spacing, `D`, `R` or the innovation
   variance `σ` (any `σ > 0` is allowed; it cancels).
5. Inherited from Revision 32: `D̂` is projected onto `[f,1]` (`fittedDealerRoot`) before the
   reconstruction; since `D ∈ [f,1]` the projection does not increase `|D̂ - D|`.
6. "Eventually in `T`" is stated as `∀ᶠ n in atTop` (a population-independent threshold `T_0`);
   the paper's `C` implicitly covers small `T`, where the bound is not claimed in Lean.
7. Finite populations only (as the paper's machine-checked scope says).

**Status: FULLY closed** for finite populations, end to end from the stationary Gaussian law
of the record (identified with the actual process by `actual_error_record_law`) to the budget
error, with the paper's exponent and the `log T` factor, uniform constants.

## Item 12: Theorem 6.2

Paper statement (main text, Theorem `n:passiveupper`), quoted:

```latex
\begin{theorem}[One passive pricing-error record attains the rates]\label{n:passiveupper}
Fix known $(a, \kappa)$ with $a \ge 0$, $\kappa > 0$, and a margin $m \in (0, 1)$. Consider positive economies ($w_i \ge 0$) with budget $S \le 1 - m$, memory rates at most $\bar r < 1$ and total merged weight at most $\bar W$, observed through one stationary record $x_{1-L}, \dots, x_T$ of~\eqref{eq:baseline} with $v_t \equiv 0$ and i.i.d.\ $N(0, \sigma^2)$ news. Let $\hat\theta \in \R^L$ be the least-squares coefficients of $x_t - a x_{t-1}$ on $(x_{t-1}, \dots, x_{t-L})$, $\hat k = \hat\theta / \kappa$ and $\hat S = a + \sum_{j < L} \hat\theta_j$. For $\beta \in (0, 1/3)$ and $T \ge 128 L^2 / (m^4 \beta)$, with probability at least $1 - 3\beta$,
\[
  \|\hat k - (k_0, \dots, k_{L-1})\|_2 \le \frac{8\sqrt{L}}{\kappa}\Bigl(\frac{1}{m\sqrt{T\beta}} + \frac{\rho_L}{m^2 \beta}\Bigr),
  \qquad \rho_L = \frac{\kappa \bar W \bar r^L}{1 - \bar r},
\]
and $|\hat S - S| \le \kappa\sqrt{L}\, \|\hat k - (k_0, \dots, k_{L-1})\|_2 + \rho_L$. The news variance $\sigma^2$ does not enter.
\begin{enumerate}
  \item[(i)] \emph{The budget.} With $L$ of order $\log(1/(\epsilon\beta))$, $|\hat S - S| \le \epsilon$ with probability at least $1 - 3\beta$ once $T \ge C \epsilon^{-2} \beta^{-1} \log^2(1/(\epsilon\beta))$, whatever the number of groups and the spacing of their memories.
  \item[(ii)] \emph{Composition.} [... Prony's method ...]
\end{enumerate}
```

Lean, verbatim:

```lean
def kernelTap {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, w i * r i ^ j

def passiveAR {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a else 0) + κ * kernelTap s w r j

def passiveThetaFit (n l : ℕ) (hl : 0 < l) (a : ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y)⁻¹
    (olsTarget n l y - a • WithLp.toLp 2 (fun i => olsGram n l y i ⟨0, hl⟩))
```

```lean
theorem passive_record_rate {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k * ψ (j-k)) :
    let T : ℝ := ((n-L : ℕ) : ℝ)
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let S := a + κ * ∑ i ∈ s, w i / (1 - r i)
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => kernelTap s w r j.val)
    let khat := fun y : EuclideanSpace ℝ (Fin n) => κ⁻¹ • passiveThetaFit n L hL a y
    let Shat := fun y : EuclideanSpace ℝ (Fin n) => a + ∑ j, passiveThetaFit n L hL a y j
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ (‖khat y - k‖ ≤ 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + ρL/m^2) ∧
        |Shat y - S| ≤ κ*Real.sqrt L*‖khat y - k‖ + ρL)} ≤ 2*β
```

### Differences

1. **Constant of the score term (the paper's displayed bound is NOT proved).** Lean proves
   `‖k̂-k‖ ≤ (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)`; the paper states
   `(8√L/κ)(1/(m√(Tβ)) + ρ_L/(m²β))`. The Lean tail term is smaller (no `1/β`), the Lean score term
   is larger by the factor `2√2/m`. Neither bound implies the other. The cause: the paper bounds
   the score `T⁻¹∑X_t ε_t` through the innovations (`E‖·‖² = Lγ(0)σ²/T`, score orthogonality) and
   the truncation remainder `T⁻¹∑X_t r_t` by Markov's inequality; Lean bounds the centred
   record-only score `T⁻¹∑X_t(x_t - X_tᵀφ_(0:L)) - tail` as a Gaussian quadratic form with
   variance `≤ 2‖Γ‖²‖B‖_F² ≤ 8σ⁴/(m⁴T)` and treats the population tail deterministically.
   Suggested manuscript fix: state the Lean constant (probability `1-2β`, any `β > 0`).
2. Probability `≥ 1-2β` (paper `1-3β`), and any `β > 0` (paper `β < 1/3`).
3. The record has length `n = T + L`; the condition `T ≥ 128L²/(m⁴β)` is the paper's exactly.
4. The budget `S` is written `a + κ ∑ w_i/(1-r_i)` (= `a + κ∑q_i` with `w_i = q_iη_i`), and
   `r_i ∈ [0, r̄]`, `0 ≤ r̄ < 1` are explicit.
5. Not formalized: parts (i) (record length for budget accuracy `ε`) and (ii) (Prony recovery);
   the paper's score-orthogonality identity and the tail second moment `E r_t² ≤ c_0(∑_(j≥L)|φ_j|)²`
   are not formalized as such (the Lean proof does not need them; see item 1).

**Status (updated): closed with the Lean constants, which the manuscript adopts; parts (i) and (ii) are in `PublicationRevision40d_CORRESPONDENCE.md`.** Original status: PARTIALLY closed. Done: stationary Gaussian record law and its identification with
the actual process, spectral floor and ceiling, square-summable covariances, Wick identity in
matrix form, the concrete least-squares estimator with its finite-sample probability bound, the
coefficient radius and the budget step. Open: the paper's exact score constant (needs either the
innovation decomposition on the actual process or a manuscript change to the Lean constant), and
parts (i)-(ii).

## Reproduction

```
/home/claude/leanbuild/check.sh PublicationRevision40a.lean -o /home/claude/leanbuild/olean/PublicationRevision40a.olean
/home/claude/leanbuild/check.sh PublicationRevision40b.lean -o /home/claude/leanbuild/olean/PublicationRevision40b.olean
/home/claude/leanbuild/check.sh PublicationRevision40c.lean -o /home/claude/leanbuild/olean/PublicationRevision40c.olean
/home/claude/leanbuild/check.sh PublicationRevision40.lean  -o /home/claude/leanbuild/olean/PublicationRevision40.olean
/home/claude/leanbuild/check.sh PublicationRevision40aAxioms.lean   (likewise 40b, 40c, 40)
```
Private helper lemmas (`exp_poly_deriv`, `iter_step`, `integrable_pow_two/four`, the private
Frobenius lemmas in 40a, `log_power_decay` in 40) are covered transitively by the public audits.
