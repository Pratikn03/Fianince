# Revision 47 correspondence note (Chernoff converse; τ-uniformity in `prop:passive`(ii))

Files (all new; no existing file was edited):

| File | Content | Imports |
| --- | --- | --- |
| `PublicationRevision47a.lean` | Weak (Bhattacharyya) converse, every `n`; `minimaxError`; `B ≤ C ≤ 2B`; the bracket `¼e^{-n(2B+ε)} ≤ e*_n ≤ e^{-n(C-ε)}` for continuous symbols and the passive class. | `PublicationRevision45b` |
| `PublicationRevision47b.lean` | Task 2: every moment gap of the τ pair is `≤ 4τp₋p₊ ≤ τ`; class bounds with a general moment-gap bound `B`; `τ`-uniform `I` upper bound, `τ`-free lower-bound condition, `τ`-uniform finite-record KL bound and sample bound; satisfiability lemmas. | `PublicationRevision45c` |
| `PublicationRevision47c.lean` | Task 1, exact: Chernoff's theorem (converse half) for continuous even symbols in a positive band, `-(1/n) log e*_n → C`, and the passive-class / δ-pair / τ-pair instances. | `PublicationRevision47a` |
| `PublicationRevision47{a,b,c}Axioms.lean` | `#print axioms` for every public `theorem`/`def` (13 + 9 + 28 = 50). | |

All six files compile with `-DwarningAsError=true` through `/home/claude/leanbuild/check.sh` (Section 7). No
`sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`set_option` (grep-checked). Every one of
the 50 receipts is exactly `[propext, Classical.choice, Quot.sound]`. The one `private` helper (`cont_int''`, 47a) is
covered transitively.

## 1. Task 1: the Chernoff converse

### Paper (supplement `Paper1_JEDC_online_supplement.tex`, Theorem `prop:passive`, line 321, current text)

> "For each fixed pair, at fixed type-I error the likelihood-ratio test's type-II error decays at exponential rate
> $I$ (Stein's lemma), and both errors decay at least at the Chernoff-information rate $C$, with
> $I/(2B(B+1)^2)\le C\le I$ for $B=((1+s)/(1-s))^2$ and $s<1$ the stability index of the family, so $C$ is of the same
> order in the separation. So the orders are the right ones. We do not claim that this attainment is uniform as the
> separation shrinks."

Proof (line 688): "Stein's lemma (one error fixed) and the Chernoff bound (both errors vanishing) give the error
exponents of the likelihood-ratio test ... that statement is pointwise in the pair."

### What is proved

**The exact converse is proved** (47c), not only the weak one. Convention: `P₀ⁿ = N(0, T_n(a₀))` (null),
`P₁ⁿ = N(0, T_n(a₁))`, test = measurable acceptance region `E` of `P₁`; errors `P₀ⁿ(E)` and `P₁ⁿ(Eᶜ)`;
`C = chernoffInfo a₀ a₁ = sup_{λ∈(0,1)} c(λ)`, `c(λ) = ½∫[log(λa₀+(1-λ)a₁) - λ log a₀ - (1-λ) log a₁]` (45a/45b);
`e*_n = minimaxError P₀ⁿ P₁ⁿ = inf_E max(P₀ⁿ(E), P₁ⁿ(Eᶜ))`.

| Claim | Lean | Status |
| --- | --- | --- |
| Converse: for every `ε>0`, eventually every test has `max(P₀ⁿ(E),P₁ⁿ(Eᶜ)) ≥ exp(-n(C+ε))` | `continuous_symbol_chernoff_converse` (47c) | **proved** |
| Exact exponent: `exp(-n(C+ε)) ≤ e*_n ≤ exp(-n(C-ε))` eventually, and `-(1/n) log e*_n → C` | `continuous_symbol_chernoff_exact` (47c) | **proved** |
| Same for the stationary passive records of the model class, with `I/(2B'(B'+1)²) ≤ C ≤ I` and the LR test attaining `exp(-n(C-ε))` | `passive_class_chernoff_exact` (47c) | **proved** |
| δ pair (`prop:passive`(i)), τ pair (`prop:passive`(ii)) | `passive_delta_pair_chernoff_exact`, `passive_tau_pair_chernoff_exact` (47c) | **proved** |
| Weak converse, every `n` (exact finite statement): every test with both errors `≤ δ` has `δ ≥ ¼exp(2B_n(½)) = ¼(∫√(p₀p₁))²` | `gaussian_bhattacharyya_converse`, `gaussian_bhattacharyya_minimax` (47a) | **proved** |
| `B ≤ C ≤ 2B`, `B = c(½)` (concavity of `λ ↦ c(λ)`, `c(0)=c(1)=0`) | `chernoffInfo_bracket`, `chernoffExponent_le_two_half` (47a) | **proved** |
| Bracket `¼exp(-n(2B+ε)) ≤ e*_n ≤ exp(-n(C-ε))`; no test has both errors `≤ exp(-n(2B+ε))` | `continuous_symbol_chernoff_bracket`, `passive_class_chernoff_bracket` (47a) | **proved** (superseded by 47c) |

Proof route of the exact converse (47c): (1) simultaneous whitening reduces `(P₀ⁿ,P₁ⁿ)` to `(∏N(0,1), ∏N(0,v_i))`
with the generalized variances `v_i ∈ [m/M, M/m]` (`toeplitz_whitened_band`), and the finite Chernoff log of 45a
becomes `∑_i((1-λ)log v_i - log((1-λ)v_i+λ))/2` (`chernoffLog_eq_diag`); (2) the tilted law
`∏N(0, v_i/((1-λ)v_i+λ))` has density `exp(λL - Λ_n(λ))` w.r.t. `P₀` (`wLLR_tilt`), giving change of measure in both
directions (`tilt_change_of_measure`); (3) under the tilt, `L` concentrates around the explicit mean
`μ_n(λ) = ∑_i((v_i-1)/((1-λ)v_i+λ) - log v_i)/2` by the existing Gaussian quadratic-form CGF tail of Revision 25
(`tilt_llr_tail`); (4) `μ_n(0) ≤ 0 ≤ μ_n(1)` and `|μ_n(λ)-μ_n(λ')| ≤ n b⁴|λ-λ'|/2` (`tiltMean_sign`,
`tiltMean_lipschitz`), so a discrete intermediate-value step (`discrete_ivt`) gives an interior grid tilt
`λ = k/N` with `|μ_n(λ)| ≤ nδ`; (5) at that tilt `max(P₀(E),P₁(Eᶜ)) ≥ ¼exp(Λ_n(λ) - 2nδ)` (`diag_tilt_converse`),
and `Λ_n(k/N)/n → -c(k/N) ≥ -C` on the finitely many grid points (45a `chernoffLog_limit`). No derivative of `c(λ)`
and no maximizer of `c` is needed; no asymptotics of products of Toeplitz inverses are needed (the tilt is chosen
per `n` from the grid).

### Differences / caveats

1. The exponent is pointwise in the pair (fixed symbols), as in the paper; nothing uniform in the separation.
2. The converse is stated for the worst error `max(P₀ⁿ(E),P₁ⁿ(Eᶜ))` (equivalently the Bayes error with equal priors up
   to a factor 2). It does not give the full Chernoff/Hoeffding trade-off curve between the two error exponents.
3. The record laws are the stationary Toeplitz Gaussians (`covarianceSection n (innovationCovariance g σ)` for the
   class), as in Revision 45; the burn-in law `obsLaw M T` is not covered.

### Suggested wording (now fully covered)

"For each fixed pair, ... and the minimax error of $T$ passive observations decays exactly at the
Chernoff-information rate $C$: both errors of the likelihood-ratio test are at most $e^{-T(C-\varepsilon)}$ and every
test has worst error at least $e^{-T(C+\varepsilon)}$ for large $T$ (Chernoff's theorem), with
$I/(2B(B+1)^2)\le C\le I$ ..." The current "at least at the Chernoff-information rate" is also correct (weaker).

## 2. Task 2: uniformity in τ for `prop:passive`(ii)

### Paper (current text, supplement line 321)

> "In (ii), fix a total weight $q>0$, a mean rate $\bar\eta$ and a weight separation $\tau\in(0,q/2)$, put
> $p_\mp=\tfrac12\mp\tau/q$ ... (ii) For the moment-matched two-group economies $\theta_0,\theta_1$ defined below,
> $I=\Theta((\Delta\eta)^6)$ at fixed $\tau\ne0$ as $\Delta\eta\to0$, with $I\ge c\tau^2(\Delta\eta)^6$. ... Hence any
> test ... needs ... $T=\Omega((\Delta\eta)^{-6})$ (with constants depending on $\tau$) ... In part (ii) $\tau$ is held
> fixed as $\Delta\eta\to0$. The testing conclusions use a finite-record bound $\KL(P_1^T\|P_0^T)\le C\,T\,\varepsilon^2$,
> with $\varepsilon$ the leading moment gap ($\delta^2$, $\tau(\Delta\eta)^3$, $(\Delta\eta)^{2K-1}$)".

(The task brief refers to the earlier wording `T=Ω(τ^{-2}(Δη)^{-6})`; the current file already says "with constants
depending on τ", but its last sentence still asserts the finite-record bound with `ε = τ(Δη)³` and a constant
independent of `τ`, i.e. the τ-uniform claim.)

### Numerical check first (done before any Lean)

Script: `/tmp/claude-0/-home-claude/cba76296-d208-59f7-bb79-957e95a3197d/scratchpad/tau/tau_check.py` (mpmath, 80
digits, 256-point trapezoid on the circle, exact model of Lean's `passive_tau_pair_order`: AR polynomial
`A(z) = 1 - az - κz∑_i w_i/(1-m_i z)`, memories `m = c + d·s`); output in
`/tmp/claude-0/-home-claude/cba76296-d208-59f7-bb79-957e95a3197d/scratchpad/tau/tau_check_out.txt`.
Ratio `I/(τ²(Δη)⁶)` (and kernel `ℓ¹` gap `/(τ(Δη)³)`), case `a=0, κ=1, q=0.1, c=0.5`:

| τ/q | Δη=0.1 | 0.03 | 0.01 | 0.001 |
| --- | --- | --- | --- | --- |
| 0.45 | 0.768 | 0.739 | 0.736 | 0.736 |
| 0.25 | 11.82 | 11.50 | 11.47 | 11.47 |
| 0.1 | 19.28 | 18.83 | 18.79 | 18.79 |
| 1e-2 | 20.88 | 20.41 | 20.37 | 20.37 |
| 1e-3 | 20.90 | 20.43 | 20.39 | 20.38 |
| 1e-5 | 20.90 | 20.43 | 20.39 | 20.38 |
| 1e-8 | 20.90 | 20.43 | 20.39 | 20.38 |

The kernel `ℓ¹` gap `/(τ(Δη)³)` converges to `16.000 = 1/(1-c)⁴` as `τ, Δη → 0`. Two further parameter sets
(`a=0.2, κ=0.5, q=0.4, c=0.3`: ratio → 1.1645; `a=-0.3, κ=2, q=0.05, c=0.7`: ratio → 1672.4) behave the same.
**Conclusion: `I/(τ²(Δη)⁶)` stays bounded as `τ → 0` and `Δη → 0` jointly; the τ-uniform upper bound and the
τ-uniform sample bound `T = Ω(τ^{-2}(Δη)^{-6})` are true.** The ratio does *not* stay bounded below as `τ → q/2`:
the exact factor is `(4τp₋p₊)² = τ²(1-4τ²/q²)²` (`20.37 × (1-0.81)² = 0.735`, matching the `τ/q = 0.45` row). So
"`I ≥ cτ²(Δη)⁶` with `c` independent of `τ`" holds only on `τ ≤ τ_max < q/2`.

### What is proved (47b)

| Claim | Lean | Status |
| --- | --- | --- |
| every moment gap of the τ pair: `|ΔM_k| ≤ 4τp₋p₊ ≤ τ`, all `k` | `tau_pair_moment_gap_le` | **proved** |
| `I ≤ 512κ²C²(4τp₋p₊)²(Δη)⁶/(1-s)¹⁰ ≤ 512κ²C²τ²(Δη)⁶/(1-s)¹⁰`, `C = 1/(1-c-Δη)⁴`, constant free of `τ, Δη` | `passive_tau_pair_uniform` (1),(2) | **proved** |
| `I ≥ (1-s)²κ²(4τp₋p₊)²(Δη)⁶/64` once `κqC²(Δη)³ ≤ (1-s)²` (condition free of `τ`) | `passive_tau_pair_uniform` (3) | **proved** |
| `I = Θ(τ²(Δη)⁶)` uniformly on `0 ≤ τ ≤ q/4`: lower constant `(1-s)²κ²(9/16)/64` | `passive_tau_pair_two_sided` | **proved** |
| finite record, every `n`: `KL(P₁ⁿ‖P₀ⁿ) ≤ 512κ²C²·n·τ²(Δη)⁶/(1-s)¹⁰` (the paper's `C T ε²` with `ε = τ(Δη)³`) | `passive_tau_pair_uniform` (4) | **proved** |
| any test with errors `α₀, β₀`: `2(1-α₀-β₀)² ≤ 512κ²C²nτ²(Δη)⁶/(1-s)¹⁰`, i.e. `n ≥ 2(1-α₀-β₀)²(1-s)¹⁰/(512κ²C²)·τ^{-2}(Δη)^{-6}` | `passive_tau_pair_uniform` (5) | **proved** |
| class theorem with a general bound `B` on all moment gaps (replaces `2W`) | `passive_class_bounds_of_moment_bound`, `kernel_gap_l1_of_moment_bound` | **proved** |
| satisfiability of the hypotheses | `tau_pair_hypotheses_exist`, `tau_pair_scalar_hypotheses_example` | **proved** |

Differences: (1) memory coordinates as in 39e (`memory = 1 - rate`, `c = 1-η̄`, `d = Δη`), economy 0/1 as in 39e;
(2) Pinsker instead of Bretagnolle–Huber (covers worst error `< 1/2`); (3) the lower bound carries the exact factor
`(4τp₋p₊)²`; its τ-uniform `cτ²` form needs `τ ≤ τ_max < q/2` (proved for `τ_max = q/4`); (4) stationary records, as
in 45c.

Suggested wording: "(ii) ... $I=\Theta(\tau^2p_-^2p_+^2(\Delta\eta)^6)$ uniformly in $\tau\in(0,q/2)$ as
$\Delta\eta\to0$ (in particular $I=\Theta(\tau^2(\Delta\eta)^6)$ uniformly for $\tau\le q/4$) ... needs
$T=\Omega(\tau^{-2}(\Delta\eta)^{-6})$ uniformly in $\tau$". The current "constants depending on τ" is also correct
(weaker), and the finite-record sentence with `ε = τ(Δη)³` is now justified.

## 3. Satisfiability

* 47c: the only hypotheses are continuous even symbols in a band `[m,M]`, `m>0` (e.g. constants), or the class
  hypotheses of 39c/45b (instantiated there: `a=0, κ=1, c=δ=0.1, q=0.1, s=1/8, σ=1`).
* 47b: `tau_pair_hypotheses_exist` constructs `q₀ rate₀ q₁ rate₁` for every `c`, `d ≥ 0`, `c+d<1`, `q>0`,
  `0 ≤ τ < q/2`; `tau_pair_scalar_hypotheses_example` checks the scalar hypotheses and the τ-free smallness condition
  at `a=0, κ=1, c=q=1/10, d=1/20, s=1/8`.
* `diag_tilt_converse` and `toeplitz_tilt_converse_step` take a tail bound / grid bound as hypotheses; these are
  discharged inside `continuous_symbol_chernoff_converse` (by `tilt_llr_tail` and `chernoffLog_limit`), so the final
  theorems have no such hypotheses.

## 4. What remains open

1. The full Chernoff/Hoeffding trade-off (pairs of exponents for the two errors) is not formalized; only the
   worst-error (equal-prior) exponent `C`.
2. Separation-uniform exponents: not claimed by the paper, not proved.
3. Burn-in law `obsLaw M T` → stationary law (not needed here; as in 45).
4. The τ-uniform lower bound near `τ = q/2` is false with a `τ²` constant (numerics above); the exact factor
   `(4τp₋p₊)²` version is proved.

## 5. Lean statements (verbatim, principal theorems)

```lean
noncomputable def minimaxError {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) : ℝ :=
  sInf ((fun E => max (P₀.real E) (P₁.real Eᶜ)) '' {E : Set X | MeasurableSet E})
```

```lean
theorem continuous_symbol_chernoff_converse (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n * (chernoffInfo a₀ a₁ + ε))) ≤
        max ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real E)
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real Eᶜ)
```

```lean
theorem continuous_symbol_chernoff_exact (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let C := chernoffInfo a₀ a₁
    let e := fun n : ℕ => minimaxError
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁))
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (C + ε))) ≤ e n ∧ e n ≤ Real.exp (-(n * (C - ε)))) ∧
    Tendsto (fun n : ℕ => -Real.log (e n) / n) atTop (𝓝 C)
```

```lean
theorem passive_class_chernoff_exact {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    let C := chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    let B' := (1 + s) ^ 2 / (1 - s) ^ 2
    let P₀ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₀ σ))
    let P₁ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₁ σ))
    I / (2 * B' * (B' + 1) ^ 2) ≤ C ∧ C ≤ I ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n * (C + ε))) ≤ max ((P₀ n).real E) ((P₁ n).real Eᶜ)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (P₀ n).real {y | 0 ≤ llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y} ≤ Real.exp (-(n * (C - ε))) ∧
      (P₁ n).real {y | llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y < 0} ≤ Real.exp (-(n * (C - ε)))) ∧
    Tendsto (fun n : ℕ => -Real.log (minimaxError (P₀ n) (P₁ n)) / n) atTop (𝓝 C)
```

```lean
theorem gaussian_bhattacharyya_converse (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ)
    (h0 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real E ≤ δ)
    (h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real Eᶜ ≤ δ) :
    Real.exp (2 * chernoffLog S T (1 / 2)) / 4 ≤ δ
```

```lean
theorem chernoffInfo_bracket (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    chernoffExponent a₀ a₁ (1 / 2) ≤ chernoffInfo a₀ a₁ ∧
      chernoffInfo a₀ a₁ ≤ 2 * chernoffExponent a₀ a₁ (1 / 2)
```

```lean
theorem tau_pair_moment_gap_le (q τ : ℝ) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2) (k : ℕ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    |∑ i : Fin 2, ![q * pp, q * pm] i * ![pm, -pp] i ^ k -
        ∑ i : Fin 2, ![q * pm, q * pp] i * ![pp, -pm] i ^ k| ≤ 4 * τ * pm * pp ∧
      4 * τ * pm * pp ≤ τ
```

```lean
theorem passive_tau_pair_uniform (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2)
    (hs : |a| + κ * (q / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) →
    (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) →
    (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) →
    (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) →
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 1 / (1 - (c + d)) ^ 4
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * (4 * τ * pm * pp)^2 * d^6 ∧
      I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * τ^2 * d^6 ∧
      (κ * q * C^2 * d^3 ≤ (1 - s)^2 →
        (1 - s)^2 / 64 * κ^2 * (4 * τ * pm * pp)^2 * d^6 ≤ I) ∧
      (∀ n : ℕ, klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₁ σ)))
        (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ))) ≤
        ENNReal.ofReal (512 / (1 - s)^10 * κ^2 * C^2 * n * τ^2 * d^6)) ∧
      (∀ (n : ℕ) (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
        MeasurableSet A →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
        2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * κ^2 * C^2 * n * τ^2 * d^6 ∧
        (0 < τ → 0 < d →
          2 * (1 - α₀ - β₀)^2 * (1 - s)^10 / (512 * κ^2 * C^2) / τ^2 / d^6 ≤ n))
```

```lean
theorem passive_tau_pair_two_sided (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq4 : τ ≤ q / 4)
    (hs : |a| + κ * (q / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) →
    (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) →
    (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) →
    (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) →
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 1 / (1 - (c + d)) ^ 4
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * τ^2 * d^6 ∧
      (κ * q * C^2 * d^3 ≤ (1 - s)^2 →
        (1 - s)^2 / 64 * κ^2 * (9 / 16) * τ^2 * d^6 ≤ I)
```

## 6. Axiom receipts

All 50 lines printed by `PublicationRevision47{a,b,c}Axioms.lean` read
`'Paper1Revision47.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`
(13 for 47a, 9 for 47b, 28 for 47c).

## 7. Commands run (final status)

```
/home/claude/leanbuild/check.sh .../PublicationRevision47a.lean -o /home/claude/leanbuild/olean/PublicationRevision47a.olean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision47b.lean -o /home/claude/leanbuild/olean/PublicationRevision47b.olean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision47c.lean -o /home/claude/leanbuild/olean/PublicationRevision47c.olean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision47aAxioms.lean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision47bAxioms.lean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision47cAxioms.lean   # exit 0
```
(`...` = `/home/claude/fianince/research_extension/paper1_publication_revision`.) Intermediate failing runs during
development were fixed; the commands above are the final ones.
