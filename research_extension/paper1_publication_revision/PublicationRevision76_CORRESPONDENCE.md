# PublicationRevision76.lean: correspondence note

Subject: Technical Appendix, Section `app:aggregation` ("Daily estimates and feedback inside the day"), Proposition
`prop:aggregation`, added on 4 December 2026 as Fix 10 of the master revision plan. Namespace `Paper1Revision76`. The
file imports Mathlib only.

## Paper statement (quoted)

Technical Appendix (`Paper1_Technical_Appendix.tex`), Section `app:aggregation`. The minute economy is the price
recursion of the main text with a period of one minute and no probe: `x_t = a x_(t-1) + kappa sum_i q_i y_(i,t-1) +
eps_t`, `y_(i,t) = r_i y_(i,t-1) + (1 - r_i) x_t`, with `a >= 0`, `kappa q_i > 0`, `0 <= r_i < 1` and budget
`S = a + kappa sum_i q_i < 1`. In autoregressive form `x_t = sum_(j>=1) c_j x_(t-j) + eps_t` with `c_1 = a + kappa
k_0`, `c_j = kappa k_(j-1)`, `k_m = sum_i q_i (1 - r_i) r_i^m`; the impulse response is `psi_0 = 1`, `psi_m =
sum_(j=1..m) c_j psi_(m-j)`; the loop gain at a real `z` above every memory rate is `G(z) = sum_j c_j z^(-j) = a / z +
kappa sum_i q_i (1 - r_i) / (z - r_i)`. A day has `n` periods and the daily close is `X_d = x_(dn)`.

> \begin{proposition}[Temporal aggregation]\label{prop:aggregation}
> In this setting:
> \begin{enumerate}
>   \item[(i)] \emph{Persistence.} The equation $G(z) = 1$ has exactly one root $\rho$ in $(r_{\max}, 1)$, and
>   \[
>     \max(S, r_{\max}) \le \rho \le 1 - (1 - S)(1 - r_{\max}) .
>   \]
>   The right-hand inequality is an equality when $a = 0$ and the classes share one memory rate $r$. Then $1 - \rho = (1 - S)(1 - r)$: the loop lengthens the classes' memory by the factor $1 / (1 - S)$.
>   \item[(ii)] \emph{Impulse response.} $0 \le \psi_m \le \rho^m$ for every $m$, and $\psi_m \rho^{-m} \to 1 / \mu$ with $\mu = \sum_{j \ge 1} j c_j \rho^{-j} < \infty$. So $\rho$ is the rate at which a shock dies out.
>   \item[(iii)] \emph{What a daily record can contain.} Let $Z$ have finite positive variance and be a linear function of the minute record up to the close of day $d - 1$ (any function of it, if the shocks are independent). Then
>   \[
>     \operatorname{Corr}(X_d, Z)^2 \;\le\; R^2_n := \frac{\sum_{m \ge n} \psi_m^2}{\sum_{m \ge 0} \psi_m^2} \;\le\; \frac{\rho^{2n}}{1 - \rho^2},
>   \]
>   with equality on the left for the best linear predictor of $X_d$ from that record. In particular the population $R^2$ of every regression of the close on earlier closes and earlier daily flows, with any number of lags and of classes, is at most $R^2_n$.
>   \item[(iv)] \emph{No bound on the budget.} For every $S \in (0, 1)$, every $r \in [0, 1)$ and every $\delta > 0$, the economy with $a = 0$, one class of memory rate $r$ and budget $S$ has $R^2_n < \delta$ for every $n$ large enough. A daily record without detectable feedback is compatible with every budget below one inside the day.
> \end{enumerate}
> \end{proposition}

## Lean statements (verbatim)

```lean
theorem memory_term_lower (r z : ℝ) (hr : 0 ≤ r) (hrz : r < z) (hz1 : z ≤ 1) :
    1 / z ≤ (1 - r) / (z - r)

theorem memory_term_upper (r R z : ℝ) (hrR : r ≤ R) (hRz : R < z) (hz1 : z ≤ 1) :
    (1 - r) / (z - r) ≤ (1 - R) / (z - R)

noncomputable def loopGain {K : ℕ} (a κ : ℝ) (q r : Fin K → ℝ) (z : ℝ) : ℝ :=
  a / z + κ * ∑ i, q i * ((1 - r i) / (z - r i))

theorem loopGain_lower {K : ℕ} (a κ : ℝ) (q r : Fin K → ℝ) (z : ℝ) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (hrz : ∀ i, r i < z) (hz1 : z ≤ 1) :
    (a + κ * ∑ i, q i) / z ≤ loopGain a κ q r z

theorem loopGain_upper {K : ℕ} (a κ R : ℝ) (q r : Fin K → ℝ) (z : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hR0 : 0 ≤ R) (hrR : ∀ i, r i ≤ R) (hRz : R < z) (hz1 : z ≤ 1) :
    loopGain a κ q r z ≤ (a + κ * ∑ i, q i) * ((1 - R) / (z - R))

theorem root_bracket {K : ℕ} (a κ R ρ : ℝ) (q r : Fin K → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (hR0 : 0 ≤ R) (hrR : ∀ i, r i ≤ R) (hRρ : R < ρ) (hρ1 : ρ ≤ 1)
    (hroot : loopGain a κ q r ρ = 1) :
    a + κ * ∑ i, q i ≤ ρ ∧ ρ ≤ 1 - (1 - (a + κ * ∑ i, q i)) * (1 - R)

theorem one_class_root (s r : ℝ) (hr : r < 1) (hs : 0 < s) :
    s * ((1 - r) / ((1 - (1 - s) * (1 - r)) - r)) = 1

theorem impulse_le_pow (ψ c : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hc : ∀ j, 0 ≤ c j) (h0 : ψ 0 = 1)
    (hrec : ∀ m, ψ (m + 1) = ∑ j ∈ range (m + 1), c j * ψ (m - j))
    (hg : ∀ m, ∑ j ∈ range m, c j / ρ ^ (j + 1) ≤ 1) :
    ∀ m, 0 ≤ ψ m ∧ ψ m ≤ ρ ^ m

theorem geom_partial_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ m ∈ range N, x ^ m ≤ 1 / (1 - x)

theorem tail_energy_le (ψ : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hψ : ∀ m, 0 ≤ ψ m ∧ ψ m ≤ ρ ^ m) (n N : ℕ) :
    ∑ m ∈ range N, ψ (n + m) ^ 2 ≤ ρ ^ (2 * n) / (1 - ρ ^ 2)

theorem corr_sq_le_share (cov varP varX varZ : ℝ) (hX : 0 < varX) (hZ : 0 < varZ)
    (hcs : cov ^ 2 ≤ varP * varZ) : cov ^ 2 / (varX * varZ) ≤ varP / varX
```

## How the Lean statements relate to the printed proposition

| Printed | Lean | Relation |
|---|---|---|
| Part (i), the two bounds used in the proof: `(1 - r)/(z - r) >= 1/z` for `0 <= r < z <= 1`, and `(1 - r)/(z - r) <= (1 - R)/(z - R)` for `r <= R < z <= 1` | `memory_term_lower`, `memory_term_upper` | As stated. |
| Part (i), `S / z <= G(z) <= S (1 - r_max)/(z - r_max)` | `loopGain_lower`, `loopGain_upper` | `loopGain a κ q r z` is the printed `G(z)`; `R` is any bound on the memory rates with `0 <= R < z`, in particular `r_max`. The Lean statements ask `κ >= 0` and `q i >= 0` (the paper has `κ q_i > 0`) and, for the upper bound, `a >= 0`. |
| Part (i), the bracket `max(S, r_max) <= rho <= 1 - (1 - S)(1 - r_max)` | `root_bracket` | For any `ρ` with `R < ρ <= 1` and `loopGain a κ q r ρ = 1`, the Lean statement gives `S <= ρ` and `ρ <= 1 - (1 - S)(1 - R)`. The part `r_max <= rho` of the printed lower bound is the hypothesis `R < ρ`. That such a root exists and is unique (monotonicity and the intermediate value theorem) is on paper. |
| Part (i), equality for one class and `a = 0` | `one_class_root` | With one class the loop gain is `s (1 - r)/(z - r)` (`s` the budget); the Lean statement says it equals one at `z = 1 - (1 - s)(1 - r)`. |
| Part (ii), `0 <= psi_m <= rho^m` | `impulse_le_pow` | Lean indexes the coefficients from zero: `c j` is the printed `c_(j+1)`, the recursion is `ψ (m+1) = ∑ j < m+1, c j * ψ (m - j)`, and the hypothesis `∑ j < m, c j / ρ^(j+1) <= 1` for every `m` is the printed `sum_(j<=m) c_j rho^(-j) <= 1`, which holds because the full sum is `G(rho) = 1` and the terms are nonnegative. That step, and the limit `psi_m rho^(-m) -> 1/mu` (renewal theorem), are on paper. |
| Part (iii), `sum_(m>=n) psi_m^2 <= rho^(2n)/(1 - rho^2)` | `geom_partial_le`, `tail_energy_le` | `tail_energy_le` bounds every partial sum `∑ m < N, ψ (n + m)^2` by `ρ^(2n)/(1 - ρ^2)`, for any `ψ` with `0 <= ψ m <= ρ^m` and `0 <= ρ < 1`; the bound on the infinite sum follows by letting `N` grow (on paper). `geom_partial_le` is the geometric partial sum it uses. |
| Part (iii), `Corr(X_d, Z)^2 <= Var(P_d)/Var(X_d)` | `corr_sq_le_share` | The algebraic step: from the Cauchy-Schwarz inequality `cov^2 <= varP * varZ` and positive variances, `cov^2/(varX * varZ) <= varP/varX`. That the covariance of the close with `Z` is the covariance of its predictable part `P_d` with `Z` (the split of the close into the day's shocks and a part known at the previous close), the Cauchy-Schwarz inequality for those random variables, and the equality case are on paper. |
| Part (iv) | none | Follows on paper from parts (i) and (iii). |

Hypotheses of the Lean statements are satisfiable. For `root_bracket`: `K = 1`, `a = 0`, `κ = 1`, `q = 1/2`,
`r = R = 1/2`, `ρ = 3/4`, where the loop gain is `(1/2)(1/2)/(1/4) = 1`. For `impulse_le_pow`: `c 0 = 1/2`, every
other `c j = 0`, `ρ = 1/2`, `ψ m = (1/2)^m`. For `tail_energy_le` the same `ψ` and `ρ`. For `corr_sq_le_share`:
`cov = 0`, `varP = varX = varZ = 1`. For the first two statements, `r = 0`, `R = 1/2`, `z = 1`.

## Axioms

`PublicationRevision76Axioms.lean` prints the axioms of all ten theorems. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `native_decide`, `implemented_by`,
`unsafe` or `axiom`.
