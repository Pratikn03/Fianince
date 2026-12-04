# PublicationRevision73.lean: correspondence note

Subject: Online Supplement, Proposition S5.2 (`prop:tagged`), a finite-sample error bound for the tagged
instrumental-variables estimator. Namespace `Paper1Revision73`. The file imports Mathlib only.

## Paper statement (quoted)

Online Supplement, Proposition S5.2 (`Paper1_JEDC_online_supplement.tex`), part (c), added with this revision:

> (c) at every sample size, given the price path: if $8\sigma_f(M_T/\eta)^{1/2}M_T\le|\bar D_T|$, then with
> probability at least $1-\eta$ the estimator is defined,
> $|\hat r_i-r_i|\le8(1+r_i)\sigma_f(M_T/\eta)^{1/2}M_T/|\bar D_T|$ and
> $|\hat w_i-w_i|\le4(1+r_i)\sigma_f(M_T/\eta)^{1/2}\bigl(|A_{1}|+|A_{2}|+4\sigma_f(M_T/\eta)^{1/2}\bigr)/|\bar D_T|$.

Parts (a) and (b) of the proposition concern the limiting normal law. The registers listed "the limit theorems for
stationary records" as not machine-checked.

## Lean statements (verbatim)

```lean
theorem lin_second_moment (P : Measure Ω) (ε : ℕ → Ω → ℝ) (σf2 : ℝ) (hL2 : ∀ t, MemLp (ε t) 2 P)
    (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf2 else 0) (c : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (∑ t ∈ range n, c t * ε t ω) ^ 2 ∂P = σf2 * ∑ t ∈ range n, c t ^ 2

theorem lin_tail (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf2 : ℝ)
    (hL2 : ∀ t, MemLp (ε t) 2 P) (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf2 else 0)
    (c : ℕ → ℝ) (n : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    P.real {ω | lam ≤ |∑ t ∈ range n, c t * ε t ω|} ≤ σf2 * (∑ t ∈ range n, c t ^ 2) / lam ^ 2

def m0 (x : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x t ^ 2

def s12 (x : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x t * x (t + 1)

def s22 (x : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x (t + 1) ^ 2

def a11 (x u : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x t * u t

def a21 (x u : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x (t + 1) * u t

def dbar (x u : ℕ → ℝ) (T : ℕ) : ℝ := a11 x u T * s22 x T - s12 x T * a21 x u T

def ivS11 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ := ∑ t ∈ range T, x t * (u t + ε t ω)

def ivS21 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ := ∑ t ∈ range T, x (t + 1) * (u t + ε t ω)

def ivH1 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range T, x t * (u (t + 1) + ε (t + 1) ω)

def ivH2 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range T, x (t + 1) * (u (t + 1) + ε (t + 1) ω)

def ivDet (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ivS11 x u ε T ω * s22 x T - s12 x T * ivS21 x u ε T ω

def ivRate (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (ivH1 x u ε T ω * s22 x T - s12 x T * ivH2 x u ε T ω) / ivDet x u ε T ω

def ivWeight (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (ivS11 x u ε T ω * ivH2 x u ε T ω - ivS21 x u ε T ω * ivH1 x u ε T ω) / ivDet x u ε T ω

theorem iv_solves_normal_equations (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω)
    (hdet : ivDet x u ε T ω ≠ 0) :
    ivS11 x u ε T ω * ivRate x u ε T ω + s12 x T * ivWeight x u ε T ω = ivH1 x u ε T ω ∧
      ivS21 x u ε T ω * ivRate x u ε T ω + s22 x T * ivWeight x u ε T ω = ivH2 x u ε T ω

theorem iv_error_algebra (a11 a21 s12 s22 M n1 n2 p1 p2 r w lam : ℝ)
    (hs22 : 0 ≤ s22) (hs22M : s22 ≤ M) (hs12 : |s12| ≤ M) (hlam : 0 < lam)
    (hn1 : |n1| ≤ lam) (hn2 : |n2| ≤ lam) (hp1 : |p1| ≤ lam) (hp2 : |p2| ≤ lam)
    (hD0 : a11 * s22 - s12 * a21 ≠ 0) (hD : 4 * lam * M ≤ |a11 * s22 - s12 * a21|) :
    (a11 + n1) * s22 - s12 * (a21 + n2) ≠ 0 ∧
    |((r * a11 + w * s12 + p1) * s22 - s12 * (r * a21 + w * s22 + p2)) /
        ((a11 + n1) * s22 - s12 * (a21 + n2)) - r| ≤
      4 * (1 + |r|) * lam * M / |a11 * s22 - s12 * a21| ∧
    |((a11 + n1) * (r * a21 + w * s22 + p2) - (a21 + n2) * (r * a11 + w * s12 + p1)) /
        ((a11 + n1) * s22 - s12 * (a21 + n2)) - w| ≤
      2 * (1 + |r|) * lam * (|a11| + |a21| + 2 * lam) / |a11 * s22 - s12 * a21|

theorem prop_tagged_finite_sample (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf2 : ℝ)
    (hL2 : ∀ t, MemLp (ε t) 2 P) (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf2 else 0)
    (x u : ℕ → ℝ) (r w : ℝ) (hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)) (T : ℕ)
    (η lam : ℝ) (hlam : 0 < lam) (hlamdef : 4 * σf2 * (m0 x T + s22 x T) ≤ η * lam ^ 2)
    (hD0 : dbar x u T ≠ 0) (hD : 4 * lam * (m0 x T + s22 x T) ≤ |dbar x u T|) :
    P.real {ω | ¬ (ivDet x u ε T ω ≠ 0 ∧
        |ivRate x u ε T ω - r| ≤ 4 * (1 + |r|) * lam * (m0 x T + s22 x T) / |dbar x u T| ∧
        |ivWeight x u ε T ω - w| ≤
          2 * (1 + |r|) * lam * (|a11 x u T| + |a21 x u T| + 2 * lam) / |dbar x u T|)} ≤ η

theorem prop_tagged_finite_sample_explicit (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf : ℝ)
    (hσf : 0 < σf) (hL2 : ∀ t, MemLp (ε t) 2 P)
    (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf ^ 2 else 0)
    (x u : ℕ → ℝ) (r w : ℝ) (hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)) (T : ℕ) (η : ℝ) (hη : 0 < η)
    (hD0 : dbar x u T ≠ 0)
    (hD : 8 * σf * Real.sqrt ((m0 x T + s22 x T) / η) * (m0 x T + s22 x T) ≤ |dbar x u T|) :
    P.real {ω | ¬ (ivDet x u ε T ω ≠ 0 ∧
        |ivRate x u ε T ω - r| ≤
          8 * (1 + |r|) * σf * Real.sqrt ((m0 x T + s22 x T) / η) * (m0 x T + s22 x T) / |dbar x u T| ∧
        |ivWeight x u ε T ω - w| ≤
          4 * (1 + |r|) * σf * Real.sqrt ((m0 x T + s22 x T) / η) *
            (|a11 x u T| + |a21 x u T| + 4 * σf * Real.sqrt ((m0 x T + s22 x T) / η)) / |dbar x u T|)} ≤ η
```

## Correspondence

| Paper | Lean |
|---|---|
| the price path $x_0,\dots,x_T$, fixed | `x : ℕ → ℝ` |
| group $i$'s flow, $u_{i,t}=r_iu_{i,t-1}+w_ix_t$ | `hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)` |
| reporting noise with mean-square $\sigma_f^2$, uncorrelated across dates | `hL2`, `horth : ∫ ε s * ε t = if s = t then σf ^ 2 else 0` |
| the reported flow $\tilde u_{i,t}=u_{i,t}+\varepsilon_{i,t}$ | `u t + ε t ω` |
| instruments $Z_t=(x_{t-1},x_t)$, $t=1,\dots,T$ | `(x t, x (t + 1))`, `t = 0, …, T - 1` |
| the just-identified IV estimator $(\hat r_i,\hat w_i)$ | `ivRate`, `ivWeight` (`iv_solves_normal_equations`) |
| $M_T=\sum_{t=1}^{T}(x_{t-1}^2+x_t^2)$ | `m0 x T + s22 x T` |
| $A_1=\sum_tx_{t-1}u_{i,t-1}$, $A_2=\sum_tx_tu_{i,t-1}$ | `a11 x u T`, `a21 x u T` |
| $\bar D_T$, the determinant of the instrument matrix without reporting noise | `dbar x u T` |
| the event of probability at least $1-\eta$ | the complement of the set whose probability is bounded by `η` |

## What is established

For a fixed price path and reporting noise with `E[ε_s ε_t] = σ_f² 1{s = t}` (independent centred noise with
variance `σ_f²` is a special case; no Gaussian assumption): if `8 σ_f (M/η)^{1/2} M ≤ |D̄|`, then outside an
event of probability at most `η` the sample determinant is nonzero and the two error bounds of part (c) hold
(`prop_tagged_finite_sample_explicit`). `prop_tagged_finite_sample` is the same with a free threshold `λ`. The
bounds involve only group `i`'s own `(r, w)`, `σ_f` and sums along the price path; the other groups' memory rates
enter only through the price path.

## Proof

The error of the estimator is an explicit rational function of four linear statistics of the noise
(`iv_error_algebra`, after `ivH1_eq` and `ivH2_eq` substitute the flow recursion). Each statistic has second
moment `σ_f²` times a sum of squares along the path (`lin_second_moment`), so Chebyshev's inequality bounds each
by `λ` outside an event of probability `η/4` (`lin_tail`); a union bound gives `η`. On the good event the sample
determinant is within `|D̄|/2` of `D̄`.

## Hypotheses and scope

The price path is fixed, which is the conditional statement given the path when the reporting noise is
independent of prices. `0 < σ_f`, `0 < η`, `D̄ ≠ 0`, and the stated lower bound on `|D̄|`. The Lean statement carries
`1 + |r|`; the paper has `r_i ≥ 0`.

## What is not formalized

Parts (a) and (b): the limiting normal law and its covariance rest on the ergodic theorem and a martingale central
limit theorem, which are quoted and are not in Mathlib. That `M_T`, `A_1`, `A_2` are of order `T` and `|D̄_T|` of
order `T²` on a stationary path (so that both errors are of order `(ηT)^{-1/2}`) also rests on the ergodic
theorem.

## Axioms

`PublicationRevision73Axioms.lean` prints the axioms of six declarations. Each line lists only `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by` or `unsafe`, and compiles with warnings as errors.
