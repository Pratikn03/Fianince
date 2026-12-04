# PublicationRevision75.lean: correspondence note

Subject: Technical Appendix, Section `app:hetimpact` ("Class-specific price impact"), Proposition `prop:hetimpact`,
added on 4 December 2026 as Fix 9 of the master revision plan. Namespace `Paper1Revision75`. The file imports
Mathlib only.

## Paper statement (quoted)

Technical Appendix (`Paper1_Technical_Appendix.tex`), Section `app:hetimpact`. The price recursion of the main text
with one impact per class: `x_t = a x_(t-1) + sum_i kappa_i q_i y_(i,t-1) + kappa_0 v_t + eps_t`. The
impact-weighted weights are `kappa_i w_i`, the impact-weighted kernel is `sum_i kappa_i w_i r_i^m`, and the budget is
`a + sum_i kappa_i q_i`.

> \begin{proposition}[Class-specific impact]\label{prop:hetimpact}
> In this setting, with $a \in [0, 1)$ known:
> \begin{enumerate}
>   \item[(i)] \emph{What prices depend on and what they identify.} The pricing error obeys $x_t = a x_{t-1} + \sum_{m \ge 0} \check k_m x_{t-1-m} + \kappa_0 v_t + \varepsilon_t$. Its law, and its response to every probe sequence, depend on $(\kappa_i, q_i, r_i)_i$ only through $\check M$, and two economies respond alike to every probe sequence if and only if their measures $\check M$ coincide. Impacts and weights are not identified separately: for any $c_i \neq 0$ the economy with impacts $\kappa_i / c_i$ and activity weights $c_i q_i$ has the same $\check M$. Prices therefore do not tell a small class with a large impact from a large class with a small one, nor a trend-following class with positive impact from a contrarian class with negative impact.
>   \item[(ii)] \emph{Homogeneous reduction.} If $\kappa_i = \kappa$ for every $i$, then $\check M = \kappa M$, $\check k_m = \kappa k_m$ and $\check S = S$, and the model is main-text~\eqref{M-eq:baseline}. More generally, if $\check q_i \ge 0$ for every $i$, the model is main-text~\eqref{M-eq:baseline} with unit impact and activity weights $\check q_i$: every result of the main text that takes $(a, \kappa)$ as known and observes prices alone holds with $(1, \check M)$ in place of $(\kappa, M)$.
>   \item[(iii)] \emph{Uniform cuts.} Scaling every class's flow by $\theta \in [0, 1]$ scales $\check M$ by $\theta$. The budget after the cut is $a + \theta (\check S - a)$, a function of the budget before it, whatever the signs and sizes of the impacts. If $\check q_i \ge 0$ for every $i$, one passive record estimates it at the rate of main-text Theorem~\ref{M-n:separation}(i), under that theorem's conditions.
>   \item[(iv)] \emph{Halts.} Halting class $d$ changes the budget by $-\kappa_d q_d$. It lowers the budget if and only if $\kappa_d q_d > 0$; halting a class whose flow and impact have opposite signs raises it.
>   \item[(v)] \emph{The wedge under tagging.} Let two classes share one memory rate, with $q_1 \neq 0$ and $q_2 \neq 0$. For every real $d$, the economies with impacts $(\kappa_1, \kappa_2)$ and $(\kappa_1 + d / q_1, \kappa_2 - d / q_2)$ have the same joint law of prices and tagged flows under every probe sequence, and their budgets after a halt of class~1 differ by $d$. With a common impact $\kappa$ and $w_1 + w_2 \neq 0$, the same record identifies each contribution $\kappa q_i$. If instead the memory rates are distinct and every $\check w_i \neq 0$, prices and tagged flows together identify every $\kappa_i$.
>   \item[(vi)] \emph{Stability with impacts of both signs.} $\check S < 1$ is necessary for a stationary law. When some $\check w_i < 0$ it is not sufficient: the condition is that $1 - z (a + \sum_{m \ge 0} \check k_m z^m)$ has no zero in $|z| \le 1$ (Section~\ref{S-sec:mixed_sign}). If $\sup_\omega |a + \sum_{m \ge 0} \check k_m e^{-i \omega m}| < 1$, the economy is stable, and it stays stable under every uniform cut.
> \end{enumerate}
> \end{proposition}

## Lean statements (verbatim)

```lean
noncomputable def impactKernel {K : ℕ} (κ w r : Fin K → ℝ) (m : ℕ) : ℝ := ∑ i, κ i * w i * r i ^ m

noncomputable def impactBudget {K : ℕ} (a : ℝ) (κ q : Fin K → ℝ) : ℝ := a + ∑ i, κ i * q i

theorem impactKernel_rescale {K : ℕ} (κ w r c : Fin K → ℝ) (hc : ∀ i, c i ≠ 0) (m : ℕ) :
    impactKernel (fun i => κ i / c i) (fun i => c i * w i) r m = impactKernel κ w r m

theorem impactBudget_rescale {K : ℕ} (a : ℝ) (κ q c : Fin K → ℝ) (hc : ∀ i, c i ≠ 0) :
    impactBudget a (fun i => κ i / c i) (fun i => c i * q i) = impactBudget a κ q

theorem impactKernel_common {K : ℕ} (lam : ℝ) (w r : Fin K → ℝ) (m : ℕ) :
    impactKernel (fun _ => lam) w r m = lam * ∑ i, w i * r i ^ m

theorem impactBudget_common {K : ℕ} (a lam : ℝ) (q : Fin K → ℝ) :
    impactBudget a (fun _ => lam) q = a + lam * ∑ i, q i

theorem impact_uniform_cut_kernel {K : ℕ} (θ : ℝ) (κ w r : Fin K → ℝ) (m : ℕ) :
    impactKernel κ (fun i => θ * w i) r m = θ * impactKernel κ w r m

theorem impact_uniform_cut_budget {K : ℕ} (a θ : ℝ) (κ q : Fin K → ℝ) :
    impactBudget a κ (fun i => θ * q i) = a + θ * (impactBudget a κ q - a)

theorem halt_budget {K : ℕ} (a : ℝ) (κ q q' : Fin K → ℝ) (d : Fin K) (hd : q' d = 0)
    (hne : ∀ i, i ≠ d → q' i = q i) : impactBudget a κ q' = impactBudget a κ q - κ d * q d

theorem halt_raises_iff {K : ℕ} (a : ℝ) (κ q q' : Fin K → ℝ) (d : Fin K) (hd : q' d = 0)
    (hne : ∀ i, i ≠ d → q' i = q i) : impactBudget a κ q < impactBudget a κ q' ↔ κ d * q d < 0

theorem same_memory_flow (κ₁ κ₂ q₁ q₂ d y : ℝ) (h1 : q₁ ≠ 0) (h2 : q₂ ≠ 0) :
    (κ₁ + d / q₁) * (q₁ * y) + (κ₂ - d / q₂) * (q₂ * y) = κ₁ * (q₁ * y) + κ₂ * (q₂ * y)

theorem same_memory_halt_gap (a κ₂ q₂ d : ℝ) (h2 : q₂ ≠ 0) :
    (a + κ₂ * q₂) - (a + (κ₂ - d / q₂) * q₂) = d

theorem small_gain_cut (a θ : ℝ) (g : ℂ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hg : ‖g‖ < 1) : ‖(a : ℂ) + (θ : ℂ) * (g - (a : ℂ))‖ < 1
```

## How the Lean statements relate to the printed proposition

| Printed | Lean | Relation |
|---|---|---|
| Part (i), last two sentences: the economy with `(kappa_i / c_i, c_i q_i)` has the same impact-weighted measure | `impactKernel_rescale`, `impactBudget_rescale` | The Lean statements give equality of every kernel tap and of the budget, for `c_i` nonzero of either sign. That the taps determine the measure, and that the law of prices is a function of the taps, are on paper. |
| Part (ii), first sentence: a common impact | `impactKernel_common`, `impactBudget_common` | As stated: the kernel is the impact times the kernel of the weights, and the budget is `a + kappa sum q_i`. The second sentence of part (ii) (non-negative impact-weighted weights reduce the model to the main text's with unit impact) is a relabeling and is on paper. |
| Part (iii): a uniform cut | `impact_uniform_cut_kernel`, `impact_uniform_cut_budget` | As stated, for every real `theta`. The estimation rate is on paper (it is main-text Theorem 7.1(i) applied through part (ii)). |
| Part (iv): halts | `halt_budget`, `halt_raises_iff` | A halt is written as a weight vector `q'` that is zero at `d` and equal to `q` elsewhere. As stated. |
| Part (v), first sentence: two classes with one memory | `same_memory_flow`, `same_memory_halt_gap` | `same_memory_flow` is the equality of the two classes' joint term in the price recursion at every value `y` of the common signal; `same_memory_halt_gap` is the difference `d` of the budgets after a halt of class 1 (the other classes' terms are common and are left out). That equal joint terms give equal laws of prices and flows is the model's recursion, on paper. The two identification claims at the end of part (v) are on paper. |
| Part (vi), last sentence: the loop gain after a cut | `small_gain_cut` | The pointwise bound: if the gain `g` has modulus below one and `0 <= a < 1`, then `a + theta (g - a)` has modulus below one for `theta` in `[0, 1]`. The step from a gain below one on the circle to stability (the maximum principle), the necessity of budget below one, and the counterexample are on paper. |

Hypotheses of the Lean statements are satisfiable: they are `c_i != 0`, `q_1 != 0`, `q_2 != 0`, `0 <= a < 1`,
`0 <= theta <= 1`, a gain of modulus below one, and a halted vector that agrees with `q` off `d`; for example
`c_i = q_1 = q_2 = 1`, `a = theta = 1/2`, `g = 0`, and `q'` equal to `q` with its `d`-th entry set to zero.

## Axioms

`PublicationRevision75Axioms.lean` prints the axioms of all eleven theorems. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `native_decide`, `implemented_by`,
`unsafe` or `axiom`.
