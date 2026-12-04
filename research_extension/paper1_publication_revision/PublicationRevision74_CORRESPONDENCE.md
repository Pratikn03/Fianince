# PublicationRevision74.lean: correspondence note

Subject: Technical Appendix, Section `app:lucas` ("Trading rules that respond to policy"), Proposition `prop:lucas`
(endogenous rules), added on 4 December 2026 as Fix 8 of the master revision plan. Namespace `Paper1Revision74`. The
file imports Mathlib only.

## Paper statement (quoted)

Technical Appendix (`Paper1_Technical_Appendix.tex`), Section `app:lucas`. Class `i` is a unit mass of desks that
pick a scale `q >= 0` to maximize `(beta_i V_i - tau T_i) q - (1/2)(b_i V_i + nu D_i) q^2`, where `V_i` and `D_i`
are the variances of the class's signal and of its one-period change, `T_i = sqrt(2 D_i / pi)`, `tau` is a
proportional tax and `nu` a quadratic charge. The pre-policy scale is `q_i^0 = beta_i / b_i`, the retention is
`phi_i = q_i / q_i^0`, and the elasticity is `e_i = D_i / (b_i V_i)`.

> \begin{proposition}[Endogenous rules]\label{prop:lucas}
> Fix $(a, \kappa, \sigma^2)$, the memory rates, pre-policy scales $q_i^0 > 0$ with $S_0 < 1$, and a charge $\nu > 0$.
> \begin{enumerate}
>   \item[(i)] \emph{Existence.} For every $(b_i) \in (0, \infty)^K$ a self-consistent equilibrium exists. In every self-consistent equilibrium, and in the partial reading, $0 < \varphi_i < 1$ for each class and $a < S_\nu < S_0$.
>   \item[(ii)] \emph{The response is not identified.} The pre-policy law of prices and of every class's flow depends on $(\beta_i, b_i)$ only through the ratios $q_i^0 = \beta_i / b_i$. For every $\varphi \in (0, 1)^K$ there are parameters $(\beta_i, b_i)$ with these ratios under which the charge has retentions $\varphi$, in the partial reading and in a self-consistent equilibrium. Hence every number in $(a, S_0)$ is the budget under the charge of some economy with the given pre-policy law of prices and of tagged flows, and two such economies with retentions $\varphi$ and $\varphi'$ differ in that budget by $\kappa \sum_i (\varphi_i - \varphi'_i) q_i^0$. The same holds for a proportional tax $\tau > 0$.
>   \item[(iii)] \emph{The knife-edge.} The charge is a uniform cut, $\varphi_i = \theta$ for every $i$, if and only if the elasticities $e_i$ are equal. Then $\theta = 1 / (1 + \nu e)$ for the common value $e$, $k_m(\nu) = \theta k_m(0)$ for every $m$ and $S_\nu = a + \theta (S_0 - a)$, so that main-text Theorem~\ref{M-n:separation}(i) applies to a cut of size $\theta$. By~(ii), pre-policy prices do not reveal $\theta$. Equal risk parameters $b_i$ give equal elasticities only if $D_i / V_i$ is the same for every class.
>   \item[(iv)] \emph{The rigid limit.} For every class, $0 < 1 - \varphi_i \le \nu e_i \le 4 \nu / b_i$. Hence $|k_m(\nu) - k_m(0)| \le 4 \nu \sum_i (q_i^0 / b_i)(1 - r_i) r_i^m$ and $0 < S_0 - S_\nu \le 4 \nu \kappa \sum_i q_i^0 / b_i$. As $\min_i b_i \to \infty$ at fixed ratios $\beta_i / b_i$, every class keeps its pre-policy scale and the economy under the charge is the fixed-rule economy of the main text.
>   \item[(v)] \emph{A record under the policy.} In each reading, the economy under the charge has the form of main-text~\eqref{M-eq:baseline} with constant scales $\varphi_i q_i^0$, and it lies in every class of main-text Theorem~\ref{M-n:passiveupper} that contains the pre-policy economy. With Gaussian news and known $(a, \kappa)$, one passive pricing-error record made under the charge therefore estimates $S_\nu$ at the rate of Theorem~\ref{M-n:passiveupper}(i), whatever the elasticities.
> \end{enumerate}
> \end{proposition}

## Lean statements (verbatim)

```lean
noncomputable def surplus (β b V D T τ ν q : ℝ) : ℝ :=
  (β * V - τ * T) * q - (1 / 2) * (b * V + ν * D) * q ^ 2

noncomputable def chargeScale (β b V D ν : ℝ) : ℝ := β * V / (b * V + ν * D)

noncomputable def taxScale (β b V T τ : ℝ) : ℝ := max 0 ((β * V - τ * T) / (b * V))

theorem chargeScale_optimal (β b V D T ν q : ℝ) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    surplus β b V D T 0 ν q ≤ surplus β b V D T 0 ν (chargeScale β b V D ν)

theorem taxScale_optimal (β b V D T τ q : ℝ) (hb : 0 < b) (hV : 0 < V) (hq : 0 ≤ q) :
    surplus β b V D T τ 0 q ≤ surplus β b V D T τ 0 (taxScale β b V T τ)

theorem prepolicy_scale (β b V D : ℝ) (hb : b ≠ 0) (hV : V ≠ 0) : chargeScale β b V D 0 = β / b

theorem prepolicy_ratio_only (β b V D l : ℝ) (hb : b ≠ 0) (hV : V ≠ 0) (hl : l ≠ 0) :
    chargeScale (l * β) (l * b) V D 0 = chargeScale β b V D 0

theorem charge_retention (β b V D ν : ℝ) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    chargeScale β b V D ν = β / b * (1 / (1 + ν * D / (b * V)))

theorem charge_retention_realizable (q0 φ ν V D : ℝ) (hq0 : 0 < q0) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hν : 0 < ν)
    (hV : 0 < V) (hD : 0 < D) :
    ∃ β b : ℝ, 0 < β ∧ 0 < b ∧ chargeScale β b V D 0 = q0 ∧ chargeScale β b V D ν = φ * q0

theorem tax_retention_realizable (q0 φ τ V T : ℝ) (hq0 : 0 < q0) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hτ : 0 < τ)
    (hV : 0 < V) (hT : 0 < T) :
    ∃ β b : ℝ, 0 < β ∧ 0 < b ∧ β / b = q0 ∧ taxScale β b V T τ = φ * q0

theorem lucas_nonidentification {K : ℕ} (a κ ν : ℝ) (hν : 0 < ν) (q0 V D V' D' φ φ' : Fin K → ℝ)
    (hq0 : ∀ i, 0 < q0 i) (hV : ∀ i, 0 < V i) (hD : ∀ i, 0 < D i) (hV' : ∀ i, 0 < V' i) (hD' : ∀ i, 0 < D' i)
    (hφ : ∀ i, 0 < φ i ∧ φ i < 1) (hφ' : ∀ i, 0 < φ' i ∧ φ' i < 1) :
    ∃ β b β' b' : Fin K → ℝ,
      (∀ i, 0 < β i ∧ 0 < b i ∧ 0 < β' i ∧ 0 < b' i) ∧
      (∀ i, chargeScale (β i) (b i) (V i) (D i) 0 = q0 i) ∧
      (∀ i, chargeScale (β' i) (b' i) (V' i) (D' i) 0 = q0 i) ∧
      (∀ i, chargeScale (β i) (b i) (V i) (D i) ν = φ i * q0 i) ∧
      (∀ i, chargeScale (β' i) (b' i) (V' i) (D' i) ν = φ' i * q0 i) ∧
      (a + κ * ∑ i, chargeScale (β i) (b i) (V i) (D i) ν)
        - (a + κ * ∑ i, chargeScale (β' i) (b' i) (V' i) (D' i) ν) = κ * ∑ i, (φ i - φ' i) * q0 i

theorem lucas_budget_any {K : ℕ} (a κ ν s : ℝ) (hκ : 0 < κ) (hν : 0 < ν) (q0 V D : Fin K → ℝ)
    (hq0 : ∀ i, 0 < q0 i) (hV : ∀ i, 0 < V i) (hD : ∀ i, 0 < D i) (hs : a < s) (hs' : s < a + κ * ∑ i, q0 i) :
    ∃ β b : Fin K → ℝ, (∀ i, 0 < β i ∧ 0 < b i) ∧ (∀ i, chargeScale (β i) (b i) (V i) (D i) 0 = q0 i) ∧
      a + κ * ∑ i, chargeScale (β i) (b i) (V i) (D i) ν = s

theorem knife_edge (b₁ V₁ D₁ b₂ V₂ D₂ ν : ℝ) (hb₁ : 0 < b₁) (hV₁ : 0 < V₁) (hD₁ : 0 ≤ D₁) (hb₂ : 0 < b₂)
    (hV₂ : 0 < V₂) (hD₂ : 0 ≤ D₂) (hν : 0 < ν) :
    1 / (1 + ν * D₁ / (b₁ * V₁)) = 1 / (1 + ν * D₂ / (b₂ * V₂)) ↔ D₁ / (b₁ * V₁) = D₂ / (b₂ * V₂)

theorem uniform_cut_of_common_elasticity {K : ℕ} (ν e : ℝ) (hν : 0 ≤ ν) (β b V D r : Fin K → ℝ)
    (hb : ∀ i, 0 < b i) (hV : ∀ i, 0 < V i) (hD : ∀ i, 0 ≤ D i) (he : ∀ i, D i / (b i * V i) = e) :
    (∀ i, chargeScale (β i) (b i) (V i) (D i) ν = 1 / (1 + ν * e) * (β i / b i)) ∧
      ∀ m : ℕ, ∑ i, chargeScale (β i) (b i) (V i) (D i) ν * (1 - r i) * r i ^ m
        = 1 / (1 + ν * e) * ∑ i, β i / b i * (1 - r i) * r i ^ m

theorem rigid_bound (β b V D ν : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    |chargeScale β b V D ν - β / b| ≤ β / b * (ν * D / (b * V))

theorem rigid_bound_four (β b V D ν : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (hDV : D ≤ 4 * V) : |chargeScale β b V D ν - β / b| ≤ β / b * (4 * ν / b)

theorem rigid_limit (β b V D ν : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    Tendsto (fun l : ℝ => chargeScale (l * β) (l * b) V D ν) atTop (𝓝 (β / b))
```

## How the Lean statements relate to the printed proposition

| Printed | Lean | Relation |
|---|---|---|
| The desk's optimal scale (Setting, and the step "The desk" of the proof) | `chargeScale_optimal`, `taxScale_optimal` | As stated, for a charge alone and for a tax alone. The Lean statements do not cover a charge and a tax together; the proposition does not use that case. |
| Pre-policy scale `beta_i / b_i`; the pre-policy law depends on `(beta_i, b_i)` through the ratio (part (ii), first sentence) | `prepolicy_scale`, `prepolicy_ratio_only` | The Lean statements are about the scale. That the price law is a function of the scales is the model's definition and is not formalized. |
| Retention `1 / (1 + nu e_i)` | `charge_retention` | As stated. |
| Part (ii): every retention vector in `(0,1)^K` is produced by some `(beta_i, b_i)` with the given pre-policy scales; the budget difference; every number in `(a, S_0)` is a budget under the charge; the same for a tax | `charge_retention_realizable`, `tax_retention_realizable`, `lucas_nonidentification`, `lucas_budget_any` | The Lean statements take the moments `V_i`, `D_i`, `T_i` as arbitrary positive numbers, so they hold for the pre-policy moments and for the moments at the target scales. They do not prove that those numbers are the moments of a stationary law; the proof in the paper does (step "Moments"). `lucas_budget_any` needs `kappa > 0`. For the tax the Lean statement covers one class; the K-class statement and its budget range are on paper. |
| Part (iii): uniform cut if and only if the elasticities are equal; then `k_m(nu) = theta k_m(0)` | `knife_edge`, `uniform_cut_of_common_elasticity` | `knife_edge` is the equivalence for two classes, which gives it for any number. `uniform_cut_of_common_elasticity` is the kernel identity for `K` classes with common elasticity `e`, with `theta = 1 / (1 + nu e)`. The sentence "pre-policy prices do not reveal theta" follows from part (ii). The budget formula `S_nu = a + theta (S_0 - a)` is immediate from the scales and is not a separate Lean statement. |
| Part (iv): `1 - phi_i <= nu e_i <= 4 nu / b_i`; the limit | `rigid_bound`, `rigid_bound_four`, `rigid_limit` | The Lean statements bound the scale, `|q_i - q_i^0| <= q_i^0 nu e_i`, which is the printed bound times `q_i^0`. `rigid_bound_four` takes `D <= 4 V` as a hypothesis; the paper proves it from stationarity. The two summed bounds on the kernel and the budget are on paper. `rigid_limit` scales `(beta, b)` by a factor that tends to infinity with `V`, `D` held fixed; in the self-consistent reading the moments move with the factor, and the paper's limit follows from the uniform bound `4 nu / b_i` instead. |
| Part (i): existence of a self-consistent equilibrium | none | On paper (Brouwer's theorem on the box of scales, with continuity and positivity of the moments). |
| Part (v): a record made under the policy | none | On paper; it applies main-text Theorem 6.2(i) to the economy under the charge. |

Hypotheses of the Lean statements are satisfiable. All are sign or order conditions on real numbers (`0 < b`,
`0 < V`, `0 <= D`, `0 < nu`, `0 < phi < 1`, `D <= 4 V`, `a < s < a + kappa * sum q0`, a common value `e` of
`D / (b V)`). One point meets them all: one class, `beta = b = V = D = T = nu = tau = q0 = phi = 1/2`, `a = 0`,
`kappa = 1`, `s = 1/4` and `e = 2`.

## Axioms

`PublicationRevision74Axioms.lean` prints the axioms of all fourteen theorems. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `native_decide`, `implemented_by`,
`unsafe` or `axiom`.
