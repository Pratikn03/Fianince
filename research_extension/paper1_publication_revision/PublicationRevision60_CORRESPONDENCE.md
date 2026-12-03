# PublicationRevision60.lean: correspondence note

Subject: the disclosure game with relabeling, main text Proposition 7.6 (`n:relabelmain`) and Online Supplement
Proposition `n:relabel`. Namespace `Paper1Revision60`. Revisions 3 to 5 prove the algebraic steps one by one; this
file defines the game and its value $V_C$ and proves the whole proposition.

## Paper statements (quoted)

Online Supplement, Proposition `n:relabel` (`Paper1_JEDC_online_supplement.tex`), setting:

> A share $\chi \in (0, 1)$ of feedback activity belongs to a harmful class $\mathcal{H}$ and $1 - \chi$ to a benign
> class $\mathcal{B}$. Each retained unit has net social value $n_{\mathcal{H}} < 0 < n_{\mathcal{B}}$, and
> $\mathcal{H}$ traders earn private gain $b_{\mathcal{H}} > 0$ per retained unit. Without disclosure, the
> supervisor chooses a uniform retention $\theta \in [0, 1]$. With class tags, the supervisor sets retention
> $\theta_{\mathcal{H}}$ for label $\mathcal{H}$ and $\theta_{\mathcal{B}} \ge \theta_{\mathcal{H}}$ for label
> $\mathcal{B}$, and $\mathcal{H}$ traders may route a share $z \in [0, 1]$ of their activity through
> $\mathcal{B}$ accounts at resource cost $c_{\mathrm{R}} z^2 / 2$ per unit ($c_{\mathrm{R}} > 0$). An owner-linked
> audit trail prevents relabeling ($z \equiv 0$). Write $\alpha_{\mathcal{H}} = -n_{\mathcal{H}} > 0$,
> $m = \chi n_{\mathcal{H}} + (1 - \chi) n_{\mathcal{B}}$, $s_{\mathcal{B}} = (1 - \chi) n_{\mathcal{B}}$, and
> $g = c_{\mathrm{R}} / \{b_{\mathcal{H}}(2\alpha_{\mathcal{H}} + b_{\mathcal{H}})\}$.

Parts (i) to (iii) of the supplement proposition, and main text Proposition 7.6:

> (i) $\mathcal{H}$ traders route $z^* = \min\{1, b_{\mathcal{H}}(\theta_{\mathcal{B}} - \theta_{\mathcal{H}})/c_{\mathrm{R}}\}$.
> At the optimal policy the hiding share lies strictly in $(0, 1)$.
> (ii) $V_C$ is continuous and strictly increasing in $c_{\mathrm{R}}$, with $V_C(c_{\mathrm{R}}) \to 0$ as
> $c_{\mathrm{R}} \to 0$, $V_C(c_{\mathrm{R}}) \to V_A$ as $c_{\mathrm{R}} \to \infty$, and
> $V_C(c_{\mathrm{R}}) < V_A$ for every $c_{\mathrm{R}} > 0$.
> (iii) With fixed costs $F_C \le F_A$, the audit trail strictly dominates class tags exactly when
> $F_A - F_C < V_A - V_C(c_{\mathrm{R}})$. At zero incremental cost it dominates for every finite $c_{\mathrm{R}} > 0$.

The supplement adds, in its part (ii), that welfare is $\max\{0, m\}$ without disclosure and $s_{\mathcal{B}}$ under
an audit trail; the optimal policy and the closed form of $V_C$ in each of the cases $m \ge 0$ and $m < 0$; and the
hiding share at interior optima. In its part (iii) it adds a unique finite positive cutoff for $0 < F_A - F_C < V_A$
and that the trail never strictly dominates for $F_A - F_C \ge V_A$.

## Lean definitions (verbatim)

```lean
def mNet (χ α nB : ℝ) : ℝ := -(χ * α) + (1 - χ) * nB

def sBen (χ nB : ℝ) : ℝ := (1 - χ) * nB

noncomputable def gOf (α b c : ℝ) : ℝ := c / (b * (2 * α + b))

noncomputable def traderPayoff (b c θH θB z : ℝ) : ℝ := b * ((1 - z) * θH + z * θB) - c * z ^ 2 / 2

noncomputable def zStar (b c θH θB : ℝ) : ℝ := min 1 (b * (θB - θH) / c)

noncomputable def welfare (χ α nB c θH θB z : ℝ) : ℝ :=
  -(χ * α) * ((1 - z) * θH + z * θB) + (1 - χ) * nB * θB - χ * c * z ^ 2 / 2

noncomputable def tagWelfare (χ α nB b c θH θB : ℝ) : ℝ := welfare χ α nB c θH θB (zStar b c θH θB)

noncomputable def phi (a g : ℝ) : ℝ := a * min 1 (a * g) - (min 1 (a * g)) ^ 2 / (2 * g)

noncomputable def effA (χ α nB : ℝ) : ℝ := if 0 ≤ mNet χ α nB then α else sBen χ nB / χ

noncomputable def tagValue (χ α nB b c : ℝ) : ℝ := χ * phi (effA χ α nB) (gOf α b c)

def auditValue (χ α nB : ℝ) : ℝ := sBen χ nB - max 0 (mNet χ α nB)

noncomputable def optPolicy (χ α nB b c : ℝ) : ℝ × ℝ :=
  if 0 ≤ mNet χ α nB then (1 - min 1 (α * gOf α b c), 1) else (0, min 1 (sBen χ nB / χ * gOf α b c))
```

## Lean statements (verbatim)

```lean
theorem routing_best_response {b c θH θB : ℝ} (hb : 0 < b) (hc : 0 < c) (hθ : θH ≤ θB) :
    0 ≤ zStar b c θH θB ∧ zStar b c θH θB ≤ 1 ∧
      ∀ z, 0 ≤ z → z ≤ 1 → traderPayoff b c θH θB z ≤ traderPayoff b c θH θB (zStar b c θH θB)

theorem uniform_welfare_isGreatest (m : ℝ) :
    IsGreatest {x | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = m * θ} (max 0 m)

theorem audit_welfare_isGreatest {χ α nB : ℝ} (c : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB) :
    IsGreatest {x | ∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧ x = welfare χ α nB c θH θB 0} (sBen χ nB)

theorem tag_welfare_isGreatest {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    IsGreatest {x | ∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧ x = tagWelfare χ α nB b c θH θB}
      (max 0 (mNet χ α nB) + tagValue χ α nB b c)

theorem optPolicy_of_nonneg {χ α nB b c : ℝ} (hm : 0 ≤ mNet χ α nB) :
    optPolicy χ α nB b c = (1 - min 1 (α * gOf α b c), 1)

theorem optPolicy_of_neg {χ α nB b c : ℝ} (hm : mNet χ α nB < 0) :
    optPolicy χ α nB b c = (0, min 1 (sBen χ nB / χ * gOf α b c))

theorem tagValue_mnonneg_inner {χ α nB b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ mNet χ α nB) (h : α * gOf α b c ≤ 1) :
    tagValue χ α nB b c = χ * α ^ 2 * gOf α b c / 2

theorem tagValue_mnonneg_outer {χ α nB b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ mNet χ α nB) (h : 1 ≤ α * gOf α b c) :
    tagValue χ α nB b c = χ * α - χ / (2 * gOf α b c)

theorem tagValue_mneg_inner {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : mNet χ α nB < 0) (h : sBen χ nB * gOf α b c ≤ χ) :
    tagValue χ α nB b c = sBen χ nB ^ 2 * gOf α b c / (2 * χ)

theorem tagValue_mneg_outer {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : mNet χ α nB < 0) (h : χ ≤ sBen χ nB * gOf α b c) :
    tagValue χ α nB b c = sBen χ nB - χ / (2 * gOf α b c)

theorem opt_hiding_share_pos {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    0 < zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2

theorem opt_hiding_share_lt_one {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 < 1

theorem hiding_share_mnonneg_inner {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ mNet χ α nB) (h : α * gOf α b c ≤ 1) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 = α / (2 * α + b)

theorem hiding_share_mneg_inner {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : mNet χ α nB < 0) (h : sBen χ nB * gOf α b c ≤ χ) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 = sBen χ nB / (χ * (2 * α + b))

theorem hiding_share_interior_of_optimal {χ α nB b c θH θB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α)
    (hnB : 0 < nB) (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1)
    (hopt : tagWelfare χ α nB b c θH θB = max 0 (mNet χ α nB) + tagValue χ α nB b c) :
    0 < zStar b c θH θB ∧ zStar b c θH θB < 1

theorem tagValue_continuousOn {χ α nB b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ContinuousOn (fun c => tagValue χ α nB b c) (Ioi 0)

theorem tagValue_strictMonoOn {χ α nB b : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) : StrictMonoOn (fun c => tagValue χ α nB b c) (Ioi 0)

theorem tagValue_tendsto_zero {χ α nB b : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) :
    Tendsto (fun c => tagValue χ α nB b c) (𝓝[>] 0) (𝓝 0)

theorem tagValue_tendsto_audit {χ α nB b : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) : Tendsto (fun c => tagValue χ α nB b c) atTop (𝓝 (auditValue χ α nB))

theorem tagValue_lt_audit {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) : tagValue χ α nB b c < auditValue χ α nB

theorem audit_dominates_iff (χ α nB b c FA FC : ℝ) :
    max 0 (mNet χ α nB) + tagValue χ α nB b c - FC < max 0 (mNet χ α nB) + auditValue χ α nB - FA ↔
      FA - FC < auditValue χ α nB - tagValue χ α nB b c

theorem audit_dominates_zero_cost {χ α nB b c F : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    max 0 (mNet χ α nB) + tagValue χ α nB b c - F < max 0 (mNet χ α nB) + auditValue χ α nB - F

theorem audit_never_dominates {χ α nB b c FA FC : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (hF : auditValue χ α nB ≤ FA - FC) :
    ¬ (FA - FC < auditValue χ α nB - tagValue χ α nB b c)

theorem cutoff_existsUnique {χ α nB b Δ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hΔ0 : 0 < Δ) (hΔ1 : Δ < auditValue χ α nB) :
    ∃! c : ℝ, 0 < c ∧ auditValue χ α nB - tagValue χ α nB b c = Δ

theorem relabel_example :
    (0 ≤ mNet (1 / 2) 1 2 ∧ 0 < tagValue (1 / 2) 1 2 1 1 ∧ tagValue (1 / 2) 1 2 1 1 < auditValue (1 / 2) 1 2) ∧
    (mNet (1 / 2) 1 (1 / 2) < 0 ∧ 0 < tagValue (1 / 2) 1 (1 / 2) 1 1
      ∧ tagValue (1 / 2) 1 (1 / 2) 1 1 < auditValue (1 / 2) 1 (1 / 2))
```

The file also proves the lemmas these rest on (the `phi_*` lemmas, `gOf_pos`, `tagWelfare_interior`, `tagWelfare_le`,
`optPolicy_feasible`, `optPolicy_gap`, `tagWelfare_optPolicy`, `hiding_share_eq`, `chi_effA_eq_audit`, `tagValue_pos`
and others); `PublicationRevision60Axioms.lean` lists every one.

## Correspondence

| Paper | Lean |
|---|---|
| $\chi \in (0,1)$, $\alpha_{\mathcal H} = -n_{\mathcal H} > 0$, $n_{\mathcal B} > 0$, $b_{\mathcal H} > 0$, $c_{\mathrm R} > 0$ | `χ`, `α`, `nB`, `b`, `c` with `0 < χ`, `χ < 1`, `0 < α`, `0 < nB`, `0 < b`, `0 < c` |
| $m$, $s_{\mathcal B}$, $g$ | `mNet`, `sBen`, `gOf` |
| the trader's objective $b\{(1-z)\theta_{\mathcal H} + z\theta_{\mathcal B}\} - c z^2/2$ | `traderPayoff` |
| $z^*$ | `zStar`; `routing_best_response` proves it maximizes `traderPayoff` on `[0, 1]` |
| social welfare under tags, $m\theta_{\mathcal B} + \chi\alpha d(1 - z) - \chi c z^2/2$ with $d = \theta_{\mathcal B} - \theta_{\mathcal H}$ | `welfare`, written as $-\chi\alpha\{(1-z)\theta_{\mathcal H} + z\theta_{\mathcal B}\} + s_{\mathcal B}\theta_{\mathcal B} - \chi c z^2/2$ (the same expression); `tagWelfare` inserts the best response |
| welfare $\max\{0, m\}$ without disclosure | `uniform_welfare_isGreatest` |
| welfare $s_{\mathcal B}$ under an audit trail ($z \equiv 0$) | `audit_welfare_isGreatest` |
| $V_C$, the welfare gain of the best tag policy over the uniform cut | `tagValue`; `tag_welfare_isGreatest` proves that the largest welfare over all policies $0 \le \theta_{\mathcal H} \le \theta_{\mathcal B} \le 1$ is `max 0 m + tagValue` |
| the optimal policy in each case | `optPolicy`, with `optPolicy_of_nonneg` and `optPolicy_of_neg` |
| the four closed forms of $V_C$ | `tagValue_mnonneg_inner`, `tagValue_mnonneg_outer`, `tagValue_mneg_inner`, `tagValue_mneg_outer` |
| the hiding share lies strictly in $(0, 1)$ | `opt_hiding_share_pos`, `opt_hiding_share_lt_one` at `optPolicy`; `hiding_share_interior_of_optimal` at every optimal policy |
| the hiding share at interior optima | `hiding_share_mnonneg_inner`, `hiding_share_mneg_inner` |
| $V_A = s_{\mathcal B} - \max\{0, m\}$ | `auditValue` |
| $V_C$ continuous and strictly increasing in $c_{\mathrm R}$ | `tagValue_continuousOn`, `tagValue_strictMonoOn` on `Ioi 0` |
| $V_C \to 0$ as $c_{\mathrm R} \to 0$; $V_C \to V_A$ as $c_{\mathrm R} \to \infty$ | `tagValue_tendsto_zero` (along `𝓝[>] 0`), `tagValue_tendsto_audit` (along `atTop`) |
| $V_C < V_A$ for every $c_{\mathrm R} > 0$ | `tagValue_lt_audit` |
| record choice | `audit_dominates_iff`, `audit_dominates_zero_cost`, `audit_never_dominates`, `cutoff_existsUnique` |

The total welfare of a record is its gross welfare less its fixed cost: `max 0 m + tagValue - FC` under class tags and
`max 0 m + auditValue - FA` under the audit trail (`auditValue` is `sBen - max 0 m` by definition, and
`audit_welfare_isGreatest` proves that `sBen` is the largest welfare under the trail).

## Hypotheses

Only the sign and range conditions of the paper's setting. `relabel_example` shows them satisfiable in both cases
($m \ge 0$ and $m < 0$). The record-choice statements do not need $F_C \le F_A$.

## What is not formalized

Nothing of the proposition. Uniqueness of the optimal policy is not claimed by the paper (it says "one optimum" when
$m \ge 0$) and is not proved; the hiding-share bounds are proved for every optimal policy. The three economic
consequences stated after the supplement proposition, including the remark on total-return swaps, are discussion, not
part of the statement.

## Axioms

`PublicationRevision60Axioms.lean`: all 49 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
