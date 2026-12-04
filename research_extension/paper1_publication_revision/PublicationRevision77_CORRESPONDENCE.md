# PublicationRevision77.lean: correspondence note

Subject: Technical Appendix, Section `app:enforcement` ("Audits with fines, and repeated surveillance"),
Propositions `prop:auditfine` and `prop:repeated`, added on 4 December 2026 as Fix 13 of the master revision plan.
Namespace `Paper1Revision77`. The file imports Mathlib only.

## Paper statements (quoted from `Paper1_Technical_Appendix.tex`)

Setting of the first proposition:

> \paragraph{Audits and fines: setting.} Keep the setting and the notation of Supplement Proposition~\ref{S-n:relabel}. In addition, the activity that a harmful trader routes through a benign label is audited with probability $p_{\mathrm a} \in [0, 1]$, an audit reveals the routing, and an audited trader pays a fine $f \ge 0$ per routed unit. Write $\pi = p_{\mathrm a} f$ for the expected fine per routed unit. Fines are transfers and do not enter welfare. The cost of auditing is treated as a fixed cost, to be set against the gain like $F_C$. With label gap $d = \theta_{\mathcal B} - \theta_{\mathcal H}$, a harmful trader chooses $z \in [0, 1]$ to maximize $b_{\mathcal H}(\theta_{\mathcal H} + z d) - \pi z - c_{\mathrm R} z^2 / 2$. Let $V_C(c_{\mathrm R}, \pi)$ be the welfare gain of the best class-tag policy over the uniform cut, so that $V_C(c_{\mathrm R}, 0)$ is the $V_C(c_{\mathrm R})$ of Proposition~\ref{S-n:relabel}, and let $d_0 = \pi / b_{\mathcal H}$.

> \begin{proposition}[Audits and fines]\label{prop:auditfine}
> In this setting, for every $c_{\mathrm R} > 0$:
> \begin{enumerate}
>   \item[(i)] \emph{Routing.} Harmful traders route $z^* = \min\{1, (b_{\mathcal H} d - \pi)^+ / c_{\mathrm R}\}$. Truthful tagging, $z = 0$, is their unique best response if and only if $\pi \ge b_{\mathcal H} d$.
>   \item[(ii)] \emph{Threshold.} Class tags attain the value of an owner-linked audit trail, $V_C(c_{\mathrm R}, \pi) = V_A$, if and only if $\pi \ge b_{\mathcal H}$. The policy is then $(\theta_{\mathcal H}, \theta_{\mathcal B}) = (0, 1)$ and nothing is routed. If $\pi < b_{\mathcal H}$, then $V_C(c_{\mathrm R}, \pi) < V_A$.
>   \item[(iii)] \emph{Value below the threshold.} Let $\pi < b_{\mathcal H}$. If $\bar n \ge 0$, one optimum sets $\theta_{\mathcal B} = 1$ and the label gap $d_0 + e^*$ with $e^* = \min\{1 - d_0,\ \alpha_{\mathcal H} g (1 - \pi / c_{\mathrm R})^+\}$, and
>   \[
>     V_C(c_{\mathrm R}, \pi) = \chi \Bigl\{ \alpha_{\mathcal H} d_0 + \alpha_{\mathcal H} \Bigl(1 - \frac{\pi}{c_{\mathrm R}}\Bigr) e^* - \frac{(e^*)^2}{2 g} \Bigr\} .
>   \]
>   If $\bar n < 0$, it sets $\theta_{\mathcal H} = 0$ and $\theta_{\mathcal B} = d_0 + e^*$ with $e^* = \min\{1 - d_0,\ (g / \chi)(s_{\mathcal B} - \chi \alpha_{\mathcal H} \pi / c_{\mathrm R})^+\}$, and
>   \[
>     V_C(c_{\mathrm R}, \pi) = s_{\mathcal B} d_0 + \Bigl(s_{\mathcal B} - \frac{\chi \alpha_{\mathcal H} \pi}{c_{\mathrm R}}\Bigr) e^* - \frac{\chi (e^*)^2}{2 g} .
>   \]
>   In both cases the routed share is $b_{\mathcal H} e^* / c_{\mathrm R} < 1$.
>   \item[(iv)] \emph{Bounds and limits.} $V_C(c_{\mathrm R}, \pi)$ is nondecreasing in $\pi$, and
>   \[
>     \max\Bigl\{ V_C(c_{\mathrm R}, 0),\ V_A \min\Bigl(1, \frac{\pi}{b_{\mathcal H}}\Bigr) \Bigr\} \;\le\; V_C(c_{\mathrm R}, \pi) \;\le\; \min\Bigl\{ V_A,\ V_C(c_{\mathrm R}, 0) + V_A \frac{\pi}{b_{\mathcal H}} \Bigr\} .
>   \]
>   Hence $V_C(c_{\mathrm R}, \pi) \to V_C(c_{\mathrm R}, 0)$ as $\pi \to 0$; $V_C(c_{\mathrm R}, \pi) \to 0$ as $\pi$ and $c_{\mathrm R}$ tend to zero together; and $V_C(c_{\mathrm R}, \pi) \to V_A \min(1, \pi / b_{\mathcal H})$ as $c_{\mathrm R} \to 0$ at a fixed $\pi$.
> \end{enumerate}
> \end{proposition}

Setting of the second proposition:

> \paragraph{Repeated surveillance: setting.} Take the game of Supplement Proposition~\ref{S-prop:endogenous_supervisor} with the one-sided Gaussian test and a monitoring size $\alpha \in [\alpha_{\min}, \bar\alpha]$ held fixed. In a period the group chooses $\delta \in [0, \delta_0]$, the test rejects with probability $P_{\mathrm d}(\delta) = \Phi(\sqrt{2 c N \delta^n} - z_\alpha)$, which increases with $\delta$, a rejection costs the group $\mathcal{L}$, and the distortion costs it $c_{\mathrm d} (\delta_0 - \delta)^2$. Periods are $t = 0, 1, 2, \dots$, and the group and the supervisor discount by $\delta_S \in (0, 1)$. The supervisor commits to a rule. In a \emph{normal} period it monitors. If the test rejects, the inquiry takes place and the next period is normal. If the test does not reject, the next $T$ periods are a \emph{restriction}: no test is run, the group loses $B > 0$ per period and the supervisor $K \ge 0$ per period, and a normal period follows. The restriction stands for a blanket measure, such as the uniform cut, applied because the record does not tell the group from its neighbour. $T = \infty$ is a permanent restriction, a grim trigger. Write $a_T = (1 - \delta_S^T) / (1 - \delta_S)$ and $a_\infty = 1 / (1 - \delta_S)$, $P_1 = P_{\mathrm d}(\delta_0)$, and $v = V_{\mathrm{det}}(P_1 - \alpha) - C(\alpha)$ for the supervisor's payoff in a normal period in which the group is at $\delta_0$. $V_{\mathrm n}$ and $V_{\mathrm p}$ are the group's values at the start of a normal period and of a restriction.

> \begin{proposition}[Repeated surveillance]\label{prop:repeated}
> In this setting:
> \begin{enumerate}
>   \item[(i)] \emph{Effective stake.} In a normal period the group minimizes $\mathcal{L}_{\mathrm{eff}} P_{\mathrm d}(\delta) + c_{\mathrm d} (\delta_0 - \delta)^2$ with $\mathcal{L}_{\mathrm{eff}} = \mathcal{L} - \delta_S (V_{\mathrm n} - V_{\mathrm p})$: the one-shot problem of Theorem~\ref{S-n:paradox} with the inquiry cost replaced by $\mathcal{L}_{\mathrm{eff}}$. If the group behaves in the same way in every normal period, with rejection probability $P$ and one-period loss $\ell$, then
>   \[
>     V_{\mathrm n} - V_{\mathrm p} = \frac{a_T (B - \ell)}{1 + \delta_S (1 - P) a_T} .
>   \]
>   \item[(ii)] \emph{Threshold.} Full separation, $\delta = \delta_0$ in every normal period, is optimal for the group if and only if
>   \[
>     \delta_S\, a_T\, (B - \mathcal{L}) \ \ge\ \mathcal{L} ,
>   \]
>   which for a permanent restriction reads $\delta_S \ge \mathcal{L} / B$. The condition does not involve $N$, $\alpha$, $c$, $n$ or $c_{\mathrm d}$, and it fails for every $\delta_S$ and $T$ when $B \le \mathcal{L}$.
>   \item[(iii)] \emph{No collapse.} If the condition of~(ii) holds, the supervisor's value of the rule at the start of a normal period is
>   \[
>     W_{\mathrm n} = \frac{v - \delta_S (1 - P_1) K a_T}{(1 - \delta_S)\{1 + \delta_S (1 - P_1) a_T\}} ,
>   \]
>   which is positive if and only if $v > \delta_S (1 - P_1) K a_T$. Since $P_1 \to 1$ as $N \to \infty$, it is positive for all large $N$ whenever $V_{\mathrm{det}}(1 - \alpha) > C(\alpha)$, whereas under high stakes the payoff of committing to $\alpha$ in the one-shot game is negative for large $N$ (Proposition~\ref{S-prop:endogenous_supervisor}(ii)).
>   \item[(iv)] \emph{Myopic limit.} $|\delta_S (V_{\mathrm n} - V_{\mathrm p})| \le \delta_S \max(B, \mathcal{L}) / (1 - \delta_S)$. Hence $\mathcal{L}_{\mathrm{eff}} \to \mathcal{L}$ as $\delta_S \to 0$, the group's objective converges uniformly on $[0, \delta_0]$ to that of the one-shot game, and every limit of its optimal distances is optimal in the one-shot game. If $\{\mathcal{L} - \delta_S \max(B, \mathcal{L}) / (1 - \delta_S)\}(1 - \alpha) > c_{\mathrm d} \delta_0^2$, the effective stake is high in the sense of Proposition~\ref{S-prop:endogenous_supervisor}(i).
> \end{enumerate}
> \end{proposition}

## Lean statements (verbatim)

```lean
theorem audit_route_optimal (m c z : ℝ) (hc : 0 < c) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    m * z - c * z ^ 2 / 2 ≤ m * min 1 (max 0 (m / c)) - c * (min 1 (max 0 (m / c))) ^ 2 / 2

theorem audit_truthful_iff (m c : ℝ) (hc : 0 < c) : min 1 (max 0 (m / c)) = 0 ↔ m ≤ 0

theorem audit_truthful_strict (m c z : ℝ) (hc : 0 < c) (hm : m ≤ 0) (hz : 0 < z) :
    m * z - c * z ^ 2 / 2 < m * 0 - c * (0 : ℝ) ^ 2 / 2

theorem audit_welfare_le (χ nH sB c θH θB z : ℝ) (hχ : 0 < χ) (hn : nH < 0) (hs : 0 < sB) (hc : 0 < c)
    (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1) (hz0 : 0 ≤ z) :
    χ * nH * (θH + z * (θB - θH)) + sB * θB - χ * c * z ^ 2 / 2 ≤ sB

theorem audit_welfare_eq_iff (χ nH sB c θH θB z : ℝ) (hχ : 0 < χ) (hn : nH < 0) (hs : 0 < sB) (hc : 0 < c)
    (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1) (hz0 : 0 ≤ z) :
    χ * nH * (θH + z * (θB - θH)) + sB * θB - χ * c * z ^ 2 / 2 = sB ↔ θB = 1 ∧ θH = 0 ∧ z = 0

theorem audit_full_value_iff (χ nH sB b π c : ℝ) (hχ : 0 < χ) (hn : nH < 0) (hs : 0 < sB) (hc : 0 < c) :
    (∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧
      χ * nH * (θH + min 1 (max 0 ((b * (θB - θH) - π) / c)) * (θB - θH)) + sB * θB
        - χ * c * (min 1 (max 0 ((b * (θB - θH) - π) / c))) ^ 2 / 2 = sB) ↔ b ≤ π

theorem audit_beyond_gap (α b c π e : ℝ) (hb : 0 < b) (hc : 0 < c) :
    α * (π / b + e) * (1 - b * e / c) - c * (b * e / c) ^ 2 / 2
      = α * π / b + α * (1 - π / c) * e - e ^ 2 * (b * (2 * α + b)) / (2 * c)

theorem audit_beyond_gap_le (α b c π e : ℝ) (hα : 0 ≤ α) (hb : 0 < b) (hc : 0 < c) (hπ : 0 ≤ π) (he : 0 ≤ e) :
    α * (π / b + e) * (1 - b * e / c) - c * (b * e / c) ^ 2 / 2
      ≤ α * π / b + (α * e - e ^ 2 * (b * (2 * α + b)) / (2 * c))

theorem stake_rearrange (L δ p k Vn Vp : ℝ) :
    -(L * p) - k + δ * (p * Vn + (1 - p) * Vp) = δ * Vp - ((L - δ * (Vn - Vp)) * p + k)

theorem punish_value (δ B Vn : ℝ) (T : ℕ) :
    (∑ t ∈ range T, δ ^ t * (-B)) + δ ^ T * Vn
      = -B * (∑ t ∈ range T, δ ^ t) + (1 - (1 - δ) * ∑ t ∈ range T, δ ^ t) * Vn

theorem continuation_gap (δ a B l P Vn Vp : ℝ)
    (hp : Vp = -B * a + (1 - (1 - δ) * a) * Vn) (hn : Vn = -l + δ * (P * Vn + (1 - P) * Vp)) :
    (Vn - Vp) * (1 + a * δ * (1 - P)) = a * (B - l)

theorem separation_threshold (δ a B L P Vn Vp : ℝ) (hδ0 : 0 < δ) (ha : 0 < a) (hP1 : P ≤ 1)
    (hp : Vp = -B * a + (1 - (1 - δ) * a) * Vn) (hn : Vn = -(L * P) + δ * (P * Vn + (1 - P) * Vp)) :
    L ≤ δ * (Vn - Vp) ↔ L ≤ δ * a * (B - L)

theorem grim_threshold (δ B L : ℝ) (hδ1 : δ < 1) :
    L ≤ δ * (1 / (1 - δ)) * (B - L) ↔ L ≤ δ * B

theorem finite_threshold (δ B L : ℝ) (T : ℕ) (hδ1 : δ < 1) :
    L ≤ δ * (∑ t ∈ range T, δ ^ t) * (B - L) ↔ L * (1 - δ) ≤ δ * (1 - δ ^ T) * (B - L)

theorem separate_of_nonpos_stake (Leff c δ0 δ : ℝ) (P : ℝ → ℝ) (hL : Leff ≤ 0) (hc : 0 ≤ c)
    (hmono : P δ ≤ P δ0) :
    Leff * P δ0 + c * (δ0 - δ0) ^ 2 ≤ Leff * P δ + c * (δ0 - δ) ^ 2

theorem crowd_of_pos_stake (Leff c δ0 m h : ℝ) (P : ℝ → ℝ) (hL : 0 < Leff)
    (hh0 : 0 < h) (hh : c * h < Leff * m) (hslope : m * h ≤ P δ0 - P (δ0 - h)) :
    Leff * P (δ0 - h) + c * (δ0 - (δ0 - h)) ^ 2 < Leff * P δ0 + c * (δ0 - δ0) ^ 2

theorem supervisor_value_pos_iff (δ a v K P Wn Wp : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a) (hP1 : P ≤ 1)
    (hp : Wp = -K * a + (1 - (1 - δ) * a) * Wn) (hn : Wn = v + δ * (P * Wn + (1 - P) * Wp)) :
    0 < Wn ↔ δ * (1 - P) * K * a < v

theorem myopic_stake_bound (δ M Vn Vp : ℝ) (hδ0 : 0 ≤ δ)
    (hn : -(M / (1 - δ)) ≤ Vn ∧ Vn ≤ 0) (hp : -(M / (1 - δ)) ≤ Vp ∧ Vp ≤ 0) :
    |δ * (Vn - Vp)| ≤ δ * (M / (1 - δ))

theorem stake_stays_high (L δΔ bound α k : ℝ) (hα : α < 1) (hΔ : |δΔ| ≤ bound)
    (hhigh : k < (L - bound) * (1 - α)) : k < (L - δΔ) * (1 - α)
```

## How the Lean statements relate to the printed propositions

Lean writes `b` for the private gain `b_H`, `c` for the routing cost `c_R` (first proposition) or the distortion cost
`c_d` (second), `π` for the expected fine, `nH` for `n_H`, `sB` for `s_B`, `α` for `α_H = -n_H`, `δ` for the discount
factor `δ_S`, `a` for `a_T`, `L` for the inquiry cost, `l` for a one-period loss, `P` for a rejection probability.

| Printed | Lean | Relation |
|---|---|---|
| `prop:auditfine`(i), the routing rule | `audit_route_optimal` | The part of the trader's objective that depends on `z` is `m z - c z^2/2` with `m = b_H d - π`. The Lean statement says that `min 1 (max 0 (m/c))` does at least as well as every `z` in `[0, 1]`. As stated. |
| (i), truthful tagging if and only if `π >= b_H d` | `audit_truthful_iff`, `audit_truthful_strict` | The share is zero exactly when `m <= 0`; and when `m <= 0` every positive share is strictly worse than none, which is the uniqueness. As stated. |
| (ii), the threshold | `audit_welfare_le`, `audit_welfare_eq_iff`, `audit_full_value_iff` | The printed statement is in gains over the uniform cut (`V_C = V_A`); Lean states it in welfare levels, which differ from gains by the constant `max(0, n̄)`. `audit_welfare_le`: for every policy `0 <= θH <= θB <= 1` and every share `z >= 0`, welfare is at most `sB`. `audit_welfare_eq_iff`: with equality exactly at `θB = 1`, `θH = 0`, `z = 0`. `audit_full_value_iff`: some policy attains `sB` when the share is the best response of part (i) if and only if `b <= π`. Lean asks `χ > 0`, `nH < 0`, `sB > 0`, `c > 0`; the paper has in addition `χ < 1`, which is not needed. The last sentence of (ii), `V_C < V_A` when `π < b_H`, uses in addition that the best policy exists (it is displayed in part (iii)); that step is on paper. |
| (iii), the quadratic for `n̄ >= 0` | `audit_beyond_gap` | The identity `α (π/b + e)(1 - b e/c) - c (b e/c)^2/2 = α π/b + α (1 - π/c) e - e^2 b (2α + b)/(2c)`: the gain per harmful unit at the gap `d_0 + e` with routed share `b e/c`, and `b (2α + b)/(2c) = 1/(2g)`. That the optimum has `θ_B = 1`, the maximization over `e`, the case `n̄ < 0`, and the statement that the routed share is below one are on paper. |
| (iv), the upper bound | `audit_beyond_gap_le` | For `n̄ >= 0`: the same expression is at most `α π/b` plus the gain without audits at the gap `e`, for `α, π, e >= 0`. That the latter is at most `V_C(c_R, 0)`, the case `n̄ < 0`, monotonicity in `π`, the lower bound and the three limits are on paper. |
| `prop:repeated`(i), the effective stake | `stake_rearrange` | The identity `-(L p) - k + δ (p Vn + (1 - p) Vp) = δ Vp - ((L - δ (Vn - Vp)) p + k)` for all reals, with `p` the rejection probability and `k` the distortion cost at the chosen distance. As stated. |
| (i), the value of a restriction | `punish_value` | For a finite `T`: `∑ t < T, δ^t (-B) + δ^T Vn = -B a + (1 - (1 - δ) a) Vn` with `a = ∑ t < T, δ^t`. The permanent restriction (`T = ∞`, `a = 1/(1 - δ)`, `δ^T = 0`) is the same formula and is on paper. |
| (i), the formula for `V_n - V_p` | `continuation_gap` | From the two value equations, `(Vn - Vp)(1 + a δ (1 - P)) = a (B - l)`. The printed formula divides by the positive factor. |
| (ii), the threshold | `separation_threshold` | Under full separation the one-period loss is `L P`. From the two value equations, with `δ > 0`, `a > 0` and `P <= 1`: `L <= δ (Vn - Vp)` if and only if `L <= δ a (B - L)`. The left side is `L_eff <= 0`. |
| (ii), permanent and finite restriction | `grim_threshold`, `finite_threshold` | With `a = 1/(1 - δ)` the condition is `L <= δ B`; with `a = ∑ t < T, δ^t` it is `L (1 - δ) <= δ (1 - δ^T)(B - L)`. Both for `δ < 1`. |
| (ii), the two one-period comparisons in the proof | `separate_of_nonpos_stake`, `crowd_of_pos_stake` | If `L_eff <= 0`, `c >= 0` and the rejection probability at a distance `δ` is at most the one at `δ0`, the one-period loss at `δ0` is at most the loss at `δ`. If `L_eff > 0` and the rejection probability falls by at least `m h` between `δ0` and `δ0 - h`, with `c h < L_eff m`, the loss at `δ0 - h` is strictly smaller. That the Gaussian power has a positive derivative at `δ0`, so that such `m` and `h` exist, and that a behaviour is optimal exactly when it attains the maximum in the equation for the values, are on paper. |
| (iii), the supervisor's value | `supervisor_value_pos_iff` | From the supervisor's two value equations, with `0 < δ < 1`, `a > 0`, `P <= 1`: `0 < Wn` if and only if `δ (1 - P) K a < v`. The displayed formula for `W_n` is the intermediate step of the Lean proof and is not a separate statement. The limit `N -> ∞` is on paper. |
| (iv), the myopic bound | `myopic_stake_bound`, `stake_stays_high` | If both values lie in `[-M/(1 - δ), 0]` then `|δ (Vn - Vp)| <= δ M/(1 - δ)`; and if `|δΔ| <= bound`, `α < 1` and `k < (L - bound)(1 - α)`, then `k < (L - δΔ)(1 - α)`. That the values lie in that interval with `M = max(B, L)`, the uniform convergence and the convergence of minimizers are on paper. |

Hypotheses of the Lean statements are satisfiable. `audit_route_optimal`: `m = 1`, `c = 2`, `z = 0`.
`audit_truthful_iff`: `m = -1`, `c = 1`. `audit_truthful_strict`: `m = 0`, `c = 1`, `z = 1`. `audit_welfare_le` and
`audit_welfare_eq_iff`: `χ = 1/2`, `nH = -1`, `sB = 1/2`, `c = 1`, `θH = 0`, `θB = 1`, `z = 0`.
`audit_full_value_iff`: the same with `b = π = 1`. `audit_beyond_gap` and `audit_beyond_gap_le`: `α = b = c = 1`,
`π = e = 0`. `continuation_gap` and `separation_threshold`: `δ = 1/2`, `a = 1`, `B = 2`, `L = l = 1`, `P = 1`,
`Vn = -2`, `Vp = -3`. `grim_threshold`: `δ = 1/2`, `B = 2`, `L = 1`. `finite_threshold`: the same with `T = 1`.
`separate_of_nonpos_stake`: `Leff = 0`, `c = 0`, a constant `P`. `crowd_of_pos_stake`: `Leff = 1`, `c = 1`, `δ0 = 1`,
`m = 2`, `h = 1`, `P x = 2 x`. `supervisor_value_pos_iff`: `δ = 1/2`, `a = 1`, `v = 1`, `K = 0`, `P = 1`, `Wn = 2`,
`Wp = 1`. `myopic_stake_bound`: `δ = 0`, `M = 0`, `Vn = Vp = 0`. `stake_stays_high`: `L = 1`, `δΔ = bound = α = k = 0`.
`stake_rearrange` and `punish_value` have no hypotheses.

## Axioms

`PublicationRevision77Axioms.lean` prints the axioms of all nineteen theorems. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `native_decide`, `implemented_by`,
`unsafe` or `axiom`.
