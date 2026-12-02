# PublicationRevision54c.lean: correspondence note

Subject: Theorem S9.4 (`n:paradox`) and Proposition S11.2 (`prop:endogenous_supervisor`) (main text: Theorem 7.7,
`n:crowding`, parts (i), (ii), (iii), (v)) stated for the paper's Gaussian tests with the testing inputs proved
(54a, 54b) instead of assumed. Namespace `Paper1Revision54`. The file composes earlier revisions:
`Paper1Revision6` (`compare_zero`, `compare_double`, `paradox_upper`, `paradox_lower`), `Paper1Revision15`,
`Paper1Revision19`, `CurrentMM.p1_twosided_crowding`, and the best-response and equilibrium analysis of revisions
42–42b and 49–49b (`IsBestResponse`, `IsTraderBR`, `supPay`, `traderLoss`, `Mixture`, `IsMixedNash`, `jumpCost`,
`dstar1`, `Jstar1`, `Jstar2`, `c2`, `info`, `snr`; see `PublicationRevision42_CORRESPONDENCE.md` and
`PublicationRevision49_CORRESPONDENCE.md` for those definitions).

## Paper statements (quoted)

> **Theorem S9.4 (The surveillance paradox), `n:paradox`.** Consider an untagged group that chooses the distance $\delta \in [0, \delta_0]$ between its memory rate and its neighbor's at strategy-distortion cost $k(\delta_0 - \delta)^2$, holding all other groups fixed ($\delta_0, k > 0$). From $N$ observations, the supervisor tests at level $\alpha \in (0, 1/2)$ the composite null that the two groups merge into a single group of unknown memory and weight; rejection triggers an inquiry costing the group $L > 0$. Suppose the Kullback--Leibler divergence from the economy at distance $\delta$ to the closest null economy satisfies $J = c N \delta^n$ on $[0, \delta_0]$ with $c > 0$ and $n > 2$, and the test's power depends on the alternative only through $J$, through a continuous function $P_{\mathrm{d}}(J) \ge \alpha$ with $P_{\mathrm{d}}(0) = \alpha$. Every level-$\alpha$ test satisfies the Pinsker envelope $P_{\mathrm{d}}(J) - \alpha \le \sqrt{J/2}$, which part (i) uses. Let $\delta^*$ minimize $k(\delta_0 - \delta)^2 + L P_{\mathrm{d}}(c N \delta^n)$ and set $J^* = c N (\delta^*)^n$.
> (i) *Hiding is never complete.* Against every such test, $\delta^* > 0$, and $(\delta^*)^{n-2} \ge 2 k^2 \delta_0^2 / (2^n L^2 c N)$ whenever $\delta^* \le \delta_0 / 3$.
> (ii) *A good test forces crowding.* If the test's power satisfies $P_{\mathrm{d}}(J) - \alpha \ge \beta \min\{\sqrt{J}, \sqrt{\bar{J}}\}$ and the stakes are high ($L \beta \sqrt{\bar{J}} > k \delta_0^2$), then for every $N$, $(\delta^*)^{n-2} \le 4 k^2 \delta_0^2/(L^2 \beta^2 c N)$.
> (iii) *More data, less information.* Against such a test, for all large $N$, $\delta^* \asymp N^{-1/(n-2)}$ and the supervisor's information obeys $J^* \asymp N^{-2/(n-2)} \to 0$ ($N^{-1}$ in the benchmark $n=4$): detection probability tends to $\alpha$, and distortion cost $k(\delta_0 - \delta^*)^2$ tends to $k \delta_0^2$.
> (iv) *Tag-based inquiry.* Under a verified class tag whose inquiry probability is independent of $\delta$, the unique optimum is $\delta^* = \delta_0$, and the group's rule is estimable from tagged flow (Theorem `thm:discvalue`).

Main text, Theorem 7.7 (`n:crowding`) (i), (ii), (iii), (v):

> (i) *Hiding is never complete.* The group's optimal distance $\delta^*$ is positive.
> (ii) *A good test forces crowding.* If power exceeds $\alpha$ by at least $\beta \min\{\sqrt{J}, \sqrt{\bar J}\}$ and the stakes are high ($L\beta\sqrt{\bar J} > k\delta_0^2$), then $(\delta^*)^{n-2} \le 4k^2\delta_0^2/(L^2\beta^2 cN)$ for every $N$. For large $N$ the supervisor's information $J^* = cN(\delta^*)^n$ falls like $N^{-2/(n-2)}$ ($N^{-1}$ in the benchmark) and detection falls to $\alpha$. A two-sided test, whose power rises linearly in $J$, slows crowding to $\delta^* \asymp N^{-1/(n-1)}$.
> (iii) *An optimizing supervisor.* If the supervisor chooses its monitoring level at a positive cost and commits to it first, then under high stakes its net payoff from monitoring is negative for large $N$ and it does not monitor. Under high stakes, if it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$, and every equilibrium (in finitely supported mixed strategies) randomizes monitoring. If in addition the smallest positive monitoring level is the cheapest, as with binary monitoring, an equilibrium exists for large $N$. In this equilibrium the supervisor monitors with probability strictly between $0$ and $1$, and the group mixes between crowding and separating. Without some such condition on the cost, an equilibrium need not exist.
> (v) *Tags.* Under a verified class tag whose inquiry probability does not depend on $\delta$, the group does not crowd: $\delta^* = \delta_0$.

Proposition S11.2 (`prop:endogenous_supervisor`):

> In the Gaussian experiment of Theorem S9.4 ($J = c N \delta^n$, $n > 2$), suppose the supervisor chooses monitoring size $\alpha \in \{0\} \cup [\alpha_{\min}, \bar{\alpha}]$ ($0 < \alpha_{\min} \le \bar\alpha < 1/2$) at cost $C(\alpha) \ge c_{\min} > 0$ on $[\alpha_{\min}, \bar{\alpha}]$ ($C(0) = 0$) to maximize $V_{\mathrm{det}}(P_{\mathrm{d}}(\alpha, J) - \alpha) - C(\alpha)$, while the untagged group chooses $\delta \in [0, \delta_0]$ to minimize $L P_{\mathrm{d}}(\alpha, J) + k(\delta_0 - \delta)^2$.
> (i) *High-stakes crowding and low-stakes separation.* Fix $\alpha \ge \alpha_{\min}$. Under high stakes $L(1 - \alpha) > k \delta_0^2$, the global minimizer is unique for large $N$ (uniformly over $\alpha\in[\alpha_{\min},\bar\alpha]$ when $L(1-\bar\alpha)>k\delta_0^2$) and obeys $\delta_N^* = (4 k \delta_0/(n \beta L))^{2/(n-2)} (c N)^{-1/(n-2)} (1 + o(1))$, $J_N^* = c N (\delta_N^*)^n \asymp N^{-2/(n-2)} \to 0$, where $\beta = \sqrt{2}\phi(z_\alpha)$ for a one-sided test along a known normal direction, so $P_{\mathrm{d}}(\alpha, J_N^*) \to \alpha$ and distortion cost $k(\delta_0 - \delta_N^*)^2 \to k\delta_0^2$. Conversely, if $L(1 - \alpha) < k \delta_0^2$, full separation prevails ($\delta_N^* \to \delta_0$, $P_{\mathrm{d}} \to 1$). Without a known normal direction, the two-sided normal test ($P_{\mathrm{d}}(J) - \alpha = c_2 J + O(J^2)$, $c_2 > 0$) slows crowding to $\delta_N^* \asymp N^{-1/(n-1)}$ and $J_N^* \asymp N^{-1/(n-1)}$ ($N^{-1/3}$ at $n=4$).
> (ii) *Stackelberg collapse and simultaneous mixed-strategy auditing.* Under high stakes, if the supervisor commits to a pure $\alpha$ before $\delta$ is chosen, $P_{\mathrm{d}}(\alpha, J_N^*) - \alpha \to 0$ uniformly on $[\alpha_{\min}, \bar{\alpha}]$ drives committed net supervisory payoff strictly below zero for large $N$, forcing $\alpha_N^* = 0$. In a simultaneous-move game with $V_{\mathrm{det}}(1 - \alpha_{\min}) > C(\alpha_{\min})$ ($V_{\mathrm{det}} > c_{\min}$), no pure-strategy Nash equilibrium exists for large $N$, and in every mixed equilibrium (finitely supported; the group may also randomize) the supervisor's monitoring level is not degenerate. If moreover $C(\alpha_{\min})\le C(\alpha)$ on $[\alpha_{\min},\bar\alpha]$ (in particular with binary monitoring, $\alpha_{\min}=\bar\alpha$), then for large $N$ an equilibrium exists. In it the supervisor plays $\alpha_{\min}$ with probability $p^*\in(0,1)$ and $0$ otherwise, and the group mixes between a crowded distance and a strictly larger separated one, between which it is indifferent. Without such a condition existence can fail. Take $\alpha_{\min}<\bar\alpha$ and a cost that jumps up at $\alpha_{\min}$: $C(\alpha_{\min})=c_0+\gamma$ and $C(\alpha)=c_0+K(\alpha-\alpha_{\min})$ for $\alpha\in(\alpha_{\min},\bar\alpha]$, with $c_0,\gamma>0$, $c_0+\gamma<V_{\mathrm{det}}(1-\alpha_{\min})$ and $K=V_{\mathrm{det}}/\phi(z_{\alpha_{\min}/2})$ for the two-sided test. All the hypotheses above hold, yet for large $N$ there is no equilibrium in finitely supported mixed strategies. Verified class tags decouple $P_{\mathrm{d}}$ from $\delta$ and restore $\delta^* = \delta_0$.

## Lean statements (verbatim)

The group's problem against a fixed test with power function `P` of `J` (integer exponent `n`):

```lean
noncomputable def groupCost (P : ℝ → ℝ) (k L δ0 c N : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  k * (δ0 - δ) ^ 2 + L * P (c * N * δ ^ n)

def IsOptimalDistance (P : ℝ → ℝ) (k L δ0 c N : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Icc 0 δ0 ∧ ∀ δ' ∈ Icc 0 δ0, groupCost P k L δ0 c N n δ ≤ groupCost P k L δ0 c N n δ'

theorem exists_optimal {P : ℝ → ℝ} (hP : Continuous P) (k L δ0 c N : ℝ) (n : ℕ)
    (hδ0 : 0 ≤ δ0) : ∃ δ, IsOptimalDistance P k L δ0 c N n δ

noncomputable def beta1 (α : ℝ) : ℝ := Real.sqrt 2 * stdPDF (zq α)

noncomputable def Jbar1 (α : ℝ) : ℝ := zq α ^ 2 / 2
```

Theorem S9.4 for the one-sided and the two-sided Gaussian test (`Pd1`, `Pd2`, `beta2`, `Jbar2` from 54a):

```lean
theorem paradox_oneSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N) :
    (∃ δ, IsOptimalDistance (Pd1 α) k L δ0 c N n δ) ∧
    ∀ δ, IsOptimalDistance (Pd1 α) k L δ0 c N n δ →
      0 < δ ∧
      (3 * δ ≤ δ0 → 2 * k ^ 2 * δ0 ^ 2 / (2 ^ n * L ^ 2 * c * N) ≤ δ ^ (n - 2)) ∧
      (k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α) →
        c * N * δ ^ n < Jbar1 α ∧
        δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N))

theorem paradox_twoSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N) :
    (∃ δ, IsOptimalDistance (Pd2 α) k L δ0 c N n δ) ∧
    ∀ δ, IsOptimalDistance (Pd2 α) k L δ0 c N n δ →
      0 < δ ∧
      (3 * δ ≤ δ0 → 2 * k ^ 2 * δ0 ^ 2 / (2 ^ n * L ^ 2 * c * N) ≤ δ ^ (n - 2)) ∧
      (k * δ0 ^ 2 < L * beta2 α * Jbar2 α →
        δ ^ (n - 1) ≤ 2 * k * δ0 / (L * beta2 α * c * N))

theorem paradox_oneSided_divergence {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N n δ) :
    c * N * δ ^ n ≤ (2 * k * δ0 / (L * beta1 α)) ^ 2 * δ0 ^ 2 ∧
    α ≤ Pd1 α (c * N * δ ^ n) ∧ Pd1 α (c * N * δ ^ n) - α ≤ Real.sqrt (c * N * δ ^ n / 2)

theorem paradox_oneSided_n4 {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ) :
    δ ^ 2 ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) ∧
    c * N * δ ^ 4 ≤ 16 * k ^ 4 * δ0 ^ 4 / (L ^ 4 * beta1 α ^ 4 * c * N) ∧
    Pd1 α (c * N * δ ^ 4) - α ≤
      2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * Real.sqrt (c * N))

theorem paradox_oneSided_asymptotics {α k L δ0 c : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) (δ : ℕ → ℝ)
    (hδ : ∀ N : ℕ, IsOptimalDistance (Pd1 α) k L δ0 c N n (δ N)) :
    Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => c * N * δ N ^ n) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => Pd1 α (c * N * δ N ^ n)) atTop (𝓝 α) ∧
    Tendsto (fun N : ℕ => k * (δ0 - δ N) ^ 2) atTop (𝓝 (k * δ0 ^ 2)) ∧
    (∀ᶠ N : ℕ in atTop, 2 * k ^ 2 * δ0 ^ 2 / (2 ^ n * L ^ 2 * c) / N ≤ δ N ^ (n - 2) ∧
        δ N ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c) / N)

theorem tag_decoupling {π k L δ0 c N : ℝ} {n : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hδ0 : 0 ≤ δ0)
    (δ : ℝ) : IsOptimalDistance (fun _ => π) k L δ0 c N n δ ↔ δ = δ0
```

The abstract steps behind them (any power function; the inputs are hypotheses here and are discharged above):

```lean
theorem optimal_pos {P : ℝ → ℝ} {α k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hc : 0 ≤ c) (hN : 0 ≤ N) (hP0 : P 0 = α)
    (hpin : ∀ J, 0 ≤ J → P J - α ≤ Real.sqrt (J / 2)) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) : 0 < δ

theorem optimal_lower {P : ℝ → ℝ} {α k L δ0 c N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hc : 0 ≤ c) (hN : 0 ≤ N) (hge : ∀ J, α ≤ P J)
    (hpin : ∀ J, 0 ≤ J → P J - α ≤ Real.sqrt (J / 2)) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) (hδ : 0 < δ) (h3 : 3 * δ ≤ δ0) :
    2 * k ^ 2 * δ0 ^ 2 ≤ δ ^ (n - 2) * (L ^ 2 * c * N * 2 ^ n)

theorem optimal_upper {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hN : 0 ≤ N) (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) (hδ : 0 < δ) :
    c * N * δ ^ n < Jbar ∧ δ ^ (n - 2) * (L ^ 2 * β ^ 2 * c * N) ≤ 4 * k ^ 2 * δ0 ^ 2
```

Proposition S11.2 with the detection probability defined as the rejection probability of the actual tests:

```lean
noncomputable def P1meas (α s : ℝ) : ℝ := (gaussianReal s 1).real (Ioi (zq α))

noncomputable def P2meas (α s : ℝ) : ℝ :=
  (gaussianReal s 1).real (Ioi (zq (α / 2))) + (gaussianReal s 1).real (Iio (-zq (α / 2)))

theorem P1meas_eq : P1meas = P1

theorem P2meas_eq : P2meas = P2

theorem P2meas_reject {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (s : ℝ) :
    P2meas α s = (gaussianReal s 1).real {x : ℝ | zq (α / 2) < |x|}

theorem P1meas_mostPowerful {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {s : ℝ} (hs : 0 ≤ s) :
    IsGreatest (levelPowers α s) (P1meas α s)

theorem S11_2_i_oneSided (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → IsGreatest (levelPowers α s) (P1meas α s)) ∧
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1meas α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε

theorem S11_2_i_theMinimizer (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃ d, IsBestResponse (P1meas α) k L d₀ c n N d ∧
      (∀ d', IsBestResponse (P1meas α) k L d₀ c n N d' → d' = d) ∧
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1meas α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε

theorem S11_2_i_twoSided (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2)
    (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    (∀ α ∈ Icc αmin αbar, ∀ s,
      P2meas α s = (gaussianReal s 1).real {x : ℝ | zq (α / 2) < |x|}) ∧
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧
      |d / (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) - 1| < ε ∧
      |info c n N d / Jstar2 k L d₀ c n N α - 1| < ε ∧
      |P2meas α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε

theorem S11_2_i_lowStakes {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d →
      1 - η < P1meas α (snr c n N d))

theorem S11_2_ii_commitment (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    (hV : 0 ≤ V) (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ sel : ℝ → ℝ,
      (∀ α ∈ insert 0 (Icc αmin αbar), IsTraderBR P1meas k L d₀ c n N α (sel α)) →
      ∀ α ∈ insert 0 (Icc αmin αbar),
        (IsMaxOn (fun a => supPay P1meas V C c n N a (sel a)) (insert 0 (Icc αmin αbar)) α ↔
          α = 0)

theorem S11_2_ii_simultaneous_oneSided (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop,
      (¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
        (∀ α' ∈ insert 0 (Icc αmin αbar),
          supPay P1meas V C c n N α' d ≤ supPay P1meas V C c n N α d) ∧
        (∀ d' ∈ Icc 0 d₀, traderLoss P1meas k L d₀ c n N α d ≤
          traderLoss P1meas k L d₀ c n N α d')) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P1meas k L d₀ c n V C N μ ν →
        ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α) ∧
      (∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))) (ν : Mixture (Fin 2) (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P1meas k L d₀ c n V C N μ ν ∧
        μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
        0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1)

theorem S11_2_ii_simultaneous_twoSided (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop,
      (¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
        (∀ α' ∈ insert 0 (Icc αmin αbar),
          supPay P2meas V C c n N α' d ≤ supPay P2meas V C c n N α d) ∧
        (∀ d' ∈ Icc 0 d₀, traderLoss P2meas k L d₀ c n N α d ≤
          traderLoss P2meas k L d₀ c n N α d')) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V C N μ ν →
        ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α) ∧
      (∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))) (ν : Mixture (Fin 2) (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V C N μ ν ∧
        μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
        0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1)

theorem S11_2_ii_jump_counterexample {c₀ γ : ℝ} (hαmin : 0 < αmin) (hαα : αmin < αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hV : 0 < V)
    (hγ : 0 < γ) (hworth : c₀ + γ < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V
        (jumpCost αmin c₀ γ (V * (1 / stdPDF (zq (αmin / 2))))) N μ ν
```

First-order envelopes and the two supervisor payoffs:

```lean
theorem foc_envelope_oneSided {αmin αbar k L d₀ c : ℝ} {m : ℕ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hm : 3 ≤ m) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
      IsBestResponse (P1meas α) k L d₀ c (m : ℝ) N d →
      (m : ℝ) * L * beta1 α * Real.sqrt (c * N * d ^ m) ≤ 4 * k * d₀ * d ∧
      d ^ (m - 2) ≤ (4 * k * d₀ / ((m : ℝ) * L * beta1 α)) ^ 2 / (c * N)

theorem foc_envelope_twoSided {αmin αbar k L d₀ c : ℝ} {m : ℕ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hm : 3 ≤ m) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
      IsBestResponse (P2meas α) k L d₀ c (m : ℝ) N d →
      (m : ℝ) * L * beta2 α * c * N * d ^ (m - 1) ≤ 2 * k * d₀ ∧
      d ^ (m - 1) ≤ (2 * k * d₀ / ((m : ℝ) * L * beta2 α)) / (c * N)

theorem supervisor_payoffs_oneSided {α k L δ0 c Vdet cmin Cα : ℝ} {n : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) (hcmin : 0 < cmin)
    (hC : cmin ≤ Cα) (hworth : Cα < Vdet * (1 - α)) (δ : ℕ → ℝ)
    (hδ : ∀ N : ℕ, IsOptimalDistance (Pd1 α) k L δ0 c N n (δ N)) :
    ∀ᶠ N : ℕ in atTop,
      0 < Vdet * (Pd1 α (c * N * δ0 ^ n) - α) - Cα ∧
      Vdet * (Pd1 α (c * N * δ N ^ n) - α) - Cα < 0
```

## Differences from the paper

Theorem S9.4:

1. **Which tests.** The paper's S9.4 is about any test whose power is a continuous function `P_d(J) ≥ α`,
   `P_d(0) = α`, with the Pinsker envelope, and in (ii) the power envelope. `optimal_pos`, `optimal_lower`,
   `optimal_upper` are that abstract statement (with those properties as hypotheses on `P`). `paradox_oneSided`
   and `paradox_twoSided` are the statement for the two Gaussian tests of the paper, where every such property is
   proved (54a); they contain no testing hypothesis. A general theorem "for every level-α test of the model's
   price-record experiment" is not stated, because the model's experiment enters only through `J = cNδⁿ`.
2. **Exponent.** The paper has real `n > 2`; `paradox_*` take a natural number `n ≥ 3` (so `n = 4` and `n = 8` are
   covered, non-integer `n` is not). The S11.2 theorems take real `n > 2`.
3. **(i).** `0 < δ` for every optimal `δ`; the lower bound is stated under `3δ ≤ δ₀` as in the paper. Existence of
   an optimal `δ` is proved (`exists_optimal`); uniqueness is not claimed (nor by the paper in S9.4).
4. **(ii).** One-sided: `β = beta1 α = √2 φ(z_α)`, `J̄ = Jbar1 α = z_α²/2`, stakes `kδ₀² < Lβ√J̄` (equal to
   `L z_α φ(z_α)`, `beta1_mul_sqrt_Jbar1`), conclusion `cNδⁿ < J̄` and the paper's bound, for every real `N > 0`.
   Two-sided: under `kδ₀² < Lβ₂J̄₂` the bound `δ^(n-1) ≤ 2kδ₀/(Lβ₂cN)` (this is the bound of S9.5(ii); the paper's
   S9.4 only mentions the two-sided rate in a remark).
5. **(iii).** `paradox_oneSided_asymptotics` is for a sequence `δ N` of optimal distances at integer record
   lengths: `δ_N → 0`, `J*_N → 0`, detection `→ α`, distortion cost `→ kδ₀²`, and eventually
   `2k²δ₀²/(2ⁿL²c)/N ≤ δ_N^(n-2) ≤ 4k²δ₀²/(L²β²c)/N`, which is `δ* ≍ N^{-1/(n-2)}`. The two-sided order statement
   `J* ≍ N^{-2/(n-2)}` follows from this sandwich but is not written as a separate two-sided inequality on `J*`
   (the upper bound is `paradox_oneSided_divergence`/`paradox_oneSided_n4`). The S11.2(i) theorems give the sharp
   constants.
6. **(iv).** `tag_decoupling`: with a constant inquiry probability the unique optimum is `δ₀`. The clause "the
   group's rule is estimable from tagged flow (Theorem `thm:discvalue`)" is a cross-reference to another theorem
   and is not part of this file.

Proposition S11.2:

7. **Detection probability.** `P1meas α s = N(s,1)(z_α, ∞)` and `P2meas α s = N(s,1)(|x| > z_{α/2})` are rejection
   probabilities of the actual tests, at signal-to-noise `s = √(2J)`; `P1meas_mostPowerful` records that the
   one-sided test is the most powerful level-α test (54b). Earlier revisions used the closed forms `P1`, `P2`.
8. **(i) one-sided.** "For large N" is `∀ᶠ N : ℕ in atTop`, uniformly over `α ∈ [αmin, αbar]`, under
   `kd₀² < L(1 - αbar)`. The `(1 + o(1))` statement is `|d / dstar1 - 1| < ε` for every `ε > 0`, with
   `dstar1 = (4kδ₀/(nβL))^{2/(n-2)} (cN)^{-1/(n-2)}` (revision 42), similarly for `J*`, detection and distortion.
   Uniqueness of the global minimizer is `S11_2_i_theMinimizer`.
9. **(i) two-sided.** The Lean scale is `(2kd₀/(nLc₂cN))^{1/(n-1)}` with the same `(1 + o(1))` form, which is
   sharper than the paper's `≍`. **Low stakes**: `S11_2_i_lowStakes` is for a fixed `α` and the one-sided test.
10. **(ii) commitment.** `S11_2_ii_commitment`: for large `N`, for every selection `sel` of trader best responses,
    the committed supervisor's payoff over `{0} ∪ [αmin, αbar]` is maximized exactly at `α = 0`. One-sided test.
11. **(ii) simultaneous game.** No pure equilibrium; in every equilibrium in finitely supported mixed strategies
    (both players may mix; index types `ι, κ : Type` with `Fintype`) the supervisor's mixture is not degenerate;
    and, when `C(αmin) ≤ C(α)` on the interval, an equilibrium exists with the supervisor on `{0, αmin}` with
    probability strictly between 0 and 1 and the group on two distances `ν.pt 0 < ν.pt 1`. Proved for both tests.
    The words "between which it is indifferent" and "crowded/separated" are not restated in the conclusion
    (indifference is implied by the Nash conditions with both weights positive).
12. **(ii) counterexample.** `S11_2_ii_jump_counterexample`: for the two-sided test and the jump cost with
    `K = V/φ(z_{αmin/2})`, no finitely supported mixed equilibrium exists for large `N`. Requires `αmin < αbar`.
13. **Tags** in S11.2: `tag_decoupling` above.

## What remains open

* Equilibria in mixed strategies with infinite support (general probability measures on `[αmin, αbar]` and on
  `[0, δ₀]`) are not covered: non-degeneracy and the non-existence counterexample are proved for finitely
  supported mixtures only, as the paper states. This stays on paper (the paper itself restricts to finite support).
* S9.4 for non-integer `n`; S9.4 for an arbitrary level-α test of the model's own (non-Gaussian) experiment; the
  reduction of that experiment to the Gaussian shift ("limiting") experiment.
* Low-stakes separation for the two-sided test and uniformly in `α`.
* The microfoundation of the payoffs (Lemma `lem:payoffs`) is outside this file.

## Compilation record (2 December 2026)

Commands run in `research_extension/paper1_publication_revision/` (`check.sh` compiles one file with
`-DwarningAsError=true` against the olean chain). `PublicationRevision54c.lean` itself was compiled by the agent that wrote it (its olean,
`/home/claude/leanbuild/olean/PublicationRevision54c.olean`, was present and is what the Axioms file imports); it was not
recompiled in this session. 

```
/home/claude/leanbuild/check.sh PublicationRevision54cAxioms.lean   # exit 0
```

The Axioms file runs `#print axioms` on each of the 29 theorems of the file; every output line reads
`depends on axioms: [propext, Classical.choice, Quot.sound]` (29 lines). No `sorry`, `admit`, `axiom`,
`native_decide` or `set_option` occurs in the file.
