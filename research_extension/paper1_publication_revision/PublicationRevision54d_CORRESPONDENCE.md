# PublicationRevision54d.lean: correspondence note

Subject: Theorem S9.5 (`n:recordvalue`, "More data does not substitute for records") parts (ii) and (iii)
(main text: Theorem 7.7 (iv)), composed with Theorem S9.4(ii) so that the crowding bound, Pinsker's inequality and
the integral form of part (i) are proved and not assumed. Namespace `Paper1Revision54`. Imports
`PublicationRevision54c` and `PublicationRevision52c`.

## Paper statements (quoted)

> **Theorem S9.5 (More data does not substitute for records), `n:recordvalue`.** Consider one supervisory cycle with two equally likely states: in state $1$ the untagged group of Theorem S9.4 is present at distance $\delta$ from its neighbor, and in state $0$ the record comes from the closest merged economy. A policy $\theta$ in a compact set $\Theta$ earns welfare $W(\theta, \omega)$, continuous in $\theta$. Let $W_\varnothing = \max_\theta \tfrac12\{W(\theta, 0) + W(\theta, 1)\}$ be the best welfare without information, and $V^* = \tfrac12\{\max_\theta W(\theta, 0) + \max_\theta W(\theta, 1)\} - W_\varnothing \ge 0$ the value of knowing the state, which an owner-linked record supplies.
> (i) *Value of a record.* Every policy chosen from a record whose laws in the two states are $P_0$ and $P_1$ gains at most $\mathrm{TV}(P_0, P_1)\, V^* \le V^* \sqrt{\mathrm{KL}(P_1 \| P_0)/2}$ over $W_\varnothing$.
> (ii) *The price record under crowding.* Suppose the supervisor targets through a test as in Theorem S9.4(ii), a rejection costs the group $L$, and stakes are high. Let $V_P(N)$ be the gain of any policy based on $N$ price observations when the group crowds optimally against the test. In the benchmark $n = 4$, for every $N$, $V_P(N) \le \frac{2\sqrt{2}\, k^2 \delta_0^2}{L^2 \beta^2 \sqrt{cN}}\, V^*$, and for general $n > 2$, $V_P(N) \le V^* \{c N B_N^{n/(n-2)}/2\}^{1/2}$ with $B_N = 4k^2\delta_0^2/(L^2\beta^2 cN)$, which is of order $N^{-1/(n-2)}$. If the test is instead two-sided, with $P_{\mathrm{d}}(J) - \alpha \ge \beta_2 \min\{J, \bar J\}$ and $L\beta_2 \bar J > k\delta_0^2$, then $(\delta^*)^{n-1} \le 2k\delta_0/(L\beta_2 cN)$ and $V_P(N) \le \frac{V^*}{\sqrt 2}\bigl(\frac{2k\delta_0}{L\beta_2}\bigr)^{n/(2(n-1))} (cN)^{-1/(2(n-1))}$, of order $N^{-1/6}$ at $n = 4$.
> (iii) *Record choice.* If $V^* > 0$ and an owner-linked record costs $F_A < V^*$, it is strictly better than targeting from prices once $N > \frac{8 k^4 \delta_0^4 (V^*)^2}{L^4 \beta^4 c\, (V^* - F_A)^2}$ $(n = 4)$, and at every record length the price record's gain stays strictly below $V^*$.

Proof of (ii) and (iii) in the paper:

> (ii) By Theorem S9.4(ii), $(\delta^*)^{n-2} \le B_N$ for every $N$, so $J^* = cN(\delta^*)^n \le cN B_N^{n/(n-2)}$; at $n = 4$ this is $16 k^4 \delta_0^4 / (L^4 \beta^4 cN)$. Part (i) with $\mathrm{KL}(P_1 \| P_0) = J^*$ gives the bound. For the two-sided test, ... These steps are machine-checked for every $n \ge 2$; Pinsker's inequality enters as in part (i). (iii) The owner-linked record yields $W_\varnothing + V^* - F_A$ and the price record at most $W_\varnothing + V_P(N)$; the threshold is the solution of $2\sqrt{2} k^2 \delta_0^2 V^* / (L^2 \beta^2 \sqrt{cN}) < V^* - F_A$. Gaussian laws at finite divergence have total variation below one, so $V_P(N) \le \mathrm{TV}\, V^* < V^*$.

Claims register (what was on paper before this file): "the integral form of (i), Pinsker's inequality, and the
crowding bound of Theorem S9.4(ii)"; for the two-sided case "Pinsker's inequality (the value bound takes
$\mathrm{TV} \le \sqrt{J^*/2}$ as given)".

## Lean statements (verbatim)

Definitions (`welfareNoInfo`, `valueOfState`, `tvDist` are those of revisions 52c/52a, namespace
`Paper1Revision52`; `IsOptimalDistance`, `beta1`, `Jbar1` of 54c; `Pd1`, `Pd2`, `beta2`, `Jbar2` of 54a):

```lean
noncomputable def policyGain (W0 W1 : Θ → ℝ) (P0 P1 : Measure X) (pol : X → Θ) : ℝ :=
  (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1

noncomputable def gaussGain (W0 W1 : Θ → ℝ) (J : ℝ) (pol : ℝ → Θ) : ℝ :=
  policyGain W0 W1 (gaussianReal 0 1) (gaussianReal (Real.sqrt (2 * J)) 1) pol
```

Deterministic steps:

```lean
theorem crowding_of_optimal {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N)

theorem divergence_le_rpow {c N δ B : ℝ} {n : ℕ} (hn : 3 ≤ n) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (h : δ ^ (n - 2) ≤ B) :
    c * N * δ ^ n ≤ c * N * B ^ ((n : ℝ) / ((n : ℝ) - 2))
```

Strictness and part (i) in budget form:

```lean
theorem tvDist_lt_one_of_ac (P0 P1 : Measure X) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (hac : P1 ≪ P0) : tvDist P0 P1 < 1

theorem policyGain_lt_valueOfState [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ)
    (hpol : Measurable pol) (hV : 0 < valueOfState W0 W1) (hac : P1 ≪ P0) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1

theorem ac_of_klDiv_le {P0 P1 : Measure X} {κ : ℝ} (hκ : klDiv P1 P0 ≤ ENNReal.ofReal κ) :
    P1 ≪ P0

theorem policyGain_le_of_kl [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ)
    (hpol : Measurable pol) {J κ : ℝ} (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) (hJκ : J ≤ κ) :
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 * Real.sqrt (κ / 2)
```

Part (ii) and (iii) for an abstract test "as in Theorem S9.4(ii)" and an arbitrary record
(section variables: `{X : Type*} [MeasurableSpace X] {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
[MeasurableSpace Θ] [OpensMeasurableSpace Θ]`):

```lean
theorem recordvalue_ii_general {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N) ∧
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N)) ^
        ((n : ℝ) / ((n : ℝ) - 2)) / 2)

theorem recordvalue_ii_n4 {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ}
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ 4)) (pol : X → Θ) (hpol : Measurable pol) :
    policyGain W0 W1 P0 P1 pol ≤
      2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * Real.sqrt (c * N)) *
        valueOfState W0 W1

theorem recordvalue_ii_twoSided {P : ℝ → ℝ} {α β2 Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ2 : 0 < β2) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → β2 * min J Jbar ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β2 * Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol) :
    δ ^ (n - 1) ≤ 2 * k * δ0 / (L * β2 * c * N) ∧
    policyGain W0 W1 P0 P1 pol ≤
      valueOfState W0 W1 / Real.sqrt 2 * (2 * k * δ0 / (L * β2)) ^ ((n : ℝ) / (2 * (n - 1)))
        * (c * N) ^ (-(1 : ℝ) / (2 * (n - 1)))

theorem recordvalue_iii {P : ℝ → ℝ} {α β Jbar k L δ0 c N FA : ℝ}
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ 4)) (pol : X → Θ) (hpol : Measurable pol)
    (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 ∧
    (8 * k ^ 4 * δ0 ^ 4 * valueOfState W0 W1 ^ 2 /
        (L ^ 4 * β ^ 4 * c * (valueOfState W0 W1 - FA) ^ 2) < N →
      policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 - FA)
```

The same from the model primitives, for the Gaussian tests and the Gaussian shift record
(section variables: `{Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
[OpensMeasurableSpace Θ]`):

```lean
theorem divergence_nonneg_of_optimal {P : ℝ → ℝ} {k L δ0 c N : ℝ} {n : ℕ} (hc : 0 ≤ c)
    (hN : 0 ≤ N) {δ : ℝ} (hopt : IsOptimalDistance P k L δ0 c N n δ) : 0 ≤ c * N * δ ^ n

theorem recordvalue_ii_gaussian_oneSided_n4 {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    gaussGain W0 W1 (c * N * δ ^ 4) pol ≤
      2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * Real.sqrt (c * N)) *
        valueOfState W0 W1

theorem recordvalue_ii_gaussian_oneSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) ∧
    gaussGain W0 W1 (c * N * δ ^ n) pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N)) ^
        ((n : ℝ) / ((n : ℝ) - 2)) / 2)

theorem recordvalue_ii_gaussian_twoSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 2 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta2 α * Jbar2 α) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd2 α) k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    δ ^ (n - 1) ≤ 2 * k * δ0 / (L * beta2 α * c * N) ∧
    gaussGain W0 W1 (c * N * δ ^ n) pol ≤
      valueOfState W0 W1 / Real.sqrt 2 *
        (2 * k * δ0 / (L * beta2 α)) ^ ((n : ℝ) / (2 * (n - 1)))
        * (c * N) ^ (-(1 : ℝ) / (2 * (n - 1)))

theorem recordvalue_ii_gaussian_twoSided_n4 {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta2 α * Jbar2 α) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd2 α) k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    gaussGain W0 W1 (c * N * δ ^ 4) pol ≤
      valueOfState W0 W1 / Real.sqrt 2 * (2 * k * δ0 / (L * beta2 α)) ^ ((2 : ℝ) / 3)
        * (c * N) ^ (-(1 : ℝ) / 6)

theorem recordvalue_iii_gaussian {α k L δ0 c N FA : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 ∧
    (8 * k ^ 4 * δ0 ^ 4 * valueOfState W0 W1 ^ 2 /
        (L ^ 4 * beta1 α ^ 4 * c * (valueOfState W0 W1 - FA) ^ 2) < N →
      gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 - FA)

theorem S9_5_ii_iii_gaussian {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α))
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) :
    (gaussianReal 0 1).real (Ioi (zq α)) = α ∧
    (∀ J, 0 ≤ J → (gaussianReal (Real.sqrt (2 * J)) 1).real (Ioi (zq α)) = Pd1 α J ∧
      klDiv (gaussianReal (Real.sqrt (2 * J)) 1) (gaussianReal 0 1) = ENNReal.ofReal J) ∧
    (∃ δ, IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ) ∧
    ∀ δ, IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ →
      δ ^ 2 ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) ∧
      ∀ pol : ℝ → Θ, Measurable pol →
        gaussGain W0 W1 (c * N * δ ^ 4) pol ≤
          2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * Real.sqrt (c * N)) *
            valueOfState W0 W1 ∧
        (0 < valueOfState W0 W1 →
          gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 ∧
          ∀ FA, FA < valueOfState W0 W1 →
            8 * k ^ 4 * δ0 ^ 4 * valueOfState W0 W1 ^ 2 /
              (L ^ 4 * beta1 α ^ 4 * c * (valueOfState W0 W1 - FA) ^ 2) < N →
            gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 - FA)
```

## Differences from the paper

1. **`V_P(N)`.** The paper's "gain of any policy based on N price observations" is `policyGain W0 W1 P0 P1 pol`
   for an arbitrary measurable policy rule `pol : X → Θ` on the record space; the theorems hold for every such rule
   (so also for the supremum). Randomized policy rules are not covered by `policyGain`
   (`Paper1Revision52.record_gain_le_tv` covers them in welfare-pair form but is not composed here).
2. **The price record.** In the abstract theorems the record is any measurable space with laws `P0`, `P1` such that
   `klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)`. This hypothesis is the paper's model primitive
   ("the Kullback–Leibler divergence from the economy at distance δ to the closest null economy satisfies
   `J = cNδⁿ`", and "Part (i) with `KL(P₁‖P₀) = J*`"), weakened to `≤`. It is not derived from the price process.
   In the Gaussian theorems the record is the Gaussian shift experiment `N(0,1)` versus `N(√(2J*),1)`, whose
   divergence is exactly `J*` (`gaussian_kl`), and no divergence hypothesis remains. That `N` price observations
   reduce to this experiment (the paper's "limiting Gaussian experiment") is not formalized.
3. **The test.** Abstract theorems: a power function `P : ℝ → ℝ` with `P 0 = α` and the envelope
   `β·min(√J, √J̄) ≤ P J - α` for `J ≥ 0`, with `kδ₀² < Lβ√J̄` (exactly the hypotheses of S9.4(ii); continuity,
   unbiasedness and Pinsker for the test are not needed for (ii)). Gaussian theorems: `P = Pd1 α` with
   `β = beta1 α = √2 φ(z_α)`, `J̄ = Jbar1 α = z_α²/2` (resp. `Pd2 α`, `beta2 α`, `Jbar2 α`), all proved in 54a. In
   the abstract theorems the test's power function and the record's laws are linked only through `J`.
4. **Crowding bound.** Derived from `IsOptimalDistance` (global optimality on `[0, δ₀]`); it is a conclusion
   (`recordvalue_ii_general`, first conjunct; `crowding_of_optimal`), not a hypothesis. The case `δ* = 0` is included
   (the bound is trivial there), so positivity of `δ*` is not needed.
5. **Exponent.** One-sided general case: natural `n ≥ 3` (paper: real `n > 2`); the exponent `n/(n-2)` is a real
   power (`Real.rpow`). Two-sided: natural `n ≥ 2`.
6. **`N`** is any positive real (paper: number of observations), "for every N".
7. **Orders of magnitude.** "which is of order `N^{-1/(n-2)}`" for the general bound and "of order `N^{-1/6}`" are
   not separate Lean statements; the `n = 4` forms display the rates (`1/√(cN)` and `(cN)^(-1/6)`).
8. **(iii).** `recordvalue_iii`: with `V* > 0` and `F_A < V*`, the gain is `< V*` at every `N`, and `< V* - F_A`
   once `N` exceeds the paper's threshold (one-sided test, `n = 4`). "The owner-linked record yields
   `W∅ + V* - F_A`" is the paper's definition of what such a record supplies and is not modelled as a record; the
   Lean conclusion `policyGain < V* - F_A` is the comparison `W∅ + V_P(N) < W∅ + V* - F_A`. Strictness below `V*`
   is proved from `P₁ ≪ P₀` (implied by finite divergence), which is more general than the paper's Gaussian
   argument.
9. **Part (i)** is in `PublicationRevision52c.lean` (`record_value_le_tv`, `record_value_le_kl`,
   `record_value_le_sqrt_kl`) and is used here, not restated.
10. **High stakes are satisfiable**: for fixed `α ∈ (0, 1/2)`, `beta1 α · √(Jbar1 α) = z_α φ(z_α) > 0`
    (`beta1_mul_sqrt_Jbar1`), so the condition holds for all large `L`; an optimal distance exists
    (`exists_optimal`, included in `S9_5_ii_iii_gaussian`); `Θ` can be any nonempty compact space with its Borel
    σ-algebra.

## What remains open

* The reduction of the `N`-observation price record of the model to an experiment with `KL = cNδⁿ` (and to the
  Gaussian shift experiment); this is a modelling assumption of the paper, kept as such.
* Real (non-integer) `n > 2` in the one-sided general bound; explicit `O(·)` order statements.
* Randomized policy rules in (ii)/(iii) (straightforward from `record_gain_le_tv`, not done).
* (iii) for general `n` and for the two-sided test (the paper states the threshold only for `n = 4`, one-sided).

## Compilation record (2 December 2026)

Commands run in `research_extension/paper1_publication_revision/` (`check.sh` compiles one file with
`-DwarningAsError=true` against the olean chain). 

```
/home/claude/leanbuild/check.sh PublicationRevision54d.lean                                                              # exit 0
/home/claude/leanbuild/check.sh PublicationRevision54d.lean -o /home/claude/leanbuild/olean/PublicationRevision54d.olean   # exit 0
/home/claude/leanbuild/check.sh PublicationRevision54dAxioms.lean   # exit 0
```

The Axioms file runs `#print axioms` on each of the 17 theorems of the file; every output line reads
`depends on axioms: [propext, Classical.choice, Quot.sound]` (17 lines). No `sorry`, `admit`, `axiom`,
`native_decide` or `set_option` occurs in the file.
