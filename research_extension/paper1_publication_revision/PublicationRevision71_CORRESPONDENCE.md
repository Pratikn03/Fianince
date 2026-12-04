# PublicationRevision71.lean: correspondence note

Subject: Online Supplement, Lemma S7.2 (`lem:nongauss`), the transfer of the passive lower bounds to non-Gaussian
news for every moment-matched pair. Namespace `Paper1Revision71`. The file imports `PublicationRevision63` and
`PublicationRevision47b`.

## Paper statement (quoted)

Online Supplement, Lemma S7.2 (`Paper1_JEDC_online_supplement.tex`):

> Then $\KL(P_1^T\|P_0^T)\le 2\sigma^2C_f\,\KL(Q_1^T\|Q_0^T)$, so every passive lower bound proved here for
> Gaussian news from such records holds for $f$ with the constant multiplied by $2\sigma^2C_f$.

Revision 63 proves the passive bound under news $f$ for two closed loops in terms of the $\ell^1$ distance of
their kernels, and for the $K$-group hard pair. The registers listed "the same transfer for the other passive
bounds, each from its kernel gap" as proved on paper only.

## Lean statements (verbatim)

```lean
def popTaps {ι : Type*} [Fintype ι] (w s : ι → ℝ) (c d : ℝ) : ℕ → ℝ :=
  fun m => ∑ i, w i * (c + d * s i) ^ m

theorem popTaps_l1 {ι : Type*} [Fintype ι] (w s : ι → ℝ) (c d : ℝ) (hd : 0 ≤ d) (hcd : |c| + d < 1)
    (hs : ∀ i, |s i| ≤ 1) (N : ℕ) :
    ∑ m ∈ range N, |popTaps w s c d m| ≤ (∑ i, |w i|) / (1 - (|c| + d))

theorem nongauss_passive_moment_matched (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    {ι κι : Type*} [Fintype ι] [Fintype κι] (w s : ι → ℝ) (w' s' : κι → ℝ) (c d B : ℝ) (J : ℕ)
    (hd : 0 ≤ d) (hcd : |c| + d < 1) (hs : ∀ i, |s i| ≤ 1)
    (hB : ∀ k, |∑ i, w i * s i ^ k - ∑ i, w' i * s' i ^ k| ≤ B)
    (hmom : ∀ j, j < J → ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j)
    (a κc ρ : ℝ) (hρ : |a| + |κc| * ((∑ i, |w i|) / (1 - (|c| + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps w s c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps w' s' c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤
      Cf * T * (σ2 * (κc * (B * d ^ J / (1 - (|c| + d)) ^ (J + 1))) ^ 2 / (1 - ρ) ^ 2)

theorem nongauss_passive_moment_matched_length (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0)
    (hσ : σ2 ≠ 0) (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0)
    (h2 : ∫ e, e ^ 2 ∂ν = σ2) (Cf : ℝ) (hCf : 0 < Cf)
    (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    {ι κι : Type*} [Fintype ι] [Fintype κι] (w s : ι → ℝ) (w' s' : κι → ℝ) (c d B : ℝ) (J : ℕ)
    (hd : 0 < d) (hcd : |c| + d < 1) (hs : ∀ i, |s i| ≤ 1) (hB0 : 0 < B)
    (hB : ∀ k, |∑ i, w i * s i ^ k - ∑ i, w' i * s' i ^ k| ≤ B)
    (hmom : ∀ j, j < J → ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j)
    (a κc ρ : ℝ) (hκ : κc ≠ 0) (hρ : |a| + |κc| * ((∑ i, |w i|) / (1 - (|c| + d))) ≤ ρ) (hρ1 : ρ < 1)
    (T : ℕ) (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps w s c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps w' s' c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * (1 - (|c| + d)) ^ (2 * J + 2) / (Cf * σ2 * κc ^ 2 * B ^ 2) /
      d ^ (2 * J) ≤ T

theorem tau_pair_moments (q τ : ℝ) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2) :
    (∀ k, |∑ i : Fin 2, ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] i * ![1 / 2 - τ / q, -(1 / 2 + τ / q)] i ^ k -
        ∑ i : Fin 2, ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)] i * ![1 / 2 + τ / q, -(1 / 2 - τ / q)] i ^ k| ≤
        τ) ∧
    (∀ j, j < 3 →
      ∑ i : Fin 2, ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)] i * ![1 / 2 - τ / q, -(1 / 2 + τ / q)] i ^ j =
        ∑ i : Fin 2, ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)] i * ![1 / 2 + τ / q, -(1 / 2 - τ / q)] i ^ j)

theorem nongauss_passive_tau_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (a κc c d q τ ρ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ)
    (hτq : τ < q / 2) (hρ : |a| + |κc| * (q / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)]
      ![1 / 2 - τ / q, -(1 / 2 + τ / q)] c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)]
      ![1 / 2 + τ / q, -(1 / 2 - τ / q)] c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * (σ2 * (κc * (τ * d ^ 3 / (1 - (c + d)) ^ 4)) ^ 2 / (1 - ρ) ^ 2)

theorem nongauss_passive_tau_pair_length (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 < Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (a κc c d q τ ρ : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 < τ)
    (hτq : τ < q / 2) (hκ : κc ≠ 0) (hρ : |a| + |κc| * (q / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 + τ / q), q * (1 / 2 - τ / q)]
      ![1 / 2 - τ / q, -(1 / 2 + τ / q)] c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (popTaps ![q * (1 / 2 - τ / q), q * (1 / 2 + τ / q)]
      ![1 / 2 + τ / q, -(1 / 2 - τ / q)] c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * (1 - (c + d)) ^ 8 / (Cf * σ2 * κc ^ 2) / τ ^ 2 / d ^ 6 ≤ T
```

## Correspondence

| Paper | Lean |
|---|---|
| news law $f$, mean zero, variance $\sigma^2$ | `ν`, with `h1`, `h2`, `hint` |
| $\KL(f(\cdot-u)\|f)\le C_fu^2$ | `hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2)` |
| a finite population with memories $r_c+\Delta\eta\,s_i$ and merged weights $w_i$ | `popTaps w s c d`, with `c = r_c`, `d = Δη` |
| two populations whose merged measures share their rescaled moments below order $J$ | `hmom`, with the bound `hB` on every moment gap |
| the passive record $x_1,\dots,x_T$ from a common, observed initial state | `linLaw ν (closedLoopB a κc (popTaps …)) 0 T` |
| a test with error probabilities $\alpha,\beta$ | the measurable set `A`, with `hα`, `hβ` |
| stability index below one | `hρ`, `hρ1` |
| the pair of Theorem S7.1(ii) with weight separation $\tau$ | the two `![…]` populations of `nongauss_passive_tau_pair` |

## What is established

For any two finite populations (with any numbers of groups) whose rescaled moments agree below order `J`, in
closed loops with the same `(a, κ)` and news `f`: every test from the passive record of length `T` with errors
`α, β` satisfies `2 (1 - α - β)² ≤ C_f T σ² κ² E² / (1 - ρ)²`, `E = B d^J / (1 - (|c| + d))^(J+1)`, so
`T ≥ c₀ d^(-2J)` with an explicit `c₀`. The `K`-group pair is `J = 2K - 1`; the pair behind the incidence bound of
Theorem S7.1(ii) is `J = 3`, `B = τ`, which gives `T ≥ c₀ τ⁻² (Δη)⁻⁶` with `c₀` free of `τ` and `Δη`.

## Proof

`kernel_gap_l1_of_moment_bound` (Revision 47b) bounds the `ℓ¹` distance of the two kernels by
`B d^J / (1 - (|c| + d))^(J+1)`; `popTaps_l1` bounds the kernel's `ℓ¹` norm; `nongauss_passive_closed_loop`
(Revision 63) is then applied. `tau_pair_moments` supplies the moment conditions for the incidence pair from
`tau_pair_moment_gap_le` (Revision 47b).

## Hypotheses and scope

`|s_i| ≤ 1` for the first population, `|c| + d < 1`, the stability index at most `ρ < 1`, the market at rest at
date `0` (a common, observed initial state, as the lemma requires), tests that are measurable sets of the record.
The three parts of Theorem S7.1 compare populations of this form (orders `J = 2`, `3` and `2K - 1`).

## What is not formalized

The lemma's last clause speaks of every passive lower bound of the paper. This file proves the transfer for
every moment-matched pair and names the pair of Theorem S7.1(ii); Revision 63 names the `K`-group pair. Passive
bounds of other results are not instantiated one by one: each follows from
`nongauss_passive_moment_matched_length` with its order and moment gap, or from `nongauss_passive_closed_loop`
(Revision 63) with its kernel gap, and that step is on paper.

## Axioms

`PublicationRevision71Axioms.lean` prints the axioms of six declarations. Each line lists only `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by` or `unsafe`, and compiles with warnings as errors.
