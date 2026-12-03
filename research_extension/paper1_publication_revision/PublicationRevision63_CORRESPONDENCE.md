# PublicationRevision63.lean: correspondence note

Subject: Online Supplement, Lemma S7.2 (`lem:nongauss`), the passive lower bound under non-Gaussian news. Namespace
`Paper1Revision63`. The file imports `PublicationRevision53c` and `PublicationRevision52d`.

## Paper statement (quoted)

Online Supplement, Lemma S7.2 (`Paper1_JEDC_online_supplement.tex`):

> Let the news $\varepsilon_t$ be i.i.d. with mean zero, variance $\sigma^2$ and a density $f$ whose location
> divergence is quadratically bounded, $\mathrm{KL}(f(\cdot-u)\,\|\,f)\le C_fu^2$ for all $u$. Consider two economies
> of the linear model whose initial state is common and observed [...] Then
> $\mathrm{KL}(P_1^T\|P_0^T)\le 2\sigma^2C_f\,\mathrm{KL}(Q_1^T\|Q_0^T)$, so every passive lower bound proved here for
> Gaussian news from such records holds for $f$ with the constant multiplied by $2\sigma^2C_f$.

Revision 53c proves the displayed inequality and its transfer to tests. The registers listed "the transfer to each
specific passive bound" as proved on paper only. The words "from such records" were added to the lemma on 3 December
2026 (`lean_1203c.py`): the lemma assumes a common observed initial state, so its conclusion is about records of
that kind.

## Lean statements (verbatim)

```lean
theorem secMom_le (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (σ2 cbar ρ : ℝ) (hσ : 0 ≤ σ2)
    (hc : ∀ t, |c t| ≤ cbar) (hρ : ∀ t, ∑ s, |b t s| ≤ ρ) (hρ1 : ρ < 1) (t : ℕ) :
    ∀ (β : Fin t → ℝ) (γ : ℝ),
      secMom b c σ2 t β γ ≤ (|γ| + (Real.sqrt σ2 + cbar) / (1 - ρ) * ∑ s, |β s|) ^ 2

theorem klDiv_linLaw_gaussian_le (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ)
    (cbar ρ E : ℝ) (hc : ∀ t, |c t| ≤ cbar) (hρ : ∀ t, ∑ s, |b₁ t s| ≤ ρ) (hρ1 : ρ < 1)
    (hE : ∀ t, ∑ s, |b₁ t s - b₀ t s| ≤ E) (T : ℕ) :
    klDiv (linLaw (gaussianReal 0 σ2) b₁ c T) (linLaw (gaussianReal 0 σ2) b₀ c T) ≤
      ENNReal.ofReal (T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2 / (2 * σ2))

theorem lemma_S7_2_passive (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (cbar ρ E : ℝ) (hc : ∀ t, |c t| ≤ cbar)
    (hρ : ∀ t, ∑ s, |b₁ t s| ≤ ρ) (hρ1 : ρ < 1) (hE : ∀ t, ∑ s, |b₁ t s - b₀ t s| ≤ E) (T : ℕ) :
    klDiv (linLaw ν b₁ c T) (linLaw ν b₀ c T) ≤
      ENNReal.ofReal (Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2)

theorem lemma_S7_2_passive_testing (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (cbar ρ E : ℝ) (hc : ∀ t, |c t| ≤ cbar)
    (hρ : ∀ t, ∑ s, |b₁ t s| ≤ ρ) (hρ1 : ρ < 1) (hE : ∀ t, ∑ s, |b₁ t s - b₀ t s| ≤ E) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν b₁ c T).real A ≤ α) (hβ : (linLaw ν b₀ c T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * E) ^ 2

theorem closedLoopB_l1 (a κc : ℝ) (k : ℕ → ℝ) (K1 : ℝ) (hK1 : ∀ N, ∑ m ∈ range N, |k m| ≤ K1) (t : ℕ) :
    ∑ s : Fin t, |closedLoopB a κc k t s| ≤ |a| + |κc| * K1

theorem closedLoopB_gap_l1 (a κc : ℝ) (k₀ k₁ : ℕ → ℝ) (E1 : ℝ) (hE1 : ∀ N, ∑ m ∈ range N, |k₁ m - k₀ m| ≤ E1)
    (t : ℕ) : ∑ s : Fin t, |closedLoopB a κc k₁ t s - closedLoopB a κc k₀ t s| ≤ |κc| * E1

theorem nongauss_passive_closed_loop (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (a κc : ℝ) (k₀ k₁ : ℕ → ℝ) (c : ℕ → ℝ) (cbar K1 ρ E1 : ℝ) (hc : ∀ t, |c t| ≤ cbar)
    (hK1 : ∀ N, ∑ m ∈ range N, |k₁ m| ≤ K1) (hρ : |a| + |κc| * K1 ≤ ρ) (hρ1 : ρ < 1)
    (hE1 : ∀ N, ∑ m ∈ range N, |k₁ m - k₀ m| ≤ E1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc k₁) c T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc k₀) c T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * ((Real.sqrt σ2 + cbar) / (1 - ρ) * (|κc| * E1)) ^ 2

theorem pair_taps_l1 (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1) (hW : 0 < W) (N : ℕ) :
    ∑ m ∈ range N, |pairTapsA L W c d m| ≤ W / (1 - (c + d))

theorem nongauss_passive_hard_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (L : ℕ) (W c d a κc ρ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1) (hW : 0 < W)
    (hρ : |a| + |κc| * (W / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (pairTapsA L W c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (pairTapsB L W c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ Cf * T * (σ2 * (κc * pairGap L W c d) ^ 2 / (1 - ρ) ^ 2)

theorem nongauss_passive_hard_pair_length (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 < Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (L : ℕ) (W c d a κc ρ : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W) (hκ : κc ≠ 0)
    (hρ : |a| + |κc| * (W / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw ν (closedLoopB a κc (pairTapsA L W c d)) 0 T).real A ≤ α)
    (hβ : (linLaw ν (closedLoopB a κc (pairTapsB L W c d)) 0 T).real Aᶜ ≤ β) :
    (1 - α - β) ^ 2 * (1 - ρ) ^ 2 * (1 - (c + d)) ^ (4 * L + 4) / (2 * Cf * σ2 * κc ^ 2 * W ^ 2) /
      d ^ (4 * L + 2) ≤ T

theorem nongauss_passive_hard_pair_gaussian (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (L : ℕ) (W c d a κc ρ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1) (hW : 0 < W)
    (hρ : |a| + |κc| * (W / (1 - (c + d))) ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (A : Set (Hist Unit ℝ T)) (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1)
    (hα : (linLaw (gaussianReal 0 σ2) (closedLoopB a κc (pairTapsA L W c d)) 0 T).real A ≤ α)
    (hβ : (linLaw (gaussianReal 0 σ2) (closedLoopB a κc (pairTapsB L W c d)) 0 T).real Aᶜ ≤ β) :
    2 * (1 - α - β) ^ 2 ≤ T * (κc * pairGap L W c d) ^ 2 / (2 * (1 - ρ) ^ 2)
```

`linLaw`, `secMom`, `locDiv` and `lemma_S7_2` are those of Revision 53c; `pairTapsA/B` and `pairGap` those of
Revision 52d.

## Correspondence

| Paper | Lean |
|---|---|
| the law of $x_1,\dots,x_T$ when $x_t=\mu_t+\varepsilon_t$ and the predictor $\mu_t$ is a fixed linear function of the past plus the contribution of the observed initial state | `linLaw ν b c T`: predictor `∑ s, b t s * x s + c t` |
| news law $f$ with mean zero, variance $\sigma^2$, $\mathrm{KL}(f(\cdot-u)\|f)\le C_fu^2$ | `h1`, `h2`, `hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2)` |
| a closed loop $x_t=a\,x_{t-1}+\kappa\sum_m k_m x_{t-1-m}+\varepsilon_t$ started at rest | `closedLoopB a κc k`, with `c = 0` |
| stability index below one | `hρ : ∀ t, ∑ s, \|b t s\| ≤ ρ`, `ρ < 1`; for a closed loop, `\|a\| + \|κc\| * K1 ≤ ρ` |
| the $K$-group hard pair with spacing $\Delta\eta$ | `pairTapsA L W c d`, `pairTapsB L W c d`, `K = L + 1`, `d` the half-spacing |
| a test with error probabilities $\alpha$, $\beta$ | a set `A` with `(P₁).real A ≤ α`, `(P₀).real Aᶜ ≤ β` |

## What is established

* `secMom_le`, `klDiv_linLaw_gaussian_le`: under Gaussian news the divergence between two such records is at most
  $T\{(\sigma+\bar c)E/(1-\rho)\}^2/(2\sigma^2)$, where $E$ bounds the $\ell^1$ distance between the two predictor
  rows and $\bar c$ the contribution of the initial state.
* `lemma_S7_2_passive`: with Lemma S7.2 this gives, for news of law $f$, the bound
  $C_fT\{(\sigma+\bar c)E/(1-\rho)\}^2$.
* `lemma_S7_2_passive_testing`: so any test of one economy against the other with error probabilities $\alpha$,
  $\beta$ has $2(1-\alpha-\beta)^2\le C_fT\{(\sigma+\bar c)E/(1-\rho)\}^2$ (Pinsker).
* `closedLoopB_l1`, `closedLoopB_gap_l1`, `nongauss_passive_closed_loop`: for two closed loops with the same
  $(a,\kappa)$, started at rest, $E=|\kappa|\,\|k^1-k^0\|_1$.
* `pair_taps_l1`, `nongauss_passive_hard_pair`, `nongauss_passive_hard_pair_length`: on the hard pair the record
  length needed is at least a constant times $(\Delta\eta)^{-(4K-2)}$ (in Lean, `d ^ (4 * L + 2)` in the
  denominator), with the constant multiplied by the factor of the lemma.
* `nongauss_passive_hard_pair_gaussian`: the Gaussian case, with $C_f=1/(2\sigma^2)$, for comparison.

## Proof

By induction on the date, the second moment of any linear functional of the past is bounded by a square that does
not depend on the news law beyond its variance (`secMom_le`). The divergence under Gaussian news is the sum of these
second moments over $2\sigma^2$ (chain rule, Revision 53a). Lemma S7.2 multiplies by $2\sigma^2C_f$. The hard pair's
kernels differ in $\ell^1$ by the gap of Revision 52d.

## Hypotheses and scope

The initial state is common and observed, as in the lemma; for the closed loops it is rest. The stability index
$|a|+|\kappa|\,\|k\|_1$ of the alternative is below one. The hard pair is the binomial-grid pair of Revision 52d.
The news has a finite second moment and the location-divergence bound.

## What is not formalized

The transfer is carried out for the hard pair. The paper's other passive lower bounds follow in the same two steps
from their own kernel gaps; those instances are not formalized. The passive bounds of the main Lean project use a
record with an unobserved stationary start, to which Lemma S7.2 as stated does not apply.

## Axioms

`PublicationRevision63Axioms.lean` prints the axioms of all 11 theorems of the file. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and compiles with warnings as errors.
