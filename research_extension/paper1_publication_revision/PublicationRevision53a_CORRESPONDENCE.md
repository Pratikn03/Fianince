# PublicationRevision53a: correspondence note (KL chain rule for a sequential record with additive news)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision53a.lean` (namespace `Paper1Revision53a`, 22 theorems and 4 instances),
`PublicationRevision53aAxioms.lean`. Imports: Mathlib KL chain rule, data processing, kernel Radon-Nikodym files, and
`CurrentProofs.GaussianInformation`.

## Status

This file is a library for 53b and 53c. The paper uses the chain rule as a proof step, not as a numbered statement.
Relative to that step it is FULLY closed: the chain rule is an equality in `[0, ∞]` with no integrability or
absolute-continuity hypothesis.

## Paper statements (quoted, `Paper1_JEDC_online_supplement.tex`)

Proof of Lemma `lem:nongauss`:

> With the initial state common and observed, the closed-loop recursion makes the one-step predictor $\mu^j_t$ of $x_t$ under economy $j$ a fixed linear function of $x_1,\dots,x_{t-1}$, and $x_t=\mu^j_t+\varepsilon_t$. By the chain rule and translation invariance, $\KL(P_1^T\|P_0^T)=\sum_{t\le T}\E_{P_1}\KL\bigl(f(\cdot-\mu^1_t)\,\|\,f(\cdot-\mu^0_t)\bigr)\le C_f\sum_{t\le T}\E_{P_1}(\mu^1_t-\mu^0_t)^2$. Each term is the expectation of a quadratic form in the past, which depends on the news only through its second moments, so it is the same under $Q_1$. Under Gaussian news the chain rule gives $\KL(Q_1^T\|Q_0^T)=\sum_{t\le T}\E_{Q_1}(\mu^1_t-\mu^0_t)^2/(2\sigma^2)$. Combining the two displays proves the bound.

Proof of Theorem `n:dual`:

> Condition on the observed history and the next probe. The two next-price laws have common variance $\sigma^2$ and means differing by $d_t=\kappa(F-F')(h_t)$. Their conditional divergence is $d_t^2/(2\sigma^2)$. The initial laws and conditional probe laws agree, so the chain rule sums these terms and gives $\mathrm{KL}(P_T\Vert P'_T)=\sum_t\mathbb E_Pd_t^2/(2\sigma^2)$. The alternative mean has error $\varepsilon_{t+1}+d_t$, with expected square $\sigma^2+\mathbb E_Pd_t^2$ by conditional mean zero. If both errors are below $1/4$, their sum and the total-variation testing inequality give $\mathrm{TV}(P_T,P'_T)>1/2$. Pinsker then gives KL greater than $1/2$ and $\Lambda_T>1$. Finally, $q=\sum_j\pi_jp_j\ge\pi_*p_*$ on every path, proving the mixture inequality. In the two-step counterexample, conditional testing error is $\Phi(-\alpha|X_1|)$; its expectation is the angle probability $\arctan(1/\alpha)/\pi$ for two independent standard normals. This supplies the stated counterexample to a universal error curve.

Register row (`Paper1_Technical_Appendix.tex`), listing the chain rule as an on-paper input:

> Thm.~\ref{S-n:dual} & mismatch identity, $\Lambda > 1$ (\texttt{forecast\_\allowbreak{}mismatch\_\allowbreak{}identity}, \texttt{errors\_\allowbreak{}need\_\allowbreak{}unit\_\allowbreak{}loss}) & one-step Gaussian divergence, chain rule, Pinsker & those inputs\\


## Lean statements (verbatim, the main ones)

```lean
/-- **Integral form of the conditional divergence.** For Markov kernels `κ, η` into a countably generated space,
`KL(μ ⊗ₘ κ ‖ μ ⊗ₘ η) = ∫⁻ x, KL(κ x ‖ η x) ∂μ` in `ℝ≥0∞`, with no integrability or absolute-continuity assumption. -/
theorem klDiv_compProd_right_eq_lintegral (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
```

```lean
/-- **Chain rule over a record.** `KL(P_T ‖ P'_T) = KL(μ0 ‖ ν0) + ∑_{t<T} E_{P_t} KL(κ_t(h_t) ‖ η_t(h_t))`. -/
theorem klDiv_recLaw [MeasurableSpace.CountablyGenerated X] (μ0 ν0 : Measure I)
    [IsProbabilityMeasure μ0] [IsProbabilityMeasure ν0]
    (κ η : (t : ℕ) → Kernel (Hist I X t) X) [∀ t, IsMarkovKernel (κ t)]
    [∀ t, IsMarkovKernel (η t)] (T : ℕ) :
    klDiv (recLaw μ0 κ T) (recLaw ν0 η T) =
      klDiv μ0 ν0 + ∑ t ∈ Finset.range T, ∫⁻ h, klDiv (κ t h) (η t h) ∂(recLaw μ0 κ t) := by
```

```lean
/-- The location divergence `D(u) = KL(ν(· - u) ‖ ν)`. -/
def locDiv (ν : Measure ℝ) (u : ℝ) : ℝ≥0∞ := klDiv (ν.map (fun e => u + e)) ν
```

```lean
/-- Law of the record `x_{t+1} = m_t(h_t) + ε_{t+1}`, `ε` i.i.d. `ν`, from initial law `μ0`. -/
def newsLaw (μ0 : Measure I) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t)) : (t : ℕ) → Measure (Hist I ℝ t) :=
  recLaw μ0 (fun t => locKernel ν (m t) (hm t))
```

```lean
/-- **Item 1: chain rule for a sequential record with additive news.** For two predictable models
`x_{t+1} = m_t(h_t) + ε_{t+1}` and `x_{t+1} = m'_t(h_t) + ε_{t+1}` with the same news law `ν` and the same initial
law, `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t}[D(m_t - m'_t)]`, `D(u) = KL(ν(· - u) ‖ ν)`. Equality in `ℝ≥0∞`. -/
theorem klDiv_newsLaw (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m m' : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ) :
    klDiv (newsLaw μ0 ν m hm T) (newsLaw μ0 ν m' hm' T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, locDiv ν (m t h - m' t h) ∂(newsLaw μ0 ν m hm t) := by
```

```lean
/-- **Item 1, Gaussian news.** With `ε ∼ N(0, σ²)`, `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t}[(m_t - m'_t)²/(2σ²)]`. -/
theorem klDiv_newsLaw_gaussian (μ0 : Measure I) [IsProbabilityMeasure μ0] (v : ℝ≥0) (hv : v ≠ 0)
    (m m' : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ) :
    klDiv (newsLaw μ0 (gaussianReal 0 v) m hm T) (newsLaw μ0 (gaussianReal 0 v) m' hm' T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, ENNReal.ofReal ((m t h - m' t h) ^ 2 / (2 * (v : ℝ)))
        ∂(newsLaw μ0 (gaussianReal 0 v) m hm t) := by
```

```lean
/-- **Item 1, Gaussian news, real form**, when each squared mean gap is integrable. -/
theorem klDiv_newsLaw_gaussian_real (μ0 : Measure I) [IsProbabilityMeasure μ0] (v : ℝ≥0)
    (hv : v ≠ 0) (m m' : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (m t h - m' t h) ^ 2) (newsLaw μ0 (gaussianReal 0 v) m hm t)) :
    klDiv (newsLaw μ0 (gaussianReal 0 v) m hm T) (newsLaw μ0 (gaussianReal 0 v) m' hm' T) =
      ENNReal.ofReal (∑ t ∈ Finset.range T,
        ∫ h, (m t h - m' t h) ^ 2 / (2 * (v : ℝ)) ∂(newsLaw μ0 (gaussianReal 0 v) m hm t)) := by
```

```lean
/-- **Excess squared forecast error (any news with mean zero and variance `σ²`).** Forecasting
`x_{t+1}` by an alternative predictable mean `m'` instead of the true conditional mean `m` raises the
mean squared error from `σ²` to `σ² + E (m - m')²`. -/
theorem newsLaw_forecast_error (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (σ2 : ℝ) (hint : Integrable (fun e : ℝ => e ^ 2) ν)
    (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2) (hσ : 0 ≤ σ2)
    (m : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t)) (t : ℕ)
    (m' : Hist I ℝ t → ℝ) (hm' : Measurable m') :
    ∫⁻ p, ENNReal.ofReal ((p.2 - m' p.1) ^ 2) ∂(newsLaw μ0 ν m hm (t + 1)) =
      ENNReal.ofReal σ2 + ∫⁻ h, ENNReal.ofReal ((m t h - m' h) ^ 2) ∂(newsLaw μ0 ν m hm t) := by
```


## Differences and modelling choices

1. Record. `Hist I X t` is `I × X × … × X` (initial information, then `t` steps), with `I X : Type` (universe 0).
   The record law `recLaw μ0 κ t` is the iterated composition-product of the initial law with Markov kernels
   `κ s : Kernel (Hist I X s) X`. This is the standard construction of the law of a sequentially generated record.
2. Additive news. `newsLaw μ0 ν m hm` uses the kernel `h ↦ law of m_t(h) + ε`, `ε ∼ ν`, for any probability law `ν`
   on `ℝ` (no density is needed) and any measurable predictable mean `m_t : Hist I ℝ t → ℝ`. News is i.i.d. and
   independent of the past by construction. Both models share `μ0` and `ν`.
3. `locDiv ν u = klDiv (ν.map (u + ·)) ν`, the paper's `KL(f(· - u) ‖ f)`.
4. `klDiv_newsLaw`: `KL(P_T ‖ P'_T) = ∑_(t<T) ∫⁻ locDiv ν (m_t - m'_t) dP_t`, expectation under the first argument's
   law, as in the paper (`E_{P_1}`). Sum over `t < T` with `m_t` the predictor of the `(t+1)`-th observation.
5. `klDiv_newsLaw_gaussian`: Gaussian news `gaussianReal 0 v`, `v ≠ 0`, gives `(m - m')²/(2v)`; the real-valued
   form `klDiv_newsLaw_gaussian_real` needs integrability of each squared gap (`hint`), which is a genuine side
   condition for writing the right side as a real number, not a proof step. `hint` holds whenever the gaps are
   bounded; 53b proves that instance (`integrable_gap_of_bounded`).
6. `klDiv_compProd_right_eq_lintegral` needs `MeasurableSpace.CountableOrCountablyGenerated α β`; for the records
   here `β = ℝ` or `ℝ × ℝ`, which is countably generated.
7. `newsLaw_forecast_error`: any news with finite second moment, mean zero, variance `σ2 ≥ 0`
   (hypotheses `hint h1 h2 hσ`, satisfied by Gaussian news, `gaussian_news_moments`).

## Problems found

None.

## What remains open

Nothing inside this file. It closes no numbered item by itself.

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision53aAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision53a.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 26 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision53a.lean` is listed in
`PublicationRevision53aAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision53a.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision53a.lean
```

Result of the grep: no match.
