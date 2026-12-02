# PublicationRevision53c: correspondence note (Supplement Lemma `lem:nongauss`, end to end)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision53c.lean` (namespace `Paper1Revision53c`, 15 theorems and 1 instance),
`PublicationRevision53cAxioms.lean`. Imports: `PublicationRevision53a`, `CurrentProofs.Paper1Pinsker`.

## Status

The displayed inequality `KL(P_1^T ‖ P_0^T) ≤ 2σ² C_f KL(Q_1^T ‖ Q_0^T)`: FULLY closed (`lemma_S7_2`), for a fixed
(conditioned-on) initial state. The closing clause "so every passive lower bound proved here for Gaussian news holds
for `f` with the constant multiplied by `2σ² C_f`" is closed only in the generic testing form
(`lemma_S7_2_testing`); the individual passive bounds are not re-derived for `f`.

## Paper statement (quoted, `Paper1_JEDC_online_supplement.tex`)

> \begin{lemma}[Non-Gaussian news]\label{lem:nongauss}
> Let the news $\varepsilon_t$ be i.i.d.\ with mean zero, variance $\sigma^2$ and a density $f$ whose location divergence is quadratically bounded, $\KL\bigl(f(\cdot-u)\,\|\,f\bigr)\le C_fu^2$ for all $u$. Consider two economies of the linear model whose initial state is common and observed, and let $P_j^T$ and $Q_j^T$ be the laws of $x_1,\dots,x_T$ under economy $j$ with news of law $f$ and with Gaussian news $N(0,\sigma^2)$. Then $\KL(P_1^T\|P_0^T)\le 2\sigma^2C_f\,\KL(Q_1^T\|Q_0^T)$, so every passive lower bound proved here for Gaussian news holds for $f$ with the constant multiplied by $2\sigma^2C_f$.
> \end{lemma}
> \begin{proof}
> With the initial state common and observed, the closed-loop recursion makes the one-step predictor $\mu^j_t$ of $x_t$ under economy $j$ a fixed linear function of $x_1,\dots,x_{t-1}$, and $x_t=\mu^j_t+\varepsilon_t$. By the chain rule and translation invariance, $\KL(P_1^T\|P_0^T)=\sum_{t\le T}\E_{P_1}\KL\bigl(f(\cdot-\mu^1_t)\,\|\,f(\cdot-\mu^0_t)\bigr)\le C_f\sum_{t\le T}\E_{P_1}(\mu^1_t-\mu^0_t)^2$. Each term is the expectation of a quadratic form in the past, which depends on the news only through its second moments, so it is the same under $Q_1$. Under Gaussian news the chain rule gives $\KL(Q_1^T\|Q_0^T)=\sum_{t\le T}\E_{Q_1}(\mu^1_t-\mu^0_t)^2/(2\sigma^2)$. Combining the two displays proves the bound.
> \end{proof}


## Lean statements (verbatim)

Model:

```lean
/-- The affine predictable mean `m_t(h) = c_t + ∑_{s<t} b_{t,s} x_{s+1}`. -/
def linMean (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) (t : ℕ) (h : Hist Unit ℝ t) : ℝ :=
  c t + linEval t (b t) h
```

```lean
/-- The law of `x_1, …, x_t` in the linear model with news law `ν`. -/
def linLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : (t : ℕ) → Fin t → ℝ) (c : ℕ → ℝ) :
    (t : ℕ) → Measure (Hist Unit ℝ t) :=
  newsLaw (Measure.dirac ()) ν (linMean b c) (measurable_linMean b c)
```

The paper's closed loop as an instance of the coefficients:

```lean
/-- The paper's closed-loop linear model `x_{t+1} = a x_t + κ ∑_{m ≤ t-1} k_m x_{t-m} + c_t + ε_{t+1}`: coefficient
`b_{t,s}` of `x_{s+1}` in the one-step predictor (`c_t` is the known contribution of the common observed initial
state). -/
def closedLoopB (a κc : ℝ) (k : ℕ → ℝ) (t : ℕ) (s : Fin t) : ℝ :=
  κc * k (t - 1 - s) + if (s : ℕ) + 1 = t then a else 0

/-- The closed-loop model is an instance: its predictor is `c_{t+1} + a x_{t+1} + κ ∑_{s ≤ t} k_{t-s} x_{s+1}`. -/
theorem linMean_closedLoop (a κc : ℝ) (k c : ℕ → ℝ) (t : ℕ) (h : Hist Unit ℝ (t + 1)) :
    linMean (closedLoopB a κc k) c (t + 1) h =
      c (t + 1) + a * toVec (t + 1) h (Fin.last t) +
        κc * ∑ s : Fin (t + 1), k (t - s) * toVec (t + 1) h s := by
```

Final theorem, testing form, satisfiability:

```lean
/-- **Supplement Lemma S7.2 (`lem:nongauss`).** Let the news be i.i.d. with law `ν`, mean zero, variance `σ² > 0`,
and location divergence quadratically bounded, `KL(ν(· - u) ‖ ν) ≤ C_f u²` for all `u`. For two economies of the
linear model with common observed initial state, let `P_j^T` and `Q_j^T` be the laws of `x_1, …, x_T` under economy
`j` with news `ν` and with Gaussian news `N(0, σ²)`. Then `KL(P_1^T ‖ P_0^T) ≤ 2σ² C_f KL(Q_1^T ‖ Q_0^T)`. -/
theorem lemma_S7_2 (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (T : ℕ) :
    klDiv (linLaw ν b₁ c₁ T) (linLaw ν b₀ c₀ T) ≤
      ENNReal.ofReal (2 * σ2 * Cf) *
        klDiv (linLaw (gaussianReal 0 σ2) b₁ c₁ T) (linLaw (gaussianReal 0 σ2) b₀ c₀ T) := by
```

```lean
/-- **S7.2, testing form.** Under news `f`, a test with errors `α, β` (`α + β ≤ 1`) between the two economies needs
`2 (1 - α - β)² ≤ 2σ² C_f · KL(Q_1^T ‖ Q_0^T)`: every Gaussian-news lower bound carries over with the constant
multiplied by `2σ² C_f`. -/
theorem lemma_S7_2_testing (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2))
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (T : ℕ) (A : Set (Hist Unit ℝ T))
    (hA : MeasurableSet A) (α β : ℝ) (hab : α + β ≤ 1) (hα : (linLaw ν b₁ c₁ T).real A ≤ α)
    (hβ : (linLaw ν b₀ c₀ T).real Aᶜ ≤ β) :
    ENNReal.ofReal (2 * (1 - α - β) ^ 2) ≤
      ENNReal.ofReal (2 * σ2 * Cf) *
        klDiv (linLaw (gaussianReal 0 σ2) b₁ c₁ T) (linLaw (gaussianReal 0 σ2) b₀ c₀ T) :=
```

```lean
/-- The hypotheses of `lemma_S7_2` are satisfiable: Gaussian news `N(0, σ²)` has mean zero, variance `σ²` and
location divergence `u²/(2σ²)`, so `C_f = 1/(2σ²)` (and then `2σ² C_f = 1`). -/
theorem lemma_S7_2_hyp_gaussian (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) :
    Integrable (fun e : ℝ => e ^ 2) (gaussianReal 0 σ2) ∧ ∫ e, e ∂(gaussianReal 0 σ2) = 0 ∧
      ∫ e, e ^ 2 ∂(gaussianReal 0 σ2) = σ2 ∧ 0 ≤ 1 / (2 * (σ2 : ℝ)) ∧
      ∀ u, locDiv (gaussianReal 0 σ2) u ≤ ENNReal.ofReal (1 / (2 * (σ2 : ℝ)) * u ^ 2) := by
```

The step that was on paper (second moments do not depend on the news law):

```lean
/-- The expected squared gap of the one-step predictors is the same under any news law with mean zero and
variance `σ²`. -/
theorem lintegral_gap_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (b₀ b₁ : (t : ℕ) → Fin t → ℝ) (c₀ c₁ : ℕ → ℝ) (t : ℕ) :
    ∫⁻ h, ENNReal.ofReal ((linMean b₁ c₁ t h - linMean b₀ c₀ t h) ^ 2) ∂(linLaw ν b₁ c₁ t) =
      ENNReal.ofReal (secMom b₁ c₁ σ2 t (fun s => b₁ t s + (-1) * b₀ t s) (c₁ t - c₀ t)) := by
```


## Differences and modelling choices

1. News law. `ν` is any probability measure on `ℝ` with `Integrable (e²)`, `∫ e dν = 0`, `∫ e² dν = σ2`; a density
   is not required (more general than the paper). `σ2 : ℝ≥0`, `σ2 ≠ 0`.
2. Quadratic location bound. `hloc : ∀ u, locDiv ν u ≤ ENNReal.ofReal (Cf * u ^ 2)` with `0 ≤ Cf`, where
   `locDiv ν u = KL(ν(· - u) ‖ ν)`. This is the lemma's premise, as in the paper.
3. "Two economies of the linear model whose initial state is common and observed". Lean: the record is
   `x_1, …, x_T` (`Hist Unit ℝ T`, no random initial information), and under economy `j` the one-step predictor is
   `m^j_t(h) = c^j_t + ∑_(s<t) b^j_(t,s) x_(s+1)` with arbitrary real coefficients. The common observed initial state
   is represented by the constants `c^j_t` (its known contribution to the mean), i.e. the statement is conditional
   on the value of the initial state. A random initial state with a common law is not modelled; the paper's
   inequality for it follows by averaging the conditional statement, which is not done in Lean. The class of
   predictors is larger than the paper's: any time-varying affine predictor. The paper's recursion
   `x_(t+1) = a x_t + κ ∑_m k_m x_(t-m)` is the choice `closedLoopB a κ k`; `linMean_closedLoop` checks the formula,
   and `lemma_S7_2` applies to it because it is quantified over all `b`.
4. `P_j^T = linLaw ν b_j c_j T`, `Q_j^T = linLaw (gaussianReal 0 σ2) b_j c_j T`. Direction `KL(P_1 ‖ P_0)`,
   `KL(Q_1 ‖ Q_0)` as in the paper. The inequality is in `[0, ∞]`: `ENNReal.ofReal (2 * σ2 * Cf) * klDiv …`. The
   constant `2σ² C_f` matches exactly.
5. The two steps that were on paper are proved: the chain rule (`klDiv_linLaw`, from 53a) and the equality of
   `E (m¹_t - m⁰_t)²` under `ν` and under `N(0, σ²)` (`lintegral_gap_sq`, via the closed form `secMom`, which
   depends on the news law only through mean zero and variance `σ²`).
6. Satisfiability. `lemma_S7_2_hyp_gaussian` shows the hypotheses hold for `ν = N(0, σ²)` with `C_f = 1/(2σ²)`,
   in which case the lemma is the trivial `KL ≤ 1 · KL`. No non-Gaussian instance is proved (a Laplace or logistic
   law would be the natural one). The hypotheses are therefore shown consistent, but non-vacuity in the case the
   lemma is about (non-Gaussian news) is argued, not machine-checked.
7. `lemma_S7_2_testing`: any event test between the two economies under news `ν` with errors `α, β`,
   `α + β ≤ 1`, satisfies `2(1 - α - β)² ≤ 2σ² C_f KL(Q_1 ‖ Q_0)`. This is the Pinsker form of "Gaussian-news lower
   bounds carry over". The paper's passive bounds that use Bretagnolle-Huber or spectral divergence rates are not
   restated for `f`.

## Problems found

None that makes a theorem false, circular or vacuous. Register points: the only satisfiability instance is the
Gaussian one (difference 6); the initial state is fixed rather than random (difference 3).

## What remains open

* A non-Gaussian instance of the hypotheses.
* The lemma with a random common initial state (averaging over its law).
* The transfer of each specific passive lower bound of the paper to news `f` (only the generic testing form is
  proved).

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision53cAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision53c.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 16 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision53c.lean` is listed in
`PublicationRevision53cAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision53c.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision53c.lean
```

Result of the grep: no match.
