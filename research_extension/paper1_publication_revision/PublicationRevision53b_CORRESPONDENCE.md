# PublicationRevision53b: correspondence note (Supplement Theorem `n:dual`, end to end)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision53b.lean` (namespace `Paper1Revision53b`, 23 theorems and 3 instances),
`PublicationRevision53bAxioms.lean`. Imports: `PublicationRevision53a`, `CurrentProofs.Paper1Pinsker`.

## Status

FULLY closed, with the modelling choices below. The three inputs that `Paper1Revision4.dual_end_to_end` took as
hypotheses (one-step Gaussian divergence, chain rule, Pinsker) are proved. The one hypothesis beyond typing and
measurability is finiteness of the `V_t` (`hint`), which the paper's statement presupposes; `thm_S15_1_ennreal`
removes it for parts (i)-(iii).

## Paper statement (quoted, `Paper1_JEDC_online_supplement.tex`)

> \begin{theorem}[Pairwise detection and forecast mismatch]\label{n:dual}
> Consider two causal aggregate flow maps $F, F'$ under common known $(a, \kappa)$, common observed initial information, independent $N(0, \sigma^2)$ innovations, and a common predictable probe policy. For a record of $T$ subsequent periods, define the one-step excess mean-squared forecast error and cumulative signal-to-noise ratio
> \[
>   V_t = \kappa^2 \E_P\bigl[(F(h_t) - F'(h_t))^2\bigr], \qquad \Lambda_T = \sigma^{-2} \sum_{t < T} V_t.
> \]
> Then $V_t$ is the exact excess mean-squared error of forecasting $x_{t+1}$ using the alternative conditional mean under the true law $P$, and
> \[
>   \KL(P_T \| P'_T) = \frac{\Lambda_T}{2}.
> \]
> Both testing errors can lie below $1/4$ only if $\Lambda_T > 1$. Moreover, for any countable family of candidate densities with prior mass $\pi_* > 0$ on the truth, the Bayesian mixture $q$ satisfies the pathwise regret bound $\log p_*(X_{1:T}) - \log q(X_{1:T}) \le \log(1/\pi_*)$.
> \end{theorem}

The model of the record, from the proof of Theorem `n:univ` (ii) in the same file:

> (ii) Let $P$ and $P'$ be the laws of the record, prices and probes, under $\nu$ and $\nu'$, with the same initial law and the same probe policy. Given the record up to $t-1$ and the probe $v_t$, the price $x_t$ is Gaussian with variance $\sigma^2$ and mean $ax_{t-1}+\kappa F(h_{t-1})+\kappa v_t$, with $F=F_\nu$ or $F_{\nu'}$. The probe's conditional law given the past is the same under both. By the chain rule for Kullback--Leibler divergence,


## Lean statements (verbatim)

Model:

```lean
/-- The price kernel: given the history `h` and the current probe `v`, the price is
`b h + κ (F h + v) + ε`, `ε ∼ ν`. -/
def priceKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ) {t : ℕ}
    (b F : Hist I (ℝ × ℝ) t → ℝ) (hb : Measurable b) (hF : Measurable F) :
    Kernel (Hist I (ℝ × ℝ) t × ℝ) ℝ :=
  locKernel ν (fun p => b p.1 + κc * (F p.1 + p.2))
    ((hb.comp measurable_fst).add (measurable_const.mul ((hF.comp measurable_fst).add measurable_snd)))
```

```lean
/-- The law of the record of probes and prices. -/
def probeLaw (μ0 : Measure I) (ν : Measure ℝ) [IsProbabilityMeasure ν] (κc : ℝ)
    (b F : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) :
    (t : ℕ) → Measure (Hist I (ℝ × ℝ) t) :=
  recLaw μ0 (fun t => ρ t ⊗ₖ priceKernel ν κc (b t) (F t) (hb t) (hF t))
```

```lean
/-- `V_t = κ² E_P[(F(h_t) - F'(h_t))²]`, the expectation taken under the law `P t` of the history `h_t`. -/
def excessV (P : (t : ℕ) → Measure (Hist I (ℝ × ℝ) t)) (κc : ℝ)
    (F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (t : ℕ) : ℝ :=
  κc ^ 2 * ∫ h, (F t h - F' t h) ^ 2 ∂(P t)

/-- `Λ_T = σ^{-2} ∑_{t<T} V_t`. -/
def snr (σ2 : ℝ) (V : ℕ → ℝ) (T : ℕ) : ℝ := σ2⁻¹ * ∑ t ∈ Finset.range T, V t
```

Final theorem:

```lean
/-- **Supplement Theorem S15.1 (`n:dual`), end to end.** Two causal aggregate flow maps `F, F'` (a measurable
function of the history at each date), common known `κ` and common known part `b` of the mean (in the paper
`b_t(h_t) = a x_t`), common initial law `μ0` of the observed initial information, independent `N(0, σ²)` news
and a common predictable (possibly randomized) probe policy `ρ`. Given the history `h_t` and the probe `v_{t+1}`,
the price is `x_{t+1} = b_t(h_t) + κ (F(h_t) + v_{t+1}) + ε_{t+1}`. With `V_t = κ² E_P[(F(h_t) - F'(h_t))²]` and
`Λ_T = σ^{-2} ∑_{t<T} V_t`:
(i) `V_t` is the exact excess mean squared error of forecasting `x_{t+1}` with the alternative conditional mean
under the true law, the true conditional mean having error `σ²`;
(ii) `KL(P_T ‖ P'_T) = Λ_T / 2`;
(iii) a test with both error probabilities below `1/4` exists only if `Λ_T > 1`, for tests given by a
rejection region `A` and for randomized tests `φ` with values in `[0, 1]`;
(iv) for any family of candidate densities with prior mass `π_* > 0` on the truth, the Bayesian mixture `q` has
`log p_*(x) - log q(x) ≤ log (1/π_*)` on every path `x` with `p_*(x) > 0`.
The `V_t` are assumed finite (`hint`), as in the paper, where `Λ_T` is a real number; `thm_S15_1_ennreal` states
(i)--(iii) without that assumption. -/
theorem thm_S15_1 (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ)
    (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (F t h - F' t h) ^ 2)
      (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ t)) :
    let P := probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ
    let P' := probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ
    let V := excessV P κc F F'
    let Λ := snr σ2 V T
    (∀ t < T,
      ∫ p, (p.2.2 - (b t p.1 + κc * (F' t p.1 + p.2.1))) ^ 2 ∂(P (t + 1)) =
        ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2 ∂(P (t + 1)) + V t ∧
      ∫ p, (p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2 ∂(P (t + 1)) = σ2) ∧
    klDiv (P T) (P' T) = ENNReal.ofReal (Λ / 2) ∧
    (∀ A : Set (Hist I (ℝ × ℝ) T), MeasurableSet A →
      (P T).real A < 1 / 4 → (P' T).real Aᶜ < 1 / 4 → 1 < Λ) ∧
    (∀ φ : Hist I (ℝ × ℝ) T → ℝ, Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      ∫ x, φ x ∂(P T) < 1 / 4 → ∫ x, (1 - φ x) ∂(P' T) < 1 / 4 → 1 < Λ) ∧
    (∀ (ι : Type) (π : ι → ℝ) (q : ι → Hist I (ℝ × ℝ) T → ℝ) (j : ι), (∀ i, 0 ≤ π i) →
      (∀ i x, 0 ≤ q i x) → 0 < π j → ∀ x, Summable (fun i => π i * q i x) → 0 < q j x →
      Real.log (q j x) - Real.log (∑' i, π i * q i x) ≤ Real.log (1 / π j)) := by
```

Without the finiteness hypothesis, with bounded gaps, and a concrete instance:

```lean
/-- **S15.1 without the finiteness assumption**, in `ℝ≥0∞`: (i) the alternative mean's expected squared error
is the true one plus `E (κ (F - F'))²`; (ii) `KL(P_T ‖ P'_T) = ∑_{t<T} E (κ (F - F'))²/(2σ²)`; (iii) both errors
below `1/4` force `KL(P_T ‖ P'_T) > 1/2`, i.e. `Λ_T > 1`. -/
theorem thm_S15_1_ennreal (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) :
    let P := probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ
    let P' := probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ
    (∀ t,
      ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F' t p.1 + p.2.1))) ^ 2) ∂(P (t + 1)) =
        ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2) ∂(P (t + 1)) +
          ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2) ∂(P t) ∧
      ∫⁻ p, ENNReal.ofReal ((p.2.2 - (b t p.1 + κc * (F t p.1 + p.2.1))) ^ 2) ∂(P (t + 1)) =
        ENNReal.ofReal σ2) ∧
    klDiv (P T) (P' T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, ENNReal.ofReal ((κc * (F t h - F' t h)) ^ 2 / (2 * (σ2 : ℝ))) ∂(P t) ∧
    (∀ A : Set (Hist I (ℝ × ℝ) T), MeasurableSet A →
      (P T).real A < 1 / 4 → (P' T).real Aᶜ < 1 / 4 → ENNReal.ofReal (1 / 2) < klDiv (P T) (P' T)) := by
```

```lean
/-- **S15.1 with bounded flow gaps** (no separate finiteness hypothesis). -/
theorem thm_S15_1_bounded (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (κc : ℝ) (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t))
    (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
    (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) (M : ℝ)
    (hM : ∀ t h, |F t h - F' t h| ≤ M) :
    klDiv (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ T)
        (probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ T) =
      ENNReal.ofReal (snr σ2 (excessV (probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ) κc F F') T / 2) :=
```

```lean
/-- **Non-vacuity check.** Constant flow gap `F - F' = 1`, no probes (`ρ = δ_0`), no initial information: then
`V_t = κ²` and `KL(P_T ‖ P'_T) = T κ² / (2σ²)`, the divergence of two Gaussian records whose means differ by `κ`
in each of `T` periods. -/
theorem S15_1_constant_gap (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ) (T : ℕ) :
    klDiv (probeLaw (Measure.dirac ()) (gaussianReal 0 σ2) κc (fun _ _ => 0) (fun _ _ => 1)
        (fun _ => measurable_const) (fun _ => measurable_const)
        (fun _ => Kernel.const _ (Measure.dirac 0)) T)
      (probeLaw (Measure.dirac ()) (gaussianReal 0 σ2) κc (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => measurable_const) (fun _ => measurable_const)
        (fun _ => Kernel.const _ (Measure.dirac 0)) T) =
      ENNReal.ofReal (T * κc ^ 2 / (2 * (σ2 : ℝ))) := by
```

Pinsker for randomized tests:

```lean
/-- **Pinsker for randomized tests.** If a randomized test `φ` (values in `[0, 1]`, the probability of rejecting)
has errors `∫ φ dP ≤ a` and `∫ (1 - φ) dQ ≤ b` with `a + b ≤ 1`, then `KL(P ‖ Q) ≥ 2 (1 - a - b)²`. -/
theorem kl_lower_bound_randomized_test {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (φ : Ω → ℝ) (hφ : Measurable φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1) (a b : ℝ) (hab : a + b ≤ 1)
    (ha : ∫ ω, φ ω ∂P ≤ a) (hb : ∫ ω, (1 - φ ω) ∂Q ≤ b) :
    ENNReal.ofReal (2 * (1 - a - b) ^ 2) ≤ klDiv P Q := by
```


## Differences and modelling choices

1. Record and timing. The record is `Hist I (ℝ × ℝ) T`: initial information (law `μ0`, common), then `T` pairs
   (probe, price). Given `h_t`, the probe `v_(t+1)` is drawn from a Markov kernel `ρ_t(h_t)` common to both models
   (randomized policies allowed; a deterministic policy is a special case), and then
   `x_(t+1) = b_t(h_t) + κ (F_t(h_t) + v_(t+1)) + ε_(t+1)`. This matches the paper's mean
   `a x_(t-1) + κ F(h_(t-1)) + κ v_t` with `b_t` in place of `a x_t`: `b` is any measurable function of the history,
   common to both models, so the Lean statement is more general there, and `a` does not appear. `F_t, F'_t` are any
   measurable functions of the history (which includes past probes), indexed by date.
2. `κc : ℝ` is any real (the paper's `κ`); `σ2 : ℝ≥0` is the variance `σ²`, `σ2 ≠ 0`.
3. Part (i). Lean: `E_P (x_(t+1) - alt mean)² = E_P (x_(t+1) - true mean)² + V_t` and
   `E_P (x_(t+1) - true mean)² = σ²`, for `t < T`, where both means use the realized probe `v_(t+1)` (the paper's
   proof conditions on "the observed history and the next probe"). This is the paper's "exact excess mean-squared
   error".
4. `V_t = κ² ∫ (F_t - F'_t)² dP_t` with `P_t` the law of `h_t`; `excessV_eq_full_record` shows it equals the
   expectation under the law of any longer record, so `E_P` is unambiguous. `Λ_T = σ2⁻¹ ∑_(t<T) V_t`.
5. Finiteness. `hint : ∀ t < T, Integrable (F_t - F'_t)² (P t)`. Without it `excessV` (a Bochner integral) would be
   `0` by convention and the identity `KL = Λ_T/2` could fail, so the hypothesis is necessary for the real-valued
   statement and does not hide a proof step. Satisfiable: `thm_S15_1_bounded` (bounded flow gaps) and
   `S15_1_constant_gap` (an explicit instance with `KL = T κ²/(2σ²)`).
6. Part (ii) is `klDiv (P T) (P' T) = ENNReal.ofReal (Λ / 2)`; constant `1/2` matches.
7. Part (iii). Tests are a measurable rejection set `A` (errors `P(A)`, `P'(Aᶜ)`) and randomized tests
   `φ : record → [0, 1]` (errors `∫φ dP`, `∫(1-φ) dP'`). Both errors strictly below `1/4` give `1 < Λ`. This is the
   paper's sentence.
8. Part (iv), mixture regret. Lean: for any index type `ι : Type`, weights `π i ≥ 0`, nonnegative functions `q i`
   on records, an index `j` with `π j > 0`, and any path `x` at which `∑ π_i q_i(x)` is summable and `q_j(x) > 0`,
   `log q_j(x) - log ∑' π_i q_i(x) ≤ log(1/π_j)`. Differences: the `q i` are not required to be densities and the
   `π i` need not sum to one (more general); `ι` need not be countable, but summability at the path is assumed
   (for a countable family of densities with a probability prior the mixture is finite almost everywhere, not
   necessarily at every path, so this is a real side condition); `q_j(x) > 0` is assumed (when `p_*(x) = 0` the
   paper's inequality holds trivially with `log 0 = -∞`, but Lean's `Real.log 0 = 0`). The statement is pointwise
   algebra; it is not tied to the laws `P, P'` of parts (i)-(iii), exactly as in the paper's proof
   ("`q ≥ π_* p_*` on every path").
9. "Common known `(a, κ)`", "common observed initial information", "independent `N(0, σ²)` innovations",
   "common predictable probe policy" are all built into `probeLaw`: both laws share `μ0`, `b`, `κc`, `ρ` and the news
   law; news is independent of the past by the kernel construction.
10. `I : Type` (universe 0) with any measurable structure.

## Problems found

None. No hypothesis assumes a conclusion; `hint` is necessary and has instances.

## What remains open

Nothing for the theorem as stated. Not covered (and not claimed by the theorem): the remark after it about the error
curve `Φ(-√Λ/2)` and the two-step counterexample.

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision53bAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision53b.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 26 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision53b.lean` is listed in
`PublicationRevision53bAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision53b.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision53b.lean
```

Result of the grep: no match.
