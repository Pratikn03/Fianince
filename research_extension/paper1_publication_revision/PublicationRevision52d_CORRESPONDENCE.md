# PublicationRevision52d: correspondence note (Supplement Corollary `n:sep`, both input bounds)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision52d.lean` (namespace `Paper1Revision52`, 25 theorems and 1 instance),
`PublicationRevision52dAxioms.lean`. Imports: `PublicationRevision52a`, `CurrentProofs.Paper1KCohortUniform`.

## Status

PARTIALLY closed. Both counts are now proved for the same tap experiment and composed into the ratio bound
(`sep_composed`, `sep_composed_parametric`), which removes the two hypotheses of `Paper1Revision8.sep_ratio`. What
is left is listed under "What remains open": the bound is stated with an explicit certifying count instead of the
minimal counts `N_cert`, it needs an accuracy restriction that the paper does not state, the hard pair is not required
to lie in the class over which `F_g` is certified, and satisfiability of the recovery premise is not proved.

## Paper statement (quoted, `Paper1_JEDC_online_supplement.tex`)

> \begin{corollary}[Separation of market-wide and compositional inference]\label{n:sep}
> Fix $K \ge 2$, accuracy $\epsilon > 0$, and any cheap functional $F_g$ satisfying Proposition~\ref{prop:parametric}. In the tap-measurement experiment of Theorem~\ref{thm:questions}, over $K$-group populations with memory spacing $\Delta\eta$, the ratio of experiments needed to recover group weights within a fixed fraction of total weight to the experiments needed to certify $F_g$ within $\epsilon$ is at least $c \epsilon^2 (\Delta\eta)^{-(4K-2)}$, diverging as $\Delta\eta \to 0$. Both counts are for the same experiment: the hard pair's taps differ by $O((\Delta\eta)^{2K-1})$ in $\ell^2$ (proof of Theorem~\ref{M-n:cost}), and Proposition~\ref{prop:parametric} gives $O(\sigma^2\epsilon^{-2})$ for $F_g$.
> \end{corollary}

The experiment (Setting of Section "Which questions prices answer cheaply"):

> "The observer runs $N$ independent experiments, each returning the first $L$ kernel taps with independent $N(0,\sigma^2)$ noise. [...] For accuracy $\epsilon>0$ and level $1-\alpha$, $N_{\rm cert}(\epsilon;F_g)$ is the least $N$ for which some interval built from the data has half-width at most $\epsilon$ and covers $F_g(M)$ with probability at least $1-\alpha$ for every $M\in\mathcal M(\bar r,\bar W)$."

Theorem `thm:questions` (i):

> \item \emph{Upper bound.} If $L\ge T_g(\epsilon)$, then $N_{\rm cert}(\epsilon;F_g)\le\lceil4z_{1-\alpha/2}^2\sigma^2A_g(T_g(\epsilon))\epsilon^{-2}\rceil$.


## Lean statements (verbatim)

Experiment, recovery event, certification:

```lean
/-- Law of the tap-measurement experiment of Theorem `thm:questions`: `N` independent experiments, each returning the
first `T` kernel taps of `k` with independent `N(0, σ²)` noise (coordinates flattened as in `p1RepeatedMean`). -/
noncomputable def tapLaw (N T : ℕ) (k : ℕ → ℝ) (σ2 : ℝ≥0) : Measure (ObservationRecord (N * T)) :=
  gaussianRecordLaw (N * T) (p1RepeatedMean N T k) σ2
```

```lean
/-- The event that an estimate of the group weights (in memory order) is within `tol` of `w` in every group. -/
def recoverEvent {n L : ℕ} (est : ObservationRecord n → Fin (L + 1) → ℝ) (w : Fin (L + 1) → ℝ) (tol : ℝ) :
    Set (ObservationRecord n) :=
  {x | ∀ i, |est x i - w i| ≤ tol}
```

```lean
/-- `N` experiments certify `F` within `ε` at level `1 - α` over a class `cls` of tap sequences: some measurable
estimate `est` has `|est - F(k)| ≤ ε` (the interval `est ± ε` covers `F(k)`) with probability at least `1 - α` under
every `k ∈ cls`. -/
def Certifies (N T : ℕ) (σ2 : ℝ≥0) (F : (ℕ → ℝ) → ℝ) (ε α : ℝ) (cls : Set (ℕ → ℝ)) : Prop :=
  ∃ est : ObservationRecord (N * T) → ℝ, Measurable est ∧
    ∀ k ∈ cls, 1 - α ≤ (tapLaw N T k σ2).real {x | |est x - F k| ≤ ε}
```

Lower bound (weights):

```lean
/-- **Experiments needed to recover the weights**, explicit form:
`N ≥ (1 - 2α)² σ² (1 - (c + d))^(4K) / (W² d^(4K-2))` (`K = L + 1`; `4K = 4L + 4`, `4K - 2 = 4L + 2`). -/
theorem weights_recovery_count (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (N T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (φ α : ℝ) (hφ : φ < L / 4 ^ L) (hα : α < 1 / 2)
    (est : ObservationRecord (N * T) → Fin (L + 1) → ℝ) (hest : ∀ i, Measurable fun x => est x i)
    (hA : 1 - α ≤ (tapLaw N T (pairTapsA L W c d) σ2).real (recoverEvent est (pairWeightA L W) (φ * W)))
    (hB : 1 - α ≤ (tapLaw N T (pairTapsB L W c d) σ2).real (recoverEvent est (pairWeightB L W) (φ * W))) :
    (σ2 : ℝ) * (1 - 2 * α) ^ 2 * (1 - (c + d)) ^ (4 * L + 4) / (W ^ 2 * d ^ (4 * L + 2)) ≤ N := by
```

Upper bound (finite linear question, then cheap question):

```lean
/-- **The certification count.** `N ≥ 2 σ² ‖coef‖² log(1/α)/ε²` experiments certify `F = ∑_{t<T} coef_t k_t`
within `ε` at level `1 - α`, uniformly over all populations (all tap sequences). -/
theorem certifies_linear (N T : ℕ) (hN : 0 < N) (coef : ℕ → ℝ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hA : 0 < ∑ t ∈ range T, coef t ^ 2) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (hNbig : 2 * σ2 * (∑ t ∈ range T, coef t ^ 2) * Real.log (1 / α) / ε ^ 2 ≤ N) :
    Certifies N T σ2 (fun k => ∑ t ∈ range T, coef t * k t) ε α univ := by
```

```lean
/-- **Proposition `prop:parametric`, certification of a cheap question.** For `g(r) = ∑_t a_t r^t` with
`∑ a_t² < ∞`, on the class `𝓜(r̄, W̄)` (tap envelope), a depth `T` with truncation bias at most `ε/2` and
`∑_{t<T} a_t² > 0`, and `N ≥ 8 σ² ‖a‖₂² log(1/α)/ε²` experiments, the linear estimate `∑_{t<T} a_t k̄_t`
certifies `F_g` within `ε` at level `1 - α`. The count is `O(σ² ε^-2)`, free of the number of groups and of the
spacing of their memories. -/
theorem certifies_parametric (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2) (N : ℕ) (hN : 0 < N)
    (hNbig : 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α) / ε ^ 2 ≤ N) :
    Certifies N T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) := by
```

The corollary:

```lean
/-- The number of experiments at which the linear estimate certifies, `⌈2 σ² ‖coef‖² log(1/α)/ε²⌉`. -/
noncomputable def certCount (σ2 : ℝ≥0) (A α ε : ℝ) : ℕ := ⌈2 * σ2 * A * Real.log (1 / α) / ε ^ 2⌉₊
```

```lean
/-- **Corollary `n:sep`.** Fix `K = L + 1 ≥ 2` groups, a linear question `F = ∑_{t<T} coef_t k_t`
(`A = ∑ coef_t² > 0`), accuracy `ε`, level `1 - α` (`0 < α < 1/2`) and a fraction `φ < (K-1)/4^(K-1)`. In the
tap-measurement experiment of depth `T` with noise variance `σ²`:
(1) `certCount` experiments certify `F` within `ε` for every population;
(2) if `N_w` experiments allow a procedure to recover the group weights of the `K`-group populations with memories
`c + Δη sᵢ` (`Δη = d ≤ (1 - c)/2`) within `φ W` with probability `1 - α`, then for every count
`0 < N_g ≤ certCount` (in particular the least certifying count),
`N_w / N_g ≥ c₀ ε² (Δη)^-(4K-2)` with `c₀ = (1 - 2α)² ((1 - c)/2)^(4K)/(4 W² A log(1/α))`, which depends on neither
`ε`, `σ` nor `Δη`. The ratio bound is stated for `ε² ≤ 2 σ² A log(1/α)` (accuracy below the one-experiment noise
level; for larger `ε` a single experiment certifies). -/
theorem sep_composed (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d)
    (hdc : d ≤ (1 - c) / 2) (hW : 0 < W) (T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (coef : ℕ → ℝ)
    (hA : 0 < ∑ t ∈ range T, coef t ^ 2) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α) (hα : α < 1 / 2)
    (hφ : φ < L / 4 ^ L)
    (hεσ : ε ^ 2 ≤ 2 * σ2 * (∑ t ∈ range T, coef t ^ 2) * Real.log (1 / α))
    (Nw : ℕ) (est : ObservationRecord (Nw * T) → Fin (L + 1) → ℝ) (hest : ∀ i, Measurable fun x => est x i)
    (hrecA : 1 - α ≤ (tapLaw Nw T (pairTapsA L W c d) σ2).real (recoverEvent est (pairWeightA L W) (φ * W)))
    (hrecB : 1 - α ≤ (tapLaw Nw T (pairTapsB L W c d) σ2).real (recoverEvent est (pairWeightB L W) (φ * W))) :
    Certifies (certCount σ2 (∑ t ∈ range T, coef t ^ 2) α ε) T σ2 (fun k => ∑ t ∈ range T, coef t * k t) ε α univ ∧
    ∀ Ng : ℕ, 0 < Ng → Ng ≤ certCount σ2 (∑ t ∈ range T, coef t ^ 2) α ε →
      (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
          (4 * W ^ 2 * (∑ t ∈ range T, coef t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
        (Nw : ℝ) / Ng := by
```

```lean
/-- The number of experiments at which the linear estimate certifies a cheap question,
`⌈8 σ² ‖a‖₂² log(1/α)/ε²⌉`. -/
noncomputable def certCountParam (σ2 : ℝ≥0) (S α ε : ℝ) : ℕ := ⌈8 * σ2 * S * Real.log (1 / α) / ε ^ 2⌉₊
```

```lean
/-- **Corollary `n:sep` for a cheap question `F_g`** (`g(r) = ∑_t a_t r^t`, `∑ a_t² < ∞`, Proposition
`prop:parametric`), in the same tap experiment of depth `T` (any depth whose truncation bias is at most `ε/2`):
(1) `certCountParam` experiments certify `F_g` within `ε` over the whole class `𝓜(r̄, W̄)`;
(2) if `N_w` experiments allow recovering the weights of the `K = L + 1`-group hard pair within `φ W`
(`φ < L/4^L`) with probability `1 - α`, then `N_w / N_g ≥ c₀ ε² (Δη)^-(4K-2)` for every `0 < N_g ≤ certCountParam`,
with `c₀ = (1 - 2α)² ((1 - c)/2)^(4K)/(16 W² ‖a‖₂² log(1/α))`, free of `ε`, `σ` and `Δη`
(stated for `ε² ≤ 8 σ² ‖a‖₂² log(1/α)`). -/
theorem sep_composed_parametric (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (Nw : ℕ) (est : ObservationRecord (Nw * T) → Fin (L + 1) → ℝ) (hest : ∀ i, Measurable fun x => est x i)
    (hrecA : 1 - α ≤ (tapLaw Nw T (pairTapsA L W c d) σ2).real (recoverEvent est (pairWeightA L W) (φ * W)))
    (hrecB : 1 - α ≤ (tapLaw Nw T (pairTapsB L W c d) σ2).real (recoverEvent est (pairWeightB L W) (φ * W))) :
    Certifies (certCountParam σ2 (∑' t, a t ^ 2) α ε) T σ2 (fun k => ∑' t, a t * k t) ε α
        (tapEnvelope Wbar rbar) ∧
    ∀ Ng : ℕ, 0 < Ng → Ng ≤ certCountParam σ2 (∑' t, a t ^ 2) α ε →
      (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
          (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
        (Nw : ℝ) / Ng := by
```

```lean
/-- **The ratio diverges as `Δη → 0`.** For `C, ε > 0`, the bound `C ε² (Δη)^-(4K-2)` exceeds any level `M` once
`Δη` is small enough. -/
theorem sep_bound_unbounded (C ε M : ℝ) (hC : 0 < C) (hε : 0 < ε) (L : ℕ) :
    ∃ d0 > 0, ∀ d, 0 < d → d < d0 → M < C * ε ^ 2 / d ^ (4 * L + 2) := by
```

Class membership lemmas:

```lean
/-- Taps `k_t = ∑ᵢ wᵢ rᵢ^t` of a finite population with nonnegative weights of total at most `W̄` and memories in
`[0, r̄]` lie in the envelope. -/
theorem population_taps_mem_envelope {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (Wbar rbar : ℝ) (hrbar : 0 ≤ rbar)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr : ∀ i ∈ s, r i ≤ rbar) :
    (fun t => ∑ i ∈ s, w i * r i ^ t) ∈ tapEnvelope Wbar rbar := by
```

```lean
/-- Both members of the hard pair lie in the class when `d ≤ c`, `c + d ≤ r̄` and `W ≤ W̄`. -/
theorem pair_taps_mem_envelope (L : ℕ) (W c d Wbar rbar : ℝ) (hW : 0 < W) (hd : 0 ≤ d) (hdc : d ≤ c)
    (hcr : c + d ≤ rbar) (hWW : W ≤ Wbar) :
    pairTapsA L W c d ∈ tapEnvelope Wbar rbar ∧ pairTapsB L W c d ∈ tapEnvelope Wbar rbar := by
```


## Differences and modelling choices

1. Form of the ratio. The paper's ratio is `N_weights / N_cert` of two minimal counts. Lean states: (1) the explicit
   count `certCount = ⌈2σ²A log(1/α)/ε²⌉` (resp. `certCountParam = ⌈8σ²‖a‖₂² log(1/α)/ε²⌉`) certifies; (2) for every
   `N_w` at which some measurable estimator recovers the weights on the hard pair and every `0 < N_g ≤ certCount`,
   `N_w/N_g ≥ c₀ ε² d^-(4K-2)`. The minimal certifying count is at most `certCount` by (1), so the paper's ratio
   follows whenever that minimal count is positive; the minimal counts themselves are not defined in Lean and that
   last step is not a theorem. If `N_g = 0` the Lean ratio is `N_w/0 = 0`, which is why `0 < N_g` is assumed.
2. Accuracy restriction not in the paper: `hεσ : ε² ≤ 2σ²A log(1/α)` (resp. `ε² ≤ 8σ²‖a‖₂² log(1/α)`). It is used
   to get `⌈x⌉ ≤ 2x`. Without some such restriction the paper's inequality cannot hold with a constant free of `σ`:
   for large `ε` one experiment certifies, the ratio is at most `N_w`, and `c ε² (Δη)^-(4K-2)` is unbounded in
   `ε`. So the paper's statement is to be read for `ε` below the one-experiment noise level; the corollary's text
   does not say so.
3. The constant. `c₀ = (1 - 2α)² ((1 - c)/2)^(4K) / (4 W² A log(1/α))` (finite question) and
   `(1 - 2α)² ((1 - c)/2)^(4K) / (16 W² ‖a‖₂² log(1/α))` (cheap question), with `K = L + 1`, exponent
   `4 * L + 4 = 4K` and `4 * L + 2 = 4K - 2`. It depends on `α`, the centre `c` of the memories, `W`, the
   question and `K`, and not on `ε`, `σ`, `d`. The paper writes an unspecified `c`. Extra hypothesis
   `d ≤ (1 - c)/2` (keeps `1 - (c + d)` bounded below so the constant is free of `d`).
4. "`K`-group populations with memory spacing `Δη`". The lower bound uses one pair: the binomial hard pair with
   `K = L + 1` groups at memories `c + d s`, `s` the odd (resp. even) nodes of the grid `2k/(2L+1) - 1`
   (`pair_in_class`: positive weights of total `W`, memories in `[c - d, c + d]`). Lean's `d` is the half-width of
   the memory window, so adjacent memories within a population are `4d/(2L+1)` apart; `Δη = d` up to a factor that
   depends only on `K`. The estimator has to succeed only on these two populations, which is a weaker requirement
   than success on a class, hence a stronger lower bound.
5. "Recover group weights within a fixed fraction of total weight". `recoverEvent`: every group's estimated weight
   within `φ W` of the truth, groups indexed in increasing memory order (`gridNode` is increasing in `k`),
   with probability at least `1 - α` under each member, `α < 1/2`. The fraction is restricted to
   `φ < L/4^L = (K-1)/4^(K-1)` (half the gap `2LW/4^L` between the weights of the lowest-memory groups,
   `pair_weight_gap`). For `L = 0` (`K = 1`) this forces `φ < 0` and the recovery premise is unsatisfiable, so the
   statement has content only for `K ≥ 2`, as in the paper. The estimator is a deterministic measurable function of
   the record; randomized estimators are not covered (the test-error bound used is for events,
   `CurrentMM.p1_test_error_kl_lower_bound_general`).
6. The recovery premises `hrecA`, `hrecB` are the definition of "`N_w` experiments suffice to recover"; they are the
   antecedent of a lower bound, not an assumed conclusion. Their satisfiability (existence of a recovering estimator
   for large `N_w`) is not proved in Lean. It is true (a likelihood-ratio test between the two members followed by
   reporting the corresponding weights), so the statement is not vacuous for `L ≥ 1`, but there is no instance
   theorem.
7. Certification. `Certifies N T σ2 F ε α cls`: some measurable point estimate is within `ε` of `F(k)` with
   probability at least `1 - α` for every tap sequence `k ∈ cls` (the interval `est ± ε`). In `sep_composed` the
   class is all tap sequences (`univ`) and the question is a finite linear form of the first `T` taps. In
   `sep_composed_parametric` the question is `F(k) = ∑' t, a t * k t` with `∑ a_t² < ∞` (the cheap functionals of
   Proposition `prop:parametric`; `question_eq_integral` shows it equals `∑ᵢ wᵢ g(rᵢ)` on finite populations with
   memories in `[0, 1)`), and the class is the tap envelope `|k_t| ≤ W̄ r̄^t`, which contains the taps of every finite
   population in `𝓜(r̄, W̄)` (`population_taps_mem_envelope`) and is larger than that set. Certifying over a larger
   class is a stronger upper bound. General positive measures in `𝓜(r̄, W̄)` are not modelled, only their tap envelope.
8. Same experiment. Both counts use `tapLaw N T k σ2` with the same depth `T` and noise variance; the lower bound
   holds for every `T`. In `sep_composed_parametric` the hard pair is not required to lie in the class
   `tapEnvelope W̄ r̄`: there is no hypothesis linking `(W, c, d)` to `(W̄, r̄)`, and `d ≤ c` is not assumed, so some
   memories `c - d·|s|` of the pair may be negative. `pair_taps_mem_envelope` gives membership when `d ≤ c`,
   `c + d ≤ r̄`, `W ≤ W̄`; the composed theorem does not use it. To read the two counts as counts over the same class
   one must add those three conditions.
9. Constants of the upper bound differ from Theorem `thm:questions` (i). The paper has
   `⌈4 z²_(1-α/2) σ² A_g ε^-2⌉`; Lean has `⌈8 σ² ‖a‖₂² log(1/α) ε^-2⌉` (from the tail `exp(-s²/(2v))` instead of the
   normal quantile, and `A_g(T) ≤ ‖a‖₂²`). Since `z²_(1-α/2) ≤ 2 log(1/α)`, Lean's count is larger, of the same
   order `σ²ε^-2`. The truncation bias bound is `W̄ ‖a‖₂ r̄^T/(1 - r̄)` (Lean) against
   `‖a‖₂ r̄^L/√(1 - r̄²)` per unit mass in the paper's proof of Proposition `prop:parametric`; different but valid.
   The corollary `n:sep` itself only claims `O(σ²ε^-2)`.
10. Depth hypotheses of `sep_composed_parametric`: `hT` (bias at most `ε/2`) and `hA` (`0 < ∑_(t<T) a_t²`).
    `exists_depth` shows `hT` holds for all large `T`; `hA` holds for all large `T` when `a ≠ 0`. No theorem
    produces a `T` satisfying both, and `a = 0` is excluded.
11. Lower-bound constants: `KL ≤ N E²/(2σ²)` with `E = 2W d^(2K-1)/(1 - (c + d))^(2K)`; with Pinsker
    `N ≥ σ² (1 - 2α)² (1 - (c + d))^(4K)/(W² d^(4K-2))`. The paper's proof of Theorem `n:cost` gives
    `‖Δk‖₁ ≤ 2W(Δη)^(2K-1)/(1 - r_c - Δη)^(2K)`, the same expression.
12. `sep_bound_unbounded` ("diverging as `Δη → 0`") is arithmetic about the bound `C ε²/d^(4K-2)`, not about the
    ratio; combined with `sep_composed` it gives divergence of the ratio.

## Problems found

No false, circular or vacuous theorem. Three points should be carried into the register and the paper:
(a) the accuracy restriction of difference 2 (`sep_composed`, `sep_composed_parametric`, hypothesis `hεσ`) is needed
and is missing from the corollary's text; (b) in `sep_composed_parametric` the hard pair is not tied to the class
`tapEnvelope Wbar rbar` (difference 8); (c) satisfiability of `hrecA`/`hrecB` is argued, not proved (difference 6).

## What remains open

* A statement with the minimal counts (`N_cert` and the minimal recovery count) as defined objects.
* An instance theorem: an estimator satisfying `hrecA`, `hrecB` for some `N_w`.
* The version of `sep_composed_parametric` with `d ≤ c`, `c + d ≤ r̄`, `W ≤ W̄` assumed and the pair shown in the
  class inside the statement; a depth `T` produced from `ε` rather than assumed.
* Randomized estimators in the lower bound; general (non-atomic) measures in `𝓜(r̄, W̄)`.

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52dAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52d.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 26 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision52d.lean` is listed in
`PublicationRevision52dAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision52d.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision52d.lean
```

Result of the grep: no match.

## Update (2 December 2026)

The paper now states the accuracy restriction of difference 2: Corollary S10.3 fixes an accuracy
`0 < ε ≤ σ‖a‖₂ √(8 log(1/α))` with `α < 1/2`, and the registers list the explicit certifying count, deterministic
estimators and the passage to the minimal counts (one line on paper).
