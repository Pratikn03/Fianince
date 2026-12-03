# PublicationRevision62.lean: correspondence note

Subject: Online Supplement, Corollary S10.3 (`n:sep`), the ratio for the minimal counts. Namespace
`Paper1Revision62`. The file imports `PublicationRevision52d`.

## Paper statement (quoted)

Online Supplement, Corollary S10.3 (`Paper1_JEDC_online_supplement.tex`):

> [...] the ratio of experiments needed to recover group weights within a small fixed fraction of total weight to
> the experiments needed to certify $F_g$ within $\epsilon$ is at least $c \epsilon^2 (\Delta\eta)^{-(4K-2)}$,
> diverging as $\Delta\eta \to 0$. Both counts are for the same experiment [...]

"The experiments needed" is a least count. Revision 52d proves the bound for any count at which recovery succeeds,
against one explicit certifying count. The registers listed "the passage to minimal counts" as proved on paper only.

## Lean statements (verbatim)

```lean
def RecoversWeights (N T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : Prop :=
  ∃ est : ObservationRecord (N * T) → Fin (L + 1) → ℝ, (∀ i, Measurable fun x => est x i) ∧
    ∀ p ∈ P, 1 - α ≤ (tapLaw N T p.2 σ2).real (recoverEvent est p.1 tol)

noncomputable def minRecoveryCount (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : ℕ :=
  sInf {N | RecoversWeights N T L σ2 tol α P}

noncomputable def minCertCount (T : ℕ) (σ2 : ℝ≥0) (F : (ℕ → ℝ) → ℝ) (ε α : ℝ) (cls : Set (ℕ → ℝ)) : ℕ :=
  sInf {N | 0 < N ∧ Certifies N T σ2 F ε α cls}

theorem minCertCount_spec (T : ℕ) (σ2 : ℝ≥0) (F : (ℕ → ℝ) → ℝ) (ε α : ℝ) (cls : Set (ℕ → ℝ)) (N0 : ℕ)
    (hN0 : 0 < N0) (hcert : Certifies N0 T σ2 F ε α cls) :
    0 < minCertCount T σ2 F ε α cls ∧ Certifies (minCertCount T σ2 F ε α cls) T σ2 F ε α cls ∧
      minCertCount T σ2 F ε α cls ≤ N0

theorem minRecoveryCount_spec (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (h : ∃ N, RecoversWeights N T L σ2 tol α P) :
    RecoversWeights (minRecoveryCount T L σ2 tol α P) T L σ2 tol α P

theorem sep_every_recovery_count (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (pairWeightA L W, pairTapsA L W c d) ∈ P) (hPB : (pairWeightB L W, pairTapsB L W c d) ∈ P)
    (Nw : ℕ) (hrec : RecoversWeights Nw T L σ2 (φ * W) α P) :
    (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
        (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
      (Nw : ℝ) / minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar)

theorem sep_minimal_counts (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (pairWeightA L W, pairTapsA L W c d) ∈ P) (hPB : (pairWeightB L W, pairTapsB L W c d) ∈ P)
    (hposs : ∃ N, RecoversWeights N T L σ2 (φ * W) α P) :
    (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
        (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
      (minRecoveryCount T L σ2 (φ * W) α P : ℝ)
        / minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar)

theorem sep_minimal_counts_unbounded (L : ℕ) (W c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α)) (M : ℝ) :
    ∃ d0 > 0, ∀ d, 0 < d → d < d0 → d ≤ (1 - c) / 2 → ∀ P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)),
      (pairWeightA L W, pairTapsA L W c d) ∈ P → (pairWeightB L W, pairTapsB L W c d) ∈ P →
      (∃ N, RecoversWeights N T L σ2 (φ * W) α P) →
      M < (minRecoveryCount T L σ2 (φ * W) α P : ℝ)
        / minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar)

noncomputable def minRecoveryCountE (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ)
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : ℝ≥0∞ :=
  ⨅ N ∈ {N : ℕ | RecoversWeights N T L σ2 tol α P}, (N : ℝ≥0∞)

theorem minRecoveryCountE_eq (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (h : ∃ N, RecoversWeights N T L σ2 tol α P) :
    minRecoveryCountE T L σ2 tol α P = (minRecoveryCount T L σ2 tol α P : ℝ≥0∞)

theorem sep_minimal_counts_ext (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (pairWeightA L W, pairTapsA L W c d) ∈ P) (hPB : (pairWeightB L W, pairTapsB L W c d) ∈ P) :
    ENNReal.ofReal ((1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
        (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2)) *
        (minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) : ℝ≥0∞) ≤
      minRecoveryCountE T L σ2 (φ * W) α P
```

`Certifies`, `tapLaw`, `recoverEvent`, `tapEnvelope`, `pairTapsA/B` and `pairWeightA/B` are those of Revision 52d.

## Correspondence

| Paper | Lean |
|---|---|
| experiments needed to recover the weights within a fraction $\phi$ of total weight $W$, with confidence $1-\alpha$ | `minRecoveryCount T L σ2 (φ * W) α P`: the least `N` with `RecoversWeights N T L σ2 (φ * W) α P`; `minRecoveryCountE` is the same infimum in `ℝ≥0∞`, equal to `⊤` when no count recovers |
| experiments needed to certify $F_g$ within $\epsilon$ | `minCertCount T σ2 F ε α cls`: the least positive `N` with `Certifies N T σ2 F ε α cls` |
| the class of $K$-group populations with spacing $\Delta\eta$ | any class `P` of (weights, taps) that contains the hard pair; `K = L + 1`, `d` is the half-spacing |
| the ratio is at least $c\epsilon^2(\Delta\eta)^{-(4K-2)}$ | `sep_minimal_counts`: `c₀ * ε ^ 2 / d ^ (4 * L + 2) ≤ minRecoveryCount / minCertCount`, with `c₀` the explicit constant in the statement |
| diverging as $\Delta\eta\to0$ | `sep_minimal_counts_unbounded` |

## What is established

* `minCertCount_spec`, `minRecoveryCount_spec`: the two least counts are attained (well-ordering of `ℕ`), so each is a
  count at which the task succeeds, and the certifying one is positive.
* `sep_every_recovery_count`: the bound of the corollary holds for every count at which some procedure recovers the
  weights, against the least certifying count.
* `sep_minimal_counts`: hence it holds for the ratio of the two least counts, when recovery is possible at some
  count.
* `sep_minimal_counts_ext`: the same inequality in `ℝ≥0∞`, in product form, with no assumption that recovery is
  possible: if it is not, the left side is finite and the right side is `⊤`.
* `sep_minimal_counts_unbounded`: for every bound `M` the ratio exceeds `M` once the spacing is small enough.

## Proof

Revision 52d gives a certifying count `N₁` and, for every recovering count `N`, the bound against `N₁`. The least
certifying count is at most `N₁`, and dividing by a smaller positive number makes the ratio larger. The least
recovering count is itself a recovering count.

## Hypotheses and scope

As in Revision 52d: $\epsilon^2\le8\sigma^2\|a\|_2^2\log(1/\alpha)$; recovery within $\phi W$ with
$\phi<(K-1)/4^{K-1}$; $\Delta\eta\le(1-c)/2$; the truncation condition `hT`; deterministic estimators (measurable
functions of the record). The least certifying count is taken over positive counts. The hypothesis `hposs` of
`sep_minimal_counts` (some count recovers) is not needed in `sep_minimal_counts_ext`.

## What is not formalized

Nothing in the corollary is left on paper. Randomized estimators are outside the Lean statement.

## Axioms

`PublicationRevision62Axioms.lean` prints the axioms of all 7 theorems of the file. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and compiles with warnings as errors.
