# PublicationRevision52b: correspondence note (Technical Appendix Proposition `n:interv` and Corollary `n:decisionloss`)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision52b.lean` (namespace `Paper1Revision52`, 14 theorems), `PublicationRevision52bAxioms.lean`.
Imports: `PublicationRevision52a`, `CurrentProofs.Paper1GaussianHCR`.

## Status

* Proposition `n:interv`: PARTIALLY closed. Parts (ii) and (iii) are proved; part (i) is not stated in this file (nor
  in `PublicationRevision8.lean`, which has only `interv_same` and `interv_tv`).
* Corollary `n:decisionloss`: FULLY closed as a statement about a two-action decision rule (see differences 4-9); the
  divergence bound `KL ≤ C T Δ^(4K-2)` is a premise in the paper and a hypothesis in Lean.

## Paper statements (quoted, `Paper1_Technical_Appendix.tex`)

> \begin{proposition}[What an intervention requires]\label{n:interv}
> Suppose supervisory observations depend on the trader population only through its aggregate flow map.
> \begin{enumerate}
>   \item[(i)] If the observation law identifies the flow map and the loss depends on the population only through that map, the set of safe actions is identified in that experiment.
>   \item[(ii)] If two populations share the same flow map and an action is safe in one but unsafe in the other, every observation-based rule takes that action with identical probability in both.
>   \item[(iii)] If the observation laws of two populations lie within total-variation distance $\delta$, any rule that takes the action with probability $p$ where it is safe takes it with probability at least $p - \delta$ where it is unsafe.
> \end{enumerate}
> \end{proposition}

> \begin{corollary}[Expected loss from weakly identified targeting]\label{n:decisionloss}\label{thm:decisionloss}
> In the hard pair of Proposition~\ref{M-n:target}, let economy~$0$ be the case where halting the largest class breaches $\bar{s}$ (incurring loss $b > 0$) while a uniform cut meets it, and economy~$1$ the case where both meet $\bar{s}$ (with unnecessary uniform restriction incurring loss $c > 0$). Under equal priors and observation laws $P_0, P_1$, every decision rule has average loss
> \[
>   R \ge \frac{\min(b, c)}{2}\bigl\{1 - \TV(P_0, P_1)\bigr\} \ge \frac{\min(b, c)}{2}\Bigl[1 - \sqrt{\KL(P_0 \| P_1)/2}\Bigr]_+.
> \]
> Under prices with $\KL(P_0 \| P_1) \le C T \Delta^{4K-2}$, achieving $R \le \epsilon \min(b, c)$ ($\epsilon < 1/2$) requires $T \ge 2(1 - 2\epsilon)^2 / (C \Delta^{4K-2})$. Under $N$ independent Gaussian class-tagged flow measurements with covariance $\tau^2 I$ and mean separation $d \neq 0$, the likelihood-ratio rule achieves $R_{\mathrm{tag}} \le \frac{1}{2}\max(b, c)\exp\{-N \|d\|^2 / (8\tau^2)\}$.
> \end{corollary}


## Lean statements (verbatim, final theorems)

Proposition `n:interv` (iii) and (ii):

```lean
/-- **Proposition `n:interv` (iii).** If `TV(P_safe, P_unsafe) ≤ δ`, every randomized rule `act : Ω → [0, 1]`
(probability of taking the action) satisfies `∫ act dP_unsafe ≥ ∫ act dP_safe - δ`. -/
theorem interv_rule_tv (Psafe Punsafe : Measure Ω) [IsProbabilityMeasure Psafe] [IsProbabilityMeasure Punsafe]
    {δ : ℝ} (hδ : tvDist Psafe Punsafe ≤ δ) (act : Ω → ℝ) (hm : Measurable act) (h0 : ∀ x, 0 ≤ act x)
    (h1 : ∀ x, act x ≤ 1) :
    ∫ x, act x ∂Psafe - δ ≤ ∫ x, act x ∂Punsafe := by
```

```lean
/-- **Proposition `n:interv` (ii).** If the observation law depends on the population only through its flow map and two
populations share the flow map, every observation-based rule acts with identical probability in both, and the two
laws are at total variation zero. -/
theorem interv_rule_same {Pop Flow : Type*} (F : Pop → Flow) (law : Flow → Measure Ω) (act : Ω → ℝ) (A B : Pop)
    (h : F A = F B) :
    ∫ x, act x ∂(law (F A)) = ∫ x, act x ∂(law (F B)) ∧ tvDist (law (F A)) (law (F B)) = 0 := by
```

Corollary `n:decisionloss`: loss, first display, record length, tagged measurements:

```lean
/-- Average loss under equal priors of a randomized rule `φ : Ω → [0, 1]`, the probability of halting the largest
class given the record: in economy 0 halting breaches `s̄` (loss `b`); in economy 1 the uniform cut, taken when the
rule does not halt, is an unnecessary restriction (loss `c`). -/
noncomputable def decisionLoss (b c : ℝ) (P0 P1 : Measure Ω) (φ : Ω → ℝ) : ℝ :=
  (b * ∫ x, φ x ∂P0 + c * (1 - ∫ x, φ x ∂P1)) / 2

/-- `[1 - √(KL/2)]₊` for a divergence in `[0, ∞]`; it is `0` when the divergence is infinite. -/
noncomputable def pinskerOverlap (kl : ℝ≥0∞) : ℝ :=
  if kl = ⊤ then 0 else max 0 (1 - Real.sqrt (kl.toReal / 2))
```

```lean
/-- **Corollary `n:decisionloss`, first display.** For every randomized decision rule,
`R ≥ min(b, c)/2 · (1 - TV(P₀, P₁)) ≥ min(b, c)/2 · [1 - √(KL(P₀ ‖ P₁)/2)]₊`, the divergence taken in `[0, ∞]`
(`[·]₊ = 0` when it is infinite). -/
theorem decision_loss_chain (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    min b c / 2 * (1 - tvDist P0 P1) ≤ decisionLoss b c P0 P1 φ ∧
      min b c / 2 * pinskerOverlap (klDiv P0 P1) ≤ min b c / 2 * (1 - tvDist P0 P1) := by
```

```lean
/-- **Corollary `n:decisionloss`, record length.** If the record laws satisfy `KL(P₀ ‖ P₁) ≤ C T Δ^(4K-2)` with
`C Δ^(4K-2) > 0`, any randomized rule achieving `R ≤ ε min(b, c)` with `ε < 1/2` forces
`T ≥ 2(1 - 2ε)²/(C Δ^(4K-2))`. -/
theorem decision_record_length_kl (b c ε C T Δ : ℝ) (K : ℕ) (hb : 0 < b) (hc : 0 < c) (hε : ε < 1 / 2)
    (hCD : 0 < C * Δ ^ (4 * K - 2)) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hkl : klDiv P0 P1 ≤ ENNReal.ofReal (C * T * Δ ^ (4 * K - 2)))
    (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hR : decisionLoss b c P0 P1 φ ≤ ε * min b c) :
    2 * (1 - 2 * ε) ^ 2 / (C * Δ ^ (4 * K - 2)) ≤ T := by
```

```lean
/-- Mean vector of the record of `N` independent class-tagged measurements in `ℝ^m` with mean `μ`, listed
coordinatewise: coordinate `i ↔ (n, t) = finProdFinEquiv.symm i` has mean `μ t` (as in `CurrentMM.p1RepeatedMean`). -/
noncomputable def tagMean (N m : ℕ) (μ : Fin m → ℝ) : Fin (N * m) → ℝ := fun i => μ (finProdFinEquiv.symm i).2
```

```lean
/-- **The likelihood-ratio rule:** halt the largest class (the right action in economy 1) exactly when the
likelihood ratio `dP₁/dP₀` of the record exceeds one; otherwise apply the uniform cut. -/
noncomputable def lrRule (n : ℕ) (m0 m1 : Fin n → ℝ) (v : ℝ≥0) : ObservationRecord n → ℝ :=
  {x | 1 < recordLR n m0 m1 v x}.indicator 1
```

```lean
/-- **Corollary `n:decisionloss`, tagged measurements.** Under `N ≥ 1` independent Gaussian class-tagged
measurements in `ℝ^m` with covariance `τ² I` and means `μ₀ ≠ μ₁` (separation `d = μ₁ - μ₀ ≠ 0`), the
likelihood-ratio rule has average loss `R_tag ≤ ½ max(b, c) exp(-N ‖d‖²/(8 τ²))`, `‖d‖² = ∑ₜ (μ₁ₜ - μ₀ₜ)²`. -/
theorem decision_tag_loss_lr (b c : ℝ) (hb : 0 < b) (N m : ℕ) (hN : 0 < N)
    (μ0 μ1 : Fin m → ℝ) (hd : μ0 ≠ μ1) (τ2 : ℝ≥0) (hτ : τ2 ≠ 0) :
    decisionLoss b c (gaussianRecordLaw (N * m) (tagMean N m μ0) τ2)
        (gaussianRecordLaw (N * m) (tagMean N m μ1) τ2)
        (lrRule (N * m) (tagMean N m μ0) (tagMean N m μ1) τ2) ≤
      max b c / 2 * Real.exp (-((N : ℝ) * ∑ t, (μ1 t - μ0 t) ^ 2) / (8 * τ2)) := by
```

```lean
/-- **Corollary `n:decisionloss`, tagged measurements, in the paper's notation.** For means
`μ₀ ≠ μ₁ ∈ ℝ^m` (Euclidean), the likelihood-ratio rule from `N ≥ 1` measurements with covariance `τ² I` has
`R_tag ≤ ½ max(b, c) exp(-N ‖μ₁ - μ₀‖²/(8 τ²))`. -/
theorem decision_tag_loss_lr_norm (b c : ℝ) (hb : 0 < b) (N m : ℕ) (hN : 0 < N)
    (μ0 μ1 : EuclideanSpace ℝ (Fin m)) (hd : μ0 ≠ μ1) (τ2 : ℝ≥0) (hτ : τ2 ≠ 0) :
    decisionLoss b c (gaussianRecordLaw (N * m) (tagMean N m fun t => μ0 t) τ2)
        (gaussianRecordLaw (N * m) (tagMean N m fun t => μ1 t) τ2)
        (lrRule (N * m) (tagMean N m fun t => μ0 t) (tagMean N m fun t => μ1 t) τ2) ≤
      max b c / 2 * Real.exp (-((N : ℝ) * ‖μ1 - μ0‖ ^ 2) / (8 * τ2)) := by
```


## Differences and modelling choices

Proposition `n:interv`:

1. Part (i) ("the set of safe actions is identified") has no Lean statement here.
2. Part (ii), `interv_rule_same`: "observations depend on the population only through its flow map" is built into
   the types (`law : Flow → Measure Ω`, the observation law of a population `A` is `law (F A)`). With that modelling
   the statement is true by rewriting `F A = F B`; it has no mathematical content beyond the modelling, as in the
   paper. "Safe in one, unsafe in the other" does not appear because it is not needed. `act` is not required to be
   measurable or `[0, 1]`-valued (the equality holds regardless). The extra conjunct `tvDist … = 0` is not in the
   paper.
3. Part (iii), `interv_rule_tv`: a rule is a measurable `act : Ω → ℝ` with `0 ≤ act ≤ 1`, the probability of taking
   the action given the observation; `p = ∫ act dP_safe`. `δ` is any real with `TV ≤ δ`. This is the paper's
   statement for arbitrary observation spaces. The hypothesis `hδ` is the paper's premise, not a proof step.

Corollary `n:decisionloss`:

4. Two actions only. `decisionLoss b c P0 P1 φ = (b ∫φ dP0 + c (1 - ∫φ dP1))/2`, where `φ(x) ∈ [0, 1]` is the
   probability of halting the largest class and the complement is the uniform cut. Halting in economy 0 costs `b`,
   the uniform cut in economy 1 costs `c`, the other two cells cost `0`. A rule with a third action is not covered.
   "Every decision rule" in the paper is read as every (randomized) rule choosing between these two actions.
5. `P0, P1` are arbitrary probability measures on an arbitrary measurable space. They are not tied to the hard pair
   of Proposition `n:target`; the Lean statement is more general there, and the link to the price-record laws of the
   hard pair is not made in this file.
6. `[1 - √(KL/2)]₊` is `pinskerOverlap (klDiv P0 P1)`, defined as `0` when the divergence is `⊤`. Direction
   `KL(P₀ ‖ P₁)` as in the paper. Constants `min(b, c)/2` match.
7. Record length, `decision_record_length_kl`: `T` is a real number; the exponent is `4 * K - 2` with `K : ℕ`
   (truncated subtraction: for `K = 0` it is `0`; for `K ≥ 1` it is the paper's `4K - 2`). Extra hypothesis
   `0 < C * Δ ^ (4 * K - 2)` (needed to divide; implicit in the paper). `hkl` is the paper's premise "Under prices
   with `KL ≤ C T Δ^(4K-2)`"; it is not proved here for any price record. The bound `2(1 - 2ε)²/(C Δ^(4K-2))`
   matches. No instance theorem shows `hkl` and `hR` jointly satisfiable; they are (any pair with
   `TV ≥ 1 - 2ε` and finite divergence), and the conclusion is a necessary condition, so nothing is vacuous.
8. Tagged measurements, `decision_tag_loss_lr`: `N` vectors in `ℝ^m` with covariance `τ² I` are represented as
   `N * m` independent real coordinates with variance `τ2 : ℝ≥0` (`τ2` is `τ²`, `τ2 ≠ 0`), means `tagMean N m μ`
   (coordinate `(n, t)` has mean `μ t`). `gaussianRecordLaw` is the product of `gaussianReal (mean i) v`
   (`CurrentProofs/GaussianRecords.lean`). The likelihood-ratio rule halts exactly when `recordLR > 1`, i.e. threshold
   one whatever `b, c` (equal priors, no weighting by the losses); `recordLR` is shown to be `dP₁/dP₀`
   (`recordLR_is_likelihood_ratio`, from `CurrentMM.p1_record_withDensity`). Hypotheses: `0 < b` (no sign
   condition on `c`; the paper has `c > 0`), `0 < N`, `μ0 ≠ μ1` (the paper's `d ≠ 0`). The constant
   `½ max(b, c) exp(-N‖d‖²/(8τ²))` matches; `decision_tag_loss_lr_norm` restates it with the Euclidean norm.
9. The header sentence "nothing is assumed" is accurate for the probability inputs (Pinsker, Gaussian tail, the
   test-function bound). It does not mean the divergence budget of item 7 is derived.

## Problems found

None that makes a theorem false, vacuous or circular. Points to keep in the register: part (i) of `n:interv` is not
formalized; `interv_rule_same` is a restatement of the modelling assumption.

## What remains open

* Proposition `n:interv` (i).
* The connection of `P0, P1` in the corollary to the price-record laws of the hard pair, and the bound
  `KL ≤ C T Δ^(4K-2)` for them, are outside this file.

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52bAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52b.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 14 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision52b.lean` is listed in
`PublicationRevision52bAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision52b.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision52b.lean
```

Result of the grep: 8 hits (lines 9 and 38-45), all the substring "unsafe" inside the identifiers `p_unsafe`,
`P_unsafe`, `Punsafe` (the observation law of the population where the action is unsafe, in `interv_rule_tv` and its
docstring). With `grep -nwE` (whole words) there is no match. There is no `unsafe` declaration modifier and no other
flagged keyword.

## Update (2 December 2026)

Part (i) of Proposition `n:interv` is now `PublicationRevision57.interv_i_identified` (see
`PublicationRevision57_CORRESPONDENCE.md`); the registers cite it with parts (ii) and (iii) of this file.
