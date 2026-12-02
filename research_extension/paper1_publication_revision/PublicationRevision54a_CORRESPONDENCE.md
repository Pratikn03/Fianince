# PublicationRevision54a.lean: correspondence note

Subject: the testing inputs of Theorem S9.4 (`n:paradox`) and of main-text Theorem 7.7 (`n:crowding`), which the
paper's claims register lists as hypotheses of the Lean statements. Namespace `Paper1Revision54`.
`Phi`, `stdPDF`, `zq`, `P1`, `P2`, `T2` are the definitions of revisions 42a/42
(`Phi = cdf (gaussianReal 0 1)`, `stdPDF = gaussianPDFReal 0 1`, `zq α` a solution of `Phi x = 1 - α`,
`P1 α s = Phi (s - zq α)`, `P2 α s = Phi (s - zq (α/2)) + Phi (-s - zq (α/2))`).

## Paper statements (quoted)

Online Supplement, Theorem S9.4, the sentence on the Pinsker envelope:

> Every level-$\alpha$ test satisfies the Pinsker envelope $P_{\mathrm{d}}(J) - \alpha \le \sqrt{J/2}$, which part (i) uses.

Proof of Theorem S9.4, last paragraph:

> *The Gaussian test.* In the limiting Gaussian experiment, let the null be a linear subspace and the alternative lie at distance $t$ from it. Assume a unit normal direction is known and every alternative has positive projection $t$ along it. Rejecting when that projection exceeds $z_\alpha=\Phi^{-1}(1-\alpha)$ has level $\alpha$ and power $\Phi(t-z_\alpha)$, and $J = t^2/2$. As a function of $t = \sqrt{2J}$ the power is convex on $[0, z_\alpha]$, so it lies above its tangent at zero: $P_{\mathrm{d}}(J) - \alpha \ge \phi(z_\alpha)\sqrt{2J}$ for $J \le z_\alpha^2/2$, and it is increasing beyond. The two bounds on $(\delta^*)^{n-2}$ in (i) and (ii), and the comparisons of costs behind them, are checked in Lean 4 for every exponent $n \ge 2$ (Table S-newlean); Pinsker's inequality, unbiasedness and the power envelope enter there as hypotheses, and the rates in (iii) follow from the two bounds.

Remark after Theorem S9.4:

> In a Gaussian shift experiment along a known normal direction, a one-sided test satisfies (ii) with $\beta = \sqrt{2}\phi(z_\alpha)$ and $\bar{J} = z_\alpha^2 / 2$ (Main Appendix), whereas an unknown sign requires a composite-null GLRT ($P_{\mathrm{d}}(J) - \alpha = c_2 J + O(J^2)$) that slows crowding to $\delta_N^* \asymp N^{-1/(n-1)}$.

Theorem S9.5(ii), the two-sided hypothesis: "If the test is instead two-sided, with
$P_{\mathrm{d}}(J) - \alpha \ge \beta_2 \min\{J, \bar J\}$ and $L\beta_2 \bar J > k\delta_0^2$ ...".

Claims register:

> (claims register, `tab:claims`) Thm. 7.7 (i)--(ii) (Thm. S9.4) | distortion comparisons and the bounds on the optimal spacing | Pinsker; unbiasedness; the power envelope | those inputs
> (Table of Lean results) Theorem S9.4 | distortion comparisons (`compare_zero`, `compare_double`); two-sided bound on the optimal spacing (`paradox_upper`, `paradox_lower`) | Pinsker's inequality, ... (taken as hypotheses)

## Lean statements (verbatim)

Definitions of the power functions of `J`:

```lean
noncomputable def Pd1 (α J : ℝ) : ℝ := P1 α (Real.sqrt (2 * J))

noncomputable def Pd2 (α J : ℝ) : ℝ := P2 α (Real.sqrt (2 * J))

noncomputable def beta2 (α : ℝ) : ℝ :=
  2 * zq (α / 2) * stdPDF (zq (α / 2)) / (1 + 2 * zq (α / 2) ^ 2)

noncomputable def Jbar2 (α : ℝ) : ℝ := zq (α / 2) ^ 2 / 2
```

The Pinsker envelope for an arbitrary level-α test on an arbitrary measurable space, and for every test of the
Gaussian shift experiment:

```lean
theorem pinsker_envelope {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] {A : Set Ω} (hA : MeasurableSet A)
    {α J : ℝ} (hlevel : P0.real A ≤ α) (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) :
    P1.real A - α ≤ Real.sqrt (J / 2)

theorem gaussian_level_test_envelope {A : Set ℝ} (hA : MeasurableSet A) {α J : ℝ} (hJ : 0 ≤ J)
    (hlevel : (gaussianReal 0 1).real A ≤ α) :
    (gaussianReal (Real.sqrt (2 * J)) 1).real A - α ≤ Real.sqrt (J / 2)
```

The two summary theorems (one-sided and two-sided Gaussian tests):

```lean
theorem item1_oneSided {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    (gaussianReal 0 1).real (Ioi (zq α)) = α ∧
    (∀ J, 0 ≤ J → (gaussianReal (Real.sqrt (2 * J)) 1).real (Ioi (zq α)) = Pd1 α J ∧
      klDiv (gaussianReal (Real.sqrt (2 * J)) 1) (gaussianReal 0 1) = ENNReal.ofReal J) ∧
    Continuous (Pd1 α) ∧ Pd1 α 0 = α ∧ (∀ J, α ≤ Pd1 α J) ∧ Monotone (Pd1 α) ∧
    (∀ J, Pd1 α J - α ≤ Real.sqrt (J / 2)) ∧
    (∀ J, Real.sqrt 2 * stdPDF (zq α) * min (Real.sqrt J) (Real.sqrt (zq α ^ 2 / 2)) ≤
      Pd1 α J - α)

theorem item1_twoSided {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (gaussianReal 0 1).real {x : ℝ | zq (α / 2) < |x|} = α ∧
    (∀ J, (gaussianReal (Real.sqrt (2 * J)) 1).real {x : ℝ | zq (α / 2) < |x|} = Pd2 α J) ∧
    Continuous (Pd2 α) ∧ Pd2 α 0 = α ∧ (∀ J, α ≤ Pd2 α J) ∧ Monotone (Pd2 α) ∧
    (∀ J, Pd2 α J - α ≤ Real.sqrt (J / 2)) ∧
    0 < beta2 α ∧ 0 < Jbar2 α ∧ (∀ J, 0 ≤ J → beta2 α * min J (Jbar2 α) ≤ Pd2 α J - α)
```

Convexity, and the projection test in a finite-dimensional Gaussian shift experiment
(`shiftedGaussian m = (stdGaussian E).map (· + m)`, `E` a finite-dimensional real inner product space):

```lean
theorem oneSided_power_convex (z : ℝ) :
    ConvexOn ℝ (Icc 0 z) (fun t => Phi (t - z))

theorem projection_law (m u : E) (hu : ‖u‖ = 1) :
    (shiftedGaussian m).map (fun y => inner ℝ u y) = gaussianReal (inner ℝ u m) 1

theorem projection_oneSided_size (H : Submodule ℝ E) {u : E} (hu : ‖u‖ = 1) (huH : u ∈ Hᗮ)
    {m : E} (hm : m ∈ H) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ Ioi (zq α)} = α

theorem projection_oneSided_power {u m : E} (hu : ‖u‖ = 1) (α : ℝ) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ Ioi (zq α)} = P1 α (inner ℝ u m)

theorem projection_twoSided_size (H : Submodule ℝ E) {u : E} (hu : ‖u‖ = 1) (huH : u ∈ Hᗮ)
    {m : E} (hm : m ∈ H) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ {x : ℝ | zq (α / 2) < |x|}} = α

theorem projection_twoSided_power {u m : E} (hu : ‖u‖ = 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ {x : ℝ | zq (α / 2) < |x|}} =
      P2 α (inner ℝ u m)
```

## Differences from the paper

1. **Pinsker envelope.** The paper states it for "every level-α test" of the model's experiment. Lean
   (`pinsker_envelope`) proves it for a non-randomized test (a measurable rejection region `A` with `P₀(A) ≤ α`) of
   any pair of probability measures with `KL(P₁ ‖ P₀) ≤ J`. Randomized tests `φ : Ω → [0,1]` are not covered by
   `pinsker_envelope` itself; for the Gaussian shift experiment they are covered indirectly, because 54b shows that
   every randomized level-α test has power at most `Pd1 α J`, and `oneSided_pinsker` bounds `Pd1`.
2. **"The limiting Gaussian experiment".** Lean works in the Gaussian shift experiment itself: observation
   `Y = m + Z` with `Z` standard Gaussian on a finite-dimensional inner product space, null a linear subspace `H`,
   `u ∈ Hᗮ` a unit normal. That the price-record experiment of the model converges to this experiment (local
   asymptotic normality) is NOT formalized; `J = cNδⁿ` is a model primitive in both the paper and Lean.
3. **Size.** The paper says the one-sided test "has level α"; Lean proves exact size α at every null point
   (`projection_oneSided_size`), for `0 < α < 1`.
4. **Power envelope.** The paper states `P_d(J) - α ≥ φ(z_α)√(2J)` for `J ≤ z_α²/2` "and it is increasing beyond".
   Lean (`oneSided_power_envelope`, inside `item1_oneSided`) states the combined form used by S9.4(ii),
   `√2 φ(z_α) · min(√J, √(z_α²/2)) ≤ P_d(J) - α`, for every real `J` (negative `J` is harmless since `√J = 0`),
   with `0 < α < 1/2`. Monotonicity is `Pd1_mono`. Convexity of `t ↦ Φ(t - z)` on `[0, z]` is `oneSided_power_convex`.
5. **Two-sided test.** The paper writes `P_d(J) - α = c₂J + O(J²)` (remark) and assumes the envelope
   `P_d(J) - α ≥ β₂ min{J, J̄}` in S9.5(ii) without naming constants. Lean proves the envelope with explicit
   constants `β₂ = 2wφ(w)/(1 + 2w²)`, `J̄₂ = w²/2`, `w = z_{α/2}` (`twoSided_power_envelope`). These constants are a
   Lean choice; the paper's `c₂ = 2wφ(w)` (revision 42, `c2`) is the exact slope at zero, and `β₂ < c₂`. The
   expansion `c₂J + O(J²)` itself is not restated here (revision 42 has the asymptotic statements).
6. **Unbiasedness** is proved as `α ≤ Pd1 α J` and `α ≤ Pd2 α J` for all `J` (the paper's "`P_d(J) ≥ α`").

## What remains open

* The reduction of the model's price-record experiment to the Gaussian shift experiment (the word "limiting").
* A Pinsker envelope stated directly for randomized tests on a general space (not needed for the Gaussian results).

## Compilation record (2 December 2026)

Commands run in `research_extension/paper1_publication_revision/` (`check.sh` compiles one file with
`-DwarningAsError=true` against the olean chain). `PublicationRevision54a.lean` itself was compiled by the agent that wrote it (its olean,
`/home/claude/leanbuild/olean/PublicationRevision54a.olean`, was present and is what the Axioms file imports); it was not
recompiled in this session. 

```
/home/claude/leanbuild/check.sh PublicationRevision54aAxioms.lean   # exit 0
```

The Axioms file runs `#print axioms` on each of the 42 theorems of the file; every output line reads
`depends on axioms: [propext, Classical.choice, Quot.sound]` (42 lines). No `sorry`, `admit`, `axiom`,
`native_decide` or `set_option` occurs in the file.
