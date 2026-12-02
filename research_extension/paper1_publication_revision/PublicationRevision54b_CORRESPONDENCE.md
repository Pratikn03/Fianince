# PublicationRevision54b.lean: correspondence note

Subject: the Neyman–Pearson lemma and the optimality of the one-sided Gaussian test, used in the proof of
Proposition S11.2 (`prop:endogenous_supervisor`) (i). Namespace `Paper1Revision54`.

## Paper statements (quoted)

Proposition S11.2(i): "... where $\beta = \sqrt{2}\phi(z_\alpha)$ for a one-sided test along a known normal
direction, so $P_{\mathrm{d}}(\alpha, J_N^*) \to \alpha$ ...".

Proof of Proposition S11.2(i) (as quoted in the file header of `PublicationRevision54b.lean`):

> In the known-direction shift experiment, the Neyman–Pearson test rejects above $z_\alpha = \Phi^{-1}(1 - \alpha)$, giving $V_A(\delta) = k(\delta_0 - \delta)^2 + L \Phi(\sqrt{2cN\delta^n} - z_\alpha)$.

The claims register lists the Neyman–Pearson lemma among the inputs proved on paper only.

## Lean statements (verbatim)

```lean
noncomputable def npTest (p0 p1 : Ω → ℝ) (k : ℝ) : Ω → ℝ :=
  Set.indicator {x | k * p0 x < p1 x} (fun _ => 1)

theorem neyman_pearson (μ : Measure Ω) {p0 p1 : Ω → ℝ} (hp0m : Measurable p0)
    (hp1m : Measurable p1) (hp0 : ∀ x, 0 ≤ p0 x) (hp1 : ∀ x, 0 ≤ p1 x) (P0 P1 : Measure Ω)
    [IsFiniteMeasure P0] [IsFiniteMeasure P1]
    (hP0 : P0 = μ.withDensity fun x => ENNReal.ofReal (p0 x))
    (hP1 : P1 = μ.withDensity fun x => ENNReal.ofReal (p1 x)) {k : ℝ} (hk : 0 ≤ k)
    {φ : Ω → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hlevel : ∫ x, φ x ∂P0 ≤ ∫ x, npTest p0 p1 k x ∂P0) :
    ∫ x, φ x ∂P1 ≤ ∫ x, npTest p0 p1 k x ∂P1

theorem oneSided_most_powerful {α t : ℝ} (h0 : 0 < α) (h1 : α < 1) (ht : 0 < t) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hlevel : ∫ x, φ x ∂(gaussianReal 0 1) ≤ α) :
    ∫ x, φ x ∂(gaussianReal t 1) ≤ P1 α t

def levelPowers (α t : ℝ) : Set ℝ :=
  {p | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    ∫ x, φ x ∂(gaussianReal 0 1) ≤ α ∧ p = ∫ x, φ x ∂(gaussianReal t 1)}

theorem isGreatest_levelPowers {α t : ℝ} (h0 : 0 < α) (h1 : α < 1) (ht : 0 ≤ t) :
    IsGreatest (levelPowers α t) (P1 α t)

noncomputable def mpPower (α J : ℝ) : ℝ := sSup (levelPowers α (Real.sqrt (2 * J)))

theorem mpPower_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (J : ℝ) : mpPower α J = Pd1 α J

theorem mpPower_eq_fun {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : mpPower α = Pd1 α
```

## Differences from the paper

1. **Form of the lemma.** `neyman_pearson` is the sufficiency half of the Neyman–Pearson lemma: for densities
   `p₀, p₁` with respect to any measure `μ` and `k ≥ 0`, the likelihood-ratio test `1{p₁ > k p₀}` has power at least
   that of any measurable `φ : Ω → [0,1]` whose size is at most its own. Uniqueness (necessity) and randomization
   on the boundary `{p₁ = k p₀}` are not stated; neither is needed, since for Gaussian laws the boundary is null
   and the one-sided test attains size exactly α.
2. **The experiment.** One-dimensional Gaussian location experiment `N(0,1)` against `N(t,1)`, which is the law of
   the projection along the known direction (54a, `projection_law`). Lean proves that the one-sided test is most
   powerful against each simple alternative `t > 0` among all (randomized) tests of level α under the single null
   law `N(0,1)`; since the composite null of 54a (a linear subspace) gives the projection the law `N(0,1)` at every
   null point, the level constraint under the composite null implies it under `N(0,1)` for tests that depend on
   the projection. Optimality among tests that use the whole vector observation under the composite null is
   not stated separately.
3. **The identification the paper uses** ("the Neyman–Pearson test ... giving `Φ(√(2cNδⁿ) - z_α)`") is `mpPower_eq`:
   the supremum of level-α powers at divergence `J` is `Pd1 α J`, for `0 < α < 1` and every real `J`
   (`t = √(2J) ≥ 0`; at `t = 0` the maximum is α).
4. Range of α: Lean needs only `0 < α < 1`; the paper has `α ∈ (0, 1/2)`.

## What remains open

* Nothing for the use made in S11.2(i). Not formalized: uniqueness in Neyman–Pearson; a most-powerful statement
  for the two-sided test (the paper does not claim one; no uniformly most powerful two-sided test exists).

## Compilation record (2 December 2026)

Commands run in `research_extension/paper1_publication_revision/` (`check.sh` compiles one file with
`-DwarningAsError=true` against the olean chain). `PublicationRevision54b.lean` itself was compiled by the agent that wrote it (its olean,
`/home/claude/leanbuild/olean/PublicationRevision54b.olean`, was present and is what the Axioms file imports); it was not
recompiled in this session. 

```
/home/claude/leanbuild/check.sh PublicationRevision54bAxioms.lean   # exit 0
```

The Axioms file runs `#print axioms` on each of the 17 theorems of the file; every output line reads
`depends on axioms: [propext, Classical.choice, Quot.sound]` (17 lines). No `sorry`, `admit`, `axiom`,
`native_decide` or `set_option` occurs in the file.
