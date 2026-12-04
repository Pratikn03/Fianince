# PublicationRevision68.lean: correspondence note

Subject: Online Supplement, Theorem S10.1(iv) (`thm:questions`) and Section S18, equation (14) (`eq:exactdual`):
the minimax exchange both proofs use. Namespace `Paper1Revision68`. The file imports Mathlib only
(`Mathlib.Topology.Sion` and four files on convexity and norms).

## Paper statement (quoted)

Online Supplement, proof of Theorem S10.1(iv) (`Paper1_JEDC_online_supplement.tex`):

> The set $\mathcal M(\bar r,\bar W)^2$ is convex and weak-$*$ compact, $\Lambda$ is affine and weak-$*$ continuous
> in $\mu$ (as $h$ is continuous) and convex and continuous in $c$, so Sion's minimax theorem gives
> $\omega_L(\delta)=\inf_c\sup_\mu\Lambda(\mu,c)$.

The registers listed this step as proved on paper only ("topological Sion minimax over infinite weak*-compact
Radon measure spaces").

## Lean statements (verbatim)

```lean
theorem exists_maximin_ge {X : Set E} (ne_X : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X)
    (Λ : E → F → ℝ)
    (hcont_x : ∀ c, ContinuousOn (fun x => Λ x c) X)
    (hconc_x : ∀ c, ConcaveOn ℝ X (fun x => Λ x c))
    (hcont_c : ∀ x ∈ X, Continuous (fun c => Λ x c))
    (hconv_c : ∀ x ∈ X, ConvexOn ℝ univ (fun c => Λ x c)) :
    ∃ x ∈ X, ∀ d : ℝ, (∀ c, ∃ y ∈ X, d ≤ Λ y c) → ∀ c, d ≤ Λ x c

theorem norm_constraint_duality {X : Set E} (cX : Convex ℝ X) (kX : IsCompact X)
    (obj : E → ℝ) (pair : E → F → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hobj_cont : ContinuousOn obj X) (hobj_conc : ConcaveOn ℝ X obj)
    (hpair_cont_x : ∀ c, ContinuousOn (fun x => pair x c) X)
    (hpair_conv_x : ∀ c, ConvexOn ℝ X (fun x => pair x c))
    (hpair_cont_c : ∀ x ∈ X, Continuous (fun c => pair x c))
    (hpair_conc_c : ∀ x ∈ X, ConcaveOn ℝ univ (fun c => pair x c))
    (hpair_hom : ∀ x ∈ X, ∀ (s : ℝ) (c : F), 0 ≤ s → pair x (s • c) = s * pair x c)
    {x₀ : E} (hx₀ : x₀ ∈ X) (hfeas₀ : ∀ c, pair x₀ c ≤ δ * ‖c‖) :
    ∃ x ∈ X, (∀ c, pair x c ≤ δ * ‖c‖) ∧
      ∀ d : ℝ, (∀ c, ∃ y ∈ X, d ≤ obj y - pair y c + δ * ‖c‖) → d ≤ obj x
```

## Correspondence

| Paper | Lean |
|---|---|
| the compact convex set of pairs of measures | `X`, a compact convex set in a topological vector space `E` |
| the coefficient vector $c$ | a point of the normed space `F` |
| $\Lambda(\mu,c)$, affine and continuous in $\mu$, convex and continuous in $c$ | `Λ x c`, with `hcont_x`, `hconc_x`, `hcont_c`, `hconv_c` |
| $\sup_\mu\inf_c\Lambda\ge\inf_c\sup_\mu\Lambda$, with the supremum attained | `exists_maximin_ge` |
| the answer $F_g(M_1)-F_g(M_0)$ | `obj x` |
| $\langle c,k_{0:L}(M_1)-k_{0:L}(M_0)\rangle$ | `pair x c` |
| the constraint $\|\Delta k\|_2\le\delta$, written as $\langle c,\Delta k\rangle\le\delta\|c\|$ for all $c$ | `∀ c, pair x c ≤ δ * ‖c‖` |

## What is established

`exists_maximin_ge` is the inequality "max-min is at least min-max" with the outer maximum attained: there is one
point `x⋆` of `X` such that every number below `max_x Λ(x, c)` for every `c` is below `Λ(x⋆, c)` for every `c`.
`norm_constraint_duality` specializes it to `Λ(x, c) = obj x - pair x c + δ ‖c‖`: the point `x⋆` satisfies the
constraint, and its answer is at least every lower bound of the dual objective. Revision 69 applies it to measures.

## Proof

`exists_maximin_ge` applies Mathlib's `Sion.minimax'` to the extended-real function `-Λ` (lower semicontinuous
and quasiconvex in `x` on the compact convex set, upper semicontinuous and quasiconcave in `c`), then takes a
minimizer of the lower semicontinuous function `x ↦ sup_c (-Λ(x, c))` on the compact set. In
`norm_constraint_duality` the constraint is proved by scaling: if `pair x⋆ c > δ ‖c‖` for some `c`, then
`Λ(x⋆, s c)` decreases without bound in `s`, against the lower bound `obj x₀` given by a feasible point `x₀`.

## Hypotheses and scope

`X` is nonempty, compact and convex. `obj` is continuous and concave on `X`; `pair x c` is continuous and convex
in `x`, continuous, concave and positively homogeneous in `c`; `δ ≥ 0`; a feasible point `x₀` exists. In
Revision 69 all of these hold with `obj` and `pair` linear and `x₀ = 0`.

## What is not formalized

Nothing in this file is specific to measures; the application is Revision 69. The duality equality (14) of
Section S18 (signed measures of bounded total variation and coefficient sequences in `ℓ²`) is not derived here; the
Lean proof of Theorem 7.4 does not use (14).

## Axioms

`PublicationRevision68Axioms.lean` prints the axioms of two declarations. Each line lists only `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by` or `unsafe`, and compiles with warnings as errors.
