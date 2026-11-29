# Plan to close the remaining Lean obligations

Written 28 November 2026 against `main` at `aa8fc902` (local and GitHub identical).

## Where things stand

- Lean project: `research_extension/current_manuscript_lean_20261008`, Lean 4.34.1, Mathlib `d13f23b7`.
- 1,454 named declarations pass the strict build and axiom audit: no `sorry`, no `admit`, no custom `axiom`,
  only `propext`, `Classical.choice`, `Quot.sound`.
- Paper 1 claims register (`tab:claims`, Online Supplement): 23 main-text results, 5 fully in Lean, 18 partly,
  none on paper only.
- The receipt still reports `full_manuscript_formalization_complete: false`, with three named boundaries
  (S13, S20, S21). **These three belong to the JF manuscript** (`paper/Machine_Markets_JF_Submission.tex`:
  `thm:m5_kreiss_solvency`, `thm:ia_nonconvex_duality`, `thm:ia_minimax_lecam`), not to Paper 1. They are
  included here because the receipt flag covers both.

"Done" for an item means: its claims-register row has `---` under *Lean hypotheses* and *none* under
*On paper only*; the declarations are imported by `CurrentProofs.lean` and pass `AxiomAudit.lean`;
`lean_statements.py` elaborates every newly cited name; and the JEDC audit runner gains one check for it.

## What Mathlib (pinned commit) already gives us

| Needed | In Mathlib? | Where |
|---|---|---|
| Sion's minimax theorem | **Yes** | `Topology/Sion.lean` (`Sion.exists_isSaddlePointOn`), convex sets in a TVS, one compact |
| Central limit theorem | **i.i.d. only** | `Probability/CentralLimitTheorem.lean`; no dependent or stationary CLT |
| KL divergence, chain rule, data processing | **Yes** | `InformationTheory/KullbackLeibler/{Basic,ChainRule,DataProcessing}.lean` |
| Pinsker | No, but the project has `p1_set_pinsker`, `p1_binary_pinsker` | `CurrentProofs/Paper1Pinsker.lean` |
| Sub-Gaussian tails, Hoeffding | **Yes** | `Probability/Moments/SubGaussian.lean` (`measure_sum_ge_le_of_iIndepFun`) |
| Strong law | i.i.d. only | `Probability/StrongLaw.lean` |
| Taylor with remainder | **Yes** | `Analysis/Calculus/Taylor.lean` |
| Implicit function theorem | **Yes** | `Analysis/Calculus/Implicit.lean`, `ImplicitContDiff.lean` |
| Gaussian measures, characteristic functions | **Yes** | `Probability/Distributions/Gaussian/*` |
| Ergodic theorem (Birkhoff) | **No** | `Dynamics/Ergodic/` has definitions only |
| Spectral density, Toeplitz forms, Szegő, Whittle | **No** | nothing |
| Hanson–Wright (quadratic forms of Gaussians) | **No** | |

The two large gaps are **stationary time-series theory** (spectral densities, Whittle limits, dependent CLT)
and **quantitative root perturbation** (Prony stability). Everything else is assembly on top of what exists.

## Guiding decision: prove the finite-record statement, reach the limit algebraically

Most "paper-only" steps are a passage $M, T \to \infty$ to the Whittle spectral integral. Building general
ergodic theory in Lean is a multi-month project with little payoff here. Our records are finite-order
Gaussian ARMA processes (the $K$-group feedback model has a rational transfer function), and for those the
limit can be reached without ergodic theory:

1. By Theorem `n:dual` (already in Lean), the KL divergence of two $T$-records is half the cumulative excess
   one-step forecast MSE over the innovation variance.
2. For a finite-order stable ARMA, the one-step forecast error converges **geometrically** to its stationary
   value (Riccati / innovations-algorithm convergence). That is finite-dimensional linear algebra.
3. A Cesàro step gives the per-observation limit; a residue computation on the rational spectrum identifies it
   with the Whittle integral.

Expected divergences need no ergodicity at all. Ergodicity only enters where the paper uses *empirical*
averages (sample autocovariances), and there a non-asymptotic concentration bound is both easier and
stronger. **Where a paper statement is asymptotic but its use is a rate, we propose to state and prove the
finite-record bound and keep the limit as a corollary.** Each such change is flagged *[author decision]*
below, since it changes the paper's wording.

## Workstreams

Sizes are rough Lean line counts plus difficulty (S < 500 lines, M 500–2,000, L 2,000–6,000, XL research).

### W1. Gaussian-experiment library (discharges passed-through inputs) — S/M

Covers `n:sep`, `n:dual`, `n:paradox`, `cor:decisionloss` and the Gaussian parts of `n:questions`, `n:pilot`.

- `gaussian_klDiv`: closed form of $\mathrm{KL}(\mathcal N(m_1,s_1^2)\,\|\,\mathcal N(m_2,s_2^2))$ from
  `gaussianReal` densities; multivariate version with equal covariance (shift experiments).
- Record-level chain rule: apply Mathlib's KL chain rule to an AR-type Markov record, giving the
  "one-step divergence + chain rule" hypothesis of `n:dual` as a theorem.
- Total-variation Pinsker: TV $= \sup_A |P(A)-Q(A)|$ plus `p1_set_pinsker` ⇒ $\mathrm{TV} \le \sqrt{\mathrm{KL}/2}$.
- Gaussian tail and Gaussian-shift power envelope (Neyman–Pearson for a Gaussian location family,
  power $= \Phi(\Phi^{-1}(\alpha) + d)$), from `gaussianReal` and the sub-Gaussian file.
- Then rewrite the four theorems to call these instead of taking them as hypotheses.

### W2. Fold Taylor expansion — `thm:fragility` — S

- Hypothesis today: two-sided quadratic bounds on $\lambda_{\rm crit}-\lambda$ in $D-D_{\rm crit}$ and a bound on $F_D$.
- Prove them from $F_D = 0$, $F_{DD} > 0$ at the fold and a $C^3$ bound on a compact neighbourhood, using
  `taylor_mean_remainder_lagrange` and the implicit function theorem for $\lambda(D)$.
- Unconditional $F_{DD}>0$ is already proved, so this closes the theorem.

### W3. Small assemblies — `n:pilot`, `n:suff` — S

- `n:pilot` (ii)–(iii): two-sample $(N_0, N_1)$ union bound, `measure_union_le` over the two record
  families plus W1 Gaussian tails. Part (iv) (passive rate) waits for W6.
- `n:suff`: uniqueness under a continuous filtration. Pathwise and $T$-horizon invariance are already
  proved. Either (a) prove it with Mathlib filtrations and conditional expectation (the argument is an
  induction over dates once the filtration is generated by the public record), or
  (b) *[author decision]* restrict the statement to the discrete-date filtration the model actually uses.
  Recommend (a); it is M at most.

### W4. Finite-dimensional Sion — `n:questions` — M

- Paper uses Sion over infinite weak*-compact spaces of Radon measures. Mathlib's Sion needs convex sets
  in a topological vector space, which `FiniteMeasure` is not.
- Route: the objective depends on the measure only through finitely many taps (moments). Map each admissible
  measure to its moment vector in $\mathbb R^m$; the image is a compact convex set (closure of the
  finite-atomic moment set, by Carathéodory). Apply `Sion.exists_isSaddlePointOn` in $\mathbb R^m$ and pull
  back. This also explains the "finite populations" hypothesis currently in the register.
- Deliverables: `moment_image_convex`, `moment_image_compact`, `questions_minimax`.

### W5. Quantitative Prony stability — `n:passiveupper` (ii), `n:eqcut` (iv), and S21 groundwork — M/L

- Need: on a compact class with $\gamma$-separated rates and weights bounded below, the map from the first
  $2K$ taps to (rates, weights) is Lipschitz with an explicit constant.
- Steps: (1) simple-root perturbation for a monic polynomial with root separation $\gamma$:
  $|\hat r - r| \le C(\gamma, K)\,\|\Delta p\|$, by a Rouché-free argument (mean value on $p$ with
  $|p'(r)| \ge \gamma^{K-1}$ and a disc-counting bound); (2) Hankel solve for the Prony polynomial with an
  explicit inverse bound (the confluent Vandermonde inverse rows are already in Lean); (3) weights by
  Vandermonde solve at the *estimated* poles, with the pole error from (1).
- Step (3) is exactly the "estimated-pole errors" missing in S21, so W5 is on the critical path for W9.

### W6. Stationary Gaussian ARMA library — `n:passiveupper` (i), `n:cost`, `n:separation`, `n:thm_eqreduced`, `n:target` — L

- Autocovariance of the stable closed loop: geometric decay $|\gamma(h)| \le C\rho^h$ from the impulse response
  (largely present), and Toeplitz eigenvalue floor from the spectral floor lemmas already proved
  (`p1_spectral_floor_*`).
- Concentration of sample autocovariances. Stage 1: Chebyshev with an exact fourth-moment (Isserlis)
  variance bound, giving the $\epsilon$-rate with a $1/\delta$ dependence. Stage 2 (optional): Hanson–Wright
  for Gaussian quadratic forms, giving $\log(1/\delta)$. Stage 1 suffices if the paper's record lengths
  are stated for fixed confidence *[author decision on which form to print]*.
- Long-autoregression (Berk) coefficient error: Toeplitz floor + autocovariance error ⇒ coefficient error.
  This replaces the "coefficient-error bound" hypothesis of `n:passiveupper`.
- Whittle limit by the algebraic route above: geometric Riccati convergence ⇒ Cesàro ⇒ rational-spectrum
  residue identity. Delivers the $M, T \to \infty$ step for `n:cost` and, by reuse, for
  `n:separation`, `n:thm_eqreduced` (inherits from `n:cost`) and `n:target`.

### W7. Dependent-record CLT — `n:disc` — M or L

- The paper uses a mixing CLT for a stationary record (Prop. `prop:tagged`). Mathlib has only the i.i.d. CLT.
- Option A (recommended, *[author decision]*): what `n:disc` needs downstream is a rate, so replace the
  CLT step by the W6 concentration bound. M.
- Option B: if asymptotic normality is itself a claim, prove a CLT for $m$-dependent sequences by blocking
  (Bernstein big/small blocks, reduce to Mathlib's i.i.d. CLT plus Lévy continuity), then approximate the
  geometrically mixing ARMA record by $m$-dependent truncations. L.

### W8. S20 numerical certificate inside the kernel — M

- Today: 1,800-interval outward-rounded `Decimal` sweep checked in Python.
- Plan: export the certificate as rational interval endpoints and bounds; write a small verified interval
  evaluator for the specific closed-form expression (polynomials and $\exp$/$\log$ bounds via Taylor
  enclosures already in Mathlib); check each interval with `decide`/`norm_num` by kernel reduction.
  **`native_decide` is not allowed**: it adds `Lean.ofReduceBool` and would break the strict axiom audit.
- If kernel reduction over 1,800 intervals is too slow, first prove a Lipschitz/monotonicity bound that
  cuts the sweep to a few dozen intervals, then certify those.

### W9. S21 uniform parameter-blind Prony guarantee — XL (research)

- The coverage file is explicit that this result is **unproved on paper too** (`thm:ia_minimax_lecam`):
  the current proof perturbs Vandermonde coefficients at the *true* $\eta_1, \eta_2$.
- Step 1 is mathematics, not Lean: write the uniform finite-sample proof for the blind estimator, using
  W5's pole-error bound and W6's concentration of the moment estimates.
- Step 2: formalize, reusing W5/W6. Until Step 1 exists the paper should keep the statement as conditional
  or label it a conjecture *[author decision]*.

### W10. S13 Spijker factor — L or reformulate

- `KreissResolvent.lean` takes $\|J^n\| \le e\, n\, \mathcal K(J)$ as hypothesis `hSpijker`.
- Option A: formalize Spijker's lemma (arc length of the image of the unit circle under a degree-$n$ rational
  function is at most $2\pi n$) and the Kreiss argument on top. Arc-length of rational curves is not in
  Mathlib; this is L and self-contained, good as a standalone Mathlib contribution.
- Option B (*[author decision]*): prove the elementary horizon-dependent bound
  $\|J^t\| \le e\,(t+1)\,\mathcal K(J)$ from the Cauchy integral on the circle of radius $1 + 1/(t+1)$
  (Mathlib has the Cauchy integral formula), and state the JF theorem with $\min\{e(t+1), e\,n\}$ where the
  $e\,n$ branch is cited. Removes the hypothesis from every finite-horizon use. M.

## Phases and order

| Phase | Items | Unblocks | Size |
|---|---|---|---|
| 0 | Ticket every obligation in `MANUSCRIPT_COVERAGE.json` and the claims register; add a failing audit check per item; refresh the stale receipt hash | tracking | S |
| 1 — quick wins | W1, W2, W3 (`n:pilot` (ii)–(iii), `n:suff`) | `n:sep`, `n:dual`, `n:paradox`, `cor:decisionloss`, `thm:fragility`, `n:suff` fully in Lean | M total |
| 2 — finite-dimensional core | W4, W5, W8 | `n:questions`, `n:eqcut`, `n:passiveupper` (ii), S20 | M–L |
| 3 — time series | W6, W7 (option A) | `n:passiveupper` (i), `n:cost`, `n:separation`, `n:thm_eqreduced`, `n:target`, `n:disc`, `n:pilot` (iv) | L |
| 4 — research | W9, W10 | S21, S13; receipt flag `full_manuscript_formalization_complete: true` | XL / L |

After Phase 1, Paper 1 moves from 5 to about 11 fully formalized results; after Phase 3, all 23, if the
*[author decision]* reformulations are accepted. Phase 4 is needed only for the JF manuscript and the
receipt flag.

## Decisions the authors need to make before Phase 3

1. State the Whittle-limit results as finite-record bounds with the limit as a corollary (W6)?
2. Print record lengths with the Chebyshev ($1/\delta$) or Hanson–Wright ($\log 1/\delta$) dependence (W6)?
3. Replace the stationary CLT in `n:disc` by a concentration bound (W7 option A)?
4. Keep S21 as a theorem only once a paper proof exists; label it conditional until then (W9)?
5. Spijker: formalize it, or use the elementary horizon-dependent Kreiss bound (W10)?

## Risks

- Kernel-reduction speed for W8; mitigated by cutting the sweep first.
- W6 is the largest single piece; the algebraic route avoids ergodic theory but needs care with the
  rational-spectrum residue identity. Build it as its own module (`Paper1StationaryARMA.lean`) so it can be
  tested apart from the paper theorems.
- W9 may change the statement of S21 once the paper proof is written.
- Every new cited name must be added to `lean_statements.py`'s scan and the claims register in the same
  commit, or audit check 67 fails.
