# Revision 91: correspondence note

General public signals and equality in law (12 December 2026). Covers main Theorems 4.1 (`n:suff`) and 4.2 (`n:ident`),
Supplement Theorem S2.1 (`thm:eqinv`), Proposition S2.2 (`prop:anylinear`) and Theorem S2.3 (`thm:merged`). Namespace
`Paper1Revision91`; files `PublicationRevision91a` to `91e` and `PublicationRevision91` (the final statements). Every
declaration compiles with `-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound`
(`PublicationRevision91Axioms.lean`, 133 theorems). The files were written with an AI tool; this note compares them with
the printed text and is not independent review.

## How the market is written

- `Primitives`: one space `Ω` with the value `v`, the fundamental path `F`, exogenous public variables with values in
  any type `E`, noise trades `z`, probe trades, and a private seed for each strategic player (randomized rules). The
  printed market has no probe: that is `probe = 0`.
- Rules are functions of what they may read: `X_t(v, H_{t-1})`, `P_t(H_{t-1}, Y_t)`,
  `S_t(p_0..p_t; F_0..F_t; e_0..e_t)`. They are otherwise arbitrary, and causality is not a separate hypothesis.
- `H_{t-1}` records price, total order flow, signal, `F` and `e` at each date before `t`. The main text lists prices,
  signals and exogenous variables; rules that ignore the order flow are a special case.
- `GroupMarket` and `LinearMarket` are the printed equations as conditions on paths. `groupMarket_iff` and
  `linearMarket_iff` prove that for every realization they have exactly one solution, a function of the kernel.
- `Invariance π S T` collects the conclusions: (1) equal price, order flow, insider trades, signal, aggregate flow,
  realized profit and inventory at every `t ≤ T`, for every profile and realization; (2) for every end date `T₀ ≤ T` and
  all payoffs, the same game (`SameGame`); (3) for random primitives and measurable rules, measurable observables with the
  same joint law with the primitives. `InvarianceAll` is this at every `T`, with equal paths at all dates and equal laws of
  whole sequences under the product σ-algebra.

## Printed clauses

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| 4.1, sentence 1 (paths, profit, inventory for `t ≤ T`) | `main_4_1` part 1, through `coupling` | none added; weights and rates are any reals |
| 4.1, sentence 2 (same strategy sets, payoffs, equilibria) | `main_4_1` part 1 (`SameGame`), `kernelGame_eq` | strategies are the same type in both games; a solution concept is any function of the game |
| 4.1, sentence 3 (every horizon) | `main_4_1` part 2 | none |
| 4.1, sentence 4 (finite linear populations) | `main_4_1` parts 3 and 4 | none |
| 4.1, sentence 5 (largest group) | `main_4_1` part 5, `largest_weight_not_invariant` | counterexample with equal kernels at every lag, weight `2` against weights `1, 1` at rate `1/2` |
| 4.1, laws for a random fundamental and random exogenous variables | `main_4_1` (part 3 of `Invariance`), `law_two_spaces`, `law_all_two_spaces` | measurable primitives and rules; the joint law of the primitives is arbitrary; the two markets may live on different spaces |
| 4.2 | `main_4_2` | `κ ≠ 0` instead of `κ > 0`; any `a`, `η_i`; existence and uniqueness of the response are part of the statement |
| 4.2 on finite records | `main_4_2_finite` | not printed: equal kernels below `T`; measures identified if `T ≥ K + K'`; not if `T = 3`, `K = K' = 2` |
| S2.1, item 1 (value, noise trades) | `supp_S2_1_item1` | none |
| S2.1, item 2 (insider) | `supp_S2_1_item2` | none; also that her trade does not use primitives dated `t` or later |
| S2.1, item 3 (dealer) | `supp_S2_1_item3` | none |
| S2.1, item 4 (groups) | `supp_S2_1_item4` | none |
| S2.1(i) | `supp_S2_1_i` | `k_m` also as `∫ r^m dM` for the signed measure `M` |
| S2.1(ii), dates `t ≤ T`; unbounded horizon; fixed `S`, `if`; `only if` with an impulse; `S ≡ 0` | `supp_S2_1_ii` | none |
| S2.1(iii) | `supp_S2_1_iii` | none |
| S2.1(iv) | `supp_S2_1_iv`, `gauss_radau_pair` | none; rates in `(0,1)`; the kernels differ at lag 3 |
| S2.1 as one statement | `supp_S2_1` | conjunction of the eight above |
| S2.2(i), (ii) | `supp_S2_2_i`, `supp_S2_2_ii` | none |
| S2.2(iii) | `supp_S2_2_iii` | "carry no information" is read as: every outcome is one measurable function of the summed kernel and the primitives, and for a random decomposition independent of the primitives the conditional law of the outcomes depends on its sum only |
| S2.3(i), equivalence, display (merged) | `supp_S2_3_i` parts 1 and 2 | `κ ≠ 0`, any `a`; `η_i ∈ (0,1]` as printed; rates may repeat, weights may vanish or cancel |
| S2.3(i), minimal dimension for `a' ≠ 0` and `a' = 0` | `supp_S2_3_i` parts 3 and 4 | the system is `z_{t+1} = A z_t + b v_t`, `x_t = c z_t + d₀ v_t`; both bounds proved, and the dimension attained |
| S2.3(i), a group with `η = 1` merges into the anchor | `supp_S2_3_i` part 5, `anchor_merge` | none |
| S2.3(ii) | `supp_S2_3_ii` | **equal split `q/2, q/2`** (see below); uniform Schur stability is an eigenvalue bound `1 - μ` for the state matrix; tests may be randomized |

`supp_S2_2` and `supp_S2_3` are the conjunctions. The constant in S2.3(ii) depends on bounds for `κ`, `|q|`, on `ε` and on
the margin `μ`, and is fixed before everything else. `positive_margin` shows that economies with `a, q_i ≥ 0` and budget
at most `s < 1` have the margin `ε(1-s)`. `example_rules_measurable` gives measurable rules with the signal `p_t - F_t`.

## Where the printed text needs attention

1. **S2.3(ii), "the same total weight".** The bound needs the total activity split equally, as the printed proof assumes.
   `unequal_split_fails`: with total activity `1/4` split as `1/16` and `3/16`, for every `C` there are `δ`, a probe and
   a test on two observations with both errors at most `1/8` that violate it. Suggested wording: "against two groups with
   rates `η̄ ± δ` and half the activity each".
2. **S2.1(ii), "needs a rule that can produce an impulse signal".** An impulse is enough but not necessary. Any rule that
   can make the date-0 signal nonzero will do (`onlyIf_of_first_signal`). The rule `S ≡ 1` cannot produce an impulse, and
   equal flows along its signals still force equal kernels (`constant_rule`). Suggested wording: "holds for a rule that
   can produce an impulse signal, and more generally one whose first signal can be nonzero".

## Limits of the hypotheses

- Zero initial states are needed: `nonzero_initial_states_matter`.
- One public signal common to the groups is needed: `private_signals_matter`.
- Impact must be nonzero for identification: `zero_impact`.

## What stays outside Lean

- Nothing in the five printed statements is left open, apart from the wording point in S2.3(ii).
- Populations are finite, as printed. Infinite populations belong to Revision 92.
- The sentence "This covers Kyle, inventory-averse, learning and misspecified dealers" is not a separate theorem: the
  rules are arbitrary. One Kyle-type pair of rules is given as an example.
- In S2.3(ii) the constant is not the printed expression in `sup |H|`. The proof bounds the absolute sum of the impulse
  response, which bounds `|H|` on the unit circle.
