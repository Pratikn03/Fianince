# Revision 91f: correspondence note

Two wording points of Online Supplement Theorems S2.1(ii) and S2.3(ii) (12 December 2026). File
`PublicationRevision91f.lean`, namespace `Paper1Revision91`. Every declaration compiles with `-DwarningAsError=true` and depends
only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision91fAxioms.lean`, 5 theorems). Written with an AI
tool; not independent review.

| Printed words | Lean name | What it says |
|---|---|---|
| S2.1(ii), "The 'only if' direction needs a rule that can produce an impulse signal", dates `t <= T` | `onlyIf_iff_first_signal` | For `T >= 1`: equal flows through `T` along all paths force equal kernels below `T` if and only if some path makes the first signal nonzero. The same with positive weights and rates in `(0, 1)`. So an impulse is sufficient and not necessary, and the exact condition is weaker |
| the same on an unbounded horizon | `onlyIf_iff_some_signal` | Equal flows at all dates force equal merged measures if and only if some path makes some signal nonzero |
| S2.3(ii), "two groups with rates `etabar +- delta` and the same total weight" | `unequal_merged_split_fails` | With total merged weight `1/8` split as `1/32` and `3/32`, no constant works. `unequal_split_fails` (Revision 91e) is the same for the total activity |

`last_lag_pair` is the counterexample behind the first two lines: `T` groups with positive weights and rates in `(0, 1)`, twice,
with equal kernels at lags below `T - 1` and different kernels at lag `T - 1`.

How to read the two failures. They concern one given pair, with a fixed unequal split. If the test must have its worst-case error
over a family that also contains the equal split, the printed bound holds: it is `supp_S2_3_ii` for that member. The words "a
single group against two groups" leave both readings open.
