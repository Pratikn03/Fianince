# Revision 84: correspondence note

Main Theorem 7.4 on records of the equilibrium process (12 December 2026). Namespace `Paper1Revision84`. Every declaration compiles with `-DwarningAsError=true` and depends
only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision84Axioms.lean`, 10 theorems). The file was written with
an AI tool; this note compares it with the printed text and is not independent review.

| Part | Lean declaration | Rests on |
|---|---|---|
| law of both records | `errorRecord_law` | Revision 82 |
| existence of the process | `equilibrium_process_exists` | Revision 82, product measures |
| dealers' condition `κ (D - a) = A V D` | `dealer_condition` | direct computation |
| (i) | `price_rate_on_equilibrium` | Revision 79 |
| (ii) | `lower_bound_on_equilibrium` | Revision 80, `record_pair_law` |
| (iii), pricing errors | `error_record_two_stage_on_equilibrium` | Revision 83 |
| (iii), prices | `price_record_two_stage_on_equilibrium` | Revision 83 |

`CutClass` bundles the hypotheses of Theorem 7.3(iv) on one population; `cutBudget` is `S*_θ`. Probabilities are those of the process
itself, on any probability space. An event whose measurability is not shown is bounded through outer measure.

In (ii) the side observation `N` is any variable that is independent of the flow shocks and has the same law in the two
economies. For the price record it is the path of the fundamental; that it has these two properties is an assumption of the model.

The row-by-row comparison with the printed theorem is in `PublicationRevisionTheorem74Audit_CORRESPONDENCE.md`.
