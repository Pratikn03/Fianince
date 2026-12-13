# Revision 85: correspondence note

The fixed-impact closed loop, and Theorem 7.3(iv) on the equilibrium process (12 December 2026). Namespace `Paper1Revision85`. Every declaration compiles with `-DwarningAsError=true` and depends
only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision85Axioms.lean`, 8 theorems). The file was written with
an AI tool; this note compares it with the printed text and is not independent review.

| Lean declaration | What it proves | Printed counterpart |
|---|---|---|
| `LoopPath`, `StationaryLoop` (definitions) | `x_{t+1} = a x_t + κ Σ q_i y_{i,t} + ε_{t+1}`, `y_{i,t+1} = (1-η_i) y_{i,t} + η_i x_{t+1}` on the two-sided time line | equation (1) of the main text without probes |
| `LoopPath.eq_filter`, `loopPath_exists` | uniqueness and existence of the solution with bounded second moments | "the stationary record" |
| `StationaryLoop.record_law`, `stationaryLoop_record_law` | the law of a record; it equals `stationaryRecordLaw`, the law used for the stationary lower bounds | captions of the claims registers |
| `passive_record_rate_on_loop` | the displayed bound of Theorem 6.2 on a record of the process | Theorem 6.2 |
| `error_rate_on_equilibrium` | Theorem 7.3(iv) on a record of the equilibrium process, `θ ≥ 0` | Theorem 7.3(iv) |

What stays on paper: populations that are not finitely supported. For the other statements about passive records (parts of Theorem
7.1, Proposition 7.2 and Theorem 7.5) Lean has the bound under the law and the law itself, but does not write
out the two-line composition.
