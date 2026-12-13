# Revision 94b: correspondence note

Theorem 7.4(i) with the lag constant fixed where the paper fixes it (12 December 2026). Namespace `Paper1Revision94`. It compiles with
`-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision94bAxioms.lean`). The file
was written with an AI tool; this note compares it with the printed text and is not independent review.

| Printed clause | Lean declaration | Differences |
|---|---|---|
| 7.4(i), with "C' depends only on the stability margin, rbar, Wbar, mu and the dealer primitives" for the number of return lags | `main_7_4_i_measure_lag` | none; `theta >= 0` and any finite positive population |

The other four theorems are the steps of Revisions 34, 79 and 94 with the envelope as an input.
