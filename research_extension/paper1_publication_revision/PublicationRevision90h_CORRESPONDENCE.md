# Revision 90h: correspondence note

Supplement Theorem S3.2 (`thm:eqreduced`), parts (iii) and (iv), in the generality of its opening sentence (13 December 2026). File
`PublicationRevision90h.lean`, namespace `Paper1Revision90`. It compiles with `-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and
`Quot.sound` (`PublicationRevision90hAxioms.lean`, 16 theorems). The file was written with an AI tool; this note compares it with the printed text and is not
independent review.

| Printed clause | Lean name | Reading and hypotheses |
|---|---|---|
| S3.2(iii), last sentence: "the merged measure remains exactly what equilibrium prices identify" | `supp_S3_2_iii_identify` | All stationary equilibria: any solution of the system with stable dynamics, on either root of the dealers' quadratic, with `D` above or below `ā` and the memory rates. Equal merged measures: the same set of equilibrium laws, with the same `κ` and `D`. One common law: equal merged measures. Weights may have any sign if no merged weight at a memory rate of the population is zero; positive weights satisfy this (`supp_S3_2_iii_positive`) |
| the same, for two given equilibria | `supp_S3_2_iii_record` | no condition on the weights; `D = 1 + ā - φ_0`, the innovation variance gives `κ²`, and the dealers' condition gives the sign of `κ` |
| `D ≠ ā` | `root_ne_carry` | it holds at every stationary equilibrium, so the printed hypothesis excludes nothing |
| S3.2(iv), "needs `N ≥ c σ² (Δη)^{-(4K-2)}` experiments" | `supp_S3_2_iv_recover` | Every estimator of the true weights that misses by `τ` or more in some entry with probability at most `1/4` in both equilibria. One `c` and one `τ` for all spacings that Theorem S4.1 allows (`0 < Δη < min(r_c, 1-r_c)`, window budget below one, no common margin). Records of any depth, `T = ∞` included. The true weights of the two economies differ by at least `2τ` in some entry |
| S3.2(iv), "`N* ≍ σ² (Δη)^{-(4K-2)}` in equilibrium, the upper bound for an observer who also knows `D`" | `supp_S3_2_iv_minimax` | a class of Theorem S4.2 that contains the pair (`Paper1Revision95A.rich_class_exists`), every accuracy `τ ≤ τ₀`; the estimator may use `D` in both halves |

The zero-weight condition is needed in one place. A group whose merged weight is zero does not affect prices, but the price law of Theorem S3.1(i) is not
defined when `D` equals its memory rate. Without the condition, a population with such a group can lack an equilibrium that the same population without the
group has.

The fixed distance between the true weights comes from Proposition T2.2 (the largest Radau weight exceeds the largest Gauss weight) and from `radau_lt_gauss`:
each Radau node lies below the Gauss node with the same index. The second fact is proved here.
