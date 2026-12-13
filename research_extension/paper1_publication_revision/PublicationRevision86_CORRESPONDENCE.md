# Revision 86: correspondence note

Theorems 6.2, 7.1, 7.2 and 7.5 for finitely many groups, on records of the processes (12 December 2026). Files
`PublicationRevision86`, `86b`, `86c`, `86d`, `86e`; namespace `Paper1Revision86`. Every declaration compiles with `-DwarningAsError=true`
and depends only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision86Axioms.lean`). The files were
written with an AI tool; this note compares them with the printed text and is not independent review.

`PassiveProcess` is the printed equation `x_t - a x_{t-1} = kappa sum_j k_j x_{t-1-j} + e_t` on the two-sided time line with bounded
second moments. `passive_record_law` derives the Gaussian law of a record from it and `passiveProcess_exists` gives a solution, so
the law is no longer a hypothesis of any statement below.

| Printed clause | Lean declaration | Differences |
|---|---|---|
| 6.2, display | `main_6_2_display` | memories in `[0, rbar]` as printed; `L < n` |
| 6.2(i) | `main_6_2_i` | none |
| 6.2(ii) | `main_6_2_ii` | `rbar > 0`, `Wbar > 0`; accuracy threshold `min(e0, 1/e)`; constants do not depend on `r_c` |
| 6.2, last sentence | `main_6_2_margin_budget`, `main_6_2_ii` | read as an upper bound: `C <= C' m^-4 (1 + log(1/m))^2` |
| 7.1(i) | `main_7_2_i`, `main_7_1_i_rate` | `e <= 1`, `beta <= 1` |
| 7.1(ii), lower bound | `main_7_2_ii`, `main_7_2_iii` | for the halt, spacings below a threshold that depends on the economy, as "small" in 7.2(ii) |
| 7.1(ii), upper bound | `main_7_1_ii_recovery`, `main_7_1_ii_decide` | the factor `1/beta` sits in the constant `B`; centre and spacing known |
| 7.1(ii), midway ceiling | `halt_margin`, `cutoff_margin`, `hard_pair_class` | none |
| 7.1(iii), budget | `main_7_1_iii_budget` | sub-Gaussian errors allowed; `log` terms written `1 + log(1/e)`, `1 + log(1/beta)` |
| 7.1(iii), lower bound | `main_7_2_ii`, `main_7_2_iii` (reset clause) | none |
| 7.1(iv) | none here | rests on Theorem S5.3 |
| 7.2(i) | `main_7_2_i` | none |
| 7.2(ii), (iii) | `main_7_2_ii`, `main_7_2_iii` | in (iii) `Delta <= r_cut`, needed for memories in `[0, 1)` |
| 7.5(i) | `tap_record_lower`; last clause of `main_7_2_ii`, `main_7_2_iii` | none |
| 7.5(ii) | `p1_pilot_difference`, `main_7_5_ii_taps`, `main_7_5_ii_passive` | `e <= 1`; errors of the two regimes may depend on each other |
| 7.5(iii) | `main_7_5_iii_taps`, `main_7_5_iii_passive`, `main_7_5_iii_one` | centre and spacing of each side known, as in 6.1(iii) |
| 7.5(iv), budget | `main_7_5_iv_budget` | the estimator is the sum of the least-squares coefficients; nothing about the equilibrium enters it |
| 7.5(iv), identity and rate | `main_7_5_iv_identity`, `main_7_5_iv_moment` | roots in `[f, 1]` with `f < 1`, `f > a + t`, `f >= rbar + mu` |
| 7.4, last sentence (variance band) | `main_7_4_variance_band` (86e) | none |

What stays on paper: 7.1(iv). Populations that are not finitely supported are in Revisions 92 to 94.
