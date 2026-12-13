# Revision 95A: the cost of composition, rules, passive laws and recovery

Files `PublicationRevision95a1.lean` to `95a18.lean`, namespace `Paper1Revision95A`, axioms in `PublicationRevision95aAxioms.lean`
and, for the last file, `PublicationRevision95a18Axioms.lean`
(only `propext`, `Classical.choice`, `Quot.sound`). Written by an AI system and compiled with warnings as errors; nobody has reviewed
the statements independently.

Conventions used in every statement

- An economy is given by its merged weights `w_i` and memory rates `r_i` (`η_i = 1 - r_i`, `q_i = w_i/(1 - r_i)`), as in Main Section 3.
- A passive record is a record of `PassiveEconomy P s w r a κ σ x`: `x` is a square-integrable stationary solution of the closed loop on
  the probability space `P`, driven by i.i.d. `N(0, σ)` news (`σ` is the variance). The law of the record is derived
  (`economy_law`, from Revision 86), and such a process exists (`economy_exists`). The price of S4.4 and S4.5, which is driven by
  innovations that enter through the impact, is the case of news `κ ξ`; no constant depends on the variance.
- A reset record is a point of `Fin N × {t : t < T} → ℝ` with law `resetRecord N T υ v`: independent `N(υ_t, v)` entries, `T` a natural
  number or `∞`. `υ = resetResponse a κ w r` is the impulse response of the state recursion (`resetResponse_step`).
- The hard pair is the `K`-point Gauss rule and the `K`-point Gauss-Radau rule with node `-1`, defined by exactness for the uniform
  probability on `[-1, 1]` (`GaussRule`, `RadauRule`); both exist and are unique (`gauss_exists`, `radau_exists`, `GaussRule.eq`,
  `RadauRule.eq`).
- "Bounded below one by a common positive margin" (6.1, S4.4) is `a + κ W/(1 - r_c - Δ) ≤ 1 - m` with `m > 0` fixed before the
  constants. S4.1, the minimax part of S4.2 and T1.6 assume only `a + κ W/(1 - r_c - Δ) < 1` at the spacing considered, as printed;
  one margin for all such spacings is derived (`common_margin`).
- "Both errors at most 1/4": a measurable set `A` with `P(A) ≤ 1/4` and `P'(Aᶜ) ≤ 1/4`. Estimators in S4.1 and S4.2 are arbitrary
  functions of the record; no measurability is assumed for them.
- Tests with values in `[0, 1]` (randomized tests): `main_6_1_i_randomized`, `main_6_1_ii_randomized`, `appendix_T1_6_full` (complete
  responses, at the sharp constant) and the last clause of `PassiveUniform` for S4.4. For finite depth the sharp bound of T1.6 is stated
  for rejection regions only.

| Printed clause | Lean | Differences |
| --- | --- | --- |
| 6.1, setting and pair | `hard_pair_exists`, `hypotheses_met` | `a ≥ 0`, `κ > 0` (model) |
| 6.1(i) | `main_6_1_i` | both directions of the divergence; constants free of `Δ`, `σ`, `n` |
| 6.1(ii) | `main_6_1_ii` | exact value of the first difference; every depth, `T = ∞` included |
| 6.1(iii) | `main_6_1_iii`, `supp_S4_2_minimax`, `rich_class_exists` | Prony's method is `pronyFit` |
| S4.1 | `supp_S4_1`, `reset_pair`, `common_margin` | `c_K` is half the distance of the two rules (`cK_pos`); weights at accuracy `W(max ω^R - max ω^G)/2` |
| S4.2 | `supp_S4_2_bound`, `main_6_1_iii`, `supp_S4_2_minimax` | window inside `(0, 1)`, as in S4.1 |
| S4.4(i) | `supp_S4_4_i`, `supp_S4_4_i_uniform` | activities `q_i`, as printed |
| S4.4(ii) | `supp_S4_4_ii`, `supp_S4_4_ii_uniform`, `supp_S4_4_ii_factor`, `supp_S4_4_ii_free` | both readings of "weights" |
| S4.4(iii) | `supp_S4_4_iii`, `supp_S4_4_iii_uniform` | |
| S4.4, "All constants depend only on ..." | `supp_S4_4_i_uniform`, `supp_S4_4_ii_free`, `supp_S4_4_iii_uniform`, `supp_S4_4_no_free_lower` | in `supp_S4_4_i`, `_ii`, `_iii` all constants are chosen after `(a, κ)`. In the other three theorems `c`, `C` and the threshold are free of `(a, κ)`: `c κ² e² ≤ I ≤ C e²`, `KL ≤ C n e²`, `n ≥ e⁻²/(2C)`. The factor `κ²` stays: no lower constant on `I` free of `κ` exists, so the printed sentence holds for the upper bounds on `I` and the sample sizes only |
| S4.4, after the list | `supp_S4_4_exponents` and the `PassiveBounds` clauses | `B = ((1+S)/(1-S))²`, `S` a bound for both budgets |
| S4.5 | `supp_S4_5` | `a(ε) ≥ 0` is enough; the rate and every record length |
| S7.1 | `supp_S7_1`, `supp_S7_1_symmetric`, `supp_S7_1_symmetric_example` | the aside "`J` is non-normal" is false when `κ q_i = a η_i` |
| S7.2 | `supp_S7_2`, `startedLoop_law`, `startedLoop_exists` | records of started loops; primitives and group numbers may differ |
| S7.3(i) | `supp_S7_3_i` | |
| S7.3(ii) | `supp_S7_3_ii`, `response_iff_absorbed` | |
| S7.3(iii) | `supp_S7_3_iii`, `supp_S7_3_count` | `C`, `c₀` depend on the class, `κ` and `a` bounds, the rate bound; not on `r_c` or `Δ` |
| S13.1(i) | `supp_S13_1_i` | histories are arbitrary; `d_K = 2 c_K` |
| S13.1(ii) | `supp_S13_1_ii` | the common part `b_t` of the mean is arbitrary (`a x_t` in the paper); probe policies may be randomized |
| S13.2 | `supp_S13_2`, `rank_condition_powers` | distance to the averaged response; Euclidean norm of `(s, w)` |
| T1.5(i) | `appendix_T1_5_i` | any orthonormal sequence, either sign |
| T1.5(ii) | `appendix_T1_5_ii` | |
| T1.5(iii) | `appendix_T1_5_iii` | |
| T1.6 | `appendix_T1_6`, `appendix_T1_6_full`, `appendix_T1_6_pair` | `Φ⁻¹(0.75)` is `zq (1/4)`. `appendix_T1_6` (iii) is for records of finite depth `T ≥ 2K + 1`, with the norm over the recorded lags; `appendix_T1_6_full` is for complete responses (`T = ∞`) with the full `ℓ²` norm |
| T1.7 | `appendix_T1_7`, `budget_matched_kl` | `C₃ Δ^{2K-1} ≤ 1/8` holds for `Δ ≤ δ` |
| T2.1 | `appendix_T2_1_gap`, `appendix_T2_1_bounds` | |
| T2.2 | `appendix_T2_2`, `appendix_T2_2_asymptotic` | explicit constant `100/K³`; no computation for particular `K` |

Proofs that differ from the printed ones

- S4.5, Step 2. The lower bound `|D(z)| ≥ c |1 - z|` on the circle is proved directly from the nonnegative coefficients
  (`denominator_lower`), without the Perron root, the limit economy or a threshold `ε₁`.
- T2.2. The comparison holds for every `K ≥ 2` by one argument: a Sonin function bounds all Gauss weights, and a zero of
  `P_K + P_{K-1}` within `π/(2K)` of zero gives the Radau weight. The printed proof uses exact computation for `K ≤ 61`.
- T2.1. The gap is computed from the Legendre norms, not from the quoted error formula.
- S13.2. The chi-square tail used is `P(∑ z² ≥ 2(d + 2l)) ≤ e^{-l}`; it changes only the constant `C`.

Doubts about printed statements are listed in the report of this revision, not repaired here.
