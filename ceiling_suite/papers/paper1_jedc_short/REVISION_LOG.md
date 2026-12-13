# Revision log: master revision plan of 4 December 2026

One entry per fix: what changed, the command of each test, a summary of its output, and PASS or FAIL. A fix is marked
complete only when all its tests pass. The tests are in `master_1204_tests.py`; the text changes are in
`master_1204.py`, applied by `build_short.py`. Written by an AI system (Claude) for the authors; it is a work log, not
an independent review.

Baseline: commit `e669453e` (Lean Revisions 68-73). `Paper1_SSRN.pdf` has 120 pages (main 39, supplement 81).

## Fix 1: one date for all documents — complete

- **Found:** the main text said December 2026; the Online Supplement, the Technical Appendix and the Lean companion
  said November 2026 in their title blocks.
- **Change:** the date is the macro `\paperdate`, defined once in `paperdate.tex` and read by all four documents and
  the two anonymous copies. The other occurrences of "November 2026" are dates of events (registrations, downloads,
  earlier working papers) and are unchanged.
- **T1.1** `python master_1204_tests.py T1.1` → `T1.1 PASS stale title/header dates: []`
- **T1.2** `python master_1204_tests.py T1.2` → `T1.2 PASS undefined in logs: 0; "??" in PDFs: 0`
- Build: `make_short.py`, `build_short.py` (0 LaTeX problems in every document), `test_jedc_audit_runner.py` 76/76.

## Fix 2: `Paper1_SSRN.pdf` is self-contained — complete

- **Found:** the posted file held the main text and the Online Supplement only. They cite 18 results, tables and
  sections of the Technical Appendix (T1.2–T1.7, T2.1, T2.2, T3, T4, T4.4, T5, T7.1, T8, T8.1–T8.3, T9.1), which
  was a separate file. Eleven links on one supplement page pointed at the file of the companion paper
  (Niroula et al., 2026c).
- **Change:** `Paper1_SSRN.pdf` is now main text + Online Supplement + Technical Appendix (166 pages = 39 + 81 + 46),
  with the links between the three parts rewritten to work inside the file. The main text, the supplement and the
  appendix say where the appendix is. The Lean listing is described as an optional file in the replication archive on
  which no argument depends. The companion paper is a separate working paper, cited in the paragraph on open
  problems; no claim of this paper rests on it. Its result numbers stay in the text and the dead links are removed.
  `Paper1_JEDC_main_and_supplement.pdf` stays main + supplement (120 pages).
- **Not changed:** the paper gives no repository address or DOI (the authors have not decided on one; audit check 26
  forbids a GitHub link). The replication archive is "available from the authors on request".
- **T2.1** `python master_1204_tests.py T2.1` → `T2.1 PASS pages 166 = 39 + 81 + 46: True; T-numbers cited 18, not
  found in the bundled appendix: []; links to other files: 0`
- Pointers to the replication archive that remain (reviewed by hand, none is a proof step): the download manifest and
  data, `certify_numerics_1202.py` and `exact_rate_check.py` (numerical checks the proofs do not use), the Lean build
  receipt and axiom scan, and the optional Lean listing.
- Build: 0 LaTeX problems; `test_jedc_audit_runner.py` 76/76; T1.1 and T1.2 still pass.

## Fix 3: audit of Theorem 7.4 against its Lean statements — complete

- **Found:** Theorem 7.4 and its proof were first drafted with an AI tool. The paper said what was machine-checked in
  a paragraph three paragraphs after the theorem, and the AI declaration did not say what had been audited.
- **Declarations:** the Theorem 7.4 row of the claims register (Technical Appendix, Table T5) cites 29 Lean
  declarations, in Revisions 20, 22, 34, 36, 36a, 36f, 37k, 38a, 38i, 46, 46a, 46b and 50.
- **Change (Lean):** new file `research_extension/paper1_publication_revision/PublicationRevisionTheorem74Audit.lean`.
  It states no theorem. It runs `#print axioms` on each of the 29 and fails to compile if a name is missing or if
  any of them depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`. It is compiled in CI after
  the closure audit, and CI checks its 29 receipts. Its correspondence note
  (`PublicationRevisionTheorem74Audit_CORRESPONDENCE.md`) holds the receipt and the table below.
- **Change (paper):** a verification note now follows Theorem 7.4 directly (it replaces the later paragraph). It
  gives the result of the audit and every difference between the printed statement and the Lean statements. The AI
  declaration states the scope of the audit. The Technical Appendix has a new section T12 with the table (Table T6),
  inside `Paper1_SSRN.pdf` (now 171 pages = 39 + 81 + 51). Source: `thm74_audit_1204.py`, `master_1204.fix3_audit`.
- **The proof on paper** is Section S17 of the Online Supplement, inside `Paper1_SSRN.pdf`. The authors' sign-off on
  it is recorded in `ssrn_1202.py` (`AUTHORS_CHECKED_1129`). This audit did not re-derive that proof and is not an
  independent check of it.
- **T3.1** `LEAN_OLEAN=<compiled revision files> python master_1204_tests.py T3.1` → `T3.1 PASS audit file names the
  29 cited declarations: True; nonstandard in the last Lean record: {}; files with a forbidden token: []; audit file
  compiled now: exit 0, 29 of 29 receipts with the standard axioms only`. The compile is
  `lean -DwarningAsError=true PublicationRevisionTheorem74Audit.lean` under `lake env`, against the files built
  locally for Revisions 20 to 73; its last line is `Theorem 7.4 declarations audited: 29; nonstandard axioms: #[]`.
  The full chain (`lake build`, every revision file, the closure audit of 1,927 theorems) is run by CI, not by this
  test; the last local run of the closure audit was for commit `e669453e`.
- **T3.2** `python master_1204_tests.py T3.2` → `T3.2 PASS rows 21: same 10, Lean wider 5, Lean narrower 3, reading 2,
  other estimator 1; counts match the printed note: True; note follows the theorem: True; correspondence note holds
  the table and the 29 names: True; section and note in Paper1_SSRN.pdf: True; AI declaration states the scope: True`
- **Result, stated plainly:** the alignment is not 100% identical. Every one of the 21 printed hypotheses and
  conclusions has a Lean counterpart. 10 agree as stated and in 5 the Lean statement is wider. 6 differ: the Lean
  statements are for finite populations with a positive memory bound (row 2); the checks from prices assume the
  innovation variance in a known band (rows 9 and 18); part (ii) needs one group with positive memory, which every
  population of the paper has (row 13); "strict inequalities" and "simple root" are read as positive margins, with
  the reading argued on paper (rows 12 and 14); part (iii) is proved for a one-stage grid estimator, not the
  two-stage estimator of Section S17 (row 18). The paper now says each of these next to the theorem.
- Build: 0 LaTeX problems; `test_jedc_audit_runner.py` 76/76; `verify_taiwan_numbers.py` 1,129 numbers, uncovered 0;
  `lean_statements.py` 445 cited, 445 found; T1.1, T1.2, T2.1 still pass.

### Hypothesis table (T3.2)

Each of the 21 printed items has a Lean counterpart. 10 agree as stated. In 5 the Lean statement is wider: it assumes less or proves more. In 3 it is narrower: it assumes more or covers less. 2 are printed words read as a quantitative Lean hypothesis, with the reading argued on paper. In 1 Lean proves the printed claim with a different estimator.

In the Lean column, $b$ is $\bar r$, $n$ is the record length, $R$ and $z_0$ are post-cut roots and $f$ is the floor
of the search interval.

| Row | Printed statement | Lean statement | Agreement |
| --- | --- | --- | --- |
| | **Setting of Theorem 7.3(iv), which Theorem 7.4 keeps** | | |
| 1 | Dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\Lambda_0 > 0$, and the impact branch $\kappa_-(D) = D\{(D - \bar a) - [(D - \bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2]^{1/2}\}/(2A\sigma_\xi^2)$. | Reals $a \ge 0$, $t > 0$, $c > 0$ (`ha`, `ht`, `hc`) and `dealerImpact`, the function $\kappa_-(z) = z\,c/\{(z - a) + [(z - a)^2 - t^2]^{1/2}\}$; $a + t < f < 1$ (`hf`, `hf1`). | **Lean wider.** The same function, with $a = \bar a$, $t = 2A\sigma_F\sigma_\xi$ and $c = 2A\sigma_F^2$ (multiply and divide by the conjugate; `dealer_impact_rationalization`). $\Lambda_0 > 0$ is $a + t < 1$. In Lean $t$ and $c$ are any positive numbers. |
| 2 | A positive population ($w_i > 0$) with memory rates at most $\bar r < 1$. | A finite family: an index set `s`, weights `w` and memories `r` with $w_i \ge 0$ and $r_i \in [0, b]$ for $i \in s$, and $b > 0$ (`hb`); $b < 1$ follows from $b + \mu \le f < 1$. | **Lean narrower.** $b = \bar r$. Lean is narrower in two respects: the population has finitely many groups (any number), and $\bar r > 0$. If the printed statement is read for a merged measure $M$ that is not finitely supported, that case rests on the proof in Section S17 alone. Lean is wider in one respect: (i) and (iii) allow zero weights and zero memories. |
| 3 | One stationary record of the pricing error of the pre-cut principal equilibrium, with Gaussian news. | The record $y \in \mathbb{R}^n$ has the centred Gaussian law whose covariance is the $n \times n$ section of `innovationCovariance`: innovation variance $\sigma$ and moving-average coefficients $\psi_0 = 1$, $\psi_{j+1} = \sum_{k \le j} \phi_k \psi_{j-k}$. Here $\phi$ (`populationTap`) are the autoregressive coefficients of the reduced form at the pre-cut root $D$, and $D - 1 + \kappa_-(D) S_M(D) = 0$ with $S_M(z) = \sum_{i \in s} w_i/(z - r_i)$ (`finiteStieltjes`). | **Lean wider.** The same law, given the reduced form of the equilibrium (Theorem 5.4(i)); the Lean statements start from the law of the record. In (i) and (iii) Lean does not ask that $D$ be the largest pre-cut root. |
| 4 | Effective budget at most $1 - \mathfrak{m}$. | $a/D + \{\kappa_-(D)/D\}\sum_{i \in s} \tilde w_i/(1 - r_i) \le 1 - m$ with $m > 0$ (`hm`) and $\tilde w_i = w_i (D - a)/(D - r_i)$ (`effectiveMass`). | **Same.** The left side is the budget of the reduced form. |
| 5 | Primitive weight in $[W_{\min}, \bar W]$. | $M \le \sum_{i \in s} w_i \le U$ with $0 < M \le U$ (`hM`, `hU`). | **Same.** $W_{\min} = M$ and $\bar W = U$. |
| 6 | Pre-cut root $D \ge \max(D_{\min}, \bar r) + \mu$, where $D_{\min} = \bar a + 2A\sigma_F\sigma_\xi$. | $D \in [f, 1]$ with $a + t < f$ (`hf`), $b + \mu \le f$ and $\mu > 0$. | **Lean wider.** The floor $f$ stands for $\max(D_{\min}, \bar r) + \mu$, and $D_{\min} = a + t$. In Lean $f$ must exceed $D_{\min}$, but not by $\mu$. |
| 7 | $\partial_D F \ge \nu$ on $[D_\theta - \delta_1, 1]$, with $D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$. | A number $R \in [f, 1]$ with $f \le R - \delta_1$ and $R - 1 + \theta\kappa_-(R)S_M(R) = 0$, such that the derivative of $x \mapsto x - 1 + \theta\kappa_-(x)S_M(x)$ is at least $\nu$ on the open interval $(R - \delta_1, 1)$; $\delta_1 > 0$ and $\nu > 0$. | **Lean wider.** The same, with $R = D_\theta$. The slope bound makes $R$ the largest root, which is the principal one. Lean asks for the bound on the open interval only. |
| 8 | $0 < \beta < 1$ and $\theta \in [0, 1)$; at $\theta = 0$ the known budget is $\bar a$. | $0 < \beta < 1$. In (i) and (iii), $\theta > 0$. In (ii), $0 < \theta < 1$. | **Lean wider.** In (i) and (iii) Lean does not use $\theta < 1$. At $\theta = 0$ the Lean estimator of (i) returns $a$ (`full_cut_budget`), and the budget is $\bar a$ by the formula of Theorem 7.3(i) at $D_\theta = 1$. |
| | **Part (i): prices suffice** | | |
| 9 | The supervisor sees only the prices $p_0, \dots, p_T$; the fundamental is unobserved. | The record is the vector of $n$ returns. Its law is centred Gaussian with covariance the section of `observedReturnCovariance`: the variance $\sigma_F > 0$ of fundamental news at lag $0$, plus the second difference of the autocovariance of the pricing error. The innovation variance lies in a band, $\sigma \in [\sigma_{Lo}, \sigma_{Hi}]$ with $0 < \sigma_{Lo} \le \sigma_{Hi}$. | **Lean narrower.** The same law of the record. The band for $\sigma$ is an added Lean hypothesis. It enters the constants only: the estimator does not take the band as an input. For an innovation variance of the form $\{\kappa_-(D)/D\}^2\xi$, `population_innovation_variance_band` proves the band $[(c/2)^2\xi, (c/t)^2\xi]$ for every $D \in [f, 1]$. No single Lean statement composes the two. |
| 10 | The estimator of Theorem 7.3(iv) built from the return-based $\hat\phi$: $\hat d_i$ for $1 \le i \le L'$, $\hat c_u = -\sum_{i=u+1}^{L'} (i - u)\hat d_i$, the Yule–Walker equations of order $L$, and the largest root of the plug-in equation on the search interval. | `priceCutFromReturns`, with $L = \lceil \log n/(2\log(1/b)) \rceil$ (`fitOrder`), $L' = \max(L + 1, \lceil \log n/(2\log(1/\rho)) \rceil)$ (`inversionDepth`), $\hat c$ = `recordCovariance`, $\hat\phi$ = `recordYuleWalker`, and the largest root on $[f, 1]$ (`selectPrincipalRoot`). | **Same.** The construction is the paper's, in exact real arithmetic. Where the plug-in is undefined or no root is found, the paper uses a fixed fallback; Lean returns no value and counts that event as an error, so the Lean bound implies the printed one. The numerical implementation (fast Fourier transform, linear solve, root search) is tested, not formalized. |
| 11 | With probability at least $1 - \beta$ and for $T \ge T_0$, $\lvert\hat S^*_\theta - S^*_\theta\rvert \le C(\log T)^4 T^{-\gamma(\bar r + \mu)/2}$. | `uniform_finite_population_price_rate`: there are $\rho \in (b, 1)$ and $J > 0$ such that, for all large $n$ and every population of rows 2–7, the probability that the estimator has no value or errs by more than $J(\log n)^4 n^{-\gamma/2}$ is at most $\beta$. Here $\gamma = \log(f/b)/\log(1/b)$, and the target is $1 - (1 - a/R)S_M(1)/S_M(R)$ (`priceCutBudget`). | **Same.** The Lean exponent is taken at the floor $f \ge \bar r + \mu$, so it is at least the printed $\gamma(\bar r + \mu)$ (`search_floor_exponent_mono`) and the bound is no weaker. The target is the formula of Theorem 7.3(i). |
| | **Part (ii): no method is faster** | | |
| 12 | $0 < \theta < 1$, and the population $M_0$ meets the hypotheses with strict inequalities. | `main_theorem_7_4_ii_harmonic`: $0 < \theta < 1$; $w_i > 0$ on the support (`hw0`); and `InCutClass` (`hcls`) with margins $\delta_1, \nu, \kappa_p, m > 0$. The class holds rows 2, 4, 6 and 7 for $M_0$ and adds $F(x; \theta) > 0$ for $x \in (z_0, 1]$, where $z_0 = D_\theta(M_0)$. | **Reading.** The printed words are read as these positive margins. The reading is argued on paper, and Lean does not check it. The weight band of row 5 is not part of `InCutClass`. |
| 13 | Its memory rates are not all equal to $\bar r$. | Some group has $r_j < b$ (`hrj`), and some group has $r_i > 0$ (`hri`). | **Lean narrower.** `hrj` is the printed hypothesis. `hri` is an added Lean hypothesis. It holds for every population of the paper, whose memory rates lie in $(0, 1)$. |
| 14 | Its pre-cut principal root is simple. | $\kappa_p (x - D) \le x - 1 + \kappa_-(x) S_M(x)$ for $x \in [D, 1]$, with $\kappa_p > 0$ (part of `InCutClass`). | **Reading.** Read as: $D$ is the largest pre-cut root and $\partial_D F(D; 1) > 0$. The two are equivalent by compactness; the equivalence is argued on paper. |
| 15 | $Q'(D_\theta) \ne 0$, where $Q(D) = (1 - \bar a/D)\kappa_-(D)/(1 - D)$. | `hQ`: the derivative of `cutQ` at $z_0$ is not zero, where `cutQ` is $(1 - a/D)\,\kappa_-(D)/(1 - D)$. | **Same.**  |
| 16 | For all large $T$ there are two finite populations, each within total variation $C(\log T)^{-4}$ of $M_0$. | For every $T \ge T_0$ there are weights $w_+$ and $w_-$ on one finite support that contains the support of $M_0$, with $\sum_k \lvert w_\pm(k) - w_0(k)\rvert \le C_{tv}/(\log T)^4$. Both are in `InCutClass` with the margins halved and the same pre-cut root $D$. | **Same.** Total variation is the sum of the absolute weight differences on the common support. |
| 17 | Every estimator computed from the pricing-error record $x_0, \dots, x_T$ or the price record $p_0, \dots, p_T$ errs by at least $c\,T^{-h(D_\theta)/2}(\log T)^{-5}$ with probability at least $1/12$ under one of them. | For every measurable function of the record in $\mathbb{R}^{T+1}$, the larger of the two probabilities of an error of at least $c' T^{-h(z_0)/2}/(\log T)^5$ is at least $1/12$, with $c' > 0$. The same holds for every measurable function of any measurable observation of the pair formed by the pricing-error record and an independent variable with any law. | **Same.** The price record $p_t = F_t + x_t$ is one such observation. Estimators are measurable in Lean; the printed statement leaves that implicit. The two populations carry one innovation variance $\sigma > 0$ as a parameter. That the model gives them the same variance, because they share the pre-cut root, is not derived in Lean. |
| | **Part (iii): the exponent is attained** | | |
| 18 | An estimator computed from either record has $\lvert\hat S^*_\theta - S^*_\theta\rvert \le C(\log T)^5 T^{-h(D_\theta)/2}$ with probability at least $1 - \beta$. | `error_record_exact_rate_harmonic` (pricing-error record, any $\sigma > 0$) and `price_record_exact_rate_harmonic` (price record, $\sigma$ in a band as in row 9, $\sigma_F > 0$): there are coefficients and $J > 0$, fixed before $n$ and the population, such that for all large $n$ and every population of rows 2–7 the probability that the estimator has no value or errs by more than $J(\log n)^5 n^{-h(R)/2}$ is at most $\beta$. | **Other estimator.** The printed claim is that some estimator attains the bound, and Lean proves it with a different estimator: one search on a grid of $n$ cells (`adaptiveCutFromErrors`, `adaptivePriceCutFromReturns`), not the two-stage estimator constructed in Section S17. The paper's construction is not formalized. For the price record the band of row 9 is again an added hypothesis. |
| 19 | $\gamma(z) < h(z)$ for every $z \in (\bar r, 1)$. | `slitHarmonicMeasure_gt_gamma`: $\log(z/b)/\log(1/b) < h(z)$ for $z \in (b, 1)$ and $0 < b < 1$. | **Same.**  |
| | **The function $h$** | | |
| 20 | $h$ is the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every point of the slit. | `slitHarmonicMeasure`, a function with these four properties: harmonic near every point of the slit disk, bounded, and the two boundary limits, taken within the slit disk. `slitHarmonicMeasure_existsUnique` proves that one function has them and that any two agree on the slit disk. | **Same.** The description by Brownian motion (Kakutani, 1944) is quoted, not formalized, and no proof uses it. |
| | **Constants** | | |
| 21 | The constants in (i) and (iii) depend on $\theta$ and the bounds and primitives of Theorem 7.3(iv); those in (ii) may also depend on $M_0$. | In (i) and (iii), $\rho$, $J$, the coefficients and the threshold for $n$ are fixed before the population. In (ii), $C_{tv}$, $c'$ and $T_0$ are fixed after $M_0$. | **Same.**  |

Not covered by the audit:

1. Populations that are not finitely supported (row 2).
2. The reading of the words *strict inequalities* and *simple root* as positive margins (rows 12 and 14).
3. The two-stage estimator of Section S17 (row 18).
4. Two steps of the proof in Section S17 that the Lean proof does not use: the duality equality (15) of the supplement and Lemma B at non-real points.
5. Kakutani's theorem (row 20).
6. The step from the model to the law of the record (row 3), which is Theorem 5.4(i) and has its own row in Table T5.
7. The match itself. It was made by reading the printed statement and the Lean statements side by side. Lean checks each Lean statement, not this table.

## Fix 4: empirical sections framed as a calibration — partly done, T4.1 fails, decision needed

- **Found:** the abstract makes no empirical claim. The introduction, Section 8 and the conclusion already said that
  the Taiwan exercise is "an illustration, not a test" and that the class-report tests "are not direct tests of the
  theorems". Four places still read as validation: the subsection title "Evidence beyond Taiwan", "the Taiwan
  evidence", "Two episodes show the separation", and the heading "Empirical illustration", which did not state the
  one number the exercise is for. The main text and the supplement summary also described designs that have no
  analysed data (two prospective registered designs, one unregistered design dropped at its power check).
- **Change (done):** `master_1204.fix4_calibration_frame`.
  - Section 8.2 is titled "Taiwan Stock Exchange tagged flows: calibration and information ratio"; Section 8.3 is
    "Class reports and supervisory episodes"; the episodes "illustrate" the separation; the introduction says
    "Empirical calibration" and states the ratio (about 5 × 10^5 per stock-day).
  - The information item of Section 8.2 now states the ratio next to the two rates: 4.7 × 10^5. This is the saved
    value `runs/primary/Q1/information_ratio_tags_to_prices` = 474,931 of `p1m_results.json`, with a new claim in
    `taiwan_numbers_1202.json`. The plan quotes 4.8 × 10^5; that is the re-extracted baseline of the sensitivity
    table (477,859, `p1_dev_checks_results.json`), which the paper already prints there. No number was invented.
  - The main text no longer describes the Hyperliquid tests; it points to the register of every pre-specified test
    (Technical Appendix, Table T3). The supplement summary replaces the three sentences on designs without analysed
    data by one sentence and the same pointer. Tests that were run stay described in both places, including the
    inconclusive one.
  - `taiwan_numbers_supp_1202.json`: five claims removed, because their sentences left the supplement. The same
    facts remain in the appendix register, which was never in that script's scope.
- **Not done, and why:** the plan also asks to remove the Hyperliquid, Binance futures metrics, Binance perpetuals
  and Korea rows from the PDF altogether and to move them to `preregistration_archive/`. The register in the
  Technical Appendix still has all four rows. The authors' standing rules for this project say that failures are
  reported and that every pre-specified test is listed (audit check 62 guards the list), and one of the four
  (Binance perpetuals) is a test that was run, with an inconclusive result. Removing rows is a decision for the
  authors; it is put to them, not taken here. The registered Taiwan holdout is not touched (see Fix 12).
- **T4.1** `python master_1204_tests.py T4.1` → `T4.1 FAIL hits by part (term: pages within the part): {'main': {},
  'supplement': {}, 'appendix': {'Hyperliquid': [17], 'Dec 10, 2026': [17], 'Jan 31, 2027': [17], '0/30': [17],
  'void': [17], 'collecting': [17]}}`. The main text and the Online Supplement have 0 hits. All remaining hits are on
  one page, the register table of the Technical Appendix. The test matches whole words, so "avoiding" is not a hit,
  and it also matches "0 of 30" and day-month dates. **FAIL** until the authors decide about the register.
- **T4.2** `python master_1204_tests.py T4.2` → `T4.2 PASS validation wording still present: []; required sentences
  missing: []; empirical claim in the abstract: False; sentences with a causal or confirmatory word, read one by one
  for the log: {'abstract': 0, 'introduction': 1, 'Section 8': 9, 'conclusion': 5}`
  - The 15 sentences, read one by one. Introduction (1): "fixed causal (non-anticipating) rules" describes the
    model. Section 8 (9): "consistent with (but not shown to be) the slicing of parent orders" is hedged in the
    sentence; "we do not claim that daily institutional flows destabilize Taiwanese equities" is a disclaimer; six
    are the registered holdout text or its table caption ("supportive" and "reverse-causality" are the registered
    words, and the quoted verdict is that the test "does not provide evidence of feedback beyond prices revealing
    past flow"); "has no out-of-sample support" is an adverse result, stated. Conclusion (5): two describe the model
    ("linear causal rules", "bounded-support laws"); "can support targeted supervision to the extent that those
    links hold" is a conditional policy statement; "pure causal feedback and cross-stock independence remain open"
    and "A direct causal test of the separation would evaluate..." state what has not been shown.
  - Result: no sentence in these four places says that data confirm a theorem or that a class causes instability.
- Build: 0 LaTeX problems; main 39, supplement 81, appendix 51 pages; `test_jedc_audit_runner.py` 76/76;
  `verify_taiwan_numbers.py` 224 claims, 1,115 numbers, uncovered 0; `verify_episode_sources.py` passes; T1.1 to
  T3.2 still pass.

## Fix 5: the sample requirement without the Gaussian draw — done as a post hoc analysis; T5.1 and T5.2 fail in part (see the addendum for run 3)

- **What the plan asks:** replace the Gaussian draw above N = 4,096 in Table S2 by a block bootstrap from the
  one-minute Bitcoin changes, add Student-t GARCH(1,1) arms, rerun with a fixed seed, and regenerate Table S2.
- **What was done instead of regenerating Table S2, and why:** Table S2 is a pre-specified test that was opened once
  (specification `ceiling_suite/p1_injection/prereg/P1_injection.json`, result `results/I1_injection_test.json`), and
  the Gaussian draw above 4,096 is part of that specification. The authors' standing rules are that a registered
  test runs once, is reported as it came out and is not amended without their approval. So the registered table and
  its text are unchanged (T5.3 checks this), and the new analysis is added beside it, labelled post hoc and not
  registered. Replacing Table S2 itself is a decision for the authors.
- **Data:** the 21 days of the registered test are not on this machine (the registered script downloaded them in
  Colab). Nothing was downloaded. The analysis uses the Binance BTCUSDT one-minute files that are tracked in the
  repository (`research_extension/data/raw/binance/spot/klines/BTCUSDT-1m-2025-0{1,2,3}.zip`): 90 days, 129,510
  within-day changes, excess kurtosis 27.1 (kurtosis 30.1, against 19.4 for the registered archive). Three of the 21
  registered days lie in this archive. SHA-256 of the three files is in the results.
- **Script:** `ceiling_suite/p1_injection/posthoc_noise_robustness.py` (new; the registered files are not touched).
  Economies, noise levels, estimators, failure rule, grid and N* rule are read from the registered specification
  and `injection_core.py`. Averages of N windows are exact at every N: a draw is whole blocks of B consecutive
  windows, and the sum over blocks is drawn through multinomial counts over all block starts. Arms: independent
  non-overlapping windows (B = 1, the registered scheme), moving blocks of 12 and of 60 windows, GARCH(1,1) paths
  (0.05, 0.90) with unit-variance Student-t innovations, 3, 4 and 5 degrees of freedom, resampled in blocks of 60,
  and a Gaussian control. 200 replications per point; intervals from 2,000 resamplings of the failure indicators.
- **Two runs, each made once, both reported:**
  - Run 1, seed 20261204, `results/I1_posthoc_noise_robustness.json`: the design as first written. The arm with
    independent windows found no N* at the finest spacings (two groups at 0.125; three groups at 0.32 and 0.25):
    the failure rate is still one at N = 759,250,125. Cause, checked without random numbers (`diagnose()` in the
    script): the average of N resampled windows converges to the archive's mean window, which is not zero position
    by position (up to 0.016 standard deviations), and the estimator fails on that vector alone at exactly those
    spacings and no others. Moving blocks have a nearly constant mean window (0.0001 to 0.0010), on which the
    estimator does not fail.
  - Run 2, seed 20261205, `results/I1_posthoc_noise_robustness_centred.json`: the same design with each archive's
    mean window subtracted. Added after run 1 was read; the paper says so.
  - Before the runs, the block sums and power sums were checked against brute force on small arrays, and small
    smoke runs (40 replications, three spacings) checked that the script executes. The first smoke run used seed
    20261205, the seed later given to run 2, with a different design (fewer replications and spacings, no
    centring). The smoke runs are not reported and decided nothing about the design.
- **In the paper:** new Technical Appendix Section T13 with Table T7 (both runs in full, what they show, what they
  do not), written from the two results files by `noise_posthoc_1204.py`; four sentences at the end of the
  supplement's section on real market noise pointing to it. Wired in as `master_1204.fix5_noise_posthoc`.
- **T5.0 (reproduction)** `REPRODUCE=1 python master_1204_tests.py T5.0` →
  `T5.0 PASS both runs re-executed from seeds 20261204 and 20261205; largest relative difference 0.0`
- **T5.1 (tails kept)** `python master_1204_tests.py T5.1` → `T5.1 PASS archive-resampling arms below 15: none; Student-t GARCH arms below 15 (secondary check, reported): ['run1/garch_t4/N=10000: 9.4', 'run1/garch_t4/N=100000: 8.5', 'run1/garch_t4/N=1000000: 8.3', 'run1/garch_t5/N=10000: 4.6', 'run1/garch_t5/N=100000: 5.8', 'run1/garch_t5/N=1000000: 5.4', 'run2/garch_t4/N=10000: 12.8', 'run2/garch_t5/N=10000: 3.8', 'run2/garch_t5/N=100000: 5.0', 'run2/garch_t5/N=1000000: 4.9']; all values {'run1/windows': [30.6, 24.8, 26.9], 'run1/block12': [25.2, 29.5, 27.8], 'run1/block60': [21.0, 27.6, 26.2], 'run1/garch_t3': [35.1, 213.5, 264.8], 'run1/garch_t4': [9.4, 8.5, 8.3], 'run1/garch_t5': [4.6, 5.8, 5.4], 'run2/windows': [26.3, 26.4, 27.0], 'run2/block12': [31.3, 26.4, 26.0], 'run2/block60': [25.6, 28.2, 25.6], 'run2/garch_t3': [137.2, 62.7, 75.8], 'run2/garch_t4': [12.8, 18.0, 17.9], 'run2/garch_t5': [3.8, 5.0, 4.9]}`
  - **PASS** for the criterion as applied: in the three arms that resample the price archive, the excess kurtosis
    of the drawn noise is between 21.0 and 31.3 at N = 1e4, 1e5, 1e6 in both runs. The Student-t GARCH arms with 4
    and 5 degrees of freedom are below 15 (listed above): their tails are lighter than the archive's. They are the
    plan's secondary check and are reported as they came out.
- **T5.2 (slopes)** `python master_1204_tests.py T5.2` → `T5.2 FAIL {'run1/K2': {'slopes': {'block12': -5.9, 'block60': -6.43, 'garch_t3': -6.44, 'garch_t4': -6.33, 'garch_t5': -6.22}, 'outside 10%': [], 'interval misses exponent': ['block60', 'garch_t3'], 'no N* at some spacing': ['windows']}, 'run1/K3': {'slopes': {'block12': -10.09, 'block60': -9.81, 'garch_t3': -9.79, 'garch_t4': -10.1, 'garch_t5': -10.11}, 'outside 10%': [], 'interval misses exponent': [], 'no N* at some spacing': ['windows']}, 'run2/K2': {'slopes': {'windows': -6.17, 'block12': -6.17, 'block60': -6.38, 'garch_t3': -6.16, 'garch_t4': -6.17, 'garch_t5': -6.17}, 'outside 10%': [], 'interval misses exponent': ['block60'], 'no N* at some spacing': []}, 'run2/K3': {'slopes': {'windows': -9.62, 'block12': -9.64, 'block60': -10.1, 'garch_t3': -9.64, 'garch_t4': -9.64, 'garch_t5': -9.96}, 'outside 10%': [], 'interval misses exponent': [], 'no N* at some spacing': []}}`
  - Part (a), slope within 10% of -6 and -10: holds for every arm that reaches N* at all spacings (all six
    heavy-tailed arms in run 2; five in run 1).
  - Part (b), the 95% interval contains the exponent: holds for 11 of 12 intervals in run 2 and 8 of 10 in run 1.
    It fails for two groups with blocks of 60 in both runs ([-6.65, -6.06] and [-6.70, -6.06]) and for two groups
    with 3 degrees of freedom in run 1 ([-6.65, -6.16]). All three are steeper than -6. The interval counts
    replication noise only; N* is read off a grid with steps of sqrt(2). The ordinary least-squares standard errors
    of the two-group slopes are 0.09 to 0.16.
  - Run 1's arm with independent windows has no slope, for the reason above.
  - **FAIL** as the plan writes the test (every interval must contain the exponent). The result is reported in the
    paper as it is. Nothing was tuned to change it.
- **T5.3 (in the PDF, registered table unchanged)** `python master_1204_tests.py T5.3` → `T5.3 PASS section in appendix and SSRN file: True; slope ranges missing: none; registered Table S2 text unchanged: True`
- Build: 0 LaTeX problems; main 39, supplement 81, appendix 53 pages; `Paper1_SSRN.pdf` 173 pages;
  `test_jedc_audit_runner.py` 76/76; `verify_taiwan_numbers.py` 224 claims, 1,115 numbers, uncovered 0;
  `verify_episode_sources.py` passes; T1.1 to T3.2 and T4.2 still pass (T4.1 unchanged, see Fix 4).
- **Status:** not marked complete, because T5.2(b) does not pass everywhere and Table S2 itself was not
  regenerated. Open for the authors: whether to keep the registered table beside the post hoc one (as done), and
  whether to download the 21 registered days so the analysis can also be run on the registered archive.

### Fix 5 addendum (4 December 2026): run 3, on the registered archive

- **Why.** The Fix 5 entry left one point open: the 21 days of the registered test were not held locally. The
  authors' instruction was to look in the repository's history and on Google Drive before asking, and never to
  reduce the level of results. The days are not in git history. They are on the authors' Drive, in the folder
  `data_injection` that the registered run (`injection_test.py`) wrote on 31 October 2026, less than a minute
  before the registered result was saved (folder created 03:56:43 UTC, result stamped 03:57:25 UTC): 21 files `BTCUSDT-1m-<YYYY-MM>-06.npy` of 11,640 bytes, the 6th of each month from
  January 2025 to September 2026. Nothing was downloaded from Binance or any other outside source.
- **Check before use** (`check_against_registered` in `posthoc_noise_registered_days.py`; the run exits if it
  fails): the same 21 days; 30,219 changes, the registered `n_changes`; the window lag-one autocorrelations recorded
  in `results/I1_injection_test.json` reproduced to within 1.6e-17; and the three days that also lie in the tracked
  90-day archive (6 January, 6 February, 6 March 2025) identical to it, largest absolute difference 0.0. The files
  are in `ceiling_suite/p1_injection/data_injection/` with `SHA256SUMS`; the script refuses a file whose hash
  differs.
- **Run 3**, seed 20261206, made once, `results/I1_posthoc_noise_registered_days.json`: the design of run 2 (mean
  window subtracted, 200 replications, the same grid and failure rule) for the three arms that resample an archive.
  The simulated GARCH arms use no archive and are not repeated. Post hoc, not registered, designed after runs 1 and
  2 had been read; the paper says so. A smoke run (other seed, 40 replications, three spacings) checked that the
  script executes; it is not reported and decided nothing.

  | Arm | two groups (theory -6) | three groups (theory -10) | tagged N* | drawn excess kurtosis |
  |---|---|---|---|---|
  | independent windows | -6.01 [-6.38, -5.84] | -9.79 [-10.47, -9.46] | 181 to 1,024 | 16.6, 16.5, 16.6 |
  | moving blocks of 12 | -6.17 [-6.44, -5.85] | -9.64 [-10.41, -9.19] | 256 to 724 | 11.5, 14.0, 14.1 |
  | moving blocks of 60 | -6.38 [-6.81, -6.11] | -9.94 [-10.27, -9.47] | 181 to 1,024 | 11.0, 11.6, 11.6 |

- **In the paper:** Technical Appendix Section T13 now reports three runs. Table T7 has a third block ("Run 3: the
  registered archive (21 days), mean window subtracted"), a paragraph gives the provenance, the check, the results
  and what they do not show, and the supplement has one more sentence. The sentence that the registered days "are
  not held locally" is replaced by the fact. The registered Table S2 and its wording are unchanged. No earlier
  result was removed.
- **T5.0 (reproduction)** `REPRODUCE=1 python master_1204_tests.py T5.0` →
  `T5.0 PASS runs 1, 2 and 3 re-executed from seeds 20261204, 20261205 and 20261206; largest relative difference 0.0`
- **T5.1 (tails kept)**, now applied to run 3 as well → **FAIL in part.**
  `archive-resampling arms below 15: ['run3/block12/N=10000: 11.5', 'run3/block12/N=100000: 14.0', 'run3/block12/N=1000000: 14.1', 'run3/block60/N=10000: 11.0', 'run3/block60/N=100000: 11.6', 'run3/block60/N=1000000: 11.6']`; run 3 values `{'run3/windows': [16.6, 16.5, 16.6], 'run3/block12': [11.5, 14.0, 14.1], 'run3/block60': [11.0, 11.6, 11.6]}`.
  - Runs 1 and 2 (the 90-day archive): unchanged, every archive-resampling arm between 21.0 and 31.3.
  - Run 3 (the registered archive): independent windows draw 16.5 to 16.6, above 15; moving blocks draw 11.0 to
    14.1, below it. The archive's own excess kurtosis is 16.4, so the threshold leaves little room. Cause, computed
    without random numbers (`--describe`, saved in `results/I1_posthoc_noise_registered_days_archive.json`): a block
    inside a day covers the minutes near either end of the day in fewer positions, and seven of the ten largest
    changes of this archive fall in the first hour of one day (6 February 2026). With the blocks' coverage weights
    the archive's excess kurtosis is 13.9 (blocks of 60 minutes) and 11.8 (blocks of 300 minutes), which is what the
    block arms draw. The test is reported as failed for those two arms; nothing was tuned to change it.
- **T5.2 (slopes)**, now applied to run 3 as well → **FAIL in part**, as before. Run 3:
  `'run3/K2': {'slopes': {'windows': -6.01, 'block12': -6.17, 'block60': -6.38}, 'outside 10%': [], 'interval misses exponent': ['block60'], 'no N* at some spacing': []}, 'run3/K3': {'slopes': {'windows': -9.79, 'block12': -9.64, 'block60': -9.94}, 'outside 10%': [], 'interval misses exponent': [], 'no N* at some spacing': []`
  - Part (a), slope within 10% of the exponent: holds for all six slopes of run 3.
  - Part (b), the 95% interval contains the exponent: holds for five of the six. It fails for two groups with
    blocks of 60 ([-6.81, -6.11]), the same arm that fails in runs 1 and 2, again steeper than -6.
- **T5.3 (in the PDF, registered table unchanged)** → `T5.3 PASS section in appendix and SSRN file: True; run 3 block in both: True; slopes and interval ends missing: none; registered Table S2 text unchanged: True`
- **Uncentred limit on this archive** (deterministic diagnosis in the results file): without the subtraction of
  the mean window, independent windows would fail at the spacings 0.2, 0.16 and 0.125 for two groups and at every
  spacing for three; moving blocks at none. This is why run 3 uses the centred design of run 2.
- Build: 0 LaTeX problems; main 40, supplement 82, appendix 65 pages; `Paper1_SSRN.pdf` 187 pages;
  `test_jedc_audit_runner.py` 76/76; `verify_taiwan_numbers.py` 224 claims, 1,115 numbers, uncovered 0;
  `verify_episode_sources.py` passes. All other plan tests as before (T4.1 FAIL, see Fix 4).
- **Status:** the open point of Fix 5 about the registered days is closed. Fix 5 stays "done as a post hoc
  analysis": T5.1 now fails for the two block arms of run 3 and T5.2(b) fails for one arm in each run. The
  registered Table S2 stays as printed.

## Fix 6: observable returns against unobservable pricing errors — complete

- **In the paper:** new Section 7.5, "Observable returns and unobservable pricing errors", with Table 5 (rates,
  Fisher information over lags 8 to 20, simulated median errors, record needed for a median error of 0.01); the
  three sentences that held these numbers after Theorem 7.4 now point to it. One sentence added to the abstract
  ("Returns alone attain that rate, but in our calibration they carry thousands of times less information than
  pricing errors.") and one to the introduction (1,000 pricing errors give the post-cut budget to within 0.01; 32
  million returns do not). Written by `returns_table_1204.py` from the results file; wired in as
  `master_1204.fix6_returns`.
- **Script:** `ceiling_suite/p1_theory/raw_return_penalty.py` (new), results in
  `raw_return_penalty_results.json`. Part A re-executes, from seed 20261129, the Fisher-information and simulation
  parts of `exact_rate_check.py`. Part B (new, seed 20261204, 200 records per length) runs the pricing-error
  estimator on short records. Part C is arithmetic: record lengths in trading time, and the record the return-based
  estimator would need for an error of 0.01, extrapolated from its error at 32 million returns at the exponent
  h/2 = 0.47 of Theorem 7.4 and at the exponent 0.35 fitted to its last two record lengths.
- **Numbers:** fundamental news 4.6 times the pricing-error innovation; Fisher information 2,900 to 20,400 times
  smaller from returns; at 500,000 observations the median error is 0.0009 from pricing errors and 0.31 from returns
  (moment estimator, no admissible root in 30% of records); returns give 0.054 at 8 million and 0.033 at 32 million;
  pricing errors reach 0.01 at 1,000 observations (2.6 days of one-minute prices, 4.0 years of daily prices);
  returns do not reach it at 32 million (326 years of one-minute prices) and would need about 4.2e8 to 9.9e8
  (4,320 to 10,100 years). The last figure is an extrapolation and is labelled as one.
- **Finding: the supplement printed simulation numbers that the repository's code no longer gives.** The line
  "(d) Median absolute errors..." in the supplement's numerical checks was written from
  `exact_rate_check_results.json`, saved in commit `54607663` (29 November). Two things changed after that:
  1. The helper `post_cut_from_phi` was tightened in commit `458b641d`: a fit whose pre-cut root is outside the
     admissible interval, or whose transform is not positive, is now undefined. With the code of `54607663` the
     saved moment-estimator numbers reproduce exactly; with the current code they are higher at the shorter
     records (500,000: 0.310 with 30% of records without a root, against 0.198 with 15%; 2 million: 0.100 against
     0.087) and undefined at 125,000 (65% without a root). The numbers at 8 and 32 million (0.054, 0.033) are
     unchanged.
  2. The Whittle fits use scipy's L-BFGS-B and depend on its version. With scipy 1.16.3 the fit at 500,000 has no
     admissible root in half of the records; with scipy 1.13.1 its median is 0.231. At 2 and 8 million both give
     0.049 and 0.031.
  The pricing-error numbers and the Fisher information reproduce exactly in both environments. The supplement's
  line (d) now prints the current code's numbers and says which fits depend on the optimizer. The two numbers the
  main text quoted (0.031 at 8 million; 0.0009 from 500,000 pricing errors) were not affected. The new table uses
  only the moment estimator for returns, because it uses no numerical optimizer. `exact_rate_check_results.json`
  itself is left as saved: its part (b) needs a cone solver (cvxpy) that is not installed here, so the file cannot
  be regenerated whole on this machine.
- **T6.1** `python master_1204_tests.py T6.1` →
  `T6.1 PASS 24 table numbers re-run with /opt/anaconda3/bin/python (python 3.13.5, numpy 2.1.3, scipy 1.16.3; same versions as the saved run: True); largest relative difference 1.44e-06; printed strings identical: True; subsection and table in the main PDF: True; table numbers missing from the PDF: none`
  - A second run with `/usr/bin/python3` (python 3.9.6, numpy 2.0.2, scipy 1.13.1) gives the same 24 table numbers
    to 3 significant digits. Only the Whittle entries, which are not in the table, differ.
- **T6.2** `python master_1204_tests.py T6.2` →
  `T6.2 PASS old line (d) gone: True; new line (d) present: True; abstract sentence: True; introduction sentence: True`
- Build: 0 LaTeX problems; main 40 pages (the cap), supplement 81, appendix 53; `Paper1_SSRN.pdf` 174 pages;
  `test_jedc_audit_runner.py` 76/76; `verify_taiwan_numbers.py` 224 claims, 1,115 numbers, uncovered 0;
  `verify_episode_sources.py` passes; T1.1, T1.2, T2.1, T3.2, T4.2, T5.3 still pass.

## Fix 7 - Proposition S20.1 promoted to a main-text theorem; institutional mapping (complete, with one stated limit)

**What was done.**

- New last subsection of Section 7, "Charges, taxes and caps" (7.8), with **Theorem 7.8**, which restates parts (i),
  (iii) and (iv) of Supplement Proposition S20.1 for daily revisions: (i) a small quadratic charge is evaluated from
  one passive pricing-error record with error `O_P(n^{-1/2})`; (ii) a tax with exit and (iii) a binding turnover cap
  put a kink in the incidence, and the `(Δη)^{-(4K-2)}` lower bound applies. The statement is no stronger than the
  proposition. The proof stays in Section S20 and the theorem cites it. The theorem is placed last in Section 7 so
  that Theorems 7.1 to 7.7 keep their numbers (file names, CI messages and the Lean notes say "Theorem 7.4").
- The sentence after the theorem says what Lean checks (the desk's optimum; the bound of (ii)-(iii) for an incidence
  that is a polynomial plus a kink) and what is on paper (the sampling rate in (i)).
- Institutional-mapping paragraph in Section 7.8 and one sentence in Section 1. Both name the four settings without
  verified tags: decentralized exchanges, fragmented off-exchange pools, cross-border omnibus accounts, relabeled
  sub-accounts. The full mapping is Table T8 in the new Technical Appendix section T14 (nine stylized policies, each
  beside the nearest instrument in force and the record a supervisor needs), with its sources.
- Claims register: a row for Theorem 7.8 in Supplement Table S6; the row of the full register (Table T5) names the
  theorem.
- Pointers changed from the proposition to the theorem in Section 7.1, the overview figure and the conclusion.

**Found while doing this.** The supplement's "Formal coverage" paragraph for Proposition S20.1 said that the desk's
optimizer and the endpoint construction are proved on paper. The claims register lists Lean declarations for both
(`instrument_desk_constrained_opt`, `p1_instrument_exit_and_cap_kink_lower_bound`). The paragraph now agrees with the
register. It also records a limit of the checked statement that the old text did not: the Lean theorem says the gap
between the two budget reductions is `c_gap Δη` with `c_gap > 0`, and does not say that `c_gap` is independent of
`Δη` (in the Lean proof it is, but the statement does not expose it). That step is listed as proved on paper.

**Limit, stated in the paper.** One stylized policy, the quadratic charge, has no instrument in force of exactly that
form. Table T8 says so and names the nearest case (a levy with no threshold and no exemption). The plan's test asks
that every stylized policy map to a concrete instrument; eight of nine do, and the ninth is reported as it is.

**Facts and sources (all read on 4 December 2026).** Section 31 fee: SEC, "Section 31 transaction fees: basic
information for firms". The 2015 cap of ten new index-futures positions a day: Caixin Global, 17 February 2017.
France 2012: abstract of Colliard and Hoffmann (2017), already in the reference list. Directive 2014/65/EU Art. 48(6)
and 48(10), Delegated Regulation (EU) 2017/566, Regulation (EU) No 236/2012 Arts. 17 and 20, 17 CFR 150 (86 FR
3236): official texts. Stock Connect Northbound investor identification, 2018: HKEX. No new entry in the reference
list of the main text.

**Space.** The main text is capped at 40 pages. To stay there, the verification note after Theorem 7.4 (Fix 3) was
shortened from about 16 lines to about 10. It keeps the counts (29 declarations, 21 rows: 10 agree, 5 wider, 6
differ), names each difference in a clause, and points to Section T12 for the table. One sentence of Section 7.5
(Fix 6) was shortened; its numbers remain in Table 5. The sentence of the old Section 7.1 about a proportional tax
that no desk leaves over moved to Table T8 (row "Flat levy, every desk active") and remains in Proposition S20.1(i).
The main text is now exactly 40 pages with a full last page.

**Tests.**

```
$ python3 make_short.py && python3 build_short.py
Paper1_JEDC_main problems: 0 / Paper1_JEDC_online_supplement problems: 0 / Paper1_Technical_Appendix problems: 0 /
Paper1_Lean_Statements problems: 0; pages: main 40, supplement 82, Technical Appendix 56, Paper1_SSRN.pdf 178
$ python3 master_1204_tests.py T7.1
T7.1 PASS theorem stated in Section 7 with its three parts: True; proposition and proof kept in the supplement, claims-register row present: True; Section 7 numbering {'separation': '7.1', 'target': '7.2', 'eqcut': '7.3', 'exactrate': '7.4', 'pilot': '7.5', 'relabelmain': '7.6', 'crowding': '7.7', 'instruments': '7.8'}: True; policies mapped in Table tab:instrumentmap: ['Class halt', 'Class tags', 'Flat levy, every desk active', 'Longer revision cycle', 'Pilot', 'Quadratic charge', 'Stylized policy', 'Tax with exit', 'Turnover cap', 'Uniform cut'] -> True; Section 7 names ['decentralized exchanges', 'off-exchange pools', 'omnibus accounts', 'sub-accounts']: True; Section 1 names them: True; undefined references or citations per log: {'Paper1_JEDC_main': 0, 'Paper1_JEDC_main_anon': 0, 'Paper1_JEDC_online_supplement': 0, 'Paper1_JEDC_online_supplement_anon': 0, 'Paper1_Technical_Appendix': 0}; "??" in the delivered PDFs: 0; "Theorem 7.8 (Charges, taxes and caps)" and the mapping paragraph in Paper1_JEDC_main.pdf: True
$ python3 master_1204_tests.py T1.1 T1.2 T2.1 T3.2 T4.2 T5.3 T6.1 T6.2     -> all PASS (T6.1: 24 numbers, largest relative difference 1.44e-06)
$ python3 test_jedc_audit_runner.py                                         -> 76 / 76 checks passed
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115, uncovered 0
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
$ python3 lean_statements.py                                                -> 445 cited; 445 found; missing []
```

**Status: PASS** (T7.1), with the limit above.

## Fix 8 - trading rules that respond to policy (the Lucas critique) - complete

**What was done.**

- New Technical Appendix Section T15, "Trading rules that respond to policy", with **Proposition T15.1**. Each class
  is a mass of the desks of Supplement Section S20 with its own belief and risk parameters `(beta_i, b_i)`, which the
  supervisor does not observe. Under a quadratic charge `nu` the class keeps the share `phi_i = 1 / (1 + nu e_i)` of
  its scale, with elasticity `e_i = D_i / (b_i V_i)`; under a tax, `phi_i = (1 - tau T_i / (beta_i V_i))_+`. The
  moments are read in two ways, both covered: pre-policy moments (as Proposition S20.1), or the moments of the law
  that the chosen scales produce (a fixed point).
  - (i) A self-consistent equilibrium exists (Brouwer); the budget under the charge lies strictly between `a` and
    the pre-policy budget.
  - (ii) The pre-policy law of prices and of tagged flows depends on `(beta_i, b_i)` only through `beta_i / b_i`.
    Every retention vector in `(0,1)^K` is produced by some parameters with the same pre-policy law, so the budget
    under the charge can be any number in `(a, S_0)`. The response is not identified from pre-policy prices, with
    or without tags. Same for a tax.
  - (iii) Knife-edge: the charge is a uniform cut if and only if the elasticities are equal; then
    `theta = 1 / (1 + nu e)` and Theorem 7.1(i) applies. Pre-policy prices do not reveal `theta`. Equal `b_i` is
    not the condition.
  - (iv) Rigid limit: `1 - phi_i <= nu e_i <= 4 nu / b_i`; as the curvature grows at fixed `beta_i / b_i` the
    economy is the fixed-rule one of the main text.
  - (v) A price record made under the policy estimates the budget under the policy at the rate of Theorem 6.2(i).
- A paragraph says what this changes in the paper: a charge that is uniform across desks has a uniform effect only
  on the knife-edge; Theorem 7.8(i) rests on Proposition S20.1, which takes `(beta, b)` as common and known.
- Main text, Section 7.8: Theorem 7.8 now states that `(beta, b)` are common and known, and one sentence after it
  points to the proposition. Supplement Section S20: one sentence. Table T4 (machine-checked steps) and the archive
  table `lean_mapping_table.tex`: one row each.
- Numbers: `ceiling_suite/p1_theory/lucas_critique_check.py` writes `lucas_critique_results.json`; the section's
  Table T9 and text are written from that file by `lucas_1204.py`. The example's parameters are design choices;
  nothing is estimated.
- Lean: `PublicationRevision74.lean`, 14 theorems, with `PublicationRevision74Axioms.lean` and a correspondence note;
  added to the CI chain and to the closure audit (1,941 theorems audited, no nonstandard axiom). Lean takes the
  moments as arbitrary positive numbers. On paper only: existence in (i), positivity and continuity of the moments,
  `D_i <= 4 V_i`, the tax in (ii) for several classes, the summed bounds in (iv), and (v). The paper and the
  correspondence note say so.

**Reading of the test.** T8.1 says "as adjustment cost goes to infinity". The model has no separate adjustment cost.
The quantity that makes a rule rigid is the curvature `b_i` of the desk's objective at fixed `beta_i / b_i`, and the
test scales it by `lam`. This reading is stated in the script and in the section.

**Limits, stated in the paper.** Uniqueness of the self-consistent equilibrium is not claimed; the numerical
equilibria are the ones reached by iteration from the pre-policy scales. The proposition holds impact and
persistence `(a, kappa)` fixed; in the dealer equilibrium they move as well.

**Space.** Main text 40 pages (cap 40): the pointer costs one line and a shorter wording of part (iii) of Theorem 7.8
gives one back ("holds for the reduction and for deciding whether it binds"). Supplement 82 pages (cap 82).

**Tests.**

```
$ /opt/anaconda3/bin/python ceiling_suite/p1_theory/lucas_critique_check.py      (first and only run of the saved file)
T8.1 PASS largest difference at lam = 1e13: 1.6153745008296028e-14 ; at infinity: 0.0
T8.2 PASS pre-policy KL rate: 0.0 ; budget gap: 0.2587052253904203
part C PASS
$ lean -DwarningAsError=true PublicationRevision74.lean; lean PublicationRevision74Axioms.lean
14 theorems, each: depends on axioms: [propext, Classical.choice, Quot.sound]
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
theorems audited: 1941; nonstandard axioms: #[]
$ python3 make_short.py && python3 build_short.py && python3 lean_statements.py && (rebuild)
problems: 0 in all four documents; pages: main 40, supplement 82, Technical Appendix 60, Paper1_SSRN.pdf 182
lean_statements: 459 cited; 459 found; missing []; not elaborated []; nonstandard {}
$ LEAN_OLEAN=... SCIPY_PYTHON=/opt/anaconda3/bin/python python3 master_1204_tests.py T8.1 T8.2
T8.1 PASS fresh run with /opt/anaconda3/bin/python: largest difference 1.615e-14 at lam = 1e13 (limit 1e-10), 0.0 at infinity, bound holds in all 10 rows: True; printed strings identical to the fresh run: True; Lean (rigid_bound, rigid_bound_four, rigid_limit): exit 0, 3 of 3 receipts with the standard axioms only; section, proposition and register row in the Technical Appendix: True; pointers in Section 7.8 and the supplement: True; proposition number T15.1, archive mapping row: True; in the appendix PDF: True; in Paper1_SSRN.pdf: True
T8.2 PASS pre-policy divergence rate 0.0, kernel difference 0.0; budgets under the charge 0.637328 and 0.896033, gap 0.258705 (limit 0.1); fixed-point residuals 6.1e-16, 2.9e-16: True; printed strings identical to the fresh run: True; Lean, all 14 statements: exit 0, 14 of 14 receipts with the standard axioms only
$ python3 master_1204_tests.py T1.1 T1.2 T2.1 T3.1 T3.2 T4.2 T5.0 T5.1 T5.3 T6.1 T6.2 T7.1   -> all PASS (T4.1 fails as before, decision pending)
$ python3 test_jedc_audit_runner.py                                         -> 76 / 76 checks passed
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115, uncovered 0
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
```

**Status: PASS** (T8.1, T8.2).

## Fix 9 - class-specific price impact, of either sign - complete

**What was done.**

- New Technical Appendix Section T16, "Class-specific price impact", with **Proposition T16.1**. Each class has its
  own impact `kappa_i`, of either sign; the price moves by `sum_i kappa_i q_i y_i` in place of
  `kappa sum_i q_i y_i`.
  - (i) Prices depend on the classes only through the impact-weighted measure `sum_i kappa_i w_i delta_{r_i}`, with
    kernel `sum_i kappa_i w_i r_i^m` and budget `a + sum_i kappa_i q_i`. Dividing a class's impact by `c_i != 0` and
    multiplying its weights by `c_i` changes nothing in the price law: impacts and weights are not identified
    separately from prices.
  - (ii) With one impact for every class the statements are those of Theorems 4.1, 5.1 and 6.1.
  - (iii) A uniform cut still needs only the budget: after a cut `theta` the budget is `a + theta (S - a)`, whatever
    the impacts.
  - (iv) A halt of class `d` changes the budget by `- kappa_d q_d`. If that product is negative (a class that
    supplies liquidity against its own rule), the halt raises the budget.
  - (v) The wedge that remains with tags: two classes with one memory. Moving `d / q_1` of impact to the first and
    `d / q_2` away from the second leaves the joint law of prices and tagged flows unchanged, and changes the budget
    after a halt of the first class by `d`. With distinct memories, tagged flows identify every impact.
  - (vi) Stability with impacts of both signs: budget below one is necessary but no longer sufficient; a small-gain
    condition is sufficient and is preserved by uniform cuts.
- Paragraphs on what this changes, a structural reading (execution shares), and the printed Taiwan estimates read
  through the proposition. No data file was opened: the section uses only the estimates already printed in
  Section 8.2 and Supplement Section S15. At those point estimates all three impact-weighted weights are positive
  (dealers' impact and response are both negative); the dealers' interval contains zero. The section says so.
- Main text, Section 8.2: one clause, "(Proposition T16.1 treats such impacts)", at the end of the sentence on
  class-specific impacts. Supplement Section S15: one sentence. Table T4 and the archive table
  `lean_mapping_table.tex`: one row each.
- Numbers: `ceiling_suite/p1_theory/heterogeneous_impact_check.py` writes `heterogeneous_impact_results.json`; the
  section's Table T10 and text are written from that file by `hetimpact_1204.py`. Design C1 is the printed Taiwan
  point estimates; design C2 is a stated stress design, not an estimate.
- Lean: `PublicationRevision75.lean`, 11 theorems, with `PublicationRevision75Axioms.lean` and a correspondence note;
  added to the CI chain and to the closure audit (1,952 theorems audited, no nonstandard axiom). On paper only: that
  the price law is a function of the kernel, the identification of a signed measure from its moments, the
  identification of every impact when the memories are distinct, the necessity of budget below one, and the passage
  from the bound on the loop gain to stability. The paper and the correspondence note say so.

**Rule for T9.2, fixed before the run.** 400 paths of length 20,000, seed 20261204, autocovariances at lags 0 to 20,
pass if every standardized difference from the exact value is below 4 in absolute value. Debugging used a `--dry`
flag, another seed and a scratch file; the saved file is the first official run.

**A correction made during the rebuild.** The first wording of the main-text pointer broke the sentence that the
Taiwan numbers check anchors on (audit check 75: one number uncovered). The pointer was moved to the end of the
sentence, the anchored words are as before, and the check passes.

**Space.** Main text 40 pages (cap 40), checked by a trial compile before the build. Supplement 82 pages (cap 82).
Technical Appendix 64 pages (no cap). `Paper1_SSRN.pdf` 186 pages.

**Tests.**

```
$ /opt/anaconda3/bin/python ceiling_suite/p1_theory/heterogeneous_impact_check.py   (first and only run of the saved file)
T9.1 PASS largest difference 3.3306690738754696e-15
part B PASS
T9.2 PASS  {'C1': 1.165805165055721, 'C2': 2.482777071701703}
part D PASS
$ lean -DwarningAsError=true PublicationRevision75.lean; lean PublicationRevision75Axioms.lean
11 theorems, each: depends on axioms: [propext, Classical.choice, Quot.sound]
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
theorems audited: 1952; nonstandard axioms: #[]
$ python3 make_short.py && python3 build_short.py && python3 lean_statements.py && (rebuild)
problems: 0 in all four documents; pages: main 40, supplement 82, Technical Appendix 64, Paper1_SSRN.pdf 186
lean_statements: 470 cited; 470 found; missing []; not elaborated []; nonstandard {}
$ LEAN_OLEAN=... SCIPY_PYTHON=/opt/anaconda3/bin/python python3 master_1204_tests.py
T9.1 PASS fresh run with /opt/anaconda3/bin/python: largest difference 3.331e-15 over 12 kernel/impulse/budget/spectrum cases, 2 dealer equilibria and 6 hard pairs (limit 1e-12): True; printed strings identical to the fresh run: True; Lean, all 11 statements: exit 0, 11 of 11 receipts with the standard axioms only; section, proposition and register row in the Technical Appendix: True; pointers in Section 8.2 and the supplement: True; proposition number T16.1, archive mapping row: True; in the appendix PDF: True; in Paper1_SSRN.pdf: True
T9.2 PASS C1: signs True, stationary law True, budget 0.972647, largest |z| 1.166 (limit 4); C2: signs True, stationary law True, budget 0.614756, largest |z| 2.483 (limit 4); 400 paths of length 20000, seed 20261204: True; design C1 equals the estimates printed in the main text and the supplement: True; printed strings identical to the fresh run: True
T1.1 T1.2 T2.1 T3.1 T3.2 T4.2 T5.0 T5.1 T5.3 T6.1 T6.2 T7.1 T8.1 T8.2   -> all PASS
T4.1 FAIL (decision pending, as before); T5.2 FAIL in part (as before)
$ python3 test_jedc_audit_runner.py                                         -> 76 / 76 checks passed
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115, uncovered 0
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
```

**Status: PASS** (T9.1, T9.2).

## Fix 10 - daily estimates and feedback inside the day - complete, with stated limits

**What was done.**

- New Technical Appendix Section T17, "Daily estimates and feedback inside the day", with **Proposition T17.1**
  (temporal aggregation). The economy of Section 3 runs at a period of one minute; a day has `n` minutes; the
  supervisor sees the daily close and the day's tagged flows.
  - (i) The persistence `rho` of the minute economy (the root of the loop gain equal to one above the memory rates)
    satisfies `max(S, r_max) <= rho <= 1 - (1 - S)(1 - r_max)`, with equality on the right for one class and `a = 0`.
  - (ii) The impulse response satisfies `0 <= psi_m <= rho^m`, and `psi_m rho^(-m)` tends to `1 / mu`.
  - (iii) The share of the daily close that the previous day's record can predict is at most
    `R^2_n <= rho^(2n) / (1 - rho^2)`.
  - (iv) No bound on the budget follows: for every budget below one there are minute economies whose daily record
    shows a feedback as small as one likes.
- Table T11 (population value of the daily estimator on a grid fixed in advance: budgets 0.5, 0.75, 0.85 and ten
  memory half-lives from 1 to 1,950 minutes), a simulated panel (T10.1), a reading of the Taiwan figure, and a
  calibration of the fold of Supplement Theorem S8.1.
- Main text, Section 8.2: one sentence, "Nor does a daily estimate bound feedback that closes within the day
  (Proposition T17.1)." Supplement Section S15: one sentence. Table T4 and the archive table
  `lean_mapping_table.tex`: one row each.
- Numbers: `ceiling_suite/p1_theory/temporal_aggregation_check.py` writes `temporal_aggregation_results.json`; the
  section is written from that file by `aggregation_1204.py`. No data file was opened; the Taiwan figure used is the
  printed `0.0017`.
- Lean: `PublicationRevision76.lean`, 10 theorems, with `PublicationRevision76Axioms.lean` and a correspondence note;
  added to the CI chain and to the closure audit (1,962 theorems audited, no nonstandard axiom). On paper only: that
  the root exists and is unique, the limit `psi_m rho^(-m) -> 1/mu`, the split of the close into the day's shocks
  and a part known at the previous close, the equality case of part (iii), and that `rho` is the spectral radius.
  The paper and the correspondence note say so.

**Rule for T10.1, fixed in the script before any value was computed.** One class, `a = 0`, budget 0.75, `n = 390`;
primary design a memory half-life of 60 minutes; companions half-lives of 5 and 390 minutes; a panel of 300
independent stocks, 1,000 days after a burn-in of 20, Gaussian shocks, seed 20261204; the daily estimator with stock
fixed effects; pass if the panel estimate of the primary design lies in `[0.0005, 0.01]`. Debugging used the `--dry`
flag, another seed and a scratch file; the saved file is the first official run. `--reproduce` repeats it elsewhere
and the script refuses to overwrite the saved file.

**Limits, as the paper states them.**

- The plan's test fixes the budget and leaves the memory free. T10.1 passes in the primary design (0.00513) and the
  two companions fall outside the window (4.9e-05 at 5 minutes, below; 0.012 at 390 minutes, above). On the grid at
  budget 0.75 the population value is inside the window at half-lives of 30, 60 and 120 minutes only.
- There is no fixed attenuation factor. The ratio of the budget to the daily estimate is 1.4e25, 3.8e7 and 5,464 at
  half-lives of 1, 5 and 15 minutes, 495, 153 and 92 at 30, 60 and 120 minutes, and between 66 and 75 from 240
  minutes on. A factor between 100 and 1,000 is one case among several.
- The section does not reconcile the Taiwan figure with a fragile intraday market; it shows that the daily figure
  does not tell such economies apart from a loop that closes across days. The supervisor in the section observes the
  model's pricing error, the Taiwan estimator a proxy; the designs have `a = 0`, so their daily closes are close to
  white noise, whereas the Taiwan proxy has a daily persistence of 0.97. Whether feedback inside the day is present
  in Taiwan needs tagged intraday data, which the paper does not have.
- `n = 390` was used. The Taiwan session is shorter, and the grid was not run at its length.
- Theorem S8.1 does not say the budget reaches one at the fold: in the calibration the budget at the threshold is
  0.796 and the conditional variance 1.162 of the fundamental variance. The primitives are stated design choices.
- One stock does not determine the estimate: in the primary design 61% of single-stock estimates lie in the window
  and 18% are negative.

**A correction made during the rebuild.** The first supplement pointer (three lines after Theorem S8.1) took the
supplement to 83 pages (audit check 38 failed). It was replaced by one sentence in Section S15; the supplement is
82 pages and the check passes.

**Space.** Main text 40 pages (cap 40). Supplement 82 pages (cap 82). Technical Appendix 69 pages (no cap).
`Paper1_SSRN.pdf` 191 pages.

**Tests.**

```
$ /opt/anaconda3/bin/python ceiling_suite/p1_theory/temporal_aggregation_check.py   (first and only run of the saved file)
part A passed: True; part C (T10.1) passed: True; part D passed: True
$ lean -DwarningAsError=true PublicationRevision76.lean; lean PublicationRevision76Axioms.lean
10 theorems, each: depends on axioms: [propext, Classical.choice, Quot.sound]
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
theorems audited: 1962; nonstandard axioms: #[]
$ python3 make_short.py && python3 build_short.py && python3 lean_statements.py && (rebuild)
problems: 0 in all four documents; pages: main 40, supplement 82, Technical Appendix 69, Paper1_SSRN.pdf 191
lean_statements: 480 cited; 480 found; missing []; nonstandard {}
$ LEAN_OLEAN=... SCIPY_PYTHON=/opt/anaconda3/bin/python python3 master_1204_tests.py
T10.1 PASS fresh run with /opt/anaconda3/bin/python: primary design S = 0.75, half-life 60 minutes, 300 stocks, 1000 days, seed 20261204: True; daily panel estimate 0.005127 (bootstrap s.e. 0.000323, population value 0.004898) in [0.0005, 0.01]: True; companions, not part of the rule: half-life 5: panel 4.89e-05 (s.e. 0.00022, population 1.99e-08), inside the window: False; half-life 390: panel 0.0117 (s.e. 0.00062, population 0.0106), inside the window: False; proposition checks and fold calibration (largest V/sigma_F^2 1.1621, budget at the fold 0.7957): True; fresh run equals the saved results: True; printed strings identical: True; Lean, all 10 statements: exit 0, 10 of 10 receipts with the standard axioms only; section, proposition and register row in the Technical Appendix: True; pointers in Section 8.2 and the supplement, Taiwan figure still printed: True; proposition number T17.1, archive mapping row: True; in the appendix PDF: True; in Paper1_SSRN.pdf: True
T1.1 T1.2 T2.1 T3.1 T3.2 T4.2 T5.0 T5.3 T6.1 T6.2 T7.1 T8.1 T8.2 T9.1 T9.2   -> all PASS
T4.1 FAIL (register rows kept, by the authors' rule that no result is removed); T5.1 and T5.2 FAIL in part (as before)
$ python3 test_jedc_audit_runner.py                                         -> 76 / 76 checks passed
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115, uncovered 0
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
```

**Status: complete.** T10.1 PASS in the design fixed before the run; the pass depends on the memory, which the plan's
test leaves free, and the paper says so.

## Fix 11 - the trailing-mean filter and the sign of the foreign response - partly done (T11.1 PASS; T11.2 not run; T11.3 does not pass)

**What the plan asks.** Remove the trailing 60-day demeaning from the empirical pipeline, run ADF and KPSS tests on
every stock's class-flow series, and plot the response at lags 0, 1, 2, 3, 5 to settle whether the first-differenced
estimate of -0.0063 is over-differencing noise or contrarian rebalancing at short horizons.

**What was done, and why not more.** The pipeline is registered (`p1t_executor.py`, `p1m_core.py`); the registered
estimates stay in the paper as they are and the pipeline was not changed. Everything below is post hoc, labelled so
in the paper, and uses no holdout data.

- `ceiling_suite/p1_empirics/p1_stationarity_checks.py`, Part A1: synthetic panels with no feedback (class flows are
  noise independent of prices) pass through the exact preprocessing and the exact estimator. 300 stocks, 982 days,
  20 panels, seed 20261204. Sum of the five price coefficients, mean over panels (standard deviation across panels):
  random walk with the registered proxy 0.9728 (0.0005); the same panels with the first-differenced proxy -0.0035
  (0.0035); white noise with the registered proxy -0.0047 (0.0037). The registered filter turns a unit root with no
  feedback into a persistence of 0.97, the figure the paper reports for Taiwan (0.972); the estimated feedback
  budget in those panels is below 2e-7 in absolute value. So the persistence is produced by the filter, and the budget is
  not.
- Part A2: the level model at the saved development estimates was simulated and estimated in both specifications
  (seed 20261205). First-differencing a level response gives a foreign response of +0.110 (0.023), 46% of the level
  value and of the same sign. Over-differencing therefore does not produce the change of sign.
- Part A3 (`--a3`, seed 20261206): the saved development-period distributed-lag estimates (ten lags) were taken as
  the economy. The identity `sum_j beta_j x_{t-j} = (sum beta) x_{t-1} - sum_{j>=2} (sum_{k>=j} beta_k)
  (x_{t-j+1} - x_{t-j})` splits each rule into a response to a standing deviation and a response to recent changes.
  For foreign investors the sum is 0.341 [0.303, 0.378] and the implied response to the last change is -1.576,
  inside the interval of the saved first-differenced estimate (-1.530 [-1.817, -1.237]); the same holds for trusts;
  for dealers it does not. The simulation reproduces both signs for all three classes and the size of the foreign
  first-differenced estimate (-1.238 against [-1.817, -1.237], at the edge), and it does not reproduce the size of
  the foreign level estimate (0.186 against 0.237 [0.207, 0.267]).
- Part B (per-stock ADF and KPSS, per-stock persistence, a pooled rule with both terms, local projections at lags
  0, 1, 2, 3, 5, and the rules on price-equation innovations) needs the development panel, 2013 to 2016. That panel
  is not held with the replication files as a panel; it exists as about two thousand cached exchange responses in
  the authors' Drive folder `P1T_raw`. The code is written and tested offline on a synthetic economy with two
  horizons (`test_p1_stationarity_checks.py`, 10 checks pass), and `P1_Stationarity_Colab.ipynb` (built by
  `make_stationarity_notebook.py`, tested by `test_p1_stationarity_notebook.py`) runs it on the cached responses,
  refuses any request after 30 December 2016 and saves `p1_stationarity_results.json`. **It has not been run.** When
  the authors run it, the results file goes to `ceiling_suite/p1_empirics/results/` and T11.2 and T11.3 then read
  it.
- Paper: `stationarity_1204.py` (wired as `master_1204.fix11_stationarity`) adds Technical Appendix Section T18,
  "The trailing-mean filter and the sign of the foreign response: a post hoc analysis", with Tables T12 and T13, one
  sentence in Section 8.3 of the main text and one in the supplement. The section says what was not run.

**Rules fixed in the script before the values were computed.** T11.1: PASS if the absolute mean over panels of the
sum of the five price coefficients is below 0.02 for the random walk with the first-differenced proxy (the cleaned
pipeline on a price with a unit root and no feedback); the other two designs are reported with the same statistic.
A2: the change of sign is "what over-differencing produces" only if the simulated first-differenced foreign response
is negative. A3: the two-horizon reading "accounts for the two saved foreign estimates" if the simulated foreign
response has the sign of the saved estimate in both specifications and its mean lies inside the saved 95% interval
in both. T11.2: PASS if, for every class, more than 90% of stocks have `|r| < 1` and an ADF p-value below 0.05 in
the first-differenced specification. T11.3: PASS if the foreign response has the same sign under the registered
level proxy and under the innovations, both 95% intervals excluding zero.

**Limits, as the paper states them.**

- T11.1 passes for the cleaned pipeline and for white noise through the registered pipeline. A random walk through
  the registered pipeline gives 0.9728, so the registered specification does not meet the plan's bound. It stays in
  the paper, by the authors' rule that no registered result is removed, with that value printed beside it.
- T11.2 was not run. No statement about the share of stationary stocks is made in the paper.
- T11.3 does not pass. On the saved development estimates the foreign response is +0.2375 in levels and -1.530 in
  first differences. The paper reads this as two horizons (a positive response to a standing deviation and a larger
  negative response to the last day's change) and states three things that stay open: the rule fixed for the A3
  simulation was not met (the level size is not reproduced), the dealers' implied response is outside its interval,
  and the innovations specification has not been run.
- The holdout's first-differenced estimate (-0.0063 [-0.0090, -0.0041]) is a changes-only model; the analysis here
  uses development data and synthetic panels only and does not re-estimate anything on the holdout.

**Changes made during debugging, before the official runs.** (1) A smoke run of A1 with another seed and a small
panel used a random-walk index; the estimated betas then leak a small random-walk component into a white-noise
level. The design was changed to a constant index before the official run; the docstring says so. (2) The first
build failed: a table 126pt too wide and a stray `$` in a table cell. The cells are now built as complete strings
and both tables are scaled to the line width. (3) Audit check 58 forbids one word in the main text, the supplement
and the Technical Appendix; the first draft of the section used it. The section was reworded ("panels with no
feedback") and the pass now aborts if the word appears.

**Found and not changed.** `ceiling_suite/p1_empirics/make_p1m_notebook.py` asserts the executor's SHA-256 of
21 November (`8d8a70a3...`) and no longer imports under the executor's current recorded version (`7dbadc5e...`,
changed in commit `28efa9fe`), so `test_p1m_notebook.py` and `test_p1m_a1_notebook.py` cannot be imported as they
are. The new notebook test puts a stub module in place before importing the synthetic-panel helper and says so. The
older files were left as they are.

**Space.** Main text 40 pages (cap 40). Supplement 82 pages (cap 82). Technical Appendix 72 pages (no cap).
`Paper1_SSRN.pdf` 194 pages.

**Tests.**

```
$ /opt/anaconda3/bin/python ceiling_suite/p1_empirics/p1_stationarity_checks.py         (first and only run of the saved file)
rw_trailing sum_a 0.97276; rw_differenced sum_a -0.00355; wn_trailing sum_a -0.00465; T11_1_passed: true
A2: level 0.2352, first-differenced 0.1096; sign_change_is_what_over_differencing_produces: false
$ /opt/anaconda3/bin/python ceiling_suite/p1_empirics/p1_stationarity_checks.py --a3    (first and only run of the saved file)
two_horizon_reading_accounts_for_the_foreign_estimates: false
$ /opt/anaconda3/bin/python ceiling_suite/p1_empirics/test_p1_stationarity_checks.py    -> 10 of 10 checks pass
$ /opt/anaconda3/bin/python ceiling_suite/p1_empirics/test_p1_stationarity_notebook.py  -> all checks pass
$ python3 make_short.py && python3 build_short.py && python3 lean_statements.py && (rebuild)
problems: 0 in all four documents; pages: main 40, supplement 82, Technical Appendix 72, Paper1_SSRN.pdf 194
$ LEAN_OLEAN=... SCIPY_PYTHON=/opt/anaconda3/bin/python python3 master_1204_tests.py
T11.1 PASS fresh run with /opt/anaconda3/bin/python: 300 stocks, 982 days, 20 panels, seed 20261204; sum of the five price coefficients, mean over panels: random walk with the first-differenced proxy -0.0035 (rule: absolute value below 0.02: True); white noise with the registered proxy -0.0047 (below 0.02: True); random walk with the registered proxy 0.9728 (below 0.02: False; the registered specification stays in the paper, with this value printed beside it); fresh run equals the saved results: True; printed strings identical: True; section in the Technical Appendix: True; pointers in Section 8.3 and the supplement: True; in the appendix PDF: True; in Paper1_SSRN.pdf: True
T11.2 FAIL NOT RUN: the per-stock tests need the development panel (2013-2016), which is not held with the replication files as a panel; P1_Stationarity_Colab.ipynb runs them and has not been run; offline tests of the per-stock code and of the notebook: [True, True]; the paper states that these tests were not run
T11.3 FAIL the innovations specification was NOT RUN (it needs the development panel; notebook of T11.2); on the saved estimates the sign is not stable across the level and the first-differenced specifications; saved development estimates of the foreign response: level 0.2375 [0.2065, 0.2668], first-differenced -1.5302 [-1.8173, -1.2366]: same sign False; over-differencing a level response gives 0.1096 (same sign as the level response: True); saved distributed lags: response to a standing deviation 0.3411 [0.3031, 0.3776], implied response to the last change -1.5760; simulation at the saved distributed lags reproduces both signs: True, both sizes (rule fixed before the run): False
T1.1 T1.2 T2.1 T3.1 T3.2 T4.2 T5.0 T5.3 T6.1 T6.2 T7.1 T8.1 T8.2 T9.1 T9.2 T10.1   -> all PASS
T4.1 FAIL (register rows kept); T5.1 and T5.2 FAIL in part (as before)
$ python3 test_jedc_audit_runner.py                                         -> 76 / 76 checks passed
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115, uncovered 0
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
```

**Status: partly done.** T11.1 PASS. T11.2 NOT RUN (the notebook is ready; the authors run it). T11.3 does not pass
on the saved estimates; the diagnosis is in the paper with what stays open.


## Fix 12 - powered identification or a cut - decision gate recorded; nothing removed (T12.1 not run; T12.2 FAIL by the authors' rule)

**What the plan asks.** Either Path A, a test on high-frequency tagged data (at least 1e5 observations per asset)
or on a clean regulatory shock, with ex-ante power of at least 80%; or Path B, remove every holdout hypothesis table
with power below 80% (Table S5) and keep the calibration and the simulations. Hard rule 4 of the plan: inspect the
repository for high-frequency tagged data first; if none is suitable, default to Path B or ask.

**The gate.** Inspected on 4 December 2026:

- The only record of trades tagged by trader at high frequency is the record of the registered Test H1
  (`thesis/evidence/h1_hyperliquid.py`: wallet-tagged trades on 30 Hyperliquid perpetuals). The registered test P1H
  (`ceiling_suite/p1_empirics/P1H_spec.md`, registered 3 December 2026 with the author's approval) uses exactly that
  record, in five-minute bars. Both are sealed: `H1_unlock.json` and `P1H_unlock.json` read 0, H1's analysis cannot
  open before 10 December 2026, and P1H refuses to start until H1 has been run. No trade of the record was read.
- The Binance class ratios are five-minute position ratios, not flow tagged by trader; their registered tests are in
  the paper (4 of 11 pass). The Binance perpetuals test is inconclusive; its prospective replication opens after
  14 February 2027.
- The Taiwan record is daily.
- No regulatory-shock design with analysed data is in the repository (`P1B_spec_DRAFT.md` is a draft, not
  registered, and did not pass its power check before any outcome data were read; the paper says so).

**Decision.** Neither path was taken in full, for two rules the authors set.

- Path A cannot be run now: its only data are sealed until their date, and the hard rules forbid opening them or
  registering or amending a test without the author's approval. Path A is in fact under way as P1H. P1H's registered
  specification has no power figure: Section 6 is a self-test on synthetic markets (large feedback passes, no
  feedback and order splitting fail, small feedback of 0.002 fails the first test). Ex-ante power of 80% is
  therefore not established for it, and adding a power study to a registered specification would be an amendment.
  **Proposal for the authors, not done:** a power study of P1H on synthetic markets across effect sizes, filed as an
  approved amendment before H1 opens on 10 December 2026.
- Path B was not applied: the authors' instruction for this revision is that no result is removed, and the hard
  rules keep registered outcomes in the paper verbatim. Table S5 and the two holdout tests stay.

**What the paper already says, unchanged by this fix.** Section 8.3 of the main text and the paragraph after Table
S5 in the supplement print the post hoc power: 0.10 for the registered statistic and 0.04 for the reverse-causality
check against feedback of the estimated size, and about 9% rather than the anticipated 98% at the registered minimum
effect. The main text says the check "can neither confirm nor exclude feedback of the estimated size", that the
trust response "has no out-of-sample support", and quotes the registered sentence "We do not claim that tagged flow
in Taiwan responds to price deviations." No paper text was changed for Fix 12.

**Tests.**

```
$ python3 master_1204_tests.py T12.1 T12.2
T12.1 FAIL NOT RUN: the only record of trades tagged by trader at high frequency in the repository is the sealed record of the registered Test H1, to be used by the registered test P1H (counters: H1 0, P1H 0; both 0: True); it cannot be opened before 10 December 2026 and was not read. The registered P1H specification states a power figure: False; it has a self-test on synthetic markets only, so ex-ante power of 80% is not established. Other new data are a proposal for the authors and were not fetched.
T12.2 FAIL holdout tests with power below 80% left in the file: 2 (the registered statistic and the reverse-causality check; power 0.10 and 0.04 by the post hoc simulation); the registered table is kept by the authors' rule that no result is removed: table in the supplement True; power printed in Section 8.3 True and beside the table True
```

**Status: not done as the plan words it.** T12.1 NOT RUN (the data are sealed). T12.2 FAIL (two holdout tests with
power below 80% stay in the file, by the authors' rule, with their power printed beside them). The release gate's
empirical line "zero uncollected or void tests" fails for the same reason as T4.1.

## Fix 13 - audits with fines, and repeated surveillance - complete, with stated limits

**What the plan asks.** (1) Add a random audit with a penalty (or a staked trader identifier), with audit
probability `p_a` and fine `F`, and derive the minimum `p_a F` that makes truthful tagging a strict equilibrium with
a positive tag value. (2) Extend Theorem 7.7 to a repeated game with discount factor `delta_S` and grim-trigger or
bounded punishment, and say when repetition removes the one-shot zero-monitoring collapse. (3) Formalize the
threshold in Lean 4.

**What was done.** Technical Appendix Section T19, "Audits with fines, and repeated surveillance", with two
propositions, their proofs, two tables, a numerical check and the list of what is machine-checked
(`enforcement_1204.py`, wired as `master_1204.fix13_enforcement`). One sentence in Section 7 of the main text, one
in the supplement, one clause in the scope paragraph of Section T-`app:relabel`.

- **Proposition T19.1 (audits and fines).** Setting of Supplement Proposition S9.3; routed activity is audited with
  probability `p_a` and fined `f` per routed unit; `pi = p_a f` (the plan's `p_a F`; the letter `F` is already the
  fixed cost of a record in that proposition). (i) Harmful traders route `min{1, (b_H d - pi)^+ / c_R}`; truthful
  tagging is the unique best response if and only if `pi >= b_H d`, where `d` is the label gap. (ii) Class tags
  attain the audit-trail value `V_A` if and only if `pi >= b_H`. (iii) Closed forms of the tag value below the
  threshold. (iv) `max{V_C(c_R, 0), V_A min(1, pi / b_H)} <= V_C(c_R, pi) <= min{V_A, V_C(c_R, 0) + V_A pi / b_H}`,
  so the value tends to that of Proposition 7.6 as `pi -> 0`, to zero as `pi` and `c_R` vanish together, and to
  `V_A min(1, pi / b_H)` as `c_R -> 0`.
  **The threshold is not the plan's `p_a F >= c_R^*`.** The exact threshold is the private gain, `p_a f >= b_H d`,
  and the routing cost does not enter it. That is the result: cheap relabeling is where audits do the most.
  A stake `S` per unit of activity caps the fine: full value needs `p_a S >= b_H`. A convex fine leaves the
  threshold where it is.
- **Proposition T19.2 (repeated surveillance).** The game of Supplement Proposition S11.2 with the one-sided
  Gaussian test, repeated with discount factor `delta_S`. The supervisor commits to a rule: monitor in normal
  periods; after a normal period without a rejection, `T` periods of a restriction that costs the group `B` and the
  supervisor `K` per period (`T` infinite is a grim trigger). (i) The group faces the one-shot problem with the
  inquiry cost replaced by `L_eff = L - delta_S (V_n - V_p)`, and `V_n - V_p = a_T (B - l) / (1 + delta_S (1 - P)
  a_T)`. (ii) Full separation is optimal if and only if `delta_S a_T (B - L) >= L` (`delta_S >= L / B` for a
  permanent restriction); the condition does not involve `N`. (iii) The supervisor's value of the rule is then
  positive if and only if `v > delta_S (1 - P_1) K a_T`, hence for all large `N`, where the one-shot committed
  payoff is negative. (iv) `|delta_S (V_n - V_p)| <= delta_S max(B, L) / (1 - delta_S)`, so the one-shot game is the
  limit as `delta_S -> 0`.
- **Numbers** (`ceiling_suite/p1_theory/enforcement_check.py`, one official run, `enforcement_results.json`). 400
  random economies (267 below the threshold, 133 at or above): no policy on a refined grid beats the closed form by
  more than 1e-15; the best grid policy is short of it by at most 1e-7 of `V_A`; the value at a zero fine equals the
  closed form of Proposition S9.3; the bounds and the three limits hold. Repeated game, 456 combinations: the solved
  effective stake is nonpositive exactly where the inequality holds (204), the solved distance is the one-shot
  optimum at the solved stake, the formula of (i) holds to 1e-12; where the inequality fails (252) the group is
  below half of `delta_0` at 246 and within one grid step of `delta_0` at 5. At `delta_S = 0.9`, `B = 2 L` the
  supervisor's value is 8.50 at `N = 1e4, 1e6, 1e8` against a one-shot committed payoff of about -0.10. At
  `N = 1e6` the solved distance is 0.001670, 0.001380, 0.001360, 0.001355 at `delta_S = 0.1, 0.01, 0.001, 0.0001`,
  and the one-shot optimum is 0.001355.
- **Lean.** `PublicationRevision77.lean`: nineteen statements, each from `propext`, `Classical.choice` and
  `Quot.sound` alone; `PublicationRevision77Axioms.lean`; `PublicationRevision77_CORRESPONDENCE.md`; added to the CI
  chain (`.github/workflows/ci.yml`) and to `PublicationRevisionClosureAudit.lean` (1,981 theorems audited, no
  nonstandard axiom); two rows in Table T4 and one row in `lean_mapping_table.tex`. `lean_statements.py`: 499 names
  cited, 499 found.
- **References.** Becker (1968) and Green and Porter (1984) are cited in the text of the section with journal,
  volume and pages, as the Lucas (1976) citation of Section T15 is; both were checked against a bibliographic
  search on 4 December 2026 (title, authors, year, journal).

**Rules fixed in the script before the values were computed.** Part A: A1 the refined grid maximum never exceeds
the closed form by more than 1e-9 and is short of it by at most 1e-6 `V_A`; A2 the closed-form policy attains it to
1e-10; A3 the threshold; A4 the bounds; A5 the zero-fine value equals the closed form of Proposition S9.3; A6 the
three limits. Part B: B1 the solved stake is nonpositive exactly when the inequality holds, and the solved distance
is then `delta_0`; B2 the solved distance is the one-shot optimum at the solved stake and the formula for the gap
holds to 1e-9; B3 the myopic limit; B4 separation and a positive supervisor's value at `delta_S = 0.9`, `B = 2 L`
where the one-shot committed payoff is negative. T13.1 passes if all hold.

**Changes made during the dry runs, before the official run.** (1) A1 first used a single 401 x 401 grid with a
tolerance of 2e-3 `V_A`; a dry run with another seed was short by 2.4e-3 at a kink of the objective. The grid is now
refined three times around its best point and the tolerance is 1e-6. (2) B1 first asked for "distance equal to
`delta_0` exactly when the inequality holds". That is true and cannot be seen on a grid: at `N = 1e6` the slope of
the power at `delta_0` is below any floating-point number, so a small positive stake moves the optimum by less than
a grid step (seven of 456 points in the dry run, four of them exact ties). The check was restated on the sign of the
solved stake, which is what the proof uses. Both changes are recorded in the script's docstring.

**Limits, as the paper states them.**

- The supervisor commits to the rule, as it commits to `alpha` in the one-shot result. Whether it would carry out a
  restriction that costs it `K` per period without commitment is not analysed. No subgame-perfect statement is
  made.
- Part (ii) of T19.2 is about exact separation. When its condition fails, the group's distance solves the one-shot
  problem at a positive effective stake; how far below `delta_0` that is depends on the stake and on `N`.
- The restriction must cost the group more than an inquiry (`B > L`), otherwise nothing is sustained. `B`, `K` and
  `T` are taken as given.
- In T19.1 an audit reveals routing with certainty and never fines a benign trader, the supervisor knows `b_H`, and
  the audit probability and the cost of audits are not chosen inside the model.
- On paper only: that a behaviour is optimal exactly when it attains the maximum in the equation for the values;
  the optimal policy and the closed forms of T19.1(iii) and the case `n-bar < 0` of its bounds; the properties of
  the Gaussian test; the limits; the convergence of minimizers. The numbers are computed, not proved.

**Space.** The first build had main text 41 pages and supplement 83. Of eleven wordings of the main-text pointer
tried in a scratch compile only the two shortest kept 40 pages; the pointer is now "Section T19 adds audits and
repetition." The supplement pointer was shortened to one sentence. Main text 40 pages (cap 40). Supplement 82 pages
(cap 82). Technical Appendix 78 pages (no cap). `Paper1_SSRN.pdf` 200 pages.

**Tests.**

```
$ /opt/anaconda3/bin/python ceiling_suite/p1_theory/enforcement_check.py           (first and only run of the saved file)
part A {'A1': True, 'A2': True, 'A3': True, 'A4': True, 'A5': True, 'A6': True}
part B {'B1': True, 'B2': True, 'B3': True, 'B4': True} threshold points 456 disagreements 0
T13.1 PASS
$ lean -DwarningAsError=true PublicationRevision77.lean; lean PublicationRevision77Axioms.lean
19 theorems, each: depends on axioms: [propext, Classical.choice, Quot.sound]
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
theorems audited: 1981; nonstandard axioms: #[]
$ python3 make_short.py && python3 build_short.py && python3 lean_statements.py && (rebuild)
problems: 0 in all four documents; pages: main 40, supplement 82, Technical Appendix 78, Paper1_SSRN.pdf 200
lean_statements: 499 cited; 499 found; missing []; nonstandard {}
$ LEAN_OLEAN=... SCIPY_PYTHON=/opt/anaconda3/bin/python python3 master_1204_tests.py
T13.1 PASS fresh run with /opt/anaconda3/bin/python: 400 economies, seed 20261204: True; checks A1-A6 {'A1': True, 'A2': True, 'A3': True, 'A4': True, 'A5': True, 'A6': True}, B1-B4 {'B1': True, 'B2': True, 'B3': True, 'B4': True}; zero-fine value equals the closed form of Proposition S9.3 to 1.1e-16 and the three limits of the tag value hold: True; repeated game at N = 1e+06, solved distance by discount factor: 0.001670 at 0.1, 0.001380 at 0.01, 0.001360 at 0.001, 0.001355 at 0.0001, one-shot optimum 0.001355: True; threshold grid: 456 points, disagreements 0; fresh run equals the saved results: True; printed strings identical: True; section, both propositions with proofs, register rows and scope clause in the Technical Appendix: True; pointers in Section 7 and the supplement: True; proposition numbers T19.1 and T19.2, archive mapping row: True; in the appendix PDF: True; in Paper1_SSRN.pdf: True
T13.2 PASS Lean, all 19 statements: exit 0, 19 of 19 receipts with the standard axioms only; forbidden tokens in the file: []; the theorems of the file are the ones cited: True; correspondence note: True; in the CI chain and the closure audit: True
the other tests, unchanged in status: PASS T1.1, T1.2, T2.1, T3.1, T3.2, T4.2, T5.0, T5.3, T6.1, T6.2, T7.1, T8.1, T8.2, T9.1, T9.2, T10.1, T11.1
FAIL as recorded under their fixes: T4.1, T5.1, T5.2, T11.2, T11.3, T12.1, T12.2
$ python3 test_jedc_audit_runner.py                                         -> 76 / 76 checks passed
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115, uncovered 0
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
```

**Status: complete.** T13.1 PASS (analytically in Propositions T19.1(iv) and T19.2(iv), numerically in the saved
run). T13.2 PASS. The result holds under commitment to the rule; the paper says so.

## Fix 14 - the double-blind copy: commit identifiers and metadata - complete (blind copy only)

**What the plan asks.** In `Paper1_JEDC_anonymous_submission.pdf` only: wrap commit hashes, repository addresses,
author names and affiliations in a conditional that prints a redaction, strip the PDF metadata, and pass a scanner
that finds none of `Niroula`, `Khatiwada`, `Mankato`, `Tribhuvan`, `github.com`, `807a63b`, `2691584`, `67fedbe`
and no string matching `\b[0-9a-f]{7,40}\b` in the text and the metadata. The named SSRN file is not to change.

**Before** (the scanner on the file of the Fix 13 build, 122 pages):

```
T14.1 FAIL 122 pages; the plan's eight terms: 4 with a match {'Niroula': {'pages': [], 'metadata': False, 'raw bytes': 2}, '807a63b': {'pages': [108], 'metadata': False, 'raw bytes': 0}, '2691584': {'pages': [108], 'metadata': False, 'raw bytes': 0}, '67fedbe': {'pages': [108], 'metadata': False, 'raw bytes': 0}}; the plan's hash pattern: 3 strings {'0068764': [75, 75], '20261128': [98], '20261107': [108]}; the same pattern without word boundaries: 5 more {'807a63b': [108], '2691584': [108], '67fedbe': [108], '5045d00': [111], 'd13f23b': [111]}; further terms with a match: {'5045d00': {'pages': [111], 'metadata': False, 'raw bytes': 0}, 'd13f23b': {'pages': [111], 'metadata': False, 'raw bytes': 0}}; metadata keys ['/Author', '/Producer', '/Title'], author field empty: True
```

So the file carried: the three commits of the authors' repository in the list of amendments of the Taiwan test
(page 108); the surname in two link destinations (`cite.niroula2026b`, `cite.niroula2026c`: the reference list
prints "Anonymous", but hyperref writes the citation keys into the file); the commits of the Lean toolchain and of
Mathlib (page 111; public, and no pointer to the authors, but they match the pattern once word boundaries are
dropped); and three strings of digits that are not identifiers and match the plan's pattern as written: two
bootstrap seeds (20261128, 20261107) and the digits of the decimal 0.0068764. Names, affiliations and repository
addresses had been removed by the earlier anonymizing pass (`anonymize_1129.py`); the author field was already
empty.

**What was done.** `blind_1204.py`, the last pass of `build_short.py` on the two anonymous copies and on them only
(`blind_1204.main_text`, `blind_1204.supplement`).

- The three repository commits read "commit identifier withheld for review"; the date and time of each amendment
  stay.
- The Lean and Mathlib commits read "Lean 4.34.1 and a pinned Mathlib; the two commit identifiers are in the
  replication archive".
- Citation keys that carry the surname are renamed (`niroula2026b` to `anon2026b`), so the link destinations no
  longer hold it.
- The two seeds are printed with thousands separators and the decimal as `6.8764 x 10^-3`, twice. The values are
  the same; only the anonymous copy prints them this way. This is a change made to satisfy the pattern, not a
  redaction of anything that identifies the authors.
- The pass stops the build if any of the plan's terms or any of the six commits is still in an anonymous copy.
- **Not done as the plan words it** (superseded on 4 December by the addendum to Fix 14 below, which adds the
  switch): no `\ifanonymous` switch was added to the source. The tex files are generated,
  and the anonymous copies are already separate generated files made by passes of the build, so the redaction is a
  pass, like the earlier ones. The effect on the PDF is the same.
- **Metadata.** The joined file is written with an empty author field; its information dictionary holds the title,
  the empty author and the producer string of the PDF library. It has no XMP block.

**The test is stricter than the plan's rule** (`master_1204_tests.t14_1`): terms are matched without regard to case
and also with white space removed from the page text; the hash pattern is applied a second time without word
boundaries to strings that contain a digit; first names, the other affiliation words, the repository's name and the
three further commits are searched as well; all terms are searched in the raw bytes of the file with PDF escapes
decoded, where link destinations and embedded file names are; the author field must be empty; the named supplement
must still print the three commits; and the pass must be the last one on the anonymous copies in `build_short.py`.

**The named files.** `git diff` after the build: of the tex files only `Paper1_JEDC_online_supplement_anon.tex` differs (11 lines: the three commits, the toolchain commits, two seeds, the decimal, two citation keys and their two reference entries). The anonymous main text held none of the terms and is unchanged. The named main text, supplement, Technical Appendix and `Paper1_SSRN.pdf` are not touched by this fix; the test checks that the named supplement still prints the three commits.

**Tests.**

```
$ python3 make_short.py && python3 build_short.py && python3 lean_statements.py && (rebuild)
problems: 0 in all four documents; pages: main 40, supplement 82, Technical Appendix 78; anonymous copy 122 pages
lean_statements: 499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
$ python3 master_1204_tests.py T14.1
T14.1 PASS 122 pages; the plan's eight terms: 0 with a match {}; the plan's hash pattern: 0 strings {}; the same pattern without word boundaries: 0 more {}; further terms with a match: {}; metadata keys ['/Author', '/Producer', '/Title'], author field empty: True; redaction is the last pass on the anonymous copies in build_short.py: True; the named supplement still prints the three commits (the fix is for the blind copy only): True
$ LEAN_OLEAN=... SCIPY_PYTHON=/opt/anaconda3/bin/python python3 master_1204_tests.py
PASS T1.1, T1.2, T2.1, T3.1, T3.2, T4.2, T5.0, T5.3, T6.1, T6.2, T7.1, T8.1, T8.2, T9.1, T9.2, T10.1, T11.1, T13.1, T13.2
FAIL as recorded under their fixes: T4.1, T5.1, T5.2, T11.2, T11.3, T12.1, T12.2
$ python3 test_jedc_audit_runner.py                                         -> AUDIT SUMMARY: 76 / 76 CHECKS PASSED (100.0%)
$ python3 verify_taiwan_numbers.py                                          -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                                         -> all facts found in their sources: True
```

**Status: complete.** T14.1 PASS on the text, the metadata and the raw bytes of the anonymous file.

---

# Second instruction of 4 December 2026 ("resume from commit `9cb207b`"): record

The authors' second instruction arrived while Fix 14 was being built. It is written from commit `9cb207b` (Fix 9).
By then Fixes 10 to 13 were committed and pushed (`b4b322ec`, `85672029`, `80254ea0`, `6911882c`) and Fix 14
followed (`d9ec2962`). Pushed commits were not rewritten. What the instruction asks beyond the work already done
is added below as one addendum per fix, in the instruction's order (10, 5, 11, 12 with 4, 13, 14), each with its own
build, tests, entry and commit. Its new decisions:

- no pre-specified row is removed from Table T3; every row gets a status (T4.1 is logged as
  `RESOLVED-BY-TRANSPARENCY` when the test's conditions hold);
- the registered holdout table stays word for word (T12.2 is logged as `INTENTIONAL TRANSPARENCY EXCEPTION`);
- the page caps of the Online Supplement and the Technical Appendix may be raised; the main text stays at 40 pages;
- permission to download the 21 registered days (done under Fix 5) and public on-chain data for a post hoc pilot
  (Fix 12), and to delete legacy `.tex`/`.pdf` files (cleanup, after the fixes).

## Pre-flight: CI on commit `9cb207b`

```
$ gh run list --repo Pratikn03/Fianince --workflow ci.yml --json headSha,status,conclusion,number,databaseId
636  47397828067  9cb207bd  completed  success
```

**PASS.** Run #636 (id 47397828067) on `9cb207bd` finished green in every job. The runs before it on this plan's
commits were green as well: #630 47368964632 `e669453e`, #631 47373911733 `07b05762`, #632 47380799464 `3461d07b`,
#633 47384040505 `6839309d`, #634 47388591128 `61c06cac`, #635 47393808409 `db433c3d`; and after it #637 47424882318
`9d41a5db` and #638 47427108456 `b4b322ec` (Fix 10). The runs on the later commits are listed in the release gate
at the end of this log.

**A break in the work, for the record.** The session that ran these steps was restarted on 4 December at about
16:45 CST. Its temporary folder was removed with it: the compiled copies of the Lean revision files, the helper
scripts and the logs of the build then in progress. Nothing in the repository was lost. The Lean revision files were
compiled again in the order and with the flags of the CI workflow, the download of the 2013-2016 exchange
responses (Fix 11) went on from its cache. For the Fix 10 addendum the rebuild had finished before the restart
and its files were in the repository; the audit, the two verifiers, the closure audit and the plan tests were run
again on that build after the restart, and their output is quoted below.

## Fix 10, addendum: the plan's wording of the horizon findings and of the fold calibration

**What the instruction asks beyond commit `b4b322ec`.** Section T17 and Proposition T17.1, the Lean file
`PublicationRevision76.lean` with its axioms file and note, the CI and closure-audit wiring, the register row and the
pointer in Section 8.2 were all in place. Two wordings were not the instruction's:

1. the day-long companion was printed as `0.012`; the instruction quotes it as `0.0117`. `aggregation_1204.py` now
   prints the companions to three significant figures when they are above `1e-4` (panel `0.0117`, population
   `0.0106`). The saved run is unchanged; only the rounding of the printed string changed.
2. the fold calibration was described as "stated design choices and not estimates". It now reads: "Its primitives are
   illustrative parameters, not empirical estimates (they are stated design choices, and no intraday data enter)".

No number, test rule or Lean statement changed. The findings stay horizon-dependent, as printed: there is no
universal ratio between the one-minute budget and the daily estimate.

| Half-life of the one-minute memory | Daily panel estimate | Population value | In [0.0005, 0.01] |
|---|---|---|---|
| 5 minutes | 4.89e-05 (s.e. 0.00022) | 1.99e-08 | no (below) |
| 60 minutes (primary; budget 0.75, 300 stocks x 1,000 days) | 0.005127 (s.e. 0.000323) | 0.004898 | yes |
| 390 minutes (one day) | 0.0117 (s.e. 0.00062) | 0.0106 | no (above) |

Fold calibration: largest V / sigma_F^2 = 1.1621 (< 2), reduced-form budget at the fold 0.7957.

**Commands and output** (rebuild at 16:35 CST, before the restart; the rest after it).

```
$ python3 make_short.py && python3 build_short.py          -> exit 0, 0 problems
   delivered: main 40 pages, supplement 82 pages, technical appendix 78 pages
$ python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py
   499 cited; 499 found; missing []; not elaborated []; nonstandard {}
$ python3 make_short.py && python3 build_short.py          -> exit 0, 0 problems (second pass)
$ lake build                                                -> exit 0, 0 lines mentioning sorry
$ python3 test_jedc_audit_runner.py                         -> AUDIT SUMMARY: 76 / 76 CHECKS PASSED (100.0%)
$ python3 verify_taiwan_numbers.py                          -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                         -> all facts found in their sources: True
$ make -j8 -k -f olean.mk all   (the CI flags, -DwarningAsError=true, all revision files)
   make exit 0; 141 compiled files; 126 axiom listings; 0 errors
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ lean -DwarningAsError=true (Theorem 7.4 audit)
   exit 0; Theorem 7.4 declarations audited: 29; nonstandard axioms: #[]
$ python3 master_1204_tests.py
T10.1 PASS fresh run: primary design S = 0.75, half-life 60 minutes, 300 stocks, 1000 days, seed 20261204: True;
      daily panel estimate 0.005127 (bootstrap s.e. 0.000323, population value 0.004898) in [0.0005, 0.01]: True;
      companions, not part of the rule: half-life 5: panel 4.89e-05 (s.e. 0.00022, population 1.99e-08), inside the
      window: False; half-life 390: panel 0.0117 (s.e. 0.00062, population 0.0106), inside the window: False;
      proposition checks and fold calibration (largest V/sigma_F^2 1.1621, budget at the fold 0.7957): True; fresh
      run equals the saved results: True; printed strings identical: True; Lean, all 10 statements: exit 0, 10 of 10
      receipts with the standard axioms only; proposition number T17.1 ... in the appendix PDF: True; in
      Paper1_SSRN.pdf: True
```

Pages: main 40, supplement 82, Technical Appendix 78, SSRN 200, anonymous copy 122 (unchanged), Lean statements 138.

The other plan tests at this commit, unchanged from `d9ec2962`: T1.1, T1.2, T2.1, T3.1, T3.2, T4.2, T5.0, T5.3,
T6.1, T6.2, T7.1, T8.1, T8.2, T9.1, T9.2, T11.1, T13.1, T13.2, T14.1 PASS; T4.1, T5.1, T5.2, T11.2, T11.3, T12.1,
T12.2 not passing, each taken up in its own addendum below.

**Status: T10.1 PASS.** Commit: `fix(paper1): Fix 10 - complete temporal aggregation and fold calibration`.

## Fix 5, addendum 2: run 4, the stationary bootstrap of the 21 registered days

**What the instruction asks beyond the earlier Fix 5 work.** The 21 registered days were downloaded and resampled in
run 3 (addendum above, with the authors' permission for the download). The instruction names the
stationary block bootstrap, asks for T5.1 at N = 1e4, 1e5, 1e6 and for T5.2 as an honest report of the K = 2 and
K = 3 slopes with their 95% intervals, saying where slopes are steeper than the exponent.

**Run 4** (`ceiling_suite/p1_injection/posthoc_noise_stationary.py`, post hoc, not registered, designed after runs
1 to 3 had been read; the paper says so). Design fixed in the script's header before the run:

- the stationary bootstrap of Politis and Romano (1994): the 21 days are joined end to end on a circle (30,219
  one-minute changes; 21 joins between different days, 20 inside the archive and the one that closes the circle);
  a block starts at a uniformly drawn minute and holds a geometric number of windows with mean 12 (`sb12`) or 60
  (`sb60`); nothing is subtracted, because every minute has the same weight;
- economies, noise levels, estimators, failure rule, grid, N* rule, 200 replications and 2,000 resamples for the
  intervals as in runs 1 to 3, read from the registered specification (its sha256 is in the results file);
- exactness: up to 2^17 windows a draw is built block by block and holds exactly N windows; above that the number
  of blocks is 1 + Binomial(N - 1, 1/B) and the window counts by starting minute are generated exactly for that
  law. **No Gaussian draw is used at any N.**
- one run, seed 20261207. A smoke run with another seed and a small size was made first to check that the script
  runs; it is not a result and was not kept. The script refuses to overwrite the saved file.

```
results/I1_posthoc_noise_stationary.json   made 2026-12-04T22:31:36Z   numpy 2.5.3
sha256 394c8d0325704bcaf8049d781bbe5a43773eb77f7eacf52ff1a0b989a9f335d0

arm    K = 2 slope [95% interval]        K = 3 slope [95% interval]         excess kurtosis at N = 1e4, 1e5, 1e6
sb12   -6.2743 [-6.5957, -6.0064]        -9.9629 [-10.2810, -9.1394]        10.69, 14.23, 16.23
sb60   -6.2725 [-6.7565, -6.1649]        -9.6527 [-10.1135, -9.3162]        18.08, 15.46, 16.52
(exponents of the theorem: -6 for K = 2, -10 for K = 3; archive excess kurtosis 16.4)
```

**Reading, as printed in Table T7 and the paragraph "Run 4: the stationary bootstrap".**

- *T5.1 (excess kurtosis above 15 at all three N):* `sb60` passes (18.1, 15.5, 16.5). `sb12` does not at
  N = 1e4 and 1e5 (10.7, 14.2) and does at 1e6 (16.2). The prediction written in the script before the run
  ("values near the archive's 16.4") was right for `sb60` and wrong for `sb12` at the two smaller N. Across all
  runs, the archive-resampling arms above 15 at the three N are run1/block12, run1/block60, run1/windows,
  run2/block12, run2/block60, run2/windows, run3/windows and run4/sb60; below 15 at some N are run3/block12,
  run3/block60 and run4/sb12. **T5.1 FAIL in part**, reported as it came out.
- *T5.2 (slopes and intervals):* all 32 slopes are within 10% of the exponent. 6 of the 32 intervals miss the
  exponent, **every one of them on the steeper side** (run1/K2/block60, run1/K2/garch_t3, run2/K2/block60,
  run3/K2/block60, run4/K2/sb12, run4/K2/sb60); none is flatter. A steeper slope means the sample requirement
  grows faster than the theorem's lower bound says, which is consistent with a lower bound and does not weaken
  it; the appendix says this and does not claim the exponent is confirmed where the interval misses it. Two arms
  (run1 windows, K = 2 and K = 3) have no requirement at some spacing and are printed as "none".
  The test now returns the status `REPORTED - 6 OF 32 INTERVALS STEEPER THAN THE EXPONENT` in place of PASS/FAIL.
- The registered Table S2 and its text are unchanged (T5.3 checks the text word for word). The supplement gets one
  clause after the sentence on run 3: "a stationary bootstrap of the same archive (run 4) gives -6.27 and -6.27 for
  two groups, both steeper than -6, and -9.96 and -9.65 for three."

**Files.** `noise_posthoc_1204.py` (run 4 block in Table T7, the paragraph, the supplement clause; shorter row
labels after a 9.9 pt overfull box in a trial build), `posthoc_noise_stationary.py` and its results file,
`master_1204_tests.py` (T5.0 re-executes run 4 as well; T5.1 and T5.2 read run 4; a status may be a word other than
PASS/FAIL; an option `--expect FILE` compares every status with a recorded one, for CI).

**Commands and output.**

```
$ python3 make_short.py && python3 build_short.py           -> exit 0
$ python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py
   499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
$ python3 make_short.py && python3 build_short.py           -> exit 0; problems: 0 in all four documents
   delivered: main 40 pages, supplement 82 pages, technical appendix 78 pages; anonymous copy written
$ python3 test_jedc_audit_runner.py                          -> AUDIT SUMMARY: 76 / 76 CHECKS PASSED (100.0%)
$ python3 verify_taiwan_numbers.py                           -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                          -> all facts found in their sources: True
$ lake build                                                 -> exit 0; Build completed successfully (9081 jobs); 0 lines mentioning sorry
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ REPRODUCE=1 python3 master_1204_tests.py
T5.0 PASS runs 1, 2, 3 and 4 re-executed from seeds 20261204, 20261205, 20261206 and 20261207; largest relative difference 0.0
T5.1 FAIL archive-resampling arms below 15: ['run3/block12/N=10000: 11.5', 'run3/block12/N=100000: 14.0',
     'run3/block12/N=1000000: 14.1', 'run3/block60/N=10000: 11.0', 'run3/block60/N=100000: 11.6',
     'run3/block60/N=1000000: 11.6', 'run4/sb12/N=10000: 10.7', 'run4/sb12/N=100000: 14.2']
T5.2 REPORTED - 6 OF 32 INTERVALS STEEPER THAN THE EXPONENT part (a), slopes outside 10% of the exponent: 0;
     part (b), intervals that miss the exponent: 6 of 32, steeper [...], flatter []
T5.3 PASS section in appendix and SSRN file: True; run 3 block in both: True; run 4 block in both: True; slopes
     and interval ends missing: none; registered Table S2 text unchanged: True
```

All other plan tests as in the Fix 10 addendum. Pages: main 40, supplement 82, Technical Appendix 78, SSRN 200,
anonymous copy 122, Lean statements 138.

**Status: complete as a post hoc analysis. T5.0 PASS, T5.1 FAIL in part (reported), T5.2 REPORTED, T5.3 PASS.**
Commit: `fix(paper1): Fix 5 - complete 21-day heavy-tail block-bootstrap robustness`.

## Fix 11, addendum: the per-stock tests and the responses by lag, run on the development panel

**What the instruction asks beyond commit `85672029`.** T11.1 (the no-feedback panels through the preprocessing and
the estimator) was run and passes. T11.2 (unit-root and stationarity tests stock by stock, the share with
|r| < 1 and ADF p < 0.05) and T11.3 (responses at lags 0, 1, 2, 3, 5; the sign under the level proxy and under its
innovations) had been written and not run, because the replication files hold the saved estimates and not the
assembled panel. The instruction orders them on the 2013-2016 development data.

**Data, stated plainly.** The panel was assembled again from the exchange's public daily files for 2 January 2013
to 30 December 2016, on the authors' instruction to run T11.2 on the development data. The code cell of
`P1_Stationarity_Colab.ipynb` was run locally; it fetches a response only when it is not already cached.

```
$ python3 ceiling_suite/p1_empirics/p1_stationarity_fetch_record.py <manifest.jsonl>
 responses 2060 (T86 982, MI 982, FMTQIK 48, TWT49U 48); host https://www.twse.com.tw
 first date requested 20130101, last date requested 20161231
 dates after the development period: 0; dates before 2013: 0
 fetched 2026-12-04T22:22:25Z to 2026-12-05T01:14:41Z (one restart of the session in between; the fetch resumed from its cache)
 manifest sha256 2a1760b213ea129afb333af5998aa62d190014d012a7fead03f2779d182afaaa
 -> ceiling_suite/p1_empirics/results/p1_stationarity_fetch_20261204.json
```

Nothing after 2016 was requested. The Taiwan holdout (2019-2023) was not read. The responses themselves are kept
outside the repository (they are the exchange's files and are not redistributed); the record above and the results
file are committed.

**The run** (once; rules fixed in `p1_stationarity_checks.py` before the panel was read; post hoc, not registered).

```
results/p1_stationarity_results.json   computed 2026-12-05T01:15:20Z   982 trading days, 300 stocks
sha256 4dd1803070f68d5b0f9c7a79a7a7d80e7fe929eaa2ff2785a497c12425a9f31c
the four scripts that wrote it have the hashes of the committed files (p1t_executor.py, p1m_core.py,
p1_dev_checks.py, p1_stationarity_checks.py)

=== SUMMARY ===
stocks tested: 300
Foreign ADF p < 0.05: 0.997 | KPSS p > 0.05: 0.763 | own |r| < 1 and ADF, first-differenced rule: 0.997
Trust ADF p < 0.05: 1.0 | KPSS p > 0.05: 0.913 | own |r| < 1 and ADF, first-differenced rule: 1.0
Dealers ADF p < 0.05: 1.0 | KPSS p > 0.05: 0.98 | own |r| < 1 and ADF, first-differenced rule: 0.997
T11.2 PASS
foreign response: level 0.2375 [0.2050, 0.2702] | innovations -1.4031 [-1.7006, -1.1023] | first-differenced -1.5302 [-1.8191, -1.2428]
T11.3 FAIL
foreign, both horizons: response to the level 0.2600 [0.2289, 0.2917] | to the last change -1.6065 [-1.8916, -1.3241]
foreign local projections (lag: estimate): {'0': 3.3019, '1': -0.2821, '2': 0.2436, '3': 0.304, '5': 0.3426}
```

**Check of the rebuilt panel.** The level and the first-differenced specifications return the saved development
estimates of 28 November for all three classes, persistence and response, to within 5e-6 (foreign: 0.2375 and
-1.5302). The panel of this run is the panel of the calibration.

**Reading, as printed in Section T18** (paragraphs "The per-stock tests on the development panel", "Unit roots",
"The sign of the foreign response on the panel"; Tables T14 and T15):

- *T11.2 PASS.* Exact shares with |r| < 1 and ADF p < 0.05 in the first-differenced specification: foreign
  investors 99.7%, investment trusts 100.0%, dealers 99.7% (rule: above 90% in every class). Reported with it and
  not hidden: the KPSS test rejects stationarity for 23.7% of the stocks' foreign flows, so the two tests disagree
  there; for the proxy itself ADF rejects for 95.7% of the stocks and KPSS does not reject for 67.0%.
- *T11.3 does not pass.* The foreign response is positive under the level proxy and negative under the innovations
  of the proxy, with both 95% intervals excluding zero. The rule (same sign) is not met, and the paper says so in
  these words: "The rule is not met: the sign of the foreign response is not stable across these specifications."
  The diagnosis the instruction asks for: the first coefficient of the price equation is 0.98, so the innovation of
  the proxy is close to its one-day change and the innovations specification agrees with the first-differenced one;
  a pooled rule with both terms has a positive response to the level and a negative response to the last change,
  each interval excluding zero; the local projections are -0.28 [-0.53, -0.04] one day after a change and 0.24,
  0.30 and 0.34 after two, three and five days. The change of sign in the paper's two specifications is a
  difference of horizon. The same-day figure (3.30) is not a response of flows to prices and the paper says so.
- No statement in the main text or the supplement is changed by these results. The three points the section left
  open stay open.

**Files.** `stationarity_1204.py` (the paragraph "What was not run" is replaced by the three paragraphs and two
tables; every number is read from the results file; the build stops if a result differs from what the text says),
`p1_stationarity_fetch_record.py`, the two results files, `master_1204_tests.py` (T11.2 and T11.3 read the saved
results, check that the committed code wrote them, that no date outside 2013-2016 was requested, and that all 61
printed strings are in the appendix source and PDF), `master_1204.py` (description).

**Commands and output.**

```
$ python3 make_short.py && python3 build_short.py           -> exit 0
$ python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py
   499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
$ python3 make_short.py && python3 build_short.py           -> exit 0; problems: 0 in all four documents
   delivered: main 40 pages, supplement 82 pages, technical appendix 80 pages; anonymous copy written
$ python3 test_jedc_audit_runner.py                          -> AUDIT SUMMARY: 76 / 76 CHECKS PASSED (100.0%)
$ python3 verify_taiwan_numbers.py                           -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                          -> all facts found in their sources: True
$ lake build                                                 -> exit 0; Build completed successfully (9081 jobs); 0 lines mentioning sorry
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ python3 master_1204_tests.py
T11.1 PASS fresh run: 300 stocks, 982 days, 20 panels, seed 20261204 ...
T11.2 PASS 300 stocks; share with |r| < 1 and ADF p < 0.05 by class: {'Foreign': 0.997, 'Trust': 1.0, 'Dealers': 0.997}
      (rule: above 0.90 for every class); ADF p < 0.05: {'Foreign': 0.997, 'Trust': 1.0, 'Dealers': 1.0}; KPSS p > 0.05:
      {'Foreign': 0.763, 'Trust': 0.913, 'Dealers': 0.98}; results written by the committed scripts (4 hashes): True;
      period ['20130102', '20161230'], 982 days; 2060 responses fetched, dates requested 20130101 to 20161231, after
      2016: 0; printed strings checked 61, missing in the source [], in the PDF []; offline tests: [True, True]
T11.3 FAIL foreign response: level 0.2375 [0.2050, 0.2702], innovations -1.4031 [-1.7006, -1.1023], first-differenced
      -1.5302 [-1.8191, -1.2428]; same sign with both intervals excluding zero: False; pooled rule: to the level 0.2600
      [0.2289, 0.2917], to the last change -1.6065 [-1.8916, -1.3241]; local projections at lags 0, 1, 2, 3, 5:
      {'0': 3.3019, '1': -0.2821, '2': 0.2436, '3': 0.304, '5': 0.3426}; saved development estimates reproduced by the
      rebuilt panel: True; the paper says the rule is not met: True
```

All other plan tests as in the Fix 5 addendum. The Technical Appendix has two more pages (the page cap was lifted by
the instruction). Pages: main 40, supplement 82, Technical Appendix 80, SSRN 202, anonymous copy 122, Lean
statements 138.

**Status: complete. T11.1 PASS, T11.2 PASS, T11.3 does not pass (reported in the paper as not met).**
Commit: `fix(paper1): Fix 11 - post-hoc placebo, stationarity, and IRF diagnostics`.

## Fix 12 (with Fix 4), addendum: a status for every row, the holdout called underpowered, and the on-chain pilot that was not run

**The authors' decisions in the second instruction.** Keep every pre-registered row of Table T3 (Hyperliquid,
Binance, Korea) and label each row's status; log T4.1 as `RESOLVED-BY-TRANSPARENCY`. Keep the registered 2019-2023
holdout table word for word; frame Section 8 as the 2013-2016 calibration plus an honestly reported underpowered
holdout; log T12.2 as `INTENTIONAL TRANSPARENCY EXCEPTION`. Attempt a post hoc high-frequency on-chain pilot from
public endpoints only; if the data cannot be had cleanly, fall back to Option 1 and say why.

**1. Table T3 (Technical Appendix, every pre-specified test).** A fifth column, Status, with three labels; the four
existing cells of every row are unchanged; the caption says that the column was added on 4 December 2026 after the
outcomes were known, that no row is omitted, and that no statement in the main text or the supplement relies on a
pending or void row.

| Row | Status |
|---|---|
| CFTC positions (8 tests) | Completed |
| Noise injection (2 tests) | Completed |
| Binance class ratios (11 registered tests; 2 exploratory checks) | Completed |
| Taiwan calibration | Completed |
| Taiwan holdout | Inconclusive / Underpowered |
| Binance perpetuals | Inconclusive / Underpowered |
| Korea short-sale ban | Inconclusive / Underpowered |
| Binance futures metrics | Pending --- Not Yet Collected |
| Hyperliquid wallets (2 tests) | Pending --- Not Yet Collected |

**2. Section 8.3.** After the sentence with the power figures ("their power was therefore about 10% and 4%."), one
sentence: "The holdout is underpowered against feedback of this size." The sentence with the figures is kept whole
(the Taiwan number verifier matches it). Table S5 and every registered quote are unchanged. The abstract and the
introduction make no empirical claim that rests on the holdout (T4.2 PASS, unchanged).

**3. The on-chain pilot: attempted, not run, fallback to Option 1.**

```
$ python3 ceiling_suite/p1_empirics/onchain_pilot_probe.py
 -> results/onchain_pilot_probe_20261204.json   made 2026-12-04T22:54:31Z
    sha256 4b172c276c11e9e180db0e4394e843d399bc8712363312dfd8d1b688e02b7e90
 dYdX v4 public indexer, market tape BTC-USD: HTTP 200; fields createdAt, createdAtHeight, id, price, side, size,
   type; trader identity field: False; 4,936 trades a day at the sampled rate
 dYdX v4 fills without an address: HTTP 400 (fills with identity are served for one address at a time)
 dYdX v4 market-making vault: 268 markets, equity 4,437.29 USD in the BTC market (230,786 USD in all), no address field
 Hyperliquid archive of historical fills, bucket listing without an account: HTTP 403
   "Anonymous users cannot invoke requests against Requester Pays buckets"
 Hyperliquid trades: not requested
```

The pilot the instruction describes needs every fill with the trader behind it, so that fills can be put into
classes, for 7 to 30 days and at least 100,000 fills. The public dYdX tape has no trader identity and about 4,900
BTC trades a day (30 days would give about 148,000 trades, without classes); identity is served only address by
address; the one class that could be identified, the vault, is too small to carry a test. Hyperliquid's history
needs a paying account, which the instruction's rule ("only if cleanly downloadable from public endpoints")
excludes, and its recent trades fall inside the collection window of the registered wallet test (H1), which may not
be analysed before 10 December 2026. **No data set was downloaded and nothing was analysed. No on-chain result
enters the paper.** The Technical Appendix says this in one paragraph after Table T3 ("A high-frequency on-chain
illustration that was not run"), with the two figures (about 4,900 trades a day; about $4,400 of vault equity).

*Disclosure.* Before the probe script was written, one request to Hyperliquid's public `recentTrades` endpoint
returned 10 live trades, which fall inside the H1 window. Only the field names and the time span of the response
were printed; no price, size, side or address was read into an analysis, and nothing was saved. The probe script
makes no such request. The H1 and P1H counters read 0 and no file of the registered tests was touched.

**Files.** `status_1204.py` (labels, caption, the Section 8.3 sentence, the paragraph on the pilot, read from the
probe record), `master_1204.py` (`fix12_status`, applied last), `onchain_pilot_probe.py` and its record,
`master_1204_tests.py` (T4.1, T12.1, T12.2 return the statuses below when their conditions hold, and FAIL
otherwise).

**Commands and output.**

```
$ python3 make_short.py && python3 build_short.py           -> exit 0
$ python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py
   499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
$ python3 make_short.py && python3 build_short.py           -> exit 0; problems: 0 in all four documents
   delivered: main 40 pages, supplement 82 pages, technical appendix 80 pages; anonymous copy written
$ python3 test_jedc_audit_runner.py                          -> AUDIT SUMMARY: 76 / 76 CHECKS PASSED (100.0%)
   (check 62, "Every registered holdout outcome tabulated from the run's output file", passes; the nine rows of
   Table T3 are kept, which T4.1 checks)
$ python3 verify_taiwan_numbers.py                           -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                          -> all facts found in their sources: True
$ lake build                                                 -> exit 0; Build completed successfully (9081 jobs); 0 lines mentioning sorry
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ python3 master_1204_tests.py
T4.1 RESOLVED-BY-TRANSPARENCY Table T3: 9 rows, every row labelled True, labels printed in the PDF True, counts
     {'Completed': 4, 'Inconclusive / Underpowered': 3, 'Pending --- Not Yet Collected': 2}; hits in the main text {}
     and in the supplement {} (both must be empty: True); hits in the Technical Appendix ... all on the pages of the
     section of Table T3 (appendix pages [16, 17]): True. The plan's first rule (0 hits everywhere) is not met, by
     the authors' decision to keep every row
T12.1 NOT RUN - FALLBACK TO OPTION 1 probe record of 4 December 2026: public tape fields [...] (trader identity:
     False; about 4,900 trades a day in the BTC market); fills without an address: HTTP 400; market-making vault
     equity in that market about 4,400 USD; the other venue's archive: HTTP 403, requester pays True; registered
     wallet record sealed (counters H1 0, P1H 0): True; the appendix states that the illustration was not run, with
     the two figures: True. No pilot was run; no power, root, impact or lead-lag statistic exists
T12.2 INTENTIONAL TRANSPARENCY EXCEPTION holdout tests with power below 80% left in the file: 2 (the registered
     statistic and the reverse-causality check; power 0.10 and 0.04 by the post hoc simulation), kept word for word
     by the authors' decision: table in the supplement True; power printed in Section 8.3 True and beside the table
     True; Section 8.3 calls the holdout underpowered True; Table T3 labels it "Inconclusive / Underpowered" True
```

All other plan tests as in the Fix 11 addendum. Pages: main 40, supplement 82, Technical Appendix 80, SSRN 202,
anonymous copy 122, Lean statements 138.

**Status: T4.1 `RESOLVED-BY-TRANSPARENCY`; T12.1 not run (fallback to Option 1, documented); T12.2 `INTENTIONAL
TRANSPARENCY EXCEPTION`.** Commit: `fix(paper1): Fix 12 - align holdout framing and post-hoc high-frequency empirical check`.

## Fix 13, addendum: the concise summary in Section 7

**What the instruction asks beyond commit `6911882c`.** The Technical Appendix section (T19), Propositions T19.1
and T19.2 with proofs, `PublicationRevision77.lean` with its axioms file and note, the CI chain, the closure audit
and the register of cited Lean declarations were in place, and T13.1 and T13.2 passed. The first pass had only a
bare pointer in Section 7 ("Section T19 adds audits and repetition."), because the main text is at 40 pages. The
instruction asks for a concise summary there.

**The change.** The paragraph after Theorem 7.7 now reads:

> Part (ii) is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor;
> part (iii) lets the supervisor optimize. Payoffs rest on the inventory equilibrium and a Kalman-filtering desk
> (Lemma S9.2). Audits make tagging truthful exactly when the expected fine covers the routing gain; repetition
> keeps a patient enough group separated (Section T19).

- The first sentence is unchanged, word for word (audit check 60 protects it). A shorter draft of this addendum
  had dropped "not an equilibrium with an optimizing supervisor"; check 60 failed on it in a trial build and the
  sentence was restored.
- The summary states the two results as the appendix proves them: truthful tagging is the unique best response
  exactly when the expected fine per routed unit covers the private gain from the label gap (Proposition T19.1;
  in the instruction's notation, audit probability p_a times fine F at least b_H times the gap), and under a
  committed rule the group separates exactly when delta_S a_T (B - L) >= L (Proposition T19.2). "A patient enough
  group" is that condition in words. No new claim is made in the main text.
- Room: the paragraph grew by one line, and trial compiles gave 41 pages. One line was gained in the paragraph on
  the institutional mapping of Section 7.8, same meaning: "on decentralized exchanges, where an owner can replace an
  address at no cost;" -> "on decentralized exchanges, where replacing an address costs nothing;". Main text: 40
  pages, 0 overfull boxes.

**Files.** `enforcement_1204.py` (`MAIN_NEW`, `ROOM_OLD`, `ROOM_NEW`), `master_1204.py` (applies the second
replacement).

**Commands and output.**

```
$ python3 make_short.py && python3 build_short.py           -> exit 0
$ python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py
   499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
$ python3 make_short.py && python3 build_short.py           -> exit 0; problems: 0 in all four documents
   delivered: main 40 pages, supplement 82 pages, technical appendix 80 pages; anonymous copy written
$ python3 test_jedc_audit_runner.py                          -> AUDIT SUMMARY: 76 / 76 CHECKS PASSED (100.0%)
$ python3 verify_taiwan_numbers.py                           -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                          -> all facts found in their sources: True
$ lake build                                                 -> exit 0; Build completed successfully (9081 jobs); 0 lines mentioning sorry
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ python3 master_1204_tests.py
T13.1 PASS fresh run: 400 economies, seed 20261204: True; checks A1-A6 all True, B1-B4 all True; zero-fine value
      equals the closed form of Proposition S9.3 to 1.1e-16 and the three limits of the tag value hold: True; repeated
      game at N = 1e+06, solved distance by discount factor: 0.001670 at 0.1, 0.001380 at 0.01, 0.001360 at 0.001,
      0.001355 at 0.0001, one-shot optimum 0.001355: True; threshold grid: 456 points, disagreements 0; fresh run
      equals the saved results: True; printed strings identical: True; pointers in Section 7 and the supplement: True
T13.2 PASS Lean, all 19 statements: exit 0, 19 of 19 receipts with the standard axioms only; forbidden tokens in
      the file: []; the theorems of the file are the ones cited: True; correspondence note: True; in the CI chain and
      the closure audit: True
```

All other plan tests as in the Fix 12 addendum. Pages: main 40, supplement 82, Technical Appendix 80, SSRN 202,
anonymous copy 122, Lean statements 138.

**Status: complete. T13.1 PASS, T13.2 PASS.** Commit: `fix(paper1): Fix 13 - audit-penalty enforcement and repeated surveillance game`.

## Fix 14, addendum: the `\ifanonymous` switch, and the plan tests and the scanner in CI

**What the instruction asks beyond commit `d9ec2962`.** The first pass redacted the anonymous copies by a build
pass and T14.1 passed on text, metadata and raw bytes, but it added no switch. The instruction asks that commit
hashes, repository addresses, author names and affiliations be wrapped in
`\ifanonymous [redacted for blind review] \else ... \fi`, and that the scanner run in CI.

**The switch** (`blind_1204.py`, `build_short.py`).

- Every generated source defines the switch after its `\documentclass` line: `\newif\ifanonymous\anonymousfalse`
  in the three named sources (main text, supplement, Technical Appendix), `\anonymoustrue` in the two anonymous
  sources.
- Named sources: every commit identifier (`\texttt{<7 hex>}`; six in the supplement), the author block, the running
  head and the title-line names are wrapped as `\ifanonymous[redacted for blind review]\else <identifier>\fi`. The
  named PDFs print exactly what they printed before (the extracted text of the four named PDFs was compared before
  and after in a trial build: identical).
- Anonymous sources: the same places read `\ifanonymous[redacted for blind review]\else\fi`, with empty else
  branches, so that no identifier is in the anonymous source at all, not even in an untaken branch. The four
  phrases "commit identifier withheld for review" of the first pass now print "commit [redacted for blind review]".
- The paper holds no repository address (audit check 26), so there is none to wrap. PDF metadata of the anonymous
  file: title, empty author, producer string; no XMP block (unchanged from the first pass).
- `verify_taiwan_numbers.py` reads the named sources through `blind_1204.named_reading`, which puts a wrapped commit
  identifier back in its bare form, so that its exact snippets still match (audit check 75).

**T14.1** now also checks the switch. Its ten terms are the instruction's: `Niroula`, `Khatiwada`, `Mankato`,
`Tribhuvan`, `github.com`, `Pratikn03`, `Fianince`, `807a63b`, `2691584`, `67fedbe`, with the pattern
`\b[0-9a-f]{7,40}\b`, on the full extracted text and on the metadata.

**CI and audit wiring (for all fixes of the plan).**

- `.github/workflows/ci.yml`, job `paper1-revision`, new step "Master revision plan tests and the double-blind
  scanner": after the papers are rebuilt in the job, `PLAN_TESTS_CI=1 python master_1204_tests.py --expect
  master_1204_expected.json`. The step fails if the status of any of the 27 tests differs from the recorded one
  (a recorded FAIL that turned PASS would fail it too). `master_1204_expected.json` is written by the tests from a
  full local run (`--write-expected`).
- In CI mode the Lean parts of the tests are left to the Lean job (the paper job has no Lean toolchain), and a
  repeated numerical run is compared with the saved one to a relative tolerance of 1e-6; quantities at rounding
  level (below 1e-9, such as a largest gap of 3e-16) must stay below 1e-9, and only a printed rounding-level
  quantity may differ as a string. A rehearsal with the job's pinned versions (numpy 2.5.4, scipy 1.18.1, pandas
  3.1.1, pypdf 6.20.1; statsmodels 0.15.0 added for the offline tests of the per-stock code) gave the recorded
  statuses.
- `test_jedc_audit_runner.py`: six new checks, 77 to 82, one per fix of the second instruction (Fix 10: 0.0117 and
  the labelled calibration; Fix 5: run 4 beside the registered text; Fix 11: both tables and the unmet sign rule;
  Fixes 4 and 12: nine labelled rows and the underpowered holdout; Fix 13: the Section 7 summary; Fix 14: the switch
  in every source and no identifier in the anonymous sources). The audit has 82 checks.

**Commands and output.**

```
$ python3 make_short.py && python3 build_short.py           -> exit 0
$ python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py
   499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
$ python3 make_short.py && python3 build_short.py           -> exit 0; problems: 0 in all four documents
   delivered: main 40 pages, supplement 82 pages, technical appendix 80 pages; anonymous copy written
$ python3 test_jedc_audit_runner.py                          -> AUDIT SUMMARY: 82 / 82 CHECKS PASSED (100.0%)
$ python3 verify_taiwan_numbers.py                           -> claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
$ python3 verify_episode_sources.py                          -> all facts found in their sources: True
$ lake build                                                 -> exit 0; Build completed successfully (9081 jobs); 0 lines mentioning sorry
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ python3 master_1204_tests.py --write-expected master_1204_expected.json
T14.1 PASS 122 pages; the plan's ten terms: 0 with a match {}; the plan's hash pattern: 0 strings {}; the same
      pattern without word boundaries: 0 more {}; further terms with a match: {}; metadata keys ['/Author',
      '/Producer', '/Title'], author field empty: True; redaction is the last pass on the anonymous copies in
      build_short.py: True; the named supplement still prints the three commits (the fix is for the blind copy
      only): True; switch \ifanonymous: false with the identifiers in its else branch in the three named sources
      True; true with empty else branches and no listed term in the two anonymous sources True (terms found in
      them: []); "[redacted for blind review]" printed 4 times in the anonymous PDF (4 commit identifiers)
recorded statuses: 21 PASS; T4.1 RESOLVED-BY-TRANSPARENCY; T5.1 FAIL; T5.2 REPORTED - 6 OF 32 INTERVALS STEEPER
THAN THE EXPONENT; T11.3 FAIL; T12.1 NOT RUN - FALLBACK TO OPTION 1; T12.2 INTENTIONAL TRANSPARENCY EXCEPTION
$ PLAN_TESTS_CI=1 python master_1204_tests.py --expect master_1204_expected.json   (the CI command, pinned versions)
   statuses that differ from the record: none
```

Pages: main 40, supplement 82, Technical Appendix 80, SSRN 202, anonymous copy 122, Lean statements 138.

**Status: complete. T14.1 PASS (0 identifying strings in the text and in the metadata).**
Commit: `fix(paper1): Fix 14 - enforce double-blind redaction and anonymity scanner`.

## Lean gate with warnings as errors (Part E.1 of the second instruction): result and one exception

The instruction asks that every Lean theorem pass `lake build` with `-DwarningAsError=true`, with no `sorry` and
only the three standard axioms. What was measured:

```
$ lake build                         (the package research_extension/current_manuscript_lean_20261008, as configured)
   exit 0; Build completed successfully (9081 jobs); 0 lines mentioning sorry
   436 warning lines in 70 older CurrentProofs files (155 deprecation notices; the rest style linters)
$ make -j8 -k -f olean.mk all        (every PublicationRevision file from 24 on, the flags of the CI workflow:
                                      lean -DwarningAsError=true)
   exit 0; 141 compiled files; 126 axiom listings; 0 errors
$ lean -DwarningAsError=true PublicationRevisionClosureAudit.lean
   exit 0; theorems audited: 1981; nonstandard axioms: #[]
$ lean -DwarningAsError=true (Theorem 7.4 audit)
   exit 0; Theorem 7.4 declarations audited: 29; nonstandard axioms: #[]
$ python3 lean_statements.py         -> 499 cited; 499 found; missing []; not elaborated []; nonstandard {}
$ bash research_extension/paper1_publication_revision/validation/lean_warning_gate.sh OUT
   (every module of the package again with -DwarningAsError=true; eleven deprecation and style linters off)
   modules: 157; exit 0: 149; exit 1: 8
   errors by message: 14 x "`push_neg` has been deprecated. Prefer using `push Not` instead."
   failing files: Paper1CRS71iii, Paper1EquilibriumExtras, InfoSafetyExtensions, Paper1NoisyStress, Paper1ModelLink,
                  Paper1NearCritical, Paper1PoolingUpper, Paper1QuadratureAndStatisticalClosure
```

**PASS:** no `sorry`, no `sorryAx`, only `propext`, `Classical.choice`, `Quot.sound` in all 1981 audited theorems
and in all 499 cited declarations; every revision file from 24 to 77, the closure audit and the Theorem 7.4 audit
compile with warnings as errors.

**EXCEPTION, stated plainly:** the older package does not build with warnings as errors as a whole. With the style
and deprecation linters off, 149 of its 157 modules do; the other 8 stop on one message, a deprecation notice that
Mathlib prints from the `push_neg` tactic itself and that no option switches off (14 places). The proofs are
complete and their axioms are the standard ones; the notice is about the name of a tactic. Removing it means
editing 8 proof files whose hashes are recorded in `thesis/SUBMISSION_MANIFEST.json` and other receipts, which
this revision does not do without the authors' decision. It is left for them: replace the 14 calls and reseal, or
keep the files as sealed.


## Repository cleanup (Part D of the second instruction): 31 files removed, `.gitignore` and `.gitattributes` set

Done after all fixes had passed (HEAD `8ea9230c`). No file of the paper build, of the audit or of CI was touched.

### What was checked before anything was deleted

```
$ ls .github/workflows/                       (every workflow read for paths)
$ grep for each candidate, by full path and by file name, in *.py *.sh *.yml *.yaml Makefile *.mk *.toml *.tex
  *.lean *.cfg  (this covers Makefile, reproduce_paper_suite.sh, test_jedc_audit_runner.py, tests/)
   files that name one of the 31 deleted paths: 0
   the file name Paper1_QE.pdf occurs in .github/workflows/paper1-pdf-baselines.yml, for
   ceiling_suite/papers/versions/Paper1_QE.pdf and ceiling_suite/papers/pdf_delivered/Paper1_QE.pdf (both kept);
   the copies in paper/ and submission/SUBMISSION_BUNDLE/ are not named by any code
$ pytest tests/ -q        in a scratch checkout, before and after the 31 deletions
   before: 2 failed  (tests/test_theorem_code_bridge.py::test_every_paper_theorem_has_code_mapping,
                      tests/test_institutional_gateway.py::...::test_latency_profile_sub_100us)
   after:  1 failed  (tests/test_theorem_code_bridge.py::test_every_paper_theorem_has_code_mapping)
   the first runs `lake build` with a 240-second limit and times out in a scratch checkout that has no compiled
   Lean library (it passes in CI, which has the cache); the second is a timing test of the machine and passed on
   the second run. Neither reads a deleted file.
```

### Deleted: 11 superseded Paper 1 and combined-draft files (8 PDF, 3 TeX)

| File | Why it was dead |
|---|---|
| `paper/Paper1_Auditable_Memory.pdf` | old Paper 1 draft; the current paper is in `pdf_delivered/` |
| `paper/Paper1_Auditable_Memory_2026.pdf` | the same, later copy |
| `paper/Paper1_QE.pdf` | old journal-format copy; the built copy lives in `ceiling_suite/papers/versions/` |
| `paper/Machine_Markets_Full_Archive.pdf`, `.tex` | combined draft of October, no build reads it |
| `paper/Machine_Markets_Concise_Final_Integrated_Paper.pdf`, `.tex` | the same |
| `paper/Machine_Markets_Next_Research_Paper.pdf`, `.tex` | the same |
| `submission/SUBMISSION_BUNDLE/Paper1_Auditable_Memory_2026.pdf` | duplicate of the file in `paper/` |
| `submission/SUBMISSION_BUNDLE/Paper1_QE.pdf` | duplicate of the file in `paper/` |

### Deleted: 20 tracked LaTeX transcripts

All in `research_extension/paper1_publication_revision/validation/`: `canonical_paper1_full_{1,2,3}.log`,
`canonical_paper1_jedc_{1,2,3}.log`, `canonical_paper1_ssrn_{1,2,3}.log`, `canonical_paper1b_companion_{1,2}.log`,
`companion_pass{1,2}.log`, `latex_final{1,2,3}.log`, `latex_pass{1,2,3,4}.log`. These were the only tracked LaTeX
build intermediates:

```
$ git ls-files | grep -E '\.(aux|out|toc|bbl|blg|fls|fdb_latexmk|nav|snm|lof|lot)$|\.synctex\.gz$' | wc -l
   0
$ git ls-files | grep -c '\.log$'
   50        (after the deletion; all 50 are outputs of check scripts and CI records, none is a LaTeX transcript)
```

### Kept, and why

- `thesis/`, `paper3/`, `paper2.pdf` and every Paper 2 file: not to be deleted (instruction).
- `paper/Machine_Markets_JF_Format_Candidate_20261008.tex`: read by three build scripts in
  `research_extension/gap_closure_20261006/`.
- `paper/Machine_Markets_Combined_Master.pdf`, `Machine_Markets_Mathematical_Supplement.{pdf,tex}`,
  `Machine_Markets_Final_Integrated_Paper.{pdf,tex}`, `Machine_Markets_JF_Submission.{pdf,tex}` and their copies
  in `submission/SUBMISSION_BUNDLE/`: named by CI, tests, the reproduction scripts or lock files.
- `archive/`: holds the Paper 2 flagship package and its figures; nothing of Paper 1.
- `qa/jf_source_repair_20261008/`: 141 PNG page renders, no `.tex` and no `.pdf`; the instruction names TeX and
  PDF drafts, so the folder was left as it is. `review_packets/`: one Markdown file, left.

### Mentions that remain, by name only

Older documents and dated inventories still list some of the deleted files: `docs/MANUSCRIPT_CHANGELOG.md`,
`review_packets/HUMAN_AUTHorship_ETHICS_REVIEW.md`, `output/validation_20261015/source_manifest.json` (and the zip
of that date), `research_extension/outputs/evidence_manifest.json`,
`research_extension/integrated_research_audit_20261014/pdf_inventory.json`,
`research_extension/paper_revision_20261006/{existing_evidence_search,t9_archive_audit}.json`. They are records of
what the repository held on their dates and were not rewritten; no code checks them against the tree.

### `.gitignore` and `.gitattributes`

`.gitignore` already ignored `*.aux`, `*.log`, `*.out`, `*.toc`, `*.fls`, `*.fdb_latexmk`, `*.bbl`, `*.blg`. Added:
`*.synctex.gz`, `*.nav`, `*.snm`, `*.lof`, `*.lot`; and, after the existing exception that keeps the validation
records of `research_extension/paper1_publication_revision/validation/*.log` tracked, four lines that ignore the
LaTeX transcripts there (`canonical_paper1*.log`, `companion_pass*.log`, `latex_final*.log`, `latex_pass*.log`).

`.gitattributes` (new), the two lines of the instruction:

```
*.tex linguist-documentation
pdf_delivered/** linguist-generated
$ git check-attr linguist-documentation -- ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.tex
   linguist-documentation: set
$ git check-attr linguist-generated -- pdf_delivered/Paper1_SSRN.pdf
   linguist-generated: set
```

*Correction, same day.* Commit `a82154ac` carried a third line, `**/pdf_delivered/** linguist-generated`, and a
sentence here saying that no `pdf_delivered/` folder exists at the top of the repository. That sentence was wrong:
the delivered PDFs of this paper are in `pdf_delivered/` at the top, and the check had been made against the older
folder `ceiling_suite/papers/pdf_delivered/` (which holds earlier builds, `paper1.pdf`, `Paper1_QE.pdf` and Paper 2
copies). The third line is removed in the next commit and the file has the two lines of the instruction.

**PASS:** 31 files removed, none referenced by a workflow, a build script, the audit or a test; no tracked LaTeX
intermediate remains; both attribute rules apply. The full release gate is run on the cleaned tree in the next
entry.

## Sign-off mark for the material of 4 December (new pass `signoff_1204.py`)

Found while preparing the release gate: the main text still said "All authors approved the final manuscript",
with `ssrn_1202.AUTHORS_CHECKED_1129 = True`. That flag was confirmed by the first author on 3 December 2026. All
the material of this plan was written on 4 December with an AI tool, after that confirmation, and no author has
checked it. The authors' rule is that results they have not checked stay marked.

- New pass `signoff_1204.py` with `AUTHORS_CHECKED_1204 = False`, applied last by `master_1204.apply`.
- Main text, author contributions: "All authors approved the final manuscript." now reads "All authors approved
  the manuscript of 3 December 2026; approval of the material of 4 December (AI declaration below) is pending."
- Main text, AI declaration, one sentence added: "Material added or revised on 4 December 2026 (Technical Appendix
  Sections T12-T19 and the Status column of Table T3, with the passages here and in the Online Supplement that
  report them) was drafted with an AI tool and is still being checked by the authors."
- Supplement, "Research use of AI tools": "the authors reviewed the output (Main Declarations)" now reads "the
  authors reviewed the output up to 3 December 2026; what they have not yet checked is listed in the Main
  Declarations."
- Audit check 83 (new) fails unless the three sentences agree with the flag.
- When the first author says the authors have read the material, set the flag to `True`; the three sentences
  return to their earlier form. A trial compile gave 40 pages for the main text with the mark (a first, longer
  wording gave 41 and was shortened).

## Final release gate on the cleaned tree (Part E of the second instruction)

Run on the tree after the cleanup commits `a82154ac` and `88c553bd`, with the sign-off pass above. One command
(`REPRODUCE=1 PLAN_ARGS="--expect master_1204_expected.json" fullseq.sh`, the same sequence as for every fix, with
every script of the plan re-run from its seeds). Raw output:

```
make exit 0
build exit 0
delivered: main 40 pages, supplement 82 pages, technical appendix 80 pages; anonymous copy written
lean_statements exit 0
499 cited; 499 found; missing []; not elaborated []; nonstandard {}; from source only 0
make exit 0
build exit 0
Paper1_JEDC_main problems: 0
Paper1_JEDC_online_supplement problems: 0
Paper1_Technical_Appendix problems: 0
Paper1_Lean_Statements problems: 0
delivered: main 40 pages, supplement 82 pages, technical appendix 80 pages; anonymous copy written
audit exit 0
AUDIT SUMMARY: 83 / 83 CHECKS PASSED (100.0%)
taiwan exit 0
claims 224, numbers 1115 (data values 993), uncovered 0, all ok: True
episode exit 0
all facts found in their sources: True
lake build exit 0; Build completed successfully (9081 jobs).; lines mentioning sorry: 0
closure audit exit 0
theorems audited: 1981; nonstandard axioms: #[]
tests exit 0
T1.1 PASS    T1.2 PASS    T2.1 PASS    T3.1 PASS    T3.2 PASS
T4.1 RESOLVED-BY-TRANSPARENCY    T4.2 PASS
T5.0 PASS    T5.1 FAIL    T5.2 REPORTED - 6 OF 32 INTERVALS STEEPER THAN THE EXPONENT    T5.3 PASS
T6.1 PASS    T6.2 PASS    T7.1 PASS    T8.1 PASS    T8.2 PASS    T9.1 PASS    T9.2 PASS    T10.1 PASS
T11.1 PASS   T11.2 PASS   T11.3 FAIL
T12.1 NOT RUN - FALLBACK TO OPTION 1    T12.2 INTENTIONAL TRANSPARENCY EXCEPTION
T13.1 PASS   T13.2 PASS   T14.1 PASS
statuses that differ from the record: none
sequence finished
```

| Gate item | Result |
|---|---|
| E.1 Lean: `lake build` | exit 0, 9081 jobs, 0 lines mentioning `sorry` |
| E.1 Lean: closure audit of Revisions 35-77 (`-DwarningAsError=true`) | exit 0; 1981 theorems; nonstandard axioms `#[]` |
| E.1 Lean: `lean_statements.py` | 499 cited, 499 found, 0 missing, 0 nonstandard |
| E.1 Lean: older package with warnings as errors | **EXCEPTION**, see the entry "Lean gate with warnings as errors": 8 of 157 older modules stop on 14 `push_neg` deprecation notices |
| E.2 `master_1204_tests.py`, all scripts re-run from their seeds | exit 0; all 27 statuses equal to `master_1204_expected.json` |
| E.2 `verify_taiwan_numbers.py` | 224 claims, 1115 numbers, 0 uncovered |
| E.2 `verify_episode_sources.py` | all facts found in their sources |
| E.3 PDFs from the cleaned tree | main 40 pp (cap 40), supplement 82, Technical Appendix 80, `Paper1_SSRN.pdf` 202, anonymous copy 122, main and supplement 122, Lean statements 138; 0 LaTeX problems; 0 `??`; audit 83 / 83 |
| E.3 one date | every title page prints "December 2026"; the four compiled PDFs were made in one run (4 December 2026, 21:09:03 to 21:09:19 CST); the three bound files carry no creation date |
| E.4 T14.1 | PASS: 0 matches in text and metadata of the 122-page blind copy |
| E.5 CI | every commit of the plan so far is green, table below; the run for the commit of this entry is recorded in the handoff |

**Tests that do not pass, as they stand in the paper:** T5.1 FAIL (in part), T11.3 FAIL, T12.1 not run, T5.2
reported with 6 of 32 intervals steeper than the exponent; T4.1 and T12.2 are the authors' transparency decisions.
None of these changed in the gate.

CI runs on `main` (`gh run list --workflow ci.yml`), all `completed success`:

| Run | ID | Commit | What |
|---|---|---|---|
| #636 | 47397828067 | `9cb207bd` | Fix 9 (pre-flight) |
| #637 | 47424882318 | `9d41a5db` | Fix 5 addendum, run 3 |
| #638 | 47427108456 | `b4b322ec` | Fix 10 |
| #639 | 47431839577 | `85672029` | Fix 11 |
| #640 | 47432148031 | `80254ea0` | Fix 12 |
| #641 | 47435729710 | `6911882c` | Fix 13 |
| #642 | 47437381330 | `d9ec2962` | Fix 14 |
| #643 | 47451900301 | `87cbe730` | Fix 10 addendum |
| #644 | 47462940107 | `ba0ea048` | Fix 5 addendum 2 |
| #645 | 47464992368 | `5e162a02` | Fix 11 addendum |
| #646 | 47466639583 | `5d496e54` | Fix 12 addendum |
| #647 | 47468207585 | `8ffeeded` | Fix 13 addendum |
| #648 | 47470614903 | `8ea9230c` | Fix 14 addendum; first run with the plan tests and the scanner as a CI step |
| #649 | 47471037207 | `a82154ac` | cleanup |
| #650 | 47471093181 | `88c553bd` | `.gitattributes` correction |

The review reports of the AI panel that follows this gate are kept out of the repository
(`.gitignore`: `BLIND_PANEL_REVIEW_ROUND*.md`).

## Blind panel, round 1 (instruction of 5 December 2026): 161 defects, the revision pass `panel_1205.py`

**What the panel was.** Five AI review passes (Claude agents), each reading the compiled PDFs of 4 December cold
(no revision log, no git history, no notes): mathematics and Lean, novelty and literature, finance theory,
econometrics and empirics, writing and the blind copy. Reviewers 1 and 4 read the Lean sources and the scripts and
saved results only after writing down their cold read. This is not independent review. The reports are in
`BLIND_PANEL_REVIEW_ROUND1.md`, which is git-ignored and not in the public repository.

| Reviewer | Verdict | Score | Blocker | Major | Minor |
|---|---|---|---|---|---|
| R1 mathematics, proofs, Lean | FAIL | 6/10 | 0 | 1 | 20 |
| R2 novelty and literature | FAIL | 5/10 | 0 | 7 | 20 |
| R3 finance theory | FAIL | 4/10 | 0 | 10 | 11 |
| R4 econometrics and empirics | FAIL | 5/10 | 0 | 3 | 17 |
| R5 writing, structure, blind copy | FAIL | 4/10 | 2 | 19 | 51 |

**Where the fixes are.** One new build pass, `panel_1205.py` (applied by `master_1204.apply` after `fix12_status`
and before `signoff_1204`; blind-copy functions applied by `build_short.py`), with every replacement counted and
named by the defects it answers. Outside the pass:

- `ceiling_suite/p1_theory/stakes_table.py` (R4-001): the function behind the "Record T" column of Table 6 used a
  two-lag loop (`z * z`) while the paper's model and the variances of the same table use one lag. Corrected and run
  again; only the record lengths change: 7.2e8, 8.0e7, 4.9e7, 3.8e7, 3.2e7 (were 8.4e8, 1.2e8, 8.0e7, 6.6e7, 5.8e7),
  and the factor between S = 0.5 and S = 0.99 is 23 (was 15). The two older passes that carried the old values
  verbatim (`clarity_1202_edits.json`, `improve_1203.py`) carry the new ones. "Far beyond any daily sample" stands.
- `make_revision_figures.py` (R4-008, R5-013, R5-051, R5-053): Figure 5 had ten colours for eleven rows, so `zip`
  dropped the last row (post-March 2020, 0.0421 [0.0145, 0.0701]) while its label stayed. One colour per row, with an
  assertion; legend values to three digits; the figure is taller.
- `build_short.py` (R5-001): the blind file now binds an anonymized Technical Appendix (205 pages: 40 + 84 + 81);
  links into footnote anchors that exist only in the named appendix are dropped in the blind file.
- `test_jedc_audit_runner.py`: check 38 no longer caps the supplement (the authors lifted the cap on 4 December);
  checks 56 and 73 follow the corrected wording (access rules; "all 20 CFTC markets"); check 83 (sign-off) as before.
- `taiwan_numbers_1202.json`, `taiwan_numbers_supp_1202.json`, `evidence_sources_1202.json`: snippets follow the
  reworded sentences; one new claim covers the code-provenance sentence of Section S15. No value changed.

**Main text, 40 pages.** The additions cost about four pages. To stay within 40 the pass moves Table 4 (calendar
years) and Figure 3 (near instability) beside Proposition S4.5, the overview diagram (former Figure 2) to the start of
the supplement, the exponent figure of Theorem 7.4 into Section S17, and the sub-exponential version of Theorem 6.2
into Section S7, and it shortens contribution 4, "What is new", the verification note, the pilot discussion and
three paragraphs of Sections 6.4 and 7.4. The abstract fits on the title page again.

**The minor items done in two further batches (same pass).** Appendix A cites Theorem 7.1(iii), not (i), for the
pilot rate (R1-008); "Payoffs are motivated by" (R3-015); acronyms expanded (R5-034); one name for the uniform cut
(R5-049); the forecasting table carries a note that its rows differ only in the seventh decimal (R4-014). Then the
thirteen left after the first report:

| Defect | Change |
|---|---|
| R4-013 | standard errors for the fitted simulation slopes of Sections 6.2 and 7.3, from the new script `ceiling_suite/p1_theory/slope_se_1205.py`, which refits the saved points (it asserts that the refitted slopes equal the printed ones) and writes `slope_se_1205_results.json`; Section S21 gives the slope over the whole range ($-0.41$) and on the last step ($-0.49$) |
| R5-035 | the introduction names the 2013-2016 sample "the development data" |
| R5-036 | the Section 6.2 simulation is described in half-widths ($\pm\Delta\eta$, $\Delta\eta \in [0.18, 0.35]$); the slopes do not change |
| R5-039 | individual kernels $k^{(j)}$ in Appendix A; hats on the plug-ins $\hat a^*$, $\hat\kappa^*$; the asset value is $\bar v$ |
| R5-040 | Theorem 5.4(iv) names the objects of Theorem 6.1 it uses; Theorem 6.1(iii) defines the rescaled rates; the estimator paragraph points to Theorem 7.3 |
| R5-050 | every figure has panels "A." and "B.", sentence-case titles and a serif face: `make_revision_figures.py`, `nearcrit_admissible.py` and `intervention_figure.py` restyled and run again (Figure 1 legend "Uniform cut"); the two result files those scripts rewrite differed only in the last digits and were restored |
| R5-055 | Table 7 prints the contribution column in units of $10^{-4}$; `revision_1128b.pct` rounds half up (62.5% prints 63%) |
| R5-057 | the supplement and appendix reference lists in the main list's style, ordered by author and year; Kyle (1985) gets its issue |
| R5-059 | one running head, "Niroula, Niroula and Khatiwada" (`blind_1204.py`, `anonymize_1129.py` follow) |
| R5-065 | the table of free distributed lags is Table~\ref{S-tab:distlag}, with a caption |
| R5-068 | affiliations are marked with symbols, so text footnotes have the same numbers in the named and the blind copy |
| R5-069 | Table S1 lists Theorems 7.4, 7.7, 7.8 and Proposition 7.6 in its upper panel |
| R5-071 | no "Working Paper" banner on the title page |

**Left open, with the reason.** R2-007 and R5-005 (the authors' approval of the material of 4 December): only the
authors can lift `signoff_1204.AUTHORS_CHECKED_1204`. R5-006 (repository link): the paper carries none by the
authors' rule; the blind copy offers the archive to the editor and referees. R5-067 (seeds printed with thousands
separators in the blind copy): kept, so that the leak scanner does not read them as commit identifiers. R4-002
(interval for the ratio $4.7 \times 10^5$): the text now calls it a plug-in value under a rejected restriction and
gives the range across specifications; a bootstrap interval would be a new computation on the development data and
is not made here. R3-002, R3-007, R3-010: the limitation is stated; the extended results the reviewer sketched are not
proved here. R5-017, R5-019: partly done (a notation sentence; 40 pages with small type in the appendix and the
references).

## The authors' approval, and the gaps closed with new proofs (5 December 2026, before the panel's second round)

**Approval.** The first author wrote in the session of 5 December 2026: "i gave you approval". The flag
`signoff_1204.AUTHORS_CHECKED_1204` is set to `True`; the main text again says "All authors approved the final
manuscript" and no longer lists material as still being checked (audit check 83 follows the flag). The first author
also asked again for no repository link in the paper; there is none.

**Lean Revision 78** (`research_extension/paper1_publication_revision/PublicationRevision78.lean`, with
`PublicationRevision78Axioms.lean` and `PublicationRevision78_CORRESPONDENCE.md`; in the CI chain and the closure
audit). Every declaration compiles with warnings as errors and depends only on `propext`, `Classical.choice` and
`Quot.sound`:

```
'Paper1Revision78.bound_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.recordvalue_iii_strict_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.recordvalue_iii_choice_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.thm61_passive_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.thm61_reset_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.convSeq_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.thm73iv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision78.deterrence_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| Defect | Closed by |
|---|---|
| R1-020 | Theorem 7.7(iv) at every integer exponent `n ≥ 3`: the strict bound below `V*` at every `N` and the record choice for large `N` (`recordvalue_iii_strict_general`, `recordvalue_iii_choice_general`, `bound_tendsto_zero`); before, only `n = 4` |
| R1-019 | Theorem 6.1: the pair's nodes lie in `[-1, 1]` and its moments match, now in the conclusions of `thm61_passive_window` and `thm61_reset_window` |
| R1-021 | Theorem 7.3(iv): a population meeting every hypothesis of the cited declaration (`thm73iv_nonvacuous`, the example of Revision 38g); for Theorems 7.3(iii) and 7.5(iv) with a nonempty removed class no example is checked, and the correspondence note says so |
| R3-007 | new Technical Appendix Proposition `prop:deterrence`: a supervisor that also values the distortion it deters, at `v_c` per unit, monitors under commitment for large `N` whenever `v_c δ₀` exceeds the cost (proof on paper and `deterrence_pays`); Theorem 7.7's setting points to it |
| R1-017 | Theorem 5.4(ii)-(iii) now state the hypothesis `D > max(ā, max_i r_i)` under which they are proved and machine-checked; Table S6 again lists the theorem as checked in full |

**R4-002, the interval for the information ratio.** New script `ceiling_suite/p1_empirics/p1_ratio_interval_1205.py`
(post hoc, not registered; development data 2013-2016 only, from the cached responses of 4 December; design fixed in
its docstring before the run; a smoke run with 3 resamples and seed 1 wrote nothing; the run is made once and the
script refuses to overwrite its result). Output `results/p1_ratio_interval_1205.json`:

```
point (archived code): price 1.658e-12, tags 7.925e-07, ratio 4.779e5
199 of 199 date-block resamples (mean block 20, seed 20261205), parameters re-estimated, comparators re-optimized,
record moments held fixed; 95% percentile interval of the ratio [1.71e5, 4.07e7]; 542 s
```

Section 8.2 prints it ("between 1.7 × 10^5 and 4.1 × 10^7"). The interval is wide: the price rate is a ratio of
two very small numbers and moves by three orders of magnitude across resamples. The ratio under class-specific impacts
(R4-002(b)) is not computed.

**Plan tests kept intact.** The panel's wording changes to text that the plan tests compare with their source modules
were made in those modules (`returns_table_1204.intro_sentence`, `lucas_1204`, `aggregation_1204`,
`stationarity_1204`, `enforcement_1204`, `noise_posthoc_1204`), not in the later pass; the blind copy's clock times are
removed by `blind_1204.supplement`, which stays the last pass on the blind copies; seeds in the blind copy's appendix
are printed with thousands separators, so the leak scanner does not read them as commit identifiers.

**Left as stated limitations.** R3-002 (the desk of Theorem 7.8 and model (1)) and R3-010 (mixed-sign extensions,
profits of feedback groups): the paper states the limitation; no new result is claimed.

## Blind panel, round 2, and the second revision pass `panel2_1205.py` (5 December 2026)

Five new AI review passes read the PDFs rebuilt after round 1 cold (no access to the round-1 reports, this log or
the history; not independent review; the reports are in the git-ignored `BLIND_PANEL_REVIEW_ROUND2.md`).

| Reviewer | Round 1 | Round 2 | Blocker | Major | Minor |
|---|---|---|---|---|---|
| R1 mathematics, proofs, Lean | FAIL 6/10 | PASS 8/10 | 0 | 0 | 13 |
| R2 novelty and literature | FAIL 5/10 | FAIL 5/10 | 0 | 4 | 15 |
| R3 finance theory | FAIL 4/10 | FAIL 5/10 | 0 | 3 | 12 |
| R4 econometrics and empirics | FAIL 5/10 | FAIL 7/10 | 0 | 1 (a second, R4-002, downgraded by the reviewer after its code check) | 18 |
| R5 writing, structure, blind copy | FAIL 4/10 | FAIL 6/10 | 0 | 3 | 35 |

**The majors and what was done** (`panel2_1205.py`, applied after `panel_1205`; every replacement counted):

| Defect | Change |
|---|---|
| R2-001 | Table 2 says that, with persistence and impact known, the loop inverts and identification is Lewbel (1994) with the uniqueness of a minimal realization (Ho and Kalman, 1966); "despite the loop" is gone |
| R2-002 | the abstract says the cut "can raise it at a lower root, whose stability we do not establish"; Section 5 cites Samuelson (1947) and Echenique (2002) on reversed comparative statics |
| R2-003 | Goldenshluger and Zeevi (2001) cited for nonasymptotic AR(∞) least squares; what Theorem 6.2 adds is stated (constants uniform in the number and spacing of groups) |
| R2-004 | the introduction says the contribution is theoretical, that feedback is about 0.2% of the budget in the one market measured, and that where the barrier binds is open and needs account-level data from a high-feedback market (no such data are available here) |
| R3-001 | the uniform cut is defined as falling on feedback flow and sparing dealers and non-feedback flow; scaling every account alike changes only units (verified: with `w → θw`, `σ_ξ → θσ_ξ`, `A → A/θ` the system of Theorem 5.1 is unchanged), and cutting dealer capacity moves the market toward the fold; conclusion 1 says so |
| R3-002 | the introduction and conclusion say the charge result is partial equilibrium |
| R3-003 | "Which ceiling" says the ceiling is a reduced-form prudential target, not derived from welfare, and that in equilibrium the distance to the fold is the margin (with Brunnermeier and Pedersen, 2009) |
| R4-001 | the exact versions of `p1m_core.py` and `p1t_executor.py` that produced main Table 6 (hashes 50df914b… and 8d8a70a3…, recorded in `p1m_results.json` and `P1M_SHA256SUMS`) were found in the repository history (commits `ec766390` and `26915844`) and are archived unchanged in `ceiling_suite/p1_empirics/code_20261121/`; Section S15 says so |
| R5-001 | the delivered stand-alone main, supplement and appendix PDFs carry no links into files that are not delivered beside them (`build_short.strip_external_links`; 0 such links remain in the main PDF) |
| R5-002 | the repository is described as "the authors' repository, whose history is available on request" (no link, by the authors' rule); the blind copy says its location is withheld for review |
| R5-003 | the Table T5 row of Theorem 7.4 is split into three rows, so no row is taller than a page |

**Minors done in the same pass**: R2-006 (Hawkes papers described as they are, Filimonov and Sornette 2015), R2-007
(Tsebelis 1989), R2-010 (Hendershott, Jones and Menkveld 2011; Hasbrouck and Saar 2013), R2-012 (Chan and Wei 1987),
R2-013 (Donoho's route stated), R3-005, R3-009, R4-003, R4-005, R4-006 (286 of 293 per-stock estimates outside
(-1, 1), with median and quartiles), R4-007 (calendar years), R4-008/R5-005 (ranges), R4-009 (conditional interval),
R4-010, R4-014, R4-017 (row counts), R5-006, R5-007, R5-008, R5-021, R5-026, R5-030, R5-031, R5-032 (`\pdfsuppressptexinfo`
in the blind sources), R5-035 (Kakutani 1944 and Colliard and Hoffmann 2017 in the appendix list), R1-005, R1-006, R1-009
(the deterrence proposition and its pointer state the high stakes of part (ii)), R1-013. Every new reference was checked
on the web (publisher, RePEc or Project Euclid records).

**Page budget.** The additions put the main text at 41 pages. The proofs of the headline results (former Main
Appendix A) moved, unchanged apart from their cross-references, to the end of Supplement Section S7 (new subsection
`app:headline`), which already holds the other proofs; the main text now sets its references at normal small size
(R5-019) and has 40 pages. Audit checks 13 and 61 read the proofs where they now are.

**Left open, with the reason.** R2-004 beyond the repositioning (a high-feedback market with account-level data:
new data); R2-008 (Carré, Collin-Dufresne and Gabriel 2022: not verified here, not added); R2-016/R2-017 (restructuring
Theorem 7.1 and the title: authors' choice); R3-004, R3-006, R3-008, R3-010, R3-013 (new results; not attempted);
R4-016 (two runs of the same seeded simulation disagree at short records: reported in the supplement as is);
R5-009 to R5-020 and R5-022 to R5-038 not listed above (notation renaming, figure regeneration at 8 pt, abstract
length, heading case): editorial work left for the authors.

## Blind panel, round 2: every open minor, and the third revision pass `panel3_1205.py` (5 December 2026)

The first author asked for every open minor of round 2 to be fixed, the PDFs rebuilt, and the sign-off to cover all
of the work ("lets complete all 61 minor and recomiple ... make auto singoff on all owrk i want o verifed all wuthor
work after you work with sll minor and things"). `signoff_1204.AUTHORS_CHECKED_1204` stays True and its comment records
the request. The reviews are AI review passes, not independent review; the reports stay in the git-ignored
`BLIND_PANEL_REVIEW_ROUND2.md`.

Of the 92 round-2 minors, 30 were done in `panel2_1205.py`; R1-002, R1-010 (the stability condition with the factor
`1/(1 - r_i)`) and R5-004 (per-stock persistence outside the stationary range) were already in the text. The other 59
are done here. `panel3_1205.py` is applied by `master_1204.apply` after `panel2_1205` and before `signoff_1204`; every
replacement is counted. Where plan tests pin a module's text the edit is in the module.

| Defect | Change |
|---|---|
| R1-001, R3-008 | new Supplement Proposition `prop:principalbarrier`, with proof: when `∂_D F ≥ ν > 0` near the two principal roots, the root-perturbation argument of the proof of Theorem 7.3(iii) gives `|D_A - D_B| ≤ C(Δη)^{2K-1}`, the autoregressive coefficients differ by `C(Δη)^{2K-1}` in ℓ², and the reset bound `N ≥ cσ²(Δη)^{-(4K-2)}` holds at the principal equilibrium. The main text cites it; "supported numerically" and "holds there too" are gone. Proved on paper only |
| R1-003 | Theorem 7.1(i): `{1 + log(1/ε)}²` in place of `log²(1/ε)`; Theorem 6.2: `C` of order `m^{-4}` up to `log²(1/m)` |
| R1-004 | Supplement Theorem S8.1(i) weakened to what the proof shows: an equilibrium with `D ∈ (D_crit, 1]` for `λ < λ_crit`; the principal branch folds at the first local maximum `λ_1 ≤ λ_crit` of `ρ(D) = (1-D)/[κ_-(D)S_M(D)]`, equal to `λ_crit` when `ρ` has one peak; the proof says why; the main text says "at most `λ_crit`" |
| R1-007 | Section 2.3 says which result each part of Theorem 7.5 rests on |
| R1-008 | Table 5 and Section 8.1: the record length is the asymptotic, rate-based `1/(2I)` |
| R1-011 | Lean Revision 79 (`PublicationRevision79.lean`, axioms file, correspondence note; in CI, `olean.mk` and the closure audit, now 1,995 theorems with the standard axioms only): `price_rate_equilibrium_variance` and `price_record_exact_rate_equilibrium_variance` compose `population_innovation_variance_band` with the price-rate theorems of Revisions 34 and 50, so the band hypothesis is derived, not assumed. Row 9 of Table T6 says so (edited in `thm74_audit_1204.py`, and the table of `PublicationRevisionTheorem74Audit_CORRESPONDENCE.md` follows); Theorem 7.4 states that its bounds keep the innovation variance in a fixed band |
| R1-012 | abstract: "most parts of the main theorems ... the supplement lists the exceptions"; Table S8 row of Theorem 6.1 now lists the paper-only items of Table T5 |
| R2-005, R2-008, R2-009, R2-011 | Katz, Diab and Batenkov (2023), Carré, Collin-Dufresne and Gabriel (2022), Cai and Low (2011) cited where the reviewer asked, Brunnermeier and Pedersen (2009) tied to the fold; every new reference checked on Crossref |
| R2-014 | Supplement Section S6 states the memory scope: finite exponential mixtures and finite parametric families meeting the rank condition of Section S13; not continuous completely monotone mixtures |
| R2-015 | the supplement no longer cites 2026b for the lower bound (the sentence now says the logarithm is not shown to be needed); 2026b leaves the supplement's list; the Declarations say no result uses or cites it. No public links (authors' rule) |
| R2-016 | Theorem 7.1 is introduced as a summary of results proved elsewhere |
| R2-017, R3-015 | the abstract and Section 3 say the results cover algorithms whose flow, not position, responds to a filtered pricing error, at minute-to-day horizons. The title is kept (authors' choice) |
| R2-018 | Section 2.4 and Table T8 (`instruments_1204.py`, with its sources): order records naming the algorithm responsible for the investment decision (Commission Delegated Regulation (EU) 2017/580) and the SEC's large-trader identifiers (Rule 13h-1, Release 34-64976, 2011) |
| R2-019, R5-034 | Hardiman et al.: EPJ B 86(10), 442 (Crossref); Kukačka and Baruník; self-citations listed a, b, c, d; 2026d dated 21 November 2026 (from its source). 2026b has no recorded date and stays undated |
| R3-004 | Section 9: no test from prices of which root a market is on |
| R3-006 | Section 5: after a cut dealers need `S_M` at the post-cut root, learned at the rate of Theorem 7.4, so Theorem 7.3 compares equilibria once dealers have learned it |
| R3-007 | conclusion: prices tell "how strong a market's aggregate feedback loop is" |
| R3-010 | crowding toward a longer memory raises the group's budget contribution `w/(1-r)` at fixed weight |
| R3-011 | Section 7.6: substitution of a banned class's flow into controls biases the cross-sectional design toward zero |
| R3-012 | Section 3: `S ≥ 1` means no stationary solution of the loop; in the dealer equilibrium the case does not arise, fragility is the fold |
| R3-013 | Remark 5.2: the price record cannot separate `ā` from a zero-memory group without a lower memory bound (Supplement Theorem `thm:merged`(i); Corollary `cor:unknown_primitives` in the reset model) |
| R3-014, R4-013 | Section 8.2: `x_t` is a filtered price, not the theory's supervisory object; a measured fundamental is needed; same-day timing (`d = 0`): feedback 0.0032, foreign 0.0023, ratio 3.5 × 10⁵ |
| R4-004, R4-016 | new post hoc run `ceiling_suite/p1_theory/return_median_intervals_1205.py` (moment estimator, 200 records per length, 100 at 32 million, seed 20261205, every record's error saved): medians 0.350 [0.163, ∞], 0.124 [0.082, 0.300], 0.075 [0.050, 0.132], 0.066 [0.049, 0.188], 0.039 [0.028, 0.071] at 125,000, 500,000, 2, 8 and 32 million, with 34% to 46% of records without a root; reported in Section S17 and in the Table 4 note with the order-statistic interval of the 20-record cells (unbounded above up to 8 million). Section S17 also reports the saved first run of the 20-record simulation beside the re-run and says the short-record cells are numerically unstable. The 20-record cells of Table 4 are not replaced |
| R4-011 | Section 8.3: one pre-specified noise-injection test (two hypotheses) passes and a third, descriptive hypothesis holds |
| R4-012 | footnote: the same estimator on 20 no-feedback random-walk panels gives 0.9728; KPSS rejects stationarity of `x_t` for 33% of stocks |
| R4-015 | Section 8.2: one amendment, made after the outcome was known, moved the test out of the abstract |
| R4-018 | OLS standard error of the real-noise K = 2 slope: 0.16 (recomputed: 0.1648) |
| R4-019 | Section S18: "the 60 preceding trading days (on a day a stock does not trade, its log level is carried forward)", as `p1t_executor.prepare` does |
| R5-009 | Section 7.8: the desk's belief parameter is `β_d` (also in the two sentences that `lucas_1204.py` writes there), turnover `𝒯`; index loading `β̂_I`; lag coefficient `β̂^{DL}_{F,1}` |
| R5-010 | Table 7 and Section 8.2: budget contribution `S_c`, flow `u_{c,t}` |
| R5-011 | proofs of the headline results: `Λ'`, `H_cl(z)`, `Σ_υ` |
| R5-012 | the dealer's pricing map is `𝒫_t` |
| R5-013 | Theorem 7.8: record length `T_rec` (plan test T7.1 now looks for `O_P(T_rec^{-1/2})`); Theorem 6.2 without `θ̂`; the fine is `π_F` |
| R5-014 | Table 3 without `α_H`, with `χ, n_H, n_B, b_H, V_C, V_A, k_m, D, D_θ, h, γ, T, L, β` |
| R5-015 | `γ` defined where first used; Theorem 7.3 fixes `β ∈ (0, 1/3)`; Theorem 7.4 says what `T_0` depends on |
| R5-016 | `Δη` throughout the main text; the `Δ` row of Table 3 goes |
| R5-017 | every matplotlib figure is drawn at its printed width with about 8-point text (Figure 1; in the supplement the holdout, barrier, exponent, fragility and surveillance figures); titles shortened and legends moved off the data; the result files that the figure scripts rewrite (`nearcrit_admissible_results.json`, `intervention_example.json`) were restored from the repository |
| R5-018 | Figure 2 caption: the masked reverse-causality row (−0.0083) and a colour key; the colours now follow it (one colour per kind of row); "2019–23" |
| R5-019 | Table 4 note: the realization's primitives (`ā = 0.4`, `A = 0.188`, `σ_F² = 1`, `σ_ξ² = 0.25`, two groups around `r_c = 0.6`, cut `θ = 0.5`) and the 200-record medians |
| R5-020 | Figure S1 redrawn: rows further apart, arrow labels beside their arrows |
| R5-022 | the introduction points to Section 7.8 for the benchmark instead of repeating it |
| R5-023 | `DealerOwn`, script and Lean file names out of running text (main, S17, S20, Sections T15–T19); audit check 51 now looks for the series in the supplement |
| R5-024 | SEC, TAIEX, MSE, OOS, CI, CFTC, FINRA and TRACE spelled out at first use |
| R5-025 | US spelling throughout (centered, analyzed, behavior, neighbor, labeled, modeled, disk) |
| R5-027 | cross-references to the Technical Appendix and the supplement in one form |
| R5-028 | Declarations: results of Section S10 also appear in the first author's doctoral thesis (named copy; the blind copy withholds the paragraph) |
| R5-029 | Section S19 points to the main AI declaration and names Theorem 7.4 |
| R5-033 | the named supplement prints its two seeds and the decimal as the blind copy does, so the two supplements differ only in the redactions. In the Technical Appendix the seeds are printed by modules whose text the plan tests compare with the build, so the named appendix keeps them verbatim and only the blind copy groups their digits, because the plan's leak scanner (T14.1) counts any run of seven or more hexadecimal digits; the values are unchanged |
| R5-036 | abstract shortened from 288 to about 200 words |
| R5-037 | main section headings in sentence case (plan test T4.2 and the headline lookups follow) |
| R5-038 | breakable declaration name in Section T5 |

**Page budget.** With Figure 2 at its printed width the main text ran to 42 pages. Figure 2 moved, with its caption,
to Supplement Section S15 beside the sensitivity tables it summarizes (the main text points there; its numbers are
checked by the Taiwan verifier as supplement claims); the summary, known-results and notation tables are set at
footnote size, the float spacing of the main text is slightly tighter, and the added sentences were shortened. The
main text has 40 pages.

**Checks updated with the text.** `taiwan_numbers_1202.json` and `taiwan_numbers_supp_1202.json` (snippets that
changed; new claims for the random-walk benchmark, the KPSS share, the same-day run and the masked reverse-causality
row, with two new sources `ST` and `STR`); `evidence_sources_1202.json` (the TRACE sentence); audit checks 51 and 59;
plan tests T4.2 and the headline lookups (sentence-case headings); `blind_1204.supplement` now checks that the seeds are
already printed in the shared form.

**Plan tests.** The full sequence (two builds, Lean statements 504 of 504, audit 83 of 83, Taiwan verifier 234 claims and 1,153 numbers with none unchecked, episode sources, `lake build` with no `sorry`, closure audit, plan tests) passes; every plan-test status equals the record (`master_1204_expected.json`).

**Left as it is, with the reason.** R2-017 (the title: the authors' choice; the scope sentence is added). R3-004 asks
for a corollary that tests the root from prices; none is proved, and the text says so. The date of 2026b is not
recorded anywhere in the repository.

## Blind panel, round 3, and the fourth revision pass `panel4_1205.py` (5 December 2026)

Five new AI review passes read the PDFs of commit `23060d57` cold (no earlier reports, log or history; not independent
review; reports in the git-ignored `BLIND_PANEL_REVIEW_ROUND3.md`). Verdicts: R1 mathematics PASS 8/10 (0 major, 12
minor); R2 literature PASS 8/10 (0, 17); R3 finance theory PASS 7.5/10 (0, 15); R4 empirics FAIL 6.5/10 (2 major,
11 minor); R5 writing and blind copy FAIL 7/10 (1 major, 33 minor). The first author asked for every finding to be
fixed and for the sign-off to cover the work; `signoff_1204.AUTHORS_CHECKED_1204` stays True. `panel4_1205.py` is
applied after `panel3_1205`; module text pinned by plan tests was edited in the modules.

**Majors.**
- R4-001, R4-002: new post hoc run `ceiling_suite/p1_theory/estimator_as_defined_1205.py` (seeds 20261205 and
  20261206, written and run on 5 December) with the estimators exactly as the theorems define them: search interval
  `[max(D_min, rbar) + mu, 1]`, `mu = 0.2`, clipped root, fixed fallback `abar` (the budget after a full cut); 200
  records per length; both readings saved (fallback as `abar`, fallback as infinite error). Section 7.3 (six lengths
  from 2,000 to 64,000): no fallback; slopes -0.46 [-0.62, -0.30], -0.37 [-0.52, -0.23], -0.39 [-0.43, -0.36], between
  the guaranteed gamma/2 at the floor (0.32, 0.30, 0.29) and h/2 = 0.47. Table 4 returns: fallback in 88%, 73%, 62%,
  40%, 23% of records from 125,000 to 32 million; median 0.033 [0.028, 0.048] at 32 million (lower end of the
  extrapolation 4.1e8); pricing errors never fall back (0.0007 [0.0006, 0.0008] at 500,000). Table 4's note says which
  estimator each cell uses; Section S17 reports every run. The 20-record cells stay printed (plan test T6.1).
- R5-001: "registered" is defined as a commit to "the authors' time-stamped repository (history available on
  request)" in the named copies (`status_1204` caption, Section S18.1) and "a time-stamped repository (location
  withheld for review)" in the blind copies (`panel_1205` anon functions).

**Mathematics (R1).** Theorem S8.1: `F_-` is strictly convex on the branch (proof added: `kappa_-` and `S_M` positive,
decreasing, strictly convex; Lean `p1_fragility_FDD_pos_all_K`), so it has at most two roots, `rho` has one local
maximum and the principal branch reaches `lambda_crit`; the hedges and the assumed `F_DD > 0` are gone (R1-001,
R3-003). Proof domain of Theorem 7.3(ii) (R1-002); whose root `D_theta` is in 7.3(iii) (R1-003); Proposition S16.1
cited in the introduction, listed as paper-only in Table S8, uniform constants as the spacing shrinks (R1-004); "most
parts" everywhere (R1-005); Theorem 5.1(iv) threshold depends on the rates for mixed signs (R1-006); transfer to tap
records in the proof of Theorem 7.5(i) (R1-007); "at most an extra logarithm" (R1-008); Table T6 row 8 states that the
cited declarations exclude `theta = 0`, covered by `full_cut_budget` (R1-009; the classification is kept, plan test
T3.2 pins the counts); margins stated in Theorem 7.4(ii) (R1-010); inputs of the attaining estimator in 7.4(iii)
(R1-011); realization cited and `A = 0.18824` (R1-012).

**Literature (R2).** Maschler (1966) cited and Theorem 7.7(iii) presented as an inspection-game property, crowding in
memory as the new part (R2-001); Cont and Wagalath (2016), Lee, Liu, Roll and Subrahmanyam (2004), Kalman (1963) and
the SEC's Tick Size Pilot order (Release 34-74892, 2015) in the main list; Hardt et al. (2016), Kacperczyk and Pagnotta
(2024), Huddart, Hughes and Levine (2001), Westerhoff and Dieci (2006), Grinblatt and Keloharju (2000), Koijen,
Richmond and Yogo (2024), Gabaix and Koijen (2024), Tsiamis and Pappas (2021), Miller (1970), Micchelli and Rivlin
(1977), Donoho (1992), Heinrich and Kahn (2018), Wu and Yang (2020) in a new paragraph of Section S6 and at the point
of use of the moment-matching construction (R2-002 to R2-007, R2-011, R2-012); every new reference checked on Crossref
or the SEC record. Ho--Kalman wording (R2-008), Obizhaeva and Wang (R2-009), Noh (R2-010), Katz et al. format
(R2-013), "pp." and issue numbers in all three lists, the appendix list sorted, its one DOI dropped (R2-014, R5-027);
CFFEX source pointer (R2-015); companion note described, blind self-citation without a letter (R2-016, R5-004);
Theorem T8.1 called a standard identity (R2-017).

**Finance theory (R3).** Which root a market is on can be read from the record, at a rate not stated; the reversal is
local (one-group example: a 50% cut removes the lower root, recomputed) (R3-001); what dealers know (R3-002); ceiling
and fold margin in Section 9 (R3-004); charges as a reduced-form map with dealers spared (R3-005); instruments sorted
by smoothness of incidence (R3-006); Regulation T margin classed as a cap in Table T8 (R3-007); "idealized" and "under
a common price impact" in the abstract (R3-008, R3-012); price-only results as a robustness bound (R3-009); conditions
in the conclusion (R3-010); positivity (R3-011); Table 5's ceiling placed by construction (R3-013); calendar
conversions labelled (R3-014); dealer entry labelled a conjecture (R3-015).

**Empirics (R4, minors).** Table 4 pricing-error cell at 500,000 from 200 records, "median error below 0.01" (R4-003);
slope intervals and the "flat" wording (R4-004); Fisher row evaluation points and spacing (R4-005); the holdout is
reproduced by feedback 2.9 times the estimate and cannot exclude 8.4 times it, 4 panels per value (R4-006); P1M
protocol written 21 November, after the 8 November readout (R4-007); the ratio's two sources and the year interval
4e8 to 6e11, the Pinsker bound 0.31 on the 242,234 tagged rows beside 0.33 (R4-008); criteria of the divergence
conversions (R4-011); within-economy variance cost 1.5% and 11.5% (R4-012). R4-009 (look-ahead in the index beta and
the bootstrap holding the filter fixed) and R4-013 (third-party verification of the registration) are stated, not
re-estimated: re-filtering inside the bootstrap needs a new run on the development data, and the history is available
on request.

**Writing and blind copy (R5).** Blind timeline sentences grammatical (R5-002); seeds plain in the named copies,
grouped only in the blind copy (the plan's leak scanner counts any run of seven or more hexadecimal digits) (R5-003);
fraktur margin in Theorem 6.2 (R5-005); calligraphic pricing map (R5-006); local symbols noted in Table 3 (R5-007);
`F` and `lambda_crit` defined where used (R5-008, R5-009); `U_{t-1}` (R5-010); activity `w/(1-r)` (R5-011); the reset
rate with its factors (R5-012); Figure 1 ceiling (R5-013); "the persistence a" (R5-014); the Technical Appendix as a
separate supplementary file (R5-015); scope sentence on the companion note (R5-016); noise-injection counts in one
vocabulary (R5-017); class-report paragraph rewritten (R5-018); holdout paragraph in three parts (R5-019); "(written
Delta-eta below)" deleted (R5-020); Figure S1 labels on their arrows (R5-021); legends moved off the data in the
barrier, surveillance and holdout figures, two-sided test named as in Theorem 7.7 (R5-022, R5-023, R5-025); fragility
panel B zoomed (R5-024); Table S6 ranges stacked (R5-025); Figure 1 markers (R5-026); "gray", "canceled", closed
prefixes (R5-028); powers of a bare Delta written with Delta-eta (R5-029); "revision plan" replaced by the dated
specification (R5-030); plain-language abstract (R5-031); AI use in the research described apart from the writing
declaration (R5-032); link colour black in the main text, whose supplement references cannot be clicked (R5-033); PDF
titles of the named supplement and appendix (R5-034).

**Page budget.** Table 2 (closest known results) moved to the Online Supplement after Table S1, the main reference list
is set at footnote size, and the added sentences were shortened; the main text has 40 pages.

**Checks updated with the text.** Taiwan claims (Table S6 stacked ranges, plain seeds, noise-injection wording, the
new holdout, ratio and protocol numbers); audit check 63 (the "most parts" wording); the class-report paragraph keeps
the phrases audit check 73 recomputes.

## 5 December 2026: blind panel, round 4 (panel5_1205.py)

Seven AI review passes (not independent review) read Paper1_SSRN.pdf, the Technical Appendix and the Lean files of commit
99cae983; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND4.md. Every finding was worked on; the pass applies
after panel4_1205 and before the sign-off. Simulations and bootstraps added for this round were run on 5 December 2026,
post hoc and not registered, on synthetic data or the 2013-2016 development data only.

**Theorem 7.4 and its audit (R3, R4).** Part (ii) states the Lean margin kappa_p; part (iii) lists every input of the
estimator, including the margin and r-bar; the printed estimator projects the root estimate onto the search interval, as
the code and Lean do. Table T6 rows reclassified (11 same, 7 wider, 3 narrower or other); the "reading" rows are gone.
The register row now cites the two Revision 79 declarations that derive the variance band and the Lemma A certificate,
so PublicationRevisionTheorem74Audit.lean audits 32 declarations (compiled: standard axioms only). The six supporting
declarations Table T6 also cites were checked separately with #print axioms. Registers S9/T5 made consistent; names that
are not unique are tied to their file; the Revision 50 note no longer claims a build path and marks its quotations as
superseded.

**Proofs (R1, R2).** Stability margin uniform in the spacing in Theorem 7.1 and Proposition 7.2(ii); the largest group
defined by activity; epsilon range in Section 6.3; hypotheses governing Theorem 7.5(iv); the two-sided crowding bound
cites its envelope; the mixed-equilibrium step of Proposition S11.2 now defines its rate bound and proves that it vanishes
(first-order condition at every minimizer); (2K-1)! in the proof of 7.3(iii); Delta (not Delta-eta) throughout S13-S14;
Phi lies inside the impossibility region of Theorem S10.1(iii); the two weights of check S16(c) re-certified in ball
arithmetic to five digits. Theorem 5.4: what prices identify (D = 1 + a-bar - phi_0), the effective weight and the
quantifier order, sigma_F > kappa* sigma_xi for the low-impact root, and when the common root is principal (strict
convexity; a realization with D = 0.75 principal in both economies was computed). Response gaps given with their
normalization (unit innovation and unit flow, recomputed). Solver checks: undefined symbols removed, the second
equilibrium D = 0.818 listed, the Gauss/Radau rates stated, A = 0.26 gives no equilibrium (all recomputed).

**Simulations and Table 3 (R2, R5, R7).** Table 3 is printed from the 200-record run of the estimators as defined
(estimator_as_defined_1205b.py): intervals, fallback shares and the guaranteed exponent gamma(r-bar + mu)/2 = 0.30; the
20-record cells are labelled superseded in Section S17. Section 7.4 slopes now carry bootstrap intervals over records and
are compared with gamma(D_theta)/2 and with the guaranteed exponent; S16(e) points to that run. Realizations named by
their spacing. Section 8.1 attribution recomputed: holding feedback's share fixed gives a factor of 10.3 of the 23.

**Economics (R6).** The lower-root reversal is not local (0.755 to 0.913); equilibrium selection is assumed, not tested
(conclusion and abstract). The uniform cut is described as the only instrument whose ceiling compliance prices certify,
not as a welfare-ranked default; Theorems 7.3-7.4 learn an effective-persistence statistic, not the fold distance.
Exposure versus flow: a quadratic charge on flow is an exact uniform cut. Three tiers of incidence (square-summable,
analytic but not square-summable such as the uniform cut, kinked). French tax exempted intraday round trips. Transient
impact no-manipulation condition attributed to Gatheral (2010) and Alfonsi, Schied and Slynko (2012); added references
verified on Crossref. Maschler, kill switches and market-access rules, dealer knowledge of S_M, detection-only payoff,
report noise in Figure 1B, Theorem S8.4 relabelled with a fixed dealer pricing rule.

**Empirics (R5).** The parameter bootstrap of the information ratio rerun with 999 resamples (p1_ratio_interval_999_1205.py):
[1.8e5, 3.3e7]; S15 describes its design. Assumptions behind the Pinsker panel bound stated; "at least" for the record
length; the power simulation saturates and lacks a same-day channel; amendments A3 and A4 described; protocol date and
the two panels stated; class-ordering tests reported as mixed with one k/n convention; per-stock S2 results described as
uninformative (fit-period median 1.32); excess kurtosis 16.4 and the noise windows.

**Appendix and presentation (R4, R7).** Quasi-orthogonal exactness and level-set finiteness are proved in Lean in
general; Proposition 7.2 rows corrected; exact counts in T19 (202 in exact arithmetic, the one remaining combination);
Table T3 noise-injection row, scorecard moved to the caption, k/n convention, the holdout's registered verdict beside its
label; Section T8 title; Theorem T9.1 constants defined and the crossing claim moved to the remark; Conjecture T7.1
restated around its proved parts; tie-breaking presented as a variant; Section 31 fees and an operating periodic auction;
Corollary T1.3(i); robustness calibration primitives; "Main" prefix on running references; subsection numbers S7(a) style;
notation (Gamma for the loop transfer, C_1, C_2, Sigma_y and Sigma_Delta, class index j in Section 8.2, k^(j));
revision-history wording removed; link colours; merged-PDF outline rebuilt with page offsets and dated metadata;
Figure S2 labels; Figure 1 caption states theta = 1/3.

**Page budget.** Main references in two columns with slightly tighter line spacing, smaller captions, one uncited
reference (Huberman and Stanzl, cited in the supplement) dropped from the main list, and shorter wording; main text 40
pages.

**Checks updated with the text.** T6.1 reads the rebuilt Table 3 from the as-defined run; audit check 61 accepts the
"Main" prefix; lean_statements.py reads axiom lists that Lean wraps over several lines; Taiwan claims for the new
sentences (all 1,193 numbers in scope checked); certify_numerics_1202 prints the two weights to five digits.

## 5 December 2026: blind panel, round 5 (panel6_1205.py)

Seven AI review passes (not independent review) read the round-4 build (commit 17d003d5); the reports are in the
git-ignored BLIND_PANEL_REVIEW_ROUND5.md. Verdicts: R1 PASS, R2 PASS, R3-R7 FAIL (6 majors in all, about 150 minors).
Every finding was worked on; where a number was changed or added it was recomputed or read from a saved result.

**Economics (R6).** The conclusion no longer says the uniform cut is the only certifiable instrument: before any
instrument is applied and without class records, prices certify a ceiling only for an instrument whose incidence is
known (this cut, or a small charge on desks with common known preferences), not for a halt. The sorting of real
instruments is stated under its condition (common, known preferences; otherwise Proposition T15.1). Which decision the
(Delta-eta)^-(4K-2) rate prices is stated (the latent most active group; for an account-defined class prices carry no
information). The abstract says the cut lowers the effective budget, that a ceiling is certified at fixed impact, and
that a pilot reveals its effect after the fact. Kinked instruments carry O(Delta-eta) stakes; a tax can raise the budget;
the crowding game is about detectability; Proposition 7.6's retention differs from the ceiling cut; Maschler in Table
S2; Brunnermeier-Pedersen as an analogy; the episodes lie outside the model's horizon; Chiarella, He and Hommes (2006)
and Hardt et al. (2016) added (Crossref); Robinson (1978) could not be verified and is not cited.

**Lean registers (R3).** Table T6 rows 2, 8, 12 and 16 reclassified (now 9 same, 7 wider, 5 differ); the
not-covered list names the target at theta = 0, total variation to M0, the weight band of the alternatives and the
recursion-to-law step. Theorem S9.1 and Lemma S9.2 are no longer listed as checked in full. The 7.4 register rows list
what is on paper. Axiom outputs archived in research_extension/paper1_publication_revision/receipts/. Every "and four
others" / "twelve others" / wildcard replaced by names; stale notes and README corrected.

**Proofs (R1, R2).** Equilibria between two memory rates (a stable one when the admissible interval is empty, computed);
a realization whose shared root is principal (computed, S16(f)); 5.4(iii) on the low-impact root with phi_0 defined;
sigma_F > kappa* sigma_xi in the proof of 5.4(iv); controllability argument; "to first order" in 5.1(iv); epsilon_S in
S16; unused hypothesis dropped from S16.1; the undefined S8 bound replaced by Lambda_0 > 0 (A < 0.4); fold ratios named
by their lambda; Delta-eta small in 7.3(iii); the wrong explanation of the -0.42 slope withdrawn; hypotheses of 7.5 and
7.7(iii); 6.1(iii) rate in equilibrium with the 1/gamma inflation.

**Empirics (R5, R7).** "Calibration" of the Section S16 example relabeled a numerical example. Table 3: medians among
records with a root, the 1,000-observation record as an upper bound (0.011 at 500), extrapolation from the with-root
median (2.2e8 to 6.7e8), weights and pre-cut root of the realization. Section 7.4 slopes with both interval types and the
oracle memory bound. The superseded bootstrap interval removed from the takeaway. Holm family, block-length rows,
dealer-own sample, tagged rows, timing (d = 0 vs d = 1), first-differenced uniform range, equal-size uniform cut in
Table 4 (0.2% and 1.2%), T18 coefficient 0.98 explained, Nickell sentence, noise days, S17 labels. The two holdout
p-value questions (2023 p = 1.000; block-length B) are disclosed, not re-derived: the holdout files were not reopened.

**Presentation (R4, R7).** Conjecture T7.1 states the pro-rata rule Lean computes; sniping share; register completeness
claims; Theorem T9.1(i) quantifier; Table T3 p-value, amendments, caption and Korea row; numbering and cross-references;
notation notes; reference order and format; figures (Figure 1 5% line and range, Figure S2 legend, Figure S3
annotation); merged-PDF page labels and metadata; notation table moved to the supplement; the reference list set
smaller to keep the main text at 40 pages.

## 6 December 2026: blind panel, round 6 (panel7_1206.py)

Seven AI review passes (not independent review) read the round-5 build (commit 52e4d945); the reports are in the
git-ignored BLIND_PANEL_REVIEW_ROUND6.md. Verdicts: R1 PASS; R2-R7 FAIL with 10 majors in all (several the same
register rows), about 120 minors. The first author asked that every reviewer pass. Every major was fixed; minors were
fixed where they change a statement, a number, a register or a cross-reference.

**Registers (R2-001, R3-001, R4-001 to R4-003, R7-001).** Theorem 7.4 rows of Tables S10, T4 and T5 now say the Lean
statements start from the stationary Gaussian law of the record and list the step from the recursion to that law on
paper, with the target at theta = 0, total variation to M0, the weight band of the alternatives, the two-stage estimator
and populations that are not finitely supported; (ii) needs memories not all 0. Theorem 7.3(iv) lists the same step on
paper. Theorem S9.1(ii) under the loss hypothesis is on paper (Lean: strictly convex cost). Lemma T1.5(iii) is credited
as the counting step given parts (i)-(ii) and finite level sets. Table T6: row 1 is a reparametrization (same), row 13
is implied by r_i in (0,1) (same), row 3 is narrower (Lean starts from the law), duplicated labels removed, row 6
cited; rows 16 and 18 record atoms at memory 0 and the band in the coefficient table. Counts now 11 same, 5 wider,
5 differ (main-text note, T12, plan test T3.2). "Six supporting ones" replaced by four theorems and two estimators.

**Numbers (R5-001, R7-002, R6-001).** Table 2: the pricing-error cell said "below 0.001 from 125,000 on"; the saved run
gives 0.0010 [0.0008, 0.0012] at 125,000 (now printed from the file; the run stops at 500,000). Section 8.1: the
sentence that the variance cost grows with the feedback share is withdrawn (budget and share rise together along the
table); Taiwan's stakes are attributed to its 0.2% feedback share. S18 standard-error ratio corrected to about twelve
(0.011 against 0.0009, from power/sizing_results.json). Window count about 4,300 (30,219 changes over 21 days).

**Other.** Theorem 7.3(iii) smallness condition stated as the one its proof uses; "causal" in Section 3; nu among the
inputs of 7.4(iii); Conjecture T7.1 states the conjecture as part (iii) and what Lean checks; S9.1 for an
extended-valued loss (on paper); S15.1 impact response stated as an assumption; Table 2 caption: fallback includes an
undefined plug-in, oracle depth L' (rho = 0.791, computed); p <= 10^-4; executor rule p = 1 when the statistic is not
positive (p1t_executor.decide); Prony benchmark given the true center and spacing; Robinson (1978) added (verified in
the LSE repository record: Scandinavian Journal of Statistics 5, 163-168); Hale-Townsend issue 35(2) (Crossref); PDF
keywords match the printed ones; archive notes (526 names, Table S10). Main text kept at 40 pages by shortening
sentences whose last line held one word.

## 6 December 2026: blind panel, round 7 (panel8_1206.py)

Seven AI review passes (not independent review) read the round-6 build (commit fb67bbda); reports in the git-ignored
BLIND_PANEL_REVIEW_ROUND7.md. Verdicts: R1, R2, R4, R7 PASS; R3, R5, R6 FAIL with 4 distinct majors, all fixed:
- R3-001: the registers (S10, T4, T5, T12(f)) now list on paper that the alternatives of 7.4(ii) can be taken with
  positive weights and memories in (0, r-bar]; the target at theta = 0 is filed under (i).
- R5-001: only the foreign response changes sign under first differencing; the dealers' stays negative (-0.0225 at
  baseline, -0.553 first-differenced; p1_dev_checks_results.json).
- R5-002 / R6-002: Proposition S15.1 separates securities only with common kappa_0, d_kappa and K_rem; otherwise the
  normalized change does; proof restated across two securities.
- R6-001: Section 9 no longer says prices certify only instruments with smooth incidence; it says the cut and a small
  charge are certified at a cost free of the spacing, halts are not, and exit taxes and caps not to accuracy of order
  Delta-eta (Theorem 7.8).
Minors fixed: registers (thm73iv_nonvacuous in T5, a < S for 7.2(i), the 6.2 law step, S9.1 extended losses and
price-contingent rules, cost invariance on R^K, the post-cut root and (2K-2)! constant of p1_eqcut_iii, the conformal
certificate proved, turnover orthogonality on paper); T6 rows 10 and 12; audit dates; |D-hat - D| <= ...; continuation
of the lower root; Section 2.5 inspection games; S9(b) tagging formula; Theorem 4.1 cited for labels; S20 and Section
7.8 cross-references; Table 2 depth rule with its +5 offset. Not changed: the Grabovsky-Hovsepyan page range (Crossref
gives 140-171, as printed); Table 2's 2,300 years (2.22e8 / 98,280 = 2,259, rounded as printed); Theorem 7.3(iv)'s
1 - 3 beta (weaker than proved, true).

## 6 December 2026: blind panel, round 8 (panel9_1206.py)

Seven AI review passes (not independent review) read the round-7 build (commit 6d963367); reports in the git-ignored
BLIND_PANEL_REVIEW_ROUND8.md. Verdicts: R1, R2, R5 PASS; R3, R4, R6, R7 FAIL. The majors were one register issue seen
by four reviewers and one sign error:
- Registers (R3-001, R4-001, R4-002, R7-001, R6-003): every Lean statement about a passive record starts from the
  record's stationary Gaussian law (recordLaw, stationaryRecordLaw); the captions of Tables S10, T4 and T5 now say the
  step from recursion (1) to that law is on paper for every row, and the rows of Theorems 6.2, 7.1, 7.3, 7.5 and
  Proposition 7.2 say it too. Table T4 rows of 6.2 and 7.3 no longer say "none" or "end to end".
- Theorem 7.3(iii): the Lean statement p1_eqcut_iii (Paper1EquilibriumCut.lean, hypotheses hDB, hDBl, hSA1) takes the
  largest post-cut root of F_B and S_{M_A}(1) >= s_0 as hypotheses; the main text and registers now say so, both
  proved on paper.
- Theorem S9.1 (R6-002, R7-002): Tables S10 and T4 list extended-valued losses and price-contingent rules on paper and
  Lean's invariance on R^K; Theorem 7.1's rows point to them.
- Section 7.6 (R6-001): a class that moves its flow from treated to untreated securities overstates a
  treated-minus-untreated contrast (it does not bias it toward zero).
Minors: Table 2 depth constant printed as rho = 0.79072 (0.791 gives 31 at T = 125,000; the run used 30); the
"5 differ" split (4 narrower, 1 different estimator); kappa > 0 in Section 5; minimax_uniform located in Revision 10.

## 6 December 2026: blind panel, round 9 (panel10_1206.py)

Seven AI review passes (not independent review) read the round-8 build (commit 2233b2f0; CI #660 green); reports in
the git-ignored BLIND_PANEL_REVIEW_ROUND9.md. Verdicts: R2, R5, R6 PASS; R1, R3, R4, R7 FAIL. Majors, all fixed:
- R3-001: Theorem 4.1 moved out of "checked in full": in Lean the public signal is a function of the price path; signals
  that also depend on the fundamental path and exogenous public variables, and the claims about laws for a random
  fundamental, are listed on paper (S10, T5).
- R1-001: Theorem S8.1(i): that F_- has at most two roots, that rho has a single local maximum and that the root is the
  largest one continued from lambda = 0 are on paper; Lean proves a root in (D_c, 1] below lambda_crit, none above, and
  local branches (S10, T4, T5).
- R1-002: Theorem 5.1(i), converse: nondegeneracy of the stationary state law and the computation of E_t x_{t+1} are
  on paper (S10, T5; T4 group row points to T5).
- R7-001: Theorem 7.3(i): Lean proves the budget formula; the two-population example is numerical (ball arithmetic).
- R4-001: Theorem T9.1(i) now assumes the shock bound almost surely (a counterexample showed the a.e.-path wording was
  too weak); a mathematical correction of the statement.
Also: register captions say what Lean proves of the record-law step (cohort_stationary_record_law at fixed impact,
actual_error_record_law); Section 8.1 "1.1%" (recomputed with p1_theory/stakes_table.py: 1.4096 against 1.4260); U != 0
in Section 7.7; "end to end" removed for 7.3(iv). Not changed: the memory-0 groups of the 7.3(i) example (already
labelled the limit eta = 1; replacing them would change certified numbers).

## 6 December 2026: blind panel, round 10 (panel11_1206.py)

Seven AI review passes (not independent review) read the round-9 build (commit c28230a5); reports in the git-ignored
BLIND_PANEL_REVIEW_ROUND10.md. Verdicts: R5, R6, R7 PASS; R1, R2, R3, R4 FAIL. Majors, all fixed:
- Theorem T9.1 (R2-003, R4-001: counterexample to the closed-loop branch; the induction step x~B = x~A was false):
  the theorem is weakened to rounding by an observer of the unrounded record, where |p^A - p^B| <= ||h^A - h^B||_1
  ||v||_inf <= C v-bar (Delta-eta)^{2K-1} holds at every date; closed-loop tick clearing is stated as not covered.
  The register row now credits Lean with the one-date rounding step only (R1-002, R2-002, R3-001).
- Theorem 5.4 (R1-001, R3-002): no longer "checked in full"; the step from the record law to phi_0 and the Schur
  stability of the common root are listed on paper (Lean: the identity p1_eqcut_phi0; a budget inequality).
- Section 7.8 (R2-001): the middle tier is for incidences whose Taylor coefficients grow at most polynomially (by
  Theorem S10.1(i) the cost is sigma^2 A_g(T) eps^-2; geometric growth costs a power of 1/eps).
Minors: Table T6 row 9 sign (minus the second difference); Katz, Diab and Batenkov (2024) published version
(Crossref: Applied and Computational Harmonic Analysis 73, 101687); the 2010 and 2014 episodes are events of
minutes; the pre-set check of the two-horizon reading fails (p1_stationarity_horizon.json) and the text says so;
"near-parametric" for Theorem 7.5(ii).

## 6 December 2026: blind panel, round 11 (panel12_1206.py), partial

Seven AI review passes (not independent review) were started on the round-10 build (commit 5c872353; CI #662 green).
Only R3 (Lean) finished before the weekly usage limit stopped the other six (reset 11 December); its report is in the
git-ignored BLIND_PANEL_REVIEW_ROUND11.md. R3: FAIL with one major, fixed:
- Theorem 5.4(iv) (R3-001): Lean shows that kappa = kappa* D solves the dealers' quadratic, which holds at either
  root; that the realized economies sit on the low-impact root kappa = kappa_-(D) under sigma_F > kappa* sigma_xi is
  now listed on paper in Tables S10 and T5.
Minor: "Katz et al. (2024)" in the main text, matching the reference list. R1, R2, R4, R5, R6 and R7 of round 11 are
to be resumed after the reset.

## 6 December 2026: every open minor of rounds 10 and 11 (panel13_1206.py)

The first author asked that every open minor be closed and the signed-off PDFs be rebuilt. The latest report of each
of the seven AI review passes (not independent review; R3 from round 11, the others from round 10) listed 121 minor
findings, several of them the same item seen by two or three reviewers. The six round-11 reviews that the usage limit
stopped were not rerun, so this pass has not itself been reviewed.

**Closed by a change (about 105).**
- Statements and proofs: kappa_-(D) defined in Section 5; Theorem 5.1 states that the market clears at every state,
  and its proof matches coefficients on that basis (no reachability argument; the Lean statement assumes the same);
  Theorem 5.4(iv) is marked an existence statement about low-impact equilibria with the probe priced as noise; D_crit
  defined in Theorem S8.1; the proof of 7.3(iv) says it gives 1 - 2 beta, which implies the stated 1 - 3 beta;
  7.5(ii) passive version with probability 1 - 4 beta; the S4.1 and 7.2(iii) proofs use one symbol each; Theorem T9.1
  defines its input, responses and bound and states its scope (bounded inputs, no Gaussian news); Section T7 is split
  into Proposition T7.1 (the fixed-batch facts, machine-checked) and Conjecture T7.2 (the open claim), with the clock
  probabilities as an informal remark; Corollary T4.3 states the quadratic routing cost.
- Registers (Tables S10, T4, T5, T6, Section T12): captions say what the two record-law declarations state (the
  causal moving-average solution; positive-semidefinite covariance sections); fixed-impact rows name the part left on
  paper; Theorem 5.1 (necessity; hypotheses of the uniform expansion), 5.4 (p1_eq_reduced_form, p1_eq_realize_dealer
  cited), 7.3 (hypotheses in one wording, s_0 defined, the factorial note moved), S9.2, S13.1, T1.4, T9.1 (arithmetic
  identities that credit nothing are labelled so), Corollary T1.2, the Section 8.2 row (Pinsker is a premise of
  pinsker_record_length); Table T6: the convention for row 13, the Revision 79 statements named, row 18; the longest
  rows of Table T5 are split so that pages are no longer mostly blank.
- Numbers and empirics: the same-activity uniform cut is saved (p1_theory/stakes_same_activity_1206.py: 0.22% and
  1.15%); Table 3 names the economy of two columns; Table 2 row labels; cap multiples in S15 (one, two, five, ten);
  dates of the P1M-A1 run (22 November) and of the ratio bootstrap (00:50 UTC, 6 December); "thirteen times"
  (0.01115 / 0.000877); the dagger on the H1 row of Table S5; the power grid rests on 4 panels and turns down above
  lambda = 7; the registered S2 text (development interval) against the executor (fit-period interval).
- Economics and wording: "prudential ceiling" throughout; Theorem 7.3 as a comparison of stationary equilibria;
  known incidence in the introduction; what applying a uniform cut presupposes; the 2010 and 2014 episodes; Toth,
  Palit, Lillo and Farmer (2015), van Kervel and Menkveld (2019) and Danielsson, Shin and Zigrand (2004) cited
  (Crossref-verified).
- Presentation: Figure S3 redrawn with legends below the axes; Figure S6 with labelled ticks and its parameters in the
  caption; numbered PDF bookmarks, with bookmarks for Declarations and the three reference lists; the join time as the
  creation date of the bound PDF and the printed keywords in the appendix metadata; duplicate section titles renamed;
  the notation table lists the symbols reused locally; Tables S7, T1 and T2 cited; Table T1 lists the scripts of S12,
  S17, T13, T19 and Section 8.1. Main text kept at 40 pages by shortening sentences whose last line held a few words.

**Closed by disclosure, because the fix needs new data, the holdout files or a new Lean proof (not done).**
- R5-003: the 23 March 2020 split is not reconciled with the registered annual rows (the holdout files were not
  reopened); the text says so.
- R5-011: the power simulation still has 4 panels per lambda (raising the count is a new simulation).
- R5-018: no residual-autocorrelation test of the rule equations is run; the text states the consequence. Proposal for
  the authors: an LM or Arellano-Bond-type test on the development panel.
- R3-008: the positive-semidefinite hypothesis of actual_error_record_law is stated, not removed by a Lean proof.
- R3-003: the docstring of PublicationRevision16.lean keeps its old numbering (Lean files are not edited); Table T4
  says what the declaration is.

**Not changed, with the reason.**
- R7-033: the abstract has about 258 words; the journal's limit was not confirmed, so it was not cut.
- Theorem 7.3(i) example: the groups at memory 0 stay (stated as the limiting case eta = 1; replacing them would
  change certified numbers).
- R7-022(2): the four Niroula entries stay in suffix order (an earlier round asked for it).
- R7-025: no XMP metadata stream is added. R7-019: Figure S6 keeps its place. R7-023: the supplement's list keeps its
  duplicates; the rule is stated under the list. Notation clashes (R4-022, R6-011, R7-014) are declared in the
  notation table and at the head of Section T19, not renamed.

## 6 December 2026: blind panel, round 12 (panel14_1206.py)

Six AI reviewers read the SSRN PDF and its appendix only. Verdicts on that PDF: R1, R2, R3 and R5 FAIL with one major
each, R4 and R6 PASS; 4 majors and 146 minors in all. AI reviews are not independent review. The reports
are kept out of the public repository (BLIND_PANEL_REVIEW_ROUND12.md).

**Majors, all fixed.**
- R1, R2, R5: fixed in panel14_1206 (lists MAIN_R1/SUPP_R1/TECH_R1, MAIN_R25/SUPP_R25/TECH_R25).
- R3-001: Table T4 credited Lean with a fixed-batch result while the text called the batch result a conjecture. The
  cell now reads "none for the fixed batch; stochastic batch clocks and continuous-time book dynamics are not proved".
  Proposition T7.1 is restated to match the Lean definition batchSideFill, with a printed proof.

**Own papers.** The reference list keeps two own working papers (the companion note and the transient-amplification
paper). The two earlier versions of this article are named in one Declarations sentence and are no longer listed. The
blind copies follow (panel_1205._anon_refs_top_main and _anon_refs_top_supp accept the shorter list).

**New post hoc results (not registered; development data or simulation only; no holdout file opened).**
- p1_empirics/p1_rule_residual_autocorr_1206.py: the residuals of the three rule equations of Table 4 are serially
  correlated (Breusch-Godfrey, centred date-block bootstrap p = 0.001 for each class), so least squares is
  inconsistent for r_i and w_i. With AR(2) errors each class has two local fits; at the better foreign fit
  (r, w) = (0.70, 0.094) and the foreign contribution is 0.0012 in place of 0.0014. Main Section 8.2 states this as a
  fourth qualification; the supplement gives both fits for every class.
- p1_empirics/power/p1t_detectable_feedback_more_panels_1206.py: 200 panels per lambda in place of 4 (closes R5-011
  of round 11 and R4-014). The observed statistic is 11.2 [11.1, 11.4] times its expected value at the estimate.
- p1_theory/first_run_cause_1206.py: the two 20-record runs of Table 2 differ because the root search was rewritten
  between them, not because of library versions; the first run's code reproduces its medians from the same seed.
- research_extension/fragility_reveals/finite_sample_check_1206.py: the finite-sample band, same direction
  throughout (99.4% to 99.98%).

**Mathematics.** Lemma S7.2 now carries the divergence bound for records from a common initial state (R2-010; on
paper). Theorem 7.7(iii) puts the Gaussian setting before both of its statements (R2-004). The Yule-Walker fallback
when the matrix is not positive definite is stated in the estimator, the proof and the note of Table 2 (R4-001).

**Main text at 40 pages.** Round 12 added sentences; the list MAIN_TRIM removes statements printed elsewhere (each
entry names the place) and sets the Declarations one size smaller. No result was removed.

**Open, with the reason.**
- R4-010: the day-weighted mean of the 23 March 2020 split (0.0397) matches neither registered number; unexplained,
  and the holdout output was not opened. R4-012: resample counts of the sensitivity rows are not printed.
- R4-020: the AR(2)-error fits are weakly identified (two near-equal minima per class); stated in the text.
- R3-020 (locator and hypotheses of the Ing-Wei citation), R3-028 and R5-024 (identifiers and dates for regulator web
  pages, the Japanese and Indian rules, the TWSE announcements), R5-026 (page of the Joint Staff Report): not
  verified against the sources in this round.
- R2-014, R3-030, R6-012: symbols reused inside proofs and the T-numbering of tables and sections are not renamed.
- R2-015: which parts of Theorem S9.5 are formal for real n >= 2 and which for integer n >= 3 is not reconciled.
- R5-025 (public deposit with a DOI) and R5-028 (positioning table in the main text): not done; the first needs the
  authors' decision, the second does not fit the 40-page main text.
- R6-020: Figure 1's legend spacing and typeface are unchanged.
- R5-022: the reference list keeps its mixed journal-name and issue formatting.

## 6 December 2026: author list (authors_1206.py)

The first author asked for the author list to carry two names, Pratik Niroula and Prashant Niroula. authors_1206.py is
the last pass on the named copies: title block, running headers, PDF author metadata, the CRediT statement (the third
author's line is removed; no acknowledgment is added) and the cover of the Lean statements. The double-blind copies
print no names and are made from the text before this pass. Reference entries of other working papers keep the author
lists those papers carry. README.md, CITATION.cff and the review records are not changed by this pass.


## 6 December 2026: blind panel, round 13 (panel15_1206.py)

Seven AI reviewers. Six read only the 40-page main text of commit 1814da8b; the seventh read the whole 227-page file
for length only. Verdicts: R1, R2, R3, R4 and R6 PASS, R5 FAIL with one major; 1 major and 117 minors in all, several
raised by more than one reviewer. AI reviews are not independent review. The reports are kept out of the public
repository (BLIND_PANEL_REVIEW_ROUND13.md).

**Major, fixed.** R5-001: the introduction said that two cited papers measure algorithmic activity "from public
message data". One uses NYSE system order data and the other Nasdaq's public ITCH feed; the sentence now says so.

**Minors fixed in panel15_1206 (main text only; no theorem changes its content).**
- Definitions and qualifiers: the date of the feedback flow and its link to the inventory economy (R1-001); zero
  memory as the limit eta = 1 (R1-002); positive populations (R1-004, R3-001); the public history and F_t against
  v-bar (R1-005); reused symbols Y_t, H_t, F(D) (R1-006); "minimal identifying functional" defined once (R1-008); the
  exact low-impact root in Theorem 5.1(ii) with its approximation (R1-009); the effective budget (R1-010);
  transmission zeros (R1-012); the autoregressive form in Theorem 5.4(iii) (R1-013); quantifiers of Theorem 5.4(iv)
  (R1-014); the two uses of sigma^2 and the margin symbol of Section 6.3 (R2-011); one error threshold, "at most 1/4"
  (R2-012); what Theorem 6.2 needs kappa for (R2-013); tap records against impulse responses in Theorem 7.5 (R2-001,
  R3-002); the monitoring level, the value V* and the exact order in Theorem 7.7 (R3-004 to R3-006); welfare in
  Proposition 7.6 (R3-003).
- Pointers made to agree: the parametric rate is Proposition S10.2 and the extra logarithm Theorem S10.1(i) (R6-001,
  R6-002); the class-report tests are in Section S18(a) and Table T3 (R4-016); the sources of Theorem 7.1 (R6-009,
  R6-010); the Fisher range of Section 7.5 with its lag depths (R2-009, R3-017).
- Section 8: budget contributions compared in place of shares, and the path-dependent "three quarters" attribution
  removed (R4-002, R4-005); what the tag rate measures (R4-003); conversions that assume independent stocks removed
  from the item and the dependence stated in the third qualification, where the bootstrap intervals of Table 4 are 6
  to 27 times as wide as independent sampling of an autoregressive coefficient would give (R4-004; arithmetic from
  p1m_results.json, checked by verify_taiwan_numbers.py); the cap of the search and "removing all feedback" (R4-006);
  the halt conditional on the rules of Table 4 (R4-007); the serial-correlation caveat in the caption of Table 4 and
  the information ratio not recomputed under AR(2) errors (R4-008); the status of the calibration protocol (R4-009);
  the terms of the registered test, its primary class, fit period, criterion and smallest effect (R4-010, R4-011);
  the level of the power figures (R4-012); which reading of the holdout stands (R4-013); a class-report tally that
  can be rebuilt from the text (R4-015); the range of the information ratio with its sources (R4-001).
- Wording (R5-002, R5-006, R5-007, R6-004 to R6-035 as listed in the pass).

**Moved.** The simulation after Theorem 6.2 illustrates the estimator and tests no rate (R2-006). It is now in
Supplement Section S7; the main text keeps one sentence.

**Main text at 40 pages.** The additions are paid for by cuts of sentences printed elsewhere (R6 Part B: C-01, C-04
to C-07, C-09, C-11, C-14, C-16 to C-19, C-22 to C-26, C-28, C-30 to C-38, C-40 to C-44, in whole or in part). Each
entry of the pass names the place where the statement stays. Removed with them: the row count 242,234 and its bound
0.31, the per-stock persistence detail of the holdout (in Table S9), and the 300-stock year conversions.

**Length (R7).** The file is 227 pages: 40 main, 99 supplement, 88 appendix. R7's plans: A, about 182 pages, moves
Section T5 and Tables T4 and T5 to the replication archive and removes restated statements and second proofs; B,
about 155, also moves extensions no main result uses to a companion file; C, about 127. None is applied: the choice
is the authors'.

**Open, with the reason.**
- R6-021: Figure 1's legend is unchanged (it needs the figure regenerated). R6-022: Table 2 keeps its rows and float.
- R6-036: the abstract is 258 words; the journal's limit was not checked.
- R6-037: no corresponding author is marked. R6-038: the reference list keeps its mixed formatting.
- R3-007: "common reference law" is replaced in Theorem 7.8; Proposition S20.1(iii) keeps the phrase.
- The open items of round 12 stay open.

## 11 December 2026: wording of the GMX v2 study (gmx_wording_1211.py) and a Lean-name filter

Section 8.4 calls the GMX v2 study unregistered and exploratory. The pass makes the claims match that status; it runs
in build_short.py after jedc_revision_v2.apply and changes the main text only.

- Abstract and conclusion: the study no longer "confirms"; both say "is consistent with". The abstract keeps one
  descriptive comparison (out-of-sample AUROC 0.893 against 0.551) in place of the p-value and the new-address share.
- New addresses (Section 8.4, item 2, and Table 6): the 40.6% share of volume above 55x from 407 addresses first seen
  after the change is an upper bound on relabeling, not a measure of it, since a new address may be a new trader.
- Triple difference (item 2): the cohorts are defined by pre-shock leverage, so a contrast of this sign is partly
  expected by construction. The text says so.
- Horse race (item 4): the wallet record is the wallet's own pre-shock leverage, which is close to the outcome it
  predicts. The text says so.
- Table 6, last row: printed an MSE reduction of 39.6% beside the Diebold-Mariano statistic t = 9.99. In
  gmx_v2_full_17market_results.json that statistic belongs to the adoption outcome, whose reduction is 39.43%; 39.62%
  belongs to another outcome (t = 7.80). The row now prints 39.4%, as the text does.
- lean_statements.py: Section 9 prints the Lean keywords native_decide and implemented_by in code font when it says
  the audited files contain none of them. The script took them for cited declarations and reported them missing
  (audit check 67 failed on any rerun). They are now skipped by name (NOT_DECLARATIONS).

## 11 December 2026: author list, three authors (authors_1211.py)

The first author asked for Sujan Khatiwada to be an author again. authors_1211.py replaces authors_1206.py as the last
pass on the named copies in build_short.py: the title block, running heads, CRediT line and PDF author field carry
three names, the approval sentence of 10 December says "All authors" instead of "Both authors", and the acknowledgment
that thanked Sujan Khatiwada for an internal review is no longer added. README.md, CITATION.cff and
docs/submission_package/author_contributions_credit.md name three authors. The double-blind copies are unchanged in
content. Not changed: the dated records in final_scientific_closure/ (they describe the two-author decision of
10 December), apart from the PDF entries of FINAL_BUILD_RECEIPT.json.

## 11 December 2026: number check for the GMX v2 study (verify_gmx_numbers.py) and publication pass, part A (panel16_1211.py)

verify_gmx_numbers.py ties every number of main Section 8.4 and Technical Appendix T20 to the result files of
exploratory_dex_shock/ (claims in gmx_numbers_1211.json; tokenizer and matching rule of verify_taiwan_numbers.py).
On the first run 15 printed numbers disagreed with the result files and 35 had no cited source. panel16_1211.py,
part A2, corrects them (list in its docstring); the trade and wallet counts of Table T-gmx_17mkts are now tied to
DOWNLOAD_MANIFEST.json. After the pass: 94 claims, 536 numbers, 0 uncovered, all ok. The check runs by hand; it is not
in the audit runner or CI. Part A1: the abstract says "Most finite-population statements are machine-checked in
Lean 4". signoff_1204.py records the first author's instruction of 11 December that the sign-off of all three authors
covers the material of 10 and 11 December.

## 11 December 2026: blind panel, round 14 (panel16_1211.py part B, gmx_blocks_1211.py, panel16_1211_edits.json)

The first author asked for a publication build, another review round and work on every major and minor point.
Seven reports, run with an AI tool, gave 178 findings (31 major). They are not independent review; the reports and the
per-finding record are kept out of the repository.

What changed in the paper:

- Section 8.4 on GMX v2 is gone from the main text. One paragraph in Section 8.3 describes the study as an
  unregistered, exploratory description that tests no theorem; the figure, the summary table and the details are in the
  Technical Appendix. The abstract has no empirical sentence about it. The study has no row in Table T3.
- Theorem 7.4(ii) is restated so that it concludes what the Lean statement concludes: two alternatives that meet the
  hypotheses of Theorem 7.3(iv) and the bound on F(.;1) with the margins halved and have the pre-cut root of M_0. The
  supplement proof writes out the margin step. The lower bound is not claimed for populations that are not finitely
  supported. The audit table (thm74_audit_1204.py), the verification note and Table 7 follow the new wording; the
  counts stay 21 rows, 13 same, 4 wider, 4 different.
- The AR(2) recomputation of the information ratio (range 1.47e3 to 3.22e6) had no saved script or output. Its digits
  were removed from the main text and the supplement. ceiling_suite/p1_empirics/p1_ar2_ratio_1211.py now recomputes it
  from the saved development estimates (no market data is read) and reproduces every printed digit: baseline 4.677e5,
  range 1.474e3 to 3.224e6, feedback 0.00030 to 0.00143. It is a reconstruction, not the original code: two conventions
  were settled by matching the printed values, which the Technical Appendix says.
- Figure 1, Panel B: the supplement now prints the computation behind it (2.03e6 repetitions; errors 0.106 and 0.039
  after one and two verified reports), recomputed from make_fig1_jedc.py; the legend label is corrected.
- Citations and references added for the stationary bootstrap (Politis and Romano, 1994) and the KPSS test
  (Kwiatkowski et al., 1992).
- Wording, definitions, cross-references and table notes across the three documents (273 edits in the JSON list, each
  with the finding it answers), including a last proofreading pass of the merged text.

Not done, left to the authors: relabelling Theorems 4.1 and 4.2 as propositions; deleting three citation-only
passages with their 19 references; anything that needs new data or a new computation.

Number checks: taiwan_numbers_1202.json and taiwan_numbers_supp_1202.json were re-anchored to the new sentences (claims
for deleted sentences removed, none re-specified); gmx_numbers_1211.json likewise.

## 11 December 2026: closest recent papers, and a reproduction guide without local paths

- Main Section 2 compares the article with four papers it did not cite: Clayton and Coppola (2026), Chen and Poor (2022),
  Goldstein and Leitner (2018) and Cartea et al. (2025). Records and abstracts were checked at the source; the
  comparisons rest on the abstracts, not on a reading of the proofs. "The AI Monoculture Paradox in Financial Markets"
  (named in the author's plan) was not found under that title and is not cited.
- final_scientific_closure/REPRODUCTION.md now runs from any fresh checkout; it named folders of one computer.

## 11 December 2026: two statements in the Declarations, and registers

- "Doctoral thesis (in preparation)" was wrong: the first author is not enrolled in a doctoral program. The paper now
  says "a research monograph by the first author (working draft)", as the README does.
- The sentence that all authors approved the final manuscript is replaced by "Each author's approval of the final
  version is to be recorded before submission". S. Khatiwada's review of the 226-page version says that the third
  author's approval and their Lean and data checks are still to be done. signoff_1204.APPROVAL_RECORDED guards the sentence
  (audit check 83).
- validation/paper1/build_registers.py builds a claim register, a test registry and a checksum file from the sources.

## 12 December 2026: review of the 226-page version and checks of the revision plan (panel17_1212.py)

Edits in panel17_1212_edits.json; `src` says where each comes from.

- Review by S. Khatiwada (third author): 243 entries read against the current text; wording, labels, notation and
  definitions corrected; personal sign-off and the third author's own checks stay open.
- Taiwan (p1_dev_robustness_1212.py, development data 2013-2016 only, post hoc): the ratio of tag to price information,
  4.7e5, holds when each record has its own closest alternative. Against one alternative without feedback it is 216
  [161, 300]; with class-specific impacts 9.5e4; with AR(2) rule errors 2.2e3 [1.1e3, 7.3e5]. Panels in which flows move
  prices and do not respond to them return about 40% of the foreign response. The main text says so.
- GMX v2 (gmx_robustness_1212.py, post hoc): take-up above 55x holds by wave and with markets held out; inference by
  market weakens the volume and basis coefficients; nothing is concluded from thresholds feasible before the change.
  run_full_gmx_study.py runs again under pandas 3 and reproduces all 2,074 saved values.
- Theory (proof_falsification_1212.py): 50 checks, no counterexample to a theorem. Corrected: the range after Proposition
  T1.7 (99.2% to 99.97%), and the tap-error slope (-0.49 in a larger rerun, against -0.42 from three lengths).
- New Section T21 of the Technical Appendix: what the law of the pricing error says about a uniform cut when the dealer
  primitives are unknown. Two short additions on signed feedback and common shocks. Proved on paper only.
- Literature (literature_1212/): 188 references checked; Polyanskiy and Wu (2021), Beraja (2023) and McKay and Wolf (2023)
  are now credited, and a sentence that called the dual form specific to this market is corrected.
- The AI declaration says that the material of this date is still being checked by the authors.

Not included: a regret calculation close to a textbook one; noisy labels and policy-dependent populations (see
research_extension/paper1_uplift_1212/EXTENSIONS.md).

## 12 December 2026, second pass: structure of the main text, longer Taiwan runs, GMX schedule (round15_1212.py)

Applied after decision_revision.py to the named and the anonymous sources. The text that left the main text is in
Online Supplement Section "The market evidence in full"; the number checks read it there.

- Main text: the market evidence is one section of about two pages (Table 5 stays); Section 9 on the Lean files is a page
  shorter; Theorems 6.1, 7.3 and 7.4 have a paragraph on the idea of the proof; a paragraph says which flow the positive
  feedback describes and that no dataset here contains the object of the theory.
- The fee result is Proposition 7.9, called by its name (the Bayes value of an experiment), with symbols of its own. In
  the example a short price record is worth nothing: the break-even fee is 0.0040 up to 1e5 price responses, 0.0016 at
  1e6, 0.0002 at 2.03e6 and zero from 2.34e6 on (validation/paper1/decision_revision/fee_curve.py).
- Statements corrected: the primitives of the second example after Theorem 7.3; the near-instability sentence holds for
  budget-matched pairs; the range on which the budget of Proposition T21.1 increases; the direction of a remark on weaker
  tests; "near-parametric" for the pilot.
- Taiwan (p1_dev_robustness_r15_1212.py, development data 2013-2016, post hoc, 999 resamples). Unfavorable: the data
  reject the AR(2) form of the rule errors in every class (p = 0.001), so those results are a sensitivity check; the
  ratio 2.2e3 now has the interval [1.1e3, 2.7e6]; with unrestricted three-lag rules the ratio with separate
  alternatives has no exact counterpart, and against no feedback it is 506 [335, 746] and 388 [280, 533]; simulated
  panels without feedback return about 390 against no feedback and about 1e6 with separate alternatives. Under AR(2)
  errors the tagged panel carries about 45 nats [0.23, 56], not 0.22.
- GMX (gmx_round15_1212.py, data/gmx_parameter_events.json, post hoc): the schedule agrees with two contract transactions
  (29 May 14:10:40 and 7 June 13:12:14 UTC). The 50x limit was the interface's; the contract allowed about 100x. The
  second transaction also changed price-impact parameters in six markets, so the basis coefficients do not isolate the
  leverage change. Five of the 407 new addresses above 55x supply 70.3% of their volume. Standard errors by market are
  printed beside those by day.
- Lean: Paper1Decision.lean is compiled in CI with an axiom check; its five lemmas are in the Lean tables; the count of
  cited declarations is 546; receipts of 12 December added.
- Checks: Section 7.9, the matched comparison and the fee curve are checked in CI (check_print.py, fee_curve.py).
- The list of unchecked material in the AI declaration names what was added or changed on and after this date.

Left to the authors: approvals and the record of each validation check; reading the material of this date; AI tool
versions; the archive deposit; whether Sections 7.6 to 7.8 leave the main text; one numbering across the documents.

## 12 December 2026, third pass: the authors' revision plan, tasks A1 to L4 (plan16_1212.py)

Task by task in validation/paper1/revision_plan_1212/CHANGE_REGISTER.csv. Applied after round15_1212.py to both editions.

- Corrected, Proposition T21.1(iii): the printed range of dealer primitives contained pairs for which the observed root is not
  the largest one (1,707 of 2,319 random candidates). The statement now requires a nonnegative slope there; the proof shows
  that this holds exactly for the largest root and survives larger pairs, so the upper bound stands.
- Corrected, value of a report (now Proposition 7.6): the buyer keeps the price record. The earlier fee curve compared
  mutually exclusive records; it stays as a separate column. The fee does not fall to zero at a finite length.
- New: two reports on one history are worth at least 0.0034 at noise 0.01, and nothing without the prices. Tags do not settle
  a memory cutoff at a cost free of the spacing (Proposition S5.4).
- Unfavorable, new: with a lag depth computed from declared bounds the returns estimator finds a root in 38% and 10% of the
  32-million runs (77% with the true radius); the screened decision with estimated persistence loses to the better fixed
  action at every ceiling tried (it wins on average over the three ceilings at the default costs, in 13 of 108 settings).
- Moved: main Sections 7.7 and 7.8 to supplement Section S22, proofs unchanged; a short Section 7.7 summarizes them.
- Literature: five works compared at the level of their theorems. Two sentences claimed too much for Batenkov et al. (2021),
  and one was unfair to Beraja (2023); corrected. The Annals version of Polyanskiy and Wu is cited beside the working paper.
- Lean: PublicationRevision81.lean, 36 theorems; closure audit 2,057 theorems over Revisions 35-81.
- Checks: check_print.py reads the printed tables of both editions; test_corruption.py damages copies in 31 ways and every
  one is caught. Plan tests T6.1, T7.1, T8.1, T12.2 and T13.1 were adapted to the moved text; what they require is unchanged
  except that the calendar-year extrapolations are no longer printed in the table.

Open, for the authors: approvals and records of their own checks, the archive deposit, the journal's guide, AI tool versions.
- Also corrected: the Lean companion document is said to print every declaration of the full claims register, but its list was
  taken before the last passes ran, so the rows added on 12 December were missing. It now reads the delivered register.
- Build: jedc_revision_v2.py no longer reads audit files from /tmp. A build could differ between machines because of it;
  the first CI run of this pass failed for that reason.

## 12 December 2026, fourth pass: the final revision plan, items 01 to 28 (plan16_1212.py edited in place)

Rows F01 to F28 of validation/paper1/revision_plan_1212/CHANGE_REGISTER.csv.

- Corrected: the proof of Proposition 7.6(v). It used the smaller signed density, which is not the regret when a gap is negative. The
  common-action argument replaces it; the statement is unchanged.
- Narrowed: Proposition S5.4(ii) no longer says that a near tie may stay open at any record length. At a tie a rule is needed.
- Corrected: deferral.decide() acted on an estimate exactly at the edge of the band, against the text. No saved decision changes, and
  deferral.json is byte for byte the same.
- Disclosed: the sensitivity grid moved the ceiling with the true persistence. The same draws at fixed ceilings change 180 of 324 cells
  and none of the counts.
- Unfavorable, new: a rule that reads only the announced ceiling costs 0.029 and 0.030 less than the screened rule in the two samples. It
  was chosen after the results were seen.
- Corrected: the AI declaration said that the audit of Theorem 7.4 matched every hypothesis and conclusion; four of 21 rows differ.
- Corrected: make_archive_1129.py walked the folders and would have packed the private review reports. It now packs tracked files only.
- Approvals: author_signoff.py lets each author approve the exact text. None is recorded. The first author asked for an automatic sign-off
  for all authors; it was not entered, because nobody else can state that an author has read and approved the paper.
- Checked: the seven PDFs rebuilt in a second checkout have the same text in both extraction modes (compare_builds_1212.json), and all seven
  also rebuild from the unpacked archive alone. Two inputs that the first archive lacked were found that way and added.

## Fifth pass of 12 December 2026: two steps of Main Theorem 7.4 moved from paper to Lean

- `PublicationRevision82.lean` (27 theorems): the law of the pricing-error record and of the price record is derived from the three equilibrium
  equations on the whole time line. Every solution with bounded second moments is the causal filter of the shocks; such a solution exists.
- `PublicationRevision83.lean` (24): the two-stage estimator of Section S17 (pilot root, window, grid, linear interpolation, largest root) and
  its rate for both records, with the full cut included.
- `PublicationRevision84.lean` (10): the three parts of Theorem 7.4 on records of the equilibrium process.
- `PublicationRevision85.lean` (8): the same step for the fixed-impact recursion; Theorems 6.2 and 7.3(iv) on records of the process.
- Closure audit: 2,168 theorems over Revisions 35-85, no nonstandard axiom. Theorem 7.4 audit: 46 declarations; of 21 rows 14 agree,
  in 6 Lean is wider, in 1 (finitely many groups) narrower. Before: 13, 4, 3 and 1 with another estimator.
- The printed proof of part (iii) now states its tuning as Lean checks it: one event for both stages and the noise level
  C (log T)^theta T^(-1/2). The rate is unchanged. This text is on the list of material the authors still have to check.
- Still on paper only: populations that are not finitely supported, and the other steps in the claims registers.
- Text pass: `lean17_1212.py`, after `plan16_1212.py`.

## Author-reported confirmation, 12 December 2026

- The first author reported in writing that all three authors have read, reviewed and approved the main text, the supplement and the appendix,
  confirm their contributions and approve submission to JEDC. Recorded in `docs/submission_package/JEDC/author_confirmation_reported.json` with the
  words of the report and the text it applies to (commit 38bec6ad).
- The contribution statement now ends with "All authors have read and approved the final version." The AI declaration no longer lists
  material as still being checked; it says that all authors have since read and reviewed it.
- Nothing else in the papers changed. There are no individual approval records, signatures or approval dates, and none were made up.

## Revisions 86 to 96, 12 and 13 December 2026: every numbered result against Lean

- 180 new Lean modules with 3,714 theorems, all on propext, Classical.choice and Quot.sound. `validation/paper1/lean_full` compares each printed
  clause of the 83 numbered results with them: 72 results proved in full (11 of 12, 35 of 43, 26 of 28).
- Of the other 11, ten need a small change of the text, five of them because a clause is false as printed (S2.3(ii), S7.1, S8.1(i), S8.4(ii),
  T21.1(iii)); one (T8.2) rests on a cited theorem that is not formalized. Conjecture T7.2 stays a conjecture.
- The papers' text is unchanged. The authors' confirmation covers the present text, so the corrections wait for their decision.
- `targets_and_roots.py`: one certificate test used a slope bound of 0.5 where the smallest slope is 0.394; now 0.39, with a guard. The stored
  radius changes from 0.0020 to 0.0026; the root does not, and no printed number uses it.
- Compared with the print with AI tools; not independent human review.

## Ten statements corrected, 13 December 2026 (`true1213.py`)

- False as printed, now corrected: S2.3(ii), the aside in S7.1, S8.1(i) at lambda = 0, S8.4(ii), the fold sentence of T21.1(iii).
- A condition or a word added: 5.1(iii) and S3.1(iii), S2.1(ii), S4.4, S20.1, T21.1(iii). Proofs of S2.1(ii) and S8.4(ii) extended.
- The authors' confirmation of 12 December covers the earlier text. It does not cover this one, and the declarations say so again.
- Open when this was committed: the Lean proof of the last clause of T21.1(iii) with a carry share of zero; the plan tests had not finished.
