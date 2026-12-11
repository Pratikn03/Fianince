# Point-by-Point Response to Internal Manuscript Review (Sujan Khatiwada)

**Manuscript:** *Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision*  
**Authors:** Pratik Niroula and Prashant Niroula  
**Reviewer:** Sujan Khatiwada (December 2026 Internal Manuscript Review, PDF pp. 1–33 + matching December SSRN supplement)  
**Implementation Module:** [`ceiling_suite/papers/paper1_jedc_short/sujan_review_and_gmx_v2.py`](../ceiling_suite/papers/paper1_jedc_short/sujan_review_and_gmx_v2.py) and [`authors_1206.py`](../ceiling_suite/papers/paper1_jedc_short/authors_1206.py)

> **Epistemic Status Note:** Consistent with publication-ethics discipline, Sujan Khatiwada's December 2026 review is acknowledged in `\section*{Declarations}` (named copies only; stripped in double-blind submissions) as a thorough **internal colleague manuscript review**, distinct from unaffiliated external peer review (which remains `BLOCKED_EXTERNAL` until journal refereeing).

---

## Summary of Priority Findings & Resolution

1. **Priority #1 — Item 18 (Theorem 7.5 pilot variance):**
   - **Audit Finding:** Direct verification of the December 2026 LaTeX source (`Paper1_JEDC_online_supplement.tex:920`) confirmed zero occurrences of the pooled-count scale $\sigma(N_0 + N_1)^{-1/2}$ anywhere in the manuscript or supplement. Part~(ii) already used exact variance $\kappa^2 L \sigma^2 (N_0^{-1} + N_1^{-1})$, and Part~(iii) used $O_P(\sigma(N_0^{-1/2} + N_1^{-1/2}))$, which is mathematically valid up to $\sqrt{2}$ but flattens visually in `pdftotext` extraction.
   - **Action Taken:** Replaced $O_P(\sigma(N_0^{-1/2} + N_1^{-1/2}))$ with the exact, unambiguous standard deviation $O_P(\sigma\sqrt{1/N_0 + 1/N_1})$, explicitly noted balanced-sample scaling ($N_0 = N_1 = N$), and separated the independent Gaussian reset derivation cleanly from the passive-record union bound ($1 - 4\beta$).
2. **Priority #2 — Item 17 (Table 3 raw-returns reporting):**
   - **Action Taken:** Restructured Table 3 (`tab:returnsvserrors`) into five explicit rows separating *Theoretical rate*, *Root success rate* (`27%` at `500k`, `60%` at `8M`, `77%` at `32M`), *Conditional median error (runs with a root)*, *All-run median error (fallback 0.4, error 0.088)*, and *Record for median error 0.01* (keeping the `23%` failure rate beside the `32M` extrapolation), explicitly labeling Stage~1 truncation (`Thm. 7.3(iv)` and `Thm. 7.4(i)`).
3. **Priority #3 — Items 22–25 (Taiwan calibration & holdout interpretation) + New Section 8.4 (GMX v2 Natural Experiment):**
   - **Action Taken:** Added filter/stationarity qualifications right beside Table 5, explicitly noted *"separately fitted single-memory alternatives under a local divergence search"* next to the $4.7\times 10^5$ ratio, separated calibration vs. registered holdout labels, and led the holdout summary with *"In summary, the primary forecast test met its registered criterion, and the reverse-causality diagnostic leaves the causal source unresolved"* while preserving every verified numeric snippet (`verify_taiwan_numbers.py`: `252 claims, 1,308 numbers, 0 uncovered`) and `T12.2` strings.
   - **Empirical Upgrade (Section 8.4 + Figure 2 + Table 6 + Technical Appendix Section T20):** Added an unregistered exploratory high-frequency wallet-tagged on-chain natural experiment across the complete universe of all 17 pre-existing GMX~v2 Arbitrum perpetual markets (`130,072` executed trades, `12,369` wallets) around the staggered May–June 2024 `50x -> 100x` leverage-cap rollout (`Wave 1` May 29, `Wave 2` June 7, and 3 never-treated `50x` controls: `AAVE`, `NEAR`, `OP`).

---

## Complete 33-Item Resolution Matrix

| Item | Manuscript Section | Sujan's Requested Revision | Exact Resolution Implemented | Status |
| :---: | :--- | :--- | :--- | :---: |
| **1** | Abstract | Add *"in our calibration"* to returns/errors ratio; qualify verified tags (weights vs. memory rates at scale $\Delta\eta$). | Applied in `item1_abstract` (also added 1 concise GMX~v2 sentence; total abstract = `236` words, strictly `< 250`). | `DONE` |
| **2** | Intro & Figure 1 | Put *"Gaussian reset benchmark"* beside `2.03M vs. 2` and keep `5%` criterion visible. | Applied in both intro prose (`item2_intro_fig1`) and Figure 1 caption (`item2_fig1_cap`), distinguishing repetitions from calendar days. | `DONE` |
| **3** | Four contributions | Lead with the central supervisory question; give identifying input & target; end roadmap distinguishing predictive gain vs. unresolved causation. | Applied in `item3_contribs_lead` and `item3_roadmap`. | `DONE` |
| **4** | Table 1 | Label each entry *"sample requirement"* vs. *"error rate"*; specify pricing errors vs. returns and principal-branch condition in equilibrium row. | Applied in `item4_tab1_cap` and `item4_tab1_rows`. | `DONE` |
| **5** | Sec. 2–3 (Lit & setup) | End literature review separating borrowed math from new supervision contribution; introduce $(\eta_i, r_i, q_i, w_i)$ together. | Applied in `item5_lit_end` and `item5_joint_params`. | `DONE` |
| **6** | Sec. 3 (Kernel) | Add worked example: weights `0.02` and `0.03` at `r = 0.6` merge to `0.05` at `0.6`, while halting one removes only its own weight. | Added verbatim-equivalent worked example right after eq.~\eqref{eq:kernel} (`item6_worked_example`). | `DONE` |
| **7** | Sec. 4 (Thms. 4.1–4.2) | Two-sentence takeaway naming converse observation contract and noting one merged measure $M$ represents multiple group allocations. | Applied in `item7_takeaway`. | `DONE` |
| **8** | Sec. 5 (Equilibrium) | Short notation/observability guide distinguishing $\kappa$ vs. $\kappa^* = \kappa/D$, fixed dealer primitives, and supervisor observables. | Applied at opening of Section 5 (`item8_eq_guide`). | `DONE` |
| **9** | Sec. 5 (Roots & zeros) | Define low-impact root $\kappa_-(D)$ and principal equilibrium $D_{\max}$ in adjacent sentences; keep distinct positive memories & noncancellation with Thm. 5.3(ii). | Applied in `item9_root_selections` (distinctness/noncancellation retained directly in Thm. 5.3(ii)). | `DONE` |
| **10** | Sec. 5–6 (Hard pairs) | Mark estimated object (`M` via $\tilde M$); add bridge from moment matching ($0,\dots,2K-2$) to $(\Delta\eta)^{2K-1}$ separation and $(\Delta\eta)^{4K-2}$ KL. | Applied in `item10_bridge`. | `DONE` |
| **11** | Sec. 6 (Reset vs. passive) | State sample-count units (`passive periods T` vs. `Gaussian resets N`) beside rates; keep fixed-accuracy/confidence qualification for `64x`. | Applied in `item11_units_64x`. | `DONE` |
| **12** | Sec. 6→7 transition | Name both margins explicitly: stability margin $\mathfrak{m}=1-S$ and ceiling margin $|S_{\mathrm{post}} - \bar s|$. | Applied in `item12_two_margins`. | `DONE` |
| **13** | Sec. 7.2 (Thm. 7.1) | Add explicit three-case operational ceiling decision rule (certify compliance / certify breach / unresolved). | Applied directly after Theorem 7.1 (`item13_three_case`). | `DONE` |
| **14** | Sec. 7.3–7.4 & Supp proof | Label targeted halt as worst-case lower bound; state admissible domain $D > D_{\min}$ of $\sqrt{\Lambda(D)}$ and handle full cut $\theta=0$ ($D=1$) without dividing by $1 - D$. | Applied in Main (`item14_worst_case`) and Supplement Proof of Main Thm. 7.3(i)–(ii) (`item14_supp_eqcut_domain_D1`). | `DONE` |
| **15** | Sec. 7.4 (Thm. 7.3(iii)–(iv)) | Place branch/memory conditions beside result; clarify $M_A$ alone needs derivative margin in (iii) (comparison) vs. estimation in (iv). | Applied in `item15_branch_margins`. | `DONE` |
| **16** | Sec. 7.4 (Thm. 7.4) | Label each exponent by role; put Gaussian innovation assumptions beside (i); carry `"local"` qualification into Conclusion. | Applied in `item16_thm74_i/ii/iii` and `item16_conc_local`. | `DONE` |
| **17** | Sec. 7.5 (Table 3) | Separate root success, conditional median, all-run median, and fallback; keep `23%` failure rate next to extrapolation; identify theorem part. | Restructured Table 3 (`item17_table3`). | `DONE` |
| **18** | Sec. 7.6 & Supp Thm. 7.5 | Use exact $\sigma\sqrt{1/N_0 + 1/N_1}$ scale; note balanced order; keep passive union bound separate from Gaussian reset calculation. | Verified zero `(N_0+N_1)^{-1/2}` bugs existed; upgraded Supplement Proof of Thm. 7.5(iii) (`item18_supp_pilot_variance`). | `DONE` |
| **19** | Sec. 7.7 (Prop. 7.6) | State welfare-vs-ceiling decision objective upfront; give owner-link assumption & routing cost $c_{\mathrm{R}} z^2/2$ their own line. | Applied in `item19_relabel_setting`. | `DONE` |
| **20** | Sec. 7.7–7.8 (Crowding & charges) | Separate fixed-test vs. optimizing-supervisor takeaways; name held-fixed inputs beside smooth charge & kinked cap claims. | Applied in `item20_crowding_sep` and `item20_instruments_fixed`. | `DONE` |
| **21** | Sec. 8.1 (Table 4) | Label Table 4 as a `"Model exercise"` in its heading, separate from estimated Taiwan magnitudes. | Applied in `item21_tab4_model_exercise`. | `DONE` |
| **22** | Sec. 8.2 (Table 5) | Place filter/stationarity qualifications beside Table 5; distinguish fitted flow persistence from theoretical feedback memory. | Applied digit-safely in `item22_24_taiwan_filter`. | `DONE` |
| **23** | Sec. 8.2 (Info ratio) | Describe `4.7e5` explicitly as comparing against separately fitted single-memory alternatives under a local divergence search. | Applied digit-safely in `item23_24_taiwan_ratio`. | `DONE` |
| **24** | Sec. 8.2 (Sensitivity) | Separate calibration vs. holdout labels; cross-reference exploratory AR(2) serial-error spectral ratios alongside baseline ratio. | Applied digit-safely in `item22_24_taiwan_filter` & `item23_24_taiwan_ratio`. | `DONE` |
| **25** | Sec. 8.2 (Holdout) | Lead with *"the primary forecast test met its registered criterion, and the diagnostic leaves the causal source unresolved"* while preserving historical pre-open quote. | Applied in `item25_taiwan_lead` (verified `verify_taiwan_numbers.py` & `T12.2` intact). | `DONE` |
| **26** | Sec. 8.3 (Class reports) | Group CFTC, Binance, and semi-synthetic outcomes by design, overlap, and evidentiary role. | Applied in `item26_class_reports_grouped`. | `DONE` |
| **27** | Sec. 8.3 & Sec. 9 | Put closed Korea screen & sealed tests in clearly labeled evidence-status paragraph; add Rev. 80 theorem-to-declaration path & build receipt. | Applied in `item27_and_sec84_gmx` and `item27_rev80_path`. | `DONE` |
| **28** | Sec. 9–10 (Table 7 & scope) | Carry concise formalization-scope boundaries into Section 10 Conclusion pointing to claims-register entries. | Applied in `item28_conc_scope_and_gmx`. | `DONE` |
| **29** | Declarations | Bundle release manifest, build receipt, and theorem crosswalk together; acknowledge Sujan Khatiwada's internal review. | Applied in `item29_declarations` and `authors_1206.py` (named copies only; anonymized cleanly in blind PDF). | `DONE` |
| **30–33** | References (pp. 29–33) | Verify citations match prose claims, prior rate credits, companion version pointers, and pinned bibliography. | Verified `0` LaTeX warnings/undefined refs, `142/142` main references cited, DOIs verified in `FINAL_NOVELTY_AND_ECONOMIC_AUDIT.md`. | `DONE` |
