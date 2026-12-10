# Phase 8 Author Decision Record (`G13 VERIFIED_PASS` / `G19 PARTIAL` / `G14 BLOCKED_EXTERNAL`)

**Worktree:** `/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree` (`branch: paper1-jedc-revision-v2`, base `dd6ce54a`)  
**Policy Rule:** Every internal authorship, affiliation, CRediT, Highlights, and `revision-v2` manuscript approval decision below was explicitly recorded from the human author's instructions (`A1`–`A4`, `2026-12-10`). Git push, merge, journal upload, and fee payment remain unexecuted, and independent external peer review remains `BLOCKED_EXTERNAL`.

---

## 1. Synchronized Authorship & Affiliation Resolution (`G13: VERIFIED_PASS`)

All active Paper 1 submission files are now synchronized to the human-confirmed **2-author roster** and **institutional affiliations**:

| File / Artifact | Synchronized Roster & Affiliations | Status |
|:--|:--|:--|
| [`Paper1_JEDC_main.tex`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.tex) (`L82-83, L651`) & [`authors_1206.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/authors_1206.py) | **2 authors:** Pratik Niroula (`pratik.niroula@mnsu.edu`, Dept. of Computer Information Science, Minnesota State University, Mankato, MN 56001, USA) & Prashant Niroula (`prashantniroula20@gmail.com`, Faculty of Management, Tribhuvan University, Kirtipur, Nepal). Companion working papers keep their own co-author citations (`2026a/b`). | `VERIFIED_PASS` |
| [`CITATION.cff`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/CITATION.cff) | **2 authors:** Pratik Niroula (Minnesota State University, Mankato), Prashant Niroula (Tribhuvan University); title & date updated to Paper 1 JEDC closure (`2026-12-09`). | `VERIFIED_PASS` |
| [`README.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/README.md) | Paper 1 JEDC listing updated to **Pratik Niroula and Prashant Niroula (December 2026)** and current `33 / 100 / 133 / 221 / 88 / 154` page counts. | `VERIFIED_PASS` |
| [`docs/submission_package/author_contributions_credit.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/docs/submission_package/author_contributions_credit.md) | Stale Cambridge, MA / 445-theorem / *JF* text replaced with JEDC Paper 1 title, **2 authors**, **MSU Mankato / Tribhuvan Univ.** affiliations, and synchronized CRediT matrix. | `VERIFIED_PASS` |
| PDF `/Author` Metadata | Named main, appendix, and SSRN PDFs carry `'Pratik Niroula, Prashant Niroula'`; anonymous PDFs strip `/Author` (`''`, `T14.1 PASS`). | `VERIFIED_PASS` |

---

## 2. Explicit Author Sign-Off & Remaining External Gates (`G19: PARTIAL`)

1. **`revision-v2` Manuscript & Supplement Sign-off (Confirmed by Author `A3`):**
   - [`signoff_1204.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/signoff_1204.py) remains `AUTHORS_CHECKED_1204 = True`.
   - `Paper1_JEDC_main.tex` `\section*{Declarations}` (`L651`) now states: *"All authors approved the final manuscript. Both authors reviewed and approved the December 2026 JEDC revision-v2 closure manuscript and supplementary materials."*
2. **Mandatory JEDC Highlights (`A3`):** The 4 JEDC Highlights bullets (`<= 85` chars each) in [`JEDC_COMPLIANCE_CHECKLIST.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/final_scientific_closure/JEDC_COMPLIANCE_CHECKLIST.md) are approved for Editorial Manager upload.
3. **Remaining External / Portal Actions (`A4`):**
   - **Git Push / Branch Merge:** Kept local in worktree `Paper1_JEDC_Paper1_JEDC_Worktree` (`Master_Release` untouched at `dd6ce54a`). No push/merge executed.
   - **Editorial Manager Upload & US\$125 / EUR 95 Fee:** Remains manual upon portal submission by the corresponding author (`Pratik Niroula`).
4. **Independent External Human Review (`G14: BLOCKED_EXTERNAL`):**
   - Author internal review (`A3`) is distinct from independent unaffiliated peer review; [`INDEPENDENT_REVIEWER_PACKAGE.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/final_scientific_closure/INDEPENDENT_REVIEWER_PACKAGE.md) and [`EXTERNAL_REVIEW_STATUS.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/replication/EXTERNAL_REVIEW_STATUS.md) remain `BLOCKED_EXTERNAL`.
