# JEDC Editorial Manager & Elsevier Author Compliance Checklist

**Target Journal:** *Journal of Economic Dynamics and Control* (*JEDC*, Elsevier, ISSN 0165-1889)  
**Compliance References Verified:** Official Elsevier / ScienceDirect JEDC Guide for Authors & Elsevier Publishing Ethics / Generative AI Policy.

---

## Compliance Matrix

| Requirement | Official JEDC / Elsevier Rule | Current Manuscript Status | Status / Action Needed |
|:--|:--|:--|:--|
| **Manuscript Format** | Standard LaTeX/PDF upload (`elsarticle` or clear single-column PDF acceptable at first submission; figures & tables legible). | `Paper1_JEDC_main.pdf` (`33` physical pages / `32` numbered pages, US Letter, `article` class, vector PDF figures, full bibliography). | `VERIFIED_PASS` (LaTeX source + clean compiled PDF ready) |
| **Abstract Word Limit** | Strictly **maximum 250 words**, standalone, no undefined acronyms. | Main manuscript abstract is **221 words** (reduced from 259 words in baseline; strictly under 250-word limit). Exact figure logged in `FINAL_BUILD_RECEIPT.json`. | `VERIFIED_PASS` |
| **Highlights (Mandatory)** | **3 to 5 bullet points**, each **<= 85 characters including spaces**, uploaded in Editorial Manager / separate Highlights file. | **4 bullets approved by the author** (`<= 85` chars each, reproduced below) ready for Editorial Manager upload. | `VERIFIED_PASS` |
| **Submission Fee** | Non-refundable submission fee (**US$125** or **€95**), charged at submission (waivers/transfers governed by Elsevier portal policy). | Not paid by AI; requires corresponding author payment/confirmation in Editorial Manager upon manual upload. | `REQUIRES_AUTHOR_APPROVAL` |
| **Online Supplement & Technical Appendix** | Upload as **Online Supplement / E-component** files separate from Main Manuscript (`Paper1_JEDC_online_supplement.pdf` & `Paper1_Technical_Appendix.pdf`). | Cross-referenced cleanly via `xr-hyper` (`S-` and `T-` prefixes); all main-text proofs accessible in Online Supplement. | `VERIFIED_PASS` |
| **Peer-Review Anonymization Policy** | **JEDC uses single-anonymized peer review** (reviewers normally see author names unless author submits blinded copy; Editorial Manager still requests separate Title Page vs. Manuscript options for some tracks). Worktree ALSO builds clean double-blind `Paper1_JEDC_main_anon.pdf`, `Paper1_JEDC_online_supplement_anon.pdf`, `Paper1_Technical_Appendix_anon.pdf`, and `Paper1_JEDC_anonymous_submission.pdf`. | Both named and stripped anonymous PDFs verified by `blind_1204.py`, `anonymize_1129.py`, and `test_jedc_audit_runner.py` (0 leaks of names/commits/institutions/URLs). | `VERIFIED_PASS` |
| **Generative AI & AI-Assisted Technologies Disclosure** | Mandatory Elsevier declaration statement prior to References, naming tools used, confirming human review/editing, full human responsibility, and zero AI authorship. | Present in `\section*{Declarations}` (`L659-661`), explicitly naming **Claude, ChatGPT, and Gemini**, confirming author review & approval of Dec 2026 `revision-v2` closure edits, and distinguishing Lean checks from independent peer review. | `VERIFIED_PASS` |
| **Data & Code Availability** | Mandatory statement describing data sources, public archive/repository access, or conditions on request. | `\textbf{Data and code availability.}` cites TWSE (`T86`, `MI_INDEX`, `FMTQIK`, `TWT49U`), Binance public futures, CFTC COT, and replication archive availability. | `VERIFIED_PASS` |
| **Declaration of Competing Interests** | Mandatory statement even if none exist. | `\textbf{Funding and competing interests.}` states no external funding and no competing interests (`author_contributions_credit.md` aligned). | `VERIFIED_PASS` (Authors to submit signed COI form on Editorial Manager) |
| **CRediT Author Contributions** | Required for Elsevier submissions, matching every listed author's specific CRediT roles. | Synchronized to **2 authors** (MSU Mankato & Tribhuvan Univ.) in `Paper1_JEDC_main.tex`, `CITATION.cff`, `README.md`, and `docs/submission_package/author_contributions_credit.md` per author decision. | `VERIFIED_PASS` |
| **Independent External Peer Review** | Internal AI/formal audits are not external human verification. | Reviewer package compiled in `INDEPENDENT_REVIEWER_PACKAGE.md`. | `BLOCKED_EXTERNAL` |

---

## Approved JEDC Highlights (`<= 85` characters including spaces)

Proposed bullets for human review & Editorial Manager entry:

1. `Aggregate trading flow kernels determine all public market equilibrium outcomes.` (`81` chars)
2. `Separating colliding trader types needs (Delta eta)^-(4K-2) price records.` (`73` chars)
3. `Uniform feedback cuts bypass mixing barriers but require stable persistence bounds.` (`83` chars)
4. `Price-only estimation converges at harmonic-measure rate T^(-h(D_theta)/2).` (`75` chars)
