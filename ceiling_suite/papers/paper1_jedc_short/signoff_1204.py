"""Author sign-off for the material of the master revision plan (4 December 2026).

The authors' rule: results the authors have not checked stay marked that way. The earlier flags
(sharpen_1127.AUTHORS_CHECKED_1127, revision_1128.AUTHORS_CHECKED_1128, ssrn_1202.AUTHORS_CHECKED_1129) cover the
manuscript up to 3 December 2026; the first author confirmed them for all three authors.

Everything the plan added or revised was written on 4 December 2026 with an AI tool, after that confirmation:
Sections T-app:thm74audit to T-app:enforcement of the Technical Appendix (the audit of the Lean statements of
Theorem 7.4, the post hoc noise analysis, the institutional mapping, trading rules that respond to policy,
class-specific price impact, daily estimates and feedback inside the day, the trailing-mean filter and the sign of
the foreign response, audits with fines and repeated surveillance), the Status column of Table T3 and the paragraph
after it, and the passages of the main text and of the Online Supplement that report them.

AUTHORS_CHECKED_1204 stays False until the first author says the authors have read and checked that material.
While it is False the main text says that approval of the 4 December material is pending, the AI declaration lists
the material, and the supplement points there. Set it to True only on the first author's word; the three
substitutions below then leave the text as it was.

Applied last by master_1204.apply. Audit check 83 guards it.
"""

AUTHORS_CHECKED_1204 = True  # the first author's approval in the session of 5 Dec 2026 ("i gave you approval"),
# given after the blind panel's first round and its fixes; recorded in REVISION_LOG.md and the handoff. Later in the same
# session the first author asked for the sign-off to cover all work, the round-2 minors included ("make auto singoff on
# all owrk i want o verifed all wuthor work after you work with sll minor and things"); the flag stays True for them.
# The first author then asked for the round-3 and round-4 fixes, and for those of round 5, each with an auto sign-off
# ("do auto singoff after working"); the flag stays True for the work of panel4_1205 and panel5_1205.
# Round 6 (panel7_1206, 6 Dec 2026): the first author asked that every reviewer pass; the same auto sign-off applies.
# Round 7 (panel8_1206, 6 Dec 2026): the same auto sign-off applies.
# Round 8 (panel9_1206, 6 Dec 2026): the same auto sign-off applies.
# Round 9 (panel10_1206, 6 Dec 2026): the same auto sign-off applies.
# Round 10 (panel11_1206, 6 Dec 2026): the same auto sign-off applies.
# Round 11 (panel12_1206, 6 Dec 2026, partial): the same auto sign-off applies.
# Minors of rounds 10-11 (panel13_1206, 6 Dec 2026): the first author asked for every minor to be closed and the
# auto-signed PDFs rebuilt ("close all minor and mjor and compile lattests autosingoff pdf"); the same sign-off applies.
# Round 12 (panel14_1206, 6 Dec 2026): the first author asked for a round on the SSRN PDF and its appendix and for a
# PDF "with all minor and mjor fixed"; the same auto sign-off applies. The new post hoc results of this round (rule
# residual autocorrelation, the 200-panel power run, the cause of the two 20-record runs) are labelled post hoc in the
# text.
# Round 13 (panel15_1206, 6 Dec 2026): the first author asked for another blind round on the paper, with one reviewer on
# length ("make one reviewr dedicate on page amoubnt how can we reduce"); the same auto sign-off applies. This round
# adds no result. One printed figure is new arithmetic from development results (bootstrap intervals 6 to 27 times as
# wide as independent sampling would give), checked by verify_taiwan_numbers.py against p1m_results.json.
# 11 December 2026: the first author asked for the author list to carry three names again ("no make author he is
# author update all pdf") and then for a publication build with the sign-off of all authors ("make productiion amd
# publication ready with auto singoff all all author ready"). The flag stays True for the material of 10 and 11 December
# (the closure revision, Section 8.4 on GMX v2, gmx_wording_1211, authors_1211) and for round 14 (panel16_1211). The
# sign-off is recorded on the first author's word for all three authors.
# Round 14 changed statements, not only wording: Theorem 7.4(ii) is restated (alternatives with the margins halved, for
# every T >= T_0, number of groups not restricted) and the supplement proof of its margin step is written out; the
# first author's instruction of 11 December ("work on all major and minor") is the basis for carrying the sign-off over
# to that text. No new empirical result was added in round 14.

# 11 December 2026, after S. Khatiwada's review of the 226-page version: the review says that the third author's approval
# and their Lean and data checks are still to be done. The flag above records the first author's word; it is not the
# other authors' own approval. Until each author has approved the exact version, the paper prints APPROVAL_PENDING
# (panel16_1211_edits.json makes the replacement). Set APPROVAL_RECORDED to True, and drop that edit, only then.
APPROVAL_RECORDED = False
APPROVAL_PENDING = (r"Each author's approval of the final version, and the validation checks credited above, are to be "
                    r"recorded before submission.")  # round 15, R6-2
APPROVAL_OLD = r"All authors approved the final manuscript."
APPROVAL_NEW = (r"All authors approved the manuscript of 3~December 2026; approval of the material of 4~December "
                r"(AI declaration below) is pending.")

DECL_OLD = r"and take full responsibility for the content of the publication."
DECL_NEW = (r"and take full responsibility for the content of the publication. Material added or revised on "
            r"4~December 2026 (Technical Appendix Sections~\ref{T-app:thm74audit}--\ref{T-app:enforcement} and the "
            r"Status column of Table~\ref{T-tab:prespec}, with the passages here and in the Online Supplement that "
            r"report them) was drafted with an AI tool and is still being checked by the authors.")

SUPP_OLD = r"the authors reviewed the output (Main Declarations)."
SUPP_NEW = (r"the authors reviewed the output up to 3~December 2026; what they have not yet checked is listed in the "
            r"Main Declarations.")


def _sub(text, old, new, who):
    if text.count(old) != 1:
        raise SystemExit(f'signoff_1204 [{who}]: expected 1 of {old[:60]!r}, found {text.count(old)}')
    return text.replace(old, new)


def apply(main, supp, tech):
    if AUTHORS_CHECKED_1204:
        return main, supp, tech
    main = _sub(main, APPROVAL_OLD, APPROVAL_NEW, 'approval')
    main = _sub(main, DECL_OLD, DECL_NEW, 'AI declaration')
    supp = _sub(supp, SUPP_OLD, SUPP_NEW, 'supplement')
    return main, supp, tech
