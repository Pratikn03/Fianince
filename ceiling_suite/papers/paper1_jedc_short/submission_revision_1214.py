"""Submission revision of 14 December 2026.

Applied after true1213.py to named and anonymous documents.  The pass deliberately
leaves numbered theorem statements unchanged: it clarifies their economic and
verification scope in surrounding prose, so the Lean statement ledger remains a
check of the same mathematical claims.
"""
from pathlib import Path

from round15_1212 import _apply

HERE = Path(__file__).resolve().parent

MAIN = [
    ('abstract scope',
     r"In a two-market example, two verified class-flow reports leave the optimal action unchanged on their own but lower expected loss after fees when combined with pricing errors.",
     r"In a two-market example, two verified class-flow reports leave the optimal action unchanged on their own but lower expected loss after fees when combined with pricing errors. The restrictions are analytical benchmarks, the ceilings are prudential rather than welfare-optimal, and the market-data exercises are diagnostic rather than causal tests."),
    ('introduction intervention scope',
     r"An exchange suspects that algorithmic trading amplifies price movements. It can reduce every desk's feedback or stop a designated class. Which action meets a prudential ceiling, and what must it know before it acts?",
     r"An exchange suspects that algorithmic trading amplifies price movements. It can reduce every desk's feedback or stop a designated class. Which action meets a prudential ceiling, and what must it know before it acts? We use the two restrictions to isolate information requirements, not to certify an implementable intervention: actual use additionally requires a lawful account map, enforcement authority, fixed responses by retained traders, and the branch and primitive assumptions stated below."),
    ('empirical roadmap scope',
     r"The exercise is an illustration, not a test.",
     r"The exercise is an illustration, not a test. It diagnoses measurement rather than identifying causality or a deployable policy effect."),
    ('equilibrium-cut conditional scope',
     r"Section~\ref{S-app:headline} proves~(i)--(ii); Section~\ref{S-sec:eqcut} proves~(iii)--(iv) and reports numerical checks (Table~\ref{S-tab:claims} notes the finite-population Lean hypotheses in~(iii)--(iv)).",
     r"Section~\ref{S-app:headline} proves~(i)--(ii); Section~\ref{S-sec:eqcut} proves~(iii)--(iv) and reports numerical checks (Table~\ref{S-tab:claims} notes the finite-population Lean hypotheses in~(iii)--(iv)). Part~(iii) is a conditional perturbation bound: moment matching alone does not verify its derivative and post-cut root hypotheses, and the present draft supplies no analytic pair satisfying all of them. It is therefore not a general global pooling-sharpness theorem."),
    ('pilot conditional scope',
     r"\end{theorem}" + "\n\n" + r"Pilots reverse the ex ante barrier post hoc whenever retained groups hold fixed rules:",
     r"\end{theorem}" + "\n\n" + r"The direct post-restriction budget estimate in~(iv) applies at a post-restriction equilibrium satisfying the same regularity conditions. The present draft does not exhibit an analytic before/after pair satisfying every hypothesis of the stronger moment-correction display, so no non-vacuity claim is made for that display beyond its conditional statement." + "\n\n" + r"Pilots reverse the ex ante barrier post hoc whenever retained groups hold fixed rules:"),
    ('GMX evidence boundary',
     r"An unregistered description of a leverage-cap increase on an on-chain venue finds the use of the new leverage concentrated in a few large addresses; more than half of that volume came from addresses that had used high leverage before (Section~\ref{T-app:gmx_natural_exp}).",
     r"An unregistered description of a leverage-cap increase on an on-chain venue finds the use of the new leverage concentrated in a few large addresses; more than half of that volume came from addresses that had used high leverage before. Treatment was nonrandom, concurrent parameter changes and spillovers remain possible, and several outcomes fail pre-trend checks. Addresses are not beneficial owners, and these associations are neither participant-level causal effects nor welfare evidence (Section~\ref{T-app:gmx_natural_exp})."),
    ('holdout power detail',
     r"Its power against feedback of the estimated size was about $10\%$.",
     r"Its power against feedback of the estimated size was about $10\%$; the post hoc reverse-causality simulation is also underpowered. Neither calculation supplies evidence for the null or identifies causality."),
    ('global sharpness remains open',
     r"Results for populations that are not finitely supported rest on paper proofs, as do the other steps listed in Table~\ref{S-tab:lean_scope}, Table~\ref{S-tab:claims} and Section~\ref{T-app:thm74audit}.",
     r"Results for populations that are not finitely supported rest on paper proofs, as do the other steps listed in Table~\ref{S-tab:lean_scope}, Table~\ref{S-tab:claims} and Section~\ref{T-app:thm74audit}. The local equilibrium-cut bound does not settle general global pooling sharpness, which remains open."),
    ('AI declaration current tools',
     r"During the preparation of this work the authors used Claude (Anthropic; the commit history names the models Opus~5.5 and Fable~5.2), ChatGPT (OpenAI) and Gemini (Google; the versions of these two were not recorded)",
     r"During the preparation of this work the authors used Claude (Anthropic; the commit history names the models Opus~5.5 and Fable~5.2), ChatGPT (OpenAI), Gemini (Google; the versions of these two were not recorded) and Kimi (Moonshot AI)"),
]

SUPP = [
    ('conditional witness register',
     r"Derivative bound \& post-cut $M_B$ root existence in \ref{M-n:eqcut}(iii); no non-vacuity witness is given for \ref{M-n:eqcut}(iii) or \ref{M-n:pilot}(iv)\\",
     r"Derivative bound \& post-cut $M_B$ root existence in \ref{M-n:eqcut}(iii); no analytic pair satisfying every hypothesis is supplied for \ref{M-n:eqcut}(iii), and no analytic before/after pair is supplied for the stronger moment-correction display in \ref{M-n:pilot}(iv); both are conditional statements, not global sharpness results\\"),
    ('conditional witness scope',
     r"No non-vacuity witness is given for Main Theorems~\ref{M-n:eqcut}(iii) and~\ref{M-n:pilot}(iv).",
     r"No analytic non-vacuity witness is given for Main Theorem~\ref{M-n:eqcut}(iii), or for the stronger before/after moment-correction display in Main Theorem~\ref{M-n:pilot}(iv). Their conditional scope is stated beside the main-text results; neither is a general global pooling-sharpness result."),
]

TECH = [
    ('theorem 7.4 estimator status',
     r"which start from the equilibrium process and use the two-stage estimator of the paper",
     r"which start from the equilibrium process and use the paper's two-stage estimator; the earlier one-stage declarations are retained in the formal development but are not the estimator in Main Theorem~\ref{M-n:exactrate}(iii)"),
]


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    edits, where = (
        (MAIN, 'main') if 'JEDC_main' in stem
        else (SUPP, 'supplement') if 'supplement' in stem
        else (TECH, 'appendix')
    )
    path.write_text(
        _apply(s, edits, stem.endswith('_anon'),
               'submission_revision_1214 ' + where)
    )
