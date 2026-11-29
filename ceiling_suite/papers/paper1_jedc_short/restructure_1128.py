"""Shorter main text (28 November 2026, late evening): twelve results move to the Online Supplement.

Moved: Theorem 4.4 (fragility), Proposition 4.6 (what an intervention requires), Corollary 5.4 (market-wide versus
compositional inference), Section 6 (identification equals forecast loss), Corollary 7.5 (expected loss), and the
subsections on minimax policy and on tags, relabeling and the surveillance paradox (Theorem 7.6, Lemma 7.8,
Proposition 7.9, Theorems 7.10 and 7.11). Two main-text statements had full versions in the supplement already and are
dropped in favour of them: Theorem 5.3 (Supplement Theorem thm:questions and Proposition prop:parametric) and Theorem
7.7 (Supplement Theorem thm:discvalue). The main text keeps a short paragraph in place of each, and every reference is
redirected. Applied after polish_1128 (main text and supplement).
"""
import re

import final_cut_1127 as F

rep = F.rep
MOVED = {}
COUNTERPART = {'n:questions': 'thm:questions', 'n:disc': 'thm:discvalue', 'lem:micro': 'lem:payoffs'}
# lem:micro also names Supplement Lemma S1.1, so the moved payoff lemma is relabelled lem:payoffs


def _cut(t, start, end, key, include_end=True):
    t, block = F.cut_between(t, start, end, include_end)
    MOVED[key] = block
    return t


FRAG_BRIDGE = (r"Write $D_{\min} \equiv \bar a + 2A\sigma_F\sigma_\xi$: a root of the system in Theorem~\ref{n:thm_inventory}(i) needs $D \ge D_{\min}$, "
               r"and the stable branch of equilibria lies in $(\max(D_{\min}, \max_i r_i), 1]$. As feedback is scaled up, the largest "
               r"root disappears in a fold at a finite feedback scale $\lambda_{\mathrm{crit}}$, while the conditional price variance stays "
               r"below $2\sigma_F^2$ and the effective budget below one (Supplement Theorem~\ref{S-thm:fragility}).")

QUESTIONS_NEW = (r"\textbf{Which questions prices answer cheaply.} Composition is one functional of the merged measure among many. If the "
                 r"supervisor can measure kernel taps directly, a linear functional $\int g\,dM$ is estimated at the parametric rate "
                 r"$\sigma^2\epsilon^{-2}$, whatever the spacing, exactly when $g$ agrees on $[0,\bar r]$ with a power series whose "
                 r"coefficients are square summable; a single tap and discounted feedback qualify. Total feedback weight costs an extra "
                 r"logarithm, individual group weights cost $(\Delta\eta)^{-(4K-2)}$, and without a memory bound some functionals cannot be "
                 r"certified at all (Supplement Theorem~\ref{S-thm:questions}, Proposition~\ref{S-prop:parametric} and "
                 r"Corollary~\ref{S-n:sep}, which specialize Donoho's (1994) modulus of continuity to the feedback market).")

FORECAST_NEW = (r"\textbf{Identification equals forecast loss.} In a Gaussian feedback market, the information a price record carries about "
                r"two candidate populations is half their cumulative excess forecast error relative to the innovation variance "
                r"(Supplement Theorem~\ref{S-n:dual}). Populations that forecast alike are therefore hard to tell apart. Composition "
                r"does not matter for forecasting prices, only for attributing them: a fitted autoregression of logarithmic order attains "
                r"the oracle forecast risk up to $O(\sigma^2\log T/T)$ (Supplement Theorems~\ref{S-n:irr} and~\ref{S-n:uniformlog}).")

STRATEGIC_NEW = (r"\subsection{Minimax policy and the strategic limits of tags}\label{sec:strategic}" + "\n\n"
                 r"Without tags the uniform cut is minimax. Labels do not enter prices (Theorem~\ref{n:suff}), so for a convex prudential "
                 r"loss and a convex, label-symmetric cost, averaging any policy over labelings does at least as well against the worst "
                 r"labeling; under strict convexity the minimax policy is unique and uniform (Supplement Theorem~\ref{S-n:minimax}). "
                 r"Verified class tags remove the spacing penalty for class weights, though not for memory rates (Supplement "
                 r"Theorem~\ref{S-thm:discvalue}), and tagging $m$ of $K$ groups lowers the exponent by four per tag (Supplement "
                 r"Theorem~\ref{S-thm:partial})." + "\n\n"
                 r"Tags act on strategic traders, and two responses limit them. First, a restricted trader can route orders through "
                 r"accounts with an unrestricted label. If routing a share $z$ costs $\gamma z^2/2$, the optimal restriction is partial, "
                 r"the hiding share is interior, and the value of class tags falls to zero as $\gamma \to 0$; an owner-linked audit trail "
                 r"that prevents relabeling keeps its full value (Supplement Proposition~\ref{S-n:relabel}). Second, an untagged algorithm "
                 r"can move its memory toward its neighbor's. Against a fixed test whose power grows like the square root of the "
                 r"divergence, a high-stakes group crowds as the record grows, so the supervisor's information falls like $N^{-1}$ and "
                 r"detection falls toward the false-alarm rate (Supplement Theorem~\ref{S-n:paradox}); this is the group's best response "
                 r"to a fixed test, not an equilibrium with an optimizing supervisor. A longer price record therefore does not substitute "
                 r"for an owner-linked one: against such a group its value is at most of order $N^{-1/2}$ with a one-sided test and "
                 r"$N^{-1/6}$ with a two-sided one (Supplement Theorem~\ref{S-n:recordvalue}). The payoffs in both games rest on the "
                 r"inventory equilibrium and on a Kalman-filtering desk (Supplement Lemma~\ref{S-lem:payoffs})." + "\n\n")

ROADMAP_OLD_PART = (r"Section~\ref{sec:cost} quantifies the sample complexity of composition versus market-wide questions. "
                    r"Section~\ref{n:irr_sec} equates pairwise detection with forecast mismatch. Section~\ref{sec:supervision} analyzes "
                    r"the separation, the uniform cut in equilibrium, minimax policy, disclosure, relabeling, the surveillance paradox, "
                    r"and the Taiwan illustration.")
ROADMAP_NEW_PART = (r"Section~\ref{sec:cost} quantifies what composition costs to learn, and what market-wide questions cost. "
                    r"Section~\ref{sec:supervision} states the separation, evaluates targeted and uniform interventions in and out of "
                    r"equilibrium, summarizes the strategic limits of tags, and calibrates the magnitudes on Taiwan.")

SEC7_OPEN_OLD = r"We now derive regulatory implications, moving from static ceilings to minimax policy design, class-tagged disclosure, and an empirical illustration. \textbf{Instruments and information.}"
SEC7_OPEN_NEW = r"\textbf{Instruments and information.}"


def main_text(t):
    MOVED.clear()
    main_before = t
    # Theorem 4.4
    t = _cut(t, r"Before turning to identification, we characterize how endogenous dealer risk-bearing alters stability",
             "\\end{theorem}\n", 'frag')
    MOVED['frag'] = MOVED['frag'][MOVED['frag'].index(r"\begin{theorem}"):]
    t = rep(t, "\nThe interval $(\\max(D_{\\min}, \\max_i r_i), 1]$ can hold more than one root:",
            "\n" + FRAG_BRIDGE + " The interval $(\\max(D_{\\min}, \\max_i r_i), 1]$ can hold more than one root:")
    # Proposition 4.6
    t = _cut(t, r"To organize the decision-theoretic consequences of sufficiency, we state the following immediate corollary",
             "\\end{proposition}\n", 'interv')
    MOVED['interv'] = (r"The next result is an immediate corollary of Blackwell (1953) and Le Cam (1964)." + "\n\n"
                       + MOVED['interv'][MOVED['interv'].index(r"\begin{proposition}"):])
    # Which questions: the subsection goes; Corollary 5.4 moves, Theorem 5.3 has its full version in the supplement
    a = t.index(r"\subsection{Which questions prices answer cheaply}")
    b = t.index("\\end{corollary}\n", a) + len("\\end{corollary}\n")
    block = t[a:b]
    MOVED['sep'] = block[block.index(r"\begin{corollary}[Separation of market-wide"):]
    t = t[:a] + QUESTIONS_NEW + "\n\n" + t[b:]
    # Section 6 -> one paragraph at the end of Section 5
    a = t.index(r"\section{What a Record Reveals: Identification Equals Forecast Loss}\label{n:irr_sec}")
    b = t.index(r"\section{Supervision, Minimax Policy, and Strategic Disclosure}", a)
    MOVED['dual'] = t[a:b].replace(r"\section{What a Record Reveals: Identification Equals Forecast Loss}\label{n:irr_sec}",
                                   r"\subsection{Identification equals forecast loss}\label{n:irr_sec}")
    MOVED['dual'] = rep(MOVED['dual'], r"The proof is given in Supplement Section~\ref{S-app:incoming} (combining the Gaussian chain rule with the mixture likelihood bound of Dawid, 1984 and Vovk, 2001).",
                        r"The proof below combines the Gaussian chain rule with the mixture likelihood bound of Dawid (1984) and Vovk (2001).")
    t = t[:a] + FORECAST_NEW + "\n\n" + t[b:]
    # Section 7 opening
    t = rep(t, SEC7_OPEN_OLD, SEC7_OPEN_NEW)
    # Corollary 7.5
    t = _cut(t, r"\begin{corollary}[Expected loss from weakly identified targeting]", "\\end{corollary}\n", 'loss')
    # Minimax subsection and the disclosure subsection -> one summary subsection
    a = t.index(r"\subsection{Minimax optimality of uniform policies}")
    b = t.index(r"\subsection{Illustrative empirical calibration: Taiwan Stock Exchange tagged flows}", a)
    block = t[a:b]
    i = block.index(r"\begin{theorem}[Statistical value of class-tagged disclosure]\label{n:disc}")
    j = block.index("\\end{theorem}\n", i) + len("\\end{theorem}\n")
    block = block[:i] + block[j:]
    block = block.replace(r"\label{lem:micro}", r"\label{lem:payoffs}").replace(r"\ref{lem:micro}", r"\ref{lem:payoffs}")
    MOVED['strategic'] = block
    t = t[:a] + STRATEGIC_NEW + t[b:]
    t = rep(t, ROADMAP_OLD_PART, ROADMAP_NEW_PART)
    # references
    gone = set()
    for v in MOVED.values():
        gone |= F._labels(v)
    gone -= F._labels(t)
    gone |= set(COUNTERPART)
    MOVED['_gone'] = gone
    t = re.sub(r"Theorem~\\ref\{n:questions\}\(ii\)", r"Supplement Proposition~\\ref{S-prop:parametric}", t)
    for lab in sorted(gone, key=len, reverse=True):
        tgt = COUNTERPART.get(lab, lab)
        e = re.escape(lab)
        t = re.sub(r"(?<!Supplement )(Theorems?|Propositions?|Corollary|Corollaries|Lemma|Sections?)~\\ref\{" + e + r"\}",
                   lambda m: "Supplement " + m.group(1) + r"~\ref{S-" + tgt + "}", t)
        t = t.replace(r"\ref{" + lab + "}", r"\ref{S-" + tgt + "}")
    t = t.replace("Supplement Supplement ", "Supplement ")
    for lab in gone:
        assert r"\ref{" + lab + "}" not in t, lab
    return t


def supplement(doc, main_tex):
    main_labels = F._labels(main_tex)
    gone = MOVED['_gone']
    # references from the supplement to labels that now live here
    doc = re.sub(r"Theorem~\\ref\{M-n:questions\}\(ii\)", r"Proposition~\\ref{prop:parametric}", doc)
    for lab in sorted(gone, key=len, reverse=True):
        tgt = COUNTERPART.get(lab, lab)
        doc = re.sub(r"(Main |main-text |Main-text )?(Theorems?|Propositions?|Corollary|Lemma|Sections?)~\\ref\{M-" + re.escape(lab) + r"\}",
                     lambda m: m.group(2) + r"~\ref{" + tgt + "}", doc)
        doc = doc.replace("{M-" + lab + "}", "{" + tgt + "}")

    def put(doc, block_key, anchor, lead=''):
        blk = F._to_supp(MOVED[block_key], main_labels)
        blk = re.sub(r"Theorem~\\ref\{n:questions\}\(ii\)", r"Proposition~\\ref{prop:parametric}", blk)
        for lab, tgt in COUNTERPART.items():
            blk = blk.replace(r"\ref{" + lab + "}", r"\ref{" + tgt + "}")
        return rep(doc, anchor, anchor + "\n" + lead + blk + "\n\n")

    doc = put(doc, 'frag', r"\section{Equilibrium: further results and proofs}\label{app:eqinv}" + "\n")
    doc = put(doc, 'loss', r"\section{The supervisory decision in detail}\label{app:decisionfull}" + "\n")
    doc = put(doc, 'interv', r"\section{The supervisory decision in detail}\label{app:decisionfull}" + "\n")
    i = doc.index(r"\section{Which questions prices answer cheaply}\label{app:questions}")
    j = doc.index(r"\section{", i + 10)
    blk = F._to_supp(MOVED['sep'], main_labels)
    blk = re.sub(r"Theorem~\\ref\{n:questions\}\(ii\)", r"Proposition~\\ref{prop:parametric}", blk).replace(r"\ref{n:questions}", r"\ref{thm:questions}")
    doc = doc[:j] + blk + "\n\n" + doc[j:]
    doc = put(doc, 'dual', r"\section{Detection, local-cluster recovery, and uniform log-loss}\label{app:incoming}" + "\n")
    strat = (r"\section{Minimax policy, tags and strategic traders}\label{app:strategic}" + "\n\n"
             + MOVED['strategic'].replace(r"\subsection{Minimax optimality of uniform policies}", r"\subsection{Minimax optimality of uniform policies}\label{app:minimaxsec}"))
    MOVED['strategic_full'] = strat
    anchor = r"\section{The supervisory decision in detail}\label{app:decisionfull}"
    blk = F._to_supp(strat, main_labels)
    for lab, tgt in COUNTERPART.items():
        blk = blk.replace(r"\ref{" + lab + "}", r"\ref{" + tgt + "}")
    doc = rep(doc, anchor, blk + "\n\n" + anchor)
    return doc
