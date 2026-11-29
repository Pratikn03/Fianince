"""Supplement cut of 29 November 2026 (runs last on the supplement).

Removed, because no result uses them and they read as lists of terms rather than arguments:
  - the Kyle-filtering / Ho--Stoll quote-shading subsection;
  - the elastic-outside-options / revelation-audit subsection;
  - the rational-inattention, drawdown and Roll-bounce/pre-averaging subsections
    (the tick-grid subsection that shared their section stays, under a plain title);
  - part (ii) of the natural-experiment proposition, which restated a conjecture as a
    prediction, and the unproved heavy-tail sentence in the passive-incidence proof.
Rewritten in plain language: the natural-experiment lead and proposition, the remark after
the instruments proposition, and the continuous-auction sentence (a conjecture, not a fact).
No proof of a result the paper uses is removed.
"""
import re

import final_cut_1127 as F

rep = F.rep

DROP_SUBSECTIONS = ("sec:kyle_hostoll", "sec:elastic_exit", "sec:inattention", "sec:solvency", "sec:preaveraging")

NAT_OLD_LEAD = (r"\subsection{Structural natural-experiment designs: class bans and matching-interval transitions}\label{sec:natural_experiments}" + "\n"
                r"Because observational daily investor-class aggregates cannot by themselves isolate causal feedback from return-chasing or fundamental news, direct empirical falsification of Theorems~\ref{M-n:suff}, \ref{M-n:cost}, and~\ref{thm:batch_restoration} requires pairing order- or stock-level class tags with an exogenous regulatory or market-structure shock (illustrated for TWSE's 23~March~2020 regime switch in Main Figure~\ref{M-fig:twse_sensitivity}A):")
NAT_NEW_LEAD = (r"\subsection{A natural experiment: a class ban}\label{sec:natural_experiments}" + "\n"
                r"Daily investor-class aggregates cannot by themselves separate causal feedback from return chasing or news. "
                r"A direct test of the separation needs class tags together with an exogenous change in market rules, such as a "
                r"ban on one class of traders. The next proposition gives the difference-in-differences prediction for such a ban "
                r"when dealer impact responds to it.")

NAT_NEW_PROP = r"""\begin{proposition}[Difference-in-differences under a class ban]\label{prop:natural_exp}
Consider securities $i \in \{1,\dots,M\}$ that follow $x_{i,t} = a_i x_{i,t-1} + \kappa_{i,0} \sum_{c} (k_i^{(c)} * x_i)_{t-1} + \varepsilon_{i,t}$ before date $T_*$. At $T_*$ a regulation removes trader class $S$, whose short-lag feedback sum is $K_{i,S} = \sum_{m=0}^{L-1} k_{i,m}^{(S)}$; the remaining classes have sum $K_{i,\mathrm{rem}}$. Dealer impact adjusts linearly, from $\kappa_{i,0}$ to $\kappa_{i,\mathrm{post}} = \kappa_{i,0} - d_{\kappa,i} K_{i,S}$, as in Theorem~\ref{M-n:thm_inventory}(iv). Then impact-weighted feedback $A_i = \kappa_i K_i$ changes by
\[
  \Delta A_i = -(\kappa_{i,0} + d_{\kappa,i} K_{i,\mathrm{rem}}) K_{i,S} = -\kappa_{i,0} K_{i,S} - d_{\kappa,i} K_{i,\mathrm{rem}} K_{i,S}.
\]
The response of impact enters only through the cross-product $-d_{\kappa,i} K_{i,\mathrm{rem}} K_{i,S}$. Whenever $\kappa_{i,0} + d_{\kappa,i} K_{i,\mathrm{rem}} > 0$, $\Delta A_i$ separates securities with different pre-ban feedback sums, even when class $S$ has the same unconditional share of turnover in each, and it reverses sign when the class is reinstated.
\end{proposition}
\begin{proof}
Expanding $\Delta A_i = (\kappa_{i,0} - d_{\kappa,i} K_{i,S}) K_{i,\mathrm{rem}} - \kappa_{i,0}(K_{i,\mathrm{rem}} + K_{i,S})$ gives $-(\kappa_{i,0} + d_{\kappa,i} K_{i,\mathrm{rem}})K_{i,S}$, whose difference from the fixed-impact change $-\kappa_{i,0}K_{i,S}$ is $-d_{\kappa,i} K_{i,\mathrm{rem}} K_{i,S}$. For $K_{i,S1} < K_{i,S2}$, $\Delta A_{i,1} - \Delta A_{i,2} = (\kappa_{i,0} + d_{\kappa,i} K_{i,\mathrm{rem}})(K_{i,S2} - K_{i,S1}) > 0$.
\end{proof}

A switch from periodic call auctions to continuous matching, such as TWSE's on 23~March~2020 (Main Figure~\ref{M-fig:twse_sensitivity}A), is a second candidate design. What it would show rests on Conjecture~\ref{thm:batch_restoration}, which we do not prove."""

INSTR_OLD = (r"Proposition~\ref{thm:instruments} evaluates partial-equilibrium incidence for scheduled holdings at fixed $(V, D_h, a, \kappa)$; modeling resting-order cancellation requires a limit-order execution model, finite closed-loop policies shift $(V, D_h)$ and $(\kappa, D, a^*)$ via Theorem~\ref{M-n:thm_inventory} (Sections~\ref{app:instruments}--\ref{app:passiveincidence}), and unexempted proportional taxes in mixed-sign markets can drive out low-margin contrarian liquidity suppliers ($w_i < 0$) first, raising net $S$.")
INSTR_NEW = (r"Proposition~\ref{thm:instruments} is a partial-equilibrium statement: it holds $(V, D_h, a, \kappa)$ at their pre-policy values. "
             r"A policy of finite size moves $(V, D_h)$, and through Theorem~\ref{M-n:thm_inventory} also $(\kappa, D, a^*)$. Rules that act on "
             r"resting orders, such as cancellation limits, would need a model of limit-order execution. In a market with contrarian "
             r"traders, a proportional tax may drive out the low-margin contrarians ($w_i < 0$) first and so raise the net budget $S$.")

REPS = [
    (r" (heterogeneous elastic exit is analyzed in Section~\ref{sec:elastic_exit}).",
     r"; the theorem assumes that groups stay in the venue, and if they can leave for other venues at different thresholds a non-uniform schedule can do better."),
    (r"Racing and cancellation in a continuous book therefore break the additive aggregation of kernels. Discrete call auctions restore it (Conjecture~\ref{thm:batch_restoration} below), and rules that protect resting quotes, such as speed bumps that delay aggressive orders relative to cancellations, may do so as well.",
     r"Racing and cancellation in a continuous book therefore break the additive aggregation of kernels. We conjecture that discrete call auctions restore it (Conjecture~\ref{thm:batch_restoration} below); rules that protect resting quotes, such as speed bumps that delay aggressive orders relative to cancellations, may do so as well."),
    (r"Conjecture~\ref{thm:batch_restoration} \& Sec.~\ref{sec:kyle_hostoll} &", r"Conjecture~\ref{thm:batch_restoration} &"),
    (r"& cross-sectional regression identification and continuous-book queue transitions\\", r"& cross-sectional regression identification\\"),
    (r"\section{Rational inattention, solvency boundaries, and noise deconvolution}\label{app:microfoundations}",
     r"\section{Rounding to the tick grid}\label{app:microfoundations}"),
    (r"\paragraph{Finite-sample prefactor and heavy-tail discipline.}", r"\paragraph{Finite-sample prefactor.}"),
    (r" Under martingale-difference stochastic volatility with finite eighth return moments ($\E[\varepsilon_t^8] < \infty$), sample autocovariances retain the $O_P(n^{-1/2})$ rate with stationary block-bootstrap standard errors and \citet{mancini2009} threshold jump truncation; when tail indices lie in $\alpha \in (2,4)$, fourth-moment divergence slows covariance concentration to $O_P(n^{-(1-2/\alpha)})$.", ""),
    (NAT_OLD_LEAD, NAT_NEW_LEAD),
]


def _drop_subsection(doc, label):
    k = doc.index(r"\label{" + label + "}")
    a = doc.rfind(r"\subsection{", 0, k)
    assert k - a < 300, label
    nxt = [i for i in (doc.find(r"\subsection{", k), doc.find(r"\section{", k), doc.find(r"\begin{thebibliography}", k)) if i > 0]
    return doc[:a] + doc[min(nxt):]


CITE_CMD = re.compile(r"\\cite[a-z]*\*?(?:\[[^\]]*\])*\{([^}]+)\}")


def _cited(text):
    keys = set()
    for m in CITE_CMD.finditer(text):
        keys |= {k.strip() for k in m.group(1).split(",")}
    return keys


DROPPED_BIB = []


def supplement(doc):
    before = _cited(doc[:doc.index(r"\begin{thebibliography}")])
    for lab in DROP_SUBSECTIONS:
        doc = _drop_subsection(doc, lab)
    for old, new in REPS:
        doc = rep(doc, old, new)
    a = doc.index(r"\begin{proposition}[Difference-in-differences under selective class bans and batch-to-continuous transitions]\label{prop:natural_exp}")
    b = doc.index(r"\end{proof}", a) + len(r"\end{proof}")
    doc = doc[:a] + NAT_NEW_PROP + doc[b:]
    doc = rep(doc, INSTR_OLD, INSTR_NEW)
    # bibliography entries cited only in the removed text
    a = doc.index(r"\begin{thebibliography}")
    gone = before - _cited(doc[:a])
    for key in sorted(gone):
        m = re.search(r"\\bibitem\[[^\]]*\]\{" + re.escape(key) + r"\}.*?(?=\n\s*\\bibitem|\n\s*\\end\{thebibliography\})", doc, re.S)
        if m:
            doc = doc[:m.start()] + doc[m.end():]
            DROPPED_BIB.append(key)
    for lab in DROP_SUBSECTIONS:
        assert "{" + lab + "}" not in doc, lab
    return doc
