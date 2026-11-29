"""Stage 1 of the master revision plan (29 November 2026): cleanup and credibility.

Main text
  - no citation of the superseded draft (2026a) or the full working paper (2026d) outside one
    disclosure sentence in the Declarations;
  - the risk-neutral market-maker remark is argued in place instead of cited to the companion note;
  - the non-Gaussian remark points to a lemma proved in the supplement;
  - the Taiwan forecast statistic is written \bar R^2_OOS (registered as D; the quotes are untouched);
  - one data-availability statement.
Supplement
  - duplicate proofs removed (Theorems S3.1, S3.2 and Proposition S9.3 keep their Section S7/S9 proofs);
  - the duplicate of Main Figure 1 removed;
  - every citation of 2026a/2026d removed: claims proved here keep their proof, the moment-matched
    two-group pair is defined in place, claims not proved here are dropped or stated as open;
  - new Lemma (non-Gaussian news) with proof;
  - notation: D is the dealer root only (closed-loop polynomial Pi(z), KL rate I, insider order X_t,
    OOS statistic \bar R^2_OOS);
  - commit hash removed; broken reference and typo fixed.
"""
import re

import final_cut_1127 as F

rep = F.rep

# ------------------------------------------------------------------------------------------ main
MAIN_REPS = [
    (r" Extensions to breach cascades, strategic insiders and nonlinear or learning traders are in a companion note (Niroula et al., 2026c); further results on the feedback model are in the full working paper (Niroula et al., 2026d).",
     r" Extensions to breach cascades, strategic insiders and nonlinear or learning traders are in a companion note (Niroula et al., 2026c)."),
    (r"drifting populations, hard position limits, breach cascades, and saturating or learning algorithms are analyzed in the companion working papers (Niroula et al., 2026c, 2026d).",
     r"breach cascades and learning algorithms are treated in a companion note (Niroula et al., 2026c), and drifting populations, hard position limits and saturating rules are outside our results."),
    (r"\textbf{Related manuscripts.} An earlier working paper of the same authors (Niroula et al., 2026a, dated 5 November 2026) studied the same model; this article supersedes it.",
     r"\textbf{Related manuscripts.} Two earlier working papers of the same authors studied the same model, a short version dated 5 November 2026 (Niroula et al., 2026a) and a longer one (Niroula et al., 2026d); this article supersedes both for every result it states, and no result here depends on them."),
    (r" The companion note (Niroula et al., 2026c) and the full working paper (Niroula et al., 2026d) collect results this article does not use. All four are unpublished",
     r" The companion note (Niroula et al., 2026c) collects results this article does not use. All four are unpublished"),
    (r"A risk-neutral market maker who knew the aggregate flow rule would instead net out predictable feedback flow, so prices would reveal \emph{less} about the population, not more (Niroula et al., 2026c, Proposition~C2.1(iv)).",
     r"A risk-neutral market maker who knew the aggregate flow rule would instead set the price to expected value given public information. Feedback flow is then a known function of past prices, carries no news and moves no price, so prices would reveal \emph{less} about the population, not more."),
    (r"the constant then involves that quadratic bound.", r"the constant then involves that quadratic bound (Lemma~\ref{S-lem:nongauss})."),
    (r"Its statistic $\hat D_{\mathrm{OOS}}$ is the mean across stocks of the proportional MSE reduction (the quoted text writes it $D$; it is unrelated to the dealer root).",
     r"Its statistic $\bar R^2_{\mathrm{OOS}}$, the mean across stocks of the proportional reduction in out-of-sample MSE, was registered as $D$, which is how the quoted text writes it."),
    (r"the download manifest with the SHA-256 of every response is in the replication archive (Section~\ref{S-sec:p1t}). Section~\ref{S-sec:scope} also cites tests on Binance public futures data (\url{https://data.binance.vision}) and CFTC Commitments of Traders reports (\url{https://www.cftc.gov}); their specifications and results files are in the archive. Empirical protocols, executors, results files, numerical checks and Lean~4 files are available from the authors on request.",
     r"Section~\ref{S-sec:scope} also reports tests on Binance public futures data (\url{https://data.binance.vision}) and CFTC Commitments of Traders reports (\url{https://www.cftc.gov}). The replication archive, with the download manifest and the SHA-256 of every response, the registered protocols, executors, results files, numerical checks and Lean~4 files, is available from the authors on request."),
]


def main_text(t):
    for old, new in MAIN_REPS:
        t = rep(t, old, new)
    t = t.replace(r"\hat D_{\mathrm{OOS}}", r"\bar R^2_{\mathrm{OOS}}")
    a = t.index(r"\section*{References}")
    for k in ("2026d", "2026a"):
        n = len(re.findall(k, t[:a]))
        assert n == 1, (k, n)
    return t


# ------------------------------------------------------------------------------------ supplement
PAIR_DEF = (r"In (ii), fix a total weight $q>0$, a mean rate $\bar\eta$ and a weight separation $\tau\in(0,q/2)$, put "
            r"$p_\mp=\tfrac12\mp\tau/q$, and let $\theta_0$ place weights $(qp_-,qp_+)$ at rates "
            r"$(\bar\eta-p_+\Delta\eta,\ \bar\eta+p_-\Delta\eta)$ and $\theta_1$ weights $(qp_+,qp_-)$ at rates "
            r"$(\bar\eta-p_-\Delta\eta,\ \bar\eta+p_+\Delta\eta)$. Both have spacing $\Delta\eta$; expanding the "
            r"definitions, their rate moments $\sum_kw_k\eta_k^m$ agree for $m\le2$ and differ by "
            r"$4\tau p_-p_+(\Delta\eta)^3$ at $m=3$.")

NONGAUSS = r"""
\paragraph{Non-Gaussian news.} The passive lower bounds extend beyond Gaussian innovations.

\begin{lemma}[Non-Gaussian news]\label{lem:nongauss}
Let the news $\varepsilon_t$ be i.i.d.\ with mean zero, variance $\sigma^2$ and a density $f$ whose location divergence is quadratically bounded, $\KL\bigl(f(\cdot-u)\,\|\,f\bigr)\le C_fu^2$ for all $u$. Consider two economies of the linear model whose initial state is common and observed, and let $P_j^T$ and $Q_j^T$ be the laws of $x_1,\dots,x_T$ under economy $j$ with news of law $f$ and with Gaussian news $N(0,\sigma^2)$. Then $\KL(P_1^T\|P_0^T)\le 2\sigma^2C_f\,\KL(Q_1^T\|Q_0^T)$, so every passive lower bound proved here for Gaussian news holds for $f$ with the constant multiplied by $2\sigma^2C_f$.
\end{lemma}
\begin{proof}
With the initial state common and observed, the closed-loop recursion makes the one-step predictor $\mu^j_t$ of $x_t$ under economy $j$ a fixed linear function of $x_1,\dots,x_{t-1}$, and $x_t=\mu^j_t+\varepsilon_t$. By the chain rule and translation invariance, $\KL(P_1^T\|P_0^T)=\sum_{t\le T}\E_{P_1}\KL\bigl(f(\cdot-\mu^1_t)\,\|\,f(\cdot-\mu^0_t)\bigr)\le C_f\sum_{t\le T}\E_{P_1}(\mu^1_t-\mu^0_t)^2$. Each term is the expectation of a quadratic form in the past, which depends on the news only through its second moments, so it is the same under $Q_1$. Under Gaussian news the chain rule gives $\KL(Q_1^T\|Q_0^T)=\sum_{t\le T}\E_{Q_1}(\mu^1_t-\mu^0_t)^2/(2\sigma^2)$. Combining the two displays proves the bound.
\end{proof}
"""

SUPP_REPS = [
    # ---- notation: insider order
    (r"The notation for the insider follows \citet{kyle1985}, so in this section $x_t$ is the insider's order, not the pricing error.",
     r"The insider is as in \citet{kyle1985}; we write $X_t$ for her order, so that $x_t$ keeps its meaning as the pricing error."),
    (r"\item An insider who submits $x_t=X_t(v,\mathcal H_{t-1})$.", r"\item An insider who submits $X_t=\mathcal X_t(v,\mathcal H_{t-1})$."),
    (r"the total order flow $y_t=x_t+z_t+f_t$.", r"the total order flow $y_t=X_t+z_t+f_t$."),
    (r"The rules $X$, $P$ and $S$ are arbitrary causal maps.", r"The rules $\mathcal X$, $P$ and $S$ are arbitrary causal maps."),
    (r"The insider's profit $\sum_{t<T}(v-p_t)x_t$", r"The insider's profit $\sum_{t<T}(v-p_t)X_t$"),
    # ---- notation: closed-loop polynomial
    (r"=\frac{\kappa zD(z)}{(z-a)D(z)-\kappa N(z)},\qquad G=\frac ND,\quad D(z)=\prod_{i}(z-r_i),",
     r"=\frac{\kappa z\Pi(z)}{(z-a)\Pi(z)-\kappa N(z)},\qquad G=\frac N\Pi,\quad \Pi(z)=\prod_{i}(z-r_i),"),
    # ---- 2026a / 2026d
    (r"This has a practical consequence verified in \citet{niroula2026a}: pole-fitting methods applied directly to the price impulse response recover closed-loop eigenvalues ($0.4256$",
     r"This has a practical consequence: pole-fitting methods applied directly to the price impulse response recover the closed-loop eigenvalues, the roots of $(z-a)(z-r)-\kappa wz$ ($0.4256$"),
    (r"\paragraph{Further equilibrium results.} Four results extend this section; the first two are in the full working paper \citep{niroula2026full}, the last two in Supplement Section~\ref{app:eqinv}. None is needed for the main argument.",
     r"\paragraph{Further equilibrium results.} Two results extend this section; both are proved in Section~\ref{app:eqinv}, and neither is needed for the main argument."),
    (r"\item \emph{A strategic insider} with short-lived information (\citealp[their Theorem~S9.3]{niroula2026full}).", r"\item \emph{DROPITEM}"),
    (r"\item \emph{Fragility} (\citealp[their Theorem~S9.2]{niroula2026full}).", r"\item \emph{DROPITEM}"),
    (r"\paragraph{Checks.} Lean~4 checks the steps named above with only Lean's three standard axioms.",
     r"The proof of Proposition~\ref{n:relabel} is in Section~\ref{app:proofs}; this section records its checks and scope and extends it." + "\n\n" + r"\paragraph{Checks.} Lean~4 checks the steps of that proof with only Lean's three standard axioms."),
    (r"maximizing welfare over a grid of $(x,y)$", r"maximizing welfare over a grid of $(\theta_{\mathcal B},\theta_{\mathcal H})$"),
    (r"policies with $y\le x$, under which", r"policies with $\theta_{\mathcal H}\le\theta_{\mathcal B}$, under which"),
    (r", which \citet{niroula2026a} match with an upper bound.", r", for which we do not state an upper bound."),
    (r"For $K=2$ it reproduces the order of \citet[their Theorem~S11.1]{niroula2026full}.", r"For $K=2$ it reproduces the order of the two-group pair of Theorem~\ref{prop:passive}(ii)."),
    (r": a larger probe buys the same information with fewer experiments, and the account-level analysis of \citet{niroula2026a} prices the capital that a larger probe requires.",
     r": a larger probe buys the same information with fewer experiments."),
    (r" (in \citet{niroula2026a} our double-precision Prony implementation already fails at $K=4$ on the disclosure grid)", ""),
    (r"\item For the moment-matched two-group economies of \citet[their Theorem~S11.1]{niroula2026full}, holding",
     r"\item For the moment-matched two-group economies $\theta_0,\theta_1$ defined below, holding"),
    (r"by (22) of \citet{niroula2026full};", r"by the definition of the pair;"),
    (r"for any news law whose location divergence is quadratically bounded the passive orders are unchanged and the constant improves by the factor $\sigma^2I^*_f\ge1$ (\citealp[their Proposition~S16.2]{niroula2026full}).",
     r"for any news law whose location divergence is quadratically bounded the passive orders are unchanged (Lemma~\ref{lem:nongauss})."),
    (r" Saturating rules are treated in \citet[their Section~S6]{niroula2026full}.", ""),
    (r" \citet{niroula2026a} report simulations of stylized nonlinear rules and of online learners trained in the closed loop.", ""),
    (r" For general completely monotone memory, \citet{niroula2026a} prove that the minimax accuracy for the memory distribution is of exact order $1/\log(N/\sigma^2)$.",
     r" General completely monotone memory is not covered."),
    (r"The upper bound of Theorem~\ref{prop:esprit} also holds in one running market from an unknown state, with random-sign probes and news of any law with finite variance (\citealp[their Theorem~S16.1]{niroula2026full}); the other upper bounds are stated for reset experiments.",
     r"The upper bounds other than Main Theorem~\ref{M-n:passiveupper} are stated for reset experiments."),
    (r"\paragraph{Evidence.} \citet{niroula2026a} report pre-specified tests", r"\paragraph{Evidence.} We ran pre-specified tests"),
    (r"A second test, of the two-layer prediction of \citet[their Section~S6]{niroula2026full}, is registered",
     r"A second test, of a two-layer prediction for saturating rules, is registered"),
    (r" It neither supports nor contradicts the prediction of \citet[their Section~S6]{niroula2026full}.", r" It neither supports nor contradicts the prediction."),
    (r"uniqueness of the insider game in cases where residual monotonicity fails (\citealp[their Proposition~S17.3]{niroula2026full});",
     r"uniqueness of the insider game in cases where residual monotonicity fails;"),
    (r" (as in the proof of \citealp[their Theorem~S6.7]{niroula2026full})", ""),
    (r" A speed limit on tracking a moving population and a floor on what probing can learn about traders who learn from prices are in the full working paper \citep{niroula2026full}.", ""),
    (r", and \citet{niroula2026a} checks them with Gaussian noise.", r"."),
    (r" Requirements at each spacing are in \citet{niroula2026a}.", ""),
    (r"active probing, whose cost is the frontier computed in \citet{niroula2026a};", r"active probing, whose cost is the barrier of Main Theorem~\ref{M-n:cost};"),
    (r" (Niroula et al., 2026a, scorecard: 11 of 23 recorded outcomes pass)", r" (scorecard: 11 of 23 recorded outcomes pass)"),
    # ---- broken things
    (r"by Main Proposition~\ref{prop:parametric}", r"by Proposition~\ref{prop:parametric}"),
    (r"identically (cluding closed-loop tick feedback)", r"identically (including closed-loop tick feedback)"),
]

DUP_PROOFS = (r"\paragraph{Proof of Theorem~\ref{thm:inventory}.}", r"\paragraph{Proof of Theorem~\ref{thm:eqreduced}.}",
              r"\paragraph{Proof of Proposition~\ref{n:relabel}.}")


def _cut_paragraph(doc, head):
    a = doc.index(head)
    nxt = [i for i in (doc.find(r"\paragraph{", a + len(head)), doc.find(r"\subsection{", a), doc.find(r"\section{", a)) if i > 0]
    return doc[:a] + doc[min(nxt):]


def _kl_rename(doc):
    """KL rate D -> I in the passive-cost theorem, its proof, and the near-instability proposition."""
    def sub_block(doc, start, end_token):
        a = doc.index(start)
        b = doc.index(end_token, a + len(start))
        blk = re.sub(r"(?<![\\A-Za-z_{])D(?![A-Za-z])", "I", doc[a:b])
        return doc[:a] + blk + doc[b:]
    doc = sub_block(doc, r"\begin{theorem}[Passive cost]\label{prop:passive}", r"\end{theorem}")
    doc = sub_block(doc, r"\paragraph{Theorem~\ref{prop:passive}.}", r"\paragraph{")
    doc = doc.replace(r"D_\epsilon(B\|A)", r"I_\epsilon(B\|A)")
    return doc


def _oos_rename(doc):
    a = doc.index(r"\label{sec:p1t}")
    b = doc.index(r"\section{", a)
    blk = doc[a:b]
    parts = re.split(r"(``.*?'')", blk, flags=re.S)       # leave quoted registered text alone
    out = []
    for i, p in enumerate(parts):
        if i % 2 == 0:
            p = p.replace(r"D_{\mathrm{rc}}", r"\bar R^2_{\mathrm{rc}}")
            p = re.sub(r"\$D\^\*", r"$\\bar R^{2*}_{\\mathrm{OOS}}", p)
            p = re.sub(r"(?<![\\A-Za-z_{])D(?=\s*(?:[=<>$,)]|\\le|\\ge|\\approx))", r"\\bar R^2_{\\mathrm{OOS}}", p)
        out.append(p)
    blk = "".join(out)
    note = (r"The registration calls the statistic $D$ and the check $D_{\mathrm{rc}}$; we write $\bar R^2_{\mathrm{OOS}}$ "
            r"and $\bar R^2_{\mathrm{rc}}$, keeping $D$ for the dealer root, except inside quoted registered text. ")
    k = blk.index("The primary class is Foreign.")
    blk = blk[:k] + note + blk[k:]
    return doc[:a] + blk + doc[b:]


def supplement(doc):
    for head in DUP_PROOFS:
        doc = _cut_paragraph(doc, head)
    # duplicate of Main Figure 1
    a = doc.index(r"\includegraphics[width=\textwidth]{fig_barrier_admissible.pdf}")
    fa = doc.rfind(r"\begin{figure}", 0, a)
    fb = doc.index(r"\end{figure}", a) + len(r"\end{figure}")
    doc = doc[:fa] + doc[fb:]
    doc = doc.replace(r"Figure~\ref{fig:barrier}", r"Main Figure~\ref{M-fig:near-instability}")
    for old, new in SUPP_REPS:
        doc = rep(doc, old, new)
    doc = re.sub(r"\\item \\emph\{DROPITEM\}.*?(?=\n\\item|\n\\end\{itemize\})", "", doc, flags=re.S)
    # the two-group pair, defined in the theorem
    k = doc.index(r"\begin{theorem}[Passive cost]\label{prop:passive}")
    e = doc.index(r"\begin{enumerate}", k)
    doc = doc[:e] + PAIR_DEF + "\n" + doc[e:]
    doc = _kl_rename(doc)
    # non-Gaussian lemma after the passive proof paragraph
    a = doc.index(r"\paragraph{Theorem~\ref{prop:passive}.}")
    b = doc.index(r"\paragraph{", a + 20)
    doc = doc[:b] + NONGAUSS.lstrip("\n") + "\n" + doc[b:]
    doc = _oos_rename(doc)
    # commit hash
    doc = re.sub(r"\s*\(?commit~?\\texttt\{a52ceea\}\)?", "", doc)
    doc = doc.replace("a52ceea", "")
    # bibliography entries no longer cited
    for key in ("niroula2026a", "niroula2026full"):
        assert "{" + key + "}" not in doc[:doc.index(r"\begin{thebibliography}")], key
        doc = re.sub(r"\\bibitem\[[^\]]*\]\{" + key + r"\}.*?(?=\n\s*\\bibitem|\n\s*\\end\{thebibliography\})", "", doc, flags=re.S)
    assert "ef{prop:parametric}" not in doc.replace(r"\ref{prop:parametric}", "")
    return doc
