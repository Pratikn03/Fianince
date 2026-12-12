"""Revision plan of 12 December 2026 (tasks A1 to L4): the last text pass, applied after round15_1212.py to the named and
the anonymous main text, supplement and Technical Appendix.

What it does
  * main text: abstract and opening; Table 1 by action; what tags settle; the value of a verified report for a buyer who
    keeps the price record, with an exhibit on one history; the feasible lag depth beside the oracle one; what a screened
    decision costs. Sections 7.7 and 7.8 (strategic responses, instruments) move to the supplement, proofs unchanged.
  * supplement: the moved section; targets and tags (a proposition with proof); the derivations behind the two exhibits;
    the computable lag depth; what each statement needs; adverse results and the claims they limit.
  * appendix: the compatible set in the proposition on unknown dealer primitives now requires the observed root to be the
    largest one; its proof; the deferral experiment.

Numbers printed here are formatted from the result files named in each block, so a changed result changes the text.
References to the moved statements are rewritten in all three documents by moved_refs().
"""
import json
import re
from pathlib import Path

from round15_1212 import EVIDENCE_END, EVIDENCE_START, _apply, _row_after, between, sub, to_supplement

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DR = ROOT / 'validation/paper1/decision_revision'
MOVED_KEYS = ('n:relabelmain', 'n:crowding', 'n:instruments', 'sec:strategic', 'sec:realinstruments')
STRATEGY_START = '% statements moved from main Sections 7.7 and 7.8 (plan 16): start'
STRATEGY_END = '% statements moved from main Sections 7.7 and 7.8 (plan 16): end'
_MOVED = {}


def load(name, folder=DR):
    return json.loads((folder / name).read_text())


def grp(n):
    """1234567 -> 1{,}234{,}567."""
    return f'{n:,}'.replace(',', '{,}')


def sig(x, digits=6, signed=False):
    t = f'{abs(x):.{digits}f}'
    return (r'$-' if x < 0 else '$+' if signed else '$') + t + '$'


# ------------------------------------------------------------------------------------------------ references ---
def moved_refs(t, doc):
    """Main-text statements that now stand in the supplement: M-label -> label (supplement) or S-label (appendix), and in
    the main text label -> S-label."""
    pre = {'main': '', 'supp': 'M-', 'tech': 'M-'}[doc]
    new = {'main': 'S-', 'supp': '', 'tech': 'S-'}[doc]
    keys = '|'.join(map(re.escape, MOVED_KEYS))
    if doc != 'main':
        t = re.sub(r'Main(?:-text)? ((?:Theorem|Proposition|Section|Thm\.|Prop\.)~\\ref\{)M-(' + keys + r')\}',
                   lambda m: f'{m.group(1)}{new}{m.group(2)}}}', t)
    return re.sub(r'(\\ref\{)' + pre + '(' + keys + r')\}', lambda m: f'{m.group(1)}{new}{m.group(2)}}}', t)


# ------------------------------------------------------------------------------------------------- main text ---
ABSTRACT = r"""\begin{abstract}
\noindent
Can a supervisor evaluate a market-wide trading restriction while a targeted halt stays unresolved? We study markets where algorithmic orders respond with a positive sign to past pricing errors; rules that target holdings are outside the analysis. At fixed impact, with known persistence and a bound on trading memory, the effect of a uniform cut depends on one aggregate budget, which a stationary record of pricing errors estimates at a rate independent of how close the trading groups are. Two populations with nearly identical price histories can still fall on opposite sides of a prudential ceiling after a class halt: telling them apart can take of order $(\Delta\eta)^{-(4K-2)}$ observations for $K$ groups within half-width $\Delta\eta$. Verified class flows remove this cost for class weights at fixed accuracy, but a halt defined by a memory cutoff needs ever finer classification as memories approach the cutoff. When dealers reprice inventory, the effect of a cut depends on the equilibrium branch; on the principal branch with known dealer primitives raw returns suffice asymptotically, but in our example they carry thousands of times less information than pricing errors. In a two-market example, two verified class-flow reports leave the optimal action unchanged on their own but lower expected loss after fees when combined with pricing errors.
"""

OPENING = r"""\section{Introduction}

An exchange suspects that algorithmic trading amplifies price movements. It can reduce every desk's feedback or stop a designated class. Which action meets a prudential ceiling, and what must it know before it acts?

Take two markets (Figure~\ref{fig:intervention}). In each, two groups of algorithms trade on past pricing errors, and a feedback budget of $0.5007$ in one and $0.5006$ in the other says how strongly the market amplifies a shock. The ceiling is $0.375$. Cutting everyone's feedback to one third brings both budgets to $0.367$. Halting the largest group leaves $0.395$ in the first market, which breaches the ceiling, and $0.345$ in the second, which meets it. The price histories are nearly the same.

A \emph{price record} in this paper is a history of pricing errors, measured against an observed fundamental such as a fund's net asset value, unless we say that only returns are seen. At fixed impact and with known persistence, such a record settles the common cut, because the cut acts on one scalar, the budget. It leaves the halt open, because the halt acts on one group, and prices show only the groups' sum. Suppose two algorithms of equal size have memory rates $0.49$ and $0.51$ ($\Delta\eta = 0.01$). Aggregate order flow blends them to match a single group at $0.50$ to first order, leaving a second-moment gap of order $(\Delta\eta)^2$ that requires of order $(\Delta\eta)^{-4}$ noisy observations to detect (two groups against one; two two-group populations that also match the second moment differ at order $(\Delta\eta)^3$ and require of order $(\Delta\eta)^{-6}$). In general, two $K$-group populations matched through moment $2K - 2$ differ at order $(\Delta\eta)^{2K-1}$ and require of order $(\Delta\eta)^{-(4K-2)}$ observations. Panel~B of the figure shows this cost for our two markets in an idealized benchmark of repeated noisy price responses (Theorem~\ref{n:cost}(ii)); the repetitions are not trading days. When dealers reprice inventory, the common cut too needs more than the budget: the shape of the aggregate response.

Does it then pay to buy verified information on who trades? Only if the report can change the action, and by more than its fee. The supervisor buys a report to improve a decision that it can already make from prices. We distinguish buying an additional record from giving up the initial one: at the same fee the two contracts can lead to opposite decisions. We then show that reports can be valuable on the very history that generated the prices. In our example two reports on one class, read together with a price history of $1{,}000$ dates, are worth a positive fee, while without the prices the same two reports would never change the decision and be worth nothing (Section~\ref{sec:fee}). A targeted action also needs an operational link between a group and the accounts to be stopped.

Two episodes show the same division. On 6 May 2010 prices recorded the fall in U.S. equity index futures within minutes, while reconstructing the event took a classification of more than $15{,}000$ trading accounts (CFTC and SEC, 2010; Kirilenko et al., 2017); the joint staff report on the Treasury market of 15 October 2014 likewise used non-public data that identified participants (U.S. Department of the Treasury et al., 2015). Neither episode tests the model.

"""

CONTRIB_OLD = r"Verified class tags (under common impact) or an ex post pilot remove the penalty (Theorems~\ref{n:separation}(iv) and~\ref{n:pilot}), but tags lose their value under cheap relabeling unless false labels are fined, and a fixed untagged test invites crowding (Proposition~\ref{n:relabelmain}; Theorem~\ref{n:crowding}). Section~\ref{sec:realinstruments} maps these cases to venues: omnibus accounts and off-exchange pools without consolidated audit trails, and decentralized exchanges with relabeled sub-accounts. An exit tax or a binding cap, unlike a smooth charge, again needs composition (Theorem~\ref{n:instruments}). A verified record is worth its fee only when it can change the preferred action, and the fee worth paying falls as prices accumulate (Proposition~\ref{n:fee})."
CONTRIB_NEW = r"Verified class tags (under common impact) remove the penalty for the weights and contributions of classes at fixed accuracy, and an ex post pilot removes it for the effect of a restriction (Theorems~\ref{n:separation}(iv) and~\ref{n:pilot}; Proposition~\ref{S-prop:tagtargets}); a rule that halts memories below a cutoff can still need order $(\Delta\eta)^{-2}$ tagged records. A verified report is worth its fee only when it can change the preferred action, and its value to a supervisor that keeps the price record is never negative (Proposition~\ref{n:fee}). Tags lose their value under cheap relabeling unless false labels are fined, a fixed untagged test invites crowding, and an exit tax or a binding cap, unlike a smooth charge, again needs composition when the reduction is wanted to accuracy of order $\Delta\eta$ (Section~\ref{sec:respond}, which also names venues without verified tags: omnibus accounts, off-exchange pools and decentralized exchanges with relabeled sub-accounts)."

ROW_OLD_START = r"Class halt, fixed impact & class weights \& memories &"
ROW_OLD_END = r"Composition & merged measure"
ROWS_TARGET = r"""Halt of a named class, fixed impact & its contribution $\kappa w_i/(1-r_i)$; the accounts of the class & \emph{Sample req.:} $(\Delta\eta)^{-(4K-2)}$ (Thm.~\ref{n:separation}(ii)) & spacing-free at fixed accuracy from verified tags, for known common $\kappa$ and memories bounded below one (Prop.~\ref{S-prop:tagtargets}(i)); near-parametric via pilot (Thm.~\ref{n:pilot}(ii)) \\
Halt of the largest class & contributions and their ranking; the accounts & the same (Prop.~\ref{n:target}(ii)) & as above when the ranking has a fixed gap; a tie needs a stated rule (Prop.~\ref{S-prop:tagtargets}(ii)) \\
Halt below a memory cutoff & the side of the cutoff on which each memory lies & the same (Prop.~\ref{n:target}(iii)) & $(\Delta\eta)^{-2}$ when a memory lies within order $\Delta\eta$ of the cutoff (Prop.~\ref{S-prop:tagtargets}(iii)), unless membership is verified directly \\
"""
ROW_FEE_OLD = r"Paying for a record & preferred action in each market & the fee worth paying falls to zero as the record lengthens (Prop.~\ref{n:fee}) & worth zero when one action is best in both markets (Prop.~\ref{n:fee}) \\"
ROW_FEE_NEW = r"Buying a verified report & preferred action in each market & kept with the report, so its value is never negative; at most the risk that prices leave (Prop.~\ref{n:fee}) & worth zero when one action is best in both markets (Prop.~\ref{n:fee}) \\"

TAG_OLD = r"and common-impact tags settle weights at $O(1)$ as $\Delta\eta \to 0$ (class-specific impacts break this at tied memories: Proposition~\ref{T-prop:hetimpact}(v))."
TAG_NEW = r"""and common-impact tags settle weights at $O(1)$ as $\Delta\eta \to 0$ (class-specific impacts break this at tied memories: Proposition~\ref{T-prop:hetimpact}(v)).

\paragraph{What tags settle depends on the target.} Verified class flows remove the spacing penalty for class weights at fixed accuracy under common impact. Whether they settle a halt depends on what defines the halted group (Proposition~\ref{S-prop:tagtargets}). For a \emph{named} class the supervisor needs the contribution $\kappa w_i/(1 - r_i)$, and with memories bounded below one an error of fixed size in the memory moves it by a fixed multiple of that size, so a number of records free of the spacing suffices. For the \emph{largest} class the ranking must also be settled: at a tie there is no unique target, but halting either class leaves the same budget, and with a near tie nearly the same. For a \emph{memory cutoff} the classification itself is the decision. Take two classes of weight $0.10$, one with memory $0.50 + 0.75\Delta$ and the other at $0.50 - 0.50\Delta$ in one market and $0.50 + 0.50\Delta$ in the other ($a = 0.30$, $\kappa = 0.50$, $\Delta = \Delta\eta$), and halt every memory below $0.50$. The budget after the rule tends to $0.40$ in the first market and $0.50$ in the second, on either side of a ceiling of $0.45$, while every tagged record moves only by order $\Delta$. A $5\%$ test needs @@COUNTS@@ tagged resets at $\Delta = 0.05$, $0.025$, $0.0125$ and $0.00625$: order $\Delta^{-2}$, far below the price record's $\Delta^{-6}$ but not free of the spacing. A verified account map fixes who can be halted; it does not say how the class trades."""

RESPOND = r"""\subsection{When traders respond, and other instruments}\label{sec:respond}

Two responses limit what records deliver. Traders who can route orders through other accounts erode class tags, whose value tends to zero with the cost of relabeling; an owner-linked audit trail, or fines that cover the routing gain, restore it (Propositions~\ref{S-n:relabelmain} and~\ref{T-prop:auditfine}). An untagged group that fears detection moves toward its neighbor, so a fixed test on prices stops working as records lengthen; a verified tag whose inquiry does not depend on the group's behavior does not have this effect (Theorem~\ref{S-n:crowding}). Without tags, scaling everyone is the minimax policy over labelings (Theorem~\ref{S-n:minimax}).

Other instruments change what the supervisor must learn. A small quadratic charge acts like a uniform cut: prices alone give its effect at the parametric rate. An exit tax or a binding cap puts a kink in how the reduction varies with memory. There are then pairs of populations near the kink, hard to tell apart in prices, whose budget reductions differ by order $\Delta\eta$ (Theorem~\ref{S-n:instruments}). The requirement $(\Delta\eta)^{-(4K-2)}$ concerns that small difference, and for a cap also the event that it binds. It is not a claim that a reduction wanted to a fixed absolute accuracy is hard to learn. The instruments are levied on changes of exposure, whereas the baseline rule sends a flow set by the level of the signal, so the result maps scales and does not derive a new price recursion.

Section~\ref{S-sec:responses} of the Online Supplement states these results and maps them to venues: omnibus accounts and off-exchange pools without consolidated audit trails, and decentralized exchanges with relabeled sub-accounts, where tags come closest to worthless.

"""


def fee_block():
    r = load('purchase.json')
    sh = load('same_history.json')
    rows = []
    names = {2: '$2$', 100000: '$10^5$', 1000000: '$10^6$', 2026833: r'$2.03 \times 10^6$', 2341065: r'$2.34 \times 10^6$',
             3000000: r'$3 \times 10^6$'}
    for x in r['contracts']:
        small = 'none' if abs(x['replace_P']) < 5e-7 else sig(x['replace_P'])
        rows.append(f"{names[x['price_responses']]} & {sig(x['risk_P'])} & {sig(x['keep_P_add_V'])} & {small} \\\\")
    m = r['at_one_million']
    c5 = next(x for x in m['correlation'] if x['correlation'] == 0.5)['keep_P_add_V']
    top = r['largest_added_value']
    hist = []
    for x in sh['rows']:
        net = x['gross_gain_at_least'] - 0.003
        hist.append(f"${x['tau']:g}$ & ${x['affinity']:.4f}$ & {sig(_up(x['joint_risk_at_most']))} & "
                    f"{sig(_down(x['gross_gain_at_least'])) if x['gross_gain_at_least'] else '$0$'} & "
                    f"{'gain of at least ' + sig(_down(net)) if net > 0 else 'not settled by the bound'} \\\\")
    lab = {x['error_rate']: x for x in sh['label_errors']}
    one = sh['variants']['one report (date T)']
    ratio, need = (sh['reports_without_prices'][1][k] for k in ('largest_density_ratio', 'ratio_needed_to_change_the_action'))
    return (r"""\subsection{What a verified report adds}\label{sec:fee}

A record has value for a decision only if it can change the preferred action. The calculation is the standard Bayes value of an experiment (Blackwell, 1953); we write it for the ceiling problem because it shows when the separation above matters. The letters of this subsection are local.

\emph{Timeline.} (1)~The supervisor holds a price record $\mathcal E_P$, which is public and stays with it. It can apply a common throttle $\mathsf U$ or a halt $\mathsf H$ of one designated class whose accounts are already known. (2)~A supplier offers a verified report $\mathcal E_V$ on one class's orders at a fee $\psi \ge 0$ that covers access, verification and delay. In the main case the supervisor commits before it reads the prices. (3)~It reads both records and acts. The reports exist already; a buyer that had to generate them by trading would bear execution, capital and reset costs on top.

There are two possible markets, $i \in \{0, 1\}$, with equal prior probability. Let $\ell_i(\cdot)$ be the loss from an action in market $i$: the opportunity cost of the feedback it removes plus a penalty if the budget stays above the ceiling. Suppose the throttle is better in market~0 and the halt in market~1, with $b_0 = \ell_0(\mathsf H) - \ell_0(\mathsf U) > 0$ and $b_1 = \ell_1(\mathsf U) - \ell_1(\mathsf H) > 0$. For a record $\mathcal E$ with densities $f_0, f_1$ in the two markets relative to a common measure $\lambda$, put
\[
  \mathcal R(\mathcal E) = \tfrac12\int\min\{b_0 f_0,\ b_1 f_1\}\,d\lambda, \qquad \underline b = \min(b_0, b_1).
\]

\begin{proposition}[Value of a verified report under a ceiling]\label{n:fee}
In this setting:
\begin{enumerate}
  \item[(i)] \emph{Risk.} $\mathcal R(\mathcal E)$ is the least expected excess loss over the better action in each market, randomized rules included.
  \item[(ii)] \emph{The price record is kept.} The report is worth $\mathcal R(\mathcal E_P) - \mathcal R(\mathcal E_P, \mathcal E_V)$, whatever the dependence between the two records, and
  \[
    0 \le \mathcal R(\mathcal E_P) - \mathcal R(\mathcal E_P, \mathcal E_V) \le \mathcal R(\mathcal E_P) \le \tfrac12\underline b .
  \]
  Buying lowers expected loss exactly when $\psi$ is below this value. It does so whenever $\psi + \bar{\mathcal R} < \tfrac12\underline b\,(1 - \mathrm{TV})$ for some upper bound $\bar{\mathcal R}$ on $\mathcal R(\mathcal E_P, \mathcal E_V)$, for example $\mathcal R(\mathcal E_V)$, with $\mathrm{TV}$ the total variation distance of the two price laws. No fee of $\underline b/2$ or more is worth paying.
  \item[(iii)] \emph{The price record is given up.} If the report replaces the prices, the change is $\mathcal R(\mathcal E_P) - \mathcal R(\mathcal E_V)$, which can be negative.
  \item[(iv)] \emph{Buying after reading the prices.} Let $p$ be the probability of market~1 given the prices and $r(p) = \min\{(1-p)b_0,\ p b_1\}$. The report is then worth $g = r(p) - \mathbb E[r(p') \mid \mathcal E_P] \ge 0$, with $p'$ the probability after the report, and is bought when $g > \psi$. If waiting is free the expected gain is $\mathbb E\max\{g - \psi, 0\}$, at least that of committing in advance.
  \item[(v)] \emph{No value.} If instead exactly one of $b_0 > 0$ and $b_1 > 0$ fails, one action is at least as good in both markets and every record is worth zero.
\end{enumerate}
\end{proposition}
\begin{proof}
(i)~Subtract the smaller loss in each market. A rule that takes $\mathsf H$ with probability $\delta$ contributes $\tfrac12\{\delta b_0f_0 + (1-\delta) b_1f_1\}$ at each point, smallest when it takes the action with the smaller of $b_0f_0$ and $b_1f_1$. (ii)~A rule that ignores the report attains $\mathcal R(\mathcal E_P)$ with both records, and one that ignores every record attains $\underline b/2$. For the sufficient condition, $\int\min(f_0, f_1) = 1 - \mathrm{TV}$ gives $\mathcal R(\mathcal E_P) \ge \tfrac12\underline b(1 - \mathrm{TV})$. (iii) is the definition. (iv)~Given the prices the problem is that of~(i) with prior $p$, and $\mathbb E[p' \mid \mathcal E_P] = p$; $r$ is concave, so $g \ge 0$ by Jensen's inequality. Averaging $g$ over the prices gives the value in~(ii), and $\max(g - \psi, 0)$ is at least $g - \psi$ and at least zero. (v)~If $b_0 \le 0 < b_1$, $\mathsf H$ is at least as good in both markets; if $b_1 \le 0 < b_0$, $\mathsf U$ is. In either case the constant rule attains the smaller loss in each market. Its excess loss is zero, and no observation can improve on it. (The formula in~(i) is for positive gaps and is not used here.)
\end{proof}

\paragraph{When reports are worth nothing.} Suppose that every unit of feedback costs the same, that one common cut meets the ceiling in both markets, and that no halt that complies removes less. Then records are worth nothing if a breach is expensive enough: in each market where the halt breaches, the penalty must cover the opportunity cost that the halt saves relative to the cut. With a smaller penalty the conclusion fails. At a budget of $0.50$ and a ceiling of $0.375$, a cut costs $0.125$; halts that remove $0.11$ in one market and $0.15$ in the other cost $0.12$ and $0.15$ at a penalty of $0.01$, and knowing the market is worth $0.0025$. Records also matter when the halted class is cheap to stop. In market~1 of Figure~\ref{fig:intervention} the halt beats an exactly calibrated cut if the class's unit cost is below $0.81$ of the feedback-weighted average, and the throttle to one third used there if it is below $0.86$.

\paragraph{The same reports under two contracts.} Take the two markets of Figure~\ref{fig:intervention}, the throttle to one third, a breach penalty of $0.10$, and unit costs $1$ and $0.40$ for the classes in order of memory (illustrative values). The losses from $(\mathsf U, \mathsf H)$ are $(0.0913, 0.1425)$ in market~0 and $(0.0717, 0.0621)$ in market~1. Table~\ref{tab:fee} compares two verified reports of a class's contribution, whose errors are independent of the price responses, under the two contracts. At $10^6$ price responses and a fee of $0.0018$, giving up the prices loses """ + sig(-m['net_replace']) + r""" while adding the reports to them gains """ + sig(m['net_keep']) + r"""; a supervisor that first reads the prices buys with probability $""" + f"{m['optional']['purchase_probability']:.2f}" + r"""$ and gains """ + sig(m['optional']['net_gain']) + r""". The value of the added reports is not monotone in the price record: it is largest, """ + f"${top['value']:.5f}$" + r""", near $""" + f"{top['price_responses'] / 1e4:.1f}" + r""" \times 10^4$ responses. It tends to zero as prices settle the question but is zero at no finite length. Dependence matters too. With a correlation of $0.5$ between the two normalized scores the reports add $""" + f"{c5:.4f}" + r"""$ at $10^6$ responses, less than the fee.

\begin{table}[!htbp]
\centering\footnotesize
\caption{What two verified reports are worth before the fee, by contract, in the example of Figure~\ref{fig:intervention} (model loss units; price responses are independent resets, not trading days; ``none'' is a change smaller than $10^{-6}$). The report's own risk is """ + sig(r['contracts'][0]['risk_V']) + r""".}\label{tab:fee}
\begin{tabular}{@{}lccc@{}}
\toprule
Price responses & Risk with prices alone & Prices kept, reports added & Prices given up for reports\\
\midrule
""" + '\n'.join(rows) + r"""
\bottomrule
\end{tabular}
\end{table}

\paragraph{Two reports on one history.} Resets are an idealization. Now let the public record be $1{,}000$ consecutive pricing errors from one stationary path with unit news variance, and let the reports be the low-memory class's orders at the last two dates, observed with independent noise of standard deviation $\tau$. The class to be halted is the other one, whose accounts are known; the reported class is informative because it carries half of the total trading weight in market~0 and a quarter in market~1. Reports and prices share every shock. The divergence of the two price laws is """ + _sci(sh['price_KL']) + r""", so by~(ii) the risk with prices alone is at least """ + sig(_down(sh['price_risk_at_least'])) + r""", almost that of having no record (""" + sig(sh['no_record_risk']) + r"""). For the joint risk we use six variables, four recent pricing errors and the two reports, and the bound $\min(b_0f_0, b_1f_1) \le \sqrt{b_0f_0 \cdot b_1f_1}$ (Section~\ref{S-app:revisiondecision}). Table~\ref{tab:history} gives the result. At $\tau = 0.01$ and a fee of $0.003$ buying lowers expected loss by at least """ + sig(_down(sh['rows'][1]['gross_gain_at_least'] - 0.003)) + r"""; a fee of $0.005$ exceeds the risk of having no record at all and is never worth paying. The value comes entirely from reading the two records together. Without prices the same two reports are worth nothing: the density ratio $f_1/f_0$ of two reports never exceeds $""" + f"{ratio:.2f}" + r"""$, below the $b_0/b_1 = """ + f"{need:.2f}" + r"""$ at which the halt becomes the better action, so the supervisor throttles whatever they say. One report instead of two gives at least $""" + f"{_down(one['gross_gain_at_least'], 4):.4f}" + r"""$, and a $5\%$ chance that the label is wrong at least $""" + f"{_down(lab[0.05]['gross_gain_at_least'], 4):.4f}" + r"""$. These are bounds on expected loss across histories in a constructed example. They are not savings measured in a market.

\begin{table}[!htbp]
\centering\footnotesize
\caption{Two verified reports on the path that produced the prices: bounds on their value ($1{,}000$ stationary pricing errors, reports at the last two dates, equal priors). The risk bound is rounded up and the value bound down. ``Not settled'' means that the lower bound is below the fee, not that the report is not worth buying.}\label{tab:history}
\begin{tabular}{@{}lcccl@{}}
\toprule
Reporting noise $\tau$ & Affinity & Joint risk at most & Value at least & At a fee of $0.003$\\
\midrule
""" + '\n'.join(hist) + r"""
\bottomrule
\end{tabular}
\end{table}

By Theorem~\ref{n:cost} the length at which prices settle the halt grows as $(\Delta\eta)^{-(4K-2)}$, so verified reports matter where composition is expensive to learn from prices. The examples take the class assignment as credible; Section~\ref{T-app:enforcement} studies the incentive to change it.

""")


def _up(x, k=6):
    import math
    return math.ceil(x * 10 ** k - 1e-9) / 10 ** k


def _down(x, k=6):
    import math
    return math.floor(x * 10 ** k + 1e-9) / 10 ** k


def _sci(x, d=2):
    a, b = f'{x:.{d}e}'.split('e')
    return rf'${a} \times 10^{{{int(b)}}}$'


def deferral_block():
    J = load('deferral.json')
    rows = []
    for x in J['archived']:
        rows.append(f"${x['ceiling']:.2f}$ & " + ' & '.join(f'${v:.3f}$' for v in (
            x['always_half'], x['always_third'], x['S12_known_a']['mean_loss'], x['S12_fitted_a']['mean_loss'], x['joint_fit']['mean_loss'])) + r' \\')
    mid, mid2 = J['archived'][1], J['second'][1]
    g, g2 = (v['S12_fitted_a']['against']['always_half'] for v in (mid, mid2))
    f, f2 = mid['S12_fitted_a'], mid2['S12_fitted_a']
    av = J['average_over_ceilings']['second']
    ds = load('deferral_designs.json')['samples']
    S = J['sensitivity']
    cells = {(c['rule'], c['ceiling']): c for c in J['matched']['cells']}
    lo = cells['S12_fitted_a', 'lower']
    return (r"""\subsection{What a screened decision costs}\label{sec:deferral}

Section~\ref{sec:separation} lets a supervisor withhold a decision when its interval straddles the ceiling. Withholding is not free, and it does not repair a poor input. In an exploratory simulation, $800$ records of $20{,}000$ pricing errors from two-group economies (spacings $0.2$ to $0.025$, $a = 0.2$) give three estimates of the budget after feedback is halved. With the true $a$ no estimate misses by more than $0.02$. With $a$ estimated from the same record and the same estimate of $S$, """ + str(J['matched']['large_errors'][1]) + r""" do, and with a joint two-group fit """ + str(J['matched']['large_errors'][2]) + r""". A band of $0.02$ around the ceiling does not remove the errors: with a ceiling $0.02$ below the truth, the rule with estimated $a$ defers """ + str(lo['deferred']) + r""" times and is wrong in """ + str(lo['wrong_released']) + r""" of the """ + str(lo['issued']) + r""" decisions it issues ($""" + f"{100 * lo['share_of_issued']:.1f}" + r"""\%$; Section~\ref{T-app:primitives} gives every cell).

Table~\ref{tab:deferral} puts losses on these decisions at fixed ceilings. The supervisor halves feedback if the estimate is more than $0.02$ below the ceiling, cuts it to one third if it is more than $0.02$ above, and otherwise, at the edges included, waits at a cost of $0.01$ and then cuts to one third. The loss is the feedback removed plus $0.25$ if the budget stays above the ceiling. At the middle ceiling the rule with estimated $a$ costs """ + f"${g['difference']:.3f}$" + r""" more than always halving (paired standard error """ + f"${g['se']:.3f}$" + r"""; """ + f"${g2['difference']:.3f}$, ${g2['se']:.3f}$" + r""" in $1{,}600$ new records), with """ + f"${f['false_compliance']}$" + r""" false clearances and """ + f"${f['false_breach']}$" + r""" false breaches; it defers """ + f"${f['deferred']}$" + r""" times. At each ceiling one fixed action does better than every rule that uses the data, but which one depends on the side of the ceiling on which the market lies. Averaged over the three ceilings the order reverses: in the new records the rule with estimated $a$ costs """ + f"${av['S12_fitted_a']:.3f}$" + r""", against """ + f"${av['always_half']:.3f}$ and ${av['always_third']:.3f}$" + r""" for the fixed actions, though it stays ahead of both in only """ + str(S['averaged_over_ceilings']['beats_both']['S12_fitted_a']) + " of " + str(S['averaged_over_ceilings']['number']) + r""" settings of the costs, the band and the true persistence. Across """ + str(S['number_of_cells']) + r""" combinations of ceiling, delay cost, penalty, band and true persistence, the rule beats both fixed actions in """ + str(S['cells_where_the_rule_beats_both_fixed_actions']['S12_fitted_a']) + r""". We therefore claim no general gain from waiting. The costs are illustrative, and the simulation is not a test on market data.

\begin{table}[!htbp]
\centering\footnotesize
\caption{Mean loss of fixed and data-dependent decisions at three ceilings ($800$ simulated records, equal weight on four spacings; exploratory; loss units of this exercise only). ``Known $a$'' and ``estimated $a$'' use the same twelve-coefficient estimate of $S$.}\label{tab:deferral}
\begin{tabular}{@{}lccccc@{}}
\toprule
Ceiling & Always halve & Always cut to $1/3$ & Known $a$ & Estimated $a$ & Joint fit\\
\midrule
""" + '\n'.join(rows) + r"""
\bottomrule
\end{tabular}
\end{table}

Two simpler rules, chosen after these results were read, put the averages in perspective. Waiting buys no information here, so the same rule acting at once saves the delay cost on every deferral: """ + f"${ds['archived']['by_ceiling'][1]['saving_without_delay']:.4f}$" + r""" on average at the middle ceiling, which still leaves it behind always halving. A rule that looks only at the announced ceiling, one third below $0.50$ and one half otherwise, uses no record at all and costs """ + f"${ds['second']['mean']['ceiling_only']:.3f}$" + r""" on average over the three ceilings in the new records, against """ + f"${ds['second']['mean']['S12_fitted_a']:.3f}$" + r""" for the rule with estimated $a$ and """ + f"${ds['second']['mean']['immediate']:.3f}$" + r""" without its wait. These exploratory comparisons isolate the cost of a conservative screen (Section~\ref{T-app:primitives}).

""")


def lag_numbers():
    J = load('feasible_lag_choice_1212_results.json', ROOT / 'ceiling_suite/p1_theory')
    last = next(r for r in J['rows'] if r['T'] == 32000000)
    return J, last['arms']


def lag_row():
    _, a = lag_numbers()

    def cell(x):
        return f"${x['n_no_fallback'] / 2:g}\\%$ of runs"
    return (r"Lag depth computable from declared bounds (returns) & not needed & At $32$ million, with bounds equal to their true values: a root in "
            + cell(a['sharp']) + r" at depth $" + str(a['sharp']['Lprime']) + r"$ and in " + cell(a['simple']) + r" at the simpler bound's depth $"
            + grp(a['simple']['Lprime']) + r"$, against $77\%$ at the oracle depth $" + str(a['oracle']['Lprime'])
            + r"$; all-run medians $" + f"{a['sharp']['median_with_fallback']:.3f}" + r"$ and $" + f"{a['simple']['median_with_fallback']:.3f}"
            + r"$ (Section~\ref{S-sec:exactrate})\\")


def lag_paragraph():
    J, _ = lag_numbers()
    i, R, D = J['inputs'], J['radius_R0'], J['depths']
    by = {r['T']: r['arms'] for r in J['rows']}
    lines = []
    for T in (500000, 2000000, 8000000, 32000000):
        a = by[T]
        name = r'$500{,}000$' if T == 500000 else f'${T // 1000000}$ million'
        lines.append(f"{name} & " + ' & '.join(
            f"${grp(a[n]['Lprime'])}$: ${a[n]['n_no_fallback'] / 2:g}\\%$, ${a[n]['median_with_fallback']:.3f}$" for n in ('oracle', 'sharp', 'simple')) + r' \\')
    s = J['sensitivity_to_declared_bounds']
    return (r"""\paragraph{A lag depth the supervisor can compute.} The depth above uses the true radius $\rho$. The proof of Main Theorem~\ref{M-n:exactrate}(i) only needs some $R_0 > 1$ with $\Phi(R_0) \le 1 - \mathfrak m/2$, and declared bounds give one. With $\phi_0 \le 1$, $\phi_j \le C\bar r^j$ for $j \ge 1$, $C = \bar W(1 - \bar a)/(2A\sigma_\xi^2\mu)$ and $\sum_j\phi_j \le 1 - \mathfrak m$, two choices are explicit. \emph{Simple.} Put $R_1 = (1 + 1/\bar r)/2$ and $M = 1 + C\{(1 - \bar rR_1)^{-2} - 1\}$. Since $\sum_{j\ge1}(j+1)z^j = (1-z)^{-2} - 1$, $\Phi' \le M$ on $[1, R_1]$, so $R_0 = 1 + \min\{R_1 - 1, \mathfrak m/(2M)\}$ works. \emph{Sharp.} Among all sequences that satisfy the bounds, $\sum_j\phi_jR^{j+1}$ is largest when the total $1 - \mathfrak m$ sits on the highest lags that the caps $C\bar r^j$ allow, because $R^{j+1}$ increases in $j$. Take $R_0$ as the largest $R$ at which that maximum is at most $1 - \mathfrak m/2$. In both cases $L = \lceil\log T/(2\log(1/\bar r))\rceil$ and $L' = \max\{L + 1, \lceil\log T/(2\log R_0)\rceil\}$, so $R_0^{-L'} \le T^{-1/2}$; if $L' \ge T$ the method is not available at that length.

We reran the returns arm of Main Table~\ref{M-tab:returnsvserrors} on the same draws with both depths (post hoc, \nolinkurl{feasible_lag_choice_1212.py}), declaring the bounds at their true values ($\bar r = """ + f"{i['rbar']:.3f}$, $\\bar W = {i['Wbar']:.1f}$, $\\mathfrak m = {i['margin']:.3f}$, $\\mu = 0.2$, $C = {i['C']:.2f}" + r"""$), the most favorable declaration. The radii are $R_0 = """ + f"{R['simple']:.4f}$ and ${R['sharp']:.4f}$, against ${R['oracle']:.3f}" + r"""$ for the oracle. Table~\ref{tab:lagdepth} gives the result: longer lags multiply the sampling error of the double sum, and even at $32$ million returns most records give no root. Looser declarations are worse: doubling $\bar W$ raises the $32$-million depths to $""" + f"{s[2]['sharp']['depth_32_million']}$ and ${grp(s[2]['simple']['depth_32_million'])}$, and halving $\\mathfrak m$ to ${s[1]['sharp']['depth_32_million']}$ and ${grp(s[1]['simple']['depth_32_million'])}" + r"""$. Main Theorem~\ref{M-n:exactrate}(i) is a statement about large $T$ with constants that depend on these bounds. It does not say that $32$ million returns are large.

\begin{table}[!htbp]
\centering\footnotesize
\caption{Returns estimator at three lag depths on the same $200$ records per length. Each cell gives the depth $L'$, the share of records in which a root is found, and the median absolute error over all records with the fallback's error ($0.088$) counted.}\label{tab:lagdepth}
\begin{tabular}{@{}lccc@{}}
\toprule
Returns & True radius (oracle) & Declared bounds, sharp & Declared bounds, simple\\
\midrule
""" + '\n'.join(lines) + r"""
\bottomrule
\end{tabular}
\end{table}

""")


def literature(doc):
    return [('I4 ' + e['id'], e['old'], e['new']) for e in json.loads((HERE / 'literature_plan16_1212.json').read_text())['edits'] if e['doc'] == doc]


def main_edits():
    counts = [x['resets_for_5_percent'] for x in load('targets_and_roots.json')['cutoff']]
    text = ', '.join(f'${grp(c)}$' for c in counts[:-1]) + f' and ${grp(counts[-1])}$'
    return [
        ('I2', CONTRIB_OLD, CONTRIB_NEW),
        ('B', ROW_FEE_OLD, ROW_FEE_NEW),
        ('D', TAG_OLD, TAG_NEW.replace('@@COUNTS@@', text)),
        ('E', r"the post-cut budget depends on the dealer primitives only through $\bar a$ and $\sigma_F/\sigma_e$ and increases in both, so that law alone gives an upper bound (Proposition~\ref{T-prop:primitives}).",
         r"the post-cut budget depends on the dealer primitives only through $\bar a$ and $\sigma_F/\sigma_e$. Among the pairs for which the observed root is the largest one it increases in both, so that law alone gives an upper bound (Proposition~\ref{T-prop:primitives}); pairs that satisfy the sign and range conditions but put the observed root on the lower branch must be excluded first."),
        ('F4', r"Record for median error $0.01$ & $500$--$1{,}000$ obs.\ ($0.011$ at $500$; $0.0070$ at $1{,}000$): at most $2.6$ days of 1-minute prices or $4.0$ years of daily prices & Not reached at $32$ million ($326$ years of 1-minute prices; $23\%$ of runs without a root); extrapolating the conditional median: $2.2\times 10^8$--$6.7\times 10^8$ ($2{,}300$--$6{,}800$ years, computed before rounding)\\",
         r"Record for median error $0.01$ & $500$--$1{,}000$ observations ($0.011$ at $500$; $0.0070$ at $1{,}000$) & Not reached at $32$ million\\" + '\n' + lag_row()),
        ('F4', r" Calendar times map one period to one minute (390 per day, 252 days per year) or to one day. The last row extrapolates the conditional medians at $32$ million under the exponents $\gamma(\bar r+\mu)/2$ and $h(D_\theta)/2$, alongside the $23\%$ failure rate.}",
         r" The returns columns use the true closed-loop radius to set the lag depth, an oracle choice; the last row replaces it by depths computed from bounds.}"),
        ('F4', r"while $32$ million returns do not reach $0.01$. Section~\ref{S-sec:exactrate} compares",
         r"while $32$ million returns do not reach $0.01$ even with a lag depth set from the true parameters; with a depth computed from bounds most runs find no root. Section~\ref{S-sec:exactrate} compares"),
        ('H1', r"stock fixed effects with 95\% date-block bootstrap intervals,", r"a later re-extraction has $269{,}967$ price-equation stock-days because it splices suspensions differently, Section~\ref{S-sec:p1t}; stock fixed effects with 95\% date-block bootstrap intervals,"),
        ('B', r"Verified flows are worth a fee only when the preferred action can change.", r"Verified flows settle the contribution of a named class at fixed accuracy, the largest class only when the ranking has a gap, and not the side of a memory cutoff on which a class lies. What a report adds depends on the action, the record that the supervisor keeps and the fee. In our experiment with returns, even favorable declared bounds often leave the procedure without a usable root."),
        ('H4', r"Registered tests that pair an exogenous class restriction with high-frequency owner-linked audit trails remain open.",
         r"The market data here cannot show that feedback of the model's form exists or which way causality runs. That would take linked owners, executed flows by class, an independent fundamental and an exogenous change of policy, in one registered design."),
        ('G', r"\subsection{What market data show}\label{sec:taiwan}", deferral_block() + r"\subsection{What market data show}\label{sec:taiwan}"),
        ('J2', r"confirmed that each depends only on the three standard axioms, and matched every hypothesis and conclusion of the printed statement to a Lean one; the verification note after the theorem and Section~\ref{T-app:thm74audit} list the differences.",
         r"confirmed that each depends only on the three standard axioms, and compared each hypothesis and conclusion of the printed statement with the Lean one that stands for it. The two differ in places, in assumptions, conclusions or the choice of estimator; the verification note after the theorem and Table~\ref{T-tab:thm74audit} say where."),
        ('L3', r"the authors used Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google) to write code",
         r"the authors used Claude (Anthropic; the commit history names the models Opus~5.5 and Fable~5.2), ChatGPT (OpenAI) and Gemini (Google; the versions of these two were not recorded) to write code"),
        ('L3', r"Proposition~\ref{n:fee}, the guard conditions of Theorem~\ref{n:separation}(ii) and Section~\ref{sec:taiwan}; in the Online Supplement Section~\ref{S-sec:evidence}, Table~\ref{S-tab:commonpair} with the text on it, and the changes to Lemma~\ref{S-lem:nongauss}, Theorem~\ref{S-n:minimax} and Proposition~\ref{S-prop:tagged};",
         r"the paragraph on what tags settle, the guard conditions of Theorem~\ref{n:separation}(ii), and Sections~\ref{sec:respond}, \ref{sec:fee} with Proposition~\ref{n:fee}, \ref{sec:deferral} and~\ref{sec:taiwan}; in the Online Supplement Proposition~\ref{S-prop:tagtargets}, the derivations for Section~\ref{sec:fee} in Section~\ref{S-app:revisiondecision}, the computable lag depth in Section~\ref{S-sec:exactrate}, Sections~\ref{S-sec:responses} and~\ref{S-sec:evidence}, Tables~\ref{S-tab:needs}, \ref{S-tab:fiveworks} and~\ref{S-tab:commonpair} with the text on them, and the changes to Lemma~\ref{S-lem:nongauss}, Theorem~\ref{S-n:minimax} and Proposition~\ref{S-prop:tagged};"),
    ] + literature('main')


def _main(s, anon):
    i, j = between(s, r'\begin{abstract}', r'\end{abstract}', 'abstract')
    s = s[:i] + ABSTRACT + s[j:]
    i, j = between(s, r'\section{Introduction}', r'\begin{figure}[!htbp]', 'opening')
    s = s[:i] + OPENING + s[j:]
    s = sub(s, r'\begin{figure}[!htbp]' + '\n' + r'  \centering' + '\n' + r'  \includegraphics[width=.85\linewidth]{fig_intervention_revision.pdf}',
            r'\begin{figure}[!t]' + '\n' + r'  \centering' + '\n' + r'  \includegraphics[width=.85\linewidth]{fig_intervention_revision.pdf}', 'plan16 figure')
    i, j = between(s, ROW_OLD_START, ROW_OLD_END, 'rows')
    s = s[:i] + ROWS_TARGET + s[j:]
    s = _apply(s, main_edits(), anon, 'plan16 main')
    i, j = between(s, r'\subsection{What a verified record is worth}\label{sec:fee}', r'\section{Magnitudes}\label{sec:magnitudes}', 'fee')
    s = s[:i] + fee_block() + s[j:]
    i, j = between(s, r'\subsection{Minimax policy and the strategic limits of tags}', r'\subsection{What a verified report adds}', 'strategy')
    _MOVED[anon] = s[i:j].strip()
    s = s[:i] + RESPOND + s[j:]
    return moved_refs(s, 'main')


def approvals(stems):
    """The approval sentences follow the authors' own records (author_signoff.py); without them the text says they are open."""
    import author_signoff
    now = author_signoff.digest()
    for stem in stems:
        path = HERE / (stem + '.tex')
        path.write_text(author_signoff.printed_text(path.read_text(), now=now))


# ------------------------------------------------------------------------------------------------ supplement ---
TAGTARGETS = r"""
\begin{proposition}[What verified tags settle, by target]\label{prop:tagtargets}
In the reset experiments of Theorem~\ref{thm:discvalue}, let $a$ and a common $\kappa > 0$ be known, weights lie in $[\omega_{\min}, \bar W]$ with $\omega_{\min} > 0$, and memories be at most $\bar r < 1$, with uniformly stable economies. Write $g_i = \kappa w_i/(1 - r_i)$ for the budget contribution of class $i$. The classes' accounts are known. Constants do not depend on how close the memories are.
\begin{enumerate}[label=(\roman*),itemsep=1pt]
\item \emph{A named class.} For any two admissible pairs, $|g - g'| \le \kappa|w - w'|/(1 - \bar r) + \kappa\bar W|r - r'|/(1 - \bar r)^2$. From $N$ tagged records all $g_i$ are estimated within $\epsilon$ with probability at least $1 - \beta$ once $N \ge C\epsilon^{-2}\log(K/\beta)$, and so is the budget after halting a named class when $S$ is estimated within the same order.
\item \emph{The largest class.} If the largest contribution exceeds the second by $\Gamma > 0$, $N \ge C\Gamma^{-2}\log(K/\beta)$ records name it. At a tie the largest contribution does not define a unique target; fix a deterministic rule among tied maximizers. If every $g_i$ is estimated within $\epsilon$, the class with the largest \emph{estimated} contribution contributes at most $2\epsilon$ less than a true maximizer, so halting it leaves a budget at most $2\epsilon$ higher.
\item \emph{A memory cutoff.} Let the rule halt every memory below $c \in (0, \bar r)$. For two classes of equal weight $w$ with memories $(c - \Delta/2,\ c + 3\Delta/4)$ in one economy and $(c + \Delta/2,\ c + 3\Delta/4)$ in the other, all memories are at least $\Delta/2$ from the cutoff, and the budgets after the rule tend to $a + \kappa w/(1 - c)$ and $a + 2\kappa w/(1 - c)$ as $\Delta \to 0$. For a ceiling strictly between them, deciding with both error probabilities at most $1/4$ takes $N \ge c_0\Delta^{-2}$ tagged records, and $C\Delta^{-2}$ suffice for this pair.
\end{enumerate}
\end{proposition}

\begin{proof}
(i)~Write $g - g' = \kappa(w - w')/(1 - r) + \kappa w'\{(1-r)^{-1} - (1-r')^{-1}\}$; the braces equal $(r - r')/\{(1-r)(1-r')\}$. After a unit impulse $\upsilon_0 = \kappa$, class $i$'s first two flows are $f_{i,0} = w_i\upsilon_0$ and $f_{i,1} = w_i(r_i\upsilon_0 + \upsilon_1)$. So $w_i = f_{i,0}/\kappa$ and $r_i = f_{i,1}/f_{i,0} - \upsilon_1/\kappa$. Averages over $N$ records have Gaussian errors of standard deviation at most $\max(\sigma, \sigma_f)N^{-1/2}$; by a union bound the $2K + 1$ averages used are all within $C\{\log(K/\beta)/N\}^{1/2}$ with probability at least $1 - \beta$. Since $f_{i,0} \ge \kappa\omega_{\min}$, the ratio is Lipschitz near the truth, and projecting onto $[\omega_{\min}, \bar W] \times [0, \bar r]$ does not increase the errors. Insert both errors in the first claim. (ii)~With all errors below $\Gamma/2$ the ranking of the top two is correct. Equal contributions can come from different weights and memories ($w = 0.10$, $r = 0.50$ and $w = 0.05$, $r = 0.75$ both give $\kappa w/(1 - r) = 0.20\kappa$, with different tagged responses), and halting either class then leaves the same budget. If $\hat\imath$ maximizes $\hat g$ and $i$ maximizes $g$, then $g_{\hat\imath} \ge \hat g_{\hat\imath} - \epsilon \ge \hat g_i - \epsilon \ge g_i - 2\epsilon$. This holds whichever maximizers the tie rule selects. (iii)~In the first economy the rule halts the first class only, in the second none; let $\Delta \to 0$ in $\kappa w/(1 - r)$. The two kernels differ by $w\{(c + \Delta/2)^m - (c - \Delta/2)^m\} \le w\Delta m(c + \Delta/2)^{m-1}$, which is summable with sum of order $\Delta$. On a uniformly stable class the impulse responses and the flows depend on the kernel Lipschitz-continuously in $\ell^2$ (Section~\ref{app:proofs}), so the mean vectors of the two records are within $C\Delta$ and the divergence of $N$ records is at most $C'N\Delta^2$. Pinsker's inequality gives the lower bound. For the upper bound the first class's second flow differs by $\kappa w\Delta$, so a test on its average over $N$ records has errors at most $\Phi(-c_1\Delta\sqrt N)$.
\end{proof}

\noindent In the numerical case of Main Section~\ref{M-sec:separation} ($w = 0.10$, $c = 0.50$, $a = 0.30$, $\kappa = 0.50$, $30$ price responses and two flows per class, noise $0.01$) the two budgets after the rule are $0.4081$ and $0.5134$ at $\Delta = 0.05$ and $0.4009$ and $0.5016$ at $\Delta = 0.00625$, and the counts at $5\%$ error are @@COUNTS@@ (\nolinkurl{targets_and_roots.py}). A memory exactly at the cutoff needs a convention. The result prices classification from flows. A supervisor that verifies the rule's memory directly, from code or from the desk, does not face it.
"""


def s14_block():
    sh = load('same_history.json')
    r = load('purchase.json')
    v, lab, pr = sh['variants'], sh['label_errors'], sh['prior']
    cor = ', '.join(f"${x['keep_P_add_V']:.5f}$ at ${x['correlation']:g}$" for x in r['at_one_million']['correlation'])
    band = r['at_one_million']['optional']['posterior_band']
    net = [[x for x in y['by_noise']] for y in sh['net_gain_at_least']]
    grid = []
    for y, row in zip(sh['net_gain_at_least'], net):
        grid.append(f"${y['fee']:.3f}$ & " + ' & '.join(sig(_down(x, 5), 5) if x > 0 else '---' for x in row) + r' \\')
    return (r"""
\paragraph{Derivations for Main Section~\ref{M-sec:fee}.} \emph{Gaussian records.} Reduce a record to its normalized log-likelihood score, with mean $0$ in market~0, $d \ge 0$ in market~1 and unit variance. The halt is chosen above $t = d/2 + \log(b_0/b_1)/d$, so
\[
  \mathcal R = \tfrac12\{b_0\Phi(-t) + b_1\Phi(t - d)\},
\]
and $\mathcal R = \min(b_0, b_1)/2$ at $d = 0$. For $N$ price responses $d_P = 2.3107 \times 10^{-3}\sqrt N$, and for two reports $d_V = 2.5\sqrt2$. If the errors are independent given the market, the scores add in squares, $d^2 = d_P^2 + d_V^2$. With correlation $c$ between the two scores, $|c| < 1$, inverting the common covariance gives $d^2 = d_P^2 + (d_V - c\,d_P)^2/(1 - c^2)$. A report that is a noisy copy of the prices has $d_V = c\,d_P$ and adds nothing, as it should. At $10^6$ price responses the reports add """ + cor + r""". These correlations are sensitivity values, not estimates. \emph{Buying after reading the prices.} At $10^6$ responses and a fee of $0.0018$ the supervisor buys when the probability of market~1 lies between $""" + f"{band[0]:.4f}$ and ${band[1]:.4f}" + r"""$. The closed forms agree with direct quadrature to $10^{-10}$, and the average conditional value with the advance value to $10^{-11}$ (\nolinkurl{purchase.py}).

\emph{The history exhibit.} At fixed impact the state $s_t = (x_t, u_{1,t+1}, u_{2,t+1})$ follows $s_{t+1} = Fs_t + G\varepsilon_{t+1}$ with
\[
  F = \begin{pmatrix} a & \kappa & \kappa\\ w_1a & r_1 + w_1\kappa & w_1\kappa\\ w_2a & w_2\kappa & r_2 + w_2\kappa\end{pmatrix}, \qquad G = (1, w_1, w_2)^\top ,
\]
because $x_{t+1} = ax_t + \kappa(u_{1,t+1} + u_{2,t+1}) + \varepsilon_{t+1}$ and $u_{i,t+2} = r_iu_{i,t+1} + w_ix_{t+1}$. Both transitions are stable. The stationary covariance solves $P = FPF^\top + GG^\top$, and $\mathbb E s_{t+h}s_t^\top = F^hP$; a Fourier inversion of the spectral density gives the same covariances within $2 \times 10^{-14}$. The price record is $x_1, \dots, x_{1000}$. The reports are $u_{1,999}$ and $u_{1,1000}$ plus noise of variance $\tau^2$, so they are components of $s_{998}$ and $s_{999}$ and share their shocks with the prices. With $\lambda_j$ the eigenvalues of the whitened difference of the two price covariances, $\mathrm{KL}(P_0\|P_1) = \tfrac12\sum_j\{\lambda_j - \log(1 + \lambda_j)\} = """ + f"{sh['price_KL'] * 1e7:.4f}" + r""" \times 10^{-7}$. Pinsker's inequality and Main Proposition~\ref{M-n:fee}(ii) give the lower bound on the price-only risk. For the joint risk, a supervisor may use only $x_{996}, \dots, x_{999}$ and the two reports. With $C_0, C_1$ the covariances of these six variables and $B = \int\sqrt{f_0f_1}$,
\[
  \log B = \tfrac14(\log\det C_0 + \log\det C_1) - \tfrac12\log\det\tfrac{C_0 + C_1}{2}, \qquad \mathcal R(\mathcal E_P, \mathcal E_V) \le \tfrac12\sqrt{b_0b_1}\,B .
\]
The numbers are floating-point evaluations rounded against the claim, not certified enclosures.

\emph{Sensitivity.} Table~\ref{tab:historyfees} gives the guaranteed net gain by fee and noise. At $\tau = 0.01$ the value is at least $""" + f"{_down(v['one report (date T)']['gross_gain_at_least'], 5):.5f}$ with the last report only, ${_down(v['one report (date T-1), the last one missing']['gross_gain_at_least'], 5):.5f}$ when the last report is missing, and ${_down(v['reports of the other class']['gross_gain_at_least'], 5):.5f}" + r"""$ with two reports of the other class. Two reports without prices are worth exactly nothing at each $\tau$ in the table: $C_0 - C_1$ is positive definite for the reports' covariances, so $f_1/f_0$ is largest at the origin, where it is $(\det C_0/\det C_1)^{1/2} = """ + ', '.join(f"{x['largest_density_ratio']:.2f}" for x in sh['reports_without_prices']) + r"""$, and $b_1f_1 < b_0f_0$ everywhere. By stationarity the date of the window does not matter, so a delay costs what waiting costs and nothing in information, provided the prices are as old as the reports. If with probability $e$, independently of the market and unknown to the supervisor, the reports are the other class's, the value is at least """ + ', '.join(f"${_down(x['gross_gain_at_least'], 5):.5f}$ at $e = {x['error_rate']:g}$" for x in lab) + r""" (the square root of a product of two mixtures is at most the sum of the four square roots). With prior probability $q$ of market~1 in place of $1/2$ it is at least """ + ', '.join(f"${_down(x['gross_gain_at_least'], 5):.5f}$ at $q = {x['prior_of_market_1']:g}$" for x in pr) + r""". The script is \nolinkurl{same_history.py}.

\begin{table}[!htbp]
\centering\footnotesize
\caption{Guaranteed net gain from two reports on one history, by fee and reporting noise (model loss units, rounded down). A dash means that the lower bound does not exceed the fee. A fee of $0.005$ exceeds the risk with no record, $0.004807$, so no report is worth it.}\label{tab:historyfees}
\begin{tabular}{@{}lcccc@{}}
\toprule
Fee & $\tau = 0.005$ & $\tau = 0.01$ & $\tau = 0.02$ & $\tau = 0.04$\\
\midrule
""" + '\n'.join(grid) + r"""
\bottomrule
\end{tabular}
\end{table}
""")


NEEDS = r"""
\paragraph{What each statement needs.} Table~\ref{tab:needs} lists, for each decision result, what is observed, what is known beforehand, what stays latent, the action, and the unit of the sample size. $N$ counts independent resets and $T$ dates of one dependent history. An observed pricing error needs an observed fundamental.

{\footnotesize
\begin{longtable}{@{}>{\raggedright\arraybackslash}p{0.15\textwidth}>{\raggedright\arraybackslash}p{0.17\textwidth}>{\raggedright\arraybackslash}p{0.2\textwidth}>{\raggedright\arraybackslash}p{0.165\textwidth}>{\raggedright\arraybackslash}p{0.205\textwidth}@{}}
\caption{Observations, inputs and actions of the decision results.}\label{tab:needs}\\
\toprule
Main result & Observed & Known beforehand & Latent; action & Accuracy and unit\\
\midrule
\endfirsthead
\toprule
Main result & Observed & Known beforehand & Latent; action & Accuracy and unit\\
\midrule
\endhead
Thm.~\ref{M-n:passiveupper}(i), \ref{M-n:separation}(i) & $x_1, \dots, x_T$ & $a$, $\kappa$ fixed; $\bar r$, $\bar W$, $\mathfrak m$ & groups; uniform cut & $\epsilon$, probability $1 - 2\beta$; $T$\\
Thm.~\ref{M-n:cost}(i), \ref{M-n:separation}(ii) & $x_1, \dots, x_T$ & $(a, \kappa)$ & weights and memories; halt of the largest or below a cutoff & both errors $\le 1/4$ (lower bound), logarithms in the upper bound; ceiling and cutoff margins fixed; $T$\\
Thm.~\ref{M-n:cost}(ii)--(iii), \ref{M-n:separation}(iii) & $N$ noisy impulse responses & $(a, \kappa)$, noise variance & the same & the same; $N$\\
Thm.~\ref{M-n:separation}(iv), Prop.~\ref{prop:tagtargets} & the same and each class's first two flows & $a$, common $\kappa$, labels, $\omega_{\min}$, $\bar W$, $\bar r$ & class memories; halt by name, rank or cutoff & fixed $\epsilon$; gap $\Gamma$; order $\Delta\eta$; $N$\\
Thm.~\ref{M-n:eqcut}(iv) & $x_1, \dots, x_T$ & dealer primitives, class bounds, principal branch, slope bound $\nu$ & weights and memories; uniform cut & $T^{-\gamma/2}$ up to a logarithm; $T$\\
Thm.~\ref{M-n:exactrate}(i) & $p_0, \dots, p_T$ & the same & the fundamental as well; uniform cut & $T^{-\gamma/2}$ up to logarithms; $T$\\
Thm.~\ref{M-n:exactrate}(ii)--(iii) & $x$ or $p$ & the same & the number of groups as well & $T^{-h(D_\theta)/2}$ up to logarithms, in a shrinking neighborhood; $T$\\
Thm.~\ref{M-n:pilot} & records before and during a restriction & $(a, \kappa)$ or the dealer primitives & composition; keep or lift the restriction & near-parametric; $N$ or $T$ per regime\\
Prop.~\ref{M-n:fee} & a price record and, if bought, reports & two candidate markets, priors, losses, accounts of the halted class & which market; throttle or halt & expected loss; none\\
\bottomrule
\end{longtable}}
"""

ADVERSE = r"""
\subsection{Adverse results and what they limit}\label{sec:adverse}

Failed checks stay in the record under their own names (the registry of tests in the replication archive). Each limits a claim.
\begin{itemize}[itemsep=1pt]
\item \emph{Real-noise arms of the injection analysis} (test T5.1, recorded as failed). In eight cells of the post hoc runs that resample blocks of real price noise, the drawn noise keeps an excess kurtosis of $10.7$ to $14.2$, where the test asks for more than $15$. The analysis therefore checks the exponents under thinner tails than intended in those cells (Sections~\ref{sec:injection} and~\ref{T-app:noiseposthoc}). It limits every statement that carries the Gaussian rates to real prices.
\item \emph{Sign of the foreign response} (test T11.3, recorded as failed). The response is positive in the level of the filtered price and negative in its innovations and first differences (Section~\ref{T-app:stationarity}). It limits any reading of Main Table~\ref{M-tab:taiwan} as an estimate of feedback.
\item \emph{Finite-record divergence} (check PF-15). A printed range for the ratio of exact to limiting divergence did not reproduce. It now reads $99.2\%$ to $99.97\%$ after the direction of the divergence was matched (Section~\ref{T-app:mc}). It limits the use of the limiting rate as a sample-size formula, not the bounds.
\item \emph{Holdout.} The registered gain in predicting foreign flow meets its criterion, its registered diagnostic does not, and the other classes show no gain (Section~\ref{sec:p1t}). It leaves the direction of cause open, and the holdout has not been used to retune anything.
\item \emph{On-chain study.} Most outcomes that could move before the change fail the pre-trend check, and the take-up is that of a few addresses (Section~\ref{T-app:gmx_natural_exp}). It supports no causal statement.
\item \emph{Returns in practice.} With a lag depth computed from declared bounds the returns estimator finds no root in most records at up to $32$ million observations (Table~\ref{tab:lagdepth}). It limits the practical reach of Main Theorem~\ref{M-n:exactrate}(i).
\item \emph{Waiting.} A screened decision with estimated persistence costs more than the better fixed action at each ceiling tried (Section~\ref{T-app:primitives}). It rules out a general claim that deferral pays.
\end{itemize}
Archived numbers are checked against saved outputs. That check does not rerun a raw-data analysis, and the replication guide says which steps do.
"""


def supp_edits():
    counts = [x['resets_for_5_percent'] for x in load('targets_and_roots.json')['cutoff']]
    text = ', '.join(f'${grp(c)}$' for c in counts[:-1]) + f' and ${grp(counts[-1])}$'
    return [
        ('D', r"and not identified from tags for groups with equal memories if it is not (Proposition~\ref{T-prop:hetimpact}(v))." + '\n' + r"\subsection{Partial disclosure}\label{sec:partial}",
         r"and not identified from tags for groups with equal memories if it is not (Proposition~\ref{T-prop:hetimpact}(v))." + '\n' + TAGTARGETS.replace('@@COUNTS@@', text) + '\n' + r"\subsection{Partial disclosure}\label{sec:partial}"),
        ('C', r"The action presumes a reliable mapping from a class to executable accounts. Anonymous latent-atom estimation alone does not supply that mapping.",
         r"The action presumes a reliable mapping from a class to executable accounts. Anonymous latent-atom estimation alone does not supply that mapping." + '\n' + s14_block()),
        ('F2', r"\paragraph{Reading Main Table~\ref{M-tab:returnsvserrors}.}", lag_paragraph() + r"\paragraph{Reading Main Table~\ref{M-tab:returnsvserrors}.}"),
        ('F4', r" The extrapolated record lengths are for the conditional median and are not implementation requirements.",
         r" Extrapolating the conditional median at $32$ million under the exponents $\gamma(\bar r+\mu)/2$ and $h(D_\theta)/2$ gives $2.2\times10^8$ to $6.7\times10^8$ returns for a median error of $0.01$. That is arithmetic on a fitted rate, not an implementation requirement."),
        ('B', r"Prop.~\ref{M-n:fee} & Three inequalities on real numbers used in its proof & The proposition itself; the testing bound is a hypothesis of the Lean inequalities\\",
         r"Prop.~\ref{M-n:fee} & The risk as a minimum over randomized rules, the sign and bounds of the added value, purchase after the prices, the zero case & The equivalence with the fee, the posterior form, the Gaussian examples and their numbers\\"),
    ] + literature('supp')


def _supplement(s, anon):
    s = _apply(s, supp_edits(), anon, 'plan16 supplement')
    block = to_supplement(_MOVED[anon])
    text = (r"\section{Responses to records, and instruments}\label{sec:responses}" + '\n\n'
            r"Main Section~\ref{M-sec:respond} summarizes this section. It collects the statements on relabeling, crowding and instruments "
            r"in one place; the proofs are in Sections~\ref{app:strategic}, \ref{app:dynamic} and~\ref{app:instruments}." + '\n\n'
            + STRATEGY_START + '\n' + block + '\n' + STRATEGY_END + '\n\n')
    head = r'\section{The market evidence in full}\label{sec:evidence}'
    s = sub(s, head, text + head, 'plan16 strategy')
    s = sub(s, EVIDENCE_END, EVIDENCE_END + '\n' + ADVERSE, 'plan16 adverse')
    # the table of inputs goes before the table of closest results
    i = s.index(r'\label{tab:known}')
    i = s.rindex(r'\begin{table}', 0, i)
    s = s[:i] + NEEDS + '\n' + s[i:]
    i = s.index(r'\end{table}', s.index(r'\label{tab:known}')) + len(r'\end{table}')
    s = s[:i] + '\n\nTable~\\ref{tab:fiveworks} compares five of these works by intervention, record and conclusion; theorem numbers refer to the versions we read.\n\n' + json.loads((HERE / 'literature_plan16_1212.json').read_text())['table'] + '\n' + s[i:]
    s = replace_row(s, r'Prop.~\ref{M-n:fee} &', r'\label{tab:claims}', lean_names(FEE_LEAN, show=False).replace('COR', 'T-n:decisionloss'))
    s = moved_refs(s, 'supp')
    return sub(s, r'Thm.~\ref{n:crowding}(i)--(ii) (T', r'Thm.~\ref{n:crowding} (i), (ii) (T', 'plan16 row')


# ---------------------------------------------------------------------------------------------- Lean table rows ---
# Lean statements read against the printed ones on 12 December 2026 (PublicationRevision81_CORRESPONDENCE.md).
FEE_LEAN = r"""Prop.~\ref{M-n:fee} & (i) the risk is the least expected loss over all measurable randomized rules (RISK); (ii) the value of a kept report is nonnegative and at most the price-only risk, itself at most $\underline b/2$ (KEEP); the affinity bound used for the history exhibit (AFF); (iv) the conditional value is nonnegative, averages to the value in~(ii), and buying on it gains at least as much as committing in advance (COND); (v) (ZERO); the penalty comparison (PEN). Earlier inequalities on real numbers: the floor and the sufficient and prohibitive fees (OLD) & $b_0, b_1 \ge 0$; nonnegative integrable densities with respect to products of $s$-finite measures, integrals one where a bound by $\underline b/2$ is claimed; measurable densities in~(i); the testing bound $u + v \ge 1 - t$ in the earlier file & that buying pays exactly when $\psi$ is below the value (one subtraction); the form of~(iv) with posterior probabilities (Lean states it with weighted densities); the total-variation floor for the price record (Corollary~\ref{COR}); the Gaussian examples and all numbers\\"""
NEWLEAN = r"""
Prop.~\ref{prop:primitives}(iii) & for a strictly convex function on $[D, 1]$ with a root at $D$ and a positive value at one, $D$ is the largest root exactly when the right derivative there is nonnegative (ROOT); the expression in~\eqref{eq:rootslope} rises in $\bar a$ and in $\varrho$ at fixed $\phi_0$, $c_i$, $r_i$ (SLOPE; \nolinkurl{PublicationRevision81.lean}) & that the dealer equation is strictly convex on the low-impact domain, that~\eqref{eq:rootslope} is its slope at $D$, that larger pairs stay candidates, the monotonicity of $S^*_\theta$ and the limit\\
Prop.~\ref{S-prop:tagtargets}(i) & the bound on the error of a contribution (CONTR; \nolinkurl{PublicationRevision81.lean}) & the sampling step, parts~(ii) and~(iii)\\
Main Section~\ref{M-sec:separation}, interval for $(S, a)$ & an interval for $\theta S + (1 - \theta)a$ below or above the ceiling settles the side (SCREEN; \nolinkurl{PublicationRevision81.lean}) & that the two intervals cover jointly\\"""
_NAMES = {'RISK': ('risk_is_least_loss',), 'KEEP': ('joint_value_bounds_first',), 'AFF': ('record_risk_le_affinity',),
          'COND': ('conditional_value_nonneg', 'integral_conditional_value', 'conditional_purchase_record'),
          'ZERO': ('risk_zero_of_common_action',), 'PEN': ('throttle_loss_le_breaching_halt', 'throttle_loss_le_complying_halt'),
          'OLD': ('price_floor', 'buy_signal', 'no_purchase'), 'ROOT': ('principal_root_iff',), 'SLOPE': ('root_slope_nonneg_upward',),
          'CONTR': ('contribution_error_le',), 'SCREEN': ('cutoff_screen',)}


def lean_names(t, show=True):
    """Put the declaration names in (appendix) or drop them (supplement table, which prints none)."""
    for k, v in _NAMES.items():
        names = ', '.join(r'\texttt{' + n.replace('_', r'\_\allowbreak{}') + '}' for n in v)
        if show:
            extra = r'; \nolinkurl{Paper1Decision.lean}' if k == 'OLD' else ''
            t = t.replace(f'({k})', f'({names}{extra})').replace(f'({k};', f'({names};')
        else:
            t = t.replace(f' ({k})', '')
    return t


def replace_row(s, start, after, new):
    """Replace the one-line table row that starts with `start` and follows the label `after`."""
    k = s.index(after)
    i = s.index(start, k)
    j = s.index('\\\\\n', i) + 2
    return s[:i] + new + s[j:]


# -------------------------------------------------------------------------------------------------- appendix ---
III_OLD_START = r"\item[(iii)] \emph{Dealer equilibrium.} In the principal equilibrium of Main Theorem~\ref{M-n:eqcut}"
III_NEW = r"""\item[(iii)] \emph{Dealer equilibrium.} Let the record come from the principal equilibrium of Main Theorem~\ref{M-n:eqcut}, and put $\varrho = \sigma_F/\sigma_e > 1$. Given the law of the pricing error, the post-cut budget depends on $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ only through $(\bar a, \varrho)$. Call a pair with $\varrho > 1$ and $\max\{0, \max_i r_i - (1 - \phi_0)\} < \bar a \le \bar a_{\max} = a'(1 - \phi_0)/(1 - a')$ a \emph{candidate}: for it $D = 1 - \phi_0 + \bar a$ is a root of the dealer equation above every memory rate and above the discriminant boundary, with positive weights and nonnegative mass at zero. A candidate is \emph{compatible} with the record if $D$ is also the largest root, which holds exactly when
\begin{equation}\label{eq:rootslope}
  G'(0) = 1 - \frac{(1 - D)(1 + \varrho^2)}{(1 - \phi_0)(\varrho^2 - 1)} - \frac{1}{1 - \phi_0}\sum_i\frac{c_ir_i}{D - r_i} \ \ge\ 0 .
\end{equation}
Equality is a fold, at which the slope condition of Main Theorem~\ref{M-n:eqcut}(iv) fails. If a pair is compatible, so is every candidate with a larger $\bar a$ or a larger $\varrho$. Over the compatible pairs $S^*_\theta$ is strictly increasing in each, and its least upper bound is the finite limit as $\varrho \to \infty$ at $\bar a_{\max}$. It is approached and not attained, so no smaller upper bound follows from the law of the pricing error alone.
\end{enumerate}
\end{proposition}
"""
PROOF_OLD = r"At $\theta = 1$ the pre-cut root is $y = 0$, and raising $\bar a$ or $\varrho$ raises $G$ at every $y > 0$ as well ($\partial_{\bar a}G = 1 - \theta h + yR > 0$, since $h < 1$), so $D$ stays the principal root and every larger pair with $\bar a \le \bar a_{\max}$ is compatible with the record. As $\varrho \to \infty$, $s \to 0$ and $h(y) \to d/v$, and the argument holds at the limit."
PROOF_NEW = r"""\emph{Which candidates are compatible.} At $\theta = 1$ write $H(y)$ for the braces in $G$. At $y = 0$, $H(0) = a'D - \bar a + D\sum_ic_i = D\phi_0 - \bar a = bd$, so $G(0) = -b + b = 0$: every candidate makes $D$ a root. Also $H'(0) = -\sum_ic_ir_i/(D - r_i)$ and $h'(0) = -(d^2 - s)^{-1/2} = -(1 + \varrho^2)/\{d(\varrho^2 - 1)\}$, so $G'(0) = 1 + \{h'(0)H(0) + H'(0)\}/d$ is the expression in~\eqref{eq:rootslope}. On the low-impact domain to the right of $D$, $G$ is strictly convex in $y$ (Theorem~\ref{S-thm:fragility}), and $G > 0$ at $y = b$, that is at $z = 1$. If $G'(0) \ge 0$, strict convexity gives $G > 0$ for every $0 < y \le b$, and $D$ is the largest root. If $G'(0) < 0$, $G$ is negative just above $y = 0$ and positive at $b$, so there is a larger root and $D$ is not the principal one. \emph{Larger pairs.} For a fixed law, raising $\bar a$ raises $D$, hence lowers $1 - D$ and every $c_ir_i/(D - r_i)$; raising $\varrho$ lowers $(1 + \varrho^2)/(\varrho^2 - 1)$. So $G'(0)$ rises in both, and~\eqref{eq:rootslope} survives. The other requirements on a candidate hold for every larger pair with $\bar a \le \bar a_{\max}$: $D$ stays above the memory rates, the weights $c_iD(D - r_i)/(d\kappa)$ stay positive, the mass at zero is nonnegative exactly when $\bar a/D \le a'$, and given $(\bar a, \varrho)$ and $\sigma_e$ any $A > 0$ fixes $\kappa^*$ and $\sigma_\xi$ through the two relations above. \emph{The bound.} The true pair is compatible. From it one can raise $\bar a$ to $\bar a_{\max}$ and then $\varrho$ without limit inside the compatible set, along which $S^*_\theta$ rises. So the limit at $(\bar a_{\max}, \infty)$ is at least the value at every compatible pair and is approached by compatible pairs. As $\varrho \to \infty$, $s \to 0$ and $h(y) \to d/v$, so the limit is finite. It is not attained, since $\varrho$ is finite and $S^*_\theta$ is strictly increasing in it."""
READ_OLD = r"\paragraph{Reading.} If $\bar a$ is known,"
READ_NEW = r"""\paragraph{Why the largest root has to be checked.} The sign and range conditions select candidates, not equilibria. Take one group with $\bar a = r = 0.20$, $w = 0.15$ and $\sigma_\xi = \sigma_e = 1$, so $\phi_0 = 0.40$, $\kappa = 0.80$ and $D = 0.80$ is a root for every $\varrho$ with $A = 0.60/(1 + \varrho^2)$. At $\varrho = 3$ the slope~\eqref{eq:rootslope} is $0.5$ and $D$ is the principal root. At $\varrho = \sqrt{15/7}$ it is zero, the fold. At $\varrho = 1.1$ it is $-2.59$ and the largest root is $0.8672$: the pair satisfies every other condition and describes a different equilibrium. The restriction is not a technicality. Of @@RANDOM@@ randomly drawn laws with one candidate pair each, @@REJECTED@@ pairs fail it (\nolinkurl{targets_and_roots.py}, which also checks the slope by finite differences and the survival of compatibility along larger pairs).

\paragraph{Reading.} If $\bar a$ is known,"""


def deferral_tech():
    J = load('deferral.json')
    rules = (('S12_known_a', '$S_{12}$, true $a$'), ('S12_fitted_a', '$S_{12}$, fitted $a$'), ('joint_fit', 'Joint fit'))
    cells = {(c['rule'], c['ceiling']): c for c in J['matched']['cells']}
    den = []
    for k, name in rules:
        for side in ('lower', 'higher'):
            c = cells[k, side]
            den.append(f"{name} & {side} & {c['wrong']} & {c['deferred']} & {c['wrong_released']} & {c['issued']} & "
                       f"${100 * c['share_of_all']:.2f}\\%$ & ${100 * c['share_of_issued']:.2f}\\%$ \\\\")
    loss = []
    for run, label in (('archived', '$800$'), ('second', r'$1{,}600$')):
        for x in J[run]:
            f = x['S12_fitted_a']
            loss.append(f"{label} & ${x['ceiling']:.2f}$ & {f['false_compliance']} & {f['false_breach']} & {f['deferred']} & {f['issued']} & "
                        f"${f['mean_loss']:.5f}$ & ${x['always_half']:.5f}$ & ${x['always_third']:.5f}$ & "
                        f"{sig(f['against']['always_half']['difference'], 5, True)} $({f['against']['always_half']['se']:.5f})$ \\\\")
    S = J['sensitivity']
    n = S['cells_where_the_rule_beats_both_fixed_actions']
    av = S['averaged_over_ceilings']
    w = {(x['shift'], x['ceiling']): x for x in S['known_a_wrong']}
    draws = J['draws']
    D2 = load('deferral_designs.json')
    dc, ds = D2['counts'], D2['samples']
    simple = []
    for k, name in (('always_half', 'Always one half'), ('always_third', 'Always one third'), ('S12_fitted_a', 'Fitted $a$, with the wait'),
                    ('immediate', 'Fitted $a$, acting at once'), ('ceiling_only', 'Ceiling only')):
        vals = [x[k] for x in ds['second']['by_ceiling']] + [ds['second']['mean'][k], ds['archived']['mean'][k]]
        simple.append(f'{name} & ' + ' & '.join(f'${v:.5f}$' for v in vals) + r' \\')
    return (r"""\paragraph{Every decision counted, and what waiting costs.}
Table~\ref{tab:denominators} gives both denominators for the cells above. A share of issued decisions is not a coverage statement: the band was chosen by us and the ceilings use the simulated truth. A rule with coverage would take a simultaneous rectangle for $(S, a)$ and the interval of Main Section~\ref{M-sec:separation}; we have no such rectangle for the fitted pair, so the screen is exploratory.

\begin{table}[!htbp]
\centering\footnotesize
\caption{The matched comparison with both denominators ($800$ records). ``Wrong'' is before the screen; ``released'' counts wrong decisions that survive it.}\label{tab:denominators}
\begin{tabular}{@{}llrrrrrr@{}}
\toprule
Estimate & Ceiling & Wrong & Deferred & Released wrong & Issued & Of all & Of issued\\
\midrule
""" + '\n'.join(den) + r"""
\bottomrule
\end{tabular}
\end{table}

For Main Section~\ref{M-sec:deferral} the ceilings are fixed at $0.49$, $0.51$ and $0.53$ and the action is $\theta = 1/2$, $\theta = 1/3$, or a deferral that costs $0.01$ and then takes $\theta = 1/3$. The loss is $(1 - \theta)(S - a) + 0.25 \cdot \mathbf 1\{a + \theta(S - a) > \bar s\} + 0.01 \cdot \mathbf 1\{\text{defer}\}$. Table~\ref{tab:deferraldetail} gives the rule with fitted $a$ in the original draws and in a second run with new draws. The three ceilings were chosen after the first diagnostic was seen. Spacings have equal weight, and the standard error uses the variances within spacings.

\begin{table}[!htbp]
\centering\footnotesize
\resizebox{\textwidth}{!}{\begin{tabular}{@{}lcrrrrcccc@{}}
\toprule
Records & Ceiling & \shortstack{False\\clearance} & \shortstack{False\\breach} & Deferred & Issued & Mean loss & Always $1/2$ & Always $1/3$ & \shortstack{Minus always $1/2$\\(standard error)}\\
\midrule
""" + '\n'.join(loss) + r"""
\bottomrule
\end{tabular}}
\caption{The rule with fitted $a$ at fixed ceilings, two runs.}\label{tab:deferraldetail}
\end{table}

\emph{Sensitivity.} The grid was written in the script before its run (\nolinkurl{deferral.py}): true $a \in \{0.1, 0.2, 0.3\}$, delay cost $0$, $0.01$ or $0.05$, penalty $0.10$, $0.25$ or $0.50$, band $0$, $0.01$, $0.02$ or $0.04$, and the three ceilings, with $""" + grp(draws['grid']) + r"""$ further records. The primary comparison is the one in Table~\ref{tab:deferraldetail} at $0.51$. In $""" + str(S['number_of_cells']) + r"""$ cells the rule with fitted $a$ has a lower mean loss than both fixed actions in $""" + str(n['S12_fitted_a']) + r"""$, the joint fit in $""" + str(n['joint_fit']) + r"""$ and the rule with the true $a$ in $""" + str(n['S12_known_a']) + r"""$. The cells reuse draws and are not independent. The comparison favors the fixed actions, because the better of the two is picked knowing the ceiling's side. Averaged over the three ceilings (a comparison added after the first run was read), the fitted rule beats both fixed actions in $""" + str(av['beats_both']['S12_fitted_a']) + r"""$ of $""" + str(av['number']) + r"""$ combinations.

\emph{Two ceiling designs.} In that grid the ceiling moves with the true persistence: $\bar s = \bar s_0 + (a - 0.20)/2$ for each base ceiling $\bar s_0 \in \{0.49, 0.51, 0.53\}$. The supervisor sees the applied ceiling; the true $a$ only sets the scenario. As a post hoc check we applied $\bar s = \bar s_0$ to the same records (\nolinkurl{deferral_designs.py}). The two designs agree at $a = 0.20$, so Table~\ref{tab:deferraldetail} is unaffected. The fitted rule's mean loss changes in $""" + str(dc['fitted_mean_loss_changed_in']) + r"""$ of $""" + str(dc['shifted']['cells']) + r"""$ cells, by up to $""" + f"{dc['largest_change']:.2f}" + r"""$. The counts do not: in each design it beats both fixed actions in $""" + str(dc['fixed']['beats_both_fixed']['S12_fitted_a']) + r"""$ cells and in $""" + str(dc['fixed']['averaged_beats_both_fixed']['S12_fitted_a']) + r"""$ of the $""" + str(dc['fixed']['groups']) + r"""$ groups averaged over ceilings, and every one of the $""" + str(dc['fixed']['beats_both_fixed']['S12_fitted_a']) + r"""$ cells has $a = 0.20$. All $648$ cells are saved.

\emph{Simpler rules.} Two comparison rules were chosen after the results above had been read. On a deferred path, keeping one third at once has the same terminal action and saves the delay cost, so the difference in mean loss is the delay cost times the share of deferrals: at $0.51$, $0.01 \times """ + str(ds['archived']['by_ceiling'][1]['deferred']) + r"""/800 = """ + f"{1000 * ds['archived']['by_ceiling'][1]['saving_without_delay']:.4f}" + r""" \times 10^{-3}$ in the first sample. The second rule keeps one third if the ceiling is below $0.50$ and one half otherwise. Table~\ref{tab:simplerules} compares them. Averaged over the ceilings, the fitted rule costs $""" + f"{ds['archived']['fitted_minus_ceiling_only']:.5f}$ (paired standard error ${ds['archived']['se']:.5f}$) more than the rule that reads only the ceiling in the first sample and ${ds['second']['fitted_minus_ceiling_only']:.5f}$ (${ds['second']['se']:.5f}$) more in the second. For these errors the difference is first averaged over the ceilings within each record. They leave out that the rule was selected after seeing the outcomes, so the comparison is exploratory" + r""" and says nothing about its performance elsewhere. Of the $""" + str(dc['fixed']['averaged_beats_both_fixed']['S12_fitted_a']) + r"""$ groups in which the fitted rule beats both fixed actions, it beats the ceiling-only rule in """ + ('none' if dc['fixed']['averaged_wins_that_also_beat_ceiling_only'] == 0 == dc['shifted']['averaged_wins_that_also_beat_ceiling_only'] else 'some') + r""", in either design.

\begin{table}[!htbp]
\centering\footnotesize
\caption{Mean loss of the screened rule, the same rule without the wait, and a rule that reads only the ceiling. The columns by ceiling use the $1{,}600$ new records; the last two average over the ceilings in the new and in the original records. Lower is better.}\label{tab:simplerules}
\begin{tabular}{@{}lccccc@{}}
\toprule
Rule & $0.49$ & $0.51$ & $0.53$ & Mean, new & Mean, original\\
\midrule
""" + '\n'.join(simple) + r"""
\bottomrule
\end{tabular}
\end{table}

\emph{Edges and failures.} An estimate exactly at an edge of the band, inside it, or not available defers. Differences within eight machine epsilons of an edge count as the edge, because the subtraction $0.49 - 0.51$ is not exactly $-0.02$ on a computer; this convention changes no saved decision. If the value of $a$ used as known is wrong by $0.05$, the rule at $0.51$ makes $""" + str(w[0.05, 0.51]['false_breach']) + r"""$ false breaches in $800$ records when it is too high and, at $0.49$, $""" + str(w[-0.05, 0.49]['false_compliance']) + r"""$ false clearances when it is too low. All fits converged. Forced failures (coefficients that are not finite, a singular regression, a fit that does not converge) defer and pay the delay, and a rate of wrong decisions among none issued is left undefined. Every draw is saved.

""")


def tech_edits():
    t = load('targets_and_roots.json')['random_laws']
    return [
        ('J1', r"The likelihood integration, branch certificate, numerical implementation and empirical assumptions require separate checks.",
         r"\nolinkurl{PublicationRevision81.lean} adds the general statements behind Main Proposition~\ref{M-n:fee} and the root test of Proposition~\ref{prop:primitives}(iii) (same tables). The Gaussian integrals, the certificate for a computed root, the simulations and the assumption that an interval covers are not checked by Lean."),
        ('E', PROOF_OLD, PROOF_NEW),
        ('E', READ_OLD, READ_NEW.replace('@@RANDOM@@', f"${grp(t['kept'] + t['rejected'])}$").replace('@@REJECTED@@', f"${grp(t['rejected'])}$")),
        ('G', r"\paragraph{A certificate for a computed principal root.}", deferral_tech() + r"\paragraph{A certificate for a computed principal root.}"),
        ('E4', r"Pointwise checks on a grid alone do not certify the tail. This argument is conditional on the bands and becomes uninformative at a fold.",
         r"Pointwise checks on a grid alone do not certify the tail. This argument is conditional on the bands and becomes uninformative at a fold. The script \nolinkurl{targets_and_roots.py} runs the rule on nine cases: it certifies the larger of two roots and a regular single root, and defers on a bracket at or below the smaller root, a fold, no sign change, a bracket outside the admissible interval, a first crossing with a second one above it, and an error band that is too wide."),
    ]


def _technical(s, anon):
    i, j = between(s, III_OLD_START, r'\begin{proof}', 'primitives (iii)')
    s = s[:i] + III_NEW + '\n' + s[j:]
    s = _apply(s, tech_edits(), anon, 'plan16 appendix')
    s = replace_row(s, r'Prop.~\ref{M-n:fee} &', r'\label{tab:claims_full}', lean_names(FEE_LEAN).replace('COR', 'n:decisionloss'))
    k = s.index(r'\bottomrule', s.index(r'\label{tab:newlean}'))
    s = s[:k] + lean_names(NEWLEAN).strip() + '\n' + s[k:]
    e = s.index(r'\bottomrule', s.index(r'\label{tab:scripts}'))
    s = s[:e] + SCRIPTS + s[e:]
    return moved_refs(s, 'tech')


SCRIPTS = (r"\raggedright Revision of 12~December 2026: purchase, one history, targets, roots, waiting, lag depth & \raggedright \nolinkurl{purchase.py}, "
           r"\nolinkurl{same_history.py}, \nolinkurl{targets_and_roots.py}, \nolinkurl{deferral.py}, \nolinkurl{deferral_designs.py}, \nolinkurl{feasible_lag_choice_1212.py}\tabularnewline" '\n')


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    anon = stem.endswith('_anon')
    if 'JEDC_main' in stem:
        s = _main(s, anon)
    elif 'supplement' in stem:
        s = _supplement(s, anon)
    elif 'Technical' in stem:
        s = _technical(s, anon)
    path.write_text(s)


def with_moved(main, supp):
    """The main text with the moved statements back in their old place, for checks written for the old layout."""
    from round15_1212 import from_supplement
    a = supp.index(STRATEGY_START) + len(STRATEGY_START)
    block = supp[a:supp.index(STRATEGY_END)]
    keys = '|'.join(map(re.escape, MOVED_KEYS))
    block = re.sub(r'(\\ref\{)(' + keys + r')\}', r'\1M-\2}', block)
    main = re.sub(r'(\\ref\{)S-(' + keys + r')\}', r'\1\2}', main)
    i = main.index(r'\subsection{What a verified report adds}')
    return main[:i] + from_supplement(block).strip() + '\n\n' + main[i:]


assert EVIDENCE_START and _row_after  # imported for the passes above
