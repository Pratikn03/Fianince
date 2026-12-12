"""Fix 9 of the master plan of 4 December 2026: class-specific price impact.

Adds Technical Appendix Section app:hetimpact (Proposition prop:hetimpact with its proof, a calibration to the printed
Taiwan estimates, a numerical check and the Lean coverage), a row of Table tab:newlean, a row of the archive table
lean_mapping_table.tex, and pointers in the supplement and the main text. Every number is read from
ceiling_suite/p1_theory/heterogeneous_impact_results.json, which heterogeneous_impact_check.py writes; none is typed
here. The Lean statements are in research_extension/paper1_publication_revision/PublicationRevision75.lean.
"""
import json
from pathlib import Path

from lucas_1204 import sci, tt

import panel17_1212  # edits of 12 December 2026 to the section this module writes

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
RES = THEORY / 'heterogeneous_impact_results.json'

LEAN_NAMES = ('impactKernel_rescale', 'impactBudget_rescale', 'impactKernel_common', 'impactBudget_common',
              'impact_uniform_cut_kernel', 'impact_uniform_cut_budget', 'halt_budget', 'halt_raises_iff',
              'same_memory_flow', 'same_memory_halt_gap', 'small_gain_cut')

# The Taiwan estimates as the paper prints them (main-text Table tab:taiwan and the supplement's development-period
# checks). Test T9.2 checks that design C1 of the script uses exactly these and that the paper still prints them.
PRINTED_MAIN = (r"Foreign investors & $0.35 \; [0.31, 0.38]$ & $0.24 \; [0.21, 0.27]$",
                r"Investment trusts & $0.41 \; [0.39, 0.43]$ & $0.066 \; [0.057, 0.076]$",
                r"Dealers           & $0.33 \; [0.22, 0.42]$ & $-0.022 \; [-0.028, -0.017]$",
                r"aggregate price persistence $\sum_{j=1}^5 a_j = 0.97$")
PRINTED_SUPP = (r"The class-specific impacts are $0.0035$ $[0.0028, 0.0043]$ (foreign), $0.012$ $[0.010, 0.013]$ "
                r"(trusts) and $-0.00037$ $[-0.0011, 0.00026]$ (dealers).")
PRINTED_WALD = r"is $224.5$ (centered bootstrap $p = 0.001$, the operative value;"  # round 12, R4-019
PRINTED_C1 = dict(a=0.97, r=[0.35, 0.41, 0.33], w=[0.24, 0.066, -0.022], kappa=[0.0035, 0.012, -0.00037])


def load():
    return json.loads(RES.read_text())


def triple(v, fmt):
    return '(' + ', '.join(format(x, fmt) for x in v) + ')'


def sci3(v):
    return '(' + ', '.join(sci(x) for x in v) + ')'


def strings(d=None):
    """Every number of the section, as printed. Tests T9.1 and T9.2 compare these with a fresh run."""
    d = d or load()
    a, b, c, dd = d['T9_1'], d['part_b'], d['T9_2'], d['part_d']
    if c['dry_run']:
        raise SystemExit('hetimpact_1204: the results file is a dry run')
    c1, c2 = c['designs']['C1'], c['designs']['C2']
    if {k: c1[k] for k in PRINTED_C1} != PRINTED_C1:
        raise SystemExit('hetimpact_1204: design C1 is not the printed Taiwan estimates')
    e1, e2 = dd['economies']['first'], dd['economies']['second']
    out = {
        'a_worst': sci(a['largest_difference']),
        'a_rows': sci(max(max(r[k] for k in ('kernel', 'impulse', 'budget', 'spectrum_relative')) for r in a['rows'])),
        'a_lams': ', '.join(f'{x:g}' for x in sorted({r['lam'] for r in a['rows']})),
        'a_Ks': ', '.join(str(x) for x in sorted({r['K'] for r in a['rows']})),
        'a_dealer': sci(max(x['largest_root_difference'] for x in a['dealer'])),
        'a_hard': sci(max(x['largest_matched_moment_difference'] for x in a['hard_pair'])),
        'a_hard_ratio': sci(max(x['minus_lam_times_common'] for x in a['hard_pair'])),
        'b_draws': str(b['draws']), 'b_worst': sci(max(b['impulse'], b['spectrum_relative'], b['kl_rate'])),
        'reps': str(c['reps']), 'T': f"{c['T']:,}".replace(',', '{,}'), 'seed': str(c['seed']),
        'lags': str(c['lags'] - 1),
        'd_a': f"{dd['a']:g}", 'd_r': f"{dd['r']:g}", 'd_q': '(' + ', '.join(f'{x:g}' for x in dd['q']) + ')',
        'd_d': f"{dd['d']:g}", 'd_k1': '(' + ', '.join(f'{x:.3g}' for x in e1['kappa']) + ')',
        'd_k2': '(' + ', '.join(f'{x:.3g}' for x in e2['kappa']) + ')', 'd_S': f"{e1['budget']:.2f}",
        'd_h1': f"{e1['budget_after_halting_class_1']:.2f}", 'd_h2': f"{e2['budget_after_halting_class_1']:.2f}",
        'd_cov': sci(max(dd['joint_covariance_difference'], dd['lag_one_covariance_difference'])),
    }
    for name, v in (('c1', c1), ('c2', c2)):
        out.update({
            name + '_a': f"{v['a']:g}", name + '_r': triple(v['r'], 'g'), name + '_w': triple(v['w'], 'g'),
            name + '_kappa': triple(v['kappa'], 'g'),
            name + '_omega': sci3(v['impact_weighted_weights']) if name == 'c1' else triple(
                v['impact_weighted_weights'], '.3g'),
            name + '_contrib': sci3(v['contributions']) if name == 'c1' else triple(v['contributions'], '.3f'),
            name + '_S': format(v['budget'], '.6f' if name == 'c1' else '.4f'),
            name + '_halt': format(v['budget_after_dealer_halt'], '.6f' if name == 'c1' else '.4f'),
            name + '_halt_change': sci(v['budget_after_dealer_halt'] - v['budget']),
            name + '_rho': f"{v['spectral_radius']:.4f}", name + '_root': f"{v['smallest_root_modulus']:.4f}",
            name + '_maxz': f"{v['max_abs_z']:.2f}", name + '_share2': f"{100 * v['share_abs_z_below_2']:.0f}",
            name + '_lyap': sci(v['autocov_lyapunov_max_relative_difference']),
        })
    out['c1_total'] = f"{sum(c1['contributions']):.4f}"
    return out


@panel17_1212.in_section('hetimpact_1204')
def tex_section():
    s = strings()
    return rf"""\section{{Class-specific price impact}}\label{{app:hetimpact}}

\noindent The main text gives every class the same price impact $\kappa$. In the Taiwan development sample the data reject that restriction (Section~\ref{{S-app:barrier}}). This section gives each class its own impact, of either sign, and asks what survives. The paper's main claim does: prices reveal an aggregate and not who is behind it. The aggregate changes, from the kernel of the weights to the kernel of the impact-weighted weights, and a uniform cut is still evaluated from prices alone. What changes is on the side of tags. A record of who trades how much no longer gives each class's contribution to the budget, because that contribution is the product of the class's flow and its own impact.

\paragraph{{Setting.}} Replace the common impact in main-text~\eqref{{M-eq:baseline}} by one impact per class,
\[
  x_t = a x_{{t-1}} + \sum_{{i=1}}^K \kappa_i q_i y_{{i,t-1}} + \kappa_0 v_t + \varepsilon_t,
  \qquad y_{{i,t}} = (1 - \eta_i) y_{{i,t-1}} + \eta_i x_t,
\]
with $\kappa_i \in \R$, and $\kappa_0 > 0$ the impact of the observer's probe. A class with $\kappa_i < 0$ moves the price against its own trade, as a class does whose resting orders fill other traders' orders. Write $\check q_i = \kappa_i q_i$ and $\check w_i = \kappa_i w_i$ for the \emph{{impact-weighted}} activity and merged weights of class $i$, $\check M = \sum_i \check w_i \delta_{{r_i}}$ for the impact-weighted measure, which is signed in general, and
\[
  \check k_m = \sum_{{i=1}}^K \kappa_i w_i r_i^m = \int r^m\, d\check M(r),
  \qquad \check S = a + \sum_{{i=1}}^K \kappa_i q_i = a + \sum_{{m \ge 0}} \check k_m .
\]
The contribution of class $i$ to the budget is $\check q_i$. Under tagging the supervisor also sees each class's flow $u_{{i,t}} = q_i y_{{i,t}}$. Initial states are zero, or the record is stationary. (The check accent keeps these objects apart from the effective taps $\tilde k_m$ of the dealer equilibrium.)

\begin{{proposition}}[Class-specific impact]\label{{prop:hetimpact}}
In this setting, with $a \in [0, 1)$ known:
\begin{{enumerate}}
  \item[(i)] \emph{{What prices depend on and what they identify.}} The pricing error obeys $x_t = a x_{{t-1}} + \sum_{{m \ge 0}} \check k_m x_{{t-1-m}} + \kappa_0 v_t + \varepsilon_t$. Its law, and its response to every probe sequence, depend on $(\kappa_i, q_i, r_i)_i$ only through $\check M$, and two economies respond alike to every probe sequence if and only if their measures $\check M$ coincide. Impacts and weights are not identified separately: for any $c_i \neq 0$ the economy with impacts $\kappa_i / c_i$ and activity weights $c_i q_i$ has the same $\check M$. Prices therefore do not tell a small class with a large impact from a large class with a small one, nor a trend-following class with positive impact from a contrarian class with negative impact.
  \item[(ii)] \emph{{Homogeneous reduction.}} If $\kappa_i = \kappa$ for every $i$, then $\check M = \kappa M$, $\check k_m = \kappa k_m$ and $\check S = S$, and the model is main-text~\eqref{{M-eq:baseline}}. More generally, if $\check q_i \ge 0$ for every $i$, the model is main-text~\eqref{{M-eq:baseline}} with unit impact and activity weights $\check q_i$: every result of the main text that takes $(a, \kappa)$ as known and observes prices alone holds with $(1, \check M)$ in place of $(\kappa, M)$.
  \item[(iii)] \emph{{Uniform cuts.}} Scaling every class's flow by $\theta \in [0, 1]$ scales $\check M$ by $\theta$. The budget after the cut is $a + \theta (\check S - a)$, a function of the budget before it, whatever the signs and sizes of the impacts. If $\check q_i \ge 0$ for every $i$, one passive record estimates it at the rate of Main Theorem~\ref{{M-n:separation}}(i), under that theorem's conditions.
  \item[(iv)] \emph{{Halts.}} Halting class $d$ changes the budget by $-\kappa_d q_d$. It lowers the budget if and only if $\kappa_d q_d > 0$; halting a class whose flow and impact have opposite signs raises it.
  \item[(v)] \emph{{The wedge under tagging.}} Let two classes share one memory rate, with $q_1 \neq 0$ and $q_2 \neq 0$. For every real $d$, the economies with impacts $(\kappa_1, \kappa_2)$ and $(\kappa_1 + d / q_1, \kappa_2 - d / q_2)$ have the same joint law of prices and tagged flows under every probe sequence, and their budgets after a halt of class~1 differ by $d$. With a common impact $\kappa$ and a nonzero total merged weight ($w_1 + w_2 \neq 0$ when there is no further class), the same record identifies each contribution $\kappa q_i$. If instead the memory rates are distinct and every $\check w_i \neq 0$, prices and tagged flows together identify every $\kappa_i$.
  \item[(vi)] \emph{{Stability with impacts of both signs.}} $\check S < 1$ is necessary for a stationary law. When some $\check w_i < 0$ it is not sufficient: the condition is that $1 - z (a + \sum_{{m \ge 0}} \check k_m z^m)$ has no zero in $|z| \le 1$ (Section~\ref{{S-sec:mixed_sign}}). If $\sup_\omega |a + \sum_{{m \ge 0}} \check k_m e^{{-i \omega m}}| < 1$, the economy is stable, and it stays stable under every uniform cut.
\end{{enumerate}}
\end{{proposition}}

\begin{{proof}}
\emph{{(i).}} With zero initial states, or in a stationary record, $y_{{i,t-1}} = \eta_i \sum_{{j \ge 0}} r_i^j x_{{t-1-j}}$, so $\kappa_i q_i y_{{i,t-1}} = \sum_{{j \ge 0}} \kappa_i w_i r_i^j x_{{t-1-j}}$; summing over classes gives the displayed recursion, in which the classes enter through $(\check k_m)_m$ alone. The response to a unit probe at date~0 is $\upsilon_0 = \kappa_0$, $\upsilon_t = a \upsilon_{{t-1}} + \sum_{{m < t}} \check k_m \upsilon_{{t-1-m}}$, which gives $\check k_{{t-1}}$ from $\upsilon_0, \dots, \upsilon_t$ and $\check k_0, \dots, \check k_{{t-2}}$ because $\upsilon_0 \neq 0$. The generating function $\sum_m \check k_m z^m = \sum_i \check w_i / (1 - r_i z)$ is rational with poles at the points $1 / r_i$, so the taps determine $\check M$, signed or not. The rescaled economy has $(\kappa_i / c_i)(c_i w_i) = \check w_i$. The two examples are $c_i > 0$ and $c_i = -1$.

\emph{{(ii).}} With a common impact, $\check w_i = \kappa w_i$. With $\check q_i \ge 0$, put $q'_i = \check q_i$ and $\kappa' = 1$, and measure the probe in units of its own impact; the recursion is that of main-text~\eqref{{M-eq:baseline}} for a positive population.

\emph{{(iii) and (iv).}} The cut replaces $q_i$ by $\theta q_i$, hence $\check w_i$ by $\theta \check w_i$ and $\check S - a$ by $\theta (\check S - a)$. A halt of class $d$ sets $q_d = 0$ and removes the term $\kappa_d q_d$ from $\check S$. The rate in~(iii) is~(ii) applied to Main Theorem~\ref{{M-n:separation}}(i).

\emph{{(v).}} Two classes with one memory rate and the same initial state have the same signal, $y_{{1,t}} = y_{{2,t}} = y_t$. They enter the price recursion through $(\kappa_1 q_1 + \kappa_2 q_2) y_{{t-1}}$, and their flows are $q_1 y_t$ and $q_2 y_t$. The second economy has the same $\kappa_1 q_1 + \kappa_2 q_2$, hence the same prices and the same flows, path by path. After a halt of class~1 the budgets are $a + \kappa_2 q_2$ and $a + \kappa_2 q_2 - d$, plus the other classes' common terms. With a common impact, the flows give $q_1$, $q_2$ and the memory rate, and the first tap gives $\check k_0$, which is $\kappa$ times the total merged weight ($\kappa (w_1 + w_2)$ when there is no further class), hence $\kappa$. With distinct memory rates and nonzero $\check w_i$, prices give the atoms $(r_i, \check w_i)$ by~(i), the flows give $(r_i, w_i)$ with $w_i \neq 0$, and $\kappa_i = \check w_i / w_i$.

\emph{{(vi).}} Put $A(z) = 1 - z (a + \sum_m \check k_m z^m)$, which is real and continuous on $[0, 1]$ with $A(0) = 1$ and $A(1) = 1 - \check S$. If $\check S \ge 1$ it has a zero in $(0, 1]$, and there is no stationary law. For insufficiency take $a = 0$ and one class with $r = 1/2$ and $\check w = -2$: then $\check S = -4$, while $A(-1) = 1 - 2 / (3/2) < 0$ and $A(0) = 1$, so $A$ has a zero in $(-1, 0)$. Last, $g(z) = a + \sum_m \check k_m z^m$ is analytic on a neighborhood of the closed unit disk; if $|g| < 1$ on the circle then $|z g(z)| < 1$ on the disc by the maximum principle, so $A$ has no zero there. After a cut the gain is $(1 - \theta) a + \theta g$, of modulus at most $(1 - \theta) a + \theta \sup |g| < 1$.
\end{{proof}}

\paragraph{{What the proposition changes.}} Three statements of the paper stand as they are, with $\check M$ in place of $\kappa M$: prices reveal an aggregate kernel and no more (part~(i)); a uniform cut needs only the budget (part~(iii)); and telling apart populations whose impact-weighted measures share their low moments costs what Main Theorem~\ref{{M-n:cost}} says, when the impact-weighted weights are nonnegative (part~(ii)). One statement changes. Main Theorem~\ref{{M-n:separation}}(iv) says that verified tags remove the spacing penalty for the weights. With a common impact the weights are the contributions, up to one number. With class-specific impacts they are not: each contribution $\kappa_i q_i$ also needs its own impact, which only prices carry. Part~(v) is the limit case. When two classes share a memory, prices and tags together leave the split of their joint contribution undetermined, so the effect of halting one of them is not identified, and its sign may not be either (part~(iv)). In the model's flows, which are exact filters of prices, this is exact. When class flows also have a component unrelated to prices, as the estimated rules of Main Section~\ref{{M-sec:taiwan}} do, that component identifies each $\kappa_i$, at a rate set by its variance.

\paragraph{{A structural reading.}} In the dealer equilibrium of Main Theorem~\ref{{M-n:thm_inventory}} the dealers price total order flow and do not see classes, so one unit of flow has one impact. Impacts can differ across classes when the classes reach the dealers differently. Suppose class $i$ sends the share $e_i \ge 0$ of its flow to the dealer sector and the rest is crossed outside it. The dealers then absorb $\sum_i e_i u_{{i,t}}$, which is the flow of a positive population with activity weights $e_i q_i$. Main Theorem~\ref{{M-n:thm_inventory}} applies to that population as printed: the equilibrium $(\kappa, D, V)$ depends on the classes through the Stieltjes transform of $\sum_i e_i w_i \delta_{{r_i}}$ alone, and $\kappa_i = \kappa e_i$. With $e_i = 1$ for every class it is the theorem itself. This is a reading and not a model of order execution, which the paper does not have; in particular it does not derive a negative impact.

\paragraph{{The printed Taiwan estimates.}} Design~C1 of Table~\ref{{tab:hetimpact}} puts the paper's printed point estimates for 2013--2016 into the model of this section: persistences ${s['c1_r']}$ and price responses ${s['c1_w']}$ for foreign investors, investment trusts and dealers (Main Table~\ref{{M-tab:taiwan}}), class-specific impacts ${s['c1_kappa']}$ (Section~\ref{{S-app:barrier}}), and $a = {s['c1_a']}$. It is arithmetic on printed numbers with one lag in place of the estimated five: no data file is read and nothing is re-estimated. The impact-weighted weights are ${s['c1_omega']}$ and the contributions ${s['c1_contrib']}$, which sum to ${s['c1_total']}$. All three are positive at the point estimates. The dealers' is positive because their impact and their price response are both negative, so that halting them changes the budget by ${s['c1_halt_change']}$. The printed interval for the dealers' impact contains zero, so the sign of their contribution is not determined by the data. At the point estimates $\check M$ is a positive measure and part~(ii) applies.

\paragraph{{Numerical check.}} With $\kappa_i = \lambda$ for every class, $\lambda \in \{{{s['a_lams']}\}}$ and $K \in \{{{s['a_Ks']}\}}$, the kernel, the price impulse response, the budget and the spectrum computed class by class agree with the common-impact formulas to within ${s['a_rows']}$. The roots of the dealer system of Main Theorem~\ref{{M-n:thm_inventory}}(i) with $e_i = 1$, found by a routine written for this check, agree with those of the routine used for the main text to within ${s['a_dealer']}$. The Gauss and Gauss--Radau pair of Main Theorem~\ref{{M-n:cost}} still agrees on every moment through degree $2K - 2$ (largest difference ${s['a_hard']}$), and its first unmatched moment is $\lambda$ times the common-impact one. Over ${s['b_draws']}$ random rescalings $c_i$, the impulse response, the spectrum and the divergence rate between the two price laws agree to within ${s['b_worst']}$. For part~(v), with $a = {s['d_a']}$, a common memory rate ${s['d_r']}$, activity weights ${s['d_q']}$ and $d = {s['d_d']}$, the economies with impacts ${s['d_k1']}$ and ${s['d_k2']}$ have covariances of prices and tagged flows that agree to within ${s['d_cov']}$ and the same budget ${s['d_S']}$; after a halt of class~1 the budgets are ${s['d_h1']}$ and ${s['d_h2']}$. Table~\ref{{tab:hetimpact}} reports two three-class economies in which the dealers' impact is negative and the trusts' is the largest. In C2 the dealers follow the trend, so $\check M$ is signed and halting the dealers raises the budget. In both, a stationary law exists and the autocovariances of simulated prices at lags $0$ to ${s['lags']}$ agree with those computed from $\check k$ alone. The rule was fixed before the run: ${s['reps']}$ paths of length ${s['T']}$ started from the stationary law, seed ${s['seed']}$, and every standardized difference below $4$ in absolute value. The script is \nolinkurl{{heterogeneous_impact_check.py}}; the saved results are its first run with this rule.

\begin{{table}}[!htbp]
\centering
\caption{{Two three-class economies with class-specific impacts (foreign investors, investment trusts, dealers).}}
\label{{tab:hetimpact}}
\small
\begin{{tabularx}}{{\linewidth}}{{@{{}}p{{0.36\linewidth}}>{{\raggedright\arraybackslash}}X>{{\raggedright\arraybackslash}}X@{{}}}}
\toprule
 & C1: printed Taiwan point estimates & C2: stress design, same signs of the impacts\\
\midrule
Persistence $a$ & ${s['c1_a']}$ & ${s['c2_a']}$\\
Memory rates $r_i$ & ${s['c1_r']}$ & ${s['c2_r']}$\\
Merged weights $w_i$ & ${s['c1_w']}$ & ${s['c2_w']}$\\
Impacts $\kappa_i$ & ${s['c1_kappa']}$ & ${s['c2_kappa']}$\\
Impact-weighted weights $\check w_i$ & ${s['c1_omega']}$ & ${s['c2_omega']}$\\
Contributions $\kappa_i q_i$ & ${s['c1_contrib']}$ & ${s['c2_contrib']}$\\
Budget $\check S$ & ${s['c1_S']}$ & ${s['c2_S']}$\\
Budget after a halt of dealers & ${s['c1_halt']}$ & ${s['c2_halt']}$\\
Spectral radius of the state matrix & ${s['c1_rho']}$ & ${s['c2_rho']}$\\
Smallest modulus of a root of $1 - z (a + \sum_m \check k_m z^m)$ & ${s['c1_root']}$ & ${s['c2_root']}$\\
Largest standardized difference of the autocovariances, lags $0$ to ${s['lags']}$ & ${s['c1_maxz']}$ & ${s['c2_maxz']}$\\
Share of those differences below $2$ & ${s['c1_share2']}\%$ & ${s['c2_share2']}\%$\\
\bottomrule
\end{{tabularx}}

\vspace{{2pt}}\parbox{{\linewidth}}{{\footnotesize The standardized difference at a lag is the mean over paths of the lagged product of prices, minus the autocovariance computed from $\check k$, divided by the Monte Carlo standard error. Differences at neighboring lags are strongly correlated, most of all in C1, where prices are persistent. The autocovariances from $\check k$ agree with those from the state recursion to within ${s['c1_lyap']}$ (C1) and ${s['c2_lyap']}$ (C2) in relative terms.}}
\end{{table}}

\paragraph{{What is machine-checked.}} The Lean file of this section proves eleven statements in Lean~4, each from the axioms \texttt{{propext}}, \texttt{{Classical.choice}} and \texttt{{Quot.sound}} alone and with no \texttt{{sorry}} (Table~\ref{{tab:newlean}}): the invariance of the kernel and of the budget under the rescaling of part~(i); the reduction of part~(ii) for a common impact; the kernel and the budget after a uniform cut; the budget after a halt and the condition under which a halt raises it; for two classes with one memory, that the shifted impacts leave their joint term in the price recursion unchanged and move the budget after a halt by $d$; and the bound on the loop gain after a cut. Proved on paper only: that the law of prices is a function of the kernel, the recovery of a signed measure from its taps, the two identification claims at the end of part~(v), the necessity of $\check S < 1$, and the step from the bound on the loop gain to stability.

"""


SUPP_OLD = (r"With them the foreign and trust contributions are $0.0013$ $[0.0010, 0.0016]$ and $0.0013$ "
            r"$[0.0011, 0.0017]$, and the total is $0.0026$ $[0.0022, 0.0031]$.")
SUPP_NEW = (SUPP_OLD + r" Section~\ref{T-app:hetimpact} extends the theory to class-specific impacts of either sign: "
            r"prices then identify the impact-weighted kernel and not impacts and weights separately "
            r"(Proposition~\ref{T-prop:hetimpact}).")

# Main text, Section 8.2, first qualification. The main text is at its cap of 40 pages; the pointer replaces words.
MAIN_OLD = (r"With class-specific impacts the foreign and trust contributions are both about $0.0013$, so the "
            r"ranking in Table~\ref{tab:taiwan} rests on the rejected restriction.")
MAIN_NEW = (r"With class-specific impacts the foreign and trust contributions are both about $0.0013$, so the "
            r"ranking in Table~\ref{tab:taiwan} rests on the rejected restriction "
            r"(Proposition~\ref{T-prop:hetimpact} treats such impacts).")

NEWLEAN_ANCHOR = ('\\bottomrule\n\\end{longtable}}\n\n'
                  r'\section{Claims register with Lean declaration names}\label{app:claims_full}')


def newlean_row():
    n = {x: tt(x) for x in LEAN_NAMES}
    return (r"Proposition~\ref{prop:hetimpact} & part~(i), the kernel and the budget are unchanged when each "
            r"class's impact is divided by $c_i \neq 0$ and its weights are multiplied by $c_i$ ("
            + n['impactKernel_rescale'] + ', ' + n['impactBudget_rescale'] + r"); part~(ii) for a common impact ("
            + n['impactKernel_common'] + ', ' + n['impactBudget_common'] + r"); part~(iii), the kernel and the "
            r"budget after a uniform cut (" + n['impact_uniform_cut_kernel'] + ', ' + n['impact_uniform_cut_budget']
            + r"); part~(iv) (" + n['halt_budget'] + ', ' + n['halt_raises_iff'] + r"); part~(v), the joint term "
            r"of two classes with one memory and the budgets after a halt (" + n['same_memory_flow'] + ', '
            + n['same_memory_halt_gap'] + r"); part~(vi), the loop gain after a cut (" + n['small_gain_cut']
            + r") (\nolinkurl{PublicationRevision75.lean}, with a correspondence note) & that the law of prices "
            r"is a function of the kernel; recovery of a signed measure from its taps; the two identification "
            r"claims at the end of part~(v); necessity of $\check S < 1$; from the bound on the loop gain to "
            r"stability (maximum principle)\\" + '\n')


MAPPING_ROW_75 = (
    r"""Revision 75 (4 December 2026) & Technical Appendix Proposition T16.1, class-specific price impact: the """
    r"""rescaling of part (i), the common-impact reduction of part (ii), uniform cuts and halts (parts (iii) and """
    r"""(iv)), the two classes with one memory of part (v) and the loop gain after a cut in part (vi) """
    r"""(\nolinkurl{PublicationRevision75.lean}, with a correspondence note) & that prices depend on the kernel """
    r"""alone; recovery of a signed measure from its taps; identification with distinct memories; stability from """
    r"""the loop-gain bound\\""")


def mapping_table():
    """One more row of the archive table lean_mapping_table.tex, after the row of Revision 74."""
    p = HERE / 'lean_mapping_table.tex'
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if t.count(end) != 1 or 'Revision 74 ' not in t or 'Revision 75' in t:
        raise SystemExit('hetimpact_1204 [mapping_table]: unexpected state of lean_mapping_table.tex')
    p.write_text(t.replace(end, MAPPING_ROW_75 + '\n' + end))


if __name__ == '__main__':
    print(json.dumps(strings(), indent=1))
