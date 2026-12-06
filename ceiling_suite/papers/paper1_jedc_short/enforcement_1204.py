"""Fix 13 of the master revision plan of 4 December 2026: audits with fines, and repeated surveillance.

Adds Technical Appendix Section `app:enforcement` with Propositions `prop:auditfine` and `prop:repeated`, their
proofs, two tables, and the list of what is machine-checked (PublicationRevision77.lean). One pointer in the main
text (Section 7), one in the supplement, and one clause in the scope paragraph of Section `app:relabel`.

Every number of the section is read from ceiling_suite/p1_theory/enforcement_results.json (the single official run of
enforcement_check.py). Test T13.1 compares the strings below with a fresh run. The pass aborts if the results file
does not say what the text says.
"""
import json
import math
from pathlib import Path

from lucas_1204 import tt

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
RES = THEORY / 'enforcement_results.json'

LEAN_NAMES = ('audit_route_optimal', 'audit_truthful_iff', 'audit_truthful_strict', 'audit_welfare_le',
              'audit_welfare_eq_iff', 'audit_full_value_iff', 'audit_beyond_gap', 'audit_beyond_gap_le',
              'stake_rearrange', 'punish_value', 'continuation_gap', 'separation_threshold', 'grim_threshold',
              'finite_threshold', 'separate_of_nonpos_stake', 'crowd_of_pos_stake', 'supervisor_value_pos_iff',
              'myopic_stake_bound', 'stake_stays_high')


def load():
    return json.loads(RES.read_text())


def _pow10(x):
    """1e4 -> 10^{4}; 0.01 -> 10^{-2}; 1 -> 1; 100 -> 100."""
    if x in (1.0, 100.0):
        return f'{x:.0f}'
    e = round(math.log10(x))
    if abs(10.0 ** e - x) > 1e-12 * x:
        raise SystemExit(f'enforcement_1204: {x} is not a power of ten')
    return rf'10^{{{e}}}'


def _ceil_sci(x):
    """An upper bound for a small positive number, as a power of ten: 1.8e-16 -> 10^{-15}."""
    if x <= 0:
        return '0'
    return rf'10^{{{math.ceil(math.log10(x))}}}'


def strings(d=None):
    """Every number of the section, as printed. Test T13.1 compares these with a fresh run."""
    d = d or load()
    if d['dry']:
        raise SystemExit('enforcement_1204: the results file is a dry run')
    a, b = d['part_a'], d['part_b']
    if not (d['T13_1_passed'] and a['passed'] and b['passed'] and all(a['checks'].values())
            and all(b['checks'].values()) and not b['threshold_disagreements']):
        raise SystemExit('enforcement_1204: the saved run is not the outcome the text describes')
    s = {'economies': str(a['economies']), 'below': str(a['below_threshold']),
         'above': str(a['at_or_above_threshold']), 'grid_above': _ceil_sci(a['worst']['grid_above']),
         'grid_below': _ceil_sci(a['worst']['grid_below_rel']), 'policy_gap': _ceil_sci(a['worst']['policy_gap']),
         'no_audit_gap': _ceil_sci(a['worst']['no_audit_gap']),
         'shortfall': f"{100 * a['smallest_relative_shortfall_below_threshold']:.2f}",
         'fines': [f'{x:g}' for x in a['fines_over_gain']], 'costs': [_pow10(x) for x in a['routing_costs']]}
    if a['fines_over_gain'] != [0.0, 0.25, 0.5, 0.75, 1.0, 1.25] or a['routing_costs'] != [1e-4, 1e-2, 1.0, 100.0]:
        raise SystemExit('enforcement_1204: the table grid is not the one the text describes')
    tab = {}
    for e in a['table']:
        tab[e['name']] = {'chi': f"{e['chi']:g}", 'nH': f"{e['nH']:g}", 'nB': f"{e['nB']:g}", 'bH': f"{e['bH']:g}",
                          'VA': f"{e['V_A']:.2f}", 'nbar': f"{e['nbar']:.2f}",
                          'ratio': [[f'{x:.3f}' for x in row] for row in e['ratio']],
                          'hiding': [[f'{x:.3f}' for x in row] for row in e['hiding_share']]}
        # what the text says about the table: cheap routing gives min(1, fine / gain) and nothing is routed
        cheap = e['ratio'][0]
        if any(abs(x - min(1.0, f)) > 5e-4 for x, f in zip(cheap, a['fines_over_gain'])):
            raise SystemExit('enforcement_1204: the cheap-routing row is not min(1, fine / gain)')
        if any(h > 0 for h in e['hiding_share'][0][1:]):
            raise SystemExit('enforcement_1204: routing with a positive fine in the cheap-routing row')
        if any(abs(x - 1) > 1e-12 for row in e['ratio'] for x in row[4:]):
            raise SystemExit('enforcement_1204: the value at and above the threshold is not the audit-trail value')
    s['table'] = tab
    dz = b['design']
    s['design'] = {k: f'{dz[k]:g}' for k in ('n', 'c', 'delta0', 'c_d', 'alpha', 'L', 'V_det', 'cost', 'K')}
    hold, pts = b['threshold_points_where_the_inequality_holds'], b['threshold_points']
    s.update({'points': str(pts), 'hold': str(hold), 'fail': str(pts - hold),
              'stay': str(b['inequality_fails_distance_within_one_step_of_delta0']),
              'crowd': str(b['inequality_fails_distance_below_half_delta0']),
              'between': str(pts - hold - b['inequality_fails_distance_below_half_delta0']
                             - b['inequality_fails_distance_within_one_step_of_delta0']),  # round 4 (R4-006)
              'gap_formula': _ceil_sci(b['largest_error_of_the_gap_formula']),
              'grid_points': f"{b['grid_points']:,}".replace(',', '{,}')})
    if b['largest_gap_to_static_response_at_effective_stake'] != 0.0:
        raise SystemExit('enforcement_1204: the solved distance is not the static response at the effective stake')
    md = {}
    for row in b['min_discount_table']:
        md[f"{row['B_over_L']:g}"] = {T: ('none' if v is None else f'{v:.3f}') for T, v in row['min_discount'].items()}
    s['min_discount'] = md
    myo = []
    for row in b['myopic_limit']:
        myo.append({'N': _pow10(row['N']), 'static': f"{row['static_distance']:.6f}",
                    'static_payoff': f"{row['static_stage_payoff']:.4f}",
                    'path': [(_pow10(p['dS']) if p['dS'] < 0.01 else f"{p['dS']:g}", f"{p['distance']:.6f}",
                              f"{p['stake']:.4f}") for p in row['path']]})
    s['myopic'] = myo
    nc = {}
    for row in b['no_collapse']:
        key = _pow10(row['N'])
        nc.setdefault(key, {'static': f"{row['static_committed_payoff']:.4f}", 'values': {}})
        nc[key]['values']['inf' if row['T'] is None else str(row['T'])] = f"{row['supervisor_value']:.2f}"
        if not row['separates']:
            raise SystemExit('enforcement_1204: a no-collapse row does not separate')
    s['no_collapse'] = nc
    return s


def tex_section():
    s = strings()
    t, dz = s['table'], s['design']
    if set(t) != {'E1', 'E2', 'E3'} or float(t['E1']['nbar']) < 0 or float(t['E2']['nbar']) >= 0:
        raise SystemExit('enforcement_1204: the table economies are not the ones the text describes')

    def block(name):
        e = t[name]
        return '\n'.join(rf"${c}$ & " + ' & '.join(f'${x}$' for x in row) + r'\\'
                         for c, row in zip(s['costs'], e['ratio']))

    head = ' & '.join(f'${f}$' for f in s['fines'])
    md = s['min_discount']
    md_rows = '\n'.join(rf"${k}$ & " + ' & '.join('none' if md[k][T] == 'none' else f'${md[k][T]}$'
                                                 for T in ('1', '5', '20', 'inf')) + r'\\' for k in md)
    nc = s['no_collapse']
    vals = sorted({v for row in nc.values() for v in row['values'].values()})
    if len(vals) != 1:
        value_text = ('between $' + min(vals) + '$ and $' + max(vals) + '$')
    else:
        value_text = '$' + vals[0] + '$'
    nc_static = ', '.join(rf"${nc[k]['static']}$ at $N = {k}$" for k in nc)
    m6 = s['myopic'][0]
    path = ', '.join(rf"${dist}$ at $\delta_S = {dS}$" for dS, dist, _ in m6['path'])
    out = rf"""\section{{Audits with fines, and repeated surveillance}}\label{{app:enforcement}}

\noindent In this section $S$, $K$, $T$ and $B$ have local meanings, stated where each appears (a stake, the supervisor's loss, a restriction length, a loss or a constant); they are not the budget, the number of groups and the record length of the main text. Two results of Main Section~\ref{{M-sec:supervision}} describe how a record loses its value when traders respond to it. By Main Proposition~\ref{{M-n:relabelmain}}, class tags are worth nothing when routing through another label is cheap. By Main Theorem~\ref{{M-n:crowding}}(iii), a supervisor that commits to a monitoring level in a one-shot game does not monitor, because the group it watches crowds toward its neighbor. In both, the supervisor has one instrument and one period. This section gives it a second instrument in the first game (audits of routed activity, with fines) and further periods in the second (a rule that answers an uninformative record with a restriction). Each extension has a threshold. Above it the earlier result is reversed, and the earlier result is recovered as the new instrument vanishes.

\paragraph{{Audits and fines: setting.}} Keep the setting and the notation of Supplement Proposition~\ref{{S-n:relabel}}. In addition, the activity that a harmful trader routes through a benign label is audited with probability $p_{{\mathrm a}} \in [0, 1]$, an audit reveals the routing, and an audited trader pays a fine $f \ge 0$ per routed unit. Write $\pi = p_{{\mathrm a}} f$ for the expected fine per routed unit. Fines are transfers and do not enter welfare. The cost of auditing is treated as a fixed cost, to be set against the gain like $F_C$. With label gap $d = \theta_{{\mathcal B}} - \theta_{{\mathcal H}}$, a harmful trader chooses $z \in [0, 1]$ to maximize $b_{{\mathcal H}}(\theta_{{\mathcal H}} + z d) - \pi z - c_{{\mathrm R}} z^2 / 2$. Let $V_C(c_{{\mathrm R}}, \pi)$ be the welfare gain of the best class-tag policy over the uniform cut, so that $V_C(c_{{\mathrm R}}, 0)$ is the $V_C(c_{{\mathrm R}})$ of Proposition~\ref{{S-n:relabel}}, and let $d_0 = \pi / b_{{\mathcal H}}$.

\begin{{proposition}}[Audits and fines]\label{{prop:auditfine}}
In this setting, for every $c_{{\mathrm R}} > 0$:
\begin{{enumerate}}
  \item[(i)] \emph{{Routing.}} Harmful traders route $z^* = \min\{{1, (b_{{\mathcal H}} d - \pi)^+ / c_{{\mathrm R}}\}}$. Truthful tagging, $z = 0$, is their unique best response if and only if $\pi \ge b_{{\mathcal H}} d$.
  \item[(ii)] \emph{{Threshold.}} Class tags attain the value of an owner-linked audit trail, $V_C(c_{{\mathrm R}}, \pi) = V_A$, if and only if $\pi \ge b_{{\mathcal H}}$. The policy is then $(\theta_{{\mathcal H}}, \theta_{{\mathcal B}}) = (0, 1)$ and nothing is routed. If $\pi < b_{{\mathcal H}}$, then $V_C(c_{{\mathrm R}}, \pi) < V_A$.
  \item[(iii)] \emph{{Value below the threshold.}} Let $\pi < b_{{\mathcal H}}$. If $\bar n \ge 0$, one optimum sets $\theta_{{\mathcal B}} = 1$ and the label gap $d_0 + e^*$ with $e^* = \min\{{1 - d_0,\ \alpha_{{\mathcal H}} g (1 - \pi / c_{{\mathrm R}})^+\}}$, and
  \[
    V_C(c_{{\mathrm R}}, \pi) = \chi \Bigl\{{ \alpha_{{\mathcal H}} d_0 + \alpha_{{\mathcal H}} \Bigl(1 - \frac{{\pi}}{{c_{{\mathrm R}}}}\Bigr) e^* - \frac{{(e^*)^2}}{{2 g}} \Bigr\}} .
  \]
  If $\bar n < 0$, it sets $\theta_{{\mathcal H}} = 0$ and $\theta_{{\mathcal B}} = d_0 + e^*$ with $e^* = \min\{{1 - d_0,\ (g / \chi)(s_{{\mathcal B}} - \chi \alpha_{{\mathcal H}} \pi / c_{{\mathrm R}})^+\}}$, and
  \[
    V_C(c_{{\mathrm R}}, \pi) = s_{{\mathcal B}} d_0 + \Bigl(s_{{\mathcal B}} - \frac{{\chi \alpha_{{\mathcal H}} \pi}}{{c_{{\mathrm R}}}}\Bigr) e^* - \frac{{\chi (e^*)^2}}{{2 g}} .
  \]
  In both cases the routed share is $b_{{\mathcal H}} e^* / c_{{\mathrm R}} < 1$.
  \item[(iv)] \emph{{Bounds and limits.}} $V_C(c_{{\mathrm R}}, \pi)$ is nondecreasing in $\pi$, and
  \[
    \max\Bigl\{{ V_C(c_{{\mathrm R}}, 0),\ V_A \min\Bigl(1, \frac{{\pi}}{{b_{{\mathcal H}}}}\Bigr) \Bigr\}} \;\le\; V_C(c_{{\mathrm R}}, \pi) \;\le\; \min\Bigl\{{ V_A,\ V_C(c_{{\mathrm R}}, 0) + V_A \frac{{\pi}}{{b_{{\mathcal H}}}} \Bigr\}} .
  \]
  Hence $V_C(c_{{\mathrm R}}, \pi) \to V_C(c_{{\mathrm R}}, 0)$ as $\pi \to 0$; $V_C(c_{{\mathrm R}}, \pi) \to 0$ as $\pi$ and $c_{{\mathrm R}}$ tend to zero together; and $V_C(c_{{\mathrm R}}, \pi) \to V_A \min(1, \pi / b_{{\mathcal H}})$ as $c_{{\mathrm R}} \to 0$ at a fixed $\pi$.
\end{{enumerate}}
\end{{proposition}}

\begin{{proof}}
(i) The objective is strictly concave in $z$ with derivative $b_{{\mathcal H}} d - \pi - c_{{\mathrm R}} z$, so its maximizer on $[0, 1]$ is the point of $[0, 1]$ nearest to $(b_{{\mathcal H}} d - \pi) / c_{{\mathrm R}}$. That point is $0$ exactly when $b_{{\mathcal H}} d \le \pi$, and then every $z > 0$ is strictly worse.

(ii) and (iii). Write $\theta_{{\mathcal B}} = \theta_{{\mathcal H}} + d$. Welfare is $\chi n_{{\mathcal H}}(\theta_{{\mathcal H}} + z^* d) + s_{{\mathcal B}} \theta_{{\mathcal B}} - \chi c_{{\mathrm R}} (z^*)^2 / 2 = \bar n\, \theta_{{\mathcal H}} + G(d)$ with $G(d) = s_{{\mathcal B}} d - \chi \alpha_{{\mathcal H}} z^* d - \chi c_{{\mathrm R}} (z^*)^2 / 2$, and $z^*$ depends on the policy through $d$ only. For a given gap, welfare is linear in $\theta_{{\mathcal H}} \in [0, 1 - d]$, so an optimum has $\theta_{{\mathcal H}} = 1 - d$ when $\bar n \ge 0$ and $\theta_{{\mathcal H}} = 0$ when $\bar n < 0$. The gain over the uniform cut is then $\chi\{{\alpha_{{\mathcal H}} d (1 - z^*) - c_{{\mathrm R}} (z^*)^2 / 2\}}$ in the first case and $G(d)$ in the second. For $d \le d_0$ nothing is routed and the gain is $V_A d$ in both cases, which increases with $d$. If $\pi \ge b_{{\mathcal H}}$, then $d_0 \ge 1$, the optimum is $d = 1$ with gain $V_A$, and by~(i) nothing is routed. Let $\pi < b_{{\mathcal H}}$ and $d = d_0 + e$ with $0 \le e \le 1 - d_0$, so that $z^* = \min\{{1, b_{{\mathcal H}} e / c_{{\mathrm R}}\}}$. For $e \le c_{{\mathrm R}} / b_{{\mathcal H}}$ the gains are the two quadratics displayed in~(iii) with $e$ in place of $e^*$. They are strictly concave in $e$, with unconstrained maximizers $\alpha_{{\mathcal H}} g (1 - \pi / c_{{\mathrm R}})$ and $(g / \chi)(s_{{\mathcal B}} - \chi \alpha_{{\mathcal H}} \pi / c_{{\mathrm R}})$. Both are below $c_{{\mathrm R}} / b_{{\mathcal H}}$, because $\alpha_{{\mathcal H}} g = \alpha_{{\mathcal H}} c_{{\mathrm R}} / \{{b_{{\mathcal H}} (2 \alpha_{{\mathcal H}} + b_{{\mathcal H}})\}}$ and, when $\bar n < 0$, $s_{{\mathcal B}} < \chi \alpha_{{\mathcal H}}$. For $e \ge c_{{\mathrm R}} / b_{{\mathcal H}}$ everything is routed and the gain is $-\chi c_{{\mathrm R}} / 2$ in the first case and $\bar n d - \chi c_{{\mathrm R}} / 2$ in the second, both negative. So the maximizer is the $e^*$ of~(iii), and the routed share is $b_{{\mathcal H}} e^* / c_{{\mathrm R}} < 1$. Finally each quadratic is at most $V_A (d_0 + e) - \chi e^2 / (2 g)$, which is below $V_A$ when $e > 0$ because $d_0 + e \le 1$, and equals $V_A d_0 < V_A$ at $e = 0$. So $V_C(c_{{\mathrm R}}, \pi) < V_A$ when $\pi < b_{{\mathcal H}}$.

(iv) At a fixed policy the routed share falls as $\pi$ rises, and welfare falls with the routed share, since its derivative in $z$ is $\chi n_{{\mathcal H}} d - \chi c_{{\mathrm R}} z \le 0$. So the best welfare is nondecreasing in $\pi$, which gives the first lower bound. The second is the gain at the gap $\min(1, d_0)$, where nothing is routed. For the upper bound, $V_A$ is the gain when nothing can be routed, and no policy does better (welfare is at most $s_{{\mathcal B}}$); and leaving out the terms in $\pi / c_{{\mathrm R}}$ from the quadratics of~(iii) leaves $V_A d_0$ plus the gain without audits at the gap $e$, which is at most $V_C(c_{{\mathrm R}}, 0)$. The limits follow from the bounds and from $V_C(c_{{\mathrm R}}, 0) \to 0$ as $c_{{\mathrm R}} \to 0$ (Proposition~\ref{{S-n:relabel}}(iii)).
\end{{proof}}

\paragraph{{Reading.}} The threshold is the private gain. An expected fine on a routed unit deters routing exactly when it is at least what routing earns, $b_{{\mathcal H}}$ per unit of label gap, and the routing cost does not enter. Cheap relabeling, the case in which Main Proposition~\ref{{M-n:relabelmain}} makes class tags worthless, is therefore the case in which audits do the most: as $c_{{\mathrm R}} \to 0$ the tag value is $V_A \min(1, \pi / b_{{\mathcal H}})$, and it is positive for every positive expected fine. Table~\ref{{tab:auditfine}} shows this on two economies. The logic is that of Becker (1968): what deters is the product $p_{{\mathrm a}} f$, so a supervisor for which audits are costly and fines are not would audit rarely and fine heavily. What limits this is what can be collected. If each trader identifier carries a stake $S$ per unit of activity and a fine cannot exceed it, then $f \le S$, the tag value reaches $V_A$ only if $p_{{\mathrm a}} S \ge b_{{\mathcal H}}$, and when $S \ge b_{{\mathcal H}}$ the smallest audit probability that achieves it is $b_{{\mathcal H}} / S$. With no stake nothing can be collected and Main Proposition~\ref{{M-n:relabelmain}} stands as it is. A fine that is convex in the routed share, $f z + \phi z^2 / 2$, leaves the threshold where it is, because the threshold is set by the fine on the first routed unit; below the threshold it lowers the routed share to $(b_{{\mathcal H}} d - \pi)^+ / (c_{{\mathrm R}} + p_{{\mathrm a}} \phi)$.

\begin{{table}}[!htbp]
\centering\small
\caption{{The value of class tags with audits and fines, as a share of the audit-trail value: $V_C(c_{{\mathrm R}}, \pi) / V_A$ from the closed form of Proposition~\ref{{prop:auditfine}}. Economy~1: $\chi = {t['E1']['chi']}$, $n_{{\mathcal H}} = {t['E1']['nH']}$, $n_{{\mathcal B}} = {t['E1']['nB']}$, $b_{{\mathcal H}} = {t['E1']['bH']}$ ($\bar n = {t['E1']['nbar']}$, $V_A = {t['E1']['VA']}$). Economy~2: $\chi = {t['E2']['chi']}$, $n_{{\mathcal H}} = {t['E2']['nH']}$, $n_{{\mathcal B}} = {t['E2']['nB']}$, $b_{{\mathcal H}} = {t['E2']['bH']}$ ($\bar n = {t['E2']['nbar']}$, $V_A = {t['E2']['VA']}$). The parameters are stated choices, not estimates. The first column, $\pi = 0$, is Proposition~\ref{{S-n:relabel}}; an entry of $0.000$ is positive and below $0.0005$.}}\label{{tab:auditfine}}
\begin{{tabular}}{{lcccccc}}
\toprule
 & \multicolumn{{6}}{{c}}{{Expected fine over private gain, $\pi / b_{{\mathcal H}}$}}\\
Routing cost $c_{{\mathrm R}}$ & {head}\\
\midrule
\multicolumn{{7}}{{l}}{{\emph{{Economy 1}} ($\bar n \ge 0$)}}\\
{block('E1')}
\multicolumn{{7}}{{l}}{{\emph{{Economy 2}} ($\bar n < 0$)}}\\
{block('E2')}
\bottomrule
\end{{tabular}}
\end{{table}}

\paragraph{{Limits of the audit result.}} An audit here reveals routing whenever it has taken place and never fines a benign trader. The supervisor knows the private gain $b_{{\mathcal H}}$; if it knows only a range, the threshold applies to the top of the range. The audit probability is not chosen inside the model, and the cost of audits is not modeled beyond the remark above. These are assumptions of the proposition and not results.

\paragraph{{Repeated surveillance: setting.}} Take the game of Supplement Proposition~\ref{{S-prop:endogenous_supervisor}} with the one-sided Gaussian test and a monitoring size $\alpha \in [\alpha_{{\min}}, \bar\alpha]$ held fixed. In a period the group chooses $\delta \in [0, \delta_0]$, the test rejects with probability $P_{{\mathrm d}}(\delta) = \Phi(\sqrt{{2 c N \delta^n}} - z_\alpha)$, which increases with $\delta$, a rejection costs the group $\mathcal{{L}}$, and the distortion costs it $c_{{\mathrm d}} (\delta_0 - \delta)^2$. Periods are $t = 0, 1, 2, \dots$, and the group and the supervisor discount by $\delta_S \in (0, 1)$. The supervisor commits to a rule. In a \emph{{normal}} period it monitors. If the test rejects, the inquiry takes place and the next period is normal. If the test does not reject, the next $T$ periods are a \emph{{restriction}}: no test is run, the group loses $B > 0$ per period and the supervisor $K \ge 0$ per period, and a normal period follows. The restriction stands for a blanket measure, such as the uniform cut, applied because the record does not tell the group from its neighbor. $T = \infty$ is a permanent restriction, a grim trigger. Write $a_T = (1 - \delta_S^T) / (1 - \delta_S)$ and $a_\infty = 1 / (1 - \delta_S)$, $P_1 = P_{{\mathrm d}}(\delta_0)$, and $v = V_{{\mathrm{{det}}}}(P_1 - \alpha) - C(\alpha)$ for the supervisor's payoff in a normal period in which the group is at $\delta_0$. $V_{{\mathrm n}}$ and $V_{{\mathrm p}}$ are the group's values at the start of a normal period and of a restriction.

\begin{{proposition}}[Repeated surveillance]\label{{prop:repeated}}
In this setting:
\begin{{enumerate}}
  \item[(i)] \emph{{Effective stake.}} In a normal period the group minimizes $\mathcal{{L}}_{{\mathrm{{eff}}}} P_{{\mathrm d}}(\delta) + c_{{\mathrm d}} (\delta_0 - \delta)^2$ with $\mathcal{{L}}_{{\mathrm{{eff}}}} = \mathcal{{L}} - \delta_S (V_{{\mathrm n}} - V_{{\mathrm p}})$: the one-shot problem of Theorem~\ref{{S-n:paradox}} with the inquiry cost replaced by $\mathcal{{L}}_{{\mathrm{{eff}}}}$. If the group behaves in the same way in every normal period, with rejection probability $P$ and one-period loss $\ell$, then
  \[
    V_{{\mathrm n}} - V_{{\mathrm p}} = \frac{{a_T (B - \ell)}}{{1 + \delta_S (1 - P) a_T}} .
  \]
  \item[(ii)] \emph{{Threshold.}} Full separation, $\delta = \delta_0$ in every normal period, is optimal for the group if and only if
  \[
    \delta_S\, a_T\, (B - \mathcal{{L}}) \ \ge\ \mathcal{{L}} ,
  \]
  which for a permanent restriction reads $\delta_S \ge \mathcal{{L}} / B$. The condition does not involve $N$, $\alpha$, $c$, $n$ or $c_{{\mathrm d}}$, and it fails for every $\delta_S$ and $T$ when $B \le \mathcal{{L}}$.
  \item[(iii)] \emph{{No collapse.}} If the condition of~(ii) holds, the supervisor's value of the rule at the start of a normal period is
  \[
    W_{{\mathrm n}} = \frac{{v - \delta_S (1 - P_1) K a_T}}{{(1 - \delta_S)\{{1 + \delta_S (1 - P_1) a_T\}}}} ,
  \]
  which is positive if and only if $v > \delta_S (1 - P_1) K a_T$. Since $P_1 \to 1$ as $N \to \infty$, it is positive for all large $N$ whenever $V_{{\mathrm{{det}}}}(1 - \alpha) > C(\alpha)$, whereas under high stakes the payoff of committing to $\alpha$ in the one-shot game is negative for large $N$ (Proposition~\ref{{S-prop:endogenous_supervisor}}(ii)).
  \item[(iv)] \emph{{Myopic limit.}} $|\delta_S (V_{{\mathrm n}} - V_{{\mathrm p}})| \le \delta_S \max(B, \mathcal{{L}}) / (1 - \delta_S)$. Hence $\mathcal{{L}}_{{\mathrm{{eff}}}} \to \mathcal{{L}}$ as $\delta_S \to 0$, the group's objective converges uniformly on $[0, \delta_0]$ to that of the one-shot game, and every limit of its optimal distances is optimal in the one-shot game. If $\{{\mathcal{{L}} - \delta_S \max(B, \mathcal{{L}}) / (1 - \delta_S)\}}(1 - \alpha) > c_{{\mathrm d}} \delta_0^2$, the effective stake is high in the sense of Proposition~\ref{{S-prop:endogenous_supervisor}}(i).
\end{{enumerate}}
\end{{proposition}}

\begin{{proof}}
The group faces a discounted decision problem with two kinds of period and one-period losses between $0$ and $\max(B, \mathcal{{L}} + c_{{\mathrm d}} \delta_0^2)$. Its values are therefore the unique bounded solution of
\[
  V_{{\mathrm p}} = -B a_T + \delta_S^T V_{{\mathrm n}}, \qquad V_{{\mathrm n}} = \max_{{\delta \in [0, \delta_0]}} \bigl\{{ -\mathcal{{L}} P_{{\mathrm d}}(\delta) - c_{{\mathrm d}} (\delta_0 - \delta)^2 + \delta_S [ P_{{\mathrm d}}(\delta) V_{{\mathrm n}} + (1 - P_{{\mathrm d}}(\delta)) V_{{\mathrm p}} ] \bigr\}}
\]
(with $\delta_S^T = 0$ for $T = \infty$), and a behavior that is the same in every normal period is optimal if and only if, at the values it generates, it attains the maximum.

(i) The expression in braces equals $\delta_S V_{{\mathrm p}} - \{{\mathcal{{L}}_{{\mathrm{{eff}}}} P_{{\mathrm d}}(\delta) + c_{{\mathrm d}} (\delta_0 - \delta)^2\}}$. For a behavior with rejection probability $P$ and loss $\ell$, $V_{{\mathrm n}} = -\ell + \delta_S [P V_{{\mathrm n}} + (1 - P) V_{{\mathrm p}}]$. With $\delta_S^T = 1 - (1 - \delta_S) a_T$ the first equation gives $V_{{\mathrm n}} - V_{{\mathrm p}} = B a_T + (1 - \delta_S) a_T V_{{\mathrm n}}$, the second gives $(1 - \delta_S) V_{{\mathrm n}} = -\ell - \delta_S (1 - P)(V_{{\mathrm n}} - V_{{\mathrm p}})$, and substituting the second into the first gives the formula.

(ii) Take the values generated by full separation, for which $P = P_1$ and $\ell = \mathcal{{L}} P_1$. If $\mathcal{{L}}_{{\mathrm{{eff}}}} \le 0$, then $\delta_0$ minimizes both terms of the one-period loss, because $P_{{\mathrm d}}$ increases with $\delta$; full separation attains the maximum and is optimal. If $\mathcal{{L}}_{{\mathrm{{eff}}}} > 0$, the derivative of the one-period loss at $\delta_0$ is $\mathcal{{L}}_{{\mathrm{{eff}}}} P_{{\mathrm d}}'(\delta_0) > 0$, so a slightly smaller distance is strictly better and full separation is not optimal. By~(i), $\mathcal{{L}}_{{\mathrm{{eff}}}} \le 0$ reads $\mathcal{{L}}\{{1 + \delta_S (1 - P_1) a_T\}} \le \delta_S a_T (B - \mathcal{{L}} P_1)$, in which the terms in $P_1$ cancel and leave $\mathcal{{L}} \le \delta_S a_T (B - \mathcal{{L}})$. With $a_\infty = 1 / (1 - \delta_S)$ this is $\mathcal{{L}} \le \delta_S B$.

(iii) Under full separation the supervisor's values solve $W_{{\mathrm n}} = v + \delta_S [P_1 W_{{\mathrm n}} + (1 - P_1) W_{{\mathrm p}}]$ and $W_{{\mathrm p}} = -K a_T + \delta_S^T W_{{\mathrm n}}$, which gives the formula; its denominator is positive. As $N \to \infty$, $P_1 = \Phi(\sqrt{{2 c N \delta_0^n}} - z_\alpha) \to 1$ and $v \to V_{{\mathrm{{det}}}}(1 - \alpha) - C(\alpha)$.

(iv) Both values lie in $[-\max(B, \mathcal{{L}}) / (1 - \delta_S), 0]$: losses are nonnegative, and the group can stay at $\delta_0$, where the loss of a period is at most $\max(B, \mathcal{{L}})$. So $|V_{{\mathrm n}} - V_{{\mathrm p}}| \le \max(B, \mathcal{{L}}) / (1 - \delta_S)$. The two objectives then differ by at most $\delta_S \max(B, \mathcal{{L}}) / (1 - \delta_S)$ at every $\delta$, and limits of minimizers of continuous functions that converge uniformly on a compact set minimize the limit. The last statement is the bound applied to the definition of high stakes.
\end{{proof}}

\paragraph{{Reading.}} In the one-shot game the supervisor's only answer to a record that shows nothing is to do nothing, and the group exploits that. Under the rule a record that shows nothing is itself answered. Hiding stops paying once the restriction costs the group enough more than an inquiry and the group is patient enough, and the condition is explicit. The rule is a trigger strategy under imperfect monitoring, as in Green and Porter (1984): the test fails to reject a separated group with probability $1 - P_1$, so restrictions occur by error on the path, and their expected cost to the supervisor is the term $\delta_S (1 - P_1) K a_T$. Table~\ref{{tab:mindiscount}} gives the smallest discount factor that sustains separation. A restriction that costs the group no more than an inquiry sustains nothing. A longer record now helps the supervisor, since $P_1 \to 1$; in the one-shot game a longer record made its information smaller.

\begin{{table}}[!htbp]
\centering\small
\caption{{The smallest discount factor $\delta_S$ at which the group separates in every normal period: the root of $\delta_S a_T (B - \mathcal{{L}}) = \mathcal{{L}}$ (Proposition~\ref{{prop:repeated}}(ii)). ``None'' means that no $\delta_S < 1$ satisfies the condition.}}\label{{tab:mindiscount}}
\begin{{tabular}}{{lcccc}}
\toprule
 & \multicolumn{{4}}{{c}}{{Length of the restriction, $T$}}\\
$B / \mathcal{{L}}$ & $1$ & $5$ & $20$ & $\infty$\\
\midrule
{md_rows}
\bottomrule
\end{{tabular}}
\end{{table}}

\paragraph{{Numerical check.}} The group's problem was solved by value iteration on a grid of ${s['grid_points']}$ distances in the design $n = {dz['n']}$, $c = {dz['c']}$, $\delta_0 = {dz['delta0']}$, $c_{{\mathrm d}} = {dz['c_d']}$, $\alpha = {dz['alpha']}$, $\mathcal{{L}} = {dz['L']}$, $V_{{\mathrm{{det}}}} = {dz['V_det']}$, $C(\alpha) = {dz['cost']}$ and $K = {dz['K']}$ (stated choices, not estimates), with the rules fixed before the run. On ${s['points']}$ combinations of $B / \mathcal{{L}} \in \{{1.5, 2, 4\}}$, $T \in \{{1, 5, 20, \infty\}}$, $\delta_S \in \{{0.05, 0.10, \dots, 0.95\}}$ and $N \in \{{10^4, 10^6\}}$, the solved effective stake is nonpositive exactly when the condition of~(ii) holds (${s['hold']}$ combinations, counting as ties the $2$ at which it fails by less than $10^{{-9}}$, $B/\mathcal{{L}} = 4$, $T = 20$, $\delta_S = 0.25$ at both $N$, where it fails by $0.25^{{20}}$; in exact arithmetic it holds at $202$), the solved distance is then $\delta_0$, the solved distance is always the one-shot optimum at the solved stake, and the formula of~(i) holds to within ${s['gap_formula']}$. At the ${s['fail']}$ combinations where the condition fails, the group is below half of $\delta_0$ at ${s['crowd']}$, within one grid step of $\delta_0$ at ${s['stay']}$, and in between at ${s['between']}$: a small positive stake moves the optimum away from $\delta_0$ in proportion to the slope of the power at $\delta_0$, which is very small when $N$ is large. At $\delta_S = 0.9$ and $B = 2 \mathcal{{L}}$ the group separates for $T = 5$ and for $T = \infty$, and the supervisor's value of the rule is {value_text} at $N = 10^4$, $10^6$ and $10^8$, while the payoff of committing to $\alpha$ in the one-shot game is {nc_static}. For the myopic limit, at $B = 2 \mathcal{{L}}$, $T = \infty$ and $N = {m6['N']}$ the solved distance is {path}, against the one-shot optimum ${m6['static']}$. For Proposition~\ref{{prop:auditfine}}, on ${s['economies']}$ random economies (${s['below']}$ below the threshold, ${s['above']}$ at or above it) no policy on a refined grid gains more than the closed form by more than ${s['grid_above']}$, the best grid policy falls short of it by at most ${s['grid_below']}$ of $V_A$, the closed-form policy attains it, the bounds of part~(iv) hold, the value at $\pi = 0$ equals the closed form of Proposition~\ref{{S-n:relabel}} to within ${s['no_audit_gap']}$, and below the threshold the value is short of $V_A$ by at least ${s['shortfall']}\%$ of $V_A$.

\paragraph{{What the proposition does not say.}} The supervisor commits to the rule, as it commits to $\alpha$ in part~(iii) of Main Theorem~\ref{{M-n:crowding}}. Whether it would carry out a restriction that costs it $K$ per period without commitment is not analyzed, and no subgame-perfect statement is made. Part~(ii) is about exact separation: when its condition fails, the group's distance solves the one-shot problem at a positive effective stake, and how far below $\delta_0$ that is depends on the stake and on $N$. The monitoring size is fixed; the cost condition under which the one-shot simultaneous game has an equilibrium is not used. Separation means that the group is told from its neighbor and bears an inquiry in almost every period; whether that is desirable depends on whether the conduct at $\delta_0$ is harmful, as in the one-shot game. $B$, $K$ and $T$ are taken as given.

\paragraph{{What is machine-checked.}} The Lean file of this section proves nineteen statements in Lean~4, each from the axioms \texttt{{propext}}, \texttt{{Classical.choice}} and \texttt{{Quot.sound}} alone and with no \texttt{{sorry}} (Table~\ref{{tab:newlean}}). For Proposition~\ref{{prop:auditfine}}: the routing rule of part~(i), that it is zero exactly when the expected fine covers the gain, and that every positive share is then strictly worse; that welfare under class tags is at most the audit-trail welfare, with equality only at the policy $(0, 1)$ with nothing routed; the equivalence of part~(ii), that some policy attains the audit-trail welfare against the traders' best response if and only if $\pi \ge b_{{\mathcal H}}$; and the algebra and the bound behind parts~(iii) and~(iv) for $\bar n \ge 0$. For Proposition~\ref{{prop:repeated}}: the rearrangement and the formula of part~(i), the value of a restriction, the equivalence of part~(ii) with its two special cases, the two one-period comparisons used in its proof, the equivalence of part~(iii), and the bound of part~(iv) with its consequence for the stakes. Proved on paper only: that a behavior is optimal exactly when it attains the maximum in the equation for the values; the optimal policy and closed forms of part~(iii) of Proposition~\ref{{prop:auditfine}} and the case $\bar n < 0$ of its bounds; the properties of the Gaussian test; the limits; and the convergence of minimizers. The numbers of this section are computed, not proved.

"""
    if 'placebo' in out.lower():
        raise SystemExit('enforcement_1204: a word that audit check 58 forbids')
    return out


# Main text, Section 7, after Theorem 7.7. Second instruction of 4 December 2026: a concise summary in Section 7 in
# place of the bare pointer of the first pass ("Section T19 adds audits and repetition."). The sentence on part (ii)
# ("best response to a fixed test, not an equilibrium with an optimizing supervisor") is kept word for word: audit
# check 60 protects it. The main text is at its cap of 40 pages and the page has no line to spare, so one line is
# gained in the paragraph on the institutional mapping (ROOM_OLD -> ROOM_NEW, same meaning); trial compiles showed
# 41 pages without it and 40 with it.
MAIN_OLD = (r"Part~(ii) is the group's best response to a fixed test, not an equilibrium with an optimizing "
            r"supervisor; part~(iii) lets the supervisor optimize. The payoffs in both games rest on the inventory "
            r"equilibrium and on a Kalman-filtering desk (Lemma~\ref{S-lem:payoffs}).")
MAIN_NEW = (r"Part~(ii) is the group's best response to a fixed test, not an equilibrium with an optimizing "
            r"supervisor; part~(iii) lets the supervisor optimize. Payoffs are motivated by the inventory equilibrium and a "
            r"Kalman-filtering desk (Lemma~\ref{S-lem:payoffs}). Audits make tagging truthful exactly when the "
            r"expected fine covers the routing gain; repetition keeps a patient enough group separated "
            r"(Section~\ref{T-app:enforcement}).")
ROOM_OLD = r"on decentralized exchanges, where an owner can replace an address at no cost;"
ROOM_NEW = r"on decentralized exchanges, where replacing an address costs nothing;"

# Supplement, after the discussion of Proposition S9.3. The supplement is at its cap of 82 pages; a longer sentence
# with the bound itself took it to 83.
SUPP_OLD = (r"directly linked to the feedback budget of Section~\ref{M-sec:equilibrium}.")
SUPP_NEW = (SUPP_OLD + r" Section~\ref{T-app:enforcement} adds audits with fines, under which the value of class "
            r"tags no longer vanishes with the routing cost, and a repeated version of "
            r"Proposition~\ref{prop:endogenous_supervisor}.")

# Technical Appendix, scope paragraph of Section app:relabel.
SCOPE_OLD = r"Repeated cycles, learning about $\chi$ and enforcement costs are outside the model."
SCOPE_NEW = (r"Repeated cycles, learning about $\chi$ and enforcement costs are outside the model; "
             r"Section~\ref{app:enforcement} adds audits with fines.")

NEWLEAN_ANCHOR = ('\\bottomrule\n\\end{longtable}}\n\n'
                  r'\section{Claims register with Lean declaration names}\label{app:claims_full}')


def newlean_row():
    n = {x: tt(x) for x in LEAN_NAMES}
    row1 = (r"Proposition~\ref{prop:auditfine} & part~(i), the routing rule (" + n['audit_route_optimal']
            + r"), that it is zero exactly when the expected fine covers the gain (" + n['audit_truthful_iff']
            + r") and that every positive share is then strictly worse (" + n['audit_truthful_strict']
            + r"); the bound of welfare by the audit-trail welfare and its equality case ("
            + n['audit_welfare_le'] + ', ' + n['audit_welfare_eq_iff'] + r"); part~(ii), the threshold ("
            + n['audit_full_value_iff'] + r"); the algebra and the bound behind parts~(iii) and~(iv) for "
            r"$\bar n \ge 0$ (" + n['audit_beyond_gap'] + ', ' + n['audit_beyond_gap_le']
            + r") (\nolinkurl{PublicationRevision77.lean}, with a correspondence note) & the optimal policy and "
            r"the closed forms of part~(iii); the case $\bar n < 0$ of the bounds; the limits; the numbers of "
            r"the section, which are computed, not proved\\" + '\n')
    row2 = (r"Proposition~\ref{prop:repeated} & part~(i), the rearrangement (" + n['stake_rearrange']
            + r"), the value of a restriction (" + n['punish_value'] + r") and the formula for the gap ("
            + n['continuation_gap'] + r"); part~(ii), the threshold (" + n['separation_threshold']
            + r"), its forms for a permanent and a finite restriction (" + n['grim_threshold'] + ', '
            + n['finite_threshold'] + r") and the two one-period comparisons (" + n['separate_of_nonpos_stake']
            + ', ' + n['crowd_of_pos_stake'] + r"); part~(iii) (" + n['supervisor_value_pos_iff']
            + r"); part~(iv) (" + n['myopic_stake_bound'] + ', ' + n['stake_stays_high']
            + r") (\nolinkurl{PublicationRevision77.lean}) & that a behavior is optimal exactly when it attains "
            r"the maximum in the equation for the values; the properties of the Gaussian test; the limit "
            r"$N \to \infty$; the convergence of minimizers; the numbers of the section, which are computed, not proved\\" + '\n')
    return row1 + row2


MAPPING_ROW_77 = (
    r"""Revision 77 (4 December 2026) & Technical Appendix Propositions T19.1 (audits and fines: the routing """
    r"""rule, the threshold $\pi \ge b_{\mathcal{H}}$ and the bound behind the limits) and T19.2 (repeated """
    r"""surveillance: the effective stake, the separation threshold, the supervisor's value and the myopic bound) """
    r"""(\nolinkurl{PublicationRevision77.lean}, with a correspondence note) & the optimality principle for the """
    r"""group's dynamic problem; the closed forms below the threshold; the Gaussian test; the limits; every """
    r"""number of the section\\""")


def mapping_table():
    """One more row of the archive table lean_mapping_table.tex, after the row of Revision 76."""
    p = HERE / 'lean_mapping_table.tex'
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if t.count(end) != 1 or 'Revision 76 ' not in t or 'Revision 77' in t:
        raise SystemExit('enforcement_1204 [mapping_table]: unexpected state of lean_mapping_table.tex')
    p.write_text(t.replace(end, MAPPING_ROW_77 + '\n' + end))


if __name__ == '__main__':
    print(json.dumps(strings(), indent=1))
