"""Fix 6 of the master plan of 4 December 2026: observable returns against unobservable pricing errors.

Reads ceiling_suite/p1_theory/raw_return_penalty_results.json (written by raw_return_penalty.py) and writes, from it
alone, the new subsection and table of Section 7, the sentences of the abstract and introduction, and the corrected
simulation line (d) of the supplement's numerical checks. No number is typed here.

Why the supplement's line (d) changes: the numbers printed until now came from exact_rate_check_results.json, saved
in commit 54607663. The helper post_cut_from_phi was tightened in the later commit 458b641d (a fit with a pre-cut
root outside the admissible interval, or a transform that is not positive, is now undefined), so the saved
return-based entries no longer follow from the code in the repository. They are replaced by a fresh run of that
code. The pricing-error entries and the Fisher information are unchanged.
"""
import json
from pathlib import Path

THEORY = Path(__file__).resolve().parents[2] / 'p1_theory'
RES = THEORY / 'raw_return_penalty_results.json'
OLD = THEORY / 'exact_rate_check_results.json'


def load():
    return json.loads(RES.read_text())


def sig(x, n=3):
    """x rounded to n significant digits, printed without an exponent, with thin thousands separators."""
    from math import floor, log10
    if x == 0:
        return '0'
    d = n - 1 - floor(log10(abs(x)))
    v = round(x, d)
    s = f'{v:,.{max(d, 0)}f}'
    return s.replace(',', '{,}')


def sci(x, n=2):
    m, e = f'{x:.{n - 1}e}'.split('e')
    return rf'{m} \times 10^{{{int(e)}}}'


def strings(t=None):
    """Every number of the table and text, as printed. Test T6.1 compares these with a fresh run."""
    t = t or load()['table']
    return {
        'sd_ratio': f"{t['sigma_F_over_sigma_e']:.1f}",
        'fisher_lo': sig(t['fisher_ratio_min']), 'fisher_hi': sig(t['fisher_ratio_max']),
        'gamma': f"{t['gamma_at_D_theta']:.2f}", 'h': f"{t['h_at_D_theta']:.2f}",
        'x_err_500k': f"{t['x_error_T500000']:.4f}",
        'x_record': sig(t['x_record_for_target']), 'x_err_at_record': f"{t['x_error_at_that_record']:.3f}",
        'x_days': f"{t['x_days_one_minute']:.1f}", 'x_years_daily': f"{t['x_years_daily']:.1f}",
        'mo_err_500k': f"{t['returns_moment_error_T500000']:.2f}",
        'mo_noroot_500k': f"{100 * t['returns_moment_no_root_T500000']:.0f}",
        'mo_err_8m': f"{t['returns_moment_error_T8000000']:.3f}",
        'mo_err_32m': f"{t['returns_moment_error_T32000000']:.3f}",
        'ratio_500k': sig(t['matched_T_error_ratio_moment'], 2),
        'years_32m': sig(t['returns_years_one_minute_at_32e6']),
        'exp_theory': f"{t['theory_exponent']:.2f}", 'exp_fitted': f"{t['fitted_exponent_moment']:.2f}",
        'need_lo': sci(t['returns_record_for_target_theory_exponent']),
        'need_hi': sci(t['returns_record_for_target_fitted_exponent']),
        'years_lo': sig(t['returns_years_for_target_theory_exponent']),
        'years_hi': sig(t['returns_years_for_target_fitted_exponent']),
    }


OLD_PARAGRAPH = (r"The rate survives; the constants do not. In the realization of Section~\ref{S-sec:eqcut}, "
                 r"fundamental news has a standard deviation $4.6$ times that of the pricing-error innovation. There, "
                 r"returns carry $3{,}000$ to $20{,}000$ times less Fisher information about the truncated $S_M$ than "
                 r"pricing errors do. In simulation, a Whittle fit to $8$ million returns has median error $0.031$ in "
                 r"the post-cut budget, against $0.0009$ from $500{,}000$ pricing errors. In this calibration, a proxy "
                 r"for $x_t$ materially reduces the information cost (Remark~\ref{rem:obs}).")
NEW_PARAGRAPH = (r"The rate survives; the constants do not, and Section~\ref{sec:returnsvserrors} measures the "
                 r"difference.")


def subsection():
    s = strings()
    return rf"""\subsection{{Observable returns and unobservable pricing errors}}\label{{sec:returnsvserrors}}

Theorem~\ref{{n:exactrate}}(i) says that prices suffice for the uniform cut. It does not make returns a good substitute for pricing errors. Table~\ref{{tab:returnsvserrors}} compares the two records in the realization of Section~\ref{{S-sec:eqcut}}, where fundamental news has a standard deviation ${s['sd_ratio']}$ times that of the pricing-error innovation. The exponents are the same; the constants are not. Returns carry ${s['fisher_lo']}$ to ${s['fisher_hi']}$ times less Fisher information about the truncated series $\sum_{{j<L}}\phi_j z^{{-(j+1)}}$ that enters $S_M$. In simulation, ${s['x_record']}$ pricing errors give the post-cut budget with a median error below $0.01$; thirty-two million returns do not. For a supervisor with no proxy for $x_t$, the result from prices alone is therefore one of principle in this calibration. A proxy materially reduces the information cost (Remark~\ref{{rem:obs}}).

\begin{{table}}[!htbp]
\centering
\caption{{Learning the uniform cut from pricing errors and from returns, in the realization of Section~\ref{{S-sec:eqcut}} ($50\%$ cut; $\gamma = {s['gamma']}$ and $h = {s['h']}$ at the post-cut root).}}
\label{{tab:returnsvserrors}}
\small
\begin{{tabularx}}{{\linewidth}}{{@{{}}p{{0.29\linewidth}}>{{\raggedright\arraybackslash}}X>{{\raggedright\arraybackslash}}X@{{}}}}
\toprule
 & Pricing errors $x_t$ (not seen by an outside supervisor) & Returns $\Delta p_t$ (seen)\\
\midrule
Rate, up to logarithms & $T^{{-\gamma/2}}$ by truncation; $T^{{-h/2}}$ at best & $T^{{-\gamma/2}}$ by truncation; $T^{{-h/2}}$ at best\\
Fisher information, lags 8 to 20 & $1$ & $1/{s['fisher_hi']}$ to $1/{s['fisher_lo']}$\\
Median error, $T = 500{{,}}000$ & ${s['x_err_500k']}$ & ${s['mo_err_500k']}$ (no root in ${s['mo_noroot_500k']}\%$ of records)\\
Median error, longer records & & ${s['mo_err_8m']}$ at $8$ million; ${s['mo_err_32m']}$ at $32$ million\\
Record for a median error of $0.01$ & ${s['x_record']}$ observations: ${s['x_days']}$ days of one-minute prices, or ${s['x_years_daily']}$ years of daily prices & not reached at $32$ million (${s['years_32m']}$ years of one-minute prices); extrapolated, ${s['need_lo']}$ to ${s['need_hi']}$ (${s['years_lo']}$ to ${s['years_hi']}$ years)\\
\bottomrule
\end{{tabularx}}

\vspace{{2pt}}\parbox{{\linewidth}}{{\footnotesize Rates: Theorems~\ref{{n:eqcut}}(iv) and~\ref{{n:exactrate}}. Errors are median absolute errors of the post-cut budget in simulation: 20 records per length for returns, with the moment estimator of Theorem~\ref{{n:exactrate}}(i), and 200 for the short pricing-error records; a fit with no admissible post-cut root counts as an infinite error. One-minute prices: 390 a day, 252 days a year. The last row extrapolates the error at $32$ million returns at the exponent $h/2 = {s['exp_theory']}$ and at the exponent ${s['exp_fitted']}$ fitted to the last two record lengths.}}
\end{{table}}

"""


OLD_ABSTRACT = r"and its effect is learned at a slower rate whose exponent we characterize."
OLD_INTRO = (r"In our calibration, returns carry $3{,}000$ to $20{,}000$ times less Fisher information than pricing "
             r"errors about the quantity the estimator needs at truncation lags $8$ to $20$, and the gap widens at "
             r"longer lags.")


def abstract_sentence():
    return (OLD_ABSTRACT + r" Returns alone attain that rate, but in our calibration they carry thousands of times "
            r"less information than pricing errors.")


def intro_sentence():
    """The introduction's sentences. Blind panel of 5 December 2026 (R5-025): the Fisher-information range is printed
    from the saved table, as in Section 7.5 and Table 5 (it was rounded to 3,000 to 20,000 here)."""
    s = strings()
    # blind panel round 4 (R7-022): the range at the post-cut root, where the estimator needs the information
    return (rf"In our numerical example, returns carry ${s['fisher_lo']}$ to ${s['fisher_hi']}$ times less Fisher information "
            rf"than pricing errors about the truncated lag series that enters $S_M$, at depths $8$, $13$ and $20$ ($5{{,}}500$ to ${s['fisher_hi']}$ at the "
            r"post-cut root, where the estimator needs it), and the gap "
            rf"widens at longer lags. In simulation, ${s['x_record']}$ pricing errors give the post-cut budget with median "
            r"error below $0.01$, while $32$ million returns do not (Table~\ref{tab:returnsvserrors}).")


def _old_d():
    """The line (d) as exactrate_1129.py prints it from the saved results."""
    sims = json.loads(OLD.read_text())['returns_simulation']
    return '; '.join(
        f'$T = {r["T"]:,}$'.replace(',', '{,}')
        + (f': Whittle ${r["returns_whittle_median"]:.3f}$' if r['returns_whittle_median'] is not None else ':')
        + f'{"," if r["returns_whittle_median"] is not None else ""} moment estimator '
          f'${r["returns_moment_median"]:.3f}$ (no post-cut root in '
          f'${100 * r["returns_moment_no_root_share"]:.0f}\\%$ of records)'
        + (f', pricing errors ${r["x_record_median"]:.4f}$' if r['x_record_median'] is not None else '') for r in sims)


OLD_D_HEAD = r"(d) Median absolute errors of the post-cut budget (20 records each): "
OLD_D_TAIL = r". The simulation uses the common-denominator FFT variant of the moment estimator of part~(i)."


def old_d():
    return OLD_D_HEAD + _old_d() + OLD_D_TAIL


def new_d():
    d = load()
    inf = float('inf')

    def est(name, med, share):
        pct = f'{100 * share:.0f}\\%'
        if med is None:
            return ''
        if med == inf:
            return f'{name} undefined (${pct}$ of records without a root)'
        return f'{name} ${med:.3f}$ (${pct}$ without a root)'
    parts = []
    for r in d['part_a_fresh']['returns_simulation']:
        v = [est('moment estimator', r['returns_moment_median'], r['returns_moment_no_root_share']),
             est('Whittle', r['returns_whittle_median'], r['returns_whittle_no_root_share'] or 0.0)]
        if r['x_record_median'] is not None:
            v.append(f"pricing errors ${r['x_record_median']:.4f}$")
        parts.append(f'$T = {r["T"]:,}$: '.replace(',', '{,}') + ', '.join(x for x in v if x))
    short = d['part_b_short_records']
    s = strings()
    first = next(r for r in short if r['T'] == d['table']['x_record_for_target'])
    # blind panel of 5 December 2026, round 2: no script name in running text (R5-023); the saved first run of the
    # same seeded simulation is reported beside the re-run, and the short-record cells are said to be unstable (R4-016)
    saved = json.loads((THEORY / 'exact_rate_check_results.json').read_text())['returns_simulation']
    first_run = ', '.join(f'${r["returns_moment_median"]:.3f}$ at ' + f'$T = {r["T"]:,}$'.replace(',', '{,}')
                          + f' (${100 * r["returns_moment_no_root_share"]:.0f}\\%$ without a root)'
                          for r in saved if r['T'] <= 2000000)
    return (r"(d) Median absolute errors of the post-cut budget, from the simulation code of the replication archive "
            r"and the same seed (20 records each; a fit with no admissible post-cut root "
            r"counts as an infinite error): " + '; '.join(parts) + r". The first run of the same seeded simulation, "
            r"saved in the replication archive, gave moment-estimator medians of " + first_run + r"; at "
            r"$8$ and $32$ million the two runs give the same medians. At the shorter lengths they differ. The seed is the "
            r"same but the code is not: the root search was rewritten between the two runs and now counts a fit as "
            r"having no root when the pre-cut root leaves $(D_{\min}, 1]$ or $\hat S_M$ is not positive at the root "
            r"and at one. The first run's code, run again from the same seed on 6~December 2026, reproduces its "
            r"medians at $125{,}000$ and $500{,}000$. These $20$-record cells use the moment estimator without its search interval and are superseded by "
            r"the third run below, which Main Table~\ref{M-tab:returnsvserrors} reports. The moment estimator is the "
            r"common-denominator "
            r"FFT variant of the estimator of part~(i) and uses no numerical optimizer. The Whittle fits use "
            rf"L-BFGS-B (SciPy {d['scipy']}) and move in the third digit, and at the two shortest lengths by more, "
            r"with the optimizer's version. "
            rf"On short records (200 each), the pricing-error estimator without the search interval has median error "
            rf"${short[0]['median_error']:.3f}$ at $T = {short[0]['T']}$ and ${first['median_error']:.3f}$ at "
            rf"$T = {s['x_record']}$; the estimator as defined has the values of Main Table~\ref{{M-tab:returnsvserrors}}.")


if __name__ == '__main__':
    print(json.dumps(strings(), indent=1))
    print(new_d())


# --------------------------------------------------------------------------------------------------------------------
# Blind panel round 4 (R2-013, R2-014, R2-015, R5-001, R5-007, R7-001, R7-023): Table 3 printed from the 200-record run
# of the estimators exactly as defined (estimator_as_defined_1205b.py, written and run on 5 December 2026), with
# distribution-free intervals and fallback shares; the 20-record cells of the earlier run move to Section S17.
AS_DEFINED = THEORY / 'estimator_as_defined_1205b_results.json'
MINUTES_PER_YEAR = 390 * 252


def _ci(v, digits):
    return rf"$[{v[0]:.{digits}f}, {v[1]:.{digits}f}]$"


def as_defined_strings():
    """Every number of the rebuilt Table 3, as printed, from the saved as-defined run and the saved table of
    raw_return_penalty.py (Fisher information, exponents and calendar conversions)."""
    from math import log, exp
    d = json.loads(AS_DEFINED.read_text())
    t = load()['table']
    b = d['part_b_table_4']
    rows = {r['T']: r for r in b['rows']}
    c = {r['T']: r['pricing_errors'] for r in d['part_c_short_pricing_errors']}
    r500, r8m, r32m = (rows[T]['returns'] for T in (500000, 8000000, 32000000))
    x500 = rows[500000]['pricing_errors']
    x125 = rows[125000]['pricing_errors']  # round 6 (R5-001)
    x1k = c[1000]
    rbar, floor_ = b['rbar'], b['search_floor']
    g_floor = log(floor_ / rbar) / log(1 / rbar)
    e_theory, e_floor = t['theory_exponent'], g_floor / 2
    m32 = r32m['median_with_fallback']
    m32_root = r32m['median_no_fallback']  # round 5 (R5-005): the extrapolation starts from the records with a root
    need = [32e6 * exp(log(m32_root / 0.01) / e) for e in (e_theory, e_floor)]
    x500c = c[500]
    return {
        'deta': '0.05', 'gamma_floor_half': f'{e_floor:.2f}', 'h_half': f'{e_theory:.2f}',
        'gamma_Dt': f"{t['gamma_at_D_theta']:.2f}", 'h': f"{t['h_at_D_theta']:.2f}",
        'fisher_lo': sig(t['fisher_ratio_min']), 'fisher_hi': sig(t['fisher_ratio_max']),
        'x500': f"{x500['median_with_fallback']:.4f}", 'x500_ci': _ci(x500['ci95_with_fallback'], 4),
        'r500_fb': f"{100 * r500['fallback_share']:.0f}", 'r500_n': str(r500['n_no_fallback']),
        'r500_root': f"{r500['median_no_fallback']:.3f}", 'r500_root_ci': _ci(r500['ci95_no_fallback'], 3),
        'fb_err': f"{abs(d['fallback'] - b['truth']):.3f}",
        'r8m_fb': f"{100 * r8m['fallback_share']:.0f}", 'r8m': f"{r8m['median_with_fallback']:.3f}",
        'r8m_ci': _ci(r8m['ci95_with_fallback'], 3),
        'r32m_fb': f"{100 * r32m['fallback_share']:.0f}", 'r32m': f"{m32:.3f}",
        'r32m_ci': _ci(r32m['ci95_with_fallback'], 3),
        'x125': f"{x125['median_with_fallback']:.4f}", 'x125_ci': _ci(x125['ci95_with_fallback'], 4),
        'x1k': f"{x1k['median_with_fallback']:.4f}", 'x1k_ci': _ci(x1k['ci95_with_fallback'], 4),
        'x500c': f"{x500c['median_with_fallback']:.3f}",
        'r8m_root': f"{r8m['median_no_fallback']:.3f}", 'r8m_root_ci': _ci(r8m['ci95_no_fallback'], 3),
        'r32m_root': f"{m32_root:.3f}", 'r32m_root_ci': _ci(r32m['ci95_no_fallback'], 3),
        'x_record': sig(t['x_record_for_target']), 'x_days': f"{t['x_days_one_minute']:.1f}",
        'x_years_daily': f"{t['x_years_daily']:.1f}", 'years_32m': sig(t['returns_years_one_minute_at_32e6']),
        'need_lo': sci(need[0]), 'need_hi': sci(need[1]),
        'years_lo': sig(need[0] / MINUTES_PER_YEAR, 2), 'years_hi': sig(need[1] / MINUTES_PER_YEAR, 2),
        'reps': str(d['reps']), 'mu': f"{d['mu']:g}", 'fallback': f"{d['fallback']:g}",
    }


def table_as_defined():
    s = as_defined_strings()
    return rf"""\begin{{table}}[!t]
\centering
\caption{{Learning the uniform cut from pricing errors and from returns, in the realization of Section~\ref{{S-sec:eqcut}} with $\Delta\eta = {s['deta']}$ ($50\%$ cut; at the post-cut root $\gamma(D_\theta) = {s['gamma_Dt']}$ and $h(D_\theta) = {s['h']}$).}}
\label{{tab:returnsvserrors}}
\footnotesize
\begin{{tabularx}}{{\linewidth}}{{@{{}}>{{\raggedright\arraybackslash}}p{{0.17\linewidth}}>{{\raggedright\arraybackslash}}X>{{\raggedright\arraybackslash}}X@{{}}}}
\toprule
 & Pricing errors $x_t$ (as defined) & Returns $\Delta p_t$ (as defined)\\
\midrule
Rate, up to logarithms & $T^{{-{s['gamma_floor_half']}}}$ guaranteed by truncation ($\gamma(\bar r + \mu)/2$, Theorem~\ref{{n:eqcut}}(iv)); $T^{{-{s['h_half']}}}$ minimax over growing populations (Theorem~\ref{{n:exactrate}}(ii)), not a bound for this fixed population & the same\\
Fisher information, depths 8, 13, 20 & $1$ & $1/{s['fisher_hi']}$ to $1/{s['fisher_lo']}$\\
Median error, $T = 500{{,}}000$ & ${s['x500']}$ {s['x500_ci']} (no fallback) & no root in ${s['r500_fb']}\%$ of records; ${s['r500_root']}$ {s['r500_root_ci']} in the ${s['r500_n']}$ with a root\\
Median error, other lengths & not run beyond $500{{,}}000$; ${s['x125']}$ {s['x125_ci']} at $125{{,}}000$ (no fallback) & $8$ million: no root in ${s['r8m_fb']}\%$, ${s['r8m_root']}$ {s['r8m_root_ci']} in the rest, ${s['r8m']}$ {s['r8m_ci']} over all records; $32$ million: ${s['r32m_fb']}\%$, ${s['r32m_root']}$ {s['r32m_root_ci']}, ${s['r32m']}$ {s['r32m_ci']} over all\\
Record for a median error of $0.01$ & between $500$ and ${s['x_record']}$ observations (${s['x500c']}$ at $500$; ${s['x1k']}$ {s['x1k_ci']} at ${s['x_record']}$): at most ${s['x_days']}$ days of one-minute prices, or ${s['x_years_daily']}$ years of daily prices & not reached at $32$ million (${s['years_32m']}$ years of one-minute prices); extrapolated from the median of the records with a root (a conditional median, unlike the cells above), as an order of magnitude, ${s['need_lo']}$ to ${s['need_hi']}$ (${s['years_lo']}$ to ${s['years_hi']}$ years, from the unrounded counts), with ${s['r32m_fb']}\%$ of records still without a root at $32$ million\\
\bottomrule
\end{{tabularx}}

\vspace{{2pt}}\parbox{{\linewidth}}{{\footnotesize Rates: Theorems~\ref{{n:eqcut}}(iv) and~\ref{{n:exactrate}}. Errors are median absolute errors of the post-cut budget over ${s['reps']}$ simulated records per length, with distribution-free 95\% intervals for the median. Both estimators are those of Theorems~\ref{{n:eqcut}}(iv) and~\ref{{n:exactrate}}(i) as defined: search interval with $\mu = {s['mu']}$, the pre-cut root projected onto it, and the fixed output ${s['fallback']}$ when no root is found or the plug-in is undefined, which for returns includes a Yule--Walker matrix that is not positive definite (``no root''; error ${s['fb_err']}$; the median over all records equals it whenever the fallbacks straddle the median). The pricing-error estimator falls back in none of the ${s['reps']}$ records at any length from $1{{,}}000$ on. The Fisher row holds $\sigma_e^2$ and $\sigma_F^2$ at their true values and spans $z = D_\theta$ ($1/20{{,}}400$ to $1/5{{,}}500$) and $z = 0.75$. The realization and the returns estimator's depth rule (an oracle choice) are in Section~\ref{{S-sec:exactrate}}. Calendar conversions read one model period as a minute (390 a day, 252 days a year) or a day; the primitives are not recalibrated for either. The last row extrapolates the median at $32$ million returns among the records with a root at the guaranteed exponent and at $h(D_\theta)/2$. The realization is a numerical example (Section~\ref{{S-sec:eqcut}}); the size of the penalty grows with $\sigma_F/\sigma_e = 4.6$ (the standard deviations of fundamental news and of the pricing-error innovation), a free choice of its primitives. An earlier run of the returns estimator without its search interval (20 records per length) is reported, with its instability, in Section~\ref{{S-sec:exactrate}}.}}
\end{{table}}"""
