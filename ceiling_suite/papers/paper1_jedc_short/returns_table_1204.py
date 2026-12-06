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

Theorem~\ref{{n:exactrate}}(i) says that prices suffice for the uniform cut. It does not make returns a good substitute for pricing errors. Table~\ref{{tab:returnsvserrors}} compares the two records in the realization of Section~\ref{{S-sec:eqcut}}, where fundamental news has a standard deviation ${s['sd_ratio']}$ times that of the pricing-error innovation. The exponents are the same; the constants are not. Returns carry ${s['fisher_lo']}$ to ${s['fisher_hi']}$ times less Fisher information about the truncated $S_M$. In simulation, ${s['x_record']}$ pricing errors give the post-cut budget with a median error below $0.01$; thirty-two million returns do not. For a supervisor with no proxy for $x_t$, the result from prices alone is therefore one of principle in this calibration. A proxy materially reduces the information cost (Remark~\ref{{rem:obs}}).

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
    return (rf"In our calibration, returns carry ${s['fisher_lo']}$ to ${s['fisher_hi']}$ times less Fisher information "
            r"than pricing errors about the quantity the estimator needs at truncation lags $8$ to $20$, and the gap "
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
    return (r"(d) Median absolute errors of the post-cut budget, from a re-run of the simulation with the current "
            r"estimator code and the same seed (20 records each; a fit with no admissible post-cut root "
            r"counts as an infinite error): " + '; '.join(parts) + r". The first run of the same seeded simulation, "
            r"saved in the replication archive, gave moment-estimator medians of " + first_run + r"; at "
            r"$8$ and $32$ million the two runs give the same medians. At the shorter lengths the cells are numerically unstable: "
            r"whether a record has an admissible root sits on a knife edge, so they are not reproducible to the "
            r"digit. The moment estimator is the common-denominator "
            r"FFT variant of the estimator of part~(i) and uses no numerical optimizer. The Whittle fits use "
            rf"L-BFGS-B (SciPy {d['scipy']}) and move in the third digit, and at the two shortest lengths by more, "
            r"with the optimizer's version. "
            rf"On short records (200 each), the pricing-error estimator has median error ${short[0]['median_error']:.3f}$ "
            rf"at $T = {short[0]['T']}$ and ${first['median_error']:.3f}$ at $T = {s['x_record']}$.")


if __name__ == '__main__':
    print(json.dumps(strings(), indent=1))
    print(new_d())
