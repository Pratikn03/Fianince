"""Write the text summary and the LaTeX table rows from the results file. usage: report.py RESULTS.json SUMMARY.txt ROWS.tex"""
import json, sys, os, math
H = os.path.dirname(os.path.abspath(__file__)); R = json.load(open(sys.argv[1])); PW = json.load(open(H + '/power.json')); C = json.load(open(H + '/controls.json')); FE = json.load(open(H + '/fee_check.json'))
a, L, b = R['primary_removal'], R['long_baseline'], R['primary_reversal']; tp = R['time_placebo']; h1, h2 = R['holm']
def v1():
    if a['theta'] > 0 and h1 <= .05 and a['theta'] > PW['removal']['pseudo_abs_max'] and L['theta'] > 0 and L['p_two'] <= .05: return 'support'
    return 'contradiction' if (a['theta'] < 0 and h1 <= .05) or a['ci95'][1] < math.log(1.25) else 'uninformative'
def v2(): return 'support' if b['theta'] > 0 and h2 <= .05 else 'contradiction' if (b['theta'] < 0 and h2 <= .05) or b['ci95'][1] < .05 else 'uninformative'
x, y = v1(), v2(); V = 'supported' if x == y == 'support' else 'contradicted' if 'contradiction' in (x, y) else 'partly supported' if x == 'support' else 'uninformative'
R['verdict'] = dict(P1=x, P2=y, overall=V); json.dump(R, open(sys.argv[1], 'w'), indent=1)
f = lambda z: f"{z['theta']:+.3f}  [{z['ci95'][0]:+.3f}, {z['ci95'][1]:+.3f}]  p={z['p_two']:.3f}"
pc = lambda c: f"{c[0]}/{c[1]} ({100*c[0]/c[1]:.2f}%)"
S = R['secondary']; o = []
o += ['dYdX FEE HOLIDAY: exploratory test, not registered', open(H + '/FREEZE.txt').readline().strip() + ' Plan sha256 ' + open(H + '/FREEZE.txt').read().split('\n')[1].split()[0], '',
 f'VERDICT under the frozen rule: P1 {x}; P2 {y}; overall {V}.', '',
 'P1, fee removal, BTC-USD and SOL-USD, 7 Nov 2025 (log ratio of ratios; 18 controls)', '  ' + f(a) + f"  Holm p={h1:.3f}  ratio {a['ratio']:.2f} [{math.exp(a['ci95'][0]):.2f}, {math.exp(a['ci95'][1]):.2f}]  smallest possible p={a['floor']:.4f}",
 f"  awakenings/dormant owner-weeks: BTC {pc(a['counts']['0']['pre'])} -> {pc(a['counts']['0']['post'])}; SOL {pc(a['counts']['5']['pre'])} -> {pc(a['counts']['5']['post'])}; controls {pc(a['control_counts']['pre'])} -> {pc(a['control_counts']['post'])}",
 f"  own log change: BTC {a['treated']['0']:+.3f}, SOL {a['treated']['5']:+.3f}, control mean {a['control_mean']:+.3f} (sd {a['control_sd']:.3f})", '  long baseline (weeks -28..-1): ' + f(L), '',
 "P2, fee return, SOL-USD, 1 Feb 2026 (triple difference in stop rates)", '  ' + f(b) + f"  Holm p={h2:.3f}  controls {b['n_controls']}  smallest possible p={b['floor']:.3f}"]
for z in ('real', 'pseudo'):
    c = b['cells']['5'][z]; o.append(f"  SOL {z}: awakened n={c['n_awakened']} stop {c['stop_awakened']:.3f}; incumbents n={c['n_incumbent']} stop {c['stop_incumbent']:.3f}; difference {c['dd']:+.3f}")
o += ['  without the pseudo-event difference: ' + f(b['without_pseudo_difference']), '',
 'POWER (pre-event): P1 needs log %.2f (ratio %.1f) for 80%% power; P2 needs %.2f.' % (PW['removal']['mde80_log'], PW['removal']['mde80_ratio'], PW['reversal']['mde80']),
 f"PRE-TREND weeks -8..-1: slope {R['pretrend']['slope_per_week']:+.3f}/week p={R['pretrend']['p_two']:.3f} (fails; known before freezing). Weeks -12..-1: {R['pretrend_12w']['slope_per_week']:+.3f} p={R['pretrend_12w']['p_two']:.3f}.",
 f"PSEUDO EVENTS in time: 17, {100*tp['share_abs_at_least']:.0f}% at least as large in absolute size as P1; largest {tp['largest_abs']:.2f}.",
 'WEEKLY GAP (treated minus control log hazard), weeks -12..11: ' + ' '.join(f'{v:.2f}' for v in R['event_study'].values()), '', 'SECONDARY (raw p, BH q)']
o += [f"  {k}: {f(v)} q={v['q_bh']:.2f}" if 'p_two' in v else f'  {k}: not estimable' for k, v in S.items()]
o += ['', 'FEES ON CHAIN (sampled blocks)'] + [f'  {k}: {v}' for k, v in FE.items()] + ['', f"SECOND IMPLEMENTATION agrees: {R['second_implementation']['agrees']}", 'Deviations: AMENDMENTS.md']
open(sys.argv[2], 'w').write('\n'.join(o) + '\n')
sh = {'inactive owners (no trade anywhere in 28 days)': 'inactive owners', 'owners new to the chain state (counts)': 'new owners (counts)', 'excluding wash-like awakenings': 'without wash-like', 'owners with several parent subaccounts': 'several subaccounts', 'owners with one parent subaccount': 'one subaccount', 'drop week of 10 October': 'drop crash week', 'drop week before event': r'drop week $-1$', 'controls without funding-rate change': 'no funding change', 'controls without ETH': 'without ETH', 'wider control set (the P2 list)': 'wider controls (39)', 'ETH as pseudo-treated (spillover)': 'ETH as if treated', 'incumbent trading rate': 'incumbents trading', 'awakening minus incumbent trading rate': 'awakening less incumbents', 'adjusted for volatility change and market size': 'volatility, size adjusted', 'BONK removal, February 2026': 'BONK removal, Feb.\\ 2026', 'BTC at 1 February 2026 (fee still zero; should be null)': 'BTC, Feb.\\ 2026 (still free)$^{\\dagger}$', 'BTC reversal, July 2026': 'BTC return, July 2026$^{\\dagger}$', 'BONK reversal, July 2026': 'BONK return, July 2026$^{\\dagger}$'}
w = lambda n, z: f"{n} & ${z['theta']:+.2f}$ & $[{z['ci95'][0]:.2f},{z['ci95'][1]:.2f}]$ & {z['p_two']:.2f}".replace('+', '')
rows = [w(r'\textbf{P1: fee removed}', a), w(r'\textbf{P2: fee returns, SOL}$^{\dagger}$', b), w(r'P1, 28-week baseline', L)] + [w(sh.get(k, k), v) for k, v in S.items()]
n = (len(rows) + 1) // 2; open(sys.argv[3], 'w').write('\n'.join(rows[i] + ' & ' + (rows[i + n] if i + n < len(rows) else '& & &') + r' \\' for i in range(n)) + '\n')
