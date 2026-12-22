"""usage: run.py select PANEL   choose controls from pre-event data only -> controls.json
       run.py power  PANEL   pseudo-event distribution, pre-trend and minimum detectable effects, pre-event data only -> power.json
       run.py main   PANEL OUT.json   every planned estimate"""
import sys, os, json, itertools, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from estim import *
J = lambda f: json.load(open(os.path.join(HERE, f)))
MK = J('markets.json'); name = lambda m: MK['ticker'].get(str(m), str(m))

def select(p):
    cand = [m for m in p.H if m not in (BTC, SOL) and m not in MK['touched']]
    t = table(p, cand, weeks(0, -28, 0)); blk = {m: [sum(t[m][s][0] for s in weeks(0, a, a + 4)) for a in range(-28, 0, 4)] for m in cand}
    order = lambda ms: sorted(ms, key=lambda m: -sum(blk[m][-3:]))
    ok = order([m for m in cand if min(blk[m]) >= 20]); ok2 = order([m for m in cand if min(blk[m][-3:]) >= 12])
    json.dump(dict(rule='P1: perpetuals with at least 20 active-owner awakenings in each of the seven 4-week blocks of weeks -28..-1. P2: at least 12 in each of the last three blocks. Both leave out treated markets and those changed by governance proposals 285-341.',
                   controls=ok, controls_p2=ok2, tickers=[name(m) for m in ok], tickers_p2=[name(m) for m in ok2]), open(os.path.join(HERE, 'controls.json'), 'w'), indent=1)
    print(len(ok), [name(m) for m in ok]); print(len(ok2), [name(m) for m in ok2])

def pseudo_events(p, con, tr=(BTC, SOL)):
    out = {}; ms = list(tr) + con; t = table(p, ms, weeks(0, -28, 0))
    for e in range(-20, -3):
        d = {m: delta(t, m, weeks(e * W, -8, 0), weeks(e * W, 0, 4)) for m in ms}
        out[e] = float(np.mean([d[m] for m in tr]) - np.mean([d[m] for m in con])); out[f'sd{e}'] = float(np.std([d[m] for m in con], ddof=1))
    return out, t

def power(p, out=True):
    con = J('controls.json')['controls']; con2 = J('controls.json')['controls_p2']; ev, t = pseudo_events(p, con); r = {}
    ms = [BTC, SOL] + con; crit = []; shift = []
    for e in range(-20, -3):
        d = {m: delta(t, m, weeks(e * W, -8, 0), weeks(e * W, 0, 4)) for m in ms}; v = np.array([d[m] for m in con]); S = v.sum(); N = len(v)
        pl = np.array([v[list(c)].mean() - (S - v[list(c)].sum()) / (N - 2) for c in itertools.combinations(range(N), 2)]); crit.append(np.quantile(np.abs(pl), .95)); shift.append(-np.quantile(pl, .2))
    r['removal'] = dict(crit_5pct=float(np.mean(crit)), mde80_log=float(np.mean(crit) + np.mean(shift)), mde80_ratio=float(np.exp(np.mean(crit) + np.mean(shift))),
        pseudo_events={k: v for k, v in ev.items() if isinstance(k, int)}, pseudo_abs_max=float(max(abs(v) for k, v in ev.items() if isinstance(k, int))), pseudo_sd=float(np.std([v for k, v in ev.items() if isinstance(k, int)])))
    r['pretrend'] = pretrend(t, [BTC, SOL], con, weeks(0, -8, 0)); r['pseudo_reversal'] = {}
    for z in (PSEUDO, PSEUDO - 5 * W):   # difference of two pre-event pseudo reversals stands in for real minus pseudo
        if z - LB < p.k0: continue
        r['pseudo_reversal'][z] = {name(m): stop_dd(p, m, z, z + 340) for m in [BTC, SOL]}
    dd = {z: {m: stop_dd(p, m, z, z + 340) for m in [SOL] + con2} for z in (PSEUDO, PSEUDO - 5 * W)}
    ok = [m for m in con2 if all(min(dd[z][m]['n_awakened'], dd[z][m]['n_incumbent']) >= 20 for z in dd)]
    x = np.array([dd[PSEUDO][m]['dd'] - dd[PSEUDO - 5 * W][m]['dd'] for m in ok])
    r['reversal'] = dict(n_controls=len(ok), sd=float(x.std(ddof=1)), crit_5pct=float(np.quantile(np.abs(x - x.mean()), .95)), mde80=float(np.quantile(np.abs(x - x.mean()), .95) + .84 * x.std(ddof=1)), sol=float(dd[PSEUDO][SOL]['dd'] - dd[PSEUDO - 5 * W][SOL]['dd']), mean=float(x.mean()), floor=1 / (len(ok) + 1))
    if out: json.dump(r, open(os.path.join(HERE, 'power.json'), 'w'), indent=1)
    return r

def bh(ps):
    i = np.argsort(ps); q = np.empty(len(ps)); m = 1.
    for k in range(len(ps) - 1, -1, -1): m = min(m, ps[i[k]] * len(ps) / (k + 1)); q[i[k]] = m
    return q.tolist()

def main_run(p, vol):
    if not os.path.exists(os.path.join(HERE, 'FREEZE.txt')): sys.exit('not frozen')
    con = J('controls.json')['controls']; T = [BTC, SOL]; R = {}; S = {}
    R['primary_removal'] = removal(p, T, con); con_r = [m for m in J('controls.json')['controls_p2'] if m != BONK]
    R['long_baseline'] = removal(p, T, con, npre=28)
    R['primary_reversal'] = reversal(p, [SOL], con_r, 0, 340)
    ev, _ = pseudo_events(p, con); pe = [v for k, v in ev.items() if isinstance(k, int)]; th = R['primary_removal']['theta']
    R['time_placebo'] = dict(values=pe, share_abs_at_least=float(np.mean(np.abs(pe) >= abs(th))), largest_abs=float(np.max(np.abs(pe))))
    t = table(p, T + con, weeks(0, -12, 12)); R['pretrend'] = pretrend(t, T, con, weeks(0, -8, 0)); R['pretrend_12w'] = pretrend(t, T, con, weeks(0, -12, 0))
    R['event_study'] = {int(s // W): v for s, v in weekly_gap(t, T, con, weeks(0, -12, 12)).items()}
    S['BTC only'] = removal(p, [BTC], con); S['SOL only'] = removal(p, [SOL], con)
    S['inactive owners (no trade anywhere in 28 days)'] = removal(p, T, con, status='inactive')
    S['owners new to the chain state (counts)'] = removal(p, T, con, status='new')
    S['persistent awakenings'] = removal(p, T, con, flt=persistent); S['one-off awakenings'] = removal(p, T, con, flt=oneoff)
    S['excluding wash-like awakenings'] = removal(p, T, con, flt=notwash)
    S['owners with several parent subaccounts'] = removal(p, T, con, flt=risk_multi); S['owners with one parent subaccount'] = removal(p, T, con, flt=risk_single)
    S['dormant 56 days'] = removal(p, T, con, lb=8 * W)
    S['drop week of 10 October'] = removal(p, T, con, drop=(-4,)); S['drop week before event'] = removal(p, T, con, drop=(-1,)); S['drop both weeks'] = removal(p, T, con, drop=(-4, -1))
    S['ten largest controls'] = removal(p, T, con[:10]); nf = [m for m in con if m not in MK['funding_changed']]; S['controls without funding-rate change'] = removal(p, T, nf)
    S['controls without ETH'] = removal(p, T, [m for m in con if m != ETH]); S['twelve holiday weeks'] = removal(p, T, con, npost=12)
    con_w = J('controls.json')['controls_p2']; S['wider control set (the P2 list)'] = removal(p, T, con_w)
    if ETH in con: S['ETH as pseudo-treated (spillover)'] = removal(p, [ETH], [m for m in con if m != ETH])
    # awakening against incumbents
    d = {}; pre, post = weeks(0, -8, 0), weeks(0, 0, 4)
    for m in T + con:
        h, c = p.H[m], p.C[m]; ti = {m: {s: incumbent_cell(p, m, s, h, c) for s in pre + post}}; d[m] = (delta(t, m, pre, post), delta(ti, m, pre, post))
    S['incumbent trading rate'] = did({m: d[m][1] for m in d}, T, con); S['awakening minus incumbent trading rate'] = did({m: d[m][0] - d[m][1] for m in d}, T, con)
    # volatility and size adjustment
    ms = T + con; y = np.array([d[m][0] for m in ms]); size = np.array([np.log(sum(t[m][s][0] for s in pre) + .5) for m in ms])
    if vol: 
        X = np.column_stack([np.ones(len(ms)), [vol[str(m)] for m in ms], size]); b = np.linalg.lstsq(X[2:], y[2:], rcond=None)[0]; e = y - X @ b
        S['adjusted for volatility change and market size'] = dict(did({m: float(z) for m, z in zip(ms, e)}, T, con), coef=b.tolist())
    S['BONK removal, February 2026'] = removal(p, [BONK], [m for m in con if m != BONK], ev=340)
    S['BTC at 1 February 2026 (fee still zero; should be null)'] = reversal(p, [BTC], con_r, 0, 340)
    cj = [m for m in con_r if m not in MK['wound_down_by_aug_2026']]
    S['BTC reversal, July 2026'] = reversal(p, [BTC], cj, 0, 940, pseudo=None)
    S['BONK reversal, July 2026'] = reversal(p, [BONK], cj, 0, 940, ev0={BONK: 340}, pseudo=None)
    ks = [k for k in S if 'p_two' in S[k]]
    for k, q in zip(ks, bh([S[k]['p_two'] for k in ks])): S[k]['q_bh'] = q
    R['secondary'] = S; a, b = R['primary_removal'].get('p_two', 1), R['primary_reversal'].get('p_two', 1)
    R['holm'] = [min(1, 2 * min(a, b)) if a <= b else max(b, min(1, 2 * min(a, b))), min(1, 2 * min(a, b)) if b < a else max(a, b, min(1, 2 * min(a, b)))]
    R['holm'] = [min(1, 2 * a) if a <= b else max(a, min(1, 2 * b)), min(1, 2 * b) if b < a else max(b, min(1, 2 * a))]
    return R

if __name__ == '__main__':
    p = load(sys.argv[2])
    if sys.argv[1] == 'select': assert p.k1 <= 1; select(p)
    elif sys.argv[1] == 'power': assert p.k1 <= 1; print(json.dumps(power(p), indent=0))
    else:
        import vol as V
        R = main_run(p, V.vols([BTC, SOL] + J('controls.json')['controls'], MK)); json.dump(R, open(sys.argv[3], 'w'), indent=1, default=float)
