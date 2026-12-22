"""Estimators for the fee-holiday test. Everything works on a Panel, so real and simulated data share one code path."""
import json, itertools, numpy as np

W = 28            # 6-hour snapshots per week
LB = 4 * W        # dormancy look-back, 28 days
BTC, SOL, BONK, ETH = 0, 5, 47, 1

class Panel:
    """H[m], C[m]: bool (owner, snapshot): position held / position changed since the previous snapshot in market m.
    A: bool (owner, snapshot) traded anything in the 6 h ending at the snapshot. X: exists. taker, maker: notional (sparse rows)."""
    def __init__(s, k0, k1, n, markets, H, C, A, X, tr=None, multi=None):
        s.k0, s.k1, s.n, s.markets, s.H, s.C, s.A, s.X, s.tr, s.multi = k0, k1, n, markets, H, C, A, X, tr, multi

def load(path, markets=None):
    z = np.load(path); k0, k1, n = int(z['k0']), int(z['k1']), int(z['n']); K = k1 - k0
    k = z['pk'].astype(np.int32) - k0; o = z['po']; sub = z['ps']; m = z['pm']; q = z['pq']
    A = np.zeros((n, K), bool); tr = z['tr']; A[tr[:, 1].astype(int), tr[:, 0].astype(int) - k0] = True
    X = np.zeros((n, K), bool); ex = z['ex']; X[ex[:, 1], ex[:, 0] - k0] = True
    # owners seen with at least two parent subaccounts (number mod 128) holding positions at the same snapshot, by snapshot
    key = np.unique((o.astype(np.int64) * K + k) * 128 + sub % 128) // 128; u, c = np.unique(key, return_counts=True); mm = u[c > 1]
    multi = np.zeros((n, K), bool); multi[mm // K, mm % K] = True
    H, C = Packed(K), Packed(K)
    for mk in (np.unique(m) if markets is None else markets):
        i = m == mk; h = np.zeros((n, K), bool); h[o[i], k[i]] = True
        ch = np.zeros((n, K), bool)
        a = np.stack([o[i], sub[i], k[i]], 1); qq = q[i]; r = np.lexsort((a[:, 2], a[:, 1], a[:, 0])); a = a[r]; qq = qq[r]
        if len(a):
            same = np.zeros(len(a), bool); same[1:] = (a[1:, 0] == a[:-1, 0]) & (a[1:, 1] == a[:-1, 1]) & (a[1:, 2] == a[:-1, 2] + 1)
            chg = ~same; chg[1:] |= same[1:] & (qq[1:] != qq[:-1]); j = chg & (a[:, 2] > 0); ch[a[j, 0], a[j, 2]] = True
            last = np.ones(len(a), bool); last[:-1] = ~same[1:]; j = last & (a[:, 2] + 1 < K); ch[a[j, 0], a[j, 2] + 1] = True
        H[int(mk)], C[int(mk)] = h, ch
    return Panel(k0, k1, n, sorted(H), H, C, A, X, tr, multi)

class Packed(dict):
    """bit-packed store of boolean arrays"""
    def __init__(s, K): super().__init__(); s.K = K
    def __setitem__(s, m, a): super().__setitem__(m, np.packbits(a, axis=1))
    def __getitem__(s, m): return np.unpackbits(super().__getitem__(m), axis=1, count=s.K).astype(bool)

def anyin(B, a, b):
    """any over snapshots a..b inclusive (panel-relative)"""
    return B[:, a:b + 1].any(1)

def week_cell(p, m, s, lb=LB, status='active', flt=None, h=None):
    """(awakenings, at risk) in the week after snapshot s for owners with no position in m at s-lb..s."""
    h = p.H[m] if h is None else h
    j = s - p.k0; dorm = ~anyin(h, j - lb, j); act = anyin(p.A, j - LB + 1, j); ex = p.X[:, j]
    aw = dorm & anyin(h, j + 1, j + W)
    r = {'active': dorm & act, 'inactive': dorm & ~act & ex, 'new': dorm & ~act & ~ex, 'all': dorm}[status]
    if flt is not None: r = r & flt(p, j) if flt.__name__.startswith('risk') else r
    a = aw & r
    if flt is not None and not flt.__name__.startswith('risk'): a = a & flt(p, m, j)
    return int(a.sum()), int(r.sum())

def persistent(p, m, j):
    """position seen on at least 3 distinct UTC-offset days (blocks of 4 snapshots) within 14 days of first detection"""
    h = p.H[m][:, j + 1:j + W + 57]; f = h[:, :W].argmax(1); n = h.shape[1]; d = np.zeros(p.n, int); idx = np.arange(p.n)
    for x in range(14):
        day = np.zeros(p.n, bool)
        for y in range(4):
            t = f + 4 * x + y; ok = t < n; day[ok] |= h[idx[ok], t[ok]]
        d += day
    return d >= 3
def oneoff(p, m, j): return ~persistent(p, m, j)
def notwash(p, m, j):
    """drop owners with >= 100k USDC traded in the awakening week and a maker share between 25% and 75%"""
    k = p.k0 + j; t = p.tr; i = (t[:, 0] > k) & (t[:, 0] <= k + W); a = np.zeros(p.n); b = np.zeros(p.n)
    np.add.at(a, t[i, 1].astype(int), t[i, 2]); np.add.at(b, t[i, 1].astype(int), t[i, 3]); v = a + b
    return ~((v >= 1e5) & (b >= .25 * v) & (b <= .75 * v))
def risk_multi(p, j): return anyin(p.multi, j - LB, j)
def risk_single(p, j): return ~anyin(p.multi, j - LB, j)

def table(p, markets, starts, **kw):
    out = {}
    for m in markets:
        h = p.H[m]; out[m] = {s: week_cell(p, m, s, h=h, **kw) for s in starts}
    return out

def delta(t, m, pre, post, counts=False):
    """log change in the weekly awakening hazard, post weeks against pre weeks (0.5 added to each count)"""
    f = lambda ss: (sum(t[m][s][0] for s in ss) + .5, max(1, sum(t[m][s][1] for s in ss)) if not counts else len(ss))
    a, b = f(post), f(pre); return float(np.log(a[0] / a[1]) - np.log(b[0] / b[1]))

def did(d, treated, controls):
    """mean treated minus mean control; permutation of the treated label over all markets; interval by inversion"""
    T = [x for x in treated]; pool = T + list(controls); g = len(T); v = np.array([d[m] for m in pool]); N = len(pool); S = v.sum()
    th = v[:g].mean() - v[g:].mean()
    pl = np.array([v[list(c)].mean() - (S - v[list(c)].sum()) / (N - g) for c in itertools.combinations(range(N), g)])
    p2 = float((np.abs(pl) >= abs(th) - 1e-12).mean()); p1 = float((pl >= th - 1e-12).mean())
    # interval: shifts tau for which the shifted-back treated values are not rejected at 5% (two-sided)
    def pv(tau):
        w = v.copy(); w[:g] -= tau; t0 = w[:g].mean() - w[g:].mean(); S = w.sum()
        q = np.array([w[list(c)].mean() - (S - w[list(c)].sum()) / (N - g) for c in itertools.combinations(range(N), g)])
        return (np.abs(q) >= abs(t0) - 1e-12).mean()
    grid = th + np.linspace(-4, 4, 801) * max(v[g:].std(ddof=1), 1e-6)
    ok = [x for x in grid if pv(x) > .05]; lo, hi = (min(ok), max(ok)) if ok else (np.nan, np.nan)
    unb = len(ok) and (abs(lo - grid[0]) < 1e-9 or abs(hi - grid[-1]) < 1e-9)
    return dict(theta=float(th), ratio=float(np.exp(th)), ci95=[float(lo), float(hi)], ci_hits_grid=bool(unb), p_two=p2, p_one=p1, floor=1 / len(pl), n_controls=len(controls),
                treated={int(m): float(d[m]) for m in T}, control_mean=float(v[g:].mean()), control_sd=float(v[g:].std(ddof=1)))

def weeks(ev, a, b): return [ev + W * j for j in range(a, b)]

def removal(p, treated, controls, ev=0, npre=8, npost=4, drop=(), **kw):
    pre = [s for j, s in zip(range(-npre, 0), weeks(ev, -npre, 0)) if j not in drop]; post = weeks(ev, 0, npost)
    ms = list(treated) + list(controls); t = table(p, ms, pre + post, **kw); cnt = kw.get('status') == 'new'
    r = did({m: delta(t, m, pre, post, cnt) for m in ms}, treated, controls)
    r['counts'] = {int(m): dict(pre=[sum(t[m][s][i] for s in pre) for i in (0, 1)], post=[sum(t[m][s][i] for s in post) for i in (0, 1)]) for m in treated}
    c = [sum(t[m][s][i] for m in controls for s in pre) for i in (0, 1)] + [sum(t[m][s][i] for m in controls for s in post) for i in (0, 1)]
    r['control_counts'] = dict(pre=c[:2], post=c[2:]); return r

def stop_dd(p, m, ev, rev, ev0=None):
    """stop rate of owners awakened after ev minus stop rate of incumbents, both trading m in the 4 weeks before rev.
    stop = no detected position change in m in weeks 2-4 after rev."""
    j0, r = (ev if ev0 is None else ev0) - p.k0, rev - p.k0
    base = anyin(p.C[m], r - 4 * W + 1, r); inc = anyin(p.H[m], j0 - LB, j0); stop = ~anyin(p.C[m], r + W + 1, r + 4 * W)
    a, b = base & ~inc, base & inc; na, nb = int(a.sum()), int(b.sum())
    sa, sb = int((a & stop).sum()), int((b & stop).sum())
    return dict(n_awakened=na, n_incumbent=nb, stop_awakened=sa / na if na else np.nan, stop_incumbent=sb / nb if nb else np.nan, dd=(sa / na - sb / nb) if na and nb else np.nan)

PSEUDO = -452      # pseudo event; its pseudo reversal is 340 snapshots later (k = -112) and its outcome window ends at k = 0

def reversal(p, treated, controls, ev, rev, minn=20, ev0=None, pseudo=PSEUDO):
    """Triple difference: [awakened - incumbent stop rate at the real reversal] minus [the same at a pre-event pseudo reversal
    with the same spacing], treated market minus mean control market."""
    ms = list(treated) + list(controls); ev0 = ev0 or {}
    r = {m: stop_dd(p, m, ev, rev, ev0.get(m)) for m in ms}
    z = {m: stop_dd(p, m, pseudo, pseudo + rev - ev0.get(m, ev)) for m in ms} if pseudo is not None else {m: None for m in ms}
    small = lambda c: c is not None and min(c['n_awakened'], c['n_incumbent']) < minn
    ok = [m for m in controls if not small(r[m]) and not small(z[m])]; bad = [m for m in treated if small(r[m]) or small(z[m])]
    cells = {int(m): dict(real=r[m], pseudo=z[m]) for m in treated}
    if bad or len(ok) < 5: return dict(not_estimable=True, treated_below_min=[int(m) for m in bad], n_controls=len(ok), cells=cells)
    d = {m: r[m]['dd'] - (z[m]['dd'] if z[m] else 0) for m in list(treated) + ok}
    out = did(d, treated, ok); out.pop('ratio'); out['cells'] = cells; out['controls_used'] = [int(m) for m in ok]
    raw = did({m: r[m]['dd'] for m in d}, treated, ok); out['without_pseudo_difference'] = {x: raw[x] for x in ('theta', 'p_two', 'ci95')}
    return out

def incumbent_cell(p, m, s, h, c):
    """trades in the week by owners who held m in the look-back: (owners with a position change, owners)"""
    j = s - p.k0; inc = anyin(h, j - LB, j); return int((inc & anyin(c, j + 1, j + W)).sum()), int(inc.sum())

def weekly_gap(t, treated, controls, starts):
    """mean treated minus mean control log hazard, week by week"""
    f = lambda m, s: np.log((t[m][s][0] + .5) / max(1, t[m][s][1]))
    return {s: float(np.mean([f(m, s) for m in treated]) - np.mean([f(m, s) for m in controls])) for s in starts}

def pretrend(t, treated, controls, starts):
    x = np.arange(len(starts)) - (len(starts) - 1) / 2
    sl = {m: float((x * [np.log((t[m][s][0] + .5) / max(1, t[m][s][1])) for s in starts]).sum() / (x ** 2).sum()) for m in list(treated) + list(controls)}
    r = did(sl, treated, controls); return dict(slope_per_week=r['theta'], p_two=r['p_two'], ci95=r['ci95'])
