"""Analysis fixed by PLAN.md. Usage: run.py mde|build|estimate A|B   (in that order)"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, pandas as pd
import design
from design import WIN, TREATED, CONTROL, D, fee_expected, maker_sub
OUT = lambda: design.DATA + '/derived'
MARKS = ['m60', 'm300', 'res']
Z = 1.959964

def load_meta(step): return json.load(open(f'{design.DATA}/meta_{step}.json'))
def cells(step, v):
    """Every (cohort, window) a market belongs to in this step."""
    return [(c, w) for c, ws in WIN[step].items() for w, t in ws.items() if t <= v['t0'] < t + 14*D]
def usable(step, v):
    return v['status'] == 'ok' and all(v['fees'] == fee_expected(step, c, w, v['fam']) for c, w in cells(step, v))

def mark(ts, q, size, end, res, lo, hi):
    """Volume-weighted q over [t+lo, t+hi]; else last q up to t+hi; resolution once t+lo reaches the end."""
    cs = np.r_[0, np.cumsum(size)]; cq = np.r_[0, np.cumsum(size*q)]
    a = np.searchsorted(ts, ts + lo, 'left'); b = np.searchsorted(ts, ts + hi, 'right')
    vol = cs[b] - cs[a]; ok = (b > a) & (vol > 0)
    m = q[b - 1].copy(); m[ok] = (cq[b] - cq[a])[ok]/vol[ok]
    return np.where(ts + lo >= end, res, m)

def market(slug, v):
    z = np.load(f'{design.DATA}/trades/{slug}.npz'); k = z['out'] < 2
    ts, o, s, p, n, w = (z[x][k] for x in ('ts', 'out', 'side', 'price', 'size', 'w'))
    ts = ts.astype('i8'); q = np.where(o == 0, p, 1 - p); up = s*np.where(o == 0, 1, -1); res = v['up']
    if (np.diff(ts) < 0).any(): i = np.argsort(ts, kind='stable'); ts, o, s, p, n, w, q, up = (x[i] for x in (ts, o, s, p, n, w, q, up))
    d = dict(w=w, n=np.ones(len(ts)), ntl=n*p, fee=n*p*0.25*(p*(1 - p))**2, small=(n*p < 10).astype(float))
    if len(ts):
        for nm, (lo, hi) in {'m60': (60, 120), 'm300': (300, 360)}.items():
            m = mark(ts, q, n, v['t1'], res, lo, hi); d[nm] = n*s*(np.where(o == 0, m, 1 - m) - p)
        d['res'] = n*s*(np.where(o == 0, res, 1 - res) - p)
    else:
        for nm in MARKS: d[nm] = np.zeros(0)
    g = pd.DataFrame(d).groupby('w', sort=False).sum().reset_index()
    r = dict(slug=slug, asset=v['asset'], fam=v['fam'], t0=v['t0'], trades=len(ts), bad=int((~k).sum()),
             wallets=np.log1p(len(g)), smalltr=np.log1p(d['small'].sum()))
    i = (ts >= v['t0']) & (ts < v['t1']); T, Q, U = ts[i], q[i], up[i]
    j = (np.diff(T) <= 5) & (U[1:] != U[:-1]); r['spread'] = float(np.mean((Q[1:] - Q[:-1])[j]*U[1:][j])) if j.any() else np.nan
    grid = np.arange(v['t0'], v['t1'] + 1, 60); b = np.searchsorted(T, grid, 'right') - 1
    x = np.diff(np.where(b >= 0, Q[np.maximum(b, 0)], np.nan)) if len(T) else np.zeros(0); x = x[np.isfinite(x)]
    r['vol'] = float(np.std(x, ddof=1)) if len(x) > 2 else np.nan
    mid = (v['t0'] + v['t1'])/2; h = np.searchsorted(T, mid, 'left') - 1
    r['err'] = float((Q[h] - res)**2) if h >= 0 else np.nan
    r['mkw'] = r['mkr'] = np.nan
    f = f'{design.DATA}/maker/{slug}.npz'
    if os.path.exists(f):
        y = np.load(f); key = lambda a: pd.MultiIndex.from_arrays([a['tx'], a['w'], a['out'], a['side'], np.round(a['size'], 6)])
        mk = ~key(y).isin(key(z)); r['mkw'] = np.log1p(len(np.unique(y['w'][mk]))); r['mkr'] = np.log1p(mk.sum())
    return g, r

def build(step, only=None):
    M = load_meta(step); gs, rs = [], []
    for i, (slug, v) in enumerate(sorted(M.items(), key=lambda kv: (kv[1]['asset'], kv[1]['t0'], kv[0]))):
        if not usable(step, v) or (only and not only(v)): continue
        g, r = market(slug, v); g['mk'] = i; g['fam'] = v['fam']; g['t0'] = v['t0']; g['asset'] = v['asset']; r['mk'] = i; gs.append(g); rs.append(r)
    return pd.concat(gs, ignore_index=True), pd.DataFrame(rs)

def inwin(df, t, days=14): return df[(df.t0 >= t) & (df.t0 < t + days*D)]
def wallets(x):
    a = x.groupby('w')[['n', 'ntl', 'fee'] + MARKS].sum(); a['mks'] = x.groupby('w').size(); return a
def gap(a, m='m60'): return (a[m] - a['fee'])/a['ntl']

def ols(y, X, cl):
    XtX = np.linalg.pinv(X.T@X); b = XtX@(X.T@y); u = y - X@b
    S = pd.DataFrame(X*u[:, None]).groupby(cl).sum().values; G = len(S)
    return b, np.sqrt(np.diag(XtX@(S.T@S)@XtX)*G/(G - 1))
def est(b, se): return dict(est=float(b), se=float(se), lo=float(b - Z*se), hi=float(b + Z*se))

def mde(step):
    """Uses control markets in the real cohort's E window only."""
    fam = CONTROL[step]; t = WIN[step]['real']['E']
    g, _ = build(step, lambda v: v['fam'] == fam and t <= v['t0'] < t + 14*D)
    a = wallets(inwin(g, t, 7)); a = a[(a.n >= 10) & (a.mks >= 3)]; later = set(inwin(g, t + 7*D, 7).w)
    y = a.index.isin(later).astype(float); lo = (gap(a) < 0).values
    X = np.c_[np.ones(len(a)), lo]; b, se = ols(y, X, np.arange(len(a)))
    A = wallets(g); A = A[(A.n >= 20) & (A.mks >= 5)]; order = {}
    for _, x in g.groupby('asset'): order.update({m: k % 2 for k, m in enumerate(sorted(x.mk.unique()))})
    half = g.mk.map(order); h = [wallets(g[half == k]).reindex(A.index) for k in (0, 1)]
    rel = {}
    for m in MARKS:
        r = pd.concat([x[m]/x.ntl for x in h], axis=1).dropna().corr('spearman').iloc[0, 1]; rel[m] = dict(half=float(r), spearman_brown=float(2*r/(1 + r)))
    o = dict(step=step, n=len(a), n_below=int(lo.sum()), cont_above=float(b[0]), gap=est(b[1], se[1]), MDE=float(2.8*2*se[1]), reliability=rel, n_eligible_E=len(A))
    json.dump(o, open(f'{OUT()}/mde_{step}.json', 'w'), indent=1); return o

def panel(step, g, m='m60', minn=20, use='E'):
    ps = []
    for co, ws in WIN[step].items():
        for fam in ('15m', '1h'):
            x = g[g.fam == fam]; E, L, P = (inwin(x, ws[k]) for k in 'ELP')
            a = wallets(E); a = a[(a.n >= minn) & (a.mks >= 5)]; l = L.groupby('w').n.sum(); p = P.groupby('w').n.sum()
            a = a[a.index.isin(l.index)].copy(); q = wallets(pd.concat([E, L])).reindex(a.index) if use == 'EL' else a
            a['g'] = gap(q, m); a['e'] = q[m]/q.ntl; a['f'] = q.fee/q.ntl
            wl = wallets(L).reindex(a.index); a['eL'] = wl[m]/wl.ntl
            a['nL'] = l.reindex(a.index); a['nP'] = p.reindex(a.index).fillna(0); a['Y'] = (a.nP > 0).astype(float)
            a['dlog'] = np.log1p(a.nP) - np.log1p(a.nL); a['treated'] = int(fam == TREATED[step]); a['real'] = int(co == 'real'); ps.append(a.reset_index())
    return pd.concat(ps, ignore_index=True)

def ddd(p, y='Y', low=None, ctrl=False):
    lo = (p.g < 0).values.astype(float) if low is None else low.astype(float); T, R = p.treated.values, p.real.values
    X = np.c_[np.ones(len(p)), T, R, T*R, lo, lo*T, lo*R, lo*T*R]
    if ctrl: c = np.log(p.n.values); X = np.c_[X, c, c*T, c*R, c*T*R]
    b, se = ols(p[y].values, X, p.w.values); r = R == 1
    b2, s2 = ols(p[y].values[r], np.c_[np.ones(r.sum()), T[r], lo[r], lo[r]*T[r]], p.w.values[r])
    cs = [dict(treated=int(t), real=int(k), below=int(l), n=int(((T == t) & (R == k) & (lo == l)).sum()), mean=float(p[y].values[(T == t) & (R == k) & (lo == l)].mean()) if ((T == t) & (R == k) & (lo == l)).any() else None)
          for t in (1, 0) for k in (1, 0) for l in (1, 0)]
    return dict(beta=est(b[7], se[7]), real_only_dd=est(b2[3], s2[3]), cells=cs, wallets=int(p.w.nunique()))

def jump(p, h=0.05):
    x = p[p.g.abs() < h]; k = np.sqrt(1 - x.g.abs().values/h); lo = (x.g < 0).values.astype(float); T, R, g = x.treated.values, x.real.values, x.g.values
    B = np.c_[np.ones(len(x)), g, g*lo, lo]; X = np.concatenate([B*s[:, None] for s in (np.ones(len(x)), T, R, T*R)], 1)
    b, se = ols(x.Y.values*k, X*k[:, None], x.w.values); return dict(est(b[15], se[15]), n=len(x))

def nwvar(x, L=3):
    x = np.asarray(x) - np.mean(x); n = len(x); s = x@x
    for l in range(1, L + 1): s += 2*(1 - l/(L + 1))*(x[l:]@x[:-l])
    return s/n**2
def daily(step, mk, y):
    m = mk.copy(); m['day'] = m.t0//D*D; a = m.groupby(['day', 'asset', 'fam'])[y].mean().unstack('fam')
    d = (a[TREATED[step]] - a[CONTROL[step]]).groupby('day').mean().dropna(); dd = {}
    for co, ws in WIN[step].items():
        L, P = (d[(d.index >= ws[k]) & (d.index < ws[k] + 14*D)] for k in 'LP'); dd[co] = (P.mean() - L.mean(), nwvar(P.values) + nwvar(L.values), len(L), len(P))
    e = WIN[step]['real']['E']; sd = float(d[(d.index >= e) & (d.index < e + 14*D)].std()); r, q = dd['real'], dd['placebo']
    o = est(r[0] - q[0], np.sqrt(r[1] + q[1])); return dict(effect=o, real=est(r[0], np.sqrt(r[1])), placebo=est(q[0], np.sqrt(q[1])), sd_E=sd, effect_in_sd=[o['lo']/sd, o['est']/sd, o['hi']/sd], days=[r[2], r[3], q[2], q[3]])

EDGES = [-np.inf, -.2, -.1, -.05, -.03, -.015, 0, .015, .03, .05, .1, .2, np.inf]
def verdict_a(o, md):
    b = o['beta']
    if min(c['n'] for c in o['cells']) < 50: return 'UNINFORMATIVE (cell under 50 wallets)'
    if b['est'] <= -.05 and b['hi'] < 0: return 'SUPPORTS'
    if b['est'] >= .05 and b['lo'] > 0: return 'AGAINST'
    return 'NULL' if md['MDE'] <= .15 and md['reliability']['m60']['spearman_brown'] >= .2 else 'UNINFORMATIVE'
def verdict_b(o):
    b = o['effect']; return 'SUPPORTS' if b['est'] <= -.1 and b['hi'] < 0 else 'AGAINST' if b['est'] >= .1 and b['lo'] > 0 else 'NULL'

def estimate(step, g=None, mk=None):
    if g is None: g, mk = pd.read_pickle(f'{OUT()}/mw_{step}.pkl'), pd.read_pickle(f'{OUT()}/mk_{step}.pkl')
    md = json.load(open(f'{OUT()}/mde_{step}.json')); p = panel(step, g); o = dict(step=step, mde=md)
    o['sample'] = dict(markets=len(mk), taker_trades=int(mk.trades.sum()), unlabelled_rows=int(mk.bad.sum()), wallets_any=int(g.w.nunique()), panel_rows=len(p), panel_wallets=int(p.w.nunique()))
    o['a_primary'] = ddd(p); o['a_verdict'] = verdict_a(o['a_primary'], md)
    thin = (p.g < 0) & (p.e >= 0)
    q = p[thin | (p.g >= 0)]; o['a_thin_vs_above'] = ddd(q, low=((q.g < 0)).values)
    q = p[p.g < 0]; o['a_thin_vs_losers'] = ddd(q, low=(q.e >= 0).values)
    o['a_dlog'] = ddd(p, 'dlog'); o['a_jump'] = jump(p)
    o['a_robust'] = dict(resolution=ddd(panel(step, g, 'res')), m300=ddd(panel(step, g, 'm300')), min50=ddd(panel(step, g, minn=50)), groups_EL=ddd(panel(step, g, use='EL')), activity_control=ddd(p, ctrl=True))
    c = [(t, r, x) for (t, r), x in p.groupby(['treated', 'real'])]
    o['edge_persistence_E_L'] = {f'treated{t}_real{r}': float(x[['e', 'eL']].corr('spearman').iloc[0, 1]) for t, r, x in c}
    o['edge_summary'] = {f'treated{t}_real{r}': {k: float(v) for k, v in zip(['e_p10', 'e_med', 'e_p90', 'f_med', 'below_share', 'thin_share'], [*np.quantile(x.e, [.1, .5, .9]), x.f.median(), (x.g < 0).mean(), ((x.g < 0) & (x.e >= 0)).mean()])} for t, r, x in c}
    p['bin'] = pd.cut(p.g, EDGES, right=False, labels=False)
    o['bins'] = [dict(treated=int(t), real=int(r), bin=int(b), lo=float(EDGES[int(b)]), n=len(x), Y=float(x.Y.mean())) for (t, r, b), x in p.groupby(['treated', 'real', 'bin'])]
    for y in ('wallets', 'smalltr'): o['b_' + y] = daily(step, mk, y); o['b_' + y]['verdict'] = verdict_b(o['b_' + y])
    if step == 'A' and mk.mkw.notna().any():
        for y in ('mkw', 'mkr'): o['c_' + y] = daily(step, mk[mk.mkw.notna()], y)
    for y in ('spread', 'vol', 'err'): o['d_' + y] = daily(step, mk, y)
    comp = o['a_verdict'] == 'SUPPORTS' or o['b_wallets']['verdict'] == 'SUPPORTS'
    seen = [y for y in ('spread', 'vol', 'err') if o['d_' + y]['effect']['lo'] > 0 or o['d_' + y]['effect']['hi'] < 0]
    inside = all(o['d_' + y]['effect_in_sd'][0] > -.5 and o['d_' + y]['effect_in_sd'][2] < .5 for y in ('spread', 'vol', 'err'))
    o['P4'] = dict(composition_detected=comp, price_series_detected=seen, all_within_half_sd=inside, verdict='UNINFORMATIVE' if not comp else 'AGAINST' if seen else 'SUPPORTS' if inside else 'NOT ESTABLISHED')
    json.dump(o, open(f'{OUT()}/est_{step}.json', 'w'), indent=1); return o

if __name__ == '__main__':
    os.makedirs(OUT(), exist_ok=True); cmd, step = sys.argv[1:3]
    if cmd == 'mde': print(json.dumps(mde(step), indent=1))
    elif cmd == 'build':
        assert os.path.exists(f'{OUT()}/mde_{step}.json'), 'run mde first'
        g, m = build(step); g.to_pickle(f'{OUT()}/mw_{step}.pkl'); m.to_pickle(f'{OUT()}/mk_{step}.pkl'); print(len(g), len(m), int(m.trades.sum()))
    else: print(json.dumps(estimate(step), indent=1))
