"""Simulation of thm:kink_reveals / cor:kink_groups. Design: SPEC.md (frozen before the full run).
Run: python -I sim.py [--smoke]   (--smoke uses other seeds, tiny sizes, and writes to the path given by --out)"""
import sys, json, time, hashlib, os
import numpy as np
from collections import Counter
from multiprocessing import get_context
from numpy.polynomial.legendre import leggauss
from scipy.special import roots_jacobi
from scipy.stats import norm, binom
SMOKE = '--smoke' in sys.argv
BASE = 999_000 if SMOKE else 20261221
NW = 10
def rng_for(*key): return np.random.default_rng(np.random.SeedSequence([BASE, *key]))
pos = lambda z: np.maximum(z, 0)

# ------------------------------------------------------------------ core estimators
def exact_sweep(curve, top):
    """Exact kinks of a convex piecewise-linear curve with integer kinks in (0,top], from curve values at integers only.
    Uses one-sided slopes (first differences) and tangent intersections. Returns Counter{size: multiplicity}."""
    val = {}
    def B(t):
        if t not in val: val[t] = int(curve(t))
        return val[t]
    out = Counter(); stack = [(0, top + 1)]
    while stack:
        l, r = stack.pop()                       # look for kinks strictly between l and r
        if r - l < 2: continue
        sl, sr = B(l + 1) - B(l), B(r) - B(r - 1)
        if sl == sr: continue
        num = (B(r) - sr * r) - (B(l) - sl * l); den = sl - sr
        m = num // den                           # intersection of the two tangents (floor)
        m = min(max(m, l + 1), r - 1)
        j = (B(m + 1) - B(m)) - (B(m) - B(m - 1))
        if j: out[m] += j
        stack += [(l, m), (m, r)]
    return out

def estimate(y, d, kc, kmax=60):
    """y: (P,J+1) mean records at rates 0,d,2d,..., in flow units (kappa=1).
    count: two-rate estimator of part (iv) at rates 0 and kc*d, rounded.
    sizes: k-th largest = integral of clip(N(s)-(k-1),0,1), N = nonincreasing (least-squares) fit of the cell slopes."""
    P, J1 = y.shape; J = J1 - 1
    n = np.rint((y[:, 0] - y[:, kc]) / (kc * d)).astype(int)
    q = np.empty((P, J)); best = np.full((P, J), np.inf)
    for a in range(J):
        m = (y[:, [a]] - y[:, a + 1:]) / (d * np.arange(1, J - a + 1))           # mean of slopes a..b
        best[:, a:] = np.minimum(best[:, a:], np.maximum.accumulate(m[:, ::-1], 1)[:, ::-1])
    q = best
    s = np.stack([d * np.clip(q - k, 0, 1).sum(1) for k in range(kmax)], 1)
    return n, s

def score(y, d, kc, f, tols=(.1, .25)):
    """f: (P,m) true signed sizes (0 = absent). Truth: number and sizes of positive entries."""
    n, s = estimate(y, d, kc); t = -np.sort(-pos(f), 1); nt = (t > 0).sum(1)
    err = np.abs(s[:, :t.shape[1]] - t).max(1); ok = n == nt
    return dict(count=ok, abs_count_err=np.abs(n - nt), nhat=n, ntrue=nt, err=err, **{f'size{a}': ok & (err <= a + 1e-9) for a in tols})
def summ(sc):
    return dict(count=float(sc['count'].mean()), size01=float(sc['size0.1'].mean()), size025=float(sc['size0.25'].mean()),
                mean_abs_count_err=float(sc['abs_count_err'].mean()), median_max_size_err=float(np.median(sc['err'])), P=int(len(sc['count'])))

# ------------------------------------------------------------------ populations
LAT = 1_000_000
DISTS = ['exponential', 'lognormal', 'uniform', 'pareto1.5', 'ties', 'near_ties']
def pop_A(rng, dist):
    n = rng.integers(1, 51)
    if dist == 'exponential': z = rng.exponential(size=n)
    elif dist == 'lognormal': z = rng.lognormal(0, 1, n)
    elif dist == 'uniform': z = rng.uniform(0, 2, n)
    elif dist == 'pareto1.5': z = np.minimum((1 - rng.random(n)) ** (-1 / 1.5), 1000)
    elif dist == 'ties': z = rng.choice([.25, .5, 1., 2.], n)
    else:
        c = rng.exponential(size=max(1, n // 3)); z = rng.choice(c, n) + rng.integers(0, 4, n) * 10. ** rng.integers(-6, -2, n)
    f = np.maximum(np.rint(z * LAT).astype(np.int64), 1) * rng.choice([1, -1], n, p=[.6, .4])
    f[rng.random(n) < .2] = 0
    return f
FMIN, FMAX, NB, NS, ND = .3, 2.5, 10, 10, 5
def sizes_B(rng, shape):
    u = rng.random(shape); m = .7; return FMIN - m * np.log(1 - u * (1 - np.exp(-(FMAX - FMIN) / m)))
def pop_B(rng, P):
    f = np.zeros((P, NB + NS + ND)); s = sizes_B(rng, f.shape)
    nb, ns = rng.integers(1, NB + 1, P), rng.integers(0, NS + 1, P); k = np.arange(NB)
    f[:, :NB] = np.where(k < nb[:, None], s[:, :NB], 0); f[:, NB:NB + NS] = np.where(k < ns[:, None], -s[:, NB:NB + NS], 0)
    return f                                    # remaining columns are dormant units, f=0
THETA = 4.0
def grid(d): J = int(np.ceil(THETA / d - 1e-9)); return d * np.arange(J + 1), (max(1, int(round(FMIN / d))) if d <= FMIN + 1e-9 else 1)
def flow(f, th):                                # one-sided buy rate; sell rate 0
    return pos(f[..., None] - th).sum(-2) - pos(-f).sum(-1)[..., None]
RG = [10 ** (k / 2) for k in range(6, 15)]      # total records 1e3 ... 1e7
def curve_vs_R(rng, mean, d, kc, truth, var=None, RG=RG, sig=1.):
    """records average to N(mean, var/n0); n0 = R // number of rates. Also the no-noise limit."""
    J1 = mean.shape[1]; var = sig ** 2 * np.ones_like(mean) if var is None else var; out = []
    for R in RG:
        n0 = max(1, int(R) // J1); out.append(dict(R=int(R), n0=n0, **summ(score(mean + np.sqrt(var / n0) * rng.normal(size=mean.shape), d, kc, truth))))
    return dict(by_R=out, limit=summ(score(mean, d, kc, truth)), R90_count=R90(out, 'count'), R90_size01=R90(out, 'size01'), R90_size025=R90(out, 'size025'))
def R90(o, k, lvl=.9):
    v = [r[k] for r in o]; x = [np.log10(r['R']) for r in o]
    for i, a in enumerate(v):
        if a >= lvl:
            if i == 0: return float(10 ** x[0])
            return float(10 ** (x[i - 1] + (lvl - v[i - 1]) / (a - v[i - 1]) * (x[i] - x[i - 1])))
    return None

# ------------------------------------------------------------------ A
def A_exact(arg):
    di, block, P = arg; rng = rng_for(1, di, block); r = Counter()
    for _ in range(P):
        f = pop_A(rng, DISTS[di]); fp, fm = f[f > 0], -f[f < 0]; top = int(np.abs(f).max(initial=1)) + 5
        c0 = int(rng.integers(0, 10 ** 6)); thm = int(rng.integers(0, LAT)); cs = int(pos(fm - thm).sum())
        rec = exact_sweep(lambda t: pos(fp - t).sum() - cs + c0, top); T = Counter(fp.tolist())
        r['pop'] += 1; r['buy_exact'] += rec == T
        rec = exact_sweep(lambda t: pos(fm - t).sum(), top); r['sell_exact'] += rec == Counter(fm.tolist())
        # sweep stopping at Theta: sizes below, number at or above
        Th = int(rng.integers(2, top)); B = lambda t: int(pos(fp - t).sum())
        rec = exact_sweep(B, Th - 1); r['trunc_exact'] += rec == Counter(fp[fp < Th].tolist()) and B(Th - 1) - B(Th) == (fp >= Th).sum()
        # dormant units removed: same curve; recovered number excludes them
        r['has_dormant'] += (f == 0).any(); r['dormant_seen'] += sum(exact_sweep(lambda t: pos(f - t).sum(), top).values()) != len(fp)
        # two-sided rate: slope = -(N - N^-) at every break; adding a pair (g,-g) is invisible
        t = np.unique(np.r_[0, np.abs(f), np.abs(f) + 1]); D = lambda f, t: pos(f[:, None] - t).sum(0) - pos(-f[:, None] - t).sum(0)
        sl = D(f, t + 1) - D(f, t); r['sym_slope_is_difference'] += np.array_equal(-sl, (f[:, None] > t).sum(0) - (-f[:, None] > t).sum(0))
        g = int(rng.integers(1, top)); r['sym_pair_invisible'] += np.array_equal(D(f, t), D(np.r_[f, g, -g], t))
        r['one_sided_sees_pair'] += exact_sweep(lambda t: pos(np.r_[f, g, -g] - t).sum(), top) != T
        r['sym_count_wrong'] += -sl[0] != len(fp); r['has_seller'] += len(fm) > 0
        # pooled base: random firms, sweep returns net sizes; reshuffle inside firms invisible
        nf = int(rng.integers(1, len(f) + 1)); firm = rng.integers(0, nf, len(f)); net = np.bincount(firm, f, nf).astype(np.int64)
        rec = exact_sweep(lambda t: pos(net - t).sum(), int(np.abs(net).max(initial=1)) + 5)
        r['pooled_net_exact'] += rec == Counter(net[net > 0].tolist()); r['pooled_count_equals_units'] += sum(rec.values()) == len(fp)
        r['pooled_sizes_equal_units'] += rec == T
        # firm-by-firm rates at the fine base determine firm nets (thm:base_order (ii))
        good = True
        for b in range(nf):
            m = f[firm == b]
            if len(m): good &= sum(k * v for k, v in exact_sweep(lambda t: pos(m - t).sum(), top).items()) - sum(k * v for k, v in exact_sweep(lambda t: pos(-m - t).sum(), top).items()) == net[b]
        r['separate_rates_give_nets'] += bool(good)
        # known heterogeneous curvature remark: bends at m_i with jump 1/c_i (checked in floating point on the lattice)
        c = rng.uniform(.5, 2, len(fp)); mm = np.unique(fp); BB = lambda t: (pos(fp[:, None] - t) / c[:, None]).sum(0)
        if len(fp): jump = BB(mm + 1.) - 2 * BB(mm + 0.) + BB(mm - 1.); r['curv_jump_ok'] += np.allclose(jump, [(1 / c[fp == v]).sum() for v in mm], atol=1e-4)
        else: r['curv_jump_ok'] += 1
    return DISTS[di], dict((k, int(v)) for k, v in r.items())

def A_bound(arg):
    """coverage of part (iv) and of rounding at the stated n0, by population."""
    di, P, M = arg; rng = rng_for(2, di); out = []
    for _ in range(P):
        f = pop_A(rng, DISTS[di]) / LAT; fp = f[f > 0]; sk = 10. ** rng.integers(-1, 2); beta = rng.choice([.25, .05, .01]); n0 = int(rng.choice([10, 100, 1000]))
        th = rng.uniform(0, 1.1 * fp.max(initial=1)); d = 10 ** rng.uniform(-1.3, 0)
        G = lambda t: pos(fp - t).sum() - pos(-f).sum()
        e = 2 * sk / d * np.sqrt(np.log(2 / beta) / n0); z = rng.normal(size=(2, M)) * sk / np.sqrt(n0)
        Nh = (G(th) + z[0] - G(th + d) - z[1]) / d; lo, hi = (fp > th + d).sum(), (fp > th).sum()
        cov = np.mean((Nh >= lo - e) & (Nh <= hi + e))
        # stated n0 with an empty cell
        e0 = np.r_[0, np.sort(fp)]; k = rng.integers(0, len(e0)); nxt = e0[k + 1] if k + 1 < len(e0) else e0[k] + 1
        ok = {}
        if nxt - e0[k] > 1e-3:
            d2 = (nxt - e0[k]) * rng.uniform(.5, .999); N0 = np.floor(16 * sk ** 2 * np.log(2 / beta) / d2 ** 2) + 1; true = (fp > e0[k]).sum()
            for fr in (.1, .25, .5, 1.):
                n = max(1, np.floor(N0 * fr)); z = rng.normal(size=(2, M)) * sk / np.sqrt(n)
                ok[fr] = float(np.mean(np.rint((G(e0[k]) + z[0] - G(e0[k] + d2) - z[1]) / d2) == true))
        out.append((float(beta), float(sk), n0, float(cov), ok))
    return out

def A_tape(rng, P, T):
    """(ii): two populations with equal unit nets at every history give the same tape under history-dependent rates; under finer billing they do not."""
    dmax = dfine = 0.
    for _ in range(P):
        nf, m = int(rng.integers(1, 6)), 3; w = rng.normal(size=(nf, m)) * .05; r = rng.uniform(0, .7, (nf, 1)) * np.ones((1, m))
        c = rng.normal(size=(nf, m)) * .05; c -= c.mean(1, keepdims=True); eps = rng.normal(size=T)
        def run(w, pooled):
            s = np.zeros_like(r); x = 0.; X = []
            for t in range(T):
                s = x + r * s; q = w * s; q = q.sum(1) if pooled else q.ravel(); tp, tm = .05 * abs(np.sin(3 * x)), .03 * (x > 0)
                x = .3 * x + (pos(q - tp) - pos(-q - tm)).sum() + eps[t]; X.append(x)
            return np.array(X)
        dmax = max(dmax, np.abs(run(w, True) - run(w + c, True)).max()); dfine = max(dfine, np.abs(run(w, False) - run(w + c, False)).max())
    return dict(max_abs_tape_gap_pooled=float(dmax), max_abs_tape_gap_fine=float(dfine), pops=P, T=T)

def A_rule(rng, P):
    r = Counter()
    for _ in range(P):
        f = pop_A(rng, 'exponential'); f = f[f != 0]
        if len(f) < 2: f = np.array([LAT, 2 * LAT])
        gbar = 1.; g = rng.uniform(-gbar, gbar, 100); r['pop'] += 1
        r['dormant_locked_at_gbar'] += (pos(g - gbar) - pos(-g - gbar) == 0).all(); r['some_awake_below_gbar'] += (pos(np.abs(np.r_[g, gbar]) - .9 * gbar) > 0).any()
        i, j = rng.choice(len(f), 2, replace=False); c = int(rng.integers(1, LAT)); h = f.copy(); h[i] += c; h[j] -= c
        t = np.unique(np.r_[0, np.abs(f), np.abs(h), abs(f[i] + f[j])]); u = lambda v: np.r_[np.delete(v, [i, j]), v[i] + v[j]]
        C = lambda v: pos(v[:, None] - t).sum(0) - pos(-v).sum()
        r['shared_unit_confounded'] += np.array_equal(C(u(f)), C(u(h))); r['alone_separated'] += not (np.array_equal(C(f), C(h)) and pos(-f).sum() == pos(-h).sum()) or Counter(f.tolist()) == Counter(h.tolist())
        Th = 5 * LAT; tt = np.arange(0, 11) * LAT // 2; a, b = np.array([6, 8]) * LAT, np.array([7, 7]) * LAT
        r['truncated_confounded'] += np.array_equal(pos(a[:, None] - tt).sum(0), pos(b[:, None] - tt).sum(0))
    return dict((k, int(v)) for k, v in r.items())

# ------------------------------------------------------------------ B, analytic-mean experiments
def B_task(arg):
    name, par, P = arg; key = [3, int(hashlib.sha256(json.dumps([name, par]).encode()).hexdigest()[:8], 16)]; rng = rng_for(*key)
    f = pop_B(rng_for(3, 0), P)                # the same populations in every experiment
    d = .1; th, kc = grid(d); extra = {}; sig = 1.; var = None; truth = f; mean = None
    if name == 'baseline': sig = par['sigma']
    elif name == 'grid': d = par['delta']; th, kc = grid(d)
    elif name == 'shade':                       # share phi of units shade
        S = rng.random(f.shape) < par['phi']; s = par['s']
        if par['mode'] == 'proportional': mean = flow(np.where(S, (1 - s) * f, f), th); extra['size01_vs_shaded'] = None
        elif par['mode'] == 'only_when_taxed': mean = flow(np.where(S, (1 - s) * f, f), th); mean[:, 0] = flow(f, th[:1])[:, 0]
        else:                                   # own-impact: x = (f-theta)_+/(1+lam); no-fee trade f/(1+lam)
            c = np.where(S, 1 + s, 1.); mean = (pos(f[..., None] - th) / c[..., None]).sum(1) - (pos(-f) / c).sum(1)[:, None]; truth = f / c
    elif name == 'curvature':
        v = par['v']; c = np.exp(v * rng.normal(size=f.shape)) if par['mode'] == 'hetero' else np.full(f.shape, v)
        mean = (pos((c * f)[..., None] - th) / c[..., None]).sum(1) - pos(-f).sum(1)[:, None]
    elif name == 'drift':
        z = np.linspace(-6, 6, 241); pz = norm.pdf(z); pz /= pz.sum(); mean = np.zeros((P, len(th))); var = np.zeros_like(mean)
        for i in range(P):
            a = f[i][f[i] != 0][:, None] * (1 + par['v'] * z)                       # (n,Z)
            g = pos(a[..., None] - th) - pos(-a)[..., None]                          # (n,Z,J)
            if par['mode'] == 'common': g = g.sum(0, keepdims=True)
            m = np.einsum('nzj,z->nj', g, pz); mean[i] = m.sum(0); var[i] = 1 + (np.einsum('nzj,z->nj', g ** 2, pz) - m ** 2).sum(0)
    elif name == 'netted':
        m = par['m']; nf = rng.integers(1, 7, P); k = np.arange(6)
        g = sizes_B(rng, (P, 6, m)) * rng.choice([1, -1], (P, 6, m), p=[.6, .4]) * (k < nf[:, None])[..., None]
        net = g.sum(2); top = max(THETA, np.abs(net).max() + d); th = d * np.arange(int(np.ceil(top / d)) + 1)
        truth, units = net, g.reshape(P, -1); f = net
        L = lambda a: np.rint(a * LAT).astype(np.int64); gi = L(g); ni = gi.sum(2); ex = 0; nh = []
        for i in range(P):
            rec = exact_sweep(lambda t: pos(ni[i] - t).sum(), int(np.abs(ni[i]).max()) + 5); ex += rec == Counter(ni[i][ni[i] > 0].tolist()); nh.append(sum(rec.values()))
        nh = np.array(nh); nu = (units > 0).sum(1); w = nu > 0
        extra = dict(noise_free_net_exact=ex / P, noise_free_count_equals_buying_strategies=float((nh == nu).mean()), mean_buying_strategies=float(nu.mean()), mean_count_found=float(nh.mean()),
                     mean_count_ratio=float((nh[w] / nu[w]).mean()), mean_missing=float((nu - nh).mean()), found_volume_over_gross_volume=float(pos(net).sum() / pos(units).sum()), firms_with_net_below_fmin=float(((net > 0) & (net < FMIN)).sum() / (net > 0).sum()))
    if mean is None: mean = flow(f, th)
    out = curve_vs_R(rng, mean, d, kc, truth, var, sig=sig)
    if var is not None: out['by_R'] = [r for r in out['by_R']]
    if name == 'netted':
        s2 = curve_vs_R(rng, mean, d, kc, units); extra['strategies_count_by_R'] = [r['count'] for r in s2['by_R']]; extra['strategies_size01_by_R'] = [r['size01'] for r in s2['by_R']]
    if 'size01_vs_shaded' in extra: extra['size01_vs_shaded'] = curve_vs_R(rng, mean, d, kc, np.where(S, (1 - par['s']) * f, f))['limit']['size01']
    return dict(name=name, par=par, P=P, **out, **extra)

def B_heavy(arg):
    """record-level noise: nested averages of iid draws with variance one."""
    df, block, P, RG = arg; rng = rng_for(4, df, block); f = pop_B(rng_for(3, 0), (block + 1) * P)[block * P:]; th, kc = grid(.1); mean = flow(f, th); J1 = len(th)
    n0 = [int(R) // J1 for R in RG]; c = 1. if df == 0 else np.sqrt((df - 2) / df); S = np.zeros_like(mean); prev = 0; out = []
    for n in n0:
        k = n - prev
        while k > 0:
            m = min(k, 2000); e = rng.normal(size=(m, *mean.shape)) if df == 0 else rng.standard_t(df, size=(m, *mean.shape)); S += c * e.sum(0); k -= m
        prev = n; sc = score(mean + S / n, .1, kc, f); out.append([sc['count'].tolist(), sc['size0.1'].tolist(), sc['size0.25'].tolist(), sc['abs_count_err'].tolist(), sc['err'].tolist()])
    return df, out
def B_heavy_bound(rng, M):
    out = []
    for df in (0, 5, 3):
        c = 1. if df == 0 else np.sqrt((df - 2) / df)
        for n0 in (2, 10, 100):
            m = 0; miss = Counter()
            while m < M:
                k = min(M - m, 200000 // max(1, n0 // 10)); z = rng.normal(size=(2, k, n0)) if df == 0 else rng.standard_t(df, size=(2, k, n0)); D = np.abs(c * (z[0].mean(1) - z[1].mean(1)))
                for b in (.05, .01, .001): miss[b] += int((D > 2 * np.sqrt(np.log(2 / b) / n0)).sum())
                m += k
            out.append(dict(df=df or 'normal', n0=n0, miss={str(b): miss[b] / m for b in miss}, draws=m))
    return out

# ------------------------------------------------------------------ B1 and "together": feedback market with memory
def market(rng, f, A_mode, G, R, opt):
    """x_t = a x_{t-1} + sum_i trade_i + eps, kappa=sigma=1. Unit signal s_i,t = x_{t-1} + r_i s_i,t-1, no-fee flow w_i s_i, w_i = f_i/A.
    Every G periods the supervisor puts the price at A (price-only reset) and charges a random grid rate for one period; other periods are fee-free.
    G=0: full reset (memories too). Returns records y - aA, rate index, mean no-fee flow at the tests."""
    P, n = f.shape; a = .3; r = rng.uniform(.2, .7, f.shape); A = np.abs(f / (1 - r)).sum(1) / .5; w = f / A[:, None]
    d = opt.get('delta', .1); th, kc = grid(d); J1 = len(th); C = 200; cyc = int(np.ceil(R / C)); firm = opt.get('firm', 1)
    sh = 1 - opt.get('s', 0) * (rng.random(f.shape) < opt.get('phi', 0)); cu = np.exp(opt.get('cv', 0) * rng.normal(size=f.shape)); v = opt.get('v', 0); df = opt.get('df', 0)
    noise = lambda: rng.normal(size=(P, C)) if not df else rng.standard_t(df, size=(P, C)) * np.sqrt((df - 2) / df)
    burn = 20 if G else 0; s = np.zeros((P, C, n)); x = np.zeros((P, C)); Y = np.empty((cyc, P, C)); I = np.empty((cyc, P, C), int); mf = np.zeros((P, n)); wx, rx = w[:, None], r[:, None]
    if firm > 1: cu = cu[:, :(n // firm)]
    for c in range(-burn, cyc):
        for g in range(max(G, 1)):
            if g == 0:
                x = np.broadcast_to(A[:, None], (P, C)); s = (x[..., None] + rx * s) if G else np.broadcast_to(x[..., None], (P, C, n))
                q = wx * s; base = q
                if v: q = q * (1 + v * rng.normal(size=q.shape))
                q = q * sh[:, None]
                if firm > 1: q = q[..., :n // firm * firm].reshape(P, C, n // firm, firm).sum(-1)
                # systematic allocation: every rate equally often up to one
                i = (rng.permuted(np.arange(P * C).reshape(P, C) % J1, axis=1) + c) % J1; cc = cu[:, None]
                F = (pos(cc * q - th[i][..., None]) / cc - pos(-q)).sum(-1); xn = a * x + F + noise()
                if c >= 0: Y[c] = xn - a * x; I[c] = i; mf += base.sum(1)
            else:
                s = x[..., None] + rx * s; xn = a * x + (wx * s).sum(-1) + noise()
            x = xn
    return Y, I, mf / (cyc * C), th, kc, d, firm
def B_market(arg):
    label, G, opt, block, P, RG = arg; key = int(hashlib.sha256(label.encode()).hexdigest()[:8], 16); rng = rng_for(5, key, block)
    f = pop_B(rng_for(3, 0), (block + 1) * P)[block * P:]
    if opt.get('firm', 1) > 1:                  # assign strategies to firms at random
        f = np.take_along_axis(f, np.argsort(rng.random(f.shape), 1), 1)[:, :24]
    Y, I, mf, th, kc, d, firm = market(rng, f, None, G, int(RG[-1]), opt); P_, J1 = len(f), len(th); C = Y.shape[2]; res = []
    def nets(q): return q if firm == 1 else q.reshape(P_, -1, firm).sum(-1)
    for R in RG:
        c = max(1, int(R) // C); off = (np.arange(P_)[:, None] * J1 + I[:c].transpose(1, 0, 2).reshape(P_, -1)).ravel()
        cnt = np.bincount(off, minlength=P_ * J1).reshape(P_, J1); S = np.bincount(off, Y[:c].transpose(1, 0, 2).ravel(), P_ * J1).reshape(P_, J1); y = S / np.maximum(cnt, 1)
        o = {}
        for nm, tr in (('at_test', mf), ('at_rest', f), ('net_at_test', nets(mf))):
            sc = score(y, d, kc, np.where(np.abs(tr) < 1e-12, 0, tr)); o[nm] = [sc['count'].tolist(), sc['size0.1'].tolist(), sc['size0.25'].tolist(), sc['abs_count_err'].tolist(), sc['err'].tolist()]
        res.append(o)
    return label, res, float(np.mean([pos(mf[i]).sum() / pos(f[i]).sum() for i in range(P_)]))

def B_passive(arg):
    """one continuing market, rate redrawn every period, no resets. Conditioning on the public history."""
    block, P, T = arg; rng = rng_for(6, block); f = pop_B(rng_for(3, 0), (block + 1) * P)[block * P:]; n = f.shape[1]; a = .3
    r = rng.uniform(.2, .7, f.shape); A = np.abs(f / (1 - r)).sum(1) / .5; w = f / A[:, None]; C = 40; wx, rx = w[:, None], r[:, None]
    def run(T, th):
        x = np.zeros((P, C)); s = np.zeros((P, C, n)); X = np.empty((T, P, C)); Fl = np.empty((T, P, C)); I = rng.integers(0, 41, (T, P, C)); SS = np.empty((T, P, C, n), np.float32) if th is not None else None
        for t in range(T):
            X[t] = x; s = x[..., None] + rx * s; q = wx * s; F = (pos(q - (th[np.arange(P)[:, None], I[t]][..., None] if th is not None else 0)) - pos(-q)).sum(-1); Fl[t] = F; x = a * x + F + rng.normal(size=x.shape)
            if SS is not None: SS[t] = s
        return X, Fl, I, SS, x
    X = run(400, None)[0][100:]; h = 1.5 * X.std((0, 2)); scale = 1.5 * h / A; th = scale[:, None] * .1 * np.arange(41)
    X, Fl, I, SS, xl = run(T, th); nxt = np.concatenate([X[1:], xl[None]]); y = nxt - a * X; lag2 = np.concatenate([np.zeros_like(X[:1]), X[:-1]]); hh = h[None, :, None]
    ok0 = np.zeros(X.shape, bool); ok0[50:] = True; m1 = ok0 & (np.abs(X / hh - 1) <= .1); out = {}
    t2 = np.array([lag2[:, p][m1[:, p]].mean() for p in range(P)])[None, :, None]; m2 = m1 & (np.abs(lag2 - t2) <= .1 * hh)
    for nm, m in (('all_periods', ok0), ('last_price_within_10pct', m1), ('last_two_prices_within_10pct', m2)):
        o = {'noisy': [], 'no_news_noise': []}; keep = []; Yb = {k: np.zeros((P, 41)) for k in o}; tr = np.zeros(f.shape); good = np.ones(P, bool)
        for p in range(P):
            k = m[:, p]; keep.append(k.mean()); cnt = np.bincount(I[:, p][k], minlength=41); good[p] = cnt.min() > 0
            for kk, v in (('noisy', y), ('no_news_noise', Fl)): Yb[kk][p] = np.bincount(I[:, p][k], v[:, p][k], 41) / np.maximum(cnt, 1) / scale[p]
            tr[p] = w[p] * SS[:, p][k].mean(0) / scale[p]
        for kk in o:
            sc = score(Yb[kk], .1, 3, np.where(np.abs(tr) < 1e-12, 0, tr)); o[kk] = [(sc['count'] & good).tolist(), (sc['size0.1'] & good).tolist(), (sc['size0.25'] & good).tolist(), sc['abs_count_err'].tolist(), sc['err'].tolist()]
        out[nm] = dict(keep=float(np.mean(keep)), **o)
    return out, T * C, float(np.mean(1 / scale))
def pack(L):
    v = [np.concatenate([np.asarray(x[i], float) for x in L]) for i in range(5)]
    return dict(count=float(v[0].mean()), size01=float(v[1].mean()), size025=float(v[2].mean()), mean_abs_count_err=float(v[3].mean()), median_max_size_err=float(np.median(v[4])), P=len(v[0]))

# ------------------------------------------------------------------ C
a_, kW, rc, sg = .3, .1, .5, .02
def pair(K, de):
    x, w = leggauss(K); xr, wr = roots_jacobi(K - 1, 0, 1); xr, wr = np.r_[-1, xr], np.r_[2 / K ** 2, wr / (1 + xr)]
    return (rc + de * x, w / 2), (rc + de * xr, wr / 2)
def cK(K):
    (_, w1), (_, w2) = pair(K, .1); u = np.unique(np.r_[1 / w1, 1 / w2]); D = np.abs(pos(w1[:, None] * u - 1).sum(0) - pos(w2[:, None] * u - 1).sum(0)); i = D.argmax(); return float(D[i]), float(u[i])
def imp(p, L=30):
    r, w = p; x = [1.]; s = np.zeros(len(r))
    for _ in range(L): s = x[-1] + r * s; x.append(a_ * x[-1] + kW * (w * s).sum())
    return np.array(x[1:])
def smallest_N(err, target, hi):
    lo = 0
    while err(hi) > target: lo, hi = hi, hi * 2
    while hi - lo > max(1, hi // 5000):
        m = (lo + hi) // 2
        if err(m) > target: lo = m
        else: hi = m
    return hi
def C_ideal(arg):
    K, de, M = arg; rng = rng_for(7, K, int(de * 1e4)); p1, p2 = pair(K, de); h1, h2 = imp(p1), imp(p2); D = h1 - h2; Z = rng.normal(size=(2, M, 30)); P0 = 4 * (norm.ppf(.75) * sg) ** 2 / (D @ D)
    def err(N):
        m1, m2 = h1 + sg / np.sqrt(N) * Z[0], h2 + sg / np.sqrt(N) * Z[1]; mid = (h1 + h2) / 2; return max(np.mean((m1 - mid) @ D <= 0), np.mean((m2 - mid) @ D > 0))
    o = dict(K=K, d_eta=de, budget=[float(a_ + kW * (p[1] / (1 - p[0])).sum()) for p in (p1, p2)], gap_norm=float(np.sqrt(D @ D)), N_quarter_formula=float(P0), N_5pct_formula=float(P0 * (norm.ppf(.95) / norm.ppf(.75)) ** 2))
    o['N_quarter'] = int(smallest_N(err, .25, max(1, int(P0)))); o['N_5pct'] = int(smallest_N(err, .05, max(1, int(o['N_5pct_formula'])))); return o
def C_kink_first(K, M, rng):
    """first responses, unit pulse, rate W/u_K, per-unit or pooled billing. Weights do not depend on d_eta."""
    c, u = cK(K); th = 1 / u; (_, w1), (_, w2) = pair(K, .1); m1, m2 = [a_ + kW * pos(w - th).sum() for w in (w1, w2)]; g = abs(m1 - m2); mid = (m1 + m2) / 2; sgn = np.sign(m1 - m2)
    S = np.zeros((2, M)); errs = []; pooled = []; S2 = np.zeros((2, M))
    for N in range(1, 41):
        S += sg * rng.normal(size=S.shape); e = max(np.mean((m1 + S[0] / N - mid) * sgn <= 0), np.mean((m2 + S[1] / N - mid) * sgn > 0)); errs.append(float(e))
    p1 = p2 = a_ + kW * (1 - th)                # pooled: identical means, any test has error sum 1
    first = lambda t: next((i + 1 for i, e in enumerate(errs) if e <= t), None)
    return dict(K=K, c_K=c, u_K=u, gap=float(g), errors_by_N=errs[:12], N_quarter=first(.25), N_5pct=first(.05), paper_sufficient_quarter=8 * sg ** 2 * np.log(2) / g ** 2, paper_sufficient_5pct=8 * sg ** 2 * np.log(10) / g ** 2, pooled_mean_gap=float(p1 - p2), lower_bound_5pct=2 * sg ** 2 * np.log(5) / g ** 2)
def closed(rng, K, de, mode, th, M, tr):
    """M closed-loop 30-period records from a unit pulse with news noise in every period; returns per-record log-likelihood ratio (true minus other)."""
    P = pair(K, de); x = np.ones(M); s = [np.zeros((K, M)) for _ in P]; L = np.zeros(M); rw = [(p[0][:, None], p[1][:, None]) for p in P]
    def fl(q):
        if mode == 'none': return q.sum(0)
        if mode == 'gross': return (pos(q - th) - pos(-q - th)).sum(0)
        q = q.sum(0); return pos(q - th) - pos(-q - th)
    for _ in range(30):
        m = []
        for j in (0, 1): s[j] *= rw[j][0]; s[j] += x; m.append(kW * fl(rw[j][1] * s[j]))
        e = rng.normal(size=M); D = (m[tr] - m[1 - tr]) / sg; L += D * e + .5 * D * D; x = a_ * x + m[tr] + sg * e
    return L
def C_closed(arg):
    K, de, mode, th, N, reps, tr, block = arg; rng = rng_for(8, K, int(de * 1e4), {'none': 0, 'gross': 1, 'pooled': 2}[mode], tr, block); fr = (.5, .7, 1., 1.4); nb = np.array([max(1, int(round(N * q))) for q in fr]); out = []
    for _ in range(reps):
        S = 0.; prev = 0; row = []
        for n in nb:
            k = n - prev
            while k > 0: m = min(k, 20000); S += closed(rng, K, de, mode, th, m, tr).sum(); k -= m
            prev = n; row.append(S)
        out.append(row)
    return (K, de, mode, tr), nb.tolist(), out
def C_info(arg):
    K, de, mode, th, M = arg; rng = rng_for(9, K, int(de * 1e4), {'none': 0, 'gross': 1, 'pooled': 2}[mode]); L = [np.concatenate([closed(rng, K, de, mode, th, 20000, tr) for _ in range(M // 20000)]) for tr in (0, 1)]
    # LLR per record has mean J/2 and variance J (J = expected squared standardized mean gap); use the variance, which is far more precise
    J = float(np.mean([l.var() for l in L])); return (K, de, mode), dict(J=J, mean_twice=[float(2 * l.mean()) for l in L], N_quarter_info=4 * norm.ppf(.75) ** 2 / J, N_5pct_info=4 * norm.ppf(.95) ** 2 / J)

# ------------------------------------------------------------------ driver
def main():
    t0 = time.time(); out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json')
    if SMOKE: assert '--out' in sys.argv
    q = (lambda big, small: small) if SMOKE else (lambda big, small: big); res = {'smoke': SMOKE, 'seed': BASE, 'started_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}; tm = {}
    def lap(k): tm[k] = round(time.time() - t0, 1); print(k, tm[k], flush=True)
    with get_context('spawn').Pool(NW) as pool:
        ex = {}
        for d, r in pool.imap_unordered(A_exact, [(i, b, q(200, 10)) for i in range(6) for b in range(q(10, 1))]): ex.setdefault(d, Counter()).update(r)
        res['A_exact'] = {k: dict(v) for k, v in ex.items()}; lap('A_exact')
        rows = [x for L in pool.map(A_bound, [(i, q(1500, 40), q(4000, 500)) for i in range(6)]) for x in L]; M = q(4000, 500); A = {}
        for b in (.25, .05, .01):
            c = np.array([x[3] for x in rows if x[0] == b]); o = {'populations': len(c), 'coverage_mean': c.mean(), 'coverage_min': c.min(), 'required': 1 - b, 'below_required': int((c < 1 - b).sum())}
            for s in (.1, 1., 10.): o[f'coverage_mean_noise{s}'] = float(np.mean([x[3] for x in rows if x[0] == b and x[1] == s]))
            for fr in (.1, .25, .5, 1.):
                v = np.array([x[4][fr] for x in rows if x[0] == b and x[4]]); o[f'rounding_success_at_{fr}_of_stated_n0'] = [float(v.mean()), float(v.min())]
            A[str(b)] = {k: (float(v) if isinstance(v, np.floating) else v) for k, v in o.items()}
        res['A_bound'] = A; res['A_tape'] = A_tape(rng_for(10), q(200, 5), q(300, 50)); res['A_rule'] = A_rule(rng_for(11), q(2000, 50)); lap('A_bound')
        P = q(2000, 60)
        T = [('baseline', dict(sigma=s), P) for s in (.3, 1., 3.)] + [('grid', dict(delta=d), P) for d in (.05, .1, .2, .3, .5, 1., 2.)]
        T += [('shade', dict(mode='proportional', phi=p, s=s), P) for s in (.1, .3) for p in (.1, .25, .5, 1.)] + [('shade', dict(mode='only_when_taxed', phi=p, s=s), P) for s in (.1, .3) for p in (.1, .25, .5, 1.)] + [('shade', dict(mode='own_impact', phi=p, s=.25), P) for p in (.1, .25, .5, 1.)]
        T += [('curvature', dict(mode='hetero', v=v), P) for v in (.05, .1, .2, .4)] + [('curvature', dict(mode='common_unknown', v=v), P) for v in (.8, .9, 1.1, 1.25)]
        T += [('drift', dict(mode=m, v=v), P) for m in ('common', 'independent') for v in (.05, .1, .2, .4)] + [('netted', dict(m=m), P) for m in (2, 3, 5)]
        res['B_analytic'] = pool.map(B_task, T, chunksize=1); lap('B_analytic')
        RH = [10 ** (k / 2) for k in range(6, q(13, 9))]; h = {}
        for df, o in pool.imap_unordered(B_heavy, [(df, b, q(20, 4), RH) for df in (0, 5, 3) for b in range(10)]): h.setdefault(df, []).append(o)
        res['B_heavy'] = {str(df or 'normal'): [dict(R=int(R), **pack([o[i] for o in L])) for i, R in enumerate(RH)] for df, L in h.items()}
        for k, v in res['B_heavy'].items(): res['B_heavy'][k] = dict(by_R=v, R90_count=R90(v, 'count'), R90_size01=R90(v, 'size01'), R90_size025=R90(v, 'size025'))
        res['B_heavy_bound'] = B_heavy_bound(rng_for(12), q(400000, 4000)); lap('B_heavy')
        RM = [10 ** (k / 2) for k in range(6, q(12, 9))]; mild = dict(phi=.1, s=.1, cv=.05, df=5, v=.05); strong = dict(phi=.25, s=.3, cv=.1, df=5, v=.1, delta=.3)
        runs = [('full_reset', 0, {}), *[(f'price_reset_every_{G}', G, {}) for G in (2, 5, 10, 20)], ('mild_all', 10, mild), ('strong_all', 5, strong), ('mild_all_netted_pairs', 10, dict(mild, firm=2)), ('strong_all_netted_pairs', 5, dict(strong, firm=2))]
        h, ratio = {}, {}
        for lb, o, m in pool.imap_unordered(B_market, [(lb, G, op, b, q(20, 3), RM) for lb, G, op in runs[::-1] for b in range(10)]): h.setdefault(lb, []).append(o); ratio.setdefault(lb, []).append(m)
        res['B_market'] = {}
        for lb, G, op in runs:
            r = {tr: [dict(R=int(R), **pack([o[i][tr] for o in h[lb]])) for i, R in enumerate(RM)] for tr in ('at_test', 'at_rest', 'net_at_test')}
            res['B_market'][lb] = dict(G=G, opt=op, flow_at_test_over_rest=float(np.mean(ratio[lb])), **{tr: dict(by_R=v, R90_count=R90(v, 'count'), R90_size01=R90(v, 'size01'), R90_size025=R90(v, 'size025')) for tr, v in r.items()})
        lap('B_market')
        L = pool.map(B_passive, [(b, q(10, 2), q(8000, 600)) for b in range(10)]); res['B_passive'] = dict(periods_per_population=L[0][1], noise_over_mean_size_scale=float(np.mean([x[2] for x in L])), **{k: dict(share_kept=float(np.mean([x[0][k]['keep'] for x in L])), **{v: pack([x[0][k][v] for x in L]) for v in ('noisy', 'no_news_noise')}) for k in L[0][0]}); lap('B_passive')
        # C
        res['C_ideal'] = pool.map(C_ideal, [(2, d, q(100000, 4000)) for d in (.3, .2, .1, .05, .025, .0125)] + [(3, d, q(100000, 4000)) for d in (.3, .2, .1, .05)], chunksize=1)
        for K in (2, 3):
            v = [(np.log(o['d_eta']), np.log(o['N_quarter'])) for o in res['C_ideal'] if o['K'] == K and o['d_eta'] <= .1]; res[f'C_slope_K{K}'] = float(np.polyfit(*zip(*v), 1)[0])
        res['C_kink_first'] = [C_kink_first(K, q(400000, 4000), rng_for(13, K)) for K in (2, 3, 4)]; lap('C_ideal')
        S = [(2, d) for d in (.3, .2, .1, .05)] + [(3, .3)]; thK = {K: 1 / cK(K)[1] for K in (2, 3)}
        info = dict(pool.map(C_info, [(K, d, m, thK[K], q(400000, 20000)) for K, d in S for m in ('none', 'gross', 'pooled')], chunksize=1)); tasks = []
        for (K, d, m), o in info.items():
            N = o['N_quarter_info']; big = N > 5e4
            if N * (300 if big else 2000) > q(2e8, 2e5) or m == 'pooled' and N > 2e4: o['direct'] = 'not run (information-based only)'; continue
            for tr in (0, 1):
                for b in range(10): tasks.append((K, d, m, thK[K], max(N, 1), 30 if big else 400, tr, b))
        E = {}
        for k, nb, o in pool.imap_unordered(C_closed, sorted(tasks, key=lambda t: -t[4] * t[5]), chunksize=1): E.setdefault(k[:3], {'N': nb, 0: [], 1: []})[k[3]] += o
        for k, e in E.items():
            er = [np.mean(np.array(e[t]) <= 0, 0) for t in (0, 1)]; n = np.sqrt(np.array(e['N'], float)); z = norm.isf(np.clip(np.array(er), 1e-4, .9999)); b = (z * n).sum() / (2 * (n * n).sum())
            info[k].update(direct=dict(N=e['N'], err_M1=er[0].tolist(), err_M2=er[1].tolist(), reps=len(e[0])), N_quarter_direct=float((norm.ppf(.75) / b) ** 2))
        res['C_closed'] = [dict(K=k[0], d_eta=k[1], mode=k[2], theta=thK[k[0]], **v) for k, v in info.items()]; lap('C_closed')
    res['timing'] = tm; res['runtime_s'] = time.time() - t0
    json.dump(res, open(out, 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
if __name__ == '__main__': main()
