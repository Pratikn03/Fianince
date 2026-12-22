"""Every nonlinear Bayesian Kyle-Nash value of tab:kyle_partial_dormancy, tab:kyle_perturbation_verify and
thm:kyle_nash_endogenous_ii(B),(D); plus the closed-form / linear cells of the same table."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kyle_solver import *
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.stats import norm
OUT = {}
def rec(o): return dict(residual=o.res, Epp=o.Epp, Epp_stein=o.Eup, lamOLS=o.lamOLS, R2_bayes=o.R2, R2_linear=o.R2lin,
    E_abs_x=o.Eabsx, E_x=o.Ex, profit=o.profit, pbar0=o.pbar0, a=o.a, pprime0=o.pprime0, min_dx=float(np.diff(o.q).min()/o.N) if hasattr(o, 'q') else None)
# --- table values, with a refinement check (finer nodes, finer y grid, vmax 10) ---
OUT['two'] = {}; OUT['buy'] = {}; conv = 0
def far(a, b): return max(abs(a[k]-b[k]) for k in ('Epp', 'lamOLS', 'R2_bayes', 'E_abs_x', 'E_x', 'profit', 'pbar0', 'pprime0'))
for N in (1, 2, 3):
    for z in (.25, .5, 1.):
        a, b = rec(solve_two(N, z)), rec(solve_two(N, z, vmax=9.0, h=.03, width=.3, m=14))
        a['refinement_change'] = far(a, b); OUT['two'][f'{N},{z}'] = a
        o = solve_two(N, z)            # slope condition along the path: (N-1) x'(v) pbar'_N(Q)
        b0, b1, b2 = o.pbar(o.q); xp = 1/(N*(b1*(1+1/N)+o.q/N*b2))
        a['max_slope_(N-1)x_pbarprime'] = float(((N-1)*xp*b1).max()); a['same_for_v_up_to_6'] = float(((N-1)*xp*b1)[o.s+z <= 6].max())
        a['max_slope_full'] = float(((N-1)*xp*(b1+o.q/N*b2)).max())
        a['min_SOC'] = float((2*b1+o.q/N*b2).min())
for N, z in ((1, .1), (1, .25), (1, .5), (2, .25)):
    a, b = rec(solve_buyonly(N, z)), rec(solve_buyonly(N, z, vmax=9.0, h=.03, width=.3, m=14))
    a['refinement_change'] = far(a, b); OUT['buy'][f'{N},{z}'] = a
# --- independent check: adaptive quadrature of Bayes' rule and of the FOC on the interpolated strategy ---
def indep(N, z, vs, buy=False):
    from scipy.interpolate import BarycentricInterpolator as BI
    o = solve_buyonly(N, z, width=.5) if buy else solve_two(N, z)
    lo, hi = (o.a, o.a+z) if buy else (-z, z)
    segs = []
    for side in (o.v < lo, o.v > hi):
        v, q = o.v[side], o.Q[side]
        segs += [(v[i], v[i+11], BI(v[i:i+12], q[i:i+12])) for i in range(0, len(v), 12)]
    nneg = int((o.v < lo).sum())//12
    ends = np.array([s[0] for s in segs[1:]])
    def Q(v):
        if lo <= v <= hi: return 0.
        j = int(np.searchsorted(ends, v, side='right'))
        j = min(j, nneg-1) if v < lo else max(j, nneg)      # stay on the correct side of the band
        return float(segs[j][2](v))
    br = [-8] + sorted([lo, hi]) + [8]
    t, w = np.polynomial.legendre.leggauss(30); V, W = [], []
    for a, b in zip(br[:-1], br[1:]):
        e = np.linspace(a, b, 26)
        for i in range(25): V.append((e[i]+e[i+1])/2+(e[i+1]-e[i])/2*t); W.append((e[i+1]-e[i])/2*w)
    V, W = np.concatenate(V), np.concatenate(W)*phi(np.concatenate(V)); QV = np.array([Q(v) for v in V])
    def p(y): k = W*phi(y-QV); return (V@k)/k.sum()
    out = []
    for v in vs:
        X = Q(v); b0 = quad(lambda u: p(X+u)*phi(u), -8, 8, epsabs=1e-11, limit=300)[0]; b1 = quad(lambda u: u*p(X+u)*phi(u), -8, 8, epsabs=1e-11, limit=300)[0]
        fee = (z if v > hi else 0.) if buy else z*np.sign(v)
        out.append(v-b0-X/N*b1-fee)
    if buy: out.append(quad(lambda u: p(u)*phi(u), -8, 8, epsabs=1e-11, limit=300)[0]-o.a)
    return float(np.max(np.abs(out)))
OUT['independent_FOC_residual'] = {'two N=1 z=.25': indep(1, .25, (.3, 1.1, 2.7)), 'two N=3 z=.5': indep(3, .5, (.7, 1.9, 3.1)),
    'buy N=1 z=.25': indep(1, .25, (-1.3, .05, .6, 2.2), True), 'buy N=1 z=.5': indep(1, .5, (-1.3, .1, .9, 2.2), True)}
# --- perturbation table ---
pt = {}
for N in (1, 2, 3, 4, 5):
    l0 = np.sqrt(N)/(N+1); D = {z: (solve_two(N, z), z) for z in (.005, .01)}
    g = {z: (o.Epp-l0)/z for z, (o, _) in D.items()}; gl = {z: (o.lamOLS-l0)/z for z, (o, _) in D.items()}
    if N < 4:          # refinement check of the difference quotient itself
        r1 = solve_two(N, .005, vmax=9.0, h=.03, width=.3, m=14).Epp; OUT.setdefault('Epp_refinement_z0.005', {})[N] = r1-D[.005][0].Epp
    pt[f'two {N}'] = dict(D010=g[.01], D005=g[.005], richardson=2*g[.005]-g[.01], richardson_OLS=2*gl[.005]-gl[.01], res=max(o.res for o, _ in D.values()))
for N in (1, 2, 3):
    D = {z: solve_buyonly(N, z) for z in (.01, .02)}; g = {z: o.pbar0/z for z, o in D.items()}
    e = {z: o.Ex/z for z, o in D.items()}
    pt[f'buy {N}'] = dict(D010=g[.01], D020=g[.02], richardson=2*g[.01]-g[.02], Ex_D010=e[.01], res=max(o.res for o in D.values()))
OUT['perturbation'] = pt
# --- linear and firm-netted cells ---
lin = {}
for z in (.25, .5, 1.):
    A = 2*norm.sf(z); B = 2*((1+z*z)*norm.sf(z)-z*norm.pdf(z)); H = 2*A-B; lam = .5*np.sqrt(H)
    d = dict(kink=[lam, 1-A, A/2, 2*(norm.pdf(z)-z*norm.sf(z))/(2*lam), B/(2*np.sqrt(H))])
    c = z; l = brentq(lambda l: l*(1+(2*l+c)**2)-(2*l+c), 1e-6, 2, xtol=1e-14); be = 1/(2*l+c)
    d['smooth'] = [l, 0., be**2/(1+be**2), be*np.sqrt(2/np.pi), be-l*be**2-c/2*be**2]
    # netted: 2 lam x + z(2 Phi(x)-1) = v
    v, w = panels(0, 9, .5, 12); w = 2*w*norm.pdf(v)      # half line, doubled: |x| has a kink at 0
    def strat(l):
        x = v/(2*l+z*.8)
        for _ in range(60): x = x-(2*l*x+z*(2*norm.cdf(x)-1)-v)/(2*l+2*z*norm.pdf(x))
        return x
    f = lambda l: (lambda x: l-(w@(v*x))/(w@(x*x)+1))(strat(l)); l = brentq(f, .1, .6, xtol=1e-13); x = strat(l)
    gross = w@(x*(v-l*x)); fold = lambda x: x*(2*norm.cdf(x)-1)+2*norm.pdf(x)
    cxv = w@(v*x); d['netted'] = [l, 0., cxv**2/(w@(x*x)+1), w@np.abs(x), gross-z*(w@fold(x)), gross-z*(w@fold(x)-2*norm.pdf(0)), gross]
    lin[z] = [d, 'netted columns: lambda, dorm, R2, E|x|, profit net of whole fee, net of incremental fee, before fee'][0]
OUT['linear'] = lin
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out_kyle_tables.json'), 'w'), indent=1, default=float)
print(json.dumps(OUT, indent=1, default=float))
