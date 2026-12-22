"""Nonlinear Bayesian Kyle-Nash solver, sigma_v = sigma_u = 1 (thm:kyle_nash_endogenous_ii(B),(D)).

Unknown: aggregate order Q(v) = N x(v) at Gauss-Legendre nodes. Pricing p(y) = E[v | Q(v)+u = y] is
computed exactly (up to quadrature) on a uniform y grid; pbar(X) = int p(y) phi(y-X) dy by the
trapezoid rule. First-order condition at each node:
    v - pbar(Q) - (Q/N) pbar'(Q) - fee = 0.
Two-sided fee z|x|: Q = 0 on |v| <= z, odd. Buy-only fee z x_+: Q < 0 below a, 0 on [a, a+z],
Q > 0 above, with the free boundary a = pbar(0) solved jointly. Newton with the analytic Jacobian.
The prior is truncated at |v| <= vmax (default 8, the value the paper states).
"""
import numpy as np
SQ = np.sqrt(2*np.pi)
phi = lambda x: np.exp(-0.5*x*x)/SQ

def panels(a, b, width, m):
    """Composite Gauss-Legendre rule on [a, b]."""
    k = max(1, int(np.ceil((b-a)/width))); e = np.linspace(a, b, k+1)
    t, w = np.polynomial.legendre.leggauss(m)
    x = np.concatenate([(e[i]+e[i+1])/2 + (e[i+1]-e[i])/2*t for i in range(k)])
    return x, np.concatenate([(e[i+1]-e[i])/2*w for i in range(k)])

def ygrid(Qmax, h): 
    M = int(np.ceil((Qmax+9.5)/h)); return np.arange(-M, M+1)*h

def posterior(y, v, w, Q):
    """p(y), log normalizer, and the posterior weights matrix (y by v)."""
    E = np.log(w)[None, :] - 0.5*v[None, :]**2 - 0.5*(y[:, None]-Q[None, :])**2
    m = E.max(1, keepdims=True); W = np.exp(E-m); B = W.sum(1)
    P = W/B[:, None]
    return P@v, P, np.exp(m[:, 0])*B/SQ**2      # last item: density of y (trunc. prior not renormalized)

def smooth(X, y, p, h):
    K = phi(y[None, :]-X[:, None])*h; D = y[None, :]-X[:, None]
    return K@p, (K*D)@p, (K*(D*D-1))@p, K, D

class Sol: pass

def _finish(v, w, Q, N, z, h, onesided, res, a):
    s = Sol(); s.N, s.z, s.res, s.a = N, z, res, a
    y = ygrid(np.abs(Q).max(), h); p, P, f = posterior(y, v, w, Q)
    s.v, s.w, s.Q, s.y, s.p, s.h = v, w, Q, y, p, h
    mass = (w*phi(v)).sum(); W = w*phi(v)/mass; f = f/mass; s.W = W
    EQ = P@Q; pp = P@(v*Q) - p*EQ                 # p'(y) = Cov(v, Q | y)
    x = Q/N
    s.Epp = float((pp*f).sum()*h); s.Eup = float((W*smooth(Q, y, p, h)[1]).sum())
    my = (W*Q).sum(); mv = (W*v).sum(); vy = (W*Q*Q).sum()-my**2+1
    s.lamOLS = float(((W*v*Q).sum()-mv*my)/vy)
    s.Ep2 = float((p*p*f).sum()*h); s.R2 = s.Ep2 - mv**2
    s.R2lin = float(((W*v*Q).sum()-mv*my)**2/vy)
    s.Eabsx, s.Ex = float((W*np.abs(x)).sum()), float((W*x).sum())
    fee = z*np.maximum(x, 0) if onesided else z*np.abs(x)
    s.profit = float((W*(x*(v-smooth(Q, y, p, h)[0])-fee)).sum())
    b0 = smooth(np.array([0.]), y, p, h); s.pbar0, s.pbarp0 = float(b0[0][0]), float(b0[1][0])
    i0 = len(y)//2; s.pprime0 = float(pp[i0])
    s.pbar = lambda X: smooth(np.atleast_1d(np.asarray(X, float)), y, p, h)[:3]
    return s

def _foc_jac(v, w, Q, N, fee, h):
    y = ygrid(np.abs(Q).max(), h); p, P, _ = posterior(y, v, w, Q)
    b0, b1, b2, K, D = smooth(Q, y, p, h)
    F = v - b0 - Q/N*b1 - fee
    dp = P*(v[None, :]-p[:, None])*(y[:, None]-Q[None, :])       # dp(y)/dQ_j
    J = -(K + (Q/N)[:, None]*K*D)@dp
    J[np.diag_indices(len(Q))] -= b1*(1+1/N) + Q/N*b2
    return F, J

def solve_two(N, z, vmax=8.0, h=0.05, width=0.5, m=12, Q0=None, tol=1e-13, itmax=60, smax=None):
    """Two-sided kink. Returns Sol; res is the sup-norm FOC residual at the nodes."""
    S = vmax-z if smax is None else smax
    s, ws = panels(0, S, width, m); n = len(s)
    if z > 0: vi, wi = panels(-z, z, width, m)
    else: vi, wi = np.zeros(0), np.zeros(0)
    vp = z+s; v = np.concatenate([-vp[::-1], vi, vp]); w = np.concatenate([ws[::-1], wi, ws])
    ni = len(vi); q = s/np.sqrt(N) *N/np.sqrt(N) if Q0 is None else np.array(Q0(s), float)
    full = lambda q: np.concatenate([-q[::-1], np.zeros(ni), q])
    fee = np.concatenate([-z*np.ones(n), np.zeros(ni), z*np.ones(n)])
    ip, im = np.arange(n+ni, 2*n+ni), np.arange(n)[::-1]
    best = np.inf
    for it in range(itmax):
        F, J = _foc_jac(v, w, full(q), N, fee, h)
        r = np.abs(F[ip]).max()
        if r < best: best, qb = r, q.copy()
        if r < tol or (it > 8 and best < 1e-11 and r >= best): break
        dq = -np.linalg.solve(J[np.ix_(ip, ip)]-J[np.ix_(ip, im)], F[ip])
        t = min(1.0, 0.5/np.abs(dq).max()) if np.abs(dq).max() > 0.5 else 1.0
        q = q + t*dq
    o = _finish(v, w, full(qb), N, z, h, False, best, z); o.s, o.q, o.it = s, qb, it
    o.dormant = float((o.W[np.abs(v) <= z]).sum()) if z > 0 else 0.0
    return o

def solve_buyonly(N, z, vmax=8.0, h=0.05, width=0.5, m=12, tol=1e-13, itmax=60):
    """Buy-only fee; unknowns are the nodes and a = pbar(0)."""
    t, _ = np.polynomial.legendre.leggauss(m)
    k = int(np.ceil(vmax/width)); u, wu = panels(0, 1, 1.0/k, m); n = len(u)
    vi0, wi0 = panels(0, 1, 1.0, m)
    def build(a):
        L, R = vmax+a, vmax-a-z
        return (np.concatenate([a-L*u[::-1], a+z*vi0, a+z+R*u]),
                np.concatenate([L*wu[::-1], z*wi0, R*wu]))
    a = N*z/2; v, w = build(a)
    il, ir = np.arange(n), np.arange(n+m, 2*n+m); act = np.concatenate([il, ir])
    x0 = lambda v, a: np.where(v < a, v-a, np.maximum(v-a-z, 0))*np.sqrt(N)
    Q = x0(v, a); fee = np.concatenate([np.zeros(n+m), z*np.ones(n)])
    def resid(Q, a, jac=False):
        v, w = build(a); F, J = _foc_jac(v, w, Q, N, fee, h)
        y = ygrid(np.abs(Q).max(), h); p, P, _ = posterior(y, v, w, Q)
        K0 = phi(y)*h; G = K0@p - a
        R = np.append(F[act], G)
        if not jac: return R
        dp = P*(v[None, :]-p[:, None])*(y[:, None]-Q[None, :])
        JJ = np.zeros((2*n+1, 2*n+1)); JJ[:-1, :-1] = J[np.ix_(act, act)]; JJ[-1, :-1] = (K0@dp)[act]
        e = 1e-5; JJ[:, -1] = (resid(Q, a+e)-resid(Q, a-e))/(2*e)
        return R, JJ
    best = np.inf
    for it in range(itmax):
        R, J = resid(Q, a, True); r = np.abs(R).max()
        if r < best: best, Qb, ab = r, Q.copy(), a
        if r < tol or (it > 8 and best < 1e-11 and r >= best): break
        d = -np.linalg.solve(J, R); st = min(1.0, 0.5/np.abs(d).max()) if np.abs(d).max() > .5 else 1.0
        Q = Q.copy(); Q[act] += st*d[:-1]; a += st*d[-1]
    v, w = build(ab)
    return _finish(v, w, Qb, N, z, h, True, best, ab)
