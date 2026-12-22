"""Linearized Kyle-Nash operator: norms, c_1(N), scaling roots, w_1 tail, X*pbar_1''(25).
Formulas: thm:exact_n_nonmono, lem:fredholm_invertibility, prop:raw_kink_banach_audit(iii),
prop:direct_l2_expansion(iii)(c), thm:n1_existence_and_energy(iv) of the Online Supplement."""
import json, os, sys
import numpy as np, mpmath as mp
mp.mp.dps = 160
OUT = {}

def d(n, N): return 1 + mp.mpf(n*n - N*N)/(N*(N+1))*(mp.mpf(N)/(N+1))**n
def b(n, N): return mp.mpf(n*(n-1)*(n-N))/(N*(N+1))*(mp.mpf(N)/(N+1))**n
def g(k): return (-1)**(k+1)/(mp.mpf(2)**k*mp.factorial(k)*(2*k+1))*mp.sqrt(2/mp.pi)

def coeffs(N, K=600):
    """c_{2k+1} by backward recurrence d_n c_n + b_{n+2} c_{n+2} = g_n."""
    c = [mp.mpf(0)]*(K+1); nxt = mp.mpf(0)
    for k in range(K, -1, -1):
        n = 2*k+1
        nxt = (g(k) - b(n+2, N)*nxt)/d(n, N); c[k] = nxt
    return c

def norms(N, n_max=400):
    n = np.arange(n_max, dtype=float); r = N/(N+1)
    L = np.diag((n*n-N*N)/(N*(N+1))*r**n)
    for j in range(2, n_max): L[j-2, j] = np.sqrt(j*(j-1.))*(j-N)/(N*(N+1))*r**j
    s = np.linalg.svd(np.eye(n_max)+L, compute_uv=False)
    odd = np.arange(1, n_max, 2)
    so = np.linalg.svd((np.eye(n_max)+L)[np.ix_(odd, odd)], compute_uv=False)
    return dict(inv_op=float(1/s[-1]), inv_op_odd_subspace=float(1/so[-1]), HS=float(np.linalg.norm(L)))

def w1(s, N, c):
    """w_1 = -L[h] = -sum c_n[(d_n-1)He_n + b_n He_{n-2}](s)."""
    s = mp.mpf(s); Hm, H = mp.mpf(1), s           # He_0, He_1
    tot = c[0]*(d(1, N)-1)*H; n = 1
    for k in range(1, len(c)):
        H2 = s*H - n*Hm; H3 = s*H2 - (n+1)*H      # He_{n+1}, He_{n+2}
        n += 2
        tot += c[k]*((d(n, N)-1)*H3 + b(n, N)*H)
        Hm, H = H2, H3
    return -tot

def Xpbar1pp(X, N, c):
    """pbar_1(X)=sum c_n (n-N)/(N+1) rho^{2n} He_n(X/sqrt N); return pbar_1'(X), X pbar_1''(X)."""
    s = mp.mpf(X)/mp.sqrt(N); r = mp.mpf(N)/(N+1)
    He = [mp.mpf(1), s]
    for n in range(1, 2*len(c)+1): He.append(s*He[-1]-n*He[-2])
    p1 = p2 = mp.mpf(0)
    for k, ck in enumerate(c):
        n = 2*k+1; a = ck*mp.mpf(n-N)/(N+1)*r**n
        p1 += a*n*He[n-1]
        if n > 1: p2 += a*n*(n-1)*He[n-2]
    return p1/mp.sqrt(N), mp.mpf(X)*p2/N

for N in range(1, 6):
    c = coeffs(N); lam0 = mp.sqrt(N)/(N+1)
    e = norms(N)
    e['c1'] = float(c[0]); e['slope'] = float(mp.sqrt(N)*(1-N)/(N+1)**2*c[0])
    # L2 norm of x_1 = h/sqrt(N)
    # ||sgn||^2 = sum g_n^2 n! = 1 converges slowly, so add only the fast difference c_n^2 - g_n^2
    e['x1_L2'] = float(mp.sqrt((1+sum((ck**2-g(k)**2)*mp.factorial(2*k+1) for k, ck in enumerate(c)))/N))
    if N <= 3:
        a, bb = Xpbar1pp(25, N, c); e['pbar1p_25'] = float(a); e['X_pbar1pp_25'] = float(bb)
        e['w1'] = {str(s): float(w1(s, N, c)) for s in (6, 9, 12, 15, 18, 20)}
        c2 = coeffs(N, 420); e['w1_20_fewer_terms'] = float(w1(20, N, c2))
    OUT['N=%d' % N] = e

def F(gm, N): return 1 - (N*N-gm**2)/(N*(N+1))*(mp.mpf(N+1)/N)**gm
for N, g0 in ((1, mp.mpc(-5.347, 7.248)), (2, mp.mpc(-9.077, 12.423))):
    mp.mp.dps = 30
    r = mp.findroot(lambda t: F(t, N), g0); OUT['gamma2_N%d' % N] = [float(r.real), float(r.imag)]
    # neighbouring roots of the left half plane, for context
    rs = set()
    for a0 in range(-13, 0, 3):
        for q in range(2, 20, 3):
            try: t = mp.findroot(lambda t: F(t, N), mp.mpc(a0, q), tol=1e-15, maxsteps=30)
            except Exception: continue
            if t.imag > 1e-6 and t.real < 0: rs.add((round(float(t.real), 4), round(float(t.imag), 4)))
    OUT['roots_N%d' % N] = sorted(rs, reverse=True)
for s in (12, 18, 20): 
    OUT['ratio_s%d' % s] = abs(OUT['N=1']['w1'][str(s)]+1)/s**5.347
mp.mp.dps = 160; c = coeffs(1, 400)
rat = {q/2: float(abs(w1(mp.mpf(q)/2, 1, c)+1)/(mp.mpf(q)/2)**5.347) for q in range(24, 61)}
OUT['ratio_grid_max_12_to_30'] = max(rat.values()); OUT['ratio_grid_min_12_to_30'] = min(rat.values())
json.dump(OUT, open(os.path.join(sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)), 'out_hermite_operator.json'), 'w'), indent=1)
print(json.dumps(OUT, indent=1))
