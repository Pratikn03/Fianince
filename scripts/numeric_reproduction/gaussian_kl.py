"""Open-loop Gaussian KL checks: pooled-kink ratios (Supp. l.3984), minimax sandwich (l.3284),
marginal KL bound (l.3329), E[Z S(Z)] identity (l.3984), rational t_6 / MA(1) witness (l.3359)."""
import json, os, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.integrate import quad
from scipy.stats import norm
OUT = {}
ph, sf = norm.pdf, norm.sf
S = lambda x, t: np.sign(x)*np.maximum(np.abs(x)-t, 0)

def second_moment(theta, s1, s2, dq):
    """E[(S(Q1)-S(Q2))^2], Q2 = Q1 - D, SD(Q1)=s1, SD(Q2)=s2, SD(D)=dq: 2-D quadrature,
    inner integral over Q1 split at the kinks of the integrand."""
    rho = (s1**2 + dq**2 - s2**2)/(2*s1*dq); m = rho*s1/dq; sd = s1*np.sqrt(1-rho**2)
    t, w = np.polynomial.legendre.leggauss(40)
    def inner(d):                       # Q1 | D=d ~ N(m d, sd^2)
        mu = m*d
        brk = sorted({mu-9*sd, mu+9*sd, *[b for b in (theta, -theta, theta+d, -theta+d) if abs(b-mu) < 9*sd]})
        tot = 0.0
        for a, b in zip(brk[:-1], brk[1:]):
            k = max(1, int(np.ceil((b-a)/(1.0*sd)))); e = np.linspace(a, b, k+1)
            for i in range(k):
                x = (e[i]+e[i+1])/2 + (e[i+1]-e[i])/2*t
                tot += (e[i+1]-e[i])/2*np.sum(w*(S(x, theta)-S(x-d, theta))**2*ph((x-mu)/sd)/sd)
        return tot
    f = lambda u: inner(dq*u)*ph(u)
    return quad(f, -9, 0, epsabs=0, epsrel=1e-9, limit=200)[0] + quad(f, 0, 9, epsabs=0, epsrel=1e-9, limit=200)[0], rho

# (1) sandwich: sigma_1 = sigma_2 = 1, delta_Q = 0.01
sand = {}
for z in (0.5, 1., 2., 3., 4., 5.):
    m2, rho = second_moment(z, 1., 1., .01); I = m2/1e-4
    lead = 2*sf(z) + 2*rho**2*z*ph(z); mills = 2*z/(z*z+1)*ph(z); rem = 4/(np.pi*np.sqrt(1-rho**2))*.01
    sand[z] = dict(I=I, ratio=I/(2*sf(z)), I_over_MillsLB=I/mills, lnI=np.log(I)/(-z*z/2),
                   lnUB_theorem=np.log(lead+rem)/(-z*z/2), lnUB_leading_term=np.log(lead)/(-z*z/2),
                   lnUB_CauchySchwarz_main=np.log(np.sqrt(3*min(1, 4*sf(z))))/(-z*z/2), lnUB_full_exponent_thm=np.log(2*min(1, 4*np.exp(-z*z/2))*(1+np.log(2/min(1, 4*np.exp(-z*z/2)))))/(-z*z/2))
rng = np.random.default_rng(0); n = 10**6
rho = .005; d = .01*rng.standard_normal(n); q1 = rho*d/.01 + np.sqrt(1-rho**2)*rng.standard_normal(n)
for z in sand:
    y = (S(q1, z)-S(q1-d, z))**2/1e-4
    sand[z]['MC_ratio'] = y.mean()/(2*sf(z)); sand[z]['MC_ratio_se'] = y.std()/np.sqrt(n)/(2*sf(z))
OUT['sandwich'] = sand

# (2) pooled-kink ratio d_pool(theta)/d(0) at delta/sigma_q = 0.02
OUT['pool'] = {}
for z in (1., 2.):
    v, _ = second_moment(z, 1., 1., .02); r = v/4e-4
    # independent-increment reading: Q2 = Q1 + independent D, so sigma_max = SD(Q2)
    s2 = np.sqrt(1+4e-4); v2, _ = second_moment(z*s2, 1., s2, .02)
    OUT['pool'][z] = dict(ratio_equal_sd=r, ratio_independent_D=v2/4e-4, two_sf=2*sf(z), inv=1/r)
# Monte Carlo error of such a ratio for the usual sample sizes (sample size is not stated in the paper)
    OUT['pool'][z]['MC_se_at_1e5'] = float(np.sqrt(3*r - r*r)/np.sqrt(1e5))

# (3) E[Z S_theta(Z)] = 2 s^2 sf(theta/s)
OUT['stein'] = {str((s, t)): [2*quad(lambda x: x*(x-t)*ph(x/s)/s, t, t+12*s)[0], 2*s*s*sf(t/s)] for s, t in ((1, .5), (1, 2), (2, 1))}

# (4) marginal KL and Donsker-Varadhan bound
def m2f(t, s): z = t/s; return 2*s*s*((1+z*z)*sf(z)-z*ph(z))
def dens(y, t, s, k):   # Y = k S_t(Q) + N(0,1), sigma=1, closed form
    v = 1+k*k*s*s; sd = np.sqrt(v); c = k*s/sd
    def side(y):        # int_{q>t} phi(q/s)/s phi(y-k(q-t)) dq
        a = y + k*t
        return ph(a/sd)/sd*sf(((t - k*s*s*a/v))/(s/sd))
    return ph(y)*(1-2*sf(t/s)) + side(y) + side(-y)
def logratio(y, t, s1, s2, k): 
    a, b = dens(y, t, s1, k), dens(y, t, s2, k); return a, np.log1p((a-b)/b)
def KL(t, s1, s2, k):   # int p1 log(p1/p2) - p1 + p2, cancellation-free integrand
    def f(y):
        a, b = dens(y, t, s1, k), dens(y, t, s2, k); r = (a-b)/b
        g = (1+r)*np.log1p(r)-r if abs(r) > 1e-3 else r*r/2 - r**3/6 + r**4/12
        return b*g
    return 2*sum(quad(f, a, b, epsabs=0, epsrel=1e-10, limit=200)[0] for a, b in ((0, 1), (1, 3), (3, 6), (6, 12)))
def DV(t, s1, s2, k):
    dv = k*k*(m2f(t, s1)-m2f(t, s2)); crit = 1/(2*(1+k*k*s2*s2))
    lam = np.linspace(1e-6, 1-1e-6, 200001)*crit; d = 1-2*lam; gm = lam*k*k/d
    P = (1+2*k*k*m2f(t, s2))/d + 3*k**4*s2**4/(2*d*d*(1-2*gm*s2*s2)**2.5)
    B = np.where(dv <= 2*lam*P, dv*dv/(4*P), lam*dv-lam*lam*P); i = B.argmax()
    return B[i], lam[i], dv
import mpmath as mp
def KL_mp(t, s1, s2, k):
    mp.mp.dps = 40; t, s1, s2, k = map(mp.mpf, (t, s1, s2, str(k)))
    n = lambda x: mp.npdf(x); q = lambda x: mp.erfc(x/mp.sqrt(2))/2
    def de(y, s):
        v = 1+k*k*s*s; sd = mp.sqrt(v)
        sd_ = lambda y: n((y+k*t)/sd)/sd*q((t-k*s*s*(y+k*t)/v)*sd/s)
        return n(y)*(1-2*q(t/s)) + sd_(y) + sd_(-y)
    f = lambda y: de(y, s1)*mp.log(de(y, s1)/de(y, s2))
    return float(2*mp.quad(f, [0, 1, 2, 4, 7, 12]))
OUT['marginal'] = {}
for k in (.1, .5):
    for z1 in (.5, 1., 2., 3., 4.):
        t = 2*z1; K = KL_mp(t, 2., 1., k); L, lam, dv = DV(t, 2., 1., k)
        cond = k*k/2*quad(lambda x: (S(2*x, t)-S(x, t))**2*ph(x), 0, 12, points=[z1, 2*z1], epsabs=0, epsrel=1e-10, limit=200)[0]*2
        ind = k*k/2*(m2f(t, 2.)+m2f(t, 1.))
        OUT['marginal'][f'k={k},z1={z1}'] = dict(KL=K, KL_double=KL(t, 2., 1., k), LB=L, LB_over_KL=L/K, lam0=lam, dv2_over_4=dv*dv/4,
              dv2_over_KL=dv*dv/4/K, dv2_over_LB=dv*dv/4/L, cond_synchronous=cond, cond_independent=ind)

# (5) rational witness
nu = 6; g0 = Fr(1)+(1+Fr(1, 4))*Fr(1, 4); g1 = -Fr(1, 2)*Fr(1, 4)
OUT['witness'] = dict(var=str(Fr(nu, nu-2)), M4=str(Fr(3*nu**2, (nu-2)*(nu-4))), tail=str(Fr(27, 2)/10**4), g0=str(g0), g1=str(g1),
                      sF=str(g0+(1+Fr(1, 4))/Fr(1, 2)*g1), det=str(g0**2-g1**2))
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out_gaussian_kl.json'), 'w'), indent=1, default=float)
print(json.dumps(OUT, indent=1, default=float))
