"""Numerical checks for EXTENSIONS.md (phases 7-9 extension questions A-F), 12 December 2026.

Post hoc and exploratory. No data file is read; every number comes from model formulas or
simulation with the fixed seed 20261212. The design below was written before the full run.
A check either confirms a printed identity/inequality, or reports a counterexample.

A. What the uniform cut needs to know (proposition "The uniform cut without the dealer primitives").
  A1 post-cut equilibrium budget from primitives (abar,A,sigma_F,sigma_xi,M) against the formula in
     (phi,theta,abar,varrho), varrho=sigma_F/sigma_e: random economies, K=1..4, principal root.
  A2 strict monotonicity in abar and in varrho on grids, and validity of the corner certificate.
     Also the two algebraic identities used in the proof, by finite differences.
  A3 |a-a'| <= (1+1/eps)^(2K) max_{j<=2K}|phi_j-phi'_j|: random pairs, spacing 1e-1..1e-3.
     K not bounded: linear program for sup|a-a'| at sup-norm tap distance delta on a 60-point grid.
  A4 a <= phi_0-phi_1^2/phi_2, random populations; size of the conservatism.
  A5 the paper's own examples (S-Table one-group economy; Gauss pair of sec:eqcut, principal root).
  A6 Monte Carlo: one passive record, K=2, a and kappa unknown, rates>=0.3: RMSE of the estimated
     post-cut budget (theta=.5) and of the weights as the spacing shrinks. 200 records per cell,
     T=20000, spacings .2,.1,.05,.025. Fit: a, M by least squares on the first five
     autoregressive coefficients (12-lag OLS), rates in [.3,.9]. All runs are kept.
B. Signed weights. B1: at most two distinct rates: random search for a stable economy that a cut
   destabilizes (claim: none exists). B2: the K=3 example, exact rational Schur test (Jury) and spectra.
   B3: smallest gross feedback found by a global optimizer for such an example (heuristic, not a bound).
C. Two-state regret: minimax regret of Gaussian tests against bc(1-TV)/(b+c); the paper's pair
   (a=.3,kappa=.5,W=.2,r_c=.5,Delta=.05, ceiling .375): feedback removed by the halt and by the cut.
D. Labels. D1: per-experiment divergence of the Gauss/Gauss-Radau pair when labels are wrong at random
   with known rate e (K=2,3), against max{(1-e)^2, Delta^(4K-2)}. D2: unknown rate e, K=2: order of the
   record difference along the curve of economies that share moments 0,1 of both reported flows.
   D3: error of inverting a known Q against 1/sigma_min.
E. Common against independent shocks: same price autocovariances, different variance after a halt;
   cross-class flow covariance.
F. Drift: static bound; memory drift; sliding window error against window length (simulation only).

Changes after the first complete run (first-run output is summarized in EXTENSIONS.md, "Run log"):
 1. A2: one of 3000 economies failed the corner check by 1.8e-11. There 1-D=2e-6, abar equals its maximum,
    and the computed maximum was 3e-16 below abar, which 1/(1-D) amplifies. The computed maximum is now
    at least abar, and values of the same formula are compared.
 2. A2b added: the first design gave mostly tiny feedback, so it said little about how conservative the
    certificate is. A2b draws the law directly with budgets up to .98.
 3. D2: the solver for the second economy left the admissible set (rates far outside [-1,1]) and its
    numbers were meaningless; replaced by a predictor-corrector along the curve. The base economy now has
    unequal weights: with equal weights only e and the rates move along the curve, not the weights.
 4. A6: the same records with a known are reported beside a unknown; nothing else changed.
"""
import json, sys, itertools
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
from scipy.optimize import brentq, linprog, least_squares, differential_evolution
from scipy.stats import norm
from scipy.signal import lfilter
SEED=20261212
out={"seed":SEED,"status":"post hoc, exploratory, no data read"}
rng=np.random.default_rng(SEED)
def fl(x): return [float(v) for v in np.atleast_1d(x)]

# ---------------------------------------------------------------- A
def kminus(D,ab,A,sF,sx):
    u=D-ab; return D*(u-np.sqrt(max(u*u-4*(A*sF*sx)**2,0)))/(2*A*sx**2)
def largest_root(f,lo,hi=1.0,n=4000):
    g=np.linspace(hi,lo,n); v=np.array([f(x) for x in g]); i=np.where(v<0)[0]
    return None if len(i)==0 else brentq(f,g[i[0]],g[i[0]-1],xtol=1e-15,rtol=1e-15)
def S_eq(D,ab,r,w): return 1-(1-ab/D)*np.sum(w/(1-r))/np.sum(w/(D-r))
def from_primitives(ab,A,sF,sx,r,w,th):
    lo=max(ab+2*A*sF*sx,r.max())*(1+1e-10)+1e-12
    F=lambda t:(lambda D:D-1+t*kminus(D,ab,A,sF,sx)*np.sum(w/(D-r)))
    D=largest_root(F(1.0),lo)
    if D is None: return None
    Dt=brentq(F(th),D,1,xtol=1e-15,rtol=1e-15)
    return D,Dt,S_eq(D,ab,r,w),S_eq(Dt,ab,r,w)
def ar_atoms(D,ab,A,sF,sx,r,w):
    """atoms c_i of the autoregressive measure at rates r_i, phi_0, innovation s.d."""
    ks=kminus(D,ab,A,sF,sx)/D; c=ks*w*(D-ab)/(D-r); return c,ab/D+c.sum(),ks*sx
def h_fun(y,m,rho):
    s=0. if np.isinf(rho) else 4*m*m*rho**2/(1+rho**2)**2
    v=m+y; return (m+np.sqrt(max(m*m-s,0)))/(v+np.sqrt(max(v*v-s,0))),s
def G_fun(y,ab,rho,c,r,aprime,phi0,th):
    """post-cut equation in (phi,abar,varrho); r>0, c=atoms; aprime=mass at zero"""
    m=1-phi0; D=m+ab; z=D+y; h,_=h_fun(y,m,rho)
    return y-(phi0-ab)+th*h/m*(aprime*D-ab+np.sum(c*z*(D-r)/(z-r)))
def from_law(ab,rho,c,r,aprime,th):
    phi0=aprime+c.sum(); m=1-phi0; b=phi0-ab; S=aprime+np.sum(c/(1-r))
    y=brentq(G_fun,0,b,args=(ab,rho,c,r,aprime,phi0,th),xtol=1e-16,rtol=1e-15)
    h,_=h_fun(y,m,rho)
    return 1-th*(1-S)*((m+y)*h/m)*b/(b-y),y
def rand_eq():
    while True:
        K=rng.integers(1,5); r=np.sort(rng.uniform(.03,.92,K)); ab=rng.uniform(0,.8)
        sF=rng.uniform(.3,2); sx=rng.uniform(.05,2); A=rng.uniform(.02,.98)*(1-ab)/(2*sF*sx)*rng.uniform(.05,1)
        w=rng.uniform(.05,1,K); w*=10**rng.uniform(-3,0)
        zero=rng.uniform()<.4
        if zero: r[0]=0.
        return ab,A,sF,sx,r,w
n=0; err=0; viol_ab=viol_rho=viol_corner=0; widths=[]; widths2=[]; idmax=0; condmin=9
while n<3000:
    ab,A,sF,sx,r,w=rand_eq(); th=rng.uniform(.05,.95)
    q=from_primitives(ab,A,sF,sx,r,w,th)
    if q is None: continue
    D,Dt,S,St=q; c,phi0,se=ar_atoms(D,ab,A,sF,sx,r,w); rho=sF/se
    pos=r>0; ap=ab/D+c[~pos].sum(); cp=c[pos]; rp=r[pos]
    if len(rp)==0 or rho<1.0005 or D-r.max()<1e-3: continue
    n+=1; St2,y=from_law(ab,rho,cp,rp,ap,th); err=max(err,abs(St2-St))
    m=1-phi0; abmax=max(ab,ap*m/(1-ap))
    g=np.linspace(ab,abmax,9) if abmax>ab+1e-9 else [ab]
    v=[from_law(x,rho,cp,rp,ap,th)[0] for x in g]
    if len(v)>1 and np.diff(v).min()<-1e-11: viol_ab+=1
    u=[from_law(ab,x,cp,rp,ap,th)[0] for x in (rho,1.3*rho,2*rho,8*rho,np.inf)]
    if np.diff(u).min()<-1e-11: viol_rho+=1
    corner=from_law(abmax,np.inf,cp,rp,ap,th)[0]
    if corner<St2-1e-11: viol_corner+=1
    widths.append(u[-1]-u[0]); widths2.append(corner-St)
    # identity b*G_a = y{1-Q+(b-y)R} and G_y=1-lambda(b-y)-Q by central differences
    if y>1e-3 and phi0-ab-y>1e-3 and ab>1e-3:
        e=1e-6; b=phi0-ab; z=D+y; h,s=h_fun(y,m,rho); qi=th*h*cp*rp/m; Q=np.sum(qi*(D-rp)/(z-rp)**2); R=np.sum(qi/(z-rp)**2)
        lam=1/np.sqrt((m+y)**2-s); a=(ab,rho,cp,rp,ap,phi0,th)
        Ga=(G_fun(y,ab+e,*a[1:])-G_fun(y,ab-e,*a[1:]))/(2*e); Gy=(G_fun(y+e,*a)-G_fun(y-e,*a))/(2*e)
        idmax=max(idmax,abs(b*Ga-y*(1-Q+(b-y)*R)),abs(Gy-(1-lam*(b-y)-Q))); condmin=min(condmin,Gy)
out["A1_A2"]=dict(economies=n,max_error_formula_vs_primitives=err,violations_monotone_abar=viol_ab,violations_monotone_varrho=viol_rho,
  violations_corner_certificate=viol_corner,excess_at_varrho_inf=dict(median=float(np.median(widths)),p95=float(np.quantile(widths,.95)),max=float(max(widths))),
  excess_at_corner=dict(median=float(np.median(widths2)),p95=float(np.quantile(widths2,.95)),max=float(max(widths2))),
  max_error_proof_identities_fd=float(idmax),min_slope_at_root=float(condmin))
print(out["A1_A2"],flush=True)

n=bad1=bad2=0; W=[]; W2=[]
while n<3000:
    K=rng.integers(1,5); r=rng.uniform(.05,.95,K); c=rng.uniform(0,1,K); ap=rng.uniform(0,.9); S=rng.uniform(ap,.98)
    c*=(S-ap)/np.sum(c/(1-r)); phi0=ap+c.sum(); abmax=ap*(1-phi0)/(1-ap); rho=rng.uniform(1.05,8); th=rng.uniform(.05,.95)
    ab=rng.uniform(0,1)*abmax; D=1+ab-phi0
    if D<=r.max()+.01: continue
    yy=np.linspace(0,phi0-ab,200)[1:]
    if min(G_fun(y,ab,rho,c,r,ap,phi0,1.) for y in yy)<=0: continue     # D must be the principal root
    n+=1; St=from_law(ab,rho,c,r,ap,th)[0]
    v=[from_law(x,rho,c,r,ap,th)[0] for x in np.linspace(ab,abmax,7)]; u=[from_law(ab,q,c,r,ap,th)[0] for q in (rho,2*rho,np.inf)]
    bad1+=np.diff(v).min()<-1e-10; bad2+=np.diff(u).min()<-1e-10
    W.append(u[-1]-St); W2.append(from_law(abmax,np.inf,c,r,ap,th)[0]-St)
qs=lambda z: dict(median=float(np.median(z)),p95=float(np.quantile(z,.95)),max=float(max(z)),min=float(min(z)))
out["A2b"]=dict(economies=n,violations_abar=int(bad1),violations_varrho=int(bad2),excess_at_varrho_inf=qs(W),excess_at_corner=qs(W2)); print(out["A2b"],flush=True)

viol=0; rat={}
for K in (1,2,3,4):
  for dn in (1e-1,1e-2,1e-3):
    best=0
    for t in range(4000):
        eps=rng.uniform(.1,.6); lo=eps; c0=rng.uniform(lo+dn,max(lo+dn,.9-dn)+1e-9)
        r1=c0+dn*rng.uniform(-1,1,K); r2=c0+dn*rng.uniform(-1,1,K); eps_=min(r1.min(),r2.min())
        w1=rng.uniform(0,1,K); 
        if t%2: w2=rng.uniform(0,1,K); a=rng.uniform(0,1,2)
        else:   # adversarial: choose weights2,a2 to match as many taps as possible by least squares
            a=np.array([.5,0.]); V=np.vander(r2,2*K+1,increasing=True).T; B=np.c_[np.eye(2*K+1)[:,0],V]
            t1=.5*np.eye(2*K+1)[:,0]+np.vander(r1,2*K+1,increasing=True).T@w1
            sol=np.linalg.lstsq(B,t1,rcond=None)[0]; a[1]=sol[0]; w2=sol[1:]
        d=(a[0]-a[1])*np.eye(2*K+1)[:,0]+np.vander(r1,2*K+1,increasing=True).T@w1-np.vander(r2,2*K+1,increasing=True).T@w2
        if abs(d).max()<1e-13: continue
        q=abs(a[0]-a[1])/(abs(d).max()*(1+1/eps_)**(2*K)); best=max(best,q); viol+=q>1+1e-6
    rat[f"K={K},spacing={dn}"]=float(best)
grid=np.linspace(.3,.7,60); lp={}
for delta in (1e-2,1e-3,1e-4,1e-5):
    # maximize a1-a0 s.t. nu=M1-M0 signed on grid, |nu|_1<=1, sup_{j<40}|taps|<=delta
    J=40; V=np.vander(grid,J,increasing=True).T; ng=len(grid)
    A=np.c_[np.eye(J)[:,0],V,-V]; cst=np.r_[-1,np.zeros(2*ng)]
    Aub=np.r_[A,-A,[np.r_[0,np.ones(2*ng)]]]; bub=np.r_[np.full(2*J,delta),1.]
    o=linprog(cst,A_ub=Aub/np.r_[np.full(2*J,delta),1.][:,None],b_ub=np.ones(2*J+1),bounds=[(None,None)]+[(0,None)]*(2*ng),method="highs")
    lp[str(delta)]=dict(sup_da=float(-o.fun),ratio=float(-o.fun/delta),status=o.message[:40])
out["A3"]=dict(violations=int(viol),largest_ratio_to_bound=rat,unbounded_K_lp=lp); print(out["A3"],flush=True)

viol=0; gap=[]
for t in range(20000):
    K=rng.integers(1,7); r=rng.uniform(0,.97,K); r[rng.uniform(size=K)<.15]=0; c=rng.uniform(0,1,K); a=rng.uniform(0,1)
    p0,p1,p2=a+c.sum(),(c*r).sum(),(c*r*r).sum(); ub=p0-(p1*p1/p2 if p2>0 else 0); viol+=ub<a-1e-12
    gap.append((ub-a)/(c.sum()))
cs={}
for dn in (.3,.2,.1,.05,.025):
    r=.6+dn*np.array([-1,1])/3**.5; c=np.array([.5,.5]); cs[str(dn)]=float(1-(c@r)**2/(c@r**2))
out["A4"]=dict(violations=int(viol),overstatement_share_of_feedback_weight_gauss_pair_at_0p6=cs,random_median=float(np.median(gap))); print(out["A4"],flush=True)

ex={}
def report(name,ab,A,sF,sx,r,w,th):
    D,Dt,S,St=from_primitives(ab,A,sF,sx,r,w,th); c,phi0,se=ar_atoms(D,ab,A,sF,sx,r,w); ap=ab/D
    f=lambda a,q: from_law(a,q,c,r,ap,th)[0]
    ex[name]=dict(D=D,S=S,theta=th,D_theta=Dt,S_theta=St,varrho=sF/se,S_at_varrho={str(q):f(ab,q) for q in (1.0,1.5,2.0,4.0,np.inf)},fixed_impact=ab/D+th*(S-ab/D))
report("one group .02 at .7 (abar=.6,A=.2,sF=1,sxi2=.25)",.6,.2,1.,.5,np.array([.7]),np.array([.02]),.5)
# Gauss economy of sec:eqcut: shared constructed root D=.8 with a*=.5,kappa*, W; recover W from S at root .8
ab,A,sF,sx=.4,.18824,1.,.5; r=.6+.1*np.array([-1,1])/3**.5; k8=kminus(.8,ab,A,sF,sx); wt=np.array([.5,.5])*(.8-r)   # equal effective weights
wt*= .2/(k8*np.sum(wt/(.8-r))); report("Gauss economy, spacing .1 (abar=.4,A=.18824)",ab,A,sF,sx,r,wt,.5)
out["A5"]=ex; print(json.dumps(ex,indent=1),flush=True)

def ols_ar(x,L):
    X=np.column_stack([x[L-1-j:len(x)-1-j] for j in range(L)]); return np.linalg.lstsq(X,x[L:],rcond=None)[0]
def mc(dn,T=20000,R=200,eps=.3,th=.5):
    a=.2; r=.6+dn*np.array([-1,1])/3**.5; c=np.array([.12,.12]); S=a+np.sum(c/(1-r)); Sth=th*S+(1-th)*a
    phi=np.array([(a if j==0 else 0)+np.sum(c*r**j) for j in range(400)])
    P=np.convolve(np.convolve([1,-a],[1,-r[0]]),[1,-r[1]]); N=c[0]*np.array([1,-r[1]])+c[1]*np.array([1,-r[0]])
    den=P-np.r_[0,N,0] if False else None
    # closed loop: x=(a L + sum c L/(1-rL)) x + e  -> e = {(1-aL)prod - L N}/prod x
    prod=np.convolve([1,-r[0]],[1,-r[1]]); den=np.convolve([1,-a],prod); den[1:3]-=N
    E=[]; Ew=[]; Ea=[]; Ek=[]
    g=np.random.default_rng([SEED,int(dn*1e4)])
    for q in range(R):
        x=lfilter(prod,den,g.standard_normal(T+2000))[2000:]; ph=ols_ar(x,12)
        def res(p): 
            rr=p[3:]; return np.array([(p[0] if j==0 else 0)+p[1]*rr[0]**j+p[2]*rr[1]**j for j in range(5)])-ph[:5]
        Ek.append(th*(ph.sum()-S)); best=None
        for st in ((.1,.1,.1,.45,.7),(.2,.2,.05,.55,.65),(.0,.05,.2,.4,.6)):
            o=least_squares(res,st,bounds=([0,0,0,eps,eps],[.99,2,2,.9,.9]),xtol=1e-14,ftol=1e-14,gtol=1e-14)
            if best is None or o.cost<best.cost: best=o
        p=best.x; i=np.argsort(p[3:]); Ea.append(p[0]-a)
        # budget from the twelve-lag sum would be truncated; use the fit for S and a
        Sh=p[0]+np.sum(p[1:3]/(1-p[3:])); E.append(th*Sh+(1-th)*p[0]-Sth); Ew.append(p[1:3][i]-c)
    rm=lambda z: float(np.sqrt(np.mean(np.square(z)))); return dict(rmse_post_cut=rm(E),median_abs_post_cut=float(np.median(np.abs(E))),rmse_post_cut_a_known=rm(Ek),rmse_a=rm(Ea),rmse_weights=rm(Ew),S=float(S),S_theta=float(Sth))
out["A6"]={str(d):mc(d) for d in (.2,.1,.05,.025)}; print(out["A6"],flush=True)

# ---------------------------------------------------------------- B
def Jb(a,q,r,th):
    n_,K=q.shape; M=np.zeros((n_,K+1,K+1)); M[:,0,0]=a; M[:,0,1:]=th*q
    for i in range(K): M[:,i+1,:]=(1-r[:,i])[:,None]*M[:,0,:]; M[:,i+1,i+1]+=r[:,i]
    return M
radb=lambda a,q,r,t: np.abs(np.linalg.eigvals(Jb(a,q,r,t))).max(1)
def rad(a,q,r,t): return float(radb(np.array([a]),np.array([q],float),np.array([r],float),t)[0])
tot=bad=0; mx=0
for K in (1,2):
  for rep in range(3):
    n_=150000; a=rng.uniform(0,.99,n_); r=1-10**rng.uniform(-2,-.005,(n_,K)); q=rng.normal(size=(n_,K))*10**rng.uniform(-1.5,2,(n_,1))
    ok=radb(a,q,r,1.)<1-1e-9; a,q,r=a[ok],q[ok],r[ok]; tot+=int(ok.sum())
    for t in (.05,.2,.35,.5,.65,.8,.95): R=radb(a,q,r,t); bad+=int((R>=1).sum()); mx=max(mx,float(R.max()))
a3,r3,q3=Fr(9,10),[Fr(1,10),Fr(4,10),Fr(8,10)],[Fr(-3),Fr(10),Fr(-29)]
def pmul(p,q): 
    o=[Fr(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): o[i+j]+=x*y
    return o
def charpoly(th):
    P=[Fr(1),-a3]
    for x in r3: P=pmul(P,[Fr(1),-x])
    for i in range(3):
        N=[(1-r3[i])*q3[i]*th,Fr(0)]
        for j in range(3):
            if j!=i: N=pmul(N,[Fr(1),-r3[j]])
        P=[x-y for x,y in zip(P,[Fr(0)]*(len(P)-len(N))+N)]
    return P
def schur_cohn(P):     # exact: strict Schur stability by the step-down recursion
    while len(P)>1:
        k=P[-1]/P[0]
        if abs(k)>=1: return False
        P=[x-k*y for x,y in zip(P,P[::-1])][:-1]
    return True
exact={str(t):schur_cohn(charpoly(t)) for t in [Fr(i,10) for i in range(11)]}
r_=[float(x) for x in r3]; q_=[float(x) for x in q3]
gw=lambda th:max(abs(.9+th*sum((1-x)*y/(1-x*np.exp(-1j*o)) for x,y in zip(r_,q_))) for o in np.linspace(0,np.pi,2001))
out["B"]=dict(two_rates=dict(stable_economies=tot,destabilized_by_a_cut=bad,largest_spectral_radius_after_cut=mx),
  example=dict(a=.9,rates=r_,contributions=q_,S=.9+sum(q_),spectral_radius={str(i/10):rad(.9,q_,r_,i/10) for i in range(11)},exact_schur=exact,charpoly_theta1=[str(x) for x in charpoly(Fr(1))],charpoly_theta04=[str(x) for x in charpoly(Fr(4,10))],small_gain_sup=float(gw(1))))
print(out["B"],flush=True)
def gross(x):
    a,r,q=x[0],x[1:4],np.sinh(x[4:]); R=[rad(a,q,r,t) for t in (.1,.3,.5,.7,.9)]
    pen=20*max(0,rad(a,q,r,1.)-.98)+20*max(0,1.02-max(R)); return (np.log(1+abs(q).sum()) if pen<.5 else 8)+100*pen
o=differential_evolution(gross,[(0,.95)]+[(.02,.95)]*3+[(-6,6)]*3,seed=5,maxiter=500,popsize=10,tol=1e-12,polish=False); x=o.x; q=np.sinh(x[4:])
out["B"]["B3_smallest_gross_feedback_found"]=dict(gross=float(abs(q).sum()),a=float(x[0]),rates=fl(x[1:4]),contributions=fl(q),S=float(x[0]+q.sum()),spectral_radius=[rad(x[0],q,x[1:4],t/10) for t in range(11)],note="heuristic global optimizer, not a bound")
print(out["B"]["B3_smallest_gross_feedback_found"],flush=True)
# ---------------------------------------------------------------- C
b_,c_=1.,.4; mm=0
for d in (0.,.2,.5,1.,2.):   # N(0,1) vs N(d,1): halt iff X>t
    tv=2*norm.cdf(d/2)-1; t=np.linspace(-8,10,20001); p0=norm.sf(t); p1=norm.sf(t-d)
    # randomized tests: concave hull is the ROC itself; add randomization at d=0
    val=np.min(np.maximum(b_*p0,c_*(1-p1))); lb=b_*c_/(b_+c_)*(1-tv); out.setdefault("C",{})[f"d={d}"]=dict(TV=float(tv),minimax_regret=float(val),bound=float(lb),old_average_bound=float(min(b_,c_)/2*(1-tv)))
    assert val>=lb-1e-12
a,k,W,rc,dl=.3,.5,.2,.5,.05; pair={}
for nm,r,w in (("E0",rc+dl*np.array([-1,1])/3**.5,np.array([.5,.5])*W),("E1",np.array([rc-dl,rc+dl/3]),np.array([.25,.75])*W)):
    q=k*w/(1-r); S=a+q.sum(); pair[nm]=dict(S=float(S),halt_removes=float(q.max()),post_halt=float(S-q.max()),uniform_removes=float(S-.375))
pair["break_even_unit_cost_ratio_E1"]=pair["E1"]["uniform_removes"]/pair["E1"]["halt_removes"]
out["C"]["paper_pair"]=pair; print(out["C"],flush=True)
# ---------------------------------------------------------------- D
def flows(a,k,r,w,T=60):
    u=np.zeros(T); y=np.zeros(len(r)); F=np.zeros((len(r),T)); u[0]=k; 
    f=np.zeros(len(r))
    for t in range(T):
        if t: u[t]=a*u[t-1]+k*f.sum()
        f=r*f+w*u[t]; F[:,t]=f
    return u,F
GL={2:(np.array([-1,1])/3**.5,np.array([.5,.5])),3:(np.array([-.6**.5,0,.6**.5]),np.array([5,8,5])/18)}
GR={2:(np.array([-1,1/3]),np.array([.25,.75])),3:(np.array([-1,(1-6**.5)/5,(1+6**.5)/5]),np.array([2/9,(16+6**.5)/18,(16-6**.5)/18])/2)}
D1={}; lo,hi=9e9,0
for K in (2,3):
  for dn in (.2,.1,.05):
    A_=flows(.3,.5,.5+dn*GL[K][0],.2*GL[K][1]); B_=flows(.3,.5,.5+dn*GR[K][0],.2*GR[K][1])
    for g in (1,.3,.1,1e-2,1e-3,1e-4,1e-6):   # g=1-e
        Qm=g*np.eye(K)+(1-g)/K*np.ones((K,K)); kl=.5*(np.sum((A_[0]-B_[0])**2)+np.sum((Qm@(A_[1]-B_[1]))**2))
        q=kl/max(g**2,dn**(4*K-2)); D1[f"K={K},dn={dn},1-e={g}"]=float(q); 
D1r={str(K):[min(v for k_,v in D1.items() if k_.startswith(f"K={K},")),max(v for k_,v in D1.items() if k_.startswith(f"K={K},"))] for K in (2,3)}
# D2 unknown e: solve for economies with the same moments 0,1 of both reported flow measures
def mom(p,dn,deg):
    w1,w2,e,s1,s2=p; R=[]
    for (x,y) in (((1-e)*w1,e*w2),(e*w1,(1-e)*w2)):
        for j in range(deg+1): R.append(x*s1**j+y*s2**j)
    return np.array(R)
p0=np.array([.13,.07,.1,-.6,.6]); tgt=mom(p0,0,1)
Jac=lambda f,x:np.column_stack([(f(x+1e-6*np.eye(5)[i])-f(x-1e-6*np.eye(5)[i]))/2e-6 for i in range(5)])
x=p0.copy(); v0=None
for _ in range(60):          # predictor along the null vector of the moments 0,1; Newton corrector
    v=np.linalg.svd(Jac(lambda z:mom(z,0,1),x))[2][-1]; v=v if v0 is None or v@v0>0 else -v
    if v0 is None and v[0]<0: v=-v
    v0=v; x=x+.002*v
    for _ in range(4): x=x-np.linalg.pinv(Jac(lambda z:mom(z,0,1),x))@(mom(x,0,1)-tgt)
p1=x
sl=[]
for dn in (.2,.1,.05,.025):
    X=[]
    for p in (p0,p1):
        u,F=flows(.3,.5,.5+dn*p[3:],p[:2]); e=p[2]; X.append((u,np.array([[1-e,e],[e,1-e]])@F))
    sl.append(.5*(np.sum((X[0][0]-X[1][0])**2)+np.sum((X[0][1]-X[1][1])**2)))
slope=float(np.polyfit(np.log([.2,.1,.05,.025]),np.log(sl),1)[0])
out["D"]=dict(D1_ratio_range=D1r,D1=D1,D2=dict(economy0=fl(p0),economy1=fl(p1),residual=float(abs(mom(p1,0,1)-tgt).max()),divergence=fl(sl),fitted_slope=slope,rank_moments_0_1=int(np.linalg.matrix_rank(Jac(lambda z:mom(z,0,1),p0),tol=1e-6)),singular_values_moments_0_2=fl(np.linalg.svd(Jac(lambda z:mom(z,0,2),p0))[1])))
E3={}
for g in (1,.5,.1,.01):
    Qm=g*np.eye(3)+(1-g)/3*np.ones((3,3)); w=np.array([.1,.06,.04]); N=400; z=(Qm@w)[:,None]+rng.normal(size=(3,4000))*.1/N**.5
    E3[str(g)]=dict(rmse=float(np.sqrt(np.mean((np.linalg.solve(Qm,z)-w[:,None])**2))),sigma_min=float(np.linalg.svd(Qm)[1].min()),rmse_of_label_sum=float(np.std(z.sum(0))))
out["D"]["D3"]=E3; print(json.dumps({k_:v for k_,v in out["D"].items() if k_!="D1"},indent=0),flush=True)
# ---------------------------------------------------------------- E
def acov_x(a,k,r,w,load,Sig,se2,T=4000,lags=8):
    """x_t=a x_{t-1}+k f_t+e_t, f_i,t+1 = r f_i,t + w_i (x_t + load_i*shock_i,t), shocks with covariance Sig"""
    n_=len(r); M=np.zeros((1+n_,1+n_)); M[0,0]=a; M[0,1:]=k
    for i in range(n_): M[1+i,0]=0
    # state (x_t,f_{t+1}): f_{t+1,i}=r f_{t,i}+w x_t+w load z_i,t ; x_t=a x_{t-1}+k sum f_t + e
    M=np.zeros((1+n_,1+n_)); M[0,0]=a; M[0,1:]=k
    for i in range(n_): M[1+i]=w[i]*M[0]; M[1+i,1+i]+=r[i]
    C=np.zeros((1+n_,1+n_)); v=np.r_[1,w]; C+=se2*np.outer(v,v); L=np.diag(w*load); C[1:,1:]+=L@Sig@L
    P=np.linalg.solve(np.eye((1+n_)**2)-np.kron(M,M),C.ravel()).reshape(1+n_,1+n_); R=[]; X=P.copy()
    for j in range(lags): R.append(X[0,0]); X=M@X
    return np.array(R),P
E={}
for n_ in (2,5):
    r=np.full(n_,.6); w=np.full(n_,.2/n_); a,k=.3,.5
    c0,Pc=acov_x(a,k,r,w,np.ones(n_),np.ones((n_,n_)),.0+1.); i0,Pi=acov_x(a,k,r,w,np.ones(n_),n_*np.eye(n_),1.)
    ww=w.copy(); ww[0]=0; c1,_=acov_x(a,k,r,ww,np.ones(n_),np.ones((n_,n_)),1.); i1,_=acov_x(a,k,r,ww,np.ones(n_),n_*np.eye(n_),1.)
    b0,_=acov_x(a,k,r,ww,np.zeros(n_),np.eye(n_),1.)
    base,_=acov_x(a,k,r,w,np.zeros(n_),np.eye(n_),1.)
    E[f"n={n_}"]=dict(max_diff_pre=float(abs(c0-i0).max()),shock_part_variance=[float(c0[0]-base[0])],post_halt_price_variance=dict(common=float(c1[0]),independent=float(i1[0])),
      aggregate_shock_variance_ratio=dict(common=(1-1/n_)**2,independent=1-1/n_),post_halt_shock_part=dict(common=float(c1[0]-b0[0]),independent=float(i1[0]-b0[0])),flow_cov_classes_1_2=dict(common=float(Pc[1,2]),independent=float(Pi[1,2])))
# cancelled loadings: aggregate exposure zero, a halt creates exposure
r=np.array([.6,.6]); w=np.array([.1,.1]); z0,_=acov_x(.3,.5,r,w,np.array([1.,-1.]),np.ones((2,2)),1.); z1,_=acov_x(.3,.5,r,w,np.zeros(2),np.ones((2,2)),1.)
h0,_=acov_x(.3,.5,r,np.array([0,.1]),np.array([1.,-1.]),np.ones((2,2)),1.); h1,_=acov_x(.3,.5,r,np.array([0,.1]),np.zeros(2),np.ones((2,2)),1.)
E["hedged_loadings"]=dict(max_diff_pre=float(abs(z0-z1).max()),post_halt_variance=[float(h0[0]),float(h1[0])])
out["E"]=E; print(E,flush=True)
# ---------------------------------------------------------------- F
v=0
for t in range(20000):
    K=rng.integers(1,6); u=rng.uniform(0,1,K); th=rng.uniform(0,1); rh=rng.uniform(0,.3); d=rng.uniform(-1,1,K)*rh
    v+=abs(np.sum((th+d)*u)-th*u.sum())>rh*u.sum()+1e-12
mem={str(d):float((.1/(1-.9-d))/(.1/(1-.9))) for d in (0,.02,.05,.08)}
def drift(slope,T=40000):
    g=np.random.default_rng([SEED,int(slope*1e7)]); S=.5+.2*np.sin(np.arange(T)*slope/.2); e=g.standard_normal(T); x=np.zeros(T); r=.6; f=0; a=.2
    for t in range(1,T): 
        x[t]=a*x[t-1]+f+e[t]; f=r*f+(S[t]-a)*(1-r)*x[t]
    res={}
    for n_ in (250,500,1000,2000,4000,8000): 
        er=[ols_ar(x[s-n_:s],12).sum()-S[s-1] for s in range(8000,T,1000)]; res[str(n_)]=float(np.sqrt(np.mean(np.square(er))))
    return res
out["F"]=dict(static_bound_violations=int(v),budget_multiplier_when_memory_drifts_from_0p9_by=mem,window_rmse={str(s):drift(s) for s in (0.,1e-5,1e-4,3e-4)}); print(out["F"],flush=True)
p=Path(__file__).with_name("extensions_check_1212_results.json"); p.write_text(json.dumps(out,indent=1,default=float)); print("saved",p)
