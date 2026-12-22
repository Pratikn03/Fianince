"""Numerical checks for thm:kink_reveals and cor:kink_groups. Run: python -I check_kink_reveals.py (< 1 min)."""
import numpy as np, itertools, time
from collections import Counter
from numpy.polynomial.legendre import leggauss
from scipy.special import roots_jacobi
from scipy.stats import norm
t0=time.time(); rng=np.random.default_rng(0); pos=lambda z:np.maximum(z,0)
B=lambda f,th:pos(np.asarray(f)[...,None]-th).sum(-2)
def ok(name,c,extra=''): print(('PASS ' if c else 'FAIL ')+name,extra); assert c

# 1. Counting: recover the positive multiset from the curve alone (exact arithmetic on an integer lattice)
good=True
for _ in range(300):
    f=rng.integers(-9,10,rng.integers(1,9)); th=np.arange(0,12)
    F=B(f,th)-pos(-f-3).sum()                      # signed total flow, sell rate fixed at 3
    s=np.diff(F); jumps=np.diff(np.concatenate([s]))  # slope change at th=1,2,...
    rec=Counter({int(k+1):int(j) for k,j in enumerate(jumps) if j>0})
    good&= rec==Counter(int(v) for v in f if v>0)
ok('1  buy-rate sweep recovers number and sizes of buying units (300 random populations)',good)
# 2. Two-sided rate: f and -f cancel; netting reveals only net sizes
th=np.linspace(0,10,201); two=lambda f:B(f,th)-B(-np.asarray(f,float),th)
ok('2a equal and opposite flows cancel under a two-sided rate',np.allclose(two([4.,-4.,2.]),two([2.])))
ok('2b one-sided rates separate them',not np.allclose(B([4.,-4.,2.],th),B([2.],th)))
ok('2c same unit totals, different composition: same curve',np.allclose(B([1+3.,2.],th),B([5-1.,1+1.],th)))
# 3. Difference-quotient bound: coverage and exact rounding
f=np.array([1.,2.,2.,5.]);kap,sig,beta=.3,1.,.05
for a,d in((2.2,1.),(1.5,1.)):
    n=int(np.ceil(16.01*sig**2*np.log(2/beta)/(kap*d)**2)); e=2*sig/(kap*d)*np.sqrt(np.log(2/beta)/n)
    R=20000; y=lambda t:kap*B(f,np.array([t]))[0]+sig/np.sqrt(n)*rng.normal(size=R)
    Nh=(y(a)-y(a+d))/(kap*d); lo,hi=(f>a+d).sum(),(f>a).sum()
    cov=np.mean((Nh>=lo-e)&(Nh<=hi+e)); ok('3  count bound, rates %.1f and %.1f'%(a,a+d),cov>=1-beta,'coverage %.4f, n=%d, true counts [%d,%d]'%(cov,n,lo,hi))
    if lo==hi: ok('3b rounding gives the exact count',np.mean(np.round(Nh)==lo)>=1-beta)
# 4. Separation lemma sup|B-B'| >= W1/(2(n+n'))
good=True
for _ in range(2000):
    f,g=rng.exponential(size=rng.integers(1,7)),rng.exponential(size=rng.integers(1,7))
    br=np.unique(np.concatenate([[0],f,g])); D=abs(B(f,br)-B(g,br)).max()
    mid=(br[1:]+br[:-1])/2; W1=(abs((f[:,None]>mid).sum(0)-(g[:,None]>mid).sum(0))*np.diff(br)).sum()
    good&= D>=W1/(2*(len(f)+len(g)))-1e-12
ok('4  sup|B-B\'| >= W1/(2(n+n\')) (2000 random pairs)',good)
# 5. Matched pair: weights
def gauss(K): x,w=leggauss(K); return x,w/2
def radau(K):
    x,w=roots_jacobi(K-1,0,1); return np.r_[-1,x],np.r_[2/K**2,w/(1+x)]/2
cK={}
for K in range(2,13):
    xg,wg=gauss(K);xr,wr=radau(K)
    assert abs(wr.sum()-1)<1e-10 and all(abs((wg*xg**m).sum()-(wr*xr**m).sum())<1e-9 for m in range(2*K-1))
    assert abs(wr[0]-1/K**2)<1e-12 and wg.min()>1/K**2*(1+1e-9)
    u=np.unique(np.r_[1/wg,1/wr]); G=lambda w:pos(w[:,None]*u-1).sum(0); D=abs(G(wg)-G(wr)); cK[K]=(D.max(),u[D.argmax()]); assert u.max()<=K**2+1e-9
print('PASS 5  Radau has weight W/K^2, all Gauss weights exceed it; c_K (u_K):',{k:(round(float(a),4),round(float(b),3)) for k,(a,b) in cK.items()})
ok('5b c_2=1/2 at u=2',abs(cK[2][0]-.5)<1e-9 and abs(cK[2][1]-2)<1e-9)
# 6. Paper's illustration: a=.3, kappa W=.1, r_c=.5, d_eta=.05, sigma=.02, unit pulse, theta=WA/2
gap=.1*.5*.5; n=(2*norm.ppf(.95)*.02/gap)**2; print('     illustration: gap %.3f, tests at one-sided 5%% errors %.2f -> %d'%(gap,n,np.ceil(n)))
N=int(np.ceil(n)); e1=np.mean(.02/np.sqrt(N)*rng.normal(size=400000)>gap/2); ok('6  simulated error at that size',e1<=.051,'%.4f'%e1)
for nm,W1,true in(('M1',.05,(.3+.05/(1-.5+.05/3**.5),.3+.05/(1-.5-.05/3**.5))),('M2',.025,(.3+.025/.55,))):
    c=.3+W1/.5; rad=W1*.05/(.5*.45); print('     halt largest in %s: centre %.4f radius %.4f, true %s, ceiling .375 -> %s'%(nm,c,rad,np.round(true,4),'breach certified' if c-rad>.375 else 'safe certified' if c+rad<=.375 else 'undecided')); assert all(abs(t-c)<=rad for t in true)
# 7. Unknown deadband: same first response when (theta,w,m)->(2theta,2w,m/2)
A=np.linspace(.01,20,4000); G=lambda w,t:pos(np.array(w)[:,None]*A-t).sum(0)
ok('7  (theta; w,w) and (2theta; 2w) give the same first response',np.allclose(G([1.,1.,.5,.5],2.),G([2.,1.],4.)))
# 8. Memory rates from the second response (spacing-free)
def rates(w,r,a,kap,sig,A,n,rc,R=400):
    K=len(w);wn=np.r_[w,0];est=np.zeros((R,K+1))
    for j in range(1,K+1):
        e1=rng.normal(size=(R,3*n)); 
        e1=np.stack([row[abs(row)<=1][:n] for row in e1])*sig; x1=a*A+e1
        th=.5*(wn[j-1]+wn[j])*(x1+rc*A) if j<K else 0*x1
        flow=pos(w[:,None,None]*(x1+r[:,None,None]*A)-th).sum(0)
        x2=a*x1+kap*flow+sig*rng.normal(size=x1.shape)
        est[:,j]=((x2-a*x1)/kap+j*th-x1*w[:j].sum()).mean(1)/A
    return np.diff(est,axis=1)/w
w=np.array([.5,.3,.2]);a,kap,sig,A,rc=.1,.3,.2,4.,.5
for de in(.05,.025,.0125):
    r=rc+de*np.array([1,-1,.4]); s=(a+rc)*A-sig; wn=np.r_[w,0]; assert np.all(2*w*de*A<=(w-wn[1:])*s)
    n=int(np.ceil(4*sig**2*np.log(2*3/.05)/(kap*A*w.min()*de)**2)); E=rates(w,r,a,kap,sig,A,n,rc,R=200 if de>.02 else 100)
    ok('8  all three rates within Delta-eta=%.4f'%de,np.mean(abs(E-r).max(1)<=de)>=.95,'n per rate level=%d (n*de^2=%.3f)'%(n,n*de*de))
# 9. Top weight by bisection
def bis(w,a,kap,sig,th,wl,wh,eps,beta):
    h=eps*th/(2*wh**2); lo,hi=0.,th/wl; J=int(np.ceil(np.log2(hi/h))); g=wl*h/2; n=int(np.ceil(2*sig**2*np.log(2*J/beta)/(kap*g)**2))
    for _ in range(J):
        A=(lo+hi)/2; y=pos(w*A-th).sum()+sig/(kap*np.sqrt(n))*rng.normal()
        if y>g: hi=A
        else: lo=A
    return th/hi,J*n
E=[bis(w,a,kap,.02,1.,.3,1.,.05,.05) for _ in range(2000)]
ok('9  top weight within eps=.05',np.mean([0<=.5-e[0]+1e-12 and .5-e[0]<=.05 for e in E])>=.95,'records %d'%E[0][1])
# 10. Passive closed loop from rest (numerical only): likelihood-ratio errors on 4000 prices
def lr(d,th,mode,n=4000,R=1500):
    P=[(rc+d*x,w) for x,w in(gauss(2),radau(2))];res=[]
    S=lambda z:np.sign(z)*pos(abs(z)-th); fl=lambda q:S(q).sum(0) if mode=='gross' else S(q.sum(0))
    for tr in(0,1):
        x=np.zeros(R);q=[np.zeros((2,R))]*2;L=np.zeros(R)
        for _ in range(n):
            f=[fl(q[j]) for j in(0,1)];xn=.1*x+.3*f[tr]+rng.normal(size=R)
            L+=((xn-.1*x-.3*f[1])**2-(xn-.1*x-.3*f[0])**2)/2;x=xn
            q=[P[j][0][:,None]*q[j]+P[j][1][:,None]*x for j in(0,1)]
        res.append(np.mean(L<=0) if tr==0 else np.mean(L>0))
    return res
for m,th in(('gross',.5),('pooled',.5),('gross',0.)): print('     passive, 4000 prices, d_eta=.0125, %s, theta=%.1f: errors'%(m,th),np.round(lr(.0125,th,m),3))
# 11. thm:base_order and thm:rule: examples used in the proofs
th=np.linspace(0,10,201)  # reset: the passive loop above reuses the name
ok('11a one rate, bases {1,2}{3,4} vs {1,3}{2,4}: same fine curve, different firm nets',np.allclose(B([1.,2.,3.,4.],th),B([1.,3.,2.,4.],th)) and not np.allclose(B([3.,7.],th),B([4.,6.],th)))
ok('11b pooled: {2} and {3,-1} coincide; billed alone they differ',np.allclose(B([2.],th),B([3.-1.],th)) and not np.allclose(two([2.]),two([3.,-1.])))
big=np.linspace(0,5,51); ok('11c rates stopping at 5: buyers {6,8} and {7,7} coincide',np.allclose(B([6.,8.],big),B([7.,7.],big)))
R=400000;xi=rng.normal(size=R);s=rng.choice([-1.,1.],R);w=1e-4
mf=lambda u:np.mean(abs(u+w*s)-abs(u))/w
ok('11d offsetting background: merged twin pays the full rate, refined twin about zero',abs(mf(xi-xi)-1)<1e-9 and abs(mf(xi))<.02,'%.3f, %.3f'%(mf(xi-xi),mf(xi)))
u=xi; ok('11e twin -sgn(u) is subsidized by the netted kink',np.mean(abs(u-w*np.sign(u))-abs(u))/w<-.99)
q=.193;p_=.1;m=2;tau=1/(p_+q*m*(1-p_)); ok('12  partial enforcement beats both corners in the example',abs(.5*tau**2+20*q-6.36)<.01 and .5+10==10.5 and abs(.5/p_**2-50)<1e-9)
X,M=np.meshgrid(np.linspace(0,1,101),np.linspace(.01,1,100)); ok('13  conservation inequality for all qm<=1',np.all(X+M**2-(M+X*(1-M))**2>=X*M**2-1e-12))
print('time %.1fs'%(time.time()-t0))
