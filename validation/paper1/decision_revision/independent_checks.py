"""Independent calculations for Pratikn03/Fianince at c80d10a. Run with python independent_checks.py. Requires numpy and scipy. No data files."""
import numpy as np
from scipy.linalg import solve_discrete_lyapunov, solve_toeplitz, toeplitz
from scipy.stats import norm
from math import sqrt,log,pi
a=.3
def models(d):
 return [(np.array([.5-d/sqrt(3),.5+d/sqrt(3)]),np.array([.1,.1])),(np.array([.5-d,.5+d/3]),np.array([.05,.15]))]
def q(m):r,w=m;return w/(1-r)
def kernel(m,n):r,w=m;return (r[:,None]**np.arange(n)).T@w
def impulse(m,k,n=30):
 # response to one unit, end of period zero, zero prehistory
 r,w=m; flow=np.zeros(len(w));z=k;arr=[]
 for _ in range(n):
  arr.append(z);flow=r*flow+w*z;z=a*z+k*sum(flow)
 return np.array(arr)
def gov(m,k,n=150):
 # state x_t and w_i times geometrically weighted past observations through t
 r,w=m;f=np.r_[a,np.full(len(r),k)]
 G=np.vstack([f,np.outer(w,f)+np.column_stack([np.zeros(len(w)),np.diag(r)])])
 g=np.r_[1.,w];V=solve_discrete_lyapunov(G,np.outer(g,g));u=V[:,0];c=[]
 for t in range(n):c.append(u[0]);u=G@u
 return np.array(c)
def rate(A,B,k):
 # conditional Gaussian innovations with identical innovation variance, infinite-past limit
 c=gov(A,k);p=k*(kernel(A,len(c))-kernel(B,len(c)))
 return p@toeplitz(c)@p/2
def finite(A,B,k,n=100):
 c,d=gov(A,k,n),gov(B,k,n)
 loss=[]
 for j in range(n):
  p=solve_toeplitz(c[:j],c[1:j+1]) if j else np.zeros(0)
  u=solve_toeplitz(d[:j],d[1:j+1]) if j else np.zeros(0)
  va=c[0]-p@c[1:j+1];vb=d[0]-u@d[1:j+1]
  t=(va-vb)/vb
  loss.append((t-np.log1p(t)+(p-u)@toeplitz(c[:j])@(p-u)/vb)*.5)
 return sum(loss)
A,B=models(.05);k=.5
assert np.allclose(kernel(A,3),kernel(B,3))
print('Figure 1. First 3 moments and first gap',kernel(A,3),kernel(A,4)[-1]-kernel(B,4)[-1])
for m in A,B:
 U=k*sum(q(m));H=k*max(q(m));S=a+U
 print('S, post halt, post one third, H, precise removal, ratio at ceiling, ratio at one third',S,S-H,a+U/3,H,S-.375,(S-.375)/H,(2*U/3)/H)
for d in (np.linalg.norm(impulse(A,k)-impulse(B,k))/.01,.025/.01):
 print('d/noise, N, one, two, breakeven F for loss=1 vs no data',d,int(np.ceil((2*norm.ppf(.95)/d)**2)),norm.cdf(-d/2),norm.cdf(-d/sqrt(2)),.5-norm.cdf(-d/sqrt(2)))
print('Table 4. S, no policy, after halt A, after halt B, after cut A, theta, 1/(2I) A||B and B||A, D100/(100 I) in both directions')
for s in (.50,.80,.90,.95,.99):
 k=(s-a)/q(A).sum();C=(B[0],B[1]*q(A).sum()/q(B).sum())
 H=[k*max(q(m)) for m in (A,C)]
 cut=1-np.mean(H)/(s-a)
 h=[(r[:1],w[:1]) for r,w in (A,C)]
 I=rate(A,C,k);J=rate(C,A,k)
 print(s,*(round(gov(m,k)[0],6) for m in (A,*h,(A[0],A[1]*cut))),round(cut,7),round(.5/I),round(.5/J),round(finite(A,C,k)/(100*I),6),round(finite(C,A,k)/(100*J),6))
print('Cutoff counterexample. delta, minus/plus S after cutoff, I, delta^-6 log(1/delta)*I')
for d in [.1,.05,.025,.0125,.00625]:
 a=.3;k=.5
 C,D=[(np.array([.5+sign*d**4,.5+.75*d]),np.array([.1,.1])) for sign in [-1,1]]
 print(d,a+k*q(C)[1],a+k*sum(q(D)),rate(C,D,k),rate(C,D,k)*log(1/d)/d**6)
 assert a+k*q(C)[1]<.45<a+k*sum(q(D))
print('Initial state y=(1,0), x0=0. d, mean gap, one observation Gaussian KL (sd .01)')
for d in [.05,.01,.001,.0001]:
 A,B=models(d);gap=.5*(q(A)[0]-q(B)[0]);print(d,gap,.5*(gap/.01)**2)
print('Taiwan displayed rate times 270060 and implied Pinsker scale assuming independence and exact rate')
for i in [1.7e-12,8e-7]:
 z=270060*i;print(z,sqrt(z/2))
print('Two actions with asymmetric costs. Constructed assumptions, not market data')
A,B=models(.05);k=.5
for cost in [1., .4]:
 L=[]
 for m in [A,B]:
  lo,hi=k*q(m)
  uniform=2/3*(lo+cost*hi)
  halt=cost*hi+(.1 if a+lo>.375 else 0)
  L.append((uniform,halt))
 print('unit cost high',cost,'losses U,H in each state',L)
 b=L[0][1]-L[0][0];c=L[1][0]-L[1][1]
 if min(b,c)<=0:print('one action dominates');continue
 # likelihood statistic has N(-d/2,1) in 0 and N(d/2,1) in 1. Use halt if Z>log(b/c)/d
 def risk(d):
  t=log(b/c)/d
  return .5*(b*norm.sf(t+d/2)+c*norm.cdf(t-d/2))
 dp=np.linalg.norm(impulse(A,k)-impulse(B,k))/.01
 print('b,c, no data, 2 price, 2 tags, incremental fee limit (price vs tag alone)',b,c,.5*min(b,c),risk(sqrt(2)*dp),risk(sqrt(2)*2.5),risk(sqrt(2)*dp)-risk(sqrt(2)*2.5))
print('Earlier project supplement S38. Illustrative completions, not new market estimates')
for g in [.5,.999]:
 a=.9826;Q=.0001;b=1.
 V=np.array([[a+Q*b,Q*g],[b,g]])
 print('a+Q, beta, gamma, spectral radius',a+Q,b,g,max(abs(np.linalg.eigvals(V))))
