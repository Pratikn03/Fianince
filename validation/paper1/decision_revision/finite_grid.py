"""Independent stationary Gaussian check of all T191 cells.
Joint recursion for two optimal finite-history predictors driven by the same observations.
Only numpy and scipy. The first row of each state is the observed price error.
No use of a ratio computed in the opposite direction. Run from the evidence directory.
"""
import numpy as np
from scipy.linalg import solve_discrete_lyapunov,toeplitz,cholesky,solve_triangular
import csv
D=np.longdouble
def model(a,r,w):
 h=np.r_[a,.5,.5]
 J=np.vstack([h,np.outer(w,h)+np.column_stack([np.zeros(2),np.diag(r)])])
 b=np.r_[1.,w]
 V=solve_discrete_lyapunov(J,np.outer(b,b)).astype(D)
 v=V[:,0].copy();g=[]
 for i in range(300):
  g.append(v[0]);v=J@v
 f=np.array([.5*sum(w*r**z) for z in range(300)],dtype=D)
 return J.astype(D),b.astype(D),V,np.array(g),f
def rate(A,B):
 # The conditional infinite-past variance is one in both models.
 d=A[-1]-B[-1]
 return (d@toeplitz(A[-2])@d)/2
def first(A):
 V=A[2];P=V-np.outer(V[:,0],V[0,:])/V[0,0]
 return V[0,0], V[:,0]/V[0,0],P
def advance(A,P):
 J,b=A[:2];V=J@P@J.T+np.outer(b,b);V=(V+V.T)/2
 return V[0,0],V[:,0]/V[0,0],V-np.outer(V[:,0],V[0,:])/V[0,0]
def base(u,v):
 t=(u-v)/v
 return .5*(t-np.log1p(t))
def check250(A,B):
 # Direct whitened perturbation eigenvalues for a second check at n=250.
 a,b=[toeplitz(m[-2][:250]).astype(float) for m in [A,B]]
 L=cholesky(b,lower=True);q=solve_triangular(L,a-b,lower=True)
 H=solve_triangular(L,q.T,lower=True)
 w=np.linalg.eigvalsh((H+H.T)/2.)
 return .5*np.sum(w-np.log1p(w))
def rec(A,B):
 va,ka,pa=first(A);vb,kb,pb=first(B)
 k=np.r_[ka,kb];R=va*np.outer(k,k)
 d=np.r_[A[0][0],-B[0][0]]
 s=base(va,vb);J=np.zeros((6,6),dtype=D);J[:3,:3]=A[0];J[3:,3:]=B[0]
 I=rate(A,B)
 for n in range(2,4001):
  va,ka,pa=advance(A,pa);vb,kb,pb=advance(B,pb)
  m=d@R@d
  incr=base(va,vb)+m/(2*vb)
  s+=incr
  if n in (250,1000,4000):
   if n==250:assert abs(s/check250(A,B)-1)<2e-6
   assert abs(incr/I-1)<1e-6
   yield n,float(s),float(I),float(s/(n*I))
  k=np.r_[ka,kb];F=J.copy();F[3:]+=np.outer(kb,d)
  R=F@R@F.T+va*np.outer(k,k);R=(R+R.T)/2
rows=[]
for d in (.1,.2):
 ra=.5+d*np.array([-1.,1.])/np.sqrt(3)
 rb=.5+d*np.array([-1.,1./3])
 wa=np.array([.15,.15]);wb=np.array([.075,.225])
 qa=sum(wa/(1-ra));wb=wb*(qa/sum(wb/(1-rb)))
 for eps in (.1,.01,.001):
  a=1-eps-.5*qa
  A=model(a,ra,wa);B=model(a,rb,wb)
  for x,y,name in [(A,B,'Gauss to Radau'),(B,A,'Radau to Gauss')]:
   for z in rec(x,y):
    rows.append([d,eps,name,*z])
print('cells',len(rows),'min',min(rows,key=lambda r:r[-1]),'max',max(rows,key=lambda r:r[-1]))
with open('finite_grid.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['width','margin','direction','n','finite KL','limiting KL rate','finite / (n * rate)']);w.writerows(rows)
