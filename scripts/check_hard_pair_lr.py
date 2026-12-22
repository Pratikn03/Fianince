"""Main l.736(d): own code; a=.1,kappa=.3,W=1,rc=.5,sigma=1 (parameters found only in the first review's script, not in the paper)."""
import numpy as np
rng=np.random.default_rng(11); a,kap,rc,d,n,R=.1,.3,.5,.0125,4000,4000
G=(rc+d*np.array([-1,1])/3**.5,np.array([.5,.5])); Q=(rc+d*np.array([-1,1/3]),np.array([.25,.75]))
def F(st,th,mode):
    S=lambda z:np.sign(z)*np.maximum(abs(z)-th,0)
    return S(st).sum(1) if mode=='unit' else S(st.sum(1))
for mode,th in(('unit',.5),('pooled',.5),('unit',0.)):
    out=[]
    for true in(0,1):
        x=np.zeros(R); s=[np.zeros((R,2)),np.zeros((R,2))]; llr=np.zeros(R)
        for _ in range(n):
            f=[F(s[j],th,mode) for j in(0,1)]; e=rng.normal(size=R); dlt=kap*(f[true]-f[1-true]); llr+=dlt*e+dlt**2/2
            x=a*x+kap*f[true]+e
            for j,(r,w) in enumerate((G,Q)): s[j]=r*s[j]+w*x[:,None]
        out.append(round(float((llr<0).mean()+.5*(llr==0).mean()),3))
    print(mode,'theta',th,'errors',out,'+-',round(.5/R**.5,3))
