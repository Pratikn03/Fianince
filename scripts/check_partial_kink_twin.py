"""Thm s12_partial_kink: with b != 0 the loss rise is lam^2(2w<b,s>+w^2|s|^2). Finite probability space, p=F+lam Q,
m = b + w1 s1 + w s, rho = muF - lam m.  Fee k|u| per sleeve, quadratic friction c."""
import numpy as np
from itertools import product
from scipy.optimize import minimize
# states: independent signs (z, y); s1=z, s=y, b=beta*y ; muF chosen so that |rho_A|<=gbar
Z=np.array(list(product([1,-1],[1,-1])),float); z,y=Z.T; P=np.full(4,.25)
E=lambda f:float(P@f)
lam,gbar,k,beta=1.0,1.0,0.4,1.0
s1,s=z,y; b=beta*y
# choose w1=1 and muF = lam*b + lam*w1*s1 + rhoA with rhoA orthogonal FOC: <s1,rhoA>=k, <s,rhoA>=gbar? |rhoA|<=gbar
# rhoA must satisfy E[z rho]=k, E[y rho] as big as possible with |rho|<=1:
from scipy.optimize import linprog
r=linprog(-(P*y),A_eq=[P*z],b_eq=[k],bounds=[(-gbar,gbar)]*4); rhoA=r.x
w1=1.0; muF=rhoA+lam*(b+w1*s1)
def obj(w,twin):
    m=b+w[0]*s1+(w[1]*s if twin else 0)
    # potential: lam/2 E(m-b)^2 + lam E[b (m-b)] - E[muF (m-b)] + k sum E|w s|
    a=m-b
    return lam/2*E(a*a)+lam*E(b*a)-E(muF*a)+k*(abs(w[0])*E(abs(s1))+(abs(w[1])*E(abs(s)) if twin else 0))
g=np.linspace(0,2,20001)
fA=[obj((x,0),False) for x in g]; wA=g[int(np.argmin(fA))]
# analytic w: (<s,rhoA>-k)/lam
w=max(E(s*rhoA)-k,0)/lam
W=lambda m: lam**2*E((m-E(m))**2)
mA=b+wA*s1; mB=mA+w*s
rhoB=muF-lam*mB
rise=W(mB)-W(mA)
b1=E(np.maximum(abs(rhoA)-k,0)**2); b2=(gbar-k)**2
print("rhoA",rhoA,"E[s rhoA]",E(s*rhoA),"w1",wA,"w",w)
print("KKT: <s1,rhoB>-k",E(s1*rhoB)-k,"<s,rhoB>-k",E(s*rhoB)-k, "s perp s1:",E(s*s1),"Es",E(s),"<b,s>",E(b*s))
print("loss rise",rise,"claimed bound1",b1,"claimed bound2",b2,"VIOLATED" if rise>b1+1e-9 else "ok")
print("with b=0:",lam**2*w*w,"<=",b1)
