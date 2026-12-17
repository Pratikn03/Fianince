#!/usr/bin/env python3
"""Separate limited checks from printed equations; no imports from Fianince."""
import argparse,json,platform
from pathlib import Path
import numpy as np
import scipy
from scipy.optimize import brentq
import mpmath as mp

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,default=Path(__file__).with_name('independent_results.json'));args=parser.parse_args()
    mp.mp.dps=55
    def h(b,z):
        b,z=mp.mpf(b),mp.mpf(z); a=b/(1+mp.sqrt(1-b*b)); w=(z-a)/(1-a*z); A=a+1/a; x=w+1/w
        u=mp.asin(mp.sqrt((x*x-4)/(A*A-4)))
        f=lambda t:1/mp.sqrt(4+(A*A-4)*mp.sin(t)**2)
        return float(mp.quad(f,[u,mp.pi/2])/mp.quad(f,[0,mp.pi/2]))
    hs=[]
    for z,expected in [('0.75',0.40184814375972994),('0.85',0.6981340615005397),('0.95',0.9078908335532323)]:
        v=h('0.7',z);hs.append(dict(z=float(z),separate=v,repository=expected,abs_difference=abs(v-expected),passed=abs(v-expected)<1e-10))
    # S17 printed rounded example, not exact full-precision repository configuration.
    a,A,sf2,sx2=.4,.18824,1.,.25; r=np.array([.6-.05/np.sqrt(3),.6+.05/np.sqrt(3)]);w=np.array([.0572,.0428]); dmin=a+2*A*np.sqrt(sf2*sx2)
    def sm(d):return float(np.sum(w/(d-r)))
    def kap(d):
        q=d-a;return d*2*A*sf2/(q+np.sqrt(max(0.,q*q-4*A*A*sf2*sx2)))
    def root(theta):
        grid=np.linspace(max(dmin,max(r))+1e-9,1,10001);f=lambda d:d-1+theta*kap(d)*sm(d); roots=[brentq(f,l,u,xtol=1e-14) for l,u in zip(grid[:-1],grid[1:]) if f(l)*f(u)<0];return max(roots)
    eq=[]
    for theta in (1.,.5):
        d=root(theta); direct=a/d+kap(d)/d*theta*float(np.sum(w*(d-a)/(d-r)/(1-r)));identity=1-(1-a/d)*sm(1)/sm(d);eq.append(dict(theta=theta,root=d,direct_budget=direct,identity_budget=identity,root_residual=abs(d-1+theta*kap(d)*sm(d)),abs_difference=abs(direct-identity),passed=abs(direct-identity)<1e-11))
    # Exact telescoping identity for arbitrary finite c, plus stationary AR(1).
    cov=[]
    for name,c in [('AR1',np.array([.8**i/(1-.8**2) for i in range(52)])),('arbitrary_sequence',np.random.default_rng(749).normal(size=52))]:
        L=50;d=np.zeros(L+1);d[1:]=2*c[1:L+1]-c[:L]-c[2:L+2]
        err=max(abs(c[u]+sum((i-u)*d[i] for i in range(u+1,L+1))-((L-u+1)*c[L]-(L-u)*c[L+1])) for u in range(L+1));cov.append(dict(case=name,max_residual=float(err),passed=bool(err<1e-10)))
    # Finite demonstration of proposed two-moment repair; NOT a lower-bound extremizer.
    nodes=np.array([.1,.2,.4,.5,.65,.7]);original=np.array([0.,.4,0.,.6,0.,0.]);nu=np.array([.003,-.002,.004,-.001,-.002,.001]);m0=original.sum();m1=nodes@original;lo,hi=0,5
    nu[[lo,hi]]-=np.linalg.solve(np.array([[1,1],[nodes[lo],nodes[hi]]]),np.array([nu.sum(),nodes@nu]));pos=np.maximum(nu,0);neg=np.maximum(-nu,0);s=pos.sum();t=nodes@pos;lam=.1;mass=lam*m0-s;first=lam*m1-t;zeta=np.zeros_like(nodes);zeta[lo]=(nodes[hi]*mass-first)/(nodes[hi]-nodes[lo]);zeta[hi]=(first-nodes[lo]*mass)/(nodes[hi]-nodes[lo]);plus=(1-lam)*original+zeta+pos;minus=(1-lam)*original+zeta+neg;D=.9;a=.4;factor=(D-nodes)/(D-a)
    repair=dict(signed_mass=float(nu.sum()),signed_first_moment=float(nodes@nu),shared_weights=zeta.tolist(),effective_masses=[float(x.sum()) for x in [original,plus,minus]],effective_first_moments=[float(nodes@x) for x in [original,plus,minus]],primitive_masses=[float(factor@x) for x in [original,plus,minus]],difference_residual=float(max(abs(plus-minus-nu))),minimum_weight=float(min(plus.min(),minus.min())),passed=bool(np.all(zeta>=0) and np.all(plus>=0) and np.all(minus>=0) and max(abs(plus-minus-nu))<1e-12 and abs(factor@(plus-original))<1e-12 and abs(factor@(minus-original))<1e-12))
    result=dict(scope='Limited separate AI-authored numerical/algebraic checks, not full theorem or external review',python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,mpmath=mp.__version__,harmonic=hs,equilibrium_rounded_example=eq,covariance=cov,two_moment_example=repair);result['all_selected_checks_pass']=all(x['passed'] for x in hs+eq+cov+[repair]);args.output.write_text(json.dumps(result,indent=2,allow_nan=False,default=lambda x:x.item())+'\n');print(json.dumps(result,indent=2,default=lambda x:x.item()));return 0 if result['all_selected_checks_pass'] else 1
if __name__=='__main__':raise SystemExit(main())
