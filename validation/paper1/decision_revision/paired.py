"""Diagnostic derived from extensions_check_1212.py lines 186-209 at c80d10a.
Fix the estimator of S across two arms. Same data and same statistics in each arm.
Exploratory, not a new registered experiment. Run with OPENBLAS_NUM_THREADS=1.
"""
import numpy as np
from scipy.optimize import least_squares
from scipy.signal import lfilter
for d in [.2,.1,.05,.025]:
 r=.6+d*np.array([-1,1])/np.sqrt(3); c=np.array([.12,.12]);a=.2
 S=a+sum(c/(1-r));target=(S+a)/2
 num=np.convolve([1,-r[0]],[1,-r[1]])
 den=np.convolve([1,-a],num);den[1:3]-=c[0]*np.array([1,-r[1]])+c[1]*np.array([1,-r[0]])
 g=np.random.default_rng([20261212,int(d*1e4)])
 e=[]
 for _ in range(200):
  x=lfilter(num,den,g.standard_normal(22000))[2000:]
  X=np.column_stack([x[11-j:len(x)-1-j] for j in range(12)])
  ph=np.linalg.lstsq(X,x[12:],rcond=None)[0]
  def residual(p):
   u=p[3:];return np.array([(p[0] if j==0 else 0)+p[1]*u[0]**j+p[2]*u[1]**j for j in range(5)])-ph[:5]
  best=min((least_squares(residual,x0,bounds=([0,0,0,.3,.3],[.99,2,2,.9,.9]),xtol=1e-14,ftol=1e-14,gtol=1e-14) for x0 in ((.1,.1,.1,.45,.7),(.2,.2,.05,.55,.65),(.0,.05,.2,.4,.6))),key=lambda fit:fit.cost)
  p=best.x; af=p[0];Sh=af+sum(p[1:3]/(1-p[3:]))
  e.append([.5*(ph.sum()+a)-target,.5*(ph.sum()+af)-target,.5*(Sh+af)-target,af-a])
 z=np.array(e)
 print('width',d,'RMSE [S12 known a, S12 estimated a, fitted S estimated a, a error]',np.sqrt(np.mean(z*z,axis=0)), 'counts |error|>.02',np.sum(abs(z[:,:3])>.02,axis=0),flush=True)
 # Two ceilings 0.02 above and below truth. A symmetric 0.02 screen
 # is an illustrative decision band, with no asserted nominal coverage.
 for gap in [-.02,.02]:
  diff=z[:,:3]-gap
  wrong=(diff*gap>0)
  abstain=abs(diff)<=.02
  print('ceiling minus truth',gap,'wrong',wrong.sum(axis=0),'defer',abstain.sum(axis=0),
        'wrong and released',(wrong & ~abstain).sum(axis=0),flush=True)
