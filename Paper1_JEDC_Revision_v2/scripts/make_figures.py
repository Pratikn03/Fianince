#!/usr/bin/env python3
"""Planning diagrams and reported/illustrative quantities; no new experiments."""
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
out=Path(__file__).resolve().parents[1]/'figures'; out.mkdir(exist_ok=True)
plt.rcParams.update({'font.size':10,'pdf.fonttype':42,'axes.spines.top':False,'axes.spines.right':False})
def save(fig,name):
    fig.savefig(out/(name+'.pdf'),bbox_inches='tight',pad_inches=.15); plt.close(fig)
def chain(name,labels,subtitle):
    fig,ax=plt.subplots(figsize=(7, max(2.5,.65*len(labels)))); ax.set_xlim(0,1); ax.set_ylim(0,len(labels)); ax.axis('off')
    for i,label in enumerate(labels):
        y=len(labels)-i-.5; ax.add_patch(FancyBboxPatch((.12,y-.23),.76,.46,boxstyle='round,pad=.025',fc='#edf3f6',ec='#52758c',lw=1.1)); ax.text(.5,y,label,ha='center',va='center',fontsize=10)
        if i<len(labels)-1: ax.annotate('',xy=(.5,y-.70),xytext=(.5,y-.28),arrowprops={'arrowstyle':'->','color':'#52758c'})
    fig.suptitle(subtitle,fontsize=11,fontweight='bold'); save(fig,name)
chain('phases',['0  Freeze baseline and preserve claims','1  Audit proofs and novelty','2  Strengthen economic foundations','3  Validate computationally','4  Evaluate empirical feasibility and evidence','5  Audit Lean and reproducibility','6  Restructure article and supplement','7  Independent review and release gates'],'Phase-based research workflow')
chain('flagship',['Observed prices or pricing errors','Estimate closed-loop dynamics under stated assumptions','Recover response / evaluate Stieltjes transform','Analytic continuation to post-cut root','Estimate equilibrium budget; audit upper and lower bounds'],'Theorem 7.4: conceptual proof roadmap')
chain('decision',['Observe market; define feasible actions and ceiling','Check information regime and attribution uncertainty','Compare uniform / targeted / pilot / defer options','Check equilibrium branch, feasibility and uncertainty','Evaluate stylized loss and decision reliability'],'Proposed decision workflow (not validated)')
labels=['Front matter','Introduction','Literature','Market model','Identification','Interventions','Disclosure','Computation','Empirical evidence','Lean','Conclusion','References']; vals=[1,2.5,1.5,3,3,4,2,3,3,1,1,3]
fig,ax=plt.subplots(figsize=(7,4.1)); y=np.arange(len(labels)); ax.barh(y,vals); ax.set_yticks(y,labels); ax.invert_yaxis(); ax.set_xlabel('Illustrative compact pages'); ax.set_xlim(0,4.7)
for i,v in enumerate(vals): ax.text(v+.08,i,f'{v:g}',va='center');
ax.set_title('Main article architecture (28 pages, flexible)'); save(fig,'architecture')
d=np.geomspace(.01,.3,100); fig,ax=plt.subplots(figsize=(6.8,3.4));
for k in range(2,6): ax.loglog(d,d**(-(4*k-2)),label=f'K = {k}')
ax.set_xlabel('Memory separation'); ax.set_ylabel('Scaling term only'); ax.legend(); ax.grid(alpha=.2); ax.set_title('Composition penalty: unit coefficient'); save(fig,'composition_scaling')
T=np.geomspace(100,1000000,100); fig,ax=plt.subplots(figsize=(6.8,3.4));
for h,label in [(1,'Parametric exponent 0.5'),(.7,'Illustrative h = 0.7'),(.3,'Illustrative gamma = 0.3')]: ax.loglog(T,T**(-h/2),label=label)
ax.set_xlabel('Record length T'); ax.set_ylabel('Rate term only'); ax.legend(); ax.grid(alpha=.2); ax.set_title('Illustrative rate curves; no constants or logs'); save(fig,'rates')
fig,ax=plt.subplots(figsize=(7,2.2)); estimates=np.array([.0426,-.0065]); lo=np.array([.0206,-.0316]); hi=np.array([.0643,.0165]); ax.errorbar(estimates,[1,0],xerr=[estimates-lo,hi-estimates],fmt='o',capsize=4); ax.axvline(0,color='gray',ls='--'); ax.set_yticks([1,0],['Primary forecast gain','Reverse-causality diagnostic']); ax.set_ylim(-.5,1.5); ax.set_xlabel('Reported estimate and 95% interval'); ax.set_title('Taiwan holdout (baseline, printed pp. 27–29)'); save(fig,'taiwan_holdout')
