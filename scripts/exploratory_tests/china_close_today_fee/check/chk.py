import sys; sys.path.insert(0,'code'); sys.dont_write_bytecode=True
import numpy as np, pandas as pd
from analyze import slope, ols, mean
pd.set_option('display.width',220); pd.set_option('display.max_rows',99)
d=pd.read_csv('out/episode_estimates.csv',parse_dates=['date']); d['sched']=d.sched.astype(bool)
c=d[d.clean & d.y.notna()].copy()
print(c[['e','x','ctonly','sched','n_tr','n_ct','dm','y','pre','m']].sort_values('x').round(2).to_string())
print('months',c.date.dt.strftime('%Y%m').nunique(), 'pre-2019-09:',(c.date<'2019-09-01').sum())
f=lambda r:{k:(round(v,3) if isinstance(v,float) else v) for k,v in r.items() if k in('b','se','p','p_perm','n','products','cluster_used')}
print('LOO product')
for p in c.p.unique(): print(p,f(slope(c[c.p!=p],'y')),'| pre',f(slope(c[c.p!=p],'pre')))
print('no sched',f(slope(c[~c.sched],'y')),f(slope(c[~c.sched],'pre')))
print('rises only slope',f(slope(c[c.x>0],'y')),f(slope(c[c.x>0],'pre')))
print('cuts pre',mean(c[c.x<0],'pre'))
print('nonsched cuts',c[(c.x<0)&~c.sched][['e','x','y','pre']])
# matched on same 44
print('matched on the 44',f(slope(c,'m')))
# wild cluster bootstrap, null imposed, product clusters, enumerate 2^11 Rademacher
import itertools
def wcb(c,y,g):
    Y=c[y].to_numpy(); X=np.column_stack([np.ones(len(c)),c.x]); G=pd.factorize(g)[0]; n=G.max()+1
    t0=(lambda r:r[0][1]/r[1][1])(ols(Y,X,G)); u=Y-Y.mean()
    W=itertools.product([-1,1],repeat=n) if n<=11 else np.random.default_rng(1).choice([-1,1],(2999,n))
    ts=[]
    for w in W:
        r=ols(Y.mean()+u*np.asarray(w)[G],X,G); ts.append(abs(r[0][1]/r[1][1]))
    ts=np.array(ts); return t0,(ts>=abs(t0)-1e-9).mean()
for y in('y','pre'):
    print('WCB',y,'product',wcb(c,y,c.p),'month',wcb(c,y,c.date.dt.strftime('%Y%m')))
