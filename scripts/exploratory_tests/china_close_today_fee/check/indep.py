# independent recomputation from raw text files, no shared code
import glob,os,re,numpy as np,pandas as pd
D='../../../../Machine_Markets_Local_Backups/china_futures/czce_quotes/'
fs=sorted(glob.glob(D+'*.txt')); days=[os.path.basename(f)[:8] for f in fs]
Q=[]
for f in fs:
    b=open(f,'rb').read()
    try:s=b.decode('utf8')
    except UnicodeDecodeError:s=b.decode('gb18030')
    h=None;q={}
    for l in s.splitlines():
        c=[z.strip().replace(',','') for z in l.split('|')]
        if any('成交量' in z for z in c):
            h=(next(i for i,z in enumerate(c) if '成交量' in z),next(i for i,z in enumerate(c) if '空盘量' in z or '持仓量' in z))
        elif h and re.match(r'^[A-Z]{2}\d{3}$',c[0]): q[c[0]]=(float(c[h[0]]),float(c[h[1]]))
    Q.append(q)
L=pd.read_csv('work/legs.csv');E=pd.read_csv('out/episode_estimates.csv');E=E[E.clean&E.y.notna()]
def win(c,t,a,b):
    z=[np.log((Q[s][c][0]+1)/(Q[s-1][c][1]+1)) for s in range(t+a,t+b+1) if c in Q[s] and c in Q[s-1]]
    return np.mean(z) if len(z)>=8 else np.nan
def liq(c,t):
    z=[Q[s][c] for s in range(t-13,t-3) if c in Q[s]]
    return len(z)>=8 and np.mean([a for a,_ in z])>=100 and np.mean([b for _,b in z])>=100
o=[]
for e in E.itertuples():
    t=days.index(e.date.replace('-','')[:8]); g=L[L.e==e.e]
    r={}
    for k in(0,1): r[k]=[i[:5] for i in g[g.treated==k].id if liq(i[:5],t)]
    f=lambda a,b,a2,b2:np.nanmean([win(c,t,a,b)-win(c,t,a2,b2) for c in r[1]])-np.nanmean([win(c,t,a,b)-win(c,t,a2,b2) for c in r[0]])
    o.append((e.x,f(1,10,-13,-4),f(-13,-4,-23,-14)))
o=np.array(o);print(len(o),'max diff y,pre',abs(o[:,1]-E.y).max(),abs(o[:,2]-E.pre).max(),'slopes',np.polyfit(o[:,0],o[:,1],1)[0],np.polyfit(o[:,0],o[:,2],1)[0])
