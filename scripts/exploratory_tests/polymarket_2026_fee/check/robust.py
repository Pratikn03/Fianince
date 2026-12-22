"""Referee checks (after the outcome): placebo overlap, weights, estimator variants, missing markets."""
import json
import numpy as np
import analyze as A
from common import DATA, pload
from scipy import stats
r=json.load(open("results.json")); R=r["results"]; m=next(iter(R)); W=np.array(r["weights"])
print(len(R)-1,"secondary; p<.05:",[k for k in R if R[k]["p"]<.05], r["pairs"]["2026-11-07/2026-11-21"])
def redo(real,p,ne,df):
    p=np.array(p); se=p.std(ddof=1)*np.sqrt(1+1/ne); e=real-p.mean(); q=stats.t.ppf(.975,df)
    return f"est {e:+.4f} se {se:.4f} [{e-q*se:+.4f},{e+q*se:+.4f}] p {2*stats.t.sf(abs(e/se),df):.3f} MDE {(q+stats.t.ppf(.8,df))*se:.3f}"
for k in (m,"difference: low-margin less other wallets"):
    print(k,"\n  neff5",redo(R[k]["raw"],R[k]["placebo"],5,4),"\n  neff3",redo(R[k]["raw"],R[k]["placebo"],3,2),"\n  drop last placebo",redo(R[k]["raw"],R[k]["placebo"][:-1],5,4))
cond=pload(f"{DATA}/cond.pkl")
P=[A.load(p,cond) for p in A.PLACEBO]; D=A.load(A.REAL,cond)
Y=[A.index(A.cells(d,d["cls"]==1)) for d in P]; y=A.index(A.cells(D,D["cls"]==1))
print("cells real",A.cells(D,D["cls"]==1).astype(int).tolist()); print("index real",y.round(3)); print("less placebo",(y-np.mean(Y,0)).round(3)); print("W",W.round(3))
rng=np.random.default_rng(1);k=D["cls"]==1;n=len(k)
print("bootstrap se real",np.std([A.slope(A.index(A.cells(D,k,np.bincount(rng.integers(0,n,n),minlength=n)*1.)),W,A.X) for _ in range(500)],ddof=1))
e=np.ones(10); print("equal weights",redo(A.slope(y,e,A.X),[A.slope(q,e,A.X) for q in Y],5,4))
loo=[A.slope(Y[i],A.weights([q for j,q in enumerate(Y) if j!=i]),A.X) for i in range(10)]
print("placebo with leave-one-out weights",redo(A.slope(y,W,A.X),loo,5,4))
miss={c for c,v in cond.items() if v[1]==0 and v[4] is None}
for p in ("2026-09-12_2026-09-26","2026-10-10_2026-10-24","2026-10-24_2026-11-07","2026-11-07_2026-11-21"):
    t={x:[0,0] for x in "BP"}; bad=0; mx=0
    a,b=(A.t0(x) for x in p.split("_"))
    for v in pload(f"{DATA}/wallets/{p}.pkl").values():
        for x,s in (("B",a),("P",b)):
            for q in v[x][0]:
                t[x][0]+=1; t[x][1]+=q[2] in miss; bad+=not s<=q[1]<s+A.LEN; mx=max(mx,q[1])
    print(p,"rows/missing",t,"outside window",bad,"max ts",mx)
