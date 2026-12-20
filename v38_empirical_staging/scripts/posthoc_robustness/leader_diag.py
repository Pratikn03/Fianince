"""POST HOC diagnostic (VERDICT item 8): accumulated payoff of small exposures for the lambda = 0.9 grid leader under netted L1."""
import sys, numpy as np
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import posthoc_benchmark as P
rec=[]
orig=P.batch_payoff
def bp(W,m,q,ay2,y2,n,fee_on,regime,c2,t1,tq):
    out=orig(W,m,q,ay2,y2,n,fee_on,regime,c2,t1,tq); rec.append((bool(np.any(fee_on)),out.copy())); return out
P.batch_payoff=bp
G=P.GRID_MW
first_post_w01=[]; sum_post=[]; L09_wake=[]; L05_wake=[]; prefee_L=[]
for s in range(40):
    rec.clear()
    P.simulate_market("net_l1","P_B",s,learner="leader",lparams={"lam":0.9,"prior":8.0})
    # leader at w2=0 throughout (never wakes) => P_B path == P_A path, so recorded payoffs are the counterfactuals on the w2=0 path
    pre=[r[1] for r in rec if not r[0]]; post=[r[1] for r in rec if r[0]]
    i01=1  # w=0.1
    first_post_w01.append([p[i01] for p in post[:3]])
    sum_post.append(sum(p[i01] for p in post))
    for lam,store in ((0.9,L09_wake),(0.5,L05_wake)):
        L=np.where(G>0,-8.0,0.0)
        for p in pre: L=lam*L+p
        if lam==0.9: prefee_L.append(L[i01])
        wk=None
        for b,p in enumerate(post):
            L=lam*L+p
            if G[np.flatnonzero(L>=L.max()-1e-12)[0]]>0: wk=b; break
        store.append(wk)
fp=np.array(first_post_w01)
print("n post batches",len(post))
print("first post batch payoff w=0.1: mean %.3f, share<0 %.2f"%(fp[:,0].mean(),(fp[:,0]<0).mean()))
print("2nd: mean %.3f share<0 %.2f; 3rd: mean %.3f share<0 %.2f"%(fp[:,1].mean(),(fp[:,1]<0).mean(),fp[:,2].mean(),(fp[:,2]<0).mean()))
print("sum post payoff w=0.1 mean %.3f, share>0 %.2f"%(np.mean(sum_post),np.mean(np.array(sum_post)>0)))
print("pre-fee L(0.1) at fee start (lam .9) mean %.3f"%np.mean(prefee_L))
print("lam .9 first wake batch (replay on w2=0 path):",L09_wake)
print("lam .5 first wake batch:",L05_wake)
