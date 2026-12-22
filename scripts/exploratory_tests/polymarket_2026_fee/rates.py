"""Taker coefficient read from on-chain receipts. Usage: rates.py pre|post"""
import collections, json, statistics, sys, hashlib
import requests
from common import *
from cats import CATS, category
RPCS=["https://polygon-bor-rpc.publicnode.com","https://polygon.drpc.org"]
def rc(tx):
    for u in RPCS:
        try:
            r=requests.post(u,json=dict(jsonrpc="2.0",id=1,method="eth_getTransactionReceipt",params=[tx]),timeout=40).json().get("result")
            if r: return r
        except Exception: pass
def rate(tx,p,size):
    r=rc(tx); best=[]
    if not r: return None
    for l in r["logs"]:
        d=l["data"][2:]; w=[int(d[i:i+64],16) for i in range(0,len(d)-63,64)]
        if len(l["topics"])==4 and len(w)>=5:
            for i in range(len(w)-2):
                A,B,F=w[i],w[i+1],w[i+2]
                if 0<A<1e14 and 0<B<1e14 and 0<=F<min(A,B):
                    s,u=max(A,B),min(A,B);q=u/s
                    if abs(s/1e6-size)<0.02*size+0.02 and .02<q<.98: best.append(F/(s*q*(1-q)))
    return max(best) if best else None
W={"pre":[("2026-10-24","2026-10-26","2026-10-29"),("2026-11-07","2026-11-09","2026-11-16")],"post":[("2026-11-21","2026-11-23","2026-11-30")]}[sys.argv[1]]
for s,a,b in W:
    M=jload(f"{DATA}/meta/{s}.json.gz");by=collections.defaultdict(list)
    for r in M:
        if r["volumeNum"] and r["endDate"] and a<=r["endDate"][:10]<b and r["volumeNum"]>500: by[category(r["feeType"],r["slug"],r["tags"])].append(r)
    for k in CATS:
        X=sorted(by[k],key=lambda r:hashlib.sha256(r["conditionId"].encode()).hexdigest())[:25];out=[]
        for r in X:
            if len(out)>=6: break
            t=[q for q in get("https://data-api.polymarket.com/v2/trades",dict(condition=r["conditionId"],limit=200))["data"] if .15<q["price"]<.85 and q["size"]>5 and t0(a)<=q["timestamp"]<t0(b)]
            for q in t[:1]:
                z=rate(q["transaction_hash"],q["price"],q["size"])
                if z is not None: out.append(round(z,3))
        print(s,k,out,flush=True)
