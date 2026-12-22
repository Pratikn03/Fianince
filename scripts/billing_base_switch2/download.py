"""Sampled Ethereum blocks: storage writes per transaction, from a public archive node (no key, no account).
One block is drawn at random from every run of STRIDE blocks (fixed seed), so the sample does not depend on outcomes.
usage: download.py FIRST LAST WORKERS     (block numbers, LAST excluded)   Resumable; files hold 50 sampled blocks each."""
import gzip, json, os, random, sys, time, urllib.request, urllib.error
from concurrent.futures import ThreadPoolExecutor
OUT = "/Users/pratik_n/Downloads/Machine_Markets_Local_Backups/power_events/eth"
URL, STRIDE, SEED = "https://eth.drpc.org", 100, 20191208
# Records, per transaction: every SSTORE (storage owner, slot, value before, value written), whether any call reverted or
# failed, contracts that emitted a token Transfer log, counts of the other opcodes repriced by the same fork.
TRACER = """{d:[],k:{},r:0,s:0,b:0,h:0,step:function(l,db){var o=l.op.toNumber();
if(o==0x54){this.s++}else if(o==0x55){var a=l.contract.getAddress();var s=l.stack.peek(0).toString(16);while(s.length<64)s='0'+s;
this.d.push([toHex(a),s,toHex(db.getState(a,toWord('0x'+s))),l.stack.peek(1).toString(16)])}
else if(o==0xa3||o==0xa4){if(l.stack.peek(2).toString(16)=='ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef')this.k[toHex(l.contract.getAddress())]=1}
else if(o==0xfd){this.r=1}else if(o==0x31){this.b++}else if(o==0x3f){this.h++}},
fault:function(){this.r=1},
result:function(c,db){var z=0,n=0;for(var i=0;i<c.input.length;i++){if(c.input[i]==0)z++;else n++}
return {d:this.d,k:Object.keys(this.k),r:this.r,s:this.s,b:this.b,h:this.h,f:toHex(c.from),t:c.to?toHex(c.to):'',g:c.gasUsed,p:c.gasPrice?c.gasPrice.toString(10):'',e:c.error?1:0,y:c.type,z:z,n:n}}}"""

def call(payload):
    for k in range(12):
        try:
            rq = urllib.request.Request(URL, json.dumps(payload).encode(),
                 {"content-type": "application/json", "User-Agent": "Mozilla/5.0 (research script)"})
            return json.loads(urllib.request.urlopen(rq, timeout=120).read())
        except (urllib.error.URLError, TimeoutError, ConnectionError, json.JSONDecodeError):
            time.sleep(min(60, 2 ** k))
    return None

def stamp(b):
    while True:
        h = call({"jsonrpc": "2.0", "id": 1, "method": "eth_getBlockByNumber", "params": [hex(b), False]})
        if h and h.get("result"): return int(h["result"]["timestamp"], 16)
        time.sleep(5)

def block(b, ts):
    """ts is interpolated between the chunk's first and last block (about 18 hours apart), to save the public node a request."""
    err = None
    for k in range(8):
        t = call({"jsonrpc": "2.0", "id": 1, "method": "debug_traceBlockByNumber",
                  "params": [hex(b), {"tracer": TRACER, "timeout": "60s"}]})
        if t and t.get("result") is not None:
            txs = [x.get("result") for x in t["result"]]
            if all(x is not None for x in txs):
                return {"b": b, "ts": ts, "x": txs}
        err = str((t or {}).get("error") or "short")[:200]
        time.sleep(2 + 3 * k)
    return {"b": b, "fail": err}

def main(first, last, workers):
    picks = [random.Random(SEED * 1000003 + s).randrange(STRIDE) + s * STRIDE for s in range(first // STRIDE, last // STRIDE)]
    chunks = [picks[i:i + 50] for i in range(0, len(picks), 50)]
    for c in chunks:
        p = f"{OUT}/{c[0] // STRIDE * STRIDE}.jsonl.gz"
        if os.path.exists(p):
            continue
        t0, t1 = stamp(c[0]), stamp(c[-1])
        when = [int(t0 + (t1 - t0) * (b - c[0]) / max(1, c[-1] - c[0])) for b in c]
        with ThreadPoolExecutor(workers) as ex:
            rows = list(ex.map(block, c, when))
        bad = [r for r in rows if "fail" in r]
        with gzip.open(p + ".part", "wt") as f:
            for r in rows:
                f.write(json.dumps(r, separators=(",", ":")) + "\n")
        os.rename(p + ".part", p)
        print(time.strftime("%H:%M:%S"), c[0], len(rows), "failed", len(bad), bad[0]["fail"] if bad else "", flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
