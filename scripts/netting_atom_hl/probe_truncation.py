"""Find pods cut off by the API's fill limit that the in-window count misses (AMENDMENTS.md, A1).
Usage: python probe_truncation.py DATA_DIR   -> writes DATA_DIR/truncation.json {pod: cut-off time or null}. Resumable."""
import glob, gzip, json, sys, time, urllib.request
from pathlib import Path
D = Path(sys.argv[1]); M = json.loads((D / "meta.json").read_text()); out = D / "truncation.json"
R = json.loads(out.read_text()) if out.exists() else {}
def fills(a, t0, t1):
    for k in range(8):
        try:
            time.sleep(1.3); p = {"type": "userFillsByTime", "user": a, "startTime": t0, "endTime": t1}
            q = urllib.request.Request("https://api.hyperliquid.xyz/info", json.dumps(p).encode(), {"Content-Type": "application/json"})
            r = json.loads(urllib.request.urlopen(q, timeout=40).read()); time.sleep(len(r) / 20 / 16); return r
        except Exception as e: err = e; time.sleep(min(60, 5 * 2 ** k))
    raise RuntimeError(err)
for f in sorted(glob.glob(str(D / "firm_*.json.gz"))):
    for a, d in json.load(gzip.open(f)).items():
        if d["pages"] >= 12: print("page limit", f[-11:-8], len(d["fills"]), flush=True)
        if a in R: continue
        if fills(a, 0, M["start"] - 1): R[a] = None; continue
        n, first, t, seen = 0, None, M["start"], set()
        while n < 9000:
            r = fills(a, t, int(time.time() * 1000)); new = [x for x in r if (x["tid"], x["oid"]) not in seen]
            seen.update((x["tid"], x["oid"]) for x in new); n += len(new)
            if new and first is None: first = min(x["time"] for x in new)
            if len(r) < 2000 or not new: break
            t = max(x["time"] for x in r)
        # the download came earlier than this probe, so its first fill, where there is one, is the cut-off that applies
        R[a] = (min(x[0] for x in d["fills"]) if d["fills"] else first) if n >= 9000 else None
        if R[a]: print("cut off", f[-11:-8], "in-window fills", len(d["fills"]), "served", n, "from hour", round((R[a] - M["start"]) / 3.6e6, 1), flush=True)
    out.write_text(json.dumps(R))
print("PROBE DONE", len(R), "pods", sum(v is not None for v in R.values()), "cut off", flush=True)
