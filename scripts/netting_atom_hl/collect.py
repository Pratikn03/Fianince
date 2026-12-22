"""Download public fills for multi-account firms (see PLAN.md). Resumable; raw data stay outside the repository.
Usage: python collect.py OUT_DIR"""
import gzip, json, random, sys, time, urllib.request
from pathlib import Path
OUT = Path(sys.argv[1]); OUT.mkdir(parents=True, exist_ok=True)
SEED, WANT, MAX_WALK, DAY = 20261221, 60, 1500, 86_400_000
class Weight:                       # the API allows 1200 weight per minute per address; stay below it
    def __init__(s, per_min=1000): s.r, s.t, s.b = per_min / 60, time.time(), 200.0
    def use(s, w):
        while True:
            n = time.time(); s.b = min(400.0, s.b + (n - s.t) * s.r); s.t = n
            if s.b >= w: s.b -= w; return
            time.sleep((w - s.b) / s.r)
W = Weight()
def post(p, w):
    for k in range(8):
        W.use(w)
        try:
            q = urllib.request.Request("https://api.hyperliquid.xyz/info", json.dumps(p).encode(), {"Content-Type": "application/json"})
            return json.loads(urllib.request.urlopen(q, timeout=40).read())
        except Exception as e:
            time.sleep(min(60, 5 * 2 ** k)); err = e
    raise RuntimeError(err)
meta = OUT / "meta.json"
if meta.exists(): M = json.loads(meta.read_text())
else:
    rows = json.loads(urllib.request.urlopen(urllib.request.Request("https://stats-data.hyperliquid.xyz/Mainnet/leaderboard", headers={"User-Agent": "Mozilla/5.0"}), timeout=120).read())["leaderboardRows"]
    fr = sorted(r["ethAddress"] for r in rows if float(dict(r["windowPerformances"])["month"]["vlm"]) >= 1e6)
    random.Random(SEED).shuffle(fr)
    end = int(time.time() * 1000) // DAY * DAY
    M = {"frame": len(fr), "leaderboard": len(rows), "order": fr[:MAX_WALK], "end": end, "start": end - 7 * DAY}
    meta.write_text(json.dumps(M))
print("frame", M["frame"], "of", M["leaderboard"], flush=True)
st_f = OUT / "state.json"; S = json.loads(st_f.read_text()) if st_f.exists() else {"i": 0, "kept": [], "few_pods": 0, "no_fill": 0}
def pull(a):
    t, got, seen, pages = M["start"], [], set(), 0
    while True:
        r = post({"type": "userFillsByTime", "user": a, "startTime": t, "endTime": M["end"] - 1}, 20)
        W.b -= len(r) / 20; pages += 1
        new = [f for f in r if (f["tid"], f["oid"]) not in seen]
        seen.update((f["tid"], f["oid"]) for f in new)
        got += [[f["time"], f["coin"], f["side"], f["sz"], f["px"], f["tid"]] for f in new]
        if len(r) < 2000 or not new or pages >= 12: return got, pages
        t = max(f["time"] for f in r)
while S["i"] < len(M["order"]) and len(S["kept"]) < WANT:
    a = M["order"][S["i"]]
    subs = post({"type": "subAccounts", "user": a}, 20) or []
    pods = [a] + [s["subAccountUser"] for s in subs if "subAccountUser" in s]
    if len(pods) < 3: S["few_pods"] += 1
    else:
        data = {}
        for p in pods:
            f, pages = pull(p); data[p] = {"fills": f, "pages": pages}
        if any(d["fills"] for d in data.values()):
            with gzip.open(OUT / f"firm_{len(S['kept']):03d}.json.gz", "wt") as h: json.dump(data, h)
            S["kept"].append(a); print(len(S["kept"]), "walked", S["i"] + 1, "pods", len(pods), "fills", sum(len(d["fills"]) for d in data.values()), flush=True)
        else: S["no_fill"] += 1
    S["i"] += 1; st_f.write_text(json.dumps(S))
print("DONE", len(S["kept"]), "walked", S["i"], "few_pods", S["few_pods"], "no_fill", S["no_fill"], flush=True)
