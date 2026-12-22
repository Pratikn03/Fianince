"""Second implementation, straight from the sampled blocks and without core.py, build.py or analyze.py.
usage: second.py RESULTS.json"""
import collections, gzip, json, math, os, sys
import numpy as np
D = "/Users/pratik_n/Downloads/Machine_Markets_Local_Backups/power_events/eth"; T0 = 1575763200; S = 60 * 86400; FORK = 9069000
V = lambda h: int(h[2:] if h.startswith("0x") else h or "0", 16)

def cost(o, seq, net):
    """Gas less refund counter of one slot, by a state machine over successive values."""
    g = r = 0; cur = o
    for v in seq:
        if not net:
            if not cur and v: g += 20000
            else: g += 5000
            if cur and not v: r += 15000
        elif v == cur: g += 800
        elif cur == o: g += 5000 if o else 20000; r += 15000 * (bool(o) and not v)
        else:
            g += 800; r += 15000 * bool(o) * ((not v) - (not cur))
            if v == o: r += 4200 if o else 19200
        cur = v
    return g, r

unit = collections.defaultdict(lambda: [0, 0]); per = collections.defaultdict(lambda: np.zeros(7)); nb = [0, 0]   # n0 n1 n2 save gas other in benefit
for f in os.listdir(D):
    if not f.endswith(".gz") or int(f.split(".")[0]) < 8_300_000: continue
    for line in gzip.open(os.path.join(D, f)):
        b = json.loads(line)
        if "x" not in b: continue
        # days, not seconds: the rule fell 25 minutes after midnight and that day's earlier blocks are left out
        day = b["ts"] // 86400 - T0 // 86400
        if day == 0 and b["b"] < FORK: continue
        w = 0 if -120 <= day < -60 else 1 if -60 <= day < 0 else 2 if 0 <= day < 60 else None
        if w is None: continue
        if w: nb[w - 1] += 1
        for x in b["x"]:
            if x["y"] != "CALL" or not x["t"] or x["e"] or x["r"]: continue
            if not x["d"] and x["n"] + x["z"] == 0 and x["g"] == 21000: continue
            hist = collections.OrderedDict()
            for a, k, old, new in x["d"]: hist.setdefault(a + k, [V(old)]).append(V(new))
            G = [0, 0, 0, 0]
            for h in hist.values():
                moves = sum(p != q for p, q in zip(h, h[1:]))
                if w and moves > 1: u = unit[x['t'], day]; u[1] += 1; u[0] += h[0] == h[-1]
                if not w:
                    a, c = cost(h[0], h[1:], False), cost(h[0], h[1:], True); G = [G[0] + a[0], G[1] + a[1], G[2] + c[0], G[3] + c[1]]
            p = per[x["t"]]; p[w] += 1
            if not w:
                full = min(x["g"] + G[1], 2 * x["g"]); new = full - G[0] + G[2]
                p[3] += x["g"] - (new - min(max(G[3], 0), new // 2)); p[4] += x["g"]; p[5] += 52 * x["n"] - 600 * x["s"] - 300 * (x["b"] + x["h"])
m = [np.mean([p / q for (_, t), (p, q) in unit.items() if (t >= 0) == k]) for k in (False, True)]; lr = math.log(m[1] / m[0])
a = np.array([p for p in per.values() if p[0] >= 5 and p[1] >= 3]); B, P = a[:, 1] / nb[0], a[:, 2] / nb[1]; y = 2 * (P - B) / (P + B)
o = np.clip(a[:, 5] / a[:, 4], -1, 1); res = lambda v: v - np.polyval(np.polyfit(o, v, 1), o); b = res(a[:, 3] / a[:, 4])
slope = (b @ res(y)) / (b @ b)                                                       # partialling out the other repricings
r = json.load(open(sys.argv[1])); one = r["A_share"]["log_ratio"], r["B_growth"]["slope"]
print(lr, one[0], slope, one[1], len(a), "agree" if abs(lr - one[0]) < 1e-6 and abs(slope - one[1]) < 1e-6 else "DISAGREE")
r["second_implementation"] = dict(log_ratio=lr, slope=float(slope), n=len(a), differences=[lr - one[0], float(slope - one[1])])
json.dump(r, open(sys.argv[1], "w"), indent=1)
