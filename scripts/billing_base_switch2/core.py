"""Storage writes in one Ethereum transaction: net position per slot, gross (old) and net (EIP-2200) gas."""
import glob, gzip, json, os
OUT = "/Users/pratik_n/Downloads/Machine_Markets_Local_Backups/power_events/eth"
FORK = 9_069_000

def slots(writes):
    """{(owner, slot): [(current, written), ...]} in order; values as integers. The node's "value before" is the value at the start
    of the TRANSACTION for every write, not the current one (AMENDMENTS.md, 1), so current values are chained from the writes."""
    d = {}
    for a, s, start, new in writes:
        w = d.setdefault((a, s), []); w.append((w[-1][1] if w else int(start, 16), int(new, 16) if new else 0))
    return d

def old_gas(w):
    """Gross rule: every write pays on its own. Returns (gas, refund)."""
    g = r = 0
    for cur, new in w:
        g += 20000 if cur == 0 and new != 0 else 5000
        r += 15000 if cur != 0 and new == 0 else 0
    return g, r

def new_gas(w):
    """Net rule, EIP-2200: pays on the change from the value at the start of the transaction."""
    o, g, r = w[0][0], 0, 0
    for cur, new in w:
        if cur == new: g += 800; continue
        if o == cur:
            if o == 0: g += 20000
            else:
                g += 5000; r += 15000 if new == 0 else 0
        else:
            g += 800
            if o != 0:
                if cur == 0: r -= 15000
                if new == 0: r += 15000
            if o == new: r += 19200 if o == 0 else 4200
    return g, r

def tx_stats(x):
    """Per transaction: positions (slots whose value changed), touched twice or more, exactly offset, and the saving in gas
    from netting and from the other repricings of the same fork, as shares of the gas paid under the old rule."""
    pos = two = off = go = ro = gn = rn = 0
    owners = set(x["k"]); two_t = off_t = 0
    for (a, _), w in slots(x["d"]).items():
        n = sum(c != v for c, v in w)
        z = w[-1][1] == w[0][0]
        pos += n >= 1; two += n >= 2; off += n >= 2 and z
        if a in owners: two_t += n >= 2; off_t += n >= 2 and z
        g, r = old_gas(w); go += g; ro += r
        g, r = new_gas(w); gn += g; rn += r
    paid = x["g"]
    gross = paid + ro if ro <= paid else 2 * paid          # gas before refund; the refund is capped at half
    g2 = gross - go + gn
    after = g2 - min(max(rn, 0), g2 // 2)
    other = 52 * x["n"] - 600 * x["s"] - 300 * (x["b"] + x["h"])
    return dict(pos=pos, two=two, off=off, two_t=two_t, off_t=off_t, gas=paid, writes=len(x["d"]), save=paid - after, other=other)

def transactions(first=0, last=10 ** 9):
    """Yields (block, timestamp, transaction) for sampled blocks in [first, last)."""
    for p in sorted(glob.glob(OUT + "/*.jsonl.gz"), key=lambda p: int(os.path.basename(p).split(".")[0])):
        if not first - 5000 <= int(os.path.basename(p).split(".")[0]) < last: continue
        for l in gzip.open(p, "rt"):
            b = json.loads(l)
            if "x" in b and first <= b["b"] < last:
                yield b["b"], b["ts"], b["x"]
