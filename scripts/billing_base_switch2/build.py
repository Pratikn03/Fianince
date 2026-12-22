"""Collapses the sampled blocks to one row per called contract and day. usage: build.py FIRST LAST OUT.pkl"""
import pickle, sys, os
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
F = ["pos", "two", "off", "two_t", "off_t", "gas", "writes", "save", "other"]
def main(first, last, out):
    rows, blocks, drop = defaultdict(lambda: [0] * (len(F) + 1)), defaultdict(int), defaultdict(int)
    for b, ts, xs in core.transactions(first, last):
        day = ts // 86400; blocks[day] += 1
        for x in xs:
            if not x["t"] or x["y"] != "CALL": drop["creation"] += 1; continue
            if x["n"] + x["z"] == 0 and not x["d"] and x["g"] == 21000: drop["plain transfer"] += 1; continue
            if x["e"] or x["r"]: drop["failed or reverted"] += 1; continue
            s = core.tx_stats(x); r = rows[(x["t"], day)]; r[0] += 1
            for i, f in enumerate(F): r[i + 1] += s[f]
            drop["used"] += 1
    pickle.dump(dict(rows={k: tuple(v) for k, v in rows.items()}, fields=["n"] + F, blocks=dict(blocks), counts=dict(drop)), open(out, "wb"))
    print(dict(drop), len(rows), len(blocks))
if __name__ == "__main__": main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
