"""Independent second implementation of the primary estimate: standard library only, straight from the raw files, written
as one least-squares problem solved by Gram-Schmidt. usage: python -I second.py RAWDIR [RESULTS.json]"""
import gzip
import json
import math
import pathlib
import sys

RAW = pathlib.Path(sys.argv[1])
N, START, EVENT, END = 120, 20150601, 20170428, 20181228


def val(t):
    return int(t.replace(",", ""))


def when(t):
    a, b, c = t.split("/")
    return (int(a) + 1911) * 10000 + int(b) * 100 + int(c)


index = {}
for p in (RAW / "IDX").iterdir():
    for t, o, h, lo, c in json.loads(gzip.decompress(p.read_bytes()))["data"]:
        o, h, lo, c = (float(q.replace(",", "")) for q in (o, h, lo, c))
        move = 1e4 * math.log(c / o)
        index[when(t)] = (move, abs(move), 1e4 * math.log(h / lo))
margin = {}
for p in (RAW / "TWTB4U").iterdir():
    d = int(p.name[:8])
    if not START <= d <= END:
        continue
    j = json.loads(gzip.decompress(p.read_bytes()))
    if j["stat"] != "OK" or not j["tables"][0]["data"]:
        continue
    buy = sell = 0
    for row in j["tables"][1]["data"]:
        if row[0][:2] not in ("00", "91"):
            buy, sell = buy + val(row[4]), sell + val(row[5])
    margin[d] = 1e4 * (sell - buy) / buy
days = sorted(margin)
pre = [d for d in days if d < EVENT]


def dot(a, b):
    return math.fsum(p * q for p, q in zip(a, b))


cols = [[1.0] * len(pre)] + [[index[d][k] for d in pre] for k in range(3)]
target = [margin[d] for d in pre]
basis, tri = [], []
for c in cols:
    v, row = c[:], []
    for _ in range(2):
        part = [dot(v, e) for e in basis]
        v = [x - math.fsum(p * e[i] for p, e in zip(part, basis)) for i, x in enumerate(v)]
        row = [p + q for p, q in zip(part, row)] if row else part
    size = math.sqrt(dot(v, v))
    basis.append([x / size for x in v])
    tri.append([*row, size])
proj = [dot(target, e) for e in basis]
beta = [0.0] * 4
for i in reversed(range(4)):
    beta[i] = (proj[i] - sum(tri[m][i] * beta[m] for m in range(i + 1, 4))) / tri[i][i]


def adj(d):
    return margin[d] - sum(b * x for b, x in zip(beta[1:], index[d]))


k = days.index(EVENT)
est = math.fsum(adj(d) for d in days[k:k + N]) / N - math.fsum(adj(d) for d in days[k - N:k]) / N
print("second implementation: days", len(days), "estimate bp", repr(est))
if len(sys.argv) > 2:
    first = json.load(open(sys.argv[2]))["primary"]["est"]
    print("first implementation:", first, "difference", est - first)
    assert abs(est - first) < 1e-6
