"""Second implementation of the primary slope: own table reader (word splitting, no shared code) and an EM algorithm for the
censored regression. usage: second.py RESULTS.json"""
import json, sys
import numpy as np
from scipy.special import log_ndtr
DOCS = "/Users/pratik_n/Downloads/Machine_Markets_Local_Backups/power_events/docs/"
KINDS = {"INTERFACE", "AGGREGATE", "EHVAGG", "HUB", "ZONE"}

def table(lines, start, year_index):
    """Rows of the year_index-th block after `start`: {'A>B': (MW, profit)}."""
    block, rows = 0, {}
    for l in lines[start:]:
        w = l.replace("(", " (").split()
        if l.strip().startswith("PJM total"):
            block += 1
            if block > year_index: return rows
            continue
        if block != year_index or l.strip().startswith("Top ten") or l.count("$") != 3: continue
        d = [i for i, t in enumerate(w) if "$" in t][0]
        prof = [t for t in w if "$" in t][-1]
        v = int("".join(ch for ch in prof if ch.isdigit())) * (-1 if "(" in prof else 1)
        mw, names = int(w[d - 1].replace(",", "")), w[: d - 2]            # w[d-2] is the sink's kind
        cut = max(i for i in range(1, len(names) - 1) if names[i] in KINDS)
        rows[" ".join(names[:cut]) + ">" + " ".join(names[cut + 1:])] = (mw, v)

def em(X, y, seen):
    b, s = np.linalg.lstsq(X, y, rcond=None)[0], 1.0
    for _ in range(200000):
        mu = X @ b; a = (y - mu) / s
        h = np.exp(-a * a / 2 - .5 * np.log(2 * np.pi) - log_ndtr(a))     # inverse Mills ratio
        e = np.where(seen, y, mu - s * h); v = np.where(seen, 0, s * s * (1 - a * h - h * h))
        nb = np.linalg.lstsq(X, e, rcond=None)[0]; ns = np.sqrt((((e - X @ nb) ** 2) + v).mean())
        done = abs(nb - b).max() + abs(ns - s) < 1e-11; b, s = nb, ns
        if done: break
    return b[0]

pre = open(DOCS + "2020q3-som-pjm-sec3.txt", errors="replace").read().split("\n")
post = open(DOCS + "2021q3-som-pjm-sec3.txt", errors="replace").read().split("\n")
after = table(post, [i for i, l in enumerate(post) if "Cleared up to congestion bids by top 10" in l and "Table" in l][0], 1)
low = min(v[0] for v in after.values())
m, y, seen, cls = [], [], [], []
for j, c in enumerate(("import", "export", "wheel", "internal")):
    s = [i for i, l in enumerate(pre) if f"Cleared up to congestion {c} bids by top 10" in l][0]
    for k, (mw, p) in table(pre, s, 1).items():
        if any(t in k for t in ("NORTHWEST", "SOUTH", "NIPSCO")): continue
        m.append(np.clip(p / mw, -.5, 1.5)); y.append(np.log(after.get(k, (low,))[0] / mw)); seen.append(k in after); cls.append(j)
cls = np.array(cls); X = np.column_stack([m] + [cls == j for j in np.unique(cls)]).astype(float)
b = em(X, np.array(y), np.array(seen)); r = json.load(open(sys.argv[1])); one = r["primary"]["slope"]
print(len(y), sum(seen), b, one, "agree" if abs(b - one) < 1e-3 else "DISAGREE")
r["second_implementation"] = dict(slope=float(b), difference=float(b - one), n=len(y), observed=int(sum(seen)))
json.dump(r, open(sys.argv[1], "w"), indent=1)
