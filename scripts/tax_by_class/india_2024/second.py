"""Independent second implementation of the primary estimate: standard library only, from the raw files, dates written out.
usage: python -I second.py NSEDIR"""
import csv
import math
import pathlib
import statistics
import sys

vol = {}
for path in sorted(pathlib.Path(sys.argv[1], "pv").glob("2024*.csv")):
    rows = {r[0].strip().upper(): r[1:13] for r in csv.reader(path.open(encoding="latin-1")) if r}
    if "PRO" in rows and "TOTAL" in rows:
        vol[path.stem] = {k: [float(v or 0) for v in rows[k]] for k in ("PRO", "TOTAL")}
days = sorted(vol)
stock = [sum(vol[d]["TOTAL"][2:4]) for d in days]
full = [d for i, d in enumerate(days) if stock[i] >= 0.2 * statistics.median(stock[max(0, i - 20) : i + 21])]
after = [d for d in full if "20241001" <= d <= "20241113"]
before = [d for d in full if d < "20241001"][-len(after) :]


def odds(d, cols):
    p = sum(vol[d]["PRO"][c] for c in cols)
    return p / (sum(vol[d]["TOTAL"][c] for c in cols) - p)


def contrast(d):
    index = odds(d, (0, 1)) / odds(d, (4, 5, 6, 7))
    single = odds(d, (2, 3)) / odds(d, (8, 9, 10, 11))
    return math.log(index * single) / 2


est = math.fsum(map(contrast, after)) / len(after) - math.fsum(map(contrast, before)) / len(before)
print("days", len(before), before[0], before[-1], len(after), after[0], after[-1], "D =", repr(est))
