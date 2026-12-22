"""Parse Zhengzhou daily quote files into quotes.csv (date, contract, volume, open interest)."""

import csv
import pathlib
import re
import sys

from params import text

src, out = pathlib.Path(sys.argv[1]), sys.argv[2]
with open(out, "w", newline="") as fo:
    w = csv.writer(fo)
    w.writerow(["date", "c", "vol", "oi"])
    for f in sorted(src.glob("*.txt")):
        iv = io = None
        for line in text(f.read_bytes()).splitlines():
            c = [x.strip() for x in line.split("|")]
            if any(x.startswith("成交量") for x in c) and any(x.startswith("空盘量") or x.startswith("持仓量") for x in c):
                iv = next(i for i, x in enumerate(c) if x.startswith("成交量"))
                io = next(i for i, x in enumerate(c) if x.startswith("空盘量") or x.startswith("持仓量"))
                continue
            if iv is None or not re.fullmatch(r"[A-Z]{2}\d{3}", c[0]):
                continue
            w.writerow([f.stem, c[0], float(c[iv].replace(",", "")), float(c[io].replace(",", ""))])
