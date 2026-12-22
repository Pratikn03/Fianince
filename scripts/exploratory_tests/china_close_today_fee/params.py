"""Parse Zhengzhou daily settlement-parameter files (fees only, no trading outcome) into fees.csv."""

import csv
import pathlib
import re
import sys


def num(s):
    s = s.strip().replace(",", "").replace("±", "").replace("%", "")
    try:
        return float(s)
    except ValueError:
        return None


def text(b):
    for e in ("utf-8", "gb18030"):
        try:
            return b.decode(e)
        except UnicodeDecodeError:
            pass
    return b.decode("utf-8", "ignore")


def pick(h, *keys):
    for i, x in enumerate(h):
        if all(k in x for k in keys):
            return i
    return None


def main(src, out):
    heads = {}
    with open(out, "w", newline="") as fo:
        w = csv.writer(fo)
        w.writerow(["date", "c", "settle", "margin", "limit", "fee", "mode", "ct", "poslim", "tradelim"])
        for f in sorted(src.glob("*.txt")):
            h = None
            for line in text(f.read_bytes()).splitlines():
                c = [x.strip() for x in line.split("|")]
                if c[0] in ("合约代码", "品种月份"):
                    h = c
                    heads.setdefault("|".join(h), []).append(f.stem)
                    ix = {
                        "margin": pick(h, "保证金"),
                        "limit": pick(h, "涨跌停"),
                        "fee": next(i for i, x in enumerate(h) if x.startswith("交易手续费")),
                        "mode": pick(h, "收取方式"),
                        "ct": pick(h, "平今"),
                        "pos": pick(h, "持仓限额"),
                        "tr": pick(h, "交易限额"),
                    }
                    continue
                if h is None or not re.fullmatch(r"[A-Z]{2}\d{3}", c[0]):
                    continue

                def g(k, c=c, ix=ix):
                    return "" if ix[k] is None or ix[k] >= len(c) else c[ix[k]]

                w.writerow(
                    [
                        f.stem,
                        c[0],
                        num(c[1]),
                        num(g("margin")),
                        num(g("limit")),
                        num(g("fee")),
                        g("mode"),
                        num(g("ct")),
                        g("pos"),
                        g("tr"),
                    ]
                )
    for k, v in heads.items():
        print(v[0], v[-1], len(v), k)


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]), sys.argv[2])
