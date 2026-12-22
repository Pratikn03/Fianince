"""Secondary, descriptive: four cuts of the index-futures close-today fee (CFFEX), index futures against bond futures.

python cffex.py mde PREDIR OUT   (2016 only)
python cffex.py main PREDIR POSTDIR OUT
"""

import json
import pathlib
import sys
import zipfile

import numpy as np
import pandas as pd

# close-today fee in units of 0.23 bp: before, after (published multipliers); 7 Sep 2015 and 20 Mar 2023 are left out (glimpsed),
# 26 Aug 2015 too because the next change falls inside its window. Round trip = opening fee (1) + close-today fee.
EVENTS = {"2017-02-17": (100, 40), "2017-09-18": (40, 30), "2018-12-03": (30, 20), "2019-04-22": (20, 15)}
IDX, BOND, PRE, POST = ("IF", "IH", "IC"), ("T", "TF"), (-23, -4), (1, 20)


def series(dirs):
    rows = []
    for z in sorted(x for d in dirs for x in pathlib.Path(d).glob("*.zip")):
        with zipfile.ZipFile(z) as f:
            for n in f.namelist():
                if not n.endswith("_1.csv"):
                    continue
                for line in f.read(n).decode("gb18030", "ignore").splitlines():
                    c = [x.strip() for x in line.split(",")]
                    p = c[0].rstrip("0123456789")
                    if p in IDX + BOND and len(c[0]) > len(p) and c[4]:
                        rows.append((pathlib.Path(n).name[:8], p, float(c[4]), float(c[6] or 0)))
    d = pd.DataFrame(rows, columns=["date", "p", "v", "oi"])
    d["date"] = pd.to_datetime(d.date)
    g = d.groupby(["date", "p"]).sum().unstack("p")
    y = np.log(g["v"] + 1) - np.log(g["oi"].shift(1) + 1)
    return y[list(IDX)].mean(axis=1) - y[list(BOND)].mean(axis=1)


def did(s, i):
    return s.iloc[i + POST[0] : i + POST[1] + 1].mean() - s.iloc[i + PRE[0] : i + PRE[1] + 1].mean()


def noise(pre):
    s = series([pre])
    return np.array([did(s, i) for i in range(23, len(s) - 20)])


if __name__ == "__main__":
    x = np.array([np.log((1 + b) / (1 + a)) for a, b in EVENTS.values()])
    z = noise(sys.argv[2])
    sd = float(np.sqrt((z**2).mean()))
    r = dict(placebo_windows=len(z), rms_did=sd, x=x.tolist(), se_slope=float(sd / np.sqrt((x**2).sum())))
    r["mde80_slope"] = 2.8 * r["se_slope"]
    if sys.argv[1] == "main":
        ev = {}
        for (d, _), xi in zip(EVENTS.items(), x, strict=True):
            m = pd.Timestamp(d)
            s = series([sys.argv[2], sys.argv[3]])
            s = s[(s.index >= m - pd.Timedelta(days=75)) & (s.index <= m + pd.Timedelta(days=60))]
            i = s.index.get_loc(m)
            ev[d] = dict(
                x=float(xi), did=float(did(s, i)), p_placebo=float((1 + (np.abs(z) >= abs(did(s, i))).sum()) / (len(z) + 1))
            )
        dd = np.array([e["did"] for e in ev.values()])
        r |= dict(events=ev, slope=float(x @ dd / (x @ x)), t=float(x @ dd / (x @ x) / r["se_slope"]))
    out = pathlib.Path(sys.argv[-1])
    (out / f"cffex_{sys.argv[1]}.json").write_text(json.dumps(r, indent=1))
    print(json.dumps(r, indent=1))
