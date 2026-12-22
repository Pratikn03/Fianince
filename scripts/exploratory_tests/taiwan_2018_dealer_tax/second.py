"""Independent recomputation of the primary number from the raw files, standard library only. Written after the run."""
import gzip
import json
import math
from pathlib import Path

root = Path.home() / "Downloads/Machine_Markets_Local_Backups/taiwan_2018_dealers/T86"
files = [p for p in sorted(root.glob("*.json.gz")) if p.name[:8] <= "20181228"]
pre = [p for p in files if p.name[:8] < "20180428"][-60:]
post = [p for p in files if p.name[:8] > "20180427"][:60]


def ratio(ps):
    m = g = 0
    for p in ps:
        j = json.loads(gzip.decompress(p.read_bytes()))
        i = j["fields"].index("自營商買進股數(自行買賣)")
        for r in j["data"]:
            c = r[0].strip()
            if len(c) == 4 and c.isdigit() and "1000" <= c <= "9999" and not c.startswith("91"):
                b, s = (int(r[k].replace(",", "")) for k in (i, i + 1))
                m, g = m + b + s - abs(b - s), g + b + s
    return m / g


a, b = ratio(pre), ratio(post)
print(pre[0].name[:8], pre[-1].name[:8], post[0].name[:8], post[-1].name[:8], a, b, math.log(b / a))
