"""Metadata for pre-event days that lie between the first set of windows (ends 9 Oct 2026)."""
import concurrent.futures as cf, gzip, json
from common import *
from meta import chunk
for s,n in (("2026-07-25",7),("2026-08-11",4),("2026-08-25",4),("2026-09-08",4),("2026-09-22",4),("2026-10-06",4)):
    a=t0(s); assert a+n*D < EVENT-30*D
    with cf.ThreadPoolExecutor(12) as ex: rows=[r for c in ex.map(chunk,range(a,a+n*D,D//4)) for r in c]
    json.dump(rows,gzip.open(f"{DATA}/meta/fill_{s}.json.gz","wt")); print(s,len(rows),flush=True)
