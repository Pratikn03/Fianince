"""Windows, categories, dose and download helpers. Raw data stay outside the repository."""
import datetime as dt
import gzip
import json
import os
import pickle
import threading
import time

import requests

D = 86400
DATA = os.path.expanduser("~/Downloads/Machine_Markets_Local_Backups/test_polymarket_nov2026")
EVENT = int(dt.datetime(2026, 11, 20, 23, 59, tzinfo=dt.timezone.utc).timestamp())
STARTS = ["2026-08-01", "2026-08-15", "2026-08-29", "2026-09-12", "2026-09-26", "2026-10-10", "2026-10-24", "2026-11-07", "2026-11-21"]
LEN = 10 * D


def t0(s):
    return int(dt.datetime.fromisoformat(s + "T00:00:00+00:00").timestamp())


def jload(f):
    with (gzip.open(f, "rt") if f.endswith(".gz") else open(f)) as g:
        return json.load(g)


def pload(f):
    with open(f, "rb") as g:
        return pickle.load(g)


def psave(x, f):
    with open(f, "wb") as g:
        pickle.dump(x, g)


def iso(t):
    return dt.datetime.fromtimestamp(t, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


_loc, _lock, _next, RATE, COUNT = threading.local(), threading.Lock(), [0.0], 20.0, [0]


def get(url, params):
    if not hasattr(_loc, "s"):
        _loc.s = requests.Session()
        _loc.s.headers["User-Agent"] = "research-client/1.0"
    for k in range(12):
        with _lock:
            t = max(time.time(), _next[0])
            _next[0] = t + 1 / RATE
            COUNT[0] += 1
        time.sleep(max(0, t - time.time()))
        try:
            r = _loc.s.get(url, params=params, timeout=90)
            if r.status_code == 200:
                return r.json()
            if r.status_code in (400, 404, 422):
                raise ValueError(r.text[:200])
            time.sleep(float(r.headers.get("Retry-After") or 1) + 0.5 * k)
        except (requests.RequestException, json.JSONDecodeError):
            time.sleep(1 + k)
    raise RuntimeError(f"gave up {url} {params}")
