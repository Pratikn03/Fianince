"""Preflight for the registered tests that have not been run (K1, B3). NOT part of any registered pipeline.

What it does not do: it reads no data of any test's sample, screens no candidate model, computes no test statistic on
real data, and never writes a registered counter or a registered result file.

What it does, so that a registered run (each runs once) is not lost to a crash:
  k1()                      registration hashes and counter; library versions; a hand-checked case of the tick rule; the
                            registered pipeline end to end (universe -> lock -> collect -> run) on synthetic data served
                            by a mock of the Alpaca endpoints, in a temporary folder with a counter of its own;
  b3()                      registration hashes and counter; B3's own mock self-test; GPU memory and disk; the registered
                            4-bit loader (Backend4) on a small model that is not a candidate; each candidate's files,
                            configuration, tokenizer and chat template (no weights are loaded, nothing is generated);
  drive_state()             whether an earlier start left a counter or files on Google Drive (file names and counts);
  k1_collection_status(d)   after the K1 download: stock-days by status (coverage and errors; no price or flow is read).

The mock checks the registered code's logic and the libraries of this runtime. It cannot check the live services; the
registered K1 notebook checks access to Alpaca's historical trades itself, in its first cell.
Written by an AI system for the authors, 2 December 2026.
"""
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import warnings
import zipfile
from collections import Counter
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

K1_DRIVE, B3_DRIVE = "/content/drive/MyDrive/k1_data", "/content/drive/MyDrive/b3_test"
SMALL_MODEL = "HuggingFaceTB/SmolLM2-360M-Instruct"          # not a B3 candidate and not of a candidate's family
B3_MIN_GPU_MIB, B3_MIN_DISK_GB = 39000, 120


def _versions(mods):
    out = {"python": sys.version.split()[0]}
    for m in mods:
        try:
            out[m] = __import__(m).__version__
        except Exception as e:                                # noqa: BLE001
            out[m] = f"MISSING ({type(e).__name__})"
    return out


def _check(ok, what, problems, log):
    log(("  ok    " if ok else "  FAIL  ") + what)
    if not ok:
        problems.append(what)


# ------------------------------------------------------------------------------------------------- K1: synthetic world
TREATED = {  # symbol: (company name, dollar volume per day)
    "ZRVX": ("Zorvex, Inc. Common Stock", 1.0e9), "QLLN": ("Quellon Corporation Common Stock", 2.0e9),
    "BRTK": ("Brantik Inc. Class A Common Stock", 6.0e8), "HLVR": ("Halvora Holdings, Inc. Common Stock", 4.0e9)}
SMALL = {"MNDR": ("Mindora, Inc. Common Stock", 8.0e8)}       # its fund is below the registered intensity threshold
POOL = ["Aldent", "Borvan", "Calthix", "Dunmere", "Elvaris", "Fenwyck", "Gorlan", "Hespera", "Ixmont", "Jarvale",
        "Kelmore", "Lunetta", "Morvath", "Nyrell"]
POOL_TICKERS = ["ALDT", "BRVN", "CLTX", "DNMR", "ELVR", "FNWK", "GRLN", "HSPR", "IXMT", "JRVL", "KLMR", "LNTA", "MRVT",
                "NYRL"]
FUNDS = [  # series id, series name, net assets, expected underlying, expected leverage (None: must be dropped)
    ("S0001", "Direxion Daily ZRVX Bull 2X Shares", 4.0e8, "ZRVX", 2.0),
    ("S0002", "Direxion Daily ZRVX Bear 1X Shares", 1.0e8, "ZRVX", -1.0),
    ("S0003", "T-Rex 2X Long Quellon Daily Target ETF", 2.5e8, "QLLN", 2.0),
    ("S0004", "GraniteShares 2x Short BRTK Daily ETF", 5.0e7, "BRTK", -2.0),
    ("S0005", "Defiance Daily Target 2X Long HLVR ETF", 1.0e8, "HLVR", 2.0),
    ("S0006", "Leverage Shares 2X Long Mindora Daily ETF", 1.0e7, "MNDR", 2.0),
    ("S0007", "ProShares UltraPro QQQ", 9.0e9, None, None),
    ("S0008", "YieldMax ZRVX Option Income Strategy ETF", 3.0e9, None, None),
    ("S0009", "Zorvex and Quellon 2X Bull Basket ETF", 3.0e8, None, None),
    ("S0010", "Direxion Daily Semiconductor Bull 3X Shares", 8.0e9, None, None),
    ("S0011", "Tradr 2X Long ZRVX Quellon Combo ETF", 2.0e8, None, None)]
REPORT_DATES = ["31-MAR-2025", "30-JUN-2025", "30-SEP-2025", "31-DEC-2025", "31-MAR-2026", "30-JUN-2026"]
PLANT = 6e-4                                                  # planted close-window feedback per unit lambda


class World:
    """Deterministic synthetic market: assets, daily bars, a short calendar and tick-by-tick trades with a planted
    close-window response of order flow to the day's displacement, proportional to each stock's disclosed intensity."""

    def __init__(self, K, n_days=30, trades_per_minute=12, page=500):
        self.K, self.n_days, self.tpm, self.page = K, n_days, trades_per_minute, page
        self.stocks = {**TREATED, **SMALL, **{t: (f"{n} Corp. Common Stock", 3.0e8 * (1 + 0.6 * i))
                                              for i, (t, n) in enumerate(zip(POOL_TICKERS, POOL))}}
        self.days_all = [d.strftime("%Y-%m-%d") for d in pd.bdate_range("2025-03-17", "2026-07-03")
                         if d.strftime("%m-%d") not in ("07-04", "12-25", "01-01")]
        sample = [d for d in self.days_all if K.SAMPLE[0] <= d <= K.SAMPLE[1]]
        self.sessions = sample[:n_days + 1]                    # the last one is served as a half day
        self.split = ("BRTK", sample[9])                       # a 2-for-1 split on the tenth sample day
        self.lam, self.thin, self.error_day, self.gap_day = {}, None, ("ZRVX", sample[3]), ("QLLN", sample[5])
        self._bars, self._cache = {}, (None, None)

    # ---- endpoints, in the formats k1_letf.Alpaca parses
    def assets(self):
        out = [{"symbol": s, "name": n, "exchange": "NASDAQ", "tradable": True, "status": "active", "class": "us_equity"}
               for s, (n, _) in self.stocks.items()]
        out += [{"symbol": "ZETF", "name": "Zorvex Leveraged ETF", "exchange": "NASDAQ", "tradable": True},
                {"symbol": "DNDS", "name": "Dunmere plc American Depositary Shares", "exchange": "NYSE", "tradable": True},
                {"symbol": "AB.C", "name": "Abcor Corp. Class C Common Stock", "exchange": "NYSE", "tradable": True},
                {"symbol": "OTCX", "name": "Otcor Corp. Common Stock", "exchange": "OTC", "tradable": True},
                {"symbol": "NTRD", "name": "Notrade Corp. Common Stock", "exchange": "NYSE", "tradable": False},
                {"symbol": "LOWV", "name": "Lowvol Corp. Common Stock", "exchange": "AMEX", "tradable": True}]
        return out

    def calendar(self, start, end):
        out = [{"date": d, "open": "09:30", "close": "16:00"} for d in self.sessions[:-1] if start <= d <= end]
        return out + [{"date": self.sessions[-1], "open": "09:30", "close": "13:00"}]

    def _daily(self, sym):
        if sym not in self._bars:
            seed = int(hashlib.sha256(sym.encode()).hexdigest()[:8], 16)
            rng = np.random.default_rng(seed)
            dv = self.stocks[sym][1] if sym in self.stocks else (5e7 if sym == "LOWV" else 3e8)
            vol = 0.015 + 0.02 * rng.random()
            c = (40 + 300 * rng.random()) * np.exp(np.cumsum(rng.normal(0, vol, len(self.days_all))))
            v = dv / c * np.exp(rng.normal(0, 0.2, len(self.days_all)))
            raw = c.copy()
            if sym == self.split[0]:
                raw[np.array(self.days_all) < self.split[1]] *= 2.0
            self._bars[sym] = pd.DataFrame({"raw": raw, "split": c, "v": v}, index=self.days_all)
        return self._bars[sym]

    def bars(self, p):
        rows = []
        for s in p["symbols"].split(","):
            if s not in self.stocks and s != "LOWV":
                continue
            d = self._daily(s)
            for day, r in d[(d.index >= p["start"]) & (d.index <= p["end"])].iterrows():
                t = pd.Timestamp(day, tz=self.K.NY).tz_convert("UTC").strftime("%Y-%m-%dT%H:%M:%SZ")
                c = float(r[p["adjustment"]])
                rows.append((s, {"t": t, "o": c, "h": c, "l": c, "c": c, "v": float(r["v"]), "n": 1, "vw": c}))
        off = int(p.get("page_token") or 0)
        out = {}
        for s, b in rows[off:off + 4000]:
            out.setdefault(s, []).append(b)
        return {"bars": out, "next_page_token": str(off + 4000) if off + 4000 < len(rows) else None}

    def _window(self, sym, start):
        t0 = pd.Timestamp(start).tz_convert(self.K.NY)
        date = t0.strftime("%Y-%m-%d")
        lo = int((t0 - pd.Timestamp(f"{date} 09:30", tz=self.K.NY)).total_seconds() // 60)
        window = next(w for w, (a, _) in self.K.WINDOWS.items() if a == lo)
        return date, window, lo

    def _trades(self, sym, start):
        """All trades of one window: every trade is a buy (uptick) or a sell (downtick), so the tick rule signs it."""
        date, window, lo = self._window(sym, start)
        seed = int(hashlib.sha256(f"{sym}|{date}".encode()).hexdigest()[:8], 16)
        rng = np.random.default_rng(seed + (0 if window == "control" else 1))
        d = self._daily(sym)
        prev = float(d["raw"].iloc[self.days_all.index(date) - 1])
        gap = np.random.default_rng(seed).normal(0, 0.015)       # the day's displacement, common to both windows
        px = round(prev * np.exp(gap), 2)
        k = 2e-5 + (PLANT * self.lam.get(sym, 0.0) if window == "close" else 0.0)
        minutes = range(60)
        if (sym, date) == self.gap_day and window == "control":
            minutes = range(40)                                 # 20 minutes without a trade: coverage below 90%
        if sym == self.thin and window == "close" and self.sessions.index(date) % 3 == 0:
            minutes = range(0)                                  # no trades at all on a third of this stock's days
        base = pd.Timestamp(f"{date} 09:30", tz=self.K.NY).tz_convert("UTC").value + lo * 60_000_000_000
        out = []
        for m in minutes:
            for sec in np.sort(rng.uniform(0, 60, self.tpm)):
                x = 1e4 * np.log(px / prev)
                buy = rng.random() < 0.5 + min(0.25, max(-0.25, k * x))
                px = round(px + (0.01 if buy else -0.01), 2)
                whole, frac = divmod(base + m * 60_000_000_000 + int(sec * 1e9), 1_000_000_000)
                frac = f"{frac:09d}".rstrip("0")                 # variable-length fraction, as in RFC 3339 timestamps
                stamp = time.strftime("%Y-%m-%dT%H:%M:%S", time.gmtime(whole)) + ("." + frac if frac else "") + "Z"
                u = rng.random()
                cond = ["@"] if u < 0.9 else ["@", "I"]
                out.append({"t": stamp, "x": "Q", "p": px, "s": int(rng.integers(1, 500)), "c": cond, "i": len(out), "z": "C"})
                if u > 0.985:                                   # a print the registered filter must drop
                    out.append({"t": stamp, "x": "D", "p": round(px + 0.37, 2), "s": 100, "c": ["@", "T"], "i": len(out), "z": "C"})
        return out

    def trades(self, p):
        sym = p["symbols"]
        date, _, _ = self._window(sym, p["start"])
        if (sym, date) == self.error_day:
            return {"_error": 422, "_body": "mock error for one stock-day"}
        key = (sym, p["start"])
        if self._cache[0] != key:
            self._cache = (key, self._trades(sym, p["start"]))
        rows, off = self._cache[1], int(p.get("page_token") or 0)
        return {"trades": {sym: rows[off:off + self.page]} if rows[off:off + self.page] else {},
                "next_page_token": str(off + self.page) if off + self.page < len(rows) else None}

    def nport_zips(self, folder):
        """Five synthetic N-PORT data sets (SUBMISSION.tsv and FUND_REPORTED_INFO.tsv), with one amended report."""
        paths = []
        for qi, q in enumerate(self.K.NPORT_QUARTERS):
            sub, fri = [], []
            for rd in REPORT_DATES[qi:qi + 2] if qi < 4 else REPORT_DATES[5:]:
                for sid, name, na, _, _ in FUNDS:
                    acc = f"{sid}-{rd}-{qi}"
                    sub.append((acc, rd, "15-AUG-2025", "NPORT-P"))
                    fri.append((acc, name, sid, na))
                    if sid == "S0001" and rd == "30-SEP-2025":   # an amendment filed later, with different net assets
                        sub.append((acc + "-A", rd, "20-NOV-2026", "NPORT-P/A"))
                        fri.append((acc + "-A", name, sid, na * 1.5))
            z = Path(folder) / f"{q}_nport.zip"
            with zipfile.ZipFile(z, "w") as f:
                f.writestr("SUBMISSION.tsv", pd.DataFrame(
                    sub, columns=["ACCESSION_NUMBER", "REPORT_DATE", "FILING_DATE", "SUB_TYPE"]).to_csv(sep="\t", index=False))
                f.writestr("FUND_REPORTED_INFO.tsv", pd.DataFrame(
                    fri, columns=["ACCESSION_NUMBER", "SERIES_NAME", "SERIES_ID", "NET_ASSETS"]).to_csv(sep="\t", index=False))
            paths.append(str(z))
        return paths


def _mock_api(K, world):
    class MockAlpaca(K.Alpaca):
        """Only the HTTP call is replaced; assets, calendar, daily and trades are the registered parsers."""
        calls = Counter()

        def get(self, url, params=None, tries=6):
            p = params or {}
            name = url.rsplit("/", 1)[-1]
            self.calls[name] += 1
            return {"assets": world.assets, "calendar": lambda: world.calendar(p["start"], p["end"]),
                    "bars": lambda: world.bars(p), "trades": lambda: world.trades(p)}[name]()
    return MockAlpaca("mock", "mock")


def _tick_rule_case(K):
    """Five trades with known signs: the registered minute bars must give these flows (the 'T' print is dropped)."""
    rows = [("2025-07-01T19:00:01Z", 10.00, 100, "@"), ("2025-07-01T19:00:30.5Z", 10.01, 200, "@"),
            ("2025-07-01T19:01:10.123456789Z", 10.01, 300, "@I"), ("2025-07-01T19:01:20Z", 9.99, 50, "@T"),
            ("2025-07-01T19:01:40Z", 10.00, 400, "@")]
    b = K.minute_bars(rows, "2025-07-01", "close").set_index("minute")
    want = {330: (10.01, 2002.0, 3002.0, 2), 331: (10.00, -997.0, 7003.0, 2)}
    ok = all(np.allclose([b.loc[m, "px"], b.loc[m, "f"], b.loc[m, "v"], b.loc[m, "n"]], w) for m, w in want.items())
    return bool(ok and b["n"].sum() == 4 and len(b) == 60 and np.isnan(b.loc[332, "px"]))


def k1(n_days=30, log=print):
    """Dry run of the registered K1 pipeline on synthetic data. Returns the list of problems (empty: ready)."""
    import k1_letf as K
    problems, t0 = [], time.time()
    log("K1 preflight (synthetic data only; the registered counter and result files are not touched)")
    log("  versions: " + json.dumps(_versions(["pandas", "numpy", "pyarrow"])))
    try:
        spec, sha, reg = K.gate()
        _check(True, f"registration: specification and k1_letf.py match their hashes (commit {reg[:8]})", problems, log)
    except AssertionError as e:
        _check(False, f"registration gate: {e}", problems, log)
    before = K.COUNTER.read_bytes()
    _check(json.loads(before)["opens"] == 0, "registered counter in the repository reads opens = 0", problems, log)
    _check(not K.RESULT.exists(), "no K1 result file in the repository", problems, log)
    _check(_tick_rule_case(K), "tick rule and condition filter reproduce a hand-computed case", problems, log)

    world = World(K, n_days=n_days)
    api = _mock_api(K, world)
    saved = (K.RESULT, K.NUMBERS)
    with tempfile.TemporaryDirectory() as td, warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        out = Path(td) / "k1_data"
        out.mkdir()
        counter = Path(td) / "K1_unlock.json"
        counter.write_text(json.dumps({"opens": 0}) + "\n")
        K.RESULT, K.NUMBERS = Path(td) / "K1_results.json", Path(td) / "K1_numbers.tex"
        try:
            U = K.universe(api, world.nport_zips(td), out / "K1_universe.json")
            tr = sorted(s for s, u in U["units"].items() if u["role"] == "treated")
            ct = sorted(s for s, u in U["units"].items() if u["role"] == "control")
            want = {}
            for sid, _, na, und, lev in FUNDS:
                if und in TREATED:
                    na_mean = na * (1 + 0.5 / 5) if sid == "S0001" else na      # the amended report replaces one of five
                    want[und] = want.get(und, 0.0) + na_mean * lev * (lev - 1)
            _check(tr == sorted(TREATED), f"universe: treated stocks {tr}", problems, log)
            _check(len(ct) == 2 * len(tr) and not set(ct) & (set(TREATED) | set(SMALL)),
                   f"universe: {len(ct)} distinct matched controls, none treated", problems, log)
            _check(all(abs(U["units"][s]["Lambda"] / want[s] - 1) < 1e-9 for s in tr if s in want),
                   "universe: disclosed intensity equals net assets x L x (L - 1), latest amendment used", problems, log)
            _check(U["dropped_small_intensity"] == ["MNDR"], "universe: the fund below $50M is dropped", problems, log)
            got = {f["SERIES_ID"] for f in U["funds"]}
            _check(got == {f[0] for f in FUNDS if f[3]}, "universe: index, income, basket and two-stock funds are not matched",
                   problems, log)
            _check(not {"ZETF", "DNDS", "AB.C", "OTCX", "NTRD", "LOWV"} & set(U["units"]) and U["pool_size"] == len(world.stocks),
                   "universe: funds, depositary shares, other venues, untradable and thin stocks are not in the pool",
                   problems, log)
            _check(len(U["days"]) == n_days, f"calendar: {len(U['days'])} full sessions, the half day excluded", problems, log)
            world.lam = {s: U["units"][s]["lambda"] for s in tr}
            world.thin = ct[-1]
            h = K.lock_universe(out)
            _check(K.lock_universe(out) == h, "universe lock is stable", problems, log)
            info = K.collect(api, out, log=lambda s: None)
            n_tr = api.calls["trades"]
            info2 = K.collect(api, out, log=lambda s: None)
            _check(info["collected"] == info["jobs"] == len(U["units"]) * n_days, f"collection: {info['collected']} stock-days",
                   problems, log)
            _check(api.calls["trades"] == n_tr and info2 == info, "collection resumes without downloading again", problems, log)
            st = k1_collection_status(out, log=lambda s: None)
            _check(st["error"] == 1 and st["excluded"] == [world.thin] and info["valid"] == st["ok"],
                   "status files: one failed request, one day of low coverage, one stock below 80% valid days", problems, log)
            res = K.run(out, counter=counter, log=lambda s: None)
            ev = res["evaluation"]
            _check(json.loads(counter.read_text())["opens"] == 1, "run: its own counter went from 0 to 1", problems, log)
            _check(ev["n_units"] == len(U["units"]) - 1 and ev["n_treated"] == len(tr),
                   f"run: {ev['n_units']} stocks evaluated, the thin one excluded", problems, log)
            p1, p2 = ev["primary_1"], ev["primary_2"]
            _check(all(np.isfinite([p1["weighted_slope"], p1["p"], p2["rho"], p2["p"]])) and 0 < p1["p"] <= 1 and 0 < p2["p"] <= 1,
                   f"run: both primaries computed (synthetic p-values {p1['p']:.3f}, {p2['p']:.3f})", problems, log)
            _check(p1["weighted_slope"] > 0, "run: the planted close-window feedback is recovered with the right sign", problems, log)
            used = {s: v["days"] for s, v in res["per_stock"].items()}
            full = [s for s in used if s not in ("ZRVX", "QLLN", "BRTK")]
            _check(used["ZRVX"] == used["QLLN"] == used["BRTK"] == n_days - 1 and all(used[s] == n_days for s in full),
                   "run: the failed day, the low-coverage day and the split day are dropped, and no other day", problems, log)
            sec = ev["secondary"]
            bad = [k for k, v in sec.items() if isinstance(v, dict) and "rho" in v and not np.isfinite(v["rho"])]
            _check(not bad, "run: every secondary statistic is finite" + (f" (not finite: {bad})" if bad else ""), problems, log)
            _check(K.RESULT.exists() and K.NUMBERS.read_text().startswith("%") and json.loads(K.RESULT.read_text())["test"] == "K1",
                   "run: result and numbers files written and readable", problems, log)
            try:
                K.run(out, counter=counter, log=lambda s: None)
                _check(False, "a second run is refused", problems, log)
            except AssertionError:
                _check(True, "a second run is refused", problems, log)
        except Exception as e:                                # noqa: BLE001
            import traceback
            _check(False, f"the pipeline raised {type(e).__name__}: {e}", problems, log)
            log(traceback.format_exc())
        finally:
            K.RESULT, K.NUMBERS = saved
        notes = Counter(f"{w.category.__name__} at {Path(w.filename).name}:{w.lineno}: {str(w.message)[:110]}" for w in caught)
    for note, n in notes.most_common(6):                      # warnings are notes, not failures
        log(f"  note  ({n}x) {note}")
    _check(K.COUNTER.read_bytes() == before and not K.RESULT.exists(), "registered counter and result path unchanged",
           problems, log)
    log(f"K1 PREFLIGHT: {'PASS' if not problems else 'FAIL (' + str(len(problems)) + ')'}  [{time.time() - t0:.0f} s]")
    return problems


def k1_collection_status(out_dir=K1_DRIVE, log=print):
    """Stock-days by status after the K1 download. Reads the universe and the status files only (coverage, counts of
    trades, error text); no price or flow file is opened and nothing is changed."""
    out = Path(out_dir)
    U = json.loads((out / "K1_universe.json").read_text())
    syms, days = sorted(U["units"]), U["days"]
    tot, errors, per = Counter(), Counter(), {}
    for s in syms:
        c = Counter()
        for d in days:
            js = out / "trades" / s / f"{d}.json"
            if not js.exists():
                c["missing"] += 1
                continue
            st = json.loads(js.read_text())
            if "error" in st:
                c["error"] += 1
                errors[str(st["error"])[:60]] += 1
            else:
                c["ok" if st.get("ok") else "low_coverage"] += 1
        per[s] = c
        tot.update(c)
    excluded = [s for s in syms if per[s]["ok"] < 0.8 * len(days)]
    log(f"{len(syms)} stocks x {len(days)} days = {len(syms) * len(days)} stock-days: "
        + ", ".join(f"{k} {tot[k]}" for k in ("ok", "low_coverage", "error", "missing")))
    for e, n in errors.most_common():
        log(f"  request error ({n} stock-days): {e}")
    log(f"stocks below 80% valid days (the registered rule excludes them): {len(excluded)}")
    for s in excluded:
        log(f"  {s} ({U['units'][s]['role']}): " + ", ".join(f"{k} {v}" for k, v in per[s].items()))
    if tot["missing"]:
        log("the download is not complete: run the notebook's cells 1, 3 and 4 again")
    if tot["error"]:
        log("some stock-days failed on a request error and count as invalid; send this output before running the test cell")
    return {**{k: tot[k] for k in ("ok", "low_coverage", "error", "missing")}, "excluded": excluded}


# ------------------------------------------------------------------------------------------------- B3
def b3(small_model=SMALL_MODEL, log=print):
    """Checks for the registered B3 run. Loads no candidate model and generates nothing with one. Returns the problems."""
    import b3_diversity as B3
    problems, t0 = [], time.time()
    log("B3 preflight (no candidate model is loaded or screened; the registered counter is not touched)")
    log("  versions: " + json.dumps(_versions(["torch", "transformers", "bitsandbytes", "accelerate", "huggingface_hub", "scipy"])))
    try:
        _, _, reg = B3.gate()
        _check(True, f"registration: specification and the four pipeline files match their hashes (commit {reg[:8]})", problems, log)
    except AssertionError as e:
        _check(False, f"registration gate: {e}", problems, log)
    before = B3.COUNTER.read_bytes()
    _check(json.loads(before)["opens"] == 0, "registered counter in the repository reads opens = 0", problems, log)
    try:
        with open(os.devnull, "w") as null:
            old, sys.stdout = sys.stdout, null
            try:
                B3.selftest()
            finally:
                sys.stdout = old
        _check(True, "B3's own mock self-test", problems, log)
    except SystemExit as e:                                   # its last line expects a draft; a registered test ends here
        _check("gate should refuse" in str(e), "B3's own mock self-test (screen rule, simulation, evaluation, resume)", problems, log)
    except Exception as e:                                    # noqa: BLE001
        _check(False, f"B3's own mock self-test raised {type(e).__name__}: {e}", problems, log)

    g = subprocess.run(["nvidia-smi", "--query-gpu=name,memory.total", "--format=csv,noheader,nounits"], capture_output=True, text=True) \
        if shutil.which("nvidia-smi") else None
    if g is None or g.returncode != 0:
        _check(False, "a GPU is attached (Runtime > Change runtime type > A100 GPU)", problems, log)
    else:
        name, mem = [s.strip() for s in g.stdout.strip().split("\n")[0].split(",")]
        _check(float(mem) >= B3_MIN_GPU_MIB, f"GPU {name} with {mem} MiB (the notebook requires {B3_MIN_GPU_MIB})", problems, log)
    free = shutil.disk_usage(os.path.expanduser("~")).free / 1e9
    _check(free >= B3_MIN_DISK_GB, f"{free:.0f} GB of free disk (up to four models of about 30 GB are on disk at once)", problems, log)

    try:
        from huggingface_hub import HfApi, hf_hub_download
        from transformers import AutoConfig, AutoTokenizer
        api = HfApi()
        q = {"system": "You answer with one integer.", "user": "Reply with the number 3."}
        for m, _ in B3.CANDIDATES:
            try:
                files = {s.rfilename for s in api.model_info(m).siblings}
                hf_hub_download(m, "config.json")
                AutoConfig.from_pretrained(m)
                be = B3.Backend4.__new__(B3.Backend4)          # the registered prompt builder, without loading the model
                be.tok = AutoTokenizer.from_pretrained(m)
                text = be._text(q)
                okm = any(f.startswith("model") and f.endswith(".safetensors") for f in files) and "Reply with the number 3." in text
                _check(okm, f"candidate {m}: files reachable, configuration and tokenizer load, chat template works", problems, log)
            except Exception as e:                            # noqa: BLE001
                _check(False, f"candidate {m}: {type(e).__name__}: {str(e)[:160]}", problems, log)
    except Exception as e:                                    # noqa: BLE001
        _check(False, f"transformers / huggingface_hub: {type(e).__name__}: {e}", problems, log)

    if g is not None and g.returncode == 0:
        try:
            import torch
            be = B3.Backend4(small_model, batch_size=4)
            reqs = [{"system": "You answer with one integer.", "user": f"Reply with the number {i}.", "temperature": t, "seed": i}
                    for i, t in enumerate([0.0, 0.0, 0.7, 0.7, 0.0], start=1)]
            texts = be.decide(reqs)
            _check(len(texts) == 5 and all(isinstance(t, str) for t in texts),
                   f"registered 4-bit loader and batched generation run on {small_model} (replies {texts})", problems, log)
            del be.model
            torch.cuda.empty_cache()
        except Exception as e:                                # noqa: BLE001
            _check(False, f"registered 4-bit loader on {small_model}: {type(e).__name__}: {str(e)[:200]}", problems, log)
    _check(B3.COUNTER.read_bytes() == before and not B3.RESULT.exists(), "registered counter and result path unchanged", problems, log)
    log(f"B3 PREFLIGHT: {'PASS' if not problems else 'FAIL (' + str(len(problems)) + ')'}  [{time.time() - t0:.0f} s]")
    return problems


# ------------------------------------------------------------------------------------------------- earlier starts
def drive_state(k1_dir=K1_DRIVE, b3_dir=B3_DRIVE, log=print):
    """Whether an earlier start left a counter or files on Drive. File names, counts and the counters only."""
    out = {}
    for name, d, files in (("K1", Path(k1_dir), ["K1_unlock.json", "K1_universe.json", "K1_universe.lock", "K1_results.json"]),
                           ("B3", Path(b3_dir), ["B3_unlock.json", "B3_screen.json", "B3_checkpoint.pkl", "B3_results.json"])):
        if not d.exists():
            log(f"{name}: no folder {d} (never started on this Drive)")
            out[name] = None
            continue
        present = [f for f in files if (d / f).exists()]
        counter = json.loads((d / files[0]).read_text()) if files[0] in present else None
        n = sum(1 for _ in (d / "trades").glob("*/*.json")) if (d / "trades").exists() else 0
        log(f"{name}: folder {d}; counter {counter}; files present {present}" + (f"; {n} stock-days downloaded" if n else ""))
        if counter and counter.get("opens"):
            log(f"  {name} WAS OPENED on this Drive ({counter.get('opened_utc')}). Do not start it again; send this line.")
        out[name] = {"counter": counter, "present": present, "stock_days": n}
    return out


if __name__ == "__main__":
    bad = k1()
    raise SystemExit(1 if bad else 0)
