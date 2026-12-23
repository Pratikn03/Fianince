"""Check of the computer-assisted part of the Technical Appendix, subsection on all solutions of the limit problem at a fixed fee.

Usage: check_kyle_fee_envelopes.py [--quick] [--jobs K]
Needs clang++ or g++, mpmath, and check_kyle_fee_envelopes.cpp next to this file.  Nothing is written outside a temporary folder.
Rigorous part: the C++ program (double precision, no fused operations, an outward step after each operation) encloses every solution of
(LP_z) for whole intervals of z; this script asserts the coverage of [0.35,1.5] and each printed constant of the text.
Full run: about 5 minutes with one job.  --quick: seven of the 140 intervals, z=0.57 and the controls, about 1.5 minutes.
"""

import argparse
import concurrent.futures
import itertools
import math
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr

import mpmath as mp

SRC = pathlib.Path(__file__).resolve().with_suffix(".cpp")
BELOW_04 = math.nextafter(0.4, 0.0)  # the double 0.4 is larger than 2/5, so the second range starts one step below
RANGES = [(0.35, 0.4, 10), (BELOW_04, 0.6, 40), (0.6, 1.5, 90)]
QUICK = [(0.35, 0.355), (BELOW_04, 0.405), (0.5, 0.505), (0.6, 0.61), (0.8, 0.81), (1.25, 1.26), (1.49, 1.5)]
XS = ("0.125", "0.25", "0.5", "1", "1.5", "2", "2.5", "3")
FAILED = []


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name, flush=True)
    if not ok:
        FAILED.append(name)


def call(exe, *args):
    return subprocess.run(
        [str(exe), *(a if isinstance(a, str) else repr(a) for a in args)], capture_output=True, text=True, check=False
    )


def boxes(exe, *args):
    out = call(exe, *args)
    rows = []
    for line in out.stdout.splitlines():
        t = line.split()
        if t and t[0] == "BOX":
            get = {t[i]: float(t[i + 1]) for i in range(3, 19, 2)}
            rows.append({"a": float(t[1]), "b": float(t[2]), **get, "tab": [float(s) for s in t[t.index("tab") + 1 :]]})
    return out.returncode, rows


def primitives(exe):
    mp.mp.dps = 50
    fun = {"E": mp.exp, "S": lambda x: mp.erfc(x / mp.sqrt(2)) / 2, "P": mp.npdf, "C": lambda x: 1 / mp.sqrt(2 * mp.pi)}
    n = bad = 0
    for line in call(exe, "prim").stdout.splitlines():
        k, *h = line.split()
        x, lo, hi = (mp.mpf(float.fromhex(s)) for s in h)
        n += 1
        bad += not lo <= fun[k](x) <= hi
    check(f"primitives contain the 50-digit values ({n} cases)", bad == 0 and n > 4000)


def show(r):
    cells = (
        f"x={x}: [{math.floor(r['tab'][2 * i] * 100) / 100:.2f}, {math.ceil(r['tab'][2 * i + 1] * 100) / 100:.2f}]"
        for i, x in enumerate(XS)
    )
    print(f"  z in [{r['a']:.4g}, {r['b']:.4g}] ", "  ".join(cells))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    opt = ap.parse_args()
    start = time.time()
    cxx = shutil.which("clang++") or shutil.which("g++")
    with tempfile.TemporaryDirectory() as tmp:
        exe = pathlib.Path(tmp) / "envelopes"
        subprocess.run(
            [cxx, "-std=c++17", "-O3", "-ffp-contract=off", "-fno-fast-math", "-o", str(exe), str(SRC)], check=True
        )
        primitives(exe)
        st = call(exe, "selftest")
        check(st.stdout.strip(), st.returncode == 0)

        if opt.quick:
            jobs = [(a, b, 1) for a, b in QUICK]
        else:
            jobs = [
                (a + (b - a) * i / k if i else a, a + (b - a) * (i + 5) / k if i + 5 < k else b, 5)
                for a, b, k in RANGES
                for i in range(0, k, 5)
            ]
        with concurrent.futures.ThreadPoolExecutor(max(1, opt.jobs)) as pool:
            res = list(pool.map(lambda j: boxes(exe, *j, 7, 5, 80), jobs))
        rows = [r for _, part in res for r in part]
        check(
            "every interval finished with a positive covariance form",
            all(c == 0 for c, _ in res) and all(r["ok"] == 1 for r in rows),
        )
        if opt.quick:
            print("      quick run: coverage of [0.35,1.5] is NOT checked")
        else:
            gaps = any(s["a"] > r["b"] for r, s in itertools.pairwise(rows))
            check(
                "140 intervals cover [0.35,1.5] without gaps",
                len(rows) == 140 and not gaps and Fr(rows[0]["a"]) <= Fr(35, 100) and rows[-1]["b"] == 1.5,
            )
        check("at most 111 sub-envelopes per interval", max(r["boxes"] for r in rows) <= 111)
        high = [r for r in rows if r["a"] >= BELOW_04]
        check("z in [0.35,0.4]: corr > 1/3 for |y| <= 3.5", all(r["Y"] >= 3.5 for r in rows))
        check("z in [0.4,1.5]: the intervals used start below 2/5", Fr(high[0]["a"]) < Fr(2, 5))
        check("z in [0.4,1.5]: corr > 1/3 for |y| <= 7.18", all(r["Y"] >= 7.18 for r in high))
        check(
            "z in [0.4,1.5]: widths <= 0.188 (x<=1), 0.336 (x<=2)",
            all(r["w1"] <= 0.188 and r["w2"] <= 0.336 for r in high),
        )
        one = [r for r in rows if r["b"] > 1.0]
        check("z in [1,1.5]: widths <= 0.141 and 0.204", all(r["w1"] <= 0.141 and r["w2"] <= 0.204 for r in one))
        for r in rows:
            if any(abs(r["a"] - a) < 1e-9 for a in (0.4, 0.5, 0.6, 0.8, 1.0, 1.25, 1.49)):
                show(r)

        code, one57 = boxes(exe, math.nextafter(0.57, 0.0), math.nextafter(0.57, 1.0), 1, 9, 7, 80)
        r = one57[0]
        show(r)
        check(
            f"z=0.57: revenue in [{r['Rlo']:.6f}, {r['U']:.6f}], inside (0.43727, 0.44928)",
            code == 0 and 0.43727 < r["Rlo"] and r["U"] < 0.44928,
        )
        check("z=0.57: widths <= 0.032 and 0.049", r["w1"] <= 0.032 and r["w2"] <= 0.049)
        for z, cap in (("0.441", 0.437102), ("0.812", 0.437175)):
            u = float(call(exe, z).stdout.split("<=")[1])
            check(f"U({z}) <= {cap} < 0.43727", u <= cap < 0.43727)
        k1, k2 = (mp.erf(mp.mpf(s) / mp.sqrt(2)) for s in ("0.441", "0.812"))
        check("2 Phi - 1 at 0.441 and 0.812 inside (0.340, 0.584)", 0.340 < k1 < k2 < 0.584)

        check("control: an envelope widened by 1.5 is rejected", boxes(exe, 1.0, 1.01, 1, 7, 5, 80, 1)[0] != 0)
        check(
            "control: z near 2, outside the range of the method, is rejected",
            boxes(exe, 1.99, 2.0, 1, 7, 5, 80)[0] != 0,
        )
    print("RESULT", "FAIL" if FAILED else "PASS", "(quick)" if opt.quick else "(full)", f"{time.time() - start:.0f} s")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
