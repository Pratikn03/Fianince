"""Computer step (V1)-(V5) of the uniqueness theorem without a fee for all sufficiently large N.

Technical Appendix, sec. kyle_large.  Program and data are in scripts/kyle_large_n/: verify.cpp (compiled here with
clang++ or g++; outward-rounded interval arithmetic with its own exp and log) and params.txt (89 cells for kappa in
[0.001, 2]).  The program also treats the two regimes kappa < 0.001 and kappa >= 2.  The parts run in parallel.
--negative also runs the program on damaged data, which it must reject (a test of the program, not of the theorem).

usage: check_kyle_large_n.py [--grid M] [--negative]     (grid 40: about one minute on ten cores, seven minutes on one)
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent / "kyle_large_n"
FLAGS = ["-O2", "-std=c++17", "-ffp-contract=off", "-w"]
PARTS = 16


def run_all(exe, params, grid):
    def one(i):
        cmd = [str(exe), str(params), str(i), str(PARTS), str(grid)]
        return subprocess.run(cmd, capture_output=True, text=True, check=False)

    with ThreadPoolExecutor(os.cpu_count() or 4) as pool:
        return list(pool.map(one, range(PARTS)))


def accepted(runs, n_cells):
    done = 0
    for i, r in enumerate(runs):
        m = re.search(rf"^part {i}/{PARTS}: (\d+) cells of {n_cells}, 0 failures$", r.stdout, re.MULTILINE)
        if r.returncode or m is None or "FAIL" in r.stdout:
            return False
        done += int(m.group(1))
    return done == n_cells and "SMALL" in runs[0].stdout and "LARGE" in runs[0].stdout


def damaged(rows):
    """Four changes, each of which breaks one ingredient of the proof."""
    gap = rows[:40] + rows[41:]
    slope = [[*r[:3], str(0.9 * float(r[3])), *r[4:]] if i == 60 else r for i, r in enumerate(rows)]
    delay = [[*r[:2], str(0.6 * float(r[2])), *r[3:]] if i == 60 else r for i, r in enumerate(rows)]
    level = [[*r[:4], "7.5", r[5]] if i >= 60 else r for i, r in enumerate(rows)]
    return {"missing cell": gap, "smaller slope": slope, "shorter delay": delay, "lower level K": level}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--grid", type=int, default=40)
    ap.add_argument("--negative", action="store_true")
    args = ap.parse_args()
    cxx = shutil.which("clang++") or shutil.which("g++")
    if cxx is None:
        print("no C++ compiler found")
        return 1
    rows = [r.split() for r in (HERE / "params.txt").read_text().splitlines() if r.strip()]
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "verify"
        subprocess.run([cxx, *FLAGS, str(HERE / "verify.cpp"), "-o", str(exe)], check=True)
        runs = run_all(exe, HERE / "params.txt", args.grid)
        text = "".join(r.stdout for r in runs)
        ok = accepted(runs, len(rows))
        loss = [float(x) for x in re.findall(r"Q'=(\S+) contact/", text)]
        cont = [float(x) for x in re.findall(r"contact/kappa=(\S+)", text)]
        print("\n".join(runs[0].stdout.splitlines()[:2]))
        if loss and cont:
            print(f"{len(loss)} cells: averaged loss >= {min(loss):.4f}, contact/kappa >= {min(cont):.4f}")
        if not ok:
            print(text)
        if args.negative:
            for name, bad in damaged(rows).items():
                f = Path(tmp) / "bad.txt"
                f.write_text("\n".join(" ".join(r) for r in bad) + "\n")
                rejected = not accepted(run_all(exe, f, args.grid), len(bad))
                print(f"damaged data ({name}): {'rejected' if rejected else 'ACCEPTED'}")
                ok &= rejected
    print("ALL PROVED" if ok else "NOT PROVED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
