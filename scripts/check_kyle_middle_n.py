"""Computer step (C1)-(C7), (V0)-(V5) of the uniqueness theorem without a fee, class (C), every N >= 1151.

Technical Appendix, sec. kyle_middle.  Program and data are in scripts/kyle_middle_n/: verify.cpp (compiled here with
clang++ or g++; outward-rounded interval arithmetic with its own exp and log) and params.txt (118 cells for kappa in
[0.0012, 2]).  The program also treats kappa < 0.0012 (averaged loss and payment only; the rest is by hand) and kappa >= 2.
--negative also runs the program on damaged data, which it must reject (a test of the program, not of the theorem).

usage: check_kyle_middle_n.py [--threads T] [--grid M] [--negative]
(default grid: about one minute on nine threads, nine minutes of processor time; --negative: about eight minutes on nine threads)
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent / "kyle_middle_n"
FLAGS = ["-O2", "-std=c++17", "-ffp-contract=off", "-pthread", "-w"]
STEPS = ["(V1)", "(C1) W1", "(C1) min", "(C2)", "(C4)", "(C3)", "(C5)", "SMALL", "LARGE"]


def compile_verifier(folder):
    cxx = shutil.which("clang++") or shutil.which("g++")
    if cxx is None:
        raise SystemExit("no C++ compiler found")
    exe = Path(folder) / "verify"
    subprocess.run([cxx, *FLAGS, str(HERE / "verify.cpp"), "-o", str(exe)], check=True)
    return exe


def run(exe, params, threads, grid, test=0):
    cmd = [str(exe), str(params), str(threads), str(grid), str(test)]
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def accepted(r, n_cells):
    lines = r.stdout.splitlines()
    return (
        r.returncode == 0
        and "FAIL" not in r.stdout
        and bool(lines)
        and lines[-1] == "ALL CHECKS ACCEPTED"
        and re.search(rf"^\(V2\)-\(V4\): {n_cells} cells, 0 failures", r.stdout, re.MULTILINE) is not None
        and all(any(line.startswith(s) for line in lines) for s in STEPS)
    )


def damaged(rows):
    """Four changes of the cell file, each of which breaks one ingredient of the proof."""

    def scale(col, factor):
        return [[*r[:col], repr(factor * float(r[col])), *r[col + 1 :]] if i == 72 else r for i, r in enumerate(rows)]

    return {
        "missing cell": rows[:40] + rows[41:],
        "smaller slope mu0": scale(3, 0.8),
        "larger slope mu0": scale(3, 1.2),
        "shorter delay J0": scale(2, 0.6),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=max(1, (os.cpu_count() or 4) - 1))
    ap.add_argument("--grid", type=int, default=40)
    ap.add_argument("--negative", action="store_true")
    args = ap.parse_args()
    params = HERE / "params.txt"
    rows = [r.split() for r in params.read_text().splitlines() if r.strip()]
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_verifier(tmp)
        r = run(exe, params, args.threads, args.grid)
        print(r.stdout, end="")
        ok = accepted(r, len(rows))
        if args.negative:
            for k, name in enumerate(["W^1", "W", "T", "R"], start=1):
                rejected = not accepted(run(exe, params, args.threads, args.grid, k), len(rows))
                print(f"one changed number in {name}: {'rejected' if rejected else 'ACCEPTED'}", flush=True)
                ok &= rejected
            for name, bad in damaged(rows).items():
                f = Path(tmp) / "bad.txt"
                f.write_text("\n".join(" ".join(q) for q in bad) + "\n")
                rejected = not accepted(run(exe, f, args.threads, args.grid), len(bad))
                print(f"damaged cells ({name}): {'rejected' if rejected else 'ACCEPTED'}", flush=True)
                ok &= rejected
    print("ALL PROVED" if ok else "NOT PROVED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
