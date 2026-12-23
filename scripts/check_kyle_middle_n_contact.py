"""Second program for the contact checks (V4), (V5) of the uniqueness theorem without a fee, class (C), every N >= 1151.

Technical Appendix, sec. kyle_middle.  scripts/kyle_middle_n/contact2.cpp with iv.h is a separate program (written
after verify.cpp and with knowledge of its method and results, so not independent of it in the strict sense).  It
proves (V4) for the 118 cells of params.txt and (V5) at kappa = 2 again, by another method: its own
outward-rounded interval arithmetic (error-free transformations), a mean-value form in u about the midpoint of each
u-cell, a second-order Taylor form in x with exact moments of x phi(x), an upper sum for the left control, and its own
search for the numbers c.  It is a test of the result of check_kyle_middle_n.py, not a part of the proof.  By hand, and
in neither program: the lemmas, and the step from kappa = 2 to kappa > 2 in (V5).
--negative also gives the program damaged inputs, which it must reject (a test of the program, not of the theorem).

usage: check_kyle_middle_n_contact.py [--threads T] [--negative]
(about 30 to 36 minutes of processor time: about ten minutes on three or four threads; --negative adds about two minutes)
"""

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent / "kyle_middle_n"
FLAGS = ["-O2", "-std=c++17", "-ffp-contract=off", "-pthread", "-w"]
PARAMS_SHA256 = "8ca4ef0fd9b373b27d56bb3216c89250bf6009a09b994c34675087ee33707c19"
DAMAGED = {
    "larger slope mu0 in cell 40": ["mu0", "1.1", "40"],
    "shorter delay J0 in cell 40": ["J0", "1.5", "40"],
    "numbers c times .98 in cell 100": ["c", "0.98", "100"],
    "larger slope mu0 in the large cell": ["Lmu0", "1.2"],
    "numbers c times .98 in the large cell": ["Lc", "0.98"],
}


def compile_contact(folder):
    cxx = shutil.which("clang++") or shutil.which("g++")
    if cxx is None:
        raise SystemExit("no C++ compiler found")
    exe = Path(folder) / "contact2"
    subprocess.run([cxx, *FLAGS, str(HERE / "contact2.cpp"), "-o", str(exe)], check=True)
    return exe


def run(exe, params, threads, *mode, cwd):
    return subprocess.run(
        [str(exe), str(params), str(threads), *mode], capture_output=True, text=True, check=False, cwd=cwd
    )


def proved(r):
    lines = r.stdout.splitlines()
    return (
        r.returncode == 0
        and "FAIL" not in r.stdout
        and len(lines) >= 121
        and lines[-1] == "ALL PROVED"
        and lines[-2].startswith("(V5) large cell, kappa=2: PROVED")
        and lines[-3].startswith("(V4) proved 118, failed 0;")
        and sum(line.startswith("cell ") and " PROVED " in line for line in lines) == 118
    )


def rejected(r):
    return r.returncode == 1 and "ALL PROVED" not in r.stdout.replace("NOT ALL PROVED", "")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=max(1, (os.cpu_count() or 4) - 1))
    ap.add_argument("--negative", action="store_true")
    args = ap.parse_args()
    params = HERE / "params.txt"
    if hashlib.sha256(params.read_bytes()).hexdigest() != PARAMS_SHA256:
        print("params.txt is not the file of 118 cells that check_kyle_middle_n.py uses\nNOT PROVED")
        return 1
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_contact(tmp)
        r = run(exe, params, args.threads, "all", cwd=tmp)
        lines = r.stdout.splitlines()
        print("\n".join(line for line in lines if not line.startswith("cell ")))
        ok = proved(r)
        if args.negative:
            for name, mode in DAMAGED.items():
                good = rejected(run(exe, params, args.threads, *mode, cwd=tmp))
                print(f"damaged input ({name}): {'rejected' if good else 'ACCEPTED'}", flush=True)
                ok &= good
            rows = [q for q in params.read_text().splitlines() if q.strip()]
            f = Path(tmp) / "bad.txt"
            f.write_text("\n".join(rows[:40] + rows[41:]) + "\n")
            good = rejected(run(exe, f, args.threads, "all", cwd=tmp))
            print(f"damaged input (one cell removed): {'rejected' if good else 'ACCEPTED'}", flush=True)
            ok &= good
            part = run(exe, params, args.threads, "large", cwd=tmp)
            good = part.returncode == 4 and "ALL PROVED" not in part.stdout
            print(
                f"partial run (large cell only): {'not reported as a proof' if good else 'REPORTED AS A PROOF'}",
                flush=True,
            )
            ok &= good
    print("ALL PROVED" if ok else "NOT PROVED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
