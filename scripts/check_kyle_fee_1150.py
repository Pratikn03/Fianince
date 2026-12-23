"""Computer step of Lemma kf_coer(ii) for 350 < N <= 1150 (Technical Appendix, sec. kyle_fee).

Compiles kyle_certificate_1150/verify_coercive.cpp (clang++ or g++) and runs it with c = 500/10^6 = 1/2000:
F - c (1-x)^2 > 0 for x < 1, y > w > 0, h <= 20, in interval arithmetic with the processor set to round upward
and its own exponential.  It is the program of Lemma ky_cert (verify.cpp) with C replaced by C - c (1-x)^2.
With --second: second_coercive.cpp, a separately written program (rounding to nearest with explicit widening, the
exponential of the system library), repeats the two largest parts.  It is a check, not part of the proof.
The hand cases h >= 20 are checked in check_kyle_fee.py, part A.

usage: check_kyle_fee_1150.py [--second]      (under one minute)
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent / "kyle_certificate_1150"
TABLE = HERE / "table_K1150.txt"
N_MAX, C_MILLIONTHS = 1150, 500
FLAGS = ["-O3", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread", "-w"]


def run_program(name):
    cxx = shutil.which("clang++") or shutil.which("g++")
    if cxx is None:
        print("no C++ compiler found")
        return False
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "prog"
        subprocess.run([cxx, *FLAGS, str(HERE / name), "-o", str(exe)], check=True)
        cmd = [str(exe), str(TABLE), str(N_MAX), str(os.cpu_count() or 4), str(C_MILLIONTHS)]
        out = subprocess.run(cmd, capture_output=True, text=True, check=False)
    print(out.stdout.rstrip())
    return out.returncode == 0 and out.stdout.rstrip().endswith("ALL PROVED")


def main():
    checks = [("coercive certificate, 350 < N <= 1150, c = 1/2000", "verify_coercive.cpp")]
    if "--second" in sys.argv[1:]:
        checks.append(("second program, same range", "second_coercive.cpp"))
    ok = True
    for name, source in checks:
        good = run_program(source)
        ok = ok and good
        print(f"[{'PASS' if good else 'FAIL'}] {name}", flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
