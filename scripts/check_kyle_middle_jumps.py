"""Computer step of the uniqueness theorem for orders with upward jumps, N >= 1151 (Technical Appendix, sec. kyle_mj).

1. Runs scripts/kyle_middle_n/verify.cpp unchanged, i.e. all checks (C1)-(C7), (V0)-(V5) of sec. kyle_middle, and lets it
   write the stored tables W^1, W and T of the same run.  Inside that run the program also certifies r > 0 (C4), q > 0 (C2)
   and rho D < 1 (C3), and the slopes of the tables on every cell that it uses.
2. Checks (M) on the stored tables by exact comparison of doubles: every row of W^1, W and T increases in D, W(1/20, A) and
   W^1(1/20, A) are below 1/20, and W^1 + 10^-9 <= W at D = 15/2 (exact rational arithmetic).
3. Controls: tables with two neighbouring entries exchanged, or with W^1 above W at D = 15/2, must be rejected by 2.
The damaged-input controls of the program itself are run by check_kyle_middle_n.py --negative.

usage: check_kyle_middle_jumps.py [--threads T]     (about seven to ten minutes of processor time)
"""

import argparse
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np
from check_kyle_middle_n import HERE, accepted, compile_verifier


def load(name):
    raw, out, i = np.fromfile(name), [], 0
    while i < len(raw):
        n = int(raw[i])
        out.append(raw[i + 1 : i + 1 + n])
        i += 1 + n
    return out


def split(cert, tabs):
    n1 = len(cert[1])
    rest = cert[2 + n1 :]
    return {
        "d1": cert[0],
        "a1": cert[1],
        "W1": cert[2 : 2 + n1],
        "d": rest[0],
        "a": rest[1],
        "W": rest[2:],
        "td": tabs[0],
        "lam": tabs[1],
        "T": tabs[2:],
    }


def monotone(s):
    k = len(s["d1"]) - 1
    rows = [s["d1"], s["a1"], s["d"], s["a"], s["td"], s["lam"], *s["W1"], *s["W"], *s["T"]]
    ok = all(len(r) > 1 and np.isfinite(r).all() and (r[1:] > r[:-1]).all() for r in rows)
    ok &= all(len(r) == k + 1 for r in s["W1"]) and all(len(r) == len(s["d"]) for r in s["W"])
    ok &= len(s["W1"]) == len(s["a1"]) and len(s["W"]) == len(s["a"]) and len(s["T"]) == len(s["lam"])
    ok &= (
        s["d1"][k] == 7.5
        and np.array_equal(s["d1"], s["d"][: k + 1])
        and np.array_equal(s["a1"], s["a"][: len(s["a1"])])
    )
    ok &= all(0 < r[0] < s["d"][0] for r in s["W1"] + s["W"])
    ok &= min(Fr(float(z[k])) - Fr(float(w[k])) for w, z in zip(s["W1"], s["W"], strict=False)) >= Fr(1, 10**9)
    return bool(ok)


def smallest_slope(d, rows):
    return min(float((np.diff(r) / np.diff(d[: len(r)])).min()) for r in rows)


def damaged(s, name):
    out = {k: ([r.copy() for r in v] if isinstance(v, list) else v) for k, v in s.items()}
    if name == "W^1 above W":
        out["W1"][10][-1] = out["W"][10][len(out["d1"]) - 1] + 1e-6
    else:
        key, i, j = {"W^1": ("W1", 200, 1000), "W": ("W", 200, 4000), "T": ("T", 60, 700)}[name]
        out[key][i][[j, j + 1]] = out[key][i][[j + 1, j]]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()
    params = HERE / "params.txt"
    n = len([r for r in params.read_text().splitlines() if r.strip()])
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_verifier(tmp)
        r = subprocess.run(
            [str(exe), str(params), str(args.threads), "40", "0", tmp], capture_output=True, text=True, check=False
        )
        print(r.stdout, end="")
        ok = accepted(r, n)
        if not ok:
            print("NOT PROVED")
            return 1
        s = split(load(Path(tmp) / "cert.bin"), load(Path(tmp) / "tabs.bin"))
    good = monotone(s)
    print(
        f"(M) {len(s['W1'])} rows of W^1, {len(s['W'])} of W, {len(s['T'])} of T: {'increasing in D' if good else 'FAIL'}"
    )
    slopes = [smallest_slope(s["d1"], s["W1"]), smallest_slope(s["d"], s["W"]), smallest_slope(s["td"], s["T"])]
    print("    smallest slopes in D (floating point):", ", ".join(f"{x:.3e}" for x in slopes))
    ok &= good
    for name in ("W^1", "W", "T", "W^1 above W"):
        rejected = not monotone(damaged(s, name))
        print(f"    damaged {name}: {'rejected' if rejected else 'ACCEPTED'}")
        ok &= rejected
    print("ALL PROVED" if ok else "NOT PROVED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
