# Interval-arithmetic certificates for the Kyle game, 350 < N ≤ 1150

Data and C++ programs for two computer-assisted steps of the Technical Appendix
(Section "More traders: uniqueness for N ≤ 1150, and where the method stops", label `sec:kyle_1150`,
and the section on a proportional fee, label `sec:kyle_fee`). They are run by two drivers
in the parent folder:

```
python3 scripts/check_kyle_uniqueness_1150.py [--second]
python3 scripts/check_kyle_fee_1150.py [--second]
```

The drivers compile the programs with `clang++` or `g++` (C++17, flags `-O3 -frounding-math
-ffp-contract=off -pthread`) and pass only if a program ends with `ALL PROVED`. The first
driver also needs `sympy` and `mpmath`. Each takes about a minute.

| file | content |
|---|---|
| `table_K1150.txt` | the spline coefficients and knots of the correction Σ in the verification function (integers divided by 2^20; Technical Appendix, Eq. `eq:ky_G`) |
| `verify.cpp` | proves the inequality of Lemma `lem:ky_cert` (F_G > 0 for y > v > 0, h ≤ 20) at one N, hence at every smaller N: interval arithmetic with the processor rounding upward and its own exponential |
| `second.cpp` | a separately written program that repeats the two largest parts: default rounding with explicit widening of every result, automatic differentiation of the definition of G, another grid; its exponential is that of the system library |
| `verify_coercive.cpp`, `second_coercive.cpp` | modified copies that prove F_G ≥ c(1−x)² for x < 1 (c = 1/2000 at N = 1150), the step of Lemma `lem:kf_coer`(ii) for 350 < N ≤ 1150 |
| `nogo_path.json` | the path used in Theorem `thm:kyle_nogo`(a) (no verification function of this kind for N ≥ 1240); the first driver encloses its integral in 60-digit interval arithmetic |

Nothing here is formalized in Lean. The programs assume IEEE double precision. `verify.cpp` and
`verify_coercive.cpp` test at run time that upward rounding is active. They were run on one machine
(macOS on arm64, clang).
