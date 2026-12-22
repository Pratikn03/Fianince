# Recomputation of printed numerical values

Line numbers refer to `Paper1_Elevated_Adaptive_AI_Online_Supplement.tex` as of commit 72a2854b. The paper files were not edited.

**Counts:** 125 reproduced, 46 differ (of these 10 only in the last printed digit), 11 not recomputable from the text.

A value is REPRODUCED when the recomputed number rounds to the printed one. "Off by" is the difference in units of the last printed digit.

## How the Kyle-Nash values were checked

`kyle_solver.py` solves the first-order condition by Newton collocation on Gauss-Legendre panels, prior truncated at |v| <= 8 (the paper's value). Residuals are below 1e-11.
Finer nodes, a finer price grid and truncation at 9 change no reported moment by more than 6e-14. Adaptive quadrature of Bayes' rule and of the first-order condition, coded separately, gives residuals of at most 1e-12.
Buy-only z = 0.25, 0.50: these two rows of the table and part (D) are inconsistent with the exact slope N/2 at small z in the paper's own solver (Richardson 0.500844), and consistent with it here (0.499963).
Tail values (orders above about 9) use the globally optimal branch, because the first-order condition has several roots there. In some runs with cutoffs 13 to 18, nodes next to the jump keep switching side; the values used are equal to the printed precision across cutoffs.

## Table

| Line | Value | Printed | Recomputed | Off by | Method | Verdict | Note |
|---|---|---|---|---|---|---|---|
| 4114 | pert. table N=1 two-sided: c_1(N) | -0.874383 | -0.87438293 | 0.07 | Hermite recurrence, 160 digits | REPRODUCED |  |
| 4114 | pert. table N=1 two-sided: exact derivative | 0.000000 | 0.00000000 | 0.0 | closed form | REPRODUCED |  |
| 4114 | pert. table N=1 two-sided: solver z=0.010 | -0.002875 | -0.00287475 | 0.25 | kyle_solver Newton | REPRODUCED |  |
| 4114 | pert. table N=1 two-sided: Richardson | -0.000001 | -0.00000766 | 6.66 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4114 | pert. table N=1 two-sided: abs. error | 9.88E-7 | 7.6590e-06 | 6671.01 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4115 | pert. table N=2 two-sided: c_1(N) | -1.251918 | -1.25191809 | 0.09 | Hermite recurrence, 160 digits | REPRODUCED |  |
| 4115 | pert. table N=2 two-sided: exact derivative | 0.196720 | 0.19671995 | 0.05 | closed form | REPRODUCED |  |
| 4115 | pert. table N=2 two-sided: solver z=0.010 | 0.191447 | 0.19144629 | 0.71 | kyle_solver Newton | DIFFERS (last digit) |  |
| 4115 | pert. table N=2 two-sided: Richardson | 0.196713 | 0.19670631 | 6.69 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4115 | pert. table N=2 two-sided: abs. error | 6.82E-6 | 1.3641e-05 | 682.1 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4116 | pert. table N=3 two-sided: c_1(N) | -1.595769 | -1.59576912 | 0.12 | Hermite recurrence, 160 digits | REPRODUCED |  |
| 4116 | pert. table N=3 two-sided: exact derivative | 0.345494 | 0.34549415 | 0.15 | closed form | REPRODUCED |  |
| 4116 | pert. table N=3 two-sided: solver z=0.010 | 0.338520 | 0.33851888 | 1.12 | kyle_solver Newton | DIFFERS (last digit) |  |
| 4116 | pert. table N=3 two-sided: Richardson | 0.345489 | 0.34548180 | 7.2 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4116 | pert. table N=3 two-sided: abs. error | 5.45E-6 | 1.2350e-05 | 689.98 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4117 | pert. table N=4 two-sided: c_1(N) | -1.929459 | -1.92945919 | 0.19 | Hermite recurrence, 160 digits | REPRODUCED |  |
| 4117 | pert. table N=4 two-sided: exact derivative | 0.463070 | 0.46307021 | 0.21 | closed form | REPRODUCED |  |
| 4117 | pert. table N=4 two-sided: solver z=0.010 | 0.454712 | 0.45471111 | 0.89 | kyle_solver Newton | DIFFERS (last digit) |  |
| 4117 | pert. table N=4 two-sided: Richardson | 0.463072 | 0.46306525 | 6.75 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4117 | pert. table N=4 two-sided: abs. error | 2.18E-6 | 4.9601e-06 | 278.01 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4119 | pert. table N=1 buy-only: exact derivative N/2 | 0.500000 | 0.50000000 | 0.0 | closed form | REPRODUCED |  |
| 4119 | pert. table N=1 buy-only: solver z=0.010 | 0.496142 | 0.49568962 | 452.38 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4119 | pert. table N=1 buy-only: Richardson | 0.500844 | 0.49996284 | 881.16 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4119 | pert. table N=1 buy-only: abs. error | 8.44E-4 | 3.7156e-05 | 806.84 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4120 | pert. table N=2 buy-only: exact derivative N/2 | 1.000000 | 1.00000000 | 0.0 | closed form | REPRODUCED |  |
| 4120 | pert. table N=2 buy-only: solver z=0.010 | 0.987544 | 0.98792822 | 384.22 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4120 | pert. table N=2 buy-only: Richardson | 0.998352 | 0.99982880 | 1476.8 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4120 | pert. table N=2 buy-only: abs. error | 1.65E-3 | 1.7120e-04 | 147.88 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4114-4120 | pert. table: Max L_inf column, 6 cells | 7.79e-10 to 9.84e-10 | own residuals 2e-15 to 7e-12 | - | kyle_solver Newton | NOT RECOMPUTABLE | residual of a solver that is not archived |
| 3460 | derivative at N=3, sqrt(3/8pi) | 0.34549415 | 0.3454941495 | 0.05 | closed form | REPRODUCED |  |
| 4135 | dormancy table z=0.25 N=1 smooth: lambda | 0.4895 | 0.489548 | 0.48 | closed form | REPRODUCED |  |
| 4135 | dormancy table z=0.25 N=1 smooth: R2 | 0.3983 | 0.398299 | 0.01 | closed form | REPRODUCED |  |
| 4135 | dormancy table z=0.25 N=1 smooth: E\|x\| | 0.6492 | 0.649164 | 0.36 | closed form | REPRODUCED |  |
| 4135 | dormancy table z=0.25 N=1 smooth: E[Pi] | 0.4068 | 0.406803 | 0.03 | closed form | REPRODUCED |  |
| 4141 | dormancy table z=0.5 N=1 smooth: lambda | 0.4688 | 0.468782 | 0.18 | closed form | REPRODUCED |  |
| 4141 | dormancy table z=0.5 N=1 smooth: R2 | 0.3261 | 0.326095 | 0.05 | closed form | REPRODUCED |  |
| 4141 | dormancy table z=0.5 N=1 smooth: E\|x\| | 0.5550 | 0.555025 | 0.25 | closed form | REPRODUCED |  |
| 4141 | dormancy table z=0.5 N=1 smooth: E[Pi] | 0.3478 | 0.347810 | 0.1 | closed form | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 linear kink: lambda | 0.4863 | 0.486251 | 0.49 | closed form | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 linear kink: p_dorm | 0.1974 | 0.197413 | 0.13 | closed form | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 linear kink: R2 | 0.4013 | 0.401294 | 0.06 | closed form | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 linear kink: E\|x\| | 0.5889 | 0.588883 | 0.17 | closed form | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 linear kink: E[Pi] | 0.3390 | 0.339030 | 0.3 | closed form | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 linear kink: lambda | 0.4514 | 0.451351 | 0.49 | closed form | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 linear kink: p_dorm | 0.3829 | 0.382925 | 0.25 | closed form | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 linear kink: R2 | 0.3085 | 0.308538 | 0.38 | closed form | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 linear kink: E\|x\| | 0.4382 | 0.438232 | 0.32 | closed form | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 linear kink: E[Pi] | 0.2322 | 0.232235 | 0.35 | closed form | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 linear kink: lambda | 0.3478 | 0.347830 | 0.3 | closed form | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 linear kink: p_dorm | 0.6827 | 0.682689 | 0.11 | closed form | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 linear kink: R2 | 0.1587 | 0.158655 | 0.45 | closed form | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 linear kink: E\|x\| | 0.2395 | 0.239530 | 0.3 | closed form | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 linear kink: E[Pi] | 0.1083 | 0.108300 | 0.0 | closed form | REPRODUCED |  |
| 4138 | dormancy table z=0.25 N=1 firm-netted: lambda | 0.4956 | 0.495601 | 0.01 | root of part (C) + quadrature | REPRODUCED |  |
| 4138 | dormancy table z=0.25 N=1 firm-netted: R2 | 0.4348 | 0.434807 | 0.07 | root of part (C) + quadrature | REPRODUCED |  |
| 4138 | dormancy table z=0.25 N=1 firm-netted: E\|x\| | 0.6913 | 0.691250 | 0.5 | root of part (C) + quadrature | REPRODUCED |  |
| 4138 | dormancy table z=0.25 N=1 firm-netted: E[Pi] | 0.4303 | 0.430256 | 0.44 | root of part (C) + quadrature | REPRODUCED | profit is net of the fee increment tau(E\|u0+x\|-E\|u0\|); the table does not say so |
| 4144 | dormancy table z=0.5 N=1 firm-netted: lambda | 0.4848 | 0.484818 | 0.18 | root of part (C) + quadrature | REPRODUCED |  |
| 4144 | dormancy table z=0.5 N=1 firm-netted: R2 | 0.3789 | 0.378919 | 0.19 | root of part (C) + quadrature | REPRODUCED |  |
| 4144 | dormancy table z=0.5 N=1 firm-netted: E\|x\| | 0.6109 | 0.610916 | 0.16 | root of part (C) + quadrature | REPRODUCED |  |
| 4144 | dormancy table z=0.5 N=1 firm-netted: E[Pi] | 0.3787 | 0.378714 | 0.14 | root of part (C) + quadrature | REPRODUCED | profit is net of the fee increment tau(E\|u0+x\|-E\|u0\|); the table does not say so |
| 4148 | dormancy table z=1.0 N=1 firm-netted: lambda | 0.4530 | 0.452983 | 0.17 | root of part (C) + quadrature | REPRODUCED |  |
| 4148 | dormancy table z=1.0 N=1 firm-netted: R2 | 0.2892 | 0.289205 | 0.05 | root of part (C) + quadrature | REPRODUCED |  |
| 4148 | dormancy table z=1.0 N=1 firm-netted: E\|x\| | 0.4955 | 0.495472 | 0.28 | root of part (C) + quadrature | REPRODUCED |  |
| 4148 | dormancy table z=1.0 N=1 firm-netted: E[Pi] | 0.3061 | 0.306137 | 0.37 | root of part (C) + quadrature | REPRODUCED | profit is net of the fee increment tau(E\|u0+x\|-E\|u0\|); the table does not say so |
| 4136 | dormancy table z=0.25 N=1 Bayes NL: Epp | 0.4841 | 0.484147 | 0.47 | kyle_solver Newton | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 Bayes NL: lamOLS | 0.4852 | 0.485230 | 0.3 | kyle_solver Newton | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 Bayes NL: E_abs_x | 0.5836 | 0.583620 | 0.2 | kyle_solver Newton | REPRODUCED |  |
| 4136 | dormancy table z=0.25 N=1 Bayes NL: profit | 0.3382 | 0.338242 | 0.42 | kyle_solver Newton | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 Bayes NL: Epp | 0.4442 | 0.444155 | 0.45 | kyle_solver Newton | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 Bayes NL: lamOLS | 0.4472 | 0.447160 | 0.4 | kyle_solver Newton | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 Bayes NL: E_abs_x | 0.4285 | 0.428476 | 0.24 | kyle_solver Newton | REPRODUCED |  |
| 4142 | dormancy table z=0.5 N=1 Bayes NL: profit | 0.2299 | 0.229916 | 0.16 | kyle_solver Newton | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 Bayes NL: pprime0 | 0.2267 | 0.226674 | 0.26 | kyle_solver Newton | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 Bayes NL: R2_bayes | 0.1442 | 0.144245 | 0.45 | kyle_solver Newton | REPRODUCED |  |
| 4147 | dormancy table z=1.0 N=1 Bayes NL: E_abs_x | 0.2235 | 0.223612 | 1.12 | kyle_solver Newton | DIFFERS (last digit) |  |
| 4147 | dormancy table z=1.0 N=1 Bayes NL: profit | 0.1034 | 0.103388 | 0.12 | kyle_solver Newton | REPRODUCED |  |
| 4137 | dormancy table z=0.25 N=1 buy-only: Epp | 0.4959 | 0.495904 | 0.04 | kyle_solver Newton | REPRODUCED |  |
| 4137 | dormancy table z=0.25 N=1 buy-only: lamOLS | 0.4852 | 0.496236 | 110.36 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4137 | dormancy table z=0.25 N=1 buy-only: pbar0 | 0.1011 | 0.100842 | 2.58 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4137 | dormancy table z=0.25 N=1 buy-only: E_x | -0.2028 | -0.202228 | 5.72 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4137 | dormancy table z=0.25 N=1 buy-only: upper deadband edge | 0.3511 | 0.350842 | 2.58 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4143 | dormancy table z=0.5 N=1 buy-only: Epp | 0.4857 | 0.485712 | 0.12 | kyle_solver Newton | REPRODUCED |  |
| 4143 | dormancy table z=0.5 N=1 buy-only: lamOLS | 0.4569 | 0.486936 | 300.36 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4143 | dormancy table z=0.5 N=1 buy-only: pbar0 | 0.1639 | 0.164045 | 1.45 | kyle_solver Newton | DIFFERS (last digit) |  |
| 4143 | dormancy table z=0.5 N=1 buy-only: E_x | -0.3330 | -0.333307 | 3.07 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 4143 | dormancy table z=0.5 N=1 buy-only: upper deadband edge | 0.6639 | 0.664045 | 1.45 | kyle_solver Newton | DIFFERS (last digit) |  |
| 4139 | dormancy table z=0.25 N=2 Bayes NL: Epp | 0.4917 | 0.491682 | 0.18 | kyle_solver Newton | REPRODUCED |  |
| 4139 | dormancy table z=0.25 N=3 Bayes NL: Epp | 0.4808 | 0.480789 | 0.11 | kyle_solver Newton | REPRODUCED |  |
| 4139 | dormancy table z=0.25 N=2 Bayes NL: lamOLS | 0.4939 | 0.493936 | 0.36 | kyle_solver Newton | REPRODUCED |  |
| 4139 | dormancy table z=0.25 N=3 Bayes NL: lamOLS | 0.4837 | 0.483673 | 0.27 | kyle_solver Newton | REPRODUCED |  |
| 4139 | dormancy table z=0.25 N=2 Bayes NL: Delta E[p'] | 0.0203 | 0.020278 | 0.22 | kyle_solver Newton | REPRODUCED |  |
| 4139 | dormancy table z=0.25 N=3 Bayes NL: Delta E[p'] | 0.0478 | 0.047776 | 0.24 | kyle_solver Newton | REPRODUCED |  |
| 4145 | dormancy table z=0.5 N=2 Bayes NL: Epp | 0.4689 | 0.468916 | 0.16 | kyle_solver Newton | REPRODUCED |  |
| 4145 | dormancy table z=0.5 N=3 Bayes NL: Epp | 0.4718 | 0.471767 | 0.33 | kyle_solver Newton | REPRODUCED |  |
| 4145 | dormancy table z=0.5 N=2 Bayes NL: lamOLS | 0.4753 | 0.475291 | 0.09 | kyle_solver Newton | REPRODUCED |  |
| 4145 | dormancy table z=0.5 N=3 Bayes NL: lamOLS | 0.4804 | 0.480366 | 0.34 | kyle_solver Newton | REPRODUCED |  |
| 4145 | dormancy table z=0.5 N=2 Bayes NL: Delta E[p'] | -0.0025 | -0.002488 | 0.12 | kyle_solver Newton | REPRODUCED |  |
| 4145 | dormancy table z=0.5 N=3 Bayes NL: Delta E[p'] | 0.0388 | 0.038754 | 0.46 | kyle_solver Newton | REPRODUCED |  |
| 3380 | (B) max (N-1)x'pbar' N=2 | 0.3618 | 0.367283 | 54.83 | kyle_solver Newton | DIFFERS (beyond last digit) | 0.3619 if v is restricted to v<=6; v range not stated; rises to 0.92 at z=1 |
| 3380 | (B) max (N-1)x'pbar' N=3 | 0.5360 | 0.546386 | 103.86 | kyle_solver Newton | DIFFERS (beyond last digit) | 0.5360 if v is restricted to v<=6; rises to 0.63 at z=1 |
| 3380 | (B) min Delta x | 8.05e-4 | positive at every own node; size depends on the grid | - | kyle_solver Newton | NOT RECOMPUTABLE | grid spacing not stated |
| 3380 | (B) solver bound L_inf | 1.18e-6 (also l.4128) | own residual <= 3e-13 | - | kyle_solver Newton | NOT RECOMPUTABLE | residual of a solver that is not archived |
| 3380 | (B) C(x)=x E p(x+u) strictly convex for z<=1.5, "checked numerically" | convex | C''(10.20) = -2.2964 at z=1 | - | kyle_tail | DIFFERS (beyond last digit) | contradicts l.4327 of the same paper: C''<0 near x=10.2 at z=1; it is convex on the orders submitted for \|v\|<=8 |
| 3382 | (D) z=0.1: pbar(0) | 0.0458 | 0.045858 | 0.58 | kyle_solver Newton | DIFFERS (last digit) |  |
| 3382 | (D) z=0.1: E[x] | -0.0915 | -0.091685 | 1.85 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 3382 | (D) z=0.25: pbar(0) | 0.1011 | 0.100842 | 2.58 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 3382 | (D) z=0.25: E[x] | -0.2028 | -0.202228 | 5.72 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 3382 | (D) z=0.5: pbar(0) | 0.1639 | 0.164045 | 1.45 | kyle_solver Newton | DIFFERS (last digit) |  |
| 3382 | (D) z=0.5: E[x] | -0.3330 | -0.333307 | 3.07 | kyle_solver Newton | DIFFERS (beyond last digit) |  |
| 3382 | (D) solver bound L_inf | 9e-8 | own residual <= 6e-14 | - | kyle_solver Newton | NOT RECOMPUTABLE | residual of a solver that is not archived; the printed pbar(0), E[x] are off by up to 6e-4 |
| 3398 | \|\|(I+L)^-1\|\|_op N=1 | 2.0201 | 2.020149 | 0.49 | SVD, 400 modes | REPRODUCED |  |
| 3398 | \|\|L\|\|_HS N=1 | 1.2373 | 1.237281 | 0.19 | closed series | REPRODUCED |  |
| 3398 | \|\|(I+L)^-1\|\|_op N=2 | 3.0000 | 3.000000 | 0.0 | SVD, 400 modes | REPRODUCED |  |
| 3398 | \|\|L\|\|_HS N=2 | 1.5856 | 1.585636 | 0.36 | closed series | REPRODUCED |  |
| 3398 | \|\|(I+L)^-1\|\|_op N=3 | 4.0169 | 4.016852 | 0.48 | SVD, 400 modes | REPRODUCED |  |
| 3398 | \|\|L\|\|_HS N=3 | 1.8730 | 1.872982 | 0.18 | closed series | REPRODUCED |  |
| 3398 | \|\|(I+L)^-1\|\|_op N=4 | 5.0598 | 5.059808 | 0.08 | SVD, 400 modes | REPRODUCED |  |
| 3398 | \|\|L\|\|_HS N=4 | 2.1225 | 2.122535 | 0.35 | closed series | REPRODUCED |  |
| 3420 | max FOC residual, z in 1e-4..5e-2 | 1e-12 | own max 1.1e-12 | - | kyle_solver Newton | REPRODUCED | as a bound |
| 4287 | gamma_2 N=1 real part | -5.347 | -5.34734 | 0.34 | Newton root, 30 digits | REPRODUCED |  |
| 4287 | gamma_2 N=1 imaginary part | 7.248 | 7.24753 | 0.47 | Newton root, 30 digits | REPRODUCED |  |
| 4287 | gamma_2 N=2 real part | -9.077 | -9.07701 | 0.01 | Newton root, 30 digits | REPRODUCED |  |
| 4287 | gamma_2 N=2 imaginary part | 12.423 | 12.42327 | 0.27 | Newton root, 30 digits | REPRODUCED |  |
| 4327 | 2p'+Xp'' at X=10.20, (1,1.0) | -2.2965 | -2.296394 | 1.06 | kyle_tail, globally optimal branch | DIFFERS (last digit) |  |
| 4327 | marginal revenue at X=9, (1,1.0) | 13.919 | 13.91898 | 0.02 | kyle_tail, globally optimal branch | REPRODUCED |  |
| 4327 | marginal revenue at X=13, (1,1.0) | 9.438 | 10.09098 | 652.98 | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | 9.438 appears only with cutoff s_max=9 or on the non-monotone FOC branch; so not invariant to the cutoff |
| 4327 | min of 2p'+Xp'' (1,0.5) | -6.77 | -11.0384 | 426.84 | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | at X=15.63; location not printed; l.4414 prints -11.08 for the same pair |
| 4327 | min of 2p'+Xp'' (2,1.0) | -4.64 | -4.6292 | 1.08 | kyle_tail, globally optimal branch | DIFFERS (last digit) | at X=13.85 |
| 4327 | min of 2p'+Xp'' (3,1.0) | -0.80 | -0.7964 | 0.36 | kyle_tail, globally optimal branch | REPRODUCED | at X=13.10 |
| 4328 | w_1(12), N=1 | -3.5058 | -3.505763 | 0.37 | Hermite series, 160 digits | REPRODUCED |  |
| 4328 | w_1(18), N=1 | 17.8471 | 17.847050 | 0.5 | Hermite series, 160 digits | REPRODUCED |  |
| 4328 | w_1(20), N=1 | 43.9258 | 43.925843 | 0.43 | Hermite series, 160 digits | REPRODUCED |  |
| 4328 | \|w_1(s)+1\|/s^5.347 | 4.5e-6 | 4.25e-06, 3.66e-06, 4.96e-06 at s=12, 18, 20; oscillates, max 5.33e-06 on [12,30] | - | Hermite series | DIFFERS (beyond last digit) | order of magnitude right, but the ratio is not a constant |
| 4328 | 1-D Gauss-Hermite cross-check residual | 1e-14 | not run | - | - | NOT RECOMPUTABLE | cross-check integral and node count not stated |
| 4378 | X pbar_1''(25) N=1 | 44.49 | 44.4862 | 0.38 | Hermite series, 160 digits | REPRODUCED |  |
| 4378 | X pbar_1''(25) N=2 | -22.36 | -22.3607 | 0.07 | Hermite series, 160 digits | REPRODUCED |  |
| 4378 | X pbar_1''(25) N=3 | -1.10 | -1.1016 | 0.16 | Hermite series, 160 digits | REPRODUCED |  |
| 4409 | envelope constant | 3.4523 | 3.452268 | 0.32 | 1-D minimization | REPRODUCED |  |
| 4412 | lim p_mu_n(0.5) | 0.2200 | 0.220008 | 0.08 | closed form, v ~ N(0,1) truncated to [-1,1] | REPRODUCED |  |
| 4412 | p_mu(0.5) | 0.2682 | 0.268236 | 0.36 | closed form | REPRODUCED |  |
| 4412 | conditional variance gap | 0.5 | 0.500 | 0.0 | closed form | REPRODUCED |  |
| 4414 | max FOC residual, z in [0.005,1] | 9.93e-13 | own max 7.3e-13 | - | kyle_solver Newton | REPRODUCED | as a bound |
| 4414 | max deviation gain, v in [0,7] | 8.88e-15 | own max 0.0e+00 | - | kyle_solver Newton | REPRODUCED | as a bound; grid of deviations |
| 4414 | min 2p'+Xp'' (1,0.5) | -11.08 | -11.0384 | 4.16 | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | at X=15.63 |
| 4414 | min 2p'+Xp'' (2,0.5) | -6.25 | -6.6005 | 35.05 | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | at X=18.37 |
| 4414 | min 2p'+Xp'' (3,1.0) | -7.46 | -7.0666 | 39.34 | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | second minimum, X=17.93 |
| 4414 | x_z(10.738)-v, N=1 z=0.5 | 0.9238 | 0.960195 | 363.95 | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | same for cutoffs 11, 13, 15 |
| 4414 | x_z(10.738)-v, N=1 z=0.2 | 0.0162 | 0.016210 | 0.1 | kyle_tail, globally optimal branch | REPRODUCED |  |
| 4414 | sup_{v>0}\|x_z-x_0\|/(z(1+v)) = 1/(sqrt N (1+z)) | equality | holds on v<=7 for 15 (N,z) pairs; ratio 0.6689 > 0.6667 just above v=16.73 at N=1, z=0.5 | - | kyle_tail, globally optimal branch | DIFFERS (beyond last digit) | the equilibrium order jumps there; true only on the range checked |
| 4414 | idiosyncratic-signal residual and O(sigma_eta^2) convergence (N=2,z=0.2) | 8.66e-10 | not run | - | - | NOT RECOMPUTABLE | sigma_eta values, grid and error norm not stated |
| 4460 | C_R at R=6, N=1 | 1.02656 | 1.02870 (z=0.0001), 1.02808 (z=0.001), 1.02657 (z=0.0032), 1.02575 (z=0.0044), 1.02195 (z=0.01); limit \|\|x_1\|\| = 1.02877 | - | kyle_solver Newton | NOT RECOMPUTABLE | z not stated; no single z gives both printed values (N=1 needs z near 0.0032, N=2 near 0.0044) |
| 4460 | C_R at R=6, N=2 | 0.96475 | 0.96967 (z=0.0001), 0.96864 (z=0.001), 0.96614 (z=0.0032), 0.96479 (z=0.0044), 0.95851 (z=0.01); limit \|\|x_1\|\| = 0.96979 | - | kyle_solver Newton | NOT RECOMPUTABLE | z not stated; no single z gives both printed values (N=1 needs z near 0.0032, N=2 near 0.0044) |
| 4461 | z=0 stress tests | 27/27 | own set of 9 starts x N=1,2,3: 27/27 return to x_0 | - | fixed-point iteration | NOT RECOMPUTABLE | the 27 starting strategies are not listed; an own set agrees with the claim |
| 3284 | I(z)/(2 sf(z)) z=0.5 | 0.9970 | 0.996965 | 0.35 | 2-D quadrature | REPRODUCED |  |
| 3284 | I(z)/(2 sf(z)) z=1.0 | 0.9959 | 0.995944 | 0.44 | 2-D quadrature | REPRODUCED |  |
| 3284 | I(z)/(2 sf(z)) z=2.0 | 0.9937 | 0.993688 | 0.12 | 2-D quadrature | REPRODUCED |  |
| 3284 | I(z)/(2 sf(z)) z=3.0 | 0.9913 | 0.991268 | 0.32 | 2-D quadrature | REPRODUCED |  |
| 3284 | I(3)/Mills LB | 1.0064 | 1.006436 | 0.36 | 2-D quadrature | REPRODUCED | at z=4, 5 the ratio is 0.9945, 0.9888, below 1 (allowed by the (1+o(1)) in (b)) |
| 3284 | ln I(z)/(-z^2/2) decreases to 1, z=1..5 | monotone | 2.304, 1.548, 1.316, 1.210, 1.151 | - | 2-D quadrature | REPRODUCED |  |
| 3284 | ln UB/(-z^2/2) converges monotonically to 1 | monotone | leading term of (a): 2.296, 1.545, 1.314, 1.208, 1.150; full bound (a) at delta=0.01: 2.217, 1.422, 0.927, 0.545, 0.349 | - | closed form | NOT RECOMPUTABLE | UB is not defined; true for the leading term, false for the full bound (a), whose cubic remainder dominates |
| 3329 | share captured, kappa=0.1, minimum (%) | 99.44 | 99.4768 | 3.68 | 40-digit quadrature, bound maximized over lambda_0 | DIFFERS (beyond last digit) | lambda_0 not stated |
| 3329 | share captured, kappa=0.1, maximum (%) | 99.98 | 99.9816 | 0.16 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3329 | share captured, kappa=0.5, minimum (%) | 80.7 | 80.741 | 0.41 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3329 | share captured, kappa=0.5, maximum (%) | 89.5 | 89.466 | 0.34 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3329 | d_cond at z1=3 | 8.14E-6 | 8.1374e-06 | 0.26 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3329 | marginal KL at z1=3 | 6.622E-11 | 6.62213e-11 | 0.13 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3329 | lower bound at z1=3 | 6.621E-11 | 6.62060e-11 | 0.4 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3329 | KL / (dv^2/4) at z1=3 | 1.0001 | 1.000060 | 0.4 | 40-digit quadrature, bound maximized over lambda_0 | REPRODUCED |  |
| 3984 | pooled KL ratio at theta=1.0 sigma_max | 0.315 | 0.31474 | 0.26 | 2-D quadrature replaces the missing Monte Carlo script | REPRODUCED |  |
| 3984 | sample-size factor at theta=1.0 sigma_max | 3.2 | 3.177 | 0.23 | 2-D quadrature | REPRODUCED |  |
| 3984 | pooled KL ratio at theta=2.0 sigma_max | 0.045 | 0.04493 | 0.07 | 2-D quadrature replaces the missing Monte Carlo script | REPRODUCED |  |
| 3984 | sample-size factor at theta=2.0 sigma_max | 22 | 22.26 | 0.26 | 2-D quadrature | REPRODUCED |  |
| 3984 | E[Z S(Z)] = 2 s^2 sf(theta/s) | identity | agrees to 1e-14 at 3 parameter pairs | - | quadrature | REPRODUCED |  |
| 1332, 3359 | t_6 / MA(1) rational witness | 3/2, 27/2, 27/20000, 21/16, -1/8, 1, 437/256 | 3/2, 27/2, 27/20000, 21/16, -1/8, 1, 437/256 | - | exact fractions | REPRODUCED |  |
| 3251 | closed-loop excess kurtosis up to 0.630; 3.7-7.7x Gaussian density at 4 sigma | 0.630; 3.7-7.7 | worked instance of Supp. l.2470 (0.2,1,(0.2,0.5)), S=0.6: -0.001 to 0.078; one momentum group (0.2,1,(0.35,0.5)), S=0.9: -0.001 to 0.717; two groups, S=0.95: -0.002 to 0.708; contrarian w=-0.35, \|S\|=0.9: -0.091 to -0.001 | - | Monte Carlo, 20000 paths x 1000 dates | NOT RECOMPUTABLE | a, kappa, w, r, seed and sample size not stated. "Strictly leptokurtic" is not general: with contrarian weights (allowed by the theorem) the sign is negative, and with momentum it is zero within error once theta is large relative to SD(Q) |
| 2946 | 60-day demeaning persistence | 118/121 = 0.975 | 118/121 | - | exact fractions, no data | REPRODUCED | lag-1 autocorrelation of a random walk minus the mean of its previous 60 values, 2(L-1)/(2L+1); including today gives 116/119 |
| 1667 | conditioning twin D+Pi | 0.05 | 0.0500 | 0.0 | exact | REPRODUCED |  |
| 1667 | finite-difference agreement | 3.0e-5 | 2.99e-5 | - | archived script rerun, exit 0 (check_C_atom.py) | REPRODUCED |  |
| 2243 | variance at 50/90/99/99.9% of c* | 1.485, 3.899, 31.17, 303.9 | 1.485, 3.899, 31.169, 303.896 | - | archived script rerun, exit 0 (check_dynamic.py) | REPRODUCED | also the 400 configurations and the 200 draws at 1e-9 |
| 2493 | static numbers; the breach table above; activation numbers below | 1.77/3.39/5.18, 2.43/5.32/9.29 | identical | - | archived script rerun, exit 0 (check_dynamic.py) | REPRODUCED |  |
| 2612 | lambda grids and 1.64, 1.05 | as stated | 1.6438, 1.0465; all grid checks pass | - | archived script rerun, exit 0 (check_dynamic.py) | REPRODUCED |  |

## Replacement text (DIFFERS) and minimal honest wording (NOT RECOMPUTABLE)

- **DIFFERS, l. 4137, row z=0.25 buy-only**

  ```
  0.25 & $N=1$ Buy-Only FTT ($z x_+$, Bayes NL) & 0.4959 & $[+0.1008, +0.3508]$ & $\lambda_{\mathrm{OLS}}=0.4962$ & $\bar{p}(0)=+0.1008$ & $\E[x]=-0.2022$ \\
  ```

- **DIFFERS, l. 4143, row z=0.50 buy-only**

  ```
  0.50 & $N=1$ Buy-Only FTT ($z x_+$, Bayes NL) & 0.4857 & $[+0.1640, +0.6640]$ & $\lambda_{\mathrm{OLS}}=0.4869$ & $\bar{p}(0)=+0.1640$ & $\E[x]=-0.3333$ \\
  ```

- **DIFFERS, l. 4147, E|x| Bayes NL at z=1**

  ```
  `0.2395 / 0.2235` -> `0.2395 / 0.2236`
  ```

- **DIFFERS, l. 3382, part (D)**

  ```
  ($\bar{p}(0) = +0.0459, +0.1008, +0.1640$ and $\E[x] = -0.0917, -0.2022, -0.3333$ at $z = 0.10, 0.25, 0.50$, first-order-condition residual below $10^{-12}$)
  ```

- **DIFFERS, l. 4114-4120, solver, Richardson, error and residual columns**

  ```
  N=1 two-sided: $-0.002875$ & $-0.000008$ & $7.66\times 10^{-6}$ & $<10^{-11}$
  N=2 two-sided: $+0.191446$ & $+0.196706$ & $1.36\times 10^{-5}$ & $<10^{-11}$
  N=3 two-sided: $+0.338519$ & $+0.345482$ & $1.23\times 10^{-5}$ & $<10^{-11}$
  N=4 two-sided: $+0.454711$ & $+0.463065$ & $4.96\times 10^{-6}$ & $<10^{-11}$
  N=1 buy-only: $+0.495690$ & $+0.499963$ & $3.72\times 10^{-5}$ & $<10^{-11}$
  N=2 buy-only: $+0.987928$ & $+0.999829$ & $1.71\times 10^{-4}$ & $<10^{-11}$
  ```

- **DIFFERS, l. 3380, convexity of C**

  ```
  whenever $C(x):=x\E[p(x+u)]$ is strictly convex (which holds numerically on the orders submitted for $|v|\le 8$ at $z\le 1$, but fails for very large orders, e.g.\ near $x=10.2$ at $z=1$; see Proposition~\ref{prop:direct_l2_expansion}(iii)(b))
  ```

- **DIFFERS, l. 3380, slope condition**

  ```
  with $\max(N-1)x^\prime\bar{p}^\prime_N \le 0.3619$ for $N=2$ and $\le 0.5361$ for $N=3$ over $|v|\le 6$ at $z\in\{0.25,0.50\}$
  ```

- **DIFFERS, l. 4327, part (b)**

  ```
  $2\bar{p}_z'(X)+X\bar{p}_z''(X) = -2.296$ at $X=10.20$ for $(N,z)=(1,1.0)$ (where marginal revenue folds down from $13.919$ at $X=9.0$ to $10.091$ at $X=13.0$), $-11.04$ at $X=15.63$ for $(1,0.5)$, $-4.63$ at $X=13.85$ for $(2,1.0)$, and $-0.80$ at $X=13.10$ for $(3,1.0)$ [replace 'invariant across truncation cutoffs s_max in {11,18,25}' by 'stable across truncation cutoffs $s_{\max}\in\{13,15,18\}$ on the globally optimal branch']
  ```

- **DIFFERS, l. 4328, ratio**

  ```
  with $|w_1(s)+1|/s^{5.347}$ oscillating and at most $5.4\times 10^{-6}$ on $[12,30]$
  ```

- **DIFFERS, l. 4414, part (iv)(b)**

  ```
  ($2\bar{p}_z'+X\bar{p}_z''=-11.04$ at $(1,0.5)$, $X=15.63$; $-6.60$ at $(2,0.5)$, $X=18.37$; $-7.07$ at $(3,1.0)$, $X=17.93$); ($x_z(10.738)-v=+0.9602$ at $N=1,z=0.5$ and $+0.0162$ at $N=1,z=0.2$); confirm on $0<v\le 7$ the scaled envelope $\sup_{0<v\le 7}|x_z(v)-x_0(v)|/(z(1+v))=1/(\sqrt{N}(1+z))$
  ```

- **DIFFERS, l. 3329, share captured**

  ```
  captures $99.48\%$--$99.98\%$ [and add: with $\lambda_0$ chosen to maximize the bound]
  ```

- **NOT RECOMPUTABLE, l. 3380, 3382, 4128, 4107, 4114-4120, solver residual figures and min Delta x**

  ```
  drop `$\min\Delta x \ge 8.05\times 10^{-4} > 0$` (write "$x$ is strictly increasing on the solver grid") and state one bound for the archived solver: "first-order-condition residual below $10^{-11}$ (scripts/numeric_reproduction/kyle_solver.py)"; replace "continuous Brent" by "Newton collocation"
  ```

- **NOT RECOMPUTABLE, l. 4328, Gauss-Hermite residual**

  ```
  drop "cross-checked against 1D Gauss--Hermite integral residuals (<= 1e-14)"
  ```

- **NOT RECOMPUTABLE, l. 4414, idiosyncratic signals**

  ```
  drop the clause from "and verify O(sigma_eta^2) convergence" to "8.66e-10", or archive the code
  ```

- **NOT RECOMPUTABLE, l. 4460, C_R**

  ```
  (numerically, at $z=0.001$ the $R$-truncated constants $C_R=\|x_{z,R}-x_{0,R}\|_{L^2(\gamma_R)}/z$ settle at $1.0281$ ($N=1$) and $0.9686$ ($N=2$) by $R=6$)
  ```

- **NOT RECOMPUTABLE, l. 4461, 27/27**

  ```
  $27/27$ fixed-point runs from nine nonlinear odd monotone starting strategies, for each $N\in\{1,2,3\}$, return to $x_0$ (scripts/numeric\_reproduction/kyle\_tail.py)
  ```

- **NOT RECOMPUTABLE, l. 3284, UB**

  ```
  define it: "and the leading term $\Lambda(z,\rho)$ of the upper bound satisfies $\ln\Lambda/(-z^2/2)\downarrow 1$"; the full right side of (a) at $\delta_Q=0.01$ does not
  ```

- **NOT RECOMPUTABLE, l. 3251, kurtosis**

  ```
  replace the Monte Carlo clause by: "In the closed-loop nonlinear-AR economy ($\kappa>0$) $Q_t^{(1)}$ is in general not Gaussian: in simulations with one momentum group ($a=0.2$, $\kappa=1$, $w=0.35$, $r=0.5$, $\sigma=1$) its excess kurtosis is $+0.72$ at $\theta=0.5$ and $+0.11$ at $\theta=1$, and with the contrarian weight $w=-0.35$ it is $-0.09$ at $\theta=0.5$"
  ```

## Scripts

| Script | Values | Run time |
|---|---|---|
| kyle_solver.py, kyle_tables.py | both Kyle tables, theorem (B), (D) | 12 s |
| kyle_tail.py | large orders, envelope, C_R, stress tests | 3 min (background) |
| hermite_operator.py | norms, c_1, roots, w_1, price-space tail | 2 s |
| gaussian_kl.py | l. 3284, 3329, 3984, 3359 | 10 s |
| closed_loop_kurtosis.py | l. 3251 | 16 s |
| small_checks.py | l. 1667, 2243, 2493, 2612, 2946, 4409-4412 | 12 s |
| make_results.py | this file and results.json | 1 s |

Run each with `v38_empirical_staging/.venv/bin/python -I scripts/numeric_reproduction/<name>`; `make_results.py` last. `verify_kinked_level2_bridge.py` does not exist; `gaussian_kl.py` covers what the paper attributes to it at l. 3984 and l. 1332, but l. 1331 (the Level-2 barrier row) also cites it and is not covered.
