# Specification: simulation test of "what a kink reveals"

Subject: `thm:kink_reveals` (i)-(v), `cor:kink_groups` (i)-(ii) and its illustration, `thm:base_order` (ii), `thm:rule`, in
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Main.tex`. This file and the hashes of the code are fixed before the full run
(`SPEC.sha256`). A smoke test with other seeds and tiny sizes was run first, to find bugs and estimate run time. Its output was seen, on 60 or
fewer populations per cell. After it, two bookkeeping checks were made less trivial and the largest R in the market experiments was cut from
1e6 to about 3e5 to save time. No estimator, population, tolerance or departure size was changed.
Every number will be reported, including failures. No setting is changed after the full run; any later change is listed as an amendment.

## Conventions
Flow units with kappa = 1 and news noise of standard deviation sigma per record (so sigma means sigma/kappa). The sell rate is held at 0 or
fixed; the buy rate is swept. Seed 20261221 through `SeedSequence`, one stream per experiment. One "record" is one price after one test at one rate.

## Estimator (the one the theorem implies; not optimised)
Rates 0, d, 2d, ..., up to 4, with R records split equally, n0 = floor(R / number of rates). Mean record at each rate.
* Count: two-rate difference quotient of part (iv) at rates 0 and 0.3 (the smallest possible size, assumed known), rounded. If d > 0.3: rates 0 and d.
* Sizes: cell slopes, made nonincreasing by least squares (pool adjacent violators), give the count curve N(s); the k-th largest size is the
  integral of clip(N(s)-(k-1), 0, 1). Without noise this is exact when each cell holds at most one kink, and off by less than d otherwise.
* Noise-free exact version: one-sided slopes at integer lattice points and intersections of tangents, in integer arithmetic.

## A. Ideal conditions
Populations: 1-50 units; sizes exponential, lognormal, uniform, Pareto(1.5) capped at 1000, tied (four values), near-tied (clusters with gaps
1e-6 to 1e-2); 40% sellers; 20% dormant; sizes on a lattice of 1e-6. 2,000 populations per distribution.
A1 exact recovery, both sides, any constant and sell rate; sweep stopped at Theta. A2 dormant units leave no trace. A3 equal buy and sell rates:
slope = -(N - N^-), an added pair (g,-g) is invisible, and how often the slope at zero gives a wrong number of buyers. A4 pooled base: random firms;
the sweep returns net sizes; how often this equals the unit count; firm-by-firm rates give the nets. A5 equal tapes: two populations with equal
firm nets at every history, 300 periods, rates depending on history. A6 the examples behind `thm:rule`. A7 bends at m_i with jump 1/c_i.
A8 bound (iv): 1,500 populations per distribution, sigma in {0.1, 1, 10}, beta in {.25, .05, .01}, n0 in {10, 100, 1000}, random rates; 4,000 draws
each. Rounding at 0.1, 0.25, 0.5 and 1 times the stated n0 in a cell with no size inside.
*Criterion.* A1-A7 are confirmed only if every population agrees. A8 is contradicted if any population's miss rate exceeds beta with binomial
p-value below 0.01 / (number of populations).

## B. Departures
Populations: 1-10 buyers, 0-10 sellers, 0-5 dormant; sizes 0.3 + exponential(0.7) truncated at 2.5; the same 2,000 populations for all analytic
experiments (records averaged exactly in law; n0-averages drawn as Gaussian with exact mean and variance), sigma = 1, d = 0.1, R from 1e3 to 1e7.
Reported: share of populations with (a) the right count, (b) right count and all sizes within 0.1, (c) within 0.25; the mean absolute count error;
the limit without noise; R90 = records at which 90% of populations are recovered (log-linear interpolation), or "never" within the range.
* B0 baseline, sigma in {0.3, 1, 3}.
* B1 price feedback: x_t = 0.3 x_{t-1} + trades + news, unit signals s_t = x_{t-1} + r_i s_{t-1}, r_i uniform on [0.2, 0.7], pulse A set so that
  0.3 + sum|w_i|/(1-r_i) = 0.8. (a) full reset before each test; (b) the price is set to A every G = 2, 5, 10, 20 periods but traders' memories are not
  reset; (c) no resets, rate redrawn each period, 320,000 periods, records used (all / last price within 10% of 1.5 sd / last two prices), once with
  news noise and once with news noise removed from the records (bias only); a population with an empty rate cell counts as not recovered.
  Truth is stated both as no-fee flow at the tests and as flow after a full reset. 200 populations (100 in c), R up to about 3e5.
* B2 a share phi in {.1,.25,.5,1} of units (i) shade flow by 10% or 30% at every test, zero rate included; (ii) shade only when the rate is positive;
  (iii) internalise their own impact, trading (f-theta)_+/1.25 (truth: their no-fee trade f/1.25).
* B3 friction c_i lognormal with log-sd .05, .1, .2, .4; and a common but wrongly assumed c in {.8, .9, 1.1, 1.25}.
* B4 Student t(5), t(3) news scaled to variance one, drawn record by record, 200 populations, R up to 1e6, with a Gaussian control; and the miss rate of
  bound (iv) with n0 in {2, 10, 100}.
* B5 grid step d in {.05, .1, .2, .3, .5, 1, 2}.
* B6 flows f_i(1 + v z), z standard normal per record, common to all units or independent, v in {.05, .1, .2, .4}. For small n0 the Gaussian law of the
  average is an approximation.
* B7 firms of 2, 3, 5 strategies (1-6 firms, 40% sellers) billed on net flow: net sizes recovered? how wrong is the count of buying strategies?
* B8 together, in the market of B1(b). Mild: G=10, phi=.1, shading 10%, log-sd .05, t(5), v=.05, d=.1. Strong: G=5, phi=.25, shading 30%, log-sd .1, t(5),
  v=.1, d=.3. Each also with random pairs of strategies netted.

## C. Hard pair
a=.3, kappa W=.1, r_c=.5, sigma=.02, unit pulse, 30 lags; Gauss against Radau populations with K groups. Likelihood-ratio test, both populations known.
Smallest N at which both simulated error rates are at most 1/4 (and at most 5%, for the paper's 2.03 million and 7).
* C1 the paper's idealised records (impulse response plus independent noise), K=2: spacing .3,.2,.1,.05,.025,.0125; K=3: .3,.2,.1,.05; 100,000 draws. The
  mean of N records is drawn directly, which is exact in law.
* C2 first responses with the per-unit kink at rate W/u_K, record by record, 400,000 draws, K=2,3,4; pooled billing has equal means.
* C3 full closed loop with news every period, per-record likelihood ratios summed over directly simulated records (no kink, per-unit kink, pooled kink), K=2 at
  .3,.2,.1,.05 and K=3 at .3; 4,000 experiments per population (300 where N > 50,000), N from a probit fit in sqrt(N) through N x {.5,.7,1,1.4}. The planned
  N comes from the simulated information per record; pooled cases with planned N > 20,000 are information-based only and labelled so.
Comparison: paper's 2.03e6 and 7 at 5%; exponent -(4K-2).

## Second check
`check_independent.py`: separately written estimator (stack-based pooling, level-by-level integration), numerical minimisation of a unit's problem, a scan of
every integer rate, record-by-record noise, closed-form nodes for the pair. Agreement: estimator equal to 1e-9, recovery rates within |z| < 3.5.
