"""Value of the price record in the fee example of Main Section 7.9, by length of the price record.

The design is that of Supplement Section S14 (a = 0.3, kappa = 0.5, two groups, spacing 0.05, noise 0.01, 30 recorded
coordinates): N price responses against two verified reports of the first class's contribution. The regrets are the
Bayes risks of the two-action problem with equal priors. Reads no data. Writes fee_curve.json; --check compares.
"""
import json
import math
import sys
from pathlib import Path

OUT = Path(__file__).with_name('fee_curve.json')
A, KAPPA, W, RC, DELTA, TAU, LAGS = .3, .5, .2, .5, .05, .01, 30
COST, PENALTY, CEILING, KEEP = (1., .4), .10, .375, 1 / 3
POP = [((RC - DELTA / math.sqrt(3), W / 2), (RC + DELTA / math.sqrt(3), W / 2)),
       ((RC - DELTA, W / 4), (RC + DELTA / 3, 3 * W / 4))]


def response(pop):
    v = [1.]
    k = [sum(w * r ** m for r, w in pop) for m in range(LAGS)]
    for t in range(1, LAGS):
        v.append(A * v[t - 1] + KAPPA * sum(k[m] * v[t - 1 - m] for m in range(t)))
    return [KAPPA * x for x in v]


def phi(x):
    return math.erfc(-x / math.sqrt(2)) / 2


def losses():
    out = []
    for pop in POP:
        g = [KAPPA * w / (1 - r) for r, w in pop]  # feedback of each class, in increasing memory order
        total = A + sum(g)
        cut = (1 - KEEP) * sum(c * x for c, x in zip(COST, g)) + PENALTY * (A + KEEP * sum(g) > CEILING)
        halt = COST[1] * g[1] + PENALTY * (total - g[1] > CEILING)
        out.append((cut, halt))
    return out


def regret(b, c, d):
    t = math.log(b / c) / d
    return (b * phi(-t - d / 2) + c * phi(t - d / 2)) / 2


def compute():
    (u0, h0), (u1, h1) = losses()
    b, c = h0 - u0, u1 - h1
    u, v = response(POP[0]), response(POP[1])
    one = math.sqrt(sum((x - y) ** 2 for x, y in zip(u, v))) / TAU
    tags = regret(b, c, math.sqrt(2) * KAPPA * (W / 2 - W / 4) / TAU)
    rows = [{'price_responses': n, 'price_regret': regret(b, c, one * math.sqrt(n)),
             'break_even_fee': regret(b, c, one * math.sqrt(n)) - tags} for n in (2, 10 ** 5, 10 ** 6, 2026833)]
    lo, hi = 10 ** 6, 10 ** 7
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if regret(b, c, one * math.sqrt(mid)) > tags else (lo, mid)
    return {'losses_cut_halt': [[u0, h0], [u1, h1]], 'regret_gaps': [b, c], 'separation_per_response': one,
            'no_record_regret': min(b, c) / 2, 'two_reports_regret': tags, 'curve': rows,
            'price_responses_at_which_the_fee_is_zero': hi}


def main():
    out = compute()
    print(json.dumps(out, indent=1))
    if '--check' in sys.argv:
        old = json.loads(OUT.read_text())
        same = all(math.isclose(x['price_regret'], y['price_regret'], rel_tol=1e-9) for x, y in zip(out['curve'], old['curve']))
        raise SystemExit(0 if same and abs(out['price_responses_at_which_the_fee_is_zero']
                                           - old['price_responses_at_which_the_fee_is_zero']) <= 1 else 1)
    OUT.write_text(json.dumps(out, indent=1) + '\n')


if __name__ == '__main__':
    main()
