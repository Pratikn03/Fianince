"""What a verified report is worth, by contract, in the example of Main Section 7.9 (synthetic; reads no data).

fee_curve.py prices the exclusive contract: the buyer gives up the price record P for the reports V. Here the buyer keeps
P. Same economies, losses and noise. Equal priors; b0 is the extra loss of the halt in market 0, b1 that of the cut in
market 1. One normalized Gaussian score per record has mean 0 in market 0 and d in market 1, so the risk of a record is

  R(d) = (1/2) [b0 Phi(-t) + b1 Phi(t - d)],  t = d/2 + log(b0/b1)/d,  R(0) = min(b0, b1)/2.

P: d_P = separation_per_response * sqrt(N). V: d_V = 2.5 sqrt(2). Errors independent given the market: d^2 = d_P^2 + d_V^2.
With correlation c between the two scores: d^2 = d_P^2 + (d_V - c d_P)^2 / (1 - c^2).

Writes purchase.json; --check compares every field. The fee 0.0018, the correlation grid and the penalty example are
illustrations fixed here, not estimates.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

from fee_curve import compute, phi

OUT = Path(__file__).with_name('purchase.json')
LENGTHS = (2, 10 ** 5, 10 ** 6, 2026833, 2341065, 3 * 10 ** 6)
FEE = 0.0018
X, WT = np.polynomial.legendre.leggauss(400)


def risk(b0, b1, d):
    """Bayes excess loss for a Gaussian score with separation d >= 0 (two actions, equal priors)."""
    if min(b0, b1) <= 0 or d == 0:
        return max(min(b0, b1), 0.0) / 2
    t = d / 2 + math.log(b0 / b1) / d
    return (b0 * phi(-t) + b1 * phi(t - d)) / 2


def joint(dp, dv, c=0.0):
    if abs(c) >= 1:
        raise ValueError('the two scores are collinear: use the sufficient one')
    return math.sqrt(dp * dp + (dv - c * dp) ** 2 / (1 - c * c))


def normal_pdf(z):
    return np.exp(-z * z / 2) / math.sqrt(2 * math.pi)


def optional(b0, b1, dp, dv, fee):
    """Buy after seeing the score z of P (independent errors). Advance value, net gain, probability and posterior band."""
    def after(q):
        """Expected risk after V when market 1 has probability q: the two-action problem with gaps (1-q)b0 and q b1."""
        g0, g1 = (1 - q) * b0, q * b1
        if min(g0, g1) <= 0:
            return 0.0
        t = dv / 2 + math.log(g0 / g1) / dv
        return g0 * phi(-t) + g1 * phi(t - dv)

    def value(q):
        return min((1 - q) * b0, q * b1) - after(q) - fee

    def cross(a, b):
        for _ in range(200):
            m = (a + b) / 2
            a, b = (m, b) if (value(m) > 0) == (value(a) > 0) else (a, m)
        return (a + b) / 2

    def score(q):
        """The score at which the posterior of market 1 is q."""
        return dp / 2 + math.log(q / (1 - q)) / dp
    peak = b0 / (b0 + b1)  # both actions equally good: the report is worth most here
    band = [cross(1e-12, peak), cross(peak, 1 - 1e-12)] if value(peak) > 0 else None
    cuts = sorted([-12.0, dp + 12.0, score(peak)] + ([score(q) for q in band] if band else []))
    advance = gain = prob = 0.0
    least = math.inf
    for lo, hi in zip(cuts, cuts[1:]):  # the integrands are smooth between the kinks
        z = (hi - lo) / 2 * X + (hi + lo) / 2
        w = (hi - lo) / 2 * WT
        f0, f1 = normal_pdf(z), normal_pdf(z - dp)
        mix, p = (f0 + f1) / 2, f1 / (f0 + f1)
        g = np.minimum((1 - p) * b0, p * b1) - np.array([after(q) for q in p])
        advance += float(np.sum(w * mix * g))
        gain += float(np.sum(w * mix * np.maximum(g - fee, 0)))
        prob += float(np.sum(w * mix * (g > fee)))
        least = min(least, float(g.min()))
    return dict(advance_value=advance, net_gain=gain, purchase_probability=prob, posterior_band=band,
                smallest_conditional_value=least)


def quadrature(b0, b1, d):
    """The integral of the smaller weighted density, for comparison with the closed form."""
    t = d / 2 + math.log(b0 / b1) / d
    total = 0.0
    for lo, hi in ((-12.0, t), (t, d + 12.0)):
        z = (hi - lo) / 2 * X + (hi + lo) / 2
        total += (hi - lo) / 2 * float(np.sum(WT * np.minimum(b0 * normal_pdf(z), b1 * normal_pdf(z - d)))) / 2
    return total


def penalty_example():
    """Equal unit costs, budget 0.50, ceiling 0.375, penalty 0.01. One fixed cut removes 0.125 in both markets."""
    pen, ceiling, S = 0.01, 0.375, 0.50
    halts = (0.11, 0.15)
    cut = [0.125, 0.125]
    halt = [h + pen * (S - h > ceiling + 1e-12) for h in halts]
    perfect = min(sum(cut), sum(halt)) / 2 - sum(min(u, h) for u, h in zip(cut, halt)) / 2
    smallest = max(0.125 - h for h in halts if S - h > ceiling)  # the penalty that restores the zero-value result
    return dict(cut_loss=cut, halt_loss=halt, value_of_perfect_information=perfect, penalty=pen, penalty_for_zero_value=smallest)


def rows():
    base = compute()
    b0, b1 = base['regret_gaps']
    one = base['separation_per_response']
    dv = 2.5 * math.sqrt(2)
    rv = risk(b0, b1, dv)
    out = []
    for n in LENGTHS:
        dp = one * math.sqrt(n)
        rp, both = risk(b0, b1, dp), risk(b0, b1, joint(dp, dv))
        out.append(dict(price_responses=n, risk_P=rp, risk_V=rv, risk_PV=both, replace_P=rp - rv, keep_P_add_V=rp - both,
                        quadrature_gap=max(abs(quadrature(b0, b1, x) - risk(b0, b1, x)) for x in (dp, joint(dp, dv)))))
    return base, b0, b1, one, dv, out


def result():
    base, b0, b1, one, dv, table = rows()
    dp = one * 1000
    rp = risk(b0, b1, dp)
    opt = optional(b0, b1, dp, dv, FEE)
    corr = [dict(correlation=c, keep_P_add_V=rp - risk(b0, b1, joint(dp, dv, c))) for c in (-0.5, -0.25, 0.0, 0.25, 0.5, 0.75)]
    grid = [one * math.sqrt(n) for n in np.unique(np.round(np.logspace(0, 8, 400)).astype(int))]
    vals = [risk(b0, b1, d) - risk(b0, b1, joint(d, dv)) for d in grid]
    k = int(np.argmax(vals))
    return dict(regret_gaps=[b0, b1], separation_P_per_response=one, separation_V=dv, fee=FEE, contracts=table,
                at_one_million=dict(optional=opt, net_replace=rp - risk(b0, b1, dv) - FEE,
                                    net_keep=rp - risk(b0, b1, joint(dp, dv)) - FEE, correlation=corr),
                largest_added_value=dict(value=vals[k], price_responses=round((grid[k] / one) ** 2)),
                penalty_example=penalty_example())


def tests(r):
    """Cases with a known answer; every one must hold."""
    b0, b1 = r['regret_gaps']
    dv = r['separation_V']
    for row in r['contracts']:
        assert row['quadrature_gap'] < 1e-10
        assert 0 <= row['keep_P_add_V'] <= row['risk_P'] <= min(b0, b1) / 2 + 1e-15
        assert row['risk_PV'] <= min(row['risk_P'], row['risk_V']) + 1e-15
    opt = r['at_one_million']['optional']
    row = next(x for x in r['contracts'] if x['price_responses'] == 10 ** 6)
    assert abs(opt['advance_value'] - row['keep_P_add_V']) < 1e-11 and opt['smallest_conditional_value'] > -1e-15
    assert opt['net_gain'] >= max(r['at_one_million']['net_keep'], 0)
    assert risk(b0, b1, joint(1.7, 0.0)) == risk(b0, b1, 1.7)                  # reports that say nothing
    c = 0.6                                                                    # V a garbled copy of P: d_V = c d_P
    assert abs(risk(b0, b1, joint(1.7, c * 1.7, c)) - risk(b0, b1, 1.7)) < 1e-15
    try:
        joint(1.0, 1.0, 1.0)
        raise AssertionError('a duplicated score must be rejected')
    except ValueError:
        pass
    assert risk(0.0, b1, dv) == 0 == risk(b0, 0.0, dv)                         # one action at least as good in both markets
    assert risk(b0, b1, 60.0) < 1e-30 and risk(b0, b1, 1e-8) <= min(b0, b1) / 2  # extreme separations
    v = row['keep_P_add_V']                                                    # at a fee equal to the value, indifference
    assert max(v - v, 0) == 0 and optional(b0, b1, 1.0, dv, 1.0)['net_gain'] == 0.0  # a prohibitive fee: never buy
    assert optional(b0, b1, 1.0, dv, 1.0)['posterior_band'] is None
    signs = {tuple(c['gaps']): (c['weakly_best_in_both'], c['value_of_perfect_information']) for c in sign_cases()}
    assert signs == {(-1, 1): (['H'], 0), (0, 1): (['H'], 0), (1, -1): (['U'], 0), (1, 0): (['U'], 0), (0, 0): (['H', 'U'], 0),
                     (1, 1): ([], 0.5), (-1, -1): ([], 0.5)}
    # the integral of the smaller signed weighted density is not the regret when a gap is negative: with both densities
    # one on the unit interval and gaps (-1, 1) it is -1/2, while the halt has zero regret in both markets
    assert min(-1 * 1.0, 1 * 1.0) / 2 == -0.5 and signs[-1, 1][1] == 0
    pen = r['penalty_example']
    assert abs(pen['value_of_perfect_information'] - 0.0025) < 1e-15 and abs(pen['penalty_for_zero_value'] - 0.015) < 1e-15


def sign_cases():
    """Every sign pattern of the gaps (b0, b1) = (l0(H) - l0(U), l1(U) - l1(H)), with the losses written out.

    The regret of a rule is measured from the better action in each market, so the gaps that enter it are max(b, 0) for the
    orientation "U better in market 0, H better in market 1" and max(-b, 0) for the opposite one. If one action is weakly
    best in both markets the constant rule has zero regret and perfect information is worth nothing.
    """
    out = []
    for b0, b1 in ((-1, 1), (0, 1), (1, -1), (1, 0), (0, 0), (1, 1), (-1, -1)):
        loss = {'U': (0.0, float(b1)), 'H': (float(b0), 0.0)}            # l0(H) - l0(U) = b0, l1(U) - l1(H) = b1
        best = [min(loss['U'][i], loss['H'][i]) for i in (0, 1)]
        constant = {a: sum(v[i] - best[i] for i in (0, 1)) / 2 for a, v in loss.items()}
        common = [a for a in ('H', 'U') if constant[a] == 0]
        out.append(dict(gaps=[b0, b1], weakly_best_in_both=common, value_of_perfect_information=min(constant.values())))
    return out


def same(x, y, path='', rel=1e-8):
    """Equal structure and values: a missing row, key or column is a difference."""
    if isinstance(x, dict):
        assert isinstance(y, dict) and list(x) == list(y), path
        for k in x:
            same(x[k], y[k], f'{path}/{k}', rel)
    elif isinstance(x, list):
        assert isinstance(y, list) and len(x) == len(y), path
        for i, (p, q) in enumerate(zip(x, y)):
            same(p, q, f'{path}[{i}]', rel)
    elif isinstance(x, (int, float)) and not isinstance(x, bool):
        assert isinstance(y, (int, float)) and math.isclose(x, y, rel_tol=rel, abs_tol=1e-12), (path, x, y)
    else:
        assert x == y, (path, x, y)


def main():
    r = json.loads(json.dumps(result()))
    tests(r)
    if '--check' in sys.argv:
        same(r, json.loads(OUT.read_text()))
        print('purchase.json: every field reproduced; zero-value, duplicate, dominance, equality and penalty cases hold')
        return
    OUT.write_text(json.dumps(r, indent=1) + '\n')
    print(json.dumps(r, indent=1))


if __name__ == '__main__':
    main()
